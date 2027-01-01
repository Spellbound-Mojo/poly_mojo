"""Exercise the installed Poly Mojo modules outside the source checkout."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import tomllib

ROOT = Path(__file__).resolve().parents[1]
FORGE = "https://forge.mojolang.org"
EXAMPLES = ("tutorial_first", "tutorial_roots", "tutorial_numerical")


def install(project, env, forge):
    """Allow time for a new Forge version to appear in the channel index."""
    for delay in ((10, 20, 40, 60, 0) if forge else (0,)):
        result = subprocess.run(["pixi", "install"], cwd=project, env=env,
                                stderr=subprocess.PIPE, text=True)
        print(result.stderr, end="", flush=True)
        if result.returncode == 0:
            return
        if not delay or "No candidates were found for poly_mojo " not in result.stderr:
            result.check_returncode()
        time.sleep(delay)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--forge", action="store_true", help="Verify the public Forge package")
    args = parser.parse_args()
    manifest = tomllib.loads((ROOT / "pixi.toml").read_text())
    workspace = manifest["workspace"]
    version = workspace["version"]
    channels = workspace["channels"]
    source = FORGE
    if not args.forge:
        source = (ROOT / ".cache/pkg-build").as_uri()
        channels.insert(0, source)
    env = os.environ.copy()
    for name in ("MODULAR_MOJO_IMPORT_PATH", "MOJO_IMPORT_PATH", "PIXI_PROJECT_MANIFEST"):
        env.pop(name, None)
    with tempfile.TemporaryDirectory(prefix="poly-mojo-check-") as tmp:
        project = Path(tmp)
        toolchain = ""
        if not shutil.which("cc"):
            toolchain = 'c-compiler = "*"\n'
            for platform, target in manifest["target"].items():
                toolchain += f'\n[target.{platform}.dependencies]\n'
                for name, version_spec in target["dependencies"].items():
                    if name.startswith("sysroot_"):
                        toolchain += f'{name} = "{version_spec}"\n'
        (project / "pixi.toml").write_text(
            f'[workspace]\nname = "verify-poly"\nchannels = {json.dumps(channels)}\n'
            f'platforms = {json.dumps(workspace["platforms"])}\n\n[dependencies]\n'
            f'mojo = "{manifest["dependencies"]["mojo"]}"\npoly_mojo = "=={version}"\n'
            + toolchain
        )
        install(project, env, args.forge)
        installed = json.loads(subprocess.check_output(
            ["pixi", "list", "--locked", "--json", "^(poly_mojo|apn_mojo)$"], cwd=project, env=env
        ))
        packages = {p["name"]: p for p in installed}
        poly = packages["poly_mojo"]
        print(f'Checking {poly["file_name"]} from {poly["source"]}', flush=True)
        assert poly["version"] == version and poly["source"].rstrip("/") == source
        assert poly["subdir"] == "noarch"
        assert "==" + packages["apn_mojo"]["version"] == manifest["dependencies"]["apn_mojo"]
        # Compare every shipped module, including the private submodules.
        library = project / ".pixi/envs/default/lib/mojo"
        for package in ("poly", "polynomials"):
            for path in (ROOT / "src" / package).rglob("*.mojo"):
                target = library / path.relative_to(ROOT / "src")
                assert target.read_bytes() == path.read_bytes(), target
        # One compilation exercises both import roots without any -I flags.
        for name in EXAMPLES:
            shutil.copy2(ROOT / f"docs/examples/{name}.mojo", project)
        (project / "check.mojo").write_text(
            "".join(f"from {name} import main as {name}\n" for name in EXAMPLES)
            + "\ndef main() raises:\n" + "".join(f"    {name}()\n" for name in EXAMPLES)
        )
        subprocess.run(["pixi", "run", "--locked", "mojo", "run", "--Werror", "check.mojo"],
                       cwd=project, env=env, check=True)
        # Exercise the unoptimized constructors in a linked executable, as in
        # the library suite. Leave line information for any runtime diagnostic.
        example = "tutorial_groebner.mojo"
        shutil.copy2(ROOT / "docs/examples" / example, project)
        subprocess.run(["pixi", "run", "--locked", "mojo", "build", "--Werror",
                        "-O0", "-g1", "--num-threads", "2", example, "-o", "check_groebner"],
                       cwd=project, env=env, check=True)
        subprocess.run(["pixi", "run", "--locked", "./check_groebner"],
                       cwd=project, env=env, check=True)


if __name__ == "__main__":
    main()
