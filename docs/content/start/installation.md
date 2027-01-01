# Installation and first run

Poly Mojo 1.0.3 supports Linux (x86-64 and ARM64) and macOS on Apple silicon.
[Mojo Forge](https://prefix.dev/channels/mojo-forge/packages/poly_mojo)
provides one source package containing both `poly` and `polynomials`.
[Pixi](https://pixi.sh/) installs Mojo 1.3.0 and APN Mojo 1.0.3 with it.

## Install the package

In your project's `pixi.toml`, include these channels under `[workspace]`.

```toml
[workspace]
channels = ["https://conda.modular.com/max", "conda-forge", "https://forge.mojolang.org"]
```

Add the package from the project directory.

```sh
pixi add "poly_mojo==1.0.3"
```

Import either module directly. The installed package needs no `-I` flags.
If your system lacks a C compiler for linking standalone executables, run
`pixi add c-compiler` in the project. With the conda-forge compiler on
Linux, also select a sysroot that provides glibc 2.34 or newer. Use the
command for your architecture.

```sh
pixi add --platform linux-64 "sysroot_linux-64>=2.34"
pixi add --platform linux-aarch64 "sysroot_linux-aarch64>=2.34"
```

The development checkout includes the compiler and matching Linux sysroots
in its locked environment.

## Run a first example

Save the program from [your first polynomial](../tutorial/first-polynomial.md)
as `first.mojo` in your project and run it.

```sh
pixi run mojo run --Werror first.mojo
```

The program prints the value and slope at $x=3$.

```text
Value at 3: 64
Derivative at 3: 48
```

It computes $(x+1)^3$ and its derivative at $x=3$ using inferred integer coefficients.
Continue with [your first polynomial](../tutorial/first-polynomial.md) for a
walkthrough.

Import `poly` for coefficient arrays, public core types and functions from
`polynomials`, and numeric values such as `Rational` from `apn_mojo`. Use a
`main` entry point that allows errors to propagate, as the examples do.

## Build from a checkout

Install [Pixi](https://pixi.sh/), clone the repository, and build the
packages:

```sh
git clone https://github.com/Spellbound-Mojo/poly_mojo.git
cd poly_mojo
pixi install --locked
pixi run --locked build
pixi run --locked mojo run -I build docs/examples/tutorial_first.mojo
```

Run these commands from the checkout root, where `pixi.toml` lives.
`--locked` keeps the environment consistent with `pixi.lock`.

The build precompiles the locked APN Mojo sources from Mojo Forge and produces
`build/apn_mojo.mojoc`, `build/polynomials.mojoc`, and `build/poly.mojoc`.
Python and Pixi run the development tools. Polynomial arithmetic runs in Mojo.

To run your own program against the checkout, pass the build directory:

```sh
pixi run --locked mojo run -I build path/to/your_program.mojo
```

The `-I build` option makes all three compiled packages visible. For source-level
work on the library, use `-I src -I build`; source imports then use the local
library and the compiled apn_mojo dependency. Rebuild after changing the pinned
compiler or dependency version.

## Browse the documentation locally

```sh
pixi run --locked -e docs docs-serve
```

The separate `docs` environment supplies MkDocs and the rendering dependencies.
`pixi run --locked -e docs docs-check` builds the site and checks its links and
content inventory.
