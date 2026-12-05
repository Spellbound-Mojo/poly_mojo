"""Native Montgomery residue vectors for odd prime-field factorization.

A polynomial is a `List[UInt64]` of Montgomery residues, lowest degree first,
without trailing zeros; the zero polynomial is empty. Products accumulate exact
128-bit sums and reduce once per `_Field.batch` terms, so convolution and
matrix inner loops perform no division. Every operation charges the shared
budget in proportion to its coefficient work before doing it.
"""
from .errors import Budget, PolyError, PolyErrorKind, _allocation, _charge_size, _product, _sum
from ._fntt import _ftransform_length
from ._ntt import _modular_product, _float_primes_for, _float_kept, _float_accumulate, _float_sum_mod, _Tables, _forward, _inverse, _redc as _transform_redc, _montgomery_inverse, _shoup, _shoup_quotient, _reduce_2q, _power as _transform_power, _transform_length, _PRIMES, _ROOTS, _MAX_LOG
from std.memory import ArcPointer
from ._nmod_euclid import _Field as _EuclidField, _gcd_words
from ._word_simd import _sum_products

comptime _KARATSUBA = 128
"""Operand length at which products switch from schoolbook to Karatsuba;
SIMD schoolbook for primes below _SMALL wins up to _KARATSUBA_SMALL."""
comptime _KARATSUBA_SMALL = 1024
comptime _SMALL = UInt64(1) << 28
"""Primes below this bound keep products under 2^56, so 64-bit SIMD lanes
accumulate 256 of them exactly before a reduction."""
comptime _WIDE_PRIME = UInt64(1) << 59
"""Primes from this bound reduce long dot products once, from 192-bit sums."""
comptime _WIDE_DOT_SIMD = 128
"""Length from which wide-prime SIMD products amortize horizontal carry reduction."""
comptime _TINY = UInt64(1) << 24
"""Primes below this bound let the eight SIMD lanes of a dot product be summed before one reduction."""
comptime _TRANSFORM = 256
"""Shorter operand length at which products switch from Karatsuba to number-theoretic transforms."""
comptime _TRANSFORM_FEW = 128
"""The same, for primes above _SMALL whose coefficient sums fit two float primes (measured crossovers)."""
comptime _TRANSFORM_WIDE = 176
"""The same, for primes from 2^59, whose dot products reduce once per coefficient (measured crossover)."""


@fieldwise_init
struct _Field(ImplicitlyCopyable, Movable):
    var p: UInt64
    var neg_inverse: UInt64
    var r2: UInt64
    var one: UInt64
    var batch: Int
    var karatsuba: Int
    var wrap: UInt64
    """2^128 mod p, for reducing 192-bit sums."""


def _field(p: UInt64) raises PolyError -> _Field:
    if p < 3 or p % 2 == 0 or p >= UInt64(1) << 62:
        raise PolyError(PolyErrorKind.DOMAIN, "native residues require an odd prime below 2**62")
    var inverse = p
    for _ in range(5):
        inverse *= 2 - p * inverse
    var r = UInt64((UInt128(1) << 64) % UInt128(p))
    var r2 = UInt64((UInt128(r) * UInt128(r)) % UInt128(p))
    # batch * (p-1)^2 < p * 2^64 keeps every partial sum valid for REDC.
    var batch = Int(min(UInt64.max // p, UInt64(1) << 20))
    return _Field(p, 0 - inverse, r2, r, batch, _KARATSUBA_SMALL if p < _SMALL else _KARATSUBA, r2)


@always_inline
def _wide_mod(low: UInt128, carry: UInt64, p: UInt64, wrap: UInt64) -> UInt64:
    """(carry * 2^128 + low) mod p, given wrap = 2^128 mod p."""
    var r = UInt64(low % UInt128(p))
    if carry:
        r = UInt64((UInt128(r) + UInt128(carry) * UInt128(wrap)) % UInt128(p))
    return r


@always_inline
def _redc(t: UInt128, f: _Field) -> UInt64:
    var m = UInt64(t) * f.neg_inverse
    var u = UInt64((t + UInt128(m) * UInt128(f.p)) >> 64)
    return u - f.p if u >= f.p else u


@always_inline
def _mulm(a: UInt64, b: UInt64, f: _Field) -> UInt64:
    return _redc(UInt128(a) * UInt128(b), f)


@always_inline
def _addm(a: UInt64, b: UInt64, f: _Field) -> UInt64:
    var s = a + b
    return s - f.p if s >= f.p else s


@always_inline
def _subm(a: UInt64, b: UInt64, f: _Field) -> UInt64:
    return a - b if a >= b else a + f.p - b


@always_inline
def _negm(a: UInt64, f: _Field) -> UInt64:
    return f.p - a if a else 0


def _to(value: UInt64, f: _Field) -> UInt64:
    return _mulm(value % f.p, f.r2, f)


@always_inline
def _to_reduced(value: UInt64, f: _Field) -> UInt64:
    """The Montgomery form of a residue already below p."""
    return _mulm(value, f.r2, f)


def _from(value: UInt64, f: _Field) -> UInt64:
    return _redc(UInt128(value), f)


def _powm(a: UInt64, e: UInt64, f: _Field) -> UInt64:
    var result = f.one
    var base = a
    var n = e
    while n:
        if n & 1:
            result = _mulm(result, base, f)
        n >>= 1
        if n:
            base = _mulm(base, base, f)
    return result


def _invm(a: UInt64, f: _Field, mut budget: Budget) raises PolyError -> UInt64:
    if a == 0:
        raise PolyError(PolyErrorKind.DOMAIN, "inverse of zero")
    budget.charge(64)
    return _powm(a, f.p - 2, f)


def _trim(mut a: List[UInt64]):
    while len(a) and a[len(a) - 1] == 0:
        _ = a.pop()


def _dot[vectorized: Bool = True](a: Pointer[mut=False, UInt64, _], b: Pointer[mut=False, UInt64, _], n: Int, f: _Field) -> UInt64:
    """Return the Montgomery sum of a[i] * b[i] for i below n."""
    comptime if vectorized:
        if f.p >= _WIDE_PRIME and n >= _WIDE_DOT_SIMD:
            var parts = _sum_products(a, b, n)
            if n <= f.batch:
                return _redc(parts[0], f)
            return _redc(UInt128(_wide_mod(parts[0], parts[1], f.p, f.wrap)), f)
    var total = UInt64(0)
    var i = 0
    if f.p < _SMALL and n >= 16:
        var mask = SIMD[DType.uint64, 8](0xFFFFFFFF)
        while i + 8 <= n:
            var stop = min(n, i + 8 * 256)
            var acc = SIMD[DType.uint64, 8](0)
            while i + 8 <= stop:
                var x = a.unsafe_offset(i).unsafe_load[width=8]()
                var y = b.unsafe_offset(i).unsafe_load[width=8]()
                acc += (x & mask) * (y & mask)
                i += 8
            if f.p < _TINY:
                # Lanes hold at most 256 products below 2^48: their sum fits a word.
                total = _addm(total, _redc(UInt128(acc.reduce_add()), f), f)
            else:
                # Each lane is below 2^64, so the eight sum below 2^67 < p 2^64: one reduction.
                var wide = UInt128(0)
                comptime for lane in range(8):
                    wide += UInt128(acc[lane])
                total = _addm(total, _redc(wide, f), f)
    if n - i > f.batch:
        # Past one batch, a 192-bit sum reduced once beats a REDC per batch.
        var low = UInt128(0)
        var carry = UInt64(0)
        while i < n:
            var t = low + UInt128(a.unsafe_offset(i).unsafe_load()) * UInt128(b.unsafe_offset(i).unsafe_load())
            carry += UInt64(1) if t < low else UInt64(0)
            low = t
            i += 1
        return _addm(total, _redc(UInt128(_wide_mod(low, carry, f.p, f.wrap)), f), f)
    while i < n:
        var stop = min(n, i + f.batch)
        var acc = UInt128(0)
        for j in range(i, stop):
            acc += UInt128(a.unsafe_offset(j).unsafe_load()) * UInt128(b.unsafe_offset(j).unsafe_load())
        total = _addm(total, _redc(acc, f), f)
        i = stop
    return total


def _reversed(a: List[UInt64], n: Int, mut budget: Budget) raises PolyError -> List[UInt64]:
    """The first n coefficients of a, zero-padded, in reverse order."""
    _allocation[UInt64](n, budget)
    var result = List[UInt64](length=n, fill=0)
    for i in range(min(n, len(a))):
        result[n - 1 - i] = a[i]
    return result^


def _schoolbook(a: List[UInt64], b: List[UInt64], limit: Int, f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    """The product's coefficients below `limit`, trimmed."""
    var n = len(a)
    var m = len(b)
    if n == 0 or m == 0 or limit <= 0:
        return List[UInt64]()
    var size = min(n + m - 1, limit)
    _charge_size(_product(min(n, size), min(m, size)), budget)
    var reversed = _reversed(b, m, budget)
    _allocation[UInt64](size, budget)
    var result = List[UInt64](capacity=size)
    var pa = a.unsafe_ptr()
    var pb = reversed.unsafe_ptr()
    if a.unsafe_ptr() == b.unsafe_ptr() and n == m:
        # Squares pair a_i a_j with a_j a_i: half the terms, doubled.
        for k in range(size):
            var lo = max(0, k - m + 1)
            var hi = (k - 1) // 2
            var s = UInt64(0)
            if hi >= lo:
                s = _dot(pa.unsafe_offset(lo), pb.unsafe_offset(m - 1 - k + lo), hi - lo + 1, f)
                s = _addm(s, s, f)
            if k % 2 == 0:
                s = _addm(s, _mulm(a[k // 2], a[k // 2], f), f)
            result.append(s)
    else:
        for k in range(size):
            var lo = max(0, k - m + 1)
            var hi = min(k, n - 1)
            result.append(_dot(pa.unsafe_offset(lo), pb.unsafe_offset(m - 1 - k + lo), hi - lo + 1, f))
    _trim(result)
    return result^


def _range_terms(la: Int, lb: Int, lo: Int, hi: Int) -> Int:
    """The products a_i b_j with lo <= i + j < hi, for operands of lengths la and lb."""
    var terms = 0
    for i in range(min(la, hi)):
        terms += max(0, min(lb, hi - i) - max(0, lo - i))
    return terms


def _middle_schoolbook(a: List[UInt64], b: List[UInt64], lo: Int, hi: Int, f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    """Coefficients lo ..< hi of a * b, zero-padded to hi - lo, one dot product each."""
    var n = len(a)
    var m = len(b)
    _allocation[UInt64](hi - lo, budget)
    var result = List[UInt64](length=hi - lo, fill=0)
    if n == 0 or m == 0:
        return result^
    _charge_size(_range_terms(n, m, lo, hi) + 1, budget)
    var reversed = _reversed(b, m, budget)
    var pa = a.unsafe_ptr()
    var pb = reversed.unsafe_ptr()
    for k in range(lo, min(hi, n + m - 1)):
        var start = max(0, k - m + 1)
        var stop = min(k, n - 1)
        result[k - lo] = _dot(pa.unsafe_offset(start), pb.unsafe_offset(m - 1 - k + start), stop - start + 1, f)
    return result^


def _add(a: List[UInt64], b: List[UInt64], f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    var n = max(len(a), len(b))
    _allocation[UInt64](n, budget)
    var result = List[UInt64](capacity=n)
    for i in range(n):
        var x = a[i] if i < len(a) else UInt64(0)
        var y = b[i] if i < len(b) else UInt64(0)
        result.append(_addm(x, y, f))
    _trim(result)
    return result^


def _sub(a: List[UInt64], b: List[UInt64], f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    var n = max(len(a), len(b))
    _allocation[UInt64](n, budget)
    var result = List[UInt64](capacity=n)
    for i in range(n):
        var x = a[i] if i < len(a) else UInt64(0)
        var y = b[i] if i < len(b) else UInt64(0)
        result.append(_subm(x, y, f))
    _trim(result)
    return result^


def _slice(a: List[UInt64], lo: Int, hi: Int, mut budget: Budget) raises PolyError -> List[UInt64]:
    var stop = min(hi, len(a))
    var n = max(stop - lo, 0)
    _allocation[UInt64](n, budget)
    var result = List[UInt64](capacity=n)
    for i in range(lo, stop):
        result.append(a[i])
    _trim(result)
    return result^


def _accumulate(mut target: List[UInt64], source: List[UInt64], shift: Int, f: _Field):
    for i in range(len(source)):
        target[shift + i] = _addm(target[shift + i], source[i], f)


def _karatsuba(a: List[UInt64], b: List[UInt64], f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    var n = len(a)
    var m = len(b)
    if min(n, m) < f.karatsuba:
        return _schoolbook(a, b, n + m, f, budget)
    if 2 * min(n, m) <= max(n, m):
        # Unbalanced: multiply the shorter operand by consecutive blocks.
        var shorter = a.copy() if n <= m else b.copy()
        var longer = b.copy() if n <= m else a.copy()
        var s = len(shorter)
        _allocation[UInt64](n + m - 1, budget)
        var result = List[UInt64](length=n + m - 1, fill=0)
        var start = 0
        while start < len(longer):
            var block = _slice(longer, start, start + s, budget)
            _accumulate(result, _karatsuba(shorter, block, f, budget), start, f)
            start += s
        _trim(result)
        return result^
    var k = (max(n, m) + 1) // 2
    var a0 = _slice(a, 0, k, budget)
    var a1 = _slice(a, k, n, budget)
    var b0 = _slice(b, 0, k, budget)
    var b1 = _slice(b, k, m, budget)
    var low = _karatsuba(a0, b0, f, budget)
    var high = _karatsuba(a1, b1, f, budget)
    var middle = _karatsuba(_add(a0, a1, f, budget), _add(b0, b1, f, budget), f, budget)
    middle = _sub(_sub(middle, low, f, budget), high, f, budget)
    _allocation[UInt64](n + m - 1, budget)
    var result = List[UInt64](length=n + m - 1, fill=0)
    _accumulate(result, low, 0, f)
    _accumulate(result, middle, k, f)
    _accumulate(result, high, 2 * k, f)
    _trim(result)
    return result^


def _uses_transform(shorter: Int, p: UInt64) -> Bool:
    """Whether products with this shorter operand length run on transforms rather than Karatsuba."""
    var bits = 0
    while (UInt64(1) << UInt64(bits)) <= p - 1:
        bits += 1
    var magnitude = 0
    while (1 << magnitude) <= shorter:
        magnitude += 1
    if bits >= 60:
        return shorter >= _TRANSFORM_WIDE
    var few = p >= _SMALL and 2 * bits + magnitude <= 98
    return shorter >= (_TRANSFORM_FEW if few else _TRANSFORM)


def _mul(a: List[UInt64], b: List[UInt64], f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    if len(a) == 0 or len(b) == 0:
        return List[UInt64]()
    if _uses_transform(min(len(a), len(b)), f.p):
        # The convolution of Montgomery residues aR, bR is abR^2; one REDC per
        # coefficient returns it to Montgomery form.
        var square = a == b
        var c = _modular_product(a, b, len(a) + len(b) - 1, f.p, square, budget)
        for i in range(len(c)):
            c[i] = _redc(UInt128(c[i]), f)
        _trim(c)
        return c^
    return _karatsuba(a, b, f, budget)


def _mullow(a: List[UInt64], b: List[UInt64], limit: Int, f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    if min(len(a), len(b), limit) < 2 * f.karatsuba:
        return _schoolbook(a, b, limit, f, budget)
    var full = _mul(_slice(a, 0, limit, budget), _slice(b, 0, limit, budget), f, budget)
    return _slice(full, 0, limit, budget)


def _scale(a: List[UInt64], c: UInt64, f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    _allocation[UInt64](len(a), budget)
    var result = List[UInt64](capacity=len(a))
    for v in a:
        result.append(_mulm(v, c, f))
    _trim(result)
    return result^


def _monic(a: List[UInt64], f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    if len(a) == 0 or a[len(a) - 1] == f.one:
        return a.copy()
    return _scale(a, _invm(a[len(a) - 1], f, budget), f, budget)


def _divmod_classic(a: List[UInt64], b: List[UInt64], quotient: Bool, f: _Field, mut budget: Budget) raises PolyError -> Tuple[List[UInt64], List[UInt64]]:
    """Long division by any nonzero divisor; returns (quotient or empty, remainder)."""
    if len(b) == 0:
        raise PolyError(PolyErrorKind.DOMAIN, "division by the zero polynomial")
    var r = a.copy()
    var q = List[UInt64]()
    var n = len(b)
    if len(r) < n:
        return (q^, r^)
    _charge_size(_product(len(r) - n + 1, n), budget)
    var inverse = _invm(b[n - 1], f, budget)
    if quotient:
        q = List[UInt64](length=len(r) - n + 1, fill=0)
    var top = len(r) - 1
    while top >= n - 1:
        var c = r[top]
        if c:
            var factor = _mulm(c, inverse, f)
            var shift = top - n + 1
            if quotient:
                q[shift] = factor
            for i in range(n - 1):
                r[shift + i] = _subm(r[shift + i], _mulm(factor, b[i], f), f)
            r[top] = 0
        top -= 1
    _trim(r)
    return (q^, r^)


def _gcd(a: List[UInt64], b: List[UInt64], f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    """The monic gcd; zero only when both inputs are zero.

    Residues share the Montgomery form a 2^64 mod p of the word-size Euclidean
    kernels, which run the remainder sequence.
    """
    _allocation[UInt64](len(a) + len(b), budget)
    return _gcd_words(a.copy(), b.copy(), _EuclidField.of(f.p), budget)


comptime _SPECTRAL = 128
"""Modulus degree from which reductions, modular products and compositions
keep their fixed operands as transforms modulo one transform prime."""
comptime _SPECTRAL_SMALL = 64
"""The same, when the vectorized 32-bit transform prime holds the sums."""
comptime _SPECTRAL_BOUND = UInt128(1) << 61
"""Every transform prime exceeds 2^61: exact integer coefficients below it survive."""


def _spectral_from(f: _Field, terms: Int) -> Int:
    """The modulus degree from which fixed operands are kept as transforms: lower when the 32-bit transform prime holds the sums."""
    if UInt128(f.p - 1) * UInt128(f.p - 1) * UInt128(terms) < UInt128(_SMALL_Q):
        return _SPECTRAL_SMALL
    return _SPECTRAL


def _spectral_ok(f: _Field, terms: Int) -> Bool:
    """Whether sums of `terms` products of residues stay below every transform prime."""
    return UInt128(f.p - 1) * UInt128(f.p - 1) * UInt128(terms) < _SPECTRAL_BOUND


comptime _SMALL_Q = UInt64(998244353)
"""119 2^23 + 1, with primitive root 3: transforms of length up to 2^23 for
convolutions whose exact coefficients stay below it, with every product of
two values below 2q under q 2^32."""
comptime _SMALL_LOG = 23
comptime _SMALL_LANES = 8
comptime _SmallLane = SIMD[DType.uint64, _SMALL_LANES]


@always_inline
def _small_redc(t: UInt64, q: UInt64, negated_inverse: UInt64) -> UInt64:
    """t 2^-32 mod q in [0, 2q), for t < q 2^32."""
    var m = ((t & 0xFFFFFFFF) * negated_inverse) & 0xFFFFFFFF
    return (t + m * q) >> 32


@always_inline
def _small_redc_lanes(t: _SmallLane, q: _SmallLane, negated_inverse: _SmallLane) -> _SmallLane:
    var mask = _SmallLane(0xFFFFFFFF)
    var m = ((t & mask) * negated_inverse) & mask
    return (t + m * q) >> 32


struct _SmallTables(Movable):
    """Montgomery (2^32) twiddles modulo _SMALL_Q: entry m + j holds w_2m^j (forward) or w_2m^-j (inverse)."""
    var forward: List[UInt64]
    var inverse: List[UInt64]
    var negated_inverse: UInt64
    var one: UInt64

    def __init__(out self, n: Int):
        var q = _SMALL_Q
        var inverse = q
        for _ in range(5):
            inverse = inverse * (2 - q * inverse)
        self.negated_inverse = (UInt64(0) - inverse) & 0xFFFFFFFF
        self.one = (UInt64(1) << 32) % q
        self.forward = List[UInt64](length=max(n, 1), fill=0)
        self.inverse = List[UInt64](length=max(n, 1), fill=0)
        if n < 2:
            return
        var half = n // 2
        var w = _plain_power(3, (q - 1) // UInt64(n), q)
        var x = UInt64(1)
        for j in range(half):
            self.forward[half + j] = (x << 32) % q
            x = (x * w) % q
        self.inverse[half] = self.one
        for j in range(1, half):
            self.inverse[half + j] = q - self.forward[n - j]
        var m = half // 2
        var stride = 2
        while m >= 1:
            for j in range(m):
                self.forward[m + j] = self.forward[half + j * stride]
                self.inverse[m + j] = self.inverse[half + j * stride]
            m //= 2
            stride *= 2


def _powm_plain(a: UInt64, e: UInt64, p: UInt64) -> UInt64:
    """a^e mod p for any p below 2^63."""
    var result = UInt128(1)
    var base = UInt128(a % p)
    var n = e
    while n:
        if n & 1:
            result = (result * base) % UInt128(p)
        base = (base * base) % UInt128(p)
        n >>= 1
    return UInt64(result)


def _plain_power(a: UInt64, e: UInt64, q: UInt64) -> UInt64:
    """a^e mod q for q below 2^32."""
    var result = UInt64(1)
    var base = a % q
    var n = e
    while n:
        if n & 1:
            result = (result * base) % q
        base = (base * base) % q
        n >>= 1
    return result


@always_inline
def _forward_stage[W: Int](pa: Pointer[mut=True, UInt64, _], pw: Pointer[mut=False, UInt64, _], n: Int, m: Int, negated_inverse: UInt64):
    """One decimation-in-frequency stage of half-length m >= W, W lanes at a time."""
    comptime Lane = SIMD[DType.uint64, W]
    var q = Lane(_SMALL_Q)
    var q2 = Lane(2 * _SMALL_Q)
    var mask = Lane(0xFFFFFFFF)
    var ni = Lane(negated_inverse)
    var start = 0
    while start < n:
        var j = 0
        while j < m:
            var u = pa.unsafe_offset(start + j).unsafe_load[width=W]()
            var v = pa.unsafe_offset(start + j + m).unsafe_load[width=W]()
            var w = pw.unsafe_offset(m + j).unsafe_load[width=W]()
            var x = u + v
            var t = (u - v + q2) * w
            var r = ((t & mask) * ni) & mask
            pa.unsafe_offset(start + j).unsafe_store[width=W](x.ge(q2).select(x - q2, x))
            pa.unsafe_offset(start + j + m).unsafe_store[width=W]((t + r * q) >> 32)
            j += W
        start += 2 * m


@always_inline
def _inverse_stage[W: Int](pa: Pointer[mut=True, UInt64, _], pw: Pointer[mut=False, UInt64, _], n: Int, m: Int, negated_inverse: UInt64):
    """One decimation-in-time stage of half-length m >= W, W lanes at a time."""
    comptime Lane = SIMD[DType.uint64, W]
    var q = Lane(_SMALL_Q)
    var q2 = Lane(2 * _SMALL_Q)
    var mask = Lane(0xFFFFFFFF)
    var ni = Lane(negated_inverse)
    var start = 0
    while start < n:
        var j = 0
        while j < m:
            var u = pa.unsafe_offset(start + j).unsafe_load[width=W]()
            var product = pa.unsafe_offset(start + j + m).unsafe_load[width=W]() * pw.unsafe_offset(m + j).unsafe_load[width=W]()
            var r = ((product & mask) * ni) & mask
            var t = (product + r * q) >> 32
            var x = u + t
            var y = u - t + q2
            pa.unsafe_offset(start + j).unsafe_store[width=W](x.ge(q2).select(x - q2, x))
            pa.unsafe_offset(start + j + m).unsafe_store[width=W](y.ge(q2).select(y - q2, y))
            j += W
        start += 2 * m


def _small_forward(mut a: List[UInt64], tables: _SmallTables):
    """Decimation in frequency modulo _SMALL_Q; values below 2q in and out, bit-reversed output.

    Stages of half-length 4 and 2 use four- and two-lane vectors.
    """
    var n = len(a)
    var pa = a.unsafe_ptr()
    var pw = tables.forward.unsafe_ptr()
    var m = n // 2
    while m >= 1:
        if m >= _SMALL_LANES:
            _forward_stage[_SMALL_LANES](pa, pw, n, m, tables.negated_inverse)
        elif m == 4:
            _forward_stage[4](pa, pw, n, m, tables.negated_inverse)
        elif m == 2:
            _forward_stage[2](pa, pw, n, m, tables.negated_inverse)
        else:
            _forward_stage[1](pa, pw, n, m, tables.negated_inverse)
        m //= 2


def _small_inverse(mut a: List[UInt64], tables: _SmallTables):
    """Decimation in time modulo _SMALL_Q without the 1/n factor; values below 2q in and out, bit-reversed input."""
    var n = len(a)
    var pa = a.unsafe_ptr()
    var pw = tables.inverse.unsafe_ptr()
    var m = 1
    while m < n:
        if m >= _SMALL_LANES:
            _inverse_stage[_SMALL_LANES](pa, pw, n, m, tables.negated_inverse)
        elif m == 4:
            _inverse_stage[4](pa, pw, n, m, tables.negated_inverse)
        elif m == 2:
            _inverse_stage[2](pa, pw, n, m, tables.negated_inverse)
        else:
            _inverse_stage[1](pa, pw, n, m, tables.negated_inverse)
        m *= 2


struct _Spectral(Movable):
    """Cyclic convolutions of length n of Montgomery residues whose exact
    integer convolutions stay below the transform prime: _SMALL_Q, with
    vectorized 32-bit butterflies, when the caller's sums fit it, else the
    first 62-bit transform prime.

    Transforms hold values below 2q; pointwise products use the transform
    prime's Montgomery reduction, whose factor is folded, with 1/n, into the
    scale of the inverse; the exact result v then leaves through one
    reduction modulo p, which turns a R^2 into a R.
    """
    var n: Int
    var small: Bool
    var q: UInt64
    var q_inverse: UInt64
    var scale: UInt64
    var scale_quotient: UInt64
    var tables: _Tables
    var small_tables: _SmallTables
    var field: _Field
    var barrett: UInt64
    """floor(2^32 / p), for the small transforms' outputs."""
    var unscale: UInt64
    """2^-64 mod p, for the same."""

    def __init__(out self, n: Int, field: _Field, terms: Int, mut budget: Budget) raises PolyError:
        """Length n, for sums of at most `terms` products of residues below p."""
        var primes = materialize[_PRIMES]()
        var roots = materialize[_ROOTS]()
        _charge_size(_product(4, n), budget)
        _allocation[UInt64](_product(4, n), budget)
        self.n = n
        self.field = field
        self.barrett = (UInt64(1) << 32) // field.p
        var r64 = UInt64((UInt128(1) << 64) % UInt128(field.p))
        self.unscale = UInt64(_powm_plain(r64, field.p - 2, field.p))
        self.small = n <= (1 << _SMALL_LOG) and UInt128(field.p - 1) * UInt128(field.p - 1) * UInt128(terms) < UInt128(_SMALL_Q)
        if self.small:
            self.q = _SMALL_Q
            self.q_inverse = 0
            self.small_tables = _SmallTables(n)
            self.tables = _Tables(primes[0], roots[0], 1)
            # x n 2^-32 back to x: multiply by 2^32 / n through one more reduction.
            var target = ((UInt64(1) << 32) % _SMALL_Q) * _plain_power(UInt64(n) % _SMALL_Q, _SMALL_Q - 2, _SMALL_Q) % _SMALL_Q
            self.scale = (target << 32) % _SMALL_Q
            self.scale_quotient = 0
        else:
            self.q = primes[0]
            self.q_inverse = _montgomery_inverse(self.q)
            var r = UInt64(((UInt128(1) << 64) % UInt128(self.q)))
            self.scale = UInt64((UInt128(r) * UInt128(_transform_power(UInt64(n) % self.q, self.q - 2, self.q))) % UInt128(self.q))
            self.scale_quotient = _shoup_quotient(self.scale, self.q)
            self.tables = _Tables(self.q, roots[0], n)
            self.small_tables = _SmallTables(1)

    def _small_back(self, x: List[UInt64], lo: Int, hi: Int) -> List[UInt64]:
        """Scaled outputs modulo _SMALL_Q to Montgomery residues modulo p < 2^15, eight lanes at a time.

        The exact value v < 2^30 goes to v mod p and then to v 2^-64 mod p by
        a product with 2^-64 mod p below 2^30, each by a 32-bit Barrett step.
        """
        comptime W = _SMALL_LANES
        var out = List[UInt64](length=hi - lo, fill=0)
        var px = x.unsafe_ptr()
        var po = out.unsafe_ptr()
        var q = SIMD[DType.uint64, W](self.q)
        var ni = SIMD[DType.uint64, W](self.small_tables.negated_inverse)
        var scale = SIMD[DType.uint64, W](self.scale)
        var p = SIMD[DType.uint64, W](self.field.p)
        var m = SIMD[DType.uint64, W](self.barrett)
        var c = SIMD[DType.uint64, W](self.unscale)
        var i = lo
        while i < hi:
            var width = min(W, hi - i)
            var v = SIMD[DType.uint64, W](0)
            if width == W:
                v = px.unsafe_offset(i).unsafe_load[width=W]()
            else:
                for k in range(width):
                    v[k] = px.unsafe_offset(i + k).unsafe_load()
            var t = _small_redc_lanes(v * scale, q, ni)
            t = t.ge(q).select(t - q, t)
            var r = _barrett_lanes[W](_barrett_lanes[W](t, p, m) * c, p, m)
            if width == W:
                po.unsafe_offset(i - lo).unsafe_store[width=W](r)
            else:
                for k in range(width):
                    po.unsafe_offset(i - lo + k).unsafe_store(r[k])
            i += W
        _trim(out)
        return out^

    def exact(self, terms: Int) -> Bool:
        """Whether sums of `terms` products of residues below p stay below the transform prime."""
        var bound = UInt128(_SMALL_Q) if self.small else _SPECTRAL_BOUND
        return UInt128(self.field.p - 1) * UInt128(self.field.p - 1) * UInt128(terms) < bound

    @always_inline
    def _reduce(self, a: UInt64, b: UInt64) -> UInt64:
        if self.small:
            return _small_redc(a * b, self.q, self.small_tables.negated_inverse)
        return _transform_redc(a, b, self.q, self.q_inverse)

    def forward(self, values: List[UInt64], mut budget: Budget) raises PolyError -> List[UInt64]:
        """The transform of at most n residues below p."""
        _charge_size(_product(self.n, _log2(self.n) + 1), budget)
        _allocation[UInt64](self.n, budget)
        var x = List[UInt64](length=self.n, fill=0)
        for i in range(min(len(values), self.n)):
            x.unsafe_get(i) = values[i]
        if self.small:
            _small_forward(x, self.small_tables)
        else:
            _forward(x, self.tables, self.q)
        return x^

    def accumulate(self, mut total: List[UInt64], a: List[UInt64], b: List[UInt64]):
        """total += a b pointwise, everything below 2q."""
        var q2 = 2 * self.q
        for i in range(self.n):
            var s = total.unsafe_get(i) + self._reduce(a.unsafe_get(i), b.unsafe_get(i))
            total.unsafe_get(i) = s - q2 if s >= q2 else s

    def product(self, a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
        var x = List[UInt64](length=self.n, fill=0)
        for i in range(self.n):
            x.unsafe_get(i) = self._reduce(a.unsafe_get(i), b.unsafe_get(i))
        return x^

    def sum(self, a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
        """a + b pointwise, below 2q from inputs below 2q."""
        var q2 = 2 * self.q
        var x = List[UInt64](length=self.n, fill=0)
        for i in range(self.n):
            var t = a.unsafe_get(i) + b.unsafe_get(i)
            x.unsafe_get(i) = t - q2 if t >= q2 else t
        return x^

    def back(self, var x: List[UInt64], lo: Int, hi: Int, mut budget: Budget) raises PolyError -> List[UInt64]:
        """Coefficients lo ..< hi of the convolution whose pointwise products x holds, as Montgomery residues, trimmed."""
        _charge_size(_product(self.n, _log2(self.n) + 1), budget)
        if self.small:
            _small_inverse(x, self.small_tables)
        else:
            _inverse(x, self.tables, self.q)
        _allocation[UInt64](hi - lo, budget)
        if self.small:
            return self._small_back(x, lo, hi)
        var out = List[UInt64](capacity=hi - lo)
        for i in range(lo, hi):
            var v: UInt64
            if self.small:
                v = _small_redc(x.unsafe_get(i) * self.scale, self.q, self.small_tables.negated_inverse)
                v = v - self.q if v >= self.q else v
            else:
                v = _reduce_2q(_shoup(x.unsafe_get(i), self.scale, self.scale_quotient, self.q), self.q)
            out.append(_redc(UInt128(v), self.field))
        _trim(out)
        return out^


@always_inline
def _barrett_lanes[W: Int](v: SIMD[DType.uint64, W], p: SIMD[DType.uint64, W], m: SIMD[DType.uint64, W]) -> SIMD[DType.uint64, W]:
    """v mod p for v < 2^30 and m = floor(2^32 / p): the quotient estimate is at most one short."""
    var r = v - ((v * m) >> 32) * p
    return r.ge(p).select(r - p, r)


def _log2(n: Int) -> Int:
    var log = 0
    while (1 << log) < n:
        log += 1
    return log


@fieldwise_init
struct _ModulusSpectra(Movable):
    """The transforms of a modulus f and of its reversed inverse, at length 2 deg f or more."""
    var spectral: _Spectral
    var f: List[UInt64]
    var inverse: List[UInt64]


@fieldwise_init
struct _Modulus(Copyable, Movable):
    """A monic modulus with the reversed inverse used for division by products."""
    var f: List[UInt64]
    var inverse: List[UInt64]
    var spectra: Optional[ArcPointer[_ModulusSpectra]]


def _modulus(f: List[UInt64], field: _Field, mut budget: Budget) raises PolyError -> _Modulus:
    if len(f) == 0 or f[len(f) - 1] != field.one:
        raise PolyError(PolyErrorKind.DOMAIN, "native modulus must be monic")
    var n = len(f) - 1
    # Power series inverse g of rev(f) to precision n by the triangular
    # recurrence g_k = -sum_{i=1..k} rev_i g_(k-i). The buffer holds g reversed,
    # so each step is one contiguous dot product.
    var reversed = _reversed(f, n + 1, budget)
    _charge_size(_product(n, n) // 2 + 1, budget)
    _allocation[UInt64](max(n, 1), budget)
    var buffer = List[UInt64](length=max(n, 1), fill=0)
    buffer[len(buffer) - 1] = field.one
    for k in range(1, n):
        var s = _dot(reversed.unsafe_ptr().unsafe_offset(1), buffer.unsafe_ptr().unsafe_offset(n - k), k, field)
        buffer[n - 1 - k] = _negm(s, field)
    var g = _reversed(buffer, len(buffer), budget)
    _trim(g)
    var spectra = Optional[ArcPointer[_ModulusSpectra]](None)
    if n >= _spectral_from(field, 2 * n + 2) and _spectral_ok(field, n + 1):
        # Distinct-degree interval factors have entries below 2p: 2n + 2 terms.
        var spectral = _Spectral(_transform_length(2 * n), field, 2 * n + 2, budget)
        var tf = spectral.forward(f, budget)
        var tg = spectral.forward(g, budget)
        spectra = ArcPointer(_ModulusSpectra(spectral^, tf^, tg^))
    return _Modulus(f.copy(), g^, spectra^)


def _rem(a: List[UInt64], m: _Modulus, field: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    """Reduce a polynomial of length at most 2*deg(f) - 1 modulo f."""
    var n = len(m.f) - 1
    if len(a) <= n:
        return a.copy()
    if len(a) > 2 * n:
        return _divmod_classic(a, m.f, False, field, budget)[1].copy()
    var size = len(a)
    var length = size - n
    if m.spectra:
        # rev(q) = rev(a) g mod x^length and r = a - q f mod x^n, with the
        # transforms of g and f kept; neither product wraps at length >= 2n.
        ref spectra = m.spectra.value()[]
        var top = _reversed(a, size, budget)
        top.resize(length, 0)
        var rq = spectra.spectral.back(spectra.spectral.product(spectra.spectral.forward(top, budget), spectra.inverse), 0, length, budget)
        var q = _reversed(rq, length, budget)
        _trim(q)
        var qf = spectra.spectral.back(spectra.spectral.product(spectra.spectral.forward(q, budget), spectra.f), 0, n, budget)
        return _sub(_slice(a, 0, n, budget), qf, field, budget)
    if n < 8 * field.karatsuba:
        # rev(q) = rev(a) * g mod x^length, and r = a - q * f mod x^n. With
        # q_i = rq_(length-1-i), both sums are forward dot products, so no
        # operand is reversed.
        _charge_size(_product(length, n) + 1, budget)
        _allocation[UInt64](_sum(length, n), budget)
        var rq = List[UInt64](capacity=length)
        var pa = a.unsafe_ptr()
        var pg = m.inverse.unsafe_ptr()
        for k in range(length):
            var count = min(k + 1, len(m.inverse))
            rq.append(_dot(pa.unsafe_offset(size - 1 - k), pg, count, field))
        var result = List[UInt64](capacity=n)
        var pq = rq.unsafe_ptr()
        var pf = m.f.unsafe_ptr()
        for k in range(n):
            var t0 = max(0, length - 1 - k)
            var product = _dot(pq.unsafe_offset(t0), pf.unsafe_offset(t0 + k - length + 1), length - t0, field)
            result.append(_subm(a[k], product, field))
        _trim(result)
        return result^
    # rev(q) = rev(a) * rev(f)^(-1) mod x^length.
    var ra = _reversed(a, len(a), budget)
    var rq = _mullow(ra, m.inverse, length, field, budget)
    var q = _reversed(rq, length, budget)
    _trim(q)
    var qf = _mullow(q, m.f, n, field, budget)
    var low = _slice(a, 0, n, budget)
    return _sub(low, qf, field, budget)


def _mulmod(a: List[UInt64], b: List[UInt64], m: _Modulus, field: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    var n = len(m.f) - 1
    if m.spectra and len(a) <= n and len(b) <= n and len(a) and len(b):
        ref spectral = m.spectra.value()[].spectral
        var product = spectral.back(spectral.product(spectral.forward(a, budget), spectral.forward(b, budget)), 0, len(a) + len(b) - 1, budget)
        return _rem(product, m, field, budget)
    return _rem(_mul(a, b, field, budget), m, field, budget)


def _powmod(a: List[UInt64], e: UInt64, m: _Modulus, field: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    var result: List[UInt64] = [field.one]
    if len(m.f) == 1:
        return List[UInt64]()
    var base = _rem(a, m, field, budget)
    var n = e
    while n:
        budget.charge(1)
        if n & 1:
            result = _mulmod(result, base, m, field, budget)
        n >>= 1
        if n:
            base = _mulmod(base, base, m, field, budget)
    return result^


@fieldwise_init
struct _Composer(Copyable, Movable):
    """Brent–Kung powers of h modulo f: h^i for i below `block`, stored
    transposed for dot products, and the giant powers h^(j*block), also as
    transforms when their products can be summed in one transform prime."""
    var block: Int
    var columns: List[List[UInt64]]
    var giants: List[List[UInt64]]
    var spectra: Optional[ArcPointer[_ComposerSpectra]]
    var floats: Optional[ArcPointer[_ComposerFloats]]


@fieldwise_init
struct _ComposerFloats(Movable):
    """The giant powers as transforms modulo the first float primes, when no
    single transform prime holds a composition's sums: giants[j][t] is
    h^(j*block) modulo float prime t."""
    var giants: List[List[List[Float64]]]


@fieldwise_init
struct _ComposerSpectra(Movable):
    var spectral: _Spectral
    var giants: List[List[UInt64]]


def _composer(h: List[UInt64], m: _Modulus, field: _Field, mut budget: Budget) raises PolyError -> _Composer:
    var n = len(m.f) - 1
    var block = 1
    while block * block < n:
        block += 1
    # powers[i] = h^i mod f for i <= block.
    _allocation[List[UInt64]](block + 1, budget)
    var powers = List[List[UInt64]](capacity=block + 1)
    powers.append([field.one])
    for i in range(1, block + 1):
        powers.append(_mulmod(powers[i - 1], h, m, field, budget))
    _allocation[UInt64](_product(n, block), budget)
    var columns = List[List[UInt64]](capacity=n)
    for c in range(n):
        var column = List[UInt64](capacity=block)
        for i in range(block):
            column.append(powers[i][c] if c < len(powers[i]) else UInt64(0))
        columns.append(column^)
    var blocks = (n + block - 1) // block
    _allocation[List[UInt64]](blocks, budget)
    var giants = List[List[UInt64]](capacity=blocks)
    giants.append([field.one])
    for j in range(1, blocks):
        giants.append(_mulmod(giants[j - 1], powers[block], m, field, budget))
    var spectra = Optional[ArcPointer[_ComposerSpectra]](None)
    # A composition sums `blocks` products of at most n terms each.
    if n >= _spectral_from(field, _product(blocks, n)) and _spectral_ok(field, _product(blocks, n)):
        var spectral = _Spectral(_transform_length(2 * n), field, _product(blocks, n), budget)
        var transforms = List[List[UInt64]](capacity=blocks)
        for j in range(blocks):
            transforms.append(spectral.forward(giants[j], budget))
        spectra = ArcPointer(_ComposerSpectra(spectral^, transforms^))
    var floats = Optional[ArcPointer[_ComposerFloats]](None)
    if not spectra and blocks > 1 and _uses_transform(n, field.p) and field.p < UInt64(1) << 48:
        var k = _float_primes_for(field.p, _product(blocks, n))
        if k > 0:
            var length = _ftransform_length(2 * n - 1)
            _charge_size(_product(_product(blocks, k), length), budget)
            var kept = List[List[List[Float64]]](capacity=blocks)
            for j in range(blocks):
                kept.append(_float_kept(giants[j], k, length))
            floats = ArcPointer(_ComposerFloats(kept^))
    return _Composer(block, columns^, giants^, spectra^, floats^)


def _compose(g: List[UInt64], c: _Composer, m: _Modulus, field: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    """g(h) mod f for the h prepared in c; g has degree below deg(f)."""
    var n = len(m.f) - 1
    if len(g) == 0:
        return List[UInt64]()
    if len(g) > n:
        return _compose(_rem(g, m, field, budget), c, m, field, budget)
    var blocks = (len(g) + c.block - 1) // c.block
    _charge_size(_product(n, len(g)), budget)
    if c.spectra:
        # Sum G_j(h) h^(j block) over the kept transforms of the giants; one
        # inverse transform and one reduction follow.
        ref spectra = c.spectra.value()[]
        var sum = List[UInt64](length=spectra.spectral.n, fill=0)
        for j in range(blocks):
            var start = j * c.block
            var stop = min(len(g), start + c.block)
            var piece = List[UInt64](capacity=n)
            var gp = g.unsafe_ptr().unsafe_offset(start)
            for k in range(n):
                piece.append(_dot(gp, c.columns[k].unsafe_ptr(), stop - start, field))
            _trim(piece)
            if len(piece):
                spectra.spectral.accumulate(sum, spectra.spectral.forward(piece, budget), spectra.giants[j])
        return _rem(spectra.spectral.back(sum^, 0, 2 * n - 1, budget), m, field, budget)
    if c.floats:
        # The same sum against the giants' kept transforms modulo float
        # primes: one inverse transform per prime, then Garner's CRT. Each
        # convolution of Montgomery residues takes one REDC, as _mul's do.
        ref kept = c.floats.value()[].giants
        var length = len(kept[0][0])
        _allocation[Float64](_product(len(kept[0]), length), budget)
        var sums = List[List[Float64]](length=len(kept[0]), fill=List[Float64](length=length, fill=0))
        var nonzero = False
        for j in range(blocks):
            var start = j * c.block
            var stop = min(len(g), start + c.block)
            var piece = List[UInt64](capacity=n)
            var gp = g.unsafe_ptr().unsafe_offset(start)
            for k in range(n):
                piece.append(_dot(gp, c.columns[k].unsafe_ptr(), stop - start, field))
            _trim(piece)
            if len(piece):
                _float_accumulate(sums, piece, kept[j], budget)
                nonzero = True
        if not nonzero:
            return List[UInt64]()
        var summed = _float_sum_mod(sums^, 2 * n - 1, field.p, budget)
        for i in range(len(summed)):
            summed[i] = _redc(UInt128(summed[i]), field)
        _trim(summed)
        return _rem(summed, m, field, budget)
    # Sum the unreduced products G_j(h) * h^(j*block); one reduction follows.
    _allocation[UInt64](2 * n, budget)
    var total = List[UInt64](length=max(2 * n - 1, 1), fill=0)
    for j in range(blocks):
        var start = j * c.block
        var stop = min(len(g), start + c.block)
        var piece = List[UInt64](capacity=n)
        var gp = g.unsafe_ptr().unsafe_offset(start)
        for k in range(n):
            piece.append(_dot(gp, c.columns[k].unsafe_ptr(), stop - start, field))
        _trim(piece)
        if j == 0:
            _accumulate(total, piece, 0, field)
        else:
            _accumulate(total, _mul(piece, c.giants[j], field, budget), 0, field)
    _trim(total)
    return _rem(total, m, field, budget)


def _derivative(a: List[UInt64], f: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    var n = max(len(a) - 1, 0)
    _allocation[UInt64](n, budget)
    var result = List[UInt64](capacity=n)
    for i in range(1, len(a)):
        result.append(_mulm(a[i], _to(UInt64(i), f), f))
    _trim(result)
    return result^


def _x(field: _Field) -> List[UInt64]:
    return [UInt64(0), field.one]


def _cost_bits(e: UInt64) -> Int:
    """Products used by square-and-multiply for the exponent e."""
    var bits = 0
    var ones = 0
    var n = e
    while n:
        bits += 1
        ones += Int(n & 1)
        n >>= 1
    return bits + ones - 1


def _prefer_powering(n: Int, exponent_products: Int) -> Bool:
    """Whether raising to p by squaring beats Brent–Kung composition at degree n.

    A Karatsuba product modulo f costs about 3 n^1.58 coefficient operations;
    a composition about n^2 plus sqrt(n) such products. The estimate depends
    only on sizes, never on timings.
    """
    var product = 3.0 * Float64(n) ** 1.585 + 1.0
    var root = Float64(n) ** 0.5
    return Float64(exponent_products) * product <= Float64(n) * Float64(n) + root * product


@fieldwise_init
struct _Frobenius(Movable):
    """Raises residues to the p-th power modulo one monic modulus."""
    var modulus: _Modulus
    var composer: Optional[_Composer]


def _frobenius(xp: List[UInt64], m: _Modulus, field: _Field, mut budget: Budget) raises PolyError -> _Frobenius:
    var n = len(m.f) - 1
    if _prefer_powering(n, _cost_bits(field.p)):
        return _Frobenius(m.copy(), None)
    return _Frobenius(m.copy(), _composer(xp, m, field, budget))


def _apply(g: List[UInt64], frobenius: _Frobenius, field: _Field, mut budget: Budget) raises PolyError -> List[UInt64]:
    if frobenius.composer:
        return _compose(g, frobenius.composer.value(), frobenius.modulus, field, budget)
    return _powmod(g, field.p, frobenius.modulus, field, budget)


struct _Random(Movable):
    var state: UInt64

    def __init__(out self, seed: UInt64):
        self.state = seed

    def next(mut self, mut budget: Budget) raises PolyError -> UInt64:
        budget.charge(1)
        self.state += 0x9E3779B97F4A7C15
        var z = self.state
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
        z = (z ^ (z >> 27)) * 0x94D049BB133111EB
        return z ^ (z >> 31)


def _equal_degree(g: List[UInt64], degree: Int, xp: List[UInt64], field: _Field, mut rng: _Random, mut factors: List[List[UInt64]], mut budget: Budget) raises PolyError:
    """Split a product of distinct monic irreducibles of one degree (odd p)."""
    var n = len(g) - 1
    if n == degree:
        _allocation[List[UInt64]](1, budget)
        factors.append(g.copy())
        return
    var m = _modulus(g, field, budget)
    var frobenius: Optional[_Frobenius] = None
    if degree > 1:
        frobenius = _frobenius(_rem(xp, m, field, budget), m, field, budget)
    var words = n <= _WORDS_EDF and _lazy_words(n, field.p)
    var powers = List[List[UInt64]]()
    var acc = List[UInt64]()
    var product = List[UInt64]()
    if words:
        _charge_size(_product(_product(n, n), 2 * _cost_bits(field.p) + 2 * degree + 1) + 1, budget)
        _allocation[UInt64](_product(n + 4, n), budget)
        powers = _fold_powers(g, n, field)
        acc.resize(2 * n - 1, 0)
        product.resize(n, 0)
    var pieces: List[List[UInt64]] = [g.copy()]
    var done = 0
    var half = (field.p - 1) // 2
    while done < len(pieces):
        budget.charge(1)
        _allocation[UInt64](n, budget)
        var a = List[UInt64](capacity=n)
        for _ in range(n):
            a.append(_to(rng.next(budget) % field.p, field))
        _trim(a)
        if len(a) == 0:
            continue
        # b = a^((p^d - 1)/2) = power * frob(power * frob(...)), power = a^((p-1)/2).
        var power = _powmod_words(a, half, g, powers, field) if words else _powmod(a, half, m, field, budget)
        var b = power.copy()
        for _ in range(1, degree):
            budget.charge(1)
            var image = _apply(b, frobenius.value(), field, budget)
            if words:
                _mul_words(_padded(image, n), _padded(power, n), n, powers, acc, product, field)
                b = product.copy()
                _trim(b)
            else:
                b = _mulmod(image, power, m, field, budget)
        b = _sub(b, [field.one], field, budget)
        var next = List[List[UInt64]]()
        done = 0
        for piece in pieces:
            budget.charge(1)
            if len(piece) - 1 == degree:
                next.append(piece.copy())
                done += 1
                continue
            # gcd(piece, b) = gcd(piece, b mod piece); the Euclidean kernel reduces first.
            var divisor = _gcd(piece, b, field, budget)
            if len(divisor) > 1 and len(divisor) < len(piece):
                var other = _divmod_classic(piece, divisor, True, field, budget)[0].copy()
                done += Int(len(divisor) - 1 == degree) + Int(len(other) - 1 == degree)
                next.append(divisor^)
                next.append(other^)
            else:
                next.append(piece.copy())
        pieces = next^
    for piece in pieces:
        _allocation[List[UInt64]](1, budget)
        factors.append(piece.copy())


def _distinct_degree(f: List[UInt64], field: _Field, seed: UInt64, mut budget: Budget) raises PolyError -> List[List[UInt64]]:
    """Factor a monic squarefree polynomial by baby-step giant-step distinct-degree
    factorization (Kaltofen–Shoup) and Cantor–Zassenhaus equal-degree splitting.
    """
    var factors = List[List[UInt64]]()
    var pattern = _DegreePattern()
    _distinct_degree_core(f, field, seed, True, factors, pattern, budget)
    return factors^


struct _DegreePattern(Movable):
    """Distinct-degree parts of a monic squarefree polynomial before equal-degree splitting.

    parts[i] is the product of the irreducible factors of degree
    part_degrees[i]; `degrees` lists every factor degree; `xp` is x^p modulo
    the polynomial, as equal-degree splitting needs it.
    """
    var parts: List[List[UInt64]]
    var part_degrees: List[Int]
    var degrees: List[Int]
    var xp: List[UInt64]

    def __init__(out self):
        self.parts = List[List[UInt64]]()
        self.part_degrees = List[Int]()
        self.degrees = List[Int]()
        self.xp = List[UInt64]()


def _degree_pattern(f: List[UInt64], field: _Field, mut budget: Budget) raises PolyError -> _DegreePattern:
    """The factor degrees of a monic squarefree polynomial from distinct-degree factorization, keeping the parts for a later split."""
    var factors = List[List[UInt64]]()
    var pattern = _DegreePattern()
    _distinct_degree_core(f, field, 0, False, factors, pattern, budget)
    return pattern^


def _split_pattern(pattern: _DegreePattern, field: _Field, seed: UInt64, mut budget: Budget) raises PolyError -> List[List[UInt64]]:
    """The irreducible factors from a degree pattern's parts, by equal-degree splitting."""
    var rng = _Random(seed)
    var factors = List[List[UInt64]]()
    for i in range(len(pattern.parts)):
        budget.charge(1)
        if len(pattern.parts[i]) - 1 == pattern.part_degrees[i]:
            factors.append(pattern.parts[i].copy())
        else:
            _equal_degree(pattern.parts[i], pattern.part_degrees[i], pattern.xp, field, rng, factors, budget)
    return factors^


comptime _SMALL_DDF = 16
"""Degrees up to which distinct-degree factorization uses a Frobenius matrix and fixed buffers."""
comptime _SMALL_WORDS_DDF = 128
"""Degrees up to which the Frobenius-matrix path runs when its products fit word accumulators."""
comptime _WORDS_EDF = 64
"""Degrees up to which equal-degree splitting powers on word accumulators."""


def _reduce_fixed(mut t: List[UInt64], f: List[UInt64], n: Int, field: _Field):
    """t modulo the monic f of degree n, in place, leaving exactly n coefficients."""
    for k in range(len(t) - 1, n - 1, -1):
        var c = t[k]
        if c:
            var base = k - n
            for i in range(n):
                t[base + i] = _subm(t[base + i], _mulm(c, f[i], field), field)
    t.resize(n, 0)


def _product_fixed(a: List[UInt64], b: List[UInt64], n: Int, mut out: List[UInt64], field: _Field):
    """out = a b for vectors of n coefficients, 2n - 1 coefficients."""
    out.resize(2 * n - 1, 0)
    for k in range(2 * n - 1):
        out[k] = 0
    for i in range(n):
        var x = a[i]
        if x == 0:
            continue
        for j in range(n):
            out[i + j] = _addm(out[i + j], _mulm(x, b[j], field), field)


def _mul_lazy(a: List[UInt64], b: List[UInt64], n: Int, powers: List[List[UInt64]], mut out: List[UInt64], field: _Field):
    """out = a b mod f for vectors of n coefficients, with powers[j] = x^(n + j) mod f.

    Every output coefficient is one 128-bit sum of at most 2n - 1 products,
    reduced once: the low products plus the high coefficients folded back
    through the powers. Needs 2 n p < 2^64.
    """
    var high = List[UInt64](length=max(n - 1, 0), fill=0)
    for j in range(n - 1):
        var k = n + j
        var acc = UInt128(0)
        for i in range(k - n + 1, n):
            acc += UInt128(a[i]) * UInt128(b[k - i])
        high[j] = _redc(acc, field)
    for k in range(n):
        var acc = UInt128(0)
        for i in range(k + 1):
            acc += UInt128(a[i]) * UInt128(b[k - i])
        for j in range(n - 1):
            acc += UInt128(high[j]) * UInt128(powers[j][k])
        out[k] = _redc(acc, field)


@always_inline
def _axpy_words(acc: Pointer[mut=True, UInt64, _], src: Pointer[mut=False, UInt64, _], n: Int, c: UInt64):
    """acc[i] += c src[i] for i below n, with c and src below 2^32 and no wraparound."""
    var mask = SIMD[DType.uint64, 8](0xFFFFFFFF)
    var vc = SIMD[DType.uint64, 8](c)
    var i = 0
    while i + 8 <= n:
        var x = src.unsafe_offset(i).unsafe_load[width=8]()
        acc.unsafe_offset(i).unsafe_store[width=8](acc.unsafe_offset(i).unsafe_load[width=8]() + vc * (x & mask))
        i += 8
    while i < n:
        acc.unsafe_offset(i).unsafe_store(acc.unsafe_offset(i).unsafe_load() + c * src.unsafe_offset(i).unsafe_load())
        i += 1


def _lazy_words(n: Int, p: UInt64) -> Bool:
    """Whether 2n - 1 products of residues below p sum without leaving a word."""
    return p < _SMALL and UInt128(2 * n) * UInt128(p - 1) * UInt128(p - 1) < (UInt128(1) << 64)


def _mul_words(a: List[UInt64], b: List[UInt64], n: Int, powers: List[List[UInt64]], mut acc: List[UInt64], mut out: List[UInt64], field: _Field):
    """_mul_lazy with word accumulators, for _lazy_words(n, p): the convolution
    and the fold through powers[j] = x^(n + j) mod f are row updates."""
    for k in range(2 * n - 1):
        acc[k] = 0
    var pacc = acc.unsafe_ptr()
    for i in range(n):
        var x = a[i]
        if x:
            _axpy_words(pacc.unsafe_offset(i), b.unsafe_ptr(), n, x)
    for j in range(n - 1):
        var c = _redc(UInt128(pacc.unsafe_offset(n + j).unsafe_load()), field)
        if c:
            _axpy_words(pacc, powers[j].unsafe_ptr(), n, c)
    for k in range(n):
        out[k] = _redc(UInt128(pacc.unsafe_offset(k).unsafe_load()), field)


def _fold_powers(f: List[UInt64], n: Int, field: _Field) -> List[List[UInt64]]:
    """powers[j] = x^(n + j) mod f for j < n - 1."""
    var powers = List[List[UInt64]](capacity=max(n - 1, 0))
    var power = List[UInt64](length=n, fill=0)
    for i in range(n):
        power[i] = _negm(f[i], field)
    powers.append(power.copy())
    for _ in range(1, n - 1):
        var c = power[n - 1]
        var k = n - 1
        while k > 0:
            power[k] = power[k - 1]
            k -= 1
        power[0] = 0
        if c:
            for i in range(n):
                power[i] = _subm(power[i], _mulm(c, f[i], field), field)
        powers.append(power.copy())
    return powers^


def _padded(a: List[UInt64], n: Int) -> List[UInt64]:
    var out = a.copy()
    out.resize(n, 0)
    return out^


def _powmod_words(a: List[UInt64], e: UInt64, f: List[UInt64], powers: List[List[UInt64]], field: _Field) -> List[UInt64]:
    """a^e mod f on n fixed coefficients, for a reduced a and _lazy_words(n, p); the result is trimmed."""
    var n = len(f) - 1
    var base = _padded(a, n)
    var r = List[UInt64](length=n, fill=0)
    r[0] = field.one
    var product = List[UInt64](length=n, fill=0)
    var acc = List[UInt64](length=2 * n - 1, fill=0)
    var top = 63
    while top >= 0 and ((e >> UInt64(top)) & 1) == 0:
        top -= 1
    var bit = top
    while bit >= 0:
        _mul_words(r, r, n, powers, acc, product, field)
        swap(r, product)
        if (e >> UInt64(bit)) & 1:
            _mul_words(r, base, n, powers, acc, product, field)
            swap(r, product)
        bit -= 1
    _trim(r)
    return r^


def _small_distinct_degree(f: List[UInt64], field: _Field, seed: UInt64, split: Bool, mut factors: List[List[UInt64]], mut pattern: _DegreePattern, mut budget: Budget) raises PolyError:
    """Distinct-degree factorization for degrees up to _SMALL_DDF.

    x^p comes by square-and-multiply on fixed buffers, the Frobenius matrix
    holds x^(p i) mod f for i < n, and each degree step takes h <- h^p as one
    matrix-vector product and gcd(rest, h - x).
    """
    var n = len(f) - 1
    _charge_size(_product(n, n) * (_cost_bits(field.p) + n + 2) + 1, budget)
    _allocation[UInt64](_product(n + 4, n), budget)
    # x^p mod f, from the top bit of p down.
    var r = List[UInt64](length=n, fill=0)
    r[1] = field.one
    var square = List[UInt64](length=2 * n - 1, fill=0)
    # With 2 n p < 2^64, products reduce lazily through powers[j] = x^(n + j) mod f.
    var lazy = UInt128(2 * n) * UInt128(field.p) < (UInt128(1) << 64)
    var powers = List[List[UInt64]]()
    if lazy:
        var power = List[UInt64](length=n, fill=0)
        for i in range(n):
            power[i] = _negm(f[i], field)
        powers.append(power.copy())
        for _ in range(1, n - 1):
            var c = power[n - 1]
            var k = n - 1
            while k > 0:
                power[k] = power[k - 1]
                k -= 1
            power[0] = 0
            if c:
                for i in range(n):
                    power[i] = _subm(power[i], _mulm(c, f[i], field), field)
            powers.append(power.copy())
    var product = List[UInt64](length=n, fill=0)
    var words = lazy and _lazy_words(n, field.p)
    var acc = List[UInt64](length=2 * n - 1, fill=0)
    var top = 63
    while top > 0 and ((field.p >> UInt64(top)) & 1) == 0:
        top -= 1
    var bit = top - 1
    while bit >= 0:
        if words:
            _mul_words(r, r, n, powers, acc, product, field)
            swap(r, product)
        elif lazy:
            _mul_lazy(r, r, n, powers, product, field)
            swap(r, product)
        else:
            _product_fixed(r, r, n, square, field)
            _reduce_fixed(square, f, n, field)
            swap(r, square)
        if (field.p >> UInt64(bit)) & 1:
            # r <- r x: shift up one and reduce the overflow coefficient.
            var c = r[n - 1]
            var k = n - 1
            while k > 0:
                r[k] = r[k - 1]
                k -= 1
            r[0] = 0
            if c:
                for i in range(n):
                    r[i] = _subm(r[i], _mulm(c, f[i], field), field)
        bit -= 1
    var xp = r.copy()
    _trim(xp)
    # Frobenius matrix rows x^(p i) mod f.
    var rows = List[List[UInt64]](capacity=n)
    var row = List[UInt64](length=n, fill=0)
    row[0] = field.one
    rows.append(row.copy())
    for _ in range(1, n):
        if words:
            _mul_words(row, r, n, powers, acc, product, field)
            row = product.copy()
        elif lazy:
            _mul_lazy(row, r, n, powers, product, field)
            row = product.copy()
        else:
            _product_fixed(row, r, n, square, field)
            _reduce_fixed(square, f, n, field)
            row = square.copy()
        rows.append(row.copy())
    var rng = _Random(seed)
    var rest = f.copy()
    var h = List[UInt64](length=n, fill=0)
    h[1] = field.one
    var next = List[UInt64](length=n, fill=0)
    var d = 0
    while True:
        budget.charge(1)
        d += 1
        if 2 * d > len(rest) - 1:
            break
        # h <- h^p = sum h_i x^(p i).
        if words:
            for k in range(n):
                acc[k] = 0
            var pacc = acc.unsafe_ptr()
            for i in range(n):
                if h[i]:
                    _axpy_words(pacc, rows[i].unsafe_ptr(), n, h[i])
            for k in range(n):
                next[k] = _redc(UInt128(pacc.unsafe_offset(k).unsafe_load()), field)
        elif lazy:
            for k in range(n):
                var acc = UInt128(0)
                for i in range(n):
                    acc += UInt128(h[i]) * UInt128(rows[i][k])
                next[k] = _redc(acc, field)
        else:
            for k in range(n):
                next[k] = 0
            for i in range(n):
                var c = h[i]
                if c == 0:
                    continue
                ref q = rows[i]
                for k in range(n):
                    next[k] = _addm(next[k], _mulm(c, q[k], field), field)
        swap(h, next)
        var shifted = h.copy()
        shifted[1] = _subm(shifted[1], field.one, field)
        _trim(shifted)
        var g = _gcd(rest, shifted, field, budget)
        if len(g) > 1:
            rest = _divmod_classic(rest, g, True, field, budget)[0].copy()
            if split:
                _equal_degree(g, d, xp, field, rng, factors, budget)
            else:
                for _ in range((len(g) - 1) // d):
                    pattern.degrees.append(d)
                pattern.parts.append(g^)
                pattern.part_degrees.append(d)
    if len(rest) > 1:
        if split:
            factors.append(rest^)
        else:
            pattern.degrees.append(len(rest) - 1)
            pattern.part_degrees.append(len(rest) - 1)
            pattern.parts.append(rest^)
    if not split:
        pattern.xp = xp^


def _distinct_degree_core(f: List[UInt64], field: _Field, seed: UInt64, split: Bool, mut factors: List[List[UInt64]], mut pattern: _DegreePattern, mut budget: Budget) raises PolyError:
    """Distinct-degree factorization; with `split` the equal-degree parts are split into factors, otherwise they are kept in `pattern`."""
    var n = len(f) - 1
    if n <= 0:
        return
    if n == 1:
        if split:
            factors.append(f.copy())
        else:
            pattern.parts.append(f.copy())
            pattern.part_degrees.append(1)
            pattern.degrees.append(1)
        return
    if n <= _SMALL_DDF or (n <= _SMALL_WORDS_DDF and _lazy_words(n, field.p)):
        _small_distinct_degree(f, field, seed, split, factors, pattern, budget)
        return
    var rng = _Random(seed)
    var m = _modulus(f, field, budget)
    var xp = _powmod(_x(field), field.p, m, field, budget)
    var steps = 1
    while 2 * steps * steps < n:
        steps += 1
    # baby[i] = x^(p^i) mod f for i <= steps.
    var frobenius = _frobenius(xp, m, field, budget)
    _allocation[List[UInt64]](steps + 1, budget)
    var baby = List[List[UInt64]](capacity=steps + 1)
    baby.append(_x(field))
    baby.append(xp.copy())
    for i in range(2, steps + 1):
        baby.append(_apply(baby[i - 1], frobenius, field, budget))
    var giant = baby[steps].copy()
    var leap: Optional[_Composer] = None
    if not _prefer_powering(n, _product(steps, _cost_bits(field.p))):
        leap = _composer(giant, m, field, budget)
    # Interval factors H - h_i come from kept transforms of H and of -h_i, as
    # nonnegative residues: H + (p - h_i) has entries below 2p, and products
    # of at most n terms below 2p^2 must stay exact.
    var spectral = Bool(m.spectra) and m.spectra.value()[].spectral.exact(2 * n + 2)
    var negated = List[List[UInt64]]()
    if spectral:
        _allocation[List[UInt64]](steps, budget)
        for i in range(steps):
            var minus = List[UInt64](capacity=len(baby[i]))
            for v in baby[i]:
                minus.append(_negm(v, field))
            negated.append(m.spectra.value()[].spectral.forward(minus, budget))
    var remaining = f.copy()
    var j = 1
    while True:
        budget.charge(1)
        var low = (j - 1) * steps + 1
        if len(remaining) - 1 < 2 * low:
            break
        var interval: List[UInt64] = [field.one]
        if spectral:
            ref transform = m.spectra.value()[].spectral
            var high = transform.forward(giant, budget)
            for i in range(steps):
                var product = transform.back(transform.product(transform.forward(interval, budget), transform.sum(high, negated[i])), 0, len(interval) + n - 1, budget)
                interval = _rem(product, m, field, budget)
        else:
            for i in range(steps):
                interval = _mulmod(interval, _sub(giant, baby[i], field, budget), m, field, budget)
        var block = _gcd(remaining, interval, field, budget)
        if len(block) > 1:
            remaining = _divmod_classic(remaining, block, True, field, budget)[0].copy()
            var i = steps - 1
            while i >= 0 and len(block) > 1:
                budget.charge(1)
                var difference = _sub(giant, baby[i], field, budget)
                var part = _gcd(block, difference, field, budget)
                if len(part) > 1:
                    var d = j * steps - i
                    if split:
                        _equal_degree(part, d, xp, field, rng, factors, budget)
                    else:
                        for _ in range((len(part) - 1) // d):
                            pattern.degrees.append(d)
                        pattern.parts.append(part.copy())
                        pattern.part_degrees.append(d)
                    block = _divmod_classic(block, part, True, field, budget)[0].copy()
                i -= 1
        j += 1
        if leap:
            giant = _compose(giant, leap.value(), m, field, budget)
        else:
            for _ in range(steps):
                giant = _apply(giant, frobenius, field, budget)
    if len(remaining) > 1:
        if split:
            factors.append(remaining^)
        else:
            pattern.degrees.append(len(remaining) - 1)
            pattern.part_degrees.append(len(remaining) - 1)
            pattern.parts.append(remaining^)
    if not split:
        pattern.xp = xp^
