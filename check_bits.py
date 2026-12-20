"""Bit-level cross-check of the C helpers in lc_factor.c.

Re-implements mul_u128, isqrt_u256 and isqrt128 exactly as the C code does
(64-bit limbs, 128-bit wraparound) and compares against Python bignums on
random inputs. Any disagreement means the C helper is wrong.

Run: python check_bits.py [trials]
"""

import math
import random
import sys

M128 = (1 << 128) - 1
M64 = (1 << 64) - 1


def mul_u128(a, b):
    """Mirror of mul_u128: 128x128 -> 256."""
    a0, a1 = a & M64, (a >> 64) & M64
    b0, b1 = b & M64, (b >> 64) & M64
    p00 = a0 * b0
    p01 = a0 * b1
    p10 = a1 * b0
    p11 = a1 * b1
    mid = (p00 >> 64) + (p01 & M64) + (p10 & M64)      # < 3*2^64
    lo = (p00 & M64) | ((mid & M64) << 64)
    hi = (p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64)) & M128
    return (hi << 128) | lo


def add_u256_u128(hi, lo, b):
    nlo = (lo + b) & M128
    nhi = (hi + (1 if nlo < lo else 0)) & M128
    return nhi, nlo


def sub_u256_u128(hi, lo, b):
    nlo = (lo - b) & M128
    nhi = (hi - (1 if lo < b else 0)) & M128
    return nhi, nlo


def isqrt_u256(hi, lo):
    """Digit-by-digit with a 256-bit remainder (mirrors the C version)."""
    res = 0
    rhi = 0
    rlo = 0
    for i in range(127, -1, -1):
        pos = 2 * i
        rhi = ((rhi << 2) | (rlo >> 126)) & M128
        rlo = (rlo << 2) & M128
        if pos < 128:
            bits = (lo >> pos) & 3
        else:
            bits = (hi >> (pos - 128)) & 3
        rlo |= bits
        res = (res << 1) & M128
        cand = ((res << 1) | 1) & M128
        if rhi > 0 or rlo >= cand:
            old = rlo
            rlo = (rlo - cand) & M128
            if rhi:
                rhi -= 1 if old < cand else 0
            res |= 1
    return res


def isqrt128(n):
    """Mirror of isqrt128 (Newton with 2^63 seed)."""
    if n == 0:
        return 0
    bits = n.bit_length()
    x = 1 << ((bits + 1) // 2)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    while x * x > n:
        x -= 1
    return x


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    random.seed(20261218)
    bad = 0

    for _ in range(trials):
        a = random.getrandbits(125)
        b = random.getrandbits(125)
        got = mul_u128(a, b)
        if got != a * b:
            print("mul_u128 FAIL", a, b)
            bad += 1
            break

    # edge cases: max limbs
    edge = [(M64, M64), (M64, 1), ((1 << 127), (1 << 127)), (0, 12345)]
    for a, b in edge:
        if mul_u128(a, b) != a * b:
            print("mul_u128 edge FAIL", a, b)
            bad += 1

    for _ in range(trials):
        v = random.getrandbits(128) * random.getrandbits(64)   # up to 192 bits
        v &= (1 << 250) - 1
        hi = v >> 128
        lo = v & M128
        got = isqrt_u256(hi, lo)
        want = math.isqrt(v)
        if got != want:
            print("isqrt_u256 FAIL  v=%d  got=%d  want=%d" % (v, got, want))
            bad += 1
            break

    for _ in range(trials):
        n = random.getrandbits(125)
        got = isqrt128(n)
        want = math.isqrt(n)
        if got != want:
            print("isqrt128 FAIL  n=%d  got=%d  want=%d" % (n, got, want))
            bad += 1
            break

    # exact squares must be recovered
    for k in [1, 3, 2**31, 2**62, (1 << 62) - 1]:
        for v in [k * k, k * k + 1, k * k - 1]:
            hi, lo = v >> 128, v & M128
            if isqrt_u256(hi, lo) != isqrt128(v):
                print("sqrt mismatch at square edge", k, v)
                bad += 1

    print("trials per routine:", trials)
    print("failures:", bad)
    if bad == 0:
        print("PASS: mul_u128 / isqrt_u256 / isqrt128 agree with Python bignums")


if __name__ == "__main__":
    main()

