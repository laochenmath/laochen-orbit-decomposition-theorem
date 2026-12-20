"""Reference checker for lc_factor.c (Lao Chen modular orbit decomposition).

Two jobs:
  1. Re-implement the A/B scan in Python and cross-check every 6k+-1 composite
     up to a bound against trial division.
  2. Emit the per-gate kill-rate table so the C output can be matched number
     for number.

Run:  python verify_orbit.py [bound]
"""

import sys
import math

GATES = (5, 7, 11, 13)


def qr_set(q):
    return {x * x % q for x in range(q)}


QR = {q: qr_set(q) for q in GATES}
QR9 = {x * x % 9 for x in range(9)}


def build_gates(n, is_a):
    tab = []
    for q in GATES:
        nm = n % q
        allow = set()
        for r in range(q):
            v = (9 * r * r - nm) % q if is_a else (nm + 9 * r * r) % q
            if v in QR[q]:
                allow.add(r)
        tab.append(allow)
    return tab


def scan(n, max_steps=10_000_000):
    """Return (found, a, b, steps, stats). stats[0]=cand, stats[i]=passed gate i."""
    if n % 6 == 5:                      # A channel: a = 3s, b^2 = 9s^2 - n
        if (9 - n % 9) % 9 not in QR9:
            return False, 0, 0, 0, [0] * 5
        r = math.isqrt(n)
        if r * r < n:
            r += 1
        s0 = (r + 2) // 3
        tab = build_gates(n, True)
        stats = [0] * 5
        s = s0
        for step in range(max_steps):
            a = 3 * s
            d = a * a - n
            stats[0] += 1
            ok = True
            for gi, q in enumerate(GATES):
                if s % q in tab[gi]:
                    stats[gi + 1] += 1
                else:
                    ok = False
                    break
            if ok:
                w = math.isqrt(d)
                if w * w == d and w + 1 < a:
                    return True, a, w, step, stats
            s += 1
        return False, 0, 0, max_steps, stats

    if n % 6 == 1:                      # B channel: b = 3t, a^2 = n + 9t^2
        if n % 9 not in QR9:
            return False, 0, 0, 0, [0] * 5
        tab = build_gates(n, False)
        stats = [0] * 5
        t = 0
        for step in range(max_steps):
            b = 3 * t
            d = n + b * b
            stats[0] += 1
            ok = True
            for gi, q in enumerate(GATES):
                if t % q in tab[gi]:
                    stats[gi + 1] += 1
                else:
                    ok = False
                    break
            if ok:
                w = math.isqrt(d)
                if w * w == d and w > b + 1:
                    return True, w, b, step, stats
            t += 1
        return False, 0, 0, max_steps, stats

    return False, 0, 0, 0, [0] * 5


def trial_factor(n):
    f = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            f.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f.append(n)
    return f


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000
    total = hit = miss = 0
    worst_steps = 0
    worst_n = 0
    gate_totals = [0] * 5
    fails = []

    for n in range(5, bound + 1):
        if n % 2 == 0 or n % 3 == 0:
            continue
        if is_prime(n):
            continue
        tf = trial_factor(n)
        p = tf[0]
        if p == n:
            continue
        total += 1
        found, a, b, steps, stats = scan(n)
        for i in range(5):
            gate_totals[i] += stats[i]
        if not found:
            miss += 1
            fails.append((n, "no hit"))
            continue
        fac = (a - b, a + b)
        if fac[0] * fac[1] != n or fac[0] <= 1:
            fails.append((n, "bad pair %s" % (fac,)))
            continue
        if min(fac) != p:
            # The first hit is the factor pair closest to sqrt(n), i.e. the
            # LARGEST divisor below sqrt(n) -- not the smallest prime factor.
            best = max(d for d in range(1, math.isqrt(n) + 1) if n % d == 0)
            if fac[0] != best:
                fails.append((n, "pair %s vs closest pair factor %d" % (fac, best)))
                continue
        hit += 1
        if steps > worst_steps:
            worst_steps, worst_n = steps, n

    print("bound            :", bound)
    print("composites (6k+-1):", total)
    print("hit              :", hit)
    print("miss             :", miss)
    print("worst steps      :", worst_steps, "at n =", worst_n)
    print("failures         :", len(fails))
    for n, why in fails[:10]:
        print("   ", n, why)
    print()
    print("gate table (aggregate over all scanned candidates)")
    print("  candidates        :", gate_totals[0])
    prev = gate_totals[0]
    for i, q in enumerate(GATES):
        cur = gate_totals[i + 1]
        kill = 100.0 * (prev - cur) / prev if prev else 0.0
        print("  mod %-2d  in %10d  out %10d  kill %6.2f%%" % (q, prev, cur, kill))
        prev = cur
    if gate_totals[0]:
        print("  exact sqrt share  : %.2f%%" % (100.0 * gate_totals[4] / gate_totals[0]))


if __name__ == "__main__":
    main()
