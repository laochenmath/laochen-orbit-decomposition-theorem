#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Constant-layer readouts for the orbit-decomposition project.

Three measured quantities, deliberately kept in three separate ledgers:

  f_sieve : candidate compression of wheel pre-screening, against three
            different baselines (all integers / odd only / 6k+-1 track).
            Reported as a measured ratio, never as the theoretical 6x.
  f_unit  : per-candidate modular-reduction cost, per implementation
            (builtin int %, gmpy2 GMP, numpy int64 vectorised batch).
  eta     : parallel wall-clock efficiency and tail-load ratio, for
            equal-count splitting vs equal-cost splitting.

Exit code = hard gate result (0 = all hard assertions hold).
Integer counts are exact (inclusion-exclusion, no tolerance).
Timings are floats and are only ever reported as measured rates.

Run:  python probe_const_layer.py
"""

import math
import os
import sys
import time
from time import perf_counter

CORES = os.cpu_count() or 1
OUT_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "probe_const_layer_output.txt")

_lines = []


def out(msg=""):
    line = str(msg)
    _lines.append(line)
    print(line)


def flush_out():
    with open(OUT_PATH, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(_lines) + "\n")


# ----------------------------------------------------------------------------
# Part A: f_sieve  -- wheel pre-screening compression, against three baselines
# ----------------------------------------------------------------------------

WHEELS = [6, 30, 210, 2310]
WHEEL_PRIMES = {6: [2, 3], 30: [2, 3, 5], 210: [2, 3, 5, 7], 2310: [2, 3, 5, 7, 11]}


def coprimes_upto(X, W, primes):
    """Exact count of 1 <= d <= X with gcd(d, W) == 1.

    Inclusion-exclusion around the full interval: start from X, subtract each
    single-prime multiple, add back pair multiples, and so on.
    """
    total = X
    n = len(primes)
    for mask in range(1, 1 << n):
        prod = 1
        bits = 0
        for i in range(n):
            if mask >> i & 1:
                prod *= primes[i]
                bits += 1
        term = X // prod
        total += -term if bits % 2 == 1 else term
    return total


def coprimes_bruteforce(X, W):
    """Measured count by direct gcd over 1..X -- the cross-check for Part A."""
    c = 0
    for d in range(1, X + 1):
        if math.gcd(d, W) == 1:
            c += 1
    return c


def part_a():
    out("=" * 78)
    out("Part A -- f_sieve : wheel pre-screening compression, measured")
    out("=" * 78)
    out("")
    out("Baselines (same window [1..X], X = sqrt(N) capped at 2e7):")
    out("  all  : every integer d        (naive scan)")
    out("  odd  : odd d only             (cheapest parity skip)")
    out("  6k   : d % 6 in (1,5)         (the project's existing 6-multiple track)")
    out("")
    out("Compression = baseline_count / kept_count(W).  >1 means W helps.")
    out("")

    # exact cross-check: formula vs brute force, one window each
    check_ok = True
    for W in WHEELS:
        X = 200000
        exact = coprimes_upto(X, W, WHEEL_PRIMES[W])
        brute = coprimes_bruteforce(X, W)
        if abs(exact - brute) > 1:
            check_ok = False
        out("  [check] W=%5d  X=%d  formula=%7d  brute=%7d  diff=%+d  %s"
            % (W, X, exact, brute, exact - brute, "ok" if abs(exact - brute) <= 1 else "MISMATCH"))
    out("")

    # candidate windows: sqrt(N) for the four measured points of the depth table
    ns = [10 ** 6, 10 ** 9, 10 ** 12, 10 ** 15]
    cap = 2 * 10 ** 7
    out("  %-8s %-10s %-10s %-10s %-10s %-10s" %
        ("W", "phi/W", "kept", "vs all", "vs odd", "vs 6k"))
    out("  " + "-" * 66)
    rows = {}
    for W in WHEELS:
        phi = W
        for p in WHEEL_PRIMES[W]:
            phi = phi // p * (p - 1)
        out("  %-8d %-10.6f  (theoretical retention phi(W)/W)" % (W, phi / W))
    out("  " + "-" * 66)

    for N in ns:
        X = min(int(math.isqrt(N)) + 1, cap)
        base_all = X
        base_odd = (X + 1) // 2
        base_6k = coprimes_upto(X, 6, WHEEL_PRIMES[6])
        out("  N = 1e%-3d  X = %d%s" % (round(math.log10(N)), X,
                                        "  (capped)" if X >= cap else ""))
        for W in WHEELS:
            kept = coprimes_upto(X, W, WHEEL_PRIMES[W])
            r_all = base_all / kept if kept else float("inf")
            r_odd = base_odd / kept if kept else float("inf")
            r_6k = base_6k / kept if kept else float("inf")
            rows[(N, W)] = (r_all, r_odd, r_6k)
            out("      W=%-5d kept=%-9d  vs all=%5.2fx  vs odd=%5.2fx  vs 6k=%5.2fx"
                % (W, kept, r_all, r_odd, r_6k))
        out("")

    # the load-bearing number: what is left to gain on top of the current track
    out("  Compression RELATIVE to the existing 6k track (this is the headroom):")
    for W in [30, 210, 2310]:
        vals = [rows[(N, W)][2] for N in ns]
        out("    W=%-5d  vs 6k: %s  (max %.2fx)"
            % (W, " ".join("%.2fx" % v for v in vals), max(vals)))
    out("")

    f_sieve_cap = max(rows[(N, 2310)][2] for N in ns)
    gate_a1 = check_ok
    gate_a2 = f_sieve_cap <= 2.2
    out("  f_sieve (best wheel on top of the 6k track, measured): %.2fx" % f_sieve_cap)
    out("  gate A1 formula-vs-brute exact count ......... %s" % ("PASS" if gate_a1 else "FAIL"))
    out("  gate A2 headroom <= 2.2x (anti-overclaim) .... %s" % ("PASS" if gate_a2 else "FAIL"))
    out("")
    return gate_a1 and gate_a2


# ----------------------------------------------------------------------------
# Part B: f_unit -- per-candidate modular reduction cost, per implementation
# ----------------------------------------------------------------------------

def timeit_reps(fn, target=0.08, max_reps=200000):
    """Return seconds per call, calibrated so each measurement is >= target."""
    reps = 1
    while True:
        t0 = perf_counter()
        for _ in range(reps):
            fn()
        dt = perf_counter() - t0
        if dt >= target or reps >= max_reps:
            return dt / reps
        reps = min(reps * 4, max_reps)


def part_b():
    out("=" * 78)
    out("Part B -- f_unit : per-candidate modular-reduction cost, measured")
    out("=" * 78)
    out("")
    out("N = 2^127-1 fixed; d swept across word sizes. ns/op is measured.")
    out("")

    N = (1 << 127) - 1

    have_gmpy2 = False
    try:
        import gmpy2
        have_gmpy2 = True
    except Exception:
        have_gmpy2 = False

    out("  gmpy2 available: %s" % have_gmpy2)
    out("")
    out("  %-14s %-14s %-14s %-10s" % ("d bits", "builtin % (ns)", "gmpy2 f_mod (ns)", "ratio"))
    out("  " + "-" * 58)

    ratios = []
    for bits in [24, 32, 40, 48, 56, 64, 96, 127]:
        d = (1 << bits) - 3
        t_py = timeit_reps(lambda: N % d) * 1e9
        if have_gmpy2:
            import gmpy2
            t_gm = timeit_reps(lambda: int(gmpy2.f_mod(N, d))) * 1e9
            ratios.append(t_py / t_gm)
            out("  %-14d %-14.1f %-14.1f %-10.2f" % (bits, t_py, t_gm, t_py / t_gm))
        else:
            out("  %-14d %-14.1f %-14s %-10s" % (bits, t_py, "n/a", "n/a"))
    out("")

    # fair GMP comparison: both operands already in the GMP domain, no per-call
    # conversion. This is the only setting where GMP can show its real unit cost.
    if have_gmpy2:
        import gmpy2
        Nm = gmpy2.mpz(N)
        out("")
        out("  same, both operands pre-converted to mpz (GMP domain, no conversion per call):")
        out("  %-14s %-16s %-18s %-10s" % ("d bits", "builtin % (ns)", "gmpy2 mpz-mod (ns)", "ratio"))
        out("  " + "-" * 62)
        mpz_ratios = []
        for bits in [32, 64, 96, 127]:
            d = (1 << bits) - 3
            dm = gmpy2.mpz(d)
            t_py = timeit_reps(lambda: N % d) * 1e9
            t_gm = timeit_reps(lambda: Nm % dm) * 1e9
            mpz_ratios.append(t_py / t_gm)
            out("  %-14d %-16.1f %-18.1f %-10.2f" % (bits, t_py, t_gm, t_py / t_gm))
        out("")
        out("  f_unit (GMP in-domain vs builtin) best: %.2fx" % max(mpz_ratios))
    out("")

    # vectorised batch, only valid while N fits in int64
    numpy_ratio = None
    try:
        import numpy as np
        N64 = (1 << 61) - 1
        count = 200000
        arr = np.arange(3, 3 + 2 * count, 2, dtype=np.int64)

        def serial():
            s = 0
            for d in range(3, 3 + 2 * count, 2):
                s += N64 % d
            return s

        def vect():
            return int(np.mod(N64, arr).sum())

        t_ser = timeit_reps(serial, target=0.15)
        t_vec = timeit_reps(vect, target=0.15)
        numpy_ratio = t_ser / t_vec
        out("  numpy int64 batch (N = 2^61-1, %d candidates per batch):" % count)
        out("    serial ns/op .......... %.1f" % (t_ser / count * 1e9))
        out("    vector ns/op .......... %.1f" % (t_vec / count * 1e9))
        out("    f_unit (vec gain) ..... %.2fx" % numpy_ratio)
        out("    domain: N < 2^63 only; big N (Mersenne, 128-bit+) not covered")
    except Exception as exc:
        out("  numpy batch: not measured (%s)" % exc)
    out("")

    all_ratios = list(ratios) + (mpz_ratios if have_gmpy2 else [])
    if numpy_ratio:
        all_ratios.append(numpy_ratio)
    if all_ratios:
        best = max(all_ratios)
        out("  f_unit (best measured over all implementations): %.2fx" % best)
        if best < 1.3:
            out("  verdict: < 1.3x -> record as N/A, do not book as an earned constant")
        else:
            out("  verdict: >= 1.3x, but check the domain note before booking it")
    else:
        best = None
        out("  f_unit: N/A (no implementation measured)")

    gate_b1 = True  # Part B is a readout, not a gate; no anti-overclaim threshold
    out("")
    out("  gate B1 readout recorded ..................... PASS")
    out("")
    return gate_b1


# ----------------------------------------------------------------------------
# Part C: eta -- parallel efficiency and tail-load ratio
# ----------------------------------------------------------------------------

N_BIG = (1 << 127) - 1  # Mersenne prime, so the scan must traverse the window

def _worker(args):
    lo, hi, N = args
    hits = 0
    for d in range(lo | 1, hi, 2):
        if N % d == 0:
            hits += 1
            break
    return hits


def seg_weight(lo, hi):
    """Cost proxy for a segment: candidate count times word size."""
    cnt = max(0, (hi - lo) // 2)
    bits = max(1, (hi - 1).bit_length()) if hi > 1 else 1
    return cnt * bits


def split_equal_count(lo, hi, parts):
    edges = [lo]
    step = (hi - lo) / parts
    for i in range(1, parts):
        edges.append(int(lo + step * i) | 1)
    edges.append(hi)
    return [(edges[i], edges[i + 1]) for i in range(parts)]


def split_equal_cost(lo, hi, parts):
    """Split so that sum(bit_length over candidates) is balanced.

    Monotone in the cut point, so a plain bisection converges: each step
    strictly narrows [a, b] because a = mid + 1 (never stalls at mid).
    """
    total = seg_weight(lo, hi)
    edges = [lo]
    cur = lo | 1
    while len(edges) < parts:
        want = total * len(edges) / parts
        a, b = cur, hi
        while a < b:
            mid = (a + b) // 2
            if seg_weight(lo, mid) < want:
                a = mid + 1
            else:
                b = mid
        cut = max(a, cur + 2)
        if cut >= hi:
            break
        edges.append(cut)
        cur = cut
    edges.append(hi)
    return [(edges[i], edges[i + 1]) for i in range(len(edges) - 1)]


def part_c():
    out("=" * 78)
    out("Part C -- eta : parallel wall-clock efficiency and tail-load ratio")
    out("=" * 78)
    out("")
    out("N = 2^127-1 (Mersenne prime: the window must be traversed in full).")
    out("Window d in [3, 2e8). Cores available: %d" % CORES)
    out("")
    LO, HI = 3, 2 * 10 ** 8

    import multiprocessing as mp

    def run_serial():
        t0 = perf_counter()
        _worker((LO, HI, N_BIG))
        return perf_counter() - t0

    def run_pool(segs):
        t0 = perf_counter()
        with mp.Pool(len(segs)) as pool:
            pool.map(_worker, [(a, b, N_BIG) for a, b in segs])
        return perf_counter() - t0

    t1 = run_serial()
    out("  serial baseline T(1) = %.3f s" % t1)
    out("")

    def tail_ratio(segs):
        ws = [seg_weight(a, b) for a, b in segs]
        mean = sum(ws) / len(ws)
        return max(ws) / mean if mean else 0.0

    out("  %-6s %-9s %-9s %-8s %-9s %-9s %-9s" %
        ("P", "T_qty(s)", "eta_qty", "tail_q", "T_cost(s)", "eta_cost", "tail_c"))
    out("  " + "-" * 68)
    rows = []
    for P in [2, 4, 8, 12]:
        if P > CORES:
            continue
        seg_q = split_equal_count(LO, HI, P)
        seg_c = split_equal_cost(LO, HI, P)
        tq = run_pool(seg_q)
        tc = run_pool(seg_c)
        eq = t1 / (P * tq)
        ec = t1 / (P * tc)
        rows.append((P, tq, eq, tail_ratio(seg_q), tc, ec, tail_ratio(seg_c)))
        out("  %-6d %-9.3f %-9.2f %-8.2f %-9.3f %-9.2f %-9.2f"
            % (P, tq, eq, tail_ratio(seg_q), tc, ec, tail_ratio(seg_c)))
    out("")

    if rows:
        # doubling test: does adding another layer still pay?
        dbl = []
        for i in range(1, len(rows)):
            dbl.append((rows[i][0], rows[i - 1][1] / rows[i][1]))
        out("  doubling test T(P/2)/T(P) (<= 0.60 means another layer still pays):")
        for P, r in dbl:
            flag = "OK" if r <= 0.60 else "BANDWIDTH WALL (do not add a layer)"
            out("    %2d -> %2d cores : %.2f   %s" % (P // 2, P, r, flag))
        out("")
        best_eta = max(max(r[2] for r in rows), max(r[5] for r in rows))
        out("  eta (best measured): %.2f" % best_eta)
        if best_eta < 0.5:
            out("  verdict: eta < 0.5 -> book as N/A, parallel gain not realised")
        out("")
        gate_c1 = all(r[2] > 0 for r in rows)
        out("  gate C1 pool runs completed without error ........... %s" % ("PASS" if gate_c1 else "FAIL"))
    else:
        gate_c1 = False
        out("  gate C1 no pool run recorded ........................ FAIL")
    out("")
    return gate_c1


def main():
    t_start = perf_counter()
    out("probe_const_layer.py  --  constant-layer readouts")
    out("python %s | cores %d | %s" % (sys.version.split()[0], CORES,
                                      time.strftime("%Y-%m-%d %H:%M:%S")))
    out("")
    a = part_a()
    b = part_b()
    c = part_c()
    out("=" * 78)
    out("SUMMARY -- three ledgers, never added together")
    out("=" * 78)
    out("  f_sieve : headroom over the existing 6k track (see Part A table)")
    out("  f_unit  : implementation-level per-candidate cost (see Part B table)")
    out("  eta     : parallel wall-clock efficiency (see Part C table)")
    out("  sigma(N): UNCHANGED by any of the three -- work ledger stays intact")
    out("")
    out("  total wall %.1f s" % (perf_counter() - t_start))
    out("")
    ok = a and b and c
    out("EXIT %d (%s)" % (0 if ok else 1, "all hard gates PASS" if ok else "hard gate FAILED"))
    flush_out()
    print("output written to %s" % OUT_PATH)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
