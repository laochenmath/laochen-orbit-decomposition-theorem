# -*- coding: utf-8 -*-
"""
probe_lehman_bigwin.py -- 取用版窗 W = ceil(N^(1/3)/k)（常数由 1/2 改 1）在临界区测余量，
目标：margin 是否严格为正（不吃等号），代价是否为 2x。
"""
import sys
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def run(N, num, den):
    """W = N^(1/3) * num // (den * k) + 1"""
    n13 = L.icbrt(N)
    ops = 0
    for pp in L.PRIMES:
        if pp > n13:
            break
        ops += 1
        if N % pp == 0:
            return pp, 0, 0, 0, ops
    for k in range(1, n13 + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        w = n13 * num // (den * k) + 1
        for d in range(0, w + 1):
            a = a0 + d
            ops += 1
            b2 = a * a - m
            if b2 < 0:
                continue
            b = isqrt(b2)
            if b * b == b2:
                g = gcd(a + b, N)
                if 1 < g < N:
                    return g, k, d, w, ops
                g = gcd(a - b, N)
                if 1 < g < N:
                    return g, k, d, w, ops
    return None, 0, 0, 0, ops


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 92)
    w("probe_lehman_bigwin.py  取用版 W=ceil(N^(1/3)/k) vs 实测版 W=ceil(N^(1/3)/(2k))")
    w("=" * 92)
    for Nbase in (10 ** 9, 10 ** 11):
        n13 = L.icbrt(Nbase)
        w("\n[N ≈ %d]" % Nbase)
        w("%-6s %-6s %-12s %-12s %-10s %-8s" % ("c", "样本", "margin 最小(取用)", "漏解", "ops 比值", "注"))
        for c in (3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 12.0, 14.0, 16.0):
            cnt = 20
            ms, fails, ratio_ops = [], 0, []
            done = 0
            i = 0
            while done < cnt and i < 2000:
                i += 1
                p = L.prime_near(int(c * n13 * (1.0 + 0.0035 * (i % 20))))
                q = L.prime_near(int(Nbase / p * (1.0 + 0.02 * (i % 15))))
                N = p * q
                if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                    continue
                g2, k2, d2, w2, ops2 = run(N, 1, 2)
                g1, k1, d1, w1, ops1 = run(N, 1, 1)
                if g1 is None or g2 is None:
                    fails += 1
                    continue
                done += 1
                ms.append(w1 - d1)
                ratio_ops.append(ops1 / max(1, ops2))
            w("%-6.1f %-6d %-12d %-12d %-10.2f %s" %
              (c, done, min(ms) if ms else -1, fails,
               sum(ratio_ops) / len(ratio_ops) if ratio_ops else 0,
               "PASS" if (ms and min(ms) > 0 and fails == 0) else "CHECK"))
    w("\n目标：'margin 最小(取用)' 全列 > 0 且漏解 0，则取用版给出严格余量；ops 比值给出代价。")
    txt = "\n".join(out)
    print("")
    with open("probe_lehman_bigwin_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
