# -*- coding: utf-8 -*-
"""
probe_lehman_count.py -- d(k) 作为 k 的函数：数出"可用的 k"有几个
靶式（a = k*p + q）：d(k) = (k*p+q) - ceil(sqrt(4kN)) = floor( (sqrt(kp)-sqrt(q))^2 )
窗口：W(k) = ceil(N^(1/3)/k)
可用 k 的条件：0 <= d(k) <= W(k)
计数 count(K) = #{k <= K : d(k) <= W(k)}，K = N^(1/3)
对照理论：rho_k = q - k*p（等差，公差 p），|rho_k| <= 2*sqrt(N^(1/3)*q/k) 的间隔长度
          L = 2*(2*sqrt(nq/k))/p = 4/ sqrt(c)   （因 p = c*n, q = n^2/c, k = n/c^2）
"""
import sys
from math import isqrt, gcd, sqrt

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L
from probe_lehman_exact import exact_hit


def theory(N, p, q):
    n = L.icbrt(N)
    first = None
    cnt = 0
    kbest = None
    dbest = None
    for k in range(1, n + 1):
        A = k * p + q
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        dt = A - a0
        if dt < 0:
            continue
        W = n // k + 1
        if dt <= W:
            cnt += 1
            if first is None:
                first = k
                kbest = k
                dbest = dt
    return first, cnt, kbest, dbest, n


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 120)
    w("probe_lehman_count.py  d(k) 的可用 k 计数 vs 间隔长度 4/sqrt(c)")
    w("=" * 120)

    allrows = []
    for Nbase in (10 ** 9, 10 ** 11):
        n13 = L.icbrt(Nbase)
        w("\n[N≈%d, N^(1/3)=%d]" % (Nbase, n13))
        w("%-5s %-9s %-7s %-8s %-8s %-9s %-8s %-7s %-8s" %
          ("c", "p", "k_bal", "k_th", "cnt", "4/sqrt(c)", "k_hit", "d_th", "W(k_th)"))
        for c in (1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0, 32.0, 48.0):
            got = 0
            i = 0
            rows = []
            while got < 5 and i < 400:
                i += 1
                p = L.prime_near(int(c * n13 * (1.0 + 0.004 * i)))
                q = L.prime_near(int(Nbase / p))
                N = p * q
                if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                    continue
                got += 1
                kbal = max(1, round(q / p))
                kth, cnt, kb, db, n = theory(N, p, q)
                hit = exact_hit(N)
                kh = hit[0] if hit else None
                Wth = (n // kb + 1) if kb else 0
                w("%-5.1f %-9d %-7d %-8s %-8d %-9.2f %-8s %-7s %-8d" %
                  (c, p, kbal, str(kth), cnt, 4.0 / sqrt(c), str(kh), str(db), Wth))
                rows.append((c, cnt, kth, kh, kbal, db, Wth))
            allrows += rows

    w("\n" + "=" * 120)
    w("汇总：c 档 | 平均可用 k 数 | 中位 | 与 4/sqrt(c) 对照 | 理论首个 k 与实测首个 k 一致的例数")
    w("%-6s %-10s %-8s %-12s %-10s" % ("c", "mean cnt", "median", "4/sqrt(c)", "一致/总"))
    for c in sorted(set(r[0] for r in allrows)):
        rs = [r for r in allrows if r[0] == c]
        cnts = sorted(r[1] for r in rs)
        same = sum(1 for r in rs if r[2] is not None and r[2] == r[3])
        w("%-6.1f %-10.2f %-8d %-12.2f %-10s" %
          (c, sum(cnts) / len(cnts), cnts[len(cnts) // 2], 4.0 / sqrt(c),
           "%d/%d" % (same, len(rs))))

    txt = "\n".join(out)
    print("")
    with open("probe_lehman_count_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
