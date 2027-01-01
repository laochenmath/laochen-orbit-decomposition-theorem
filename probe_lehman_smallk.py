# -*- coding: utf-8 -*-
"""
probe_lehman_smallk.py -- 判据测试：命中到底是"小 k 大窗容错"还是"平衡点附近常数比"。
逐实例记录：c, k_hit, k_bal=round(q/p), 比值 k_hit/k_bal, d, W(k_hit), W/d。
精确整数式：d = (u+v)/2 - ceil(2*sqrt(kN))，W = ceil(N^(1/3)/k)，不吃近似。
"""
import sys
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def run(N):
    n13 = L.icbrt(N)
    for pp in L.PRIMES:
        if pp > n13:
            break
        if N % pp == 0:
            return pp, 0, 0, 0, 0, 0
    for k in range(1, n13 + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        W = n13 // k + 1                     # 取用版常数 1
        for dd in range(0, W + 1):
            a = a0 + dd
            b2 = a * a - m
            if b2 < 0:
                continue
            b = isqrt(b2)
            if b * b == b2:
                g = gcd(a + b, N)
                if 1 < g < N:
                    return g, k, dd, W, a - b, a + b
                g = gcd(a - b, N)
                if 1 < g < N:
                    return g, k, dd, W, a - b, a + b
    return None, 0, 0, 0, 0, 0


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 112)
    w("probe_lehman_smallk.py  命中 k 的位置 vs 平衡点；W(k) 量级；精确 d 与 W 比值")
    w("=" * 112)

    for Nbase in (10 ** 9, 10 ** 11):
        n13 = L.icbrt(Nbase)
        w("\n[N≈%d, N^(1/3)=%d, 取用版 W=ceil(N^(1/3)/k)]" % (Nbase, n13))
        w("%-5s %-9s %-7s %-7s %-8s %-8s %-8s %-8s %-7s" %
          ("c", "p", "k_hit", "k_bal", "k_hit/kbal", "d", "W(k_hit)", "W/d", "k_hit<=kbal"))
        rows = []
        for c in (2.0, 3.0, 5.0, 8.0, 14.0, 20.0, 45.0, 100.0):
            got = 0
            i = 0
            agg = []
            while got < 6 and i < 300:
                i += 1
                p = L.prime_near(int(c * n13 * (1.0 + 0.005 * i)))
                q = L.prime_near(int(Nbase / p * (1.0 + 0.02 * i)))
                N = p * q
                if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                    continue
                g, k, d, W, u, v = run(N)
                if g is None:
                    continue
                got += 1
                kbal = max(1, round(q / p))
                rows.append((c, p, k, kbal, d, W, u, v, q))
                agg.append((k / kbal, W / max(1, d)))
            if agg:
                ks = sorted(a for a, _ in agg)
                ws = sorted(b for _, b in agg)
                w("%-5.0f %-9s %-7s %-7s %-8.2f %-8s %-8s %-8.2f %-7s" %
                  (c, "-", "-", "-",
                   ks[len(ks) // 2], "-", "-", ws[len(ws) // 2],
                   "%d/%d" % (sum(1 for a in ks if a <= 1), len(ks))))

        w("\n  逐实例明细：")
        w("  %-5s %-11s %-7s %-7s %-9s %-9s %-9s %-8s %-6s" %
          ("c", "p", "k_hit", "k_bal", "k_hit/kbal", "d", "W(k_hit)", "W/d", "k小?"))
        for c, p, k, kbal, d, W, u, v, q in rows:
            w("  %-5.0f %-11d %-7d %-7d %-9.2f %-9d %-9d %-8.2f %-6s" %
              (c, p, k, kbal, k / kbal, d, W, W / max(1, d), "Y" if k <= kbal else "n"))

    w("\n判据：若 k_hit/k_bal 普遍 <1 且 W/d 大 ⇒ '小 k 大窗容错'；若 k_hit≈k_bal 且 W/d≈常数 ⇒ 常数比机制。")
    txt = "\n".join(out)
    print("")
    with open("probe_lehman_smallk_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
