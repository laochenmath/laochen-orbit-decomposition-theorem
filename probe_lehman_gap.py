# -*- coding: utf-8 -*-
"""
probe_lehman_gap.py -- 补测两路径理论的覆盖缝隙：c = p/N^(1/3) ∈ [20, N^(1/6)]
路径 A（uv=(2kp)(2q)，k≈q/p）理论覆盖到 c≲8；路径 B（uv=(4q)(kp)，k≈4q/p）到 c≲32。
c∈(32, N^(1/6)) 这一段此前完全没测，本脚本专门补。
"""
import sys
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def run(N, num=1, den=2):
    n13 = L.icbrt(N)
    for pp in L.PRIMES:
        if pp > n13:
            break
        if N % pp == 0:
            return pp, 0, 0, 0, 0
    byk = {}
    for k in range(1, n13 + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        w = n13 * num // (den * k) + 1
        for d in range(0, w + 1):
            a = a0 + d
            b2 = a * a - m
            if b2 < 0:
                continue
            b = isqrt(b2)
            if b * b == b2:
                g = gcd(a + b, N)
                if 1 < g < N:
                    return g, k, d, w, a - b
                g = gcd(a - b, N)
                if 1 < g < N:
                    return g, k, d, w, a - b
    return None, 0, 0, 0, 0


def label(u, k, p, q):
    items = [(2, "2a"), (2, "2b"), (k, "k"), (p, "p"), (q, "q")]
    m = 4 * k * p * q
    for mask in range(32):
        pu = 1
        ns = []
        for i in range(5):
            if mask >> i & 1:
                pu *= items[i][0]
                ns.append(items[i][1])
        if pu == u:
            return "*".join(ns) or "1"
    return "?"


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    Nbase = 10 ** 13
    n13 = L.icbrt(Nbase)
    w("=" * 104)
    w("probe_lehman_gap.py  N≈1e13 (N^(1/3)=%d, N^(1/6)=%d)：补测 c∈[20, N^(1/6)]" % (n13, int(Nbase ** (1 / 6))))
    w("=" * 104)
    w("%-6s %-8s %-4s %-7s %-7s %-7s %-5s %-6s %-16s %-10s" %
      ("c", "p", "样本", "k_hit 中位", "round(q/p)", "round(4q/p)", "漏解", "margin", "命中分配", "d 最大"))
    tot_fail = 0
    for c in (20, 30, 45, 70, 100, 140):
        ks, kr, kb, ms, labs, dmax = [], [], [], [], {}, 0
        fails = 0
        done = 0
        i = 0
        while done < 8 and i < 300:
            i += 1
            p = L.prime_near(int(c * n13 * (1.0 + 0.004 * i)))
            q = L.prime_near(int(Nbase / p * (1.0 + 0.01 * i)))
            N = p * q
            if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                continue
            g, k, d, wd, u = run(N)
            if g is None:
                fails += 1
                continue
            done += 1
            ks.append(k)
            kr.append(round(q / p))
            kb.append(round(4 * q / p))
            ms.append(wd - d)
            labs[label(u, k, p, q)] = labs.get(label(u, k, p, q), 0) + 1
            dmax = max(dmax, d)
        tot_fail += fails
        if ks:
            w("%-6d %-8d %-4d %-7d %-7d %-7d %-5d %-6d %-16s %-10d" %
              (c, int(c * n13), done, sorted(ks)[len(ks) // 2],
               sorted(kr)[len(kr) // 2], sorted(kb)[len(kb) // 2], fails, min(ms),
               str(sorted(labs.items(), key=lambda x: -x[1])[:2]), dmax))
        else:
            w("%-6d %-8d %-4d %-7s %-7s %-7s %-5d %-6s %-16s %-10s" %
              (c, int(c * n13), done, "-", "-", "-", fails, "-", "-", "-"))

    w("\n总漏解 = %d" % tot_fail)
    w("关注：k_hit 中位落在 round(q/p)（路径A）还是 round(4q/p)（路径B）还是别处（第三路径）。")
    txt = "\n".join(out)
    print("")
    with open("probe_lehman_gap_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
