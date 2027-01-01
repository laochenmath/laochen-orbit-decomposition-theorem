# -*- coding: utf-8 -*-
"""
probe_lehman_paths.py -- 跳离点（c=14,16）上把真实命中的 (u,v) 分配打出来。
命中即 a^2 - b^2 = 4kN，故 u=a-b, v=a+b, uv=4kN。
把 {2,2,k,p,q} 分成两组的所有分配枚举出来，标出命中用的是哪一组、在"接近度"上排第几。
只写显式，不猜。
"""
import sys
from itertools import combinations
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def run_kwin(N):
    n13 = L.icbrt(N)
    for pp in L.PRIMES:
        if pp > n13:
            break
        if N % pp == 0:
            return pp, 0, 0, 0
    for k in range(1, n13 + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        w = n13 // (2 * k) + 1
        for d in range(0, w + 1):
            a = a0 + d
            b2 = a * a - m
            if b2 < 0:
                continue
            b = isqrt(b2)
            if b * b == b2:
                g = gcd(a + b, N)
                if 1 < g < N:
                    return g, k, a, b
                g = gcd(a - b, N)
                if 1 < g < N:
                    return g, k, a, b
    return None, 0, 0, 0


def label_partition(u, k, p, q):
    """枚举 {2,2,k,p,q} 的所有二分，返回 (u 对应的标签, 是否有解)。"""
    items = [2, 2, k, p, q]
    names = ["2a", "2b", "k", "p", "q"]
    for r in range(0, 6):
        for comb in combinations(range(5), r):
            pu = 1
            for i in comb:
                pu *= items[i]
            pv = (4 * k * p * q) // pu
            if pu == u:
                lu = "*".join(names[i] for i in comb) or "1"
                lv = "*".join(names[i] for i in range(5) if i not in comb) or "1"
                return "%s | %s" % (lu, lv)
    return "未匹配"


def pairs_rank(m, target_gap):
    """m=4kN 的所有因子对按 |v-u| 升序列出，返回 (排名, 总对数)。"""
    ds = []
    for i in range(1, isqrt(m) + 1):
        if m % i == 0:
            ds.append((abs(m // i - i), i, m // i))
    ds.sort()
    for idx, (g, u, v) in enumerate(ds, 1):
        if g == target_gap:
            return idx, len(ds), u, v
    return None, len(ds), None, None


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 100)
    w("probe_lehman_paths.py  跳离点 c=14,16：真实命中的 (u,v) 分配")
    w("=" * 100)

    for Nbase in (10 ** 9, 10 ** 11):
        n13 = L.icbrt(Nbase)
        w("\n[N ≈ %d,  N^(1/3)=%d]" % (Nbase, n13))
        for c in (14.0, 16.0):
            w("\n  c = %.0f  (p ≈ %d)" % (c, int(c * n13)))
            w("  %-4s %-8s %-6s %-6s %-7s %-6s %-9s %-22s %-9s" %
              ("#", "p", "k_hit", "k_rd", "d", "W", "u,v 分配", "接近度排名", "gap"))
            got = 0
            tries = 0
            while got < 6 and tries < 400:
                tries += 1
                p = L.prime_near(int(c * n13 * (1.0 + 0.004 * got)))
                q = L.prime_near(int(Nbase / p * (1.0 + 0.03 * got)))
                N = p * q
                if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                    continue
                g, k, a, b = run_kwin(N)
                if g is None or N % g != 0:
                    continue
                got += 1
                m = 4 * k * N
                u, v = a - b, a + b
                assert u * v == m, "uv != 4kN"
                k_rd = max(1, int(round(q / p)))
                a0 = isqrt(m)
                if a0 * a0 < m:
                    a0 += 1
                d = a - a0
                wd = L.icbrt(N) // (2 * k) + 1
                lab = label_partition(u, k, p, q)
                rank, tot, uu, vv = pairs_rank(m, abs(v - u))
                w("  %-4d %-8d %-6d %-6d %-7d %-6d %-9s %-22s %-9d" %
                  (got, p, k, k_rd, d, wd, "u=%d" % u if len(str(u)) > 8 else str((u, v)),
                   lab, abs(v - u)))

    w("\n读法：k_rd = round(q/p) 是单点形式的预测；k_hit 与之不同即'跳离'。")
    w("      u,v 分配一列给出 {2,2,k,p,q} 的二分组；接近度排名 = |v-u| 在所有因子对中的升序名次。")
    txt = "\n".join(out)
    print("")
    with open("probe_lehman_paths_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
