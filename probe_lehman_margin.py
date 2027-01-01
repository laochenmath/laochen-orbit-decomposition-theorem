# -*- coding: utf-8 -*-
"""
probe_lehman_margin.py -- 最坏档（p ≈ N^(1/3)）上测 lin 窗的余量：
对每个实例记录命中 k 处"实需步数 need"与"lin 窗 W(k)"，算 margin = W(k) - need。
margin < 0 就会漏解（算法继续加 k、永不命中，最终误判为素数）。
只测余量，不改算法。
"""
import math
import random
import sys
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def run(N, rule):
    n13 = L.icbrt(N)
    ops = 0
    for p in L.PRIMES:
        if p > n13:
            break
        ops += 1
        if N % p == 0:
            return p, ops, 0, 0, "trial"
    for k in range(1, n13 + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        w = (n13 // (2 * k) + 1) if rule == "lin" else (n13 // (2 * isqrt(k)) + 1)
        need = None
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
                    return g, ops, k, w - d, "lehman"
                g = gcd(a - b, N)
                if 1 < g < N:
                    return g, ops, k, w - d, "lehman"
    return None, ops, 0, None, "none"


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    random.seed(20270102)
    w("=" * 78)
    w("probe_lehman_margin.py  最坏档 p≈N^(1/3) 上 lin 窗余量")
    w("=" * 78)
    w("%-10s %-6s %-6s %-10s %-12s %-12s %-10s" %
      ("N≈", "样本", "漏解", "k_hit 范围", "W(k_hit) 最小", "need 最大", "margin 最小"))

    for Nbase in (10 ** 9, 10 ** 10, 10 ** 11):
        cnt = 150
        fails = 0
        done = 0
        kmin, kmax = 10 ** 9, 0
        wmin = 10 ** 9
        needmax = 0
        mmin = 10 ** 9
        while done < cnt:
            n13 = L.icbrt(Nbase)
            p = L.prime_near(int(n13 * random.uniform(1.00, 1.05)))
            if p <= n13:
                p = L.prime_near(n13 * 1.01)
            q = L.prime_near(max(p + 2, int(Nbase * random.uniform(1.0, 1.3) / p)))
            N = p * q
            if p <= L.icbrt(N) or p > isqrt(N):
                continue
            g, ops, k, margin, st = run(N, "lin")
            done += 1
            if g is None or N % g != 0:
                fails += 1
                continue
            kmin = min(kmin, k)
            kmax = max(kmax, k)
            wmin = min(wmin, margin + (0 if margin is None else 0) + (L.icbrt(N) // (2 * k) + 1) - (L.icbrt(N) // (2 * k) + 1))
            wmin = min(wmin, L.icbrt(N) // (2 * k) + 1)
            needmax = max(needmax, (L.icbrt(N) // (2 * k) + 1) - margin)
            mmin = min(mmin, margin)
        w("%-10d %-6d %-6d %-10s %-12d %-12d %-10d" %
          (Nbase, done, fails, "%d-%d" % (kmin, kmax), wmin, needmax, mmin))

    w("\nmargin = W(k_hit) - need（剩余预算）；margin=0 表示恰好用尽，margin<0 会漏解。")
    txt = "\n".join(out)
    print("")
    with open("probe_lehman_margin_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
