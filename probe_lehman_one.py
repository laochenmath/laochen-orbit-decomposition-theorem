# -*- coding: utf-8 -*-
"""
probe_lehman_one.py -- 极端检验：每 k 只试 a0=ceil(2*sqrt(kN)) 一个值（w=0），
全档（p 从 N^(1/3) 到 sqrtN）扫是否有漏解；并记录需要的 |a-a0| 与符号。
若 w=0 全档成立，则总账 = 试除 π(N^(1/3)) + k* 次 (k*=N/p^2) —— 即 Theta(N^(1/3))。
"""
import math
import random
import sys
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def probe(N, rng=0):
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
        for d in range(0, rng + 1):          # 只往上看 rng 步
            a = a0 + d
            ops += 1
            b2 = a * a - m
            if b2 < 0:
                continue
            b = isqrt(b2)
            if b * b == b2:
                g = gcd(a + b, N)
                if 1 < g < N:
                    return g, ops, k, d, "lehman"
                g = gcd(a - b, N)
                if 1 < g < N:
                    return g, ops, k, d, "lehman"
    return None, ops, 0, None, "none"


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    random.seed(20270103)
    w("=" * 84)
    w("probe_lehman_one.py  每 k 只试 a0（w=0）：全档命中率 + 所需步数")
    w("=" * 84)
    w("%-9s %-9s %-6s %-7s %-9s %-11s %-14s" %
      ("N≈", "p 档", "样本", "漏解", "k*/n13", "总ops/N^1/3", "d 取值分布"))

    for Nbase in (10 ** 8, 10 ** 9, 10 ** 10, 10 ** 11):
        for exlo, exhi in ((0.333, 0.34), (0.34, 0.40), (0.40, 0.45), (0.45, 0.501)):
            cnt = 60 if Nbase <= 10 ** 10 else 30
            done = fails = 0
            ds = {}
            opmax = 0
            kmaxr = 0
            n13 = L.icbrt(Nbase)
            while done < cnt:
                p = L.prime_near(int(Nbase ** random.uniform(exlo, exhi)))
                q = L.prime_near(max(p + 2, int(Nbase * random.uniform(1.0, 1.2) / p)))
                N = p * q
                if p <= n13 or p > isqrt(N):
                    continue
                g, ops, k, d, st = probe(N, rng=0)
                done += 1
                if g is None or N % g != 0:
                    fails += 1
                    continue
                ds[d] = ds.get(d, 0) + 1
                opmax = max(opmax, ops)
                kmaxr = max(kmaxr, k / L.icbrt(N))
            w("%-9d %-9s %-6d %-7d %-9.2f %-11.2f %-14s" %
              (Nbase, "%.3f" % exlo, done, fails, kmaxr, opmax / L.icbrt(Nbase), str(sorted(ds.items()))))

    w("\n读法：漏解列全 0 且 d 只取 0 ⇒ 每 k 一个 a0 就够，总账 ≈ k* ~ N/p^2 ≤ N^(1/3)。")
    w("      只要任何一档出现漏解，w=0 就不成立，必须给窗口。")
    txt = "\n".join(out)
    print("")
    with open("probe_lehman_one_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
