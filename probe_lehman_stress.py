# -*- coding: utf-8 -*-
"""
probe_lehman_stress.py -- 1) lin 窗随机压力测试（是否漏解）；2) oracle 最小步数（任意窗规则的下限）；
3) 混合类交叉点重算（两种窗规则各算一遍）。
"""
import math
import random
import sys
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def lehman_window(N, wfun, oracle_p=None):
    """wfun(k) -> 内窗；oracle_p 给定时顺便记录"命中所需的最小步数"。"""
    n13 = L.icbrt(N)
    ops = 0
    for p in L.PRIMES:
        if p > n13:
            break
        ops += 1
        if N % p == 0:
            return p, ops, 0, "trial", 0
    for k in range(1, n13 + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        w = wfun(k, n13)
        need = 0
        for a in range(a0, a0 + w + 1):
            ops += 1
            need = a - a0
            b2 = a * a - m
            if b2 < 0:
                continue
            b = isqrt(b2)
            if b * b == b2:
                g = gcd(a + b, N)
                if 1 < g < N:
                    return g, ops, k, "lehman", need
                g = gcd(a - b, N)
                if 1 < g < N:
                    return g, ops, k, "lehman", need
    return None, ops, 0, "none", 0


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 78)
    w("probe_lehman_stress.py  压力测试 + oracle 下限")
    w("=" * 78)

    # ---------- 1) lin 窗随机压力 ----------
    random.seed(20270101)
    w("\n[1] lin 窗 W(k)=N^(1/3)/(2k) 随机压力测试（p 均匀落在 (N^(1/3), sqrtN]）")
    w("%-6s %-10s %-8s %-10s %-10s %-8s" % ("档", "N≈", "样本", "lin 漏解", "sqrt 漏解", "oracle 最坏步"))
    for Nbase, cnt in [(10 ** 7, 60), (10 ** 8, 60), (10 ** 9, 40)]:
        fail_lin = fail_sqrt = 0
        worst_need = 0
        done = 0
        tries = 0
        while done < cnt and tries < cnt * 40:
            tries += 1
            n13 = L.icbrt(Nbase)
            lo = int(n13 * 1.05)
            hi = isqrt(Nbase)
            if hi <= lo:
                continue
            p = L.prime_near(random.randint(lo, hi))
            if p > hi:
                continue
            q = L.prime_near(max(p + 2, int(Nbase * random.uniform(0.7, 1.3) / p)))
            N = p * q
            if not (L.icbrt(N) < p <= isqrt(N)):
                continue
            g1, _, k1, s1, need1 = lehman_window(N, lambda k, n13: max(1, n13 // (2 * k) + 1), p)
            if not (g1 and N % g1 == 0):
                fail_lin += 1
            g2, _, k2, s2, need2 = lehman_window(N, lambda k, n13: n13 // (2 * isqrt(k)) + 1, p)
            if not (g2 and N % g2 == 0):
                fail_sqrt += 1
            worst_need = max(worst_need, need2, need1)
            done += 1
        w("%-6s %-10d %-8d %-10d %-10d %-8d" % ("1e%d" % round(math.log10(Nbase)), Nbase, done, fail_lin, fail_sqrt, worst_need))

    # ---------- 2) 解析交叉点 ----------
    w("\n[2] 与混合类对比（worst band p≈N^(1/3)）")
    w("%-10s %-12s %-14s %-14s %-10s" % ("N", "T_hyb", "T_leh[sqrt]", "T_leh[lin]", "lin/hyb"))
    for N in (10 ** 6, 10 ** 9, 10 ** 12, 10 ** 15, 10 ** 18, 10 ** 21):
        n13 = round(N ** (1 / 3))
        kstar = max(1, N // (n13 * n13))
        t_sqrt = n13 + n13 * 2 * math.sqrt(kstar)
        t_lin = n13 + n13 * 0.5 * math.log(max(2, kstar))
        P = int(round(math.exp(0.520 * math.log(N) - 0.06)))
        t_hyb = P + N // (6 * P)
        w("%-10d %-12d %-14.0f %-14.0f %-10.2f" % (N, t_hyb, t_sqrt, t_lin, t_lin / t_hyb))

    w("\n[3] 结论所需：lin 窗总账 ≈ (N^(1/3)/2)·ln(N/p^2)，p≈N^(1/3) 时 ≈ (N^(1/3)/6)ln N")
    w("    sqrt 窗总账 ≈ N^(1/3)·2·sqrt(N/p^2)，p≈N^(1/3) 时 ≈ 2N^(1/2)")

    txt = "\n".join(out)
    with open("probe_lehman_stress_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
