# -*- coding: utf-8 -*-
"""
probe_lehman_ratio.py -- 临界区加密扫描：p ∈ [4,16]·N^(1/3)
记录命中那一刻的真实余量 margin = W(k_hit) - steps_hit（整数，非估计），
并同时记录解析比值 W/d（d=(sqrt(kp)-sqrt(q))^2 的整数版）。
目的：确定 W/d 的最低点落在哪个 c = p/N^(1/3)，值是 >=1 还是 <1。
"""
import math
import random
import sys
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def run_kwin(N):
    """k 窗算法，返回 (factor, k_hit, steps_hit, W_hit, ops)。"""
    n13 = L.icbrt(N)
    for p in L.PRIMES:
        if p > n13:
            break
        if N % p == 0:
            return p, 0, 0, 0, 0
    ops = 0
    for k in range(1, n13 + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        w = n13 // (2 * k) + 1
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


def analytic(N, p, q):
    """解析：k*=nearest(q/p)，d_est=(sqrt(kp)-sqrt(q))^2，W=ceil(N^(1/3)/(2k*))。"""
    k = max(1, int(round(q / p)))
    kp = k * p
    a_star = kp + q
    a0 = isqrt(4 * k * N)
    if a0 * a0 < 4 * k * N:
        a0 += 1
    d_int = a_star - a0
    n13 = L.icbrt(N)
    W = n13 // (2 * k) + 1
    return k, d_int, W, abs(kp - q)


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    random.seed(20270104)
    w("=" * 96)
    w("probe_lehman_ratio.py  临界区 p∈[4,16]·N^(1/3)：实测 margin（整数） vs 解析 W/d")
    w("=" * 96)

    for Nbase in (10 ** 9, 10 ** 11):
        n13 = L.icbrt(Nbase)
        w("\n[N ≈ %d,  N^(1/3) = %d]" % (Nbase, n13))
        w("%-6s %-9s %-6s %-9s %-8s %-8s %-8s %-7s %-8s" %
          ("c", "p", "样本", "k_hit 中位", "steps 最大", "margin 最小", "margin 中位", "漏解", "解析W/d 最小"))
        for c in (3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 12.0, 14.0, 16.0, 20.0):
            cnt = 24
            done = fails = 0
            margins, ratios, kds, steps_all = [], [], [], []
            while done < cnt:
                p = L.prime_near(int(c * n13))
                q = L.prime_near(max(p + 2, int(Nbase * random.uniform(1.0, 1.15) / p)))
                N = p * q
                if p <= L.icbrt(N) or p > isqrt(N):
                    continue
                done += 1
                g, k, st, Wd, ops = run_kwin(N)
                if g is None or N % g != 0:
                    fails += 1
                    continue
                margins.append(Wd - st)
                steps_all.append(st)
                kds.append(k)
                k2, d_int, W2, r = analytic(N, p, q)
                ratios.append((W2 / d_int) if d_int > 0 else float("inf"))
            if margins:
                w("%-6.1f %-9d %-6d %-9d %-8d %-8d %-8.2f %-7d %-8.2f" %
                  (c, int(c * n13), done, sorted(kds)[len(kds) // 2],
                   max(steps_all), min(margins),
                   sorted(margins)[len(margins) // 2], fails, min(ratios)))

    w("\n注：'margin≤' 是实测最小值（W(k_hit) - steps_hit，整数）；'解析W/d' 是同一实例的解析比值最小值。")
    w("    margin < 0 会漏解；解析比值 < 1 只是预警，是否真漏要看实测列。")

    txt = "\n".join(out)
    print("")
    with open("probe_lehman_ratio_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
