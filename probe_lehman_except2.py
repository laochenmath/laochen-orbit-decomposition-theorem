# -*- coding: utf-8 -*-
"""
probe_lehman_except2.py -- E_c 扩样(每档 500) + 高端(c 推到 N^(1/6))
判据仍全精确整数式：d = k_a*q+k_b*p - ceil(2*sqrt(kN))，W = ceil(N^(1/3)/k)，0<=d<=W。
快速枚举（每个 k_a 只在 k_b0=round(k_a*q/p) 附近扫有限格）+ 与蛮力逐例自检。
c 的合法上限是 N^(1/6)（p<=sqrt(N) 要求）。
"""
import sys
from math import isqrt, sqrt

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def divisor_lists(n):
    divs = [[] for _ in range(n + 1)]
    for a in range(1, n + 1):
        for b in range(a, n + 1, a):
            divs[b].append(a)
    return divs


def brute_count(N, p, q, divs, n):
    tot = 0
    for k in range(1, n + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        W = n // k + 1
        for ka in divs[k]:
            kb = k // ka
            d = ka * q + kb * p - a0
            if 0 <= d <= W:
                tot += 1
    return tot


def fast_count(N, p, q, n, cmax):
    tot = 0
    kamax = min(cmax + 1, n)
    for ka in range(1, kamax + 1):
        kb0 = max(1, round(ka * q / p))
        if kb0 > n // ka:
            kb0 = n // ka
        if kb0 < 1:
            continue
        delta = int(2.0 * sqrt(q * n / kb0) / p) + 4
        for kb in range(max(1, kb0 - delta), kb0 + delta + 1):
            k = ka * kb
            if k > n:
                continue
            m = 4 * k * N
            a0 = isqrt(m)
            if a0 * a0 < m:
                a0 += 1
            d = ka * q + kb * p - a0
            if 0 <= d <= (n // k + 1):
                tot += 1
    return tot


def scan(Nbase, cs, per, divs=None, selfcheck=False):
    n = L.icbrt(Nbase)
    rows = []
    for c in cs:
        if c > isqrt(Nbase) // n:
            continue
        cnts = []
        got = 0
        i = 0
        while got < per and i < per * 6:
            i += 1
            p = L.prime_near(int(c * n * (1.0 + 0.6 * i / per)))
            q = L.prime_near(int(Nbase / p))
            N = p * q
            if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                continue
            got += 1
            cnts.append(fast_count(N, p, q, L.icbrt(N), int(c) + 1))
        if not cnts:
            continue
        z = sum(1 for t in cnts if t == 0)
        rows.append((c, len(cnts), z, sum(cnts) / len(cnts), min(cnts),
                     (z + 1) / (len(cnts) + 2)))
    return rows


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 118)
    w("probe_lehman_except2.py  E_c 扩样 + 高端")
    w("=" * 118)

    # ---------- 自检：快速枚举 == 蛮力 ----------
    w("\n[自检：快速枚举 vs 蛮力，N=1e9/1e11 各 4 例]")
    okc = 0
    totc = 0
    for Nbase in (10 ** 9, 10 ** 11):
        n = L.icbrt(Nbase)
        divs = divisor_lists(n)
        for c in (16.0, 32.0):
            for j in range(2):
                p = L.prime_near(int(c * n * (1.0 + 0.01 * j)))
                q = L.prime_near(int(Nbase / p))
                N = p * q
                nb = L.icbrt(N)
                a = fast_count(N, p, q, nb, int(c) + 1)
                b = brute_count(N, p, q, divs, nb)
                totc += 1
                if a == b:
                    okc += 1
                w("  c=%-4.0f p=%-9d 快速=%-3d 蛮力=%-3d %s" % (c, p, a, b, "PASS" if a == b else "FAIL"))
    w("  自检 %d/%d PASS" % (okc, totc))

    # ---------- 扩样 2500 例 ----------
    w("\n[扩样：每档 500 例]")
    w("%-6s %-6s %-6s %-8s %-9s %-8s %-10s" %
      ("N", "c", "例数", "零例", "min", "mean", "mu 上界"))
    for Nbase in (10 ** 9, 10 ** 11):
        for r in scan(Nbase, (16, 24, 32, 48, 64), 500):
            w("%-6.0e %-6d %-6d %-8d %-9d %-8.2f %-10.4f" %
              (Nbase, r[0], r[1], r[2], r[4], r[3], r[5]))

    # ---------- 高端 ----------
    w("\n[高端：c 推到 N^(1/6)]")
    w("%-6s %-7s %-8s %-6s %-6s %-8s %-9s %-8s %-10s" %
      ("N", "N^(1/6)", "c", "例数", "零例", "min", "mean", "c 实测", "mu 上界"))
    for Nbase, cs in ((10 ** 13, (80, 120, 147)), (10 ** 15, (200, 280, 316))):
        for r in scan(Nbase, cs, 120):
            w("%-6.0e %-7d %-8d %-6d %-6d %-8d %-9.2f %-8s %-10.4f" %
              (Nbase, isqrt(Nbase) // L.icbrt(Nbase), r[0], r[1], r[2], r[4], r[3],
               "%.0f" % r[0], r[5]))

    txt = "\n".join(out)
    print("")
    with open("probe_lehman_except2_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
