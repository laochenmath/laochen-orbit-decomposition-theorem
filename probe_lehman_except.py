# -*- coding: utf-8 -*-
"""
probe_lehman_except.py -- 例外集 E_c 的实测测度
E_c = {p 素数 : 全部 k_a <= c 段皆空}，判据用精确整数式：
  rho = k_a*q - k_b*p,  窗 |rho| <= 2*sqrt(q*n/k_b)  <=>  d = k_a*q + k_b*p - ceil(2*sqrt(k*n)) in [0, W(k)]
同时记录 frac(q/p) 与 0.5 的距离，检验"半整数共振"假设。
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


def count_pairs(N, p, q, divs, n):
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


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 112)
    w("probe_lehman_except.py  E_c 的实测测度 + 半整数共振检验")
    w("=" * 112)

    for Nbase in (10 ** 9, 10 ** 11):
        n = L.icbrt(Nbase)
        divs = divisor_lists(n)
        w("\n[N≈%d, n=N^(1/3)=%d, 每档 100 个 p]" % (Nbase, n))
        w("%-6s %-8s %-8s %-6s %-9s %-9s %-9s %-10s" %
          ("c", "mean cnt", "min cnt", "零例", "μ(E_c)上界", "低计数p的半整数距", "全p半整数距均值", "相关系数"))
        cmax = L.icbrt(Nbase) and int(isqrt(Nbase) // L.icbrt(Nbase))   # N^(1/6)
        for c in [x for x in (16.0, 24.0, 32.0, 48.0, 64.0, 100.0) if x <= cmax]:
            cnts = []
            halves = []
            i = 0
            got = 0
            while got < 100 and i < 400:
                i += 1
                p = L.prime_near(int(c * n * (1.0 + 0.0012 * i)))
                q = L.prime_near(int(Nbase / p))
                N = p * q
                if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                    continue
                got += 1
                t = count_pairs(N, p, q, divs, L.icbrt(N))
                cnts.append(t)
                fr = q / p
                halves.append(abs((fr - int(fr)) - 0.5))
            zeros = sum(1 for t in cnts if t == 0)
            if not cnts:
                continue
            order = sorted(range(len(cnts)), key=lambda j: cnts[j])[:10]
            low_half = sum(halves[j] for j in order) / len(order)
            all_half = sum(halves) / len(halves)
            # 相关系数（count 与 半整数距离，负相关即"贴 0.5 则计数低"）
            mc = sum(cnts) / len(cnts)
            mh = sum(halves) / len(halves)
            cov = sum((cnts[j] - mc) * (halves[j] - mh) for j in range(len(cnts)))
            sdc = sqrt(sum((t - mc) ** 2 for t in cnts) / len(cnts)) + 1e-12
            sdh = sqrt(sum((h - mh) ** 2 for h in halves) / len(halves)) + 1e-12
            r = cov / (len(cnts) * sdc * sdh)
            w("%-6.1f %-8.2f %-8d %-6s %-9.4f %-9.3f %-9.3f %-10.3f" %
              (c, mc, min(cnts), "%d/100" % zeros, (zeros + 1) / (len(cnts) + 2),
               low_half, all_half, r))

    w("\n判据：若 μ(E_c)≈0/100 且相关系数为负，则例外集集中在 q/p 贴半整数处；")
    w("      上界取 (zeros+1)/(n+2)（Jeffreys 型）作保守估计。")

    txt = "\n".join(out)
    print("")
    with open("probe_lehman_except_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
