# -*- coding: utf-8 -*-
"""
probe_lehman_total.py -- 全拆分并集的候选总数
任一拆分 k = k_a*k_b，给 a = k_a*q + k_b*p，b = |k_a*q - k_b*p|，a^2-b^2 = 4kpq = 4kN。
靶式 d = a - ceil(sqrt(4kN))；窗 W(k) = ceil(N^(1/3)/k)。
"可用候选" = 0 <= d <= W(k) 的 (k, k_a) 对。
理论：单族 k_a 的密度 L(k_a) = 4/sqrt(k_a*c)，并集 sum_{k_a<=c} L = 8（常数，与 c 无关）。
"""
import sys
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L
from probe_lehman_exact import exact_hit


def counts(N, p, q):
    n = L.icbrt(N)
    tot = 0
    per_ka = {}
    first = None
    for k in range(1, n + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        W = n // k + 1
        for ka in range(1, k + 1):
            if k % ka:
                continue
            kb = k // ka
            d = ka * q + kb * p - a0
            if 0 <= d <= W:
                tot += 1
                per_ka[ka] = per_ka.get(ka, 0) + 1
                if first is None:
                    first = (k, ka, kb, d, W)
    return tot, per_ka, first, n


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 112)
    w("probe_lehman_total.py  全拆分并集的可用候选数（每档 6 例）")
    w("理论：sum_{k_a} 4/sqrt(k_a c) = 8，与 c 无关")
    w("=" * 112)

    rows = []
    for Nbase in (10 ** 9, 10 ** 11):
        n13 = L.icbrt(Nbase)
        w("\n[N≈%d, N^(1/3)=%d, c 上限 N^(1/6)=%d]" % (Nbase, n13, isqrt(Nbase) // (n13)))
        w("%-5s %-9s %-6s %-7s %-8s %-8s %-9s %-8s" %
          ("c", "p", "k_bal", "总数", "首k", "首k_a", "首d/W", "实测k"))
        for c in (2.0, 8.0, 16.0, 24.0, 32.0, 48.0, 64.0, 100.0, 200.0, 400.0):
            got = 0
            i = 0
            while got < 6 and i < 400:
                i += 1
                p = L.prime_near(int(c * n13 * (1.0 + 0.004 * i)))
                q = L.prime_near(int(Nbase / p))
                N = p * q
                if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                    continue
                got += 1
                tot, per_ka, first, n = counts(N, p, q)
                kbal = max(1, round(q / p))
                hit = exact_hit(N)
                kh = hit[0] if hit else None
                if first:
                    fk, fka, fkb, fd, fW = first
                    w("%-5.1f %-9d %-6d %-7d %-8d %-8d %-9s %-8s" %
                      (c, p, kbal, tot, fk, fka, "%d/%d" % (fd, fW), str(kh)))
                    rows.append((c, tot, fka, fk, kh, kbal))
                else:
                    w("%-5.1f %-9d %-6d %-7d %-8s %-8s %-9s %-8s" %
                      (c, p, kbal, tot, "-", "-", "-", str(kh)))
                    rows.append((c, tot, None, None, kh, kbal))

    w("\n" + "=" * 112)
    w("汇总：c 档 | 平均候选总数 | 最小 | 理论 8 | 首候选的 k_a 分布 | 实测 k 是否等于理论首 k")
    w("%-6s %-12s %-6s %-8s %-16s %-8s" % ("c", "mean tot", "min", "理论", "首 k_a 分布", "一致/总"))
    for c in sorted(set(r[0] for r in rows)):
        rs = [r for r in rows if r[0] == c]
        tots = sorted(r[1] for r in rs)
        kas = {}
        for r in rs:
            if r[2] is not None:
                kas[r[2]] = kas.get(r[2], 0) + 1
        same = sum(1 for r in rs if r[3] is not None and r[3] == r[4])
        dist = ",".join("%d:%d" % (k, v) for k, v in sorted(kas.items()))
        w("%-6.1f %-12.2f %-6d %-8s %-16s %-8s" %
          (c, sum(tots) / len(tots), tots[0], "8", dist, "%d/%d" % (same, len(rs))))

    txt = "\n".join(out)
    print("")
    with open("probe_lehman_total_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
