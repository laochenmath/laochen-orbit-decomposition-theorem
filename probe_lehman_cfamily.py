# -*- coding: utf-8 -*-
"""
probe_lehman_cfamily.py
① 紧档 c=3,5：枚举 k 的拆分 k_a*k_b=k，算 C 族 d_C 与余量，看能否把 margin 翻正（对比只看 A/B 的基线）。
② eps 取数：同一批实例上测 min |k_a*q - k_b*p|（k<=N^(1/3), k_a*k_b=k），给出 eps_min/p 的尺度。
只算不猜。
"""
import sys
from math import isqrt

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def divisors(n):
    ds = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            ds.append(i)
            if i != n // i:
                ds.append(n // i)
        i += 1
    return sorted(ds)


def a0_of(k, N):
    m = 4 * k * N
    a0 = isqrt(m)
    if a0 * a0 < m:
        a0 += 1
    return a0


def families(N, p, q, kmax, num, den):
    """返回 (A/B 族最佳 margin, C 族最佳 margin, C 处 eps, 位置)"""
    best_ab = None
    best_c = None
    eps_at_best = None
    pos = None
    for k in range(1, kmax + 1):
        W = kmax * num // (den * k) + 1
        a0 = a0_of(k, N)
        # A: (2kp, 2q)
        aA = (2 * k * p + 2 * q) // 2
        dA = aA - a0
        if dA >= 0:
            mgn = W - dA
            if best_ab is None or mgn > best_ab:
                best_ab = mgn
        # B: (4q, kp)
        uB, vB = 4 * q, k * p
        if (uB + vB) % 2 == 0:
            aB = (uB + vB) // 2
            dB = aB - a0
            if dB >= 0:
                mgn = W - dB
                if best_ab is None or mgn > best_ab:
                    best_ab = mgn
        # C: 任意拆分
        for ka in divisors(k):
            kb = k // ka
            aC = ka * q + kb * p
            dC = aC - a0
            if dC < 0:
                continue
            mgn = W - dC
            if best_c is None or mgn > best_c:
                best_c = mgn
                eps_at_best = abs(ka * q - kb * p)
                pos = (k, ka, kb, dC, W)
    return best_ab, best_c, eps_at_best, pos


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 104)
    w("probe_lehman_cfamily.py  ① 紧档 c=3,5 的 C 族补位   ② eps_min 取数")
    w("=" * 104)

    for Nbase in (10 ** 9, 10 ** 11):
        n13 = L.icbrt(Nbase)
        for c in (3.0, 5.0, 8.0):
            w("\n[N≈%d, c=%.0f]  W 取 ceil(N^(1/3)/k)" % (Nbase, c))
            w("%-4s %-9s %-6s %-10s %-10s %-8s %-16s %-10s %-12s" %
              ("#", "p", "kmax", "A/B 最佳 margin", "C 最佳 margin", "翻正?", "(k,ka,kb,dC)", "eps_min", "eps_min/p"))
            cnt = 0
            i = 0
            stat = {"ab_neg": 0, "c_pos": 0}
            while cnt < 10 and i < 400:
                i += 1
                p = L.prime_near(int(c * n13 * (1.0 + 0.004 * i)))
                q = L.prime_near(int(Nbase / p * (1.0 + 0.02 * i)))
                N = p * q
                if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                    continue
                kmax = L.icbrt(N)
                mab, mc, eps, pos = families(N, p, q, kmax, 1, 1)
                cnt += 1
                if mab is not None and mab <= 0:
                    stat["ab_neg"] += 1
                if mc is not None and mc > 0:
                    stat["c_pos"] += 1
                w("%-4d %-9d %-6d %-10s %-10s %-8s %-16s %-10d %-12.4f" %
                  (cnt, p, kmax, str(mab), str(mc),
                   "Y" if (mc is not None and mc > 0 and (mab is None or mab <= 0)) else "-",
                   str(pos[:4]) if pos else "-",
                   eps if eps is not None else -1,
                   (eps / p) if eps else -1))
            w("  小结：A/B 最佳 margin<=0 的实例 %d 个；C 最佳 margin>0 的实例 %d 个（共 %d）"
              % (stat["ab_neg"], stat["c_pos"], cnt))

    w("\n说明：margin = W - d，>0 为严格余量；'翻正'列只在 A/B 紧（margin<=0）且 C 严格正时标 Y。")
    w("      eps_min = min |k_a q - k_b p| 在 k<=N^(1/3)、k_a k_b=k 上取到的最小值。")
    txt = "\n".join(out)
    print("")
    with open("probe_lehman_cfamily_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
