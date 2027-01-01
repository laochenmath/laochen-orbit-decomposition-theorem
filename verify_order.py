# -*- coding: utf-8 -*-
"""Order 支数值门禁：模 48 的平方周期、步长复现步数、±a 陪集。

三种对象分清楚，不混：
  (1) 支级周期  ：对所有「偶 a」/「奇 a」/「全部 a」都成立的**最小** k
                  —— 这是筛子能用的量（筛子不知道具体的 a）。
  (2) 个别周期  ：某一个具体 a 自己的最小 k，可更小（副产品，不作定理）。
  (3) 复现步数  ：步长 s=6 时，走 L 步指纹复现，L = 支级周期 / gcd(支级周期, 6)。

全部门禁写成断言，任一不成立即 FAIL、退出码非零。
"""

import sys
from math import gcd

M = 48
S = 6

OUT = []


def log(s=""):
    OUT.append(s)
    print(s)


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(n + 1) if sieve[i]]


def period_on(pred, m=M):
    """支级周期：所有满足 pred 的 a（取 a in 0..m-1）都成立的最小 k。"""
    for k in range(1, m + 1):
        if all(((a + k) * (a + k) - a * a) % m == 0 for a in range(m) if pred(a)):
            return k
    return None


def period_fail_list(pred, m=M, kmax=None):
    """列出每个 k（1..kmax）是否成立，用于给出最小性的逐步证据。"""
    kmax = kmax or m
    rows = []
    for k in range(1, kmax + 1):
        ok = all(((a + k) * (a + k) - a * a) % m == 0 for a in range(m) if pred(a))
        rows.append((k, ok))
    return rows


def indiv_period(a, m=M):
    for k in range(1, m + 1):
        if ((a + k) * (a + k) - a * a) % m == 0:
            return k
    return None


def steps_for(period, s=S):
    """走几步指纹复现：最小 L>=1 使 s*L 是 period 的倍数。"""
    g = gcd(period, s)
    return period // g


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    ps = primes_upto(bound)
    cases = 0
    even_n = 0
    odd_n = 0
    bad = 0

    indiv_even = {}
    indiv_odd = {}
    solsize = {}
    sym_fail = 0

    for i, p in enumerate(ps):
        if p == 2:
            continue
        for q in ps[i:]:
            if q < 3:
                continue
            N = p * q
            if N % 3 == 0:
                continue
            if p == q:
                a, b = p, 0
            else:
                a, b = (p + q) // 2, (q - p) // 2
            cases += 1
            if a * a - b * b != N:
                bad += 1
                continue
            if a % 2 == 0:
                even_n += 1
                ip = indiv_period(a)
                indiv_even[ip] = indiv_even.get(ip, 0) + 1
            else:
                odd_n += 1
                ip = indiv_period(a)
                indiv_odd[ip] = indiv_odd.get(ip, 0) + 1

            # 陪集：给定 a² 的模 48 值，根集在 r -> M-r 下封闭
            t = (a * a) % M
            sol = [r for r in range(M) if (r * r) % M == t]
            solset = set(sol)
            if (a % M) not in solset:
                bad += 1
            for r in sol:
                if (M - r) % M not in solset:
                    sym_fail += 1
            solsize[len(sol)] = solsize.get(len(sol), 0) + 1

    log("=" * 74)
    log("Order 支数值门禁（模 48，步长 6）")
    log("样本：p<=q<=%d 的奇素数对，3∤N，共 %d 例（偶支 %d / 奇支 %d），费马量自证失败 %d"
        % (bound, cases, even_n, odd_n, bad))
    log("=" * 74)

    # ---- 1. 支级周期 ----
    p_all = period_on(lambda a: True)
    p_even = period_on(lambda a: a % 2 == 0)
    p_odd = period_on(lambda a: a % 2 == 1)
    log("")
    log("[1] 支级周期（对所有该类 a 成立的最小 k）")
    log("    全支  k = %s" % p_all)
    log("    偶支  k = %s" % p_even)
    log("    奇支  k = %s" % p_odd)
    ok1 = (p_all == 24 and p_even == 12 and p_odd == 24)
    log("    断言 全支=24、偶支=12、奇支=24 ：%s" % ("PASS" if ok1 else "FAIL"))

    log("")
    log("    [1a] 偶支上 k 的逐步通过情况（k=1..12），用于最小性证据")
    for k, ok in period_fail_list(lambda a: a % 2 == 0, kmax=12):
        mark = "通过" if ok else "戳穿"
        log("        k=%2d  %s" % (k, mark))
    pass

    log("")
    log("    [1b] 奇支上 k 的逐步通过情况（k=1..24，只列关键档）")
    key_ks = [6, 8, 12, 16, 20, 24]
    rows = dict(period_fail_list(lambda a: a % 2 == 1, kmax=24))
    for k in key_ks:
        log("        k=%2d  %s" % (k, "通过" if rows[k] else "戳穿"))

    # ---- 2. 复现步数 ----
    L_even, L_odd = steps_for(p_even), steps_for(p_odd)
    log("")
    log("[2] 步长 s=6 的复现步数 L = 周期 / gcd(周期,6)")
    log("    偶支：L = %d/ gcd(%d,6) = %d 步" % (p_even, p_even, L_even))
    log("    奇支：L = %d/ gcd(%d,6) = %d 步" % (p_odd, p_odd, L_odd))
    ok2 = (L_even == 2 and L_odd == 4)
    log("    断言 偶支 2 步、奇支 4 步 ：%s" % ("PASS" if ok2 else "FAIL"))
    log("    对照：不分档走满一个模 48 圈 48/6 = 8 步；偶支折叠比 %.1f，奇支折叠比 %.1f"
        % ((M // S) / L_even, (M // S) / L_odd))

    # ---- 3. 个别周期分布 ----
    def dist(d, total):
        items = sorted(d.items(), key=lambda kv: (kv[0] is None, kv[0]))
        s = " , ".join("k=%s:%d(%.1f%%)" % (k, v, 100.0 * v / total) for k, v in items)
        return s

    log("")
    log("[3] 个别周期分布（每个具体 a 自己的最小 k，可小于支级周期）")
    log("    偶支 %d 例：" % even_n)
    log("      " + dist(indiv_even, even_n))
    log("    奇支 %d 例：" % odd_n)
    log("      " + dist(indiv_odd, odd_n))
    over_even = sum(v for k, v in indiv_even.items() if k is None or k > p_even)
    over_odd = sum(v for k, v in indiv_odd.items() if k is None or k > p_odd)
    log("    越界（个别周期大于支级周期）偶支 %d / 奇支 %d" % (over_even, over_odd))

    # ---- 4. 陪集 ----
    log("")
    log("[4] 陪集：给定 t = a^2 mod 48，根集 S = {r : r^2 = t}，是否在 r -> 48-r 下封闭")
    log("    |S| 分布：" + " , ".join("|S|=%d:%d 例" % (k, v) for k, v in sorted(solsize.items())))
    log("    对称性破例数：%d" % sym_fail)
    ok4 = (sym_fail == 0)
    log("    断言 对称封闭且 a mod 48 恒在根集内 ：%s" % ("PASS" if ok4 else "FAIL"))

    # ---- 总结 ----
    log("")
    ok = ok1 and ok2 and ok4 and bad == 0 and over_even == 0 and over_odd == 0
    log("=" * 74)
    log("总判定：%s" % ("PASS" if ok else "FAIL"))
    log("=" * 74)

    with open("verify_order_output.txt", "w", encoding="utf-8") as f:
        f.write("\n".join(OUT) + "\n")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
