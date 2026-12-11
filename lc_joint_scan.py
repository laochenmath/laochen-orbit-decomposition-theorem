# -*- coding: utf-8 -*-
"""
lc_joint_scan.py  ——  联合模数 vs 精确试除次数（模 7、模 11 收口）

轨道定义（与论文 §8 通用框架、Lean 的 OrbitMod / mem_sqRes 一致）：
    B_m(N) = { b mod m : 存在 a,  a^2 = b^2 + N  (mod m) }
即 b^2 + N 在模 m 下是二次剩余或 0。m=3 时退化为论文的 B(N)（密度 1/3 或 2/3）。

计数口径（用推论 4.7，不用 (N-25)/10 估）：
    6k±1 型合数 N 的首中步数 sigma(N) = (N/u* - u*)/2,
    u* = max{ u : u | N, 2 <= u, u^2 <= N }。
    一次"试除" = 扫到一个通过全部模数筛的 b。
    exact(N; M) = #{ b in [0, sigma(N)] : 对所有 m in M, b mod m in B_m(N) }
    —— 周期 P = lcm(M) 上逐余类精确计数，不是密度估计。

四组配置：{3} / {3,8} / {3,8,7} / {3,8,7,11}，联合模 3 / 24 / 168 / 1848。
"""
from math import gcd, isqrt

LIM = 100_000


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
        i += 1
    return [i for i in range(n + 1) if s[i]]


PR = primes_upto(LIM)
PS = set(PR)


def sqres_set(m):
    return {(x * x) % m for x in range(m)}


def orbit_set(N, m):
    """B_m(N) = { b mod m : b^2 + N 是模 m 的二次剩余或 0 }"""
    Q = sqres_set(m)
    return [b for b in range(m) if (b * b + N) % m in Q]


def chan_count(N, m):
    """通道数 = 轨道上 b^2 mod m 的不同取值个数（= 不同 a^2 通道个数）"""
    return len({(b * b + N) % m for b in orbit_set(N, m)})


def usigma(N):
    r = isqrt(N)
    for u in range(r, 1, -1):
        if N % u == 0:
            return u, (N // u - u) // 2
    return None, None


def exact_count(N, sigma, ms, P, pat):
    q, rem = divmod(sigma + 1, P)
    small = sum(1 for r in pat if r < rem)
    return q * len(pat) + small


def lcm(a, b):
    return a // gcd(a, b) * b


def main():
    comp = [N for N in range(5, LIM + 1)
            if N % 2 == 1 and N % 3 != 0 and N not in PS]
    print("=" * 74)
    print("样本：6k±1 型合数 %d 个（5 ~ %d）" % (len(comp), LIM))
    print("轨道定义：b mod m 使 b^2+N 为模 m 二次剩余或 0")
    print("=" * 74)

    # ---- M5 / M6：模 7、模 11 ----
    for tag, m in (("M5", 7), ("M6", 11)):
        print("\n--- %s  模 %d 的 |B_%d(N)| 与通道数 ---" % (tag, m, m))
        print("  N%%%-2d  |B|  通道数   个数(合数域)   密度" % m)
        tab = {}
        for N in comp:
            k = (N % m, len(orbit_set(N, m)), chan_count(N, m))
            tab[k] = tab.get(k, 0) + 1
        for k in sorted(tab):
            print("    %2d     %2d      %d        %6d       %.4f"
                  % (k[0], k[1], k[2], tab[k], k[1] / m))
        tot = sum(k[1] * v for k, v in tab.items())
        print("  平均 |B| = %.4f / %d  ->  平均密度 %.5f"
              % (tot / len(comp), m, tot / len(comp) / m))
        print("  通道数集合 = %s" % sorted({k[2] for k in tab}))

    # ---- T20：闭式 |B_p| = (p-1+t)/2 ----
    print("\n--- T20  闭式核对  |B_p(N)| = (p-1+t)/2,  t = 2 if (-N) 为模 p 二次剩余 else 0 ---")
    for p in (3, 5, 7, 11):
        Qnz = sorted({(x * x) % p for x in range(1, p)})
        bad = 0
        for N in comp:
            if N % p == 0:
                continue
            t = 2 if ((-N) % p) in Qnz else 0
            if len(orbit_set(N, p)) != (p - 1 + t) // 2:
                bad += 1
        nz = [len(orbit_set(N, p)) for N in comp if N % p != 0]
        print("  p=%2d  QR={%-12s}  p∤N 样本 %5d  违反 %d 例  平均 |B| = %.4f (理论 (p-1+1)/2 = %.1f)"
              % (p, ",".join(map(str, Qnz)) + "}", len(nz), bad, sum(nz) / len(nz), (p - 1 + 1) / 2))

    print("\n--- T20'  平均密度：闭式 (p-1+E t)/2 / p，p∤N 时恒为 1/2，与实测对照 ---")
    for p in (3, 5, 7, 11):
        nz = [len(orbit_set(N, p)) for N in comp if N % p != 0]
        print("  p=%2d  p∤N 实测 %.5f   闭式 0.50000   |差| %.5f    (p|N 时密度 1，样本占比 %.2f%%)"
              % (p, sum(nz) / len(nz) / p, abs(sum(nz) / len(nz) / p - 0.5),
                 100 * sum(1 for N in comp if N % p == 0) / len(comp)))

    # ---- T21：四组配置精确计数 ----
    CFG = [("模 3",        [3]),
           ("模 3+8",      [3, 8]),
           ("模 3+8+7",    [3, 8, 7]),
           ("模 3+8+7+11", [3, 8, 7, 11])]

    print("\n--- T21  精确试除总次数（区间 [0, sigma(N)]，逐 N 精确计数）---")
    print("  配置            联合模数   总试除次数     相对模3    密度积估计    精确/估计")
    res, base = [], None
    for name, ms in CFG:
        P = 1
        for m in ms:
            P = lcm(P, m)
        tot, est = 0, 0.0
        for N in comp:
            u, sg = usigma(N)
            pat = [r for r in range(P)
                   if all((r * r + N) % m in sqres_set(m) for m in ms)]
            tot += exact_count(N, sg, ms, P, pat)
            d = 1.0
            for m in ms:
                d *= len(orbit_set(N, m)) / m
            est += (sg + 1) * d
        if base is None:
            base = tot
        res.append((name, P, tot))
        print("  %-14s %6d   %11d   %7.4f   %11.1f   %.4f"
              % (name, P, tot, tot / base, est, tot / est))

    print("\n--- T22  逐级增量 ---")
    for i in range(1, len(res)):
        a, b = res[i - 1], res[i]
        print("  %-13s -> %-13s  乘数 %.4f   降幅 %.2f%%"
              % (a[0], b[0], b[2] / a[2], 100 * (1 - b[2] / a[2])))
    print("  理论：对 p ∤ N 的 N，加模 p 平均乘 1/2；对 p | N 的 N，模 p 完全失效（乘 1）。")
    print("  故预测乘数 = 1/2 + (1/2)·(p|N 部分的试除量占比)。模 8 那一步是 3/8（与 3 互素，纯几何）。")

    # ---- T23：加素模 p 的增益分解（p|N 无效 / p∤N 减半）----
    print("\n--- T23  加模 p 的增益分解：p|N 的一支模 p 完全失效（乘 1），p∤N 的一支乘 1/2 ---")
    for p, ms_before in ((7, [3, 8]), (11, [3, 8, 7])):
        ms_after = ms_before + [p]
        Pb, Pa = 1, 1
        for m in ms_before:
            Pb = lcm(Pb, m)
        for m in ms_after:
            Pa = lcm(Pa, m)
        acc = {True: [0, 0, 0], False: [0, 0, 0]}     # div -> [before, after, cnt]
        for N in comp:
            u, sg = usigma(N)
            pb = [r for r in range(Pb) if all((r * r + N) % m in sqres_set(m) for m in ms_before)]
            pa = [r for r in range(Pa) if all((r * r + N) % m in sqres_set(m) for m in ms_after)]
            d = (N % p == 0)
            acc[d][0] += exact_count(N, sg, ms_before, Pb, pb)
            acc[d][1] += exact_count(N, sg, ms_after, Pa, pa)
            acc[d][2] += 1
        tot = sum(v[0] for v in acc.values())
        print("  加模 %d：" % p)
        for d in (True, False):
            b0, a0, c = acc[d]
            print("    p|N = %-5s 样本 %5d (%5.2f%%)  乘数 %.4f"
                  % (d, c, 100 * c / len(comp), (a0 / b0) if b0 else float('nan')))
        ob = sum(v[1] for v in acc.values()) / sum(v[0] for v in acc.values())
        w = acc[True][0] / sum(v[0] for v in acc.values())
        pred = 0.5 + 0.5 * w
        print("    按样本数加权的 p|N 占比 %.2f%%；按试除量加权 %.2f%%"
              % (100 * acc[True][2] / len(comp), 100 * w))
        print("    实测总乘数 %.4f   预测 1/2+(1/2)·试除量占比 = %.4f   残差 %.4f"
              % (ob, pred, ob - pred))

    # ---- 单模参考 ----
    print("\n--- T22'  单模参考（同一口径）---")
    for name, ms in (("模 5", [5]), ("模 7", [7]), ("模 8", [8]), ("模 11", [11])):
        P = ms[0]
        tot = 0
        for N in comp:
            u, sg = usigma(N)
            pat = [r for r in range(P) if (r * r + N) % P in sqres_set(P)]
            tot += exact_count(N, sg, ms, P, pat)
        print("  %-8s 联合模 %2d   总试除 %11d   相对模3 %.4f" % (name, P, tot, tot / base))

    # ---- 通道数总表 ----
    print("\n--- 通道数总表（单通道 ⟺ 轨道上只有一个 a^2 值）---")
    for m in (3, 4, 5, 7, 8, 11, 16):
        tab = {}
        for N in comp:
            c = chan_count(N, m)
            tab[c] = tab.get(c, 0) + 1
        single = all(c == 1 for c in tab)
        print("  m=%2d  (m,通道数,个数) %-46s 恒单通道? %s"
              % (m, str(sorted(tab.items())), single))

    print("\n--- 曲线数据（CSV）---")
    print("label,joint_mod,total_exact,rel")
    for name, P, tot in res:
        print("%s,%d,%d,%.6f" % (name, P, tot, tot / base))

    # 导出给画图
    with open("lc_joint_curve_data.csv", "w", encoding="utf-8") as f:
        f.write("label,joint_mod,total_exact,rel,desc\n")
        desc = {"模 3": "仅模3", "模 3+8": "加模8（2-幂）",
                "模 3+8+7": "加模7（素数）", "模 3+8+7+11": "加模11（素数）"}
        for name, P, tot in res:
            f.write("%s,%d,%d,%.6f,%s\n" % (name, P, tot, tot / base, desc[name]))
    print("\n[已写出 lc_joint_curve_data.csv]")


if __name__ == "__main__":
    main()