# -*- coding: utf-8 -*-
"""探针：k 档能不能从 N 预判（而不是从 a 后验），以及合法步长到底是多少。

定义（与 Order.lean 一致）：
  k(a)      = 最小 t>0 使 48 | 2at + t^2          （a^2 mod 48 的平方周期）
  stride(a) = 最小 t>0 且 6|t 使 48 | 2at + t^2     （过 6 通道、且指纹不变的步长）

问题一：k(a) 是否只是 a mod 12 的函数？（若否，档位连"看 a"都不干净）
问题二：stride(a) 是否只是 a mod 4（偶）/ a mod 8（奇）的函数？（决定能否从 N 预判）
问题三：偶支 stride 到底能不能小于 12？（决定"三档 6L"成立不成立）
"""

import sys
from math import gcd

M = 48

OUT = []


def log(s=""):
    OUT.append(s)
    print(s)


def valid(a, t):
    return (2 * a * t + t * t) % M == 0


def k_of(a):
    for t in range(1, M + 1):
        if valid(a, t):
            return t
    return None


def stride_of(a):
    t = 6
    while t <= 12 * M:
        if valid(a, t):
            return t
        t += 6
    return None


def main():
    log("=" * 78)
    log("探针一：k(a) 与 stride(a) 的结构（模 48，6 通道）")
    log("=" * 78)

    # 1. k 是否由 a mod 12 决定
    log("")
    log("[1] k(a) 按 a mod 12 分组（偶支），看是否单值")
    tab = {}
    for a in range(2, 4800, 2):
        tab.setdefault(a % 12, set()).add(k_of(a))
    for r in sorted(tab):
        log("    a %% 12 = %2d  ->  k 取值集合 %s" % (r, sorted(tab[r])))
    mult = sum(1 for r in tab if len(tab[r]) > 1)
    log("    多值档数：%d（0 表示 k 确实是 a mod 12 的函数）" % mult)

    log("")
    log("[2] k(a) 按 a mod 24 分组（奇支），看是否单值")
    tabo = {}
    for a in range(1, 4800, 2):
        tabo.setdefault(a % 24, set()).add(k_of(a))
    for r in sorted(tabo):
        log("    a %% 24 = %2d  ->  k 取值集合 %s" % (r, sorted(tabo[r])))
    multo = sum(1 for r in tabo if len(tabo[r]) > 1)
    log("    多值档数：%d" % multo)

    # 2. stride 结构
    log("")
    log("[3] stride(a) 按 a mod 4（偶）/ a mod 8（奇）分组")
    for name, rng, mods in (("偶支", range(2, 4800, 2), (4, 8, 12, 24)),
                            ("奇支", range(1, 4800, 2), (4, 8, 12, 24))):
        log("    %s：" % name)
        for m in mods:
            d = {}
            for a in rng:
                d.setdefault(a % m, set()).add(stride_of(a))
            badr = [(r, sorted(v)) for r, v in sorted(d.items()) if len(v) > 1]
            line = " , ".join("%d->%s" % (r, "/".join(map(str, sorted(v)))) for r, v in sorted(d.items()))
            log("        mod %2d : %s" % (m, line))
            log("        多值档：%s" % ("无" if not badr else badr))

    # 3. 偶支能否小于 12
    log("")
    log("[4] 偶支上 stride 能不能小于 12")
    vals = {}
    for a in range(2, 4800, 2):
        vals.setdefault(stride_of(a), 0)
        vals[stride_of(a)] += 1
    log("    偶数 a 的 stride 取值分布：%s" % dict(sorted(vals.items())))
    val6 = [a for a in range(2, 4800, 2) if valid(a, 6)]
    log("    合法步长 6 的偶 a 个数：%d（0 表示偶支根本走不了 6）" % len(val6))

    log("")
    log("[5] 奇支上 stride 的二分")
    d = {}
    for a in range(1, 4800, 2):
        d.setdefault(a % 4, set()).add(stride_of(a))
    for r in sorted(d):
        log("    a %% 4 = %d  ->  stride %s" % (r, sorted(d[r])))

    # 4. N 侧：2926 例上核对
    log("")
    log("[6] N 侧预判核对（p<=q<=400 的半素数）")

    def primes_upto(n):
        s = [True] * (n + 1)
        s[0] = s[1] = False
        for i in range(2, int(n ** 0.5) + 1):
            if s[i]:
                for j in range(i * i, n + 1, i):
                    s[j] = False
        return [i for i in range(n + 1) if s[i]]

    ps = primes_upto(400)
    cases = 0
    even_bad = 0
    odd_bad = 0
    dist = {}
    for i, p in enumerate(ps):
        if p == 2:
            continue
        for q in ps[i:]:
            if q < 3:
                continue
            N = p * q
            if N % 3 == 0:
                continue
            a, b = (p + q) // 2, (q - p) // 2
            cases += 1
            s_actual = stride_of(a)
            if a % 2 == 0:
                # 预判：N%4 定支（应=3），偶支一律 12
                pred = 12
                if N % 4 != 3 or s_actual != pred:
                    even_bad += 1
            else:
                # 预判：N%16 ∈ {1,13} -> 6，否则 18
                pred = 6 if N % 16 in (1, 13) else 18
                if s_actual != pred:
                    odd_bad += 1
                dist[pred] = dist.get(pred, 0) + 1
    log("    例数 %d；偶支预判失配 %d；奇支预判失配 %d" % (cases, even_bad, odd_bad))
    log("    奇支 stride 分布：%s" % dict(sorted(dist.items())))

    # 5. N mod 12 能不能定 a mod 12（决定 k 档能否预判）
    log("")
    log("[7] N 能否唯一确定 a mod 12")
    amb = {}
    for i, p in enumerate(ps):
        if p == 2:
            continue
        for q in ps[i:]:
            if q < 3:
                continue
            N = p * q
            if N % 3 == 0:
                continue
            a = (p + q) // 2
            amb.setdefault(N % 24, set()).add(a % 12)
    log("    按 N mod 24 分组，a mod 12 的取值集合：")
    bad = 0
    for r in sorted(amb):
        log("        N %% 24 = %2d  ->  a%%12 ∈ %s" % (r, sorted(amb[r])))
        if len(amb[r]) > 1:
            bad += 1
    log("    多值档：%d（>0 说明 a mod 12 定不了，k 档也就定不了）" % bad)

    # 6. k 的两候选是否给出不同 stride
    log("")
    log("[8] 即便知道 a mod 12 的两个候选，stride 是否一样")
    for pair in ((4, 8), (2, 10), (0, 6)):
        log("    候选 {%d,%d}：k = %s，stride = %s" %
            (pair[0], pair[1],
             [k_of(x) if x else k_of(12) for x in pair],
             [stride_of(x) if x else stride_of(12) for x in pair]))

    # 7. 奇支：N mod m 能否定 stride（m 扫描）
    log("")
    log("[9] 奇支：N mod m 能否预判 stride = 6 / 18（扫模数）")
    rows = []
    for i, p in enumerate(ps):
        if p == 2:
            continue
        for q in ps[i:]:
            if q < 3:
                continue
            N = p * q
            if N % 3 == 0:
                continue
            a = (p + q) // 2
            if a % 2 == 1:
                rows.append((N, stride_of(a)))
    total = len(rows)
    for m in (8, 16, 24, 32, 48, 64, 96, 144, 192, 288, 576):
        grp = {}
        for N, s in rows:
            grp.setdefault(N % m, set()).add(s)
        multi = sum(1 for kk in grp if len(grp[kk]) > 1)
        miss = sum(1 for N, s in rows if s != min(grp[N % m]))
        log("    m=%3d：档数 %2d，多值档 %2d，按档内最小值预判失配 %4d / %d"
            % (m, len(grp), multi, miss, total))

    with open("probe_orderstep_output.txt", "w", encoding="utf-8") as f:
        f.write("\n".join(OUT) + "\n")


if __name__ == "__main__":
    main()
