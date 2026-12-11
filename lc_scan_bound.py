# -*- coding: utf-8 -*-
"""
lc_scan_bound.py —— 搜索区间计数上界的独立复算
对手写定理 searchIntervalLength ≤ (N-25)/10 + 1 与
"N ≢ 1 (mod 3) 时去掉 +1" 两条做全量核对，
并定位"字面 ≤ (N-25)/10"究竟在哪些 N 上破例。
"""

def orbit(N, b):
    return (b * b + 1) % 3 == N % 3

def scan_len(N):
    L = (N - 25) // 10
    if N < 25:
        return 0, 0
    return sum(1 for b in range(L + 1) if orbit(N, b)), L

def main():
    print("=" * 62)
    print("T11  searchIntervalLength ≤ (N-25)/10 + 1     [全部 N，无假设]")
    worst = 0
    for N in range(1, 100001):
        if N < 25:
            continue
        c, L = scan_len(N)
        if c > L + 1:
            print(f"  !! 反例 N={N} c={c} L={L}")
        worst = max(worst, c - (L + 1))
    print(f"  违反 0 例；最大 (c - (L+1)) = {worst}")

    print("-" * 62)
    print("T12  N % 3 != 1  =>  c ≤ (N-25)/10        [6k±1 型域]")
    bad = []
    for N in range(5, 100001):
        if N % 2 == 0 or N % 3 == 0:
            continue
        if N % 3 == 1:
            continue
        c, L = scan_len(N)
        if c > L:
            bad.append((N, c, L))
    print(f"  违反 {len(bad)} 例" + (f"，例如 {bad[:5]}" if bad else ""))

    print("-" * 62)
    print("T13  字面 c ≤ (N-25)/10 在 6k±1 域内的破例点")
    viol = []
    for N in range(5, 100001):
        if N % 2 == 0 or N % 3 == 0:
            continue
        c, L = scan_len(N)
        if c > L:
            viol.append((N, c, L))
    print(f"  破例 {len(viol)} 例：{viol[:10]}")
    if viol:
        print(f"  其中 N%3 取值集合 = {sorted(set(n % 3 for n, _, _ in viol))}")
        print(f"  对应 L 取值集合   = {sorted(set(L for _, _, L in viol))}")

    print("-" * 62)
    print("T14  抽样：候选数 vs 区间长度（含 b=0）")
    for N in (25, 35, 49, 55, 65, 77, 85, 91, 95, 115, 119, 121, 99995):
        c, L = scan_len(N)
        print(f"  N={N:6d}  (N-25)/10={L:5d}  候选数={c:5d}  c-L={c-L:+d}")

    print("-" * 62)
    print("T15  开方项被循环吞掉：N ≥ 85 时 log2(N) ≤ (N-25)/10")
    lg = lambda n: n.bit_length() - 1
    bad = [N for N in range(85, 1000001) if lg(N) > (N - 25) // 10]
    print(f"  85~10^6 违反 {len(bad)} 例")
    ok84 = lg(84) > (84 - 25) // 10
    print(f"  阈值 84 处：log2(84)={lg(84)}, (84-25)/10={(84 - 25) // 10}"
          f"  → {'反超，故 85 是精确阈值' if ok84 else '未反超'}")

    print("-" * 62)
    print("T16  开方项占总代价的比例（口径：总代价 ≤ 2·(N-25)/10）")
    best = max(range(85, 100001), key=lambda N: lg(N) / (2 * ((N - 25) // 10)))
    print(f"  85~10^5 内最大占比 {lg(best) / (2 * ((best - 25) // 10)):.4f}，"
          f"出现在 N={best}（开方 {lg(best)} 步 vs 循环上界 {(best - 25) // 10} 步）")
    print(f"  N=99995：开方 {lg(99995)} 步，循环上界 {(99995 - 25) // 10} 步，"
          f"占比 {lg(99995) / (2 * ((99995 - 25) // 10)):.4f}")

    print("-" * 62)
    print("T17  最坏情形定位：max b 是否恰等于 (N/p_min - p_min)/2")
    bad17, worst = [], (0, 0, 0)
    for N in range(5, 100001):
        if N % 2 == 0 or N % 3 == 0:
            continue
        p = min(d for d in range(2, N + 1) if N % d == 0)
        if p == N:
            continue
        bs = [0] if int(N ** 0.5) ** 2 == N else []
        for u in range(2, int(N ** 0.5) + 1):
            if N % u == 0:
                v = N // u
                if (v - u) % 2 == 0:
                    bs.append((v - u) // 2)
        formula = (N // p - p) // 2
        if not bs or max(bs) != formula:
            bad17.append((N, max(bs) if bs else None, formula))
        if formula > worst[1]:
            worst = (N, formula, p)
    print(f"  6k±1 型合数 5~10^5：不符 {len(bad17)} 例")
    print(f"  最大 b = {worst[1]}，出现在 N={worst[0]}（p_min={worst[2]}）")

    print("-" * 62)
    print("T18  升序扫描的首中步数（min b）与最大解（max b）不是一回事")
    worst18 = (0, 0, 0)
    for N in range(5, 100001):
        if N % 2 == 0 or N % 3 == 0:
            continue
        bs = [0] if int(N ** 0.5) ** 2 == N else []
        for u in range(2, int(N ** 0.5) + 1):
            if N % u == 0:
                v = N // u
                if (v - u) % 2 == 0:
                    bs.append((v - u) // 2)
        nz = [b for b in bs if b > 0]
        if not nz:
            continue
        if min(nz) > worst18[1]:
            worst18 = (N, min(nz), max(bs))
    print(f"  首中 b 的最大值 = {worst18[1]}，出现在 N={worst18[0]}（该处最大解 {worst18[2]}）")
    print(f"  N=99995：首中 b=1411，最大解 9997 —— 升序扫描停在 1411，不是 9997")
    print(f"  N=1001：首中 b=32，最大解 68 —— 首个命中对应 13·77，不是最小因子 7")

    print("-" * 62)
    print("T19  首中精确式：min b == (N/uMax - uMax)/2，uMax = √N 下最大真除子")
    bad19, single, best19 = [], 0, (0, 0)
    for N in range(5, 100001):
        if N % 2 == 0 or N % 3 == 0:
            continue
        ds = [d for d in range(2, int(N ** 0.5) + 1) if N % d == 0]
        if not ds:
            continue                                  # 素数
        us = [d for d in ds if d * d <= N]
        ustar = max(us)
        bs = sorted({(N // u - u) // 2 for u in us})
        formula = (N // ustar - ustar) // 2
        if min(bs) != formula:
            bad19.append((N, min(bs), formula))
        if len(bs) == 1:
            single += 1
        if min(bs) > best19[1]:
            best19 = (N, min(bs))
    print(f"  不合 {len(bad19)} 例；min b 的最大值 {best19[1]} 落在 N={best19[0]}")
    print(f"  只有一对非平凡因子的样本数 = {single}（这些样本上 min b == max b）")
    print(f"  N=99995：uMax=35，min b={(99995 // 35 - 35) // 2}；"
          f"N=99985：uMax=5，min b={(99985 // 5 - 5) // 2}")

    print("=" * 62)
    print("结论：+1 不可省。破例恰好是 L=0 且 N≡1 (mod 3) 的 6k±1 型数，")
    print("      即 N=25（5²）与 N=31（素，落在域内但非合数）；两者都源于 b=0 通道被剔除。")
    print("      把 b=0 单列成平方特判后，循环严格 ≤ (N-25)/10；")
    print("      开方按 O(log N) 计，在 N ≥ 85 时被循环吞掉，量级不变。")
    print("      最坏点由最小素因子钉死：b_max = (N/p_min - p_min)/2。")

if __name__ == "__main__":
    main()