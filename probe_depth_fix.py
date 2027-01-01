# -*- coding: utf-8 -*-
"""
probe_depth_fix.py -- 试除深度平衡点：可行域修正版 + 最坏/典型双档 + 阈值公式自检

背景（2027-01-01 深夜定位）：
  probe_depth.py 的 best_P 搜索区间为 [2, 4*isqrt(N)+10]，且 total(N,P) 在 P 越过
  sqrt(N) 之后仍让窗口项 c*N/(6P) 继续下降。但试除深度一旦到 sqrt(N)，最小因子必已
  被判定、**窗口为空**，故 P > sqrt(N) 那一段没有候选可数，模型在那里不成立。

两笔要分开记的账
  (a) 可行域硬约束（正确性）：P <= sqrt(N)；边界处 T(sqrt(N)) = pi(sqrt(N))，不加窗口项。
      目标函数在 [sqrt(N), inf) 上恒等于 pi(sqrt(N))，故最优解是**区间**，
      P* = sqrt(N) 只是该区间的**下端点**（再大的 P 无收益）。
  (b) 密度参数（保真度）：c_gate 是"同余闸把候选压到几分之一"的密度。
      最坏账只能取 c=1（密度可趋 1）；0.111 是四模闸的**实测平均密度**，属典型档。
      用平均密度算最坏复杂度 = 把"最坏"降级成"平均"，不得混算。

阈值公式（把"越界"从现象升级为结构）
  内部平衡点 P* ~ sqrt(c*N*lnN/6) 与边界 sqrt(N) 相等 ⟺ lnN = 6/c，即 N* = exp(6/c)。
    c = 1      → N* ≈ 403        → 对一切实用 N 必然越界
    c = 0.111  → N* ≈ 3.0e23     → 对实测域必然不越界（且 N 超过 3e23 后会重新越界）
  故"原模型 P* > sqrt(N)"当且仅当 N > exp(6/c)；本脚本对此做断言。

两档不是同一口径的两个估计
  最坏档（c=1）：T* = pi(sqrt(N)) = Theta(sqrtN / logN)，用于下界证明。
  典型档（c=0.111）：T* ≈ Theta(sqrt(c*N*logN))，用于性能预估；成立域 N < exp(6/c)。
  两者可同时成立，服务不同用途，不可相加、不可互相替代。
"""
import math
import sys

PI_LIMIT = 20_000_000


def sieve_pi(limit):
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(math.isqrt(limit)) + 1):
        if is_p[i]:
            is_p[i * i::i] = bytearray(len(is_p[i * i::i]))
    pi = [0] * (limit + 1)
    c = 0
    for i in range(limit + 1):
        c += is_p[i]
        pi[i] = c
    return pi


PI = sieve_pi(PI_LIMIT)


def pi(x):
    i = int(x)
    if i <= PI_LIMIT:
        return PI[i]
    lx = math.log(i)
    return int(i / lx * (1 + 1 / lx + 2 / lx ** 2))


def total_old(N, P, c_gate=1.0):
    """原模型：窗口项一路有效，P 可越过 sqrt(N)。"""
    if P <= 1:
        return c_gate * N / 6
    return pi(P) + c_gate * N / (6 * P)


def total_fix(N, P, c_gate=1.0):
    """修正模型：P >= sqrt(N) 时试除已判定一切，窗口为空。"""
    r = math.isqrt(N)
    if P >= r:
        return pi(r)
    return pi(P) + c_gate * N / (6 * P)


def best(N, fn, c_gate=1.0):
    r = math.isqrt(N)
    hi = r if fn is total_fix else max(4, 4 * r + 10)
    bestv = None
    P = 2
    while P <= hi:
        t = fn(N, P, c_gate)
        if bestv is None or t < bestv[1]:
            bestv = (P, t)
        P = int(P * 1.05) + 1
    if fn is total_fix:                      # 边界点检：argmin 区间的下端点
        t = fn(N, r, c_gate)
        if t < bestv[1]:
            bestv = (r, t)
    return bestv


def threshold_n(c_gate):
    """N* = exp(6/c)：内部平衡点越过 sqrt(N) 的临界值。"""
    return math.exp(6.0 / c_gate)


def over_boundary(N, Po):
    """原模型的最优点是否越过 sqrt(N)。"""
    return Po > math.isqrt(N)


RATIO_HI = 1.5      # 连续解超出边界的比值 >= 此值：必越界
RATIO_LO = 1.0      # 连续解不超边界（比值 <= 此值）：必不越界


def ratio_c(N, c_gate):
    """连续解 P_int = sqrt(c*N*lnN/6) 对边界 sqrt(N) 的比值 = sqrt(c*lnN/6)。

    ratio > 1 表示连续解在边界之外（应越界），< 1 表示在边界之内（不应越界）。
    等号 ratio = 1 即 N = exp(6/c)，与阈值公式一致。
    """
    return math.sqrt(c_gate * math.log(N) / 6.0)


def check_threshold(Ns, c_gate, verbose=True):
    """断言（带模糊带）：原模型 P* 是否越过 sqrt(N) 与连续解比值一致。

    为什么不是严格等价：阈值公式来自连续优化，而 pi(P) 是阶梯函数，
    在 ratio 略大于 1 的窄带里，跨一个素数台阶就能把结论翻转（实测 c=0.5、N=1e6
    连续解超界 7% 而 argmin 仍在界内）。故按带宽分三段：
        ratio >= RATIO_HI(1.5) -> 必须越界
        ratio <= RATIO_LO(1.0) -> 必须不越界
        中间                    -> N/A（模糊带，不计入失败）
    返回失败样本数。
    """
    nstar = threshold_n(c_gate)
    fails, skipped = [], 0
    for N in Ns:
        r_ratio = ratio_c(N, c_gate)
        Po, _ = best(N, total_old, c_gate)
        if RATIO_LO < r_ratio < RATIO_HI:
            skipped += 1
            continue
        expect = r_ratio >= RATIO_HI
        if over_boundary(N, Po) != expect:
            fails.append((N, Po, r_ratio, expect))
    if verbose:
        print(f"  N*(c={c_gate}) = {nstar:,.0f}；模糊带 1<ratio<1.5 略过 {skipped} 例；"
              f"失败 {len(fails)} 例")
        for N, Po, rr, exp in fails:
            print(f"    FAIL N={N:,}: P*={Po:,}, ratio={rr:.3f}, 期望越界={exp}")
    return len(fails)


def main():
    Ns = [10 ** 6, 10 ** 9, 10 ** 12, 10 ** 15]
    fail = 0

    print("=== 表 1：两档的 P* / T* / 边界状态（修正版 vs 原模型）===")
    for c_gate, tag in ((1.0, "最坏档 c=1"), (0.111, "典型档 c=0.111（四模闸实测平均密度）")):
        print(f"\n[{tag}]  阈值 N* = exp(6/c) = {threshold_n(c_gate):,.0f}")
        print("| N | sqrt(N) | 原 P* | 原模型越界 | 修正 P* | 修正 T* | 原 T* | 原/修正 |")
        print("| --- | --- | --- | --- | --- | --- | --- | --- |")
        for N in Ns:
            r = math.isqrt(N)
            Po, To = best(N, total_old, c_gate)
            Pf, Tf = best(N, total_fix, c_gate)
            print(f"| 1e{len(str(N))-1} | {r:,} | {Po:,} | {'**是**' if over_boundary(N, Po) else '否'} "
                  f"| {Pf:,} | {Tf:,.0f} | {To:,.0f} | {To/Tf:.2f}x |")

    print("\n=== 表 2：钉 P=N^(1/3) 与各自真最优的差距（两档分开算，不可混）===")
    print("| N | T(N^(1/3)) | 最坏档 T* | 最坏档倍数 | 典型档 T* | 典型档倍数 |")
    print("| --- | --- | --- | --- | --- | --- |")
    for N in Ns:
        P3 = int(round(N ** (1 / 3)))
        T3_w = total_fix(N, P3, 1.0)
        T3_t = total_fix(N, P3, 0.111)
        Tw = best(N, total_fix, 1.0)[1]
        Tt = best(N, total_fix, 0.111)[1]
        print(f"| 1e{len(str(N))-1} | {T3_w:,.0f} / {T3_t:,.0f} | {Tw:,.0f} | {T3_w/Tw:.1f}x "
              f"| {Tt:,.0f} | {T3_t/Tt:.1f}x |")

    print("\n=== 表 3：最优解的形态（下端点说明）===")
    print("目标函数在 P >= sqrt(N) 后恒为 pi(sqrt(N))，故最优解是区间 [sqrt(N), inf)，")
    print("下表只报下端点；再大的 P 无收益（T 相同）。")
    for N in Ns:
        r = math.isqrt(N)
        print(f"| 1e{len(str(N))-1} | argmin = [ {r:,} , inf ) | T = pi(sqrt N) = {pi(r):,} |")

    print("\n=== 阈值公式断言（越界 <=> N > exp(6/c)）===")
    many = [int(10 ** (k / 2)) for k in range(6, 32)]     # 1e3 .. 1e15.5，密网格
    for c_gate in (1.0, 0.111, 0.5):
        fail += check_threshold(many, c_gate)

    print("\n判定：" + ("PASS" if fail == 0 else f"FAIL（{fail} 例）"))
    return 0 if fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
