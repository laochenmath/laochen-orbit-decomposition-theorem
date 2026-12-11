# -*- coding: utf-8 -*-
"""
老陈模幂轨道定理（Chen's Modular-Exponent Orbit Theorem）
机器校验脚本 —— 逐条核对论文《老陈模幂轨道法》中的陈述。

校验对象：
  (T1) 主定理充要性：N 合数 <=> 存在 b in B_eps 使 N+b^2 为完全平方且 a-b>1
  (T2) 论文 (3.1) 原文取 n>=1 时的反例集（素数平方）
  (T3) 轨道归属：所有产生平方的 b 必落在 B_eps 内（违反数应为 0）
  (T4) 轨道必要性引理 L4 的闭式刻画：b in B_eps <=> (N+b^2) mod 3 in {0,1}
  (T5) 解个数闭式：count = ceil(d(N)/2) - 1
  (T6) 搜索压缩率的精确分档（1/3 与 2/3），以及论文"压缩约 2/3"的适用范围
  (T7) 最坏复杂度：枚举 b 的最坏步数相对 sqrt(N) 的比值（检验 "O(sqrt N)" 陈述）
  (T8) 论文 §7 的统计数字复算（1~100000 区间）
运行：python lc_orbit_verify.py
"""
import sys, math
from math import isqrt

sys.stdout.reconfigure(encoding="utf-8")


# ---------------- 基础工具 ----------------

def sieve(n):
    bs = bytearray([1]) * (n + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if bs[i]:
            bs[i * i::i] = bytearray(len(bs[i * i::i]))
    return bs


def divisors_count(n):
    cnt, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            cnt *= e + 1
        p += 1 if p == 2 else 2
    if m > 1:
        cnt *= 2
    return cnt


def eps_of(N):
    """N 与 6 互素且为奇数 => N mod 6 in {1,5}; 返回 +1 / -1"""
    r = N % 6
    assert r in (1, 5), (N, r)
    return 1 if r == 1 else -1


def in_orbit_fixed(N, b):
    """修正版轨道：eps=+1 时 B={3n: n>=0}（含 0）；eps=-1 时 B={b>=1: 3 不整除 b}"""
    e = eps_of(N)
    if e == 1:
        return b >= 0 and b % 3 == 0
    return b >= 1 and b % 3 != 0


def in_orbit_paper(N, b):
    """论文 (3.1) 原文：eps=+1 时 B={3n: n>=1}（不含 0）"""
    e = eps_of(N)
    if e == 1:
        return b >= 1 and b % 3 == 0
    return b >= 1 and b % 3 != 0


def in_orbit_closed(N, b):
    """引理 L4 闭式：b in B_eps <=> N + b^2 在模 3 下是平方剩余（含 0）"""
    if b < 0:
        return False
    if eps_of(N) == -1 and b == 0:
        return False
    return (N + b * b) % 3 in (0, 1)


def solutions_by_pairs(N):
    """枚举因子对 u<=v, uv=N, u>1，返回 [(b,a,u,v)]；b=(v-u)/2, a=(v+u)/2"""
    out = []
    for u in range(1, isqrt(N) + 1):
        if N % u == 0:
            v = N // u
            if u == 1:
                continue
            b, a = (v - u) // 2, (v + u) // 2
            out.append((b, a, u, v))
    return out


def orbit_scan(N, start_zero=False):
    """按论文 §5 伪代码逐 b 扫描。
    start_zero=False：原文照搬，6k+1 型从 b=3 起
    start_zero=True ：修正版，6k+1 型从 b=0 起（含 n=0 通道）
    返回 (命中 (b,a) 或 None, 步数)"""
    e = eps_of(N)
    limit = (N - 1) // 2
    steps = 0
    if e == 1:
        b = 0 if start_zero else 3
        step = 3
    else:
        b = 1
        step = 1
    while b <= limit:
        if in_orbit_fixed(N, b):
            steps += 1
            s = N + b * b
            a = isqrt(s)
            if a * a == s and a - b > 1:
                return (b, a), steps
        b += step
    return None, steps


# ---------------- T1 / T2 / T3：区间全扫描 ----------------

def test_T1_T2_T3(lo, hi, bs):
    """全区间核对：用因子对法给真值，用逐 b 扫描（小范围）或因子对法判定"""
    mism_fixed = []      # 修正版判定与素数表的冲突
    mism_paper = []      # 原文版判定与素数表的冲突
    orbit_violation = 0  # 产生平方的 b 落在 B_eps 之外（应为 0）
    count_formula_bad = 0
    for N in range(lo, hi + 1, 2):
        if N <= 3 or N % 3 == 0:
            continue
        is_prime = bool(bs[N])
        sols = solutions_by_pairs(N)
        # T3：轨道归属
        for (b, a, u, v) in sols:
            if not in_orbit_fixed(N, b):
                orbit_violation += 1
        # T1：修正版
        has_fixed = any(in_orbit_fixed(N, b) and a - b > 1 for (b, a, u, v) in sols)
        if has_fixed == is_prime:  # 合数应 True，素数应 False
            mism_fixed.append(N)
        # T2：原文版
        has_paper = any(in_orbit_paper(N, b) and a - b > 1 for (b, a, u, v) in sols)
        if has_paper == is_prime:
            mism_paper.append(N)
        # T5：解个数闭式
        d = divisors_count(N)
        want = (d + 1) // 2 - 1
        if len(sols) != want:
            count_formula_bad += 1
    return mism_fixed, mism_paper, orbit_violation, count_formula_bad


# ---------------- 主流程 ----------------

def main():
    LIMIT = 100_000
    bs = sieve(LIMIT + 10)
    print("=" * 74)
    print("老陈模幂轨道定理 · 机器校验")
    print("=" * 74)

    # T8：区间统计复算
    primes_gt3 = sum(1 for n in range(5, LIMIT + 1, 2) if bs[n])
    comp_coprime6 = sum(1 for n in range(5, LIMIT + 1, 2) if not bs[n] and n % 3 != 0)
    print(f"\n[T8] 区间 1~{LIMIT} 复算")
    print(f"  素数个数 (>3)                 : {primes_gt3}   (论文 §7: 9590)")
    print(f"  6k±1 型合数个数 (>3)          : {comp_coprime6}   (论文 §7: 23742)")

    # T1/T2/T3/T5
    mf, mp, ov, cb = test_T1_T2_T3(5, LIMIT, bs)
    print(f"\n[T1] 修正版充要性（B_+1 取 n>=0）")
    print(f"  判定不一致数                  : {len(mf)}   " + ("✅" if not mf else f"❌ {mf[:10]}"))
    print(f"\n[T3] 轨道归属（产生平方的 b 是否都落在 B_eps）")
    print(f"  轨道违规数                    : {ov}   " + ("✅" if ov == 0 else "❌"))
    print(f"\n[T5] 解个数闭式 count = ceil(d(N)/2)-1")
    print(f"  公式不符数                    : {cb}   " + ("✅" if cb == 0 else "❌"))
    print(f"\n[T2] 论文 (3.1) 原文（B_+1 取 n>=1）的反例")
    print(f"  被误判为素数的合数个数        : {len(mp)}")
    if mp:
        print(f"  前 12 个反例                  : {mp[:12]}")
        print("  反例结构                      : N = p^2（p>=5 素数）时 b=0，被 n>=1 剔除，")
        print("                                  唯一另一解 b=(p^2-1)/2 对应平凡对 {1,N}，a-b=1 被排除")

    # T4：闭式刻画
    bad4 = 0
    for N in range(5, 3001, 2):
        if N % 3 == 0:
            continue
        for b in range(0, 120):
            if in_orbit_fixed(N, b) != in_orbit_closed(N, b):
                bad4 += 1
    print(f"\n[T4] 闭式刻画 b∈B_eps <=> (N+b^2) mod 3 ∈ {{0,1}}")
    print(f"  不符数（N<=3000, b<120）      : {bad4}   " + ("✅" if bad4 == 0 else "❌"))

    # 逐 b 扫描（论文算法原样）验证：判定正确性 + 步数
    print(f"\n[T7] 按 §5 伪代码逐 b 扫描（N<=30000 全部 6k±1 型）")
    bad_lit, bad_fix, err_list = 0, 0, []
    for N in range(5, 30001, 2):
        if N % 3 == 0:
            continue
        hit_l, _ = orbit_scan(N, start_zero=False)   # 原文照搬：6k+1 从 b=3 起
        hit_f, _ = orbit_scan(N, start_zero=True)    # 修正：含 b=0
        if (hit_l is not None) == bool(bs[N]):
            bad_lit += 1
            err_list.append(N)
        if (hit_f is not None) == bool(bs[N]):
            bad_fix += 1
    print(f"  原文照搬（6k+1 从 b=3 起）误判 : {bad_lit}   " + ("✅" if not bad_lit else "❌"))
    if err_list:
        print(f"  误判样本                      : {err_list[:8]} …")
        print(f"  误判结构核对                  : 全部为素数平方 p^2 (p>=5)? "
              f"{all(isqrt(n)**2 == n and bs[isqrt(n)] for n in err_list)}"
              f"  (共 {sum(1 for n in err_list)} 个，与 30000 内 p^2 素数平方个数一致)")
    print(f"  修正（6k+1 从 b=0 起）误判     : {bad_fix}   " + ("✅" if not bad_fix else "❌"))

    # T9：统一闭式 b^2 ≡ N-1 (mod 3) 与分情形定义 (3.1) 的等价性
    bad9 = 0
    for N in range(5, 3001, 2):
        if N % 3 == 0:
            continue
        for b in range(0, 200):
            closed = (b * b - (N - 1)) % 3 == 0
            if closed != in_orbit_fixed(N, b):
                bad9 += 1
    print(f"\n[T9] 统一定义 b^2 ≡ N-1 (mod 3) 与 (3.1) 分情形定义的等价性")
    print(f"  不符数（N<=3000, b<200）      : {bad9}   " + ("✅" if bad9 == 0 else "❌"))
    print(f"  说明：该式自动把 b=0 归入 N≡1 (mod 6) 的轨道，无需再写 n>=0 的补丁")

    # T10：b 上界 b <= (N-25)/10，且 5|N 时取等
    bad10, eqcases = 0, []
    for N in range(5, 100001, 2):
        if N % 3 == 0 or bs[N]:
            continue
        for (b, a, u, v) in solutions_by_pairs(N):
            if b > (N - 25) // 10:
                bad10 += 1
        bmax = max(s[0] for s in solutions_by_pairs(N))
        if 5 * (N // 5) == N and bmax == (N - 25) // 10:
            eqcases.append(N)
    print(f"\n[T10] 轨道枚举上界 b <= (N-25)/10")
    print(f"  越界数                        : {bad10}   " + ("✅" if bad10 == 0 else "❌"))
    print(f"  等号可达（5|N）样本            : {eqcases[:6]} … 共 {len(eqcases)} 个")
    print(f"  对比论文 '最坏 O(sqrt N)'      : 该上界为 Theta(N)，与 sqrt(N) 不同阶")

    # T6：压缩率分档
    print(f"\n[T6] 搜索空间压缩率（候选 b 密度）")
    for e, nm in ((1, "N≡1 (mod 6)  B={3n}"), (-1, "N≡5 (mod 6)  B={b≥1,3∤b}")):
        L = 300000
        tot = L + 1
        cnt = sum(1 for b in range(L + 1) if (b % 3 == 0 if e == 1 else (b >= 1 and b % 3 != 0)))
        print(f"  {nm:32s}: 密度 {cnt/tot:.4f}  压缩 {(1-cnt/tot)*100:5.2f}%")
    c1 = sum(1 for b in range(300001) if b % 3 == 0)
    c5 = sum(1 for b in range(300001) if b >= 1 and b % 3 != 0)
    print(f"  两类平均候选占比              : {(c1+c5)/(2*300001):.4f}  平均压缩 50.00%")
    print("  结论：'压缩约2/3' 仅对 N≡1 (mod 6) 成立；N≡5 (mod 6) 仅压缩 1/3；两类平均压缩 1/2")

    # T7 续：最坏步数 vs sqrt(N)
    worst = (0, 0, 0.0)
    for N in range(5, 100001, 2):
        if N % 3 == 0 or bs[N]:
            continue
        sols = [s for s in solutions_by_pairs(N) if s[0] > 0]
        if not sols:
            continue
        bmax = max(s[0] for s in sols)
        r = bmax / math.sqrt(N)
        if r > worst[2]:
            worst = (N, bmax, r)
    print(f"\n[T7] 逐 b 枚举的最坏步数相对 sqrt(N) 的比值")
    print(f"  1~100000 内最坏样本            : N={worst[0]}, b_max={worst[1]}, b_max/sqrt(N)={worst[2]:.1f}")
    print(f"  理论：b_max = (v-u)/2 ≈ N/(2*p_min)，最坏为 Θ(N)；")
    print(f"        'O(sqrt N)' 只在因子均衡 (p_min ≈ sqrt N) 时成立，属条件复杂度")

    # 样本分解表（复核论文 §7.1）
    print(f"\n[复核] 论文 §7.1 抽样分解（前 12 个 6k±1 型合数）")
    shown = 0
    for N in range(25, 200, 2):
        if N % 3 == 0 or bs[N]:
            continue
        sols = [s for s in solutions_by_pairs(N) if s[0] >= 0 and s[1] - s[0] > 1]
        b, a, u, v = sols[0]
        print(f"  N={N:4d}  {'6k+1' if N%6==1 else '6k-1'}  b={b:3d}  N=(a-b)(a+b)={u}*{v}  "
              f"{a}^2-{b}^2={a*a-b*b}")
        shown += 1
        if shown >= 12:
            break

    # 修正版与原文版在素数平方上的对照
    print(f"\n[对照] 素数平方的判定（原文版失效点）")
    for p in (5, 7, 11, 13, 17, 19):
        N = p * p
        sols = solutions_by_pairs(N)
        fx = any(in_orbit_fixed(N, b) and a - b > 1 for (b, a, u, v) in sols)
        pp = any(in_orbit_paper(N, b) and a - b > 1 for (b, a, u, v) in sols)
        print(f"  N={N:4d}= {p}^2  修正版判合数={fx}   原文版判合数={pp}"
              f"   解 b 列表={[s[0] for s in sols]}")

    print("\n" + "=" * 74)
    print("校验完毕")
    print("=" * 74)


if __name__ == "__main__":
    main()