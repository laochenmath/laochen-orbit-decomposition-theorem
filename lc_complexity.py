# -*- coding: utf-8 -*-
"""T28/T29：复杂度类别（§7.4 的 Θ 那一半）的数值复核。

T28  线性上界与取等：所有 6k±1 型合数上 10σ ≤ N-25 是否恒成立；
     取等（10σ = N-25）的 N 有多少、是否全为 5p 型（u* = 5）；
     sup σ/N 是否等于 1/10。
T29  均衡分支：u*² ≥ N/4 的样本上 σ/√N 的上界（应为 ≤ 3/2）；
     以及全体样本中 σ > √N 的比例——直接反驳"最坏 O(√N)"。
"""
import math
from fractions import Fraction

LIM = 100_000


def sieve(n):
    bs = bytearray([1]) * (n + 1)
    bs[0] = bs[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if bs[i]:
            bs[i * i::i] = bytearray(len(bs[i * i::i]))
    return bs


ISPRIME = sieve(LIM)


def umax(N):
    """√N 以下最大的非平凡除子（N 素数时为 0）。"""
    r = math.isqrt(N)
    for d in range(r, 1, -1):
        if N % d == 0:
            return d
    return 0


def main():
    out = []
    add = out.append

    samples = [N for N in range(5, LIM + 1) if N % 2 == 1 and N % 3 != 0 and not ISPRIME[N]]
    add("T28  线性上界与取等（样本：5~%d 的 6k±1 型合数，共 %d 个）" % (LIM, len(samples)))
    add("-" * 78)

    # 1. 上界 10σ ≤ N-25
    viol = [N for N in samples if 10 * ((N // umax(N) - umax(N)) // 2) > N - 25]
    add("  ① 10σ ≤ N-25 违反数：%d" % len(viol))

    # 2. 取等
    eq = [N for N in samples if 10 * ((N // umax(N) - umax(N)) // 2) == N - 25]
    add("  ② 取等的 N：%d 个" % len(eq))
    add("     其中 5 | N 的：%d 个；u* = 5 的：%d 个" %
        (sum(1 for N in eq if N % 5 == 0), sum(1 for N in eq if umax(N) == 5)))
    add("     5 | N 但未取等的：%d 个（u* > 5，即 25 | N 或多因子）" %
        sum(1 for N in samples if N % 5 == 0 and N not in set(eq)))
    bad = [N for N in eq if not (N % 5 == 0 and ISPRIME[N // 5])]
    add("     非 5p 型却取等的：%d 个 %s" % (len(bad), bad[:6]))

    # 3. sup σ/N
    best = max(samples, key=lambda N: Fraction((N // umax(N) - umax(N)) // 2, N))
    r = Fraction((best // umax(best) - umax(best)) // 2, best)
    add("  ③ sup σ/N = %s = %.6f（在 N = %d = 5·%d 处取到）" %
        (r, float(r), best, best // 5))
    add("     1/10 = %.6f，差 = %s" % (0.1, Fraction(1, 10) - r))

    # 4. 线性族随 p 收敛到 1/10
    fam = [p for p in range(7, LIM // 5 + 1) if ISPRIME[p] and p >= 7]
    ratios = [Fraction(p - 5, 10 * p) for p in fam]
    add("  ④ 线性族 N=5p（p 素数 ≥7）：%d 个，σ/N 从 %s 升到 %s" %
        (len(fam), ratios[0], ratios[-1]))
    add("     极限 1/10，最大偏离 = %s（即 p 最小处的 (1/10 − (p−5)/(10p))）" %
        (Fraction(1, 10) - ratios[0]))

    add("")
    add("T29  均衡分支与 O(√N) 的反例（同一样本）")
    add("-" * 78)
    bal = [N for N in samples if umax(N) ** 2 * 4 >= N]
    add("  ① 均衡样本（u*² ≥ N/4）：%d 个，占 %.2f%%" %
        (len(bal), 100.0 * len(bal) / len(samples)))
    if bal:
        ratio = [(N, Fraction(((N // umax(N) - umax(N)) // 2), math.isqrt(N))) for N in bal]
        bmax = max(ratio, key=lambda t: t[1])
        add("     σ/√N 上界：%s ≈ %.4f（N = %d，u* = %d），理论界 3/2" %
            (bmax[1], float(bmax[1]), bmax[0], umax(bmax[0])))
    over = [N for N in samples if ((N // umax(N) - umax(N)) // 2) > math.isqrt(N)]
    add("  ② σ > √N 的样本：%d 个，占 %.2f%%——\"最坏 O(√N)\" 在样本上就已不成立" %
        (len(over), 100.0 * len(over) / len(samples)))
    if over:
        w = max(over, key=lambda N: Fraction(N, umax(N)))
        add("     最极端：N = %d，u* = %d，σ = %d，√N ≈ %d，σ/√N ≈ %.2f" %
            (w, umax(w), (w // umax(w) - umax(w)) // 2, math.isqrt(w),
             float(Fraction((w // umax(w) - umax(w)) // 2, math.isqrt(w)))))
    add("  ③ 结论：σ = (N/u* − u*)/2 由 u* 单独决定；u* 有界（如 u*=5）时 σ ~ N/10（Θ(N)），")
    add("     u* ~ √N 时 σ = O(√N)。复杂度类别不是单一量，而是以 u* 为参数的二分。")

    txt = "\n".join(out)
    print(txt)
    with open("lc_complexity_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()