"""模数扩张：模 5、8（含 3、4、7、11、16 对照）的候选密度与通道结构。

定义（与文档一致）：
    Q_m = {x^2 mod m : x in [0, m)}
    B_m(N) = {b in [0, m) : (N + b^2) mod m in Q_m}
密度 = |B_m(N)| / m，即该模数能留下的候选比例。
"""

from math import gcd


def qres(m):
    return {x * x % m for x in range(m)}


def bset(m, N):
    Q = qres(m)
    return [b for b in range(m) if (N + b * b) % m in Q]


def channels(m, N):
    """返回 [(a^2, b^2)] 全部可行组合，用来判断是否单通道。"""
    Q = sorted(qres(m))
    return [(x2, y2) for x2 in Q for y2 in Q if (x2 - y2) % m == N % m]


def main():
    line = "-" * 62
    print("=" * 62)
    print("模数扩张：候选密度与通道结构")
    print("=" * 62)

    for m in (3, 4, 5, 7, 8, 11, 16):
        print(line)
        print(f"模 {m}：平方剩余集 Q_{m} = {sorted(qres(m))}")
        tot, cnt = 0, 0
        for N in range(m):
            if gcd(N, m) != 1:
                continue
            Bs = bset(m, N)
            ch = channels(m, N)
            tot += len(Bs)
            cnt += 1
            tag = "单通道" if len(ch) == 1 else f"{len(ch)} 通道"
            print(f"  N≡{N:<2} | B|={len(Bs)}/{m}={len(Bs)/m:.4f}  "
                  f"b²∈{sorted({b*b % m for b in Bs})}  {tag}")
        print(f"  平均密度 = {tot/cnt:.4f} / {m} = {tot/cnt/m:.4f}"
              f"  → 压缩 {100*(1-tot/cnt/m):.2f}%")

    print(line)
    print("联合模 24（3 与 8 互素，N 奇且 3∤N）")
    m = 24
    Q = qres(m)
    for N in range(m):
        if N % 2 == 0 or N % 3 == 0:
            continue
        Bs = [b for b in range(m) if (N + b * b) % m in Q]
        p3 = len([b for b in range(3) if (N + b * b) % 3 in qres(3)])
        p8 = len([b for b in range(8) if (N + b * b) % 8 in qres(8)])
        ok = "✓" if len(Bs) == p3 * p8 else "✗"
        print(f"  N≡{N:<2} | B_24|={len(Bs):<2}  |B_3|·|B_8|={p3}·{p8}={p3*p8}  {ok}"
              f"  密度 {len(Bs)/24:.4f}")

    print(line)
    print("与模 3 单独使用对比（区间 5..10^5 的真实试除数）")
    Ns = [N for N in range(5, 100001) if N % 2 and N % 3]
    comp = [N for N in Ns if any(N % d == 0 for d in range(5, int(N**0.5) + 1, 2))]
    print(f"  6k±1 型样本 {len(Ns)} 个，其中合数 {len(comp)} 个")
    for mods in ([3], [8], [5], [3, 8], [3, 5], [3, 5, 8]):
        tot = 0
        for N in comp:
            M = 1
            for x in mods:
                M *= x
            keep = 1
            for x in mods:
                keep *= len([b for b in range(x) if (N + b * b) % x in qres(x)]) / x
            # σ(N) 由上界近似：用 (N-25)//10 反映区间长，仅看筛后候选比例
            tot += ((N - 25) // 10) * keep
        print(f"  模 {str(mods):<10} 期望试除总数 ≈ {tot:,.0f}")


if __name__ == "__main__":
    main()