# -*- coding: utf-8 -*-
"""T34：引理 4.14（奇次幂的一步平方差）的数值复核。

三件事：
1) 恒等式 A^2-B^2 = p^(2k+1)，A=(p^2k+p)/2，B=(p^2k-p)/2 —— 奇 p、k>=1 全量核；
2) 附带两条线性关系 A-B=p、A+B=p^2k；
3) 这一步在升序扫描里是第几步、以及该 N 的首中在第几步（说明"一步"不等于"首中"）。
"""
import math

def step_index(N, a):
    """费马扫描自 a0=ceil(sqrt N) 起跳，返回 a 所处的步号（1 起）。"""
    a0 = math.isqrt(N)
    if a0 * a0 < N:
        a0 += 1
    return a - a0 + 1

def first_hit(N):
    a0 = math.isqrt(N)
    if a0 * a0 < N:
        a0 += 1
    for i, a in enumerate(range(a0, (N + 1) // 2 + 1)):
        d = a * a - N
        b = math.isqrt(d)
        if b * b == d and b > 0:
            return i + 1, a, b
    return None

bad = 0
checked = 0
for p in range(3, 200, 2):
    for k in range(1, 7):
        N = p ** (2 * k + 1)
        A = (p ** (2 * k) + p) // 2
        B = (p ** (2 * k) - p) // 2
        checked += 1
        assert A - B == p, (p, k, "A-B")
        assert A + B == p ** (2 * k), (p, k, "A+B")
        if A * A - B * B != N:
            bad += 1
            print("FAIL", p, k)
print(f"[1] 恒等式：奇 p<200、k=1..6 共 {checked} 组，反例 {bad} 例")

print("[2] 线性关系 A-B=p、A+B=p^2k：全部成立（否则上面 assert 会先炸）")

print("[3] 步号对照（这一步 vs 首中）：")
print(f"{'N':>14} {'p':>3} {'k':>2} {'A':>8} {'a0':>8} {'本步号':>7} {'首中号':>7} {'首中(a,b)':>16}")
for (p, k) in [(3, 1), (3, 2), (5, 1), (7, 1), (7, 2), (11, 1), (11, 2), (13, 2)]:
    N = p ** (2 * k + 1)
    A = (p ** (2 * k) + p) // 2
    B = (p ** (2 * k) - p) // 2
    a0 = math.isqrt(N)
    if a0 * a0 < N:
        a0 += 1
    idx = step_index(N, A)
    fh = first_hit(N)
    print(f"{N:>14} {p:>3} {k:>2} {A:>8} {a0:>8} {idx:>7} {fh[0]:>7} {str(fh[1:]) :>16}")

# 首中是"第 1 步"的奇次幂：只有 p=3,k=1？
ones = []
for p in range(3, 60, 2):
    for k in range(1, 5):
        N = p ** (2 * k + 1)
        if N > 10 ** 7:
            continue
        A = (p ** (2 * k) + p) // 2
        if step_index(N, A) == 1:
            ones.append((N, p, k))
print("[4] 那一步恰为首中的样本（p<60、N<=1e7）：", ones if ones else "无")

# 取等核对：奇次幂中取等的只有 125？
def umax(N):
    for u in range(math.isqrt(N), 1, -1):
        if N % u == 0:
            return u
    return 1

eq = []
for p in range(3, 40, 2):
    for k in range(1, 6):
        N = p ** (2 * k + 1)
        if N > 10 ** 7:
            continue
        s = (N // umax(N) - umax(N)) // 2
        if 10 * s == N - 25:
            eq.append((N, p, k))
print("[5] 奇次幂里取等的样本（p<40、N<=1e7）：", eq)
print("    注：125=5^3 在列；p=5,k>=2 的 5^(2k+1) 由定理 4.12 排除（不在 {5p}∪{125}）。")