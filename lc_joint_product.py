# -*- coding: utf-8 -*-
"""
lc_joint_product.py —— T26 / T27
核验"联合筛密度乘积性"（论文第 46 条）的数值面：
  T26  |B_24024(N)| = |B_3|·|B_8|·|B_7|·|B_11|·|B_13| 对一切 N（周期 24024 全覆盖）
  T27  联合密度的正下界：min rho_24024 = min|B| / 24024 > 0（关于 N 一致）
口径：B_m(N) = { b mod m : (N + b^2) mod m 是模 m 的平方剩余 }（与 Lean 的 OrbitMod 一致）
"""
import numpy as np

MODS = [3, 8, 7, 11, 13]
M = 1
for m in MODS:
    M *= m


def sqres(m):
    return set((x * x) % m for x in range(m))


S = {m: sqres(m) for m in MODS}
Sj = sqres(M)


def cardB(m, N):
    return sum(1 for b in range(m) if (N + b * b) % m in S[m])


def pred(N):
    p = 1
    for m in MODS:
        p *= cardB(m, N)
    return p


print("=" * 74)
print("T26  联合密度乘积性：|B_24024(N)| = |B_3|*|B_8|*|B_7|*|B_11|*|B_13|")
print("     联合模 M = 3*8*7*11*13 =", M, "；范围：全部与 6 互素的剩余类")
print("=" * 74)

residues = [r for r in range(M) if r % 2 == 1 and r % 3 != 0]
bs = np.arange(M)
bs2 = (bs * bs) % M
sqarr = np.zeros(M, dtype=bool)
sqarr[sorted(Sj)] = True

bad = 0
mn, mx = 10 ** 9, 0
mn_r = mx_r = 0
chunk = 500
for i in range(0, len(residues), chunk):
    rs = np.array(residues[i:i + chunk])[:, None]
    cards = sqarr[(rs + bs2) % M].sum(axis=1)
    for r, c in zip(residues[i:i + chunk], cards):
        c = int(c)
        if pred(r) != c:
            bad += 1
        if c < mn:
            mn, mn_r = c, r
        if c > mx:
            mx, mx_r = c, r

print("互素剩余类个数        :", len(residues))
print("乘积式违反            :", bad, "例")
print("|B_24024| 最小值      :", mn, "（N =", mn_r, "mod 24024）")
print("|B_24024| 最大值      :", mx, "（N =", mx_r, "mod 24024）")

print()
print("=" * 74)
print("T27  联合密度的正下界（关于 N 一致，不随 N 衰减）")
print("=" * 74)
print("rho_24024 最小值      : %d / %d = %.6f" % (mn, M, mn / M))
print("粗糙下界 1/M          : 1 / %d = %.8f" % (M, 1.0 / M))
print("实测下界相当于 1/M 的 : %.1f 倍" % (mn,))
print("周期                  : 24024（B_24024 只依赖 N mod 24024）")

print()
print("=" * 74)
print("附：5~10^5 的 6k±1 型合数样本上复核乘积式")
print("=" * 74)

sample = []
for N in range(25, 100001):
    if N % 2 == 0 or N % 3 == 0:
        continue
    d = 5
    comp = False
    while d * d <= N:
        if N % d == 0:
            comp = True
            break
        d += 2
    if comp:
        sample.append(N)

bad2 = 0
smin, sarg = 10 ** 9, 0
step = 2000
for i in range(0, len(sample), step):
    arr = np.array(sample[i:i + step])[:, None]
    cards = sqarr[(arr + bs2) % M].sum(axis=1)
    for N, c in zip(sample[i:i + step], cards):
        c = int(c)
        if c != pred(N):
            bad2 += 1
        if c < smin:
            smin, sarg = c, N

print("样本合数个数          :", len(sample))
print("乘积式违反            :", bad2, "例")
print("样本内 |B_24024| 最小 :", smin, "（N =", sarg, "）")
print("对应密度              : %.6f" % (smin / M))