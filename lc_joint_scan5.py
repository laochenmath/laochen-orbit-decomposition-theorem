# -*- coding: utf-8 -*-
"""lc_joint_scan5.py —— 第五个点：3+8+7+11+13（联合模 24024）

口径与 lc_joint_scan.py 完全一致：
  sigma(N) = (N/u* - u*)/2，u* = max{u : u|N, 2<=u, u^2<=N}
  试除次数 = #{ b in [0, sigma] : 对所有 m in M, b mod m in B_m(N) }
唯一改动：周期 P = 24024 已大于 max sigma（9996），但仍按整周期公式处理。

加速：按 N % P 分组，每组只算一次布尔模式与一次前缀和。
"""
import numpy as np
from math import isqrt

LIM = 100_000
P = 24024
MS = [3, 8, 7, 11, 13]


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
        i += 1
    return [i for i in range(n + 1) if s[i]]


PS = set(primes_upto(LIM))
comp = [N for N in range(5, LIM + 1) if N % 2 == 1 and N % 3 != 0 and N not in PS]
print("样本：%d 个 6k±1 型合数（5 ~ %d），周期 P = %d" % (len(comp), LIM, P))

# 每个模的二次剩余表（0/1）
QR = {}
for m in MS:
    v = np.zeros(m, dtype=bool)
    for x in range(m):
        v[(x * x) % m] = True
    QR[m] = v

r = np.arange(P, dtype=np.int64)
r2 = r * r

def usigma(N):
    rr = isqrt(N)
    for u in range(rr, 1, -1):
        if N % u == 0:
            return u, (N // u - u) // 2
    return None, None

# 按 N % P 分组
groups = {}
sig = {}
for N in comp:
    u, sg = usigma(N)
    sig[N] = sg
    groups.setdefault(N % P, []).append(N)

total = 0
for res, Ns in groups.items():
    ok = np.ones(P, dtype=bool)
    for m in MS:
        ok &= QR[m][(r2 + res) % m]
    cum = np.cumsum(ok, dtype=np.int64)      # cum[i] = #{b <= i : ok}
    npfull = int(cum[-1])
    for N in Ns:
        sg = sig[N]
        q, rem = divmod(sg + 1, P)
        total += q * npfull + int(cum[rem - 1])

print("\n--- T24  第五个点 ---")
print("配置：模 3+8+7+11+13    联合模数 24024")
print("精确试除总次数 = %d" % total)
BASE = 13705985          # 模 3
PREV = 1723297           # 模 3+8+7+11
print("相对模 3       = %.6f   （前一点 1848 为 0.125733）" % (total / BASE))
print("相对上一点 1848 = %.6f" % (total / PREV))
print("整体降幅       = %.2f 倍（模 3 -> 24024）" % (BASE / total))

# 分组数与唯一剩余类
print("\n唯一剩余类个数 = %d，样本 = %d" % (len(groups), len(comp)))
print("max sigma = %d（< P = %d，故必然 q = 0）" % (max(sig.values()), P))