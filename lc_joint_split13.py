# -*- coding: utf-8 -*-
"""lc_joint_split13.py —— T25：加模 13 的增益分解（13|N 支 vs 13∤N 支）

验证 乘数 = 1/2 + (1/2)·(13|N 的试除量占比) 是否成立，口径同 T23。
"""
import numpy as np
from math import isqrt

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


PS = set(primes_upto(LIM))
comp = [N for N in range(5, LIM + 1) if N % 2 == 1 and N % 3 != 0 and N not in PS]


def qr(m):
    v = np.zeros(m, dtype=bool)
    for x in range(m):
        v[(x * x) % m] = True
    return v


def usigma(N):
    rr = isqrt(N)
    for u in range(rr, 1, -1):
        if N % u == 0:
            return (N // u - u) // 2
    return None


SIG = {N: usigma(N) for N in comp}


def counts(MS, P):
    """返回 {N: 精确试除次数}"""
    Q = {m: qr(m) for m in MS}
    r = np.arange(P, dtype=np.int64)
    r2 = r * r
    groups = {}
    for N in comp:
        groups.setdefault(N % P, []).append(N)
    out = {}
    for res, Ns in groups.items():
        ok = np.ones(P, dtype=bool)
        for m in MS:
            ok &= Q[m][(r2 + res) % m]
        cum = np.cumsum(ok, dtype=np.int64)
        full = int(cum[-1])
        for N in Ns:
            sg = SIG[N]
            q, rem = divmod(sg + 1, P)
            out[N] = q * full + int(cum[rem - 1]) if rem else q * full
    return out


A = counts([3, 8, 7, 11], 1848)
B = counts([3, 8, 7, 11, 13], 24024)

acc = {True: [0, 0], False: [0, 0]}
for N in comp:
    d = (N % 13 == 0)
    acc[d][0] += A[N]
    acc[d][1] += B[N]

tb = sum(v[0] for v in acc.values())
ta = sum(v[1] for v in acc.values())
print("--- T25  加模 13 的增益分解 ---")
for d in (True, False):
    b0, a0 = acc[d]
    print("  13|N = %-5s 试除量 %9d   加模13后 %8d   乘数 %.4f" % (d, b0, a0, a0 / b0 if b0 else 0))
print("  总计          %9d            %8d   乘数 %.4f" % (tb, ta, ta / tb))
w = acc[True][0] / tb
print("  13|N 的试除量占比 %.4f%%   预测 1/2+(1/2)·占比 = %.4f   残差 %.4f"
      % (100 * w, 0.5 + 0.5 * w, ta / tb - (0.5 + 0.5 * w)))
print("  样本中 13|N 的个数占比 %.2f%%" % (100 * sum(1 for N in comp if N % 13 == 0) / len(comp)))