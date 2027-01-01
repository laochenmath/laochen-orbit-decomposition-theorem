# -*- coding: utf-8 -*-
"""
probe_lehman.py  --  Lehman 乘子通道：把 $4kN = a^2 - b^2$ 的 k 循环接进来，
对"k 循环 x 每 k 内窗"两笔账做盲测（不知道 p，只用 N）。

要回答三件事（都不预设结论）：
  Q1 标准伪代码（内窗 W(k)=N^(1/3)/(2*sqrt(k))）总操作量随 N 的指数是多少？
  Q2 W(k)=N^(1/3)/(2k) 这种随 k 收紧的内窗还能不能找全因子？若能，指数是多少？
  Q3 与 §2.11 的混合类 T_hyb = P* + c*N/(6P*) 相比，交叉点在哪个 N？

正确性自检：返回的因子必须整除 N、且 1<g<N；每条 (N,p) 都要么命中、要么判素（N 为两素数之积时尚无 p< N^(1/3) 的因子，故必须由乘子通道命中）。
"""
import math
import time
from math import isqrt, gcd

import sys
sys.stdout.reconfigure(encoding="utf-8")


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i:: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(2, n + 1) if s[i]]


PRIMES = sieve(2_000_000)


def icbrt(n):
    r = int(round(n ** (1.0 / 3.0)))
    while (r + 1) ** 3 <= n:
        r += 1
    while r ** 3 > n:
        r -= 1
    return r


def is_prime(n):
    if n < 2:
        return False
    for p in PRIMES:
        if p * p > n:
            return True
        if n % p == 0:
            return n == p
    return True  # 本探针范围内足够


def prime_near(x):
    x |= 1
    while not is_prime(x):
        x += 2
    return x


def lehman(N, window_rule="sqrt"):
    """返回 (factor, ops, k_hit, stage)。ops = 试除次数 + a 测试次数。"""
    n13 = icbrt(N)
    ops = 0
    for p in PRIMES:                      # 阶段一：试除到 N^(1/3)
        if p > n13:
            break
        ops += 1
        if N % p == 0:
            return p, ops, 0, "trial"
    for k in range(1, n13 + 1):           # 阶段二：乘子通道
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        if window_rule == "sqrt":
            w = n13 // (2 * isqrt(k)) + 1
        elif window_rule == "lin":
            w = n13 // (2 * k) + 1
        elif window_rule == "const":
            w = n13
        else:
            raise ValueError(window_rule)
        aend = a0 + w
        for a in range(a0, aend + 1):
            ops += 1
            b2 = a * a - m
            if b2 < 0:
                continue
            b = isqrt(b2)
            if b * b == b2:
                g = gcd(a + b, N)
                if 1 < g < N:
                    return g, ops, k, "lehman"
                g = gcd(a - b, N)
                if 1 < g < N:
                    return g, ops, k, "lehman"
    return None, ops, 0, "none"


def band_p(N, expo):
    """在 N^expo 附近取素数 p，q 取更大的素数，保证 p <= q 且 p > N^(1/3)。"""
    p = prime_near(int(N ** expo))
    q = prime_near(max(p + 2, int(N / p) + 1))
    return p, q


def fit(xs, ys):
    n = len(xs)
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / n
    my = sum(ly) / n
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    slope = num / den
    return slope, my - slope * mx


def main():
    out = []
    w = out.append
    w("=" * 78)
    w("probe_lehman.py  Lehman 乘子通道记账（盲测：算法不知道 p）")
    w("=" * 78)

    # ---------- 正确性自检 ----------
    w("\n[自检] 已知 N 的乘子通道命中情况")
    checks = []
    for (p, q) in [(1009, 1_000_003), (1013, 10_000_019), (10007, 1_000_003),
                   (50021, 1_000_033), (100003, 1000033)]:
        N = p * q
        g, ops, k, st = lehman(N, "sqrt")
        ok = (g is not None and N % g == 0 and 1 < g < N)
        checks.append(ok)
        w("  N=%d (=%d*%d)  factor=%s  k=%d  stage=%s  ops=%d  %s"
          % (N, p, q, g, k, st, ops, "PASS" if ok else "FAIL"))
    g, ops, k, st = lehman(1_000_003 * 1_000_033, "sqrt")
    ok = (g is not None and 1_000_003 * 1_000_033 % g == 0)
    w("  [补充] N=1000003*1000033 factor=%s %s" % (g, "PASS" if ok else "FAIL"))
    checks.append(ok)
    w("  自检 %d/%d" % (sum(checks), len(checks)))

    # ---------- Q1/Q2：两条内窗规则 ----------
    Ns = [10 ** 6, 10 ** 7, 10 ** 8, 10 ** 9, 10 ** 10, 10 ** 11]
    exps = [1 / 3 + 0.002, 0.40, 0.45, 0.50]
    for rule in ("sqrt", "lin"):
        w("\n" + "-" * 78)
        w("[%s] 内窗规则 = %s" % (rule, "N^(1/3)/(2*sqrt(k))" if rule == "sqrt" else "N^(1/3)/(2k)"))
        w("-" * 78)
        w("%-12s %-8s %-13s %-13s %-8s %-10s %-8s" %
          ("N", "p 档", "p", "k_hit", "ops", "ops/N^1/3", "命中"))
        for expo in exps:
            xs, ys = [], []
            for N0 in Ns:
                p, q = band_p(N0, expo)
                N = p * q
                n13 = icbrt(N)
                if p <= n13 or p > isqrt(N):
                    w("%-12d %-8.3f p=%d 不在 (N^(1/3),sqrtN] 区间，跳过" % (N, expo, p))
                    continue
                t0 = time.time()
                g, ops, k, st = lehman(N, rule)
                ok = (g is not None and N % g == 0)
                w("%-12d %-8.3f %-13d %-13d %-8d %-10.2f %-8s%s" %
                  (N, expo, p, k, ops, ops / n13, "PASS" if ok else "FAIL",
                   "  %.1fs" % (time.time() - t0) if time.time() - t0 > 1 else ""))
                xs.append(N)
                ys.append(ops)
            if len(xs) >= 3:
                sl, ic = fit(xs, ys)
                w("  拟合 ops ~ N^%.3f   (常数 e^%.2f)" % (sl, ic))

    # ---------- Q3：与混合类交叉 ----------
    w("\n" + "-" * 78)
    w("[Q3] 与 §2.11 混合类 T_hyb = P* + N/(6P*) 对比（P* ~ N^0.520，取实测四档）")
    w("-" * 78)
    # 实测四档 P*（c_gate=1）
    Ptab = {10 ** 6: 1150, 10 ** 9: 40897, 10 ** 12: 1588514, 10 ** 15: 53287257}
    w("%-12s %-14s %-16s %-16s %-10s" % ("N", "T_hyb", "T_lehman(估)", "T_lehman/N^1/3", "谁小"))
    for N in sorted(Ptab):
        P = Ptab[N]
        T_hyb = P + N // (6 * P)
        # 乘子通道的解析账：sum_{k<=k*} N^(1/3)/(2 sqrt k)，k* = N/p^2，p 取最坏 N^(1/3)
        n13 = round(N ** (1 / 3))
        kstar = max(1, int(N / (n13 * n13)))
        T_leh = n13 + int(n13 * 2 * math.sqrt(kstar))   # 试除 + 乘子窗
        w("%-12d %-14d %-16d %-16.2f %-10s" %
          (N, T_hyb, T_leh, T_leh / n13, "hyb" if T_hyb < T_leh else "lehman"))

    w("\n" + "=" * 78)
    w("读法：ops 是实测（试除次数 + a 测试次数），不含大数乘法的位复杂度；")
    w("      ops/N^1/3 一列若随 N 增长，说明总账不是 Theta(N^1/3)。")
    w("=" * 78)

    txt = "\n".join(out)
    print(txt)
    with open("probe_lehman_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
