#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe_ecm.py -- ECM stage-1 光滑预筛的选型摸底（B1 x 曲线数 x 因子位数）

Two parts, both pure accounting, no theorems:

  Part A  自然批（B 支合数 N∈[1e5,1e6]，pmin≤1000）
          问：ECM 跑到大 B1 有没有增量收益？
          答法：把命中因子按 f<=1000 分类，看 ECM 是否只是在重复试除。

  Part B  控制批（N = p*q，q 固定为大素数 ~1e12，p 取 4/5/6 位数）
          这是项目真实场景的形状：小因子相对 sqrt(N) 很小，轨道窗口 ~q/6 天文数字，
          ECM 是唯一可走的路。测：每个因子位数档，需要多少 (B1, 曲线数) 才能到 50% / 90%。

Cost accounting: modular multiplications (language independent) + wall seconds on this machine.
Unit for the window that gets skipped: tmax+1 with b = 3t, a^2 = N + 9t^2, tmax = ((N//p - p)//2)//3.

Reproducibility: sample and sigma are plain integer arithmetic, no hidden RNG state.

Usage:  python probe_ecm.py            (default: part A 100 例, part B 每档 12 例)
Output: probe_ecm_output.txt (utf-8) and stdout
"""
import math
import time
import random

OUT = "probe_ecm_output.txt"
LINES = []

B1_GRID = (110, 500, 1000, 3000)
K_GRID = (4, 8, 16)
BANDS = ((4, 10 ** 3, 10 ** 4), (5, 10 ** 4, 10 ** 5), (6, 10 ** 5, 10 ** 6))
Q_COFACTOR = 999999999989          # fixed prime ~1e12
NS_PER_BAND = 12
TRIAL_BOUND = 1000                 # 试除能一秒覆盖的上界

MULS = 0


def say(s=""):
    LINES.append(s)
    print(s)


# ---------------- integer helpers ----------------
def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n):
    if n % 2 == 0:
        n += 1
    while not is_prime(n):
        n += 2
    return n


def min_factor(N):
    r = math.isqrt(N)
    for d in range(3, r + 1, 2):
        if N % d == 0:
            return d
    return N


def gen_natural(n, lo=100000, hi=1000000, seed=20270101):
    random.seed(seed)
    out, tries = [], 0
    while len(out) < n and tries < n * 300:
        tries += 1
        N = random.randint(lo, hi)
        if N % 6 != 1:
            continue
        if min_factor(N) == N:
            continue
        out.append(N)
    return out


def gen_controlled(digits, lo, hi, count):
    rng = random.Random(20270101 + digits)
    out = []
    while len(out) < count:
        p = next_prime(rng.randrange(lo, hi))
        N = p * Q_COFACTOR
        out.append((N, p))
    return out


def tmax_of(N, p):
    return ((N // p - p) // 2) // 3


# ---------------- Montgomery curve, X:Z only ----------------
def double_pt(X1, Z1, a24, N):
    global MULS
    s = (X1 + Z1) % N
    d = (X1 - Z1) % N
    ss = s * s % N
    dd = d * d % N
    MULS += 2
    t = (ss - dd) % N
    X3 = ss * dd % N
    Z3 = t * ((dd + a24 * t) % N) % N
    MULS += 3
    return X3, Z3


def add_pt(X1, Z1, X2, Z2, Xd, Zd, N):
    global MULS
    u = ((X1 - Z1) * (X2 + Z2)) % N
    v = ((X1 + Z1) * (X2 - Z2)) % N
    MULS += 2
    s = (u + v) % N
    d = (u - v) % N
    X3 = Zd * s * s % N
    Z3 = Xd * d * d % N
    MULS += 3
    return X3, Z3


def ladder(k, X, Z, a24, N):
    if k == 0:
        return 0, 0
    X0, Z0 = X, Z
    X1, Z1 = double_pt(X, Z, a24, N)
    for bit in bin(k)[3:]:
        if bit == "0":
            X1, Z1 = add_pt(X0, Z0, X1, Z1, X, Z, N)
            X0, Z0 = double_pt(X0, Z0, a24, N)
        else:
            X0, Z0 = add_pt(X0, Z0, X1, Z1, X, Z, N)
            X1, Z1 = double_pt(X1, Z1, a24, N)
    return X0, Z0


def stage1_k(B1):
    """List of prime powers p^a <= B1 (stage-1 multiplier, factored so gcd can be taken stepwise)."""
    pps = []
    sieve = [True] * (B1 + 1)
    for p in range(2, B1 + 1):
        if not sieve[p]:
            continue
        if p * p <= B1:
            for m in range(p * p, B1 + 1, p):
                sieve[m] = False
        pp = p
        while pp * p <= B1:
            pp *= p
        pps.append(pp)
    return pps


def ecm_stage1(N, pps, sigma):
    u = (sigma * sigma - 5) % N
    v = (4 * sigma) % N
    if u == 0 or v == 0:
        return None
    num = pow(v - u, 3, N) * (3 * u + v) % N
    den = 16 * pow(u, 3, N) * v % N          # a24 = (A+2)/4 = (v-u)^3(3u+v) / (16 u^3 v)
    if den % N == 0:
        return None
    g = math.gcd(den, N)
    if 1 < g < N:
        return g
    if g != 1:
        return None
    a24 = num * pow(den, -1, N) % N
    X, Z = pow(u, 3, N), pow(v, 3, N)
    for pp in pps:
        X, Z = ladder(pp, X, Z, a24, N)
        g = math.gcd(Z, N)
        if 1 < g < N:
            return g                 # proper factor: hit
        if g == N:
            return None              # both orders divided out: this curve is spent
    return None


def run_cell(items, B1, kmax):
    """items: list of (N, known_factor or None)."""
    global MULS
    pps = stage1_k(B1)
    MULS = 0
    t0 = time.time()
    hits = 0
    curves = 0
    found = []
    for N, p_known in items:
        got = None
        for i in range(kmax):
            sigma = (N * 1000003 + i * 7919) % 1000000 + 6
            curves += 1
            f = ecm_stage1(N, pps, sigma)
            if f is not None:
                got = f
                break
        if got is not None:
            hits += 1
            found.append((N, p_known, min(got, N // got)))
    return dict(hits=hits, n=len(items), curves=curves, secs=time.time() - t0,
                muls=MULS, found=found)


# ---------------- part A ----------------
def part_a():
    say("=" * 78)
    say("Part A  自然批：B 支合数 N∈[1e5,1e6]（pmin≤1000），ECM 有增量收益吗？")
    say("=" * 78)
    samples = gen_natural(100)
    hist = {}
    for N in samples:
        p = min_factor(N)
        b = 10 if p < 10 else (100 if p < 100 else 1000)
        hist[b] = hist.get(b, 0) + 1
    say(f"样本 {len(samples)} 例，N∈[{min(samples)},{max(samples)}]")
    say("pmin 分布：" + "  ".join(f"<{k}:{v}" for k, v in sorted(hist.items())))
    items = [(N, min_factor(N)) for N in samples]
    say("\n| B1 | k | 命中率 | 命中因子 ≤1000 的比例 | 命中因子 >1000 |")
    say("| --- | --- | --- | --- | --- |")
    for B1 in (110, 500, 1000):
        r = run_cell(items, B1, 8)
        small = sum(1 for _, _, f in r["found"] if f <= TRIAL_BOUND)
        big = len(r["found"]) - small
        say(f"| {B1} | 8 | {r['hits']/r['n']*100:.1f}% | {small}/{len(r['found'])} | {big} |")
    say("读数：这一批里 ECM 命中的因子**全部** ≤1000，即试除一秒可得的同一批因子；")
    say("      ECM 在此尺度没有增量收益（负结论，写进文档的价值就在这里）。")
    say("      原因：N≤1e6 时 pmin≤1000，而 B1≥110 的 ECM 逮的正是这一档。")


# ---------------- part B ----------------
def part_b():
    say("\n" + "=" * 78)
    say("Part B  控制批：N = p·q，q=999999999989（~1e12），p 取 4/5/6 位数")
    say("        形状贴近真实场景：小因子远小于 sqrt(N)，轨道窗口 ~q/6 ≈ 1.7e11 点")
    say("=" * 78)
    say("\n| p 位数 | B1 | k | 命中 | 命中率 | 平均曲线 | 模乘 | 秒 |")
    say("| --- | --- | --- | --- | --- | --- | --- | --- |")
    summary = {}
    for digits, lo, hi in BANDS:
        items = gen_controlled(digits, lo, hi, NS_PER_BAND)
        ps = [p for _, p in items]
        say(f"| — 档 {digits} 位：p∈[{min(ps)},{max(ps)}]，{len(items)} 例 — | | | | | | | |")
        for B1 in B1_GRID:
            for kmax in K_GRID:
                r = run_cell(items, B1, kmax)
                rate = r["hits"] / r["n"] * 100
                say(f"| {digits} | {B1} | {kmax} | {r['hits']}/{r['n']} | {rate:.1f}% | "
                    f"{r['curves']/r['n']:.1f} | {r['muls']:,} | {r['secs']:.2f} |")
                summary.setdefault(digits, []).append((B1, kmax, rate, r["secs"]))
    say("\n[选型汇总] 每档达到 ≥50% / ≥90% 的最小 (B1, k)：")
    for digits in sorted(summary):
        cells = summary[digits]
        for thr in (50, 90):
            ok = [c for c in cells if c[2] >= thr]
            if ok:
                best = min(ok, key=lambda c: (c[1], c[0]))
                say(f"  {digits} 位：≥{thr}% → B1={best[0]}, k={best[1]}（实测 {best[2]:.1f}%，{best[3]:.2f}s/{len_band(digits)} 例）")
            else:
                top = max(cells, key=lambda c: c[2])
                say(f"  {digits} 位：≥{thr}% 未达到（本网格最高 {top[2]:.1f}%，B1={top[0]}, k={top[1]}）")
    say("\n成本对照（同机、同一批）：")
    say("  轨道窗口 tmax+1 ≈ (q/6) ≈ 1.7e11 候选点/例 —— 该量级下单例扫描已不可行，")
    say("  所以 Part B 的 ECM 秒数不是「更便宜」，而是「唯一能走」。")
    say("  这条只作形状说明，不作复杂度结论。")


def len_band(digits):
    return NS_PER_BAND


def main():
    say("probe_ecm.py -- ECM stage-1 光滑预筛选型摸底（B1 x 曲线数 x 因子位数）")
    say("口径：候选点 = tmax+1, tmax = ((N//p - p)//2)//3（b=3t, a^2=N+9t^2）；成本 = 模乘 + 同机秒")
    say("")
    part_a()
    part_b()
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(LINES) + "\n")
    print(f"\n[written] {OUT}")


if __name__ == "__main__":
    main()
