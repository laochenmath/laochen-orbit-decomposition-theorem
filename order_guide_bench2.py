#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
阶/周期导引 —— 严谨基准 v2（性能优化版）

相对 v1 的关键优化:
  - 合法残差表 legal[] 只依赖 (mod_list, N mod P), 不依赖 N 本身。
    按 (mod_list, N mod P) 缓存, 同一模数集下大量 N 复用同一张表 -> 建表成本摊薄。
  - baseline/guided 的平方检测用 math.isqrt 一次。
  - 默认样本 800, 模数集 3 组, 不做超大 lcm。

输出: 总降幅 + 单例降幅(均值/中位数/σ/分位数) + 密度 + 同解判定。
"""
import math, sys, statistics, random, time
from functools import lru_cache

def is_square(n):
    r = math.isqrt(n)
    return r * r == n, r

def min_factor(N):
    r = math.isqrt(N)
    for d in range(3, r + 1, 2):
        if N % d == 0:
            return d
    return N

def bmax_of(N, pmin):
    return (N // pmin - pmin) // 2

# ---- 周期表: 只依赖 (mod_list, N mod P) ----
def _period_tables(mod_list, Nmod):
    """各模 r 的合法残差集 S_r = {t: (Nmod + 9t^2) mod r ∈ QR(r)}。Nmod 只需 N mod r。"""
    tabs = []
    for r in mod_list:
        QR = set((x * x) % r for x in range(r))
        nm = Nmod % r
        S = [t for t in range(r) if (nm + 9 * t * t) % r in QR]
        tabs.append((r, set(S)))
    return tabs

_cache = {}
def get_legal(mod_list, N):
    P = 1
    for r in mod_list:
        P = P * r // math.gcd(P, r)
    key = (mod_list, N % P)
    if key in _cache:
        return _cache[key]
    tabs = _period_tables(mod_list, N % P)
    legal = [t for t in range(P) if all((t % r) in S for r, S in tabs)]
    _cache[key] = (P, legal)
    return P, legal

def scan_baseline(N, pmin):
    tmax = bmax_of(N, pmin) // 3
    cand = 0; t = 0; hit = None
    while t <= tmax:
        cand += 1
        ok, a = is_square(N + 9 * t * t)
        if ok:
            b = 3 * t
            if a - b > 1 and a * a - b * b == N:
                hit = t; return cand, hit
        t += 1
    return cand, hit

def scan_guided(N, pmin, mod_list):
    tmax = bmax_of(N, pmin) // 3
    P, legal = get_legal(mod_list, N)
    cand = 0; hit = None
    full = tmax // P
    for cyc in range(full + 1):
        base = cyc * P
        for dt in legal:
            t = base + dt
            if t > tmax: break
            cand += 1
            ok, a = is_square(N + 9 * t * t)
            if ok:
                b = 3 * t
                if a - b > 1 and a * a - b * b == N:
                    hit = t; return cand, hit, P, len(legal)
    return cand, hit, P, len(legal)

def run_one(N, mod_list):
    pmin = min_factor(N)
    cb, hb = scan_baseline(N, pmin)
    cg, hg, P, nl = scan_guided(N, pmin, mod_list)
    same = (hb == hg)
    drop = (1 - cg / cb) if cb else 0
    return cb, cg, drop, same, nl / P if P else 0

def gen_samples(n, lo, hi, seed=20270101):
    random.seed(seed)
    out = []; tries = 0
    while len(out) < n and tries < n * 300:
        tries += 1
        N = random.randint(lo, hi)
        if N % 6 != 1: continue
        if min_factor(N) == N: continue
        out.append(N)
    return out

def pct(xs, q):
    xs = sorted(xs); k = (len(xs) - 1) * q
    f = math.floor(k); c = math.ceil(k)
    return xs[int(k)] if f == c else xs[f] * (c - k) + xs[c] * (k - f)

def bench(samples, mod_list, label):
    t0 = time.time()
    tb = tg = 0; drops = []; dens = []; same_all = True
    for N in samples:
        cb, cg, drop, same, d = run_one(N, mod_list)
        tb += cb; tg += cg; drops.append(drop); dens.append(d); same_all &= same
    tot = (1 - tg / tb) * 100 if tb else 0
    print(f"\n=== {label} | 模数集={mod_list} | 样本={len(samples)} ===")
    print(f"候选点: 基线={tb}  导引={tg}  总降幅={tot:.2f}%")
    print(f"单例降幅: 均值={statistics.mean(drops)*100:.2f}%  中位数={statistics.median(drops)*100:.2f}%  σ={statistics.pstdev(drops)*100:.2f}%")
    print(f"分位: p10={pct(drops,.1)*100:.1f} p25={pct(drops,.25)*100:.1f} p50={pct(drops,.5)*100:.1f} p75={pct(drops,.75)*100:.1f} p90={pct(drops,.9)*100:.1f}")
    print(f"合法残差密度均值={statistics.mean(dens)*100:.2f}%  同解={same_all}  {'PASS' if same_all else 'FAIL'}  用时={time.time()-t0:.1f}s")
    return dict(tot=tot, mean=statistics.mean(drops)*100, median=statistics.median(drops)*100,
                sd=statistics.pstdev(drops)*100, same=same_all, tb=tb, tg=tg)

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 800
    print(f"[主表] 生成 B 支(6k+1)合数 n={n}, N∈[1e5,1e6]")
    s = gen_samples(n, 100000, 1000000)
    print(f"实际 {len(s)} 个, N∈[{min(s)},{max(s)}]")
    for ms in [(5,7,11,13),(5,7,11,13,17),(5,7,11,13,17,19)]:
        bench(s, ms, "B支 1e5-1e6")
    print("\n########## 分层(模数集=5,7,11,13) ##########")
    for lo,hi,tag in [(100000,300000,"小"),(300000,700000,"中"),(700000,1000000,"大")]:
        ss = gen_samples(min(n//3,500), lo, hi)
        if ss: bench(ss,(5,7,11,13),f"B支 {tag} N∈[{lo//1000}k,{hi//1000}k]")

if __name__ == "__main__":
    main()
