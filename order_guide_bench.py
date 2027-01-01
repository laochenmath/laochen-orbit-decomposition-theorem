#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
阶/周期导引 —— 严谨基准（把 88% 从"30例小样本"做成带离散度的确切数字）

相对 order_guide_scan.py 的加强:
  1) 大样本: 默认 2000 个 B 支合数(6k+1), 可配。
  2) 多模数集: 对比几组代表小模数, 看降幅对模数集的敏感度。
  3) 统计: 总降幅(按候选点汇总) + 单例降幅的均值/中位数/标准差/分位数。
  4) 分层: 按 N 的位宽(或 bmax 量级)分层, 看降幅是否随规模稳定。
  5) 正确性: guided 必须与 baseline 同解, 任一失配即整体判 FAIL。

口径不变: 不改最坏复杂度类(仍 O(b_max)=O(N/p_min)); 改的是典型实例行走格数。
"""
import math, sys, statistics, random
from collections import Counter

def is_square(n):
    r = math.isqrt(n)
    return r * r == n, r

def square_residues(r):
    return sorted({(x * x) % r for x in range(r)})

def bmax_of(N, pmin):
    return (N // pmin - pmin) // 2

def min_factor(N):
    r = math.isqrt(N)
    for d in range(3, r + 1, 2):
        if N % d == 0:
            return d
    return N

def scan_baseline(N, pmin, stat):
    bmax = bmax_of(N, pmin); tmax = bmax // 3; t = 0
    while t <= tmax:
        stat['cand'] += 1; stat['check'] += 1
        ok, a = is_square(N + 9 * t * t)
        if ok:
            b = 3 * t
            if a - b > 1 and a * a - b * b == N:
                stat['hit_t'] = t; return (a, b)
        t += 1
    return None

def build_period_table(r, N):
    SR = set(square_residues(r))
    S = [t for t in range(r) if (N + 9 * t * t) % r in SR]
    return r, S

def scan_guided(N, pmin, stat, mod_list):
    bmax = bmax_of(N, pmin); tmax = bmax // 3
    tables = [build_period_table(r, N) for r in mod_list]
    P = 1
    for r, _ in tables:
        P = P * r // math.gcd(P, r)
    legal = [t for t in range(P) if all((t % r) in S for r, S in tables)]
    stat['period'] = P; stat['legal_in_period'] = len(legal)
    stat['density'] = len(legal) / P if P else 0
    full, rem = divmod(tmax, P)
    for cyc in range(full + 1):
        base = cyc * P
        for dt in legal:
            t = base + dt
            if t > tmax: break
            stat['cand'] += 1; stat['check'] += 1
            ok, a = is_square(N + 9 * t * t)
            if ok:
                b = 3 * t
                if a - b > 1 and a * a - b * b == N:
                    stat['hit_t'] = t; return (a, b)
    return None

def run_one(N, mod_list):
    pmin = min_factor(N)
    sb = {'cand': 0, 'check': 0, 'hit_t': None}
    sg = {'cand': 0, 'check': 0, 'hit_t': None, 'period': 0, 'legal_in_period': 0, 'density': 0}
    rb = scan_baseline(N, pmin, sb)
    rg = scan_guided(N, pmin, sg, mod_list)
    ok = (rb == rg) and (sb['hit_t'] == sg['hit_t'])
    return {'N': N, 'pmin': pmin, 'bmax': bmax_of(N, pmin),
            'baseline': sb, 'guided': sg, 'same': ok,
            'drop': (1 - sg['cand'] / sb['cand']) if sb['cand'] else 0}

def gen_samples(n, lo, hi, seed=20270101):
    random.seed(seed)
    out = []
    tries = 0
    while len(out) < n and tries < n * 200:
        tries += 1
        N = random.randint(lo, hi)
        if N % 2 == 0 or N % 3 == 0: continue
        if N % 6 != 1: continue          # 只测 B 支
        if min_factor(N) == N: continue  # 只要合数
        out.append(N)
    return out

def pct(xs, q):
    xs = sorted(xs); k = (len(xs) - 1) * q
    f = math.floor(k); c = math.ceil(k)
    if f == c: return xs[int(k)]
    return xs[f] * (c - k) + xs[c] * (k - f)

def bench(samples, mod_list, label):
    tot_b = tot_g = 0; drops = []; same_all = True; dens = []
    for N in samples:
        r = run_one(N, mod_list)
        tot_b += r['baseline']['cand']; tot_g += r['guided']['cand']
        drops.append(r['drop']); same_all &= r['same']
        dens.append(r['guided']['density'])
    tot_drop = (1 - tot_g / tot_b) * 100 if tot_b else 0
    print(f"\n=== {label}  (模数集={mod_list}, 样本={len(samples)}) ===")
    print(f"候选点汇总: 基线={tot_b}  导引={tot_g}  总降幅={tot_drop:.2f}%")
    print(f"单例降幅: 均值={statistics.mean(drops)*100:.2f}%  "
          f"中位数={statistics.median(drops)*100:.2f}%  "
          f"标准差={statistics.pstdev(drops)*100:.2f}%")
    print(f"分位数: p10={pct(drops,0.10)*100:.1f}%  p25={pct(drops,0.25)*100:.1f}%  "
          f"p50={pct(drops,0.5)*100:.1f}%  p75={pct(drops,0.75)*100:.1f}%  p90={pct(drops,0.90)*100:.1f}%")
    print(f"合法残差密度: 均值={statistics.mean(dens)*100:.2f}%")
    print(f"正确性: 同解={same_all}  ({'PASS' if same_all else 'FAIL 漏/错解'})")
    return {'tot_drop': tot_drop, 'mean': statistics.mean(drops)*100,
            'median': statistics.median(drops)*100, 'stdev': statistics.pstdev(drops)*100,
            'same': same_all, 'tot_b': tot_b, 'tot_g': tot_g}

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    print(f"生成 B 支(6k+1)合数样本 n={n} ...")
    # 中等规模段(与 88% 原口径可比): 1e5~1e6
    samples = gen_samples(n, 100000, 1000000)
    print(f"实际样本 {len(samples)} 个, N 范围 [{min(samples)}, {max(samples)}]")
    mod_sets = [(5, 7, 11, 13), (5, 7, 11, 13, 17), (5, 7, 11, 13, 17, 19)]
    res = []
    for ms in mod_sets:
        res.append(bench(samples, ms, f"B支 1e5-1e6"))
    # 分层: 按 bmax 量级(小/中/大)看稳定性, 用固定模数集
    print("\n\n########## 分层(模数集=5,7,11,13) ##########")
    for lo, hi, tag in [(100000, 300000, "小(bmax~1e4-1e5)"),
                        (300000, 700000, "中"),
                        (700000, 1000000, "大(bmax~1e5-1e6)")]:
        s = gen_samples(min(n // 3, 600), lo, hi)
        if s: bench(s, (5, 7, 11, 13), f"B支 {tag}")
    allsame = all(r['same'] for r in res)
    print(f"\n[总判定] 全部模数集同解: {allsame}  -> {'PASS' if allsame else 'FAIL'}")

if __name__ == "__main__":
    main()
