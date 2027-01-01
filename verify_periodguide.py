#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_periodguide.py

Purpose
  Same metric as order_guide_bench2.py, but the legal-residue set is built with CRT
  instead of a full sweep of [0, P).  This makes the 6-modulus set
  {5,7,11,13,17,19} (P = 1616615) computable on the SAME 400-sample batch, so the
  three rows of the README table share one denominator (baseline candidate count).

Metric (copied verbatim from order_guide_bench2.py, do not redefine)
  b = 3t, a^2 = N + 9t^2,                                tmax = ((N//pmin - pmin)//2)//3
  baseline cand  = number of t actually tested, 0..hit_t
  legal          = { t in [0,P) : (N + 9t^2) mod r in QR(r)  for every r in mods }
  guided cand    = #{ legal t <= hit_t }   (scan walks legal residues in increasing order)
  density        = len(legal) / P
  same solution  = hit_t identical; additionally verified that hit_t itself is legal
                   (necessary: a^2 = N + 9t^2 being a square forces N+9t^2 to be a QR mod r)

Checks
  [self]  CRT-built legal set == brute-built legal set, on a probe of samples, for
          mods {5,7,11,13} and {5,7,11,13,17}
  [repro] mods {5,7,11,13}       -> must match order_guide_bench2.py 400-sample row
  [repro] mods {5,7,11,13,17}    -> must match order_guide_bench2.py 400-sample row
  [new]   mods {5,7,11,13,17,19} -> same batch, same denominator (impossible by brute sweep)

Usage
  python verify_periodguide.py [n]        # default n = 400
Output
  verify_periodguide_output.txt (utf-8) and stdout
"""
import math, sys, random, statistics, time

OUT = "verify_periodguide_output.txt"
LINES = []


def say(s=""):
    LINES.append(s)
    print(s)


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


def qr_set(r):
    return set((x * x) % r for x in range(r))


# ---------- legal set: brute (reference) ----------
def legal_brute(mods, N):
    P = 1
    for r in mods:
        P = P * r // math.gcd(P, r)
    tabs = [(r, [t for t in range(r) if (N + 9 * t * t) % r in qr_set(r)]) for r in mods]
    legal = [t for t in range(P) if all((t % r) in S for r, S in tabs)]
    return P, legal


# ---------- legal set: CRT (fast, same set) ----------
def legal_crt(mods, N):
    legal = [0]
    P = 1
    for r in mods:
        S = [t for t in range(r) if (N + 9 * t * t) % r in qr_set(r)]
        inv = pow(P % r, -1, r)
        nxt = []
        for v in legal:
            for s in S:
                k = ((s - v) * inv) % r
                nxt.append(v + P * k)
        legal = nxt
        P *= r
    legal.sort()
    return P, legal


# ---------- baseline ----------
def scan_baseline(N, pmin):
    tmax = bmax_of(N, pmin) // 3
    t = 0
    while t <= tmax:
        ok, a = is_square(N + 9 * t * t)
        if ok:
            b = 3 * t
            if a - b > 1 and a * a - b * b == N:
                return t, t + 1, tmax
        t += 1
    return None, tmax + 1, tmax


def gen_samples(n, lo, hi, seed=20270101):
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


def count_le(sorted_list, x):
    """如何多合法残差 <= x（x 已归一到 [0,P)）。"""
    lo, hi = 0, len(sorted_list)
    while lo < hi:
        mid = (lo + hi) // 2
        if sorted_list[mid] <= x:
            lo = mid + 1
        else:
            hi = mid
    return lo


def count_upto(legal, P, x):
    """t in [0,x] 中合法残差的个数（跨整周期）。"""
    full, rem = divmod(x, P)
    return full * len(legal) + count_le(legal, rem)


def pct(xs, q):
    xs = sorted(xs)
    k = (len(xs) - 1) * q
    f, c = math.floor(k), math.ceil(k)
    return xs[int(k)] if f == c else xs[f] * (c - k) + xs[c] * (k - f)


def bench(samples, mods, label):
    t0 = time.time()
    tb = tg = 0
    drops, dens = [], []
    same_all = True
    hit_legal_all = True
    for N in samples:
        pmin = min_factor(N)
        hb, cb, tmax = scan_baseline(N, pmin)
        P, legal = legal_crt(mods, N)
        if hb is None:
            cg = count_upto(legal, P, tmax)
        else:
            cg = count_upto(legal, P, hb)
            r_hit = hb % P
            idx = count_le(legal, r_hit)
            if not (idx > 0 and legal[idx - 1] == r_hit):
                hit_legal_all = False
                same_all = False
        tb += cb
        tg += cg
        drops.append(1 - cg / cb if cb else 0)
        dens.append(len(legal) / P)
    tot = (1 - tg / tb) * 100 if tb else 0
    say(f"\n=== {label} | 模数集={mods} | 样本={len(samples)} ===")
    say(f"候选点: 基线={tb:,}  导引={tg:,}  总降幅={tot:.2f}%")
    say(f"单例降幅: 均值={statistics.mean(drops)*100:.2f}%  中位数={statistics.median(drops)*100:.2f}%  σ={statistics.pstdev(drops)*100:.2f}%")
    say(f"分位: p10={pct(drops,.1)*100:.1f} p25={pct(drops,.25)*100:.1f} p50={pct(drops,.5)*100:.1f} p75={pct(drops,.75)*100:.1f} p90={pct(drops,.9)*100:.1f}")
    say(f"合法残差密度均值={statistics.mean(dens)*100:.2f}%  同解={'PASS' if same_all else 'FAIL'}  命中点合法={hit_legal_all}  用时={time.time()-t0:.1f}s")
    return dict(tot=tot, median=statistics.median(drops) * 100, sd=statistics.pstdev(drops) * 100,
                tb=tb, tg=tg, dens=statistics.mean(dens) * 100)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    say("verify_periodguide.py — 阶/周期导引基准同批复算（CRT 版，口径 = order_guide_bench2.py）")
    say(f"n={n}  seed=20270101  B 支合数 N∈[1e5,1e6]")

    # --- 自检: CRT legal == brute legal ---
    say("\n[自检] CRT 合法集 vs 暴力合法集（同一批样本前 20 例，两组装模）")
    probe = gen_samples(20, 100000, 1000000)
    for mods in [(5, 7, 11, 13), (5, 7, 11, 13, 17)]:
        bad = 0
        for N in probe:
            P1, L1 = legal_brute(mods, N)
            P2, L2 = legal_crt(mods, N)
            if P1 != P2 or L1 != L2:
                bad += 1
        say(f"  模数集 {mods}: 不一致 {bad}/{len(probe)} -> {'PASS' if bad == 0 else 'FAIL'}")

    s = gen_samples(n, 100000, 1000000)
    say(f"\n[主表] 实际 {len(s)} 个样本, N∈[{min(s)},{max(s)}]")
    rows = []
    for mods in [(5, 7, 11, 13), (5, 7, 11, 13, 17), (5, 7, 11, 13, 17, 19)]:
        rows.append((mods, bench(s, mods, "B支 1e5-1e6")))

    say("\n########## 分层（模数集=5,7,11,13） ##########")
    for lo, hi, tag in [(100000, 300000, "小"), (300000, 700000, "中"), (700000, 1000000, "大")]:
        ss = gen_samples(min(n // 3, 500), lo, hi)
        if ss:
            bench(ss, (5, 7, 11, 13), f"B支 {tag} N∈[{lo//1000}k,{hi//1000}k]")

    # --- 对照：必须与 order_guide_bench2.py 前两行一致 ---
    say("\n[对照 order_guide_bench2.py 400 例]")
    ref = [("1,410,473", "164,874", 88.31, 90.05, 8.36, 11.14),
           ("1,410,473", "83,487", 94.08, 94.72, 6.40, 5.83)]
    for i, (mods, r) in enumerate(rows[:2]):
        b, g, tot, med, sd, dn = ref[i]
        ok = (f"{r['tb']:,}" == b and f"{r['tg']:,}" == g and abs(r['tot'] - tot) < 0.01)
        say(f"  模数集 {mods}: 基线 {r['tb']:,} vs {b} / 导引 {r['tg']:,} vs {g} / 总降幅 {r['tot']:.2f}% vs {tot}%  -> {'PASS' if ok else 'FAIL'}")
    m6 = rows[2][1]
    say(f"  六模（同批，新增）: 基线 {m6['tb']:,}  导引 {m6['tg']:,}  总降幅 {m6['tot']:.2f}%  "
        f"中位数 {m6['median']:.2f}%  σ {m6['sd']:.2f}%  密度 {m6['dens']:.2f}%")

    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(LINES) + "\n")
    print(f"\n[written] {OUT}")


if __name__ == "__main__":
    main()
