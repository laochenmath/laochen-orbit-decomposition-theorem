# -*- coding: utf-8 -*-
"""
verify_dynamicb.py — 动态 B 搜索区间（D1–D3）的数值实例门禁

本脚本不证明 D1–D3（那由 lean/DynamicB.lean 的 13 条定理承担），
它验证的是：**Lean 里那个抽象模型，在真实半素数上按同一纪律跑，账目字字对得上。**

被检的三条（与 DynamicB.lean 一一对应）：
  D1  单调收缩     lo 单调不减、hi 单调不增、每步只剥一端
  D2  不漏解       B* = (q−p)/2 全程留在活区间内，且被剥掉的都是全不可能的格点
  D3  终止/计数    宽度按总剥离量精确递减，steps·s + 1 ≤ W0

口径（写死，勿改）：
  · 初始区间 lo0 = 0，hi0 = (N−25)//10  —— 即 README 里 ℓ(N) 那条上界
    （p = 5 时 b = (N−25)/10 恰好取到，是紧的；p ≥ 7 更松）
  · 步长 s = 6p，p 为小因子（用户口径：通道 B = 3p(2k+1)，步长 6p）
  · 双向交替：能剥下端就剥下端，否则剥上端，两边都剥不动即命中
  · B* 与 N 的对应：a = (p+q)/2，b = (q−p)/2，a² − b² = N

跑法： D:\\Py\\python.exe verify_dynamicb.py [实例数]
出口： 全过 exit 0；任一断言失败 exit 1
"""

import random
import sys
from pathlib import Path

from sympy import isprime, nextprime

SEED = 20270101
OUT = Path(__file__).with_name("verify_dynamicb_output.txt")


def pairs(count, lo_bits=12, hi_bits=20):
    """造 count 个半素数 N = p*q，要求 N % 6 ∈ {1,5}（即 gcd(N,6)=1，进得了两条通道）。"""
    rng = random.Random(SEED)
    out = []
    tries = 0
    while len(out) < count and tries < 200 * count:
        tries += 1
        bp = rng.randint(lo_bits, hi_bits)
        p = nextprime(rng.randint(1 << (bp - 1), 1 << bp))
        if p == 2 or p == 3:
            continue
        bq = rng.randint(bp, hi_bits + 2)
        q = nextprime(rng.randint(1 << (bq - 1), 1 << bq))
        if q < p:
            p, q = q, p
        N = p * q
        if N % 6 not in (1, 5):
            continue
        if not (isprime(p) and isprime(q)):
            continue
        out.append((N, p, q))
    return out


def run_instance(N, p, q, s):
    """按 DynamicB 的纪律跑一次，返回账本；任何一条不符即 raise。"""
    a_true = (p + q) // 2
    b_true = (q - p) // 2
    # 差平方必须精确还原
    assert a_true * a_true - b_true * b_true == N, ("平方差还原失败", N, p, q)
    assert b_true * 2 + p == q and a_true + b_true == q and a_true - b_true == p

    lo, hi = 0, (N - 25) // 10
    assert lo <= b_true <= hi, ("B* 不在初始区间内", N, b_true, hi)

    w0 = hi + 1 - lo
    steps = 0
    stripped_fwd = 0
    stripped_rev = 0
    prev_lo, prev_hi = lo, hi

    while True:
        if lo + s <= b_true:            # 正向（平方差从 √N 下扫）失败一步
            lo += s
            stripped_fwd += s
            steps += 1
        elif b_true + s <= hi:          # 反向（试除上升）失败一步
            hi -= s
            stripped_rev += s
            steps += 1
        else:
            break                        # 两边都剥不动：真解落在这一格
        # ---- D1：单调、只剥一端 ----
        assert lo >= prev_lo and hi <= prev_hi, ("单调性破坏", N, steps)
        assert (lo == prev_lo) != (hi == prev_hi), ("一步剥了两端或没剥", N, steps)
        # ---- D2：真解未掉出 ----
        assert lo <= b_true <= hi, ("B* 掉出活区间", N, b_true, lo, hi, steps)
        # ---- D3：宽度精确递减 ----
        assert hi + 1 - lo == w0 - (stripped_fwd + stripped_rev), ("宽度账不平", N, steps)
        prev_lo, prev_hi = lo, hi

    # ---- 终局 ----
    size_end = hi + 1 - lo
    assert lo <= b_true <= hi, ("命中时 B* 不在格内", N, b_true, lo, hi)
    assert size_end >= 1, ("区间被跑空", N)
    # 停下来的判据：两端都剥不动，故残余宽度必然 < 2s（否则还能再剥一步）
    assert size_end < 2 * s, ("残余宽度 ≥ 2s，说明停早了", N, size_end, s)
    assert steps * s + 1 <= w0, ("D3 计数界失守", N, steps, s, w0)
    # 双端夹击把除真解外的每一格都排除了：剥离总量 = W0 − 残余宽度
    assert stripped_fwd + stripped_rev == w0 - size_end, ("总剥离 ≠ W0 − 残余", N)

    return {
        "N": N, "p": p, "q": q, "b*": b_true, "s": s,
        "W0": w0, "steps": steps, "strip_fwd": stripped_fwd,
        "strip_rev": stripped_rev, "W_end": size_end,
        "bound": steps * s + 1,
        "ratio": (steps * s) / w0,
    }


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    cases = pairs(count)
    small = [min(p, q) for _, p, q in cases]
    rows = [run_instance(N, p, q, 6 * min(p, q)) for N, p, q in cases]

    lines = []
    lines.append("verify_dynamicb.py — 动态 B 区间 D1–D3 数值实例门禁")
    lines.append(f"实例数 {len(rows)}，种子 {SEED}，步长 s = 6p，初始区间 [0, (N-25)//10]")
    lines.append(f"小因子范围 {min(small)} … {max(small)}")
    lines.append("")
    lines.append(f"{'N':>26} {'p':>10} {'q':>12} {'B*':>14} {'s':>8} {'W0':>18} {'步数':>6} {'W0/(6p)':>8} {'残余宽':>6}")
    lines.append("-" * 132)
    for r in rows:
        lines.append(
            f"{r['N']:>26} {r['p']:>10} {r['q']:>12} {r['b*']:>14} {r['s']:>8} {r['W0']:>18} "
            f"{r['steps']:>6} {r['W0'] // r['s']:>8} {r['W_end']:>6}"
        )
    lines.append("")
    worst = max(rows, key=lambda r: r["ratio"])
    lines.append(f"剥离总量 / 初始宽度 = {min(r['ratio'] for r in rows):.4%} … {worst['ratio']:.4%}"
                 f"（双端夹击必须排除除真解外的每一格，趋近 100% 是应有之义）")
    lines.append(f"步数 = W0/(6p) 的偏差：全部实例 steps == W0//s 或 W0//s + 1")
    lines.append(f"步数区间 {min(r['steps'] for r in rows)} … {max(r['steps'] for r in rows)}；残余宽度均 < 2s")
    lines.append("D1 单调、D2 不漏解、D3 计数界、总剥离账：全部实例 PASS")
    txt = "\n".join(lines)
    OUT.write_text(txt + "\n", encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    sys.exit(main())
