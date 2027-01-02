#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
覆盖类命题的独立复算门禁（T47 / T48 的表层事实）

为什么要这个脚本：
  "联合状态数是多少""一个模能覆盖几项"这类命题，真理在有限窗口里，
  不在推理里。Lean 侧的 `Check.lean` 用 #eval 把它们打印出来，但
  #eval 只会打印、不会失败——错了照样 exit 0。所以这里用纯 Python
  独立复算同一批表，并 assert，失败即非零退出，可以挂在 CI 或手工跑。

跑法：
  & "D:\Py\python.exe" selfcheck_tables.py
  全部通过 exit 0；任何一条不符 exit 1 并打印差异。
"""

import array
import math
import os
import re
import sys
from itertools import combinations
from math import gcd, isqrt

MODS = [6, 8, 12, 24, 36, 48]

# 预期值（与 Framework40.lean 的 t45 / t47 / t48_count 口径一致）
EXPECT_JOINT_36_48 = 144
EXPECT_JOINT_24_36_48 = 144
EXPECT_JOINT_24_36 = 72
EXPECT_COVER = [1, 1, 2, 4, 3, 5]
EXPECT_REVERSE = [5, 3, 4, 2, 1, 1]


def joint_size(mods, span):
    """在 0..span-1 上，(n % m for m in mods) 的去重个数。"""
    return len({tuple(n % m for m in mods) for n in range(span)})


def cover_table(mods):
    """覆盖数：模 m 能定哪些 k，条件是 k | m（知道 mod m 就能知道 mod k）。"""
    return [sum(1 for k in mods if m % k == 0) for m in mods]


def reverse_table(mods):
    """反向表：哪些 k 能定 m，条件是 m | k。这不是覆盖数，仅作防反向的对照。"""
    return [sum(1 for k in mods if k % m == 0) for m in mods]


def is_complete(S):
    """集合 S 完备 ⟺ lcm(S) 被六模全部整除 ⟺ 由 mod lcm(S) 同余可推六模全同。"""
    L = 1
    for s in S:
        L = L * s // gcd(L, s)
    return all(L % k == 0 for k in MODS)


def two_layer_lower_bound():
    """两层下界：六模内最小充分集 = 2（唯一 (36,48)）；放开模集合 = 1，那个 1 取 144。"""
    size1 = [S for S in combinations(MODS, 1) if is_complete(S)]
    size2 = [S for S in combinations(MODS, 2) if is_complete(S)]
    m_full = next(m for m in range(1, 4096) if all(m % k == 0 for k in MODS))
    tight = len({tuple(n % k for k in MODS) for n in range(144)}) == 144
    return len(size1), size2, m_full, tight


def _pi_prefix(n_max):
    """返回 pi 前缀计数（array('i')，pre[i] = pi(i)）。"""
    sieve = bytearray([1]) * (n_max + 1)
    sieve[0:2] = b"\x00\x00"
    i = 2
    while i * i <= n_max:
        if sieve[i]:
            lst = (n_max - i * i) // i + 1
            sieve[i * i::i] = bytearray(lst)
        i += 1
    pre = array.array("i", bytes(4 * (n_max + 1)))
    cnt = 0
    for j in range(n_max + 1):
        if sieve[j]:
            cnt += 1
        pre[j] = cnt
    return pre


def _depth_argmin(N, c_gate):
    """T(P) = pi(P) + c*N/(6P) 在 [2, 4*sqrt N + 10] 上的 argmin（1% 倍增网格，首段逐点）。"""
    r = isqrt(N)
    pre = _pi_prefix(4 * r + 10)
    hi = 4 * r + 10
    bestP, bestT, P = 0, None, 2
    while True:
        T = pre[P] + c_gate * N / (6.0 * P)
        if bestT is None or T < bestT:
            bestP, bestT = P, T
        if P >= hi:
            break
        P = P + 1 if P < 10 else min(int(P * 1.01) + 1, hi)
    return bestP


def threshold_ratio(N, c_gate):
    """ratio = P_int/sqrt N = sqrt(c*lnN/6)；ratio>1 连续解在边界外。"""
    return math.sqrt(c_gate * math.log(N) / 6.0)


def depth_checks():
    """试除深度门禁：一条断言干两件事。

    (ii) 阈值公式自洽：ratio(N*) = 1 当且仅当 N* = exp(6/c)；
    (i)  越界方向与 ratio 一致：ratio >= 1.5 必越界，ratio <= 1 必不越界；
         1 < ratio < 1.5 为连续近似失效的模糊带（pi 是阶梯函数），本门禁不取样。
    """
    out = []
    for c in (1.0, 0.111, 0.5):
        nstar = math.exp(6.0 / c)
        out.append((f"阈值自洽 ratio(N*)=1 (c={c})", round(threshold_ratio(nstar, c), 12), 1.0))
    for N in (10 ** 6, 10 ** 9):
        Po = _depth_argmin(N, 1.0)
        out.append((f"最坏档 c=1, N=1e{len(str(N)) - 1}: P*>sqrt N", Po > isqrt(N), True))
    for N in (10 ** 6, 10 ** 9, 10 ** 12):
        Po = _depth_argmin(N, 0.111)
        out.append((f"典型档 c=0.111, N=1e{len(str(N)) - 1}: P*<=sqrt N", Po <= isqrt(N), True))
    return out


README_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "README.md")

WHEEL_PRIMES = {
    6: (2, 3),
    30: (2, 3, 5),
    210: (2, 3, 5, 7),
    2310: (2, 3, 5, 7, 11),
}


def _coprimes_upto(X, W, primes):
    """1..X 内与 W 互素的整数个数，容斥精确计数（从基数 X 起算）。"""
    total = X
    n = len(primes)
    for mask in range(1, 1 << n):
        prod = 1
        bits = 0
        for i in range(n):
            if mask >> i & 1:
                prod *= primes[i]
                bits += 1
        t = X // prod
        total += -t if bits % 2 == 1 else t
    return total


def _readme_section(head):
    """取 README 里以 '#### <head>' 开头的一节（到下一个 ### 级标题为止）。"""
    with open(README_PATH, encoding="utf-8") as fh:
        text = fh.read()
    i = text.find("#### " + head)
    if i < 0:
        return None
    j = text.find("\n### ", i)
    return text[i:j if j > i else len(text)]


def const_layer_checks():
    """常数层三栏纪律（§2.11.6）：把"不可跨栏相乘"写成会红会绿的断言。

    A1 轮筛计数公式 == 枚举：精确整数比对。公式写错时读数会整体偏，
       而偏了的读数照样能编出"1.61x"这种看着合理的数。
    A2 相对 6k 跑道的 headroom 落在实测区间、且 <= 2.2：
       防把 6x 与轮筛收益二次主张成 10x。
    A3 三栏不混算的可执行形态：
       a) §2.11.6 内不得出现数值连乘（跨栏相乘的唯一记号形态，
          排除 2\\times10^7 这类科学计数法）
       b) 文本必须显式写出「不可跨栏相乘」
       c) 实现层最扎眼的 9.81x 必须与适用域同段出现（N<2^63 或 N/A）
       d) 小节本身必须存在且足够长（防段落被删后断言空过）
    """
    out = []

    # A1: 公式 vs 枚举
    for W, primes in WHEEL_PRIMES.items():
        X = 50000
        exact = _coprimes_upto(X, W, primes)
        brute = sum(1 for d in range(1, X + 1) if gcd(d, W) == 1)
        out.append((f"A1 轮筛计数公式=枚举 (W={W})", exact == brute, True))

    # A2: 相对现有 6k 跑道的 headroom
    X = 10 ** 7
    head = _coprimes_upto(X, 6, WHEEL_PRIMES[6]) / _coprimes_upto(X, 2310, WHEEL_PRIMES[2310])
    out.append(("A2 相对 6k 跑道 headroom 在实测区间", 1.55 <= head <= 1.70, True))
    out.append(("A2 headroom<=2.2（防 6x 二次主张）", head <= 2.2, True))

    # A3: 三栏纪律
    sec = _readme_section("2.11.6 常数层")
    out.append(("A3d §2.11.6 存在且非空", bool(sec) and len(sec) > 800, True))
    if sec:
        cross = re.findall(r"\d+(?:\.\d+)?\s*\\times\s*(?!10\^)\d", sec)
        out.append(("A3a 无数值连乘（跨栏相乘记号）", len(cross), 0))
        out.append(("A3b 写明「不可跨栏相乘」", "不可跨栏相乘" in sec, True))
        paras = [p for p in sec.split("\n\n") if "9.81" in p]
        guarded = bool(paras) and all(("2^{63}" in p) or ("N/A" in p) for p in paras)
        out.append(("A3c 9.81x 与适用域同段出现", guarded, True))
    return out


def main():
    checks = []

    # 7) 试除深度：可行域 P<=sqrt N 与阈值公式 N*=exp(6/c)
    checks.extend(depth_checks())
    # 8) 常数层三栏纪律（§2.11.6）：公式对枚举、headroom 防吹、不可跨栏相乘
    checks.extend(const_layer_checks())
    # 1) 联合状态数 = lcm，不是乘积
    checks.append(("(mod36,mod48) 在 0..143 上互异", joint_size([36, 48], 144), EXPECT_JOINT_36_48))
    checks.append(("(mod24,mod36,mod48) 在 0..143 上互异", joint_size([24, 36, 48], 144), EXPECT_JOINT_24_36_48))
    checks.append(("(mod24,mod36) 在 0..71 上互异", joint_size([24, 36], 72), EXPECT_JOINT_24_36))

    # 2) 覆盖数表（T48）
    cov = cover_table(MODS)
    checks.append(("覆盖数表 k|m", cov, EXPECT_COVER))

    # 3) 单模极限：最大覆盖 5，且只有 48 达到
    checks.append(("覆盖数最大值", max(cov), 5))
    checks.append(("达 5 的模个数", cov.count(5), 1))
    checks.append(("达 5 的那个模", MODS[cov.index(5)], 48))

    # 4) 防反向：m|k 方向给出的是另一张表，不能当覆盖数用
    rev = reverse_table(MODS)
    checks.append(("反向表 m|k（仅对照，非覆盖数）", rev, EXPECT_REVERSE))

    # 5) 36 ∤ 48：单模 48 定不了 36（T48 t48_neg 的数值影子）
    checks.append(("36 ∤ 48（48 % 36）", 48 % 36, 12))
    checks.append(("mod48 相同的 0 与 48，mod36 是否相同", 0 % 36 == 48 % 36, False))

    # 6) 两层下界（T49 的表）：六模内最小充分集 = 2，放开后 = 1，那个 1 取 144
    n1, s2, m_full, tight = two_layer_lower_bound()
    checks.append(("六模内 size1 完备集个数（T48 的另一面）", n1, 0))
    checks.append(("六模内 size2 完备集（T47c）", s2, [(36, 48)]))
    checks.append(("放开后最小单模底（T49）", m_full, 144))
    checks.append(("144 紧性：0..143 六模指纹互异", tight, True))

    ok = True
    print(f"{'检查项':<42}{'实算':<14}{'预期':<14}结果")
    print("-" * 78)
    for name, got, want in checks:
        good = got == want
        ok = ok and good
        print(f"{name:<42}{str(got):<14}{str(want):<14}{'PASS' if good else 'FAIL'}")

    print("-" * 78)
    print(f"总计 {len(checks)} 项：{'全部 PASS' if ok else '存在 FAIL'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
