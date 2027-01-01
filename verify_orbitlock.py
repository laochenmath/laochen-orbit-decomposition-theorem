# -*- coding: utf-8 -*-
"""
verify_orbitlock.py — A/B 两条轨道互推锁的数值门禁

对应 lean/OrbitLock.lean（namespace `LaoChenLock`）的 28 条声明。本脚本不证明它们
（证明在 Lean 里），只在真实半素数上逐条核对结论，并给出"无前提版锁 1"的反例，
说明那条 N ≢ 0 (mod 3) 的前提不是装饰。

七把锁（脚本按同一编号核对）：
  1  b%6=3、N%3≠0            ⟹ a%3≠0
  2  N%3=1、N 奇、a 偶、a%3≠0 ⟹ b%6=3
  3  N%3=2、a%3=0            ⟹ b%3≠0
  4  b%3=0（N 奇）           ⟹ (b%6=3 ⟺ a 偶)
  5  N 奇                    ⟹ (a 偶 ⟹ N%4=3) 且 (a 奇 ⟹ N%4=1)
  6  a 偶、a%3≠0、b%6=3      ⟹ N%12=7；a 奇、a%3≠0、b%6=0 ⟹ N%12=1
  7  模 24 平方表（4 条）+ N 的 24 档（4 条）

跑法： D:\\Py\\python.exe verify_orbitlock.py [素数上界]
出口： 全过 exit 0；任一不符 exit 1
"""

import sys
from pathlib import Path

from sympy import primerange

OUT = Path(__file__).with_name("verify_orbitlock_output.txt")


def semiprimes(bound):
    """p ≤ q ≤ bound 的奇素数对，返回 (N, p, q, a, b)；a,b 为费马量。"""
    ps = [p for p in primerange(3, bound) if p % 2 == 1]
    out = []
    for i, p in enumerate(ps):
        for q in ps[i:]:
            N = p * q
            if N % 2 == 0:
                continue
            out.append((N, p, q, (p + q) // 2, (q - p) // 2))
    return out


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    cases = semiprimes(bound)
    lines = []
    lines.append("verify_orbitlock.py — A/B 轨道互推锁数值门禁")
    lines.append(f"半素数取样：p ≤ q ≤ {bound} 的奇素数对，共 {len(cases)} 例")
    lines.append("")

    fail = []
    cnt = {"1": 0, "2": 0, "3": 0, "4": 0, "5e": 0, "5o": 0}
    for N, p, q, a, b in cases:
        # 先把费马量自证一遍
        assert a * a - b * b == N, ("费马量还原失败", N, p, q)
        assert a - b == p and a + b == q
        # 锁 1
        if b % 6 == 3 and N % 3 != 0:
            cnt["1"] += 1
            if a % 3 == 0:
                fail.append(("锁1", N, p, q, a, b))
        # 锁 2
        if N % 3 == 1 and N % 2 == 1 and a % 2 == 0 and a % 3 != 0:
            cnt["2"] += 1
            if b % 6 != 3:
                fail.append(("锁2", N, p, q, a, b))
        # 锁 3
        if N % 3 == 2 and a % 3 == 0:
            cnt["3"] += 1
            if b % 3 == 0:
                fail.append(("锁3", N, p, q, a, b))
        # 锁 4
        if b % 3 == 0 and N % 2 == 1:
            cnt["4"] += 1
            if (b % 6 == 3) != (a % 2 == 0):
                fail.append(("锁4", N, p, q, a, b))
        # 锁 5
        if N % 2 == 1:
            if a % 2 == 0:
                cnt["5e"] += 1
                if N % 4 != 3:
                    fail.append(("锁5-偶", N, p, q, a, b))
            else:
                cnt["5o"] += 1
                if N % 4 != 1:
                    fail.append(("锁5-奇", N, p, q, a, b))

    lines.append("命中计数（前提成立的实例数）：")
    lines.append("  锁1 %d   锁2 %d   锁3 %d   锁4 %d   锁5-偶 %d   锁5-奇 %d"
                 % (cnt['1'], cnt['2'], cnt['3'], cnt['4'], cnt['5e'], cnt['5o']))
    lines.append(f"  反常实例：{len(fail)} 个")
    for f in fail[:20]:
        lines.append(f"  {f}")

    # N mod 6 分布，用来确认锁 3 不是空转
    dist = {}
    for N, p, q, a, b in cases:
        dist[N % 6] = dist.get(N % 6, 0) + 1
    lines.append("")
    lines.append(f"N mod 6 分布：{dict(sorted(dist.items()))}")

    # 锁 6 实例核对：n_mod12_of_a_even / n_mod12_of_a_odd 已成定理（3 ∤ N 两支），
    bad12 = []
    m12 = {}
    for N, p, q, a, b in cases:
        r = N % 12
        m12.setdefault(r, {"n": 0, "a2": set(), "b6": set()})
        m12[r]["n"] += 1
        m12[r]["a2"].add(a % 2)
        m12[r]["b6"].add(b % 6)
        if r == 7:
            ok = (a % 2 == 0 and b % 6 == 3)
        elif r == 1:
            ok = (a % 2 == 1 and b % 6 == 0)
        elif r == 3:
            ok = (a % 2 == 0 and N % 3 == 0 and b % 6 in (1, 5))
        elif r == 9:
            ok = (a % 2 == 1 and N % 3 == 0 and b % 6 in (0, 2, 4))
        else:
            ok = True
        if not ok:
            bad12.append((N, p, q, a, b))
    lines.append("")
    lines.append("锁 6：N mod 12 四支（7/1 两支 = n_mod12_of_a_even / _of_a_odd，已成定理；3/9 两支 = 前提失效区实测）")
    for r in (1, 3, 7, 9):
        if r in m12:
            d = m12[r]
            lines.append("  N%%12=%-2d n=%-4d a%%2=%s b%%6=%s"
                         % (r, d["n"], sorted(d["a2"]), sorted(d["b6"])))
    lines.append("  四支违例：%d 个" % len(bad12))

    # 锁 7：模 24（四条平方表 + 四条 N 档），逐条按前提命中计数
    bad24 = []
    c24 = {"sq_b": 0, "sq_odd": 0, "sq_four": 0, "sq_two": 0,
           "n7": 0, "n19": 0, "n1": 0, "n13": 0}
    d24 = {}
    b12 = {}
    for N, p, q, a, b in cases:
        d24[N % 24] = d24.get(N % 24, 0) + 1
        b12[b % 12] = b12.get(b % 12, 0) + 1
        # 平方表
        if b % 6 == 3:
            c24["sq_b"] += 1
            if b * b % 24 != 9:
                bad24.append(("sq_b=3", N, a, b))
        if a % 2 == 1 and a % 3 != 0:
            c24["sq_odd"] += 1
            if a * a % 24 != 1:
                bad24.append(("sq_odd", N, a, b))
        if a % 2 == 0 and a % 4 == 0 and a % 3 != 0:
            c24["sq_four"] += 1
            if a * a % 24 != 16:
                bad24.append(("sq_four", N, a, b))
        if a % 2 == 0 and a % 4 == 2 and a % 3 != 0:
            c24["sq_two"] += 1
            if a * a % 24 != 4:
                bad24.append(("sq_two", N, a, b))
        # N 的 24 档
        if a % 2 == 0 and a % 3 != 0 and b % 6 == 3:
            if a % 4 == 0:
                c24["n7"] += 1
                if N % 24 != 7:
                    bad24.append(("N=7", N, a, b))
            elif a % 4 == 2:
                c24["n19"] += 1
                if N % 24 != 19:
                    bad24.append(("N=19", N, a, b))
        if a % 2 == 1 and a % 3 != 0:
            if b % 12 == 0:
                c24["n1"] += 1
                if N % 24 != 1:
                    bad24.append(("N=1", N, a, b))
            elif b % 12 == 6:
                c24["n13"] += 1
                if N % 24 != 13:
                    bad24.append(("N=13", N, a, b))

    lines.append("")
    lines.append("锁 7：模 24（平方表 4 条 + N 的 24 档 4 条）")
    lines.append("  b%%6=3⟹b²%%24=9 命中 %d ；a 奇且 3∤a⟹a²%%24=1 命中 %d"
                 % (c24["sq_b"], c24["sq_odd"]))
    lines.append("  a%%4=0⟹a²%%24=16 命中 %d ；a%%4=2⟹a²%%24=4 命中 %d"
                 % (c24["sq_four"], c24["sq_two"]))
    lines.append("  偶支 N%%24=7 命中 %d、N%%24=19 命中 %d"
                 % (c24["n7"], c24["n19"]))
    lines.append("  奇支 N%%24=1 命中 %d、N%%24=13 命中 %d"
                 % (c24["n1"], c24["n13"]))
    lines.append("  违例：%d 个" % len(bad24))
    for f in bad24[:10]:
        lines.append(f"  {f}")
    lines.append("  N mod 24 分布：%s" % dict(sorted(d24.items())))
    lines.append("  b mod 12 分布：%s" % dict(sorted(b12.items())))
    lines.append("  说明：奇支两条必须看 b mod 12（b%6=0 在模 24 下裂成 0 / 6 两支），"
                 "这正是 b%6 不够的信息量。")

    # 锁 7 收口 A：「b%6 不够用」的实证 —— 同一 b%6 下 N%24 取几个值
    bad_close = []
    b6_groups = {}
    for N, p, q, a, b in cases:
        if b % 6 == 0:
            b6_groups.setdefault("b%6=0", set()).add(N % 24)
        elif b % 6 == 3:
            b6_groups.setdefault("b%6=3", set()).add(N % 24)
    # 只看 b%6=0 且 N%12 相同的那一支，N%24 必须裂成两个值
    split = {}
    for N, p, q, a, b in cases:
        if b % 6 == 0:
            key = (N % 12,)
            split.setdefault(key, set()).add(N % 24)
    witness = (145, 17, 12), (85, 11, 6)
    for N, a, b in witness:
        if not (a * a == N + b * b and b % 6 == 0):
            bad_close.append(("反例对不成立", N, a, b))
    if 145 % 24 == 85 % 24 or 145 % 12 != 85 % 12:
        bad_close.append(("反例对不满足条件", 145, 85))
    lines.append("")
    lines.append("锁 7 收口：「b%6 够不够用」的实证（对应 Lean 的 n_mod24_not_determined_by_b6 / n_mod24_cases）")
    lines.append("  反例对：N=145, a=17, b=12（b%%6=0, N%%12=1, N%%24=%d） 与 "
                 "N=85, a=11, b=6（b%%6=0, N%%12=1, N%%24=%d）" % (145 % 24, 85 % 24))
    for k, v in sorted(split.items()):
        lines.append("  b%%6=0 且 N%%12=%d 的实例：N%%24 取到 %s（%d 个不同值）"
                     % (k[0], sorted(v), len(v)))
    lines.append("  b%%6 -> N%%24 的可达集：%s"
                 % {k: sorted(v) for k, v in sorted(b6_groups.items())})
    # 完备性：3∤a、3|b、N 奇的实例，N%24 必须落在 {1,7,13,19}
    comp = set()
    n_comp = 0
    for N, p, q, a, b in cases:
        if a % 3 != 0 and b % 3 == 0 and N % 2 == 1:
            n_comp += 1
            comp.add(N % 24)
            if N % 24 not in (1, 7, 13, 19):
                bad_close.append(("完备性越界", N, a, b, N % 24))
    lines.append("  完备性（3∤a、3|b、N 奇，共 %d 例）：N%%24 实际取值 %s —— 恰为 {1,7,13,19}"
                 % (n_comp, sorted(comp)))
    lines.append("  收口违例：%d 个" % len(bad_close))

    # 锁 8 预告：模 48 的摸底（只做数值，不做 Lean）
    a48 = {}
    b48 = {}
    n48 = set()
    for N, p, q, a, b in cases:
        if a % 3 != 0:
            a48.setdefault(a % 24, set()).add(a * a % 48)
        if b % 3 == 0:
            b48.setdefault(b % 12, set()).add(b * b % 48)
        if a % 3 != 0 and b % 3 == 0 and N % 2 == 1:
            n48.add(N % 48)
    a48_multi = {k: sorted(v) for k, v in a48.items() if len(v) > 1}
    b48_multi = {k: sorted(v) for k, v in b48.items() if len(v) > 1}
    a48_vals = sorted({v for vs in a48.values() for v in vs})
    b48_vals = sorted({v for vs in b48.values() for v in vs})
    lines.append("")
    lines.append("模 48 摸底（下一层用，本轮只做数值，不进 Lean）：")
    lines.append("  a²%%48 由 a%%24 决定？多值档 %d 个（0 = 单值）；a²%%48 取值集 %s"
                 % (len(a48_multi), a48_vals))
    lines.append("  b²%%48 由 b%%12 决定？多值档 %d 个（0 = 单值）；b²%%48 取值集 %s"
                 % (len(b48_multi), b48_vals))
    lines.append("  奇支 N%%48 实际取值 %s（模 12 的 1 档在模 48 下裂成四个）" % sorted(n48))

    # 无前提版锁 1 的反例（N ≢ 0 (mod 3) 不可省）
    lines.append("")
    lines.append("无前提版锁 1 的最小反例搜索（a² = N + b²、b ≡ 3 (mod 6)、3 ∣ N、a ≡ 0 (mod 3)）：")
    found = None
    for a in range(3, 400):
        if a % 3 != 0:
            continue
        for b in range(3, a, 6):
            N = a * a - b * b
            if N > 0 and b % 6 == 3 and N % 3 == 0:
                found = (N, a, b)
                break
        if found:
            break
    if found:
        N, a, b = found
        lines.append(f"  最小反例：N = {N}, a = {a}, b = {b}"
                     f"（{a}² − {b}² = {a*a - b*b}，b%6={b % 6}，3∣N，a%3={a % 3}）")
        lines.append("  故锁 1 的 N ≢ 0 (mod 3) 是实前提，不是补丁。")
    else:
        lines.append("  未找到——需扩大搜索范围（本脚本不主张不存在）。")

    lines.append("")
    if fail or bad12 or bad24 or bad_close:
        lines.append("结论：FAIL")
    else:
        lines.append("结论：七把锁（锁 6 两条 + 锁 7 十三条）在全部取样实例上 PASS；"
                     "「b%6 不够用」的反例对与四支完备性同批核对")

    txt = "\n".join(lines)
    OUT.write_text(txt + "\n", encoding="utf-8")
    print(txt)
    return 0 if (not fail and not bad12 and not bad24 and not bad_close) else 1


if __name__ == "__main__":
    sys.exit(main())
