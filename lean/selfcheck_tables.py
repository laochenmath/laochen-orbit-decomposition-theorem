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

import sys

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


def main():
    checks = []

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
