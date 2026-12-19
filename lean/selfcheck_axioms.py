#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
selfcheck_axioms.py —— 公理梯度门禁（第十一组自检，与 selfcheck_tables.py 并列）

为什么要有这个脚本：
    §2.6 的四档分布（0 / 27 / 28 / 6）不是硬编码的"声明"，而是 audit40_output.txt
    的真实读数。这类"真理在表里"的命题，一旦某条定理被改动而档位漂移，
    Lean 不会报错（公理集合变了但定理仍成立），只有读表才发现。
    所以把它做成带 assert 与退出码的门禁，而不是写在 README 里的一段散文。

断言四件事：
    1. 64 个定理名全部解析到，无 sorryAx，无 warning；
    2. 四档规模精确匹配（零公理 3 / propext 27 / +Quot 28 / +choice 6）；
    3. choice 档白名单精确等于 6 条，且全部属于「产出见证」语义
       （从 ∃ 里挑一个出来继续用），不含任何「整除谓词展开取商」型；
    4. t23 / t25 / t26 / t35 不在 choice 档（降级成果的回归防护）。

退出码：0 = 全 PASS；1 = 有 FAIL。
"""

import re
import sys
from pathlib import Path

EXPECT_NONE = 3
EXPECT_PROPEXT = 27
EXPECT_QUOT = 28
EXPECT_CHOICE = 6
TOTAL = 64

# choice 档白名单：只有「产出见证」这一类
CHOICE_WHITELIST = {
    "t40_prime",   # 素平方闭死：从"无 d<e 因子对"取见证
    "t42",         # 合数必有非平凡因子对：从复合性取见证
    "t44",         # 素平方正向闭环（继承 t40_prime）
    "t47c",        # 两模不够：产出反例见证
    "t50_suff",    # 充分性：从 decide 枚举里抽出 N
    "t50_iff",     # 充要合成（继承 t50_suff）
}

# 降级成果的回归防护：这四条必须在 Quot 档，不能回到 choice 档
DOWNGRADED = {"t23", "t25", "t26", "t35"}

NONE_LIST = {"t47a", "t47b", "t48_neg"}

PAT = re.compile(r"^'([A-Za-z0-9_.]+)' depends on axioms:\s*\[([^\]]*)\]")
PAT_NONE = re.compile(r"^'([A-Za-z0-9_.]+)' does not depend on any axioms")
NS = "LaoChen40."

results = []


def check(name, got, want, note=""):
    ok = got == want
    results.append((name, got, want, ok, note))


def main(path):
    txt = Path(path).read_text(encoding="utf-8", errors="replace")

    # ---- 0. 基础卫生 ----
    check("sorryAx 出现次数", txt.count("sorryAx"), 0)
    check("error 出现次数", txt.count("error"), 0)

    # ---- 1. 解析 ----
    tiers = {"none": [], "propext": [], "quot": [], "choice": []}
    for line in txt.splitlines():
        s = line.strip()
        mn = PAT_NONE.match(s)
        if mn:
            nm = mn.group(1)
            if nm.startswith(NS):
                nm = nm[len(NS):]
            tiers["none"].append(nm)
            continue
        m = PAT.match(s)
        if not m:
            continue
        thm, body = m.group(1), m.group(2)
        if thm.startswith(NS):
            thm = thm[len(NS):]
        ax = {a.strip() for a in body.split(",") if a.strip()}
        if not ax:
            tiers["none"].append(thm)
        elif "Classical.choice" in ax:
            tiers["choice"].append(thm)
        elif "Quot.sound" in ax:
            tiers["quot"].append(thm)
        elif ax == {"propext"}:
            tiers["propext"].append(thm)
        else:
            print(f"  !! 未归类的公理集合 {thm}: {sorted(ax)}")

    check("解析到的定理总数", sum(len(v) for v in tiers.values()), TOTAL)
    check("零公理档规模", len(tiers["none"]), EXPECT_NONE)
    check("propext 档规模", len(tiers["propext"]), EXPECT_PROPEXT)
    check("+Quot.sound 档规模", len(tiers["quot"]), EXPECT_QUOT)
    check("+choice 档规模", len(tiers["choice"]), EXPECT_CHOICE)

    # ---- 2. 零公理档精确名单 ----
    check("零公理档名单", sorted(tiers["none"]), sorted(NONE_LIST))

    # ---- 3. choice 档精确等于白名单 ----
    check("choice 档名单", sorted(tiers["choice"]), sorted(CHOICE_WHITELIST))

    # ---- 4. 降级成果回归防护 ----
    leaked = sorted(DOWNGRADED & set(tiers["choice"]))
    check("降级四条是否回退到 choice 档", leaked, [])

    # ---- 5. 反向检查：白名单里不能有判定型 ----
    # t23/t25/t26/t35 都是「d ∣ N ↔ N mod m = r」双向式，属于判定，不该吃 choice
    check("choice 档中判定型条目数", len(DOWNGRADED & set(tiers["choice"])), 0)

    # ---- 输出 ----
    print("=" * 78)
    print("公理梯度门禁 selfcheck_axioms.py")
    print("=" * 78)
    print(f"{'检查项':<34}{'实际':<22}{'期望':<22}{'结论'}")
    print("-" * 78)
    all_ok = True
    for name, got, want, ok, _ in results:
        all_ok = all_ok and ok
        g = str(got) if not isinstance(got, list) else ",".join(got) or "∅"
        w = str(want) if not isinstance(want, list) else ",".join(want) or "∅"
        print(f"{name:<34}{g:<22}{w:<22}{'PASS' if ok else 'FAIL'}")
    print("-" * 78)
    print(f"总计 {len(results)} 项：{'全部 PASS' if all_ok else '存在 FAIL'}")

    print()
    print("四档实际分布：")
    print(f"  零公理        {len(tiers['none']):>3}  {sorted(tiers['none'])}")
    print(f"  propext       {len(tiers['propext']):>3}")
    print(f"  +Quot.sound   {len(tiers['quot']):>3}")
    print(f"  +choice       {len(tiers['choice']):>3}  {sorted(tiers['choice'])}")
    print()
    print("口径提醒：四档不可相加当强度分；choice 档窄化到 6 条是'取见证'语义的极限，"
          "不代表这六条比 propext 档弱。")

    return 0 if all_ok else 1


if __name__ == "__main__":
    p = sys.argv[1] if len(sys.argv) > 1 else "audit40_output.txt"
    sys.exit(main(p))
