#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
stat72.py —— 主定理库 LaoChenOrbit.lean 的 72 条公理分档统计

背景（为什么单列一个脚本）：
    README 顶部同时出现三套数：72（LaoChenOrbit）、38（Framework）、64/50（Framework40）。
    三套的公理画像差得极远，混用会得出完全相反的印象：
      · Framework40 的 64 名：零公理 3 / propext 27 / +Quot 28 / +choice 6  —— 以判定型为主
      · LaoChenOrbit 的 72 条：零公理 1 / propext 2 / +Quot 2 / +choice 67 —— 以因子对、基数、
        存在性为主，几乎每条都要从 ∃ 里取见证
    所以 72 条的数字必须单独复算、单独展示，不能拿 3/27/28/6 去推。

输入：audit72_output.txt（由 Audit72.lean 生成：
      `lake env lean Audit72.lean *> audit72_output.txt`）
用法：python stat72.py audit72_output.txt
"""

import re
import sys
from pathlib import Path

PAT = re.compile(r"^'([A-Za-z0-9_.]+)' depends on axioms:\s*\[([^\]]*)\]")
PAT_NONE = re.compile(r"^'([A-Za-z0-9_.]+)' does not depend on any axioms")
NS = "LaoChen."
TOTAL_EXPECT = 72


def main(path):
    txt = Path(path).read_text(encoding="utf-8", errors="replace")
    tiers = {"none": [], "propext": [], "quot": [], "choice": [], "other": []}

    for line in txt.splitlines():
        s = line.strip()
        mn = PAT_NONE.match(s)
        if mn:
            nm = mn.group(1)
            tiers["none"].append(nm[len(NS):] if nm.startswith(NS) else nm)
            continue
        m = PAT.match(s)
        if not m:
            continue
        nm = m.group(1)
        nm = nm[len(NS):] if nm.startswith(NS) else nm
        ax = {a.strip() for a in m.group(2).split(",") if a.strip()}
        if "Classical.choice" in ax:
            tiers["choice"].append(nm)
        elif "Quot.sound" in ax:
            tiers["quot"].append(nm)
        elif ax == {"propext"}:
            tiers["propext"].append(nm)
        elif not ax:
            tiers["none"].append(nm)
        else:
            tiers["other"].append((nm, sorted(ax)))

    total = sum(len(v) for v in tiers.values())
    print("=" * 72)
    print("主定理库 LaoChenOrbit.lean —— 72 条公理分档")
    print("=" * 72)
    print(f"解析条数：{total}（期望 {TOTAL_EXPECT}）{'  PASS' if total == TOTAL_EXPECT else '  FAIL'}")
    print(f"sorryAx 出现：{txt.count('sorryAx')}")
    print()
    for key, label in [
        ("none", "零公理"),
        ("propext", "propext"),
        ("quot", "propext + Quot.sound"),
        ("choice", "propext + Classical.choice + Quot.sound"),
    ]:
        names = tiers[key]
        print(f"[{len(names):>3}] {label}")
        if names:
            line = ""
            for n in names:
                if len(line) + len(n) + 2 > 68:
                    print("    " + line)
                    line = ""
                line += n + ", "
            if line:
                print("    " + line.rstrip(", "))
        print()
    if tiers["other"]:
        print("[!] 未归类的公理组合：")
        for nm, ax in tiers["other"]:
            print(f"    {nm}: {ax}")

    print("-" * 72)
    print("口径提醒：这 72 条以因子对、基数、存在性为主，67 条要取见证，"
          "因此 choice 占比高是内容性质决定的，不是证明没写干净。")
    print("不要把这套分布与 Framework40 的 3/27/28/6 混谈——两者是不同的定理集合。")
    return 0 if total == TOTAL_EXPECT and not tiers["other"] else 1


if __name__ == "__main__":
    p = sys.argv[1] if len(sys.argv) > 1 else "audit72_output.txt"
    sys.exit(main(p))
