# -*- coding: utf-8 -*-
"""从 audit40_output.txt 按公理档分组，打印每档名单（供 README 公理梯度一节取数）。"""
import re
import collections

PAT = re.compile(r"'(LaoChen40\.\w+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)")

d = collections.defaultdict(list)
with open("audit40_output.txt", encoding="utf-8") as f:
    for line in f:
        m = PAT.search(line)
        if not m:
            continue
        name = m.group(1).split(".")[1]
        key = m.group(3) if m.group(3) is not None else "NONE"
        d[key].append(name)

order = ["NONE", "propext", "propext, Quot.sound", "propext, Classical.choice, Quot.sound"]
for k in order:
    v = d.get(k, [])
    print(f"[{len(v)}] {k}")
    print("    " + ", ".join(v))
    print()

print("总计", sum(len(v) for v in d.values()))
