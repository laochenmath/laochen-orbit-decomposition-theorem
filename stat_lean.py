import re, collections, json

SRC = r"C:\Users\Administrator\lean\lc_orbit\LaoChenOrbit.lean"
lines = open(SRC, encoding="utf-8").read().split("\n")

decl_re = re.compile(r'^\s*(theorem|lemma|example|def)\s+([A-Za-z0-9_\u4e00-\u9fff\'\.]*)')
blocks = []
cur = None
for i, ln in enumerate(lines, 1):
    m = decl_re.match(ln)
    if m and (ln.startswith(m.group(1)) or ln.startswith("  " + m.group(1))):
        if cur:
            cur["end"] = i - 1
            blocks.append(cur)
        cur = {"kind": m.group(1), "name": m.group(2) or "(anon)", "start": i,
               "body": []}
    elif cur is not None:
        cur["body"].append(ln)
if cur:
    cur["end"] = len(lines)
    blocks.append(cur)

stats = collections.Counter()
decide_type, arith_type, other = [], [], []
for b in blocks:
    if b["kind"] == "def":
        stats["def"] += 1
        continue
    if b["kind"] == "example":
        stats["example"] += 1
        continue
    body = "\n".join(b["body"])
    stats[b["kind"]] += 1
    has_dec = ("decide" in body)
    has_ar = any(t in body for t in ("omega", "linarith", "nlinarith", "ring", "norm_num", "push_cast"))
    # 「具体表型」的判据 = decide 承担主要工作：块短（≤25 行）且以 decide 收口。
    # 长证明里偶然出现 decide（只关掉 Nat.Prime 5、uMax 125 这类数值边条件）不算表型，
    # 否则定理 4.12 这种 omega/ring 主体会被误桶进「具体表」。
    short_dec = has_dec and (b["end"] - b["start"] + 1) <= 25
    if short_dec:
        decide_type.append((b["kind"], b["name"], b["start"], b["end"]))
        stats["decide型"] += 1
    elif has_ar:
        arith_type.append((b["kind"], b["name"], b["start"]))
        stats["算术型"] += 1
    else:
        other.append((b["kind"], b["name"], b["start"]))
        stats["其他"] += 1

print("total theorem+lemma =", stats["theorem"] + stats["lemma"],
      "| theorem", stats["theorem"], "| lemma", stats["lemma"],
      "| def", stats["def"], "| example", stats["example"])
print("lines =", len(lines), "| bytes =", len(open(SRC, 'rb').read()))
print("分类：decide 型", stats["decide型"], "| 算术型", stats["算术型"], "| 其他", stats["其他"])
print("\n--- decide 型清单 ---")
for k, n, s, e in decide_type:
    print(f"{k:8s} {n:28s} L{s}-{e}")
print("\n--- 其他（非 decide、非算术 tactic）---")
for k, n, s in other:
    print(f"{k:8s} {n:28s} L{s}")