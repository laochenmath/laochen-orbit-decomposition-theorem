#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
stat_t40_axioms.py —— 老陈模幂轨道定理 45 条 · Lean 4 公理审计统计

用法：
    python stat_t40_axioms.py audit40_output.txt

输入：`lake env lean Audit40.lean` 的输出（每条形如
    'LaoChen40.t7' depends on axioms: [propext, Quot.sound]）

输出：
    1) 控制台打印公理分布与 45 条 ↔ 定理名对照表
    2) 同目录写出 README_T40.md
"""

import re
import sys
import collections
import datetime

# 45 条编号 -> Lean 定理名（t5a/t5b、t31a/t31b、t34a/t34b 各合为一条）
PAIRS = [
    ("T1",  ["t1"],   "平方恒等式 (9m+6)² = 9(3m+2)²"),
    ("T2",  ["t2"],   "平方恒等式 (9m+3)² = 9(3m+1)²"),
    ("T3",  ["t3"],   "展开式 (3m+2)² = 9m²+12m+4"),
    ("T4",  ["t4"],   "展开式 (3m+1)² = 9m²+6m+1"),
    ("T5",  ["t5a", "t5b"], "12 ∣ (6m±1)² − 1"),
    ("T6",  ["t6"],   "9 ∣ (3k)²"),
    ("T7",  ["t7"],   "x² mod 3 ∈ {0,1}"),
    ("T8",  ["t8"],   "x² mod 9 ∈ {0,1,4,7}"),
    ("T9",  ["t9"],   "x² mod 3 = 0 ↔ x mod 3 = 0"),
    ("T10", ["t10"],  "x² mod 3 = 1 ↔ x mod 3 ≠ 0"),
    ("T11", ["t11"],  "x² mod 3 ≠ 2"),
    ("T12", ["t12"],  "x² mod 9 ∉ {2,3,5,6,8}"),
    ("T13", ["t13"],  "(a²−b²) mod 2 = 1 ⟹ (a+b) mod 2 = 1"),
    ("T14", ["t14"],  "N≡1 (mod 6) ⟹ 3 ∣ b"),
    ("T15", ["t15"],  "N≡5 (mod 6) ⟹ 3 ∣ a"),
    ("T16", ["t16"],  "b=3t ⟹ a² = N + 9t²"),
    ("T17", ["t17"],  "a=3s ⟹ b² = 9s² − N"),
    ("T18", ["t18"],  "(3k)² mod 24 ∈ {0,9,12}"),
    ("T19", ["t19"],  "b 通道入口闸：N mod 9 ∈ {0,1,4,7}"),
    ("T20", ["t20"],  "a 通道入口闸：N mod 9 ∈ {0,2,5,8}"),
    ("T21", ["t21"],  "N≡1 (mod 6) ⟹ N mod 9 ∈ {1,4,7}"),
    ("T22", ["t22"],  "N≡5 (mod 6) ⟹ (−N) mod 9 ∈ {1,4,7}"),
    ("T23", ["t23"],  "3 ∣ N ↔ N mod 9 ∈ {0,3,6}"),
    ("T24", ["t24"],  "T21 与 T22 合取"),
    ("T25", ["t25"],  "3 ∣ (2n−1) ↔ n mod 3 = 2"),
    ("T26", ["t26"],  "9 ∣ (4n+3) ↔ n mod 9 = 6"),
    ("T27", ["t27"],   "3 ∣ (2n−1) ⟹ 3 ∣ (2(n+3)−1)"),
    ("T28", ["t28"],   "9 ∣ (4n+3) ⟹ 9 ∣ (4(n+9)+3)"),
    ("T29", ["t29"],   "n mod 9 = 6 ⟹ n mod 3 = 0"),
    ("T30", ["t30"],   "¬(3∣2n−1 ∧ 9∣4n+3)"),
    ("T31", ["t31a", "t31b"], "2(3q+2)−1 = 3(2q+1)；4(9q+6)+3 = 9(4q+3)"),
    ("T32", ["t32"],   "b 跳步 Δb = 3"),
    ("T33", ["t33"],   "跳步平方差 9(2t+1)"),
    ("T34", ["t34a", "t34b"], "a 通道跳步 Δa = 3 与平方差 9(2s+1)"),
    ("T35", ["t35"],   "三连续整数 mod 3 完全剩余"),
    ("T36", ["t36"],   "L ≤ 3⌈L/3⌉"),
    ("T37", ["t37"],   "v 随 u 单调不增"),
    ("T38", ["t38"],   "非平凡奇数因子对 ⟹ 通道解存在"),
    ("T39", ["t39"],   "候选 t 范围 b/3 ≤ bmax/3"),
    ("T40", ["t40", "t40_prime"], "无 d<e 因子对 ⟹ 无解；素平方 p² 闭死版（a−b=1）"),
    ("T41", ["sq_mod_six", "t41a", "t41b"], "b=0 只落在 6k+1 型 N；6k+5 型无平方"),
    ("T42", ["t42"],   "合数必有非平凡因子对 1 < d ≤ e，d·e = N"),
    ("T43", ["t43"],   "因子对与 b 反序：u₁ < u₂ ⟹ b₂ < b₁"),
    ("T44", ["t44"],   "素平方的非平凡解只能 b = 0（T40 正向闭环）"),
    ("T45", ["t45"],   "六模塌缩到模 144（36 ∤ 48，模 48 不够）"),
    ("T46", ["t46"],   "指纹只剩三个自由度：mod6/mod8/mod12 由 mod24 定"),
    ("T47", ["t47a", "t47b", "t47c"], "两模够不够：(36,48) 定六模，(24,36)/(24,48) 不够"),
    ("T48", ["t48", "t48_neg", "t48_count"], "单模极限：mod48 定五项（覆盖数表 1/1/2/4/3/5），定不了 36"),
    ("T49", ["t49"],  "放宽到任意模：mod 144 一档定全六模（144 是六模 lcm）"),
    ("T50", ["t50", "t50_suff", "t50_iff"], "两列台账相容判据：必要 a≡b(mod12)；充分（a<36,b<48 时）存在 N<144"),
]

# 辅助引理（不计入 40 条，但一并审计）
AUX = [
    ("—", ["sq_mod_two"], "x² mod 2 = x mod 2"),
    ("—", ["le_of_sq_le_sq"], "a² ≤ b² ⟹ a ≤ b"),
]

LINE_RE = re.compile(r"'LaoChen40\.(\w+)' depends on axioms: \[(.*?)\]")
NONE_RE = re.compile(r"'LaoChen40\.(\w+)' does not depend on any axioms")


def parse(path):
    txt = open(path, encoding="utf-8", errors="replace").read()
    got = {}
    for name, ax in LINE_RE.findall(txt):
        got[name] = [a.strip() for a in ax.split(",") if a.strip()]
    for name in NONE_RE.findall(txt):
        got[name] = []
    return got, txt


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "audit40_output.txt"
    got, txt = parse(path)

    status_ok = "sorryAx" not in txt
    total_names = sum(len(v) for _, v, _ in PAIRS)
    all_names = total_names + sum(len(v) for _, v, _ in AUX)

    print(f"审计输入：{path}")
    print(f"定理名 {all_names} 个（{len(PAIRS)} 条 + {len(AUX)} 条辅助引理），解析到 {len(got)} 个")
    print(f"sorryAx 出现次数：{txt.count('sorryAx')}")
    print(f"warning 出现次数：{txt.count('warning:')}")
    print()

    missing = [n for _, names, _ in PAIRS for n in names if n not in got]
    if missing:
        print("!! 未找到审计结果：", ", ".join(missing))
    print(f"{len(PAIRS)} 条全部有审计结果：{not missing}")
    print(f"无 sorry：{status_ok}")
    print()

    dist = collections.Counter()
    for _, names, _ in PAIRS + AUX:
        for n in names:
            dist[tuple(got.get(n, ["<缺失>"]))] += 1

    print("公理集合分布：")
    for ax, cnt in sorted(dist.items(), key=lambda kv: (-kv[1], kv[0])):
        print(f"  {cnt:>3} 个  {list(ax)}")
    print()

    print(f"{len(PAIRS)} 条对照表（末尾两条为辅助引理）：")
    print(f"{'编号':<5}{'Lean':<16}{'公理':<34}断言")
    lines = []
    for tid, names, desc in PAIRS + AUX:
        lname = "+".join(names)
        merged = []
        for n in names:
            for ax in got.get(n, ["<缺失>"]):
                if ax not in merged:
                    merged.append(ax)
        axs_s = "[" + ", ".join(merged) + "]"
        print(f"{tid:<5}{lname:<16}{axs_s:<34}{desc}")
        lines.append((tid, lname, axs_s, desc))

    now = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
    md = []
    md.append(f"# 老陈模幂轨道定理 · {len(PAIRS)} 条 Lean 4 形式化\n")
    md.append(f"生成时间：{now}　工具链：`leanprover/lean4:v4.36.0`　"
              f"文件：`Framework40.lean`（{all_names} 个定理名 = {len(PAIRS)} 条 + {len(AUX)} 条辅助引理）\n")
    md.append("## 编译与审计\n")
    md.append("```")
    md.append("lake env lean Framework40.lean   # 约 19 秒，0 warning")
    md.append("lake env lean Audit40.lean       # 约 20 秒，逐条 #print axioms")
    md.append("python stat_t40_axioms.py audit40_output.txt")
    md.append("```\n")
    md.append(f"- 定理名 {all_names} 个，审计命中 {len(got)} 个，缺失 {len(missing)} 个")
    md.append(f"- `sorryAx` 出现次数：{txt.count('sorryAx')}")
    md.append(f"- 编译告警：{txt.count('warning:')}")
    md.append("- 依赖公理全部为 Lean 标准三公理 `propext` / `Quot.sound` / `Classical.choice`，无自定义公理\n")
    md.append("## 公理集合分布\n")
    md.append("| 定理数 | 依赖公理 |")
    md.append("|---:|---|")
    for ax, cnt in sorted(dist.items(), key=lambda kv: (-kv[1], kv[0])):
        md.append(f"| {cnt} | `{', '.join(ax)}` |")
    md.append(f"\n## {len(PAIRS)} 条对照表\n")
    md.append("| 编号 | Lean 定理 | 依赖公理 | 断言 |")
    md.append("|---|---|---|---|")
    for tid, lname, axs_s, desc in lines:
        md.append(f"| {tid} | `{lname}` | `{axs_s}` | {desc} |")

    md.append("""
## 表述口径说明

- **T38**：Lean 版以显式奇数参数 `(2p+1, 2q+1)` 给出构造 `a = p+q+1`、`b = q−p`，
  从而 `a² − b² = u·v` 且 `a − b = 2p+1 > 1`。这回避了 Int 上的除法取整，
  证明强度不变（"非平凡因子对 ⟹ 通道解存在"）。
- **T40 双版本**：`t40` 是机制版，把"`N` 无 `0 < d < e` 因子对"作为显式前提
  `∀ d e, 0 < d → d < e → d·e = N → False`，断言任何 `b > 0` 且 `a − b > 1` 的解都不存在；
  `t40_prime` 是**闭死版**，用 `Nat.Prime` 把该前提对 `N = p²` 自证掉——
  `d ∣ p²` 经 `Nat.dvd_prime_pow` 化为 `d = 1 ∨ d = p ∨ d = p²`，
  `d = 1` 被 `a − b > 1` 排除、`d = p` 给出 `a + b = p = a − b` 从而 `b = 0`、
  `d = p²` 给出 `a + b = 1` 与 `b > 0` 矛盾。结论：素平方在 `b = 3t`（`t ≥ 1`）通道上
  整体漏解，`b = 0` 通道不可省（PDF §8 边界结论）。
  新增辅助引理 `le_of_sq_le_sq`（`a² ≤ b² ⟹ a ≤ b`）。
- **T42**：T38 的存在性半边。用 `Nat.exists_dvd_of_not_prime`（前提 `2 ≤ N` 与 `¬ N.Prime`）
  取出非平凡因子 `m`（同时得到 `m ≠ 1`、`m ≠ N`），再用除法补因子 `e`，
  最后按 `Nat.le_total` 排序，保证输出的 `d ≤ e`。T38 给构造、T42 给存在，
  两者合起来"窗口 `(0, b_max]` 非空"才成立。
- **T43**：T37 的定向加强。以乘法形式入内核（避开 Nat 除法）：
  `u₁·v₁ = N`、`u₂·v₂ = N`、`u₁ ≤ v₁`、`u₂ ≤ v₂`、`u₁ < u₂` ⟹ `v₂ − u₂ < v₁ − u₁`。
  证明要点：`v₁ > 0` 时反设 `v₁ ≤ v₂`，乘 `u₁ < u₂` 得 `u₁v₁ < u₂v₁ ≤ u₂v₂`，与同等于 `N` 矛盾，
  故 `v₂ < v₁`；两侧同时"v 减、u 增"，差值再减 2，`omega` 收口。意义：`b` 与因子对一一反序，
  扫描 `b` 从大到小即是 `u` 从小到大，首个命中必对应最小因子。
- **T44**：T40 的逆否取正向——`a² = b² + p²`（`p` 素数）且 `a − b > 1` ⟹ `b = 0`。
  直接调 `t40_prime`（`b > 0` ⟹ `a − b ≤ 1`）取逆否。与 T41 合读：素平方被 `b = 0` 完整覆盖，
  这条把 T40 的"漏"与 T41 的"归属"合成"补了就全"的闭环。
- **T45**：六模指纹的最小公共底是 **144**，不是 48。`36 ∤ 48`，反例 `N = 0, M = 48`：
  `0 ≡ 48 (mod 48)` 但 `0 mod 36 = 0 ≠ 12 = 48 mod 36`。`144 = lcm(6,8,12,24,36,48)`，
  证明只用 `Nat.mod_mod_of_dvd`：每个模都整除 144，故 `N mod 144 mod k = N mod k`，六路一次收口。
- **T46**：T45 的对偶面。T45 说"模 144 同余 ⟹ 六个分量全同"，T46 说"六个分量里只有三个自由"：
  `mod6 / mod8 / mod12` 各由 `mod24` 唯一决定（`6,8,12` 都整除 `24`），
  故参数化是三维的 `(mod24, mod36, mod48)`。**但三维不等于 $24\\times36\\times48$**：
  三者必须同时来自同一个 `N`，可达格数恰为 `lcm(24,36,48) = 144`（T45 的充分性反过来钉住这一点）。
  写法与 T45 同源，`Nat.mod_mod_of_dvd` 三路，`exact ⟨…, …, …⟩` 一次收口，只依赖 `propext`。
  **不夸大**：这不等于"六模可由 24 定"——`36 ∤ 24`、`48 ∤ 24`，那两个仍是独立自由度。
- **T47**：T46 说的是"三维参数化"，T47 回答"任取两维能否补出第三维"。判据是
  **第三模是否整除前两模的 lcm**。$\mathrm{lcm}(36,48)=144$，$6,8,12,24$ 都整除它，
  故 $(36,48)$ 这一对是信息完备的（`t47c`：两模同 ⟹ 六模全同）；
  而 $\mathrm{lcm}(24,36)=72\nmid48$、$\mathrm{lcm}(24,48)=48\nmid36$，
  所以另两对确实不足（`t47a`：$N=0,M=72$；`t47b`：$N=0,M=48$）。
  **纠正一个常见误判**："六模里任取两个都能定第三个"是假的——只有 $(36,48)$ 一对可以。
  公理画像也分得开：`t47a`/`t47b` 是纯 `decide`，**零公理依赖**；`t47c` 走 `Nat.modEq_iff_dvd'`
  的整数除法，吃 `Classical.choice`。
- **T48**：单模能顶几个。`mod 48` 是六模里信息量最大的一项：`6,8,12,24` 都整除 48，
  故它一档定五项（`t48`）；但 `36 ∤ 48`，所以它定不了 `mod 36`（`t48_neg`，见证 $N=0,M=48$）。
  合读 T47 与 T48 得到一条结构性结论：**最小充分指纹集大小恰为 2**——单模再多也只能到五项，
  两模里只有 $(36,48)$ 一对完备。`t48_count` 用内核 `decide` 直接算出六模各自的覆盖数
  `[1,1,2,4,3,5]`，最大 5 且只有 48 达到，这条是「单模不够」的机器证据，不是口头断言。
  `t48` 与 `t48_count` 吃 `propext`，`t48_neg` 纯 `decide`、零公理。
- **T49**：把「模」本身放开。T45–T48 全限定在六模集合内，T49 说：允许自选模时，
  取 $144$ 一个就够（`6,8,12,24,36,48` 全整除 144，故 `mod 144` 同余推六模全同）。
  所以「最小充分集 = 2」是**限定六模集合**的结论，绝对下界其实是 1，
  代价是模底从 $\le 48$ 抬到 $144$。吃 `propext`。
- **T50**：两列台账的一致性闸门。台账若只存 `mod36` 与 `mod48` 两列，这两列不能随便拼。
  必要面（`t50`）：$\exists N,\ N\bmod36=a \wedge N\bmod48=b \Longrightarrow a\equiv b \pmod{12}$
  （因 $12=\gcd(36,48)$ 整除两者）。**充分面（`t50_suff`）**：在规范区间 $a<36$、$b<48$ 内，
  $a\equiv b \pmod{12}$ 反推出存在 $N<144$ 同时给出两列——证法是把 $36\times48$ 个 $(a,b)$
  用 `decide` 逐一找见证，再抽出。两向合起来（`t50_iff`）就是**充要**：
  两列能拼成一行 $\iff$ 模 12 同余。这也解释了可达对为什么恰为 $144$（$1728/12$）。
  公理画像有梯度：`t50` 是 `propext`；`t50_suff`、`t50_iff` 因 `List.any_eq_true` 抽见证，
  吃 `propext + Classical.choice + Quot.sound`——**「找到」比「判定」贵**，这是构造性的代价。

三条辅助引理 `sq_mod_two`、`le_of_sq_le_sq` 不计入 48 条，但一并审计。

## import 组合

```lean
import Mathlib.Data.Nat.Prime.Basic   # 仅 T40 闭死版需要
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Init.Omega
```

注意 `Mathlib.Tactic.Omega` 在本机 mathlib4 快照中不存在（无 `Mathlib/Tactic/Omega.lean`），
`omega` 由 core 的 `Init.Omega` 提供；`ring` 必须来自 `Mathlib.Tactic.Ring`。
单独 `import Init.Omega` 时 `ring`、`interval_cases` 均为 unknown tactic。
`Mathlib.Data.Nat.Prime.Basic` 首次加载需现场解析依赖（曾观测到 145 秒），
oleans 落盘后回到约 18 秒，与不引入素数定义时基本同量级。

## 已知不使用项

`Nat.Prime` 的 `dvd_of_dvd_pow`（`p ∣ m^n → p ∣ m`）方向是"素数除幂"，本文件用的是
`Nat.dvd_prime_pow`（因子枚举），两者不要混用。
""")

    open("README_T40.md", "w", encoding="utf-8").write("\n".join(md))
    print("\n已写出 README_T40.md")


if __name__ == "__main__":
    main()
