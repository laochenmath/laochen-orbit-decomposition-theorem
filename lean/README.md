# lean/ —— 可复现的形式化工程

> **先说最容易读错的一处：这套体系里有两个彼此独立的层。任何倍数、任何"快了多少倍"，都必须先标明它属于哪一层，否则会被串着用错。**

## 目录内容

| 文件 | 内容 | 规模 |
|---|---|---|
| `LaoChenOrbit.lean` | 主定理库：判据、解数闭式、枚举上界、首中闭式、复杂度夹定 | 75,073 B，72 条命题（64 theorem + 8 lemma）+ 11 def + 19 example |
| `Framework.lean` | 知识框架的分层落点：轨道锁定、指纹有限性、窗口宽度、3-轨道、跳步、加速搜索 | **38 条 theorem**、4 def |
| `Ledger.lean` | 台账 CSV 读取器，单向 `import Framework`，定理库不反向依赖 | 定义层，不含定理 |
| `Check.lean` | 核验脚本：38 条 `#print axioms` + 4 组 `#eval` | 一次性跑完 |
| `CHARTER_MAPPING.md` | 每条框架陈述 ↔ 每条 Lean 声明的逐条对照，含历次修订记录 | 13 节 |
| `axiom_audit.txt` | 38 条定理的公理依赖逐条 + 四个源文件 SHA-256 + 复跑命令 | 可复跑 |
| `lakefile.toml` / `lean-toolchain` / `lake-manifest.json` | 构建上下文（Lean v4.36.0，Mathlib `fc4f59e5`） | — |

分层原则：**硬定理层**（`theorem`，全部真证）、**数据定义层**（`Fingerprint` / `Row`，可计算定义）、**经验层**（`EmpiricalCell`，只带 `proved/measured/conjectured` 标签，永不出现在定理位置）。经验值不得升格为定理——这一点由类型系统强制，不靠自觉。

## 常数层与量级层

**量级层决定"要走多少步"。** 步数的精确表达式是

$$\sigma(N)=\frac{N/u^{*}-u^{*}}{2},\qquad u^{*}=\max\{u:u\mid N,\ 2\le u,\ u^{2}\le N\},$$

两侧被夹定：最坏情形 $10\sigma\le N-25$ 且对无穷多 $N=5p$ 取等，故 $\Theta(N)$；因子均衡分支（$N\le4u^{*2}$）给出 $\sigma\le 3u^{*}/2\le 3\sqrt N/2$，故 $O(\sqrt N)$。**这一层不是加速贡献，而是对费马分解结构的刻画。**它把"这套算法多快"变成了 $\sigma$ 的公式，但 $\sigma$ 的尺度本身不可再由筛子改进。

**常数层决定"每一步是否都要试"。** 在这一层的动作只有两件：

- 联合模筛（模 3、8、7、11、13）把精确试除总量压到原来的 $1/14.94$；
- 模 3 定向作步长（跳步）把候选压到 $1/3$。

两者都只乘常数，**一个 $\Theta$ 都不动**。

## 三个数字的正确用法

| 数字 | 属于哪层 | 正确说法 | 错误说法 |
|---|---|---|---|
| $1/14.94$ | 常数层 | 五级联合筛后试除总量之比 | "快了 15 倍" |
| $1/3$ | 常数层 | 相对**不做模 3 筛的裸扫**的候选比 | "$1/14.94\times1/3=1/44.8$" |
| $N/30$ | 两层相乘 | $N=5p$ 族上候选数 $\approx\sigma/3\approx N/30$ | "算法快了 30 倍" |

三条禁令，写在这里以免后续反复解释：

1. **$1/3$ 不能乘在 $1/14.94$ 上。** 主文档表 2 的"模 3"行本来就是只按 $b\equiv0\pmod 3$ 统计的，跳步正是这一行的执行方式。再乘一次是把同一层筛两遍。
2. **$N/30$ 不是单一层的结论。** 它等于 $\sigma$ 在 $5p$ 族上的具体值（$N/10$）乘跳步（$1/3$）。前者来自量级层，后者来自常数层，混起来说会让人以为算法进入了新的复杂度类。
3. **$\Theta(N/p_{\min})$ 没有被任何筛子改动。** 筛子让人在 $0\ldots\sigma$ 这段路上少做几次试除，不能让人少走这段路。

判断口诀：看到倍数先问一句——**它动的是 $\sigma$，还是候选密度？** 动 $\sigma$ 的属于量级层，动密度的属于常数层。

## 构建

`lakefile.toml` 用相对路径依赖 `path = "../mathlib4"`，所以 Mathlib 必须放在**仓库根目录**（`mathlib4/`，已被 `.gitignore` 排除），不要塞进 `lean/`。

```bash
# 1) 取 Mathlib 对齐版本（v4.36.0 / commit fc4f59e5），放在仓库根目录：
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4 && git checkout v4.36.0

# 2) 回到 lean/ 构建
cd ../lean
lake build          # 全库（LaoChenOrbit + Framework + Ledger）→ 4160 jobs
lake build LaoChenOrbit   # 只编主定理库 → 2088 jobs
```

Mathlib 首次拉取体积约 6.8 GB；若本机已有，直接软链或复制到仓库根即可。Windows 下必须设 `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0`，否则 `lake.exe` 会触发 elan 自更新并卡住。

## 核验公理依赖

```bash
lake build                # Check.lean 要 import Framework，必须先构建
lake env lean Check.lean
```

输出应全为 `propext / Classical.choice / Quot.sound`，无 `sorryAx`。单文件 `lean X.lean` 只生成到当前目录，要让 `Check.lean` 引用到必须先 `lake build`。

### 覆盖类命题的表层门禁

「联合状态数是多少」「一个模能覆盖几项」这类命题，真理在有限窗口里，靠推理容易差一或反向。`Check.lean` 末尾有一节 `#eval` 打印这些表：

```
144                                  -- (mod36,mod48) 在 0..143 上互异 = lcm，不是 36×48
144                                  -- (mod24,mod36,mod48) 也是 144
72                                   -- (mod24,mod36) = 72，三级台阶中段
[1, 1, 2, 4, 3, 5]                   -- 覆盖数表（T48）
true                                 -- 任何模覆盖 ≤ 5
1                                    -- 达 5 的只有 1 个（48）
```

但 `#eval` 只打印、不失败，错了照样 exit 0。所以另配一个纯 Python 独立复算门禁：

```bash
D:\Py\python.exe selfcheck_tables.py     # 10 项，全 PASS 则 exit 0
```

改动任何「覆盖几项」「状态数」口径时，先跑这两样；`selfcheck_tables.py` 的 FAIL 是真门禁，`#eval` 的打印只是给人看的快照。

**易错点（已留判据）**：覆盖数是 `k ∣ m`（知道 `mod m` 就能知道 `mod k`），不是 `m ∣ k`。两个方向给出的是两张不同的表——`k ∣ m` 得 `[1,1,2,4,3,5]`，`m ∣ k` 得 `[5,3,4,2,1,1]`；后者不是覆盖数。T48 初稿就差点写成反的。

最近一次完整审计的结果存在 `axiom_audit.txt`，包含 38 条的公理依赖与四个源文件 SHA-256。三种组合是 `[propext]`、`[propext, Quot.sound]`、`[propext, Classical.choice, Quot.sound]`，没有第四种。

## `Framework.lean` 的层次

| 层 | 内容 | 条数 |
|---|---|---|
| 一 | 6k±1 必要性与逆否、A/B 分组 | 4 |
| 二～四 | 分组不改轨道、平凡解唯一、因子对同奇、a 上沿与取达 | 6 |
| 五 | 六模指纹：$\mathrm{lcm}(6,8,12,24,36,48)=144$，指纹至多 144 类 | 2 |
| 窗口 | $\sqrt N\le a\le(p+N/p)/2$ 与窗口宽度、$\le p/2$ 的收紧 | 5 |
| 九 | 3-轨道钉死：$N\equiv1$ 则 $3\mid b$、$N\equiv5$ 则 $3\mid a$；$(3k)^2\bmod 24\in\{0,9,12\}$ | 6 |
| 十 | 跳步：相邻候选之间无解、区间内 3 的倍数计数 | 6 |
| 十一 | 加速搜索：扫描序列、完备性、模 9 两处落点、总候选数 | 9 |

合计 38 条，0 sorry、0 admit。

两处结论与常见说法不同，单独写明：

- $(3k)^2\bmod 24$ 有**三个**值 $0,9,12$，不是两个。最小反例 $k=2$：$36\bmod 24=12$。
- 模 9 筛在 **B 组是零增益**（按 $3\mid b$ 枚举时 $a^2\equiv N\pmod 9$ 自动成立），在 **A 组才有效**（$b^2\equiv-N\pmod 9$ 把 $b^2$ 的模 9 余类唯一钉死，可在开方前判死）。

## 口径

- **jobs**：`LaoChenOrbit` 单独编译是 2,088 jobs；含 `Framework` + `Ledger` 的全库是 **4,160 jobs**。引用时不可混用。
- **定理数**：`Framework.lean` 38 条；`LaoChenOrbit.lean` 72 条（64 theorem + 8 lemma）。主文档的"七十二条命题"指后者。
- **公理**：`propext`、`Classical.choice`、`Quot.sound`，无其他。
- **`native_decide`** 共 16 处，全部位于 `example`；定理体内另有 5 处内核 `decide`（`Nat.Prime 5/4/6`、`uMax 25`、`uMax 125`）用于数值收口。

## 命名

2026-12-18 起全库统一，只有一套名字：

- **方法**：老陈模幂轨道分解
- **论文题**：《老陈模幂轨道分解定理：素数判定与合数分解》
- **英文**：Lao Chen's modular orbit decomposition theorem
- **来源**：老陈差幂研究

Lean 命名空间 `LaoChen`。「模幂轨道」是同余式 $b^{2}\equiv N-1\pmod 3$ 所确定的候选集合，不是修辞。

「法」字不入名。以下写法出现即视为错误：**老陈模幂轨道分解法**（末尾多一个"法"）、**老陈模幂轨道法分解法**（中间多一个"法"）、**模幂分解定理**、**老陈模幂分解定理**（丢了"轨道"）。「老程」是笔误，同样不得出现在标题、代码注释、台账表头或文档中。

## 50 条定理链（T1–T50，独立文件）

`Framework40.lean` 是《老陈模幂轨道定理_形式化证明.pdf》里 T1–T50 的 Lean 4 落地：64 个定理名对应 50 条（T5、T31、T34 各拆两段，T40 有机制版与闭死版，T41 拆 `sq_mod_six`/`t41a`/`t41b`，T47 拆 `t47a/t47b/t47c`，T48 拆 `t48/t48_neg/t48_count`，T49 一条，T50 拆 `t50/t50_suff/t50_iff`，另 2 个是辅助引理 `sq_mod_two`、`le_of_sq_le_sq`）。与 `LaoChenOrbit.lean` 相互独立，不共用命名空间（本文件用 `LaoChen40`）。

```bash
lake env lean Framework40.lean    # 约 19 秒，0 warning
lake env lean Audit40.lean        # 约 20 秒，逐条 #print axioms
python stat_t40_axioms.py audit40_output.txt
```

审计结果：64/64 命中，`sorryAx` 0 次，warning 0 次；依赖分布为 `propext`（27 条）、`propext + Quot.sound`（28 条）、`propext + Classical.choice + Quot.sound`（6 条）、**零公理（3 条：`t47a`、`t47b`、`t48_neg`）**。

### 公理梯度：判定 vs 找到

这四档不是"从好到坏"的排序，是"允许你干什么"的分级。取数用：

```bash
python axiom_tiers.py             # 按档分组打印 64 个定理名
python selfcheck_axioms.py        # 门禁：断言四档规模 3/27/28/6，choice 档精确等于白名单
```

| 档 | 条数 | 允许你干什么 |
| --- | --- | --- |
| 零公理 | 3 | 只给具体数对，内核归约即见真假 |
| `propext` | 27 | 把等价模关系当相等替换 |
| `+Quot.sound` | 28 | 在 `Int` 上算 |
| `+choice` | 6 | 从「有」里取出一个具体对象 |

分界线：**证明中途有没有从 `∃` 里挑一个出来继续用**。只在结论位写 `∃`（`t47a` 给 `⟨0,72⟩`）不取，零公理；把 `∃` 当假设消掉（`t50`）也不取，留 `propext`；从"非素数"推"有因子"再取（`t42`）才进 choice 档。

choice 档只剩一种来源：**产出见证** —— `t42`、`t40_prime`、`t50_suff`、`t50_iff`、`t44`（继承 `t40_prime`）、`t47c`（产出反例数对）。

> **第二轮降级（v1.3.0）**：`t23`、`t25`、`t26`、`t35` 四条原本也在 choice 档，归因是"向右必须展开 `N = d*k` 取商"。这个归因是错的。逐组件实测：`obtain` 取商不带 choice、`Int.dvd_sub` 不带、`Int.emod_nonneg` 不带、`omega` 不带，**唯独 `Int.emod_lt_of_pos` 单条就带 `Classical.choice`**。把这四条改成"展开 `Int.emod_def` → `Int.dvd_sub` 相减 → `omega` 收余数范围（omega 自带 `Int` 余数界的内部建模）"后，全部降为 `[propext, Quot.sound]`。它们降不到纯 `propext`，是因为陈述在 `Int` 上——`Int` 是 `Nat × Nat` 的商类型，任何 `Int` 定理至少带 `Quot.sound`；这是陈述域的边界，不是证明缺陷。可迁移结论：**"某档注定吃某公理"的判断必须逐引理实测，语义直觉在这件事上不可靠**。

**零公理档是最弱，不是最强**：那三条只断言"存在一个具体反例"，`t48_neg` 只咬住 `(0,48)` 一个点；`t50` 只用 `propext` 却覆盖全部 `(a,b) ∈ [0,36)×[0,48)`。四档排的是取对象的能力，不是证明质量。完整叙事见顶层 `README.md` §2.6。

**T40 有两个版本，别混**：`t40` 是机制版，把"`N` 无 `0 < d < e` 因子对"作为前提参数化；`t40_prime` 是闭死版，用 `Nat.Prime` 把该前提对 `N = p²` 自证 —— 经 `Nat.dvd_prime_pow` 把 `d ∣ p²` 化为 `d = 1 ∨ d = p ∨ d = p²`，三种情况分别被 `a−b>1`、`b=0`、`a+b=1` 排除。素平方在 `b = 3t`（`t ≥ 1`）通道整体漏解这条边界结论，现在不再需要外置前提。

**T41 把 `b = 0` 那条边的归属钉死了**：`sq_mod_six` 给出平方模 6 的值域 `{0,1,3,4}`，取不到 5，故 `N = a²` 必有 `N ≢ 5 (mod 6)`；`t41b` 再加上 `gcd(N,6)=1` 就只剩 `N ≡ 1 (mod 6)`。与 T14/T15 一配，`b = 0` 只属于 B 组（`6k+1`），A 组（`6k+5`）根本不存在平方数，从来不需要 `b = 0` 分支。这条与 T40 组成闭环：`p ≥ 5` 素数必 `p ≡ ±1 (mod 6)`，故 `p² ≡ 1 (mod 6)`，`p²` 的解只能落在 `b = 0`，而跳步通道对它全漏。

**import 组合有坑**：本机 mathlib4 快照里 `Mathlib.Tactic.Omega` 不存在（没有 `Mathlib/Tactic/Omega.lean`），`omega` 由 core 的 `Init.Omega` 提供；`ring` 必须来自 `Mathlib.Tactic.Ring`，单独 `import Init.Omega` 时 `ring` 与 `interval_cases` 都是 unknown tactic。`Mathlib.Data.Nat.Prime.Basic`（`t40_prime` 与 `t42` 需要）首次加载要现场解析依赖，曾观测到 145 秒，oleans 落盘后回到 18 秒——不要因为一次慢就判定为不可用。

**T42 是完备性的存在半边**：`t42 (N : Nat) (hN : 2 ≤ N) (hcomp : ¬ N.Prime) : ∃ d e, 1 < d ∧ d ≤ e ∧ d * e = N`，走 `Nat.exists_dvd_of_not_prime` 取 `m ∣ N` 且 `m ≠ 1`、`m ≠ N`，补因子记 `e`，再用 `Nat.le_total` 排序保证 `d ≤ e`。T38 给构造（有因子对 ⟹ 通道有解），T42 给存在（合数 ⟹ 有因子对），两者合读窗口 `(0, b_max]` 才非空。它是本文少数依赖 `Classical.choice` 的引理，纯存在性，不提供因子本身。

**T43–T50（T43–T45 为 v1.0.8，T46 为 v1.1.0，T47 为 v1.1.1，T48 为 v1.1.2，T49/T50 为 v1.2.0）**：

- `t43`（因子对与 `b` 反序）以乘法形式入内核，避开 Nat 除法：`u₁*v₁ = N`、`u₂*v₂ = N`、`u₁ ≤ v₁`、`u₂ ≤ v₂`、`u₁ < u₂` ⟹ `v₂ - u₂ < v₁ - u₁`。先证 `v₁ > 0`（否则 `N = 0` 与 `u₂ ≤ v₂` 冲突），再反设 `v₁ ≤ v₂` 由 `u₁*v₁ < u₂*v₁ ≤ u₂*v₂ = N` 得矛盾，最后 `omega` 收口。意义：`b` 与因子对一一反序，扫描 `b` 降序 = `u` 升序，首个命中即最小因子。
- `t44`（素平方闭环）：`a^2 = b^2 + p^2`、`p` 素数、`a - b > 1` ⟹ `b = 0`。一行调 `t40_prime` 取逆否。注意勾股解 `13² = 12² + 5²` 是 `a - b = 1` 的平凡解，不构成反例——核验脚本最初漏了 `a - b > 1` 这道闸，把 `b = 12` 误判成反例，改后 301 个素数全过。
- `t45`（六模塌缩）：`N % 144 = M % 144` ⟹ 模 6/8/12/24/36/48 六个全同。只用 `Nat.mod_mod_of_dvd`（每个模都整除 144）。**模数是 144 不是 48**：`36 ∤ 48`，`N = 0, M = 48` 即反例（`0 mod 36 = 0 ≠ 12 = 48 mod 36`）。`144 = lcm(6,8,12,24,36,48)`。
- `t46`（指纹只剩三个自由度）：`N % 6 = N % 24 % 6 ∧ N % 8 = N % 24 % 8 ∧ N % 12 = N % 24 % 12`。证明只用 `Nat.mod_mod_of_dvd`（`6,8,12 ∣ 24`），`exact ⟨…, …, …⟩` 一次收口，只吃 `propext`。意义：六模分量不是六个自由度而是三个——`(24, 36, 48)`，`36 ∤ 24`、`48 ∤ 24` 说明另两路不可被 `24` 替代。**别读成"六模可由 24 定"**：`24` 只吞掉 `mod6/mod8/mod12`，`mod36/mod48` 仍是独立的；但这三维也不是自由笛卡尔积，可达组合恰为 `lcm(24,36,48) = 144`，不是 `24×36×48`。这是 T45 的对偶面：T45 管"同余 144 ⟹ 六个全同"，T46 管"六个里只有三个自由"。
- `t47a` / `t47b`（两模不足）：存在性反例，纯 `decide`，**零公理依赖**。`t47a` 取 `N=0, M=72=lcm(24,36)`：`mod24`、`mod36` 都同为 0，但 `72 % 48 = 24 ≠ 0`；`t47b` 取 `N=0, M=48=lcm(24,48)`：`mod24`、`mod48` 同为 0，但 `48 % 36 = 12 ≠ 0`。
- `t47c`（两模足够）：`N % 36 = M % 36 → N % 48 = M % 48 → N % 24 = M % 24 ∧ N % 6 = M % 6 ∧ N % 8 = M % 8 ∧ N % 12 = M % 12`。证明按 `Nat.le_total` 分两支，用 `Nat.modEq_iff_dvd'` 把同余转成整除、`Nat.lcm_dvd` 合并到 144、`Nat.dvd_trans` 落到 24，最后用 `t46` 把 `mod6/8/12` 接上。依赖 `Classical.choice`（`Nat.modEq_iff_dvd'` 走整数除法）。**判据**：第三模 $c$ 能被前两模 $(a,b)$ 确定 $\iff c \mid \mathrm{lcm}(a,b)$。所以「六模里任取两个都能定第三个」是假的，只有 $(36,48)$ 一对完备。
- `t48`（单模定五项）：`N % 48 = M % 48 → N % 24 = M % 24 ∧ N % 6 = M % 6 ∧ N % 8 = M % 8 ∧ N % 12 = M % 12`。四项各用一次 `Nat.mod_mod_of_dvd`（`6,8,12,24 ∣ 48`），吃 `propext`。
- `t48_neg`（单模差一项）：`∃ N M, N % 48 = M % 48 ∧ N % 36 ≠ M % 36`，见证 `⟨0, 48⟩`，纯 `decide`，**零公理**。
- `t48_count`（覆盖数表）：`[6,8,12,24,36,48] ↦ [1,1,2,4,3,5]`，内核 `decide` 直接算。最大 5 只有 48 达到，所以「单模不够」是机器事实，不是口头论断。合读 T47：**最小充分指纹集大小恰为 2**。
- `t49`（放宽到任意模）：`N % 144 = M % 144 → N%6=M%6 ∧ … ∧ N%48=M%48`，六项各用一次 `Nat.mod_mod_of_dvd`。六模全整除 144（144 即 T45 的 lcm），故 `144` 一档顶全部。**边界**：这条证明「下界 2」是限定六模集合的结论；允许自选模时绝对下界是 1，代价是模底从 ≤48 抬到 144。吃 `propext`。
- `t50`（两列台账相容闸门，必要面）：`(∃ N, N%36=a ∧ N%48=b) → a%12 = b%12`。`12 = gcd(36,48)` 整除两者，各用一次 `Nat.mod_mod_of_dvd` 把两边化到 `N%12`。吃 `propext`。
- `t50_suff`（充分面）：`a<36 → b<48 → a%12=b%12 → ∃ N<144, N%36=a ∧ N%48=b`。把 `36×48=1728` 个 `(a,b)` 交给 `decide` 逐一找见证，再用 `List.any_eq_true` 抽出。吃 `propext + Classical.choice + Quot.sound`——抽见证比判定贵，这是 `t50` 与 `t50_suff` 的公理梯度来源。
- `t50_iff`（充要）：`a<36 → b<48 → (a%12 = b%12 ↔ ∃ N<144, N%36=a ∧ N%48=b)`，由 `t50` 与 `t50_suff` 合成。同档公理。

**指纹的三层底（别把 48 当六模的底）**：`Framework.lean` 的 `Fingerprint` 存的是六模原值 `(N%6, N%8, N%12, N%24, N%36, N%48)`，定理 5.1 与 `fingerprint_card_le` 的底都是 144。v1.0.10 把六个字段从 `m6..m48` 改名为 `mod6..mod48`，并在结构 doc 注释里写明"字段是分量、不是底"——因为旧名 `m48` 极易被读成"六模的底是 48"。事实分三层：`{6,8,12,24}` 的底是 **24**（`mod6/mod8/mod12` 由 `mod24` 唯一决定，48 只是 24 的冗余倍数）；加 `36` 后底是 **72**；再加 `48` 才到 **144**。`36 ∤ 48`，差 48 的两个数只保证五模相同，`mod36` 会变。`Check.lean` 末尾三条 `#eval` 给可复跑证据：四模 24 充分性输出 `true`；`(fingerprint 48 == fingerprint 96, fingerprint 48 == fingerprint 192)` 输出 `(false, true)`；`(0 % 48 == 48 % 48, 0 % 36 == 48 % 36)` 输出 `(true, false)`。台账记六模一律按 144；台账 CSV 列名沿用 `m6..m48`（外部格式不动），与字段 `mod6..mod48` 一一对应。

逐条对照表与表述口径说明见 `README_T40.md`。
