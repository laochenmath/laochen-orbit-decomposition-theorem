# 老陈模幂轨道分解 · 形式化映射表

> 生成日期：2026-12-18　工具链：Lean 4.36.0 / Mathlib v4.36.0
> 源文件：`D:\lean\lc_orbit\Framework.lean`（209 行）＋ 既有 `LaoChenOrbit.lean`
> 核验脚本：`D:\lean\lc_orbit\Check.lean`

## 结论先行

框架里标为"硬定理"的条目，凡能用纯算术陈述的，已全部落成 Lean 声明并编译通过：

- **17 条 theorem，0 sorry，0 admit**（v1.0 的 12 条 + 窗口宽度定量 5 条）；
- 公理依赖只有 `propext`、`Classical.choice`、`Quot.sound` 三条标准公理，无自定义 axiom；
- `lake build` 全库 2091 jobs 通过，`Framework` 单模块 12 秒编完；
- 经验层（指纹下沿、A/B 搜索优势）用 `EmpiricalCell` 做**类型隔离**，结构上不可能被当成定理引用。

## 一、逐条映射

| 框架条款 | Lean 声明 | 性质 |
|---|---|---|
| 第一层：>3 的素数必在 6k±1 上 | `prime_mod_six` | 新证 |
| 第一层：不在 6k±1 上一定不是素数 | `not_prime_of_bad_channel` | 新证（由上式逆否） |
| 第四层：B 组 ⟹ N≡1 (mod 3) | `channel_B_mod3` | 新证 |
| 第四层：A 组 ⟹ N≡2 (mod 3) | `channel_A_mod3` | 新证 |
| 第四层：分组只决定优先级，不改轨道 | `group_does_not_change_orbit` | 新证 |
| 第三层：差幂恒等式 N=a²−b² | `diff_sq_to_pair` / `pair_to_diff_sq` / `orbit_decomposition` | 复用既有 |
| 第三层：a > √N | `sq_gt_sqrt` | 新证 |
| 第三层：平凡解唯一，a=(N+1)/2 | `trivial_pair` | 新证 |
| 第三层：x,y 同奇偶 | `pair_odd` | 新证 |
| 第四层：a_max 由最小因子对给出 | `amax_sq_bound` | 新证（复用 `b_le_minFac_bound`） |
| 第四层：a_max 可取到 | `amax_attained` | 新证（复用 `minFac_sol_attained`） |
| 第四层：a ≥ √N | `sqrt_le_of_le_sq` | 新证 |
| 第四层：a ≤ √(N+B²) | `le_sqrt_of_sq_le` | 新证 |
| 第四层：窗口宽度 =(√q−√p)²/2 | `window_width` | 新证 |
| 第四层：最小因子对的窗口宽度 | `window_width_minFac` | 新证 |
| 第四层：因子比 ≤4 时窗口 ≤ p/2 | `window_le_half` | 新证 |
| 第五层：六模指纹是有限类 | `fingerprint` / `fingerprint_eq_of_modEq` / `fingerprint_card_le` | 新证 |
| 第九层：台账字段定稿 | `LedgerRow` | 定义（非定理） |
| 第八层：经验层不得升格 | `Evidence` / `EmpiricalCell` | 类型隔离 |

## 二、144 这个数，是这次形式化最实质的一步

框架第五节说"每条指纹约五万多例"，读起来像统计描述。实际上六个模的最小公倍数是

```
lcm(6, 8, 12, 24, 36, 48) = 2⁴·3² = 144
```

所以**指纹只有至多 144 种**，而且不是"约"，是严格上界。`fingerprint_card_le` 对任意样本集合证明了这个界：

> 对任意有限样本集 s，`(s.image fingerprint).card ≤ 144`。

这把"台账随样本增长而膨胀"的隐忧消掉了：台账的**行数上限是 144**，样本再多也只是每行的计数变大。换句话说，指纹台账不是"经验表"，它的骨架是有限组合结构，只有每格里那个数才是经验值。

**但要分清三层底，别把 48 当成六模的底**：

| 模集合 | 最小公共底 |
|---|---|
| $\{6,8,12,24\}$ | **24**（$6,8,12$ 都整除 $24$，`mod6/mod8/mod12` 由 `mod24` 唯一决定；48 只是 24 的倍数，非最小） |
| $\{6,8,12,24,36\}$ | **72** |
| $\{6,8,12,24,36,48\}$ | **144** |

$36\nmid48$，所以"模 $48$ 定六模"是假命题：差 $48$ 的两个数，六个模里五个相同（$6,8,12,24,48$）、只有 `mod36` 不同。`Check.lean` 末尾三条 `#eval` 是这条的机器证据（输出 `true`、`(false, true)`、`(true, false)`）。`Fingerprint` 结构的六个字段自 v1.0.10 起改名为 `mod6..mod48`，每个都只是"某个模上的分量"，不是底。

### 2.1 销账：Fingerprint 有没有把 36 塞进 48

**查完了，没有。这一项可以销账。** 结论与证据：

| 查什么 | 结果 | 证据 |
|---|---|---|
| 是否存在"六模 $\sim$ 模 48"的写法 | 无 | 全文件 grep `48`，27 处命中，无一处把 48 当作六模的公共底 |
| `fingerprint` 是否存原值 | 是，不做展开 | `⟨N % 6, N % 8, N % 12, N % 24, N % 36, N % 48⟩` |
| `fingerprint_eq_of_modEq` 的底 | **144** | 六路 `Nat.mod_mod_of_dvd` 全部以 `dvd 144` 为据（含 `h36 : 36 ∣ 144`、`h48 : 48 ∣ 144`） |
| `fingerprint_card_le` 的上界 | **≤ 144** | `(s.image fingerprint).card ≤ 144`，经 `Finset.range 144` 夹逼 |
| 结构体的 doc 注释 | 已写明分层 | "六模的最小公共底是 **144**；分层是 `{6,8,12,24}` → 24，加 36 → 72，再加 48 → 144" |

区分两类命题，清账时别把对的也改掉：

- **真命题**：「模 $6/8/12$ 由模 $24$ 唯一决定」——因为 $6,8,12$ 都整除 $24$，$\mathrm{lcm}=24$。
- **假命题**：「六模（含 $36$）由模 $48$ 决定」——$36\nmid48$，反例 $N=0,\ M=48$。

三类文档（顶层 README §2.5、`lean/README.md` 指纹小节、`CHARTER_MAPPING.md` 本节）口径已统一，外加三条 `#eval` 自检与 `selfcheck_tables.py` 的两层下界四项断言。

### 2.2 指纹的最小生成集：T47c（框架层）

这是指纹层的骨架，不是补遗。问题：从六模里任取两个，能否定出其余？

判据是「第三个模是否整除前两模的 lcm」。

| 取哪两个 | lcm | 能否定六模 | Lean |
|---|---|---|---|
| $(36,\ 48)$ | $144$ | **能**（$6,8,12,24$ 全整除 144） | `t47c`，吃 `Classical.choice`（走 `Nat.modEq_iff_dvd'` 的整数整除） |
| $(24,\ 36)$ | $72$ | 不能（$48\nmid72$） | `t47a`，反例 $N=0,\ M=72$，纯 `decide`，**零公理** |
| $(24,\ 48)$ | $48$ | 不能（$36\nmid48$） | `t47b`，反例 $N=0,\ M=48$，纯 `decide`，**零公理** |

结论：**「任取两个都能定第三个」是错的**；$(36,48)$ 是唯一一对信息完备的组合。台账只存 `mod36` 与 `mod48` 两列即可无损重建六模，前提是两列同源于一个 $N$（约束条件是 $N\bmod36\equiv N\bmod48\pmod{12}$，即下一条 T50）。

注意 `t47c` 只主张「两模同 ⟹ 六模同」，不主张「两模可反解出 $N$」——重建指纹可行，重建 $N$ 不可行。

### 2.3 两列台账的相容判据：T50（框架层）

$12=\gcd(36,48)$。判据是充要的：

> 限定 $a<36$、$b<48$：$\exists N$ 同时给出 $N\%36=a$ 与 $N\%48=b$ $\iff$ $a\equiv b\pmod{12}$。

| 面 | 陈述 | Lean | 公理 |
|---|---|---|---|
| 必要 | $\exists N$ 同给两列 $\Rightarrow a\equiv b\pmod{12}$ | `t50` | 仅 `propext` |
| 充分 | $a\equiv b\pmod{12}$ $\Rightarrow$ $\exists N<144$ 同给两列 | `t50_suff` | `propext + choice + Quot`（枚举 $36\times48=1728$ 对，`List.any_eq_true` 抽见证） |
| 合 | 充要 | `t50_iff` | 同上档 |

可达对总数恰为 $144$（$1728/12$），与 T45 的紧性对上。工程含义：同余就一定能拼回去，不再是"只挡拼错"。

限定 $a<36$、$b<48$ 是必要的：越出规范区间，$\exists N$ 直接为假。

**这一对（T47c + T50）合起来才是完整的结构结论**：T47c 说"存哪两列"，T50 说"存的两列合不合法"。两者都属框架层指纹节，不是交付层补遗。

## 三、三处没有进形式化，理由写明

1. **指纹下沿的数值**（min_b、min(a/√N)、min(b/√N)）。这是样本上的极值统计，不是命题。对任意 N 证不出来，因为它是假的：样本外可以更小。
2. **A 组主攻 a、B 组主攻 b 的优劣**。这是启发式排序，框架自己也标了"经验层"。
3. **"把搜索压成有限带"的收益**。它依赖前两项，属工程结论，不是数学命题。

处理办法不是"补个 sorry 占位"，而是把它们装进 `EmpiricalCell`：字段是 `fp`、`field`、`value`、`evidence`，其中 `evidence` 只取 `proved / measured / conjectured`。`proved` 在本工程里只允许指向 theorem，经验值只能标 `measured` 或 `conjectured`。**类型系统替你把关，不靠自觉。**

## 四、a 的上沿为什么写成平方形式

框架写 a_max = (p_min + N/p_min)/2。直接照抄在 ℕ 上要额外证 p+q 为偶，除以 2 才不截断，容易埋错。改成等价的平方形式：

> a² ≤ N + ((N/p − p)/2)²

它与原式同解，且直接由 b 的上界 `b ≤ (N/p − p)/2` 推出，一步 `nlinarith` 完成。`amax_attained` 再证明这个界被取到，于是 a_max 的两半（上界 + 可达）都齐了。

## 五、复跑命令

```
cd /d D:\lean\lc_orbit
lake build                       :: 全库，2091 jobs
lake env lean Framework.lean     :: 单文件复核，无输出即通过
lake env lean Check.lean         :: 打印 12 条定理的公理依赖 + 两组 #eval 自检
```

`Check.lean` 的自检输出（实测）：

```
(some B, some A, some B, none, none)   -- channelOf 7/11/13/15/21
true                                   -- fingerprint 1000001 = fingerprint (1000001 % 144)
```

## 六、命名已定：老陈

2026-12-18 确认：正式名称一律作**老陈模幂轨道分解**，来源记为"老陈差幂研究"。此前"老程"为笔误，Lean 命名空间 `LaoChen` 与论文、Zenodo、GitHub 仓库一致，无需改动。

以后凡出现"老程"字样，按笔误处理，不得进入标题、代码注释、台账表头。

## 七、窗口宽度：从定性说法变成可算的数

框架说"非平凡条件先砍掉平凡的巨大区间"，又说 A 组"a 紧贴 √N"。这两句原本都是定性的。加了 5 条之后，a 的取值被夹死：

$$\sqrt N\;\le\;a\;\le\;\frac{p+N/p}{2},\qquad \text{窗口宽度}=\frac{(\sqrt{N/p}-\sqrt p)^2}{2}$$

由此得到两条可直接用的判断：

- **因子均衡时窗口窄**：若 \(N/p\le 4p\)（大因子不超过小因子的 4 倍），则窗口宽度 \(\le p/2\le\sqrt N/2\)。这就是"A 组贴 √N"的定量版——不是感觉，是上界。
- **因子极不均衡时窗口宽**：\(N=5p\) 时 \(p=5\)，窗口宽度约 \((\sqrt{p/5}-\sqrt5)^2/2\)，随 \(p\) 线性增长。这也解释了为什么取等集恰好落在 \(5p\) 上：那是窗口最宽的一族。

顺带纠正一处读法：`min(a/√N)≈1.0000` 是**下沿**（因为 \(a>\sqrt N\) 恒成立），不是"a 总在 √N 附近"。a 可以大到 \((p+N/p)/2\)，两者相差整个窗口宽度。

## 八、还能再加的一条（可选）

**模 8 的通道结构**：既有 `channel_eight` 已证奇 N 下 `b² mod 8` 由 `N mod 8` 唯一钉死（对应 1 个或 2 个剩余类），可直接引作指纹第二分量的理论依据，不必重证。

## 九、3-轨道钉死与三通道模基础（v1.2）

本节对应框架"三通道"那一块。加了 6 条，全证，公理仍是 `propext / Classical.choice / Quot.sound`。

### 9.1 A/B 双向的模 3 钉子

框架只说"B 组 b 走 0 mod 3、A 组 a 走 0 mod 3"，没说为什么。两条定理把它钉死，且**不需要任何因子分布假设**，只用 `a² = N + b²` 一条等式：

| 定理 | 陈述 | 机制 |
|---|---|---|
| `three_dvd_b_of_mod_six_one` | `N % 6 = 1`，`a² = N + b²` ⟹ `3 ∣ b` | `N ≡ 1 (mod 3)`；`b² ≡ 0` 或 `1`；若 `b² ≡ 1` 则 `a² ≡ 2`，不可能 |
| `three_dvd_a_of_mod_six_five` | `N % 6 = 5`，`a² = N + b²` ⟹ `3 ∣ a` | `N ≡ 2 (mod 3)`；`b² ≡ 0` 则 `a² ≡ 2`，故只能 `b² ≡ 1`、`a² ≡ 0` |

两条都是"排除法"：`a², b² mod 3 ∈ {0,1}` 只有四种组合，模 3 的等式只放行一种。这与 `orbit_lock` 说的是同一件事，但把结论从"b² 的余类"推到了"a、b 本身被 3 整除"，A/B 两个方向都拿到了。

### 9.2 三通道：0 / 9 / 12，不是 0 / 9

**这里必须纠正一条。** 原建议写的是 \((3k)^2 \bmod 24 \in \{0,9\}\)，这条**不成立**。反例最小：`k = 2`，`(3·2)² = 36`，`36 mod 24 = 12`。

实测序列（`k = 0..11`，`Check.lean` 里 `#eval` 可直接复跑）：

```
0, 9, 12, 9, 0, 9, 12, 9, 0, 9, 12, 9
```

周期 4，三个值，不是两个。正确形式是：

| 定理 | 陈述 |
|---|---|
| `sq_three_mod_24` | `(3k)² mod 24 ∈ {0, 9, 12}` |
| `sq_three_mod_24_of_odd` | `k` 奇 ⟹ `(3k)² mod 24 = 9` |
| `sq_mod_eight`（引理） | `k² mod 8 ∈ {0, 1, 4}` |

证明路线不走枚举：`(3k)² = 9k²`，而 `9·8 = 72 = 3·24`，所以 `9k² mod 24` 只取决于 `k² mod 8`。`k² mod 8 ∈ {0,1,4}` 分别给出 `0`、`9`、`36 ≡ 12`。三个来源，三个值，一一对应：

- `k² ≡ 0 (mod 8)`（`k ≡ 0 mod 4`）→ `0`
- `k² ≡ 1 (mod 8)`（`k` 奇）→ `9`
- `k² ≡ 4 (mod 8)`（`k ≡ 2 mod 4`）→ `12`

所以"三通道"这个词是对的，但它指的是 **0 / 9 / 12** 三条，不是两条。若把 `12` 那条漏掉，`k ≡ 2 (mod 4)` 的那一半样本会被判成"不在通道里"，误差不是小数目。

### 9.3 台账读取器（独立模块）

`Ledger.lean`，`namespace LaoChen.Ledger`，单独一个 `lean_lib`，只 `import Framework` 单向取类型，定理库不反向依赖它——台账代码出任何问题都碰不到 23 条硬定理的证明链。

CSV 15 列：`m6 m8 m12 m24 m36 m48 samples minA minB ratioA ratioB channel square hits misses`。列名里的 `m6..m48` 沿用旧写法以免历史台账对不上，与 Lean 字段 `Fingerprint.mod6..mod48` 一一对应（v1.0.10 起字段改名）。

三个入口：

- `parseRow : String → Except String Row` —— 单行严格解析，字段数不符/分母为零/组标记非 A|B 都直接报错并指出原值
- `parseCsv` —— 严格整表，任一行坏则整表失败
- `parseCsvLenient : String → List Row × List (ℕ × String)` —— 宽松整表，坏行记行号+原因，好行照收（真实台账用这个）

两个表级校验：`selfConsistent`（`hits + misses = samples`）、`matchesN`（行指纹与真实 N 比对）；`audit` 汇总不合格行；`histogram` 出指纹直方图（上限 144 类）。

实测输出（`#eval`，已进 `lake build`）：

```
好行 1，坏行 2：[(3, "分母为零: 「2/0」"), (4, "字段数应为 15，实得 3")]
好行 2，坏行 0，自洽失败 []
```

行号从 2 起算（第 1 行是表头），与打开 CSV 看到的行号一致。

### 9.4 规模更新

- `Framework.lean`：17 → **23** 条 theorem（新增 6 条），0 sorry、0 admit
- `Ledger.lean`：新增，定义层，不含定理
- `lake build`：4,157 → **4,160 jobs** 通过
- 公理：`propext / Classical.choice / Quot.sound`，无新增

**注意口径**：论文正文里写"2,088 jobs"指的是 `LaoChenOrbit` 单独编译；"4,160 jobs"是含 `Framework` + `Ledger` 的全库。两者不可混用。

## 十、跳步：A/B 不对称，不能写成一条 "b = 3t"

原提议的写法是 "b = 3t 代入 a² = N + 9t²，Δt=1 对应 Δb=3，于是跳步 3 倍"。这条**只在 B 组成立，且只在 b 方向上成立**，套到 A 组会错。

### 10.1 为什么不能统一

| | 3 约束落在谁身上 | 循环变量 | 3t 参数化 |
|---|---|---|---|
| B 组（N≡1 mod 6） | b | 若枚举 b | b = 3t 成立 |
| A 组（N≡5 mod 6） | a | 若枚举 a | b 不受 3 约束，b = 3t **不成立** |

A 组里 b 是随 a 被动算出的（b² = a² − N），根本不是自由变量，谈不上 "Δb = 3"。反过来，A 组的 a 必须被 3 整除，所以跳的是 a，步长 3。

两条真正可用的跳步定理（不是参数化，是"相邻候选之间无解"）：

| 定理 | 陈述 |
|---|---|
| `group_A_stride` | `N % 6 = 5`，`a² = N + b²` ⟹ 任何 `a < a' < a+3` 都不存在解 |
| `group_B_stride` | `N % 6 = 1`，`a² = N + b²` ⟹ 任何 `b < b' < b+3` 都不存在解 |

这两条才是"能跳"的依据——它保证跳过的两个整数里**必然没有解**，不是"大概没有"。

### 10.2 b = 3t 真正给出的东西

把 b = 3t 代进去，`a² = N + 9t²` 的价值不在步长，而在模 9：

- `nine_dvd_sq_of_three_dvd`：`3 ∣ b` ⟹ `9 ∣ b²`
- `orbit_mod_nine`：`3 ∣ b` 且 `a² = N + b²` ⟹ `a² ≡ N (mod 9)`

即 B 组的每个解都必须让 a² 落在 N 的模 9 余类上。这是**筛选条件**，比"步长 3"信息量大——它同时排掉了那些 3∤b 的 a。

### 10.3 3 倍是计数恒等式，不是数论定理

`card_multiples_of_three`：`[0, 3n)` 内 3 的倍数恰 n 个。
`stride_ratio`：同区间上跳步次数 × 3 = 盲扫次数。

这两条是真的，公理依赖也干净，但**强度很低**——本质是 `n * 3 = 3 * n`。写进论文可以放在"实现细节"或脚注，不宜列为主定理。若把它当核心贡献，审稿人一句话就能驳回。

### 10.4 "盲扫 vs 跳步"的基线必须写清楚

真实的对比不是 N 对 N/3。盲扫的正确基线是窗口：a 从 √N 走到 (p + N/p)/2，长度就是窗口宽度。3 通道是在**窗口内部**再稀疏化三分之一。所以：

$$\text{候选 a 个数}\;\approx\;\frac{1}{3}\cdot\frac{(\sqrt{N/p}-\sqrt p)^2}{2}$$

以 N = 5p 这一族为例（窗口最宽的一族）：窗口宽度 ≈ p/2，除 3 得 ≈ p/6，而 N = 5p，所以候选数与 N 之比约为 **1/30**。这个 30 倍里，窗口贡献 10 倍，3 通道贡献 3 倍——两者不能混着吹。

对均衡样本（p ≈ q ≈ √N），窗口本身已接近 0，3 倍意义很小。所以"跳步 3 倍"的适用面是**因子不均衡**的样本，这点要在正文里限定。

### 10.5 规模

- `Framework.lean`：23 → **29** 条 theorem（本次 +6），0 sorry、0 admit
- `lake build`：4,160 jobs（未变，因为只增声明不增依赖）
- 公理：`propext / Classical.choice / Quot.sound`；`nine_dvd_sq_of_three_dvd` 只用 `propext`

## 十一、加速算法：枚举变量就是被 3 整除的那个

上一节说明了不能写成一条统一跳步。这一节把它落成可执行的形式：**A 组枚举 a，B 组枚举 b**，枚举序列固定为等差数列，完备性单独证。

### 11.1 序列定义

```
scanA a₀ n = [a₀, a₀+3, a₀+6, …, a₀+3(n−1)]    覆盖 [a₀, a₀+3n)
scanB b₀ n = [b₀, b₀+3, b₀+6, …, b₀+3(n−1)]    覆盖 [b₀, b₀+3n)
```

两组的定义式完全一样，区别只在 a₀ / b₀ 分别取 √N 与 1 的对齐值，以及调用哪一条完备性定理。

### 11.2 七条定理

| 定理 | 陈述 | 意义 |
|---|---|---|
| `scanA_length` | `(scanA a₀ n).length = n` | 循环次数就是 n，无隐藏开销 |
| `scanB_length` | `(scanB b₀ n).length = n` | 同上 |
| `scanA_span` | `(scanA a₀ n).length * 3 = 3n` | n 次枚举盖住 3n 宽，密度 1/3 |
| `scanA_complete` | 真解 a ∈ [a₀, a₀+3n) 且 3∣a₀ ⟹ a ∈ scanA a₀ n | **不漏解**（A 组） |
| `scanB_complete` | 真解 b ∈ [b₀, b₀+3n) 且 3∣b₀ ⟹ b ∈ scanB b₀ n | **不漏解**（B 组） |
| `scanB_mod_nine` | 3∣b 且 a²=N+b² ⟹ a² ≡ N (mod 9) | 模 9 筛在 B 组是**冗余**的 |
| `scanA_mod_nine` | 3∣a 且 a²=N+b² ⟹ b² ≡ −N (mod 9) | 模 9 筛在 A 组落在 **b** 上 |

### 11.3 模 9 筛和跳步到底怎么配合

这两样东西服务的对象不同，混在一起讲会绕：

- **B 组枚举 b 时**，3∣b 已经强制 `a² = N + 9t²`，模 9 条件自动成立（`scanB_mod_nine`）。所以 B 组不需要额外的模 9 过滤——那一步是白做。真正的筛只有一条：3∣b。
- **A 组枚举 a 时**，3∣a 强制 `a² = 9m²`，于是 `b² ≡ −N (mod 9)`（`scanA_mod_nine`）。这个余类是**唯一**的，所以 A 组可以在算平方根之前先用它把 b² 判掉：不符的直接丢弃，不必开方。

一句话：**跳步管"哪些数要试"，模 9 管"试之前先判死"**。两者不是同一层的加速，是串联的两道闸。

### 11.4 完备性是这套加速的全部价值

加速算法最容易出的错是"跳过了真解"。`scanA_complete` / `scanB_complete` 正是堵这个洞：只要 a₀ 与 3 对齐，区间内任何真解都必然等于 a₀+3t（t<n），没有例外。这不是采样或概率，是全称命题。

代价也清楚：n 次枚举覆盖 3n 宽度，密度恰 1/3（`scanA_span`）。加上第十层的窗口宽度，A 组的总候选数是

$$\left\lceil\frac{1}{3}\cdot\frac{(\sqrt{N/p}-\sqrt p)^2}{2}\right\rceil$$

### 11.5 规模

- `Framework.lean`：29 → **36** 条 theorem（本次 +7）
- `lake build`：4,160 jobs 通过，0 sorry、0 admit
- 公理：三条标准公理；`scanA_length`/`scanB_length`/`scanA_span` 只用 `propext`，`scanA_mod_nine` 用 `propext + Quot.sound`

### 11.6 标题（已被第十三节取代）

论文标题曾按指示改为《老陈模幂分解定理：素数判定与合数分解》。该写法与正式名称"模幂轨道分解"不一致，已于 2026-12-18 统一回"模幂轨道"，见第十三节。

## 十二、论文新增小节：加速算法的正确性

论文第 6 节末尾加了 `\subsection*{加速算法的正确性}`（不编号，避免打乱既有节号与定理号），含定义 6.8、定理 6.9–6.12、推论 6.13。

### 12.1 用的度量是 σ，不是窗口宽度

原建议说"总候选式（窗口 × 1/3）"。论文里没有窗口宽度的实数式（那五条只存在于 Lean），论文的度量是整数 $\sigma(N)=\min\{b\}$ 与 $b$ 上界 $(N-25)/10$。所以总候选式写成

$$\left\lceil\frac{1}{3}\cdot\frac{N/u^{*}-u^{*}}{2}\right\rceil+1\;\le\;\frac{N-25}{30}+1$$

全整数，不掺实数取整，引用的都是既有编号（推论 4.5、定理 5.1）。

### 12.2 定理链

| 论文编号 | 内容 | 对应 Lean |
|---|---|---|
| 定义 6.8 | 扫描序列 $S(x_0,n)=\{x_0+3t:0\le t<n\}$ | `scanA` / `scanB` |
| 定理 6.9 | 不漏解（A 扫 a、B 扫 b） | `scanA_complete` / `scanB_complete` |
| 定理 6.10 | 模 9 两处落点：(i) B 组冗余 (ii) A 组作用于 b | `scanB_mod_nine` / `scanA_mod_nine` |
| 定理 6.11 | 候选密度 1/3 | `scanA_length` + `scanA_span` |
| 定理 6.12 | 总候选数 $\lceil(\delta+1)/3\rceil$ | `scanA_covers` / `scanB_covers` |
| 推论 6.13 | 代入 σ(N) 与定理 5.1 | 复合，无单独 Lean 声明 |

### 12.3 一处必须挡住的重复计数

表 2 的"模 3"行（13,705,985 次）已经是只按 $b\equiv0\pmod 3$ 统计的结果，跳步正是这一行的执行方式。因此**不能**在 $1/14.94$ 上再乘 $1/3$——那会把同一层筛两次。跳步的 $1/3$ 是相对于"不做模 3 筛、逐个 b 试除"的裸扫；模 9 的增益叠在模 3 之上，机制不同、可叠乘。这一条已写进论文正文，防止审稿人抓。

### 12.4 规模

- `Framework.lean`：36 → **38** 条 theorem（`scanB_covers`、`scanA_covers`）
- `lake build`：4,160 jobs 通过，0 sorry、0 admit
- 论文：10 → **11 页**
- 定理 6.11 的密度陈述与 6.12 的覆盖陈述都只是把 11.1/11.3/11.7/11.8 翻译成论文语言，无新增数学内容


## 十三、命名统一：模幂轨道分解（2026-12-18 定稿）

此前有三种写法并存，现全部收敛为一套。第二轮把末尾的"法"字也去掉了：

| 位置 | 旧 | 新 |
|---|---|---|
| 论文中文题 | 老陈模幂分解定理 | **老陈模幂轨道分解定理** |
| 论文英文题 | Lao Chen's modular power decomposition theorem | **Lao Chen's modular orbit decomposition theorem** |
| 方法名 | 老陈模幂轨道法分解法 | **老陈模幂轨道分解** |
| README 标题 | 老陈模幂分解定理 | **老陈模幂轨道分解定理** |
| Framework.lean / Ledger.lean 头注释 | 老陈模幂轨道法分解法 | **老陈模幂轨道分解** |

统一的理由不是"听起来顺"，而是术语链本身要求它：

- 定义 2.2 把 $B(N)=\{b\in[0,N):b^{2}\equiv N-1\pmod 3\}$ 称作**模幂轨道**；
- 定理 3.4 是**模幂轨道分解定理**，其陈述以 $B(N)$ 为量词域；
- 因此题名、方法名、Lean 命名空间 `LaoChen.Charter` 必须共用"模幂轨道"一词，否则题名指向的对象在正文里找不到出处。
- 方法名去掉"法"后，与题名严格同构：老陈模幂轨道分解 → 老陈模幂轨道分解定理。带"法"时二者差一个字，正文与题名会各说各的。

三处保留不动：题名副题（"6k±1 型整数的一次平方差扫描……"）、关键词"模幂轨道"、Lean 命名空间 `LaoChen`。

「法」字不入名。禁用写法：「老陈模幂轨道分解法」（末尾多一个"法"）、「老陈模幂轨道法分解法」（中间多一个"法"）、「模幂分解定理」、「老陈模幂分解定理」（丢了"轨道"）。「老程」按笔误处理。

产出：`老陈模幂轨道分解定理_素数判定与合数分解_投稿稿.pdf`（11 页）。旧两个 PDF 文件保留未删，属历史版本。


## 十四、交付层补遗：T48、T49（覆盖数与两层下界）

T47c 与 T50 已上挂第二节（框架层指纹节）。T48、T49 不进去——它们是**口径与边界**结论，服务于台账说明书，不是指纹骨架。放在这里作为交付层补遗，与框架层分开，不混编。

### 14.1 T48：单模的极限

一个模最多定住几项？

覆盖数 $c(m)=\#\{k\in\{6,8,12,24,36,48\}: k\mid m\}$——即「知道 $\bmod m$ 就能推出 $\bmod k$」的项数。由内核 `decide` 直接算出（`t48_count`）：

| 模 | 6 | 8 | 12 | 24 | 36 | 48 |
|---|---|---|---|---|---|---|
| 覆盖数 | 1 | 1 | 2 | 4 | 3 | **5** |

最大 5，只有 48 达到。故**单模永远差一项**：`mod 48` 定得住 $6,8,12,24$ 四个连同自身五项，唯独定不了 `mod 36`。反例 `t48_neg`：$N=0,\ M=48$，纯 `decide`，**零公理**。

$\{6,8,12,24\}$ 由 $24$ 决定这个子结论是对的（$6,8,12\mid24$，$\mathrm{lcm}=24$），错的是把 $36$ 也塞进去。

### 14.2 T49：放开模集合后的绝对下界

限定六模，最小充分集大小是 2（T47c）。一旦允许自选模，$144$ 一个就够——六模全整除 144：

> `t49`：$N\%144=M\%144$ ⟹ 六模全同。六项各用一次 `Nat.mod_mod_of_dvd`，吃 `propext`。

代价是模底从 $\le48$ 抬到 $144$。所以正确读法是两层，两句不能互相替代：

- **限定六模**：下界 $2$，紧的。
- **放开模集合**：下界 $1$，那个 $1$ 取 $144$。

### 14.3 三级台阶与可复跑门禁

T47c、T48、T49 三条其实是一条三级台阶：

1. `t48`（`t48_count`）：一列不够——覆盖数最大 5，差一项。
2. `t47c`：两列够——$(36,48)$ 唯一边组合，$\mathrm{lcm}=144$。
3. `t49`：放开模之后一列够——但底必须抬到 144。

台阶的每一级都被 `selfcheck_tables.py` 的第 11 组四项断言钉住（全部 PASS）：六模内 size-1 完备集个数 $=0$、size-2 完备集 $=[(36,48)]$、放开后最小单模底 $=144$、$144$ 紧性（$0\le n<144$ 的六模指纹互异）。断言用 `itertools.combinations` + `math.gcd` 现算 lcm，不硬编码常数。

这三条不改任何定理陈述，只改「怎么记账」。写进论文的边界声明第 9、10 条（T48、T49），并作为 T50 那条（第 11 条）的前置口径；不进框架层。



---

## 十五、过程层：动态 B 搜索区间（D1–D3，2027-01-01 新建）

前十四节钉的都是静态判据与代价闭式。用户指出「双向夹击 + 逐步收缩」是**算法过程层**属性，静态层里没有它的位置，故单开 `DynamicB.lean`（namespace `LaoChenDyn`），**13 条 `theorem` + 8 个 `def`、0 `sorry`、0 自定义公理**。

### 15.1 模型与那个支点

活区间 `Live = [lo, hi]`（`lo > hi` 即空）。两类失败剥离：

- `fwd d` —— 正向（平方差自 $\sqrt N$ 下扫）失败：剥下端，`lo := lo + d`
- `rev d` —— 反向（试除上升）失败：剥上端，`hi := hi - d`

支点：**`fwd` 只动 `lo`、`rev` 只动 `hi`，两者互不干扰**。故任何交错次序的整段运行，结果只取决于两方向的步长总和——`run_lo` / `run_hi` 两条一立，「逐步传递测试点仍在区间内」的依赖型递归整体消掉。

### 15.2 13 条与三条主引理

| 用户口径 | Lean 声明 | 内容 |
|---|---|---|
| D1 单调收缩 | `lo_mono`、`hi_mono` | `lo` 不减、`hi` 不增，**无条件** |
| D1 逐步版 | `lo_mono_step`、`hi_mono_step` | 单步必朝内收，**零公理** |
| D2 不漏解 | `run_mem` | `lo+F ≤ B*`、`B*+R ≤ hi` ⟹ $B^{*}\in[lo,hi]$ 全程成立 |
| D2 推论 | `not_empty_of_mem` | 只要 $B^{*}$ 还在，区间不会被跑空 |
| D3 终止 | `size_run` | $W=W_0-(F+R)$，等式 |
| D3 计数 | `failures_bound` | $n\cdot s+1\le W_0$ |
| 轨道接口 | `b_anti` | $u_1<u_2\Rightarrow b_2<b_1$（乘法形式） |

辅助：`apply`、`run`、`fwdSum`、`revSum`、`size`、`UniStride`、`mem_step`、`sum_eq`。

### 15.3 三条边界（不粉饰）

1. **`hF` / `hR` 是假设接收。** 「为什么剥离不越过 $B^{*}$」由轨道定理承担：`b_anti` 给出因子对与 $b$ 的严格反序，故反向只排除 $p<p_{\min}$、正向只排除 $p>p_{\min}$。**「逐步 ⟹ 聚合」的前缀和引理尚未做**，工程量在 `List` 前缀和。
2. **`b_anti` 必须带 $u\le v$。** 若无序，`Nat` 减法把 $v-u$ 截断成 0，$b$ 退化为 0，反序即假：反例 $3\cdot2=6\cdot1$，两 $b$ 均为 0，是 $b_2=b_1$。算法里因子对恒有序，故假设是实的。
3. **模型 ≠ C 控制流。** 本层证的是「区间账本」，不形式化 `lc_factor.c` 的循环与模闸；「每次失败恰好剥一整段步长」是跳步纪律的建模前提。

### 15.4 公理画像：17 条零 `choice`

| 档 | 条数 | 名单 |
|---|---|---|
| 零公理 | 3 | `lo_mono_step`、`hi_mono_step`、`apply_fwd_rev_comm` |
| `propext` | 2 | `run_hi`、`hi_mono` |
| `+Quot.sound` | 12 | `run_lo`、`lo_mono`、`mem_step`、`run_mem`、`not_empty_of_mem`、`sum_eq`、`size_run`、`failures_bound`、`b_anti`、`a_scan_star_stays`、`a_scan_lo_mono`、`a_scan_steps_bound` |
| `+Classical.choice` | **0** | — |

这一层不产出见证，故干净是结构性的。**不可与 72 条（67 条 choice）、50 条（6 条 choice）合并计数**——三套仍是三套，D 层是第四套独立编号。

### 15.5 量级层一寸未动

`size_run` + `failures_bound` 只给常数层：步数 $=W_0/(6p)$，$W_0\approx(N-25)/10$，故步数 $\approx(N-25)/(60p)$，量级仍 $\Theta(N/p)\subset$ 最坏 $\Theta(N)$；$\sigma(N)=(N/u^{*}-u^{*})/2$ 一字未改。

`verify_dynamicb.py`（300 例，种子 20270101）实测：**总剥离量 / 初始宽度 = 99.05%…99.9996%**——真解在区间内部，除它以外的每一格终究都要排除。所以双端夹击省的不是「要排除的格点数」，而是「每排除一格要花一次试除」：每步走 $6p$ 格，试除次数除以 $6p$。**这是常数，不是量级**，与第二节的三条禁令同一条纪律。

### 15.6 复跑

```bash
cd /d D:\lean\lc_orbit
lake env lean DynamicB.lean     # 约 6 秒，0 error 0 warning
lake env lean AuditD.lean       # 约 6 秒，17 行 #print axioms 落 auditD_output.txt
python verify_dynamicb.py 300   # 约 4 秒，实例门禁，出口码 0
```

`DynamicB.lean` 与 `Framework40.lean` 同一处置：**不入 `lake` 的三个 `lean_lib`**，由 `lake env lean` 单文件门禁 + `AuditD.lean` 全文拼接复核。这样 `lake build` 的 4160 jobs 与三套条数口径都不动。

---

## 十六、指纹锁层：A 轨与 B 轨的互推（`OrbitLock.lean`，33 条）

十五节记的是「区间怎么收缩」，本节记「两条轨道怎么对上」。**这里的"指纹"指单模剩余**（mod 3/4/6/12/24）构成的接口锁，与 §八 记的六模指纹（{6,8,12,24,36,48} 覆盖数）不是同一张表，不可混读。B 轨为 $b\equiv0\pmod 3$ 且 $b$ 奇（$b=6m+3=3(2k+1)$），A 轨为 $a\equiv\pm1\pmod3$（$a=3k+1$ 或 $3k+2$）；两者由 $a^{2}=N+b^{2}$ 连着，故互推不是两套独立判据，是一对应。落在 `lean/OrbitLock.lean`（namespace `LaoChenLock`）。

### 16.1 七把锁

| # | Lean 名 | 陈述 | 定位 |
|---|---|---|---|
| 1 | `b6_imp_a3ne` | $N\not\equiv0\ (3)$、$b\equiv3\ (6)$ ⟹ $a\not\equiv0\ (3)$ | B 锁 A |
| 2 | `a3ne_even_imp_b6` | $N\equiv1\ (3)$、$N$ 奇、$a$ 偶、$a\not\equiv0\ (3)$ ⟹ $b\equiv3\ (6)$ | A 反锁 B |
| 3 | `a3zero_imp_b3ne` | $N\equiv2\ (3)$、$a\equiv0\ (3)$ ⟹ $b\not\equiv0\ (3)$ | 该支 B 轨报废 |
| 4 | `b6_iff_a_even` | $N$ 奇、$b\equiv0\ (3)$ ⟹ $(b\equiv3\ (6)\iff a$ 偶$)$ | 6k+3 与 6k 由奇偶分档 |
| 5 | `n_mod4_of_a_even` / `n_mod4_of_a_odd` | $a$ 偶 ⟹ $N\equiv3\ (4)$；$a$ 奇 ⟹ $N\equiv1\ (4)$ | 费马必要条件内生版 |
| 6 | `n_mod12_of_a_even` / `n_mod12_of_a_odd` | $a$ 偶、$a\not\equiv0\ (3)$、$b\equiv3\ (6)$ ⟹ $N\equiv7\ (12)$；$a$ 奇、$a\not\equiv0\ (3)$、$b\equiv0\ (6)$ ⟹ $N\equiv1\ (12)$ | 模 12 平方表直算，不需 $N$ 奇 |
| 7 | `sq_mod_24_of_*`（6 条）/ `six_dvd_mod_twelve` / `n_mod24_of_a_*`（4 条）/ 两条收口 | 平方表 $b\equiv3\ (6)\Rightarrow b^{2}\equiv9$、$a$ 奇且 $3\nmid a\Rightarrow1$、$a\equiv0\ (4)\Rightarrow16$、$a\equiv2\ (4)\Rightarrow4$；$N$ 档 $7/19$（偶支）、$1/13$（奇支） | 模 24 层，见 16.6 |

辅助 12 条（锁 6、锁 7 的平方事实内联部分，不计入锁的编号）：`dvd_three_of_mod_three_zero`、`mod_three_zero_of_mod_six_three`、`sq_mod_three_of_ne`、`sq_mod_three_of_zero`、`sq_mod_two`、`sq_mod_four_of_even`、`sq_mod_four_of_odd`、`sq_mod_three_eq_of_dvd`、`mod_six_zero_or_three`、`mod_six_three_iff_odd`、`parity_ne`、`two_dvd_mul_succ`（其中 `parity_ne` 等构成奇偶分档的算术底座，`two_dvd_mul_succ` 是模 24 平方表要用的「相邻两数必有偶」）。

### 16.2 前提纠正：锁 1 必须带 $3\nmid N$

用户原表述为无前提的「$b\equiv3\ (6)$ ⟹ $a\not\equiv0\ (3)$」。这在 $3\mid N$ 时是**假**的：$b\equiv0\ (3)$ 只给出 $a^{2}\equiv0\ (3)$，此时 $a\equiv0\ (3)$ 合法。反例 $a=6,\ b=3,\ N=27$（$6^{2}-3^{2}=27$，$b\equiv3\ (6)$，$3\mid27$，$a\equiv0\ (3)$），由 `verify_orbitlock.py` 自动搜出。故锁 1 的前提是实前提，不是补丁；论文与 README 必须带。

### 16.3 mod 12 四支：7 / 1 两支已成定理，3 / 9 两支是前提失效区

实测（3003 例）按 $N\bmod12$ 分四支，违例 0：

| $N\bmod12$ | $a$ 的奇偶 | $b$ 的档 | 支线 |
|---|---|---|---|
| 7（720 例） | 偶 | 恒 $b\equiv3\ (6)$ | $3\nmid N$，B 轨在跑 |
| 1（763 例） | 奇 | 恒 $b\equiv0\ (6)$ | $3\nmid N$ |
| 3（37 例） | 偶 | $b$ 奇，$b\bmod6\in\{1,5\}$ | $3\mid N$，锁 1 前提失效区（只实测） |
| 9（40 例） | 奇 | $b$ 偶，$b\bmod6\in\{0,2,4\}$ | $3\mid N$，锁 1 前提失效区（只实测） |

故 $N\bmod12$ 锁得住 $a$ 的奇偶分档，且在 $3\nmid N$ 的两支上顺带锁 $b$ 的 6 档；$N\equiv3,9$ 两支必然 $3\mid N$（实测 77 例全中），正是锁 1 的前提失效区，那里 B 轨根本不在场（$b$ 的 6 档连 3 都取不到）。仍**锁不住** $a$ 落在 $3k+1$ 还是 $3k+2$（那要 $a\bmod6$）。mod 4 那一档由锁 5 给，mod 12 的两支由锁 6 给（`n_mod12_of_a_even` / `n_mod12_of_a_odd`）：$a$ 偶且 $3\nmid a\Rightarrow a^{2}\equiv4$ 配 $b^{2}\equiv9$ 得 $N\equiv7$；$a$ 奇且 $3\nmid a\Rightarrow a^{2}\equiv1$ 配 $b^{2}\equiv0$ 得 $N\equiv1$，两条都不需要 $N$ 奇。$3\mid N$ 的两支（$N\equiv3,9$）落在前提失效区，B 轨不在场，不做成锁、只留实测。

### 16.4 公理画像：33 条里 11 条带 `choice`，非 choice 22 条

| 档 | 条数 | 说明 |
|---|---|---|
| 零公理 | 1 | `n_mod24_not_determined_by_b6`（闭合数值 `decide`） |
| 纯 `propext` | 7 | `dvd_three_of_mod_three_zero`、`mod_three_zero_of_mod_six_three`、`sq_mod_three_of_zero`、`sq_mod_four_of_even`、`sq_mod_three_eq_of_dvd`、`b6_imp_a3ne`、`a3zero_imp_b3ne` |
| `propext + Quot.sound` | 14 | 锁 7 全部十三条 + `two_dvd_mul_succ`：只用 `rw` / `div_add_mod` / `ring` / `omega`，不调带 choice 的那三类 |
| `+Classical.choice` | 11 | 全部集中在锁 1–6：`sq_mod_two`、`sq_mod_four_of_odd`、`mod_six_zero_or_three`、`mod_six_three_iff_odd`、`parity_ne`、`b6_iff_a_even`、`n_mod4_of_a_even`、`n_mod4_of_a_odd`、`a3ne_even_imp_b6`、`n_mod12_of_a_even`、`n_mod12_of_a_odd` |

**choice 的真实来源已用探针测反，不再是猜的。** 旧说法「碰 `omega` 或 `interval_cases` 就进 choice」**不成立**：`lean/TierProbe.lean` 七条探针给出 `omega_value` / `omega_disj` = `[propext, Quot.sound]`、`norm_num_close` = `[propext]`、`decide_numerals` = 零公理，而 `interval_cases_only`、`even_or_odd_lem`、`mod_lt_only` 三条带 `Classical.choice`。故本层按 **零 1 / propext 7 / +Quot 14 / +choice 11**（共 33 条）记，锁 7 已全部脱离 choice。仍带 choice 的 11 条要算 $a^{2}\bmod4/6/12$ 这类非线性余数，只能靠 `interval_cases` 逐格代入；下一步在那里做代数化。

### 16.5 数值门禁

`verify_orbitlock.py 400`：$p\le q\le400$ 的全部奇素数对共 **3003 例**，先自证费马量（$a^{2}-b^{2}=N$、$a-b=p$、$a+b=q$），再按前提成立逐条核对：锁 1 720 例、锁 2 720 例、锁 3 1443 例、锁 4 1484 例、锁 5-偶 1480 例、锁 5-奇 1523 例，**反常 0，全 PASS**，exit 0；另跑一块「锁 6：$N\bmod12$ 四支分档」断言（四支违例 0），以及「锁 7：模 24」八条断言（720 / 802 / 381 / 376 例与 359 / 361 / 408 / 355 例，违例 0）。同一脚本给出锁 1 的最小反例 $(6,3,27)$。

### 16.6 模 24 层（锁 7，八条）

模 12 只定奇偶，模 24 能定到具体剩余类。十三条分四组：六条平方表、一条碎裂引理、四条 $N$ 档、两条收口。

| 类 | Lean 名 | 陈述 |
|---|---|---|
| 平方 | `sq_mod_24_of_mod_six_three` | $b\equiv3\ (6)$ ⟹ $b^{2}\equiv9\ (24)$ |
| 平方 | `sq_mod_24_of_odd_ne` | $a$ 奇、$a\not\equiv0\ (3)$ ⟹ $a^{2}\equiv1\ (24)$ |
| 平方 | `sq_mod_24_of_four_ne` | $a\equiv0\ (4)$、$a\not\equiv0\ (3)$ ⟹ $a^{2}\equiv16\ (24)$ |
| 平方 | `sq_mod_24_of_two_ne` | $a\equiv2\ (4)$、$a\not\equiv0\ (3)$ ⟹ $a^{2}\equiv4\ (24)$ |
| 平方 | `sq_mod_24_of_b12_zero` | $b\equiv0\ (12)$ ⟹ $b^{2}\equiv0\ (24)$ |
| 平方 | `sq_mod_24_of_b12_six` | $b\equiv6\ (12)$ ⟹ $b^{2}\equiv12\ (24)$ |
| 碎裂 | `six_dvd_mod_twelve` | $b\equiv0\ (6)$ ⟹ $b\equiv0$ 或 $6\ (12)$（模 6 不够用的算术根源） |
| $N$ 档 | `n_mod24_of_a_even_four` | $a$ 偶、$a\equiv0\ (4)$、$a\not\equiv0\ (3)$、$b\equiv3\ (6)$ ⟹ $N\equiv7\ (24)$ |
| $N$ 档 | `n_mod24_of_a_even_two` | $a$ 偶、$a\equiv2\ (4)$、$a\not\equiv0\ (3)$、$b\equiv3\ (6)$ ⟹ $N\equiv19\ (24)$ |
| $N$ 档 | `n_mod24_of_a_odd_zero` | $a$ 奇、$a\not\equiv0\ (3)$、$b\equiv0\ (12)$ ⟹ $N\equiv1\ (24)$ |
| $N$ 档 | `n_mod24_of_a_odd_six` | $a$ 奇、$a\not\equiv0\ (3)$、$b\equiv6\ (12)$ ⟹ $N\equiv13\ (24)$ |
| 收口 | `n_mod24_not_determined_by_b6` | 反例对：$145=17^{2}-12^{2}$（$N\bmod24=1$）与 $85=11^{2}-6^{2}$（$N\bmod24=13$），$b\bmod6$ 与 $N\bmod12$ 全同 ⟹ 「$b\bmod6$ 定 $N\bmod24$」为假 |
| 收口 | `n_mod24_cases` | 完备性：$3\nmid a$、$3\mid b$、$N$ 奇 ⟹ $N\bmod24\in\{1,7,13,19\}$，仅此四值 |

**关键口径：$b\bmod6$ 在模 24 下不够用。** $b\equiv0\ (6)$ 一条信息在模 24 下裂成 $b\equiv0\ (12)\Rightarrow b^{2}\equiv0$ 与 $b\equiv6\ (12)\Rightarrow b^{2}\equiv12$ 两支，$N$ 分 $1$ 与 $13$；偶支的 $a$ 偶按 $a\bmod4$（$0/2$）裂成 $a^{2}\equiv16/4$，$N$ 分 $7/19$。故**奇支必须看 $b\bmod12$，偶支必须看 $a\bmod4$**——模 6 的奇偶档到此刚好用完，这不是换写法，是多一层信息。反例对内核可验（`n_mod24_not_determined_by_b6`，零公理），实测 3003 例按 $b\bmod6$ 分组：$b\bmod6=0$ 可达 $N\bmod24\in\{1,9,13\}$、$b\bmod6=3$ 可达 $\{7,19\}$——单看 $b\bmod6$ 永远只给一个 2 元素候选集。

证明路线：平方表走代数（$b=6q+3\Rightarrow b^{2}=9+36q(q+1)$，$2\mid q(q+1)$ 故 $24\mid36q(q+1)$；$a=2k+1\Rightarrow a^{2}=1+4k(k+1)$，$3\mid k(k+1)$ 与 $2\mid k(k+1)$ 合成 $6\mid k(k+1)$；$b=12k$ 与 $b=12k+6$ 直接展开），四条 $N$ 档用 `hkey` 把 $a^{2}-b^{2}$ 降到模内线性式后用 `omega` 收尾（不再用 `Nat.mod_lt` + `interval_cases`）。静态收益：$N\bmod24$ 一步给定候选 $a$ 的剩余类，省掉"$N\bmod12$ + 奇偶"的两次判断——**常数层的省，量级层最坏 $\Theta(N)$ 不动**。

### 16.7 模 48 预告（本轮只到数值）

数值摸底（同一 3003 例）：$a^{2}\bmod48$ 由 $a\bmod24$ **单值**决定（取值 $\{1,4,16,25\}$）；$b^{2}\bmod48$ **不由** $b\bmod12$ 单值决定（2 个多值档，须升 $b\bmod24$）；奇支 $N\bmod48$ 取到 $\{1,7,13,19,25,31,37,43\}$ 八值。故下一层是「$b$ 的模升到 24、$a$ 的模 24 已够」——**被替换的永远是被判对象的模，不是模数本身**。本轮不进 Lean。（2027-01-01 更新：已开工，even 支 18 条落库，见 §17；本条原文保留不改。）

### 16.8 复跑与入账

```bash
cd /d D:\lean\lc_orbit
lake env lean OrbitLock.lean    # 首次约 260 秒（含 Mathlib import），之后约 20 秒，0 error
lake env lean AuditL.lean       # 约 18 秒，33 行 #print axioms 落 auditL_output.txt
lake env lean TierProbe.lean    # 约 12 秒，7 条归因探针落 tier_probe_output.txt
python verify_orbitlock.py 400  # 约 1 秒，3003 例门禁，exit 0
```

`OrbitLock.lean` 与 `DynamicB.lean` 同一处置：**不入 `lake` 的三个 `lean_lib`**，由 `lake env lean` 单文件门禁 + `AuditL.lean` 全文拼接复核，`lake build` 的 4160 jobs 与三套条数口径不动。两文件互不 import（`lake env lean` 不产出 olean），故 A 侧的动态性质写在 `DynamicB.lean` 内（`aLive` + 三条 `a_scan_*` + `apply_fwd_rev_comm`），指纹锁独立成 `OrbitLock.lean`，各自审计。

---

## 十七、模 48 层：锁 8（`Orbit48.lean`，33 条，2027-01-01 新建）

`OrbitLock.lean` 之后新开 `Orbit48.lean`（namespace `LaoChen48`），处置与前两层一致：**不入 `lake` 的 `lean_lib`**，靠 `lake env lean` 单文件门禁 + `Audit48.lean` 全文拼接 `#print axioms` 复核。与 `OrbitLock.lean` 互不 import，需要的三个小工具（`sq_mod_three_of_ne`、`key_diff_mod48`）就地复刻并标注来源。

### 17.1 三十三条的构成

| 组 | 条数 | 名单 |
| --- | --- | --- |
| 小工具 | 2 | `sq_mod_three_of_ne`、`key_diff_mod48`（$N=a^{2}-b^{2}\Rightarrow(N\bmod48+b^{2}\bmod48)\bmod48=a^{2}\bmod48$） |
| even 支 $a$ 平方表 | 2 | `sq_mod_48_of_a_four_ne`（$a\bmod4=0,3\nmid a\Rightarrow16$）、`sq_mod_48_of_a_two_ne`（$a\bmod4=2\Rightarrow4$） |
| even 支 $b$ 平方表 | 4 | `sq_mod_48_of_b24_three`(9)、`_nine`(33)、`_fifteen`(33)、`_twentyone`(9) |
| even 支 $N$ 档 | 8 | `n_mod48_of_a_even_{four,two}_{three,nine,fifteen,twentyone}` |
| 层间不足 | 1 | `n_mod48_not_determined_by_b12`（反例对 $7/175$，**零公理**） |
| even 支闭支 | 1 | `n_mod48_cases_even`（$N\bmod48\in\{7,19,31,43\}$） |
| odd 支 $a$ 平方表 | 4 | `sq_mod_48_of_odd_one`(1)、`_seven`(1)、`_three`(25)、`_five`(25) |
| odd 支 $b$ 平方表 | 2 | `sq_mod_48_of_b12_zero`(0)、`sq_mod_48_of_b12_six`(36) |
| odd 支 $N$ 档 | 8 | `n_mod48_of_a_odd_{one,seven,three,five}_{zero,six}` |
| odd 支闭支 | 1 | `n_mod48_cases_odd`（$N\bmod48\in\{1,13,25,37\}$） |

### 17.2 even 支八格表（3003 例实测）

| $a\bmod4$ | $b\bmod24$ | $N\bmod48$ | 实例 |
| --- | --- | --- | --- |
| 0 | 3 | 7 | 90 |
| 0 | 9 | 31 | 94 |
| 0 | 15 | 31 | 87 |
| 0 | 21 | 7 | 88 |
| 2 | 3 | 43 | 99 |
| 2 | 9 | 19 | 87 |
| 2 | 15 | 19 | 98 |
| 2 | 21 | 43 | 77 |

### 17.3 odd 支八格表（763 例实测）

| $a\bmod8$ | $b\bmod12$ | $N\bmod48$ | 实例 |
| --- | --- | --- | --- |
| 1 | 0 | 1 | 96 |
| 1 | 6 | 13 | 96 |
| 3 | 0 | 25 | 103 |
| 3 | 6 | 37 | 80 |
| 5 | 0 | 25 | 102 |
| 5 | 6 | 37 | 94 |
| 7 | 0 | 1 | 107 |
| 7 | 6 | 13 | 85 |

两支的判别量不同：**even 支看 $a\bmod4$，odd 支要看 $a\bmod8$**——$a$ 奇时 $a^{2}\equiv1\ (8)$ 恒成立，模 48 的 1 与 25 之差落在 $a\bmod8$ 的 $\{1,7\}$ 与 $\{3,5\}$ 二分上；$b$ 侧 even 支要 $b\bmod24$、odd 支只要 $b\bmod12$。

### 17.4 关键口径：这一层不够用的是 $b\bmod12$

模 24 层用的是「$b\bmod6$ 定不了 $N\bmod24$」；模 48 层同构地是「$b\bmod12$ 定不了 $N\bmod48$」。反例对：$7=4^{2}-3^{2}$（$b\bmod12=3$、$b\bmod24=3$、$N\bmod48=7$）与 $175=20^{2}-15^{2}$（$b\bmod12=3$、$b\bmod24=15$、$N\bmod48=31$），$a\bmod4$ 同为 0。**每上一层，被判对象的模抬一档（6→12→24），模数本身不负责这件事。** 实测 720 例按 $(a\bmod4,b\bmod12)$ 分组，四组全部一分为二。

### 17.5 公理画像：零 choice

33 条 = **零公理 1**（`n_mod48_not_determined_by_b12`）/ **仅 `propext` 1**（`key_diff_mod48`）/ **`propext + Quot.sound` 31** / **`+Classical.choice` 0**。

**档位表的第五条归因（本轮新增，实测）：`nlinarith` 带 `Classical.choice`。** 第一版两条 $a$ 平方定理用 `nlinarith` 收尾，当时 18 条里 11 条带 choice；换成纯 `ring`（两步：$16\cdot(k\cdot k)=16+48c$、$(4k)^{2}=16\cdot(k\cdot k)$，再用 `Nat.add_mul_mod_self_left`）后 choice 全层消失。九条探针（`Probe48.lean` 5 条 + `Probe48b.lean` 4 条）实测：

| 探针 | 手段 | 档 |
| --- | --- | --- |
| `dvd_only` | `Nat.dvd_of_mod_eq_zero` | `[propext]` |
| `divaddmod_only` | `Nat.div_add_mod` | `[propext]` |
| `obtain_dvd` | 上式造 $4\mid a$ 见证 | `[propext]` |
| `mulmod_only` | `Nat.mul_mod` | `[propext]` |
| `omega_shift` / `obtain_two` | `omega` 做 $(a-2)\bmod4=0$ | `[propext, Quot.sound]` |
| `divmod_exist` | `div_add_mod` + `omega` 抽 $3c+1$ | `[propext, Quot.sound]` |
| `nlinarith_only` / `nlinarith_two` | **`nlinarith`** | **`+Classical.choice`** |

合读 §16.4：choice 的来源是 `Nat.mod_lt`、`interval_cases`、`Nat.even_or_odd`、**`nlinarith`** 四类；`omega`、`norm_num`、`decide`、`Nat.mul_mod`、`Nat.div_add_mod`、`Nat.dvd_of_mod_eq_zero` 都不带。

### 17.6 odd 支平方表为什么能零 choice 且不用枚举

$a\bmod8=3$：$k(4k+3)=k^{2}+3(k^{2}+k)$，故 $u\bmod3=(k^{2})\bmod3=1$，而 $3\nmid k$ 由 $3\nmid a$（$8k+3=2k+3(2k+1)$）压出——直接引 `sq_mod_three_of_ne`，不碰 `interval_cases`。
$a\bmod8=5$：$k(4k+5)=k(k+2)+3(k^{2}+k)$，$3\nmid a$（$8k+5=2(k+1)+3(2k+1)$）逼出 $k\bmod3\in\{0,1\}$，两种情形分别是 $3\mid k$ 与 $3\mid k+2$，于是 $3\mid u$。
两条都只走 `Nat.add_mul_mod_self_left` + 整除，落在 `propext + Quot.sound` 档。

### 17.7 数值门禁

`verify_mod48.py 400`（输出 `verify_mod48_output.txt`）：even 支 720 例 + odd 支 763 例，平方表与八格失败 0、两支完备性越界 0、$b\bmod12$ 多值档 4 个、反例对内核复核成立，总判定 PASS、exit 0。结构摸底另有 `probe_mod48.py`（3003 例）。

### 17.8 复跑

```bash
cd /d D:\lean\lc_orbit
lake env lean Orbit48.lean   # 首次约 3–4 分钟（含 Mathlib import），之后约 40 秒，0 error 0 warning
lake env lean Audit48.lean   # 33 行 #print axioms 落 audit48_output.txt
lake env lean Probe48.lean   # 探针一组 5 条落 probe48_output.txt
lake env lean Probe48b.lean  # 探针二组 4 条落 probe48b_output.txt
python probe_mod48.py 400    # 模 48 结构摸底
python verify_mod48.py 400   # 锁 8 实例门禁，exit 0
```



---

## 十八、阶/周期导引（`Order.lean`，18 条，零 `choice`）

### 18.1 为什么换掉乘法阶 `ord`

用户提法是「阶/周期导引」：模 $m$ 下 $a^{2}\equiv N$ 的解有周期/陪集结构，阶整除轨道长。落到 Lean 里必须先解决一件事：**`ord` 在本项目的主支上不存在**。$B$ 轨是 $b$ 奇、$b\equiv3\ (6)$，于是 $a^{2}=N+b^{2}$ 给 $a$ 偶（$N$ 奇、$a,b$ 一奇一偶），$a$ 偶则 $\gcd(a,48)\ne1$，$a$ 不是 $\ZMod{48}$ 的单位，`orderOf` 无从定义。

所以本层用的量是**平方周期**：对所有 $a$ 都有定义，且在 $a$ 可逆时与 `ord` 相容。

$$k\ \text{是模}\ m\ \text{的平方周期}\iff 0<k\ \wedge\ \forall a,\ (a+k)^{2}\equiv a^{2}\ (\mathrm{mod}\ m)$$

两个定义：`IsSqPeriod m k`（全支）、`IsSqPeriodOn m k P`（分档，带谓词 $P$）。后者是为偶/奇两支准备的——不能用同一个 $k$ 卡两支（见 18.4）。

### 18.2 十八条构成

| 组 | Lean 名 | 陈述 | 档 |
|---|---|---|---|
| 定义 | `IsSqPeriod` / `IsSqPeriodOn` | 见 18.1 | def |
| 退路 | `sq_add_self` / `self_is_period` | $(a+m)^{2}=a^{2}+m(2a+m)$，故 $m$ 本身是周期 | propext |
| 全支 | `sq_add_24` / `period_48` | $(a+24)^{2}=a^{2}+48(a+12)$ | propext |
| 偶支 | `sq_add_12_even` / `period_48_even` | $a=2c$ 时 $(2c+12)^{2}=(2c)^{2}+48(c+3)$ | propext |
| 奇支 | `period_48_odd` | 24 在奇支同样成立 | propext |
| 步数 | `two_steps_even` / `four_steps_all` | $6\times2=12$、$6\times4=24$，把周期翻成步数 | propext |
| 必要 | `dvd_sq_of_period` | 周期 $\Rightarrow 48\mid k^{2}$（取 $a=0$） | propext |
| 否证 | `not_period_48_6_even` / `not_period_48_4_even` / `not_period_48_2_even` | 反例 $a=2$ | 零公理 |
| 否证 | `not_period_48_12_odd` / `not_period_48_8_odd` / `not_period_48_6_odd` | 反例 $a=7$ | 零公理 |
| 陪集 | `sq_neg` / `sq_neg_int` | $(-x)^{2}=x^{2}$ | +Quot |

实现上全部走 `ring` 展开成「$a^{2}+48\cdot(\cdot)$」再 `Nat.add_mul_mod_self_left` 收尾——与 `Orbit48.lean` 的 `ring` 两步同一条路，因此**全层零 `nlinarith`、零 `choice`**。否证一律写成「具体反例 + `decide`」，不带 `interval_cases`。

### 18.3 数据（`verify_order.py 400`，2926 例）

| 量 | 偶支 1443 例 | 奇支 1483 例 |
|---|---|---|
| 支级周期 | 12 | 24 |
| 步长 6 复现步数 $L=k/\gcd(k,6)$ | 2 | 4 |
| 折叠比 $8/L$ | 4.0 | 2.0 |
| 个别周期分布 | $k{=}4$ 23.6%、$8$ 26.3%、$12$ 50.1% | $k{=}2$ 13.4%、$6$ 50.8%、$10$ 11.9%、$18$ 23.9% |
| 根集 $\{r:r^{2}\equiv a^{2}\}$ | 4 | 8 |

总判定 PASS、exit 0。样本口径与锁层一致：$p\le q\le400$ 的奇素数对、$3\nmid N$、费马量先自证，共 2926 例（全素数对 3003 减去 $3\mid N$ 那批）。

### 18.4 最小性只证一半，写明

`dvd_sq_of_period` 给的是必要条件（$48\mid k^{2}$，故 $k\ge12$ 档才有戏），"$k<12$ 全不行"由六个反例否掉（`decide` 收尾）。**一般最小性定理（$\min\{k:\text{周期}\}$ 的存在与取值）没有做**——那需要把「最小」写成 `Nat.find` 并证整除链，收益不抵成本。这一条按 §九 的分级口径处理：能证的证（周期成立、步数换算、必要条件、否证），不能证的标为未做，不补 `sorry`。

### 18.5 公理足迹

零公理 6（六条否证）、仅 `propext` 10、`propext+Quot.sound` 2（两条陪集）、**`choice` 0**。第六条 choice 来源没有出现：本层没有一条用 `nlinarith`，也没有一条需要 `Nat.mod_lt` 或 `Nat.even_or_odd`。

### 18.6 与锁 8 的接口

锁 8 是静态八格（哪格配哪个 $N\bmod48$），本层是那些格的**循环**（隔几步回同格）。两者互不 import，但读数对得上：根集大小偶支 4、奇支 8，正对应锁 8 的判别量 $a\bmod4$ 与 $a\bmod8$。也就是说——**判别量之所以不对称，根子在根集大小不对称**，这是本轮新得的解释，此前只是描述。

### 18.7 复跑

```bash
cd /d D:\lean\lc_orbit
lake env lean Order.lean     # 首次约 45 秒（含 Mathlib import），0 error 0 warning
lake env lean AuditO.lean    # 18 行 #print axioms 落 auditO_output.txt
python verify_order.py 400   # 周期层数值门禁（自带输出文件），exit 0
```