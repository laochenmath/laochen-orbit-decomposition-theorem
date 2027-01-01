# 老陈模幂轨道分解定理 · 判定判据 · 代价闭式

**一条定理，三样东西一起交付：判定判据（$N$ 合数 $\iff$ 轨道解存在且非平凡）、代价闭式（$\sigma(N)=(N/u^{*}-u^{*})/2$ 精确计价）、复杂度类别（$10\sigma\le N-25$，取等 $\iff u^{*}=5$）。**

**可引证记录**：概念 DOI（全版本指向，引用用这个）[10.5281/zenodo.25109289](https://doi.org/10.5281/zenodo.25109289) ｜ 各版本 DOI 见 [Zenodo 记录页](https://zenodo.org/records/25109290) ｜ 代码仓库 [github.com/laochenmath/laochen-orbit-decomposition-theorem](https://github.com/laochenmath/laochen-orbit-decomposition-theorem)

| 项目 | 状态 |
| --- | --- |
| 命题数（三套，不可相加） | ① 主定理库 `LaoChenOrbit.lean`：**72 条 = 64 `theorem` + 8 `lemma`**，另 12 `def`、19 `example`；② 框架层 `Framework.lean`：**38 条 `theorem`** + 4 `def`；③ 定理链 `Framework40.lean`：**50 条 / 64 个定理名**（拆合见 §2 末） |
| Lean 规模 | 字节数按仓库存储口径（LF 行尾）计，勿与工作副本 CRLF 混用：主定理库 1,539 行 / 75,073 字节；框架层 `Framework.lean` 485 行 / 21,107 字节；`Ledger.lean` 204 行 / 6,985 字节；定理链 `Framework40.lean` 625 行 / 27,909 字节 |
| 构建 | 主定理库 `lake build LaoChenOrbit` → **2,088 jobs**；三库全建（含 `Framework`、`Ledger`）→ **4,160 jobs**（2026-12-20 实测，均 `Build completed successfully`） |
| 公理依赖 | **三套分记，画像完全不同，不能混谈**：① 主定理库 72 条 —— 零公理 1 / `propext` 2 / `+Quot.sound` 2 / **`+choice` 67**（`Audit72.lean` 逐条 `#print axioms`，`stat72.py` 统计）；② 框架层 38 条 —— `Check.lean` 逐条 `#print axioms`，只出现 `propext`/`Classical.choice`/`Quot.sound`；③ 定理链 64 名 —— 零公理 3 / `propext` 27 / `+Quot.sound` 28 / `+choice` 6（见 §2.6）。三套合计无第四种公理，`sorry` 0、`admit` 0；`native_decide` 16 处全在 `example`；另 5 处内核 `decide`（`Nat.Prime 5/4/6`、`uMax 25`、`uMax 125`）在定理体内做数值收口 |
| 数值层 | **T1–T50**，Python 3.10.11（`D:\Py\python.exe`，sympy 1.14.0）全量复跑，`verify_t40.py 100000` → 50/50 PASS；样本人人可重建 |
| 定理链 | **50 条**（T1–T50），独立文件 `lean/Framework40.lean`，64 个定理名、0 `sorry`、0 自定义公理 |
| 文档 | 19 页 PDF（T1–T50 定理链 + 逐条机器核验表 + §9 公理梯度 + §10 边界声明 + §11 已知未证卡点 + 附录 A 过程层 17 条 / 附录 B 指纹锁层 66 条 / 附录 C 阶周期导引 18 条 / 附录 D 条数口径七套分区），旧 32 页版存档为 `_原32页版.pdf`（含 ①–⑫ LaTeX 定稿）；2027-01-01 追加三附录，正文 50 条口径未改 |

原定理（论文 §3，修正后）：$N>3$ 奇、$\gcd(N,6)=1$，记 $B(N)=\{b:\ b^{2}\equiv N-1\ (\mathrm{mod}\ 3)\}$，则

$$N\ \text{合数}\iff\exists b\in B(N),\ a^{2}=N+b^{2},\ a-b>1.$$

---

## 1. 四段闭环：为什么它是定理

1. **$\Longleftarrow$（充分）**：$a^{2}-b^{2}=N\Rightarrow(a-b)(a+b)=N$ 且 $a-b>1$，分解成立。此段不需要轨道条件——它属于引理 2.3 的因子对双射。
2. **$\Longrightarrow$（必要）**：$N$ 合数则取最小素因子 $p$，$u=(p+N/p)/2$、$b=(N/p-p)/2$，由模 3 锁定（引理 2.4）得 $b\in B(N)$，且 $a-b=p>1$。
3. **代价**：推论 4.6 给 $\sigma\le(N/p_{\min}-p_{\min})/2$；推论 4.7 给 $u^{*}$ 精确式；推论 4.4/4.5 给扫描区间 $\ell(N)\le(N-25)/10+1$ 与 $O(\log N)$ 计价。
4. **类别**：定理 4.8（$10\sigma\le N-25$）、4.9（$5p$ 上逐点取等、取等点无穷多 ⇒ 最坏 $\Theta(N)$）、4.10（均衡分支 $v-u\le3u$）、4.11（$10\sigma=N-25\iff u^{*}=5$）。

四段全部落到 Lean 内核，公理表干净；不是"看起来对"，是逐条 `#print axioms` 查过。

---

## 2. 口径不降级：72 条按证据强度分类

不自降，也不虚报。72 条按证明手段分三档（`stat_lean.py` 逐块解析 `LaoChenOrbit.lean`，可复跑）：

| 类别 | 条数 | 含义 |
| --- | --- | --- |
| **通用证明型** | 40 | `omega` / `linarith` / `nlinarith` / `ring` / `norm_num` / `push_cast` 完成，对参数普遍成立 |
| **具体表/具体值型** | 16 | 有限情形 `decide` 穷举：`card_orbitMod_three/five/eight/sixteen/seven/eleven/24/168/1848/24024`、`channel_five_one`、`channel_eight`、`channel_seven`、`channel_eleven`、`searchIntervalLength_25`、`sqrt_cost_sharp` |
| **结构型** | 16 | 直接构造/双射/CRT/归纳，几乎不用自动化：`orbit_decomposition`、`card_orbitMod_mul`、`add_sq_modEq`、`orbit_lock_mod`、`card_orbitMod_of_dvd` 等 |

**这三档要一起读**：16 条具体表型是"值"，40 条通用型是"律"，16 条结构型是"骨架"。谁要是只数 72 这个总数而混着引用，那是他的问题；本仓库自己先把刀口摆出来。

`#print axioms` 抽样（全部 72 条同此）：

```
'LaoChen.card_orbitMod_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaoChen.five_mul_sub_iff'  depends on axioms: [propext, Classical.choice, Quot.sound]
'LaoChen.sigma_eq_iff_umax_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 2.5 形式化层：三库分工与"常数层 / 量级层"二分

v1.0.3 起 `lean/` 不再只有主定理库，而是三个模块加两份核验材料：

| 模块 | 内容 | 规模 |
| --- | --- | --- |
| `lean/LaoChenOrbit.lean` | 主定理库（判据、解数闭式、枚举上界、首中闭式、复杂度夹定） | 72 条命题 |
| `lean/Framework.lean` | 知识框架的分层落点：轨道锁定、指纹有限性（模 144）、窗口、3-轨道、跳步、加速搜索 | **38 条 theorem** + 4 def |
| `lean/Ledger.lean` | 台账 CSV 读取器，单向 `import Framework`，定理库不反向依赖 | 定义层，无定理 |
| `lean/Check.lean` | 38 条 `#print axioms` + 15 条 `#eval` 的核验脚本（指纹分层 24/48/144 + 覆盖类表） | — |
| `lean/axiom_audit.txt` | 38 条公理依赖逐条 + 四文件 SHA-256 + 复跑命令 | — |
| `lean/CHARTER_MAPPING.md` | 每条框架陈述 ↔ 每条 Lean 声明的逐条对照，含历次修订记录；§2.1–2.3 销掉指纹底数那笔账并上挂 T47c/T50，§14 为 T48/T49 交付层补遗，§15 为过程层 D1–D3 | 15 节 |
| `lean/Framework40.lean` | 论文 T1–T50 定理链的独立落地，namespace `LaoChen40`，与框架层完全隔离 | 64 个定理名 / 50 条 |
| `lean/Audit40.lean` | 50 条逐条 `#print axioms` 的核验脚本（自包含，可直接 `lake env lean`） | — |
| `lean/Audit72.lean` | 主定理库 72 条（64 `theorem` + 8 `lemma`）逐条 `#print axioms`，`import LaoChenOrbit` | 72 条 |
| `lean/stat72.py` | 读 `audit72_output.txt`，按档分列 72 条的名单与口径提醒 | 1/2/2/67 |
| `lean/README_T40.md` | 50 条 ↔ Lean 定理名对照表、公理分布、参数化表述口径 | — |
| `lean/axiom_tiers.py` | 读 `audit40_output.txt`，按公理档分组打印名单（§2.6 的取数脚本） | 4 档 / 64 名 |
| `lean/selfcheck_tables.py` | 覆盖类与两层下界的独立复算门禁，14 项 assert、带退出码 | 14 项 |
| `lean/selfcheck_axioms.py` | 公理梯度门禁：断言四档规模 3/27/28/6、choice 档等于六条白名单、降级四条不得回退 | 11 项 |
| `lean/DynamicB.lean` | **过程层**：活区间单调收缩 / 不漏解 / 终止计数 + A 域实例化，namespace `LaoChenDyn`，不入 `lake` 库，单文件门禁 | 17 条 theorem + 9 def |
| `lean/AuditD.lean` | D 层 17 条逐条 `#print axioms`（全文拼接式核验，可独立 `lake env lean`） | 17 行，零 choice |
| `lean/OrbitLock.lean` | **指纹锁层**：A 轨与 B 轨互推的七把锁（含 mod 12 两支、mod 24 十三条），namespace `LaoChenLock`，不入 `lake` 库，单文件门禁 | 33 条 theorem |
| `lean/AuditL.lean` | 锁层 33 条逐条 `#print axioms` | 33 行：零公理 1 / propext 7 / +Quot 14 / +choice 11 |
| `verify_orbitlock.py` | 3003 例半素数上核七把锁（含 mod 24 八条），并给出无前提版锁 1 的最小反例 | 全 PASS / 反常 0 |

**分层不是排版，是类型强制。** 硬定理层用 `theorem`（必须真证）；数据定义层是 `Fingerprint` / `Row` 这类可计算定义；经验层是 `EmpiricalCell`，只带 `proved / measured / conjectured` 标签，**永不出现在定理位置**。经验值想升格为定理，编译期就过不去，不靠自觉。

**这层新增的内容里有一处必须与主库分开计口径。** README 全文所有倍数都分属两层：

- **量级层**管"要走多少步"，即 $\sigma(N)=(N/u^{*}-u^{*})/2$。最坏 $10\sigma\le N-25$（无限多 $N=5p$ 取等）故 $\Theta(N)$，均衡分支 $\sigma\le 3u^{*}/2\le 3\sqrt N/2$ 故 $O(\sqrt N)$。筛子改不动这一层。
- **常数层**管"每一步要不要试"：联合模筛把试除总量压到 $1/14.94$，模 3 跳步把候选压到 $1/3$，两者都只乘常数。

三条禁令：$1/3$ **不能**再乘到 $1/14.94$ 上（表 2 的"模 3"行本来就是按 $b\equiv0\pmod 3$ 统计的，跳步正是这一行的执行方式）；$N/30$ 是两层相乘（$5p$ 族的 $\sigma\approx N/10$ 乘 $1/3$），不是"快了 30 倍"；$\Theta(N/p_{\min})$ 未被任何筛子改动。

**加速算法的正确性已成定理链**，落在 `Framework.lean` 层十一与论文 §6 末的《加速算法的正确性》小节：扫描序列（定义 6.8）→ 不漏解（6.9）→ 模 9 两处落点（6.10，B 组零增益、A 组才对 $b$ 有实增益）→ 候选密度 $1/3$（6.11）→ 总候选数 $\lceil(\delta+1)/3\rceil\le(N-25)/30+1$（6.12）→ 代入 $\sigma$ 与定理 5.1（推论 6.13）。两条具体纠错写在 `lean/README.md`：$(3k)^2\bmod 24$ 有**三个**值 $0,9,12$（$k=2$ 即反例），不是两个。

**72 条、38 条、50 条是三套独立编号，三者不能相加。** 主定理库 `LaoChenOrbit.lean` 的 72 条（64 `theorem` + 8 `lemma`）按论文定理顺序编排；`Framework.lean` 的 38 条按论文知识框架的十一层排布（轨道锁定、指纹有限性、窗口、3-轨道、跳步、加速搜索）；`Framework40.lean` 的 50 条是按交付文档 T1–T50 的定理链顺序排布（平方恒等式 → 余类 → 通道钉死 → 模 9 入口闸 → 整性判据 → 跳步密度 → 窗口完备性）。三者主题重叠、条目不对齐：同一命题在三边的编号不同，条数也不成比例。**引用时必须带文件前缀**（"`LaoChenOrbit.lean` 第 X 条" / "`Framework.lean` 第 X 条" / "T 第 X 条"），把 38 与 50 加起来说成 88 条是错的，把 72 与 64 混成一个数也是错的。

**三套的公理画像差得极远，更不能互推。** 72 条里 67 条带 `Classical.choice`（内容以因子对、基数、存在性为主，几乎每条都要从 ∃ 里取见证）；50 条（64 名）里只有 6 条带 choice（判定型为主）。所以看到"6 条带 choice"不能推断"整个工程很干净"，看到"67 条带 choice"也不能推断"T1–T50 也一样"——这是两个不同定理集合的性质，`Audit72.lean` 与 `Audit40.lean` 各自独立复算。

**50 条的审计口径**：64 个定理名对应 50 条（T5、T31、T34 各拆双段，T40 另有闭死版 `t40_prime`，T41 拆三条，T47 拆 `t47a/t47b/t47c`，T48 拆 `t48/t48_neg/t48_count`，T49 一条，T50 拆 `t50/t50_suff/t50_iff`，再加 2 条辅助引理 `sq_mod_two`、`le_of_sq_le_sq`），0 `sorry`、0 自定义公理，依赖分布为 `propext` 27 条、`propext + Quot.sound` 28 条、`propext + Classical.choice + Quot.sound` 6 条、**零公理 3 条（`t47a`、`t47b`、`t48_neg`，纯 `decide`）**。**T41 把 `b = 0` 钉在 `6k+1` 上**：平方模 6 取不到 5，故完全平方必 `≢ 5 (mod 6)`，与 T14/T15 合读即 `b = 0` 只属 B 组，A 组从不需要该分支；`p ≥ 5` 素数给 `p² ≡ 1 (mod 6)`，与 T40 的漏解结论合成闭环。**T40 的素平方闭死版已进内核**：`t40_prime` 用 `Nat.Prime` + `Nat.dvd_prime_pow` 把"因子对只有 `(1,p²)` 与 `(p,p)`"自证，素平方在 `b=3t`（`t≥1`）通道整体漏解不再依赖外置前提。**T42 补上了完备性的存在半边**：`t42`（`2 ≤ N`、`¬ N.Prime` ⟹ `∃ d e, 1 < d ∧ d ≤ e ∧ d·e = N`）经 `Nat.exists_dvd_of_not_prime` 给出，是本文少数走 `Classical.choice` 的引理；T38 说"有因子对就有通道解"，T42 说"合数一定有因子对"，两条合读窗口 `(0, b_max]` 才真正非空。**T43–T46 补四块骨架**：T43 把 T37 的上界升成排序（`u₁ < u₂ ⟹ b₂ < b₁`），于是"扫描先命中即最小素因子"是推论而不是经验；T44 取 T40 的逆否（`a − b > 1 ⟹ b = 0`），把素平方的"漏—归属—覆盖"三点闭环；T45 把六模指纹塌缩到**模 144**（`36 ∤ 48`，`N = 0, M = 48` 即反例，模 48 定不了六模）；T46 是 T45 的对偶面——`mod6/mod8/mod12` 全由 `mod24` 唯一决定（`6,8,12 ∣ 24`），`mod36` 与 `mod48` 互不可替代（`36 ∤ 24`、`48 ∤ 24`），故参数化只有 `(24, 36, 48)` 三个自由度；但这三维**不是**自由笛卡尔积，可达组合数恰为 `lcm(24,36,48) = 144`，不是 `24 × 36 × 48`（`t46`，`propext` 单档）。**T47 回答"任取两维能否补出第三维"**：判据是第三模是否整除前两模的 lcm。`lcm(36,48) = 144` 覆盖 `6,8,12,24`，故 `(36,48)` 一对是信息完备的（`t47c`：两模同 ⟹ 六模全同）；另两对不足——`t47a` 用 `N=0, M=72` 打穿 `(24,36)`（`72 % 48 = 24`），`t47b` 用 `N=0, M=48` 打穿 `(24,48)`（`48 % 36 = 12`）。**"任取两个都能定第三个"是错的**。`t47a`、`t47b` 是纯 `decide`，**零公理依赖**；`t47c` 走 `Nat.modEq_iff_dvd'` 的整数整除，吃 `Classical.choice`。台账只存 `mod36` 与 `mod48` 两列即可无损重建六模（两列须同源于一个 `N`，一致条件是 `N mod 36 ≡ N mod 48 (mod 12)`）。**T48 把单模的上限钉死**：`mod 48` 一个模就定 `24/6/8/12` 四项（连同自身五项），但 `36 ∤ 48` 使它定不了 `mod 36`——`t48_neg` 用 `N=0, M=48` 打穿。覆盖数由内核 `decide` 直接算出（`t48_count`）：`[6,8,12,24,36,48] ↦ [1,1,2,4,3,5]`，最大 5 只有 48 达到，故**单模永远差一项**。合读 T47 与 T48：**在六模集合内**最小充分指纹集大小恰为 **2**，台账存储下界是两列。**T49 把「模」本身放开**：允许自选模时取 `144` 一个就够（六模全整除 144，`t49`），故「下界 2」是限定六模的结论，绝对下界其实是 1，代价是模底从 ≤48 抬到 144。**T50 是两列台账的相容判据（充要）**：`∃N` 同时给出 `N%36=a` 与 `N%48=b` ⟸⟹ `a ≡ b (mod 12)`（`12 = gcd(36,48)`），限定 `a<36`、`b<48`。必要面 `t50` 只吃 `propext`；充分面 `t50_suff` 枚举 1728 对找见证，吃 `Classical.choice`——**判定与找到不同价**，详见 §2.6。工程含义：同余就一定能拼回去，不再是"只挡拼错"。三处文档统一口径：**限定六模下界 2，放开模集合下界 1，那个 1 取 144**。

**指纹的三层底：24 管四模、72 管五模、144 管六模，48 单独管不了六模。** 这一条单列，是因为原来 `Fingerprint` 结构里的第六个字段叫 `m48`，极易被读成"六模的底是 48"。v1.0.10 已把六个字段统一改名为 `mod6 / mod8 / mod12 / mod24 / mod36 / mod48`，并在结构 doc 注释里写明"字段是分量，不是底"；改名只动字段标识符，构造子位置化，定理与证明链一条未动。

| 模集合 | 最小公共底 | 说明 |
|---|---|---|
| $\{6,8,12,24\}$ | **24** | $6,8,12$ 都整除 $24$，故 `mod6/mod8/mod12` 由 `mod24` 唯一决定。用 $48$ 也对（$24$ 的倍数），但 $24$ 已经够，不必上到 $48$ |
| 再加 $36$ | **72** | $\mathrm{lcm}(24,36)=72$ |
| 再加 $48$（即六模） | **144** | $\mathrm{lcm}(24,36,48)=144$，即 `Framework.lean` 定理 5.1 与 T45 |
| 只有 $48$ | — | $36\nmid48$：差 $48$ 的两数只保证**五模**相同（$6,8,12,24,48$ 这五个），`mod36` 会变 |

`Check.lean` 末尾三条 `#eval` 可复跑，输出分别是 `true`、`(false, true)`、`(true, false)`：四模的 $24$ 充分；`fingerprint 48 ≠ fingerprint 96`（仅 `mod36` 不同）、`fingerprint 48 = fingerprint 192`；以及 $0$ 与 $48$ 在模 $48$ 同余而在模 $36$ 不同余。

记账规则：台账记**六模**时最小公共底一律按 **144** 记；只记 `mod6/mod8/mod12/mod24` 时按 **24** 记。凡写成"六模 $\sim$ 模 $48$"的，都是把五模的底冒充了六模。台账 CSV 的列名仍沿用 `m6..m48`（外部数据格式不动，避免历史台账对不上），与 Lean 字段 `mod6..mod48` 一一对应。

---

## 2.6 公理梯度：判定 vs 找到

2.5 分的是「复杂度数字归哪层」——量级还是常数。这一节分的是「证明强度数字归哪档」。两节配套：前者防你把 $\Theta(N)$ 当常数、把 $1/14.94$ 当量级；后者防你把 64 条当成一个平权的总数。

`#print axioms` 把 64 个定理名分成四档，一档不落：

| 档 | 条数 | 名单 | 这一档允许你干什么 |
| --- | --- | --- | --- |
| 零公理 | 3 | `t47a`、`t47b`、`t48_neg` | 只给一个具体数对，内核归约即见真假 |
| `propext` | 27 | `t1`–`t4`、`t5a`、`t6`–`t12`、`sq_mod_two`、`t31a/b`、`t32`–`t34b`、`t37`、`sq_mod_six`、`t45`、`t46`、`t48`、`t48_count`、`t49`、`t50` | 把等价的模关系当相等替换（`rw`） |
| `+Quot.sound` | 28 | `t5b`、`t13`–`t30`（含 `t23`、`t25`、`t26`）、`t35`、`t36`、`t38`–`t40`、`t41a/b`、`t43` | 在 $\mathbb{Z}$ 上算，用到整数构造的等价类 |
| `+Classical.choice` | 6 | `t40_prime`、`t42`、`t44`、`t47c`、`t50_suff`、`t50_iff` | **从「有」里取出一个具体对象** |

分界线只有一条：**证明中途有没有"从 $\exists$ 里挑一个出来继续用"**。

- 只在结论位置写 $\exists$（如 `t47a` 直接给 $\langle0,72\rangle$）——不取，零公理。
- 把 $\exists$ 当假设消掉（`obtain ⟨N, h⟩ := h`，对象已经给了）——不取，仍留在 `propext` 档。`t50` 正是这一档：它证的是 $\exists N\ldots \to a\equiv b$，全程没挑任何东西。
- 需要从"非 $A$"推出"存在 $B$"再取出来用——取，进 choice 档。`t42`（非素数 ⟹ 有因子）、`t40_prime`（整除素数幂 ⟹ 因子结构）、`t50_suff`（Bool 断言 ⟹ 见证）都是这一类。

**choice 档现在只剩一种来源：产出见证。** `t42`、`t40_prime`、`t50_suff`、`t50_iff`，以及继承 `t40_prime` 的 `t44`、产出反例见证的 `t47c`。这是数学上真的"要造一个对象"。

这里记一笔已经被清掉的历史，因为它是这一节的实测骨头，不是回顾性美化。第一版（v1.2.2）里 choice 档是 10 条，多出的四条是 `t23`、`t25`、`t26`、`t35`——四条 $\mathbb{Z}$ 上「$d\mid N \iff N \bmod m$ 取某值」的双向式。当时的归因是"向右走必须把 $d\mid N$ 展开成 $N=dk$ 并取出 $k$，所以本质需要 choice"。这个归因**是错的**。逐组件实测得到的事实是：

- `obtain ⟨c, hc⟩` 从 $\exists$ 里取商 —— 只带 `propext + Quot.sound`，**不吃 choice**；
- `Int.dvd_sub`、`Int.emod_nonneg` —— 都不吃 choice；
- `omega`（含对 `Int` 余数界的内部建模）—— **不吃 choice**；
- `Int.emod_lt_of_pos` 这一条库引理 —— **单条就带 `Classical.choice`**。

所以 choice 不是"整除展开"的本质代价，是**某一条具体库引理**的代价。把 `Int.emod_lt_of_pos` 换成 `omega` 自己从 $\mathbb{Z}$ 余数语义里推界，四条就整体降档：

> 六条 `omega` 的界推理全部由内核自己完成，证明从 `by omega` 一键改成"展开 `Int.emod_def` → `Int.dvd_sub` 相减 → `omega` 收余数范围"，`t23`/`t25`/`t26`/`t35` 的公理由 `[propext, Classical.choice, Quot.sound]` 降为 `[propext, Quot.sound]`，审计 64/64 命中不变。

它们降不到纯 `propext`，原因不是证明写得不够干净，而是**陈述本身在 $\mathbb{Z}$ 上**：`Int` 是 `Nat × Nat` 的商类型，任何 $\mathbb{Z}$ 上的定理至少带 `Quot.sound`。这是陈述域的边界，不是证明的缺陷。要降到纯 `propext` 只能把陈述改写到 $\mathbb{N}$ 上，那就换了命题。

这条经验的可迁移形式：**"某档定理注定吃某个公理"这种判断，必须逐引理实测，不能从语义直觉推。** 语义上 `Int.emod_lt_of_pos` 只是"余数小于除数"，看着人畜无害；实测它带 choice。语义上 `obtain` 明摆着"取对象"；实测它不带 choice。两者都与直觉相反。

**一处反直觉，必须写在明面上：零公理档不是最强，是最弱。** 那三条只断言"存在一个具体反例"，信息量最小；它们只是机器最容易核，不是数学上最硬。`t50` 只用 `propext`，却覆盖全部 $(a,b)\in[0,36)\times[0,48)$；`t48_neg` 零公理，只咬住 $(0,48)$ 一个点。所以这四档排的是**取对象的能力**，不是证明的质量。

三条禁令：

1. **不能把四档当强度评分相加。** $3+27+28+6=64$ 是计数，不是"平均强度"。choice 不是缺陷，是"要产出对象"的必要代价——不用 choice 就只能交出具体见证，那就退回零公理档的信息量。
2. **不能说"零公理那三条最干净所以最可信"。** 它们的可信度来自"内核归约"，不来自"公理少"。`t50_suff` 吃 choice，却核了 1728 个 $(\alpha,\beta)$ 的全覆盖，覆盖面比那三条大三个数量级。
3. **不能把 choice 档整块说成"非构造"。** 现在它只剩六条，全部是产出见证，但"见证"的外延差得远：`t42` 取因子结构、`t50_suff` 从 1728 对枚举里抽一个 $N$、`t47c` 取一个反例数对——三种构造性含义不能打包。另外，**不能把"降不到纯 `propext`"当成证明质量差的证据**：那四条停在 `Quot` 档的原因是陈述在 $\mathbb{Z}$ 上，与证明水平无关。

> 本节的取数脚本：`lean/axiom_tiers.py` 按档分组打印 64 个定理名；`lean/selfcheck_axioms.py` 是带 assert 与退出码的**门禁**，断言四档规模精确为 3 / 27 / 28 / 6、choice 档精确等于六条白名单、`t23`/`t25`/`t26`/`t35` 不得回退到 choice 档。改任何一条定理都要跑它——公理档漂移时 Lean 不会报错，定理照样成立，只有读表才发现。

## 2.7 过程层：动态 B 搜索区间（D1–D3）与 A 侧实例化

2.5 分的是「数字归哪层」，2.6 分的是「证明多硬」，这一节补第三件事：**算法过程本身**。前两节钉住的全是静态判据与代价闭式——轨道存在性、$\sigma$ 闭式、复杂度夹定；「双向夹击 + 逐步收缩」是过程的属性，静态判据里没有它的位置，所以在三库之外单开一层 `lean/DynamicB.lean`（namespace `LaoChenDyn`，**17 条 `theorem` + 9 个 `def`、0 `sorry`、0 自定义公理**）。

模型只有两个动作。活区间 `Live = [lo, hi]`（`lo > hi` 即空）；反向试除失败一步剥上端（`hi := hi − d`），正向平方差失败一步剥下端（`lo := lo + d`）。整个形式化的支点是一句话：**fwd 只动 `lo`、rev 只动 `hi`，两者互不干扰**——于是任意交错次序的整段运行只取决于两方向的步长总和（`run_lo`、`run_hi` 两条），"逐步传递测试点仍在区间内"这类依赖型递归被整体消掉，剩下的是两次算术。

| 编号 | Lean 名 | 陈述 | 前提 |
| --- | --- | --- | --- |
| D1 | `lo_mono` / `hi_mono` | `lo` 单调不减、`hi` 单调不增 | **无** |
| D1 | `lo_mono_step` / `hi_mono_step` | 单步必然朝内收、不回退 | **无** |
| D2 | `run_mem` | 真解 $B^{*}$ 跑完全部失败步后仍在 $[lo,hi]$ 内 | `lo+F ≤ B*`、`B*+R ≤ hi`（聚合形式） |
| D2 | `not_empty_of_mem` | 只要 $B^{*}$ 还在，区间就不可能被跑空 | 同上 |
| D3 | `size_run` | 宽度 $=$ 初始宽度 $-(F+R)$，是等式不是估计 | 上端剥离不越界 |
| D3 | `failures_bound` | 等步长 $s$ 下 $n\cdot s+1\le W_0$ | 同上 |
| 接口 | `b_anti` | $u_1<u_2\Rightarrow b_2<b_1$（乘法形式，避开除法） | $u\le v$ |

三条边界，写死在这里：

1. **`hF` / `hR` 是假设接收，不是自然律。** "为什么剥离不越过 $B^{*}$"由轨道定理承担：因子对与 $b$ 严格反序，$p$ 越大 $b$ 越小，故反向剥离只排除 $p<p_{\min}$、正向只排除 $p>p_{\min}$。`b_anti` 就是这个反序的乘法形式，与 `Framework40` 的 `t43` 同源，此处独立复述使本文件自洽。**"逐步 $\Rightarrow$ 聚合"的前缀和引理尚未做**，工程量在 `List` 前缀和，是下一步而不是已完成项。
2. **`b_anti` 必须带 $u\le v$。** 若允许 $u>v$，`Nat` 减法把 $v-u$ 截断成 $0$，$b$ 退化为 $0$，反序就成了假命题——反例 $3\cdot 2=6\cdot 1$，两个 $b$ 都被截断为 $0$，是 $b_2=b_1$ 而非 $b_2<b_1$。算法里因子对恒有序（$p<\sqrt N<q$），故这条假设是实的，不是补丁。
3. **模型不等于 C 控制流。** 本文件的定理说的是"区间账本"：区间怎么收缩、真解为什么不掉出去。它不形式化 `lc_factor.c` 的循环与模闸，也不断言"每次失败恰好剥掉一整段步长"是自然律——那是格点跳步纪律的建模前提。

**公理画像：17 条零 `Classical.choice`。** 3 条零公理（`lo_mono_step`、`hi_mono_step`、`apply_fwd_rev_comm`）、2 条纯 `propext`（`run_hi`、`hi_mono`）、12 条 `propext + Quot.sound`。这一层不产出任何见证，故"干净"是结构性的，不是运气好；这也是它该与 72 条（67 条吃 choice）分开记账、不能混成一个总数的又一理由。

**A 侧不是另写一套，是同一套引理的实例化。** `aLive lo hi` 就是 `a` 域上的闭区间；`a_scan_star_stays` / `a_scan_lo_mono` / `a_scan_steps_bound` 分别是 `run_mem` / `lo_mono` / `failures_bound` 在 `aLive` 上的落地，前提一模一样（`lo+F ≤ a*`、`a*+R ≤ hi`）。另加一条 `apply_fwd_rev_comm`（`fwd` 与 `rev` 交换，**零公理**，`rfl` 即证）：A 通道剥下端、B 通道剥上端，谁先跑、跑几步、怎么交错，账本都一样——这是"两条通道可以并行推进"的形式依据。

**量级层一寸未动，这条必须与 2.5 的三条禁令合读。** `size_run` + `failures_bound` 只给常数层：步数 $=W_0/(6p)$，而 $W_0\approx(N-25)/10$，故步数 $\approx (N-25)/(60p)$——量级仍是 $\Theta(N/p)\subset$ 最坏的 $\Theta(N)$；$\sigma(N)=(N/u^{*}-u^{*})/2$ 一字未改。**双端夹击减少的不是"要排除的格点总数"**：真解在区间内部，除它以外的每一格终究都要被排除，实测总剥离量 / 初始宽度落在 $99.05\%\sim99.9996\%$（`verify_dynamicb.py`，300 例）。它减少的是"每排除一格要花一次试除"——每步走 $6p$ 格，试除次数因而除以 $6p$。这是常数层收益，说成"量级追上了"就是禁令 2 的重犯。

**可证的那部分，恰好是"收缩"和"不漏解"这两条。** D1 无条件成立（不需要"该侧无因子"这类语义前提）；D2 把"真解始终不掉出区间"从经验变成命题。所以"动态 B 搜索"的地位不是"一个更快的启发式"，而是**一类可证的算法性质**：快慢的部分（常数 $6p$）是账算出来的，不错的部（单调 + 完备）是证出来的。

这份文件**不入 `lake` 库**，与 `Framework40.lean` 同一处置法：由 `lake env lean DynamicB.lean` 单独门禁 + `AuditD.lean`（全文拼接 + 17 条 `#print axioms`）复核。理由与 2.5 的"三套分记"直接相关——进了库，`lake build` 的 4160 jobs 会变，README 里所有构建数字与条数口径都要跟着改，而这一层的价值不靠"进库"体现。

## 2.8 指纹锁层：A 轨与 B 轨的互推（`OrbitLock.lean`）

2.7 管「区间怎么收缩」，这一节管「两条轨道怎么对上」。**这里的"指纹"指单模剩余**（$\bmod3,4,6,12,24$），是两条轨道之间的接口锁；与 §2.5 记录的六模指纹（$\{6,8,12,24,36,48\}$ 覆盖数表）不是同一张表，别混读。**B 轨**是 $b\equiv0\pmod3$ 且 $b$ 奇，即 $b=6m+3=3(2k+1)$；**A 轨**是 $a\equiv\pm1\pmod3$，即 $a=3k+1$ 或 $3k+2$。两条轨道由同一条恒等式 $a^{2}=N+b^{2}$ 连着，所以它们不是两套独立判据，是**一对应**。这层落成 `lean/OrbitLock.lean`（namespace `LaoChenLock`，**33 条 `theorem`、0 `lemma`、0 `def`、0 `sorry`、0 自定义公理**）。

七把锁：

| # | Lean 名 | 陈述 | 备注 |
| --- | --- | --- | --- |
| 1 | `b6_imp_a3ne` | $N\not\equiv0\ (3)$、$b\equiv3\ (6)$ ⟹ $a\not\equiv0\ (3)$ | 前提**不可省**，见下 |
| 2 | `a3ne_even_imp_b6` | $N\equiv1\ (3)$、$N$ 奇、$a$ 偶、$a\not\equiv0\ (3)$ ⟹ $b\equiv3\ (6)$ | A 轨反过来锁 B 轨 |
| 3 | `a3zero_imp_b3ne` | $N\equiv2\ (3)$、$a\equiv0\ (3)$ ⟹ $b\not\equiv0\ (3)$ | 这一支 B 轨**报废** |
| 4 | `b6_iff_a_even` | $N$ 奇、$b\equiv0\ (3)$ ⟹ $(b\equiv3\ (6)\iff a$ 偶$)$ | 6k+3 与 6k 由奇偶分档 |
| 5 | `n_mod4_of_a_even` / `n_mod4_of_a_odd` | $a$ 偶 ⟹ $N\equiv3\ (4)$；$a$ 奇 ⟹ $N\equiv1\ (4)$ | 费马必要条件的内生版 |
| 6 | `n_mod12_of_a_even` / `n_mod12_of_a_odd` | $a$ 偶、$a\not\equiv0\ (3)$、$b\equiv3\ (6)$ ⟹ $N\equiv7\ (12)$；$a$ 奇、$a\not\equiv0\ (3)$、$b\equiv0\ (6)$ ⟹ $N\equiv1\ (12)$ | 模 12 平方表直算，见下 |
| 7 | `sq_mod_24_of_*`（6 条）+ `six_dvd_mod_twelve` + `n_mod24_of_a_*`（4 条）+ 两条收口 | 见 §2.8.1 的模 24 表 | 模 24 平方表 + $N$ 的 24 档 + 「模 6 不够用」的证明与完备性 |

**一处必须纠的前提（用户原表述没写）。** 锁 1 不能只说「$b\equiv3\ (6)$ ⟹ $a\not\equiv0\ (3)$」，必须带 $3\nmid N$：若 $3\mid N$，$b\equiv0\ (3)$ 只给出 $a^{2}\equiv0\ (3)$，此时 $a\equiv0\ (3)$ 完全合法。反例不是构造出来的怪例，是内核能直接验的一条：$a=6,\ b=3,\ N=27$，$6^{2}-3^{2}=27$，$b\equiv3\ (6)$、$3\mid27$、$a\equiv0\ (3)$。所以**「$3\mid N$ 时 B 轨不锁 A 轨」**，这是锁的边界，不是笔误。

**mod 12 是直算的，不是凑出来的（锁 6）。** 两条定理的算法就是模 12 平方表：$a$ 偶且 $3\nmid a\Rightarrow a^{2}\equiv4$、$b\equiv3\ (6)\Rightarrow b^{2}\equiv9$，故 $N=a^{2}-b^{2}\equiv4-9\equiv7$；$a$ 奇且 $3\nmid a\Rightarrow a^{2}\equiv1$、$b\equiv0\ (6)\Rightarrow b^{2}\equiv0$，故 $N\equiv1$。注意这两条**不需要 $N$ 奇的假设**——奇偶档是从 $a,b$ 的档推出来的，不是喂进去的。

但这两条只覆盖 $3\nmid N$ 的两支。按 $N\bmod12$ 分四支实测（3003 例，违例 0）：

| $N\bmod12$ | $a$ 的奇偶 | $b$ 的档（实测） | 支线 | Lean |
| --- | --- | --- | --- | --- |
| 7（720 例） | 偶 | 恒 $b\equiv3\ (6)$ | $3\nmid N$，B 轨在跑 | 锁 6 定理 |
| 1（763 例） | 奇 | 恒 $b\equiv0\ (6)$ | $3\nmid N$ | 锁 6 定理 |
| 3（37 例） | 偶 | $b$ 奇，$b\bmod6\in\{1,5\}$ | $3\mid N$，锁 1 前提失效区 | 只实测 |
| 9（40 例） | 奇 | $b$ 偶，$b\bmod6\in\{0,2,4\}$ | $3\mid N$，锁 1 前提失效区 | 只实测 |

后两行不是例外，是**同一条边界**的另一种说法：$N\equiv3,9\ (12)$ 必然 $3\mid N$（77 例全中），正是锁 1 的前提失效区——所以"$N\bmod12$ 定档"与"$3\mid N$ 时 B 轨不锁 A 轨"是同一件事的两种表述。这两支里 $b$ 的 6 档**连 3 都取不到**（$N\equiv3$ 时 $b$ 奇、$N\equiv9$ 时 $b$ 偶），B 轨根本不在场，所以不做成锁，只留实测。

四支都锁不住的是：$a$ 落在 $3k+1$ 还是 $3k+2$——那要 $a\bmod6$，$N$ 的模给不了。所以口径是：**$N\bmod12$ 锁 $a$ 的奇偶分档，在 $3\nmid N$ 时顺带锁 $b$ 的 6 档，但不锁 A 轨的两条子通道**。

#### 2.8.1 模 24：把"奇偶分档"再切一刀（锁 7，十三条）

模 12 只能定奇偶，模 24 能定到具体剩余类。十三条分四组：六条平方表、一条碎裂引理、四条 $N$ 档、两条收口。

| 类 | Lean 名 | 陈述 |
| --- | --- | --- |
| 平方 | `sq_mod_24_of_mod_six_three` | $b\equiv3\ (6)$ ⟹ $b^{2}\equiv9\ (24)$ |
| 平方 | `sq_mod_24_of_odd_ne` | $a$ 奇、$a\not\equiv0\ (3)$ ⟹ $a^{2}\equiv1\ (24)$ |
| 平方 | `sq_mod_24_of_four_ne` | $a\equiv0\ (4)$、$a\not\equiv0\ (3)$ ⟹ $a^{2}\equiv16\ (24)$ |
| 平方 | `sq_mod_24_of_two_ne` | $a\equiv2\ (4)$、$a\not\equiv0\ (3)$ ⟹ $a^{2}\equiv4\ (24)$ |
| 平方 | `sq_mod_24_of_b12_zero` | $b\equiv0\ (12)$ ⟹ $b^{2}\equiv0\ (24)$ |
| 平方 | `sq_mod_24_of_b12_six` | $b\equiv6\ (12)$ ⟹ $b^{2}\equiv12\ (24)$ |
| 碎裂 | `six_dvd_mod_twelve` | $b\equiv0\ (6)$ ⟹ $b\equiv0$ 或 $6\ (12)$——**模 6 不够用的算术根源** |
| $N$ 档 | `n_mod24_of_a_even_four` | $a$ 偶、$a\equiv0\ (4)$、$a\not\equiv0\ (3)$、$b\equiv3\ (6)$ ⟹ $N\equiv7\ (24)$ |
| $N$ 档 | `n_mod24_of_a_even_two` | $a$ 偶、$a\equiv2\ (4)$、$a\not\equiv0\ (3)$、$b\equiv3\ (6)$ ⟹ $N\equiv19\ (24)$ |
| $N$ 档 | `n_mod24_of_a_odd_zero` | $a$ 奇、$a\not\equiv0\ (3)$、$b\equiv0\ (12)$ ⟹ $N\equiv1\ (24)$ |
| $N$ 档 | `n_mod24_of_a_odd_six` | $a$ 奇、$a\not\equiv0\ (3)$、$b\equiv6\ (12)$ ⟹ $N\equiv13\ (24)$ |
| 收口 | `n_mod24_not_determined_by_b6` | 反例对：$b\bmod6$ 与 $N\bmod12$ 全同，$N\bmod24$ 仍不同 |
| 收口 | `n_mod24_cases` | 完备性：$3\nmid a$、$3\mid b$、$N$ 奇 ⟹ $N\bmod24\in\{1,7,13,19\}$，仅此四值 |

**模 12 的 $b\bmod6$ 在模 24 下不够用，这是新的一层信息，不是换写法。** $b\equiv0\ (6)$ 一条信息，在模 24 下裂成两支：$b\equiv0\ (12)\Rightarrow b^{2}\equiv0$ 与 $b\equiv6\ (12)\Rightarrow b^{2}\equiv12$，于是 $N$ 分成 $1$ 与 $13$。同理偶支的 $a$ 偶在模 24 下按 $a\bmod4$ 裂成 $0/2$，$a^{2}$ 分 $16/4$，$N$ 分 $7/19$。所以：**奇支必须看 $b\bmod12$，偶支必须看 $a\bmod4$**——模 6 的奇偶档到这里刚好用完。

**"不够用"不是嘴上说的，内核里有一条定理钉住它。** `n_mod24_not_determined_by_b6` 给出反例对：

| $N$ | $a$ | $b$ | $b\bmod6$ | $N\bmod12$ | $N\bmod24$ |
| --- | --- | --- | --- | --- | --- |
| 145 | 17 | 12 | 0 | 1 | **1** |
| 85 | 11 | 6 | 0 | 1 | **13** |

两者 $b\bmod6$、$N\bmod12$ 完全相同，$N\bmod24$ 却不同——所以「$b\bmod6$ 定 $N\bmod24$」是**假命题**，必须升到 $b\bmod12$。这条定理**零公理**（全靠闭合数值 `decide`），是全层唯一一条不带任何公理依赖的。实测把 3003 例按 $b\bmod6$ 分组也对得上：$b\bmod6=0$ 的可达 $N\bmod24$ 是 $\{1,9,13\}$（其中 $N\equiv1\ (12)$ 那支裂成 $1$ 与 $13$），$b\bmod6=3$ 的可达集是 $\{7,19\}$——$b\bmod6$ 一条信息永远只给一个 2 元素的候选集，定不到单值。

**四支是闭的，不是"枚举到此为止"。** `n_mod24_cases` 证明：只要 $3\nmid a$、$3\mid b$、$N$ 奇，$N\bmod24$ 只能落在 $\{1,7,13,19\}$；而四条 `n_mod24_of_a_*` 把这四值逐一定档。两半合起来才叫"模 24 层做完了"——**枚举已闭 + 每支已定**。实测 1483 例全部落在这四值内，越界 0。

**下一层（模 48）的摸底已做，规律是"谁不够用"逐层换对象。** 数值上：$a^{2}\bmod48$ 由 $a\bmod24$ **单值**决定（取值 $\{1,4,16,25\}$）；$b^{2}\bmod48$ **不由** $b\bmod12$ 单值决定（有 2 个多值档，须升到 $b\bmod24$）；奇支 $N\bmod48$ 取到 $\{1,7,13,19,25,31,37,43\}$ 八值（即 $N\equiv1\ (6)$ 在模 48 的八档）。所以下一层的方向是**把 $b$ 的模升到 24、$a$ 的模只需 24**——模 6→12→24 之间不是简单翻倍，被替换的永远是被判对象的模，不是模数本身。本轮只把这组数字记进脚本输出，不进 Lean。（2027-01-01 更新：该层已开工并落库 18 条，见下 §2.8.2；上面这段摸底原文保留不改。）

**一个静态收益：$N\bmod24$ 直接给出候选 $a$ 的剩余类，不必再走 $a\bmod6$ 的两次判断。** $N\equiv7\ (24)\Rightarrow a\equiv0\ (4)$ 且 $b\equiv3\ (6)$；$N\equiv19\ (24)\Rightarrow a\equiv2\ (4)$；$N\equiv1,13\ (24)\Rightarrow a$ 奇，且 $b\bmod12$ 定 $N$ 是哪一支。这相当于把入口闸从"$N\bmod12$ + $a$ 奇偶"细化到"$N\bmod24$ 一步定档"，扫描时可少一次奇偶分支——**但这是常数层的省，量级层（最坏 $\Theta(N)$）不动**，与 §3 的口径一致。

**公理画像与一条必须更正的界线：33 条里 11 条带 `Classical.choice`。** 四档是：零公理 1（`n_mod24_not_determined_by_b6`）、仅 `propext` 7、`propext + Quot.sound` 14、`+Classical.choice` 11。

之前这里写的"只要碰 `omega` 或 `interval_cases`，choice 就进来"**是错的**，本轮用 `lean/TierProbe.lean` 七条最小探针把它测反了：

| 探针 | 手段 | 实测公理档 |
| --- | --- | --- |
| `omega_value` | `omega` 证唯一值 | `[propext, Quot.sound]` |
| `omega_disj` | `omega` 证析取 | `[propext, Quot.sound]` |
| `interval_cases_only` | `interval_cases` | `+Classical.choice` |
| `decide_numerals` | 闭合数值 `decide` | 零公理 |
| `even_or_odd_lem` | 引 `Nat.even_or_odd` | `+Classical.choice` |
| `two_dvd_mul_succ_pure` | 同上命题，不引它 | `[propext, Quot.sound]` |
| `mod_lt_only` → `sq_mod_three_alt` | `Nat.mod_lt` → `omega` | `+choice` → `[propext, Quot.sound]` |

结论：**choice 不来自 `omega`、也不来自 `norm_num`，而来自 `Nat.mod_lt`、`interval_cases`、`Nat.even_or_odd` 这三类**。锁 7 据此做了三处替换（`two_dvd_mul_succ` 改走纯路线、四条 $N$ 档的 `Nat.mod_lt` + `interval_cases` 改 `omega`、碎裂引理直接 `omega`），十三条全部脱离 choice；全层非 choice 档由 10 条升到 22 条。仍带 choice 的 11 条**全部集中在锁 1–6**（`sq_mod_two`、`sq_mod_four_of_odd`、`mod_six_zero_or_three`、`mod_six_three_iff_odd`、`parity_ne`、`b6_iff_a_even`、`n_mod4_of_a_even`、`n_mod4_of_a_odd`、`a3ne_even_imp_b6`、`n_mod12_of_a_even`、`n_mod12_of_a_odd`），它们的共同点是**要算 $a^{2}\bmod 4/6/12$ 这类非线性余数**，只能靠 `interval_cases` 逐格代入；下一步的降档要在那里做代数化，不在锁 7。**条数与强度档分开记：33 条不是 33 条都同档。**

**数值门禁：3003 例，七把锁全 PASS、反常 0。** `verify_orbitlock.py 400` 在 $p\le q\le 400$ 的全部奇素数对上跑：费马量自证（$a^{2}-b^{2}=N$、$a-b=p$、$a+b=q$）→ 各锁按前提成立的实例逐条核对（锁 1 720 例、锁 2 720 例、锁 3 1443 例、锁 4 1484 例、锁 5-偶 1480 例、锁 5-奇 1523 例），再跑锁 6 的 mod 12 四支（763 / 37 / 720 / 40 例，违例 0）——其中 7 与 1 两支现在核对的是定理的实例，3 与 9 两支仍只是边界实测。锁 7 的八条另按前提命中逐条核对（720 / 802 / 381 / 376 例与 359 / 361 / 408 / 355 例，违例 0），收口两块同批跑：反例对 $(145,17,12)/(85,11,6)$ 成立、$b\bmod6=0$ 且 $N\equiv1\ (12)$ 的实例 $N\bmod24$ 确实取到 $\{1,13\}$、完备性 1483 例全部落在 $\{1,7,13,19\}$。同一脚本还顺手给出无前提版锁 1 的最小反例 $(6,3,27)$，与上面的边界声明互为印证。

口径上分清楚：**七把锁全部是 Lean 定理（33 条，含 1 条整除辅助 `two_dvd_mul_succ`），脚本里的"锁 6 / 锁 7 / 收口"块核的全是定理实例**；只有 mod 12 的 3 / 9 两支按实测记，不冒充定理。

### 2.8.2 锁 8：模 48 层（33 条，even + odd 两支皆闭，零 choice）

模 48 层的结构在数值上先被钉死（`probe_mod48.py`，3003 例、违例 0），再照此写进 Lean，文件 `lean/Orbit48.lean`（namespace `LaoChen48`，**33 条**：even 支 18 + odd 支 15）与审计 `lean/Audit48.lean`（33 行，`lean/audit48_output.txt`）。

**平方表两条 + 四条**：$a\bmod4=0$ 且 $3\nmid a\Rightarrow a^{2}\equiv16\ (48)$；$a\bmod4=2$ 且 $3\nmid a\Rightarrow a^{2}\equiv4\ (48)$。$b$ 侧必须升到 $b\bmod24$：$3\to9$、$9\to33$、$15\to33$、$21\to9$（四条）。$a$ 侧在 even 支只要 $a\bmod4$——**比模 24 层不变**；被抬模的是 $b$。

**$N$ 档八格（八条，全实现、无空格）**：`n_mod48_of_a_even_{four,two}_{three,nine,fifteen,twentyone}`。

| $a\bmod4$ | $b\bmod24$ | $N\bmod48$ | 实例数 |
| --- | --- | --- | --- |
| 0 | 3 | 7 | 90 |
| 0 | 9 | 31 | 94 |
| 0 | 15 | 31 | 87 |
| 0 | 21 | 7 | 88 |
| 2 | 3 | 43 | 99 |
| 2 | 9 | 19 | 87 |
| 2 | 15 | 19 | 98 |
| 2 | 21 | 43 | 77 |

**层间不足换对象：这一层不够用的是 $b\bmod12$。** 上一层（模 24）证的是「$b\bmod6$ 定不了 $N\bmod24$」，这一层同构地证「$b\bmod12$ 定不了 $N\bmod48$」——`n_mod48_not_determined_by_b12` 用反例对 $7=4^{2}-3^{2}$（$b\bmod12=3$，$b\bmod24=3$，$N\bmod48=7$）与 $175=20^{2}-15^{2}$（$b\bmod12=3$，$b\bmod24=15$，$N\bmod48=31$），$a\bmod4$ 同为 0。这条**零公理**（全靠闭合数值 `decide`），也是全层唯一一条不带任何公理依赖的。实测把 720 例按 $(a\bmod4,b\bmod12)$ 分组，四个组全部一分为二（$\{7,31\}$ 与 $\{19,43\}$ 各两处）——$b\bmod12$ 一条信息永远只给 2 元素候选集。**所以每往上一层，被判对象的模就抬一档：模 6 → 12 → 24；模数本身不负责这件事。**

**闭支：even 支 $N\bmod48$ 只取 $\{7,19,31,43\}$**（`n_mod48_cases_even`，前提 $a$ 偶、$3\nmid a$、$b\bmod6=3$）。实测 720 例全落在这四值内，越界 0；分布 178 / 185 / 181 / 176，近乎四分。

**公理画像：33 条 = 零公理 1 / 仅 `propext` 1 / `propext + Quot.sound` 31 / `+Classical.choice` 0。** 全层零 choice，比锁 7（13 条脱离、11 条仍带）更干净。归因不是猜的：新开 `lean/Probe48.lean`、`lean/Probe48b.lean` 两组共九条最小探针（`lean/probe48_output.txt`、`lean/probe48b_output.txt`），实测——

| 探针 | 手段 | 实测公理档 |
| --- | --- | --- |
| `dvd_only` | `Nat.dvd_of_mod_eq_zero` | `[propext]` |
| `divaddmod_only` | `Nat.div_add_mod` | `[propext]` |
| `obtain_dvd` | 用上式造 $4\mid a$ 见证 | `[propext]` |
| `mulmod_only` | `Nat.mul_mod` | `[propext]` |
| `omega_shift` / `obtain_two` | `omega` 处理 $(a-2)\bmod4=0$ | `[propext, Quot.sound]` |
| `divmod_exist` | `div_add_mod` + `omega` 抽 $3c+1$ | `[propext, Quot.sound]` |
| **`nlinarith_only` / `nlinarith_two`** | **`nlinarith`** | **`+Classical.choice`** |

第一版这两条 $a$ 平方定理原本用 `nlinarith` 收尾，18 条里 11 条带 choice；换成纯 `ring`（`16*(k*k) = 16+48*c` 两步 + `Nat.add_mul_mod_self_left`）后，choice 在全层消失。**这修正了 §2.8 那条归因的边界：choice 的来源名单除 `Nat.mod_lt`、`interval_cases`、`Nat.even_or_odd` 之外，还要加 `nlinarith`；而 `Nat.mul_mod`、`Nat.div_add_mod`、`Nat.dvd_of_mod_eq_zero`、`omega` 都不带。** 这条要写进 CHARTER 的档位表，不能只写在 README。

**odd 支（本轮补齐，15 条）：$a$ 奇、$3\nmid a$、$b\bmod12\in\{0,6\}$。** $a$ 侧这一支要看 $a\bmod8$：$1\to1$、$3\to25$、$5\to25$、$7\to1$（四条 `sq_mod_48_of_odd_{one,three,five,seven}`）；$b$ 侧只要 $b\bmod12$：$0\to0$、$6\to36$（两条）。八格全实现：

| $a\bmod8$ | $b\bmod12$ | $N\bmod48$ | 实例数 |
| --- | --- | --- | --- |
| 1 | 0 | 1 | 96 |
| 1 | 6 | 13 | 96 |
| 3 | 0 | 25 | 103 |
| 3 | 6 | 37 | 80 |
| 5 | 0 | 25 | 102 |
| 5 | 6 | 37 | 94 |
| 7 | 0 | 1 | 107 |
| 7 | 6 | 13 | 85 |

闭支 `n_mod48_cases_odd`：$N\bmod48$ 只取 $\{1,13,25,37\}$；实测 763 例越界 0，分布 203 / 181 / 205 / 174。**odd 支的平方表不靠枚举、也不靠 `nlinarith`**：$a\bmod8=3$ 时 $k(4k+3)=k^{2}+3(k^{2}+k)$，故 $u\bmod3=(k^{2})\bmod3=1$（直接引 `sq_mod_three_of_ne`）；$a\bmod8=5$ 时 $k(4k+5)=k(k+2)+3(k^{2}+k)$，$3\nmid a$ 逼出 $k\bmod3\in\{0,1\}$，于是 $3\mid k(k+2)$——两条都只走 `Nat.add_mul_mod_self_left` 与整除，仍是 `propext + Quot.sound` 档。

**至此模 48 层两支都已闭（even 18 + odd 15 = 33 条），不是半层。**（上一版这里写的是"odd 支只到数值"，本轮已补，原文保留见 `SELFCHECK_LOG` 增补之五第 4 条。）

**数值门禁**：`verify_mod48.py 400`（输出 `verify_mod48_output.txt`）——even 支 720 例 + odd 支 763 例，平方表与八格失败 0、两支完备性越界 0、$b\bmod12$ 多值档 4 个、反例对内核复核成立，总判定 PASS、exit 0。同批附 `probe_mod48.py`（模 48 结构摸底，3003 例）。

**口径**：模 48 层给的是**常数层**收益——$N\bmod48$ 一步把候选 $a$ 收窄到八分之一档，扫描时省的是判定次数与试除步数；**量级层（最坏 $\Theta(N)$）一点不动**，与 §3 一致。



### 2.9 阶/周期导引：模 48 的平方周期（`Order.lean`，18 条，零 choice）

锁 8 给的是**静态**的八格表（哪一格配哪个 $N\bmod48$）；本节给这些格**怎么循环**——同一张表，从"落在哪一格"变成"隔几步回到同一格"。落下的是可证的量：**平方周期**。

**为什么不用乘法阶 $\mathrm{ord}$。** $a$ 偶时 $\gcd(a,48)\ne1$，$a$ 不是 $\ZMod{48}$ 的单位，$\mathrm{ord}$ 根本不存在；而偶支恰是 B 轨主支（$b$ 奇、$b\equiv3\ (6)$）。所以本节用的量必须**对所有 $a$ 都有定义**：

$$k\ \text{是模}\ m\ \text{的平方周期}\iff k>0\ \text{且}\ \forall a,\ (a+k)^{2}\equiv a^{2}\ (\bmod m).$$

它是 $\mathrm{ord}$ 的可退化版本：不要求 $a^{k}\equiv1$，只要求平方复现。$a$ 可逆时二者相容，$a$ 不可逆时只剩它。

| 性质 | Lean 名 | 陈述 | 档 |
| --- | --- | --- | --- |
| 定义 | `IsSqPeriod` / `IsSqPeriodOn` | 全支周期 / 分档周期（带谓词 $P$） | def |
| 退路 | `sq_add_self` / `self_is_period` | $m$ 本身永远是周期：$(a+m)^{2}-a^{2}=m(2a+m)$ | propext |
| 全支 | `sq_add_24` / `period_48` | $(a+24)^{2}-a^{2}=48(a+12)$，故 24 是模 48 的周期 | propext |
| 偶支 | `sq_add_12_even` / `period_48_even` | $a$ 偶 $\Rightarrow 24(a+6)$ 是 48 的倍数 $\Rightarrow$ **12** 是偶支周期 | propext |
| 奇支 | `period_48_odd` | 24 在奇支同样成立（而 12 不行，见否证行） | propext |
| 步数 | `two_steps_even` / `four_steps_all` | 步长 6：偶支 2 步复现、全支 4 步复现 | propext |
| 必要性 | `dvd_sq_of_period` | 周期须满足 $48\mid k^{2}$（取 $a=0$ 即得），故 $k$ 有下界 | propext |
| 否证 | `not_period_48_6/4/2_even` | 偶支 $k=6,4,2$ 各有反例（$a=2$） | 零公理 |
| 否证 | `not_period_48_12/8/6_odd` | 奇支 $k=12,8,6$ 各有反例（$a=7$）；**12 这条最要紧：偶支的 12 搬到奇支立刻失效** | 零公理 |
| 陪集 | `sq_neg` / `sq_neg_int` | $(-x)^{2}=x^{2}$：根集以 $\pm a$ 成对，$\{\pm1\}$ 作用 | +Quot |

**最小性只证能证的那半。** $48\mid k^{2}$ 给下界（必要条件），"$k<12$ 都不行"由六个具体反例否掉（`decide` 收尾、零公理）；**一般最小性定理没做**，不假装 $\mathrm{argmin}$。这与 §3 的分级一致：能证的证，不能证的标出来。

**数值读数**（`verify_order.py 400` → `verify_order_output.txt`，2926 例、$3\nmid N$、费马量自证失败 0，总判定 PASS、exit 0）：

| 量 | 偶支（1443 例） | 奇支（1483 例） |
| --- | --- | --- |
| 支级周期（对该类所有 $a$ 成立的最小 $k$） | **12** | **24** |
| 步长 6 的复现步数 $L=k/\gcd(k,6)$ | **2 步** | **4 步** |
| 折叠比（走满一圈 $48/6=8$ 步 $\div L$） | 4.0 | 2.0 |
| 个别周期分布（每个具体 $a$ 自己的最小 $k$） | $k{=}4$：23.6%、$k{=}8$：26.3%、$k{=}12$：50.1% | $k{=}2$：13.4%、$k{=}6$：50.8%、$k{=}10$：11.9%、$k{=}18$：23.9% |
| 根集 $\{r:r^{2}\equiv a^{2}\}$ 的大小 | 4 | 8 |
| 越界（个别周期 $>$ 支级周期） | 0 | 0 |

三件事要记下来：

1. **步长是被算出来的，不是拍的。** 步长 6 与周期 12/24 的最小公倍给出 $L=2$／$4$：偶支两步一复现，奇支四步。这是"周期整除轨道长"的落地形式，也是"步长选择"第一次有了闭式依据。
2. **个别周期普遍更小**（偶支 76% 的例 $k\le8$；奇支 50.8% 的例 $k=6$），说明分档还能往下切——这正是 ③"递归升模边际递减"的天然入口，不必另开一套理论。**【更正，2027-01-01】** 前半句成立（周期分布确实更细），后半句不成立：个体周期不产生更小的**合法步长**，见本节末「周期层的边界」。原句保留，结论以后者为准。
3. **根集 4／8 与锁 8 的判别量不对称对上了**：偶支看 $a\bmod4$（4 个根），奇支看 $a\bmod8$（8 个根）。周期层与指纹层在这里接上，不再是两张互不相干的表。

**口径**：周期给的是**循环**，不是**缩小**——它不减少候选总数，只把"逐格走"换成"每 $L$ 步一验"，收益仍在常数层；量级层 $\Theta(N)$ 不动。

### 2.9.1 周期层的边界（探针实证，经验层）

平方周期 $k$ 是 $a\bmod12$ 的单值函数（偶支 $0\to12$、$2\to8$、$4\to4$、$6\to12$、$8\to8$、$10\to4$，无多值档），但**不可从 $N$ 预判**——$N\bmod8$ 只定 $a\bmod4$，$a\bmod3$ 未知，$\{4,8\}$、$\{2,10\}$ 两对候选的 $k$ 恰不同。偶支合法步长（6 的倍数且 $a^{2}$ 指纹不变）**恒为 12**，2399 例零合法 6 步，故 $6L$ 的 $L=1$ 档不成立、三档 $k$ 对步长是死量。奇支 6／18 由 $a\bmod4$ 定，任何固定模 $N$ 判据恒失配 $\approx49.2\%$（$m$ 扫至 576）。模 48 闸只约束 $N$ 不约束 $a$，无 $a$ 依赖闸可省。

**结论：周期是描述量，步长在模 48 层不可预判**；周期复用收益在扫描器侧另行量化（读数见下），不进硬定理层。

**周期复用／模闸导引的基准读数（本仓可复跑，B 支合数，同一批 400 例）。** 口径：$N\in[10^{5},10^{6}]$、$N\equiv1\ (6)$ 且为合数，种子 20270101，同一批 400 例；"候选点"指导引前、后实际进入开方验证的 $t$ 点个数（$b=3t$、$a^{2}=N+9t^{2}$）；"同解"指命中点与基线逐一比对，且命中点经独立核验落在合法残差集内。三行共用同一基线 $1{,}410{,}473$，**分母一致**。

| 模数集 | 候选点（基线 $\to$ 导引） | 总降幅 | 单例中位数 | $\sigma$ | 合法残差密度 | 同解 |
| --- | --- | --- | --- | --- | --- | --- |
| $\{5,7,11,13\}$ | $1{,}410{,}473\to164{,}874$ | **88.31%** | 90.05% | 8.36% | 11.14% | 零漏 |
| $\{5,7,11,13,17\}$ | $1{,}410{,}473\to83{,}487$ | 94.08% | 94.72% | 6.40% | 5.83% | 零漏 |
| $\{5,7,11,13,17,19\}$ | $1{,}410{,}473\to42{,}663$ | 96.98% | 97.10% | 5.70% | 3.10% | 零漏 |

分层稳定性（固定 $\{5,7,11,13\}$，800 例批按 $N$ 切三段、每段 266 例）：

| $N$ 段 | 基线 $\to$ 导引 | 总降幅 | 单例中位数 | $\sigma$ |
| --- | --- | --- | --- | --- |
| $10^{5}$–$3\times10^{5}$ | $380{,}092\to45{,}257$ | 88.09% | 89.30% | 7.43% |
| $3\times10^{5}$–$7\times10^{5}$ | $739{,}694\to84{,}143$ | 88.62% | 89.98% | 10.75% |
| $7\times10^{5}$–$10^{6}$ | $1{,}325{,}691\to157{,}991$ | 88.08% | 90.75% | 7.72% |

样本量加倍后的稳健性（$n=800$，同一批）：四模 88.44%、五模 94.16%、六模 97.01%，与 400 例相差 $\le0.15$ pp。

三点读法：

1. **88% 是四模的平台值，不是孤点。** $\{5,7,11,13\}$ 汇总 88.31%、单例中位数 90.05%、$\sigma\,8.36\%$，400 例全同解零漏；三段 88.09%／88.62%／88.08%，跨度 0.5 pp，**降幅不随 $N$ 量级漂移**（原稿写"$88.1\%\pm0.3\%$"，实测三段极差 0.54 pp，改按跨度 0.5 pp 报，不四舍五入压窄）。
2. **加模提升，边际递减。** 四模 88.31% → 五模 94.08%（$+5.77$ pp）→ 六模 96.98%（$+2.90$ pp），合法残差密度 $11.14\%\to5.83\%\to3.10\%$，与 §2.9 探针"递归升模边际递减"同向。三行同批同分母，可直接比。（早先一版六模行基线为 $457{,}010$、属另一批样本，已弃用；同批复算得 $1{,}410{,}473\to42{,}663$、96.98%，与原报 96.91% 差 0.07 pp。）
3. **$\sigma\approx6$–$11\%$ 是单例离散，不是不稳定。** 单例降幅离散来自各 $N$ 的合法残差密度不同（四模时 $p_{10}$ 到 $p_{90}$ 约 80% → 95%）；汇总稳定是因为大样本把离散摊平。因此对外只报"汇总总降幅"，不报"每例都降 88%"。

**口径钉死（对外只用这一版）**：候选点降幅 $\approx88\%$（$\{5,7,11,13\}$ 四模，400 例，B 支合数 $N\in[10^{5},10^{6}]$：汇总 88.31%、单例中位数 90.05%、$\sigma\,8.36\%$、全样本同解零漏）；跨 $N$ 量级稳定（三段 88.08%–88.62%，跨度 0.5 pp）。增模到五个／六个升至 94%／97%，但边际递减。**最坏类仍 $\Theta(N/p_{\min})$，改的是典型实例行走格数。**

**两条不许混的口径**：① 这里的 88% 是**模数集闸筛 + 周期导引**带来的候选点削减，**不是**步长 $6\to12$ 的六倍折叠（后者被本节前半段的探针判死，偶支合法 6 步为 0）；② 它与 `probe_orderstep.py` 的探针读数**量不同**（一个是削减比，一个是步长/可预判性），并列呈现、不互相替代。

复跑：`python probe_orderstep.py`（输出 `probe_orderstep_output.txt`）；基准读数复跑 `python order_guide_bench2.py 400`（原始基准，四模／五模两行逐位复现）与 `python verify_periodguide.py 400`（CRT 同批版，含六模行与"CRT 合法集 ≡ 暴力合法集"自检）。这段是**经验层留痕，不是定理**：`Order.lean` 因此一字不动，18 条的零 choice 画像保住——把一条"不可预判"的否证塞进硬层，会把画像搅浑，不值。

---

## 3. 边界自陈（本文先写，不等别人来写）

- **"取等 $\iff N$ 为 $5p$" 不成立。** $125=5^{3}$ 是反例，正确的充要条件是 $u^{*}=5$（定理 4.11）。$125$ 因此不是例外，而是正例：$u^{*}(125)=5$。
- **"最坏 $O(\sqrt N)$" 不成立。** 真值 $\Theta(N/p_{\min})$，最坏 $\Theta(N)$；在 $\Theta$ 类别上比 Lehman、Hart 的 $O(N^{1/3})$ 慢一个 $N^{2/3}$ 量级。判据强度是用扫描代价换的，本文把两者分别定成定理。
- **$\sigma$ 的分布未证。** "$\sigma$ 在给定集合上取多大"是因子分布问题，本文只给 T28/T29 的机器读数（$\sup\sigma/N=9996/99985$，$62.02\%$ 样本 $\sigma>\sqrt N$），不当定理。
- **命题 8.6 未形式化。** 素数模密度闭式 $|B_{p}(N)|=(p-1+t)/2$ 只给正文初等字符和推导 + T20 数值支撑；Lean 侧只做了 $p=3,5,7,11$ 四张具体表。
- **奇次幂只证"能命中"，不证"首中"。** 引理 4.14（`odd_power_one_step`）是充分方向：这一步由因子对 $\{p,p^{2k}\}$ 写出，$k\ge2$ 时它离均衡最远、并非首中（$7^{5}$：本步第 1075，首中第 67）。首中闭式 $u^{*}(p^{2k+1})=p^{k}$、$\sigma=p^{k}(p-1)/2$ 是手证（命题 4.14.1）、T34 数值一致，**未形式化**，不进定理表。
- **论文原始式 (3.1) 是假的。** $\varepsilon=+1$ 时取 $n\ge1$ 把 $b=0$ 剔除，$N=p^{2}$ 全被误判为素数：$5\sim10^{5}$ 内 63 个反例（最小 25、49、121、169、289、361）；§5 伪代码从 $b=3$ 起扫，$N\le30000$ 误判 38 个。改为单条同余式后误判 0。

---

## 4. 文件清单

| 文件 | 说明 |
| --- | --- |
| `老陈模幂轨道定理_形式化证明.pdf` | 交付主文档，19 页：T1–T50 定理链 + 逐条机器核验表 + §9 公理梯度 + §10 边界声明 + §11 已知未证卡点 + 附录 A（`DynamicB` 17 条，D1 单调 / D2 不漏解 / D3 终止 + A 侧实例化）/ 附录 B（锁 1–8 共 66 条，含模 12/24/48 三张表与公理归因）/ 附录 C（`Order` 18 条，模 48 平方周期 24/12、步长 2/4 步、陪集）/ 附录 D（七套条数口径，禁相加）；源自 `texbuild/laochen_t40.tex` |
| `老陈模幂轨道定理_形式化证明_原32页版.pdf` | 32 页旧版存档（§8.8 方法关系 + §9 LaTeX 定稿 ①–⑫），不再更新 |
| `老陈模幂轨道定理_形式化证明.html` | 32 页旧版的自包含源（A4 打印 CSS + MathJax tex-svg） |
| `LaoChenOrbit_mathlib.lean` | Lean 4 源文件副本，64 theorem / 8 lemma / 12 def / 1,539 行 / 75,073 字节 |
| `LaoChenOrbit.lean` | 无 Mathlib 依赖的核心库版（第一轮产物，5,603 字节） |
| `lean/` | **可复现工程**（三库）：`LaoChenOrbit.lean` + `Framework.lean` + `Ledger.lean` + `lakefile.toml` + `lean-toolchain`（v4.36.0）+ `lake-manifest.json`；把 Mathlib 放到仓库根即可 `lake build`（见 `lean/README.md`） |
| `lean/Check.lean` | 公理核验脚本：38 条 `#print axioms` + 15 条 `#eval`（通道判别、指纹模 144、三通道序列、区间计数、指纹分层 24/48/144） |
| `lean/axiom_audit.txt` | 38 条公理依赖逐条记录 + 四个源文件 SHA-256 + 复跑命令 |
| `lean/CHARTER_MAPPING.md` | 框架九节每条陈述 ↔ 每条 Lean 声明的逐条对照，含历次修订与命名决策 |
| `lean/DynamicB.lean` / `lean/AuditD.lean` / `lean/auditD_output.txt` | 过程层 D1–D3 + A 域 4 条（17 条）及其实测公理足迹；**零 choice** |
| `lean/OrbitLock.lean` / `lean/AuditL.lean` / `lean/auditL_output.txt` | 指纹层 A/B 互推七把锁（33 条）及其实测公理足迹；零公理 1 / propext 7 / +Quot 14 / +choice 11 |
| `lean/TierProbe.lean` / `lean/tier_probe_output.txt` | 公理档归因探针（7 条）：测出 choice 来自 `Nat.mod_lt` / `interval_cases` / `Nat.even_or_odd`，不来自 `omega` / `norm_num` |
| `lean/Orbit48.lean` / `lean/Audit48.lean` / `lean/audit48_output.txt` | 锁 8 模 48 层（33 条 = even 支 18 + odd 支 15）及其实测公理足迹；零公理 1 / propext 1 / +Quot 31 / **+choice 0** |
| `lean/Probe48.lean` / `lean/Probe48b.lean` / `lean/probe48_output.txt` / `lean/probe48b_output.txt` | 锁 8 归因探针（两组共 9 条）：测出 choice 来自 **`nlinarith`**；`Nat.mul_mod` / `Nat.div_add_mod` / `Nat.dvd_of_mod_eq_zero` / `omega` 都不带 |
| `probe_mod48.py` | 模 48 结构摸底（3003 例）：$a^{2}/b^{2}/N$ 各档单值性、多值档计数 |
| `verify_mod48.py` | 锁 8 数值门禁：even 支 720 例 + odd 支 763 例上平方表、$N$ 档八格、两支完备性、$b\bmod12$ 不够用的反例对；出口码 0/1 |
| `verify_orbitlock.py` | A/B 七把锁的数值实例门禁：3003 个半素数逐条核对 + 无前提版锁 1 的最小反例；出口码 0/1 |
| `verify_dynamicb.py` | D1–D3 的数值实例门禁：300 个半素数上逐步断言单调、不漏解、计数界、总剥离账；出口码 0/1 |
| `lean/Order.lean` / `lean/AuditO.lean` / `lean/auditO_output.txt` | 阶/周期导引层（18 条：2 定义 + 16 定理）：模 48 平方周期 24/12、步长 6 下 2/4 步复现、$48\mid k^{2}$ 必要条件、六个否证反例、$\pm$ 陪集；公理足迹 零 6 / propext 10 / +Quot 2 / **choice 0** |
| `verify_order.py` | 周期层数值门禁：2926 例上支级周期、复现步数、个别周期分布、根集大小与 $\pm$ 对称；出口码 0/1 |
| `probe_orderstep.py` / `probe_orderstep_output.txt` | 周期层边界探针：$k$ 按 $a\bmod12$ 单值性、合法步长（6 的倍数）的支级取值、偶支合法 6 步计数、奇支 $N$ 侧预判的模数扫描（$m=8\sim576$ 恒失配） |
| `order_guide_bench.py` / `order_guide_bench2.py` | 周期导引原始基准（用户侧脚本入库）：基线 vs 导引候选点、单例降幅分位、合法残差密度、同解判定；v2 用 $(mods,N\bmod P)$ 缓存合法表 |
| `verify_periodguide.py` / `verify_periodguide_output.txt`（400 例）/ `verify_periodguide_output_n800.txt`（800 例，分层与稳健性用） | 同批复算（CRT 构建合法集，替代 $[0,P)$ 蛮扫）：六模 $P=1{,}616{,}615$ 也可算；自带“CRT 合法集 ≡ 暴力合法集”与“四模／五模两行逐位复现”两项自检 |
| `lc_orbit_verify.py` | T1–T10：轨道判据、计数闭式、伪代码误判复现 |
| `lc_scan_bound.py` | T11–T19：扫描区间上界、开方计价、首中步数精确式 |
| `lc_joint_scan.py` | T20–T23：模 3/5/7/8/11/16 密度与通道数、逐级试除总量 |
| `lc_joint_scan5.py` | T24：加模 13（联合模 24024）精确试除总次数 |
| `lc_joint_split13.py` | T25：模 13 增益分解（$13\mid N$ / $13\nmid N$ 两支） |
| `lc_joint_product.py` | T26/T27：乘积式复算与联合密度下界 |
| `lc_complexity.py` | T28/T29：线性上界、取等点、均衡分支 |
| `lc_t30_equal.py` | T30：取等 $\iff u^{*}=5$ 两方向全量搜索 |
| `lc_t31_125.py` | T31：$N=125$ 逐步核算 + $\{5p\}$ 与取等集的包含/差集 |
| `lc_t32_cubes.py` | T32：$p^{3}$ 族逐个核算 + 取等集完整枚举复核 |
| `lc_t33_cube_identity.py` | T33：立方恒等式 $a^{2}-b^{2}=p^{3}$ 与差式 $(p-5)(p^{2}+5)$ |
| `stat_lean.py` | 72 条按证明手段分类统计（§2 那张表的出处；`decide` 型以"块 ≤25 行且 decide 收口"为判据，避免把定理 4.12 误桶进表型） |
| `lc_joint_curve.py` / `_data.csv` | 图 8.1（五点版） |
| `lc_modulus_scan.py` | 旧口径 M1–M4，仅对照，**不可与新口径混用** |

---

## 5. 复跑

```bash
python lc_orbit_verify.py     # 约 40 秒，T1–T10
python lc_scan_bound.py       # 约 4 秒，T11–T19
python lc_joint_scan.py       # 约 90 秒，T20–T23
python lc_joint_scan5.py      # 秒级，T24
python lc_joint_split13.py    # 约 60 秒，T25
python lc_joint_product.py    # 约 30 秒，T26/T27
python lc_complexity.py       # 约 6 秒，T28/T29
python lc_t30_equal.py        # 约 8 秒，T30
python lc_t31_125.py          # 秒级，T31
python lc_t32_cubes.py        # 约 20 秒，T32
python lc_t33_cube_identity.py # 秒级，T33
python lc_joint_curve.py      # 约 8 秒，出图 8.1
python stat_lean.py           # 秒级，72 条分类
python verify_dynamicb.py 300 # 约 4 秒，D1–D3 在 300 个半素数上的实例门禁（自带输出文件）
python verify_orbitlock.py 400 # 约 1 秒，A/B 七把锁在 3003 个半素数上的门禁 + 锁 1 反例
python probe_mod48.py 400    # 约 1 秒，模 48 结构摸底
python verify_mod48.py 400   # 约 1 秒，锁 8 在 720 例 even 支上的门禁（自带输出文件）
python verify_order.py 400   # 约 2 秒，周期层：2926 例上周期 12/24、步数 2/4、根集 4/8（自带输出文件）
python probe_orderstep.py    # 约 1 秒，周期层边界：合法步长、偶支零合法 6 步、奇支 N 侧预判失配率（自带输出文件）
python order_guide_bench2.py 400  # 约 20 秒，周期导引原始基准：四模/五模两行（六模 P=1.6e6，蛮扫不实用）
python verify_periodguide.py 400  # 约 10 秒，CRT 同批复算：四模/五模逐位吻合 + 六模同批 + CRT≡暴力 自检（自带输出文件）
lake env lean Order.lean     # 约 45 秒（首次含 Mathlib import），周期层内核编译
lake env lean AuditO.lean    # 约 20 秒，18 条 #print axioms 落盘到 auditO_output.txt
```

Lean 侧（工程 `D:\lean\lc_orbit`，同盘依赖 `D:\lean\mathlib4`，v4.36.0 / commit `fc4f59e5`；2026-12-11 整体从系统盘迁出，7.18 GB 逐字节校验一致后删源）：

```bash
cd /d D:\lean\lc_orbit
lake build                        # 2088 jobs，约 20 秒
lake env lean LaoChenOrbit.lean   # 单文件复核，约 30 秒
lake env lean DynamicB.lean       # 过程层 17 条单文件门禁，约 6 秒，0 error 0 warning
lake env lean OrbitLock.lean      # 指纹层 33 条单文件门禁，首次约 260 秒（含 Mathlib import），之后约 20 秒
lake env lean AuditL.lean         # 锁层 33 条 #print axioms，约 18 秒，输出落 auditL_output.txt
lake env lean TierProbe.lean      # 公理档归因探针 7 条，约 12 秒，输出落 tier_probe_output.txt
lake env lean AuditD.lean         # D 层 13 条 #print axioms，约 6 秒，输出落 auditD_output.txt
lake env lean Orbit48.lean        # 锁 8 模 48 第一片 18 条单文件门禁，首次约 3–4 分钟（含 Mathlib import）
lake env lean Audit48.lean        # 锁 8 的 18 条 #print axioms，输出落 audit48_output.txt
lake env lean Probe48.lean        # 归因探针第一组 5 条，输出落 probe48_output.txt
lake env lean Probe48b.lean       # 归因探针第二组 4 条（含 nlinarith），输出落 probe48b_output.txt
```

`DynamicB.lean` 与 `Framework40.lean` 一样**不在 `lake` 的三个 `lean_lib` 内**，故 `lake build` 的 4160 jobs 与三套条数口径都不因新增这一层而变动——这是刻意为之，不是漏配。

---

## 6. Lean 命题清单（64 `theorem` + 8 `lemma` = 72，12 `def`、19 `example`）

**§1 轨道与锁定（5）**：`sq_mod_three`、`orbit_lock`、`diff_sq_to_pair`、`pair_to_diff_sq`、`orbit_decomposition`
**§1.4 修正与判据（2）**：`orbit_zero`、`prime_iff_no_orbit_sol`
**§2 因子对计数（10）**：`mem_FactorPairs`、`card_divisorsAntidiagonal_eq`、`card_lt_eq_card_gt`、`card_antidiag_split`、`card_diag_le_one`、`card_lt_filter_one_lt`、`factorPairs_eq`、`card_factorPairs_aux`、`card_FactorPairs`、`not_prime_iff_exists_sol`
**§3–§4 上界与代价（11）**：`exists_sol_bounded`、`prime_of_no_bounded_sol`、`searchIntervalLength_le`、`searchIntervalLength_le_of_ne_one`、`searchIntervalLength_25`、`exists_scan_hit`、`searchIntervalLengthPos_le`、`zero_channel_is_square`、`sqrt_cost_absorbed`、`total_cost_le`、`sqrt_cost_sharp`
**§4.7 首中精确式（10）**：`b_anti`、`b_le_minFac_bound`、`minFac_sol_attained`、`uMax_spec`、`le_uMax`、`sol_of_pair`、`first_hit_attained`、`first_hit_le`、`first_hit_spec`、`first_hit_le_worst`
**§4.8 复杂度类别与取等（10）**：`uMax_five_mul`、`sigma_five_mul`、`sigma_cost_le_tenth`、`worst_case_linear`、`balanced_sublinear`、`five_mul_sub_iff`、`sigma_eq_iff_umax_five`、`cube_eq_sq_sub_sq`、`uMax_five_classification`、`equal_set_classification`
**§8 模数扩张（15）**：`mem_sqRes`、`orbit_lock_mod`、`OrbitMod_mod`、`card_orbitMod_three`、`card_orbitMod_five`、`channel_five_one`、`card_orbitMod_eight`、`channel_eight`、`card_orbitMod_sixteen`、`card_orbitMod_of_dvd`、`card_orbitMod_seven`、`channel_seven`、`card_orbitMod_eleven`、`channel_eleven`、`channels_mod`
**§8.7 第 46 条（8）**：`add_sq_modEq`、`card_orbitMod_mul`、`density_mul`、`density_pos_of_forall`、`card_orbitMod_24`、`card_orbitMod_168`、`card_orbitMod_1848`、`card_orbitMod_24024`

**定义**：`Orbit`、`NonTrivOrbitSol`、`IsCompositeN`、`FactorPairs`、`searchIntervalLength`、`searchIntervalLengthPos`、`uMax`、`sqRes`、`OrbitMod`、`chEight`、`channels`、`density`。

---

## 7. 关键定理

**定理 4.11（取等充要，Lean 已验证）** 设 $N$ 奇、合数、$N\ge25$，则 $10\sigma(N)=N-25\iff u^{*}(N)=5$。

证明两步代数：取 $u=u^{*}$、$m=N/u$，$N$ 奇故 $u,m$ 皆奇、$m-u$ 偶，$10\sigma=5(m-u)$；于是 $5(m-u)=N-25\iff5um-5u^{2}=uN-25u\iff(5-u)(m+5)=0$，由 $m+5>0$ 得 $u=5$；反向代入。形式化 `sigma_eq_iff_umax_five`（核心引理 `five_mul_sub_iff`）。

**反例辨析：$125=5^{3}$ 取等，但不属 $5p$ 类（T31）** 费马分解自 $a=\lceil\sqrt{125}\rceil=12$ 起跳：

$$12^{2}-125=19,\quad 13^{2}-125=44,\quad 14^{2}-125=71,\quad 15^{2}-125=100=10^{2}.$$

故 $125=15^{2}-10^{2}=(15-10)(15+10)=5\cdot25$，第 4 步即取等，对应 $u^{*}=5$（$\sigma(125)=(25-5)/2=10$，$10\sigma=100=125-25$）。但 $125$ 不属 $5p$ 类：分解为 $5\cdot5^{2}$，$25=5^{2}$ 非素数。于是

$$N\ \text{取等}\ \not\Rightarrow\ N=5p,$$

即"取等 $\iff N$ 为 $5p$"不成立；取等点的正确刻画是**包含**而非等价：

$$\{\,5p:\ p\ \text{素数}\,\}\subsetneqq\{\,N:\ N\ \text{取等}\,\}=\{\,N:\ u^{*}(N)=5\,\},$$

左端无穷故取等点无穷多，$125=5^{3}$ 位于差集之中（样本内 2,260 个 $5p$、2,261 个取等点，差集只有 125 一个）。

**归属必须分清**：本反例否定的是"取等 $\iff N$ 为 $5p$"，**不是定理 4.11**。定理 4.11 的 $10\sigma=N-25\iff u^{*}=5$ 双向均已证并形式化，T30 两方向反例各 0 例——若把"逆方向未证"挂到定理 4.11 上，反而自伤，因为 $u^{*}(125)=5$ 恰是它成立的一例。口径：只可写"取等 $\iff u^{*}=5$"，不可写"取等 $\iff N$ 为 $5p$"。

**定理 4.12（取等点的完整刻画；Lean 已验证）** 设 $N$ 奇、$3\nmid N$、合数、$N\ge25$，则

$$10\,\sigma(N)=N-25\iff N=5p\ (p\ \text{素数})\ \text{或}\ N=125.$$

证明（依定理 4.11 只需刻画 $u^{*}(N)=5$）：$5\mid N$（$5$ 是合格除子）、$25\le N$。写 $N=5m$。

1. $m$ 素数 $\Rightarrow N=5p$。
2. $m$ 合数：取 $m=ab$、$2\le a\le b$，则 $a\mid N$、$a^{2}\le ab=m\le N$，由 $u^{*}$ 极大性 $a\le5$；$N$ 奇排除 $a=2,4$，$3\nmid N$ 排除 $a=3$，故 $a=5$，即 $5\mid m$。写 $N=25k$：$N\ge625$ 时 $25$ 满足 $25^{2}\le N$，与 $u^{*}=5$ 矛盾，故 $k\le24$；$k\ge7$ 时 $k\mid N$ 且 $k^{2}\le25k=N$，同样矛盾，故 $k\le6$；$k$ 奇、$3\nmid k$，在 $2\le k\le6$ 内只剩 $k=5$，即 $N=125$。
3. 反向：$N=5p$ 时因子仅 $1,5,p,5p$，$p\ge7$ 时 $p>\sqrt{5p}$，故 $u^{*}=5$（$p=5$ 给 $N=25$，$25$ 不是除子，同样 $u^{*}=5$）；$N=125$ 时 $25^{2}>125$，故 $u^{*}=5$。

> **形式化状态（2026-12-11 升级）**：`uMax_five_classification`（方向 $u^{*}=5\Rightarrow N\in\{5p\}\cup\{125\}$）与 `equal_set_classification`（双向）均已入内核，公理依赖仅 `propext`／`Classical.choice`／`Quot.sound`，无 `sorry`；反方向按 $p\in\{2,3,5\}$（内核 `decide` 收口）与 $p\ge7$（`uMax_five_mul`）两支。此条因此从**命题档升入定理档**，§4.8 计数由 8 → 10。
**三次方族的更正（T32）**："奇素数三次方都取等"不成立。$343=7^{3}=28^{2}-21^{2}$ 是干净的一步费马命中，但 $u^{*}(343)=7$、$\sigma=(49-7)/2=21$、$10\sigma=210\ne318=N-25$，不是取等点；逐个核到 $p<100$，$p^{3}$ 中只有 $p=5$ 取等。原因一句话：$u^{*}(p^{3})=p$，而取等要求 $u^{*}=5$。**费马命中不等于取等**，两个概念不可混用。

**取等集枚举复核（T32）**：$10^{5}$ 内 23,742 个合数中取等 2,261 个，与 $\{5p\}\cup\{125\}$ 完全相等，两方向差集均为空（5p 共 2,260 个）。

**引理 4.13（奇素数三次方的一步平方差；Lean 已验证 `cube_eq_sq_sub_sq`）** 对奇素数 $p\ge5$，令 $a=(p^{2}+p)/2$、$b=(p^{2}-p)/2$，则 $a,b\in\mathbb N$ 且 $a^{2}-b^{2}=p^{3}$。证明只需两行：$p$ 奇故 $a,b$ 为自然数；$a-b=p$、$a+b=p^{2}$，故 $a^{2}-b^{2}=p\cdot p^{2}$。

形式化路线（踩过坑，记下来）：先把分子写成闭式 $p^{2}\pm p=2(\cdot)$，用 `Nat.mul_div_right` 消掉 `/2`，再 `Nat.sq_sub_sq` 加两条线性 `omega` 收尾。对带 `/2`、只给存在量 `hA : A*2 = p^2+p` 的目标直接上 `omega` 或 `ring_nf` 都过不去——两者都要求闭式，且 `ring` 关不掉 `Nat` 的截断减法。

**推论 4.13.1（但这不构成取等）** 对奇素数 $p\ge5$，$\sigma(p^{3})=(p^{2}-p)/2=b$，故（注意被减数顺序）

$$(p^{3}-25)-10\,\sigma(p^{3})=p^{3}-5p^{2}+5p-25=(p-5)(p^{2}+5),$$

即 $p^{3}$ 取等 $\iff p=5$；核到 $p<1000$ 只有 125（T33）。写成 $10\sigma-(p^{3}-25)$ 会差一个负号——这个符号错第一版就犯过，是 Lean 的 `ring` 顶回来的。**关键区别**：引理 4.13 给的是平凡因子对（$a-b=p$ 就是最小因子、$a+b=N/p$），对每个合数 $N=pq$ 取 $a=(N/p+p)/2$ 都成立，因此它不能作为"取等"的证据；费马命中只说明扫到了某个平方，取等说的是 $10\sigma=N-25$ 这条上界被顶到。$343$ 两件事都发生过、只有前者成立（命中在第 10 步）。

**引理 4.14（奇次幂的一步平方差；Lean 已验证 `odd_power_one_step`）** 设 $p$ 奇、$k\ge1$，令 $A=(p^{2k}+p)/2$、$B=(p^{2k}-p)/2$，则 $A,B\in\mathbb N$ 且

$$A-B=p,\qquad A+B=p^{2k},\qquad A^{2}-B^{2}=p^{2k+1}.$$

$k=1$ 即引理 4.13；$k=0$ 必须排除（$B=(1-p)/2<0$ 不是自然数）。形式化路线：不展开 $p^{2k}$，把它当变量 $x$（`set x := p ^ (2 * k)`），`Odd.pow` 给 $x$ 奇、`Nat.le_self_pow` 给 $p\le x$；奇 $+$ 奇、奇 $-$ 奇为偶用 `add_odd` 与 `Nat.Odd.sub_odd`（写全名 `Odd.sub_odd` 会落到**环**版本、要求 `Ring`，在 $\mathbb N$ 上直接报错），`Nat.div_mul_cancel` 消 `/2` 得 $2A=x+p$、$2B=x-p$，再用 `Nat.mul_left_cancel` 从 $2(A\pm B)$ 反解出两条线性关系，最后一个 `Nat.sq_sub_sq`（本版是无条件形式，不接受"$b\le a$"参数）加 `pow_succ` 收口。

> **边界（自己写在前）**：本引理只给**充分**方向——奇数 $p$ 的奇次幂必是平方差可分解数，这一步由因子对 $\{p,\ p^{2k}\}$ 直接写出；它**不是**"从 $\lceil\sqrt N\rceil$ 起跳首中"。实测：$p=7,k=1$ 时 $A=28$、$\lceil\sqrt{343}\rceil=19$，第 $10$ 步命中且恰为首中；$p=7,k=2$ 时 $A=1204$、$\lceil\sqrt{16807}\rceil=130$，这一步退到第 $1075$ 步，而 $16807$ 的首中在第 $67$ 步（$196^{2}-147^{2}$，因子对 $\{49,343\}$ 而非 $\{7,2401\}$）；只有 $p=3,k=1$ 时 $A=6=\lceil\sqrt{27}\rceil$ 才算首步命中。逆方向（首中 $\Rightarrow$ 奇次幂）不成立、不证。取等也与奇次幂无关：$p=5,k\ge2$ 时 $5^{2k+1}\notin\{5p\}\cup\{125\}$，由定理 4.12 排除；$3\mid N$ 那一支不在定理 4.12 域内，不主张、未逐个核。

**命题 4.14.1（奇次幂的首中闭式；手证，Lean 未形式化，T34 数值一致）** 奇数 $p\ge3$、$k\ge1$，则

$$u^{*}(p^{2k+1})=p^{k},\qquad \sigma(p^{2k+1})=\frac{p^{k+1}-p^{k}}{2}=\frac{p^{k}(p-1)}{2}.$$

证明：$p^{2k+1}$ 的除子只有 $p^{j}$（$0\le j\le 2k+1$）；$p^{2j}\le p^{2k+1}\iff 2j\le 2k+1\iff j\le k$，故合格除子里最大的是 $p^{k}$（且 $p^{k}\ge3$ 满足 $\ge2$）。代入推论 4.7 即得。

两条直接后果：① $k=1$（三次方）时非平凡因子对只有 $\{p,p^{2}\}$ 一对，故引理 4.13 那一步**就是**首中——$p=7$ 的 $28^{2}-21^{2}$ 既是引理 4.13 的分解，也是首中，"第 $10$ 步"是首中步号；② $k\ge2$ 时因子对 $\{p,p^{2k}\}$ 离均衡最远，首中改由 $\{p^{k},p^{k+1}\}$ 给出（$16807$：$\sigma=49\cdot3=147$，而 $10\sigma=1470\ne N-25=16782$，仍不取等）。

**定理 8.7（第 46 条，联合筛密度乘积性，Lean 已验证）** $m_{1},m_{2}$ 互素、$M=m_{1}m_{2}$，则 $|B_{M}(N)|=|B_{m_{1}}(N)|\cdot|B_{m_{2}}(N)|$。CRT 双向夹逼；落地 `card_orbitMod_24024` 逐级相乘。

**推论 8.7.1（正下界）** $\rho_{m_{1}m_{2}}=\rho_{m_{1}}\rho_{m_{2}}$，$\rho_{M}$ 只依赖 $N\bmod M$；只要因子非空，$\rho_{M}(N)\ge1/M>0$ 对一切 $N$ 成立，候选集永不为空。

> **口径（2026-12-11 定稿）**：这里的"正下界"是**关于 $N$ 一致**，不是关于模数个数。每加一个素数模乘数约乘 $1/2$（实测 $0.616\to0.543\to0.532$），总乘数必然趋于 $0$——乘法决定的，不是缺陷。"随模数增加而乘数不趋于零"是假命题，本仓库不采用。

**命题 8.6（素数模密度闭式，未形式化）** $p$ 奇素数、$p\nmid N$、$t=2\cdot[-N\in Q_{p}]$，则 $|B_{p}(N)|=(p-1+t)/2$；平均 $\overline{|B_{p}|}=p/2$，平均密度恒为 $1/2$，与 $p$ 无关。这是"模 3 特权"论断的支柱，也是"模 5 密度 $3/5$ 更强"的反驳挡箭牌。

---

## 8. 数值层 T20–T30

样本固定：$5\sim10^{5}$ 的 $6k\pm1$ 型合数 **23,742** 个，素数（$>3$）9,590 个，模 24024 分组后唯一剩余类 7,959 个，$\max\sigma=9996$（$N=99985=5\cdot19997$）。

**表 8.2 单模总表**

| $m$ | $Q_{m}$ | $\lvert B_{m}(N)\rvert$ | 密度（$m\nmid N$） | 实测密度 | 通道数 |
| --- | --- | --- | --- | --- | --- |
| 3 | {0,1} | 1 或 2 | 1/3 或 2/3 | 0.4999 | 1 |
| 4 | {0,1} | 2 | 1/2 | 0.5000 | 1 |
| 5 | {0,1,4} | 2 或 3（$5\mid N$ 时 5） | 2/5 或 3/5 | 0.6405 | 1 / 2 / 3 |
| 7 | {0,1,2,4} | 3 或 4（$7\mid N$ 时 7） | 3/7 或 4/7 | 0.6002 | 2 |
| 8 | {0,1,4} | 2 或 4 | 1/4 或 1/2 | 0.3751 | 1 |
| 11 | {0,1,3,4,5,9} | 5 或 6（$11\mid N$ 时 11） | 5/11 或 6/11 | 0.5638 | 3 |
| 16 | {0,1,4,9} | 4 | 1/4 | 0.2500 | 1 |

**五级联合模精确试除总次数（T21/T24）**

| 配置 | 联合模数 | 精确试除总次数 | 相对模 3 | 逐级乘数 |
| --- | --- | --- | --- | --- |
| 模 3 | 3 | 13,705,985 | 1.000 | — |
| 模 3+8 | 24 | 5,148,923 | 0.376 | 0.3757 |
| 模 3+8+7 | 168 | 3,172,297 | 0.231 | 0.6161 |
| 模 3+8+7+11 | 1,848 | 1,723,297 | 0.126 | 0.5432 |
| 模 3+8+7+11+13 | 24,024 | 917,137 | 0.0669 | **0.5322** |

总降 **14.94 倍**。**拐点在模 8**：3→3+8 只乘 0.3757，比 $1/2$ 还便宜（8 与 3 互素且为 $2$-幂，密度 $3/8$ 是纯几何，无"被整除失效"漏洞）；此后每个素数模只值 0.616 / 0.543 / 0.532，永远略差于 $1/2$ 且单调压向它。

**T28/T29/T30**

| 编号 | 校验项 | 结果 |
| --- | --- | --- |
| T28 | $10\sigma\le N-25$ 及取等 | 违反 **0 例**；取等 2,261 例全部 $u^{*}=5$；$\sup\sigma/N=9996/99985=0.099975$ |
| T29 | $\sigma>\sqrt N$ 比例、均衡界 | $62.02\%$ 样本 $\sigma>\sqrt N$（极端 31.63）；均衡样本 7,319 个，$\sigma/\sqrt N$ 最大 $7/9$ |
| T30 | 取等 $\iff u^{*}=5$ 两方向 | 取等且 $u^{*}=5$：**2,261**；取等但 $u^{*}\ne5$：**0**；$u^{*}=5$ 但不等：**0** |

**增益分解（精确，非拟合）**：加素数模 $p$ 的乘数 $\mu_{p}=\tfrac12+\tfrac12\cdot(p\mid N\ \text{的试除量占比})$；加 7：$1.0000/0.5017$（占比 22.96%，残差 0.0013）；加 11：$1.0000/0.5019$（8.29%，残差 0.0018）；加 13：$1.0000/0.5035$（5.778%，残差 0.0033）。

**T26/T27**：$M=24024$ 的 8,008 个互素剩余类上乘积式违反 0 例；$|B_{24024}|$ 最小 **180**（$N\equiv37$）、最大 8,008（$N\equiv7007$）；$\min\rho=180/24024=0.007493$，是 $1/M=4.163\times10^{-5}$ 的 **180 倍**。

---

## 9. 与既有方法的关系（文档 §8.8）

**同一条同余式。** $N+b^{2}\in Q_{m}$ 即"$b^{2}$ 是 $N$ 的移位平方剩余"，$x^{2}\equiv N\ (\mathrm{mod}\ m)$ 的平方剩余筛选是 CFRAC／二次筛的起点；区别在用途——它们收集光滑关系后解线性方程组，本文只做排除候选。

**同一个轮子。** $24024=2^{3}\cdot3\cdot7\cdot11\cdot13$ 是标准 wheel。本文在这一层的增量三条，全部精确化：任意模 $B_{m}(N)$ 且不漏解（定理 8.1）、互素密度可乘（定理 8.7）、逐余类精确计数（T21–T27 全整数）。

**同一副骨架。** 从 $b=0$ 升序扫 $a^{2}=N+b^{2}$ 即费马分解；本文把 $b$ 上界从 $(N-1)/2$ 收到 $(N-25)/10$（约 5 倍），再按模剪枝。

| 方法 | 判据 | 最坏复杂度 | 与本文关系 |
| --- | --- | --- | --- |
| 试除法 | 枚举 $p\le\sqrt N$ | $O(\sqrt N)$ | 判据更弱但代价更低 |
| 费马分解（1643） | $a^{2}-N=b^{2}$ | $O(N)$ | 直接祖先；本文收上界并加模轮 |
| Lehman（1974） | 小因子试除 + 连分数 | $O(N^{1/3})$ | 同一 $a\pm b$ 骨架，快于本文 |
| Hart 一行法（2012） | $\lceil\sqrt{kN}\rceil$ 搜索 | $O(N^{1/3})$ | 同上 |
| 轮筛（Pritchard 1982） | $2,3,5,\dots$ 周期类 | — | §8 联合模是其一个实例 |
| CFRAC／二次筛 | $x^{2}\equiv N\ (\mathrm{mod}\ m)$ | 亚指数 $L_{N}[1/2,1]$ | 同余式同源，目标不同 |

**分层，不是并列。** 上表回答"多快分解"，本文回答"这条判据何时成立、代价闭式是什么、取等何时发生"。同一条同余式在他们手里是收集关系的工具，在这里是被证明的判据并带精确计价；同一个轮子在实现里是工程技巧，在这里是定理 8.1 与 8.7。这一步是"经验剪枝 → 可陈述、可机器验证的定理"。代价同时摆在明处：最坏 $\Theta(N)$，比 Lehman、Hart 慢一个 $N^{2/3}$ 量级——判据强度用扫描代价换，两者分别成定理，不混成一个"更快"的承诺。

**文献**：Fermat 平方差法（Hardy & Wright, *An Introduction to the Theory of Numbers*, §XIV）；R. S. Lehman, *Factoring large integers*, Math. Comp. 28 (1974) 637–646；S. Hart, *A one line factoring algorithm*, J. Ramanujan Math. Soc. 27 (2012) 1–6；P. Pritchard, *Explaining the wheel sieve*, Acta Informatica 17 (1982) 477–485；C. Pomerance, *A tale of two sieves*, Notices AMS 43 (1996) 1473–1485。卷期页码来自模型知识，投前须逐条核对原文。

---

## 10. 首发路径：GitHub → Zenodo → arXiv

**仓库名（正式名，两选一，推荐前者）**

```
laochen-orbit-decomposition-theorem
LaoChen-Orbit-Decomposition-Theorem
```

**发布顺序与命令**

```bash
git init
git add .
git commit -m "老陈模幂轨道分解定理 v1.0.0：判定判据 + 代价闭式 + Lean 4 形式化"
git tag -a v1.0.0 -m "v1.0.0: 72 propositions, 2088 jobs, 0 sorry, axioms = propext/choice/Quot.sound"
git remote add origin git@github.com:<账号>/laochen-orbit-decomposition-theorem.git
git push -u origin main --tags
```

**Zenodo DOI**：仓库里放 `.zenodo.json`（已附），在 Zenodo 里打开该仓库的开关 → 发 Release（tag `v1.0.0`）→ 自动生成 DOI。DOI 一挂，`v1.0.0` 即成为可引证记录，日期早于任何期刊。

**arXiv**：`arXiv_submission.md`（仓库根，随 `CITATION.cff`、`.zenodo.json` 一起）已备好标题、摘要、分类（primary `math.NT`，cross `cs.LO`）与关键词。提交后预印本号是第二条时间戳。

**引用格式（拿到 DOI 后替换）**

```
陈军清. 老陈模幂轨道分解定理：判定判据与代价闭式 (v1.0.0). Zenodo, 2026.
https://doi.org/10.5281/zenodo.XXXXXXX
```

---

## 11. 环境

- Lean 4 `v4.36.0`，Mathlib `fc4f59e5`（2026-11-16），缓存已解压，工程走 `[[require]] path="../mathlib4"`。
- 构建：`lake build` → `Build completed successfully (2088 jobs)`。
- PDF 由 Edge 无头打印（`--headless=new --no-pdf-header-footer --virtual-time-budget=60000`）。**两条已验证的坑**：`<pre>` 内裸 `<` 必须写 `&lt;`，否则其后内容被吞；CSS 分页规则必须写对选择器——只写 `pre.pb` 时给 `<h2 class="pb">` 加类是无效的，证据是两版 PDF 字节数完全相同（3441001 = 3441001）。

*2026-12-11 · 计算与文本可复跑 · 定理先立，印章后到*