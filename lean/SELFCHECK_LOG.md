# 全套校验记录

## 2026-12-20（v1.3.2 之后首次全量复跑）

环境：Lean `leanprover/lean4:v4.36.0`，Python 3.10.11（`D:\Py\python.exe`，sympy 1.14.0），Windows。

| # | 门禁 | 命令 | 结果 |
| --- | --- | --- | --- |
| 1 | 主库编译 | `lake build LaoChenOrbit`（含在全库） | `Build completed successfully (4160 jobs)`，39 s，exit 0 |
| 2 | 72 条公理审计 | `lake env lean Audit72.lean` | 72 行 `#print axioms`，`sorryAx` 0，87 s，与 `audit72_output.txt` **逐行一致** |
| 3 | 64 名公理审计 | `lake env lean Audit40.lean` | 64 行，18 s，与 `audit40_output.txt` **逐行一致** |
| 4 | 框架层公理 | `lake env lean Check.lean` | 38 行 `depends on axioms`，0 error，168 s；只出现 `propext` / `Quot.sound` / `Classical.choice` |
| 5 | 公理四档断言 | `python selfcheck_axioms.py audit40_output.txt` | 11 项全 PASS（3 / 27 / 28 / 6，名单精确） |
| 6 | 覆盖数/台阶断言 | `python selfcheck_tables.py` | 14 项全 PASS（含 144 紧性、(36,48) 唯一性、36∤48） |
| 7 | 72 条分布统计 | `python stat72.py audit72_output.txt` | 1 / 2 / 2 / 67，exit 0 |
| 8 | 数值核验 | `python verify_t40.py 100000` | **50/50 PASS，FAIL 0** |

## 本轮查出的口径错（已修）

| 位置 | 旧值 | 新值 | 原因 |
| --- | --- | --- | --- |
| README「Lean 规模」`Framework.lean` | 21,592 字节 | **21,107 字节** | 21,592 是工作副本 CRLF 口径；仓库按 LF 存，相差 485 字节 = 485 行，正好一个换行差 |
| README「Lean 规模」`Ledger.lean` | 6,791 字节 | **6,985 字节** | 旧值取自更早版本的 `Ledger.lean`，文件已增至 204 行 / 6,985 字节 |

两份 `Framework.lean` 内容同一：去掉行尾差异后 SHA-256 前缀同为 `778C0A9CE0F70F8F`。

据此 README 增补一句：字节数按仓库存储口径（LF）计，勿与 CRLF 工作副本混用。

## 编译警告（非错误，记录备查）

`lake build` 有 4 条 `module` 系统提示（`LaoChenOrbit.lean` 三条、`Framework.lean` 一条，因 `Framework.lean` 的 import 被报两次），内容均为"import 了适配 module 系统的 Mathlib 模块，建议在文件首行加 `module`"。**注意：加 `module` 会改变编译单元语义，历史证明不保证兼容，故本次不动**；仅记录，不作"warning 0"宣称。`Framework40.lean` 本轮 0 warning。

## 结论

- 三套审计（72 / 38 / 64）全部可复跑且与入库产物逐行一致；
- 两项断言门禁 25 项全 PASS；
- 数值核验 50/50 PASS；
- README 与 PDF 的数字与实测一致（PDF 14 页，含「一条边界」与「1/2/2/67」）；
- 唯一不算数的：`Audit72.lean` 里的 72 个名字是生成时快照，若主库增删声明必须重新提取，否则审计会漏条而不报错。

---

## 2027-01-01 增补：过程层（D 层）门禁

| # | 门禁 | 命令 | 结果 |
| --- | --- | --- | --- |
| 9 | D 层单文件编译 | `lake env lean DynamicB.lean` | **0 error、0 warning**，6 s，13 theorem + 8 def，0 `sorry` |
| 10 | D 层 13 条公理足迹 | `lake env lean AuditD.lean` | 13 行，6 s，见 `auditD_output.txt`：零公理 2 / `propext` 2 / `+Quot.sound` 9 / **`+choice` 0** |
| 11 | D 层数值实例门禁 | `python verify_dynamicb.py 300` | 300 个半素数逐步断言全 PASS，4 s，exit 0；输出落 `verify_dynamicb_output.txt` |
| 12 | 回归：两项断言门禁 | `python selfcheck_axioms.py` / `python selfcheck_tables.py` | 11 项 + 14 项全 PASS（D 层未触碰 T 链与覆盖表，如预期无漂移） |

D 层不进 `lake` 的三个 `lean_lib`，`lake build` 的 4160 jobs 不变——这是与 `Framework40.lean` 一致的既有处置法。

`verify_dynamicb.py` 顺手给出一个必须写进口径的实测事实：**总剥离量 / 初始宽度 = 99.05%…99.9996%**。真解在区间内部，除它以外的每一格终究都要排除，故双端夹击省下的不是「要排除的格点数」，而是「每排除一格花一次试除」——每步走 $6p$ 格，试除次数除以 $6p$。常数层收益，量级层不动。

---

## 2027-01-01 增补之二：A 侧动态 + 指纹锁（13–16）

| # | 门禁 | 命令 | 结果 |
| --- | --- | --- | --- |
| 13 | 过程层重编译（17 条） | `lake env lean DynamicB.lean` | **0 error、0 warning、0 sorry**，6 s；17 theorem + 9 def（A 段新增 `aLive`、`a_scan_star_stays`、`a_scan_lo_mono`、`a_scan_steps_bound`、`apply_fwd_rev_comm`） |
| 14 | 过程层 17 条公理足迹 | `lake env lean AuditD.lean` | 17 行，6 s：零公理 **3** / `propext` 2 / `+Quot.sound` 12 / **`+choice` 0** |
| 15 | 指纹层单文件编译（19 条） | `lake env lean OrbitLock.lean` | **0 error、0 warning、0 sorry**，约 18–20 s；锁 6 新增 `n_mod12_of_a_even` / `n_mod12_of_a_odd`（平方事实内联） |
| 16 | 指纹层 19 条公理足迹 | `lake env lean AuditL.lean` | 19 行，18 s：纯 `propext` **7** / `+choice` **12** / sorryAx 0（新增两条落在 choice 档，来源是 `interval_cases` 走 12 个剩余类） |
| 17 | 指纹锁数值门禁 | `python verify_orbitlock.py 400` | 3003 个半素数上五把锁全 PASS、**反常 0**，1 s，exit 0；另核锁 6 的 mod 12 四支（763/37/720/40 例，违例 0；7/1 两支核定理实例，3/9 两支为边界实测）；输出落 `verify_orbitlock_output.txt` |
| 18 | 回归：两项断言门禁 | `python selfcheck_axioms.py` / `python selfcheck_tables.py` | 11 项 + 14 项全 PASS（A 侧与锁层不进 T 链，如预期无漂移） |

两处必须写进口径的事实：

1. **锁 1 的前提不可省。** 无前提版「$b\equiv3\ (6)\Rightarrow a\not\equiv0\ (3)$」在 $3\mid N$ 时为假，最小反例 $a=6,b=3,N=27$（$6^{2}-3^{2}=27$）。脚本自动搜出，已写进 `OrbitLock.lean` 文件头与 README §2.8。
2. **锁层的 choice 是 tactic 代价。** 19 条中 12 条带 `Classical.choice`，全部出自 `omega` / `interval_cases` / `simp_all` / `norm_num`；只用 `rw` + 整除展开 + `ring` + `calc` 的 7 条停在纯 `propext`（界线是"碰不碰这几条 tactic"，`b6_iff_a_even` 只用 `omega` 也在 choice 档）。已试一处下降（`sq_mod_four_of_odd` 走 `Nat.div_add_mod` + `decide`）未通过，故按 7/12 记，不回退成"全构造"的说法。

`OrbitLock.lean`、`AuditL.lean`、`auditL_output.txt`、`verify_orbitlock.py` 与 `verify_orbitlock_output.txt` 均须入库存档；两文件均**不入** `lake` 的三个 `lean_lib`，`lake build` 的 4160 jobs 与三套条数口径不变。

---

## 2027-01-01 增补之三：模 24 层（19–21）

| # | 门禁 | 命令 | 结果 |
| --- | --- | --- | --- |
| 19 | 指纹层单文件编译（28 条） | `lake env lean OrbitLock.lean` | **0 error、0 warning、0 sorry**，约 20 s；锁 7 新增 8 条（`sq_mod_24_of_mod_six_three`、`sq_mod_24_of_odd_ne`、`sq_mod_24_of_four_ne`、`sq_mod_24_of_two_ne`、`n_mod24_of_a_even_four`、`n_mod24_of_a_even_two`、`n_mod24_of_a_odd_zero`、`n_mod24_of_a_odd_six`）+ 辅助 `two_dvd_mul_succ`；19 → 28 |
| 20 | 指纹层 28 条公理足迹 | `lake env lean AuditL.lean` | 28 行，18 s：纯 `propext` **7** / `+choice` **21** / sorryAx 0（八条新定理全在 choice 档，来源是 `omega` 抽整除见证与 `interval_cases` 走 24 个剩余类） |
| 21 | 指纹锁数值门禁（含模 24） | `python verify_orbitlock.py 400` | 3003 个半素数上七把锁全 PASS、**反常 0**，exit 0；锁 7 八条按前提命中逐条核对：720 / 802 / 381 / 376 例与 359 / 361 / 408 / 355 例，违例 0；另输出 $N\bmod24$ 与 $b\bmod12$ 分布 |

两条必须写进口径的事实：

1. **$b\bmod6$ 在模 24 下不够用。** $b\equiv0\ (6)$ 裂成 $b\equiv0\ (12)$（$b^{2}\equiv0$，$N\equiv1$）与 $b\equiv6\ (12)$（$b^{2}\equiv12$，$N\equiv13$）两支；偶支 $a$ 偶按 $a\bmod4$ 裂成 $a^{2}\equiv16/4$，$N\equiv7/19$。故奇支的前提必须写 $b\bmod12$，偶支必须写 $a\bmod4$——**这不是换写法，是多一层信息**。
2. **纯 propext 仍是 7 条，模 24 一条也没降下来。** 四条平方表要 `omega` 从"$3\nmid a$"抽出 $3\mid k(k+1)$ 的见证，四条 $N$ 档要 `interval_cases` 走 24 个剩余类，全部落在 choice 档；条数增了 9，强度档没变，**不得把条数相加当强度提升**。

> 补记（同日增补之四推翻）：上条第 2 点里「`interval_cases` / `omega` 导致 choice」的归因**是错的**，实测已改，见增补之四。锁定「文章不删改历史，只追加更正」的口径。

---

## 2027-01-01 增补之四：模 6 不够用的收口 + 公理档归因纠正（22–26）

| # | 门禁 | 命令 | 结果 |
| --- | --- | --- | --- |
| 22 | 锁层重编译（33 条） | `lake env lean OrbitLock.lean` | **0 error、0 warning、0 sorry**，约 20 s；锁 7 由 8 条扩到 13 条（新增 `sq_mod_24_of_b12_zero` / `_b12_six` / `six_dvd_mod_twelve` / `n_mod24_not_determined_by_b6` / `n_mod24_cases`） |
| 23 | 锁层 33 条公理足迹 | `lake env lean AuditL.lean` | 33 行：**零公理 1**（`n_mod24_not_determined_by_b6`）/ `propext` 7 / `propext+Quot.sound` 14 / `+choice` 11；锁 7 十三条**全部脱离 choice** |
| 24 | 公理档归因探针 | `lake env lean TierProbe.lean` | 7 条：`omega_value`、`omega_disj` = `[propext, Quot.sound]`；`norm_num_close` = `[propext]`；`decide_numerals` = 零公理；`interval_cases_only`、`even_or_odd_lem`、`mod_lt_only` = `+Classical.choice`（`sq_mod_three_alt` 用 `omega` 替 `Nat.mod_lt` 后回到 `[propext, Quot.sound]`） |
| 25 | 锁层数值门禁（含收口） | `python verify_orbitlock.py 400` | 3003 例七把锁全 PASS、反常 0，exit 0；收口两块：反例对 $(145,17,12)/(85,11,6)$ 成立、$b\bmod6=0$ 且 $N\equiv1\ (12)$ 的实例 $N\bmod24$ 取到 $\{1,13\}$、完备性 1483 例全落 $\{1,7,13,19\}$ |
| 26 | 回归：两项断言门禁 | `python selfcheck_axioms.py` / `python selfcheck_tables.py` | 11 项 + 14 项全 PASS（锁层不进 T 链，无漂移） |

三条口径，全部有实测支撑：

1. **「$b\bmod6$ 定 $N\bmod24$」是假命题，内核里有反例对。** `n_mod24_not_determined_by_b6` 给 $145=17^{2}-12^{2}$（$N\bmod24=1$）与 $85=11^{2}-6^{2}$（$N\bmod24=13$），两者 $b\bmod6=0$、$N\bmod12=1$ 全同。这条定理**零公理**，是全层唯一不带任何公理依赖的。
2. **choice 的归因被探针测反，旧说法作废。** 真来源是 `Nat.mod_lt`、`interval_cases`、`Nat.even_or_odd`；`omega`（证值或证析取）、`norm_num`、`decide` 都不带 choice。据此做了三处替换（`two_dvd_mul_succ` 走纯路线、四条 $N$ 档改 `omega`、碎裂引理 `omega`），非 choice 档由 10 条升到 22 条。
3. **四支是闭的。** `n_mod24_cases` 证明 $3\nmid a$、$3\mid b$、$N$ 奇时 $N\bmod24\in\{1,7,13,19\}$（仅此四值），配四条 `n_mod24_of_a_*` 才叫该层做完；实测 1483 例越界 0。

模 48 摸底（只数值、不进 Lean）：$a^{2}\bmod48$ 由 $a\bmod24$ 单值决定，$b^{2}\bmod48$ **不由** $b\bmod12$ 决定（须 $b\bmod24$），奇支 $N\bmod48$ 取 8 值 $\{1,7,13,19,25,31,37,43\}$。下一层换的是被判对象的模，不是模数本身。

---

## 2027-01-01 增补之五：模 48 层开工（锁 8 第一片，27–31）

| # | 门禁 | 命令 | 结果 |
| --- | --- | --- | --- |
| 27 | 模 48 结构摸底 | python probe_mod48.py 400 | 3003 例、轨道实例 1483（even 720 / odd 763）：even 支 %4 -> a^2%48 单值（0→16, 2→4）、%24 -> b^2%48 单值（3→9, 9→33, 15→33, 21→9）、(a%4,b%24) -> N%48 多值档 **0 个**、八格全实现；odd 支 (a%8,b%12) 多值档 0 个 |
| 28 | 锁 8 单文件编译（18 条） | lake env lean Orbit48.lean | **0 error、0 warning**，首约 3–4 分钟（含 Mathlib import）；中途修 4 处：w 已闭合却仍写 
orm_num（No goals）、w [hc] 在 (4*k)*(4*k) 里找不到 k*k（改 ring 两步） |
| 29 | 锁 8 公理足迹 | lake env lean Audit48.lean | 18 行：**零公理 1** / propext 1 / propext+Quot.sound 16 / **+choice 0**（全层零 choice） |
| 30 | 归因探针两组（9 条） | lake env lean Probe48.lean / Probe48b.lean | Nat.dvd_of_mod_eq_zero、Nat.div_add_mod、Nat.mul_mod = [propext]；omega 做 (a-2)%4=0 = [propext, Quot.sound]；**
linarith = +Classical.choice** |
| 31 | 锁 8 数值门禁 | python verify_mod48.py 400 | 720 例 even 支：平方表与八格失败 **0**、完备性越界 **0**、%12 多值档 4 个、反例对成立，总判定 PASS、exit 0 |

四条口径，全部有实测支撑：

1. **这一层不够用的是 %12，不是 %6。** 
_mod48_not_determined_by_b12 用 7=4²-3²（%12=3, %24=3, N%48=7）与 175=20²-15²（%12=3, %24=15, N%48=31），%4 同为 0；实测 720 例按 (a%4,b%12) 分组四组**全部一分为二**。**每上一层，被判对象的模抬一档（6→12→24），模数本身不负责这件事。**
2. **choice 还有第五个来源：
linarith。** 首版两条 a 平方定理用 
linarith 收尾，18 条里 11 条带 choice；换纯 ing 两步后**全层 choice 归零**。此条并进 §16.4 档位表（Nat.mod_lt / interval_cases / Nat.even_or_odd / 
linarith 四类来源）。
3. **even 支是闭的，不是枚举到此为止。** 
_mod48_cases_even 证明  偶、3∤a、%6=3 时 N%48 ∈ {7,19,31,43}（仅此四值），配八格 
_mod48_of_a_* 才算该支做完；实测 720 例分布 178/185/181/176，越界 0。
4. **odd 支只到数值，不进 Lean 就不算定理。** odd 支 %8 -> a²%48（1→1, 3→25, 5→25, 7→1）、%12 -> b²%48（0→0, 6→36）、(a%8,b%12) 八格定 N%48 ∈ {1,13,25,37} 只是脚本输出，本轮零条定理。对外只能说「even 支已闭、odd 支仅数值」。

另记：Orbit48.lean 与 OrbitLock.lean 互不 import，小工具 sq_mod_three_of_ne、key_diff_mod48 就地复刻并注明来源；该文件同样**不入 lake 的三个 lean_lib**，故 lake build 的 4160 jobs 与三套条数口径不动。

---

## 2027-01-01 增补之六：odd 支补齐，模 48 层两支皆闭（32–35）

| # | 门禁 | 命令 | 结果 |
| --- | --- | --- | --- |
| 32 | 锁 8 扩充后单文件编译（33 条） | lake env lean Orbit48.lean | **0 error、0 warning**，约 40 s；odd 支新增 15 条（4 条 a%8 平方表 + 2 条 b%12 平方表 + 8 格 N 档 + 1 条闭支） |
| 33 | 锁 8 公理足迹（33 条） | lake env lean Audit48.lean | 33 行：**零公理 1** / propext 1 / propext+Quot.sound 31 / **+choice 0**（扩充未破坏零 choice） |
| 34 | 数值门禁（两支） | python verify_mod48.py 400 | even 支 720 例 + odd 支 763 例：平方表与八格失败 0、两支完备性越界 0、%12 多值档 4 个、反例对成立，总判定 PASS、exit 0 |
| 35 | 回归：两项断言门禁 | python selfcheck_axioms.py / python selfcheck_tables.py | 11 项 + 14 项全 PASS（锁层不进 T 链，无漂移） |

三条口径：

1. **odd 支的判别量是 %8，不是 %4。** a 奇时 a² ≡ 1 (8) 恒成立，模 48 的 1 与 25 之差落在 a%8 ∈ {1,7} 与 {3,5} 的二分上；%8 -> a²%48 为 1→1、3→25、5→25、7→1，%12 -> b²%48 为 0→0、6→36，八格定 N%48 ∈ {1,13,25,37}。
2. **odd 支平方表能零 choice 且不靠枚举。** a%8=3 用 k(4k+3) = k² + 3(k²+k)，故 u%3 = k²%3 = 1（直接引 sq_mod_three_of_ne）；a%8=5 用 k(4k+5) = k(k+2) + 3(k²+k)，3∤a 逼出 k%3 ∈ {0,1}，两种情形分别是 3|k 与 3|k+2。两条都只走 Nat.add_mul_mod_self_left + 整除，档位仍是 propext + Quot.sound。
3. **上一版的边界说法已作废。** 增补之五第 4 条写的是「odd 支只到数值，不进 Lean 就不算定理」——本轮已补，该判断本身没错（当时确实零条定理），但结论已过期，模 48 层现在两支皆闭（18 + 15 = 33），不是半层。

另记：本条同时修正了两处实现踩坑——Nat.add_mul_mod_self_left 要求「模数等于右乘数」，故 (k + k*3) % 3 必须先 Nat.add_mul_mod_self_left k k 3 单独取出，不能在 Nat.add_mod 之后再用；以及 w 把目标改到 fl 后仍写 
orm_num 会报 No goals to be solved（本次五处，逐一删掉）。


## 增补之七：阶/周期导引层（Order.lean，18 条）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 36 | Order 层单文件编译（18 条 = 2 定义 + 16 定理） | lake env lean Order.lean | **0 error、0 warning**，约 45 s（首次，含 Mathlib import） |
| 37 | Order 层公理足迹 | lake env lean AuditO.lean | 18 行：**零公理 6**（六条否证）/ propext 10 / propext+Quot.sound 2（陪集）/ **+choice 0** |
| 38 | 周期数值门禁 | python verify_order.py 400 | 2926 例：偶支周期 12、奇支周期 24、步数 2/4、根集 4/8、± 对称破例 0、越界 0，总判定 PASS、exit 0 |
| 39 | 回归：两项断言门禁 | python selfcheck_axioms.py / python selfcheck_tables.py | 11 项 + 14 项全 PASS（Order 层不进 T 链，无漂移） |

两条口径：

1. **乘法阶 ord 在本项目主支上不存在，故改用平方周期。** 偶支 a 偶 ⟹ gcd(a,48)≠1 ⟹ a 非 ZMod 48 的单位 ⟹ orderOf 无从定义；而偶支恰是 B 轨主支（b 奇、b≡3 (6)）。平方周期 k>0 ∧ ∀a, (a+k)²≡a² 对所有 a 有定义，是 ord 的可退化版本：a 可逆时二者相容，a 不可逆时只剩它。这条不是"换个名字"，是"量必须先存在"。
2. **最小性只证一半，且写进文档。** dvd_sq_of_period 只给必要条件 48∣k²；"k<12 全不行"由六个具体反例（a=2 三条、a=7 三条）用 decide 否掉；一般最小性定理未做，不补 sorry、不假称已证。判别量不对称（偶支 a%4、奇支 a%8）本轮得到新解释：根集大小 4 vs 8。

## 增补之八：周期层的边界（经验层，不进硬层）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 40 | 周期层边界探针 | python probe_orderstep.py | k 是 a mod 12 的单值函数（偶支 0→12/2→8/4→4/6→12/8→8/10→4，多值档 0）；**偶支合法步长恒 12，2399 例零合法 6 步**；奇支 6/18 由 a mod 4 定；奇支 N 侧预判在 m=8..576 全为多值档，按档内最小值预判恒失配 730/1483（≈49.2%） |
| 41 | 结论定级（文档，不动 Lean） | —（写 README §2.9.1） | 周期判为**描述量**：步长在模 48 层不可预判，6L 的 L=1 档不成立，三档 k 对步长是死量；Order.lean 一字未动，18 条零 choice 画像保住 |
| 42 | 回归 | python selfcheck_axioms.py / python selfcheck_tables.py | 11 项 + 14 项全 PASS（未动 Lean，无漂移） |

两条口径：

1. **否证的正确归宿是经验层，不是硬定理层。** 「不可预判」只能在有限枚举上成立（m 扫到 576、样例 2926），升不成全称命题；塞进 Order.lean 会把那一层零 choice 的干净画像搅浑，因此只留一句边界 + 可复跑探针。
2. **原判断已作废，原文保留。** README §2.9 第 2 条原写「个别周期更小 ⟹ 是递归升模的天然入口」，本轮探针证伪（个体周期不产生更小的合法步长），已就地加「【更正，2027-01-01】」并指向 §2.9.1，不改历史原句。
## 增补之九：阶/周期导引的基准读数（已入库、同批、可复跑）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 43 | 原始基准入库并复跑（四模／五模） | python order_guide_bench2.py 400 | 1,410,473→164,874（88.31%，中位 90.05%，σ 8.36%，密度 11.14%）；1,410,473→83,487（94.08%，94.72%，6.40%，5.83%）；两行与用户报表**逐位一致** |
| 44 | 六模行改同批复算 | python verify_periodguide.py 400 | 同批 1,410,473→42,663，**96.98%**，中位 97.10%，σ 5.70%，密度 3.10%，同解 PASS（原报 457,010→14,144、96.91% 属另一批，弃用） |
| 45 | CRT 合法集 ≡ 暴力合法集（采信前提） | 同上，内建自检 | 四模、五模各 20 例：不一致 0/20、0/20 → PASS |
| 46 | 分层跨度更正 | python verify_periodguide.py 800 | 三段 88.09／88.62／88.08（各 266 例），极差 0.54 pp；原写“88.1%±0.3%”压窄，改报“跨度 0.5 pp”（原报中段 88.38% 未复现，差 0.24 pp） |
| 47 | 样本量加倍稳健性 | 同上（n=800） | 四模 88.44%／五模 94.16%／六模 97.01%，与 400 例相差 ≤0.15 pp |
| 48 | 回归（未动 Lean） | python selfcheck_axioms.py / python selfcheck_tables.py | 11 项 + 14 项全 PASS |

三条口径：

1. **分母先对齐，再谈趋势。** 三行必须同一批样本（同 seed、同 N 集）；六模 P=1,616,615 蛮扫不可行，改用 CRT 构建合法集，且先过“CRT ≡ 暴力”这关才采信。
2. **数字以本仓脚本输出为准。** 四模／五模与用户报表逐位吻合（口径无歧义）；六模与分层两处有差，按复跑值改写并在 README 标明差量。
3. **区间不压窄。** 三段极差 0.54 pp，“稳定”只能写成跨度 0.5 pp，不能写成 ±0.3；单例离散（σ 6–11%、p10–p90 约 80%→95%）只作内部描述，对外只报汇总值。
## 增补之十：ECM 光滑预筛的选型摸底（经验层，不进硬层）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 49 | ECM 阶段一实现自检（正确性） | python probe_ecm.py（part A 内建） | 已知因子 7/11/101/1009 均能被 stage-1 命中；参数化 a24=(A+2)/4 分母为 16u³v（曾误设 4u³v，已修） |
| 50 | 自然批 N≤1e6：ECM 有增量收益吗 | 同上 | **负结论**：B1=110/500/1000, k=8 命中率均 100%，但命中的因子**全部 ≤1000**，即试除一秒可得的同一档 → 小 N 管线无需 ECM |
| 51 | 控制批 N=p·q（q≈1e12，p 取 4/5/6 位，每档 12 例） | 同上 | 4/5 位：B1=110,k=4 已 12/12（18k–33k 模乘）；6 位：B1=110,k=4→4/12，k=16→10/12，B1=500,k=8→12/12（202,900 模乘）；B1=3000 无增量、模乘翻倍 |
| 52 | 单调性核查（必须随 B1 不减） | 同上 | 分段 gcd 前曾出现"B1 越大命中率越低"的假象（Z≡0 mod N 被记为未命中），改每素数幂一次 gcd 后三档全 100%、随 k 单调递增 |

四条口径：

1. **命中即整窗跳过，不拿真 pmin 当基线。** 曾用"真 pmin 已知"的 tmax 做基线，导致削减列恒为 0——那是把基线设成了不该设的基线，已废弃。
2. **区分廉价命中与真命中。** ECM 逮到 ≤B1 的因子等于重复试除，不计收益；只有试除够不到的因子才是 ECM 的本钱。
3. **概率算法只报样本命中率。** 12 例/档，±1 例 = 8.3 pp，只给形状；曲线数按目标概率选，不按"必中"选。
4. **只做了阶段一，等于保守账。** 未做阶段二（B2≈100B1）、未做大数优化，因此表中数字是 ECM 收益的下界。
## 增补之十一：试除深度平衡点（§2.11，含两条模型内下界）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 53 | 平衡点数值 argmin + 拟合 | python probe_depth.py | P*~N^0.52、T*~N^0.48（c=1: 0.520/0.475；c=0.111: 0.524/0.472）⇒ T*=Θ(√(N log N)) |
| 54 | 负结论：钉 P=N^(1/3) | 同上 | 5.07× / 19.96× / 73.99× / 264.13×（N=1e6/1e9/1e12/1e15），即差 N^(1/6)；机制是 W(P) 只有一次 /P，第二处 /P 属重复计益 |
| 55 | 记账点检 | 同上 | t_hit 与 N/(6p) 比值 1.000（三例，p=1e6+3 / 1e6+33 / 1e7+19） |
| 56 | 两条模型内下界 + 口径声明 | 文档（README §2.11） | 纯窗口类 Θ(N)（N=7q 构造）；两件套 Ω(√(N/ln N))（π(P)≳P/lnP + AM 型下界）⇒ P* 可证最优；声明模型=试除+单窗口+同余闸，rho/ECM/LLT 类外不比较 |

三条口径：

1. **成本函数换自变量，不换算法。** 这一节的问题不是"给定 N 如何更快找 b*"，而是"试除多深再开窗口"；两笔账 D(P)=π(P)、W(P)=N/(6P) 必须分别记，不能对同一个 P 收两次益。
2. **下界随模型变，必须声明模型。** "任何方法最坏 Ω(N/p_min)" 是全称命题，Pollard rho（期望 N^1/4）、ECM（亚指数）、LLT（梅森多项式）都在类外，会被一句话打穿；本节只主张模型内两条，并显式声明类外不比较。
3. **类是改进 ≠ 可用。** N=1e12 时 T*≈2e5 次操作可用；N=1e30 时 √N=1e15 仍不可用。文档必须同时写这句，否则"复杂度跳级"会被读成"能分解密码数"。
## 增补之十二：Lehman 乘子通道读数（§2.12 待写；三条同型陷阱留痕）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 57 | 内窗写法 $\lceil N^{1/3}/(2\sqrt k)\rceil$ 总账 | python probe_lehman.py | 最坏档 $p\approx N^{1/3}$ 拟合 ops ~ N^0.486，ops/N^(1/3) 4.22→67.48（N=1e6→1e11）⇒ $\Theta(N^{1/2})$，与混合类同级、无增益 |
| 58 | 内窗写法 $\lceil N^{1/3}/(2k)\rceil$ 总账 | 同上 | 最坏档拟合 ops ~ N^0.364，ops/N^(1/3) 4.16→5.89 ⇒ $\Theta(N^{1/3}\log N)$；610 例零漏（含 450 例最坏档 margin 测试，命中均在 $d=0$） |
| 59 | $W=0$（每 k 只试 $a_0$） | python probe_lehman_one.py | 中档漏解：$p\approx N^{0.40}$ 1/60、0/60、0/60、2/30；$p\approx N^{0.45}$ 3/60、4/60、7/60、1/30 ⇒ 捷径证伪，窗口是必需项 |
| 60 | $k$ 窗余量 | python probe_lehman_margin.py | $p\approx N^{1/3}$ 档 450 例零漏、$d$ 全 0；理论 $d\approx p^2/(16q)$ 在该档 <1，故半窗亦够，但无余量 |
| 61 | 与混合类交叉 | python probe_lehman_stress.py | 四档：1e6 330 vs 1375（0.24×）、1e9 4454 vs 48773（0.09×）、1e12 56052 vs 1738436（0.03×）、1e15 675646 vs 62226154（0.01×，92×）；$\sqrt k$ 窗要到 1e18 才追平 |
| 62 | 充分性引理 | —（未立） | $W(k)=\lceil N^{1/3}/(2k)\rceil$ 对任意 $p\in(N^{1/3},\sqrt N]$ 保证 $d(k^*)\le W(k^*)$ 未证，故 $\Theta(N^{1/3}\log N)$ 标**经验上界**；§2.11 一字不动 |

三条同型陷阱（同一类错误的第三次复发，以后碰这个模型必撞）：

1. **把 $N^{1/3}$ 收两次益（计数 ≠ 总账）。** "$k$ 循环 $N^{1/3}$ 次"只是外层计数；乘子通道的总操作数是 $\sum_{k\le k^*}W(k)$。取 $W=\lceil N^{1/3}/(2\sqrt k)\rceil$ 得 $\sum = N^{1/3}\sqrt{k^*}=N^{5/6}/p$，$p\approx N^{1/3}$ 时正好 $\Theta(N^{1/2})$；取 $W=\lceil N^{1/3}/(2k)\rceil$ 才得 $\frac{N^{1/3}}{2}H_{k^*}\approx\frac{N^{1/3}}{6}\ln N$。两种写法差 $N^{1/6}$，实测 0.486 / 0.364 与两条解析式对得上。**判据：任何"每 $k$ 做 $X$ 次"的记账，必须把 $\sum_{k\le k^*}$ 真算出来，不能只报 $k^*$。**
2. **想省掉窗口。** $W=0$ 时总账 $1.18\times N^{1/3}$、四档不漂，漂亮得可疑；实测中档漏解 1–7/60。原因是命中点距 $a_0$ 的 $d\approx p^2/(16q)$：$p\approx N^{1/3}$ 时 $d<1$（故最坏档全在 $d=0$ 命中），$p\approx N^{0.45}$ 时 $d\sim N^{0.35}$，必须给窗。**判据：先测 $d$ 的形状再决定窗口，别用最坏档的 $d=0$ 去代表全档。**
3. **把"恰好守住"当"有余量"。** $k$ 窗需求 $\asymp p^2/q=N^{1/2}k^{-3/2}$，而 $k$ 窗取 $N^{1/3}/(2k)$，两者比 $N^{1/6}/(2\sqrt k)$，在 $k^*\approx N^{1/3}$ 处只剩约 2 倍。零漏解是因为该档真实 $d<1$，不是窗口富余。**判据：余量必须写成显式比值，负余量才是漏解；"跑通了"不等于"有余量"。**

口径三条：

1. 本组读数全属**乘子通道**（$4kN=a^2-b^2$、$k\le N^{1/3}$），与 §2.11 的"试除 + 单窗口"模型是两个模型、两层天花板，不叠加、不相加。
2. $\Theta(N^{1/3}\log N)$ 目前为**经验上界**（610 例），未证；在引理立起前不写进 §2.11、不改 §3。
3. 乘子通道内即使到 $N^{1/3}\log N$，仍与 rho 的 $N^{1/4}$、ECM 亚指数隔类；"类是改进 ≠ 可用"同样适用。
## 增补之十三：临界区加密扫描（引理形态修正）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 63 | 临界区加密 $p\in[3,20]\cdot N^{1/3}$ | python probe_lehman_ratio.py | 每档 24 例、两档 $N$ 共 576 例**零漏解**；实测 margin 最小 = **0**（$N=10^{9}$ 的 $c=3,4,5$；$N=10^{11}$ 的 $c=3,4,5,8,9$），从未为负 |
| 64 | 解析 $W/d$ 最低点 | 同上 | $c=8$ 处 1.07（$10^{9}$）/1.11（$10^{11}$）；$c=9$ 破 1（0.93/0.95），$c=20$ 降至 0.41/0.51 ⇒ 临界点在 $c\approx 8.5$，与 $8N^{1/3}$ 的定位一致 |
| 65 | 命中 $k$ 的冗余路径 | 同上 | $c\ge10$ 后 $k_{\rm hit}$ 中位跳离 $\mathrm{round}(q/p)$（$c=14$ 为 22、$c=16$ 为 4），margin 反而回升（7/2/3/7/12/9）⇒ 命中不止一条路径 |
| 66 | 引理形态修正 | 文档 | 不能写成"$k^{*}=\lceil q/p\rceil$ 处 $d\le W$"（$c>8.5$ 会假），必须写成"$\exists k\le k^{*}$ 使 $d(k)\le W(k)$" |

三条口径：

1. **紧区是区间不是点。** 实测 margin 触 0 出现在 $c\in[3,9]$ 整段（不是 $c=8$ 单点），说明"恰好用尽"是这一带的常态，不是个别巧合。
2. **解析比值 <1 不等于漏解。** $c\ge9$ 时解析 $W/d$ 已 <1，实测 576 例零漏；因为命中转移到别的 $k$，$d$ 也随之变。故解析式 $d\approx(\sqrt{kp}-\sqrt q)^2$ **只是单点估计，不是必备步数的下界**。
3. **引理必须是存在性形式。** "$\exists k\le k^{*}$ 使 $d(k)\le W(k)$" 才与数据一致；单点形式（钉 $\mathrm{round}(q/p)$）在 $c\approx 8.5$ 以上会假。若要给证明留严格余量，$W$ 取 $\lceil N^{1/3}/k\rceil$（常数由 $1/2$ 改 $1$），代价 $2\times$ ops、指数不变。
## 增补之十四：路径代数定位（A/B 两条 + 第三路径族）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 67 | 跳离点命中分配枚举 | python probe_lehman_paths.py | $c=14$（$N{=}10^{9}$）$k_{\rm hit}{=}22$ vs $\mathrm{round}(q/p){=}5$；$c=16$（$N{=}10^{11}$）$k_{\rm hit}{=}74$ vs $19$。命中的是 $uv=(4q)(kp)$ 这一分配（$k\approx 4q/p$），不是 $(2kp)(2q)$ |
| 68 | 路径 B 的 $d$ 公式对位 | 同上 | 实例 $p{=}14173,q{=}76907,k{=}22$：$u{=}4q{=}307628$、$v{=}kp{=}311806$、gap$=4178$；$d\approx \mathrm{gap}^2/(32q)=6.9$，实测 $d=7$ |
| 69 | 两路径覆盖区间 | 解析（$W{=}\lceil N^{1/3}/k\rceil$） | A：$W/d\approx 16N^{1/3}/p$，覆盖 $p\lesssim16N^{1/3}$；B：$W/d\approx 32N^{1/3}/p$，覆盖 $p\lesssim32N^{1/3}$；并集到 $32N^{1/3}$ |
| 70 | 取用版常数 1 的余量 | python probe_lehman_bigwin.py | 11 档中 9 档 margin 严格正；$c=3$、$c=5$（$N{=}10^{9}$）仍触 0 ⇒ "2× 常数换严格余量"**未成立**；实测代价 1.59–1.94× |
| 71 | 覆盖缝隙补测 | python probe_lehman_gap.py | $N{=}10^{13}$、$c\in\{20,30,45,70,100,140\}$ 共 48 例**零漏**；$c{=}20$ 走 B（$k{=}218\approx\mathrm{round}(4q/p){=}217$）、$c{=}30$ 回到 A（$k{=}24$）、$c\ge45$ 全部落到第三路径 |
| 72 | 第三路径族 | 同上 | $c\ge45$ 的命中分配无法用 $k$ 原子的二分匹配（标签"?"），因为 $k$ 自身可拆（如 $k{=}172{=}4\cdot43$）⇒ 路径族 = $\{2,2\}\cup k$ 的素因子在全分配上的所有二分组 |

三条口径：

1. **路径必须用分配式命名**：A $=(2kp,\,2q)$、B $=(4q,\,kp)$，不写"某条路径""伴生对"这类模糊说法；第三路径族暂记作 $\mathrm{Split}(k)$。
2. **覆盖边界只认实测＋公式**：$c\lesssim8$（A）、$c\lesssim32$（B）、$c\in[45,140]$ 实测零漏但走 $\mathrm{Split}(k)$。不许把"实测到 140"写成"覆盖到 $N^{1/6}$"。
3. **取用版常数未定**：$W=\lceil N^{1/3}/k\rceil$ 仍有触 0 档，故不得把"常数加倍即得严格余量"当成已成立结论写入 §2.12。

标签器待办：$\mathrm{Split}(k)$ 的命名需按 $k$ 的素因子枚举（当前标签器把 $k$ 当原子，$c\ge45$ 全落 "?"）。
## 增补之十五：第三族的精确形状（k=172 靶子拆解）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 73 | 标签器升级 | python probe_lehman_split.py | 把 $k$ 拆成素因子后再枚举 $\{2,2\}\cup\mathrm{Fact}(k)\cup\{p,q\}$ 的全部二分组；$k{=}172$ 的 $\mathrm{Fact}=[2,2,43]$ |
| 74 | 靶子精确解 | 同上 | 实例 $p{=}988877,\ q{=}10618117,\ k{=}172$：实测 $(u,v)=(84{,}944{,}936,\ 85{,}043{,}422)=(8q,\ 86p)$，$uv=688pq=4kpq$ ✓；平衡条件 $k_a/k_b=4/43=0.0930$ vs $p/q=0.0931$ |
| 75 | 第三族形状 | 同上 | $\big(2k_aq,\ 2k_bp\big)$，$k_ak_b=k$；即 $k$ 拆分后与 $p,q$ **交叉**配对（A 是不拆且 $k$ 归 $p$，B 是 $2,2$ 全归 $q$） |
| 76 | 候选族格 | 解析 | 两条轴：两个 $2$ 的归属（$2^2=4$ 种）× $k$ 的拆分（$\tau(k)$ 种）⇒ 至多 $4\tau(k)$ 条候选；A/B 是 $k$ 不拆时的两幅投影 |
| 77 | 待证事项 | — | "$\exists$ 归属与拆分使 $\mathrm{gap}\le W$" 未证；$4\tau(k)$ 只是候选计数上界，**不是必有命中的保证** |

三条口径：

1. **族一律用分配式写**：A $=(2kp,2q)$、B $=(4q,kp)$、C $=(2k_aq,2k_bp)$（$k_ak_b{=}k$）。不许写"A/B 之外还有别的"这类含糊话，第三族的正式名字等存在性证明出来再定。
2. **靶子等式要抄进文档**：$u=8q$、$v=86p$、$uv=688pq=4kpq$、$k_a/k_b=4/43=0.0930$ vs $p/q=0.0931$——这四行是第三族存在的硬证据，缺一行就变成断言。
3. **$4\tau(k)$ 是计数不是保证**：候选条数上界不等于命中存在性；引理未证前只能说"实测零漏、候选格已刻画"。

观察备查：$c{=}30$ 时命中回到 A（$k{=}24{=}\mathrm{round}(q/p)$），说明"谁救场"由 $q/p$ 的分数部分与 $k$ 的因子结构共同决定，不存在按 $c$ 单调切换的族序。
## 增补之十六：紧档"触 0"是扫描顺序现象；C 族未提供额外余量（负结论）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 78 | 覆盖 oracle（存在性口径） | python probe_lehman_cfamily.py | $c\in\{3,5,8\}$、$N\in\{10^9,10^{11}\}$、每格 10 例：**全部存在** $k\le N^{1/3}$ 与拆分使 margin $=W-d>0$（实测 8–64），无一例 margin $\le0$ |
| 79 | 与算法实测对照 | 同上 vs `probe_lehman_bigwin.py` | 算法在 $c=3,5$ 触 0，但 oracle 同格有 9–25 的余量 ⇒ **"触 0"是扫描顺序现象（先撞紧的那条），不是覆盖缺口** |
| 80 | C 族是否补位（负结论） | 同上 | C 的最佳 margin 与 A/B **逐行完全相同**；取到最优的拆分恒为退化情形 $k_a{=}1$（即 B，$a{=}q+kp$）或 $k_b{=}1$（即 A）⇒ **"用 C 族翻正紧档"的假设不成立** |
| 81 | $\varepsilon$ 实测尺度 | 同上 | $\varepsilon_{\min}=\min|k_aq-k_bp|$ 在 $k\le N^{1/3}$ 上取值：$\varepsilon_{\min}/p\in[0.0085,\,0.42]$，均值约 0.2 ⇒ 与平凡舍入界 $\varepsilon\le p/2$ 同量级，**没有更细的逼近结构可用** |
| 82 | 待算清的不等式 | — | 覆盖条件 $\varepsilon\le 2\sqrt{qN^{1/3}k_a/k}$ 与可用界 $\varepsilon\le p/2$ 联立，平凡链只覆盖 $c\lesssim2.5$，与实测覆盖到 $c=140$ 不符 ⇒ 说明实测覆盖靠的是 $d$ 与 $W$ 的**常数比**，不是 $\varepsilon$ 更小；此处账未算清，标记为下一个待办 |

三条口径：

1. **两个 margin 不许混用**：算法在首个命中 $k$ 处的 margin（会触 0）与"存在某个 $k$ 的 margin"（oracle，8–64）是两个量；引理只需存在性，故不得用前者否定覆盖，也不得用后者冒充算法表现。
2. **C 族不许写成"补位者"**：实测 C 的最优与 A/B 相同，赢家恒为退化拆分（$k_a{=}1$ 或 $k_b{=}1$）。C 的存在性证据（$k{=}172$ 靶子）仍成立，但"它负责补紧档"这句话不成立。
3. **$\varepsilon$ 不作为改进方向**：实测 $\varepsilon_{\min}/p$ 与平凡界同量级，引理的紧点必须落在 $d\approx\varepsilon^2/(4k_aq)$ 与 $W=\lceil N^{1/3}/(k_ak_b)\rceil$ 的**常数比**上，不能寄望于更细的丢番逼近。
## 增补之十七：命中在平衡点，不是"小 k 大窗"（假设被否）

| # | 项 | 命令 | 结果 |
| --- | --- | --- | --- |
| 83 | 命中 $k$ 相对平衡点 | python probe_lehman_smallk.py | $k_{\rm hit}/k_{\rm bal}$（$k_{\rm bal}{=}\mathrm{round}(q/p)$）在 42 例中 **40 例 = 1.00**，2 例 0.99；仅 $c{=}45$ 档出现 5.0/10.5 的偏移（$k_{\rm hit}{=}10,21$ vs $k_{\rm bal}{=}2$） |
| 84 | 精确 $W/d$ 逐档最小 | 同上（$W{=}\lceil N^{1/3}/k\rceil$，$d$ 精确整数式） | $c{=}2$：1.00；$c{=}3$：1.29；$c{=}5$：1.39；$c{=}8$：1.33；$c{=}14$：1.59；$c{=}20$：2.55；$c{=}45$：1.11 —— **全 $\ge1$**，最紧 1.00–1.6 |
| 85 | "小 $k$ 大窗容错"假设 | 同上 | **否**。命中就在平衡点，扫描并未靠大窗捡漏；$W\propto1/k$ 的大窗只在 $k\ll k_{\rm bal}$ 时存在，而那一段实测不出命中 |
| 86 | 近似链的 $c\lesssim2.5$ 阈值 | 同上 | 用精确整数式后，$c$ 到 100 仍有 $W/d\ge1$ ⇒ 该阈值来自 $d\approx\varepsilon^2/(4k_aq)$ 的近似误差，**作废**，不得再引用 |
| 87 | 遗留待归类 | 同上 | $c{=}45$ 档 $k_{\rm hit}{=}10,21$（$k_{\rm bal}{=}2$，$4q/p\approx9$）：$10$ 贴 B 的边缘、$21\approx2\times$B，未归入 A/B/C 任何一式，单独记账待归类 |

三条口径：

1. **$W/d$ 的最小值按档记**，不许用单一常数报覆盖率（$c{=}2$ 是 1.00、$c{=}20$ 是 2.55，差 2.5 倍）。
2. **近似式停用**：$\varepsilon$ 链给出的阈值（$c\lesssim2.5$）与精确整数式（$\ge100$）矛盾，一律以整数式为准，$\varepsilon$ 链只保留作直觉。
3. **$k_{\rm hit}\approx k_{\rm bal}$ 是实测事实**，故引理的主战场就是 $k{=}\mathrm{round}(q/p)$ 处的那一个不等式；$c{=}45$ 的偏移档另立条目，不许并进主链。