/-
  老陈模幂轨道分解 —— 框架形式化层（Charter v1.0）

  本文件只做一件事：把知识框架里"必须守住的硬定理"逐条落成 Lean 声明，
  并与 `LaoChenOrbit.lean` 已有的轨道结果对接。

  分层原则（与框架第八节一致）：
    · 硬定理层 —— 下面的 theorem，全部真证明，0 sorry；
    · 数据定义层 —— Fingerprint / LedgerRow，是可计算的定义，不是定理；
    · 经验层 —— EmpiricalCell 只带证据标签，永不出现在定理位置。
  经验下沿（min_b、min(a/√N)、A/B 搜索优势）不得升格为定理，本文件不予证明。
-/
import LaoChenOrbit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LaoChen
namespace Charter

/-! ## 第一层：3k 大轨道与 6k±1 网格 -/

/-- A 组对应 6k−1，B 组对应 6k+1。分组只看模 6。 -/
inductive Channel
  | A
  | B
  deriving DecidableEq, Repr

/-- 由 N 读出组标记；落在 6k±1 之外返回 none（该数不必再谈分组）。 -/
def channelOf (N : ℕ) : Option Channel :=
  if N % 6 = 1 then some Channel.B
  else if N % 6 = 5 then some Channel.A
  else none

/-- 硬定理 1.1（必要性）：大于 3 的素数必落在 6k±1 上。 -/
theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp2' : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h1 <;> omega
  omega

/-- 硬定理 1.2（逆否，即框架里那条"硬结论"）：不在 6k±1 上的数一定不是素数。 -/
theorem not_prime_of_bad_channel {n : ℕ} (h3 : 3 < n)
    (h1 : n % 6 ≠ 1) (h5 : n % 6 ≠ 5) : ¬ n.Prime := by
  intro hp
  rcases prime_mod_six hp h3 with h | h
  · exact h1 h
  · exact h5 h

/-- 硬定理 1.3：A/B 分组与模 3 的轨道锁完全一致（B 组 ⟹ N≡1 mod 3）。 -/
theorem channel_B_mod3 {N : ℕ} (h : N % 6 = 1) : N % 3 = 1 := by omega

/-- 硬定理 1.4：A 组 ⟹ N≡2 mod 3，即轨道 b²≡N−1 落在 1，与 B 组分开。 -/
theorem channel_A_mod3 {N : ℕ} (h : N % 6 = 5) : N % 3 = 2 := by omega

/-- 分组只决定搜索优先级，不排除另一侧通道：两个组都仍是同一条轨道。 -/
theorem group_does_not_change_orbit {N : ℕ} (h : channelOf N = some Channel.A ∨
    channelOf N = some Channel.B) : N % 3 ≠ 0 := by
  rcases h with h | h
  · unfold channelOf at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · omega
      · exact absurd h (by simp)
  · unfold channelOf at h
    split at h
    · omega
    · split at h <;> exact absurd h (by simp)

/-! ## 第三层：差幂恒等式 N = a² − b² 的基本约束 -/

/-- 硬定理 3.1：b ≥ 1 时 a² 严格大于 N，即 a > √N（平方形式，不引入实数）。 -/
theorem sq_gt_sqrt {N a b : ℕ} (hb : 1 ≤ b) (h : a ^ 2 = N + b ^ 2) : N < a ^ 2 := by
  nlinarith

/-- 硬定理 3.2：平凡解唯一。a−b=1 时必有 2a = N+1，即 a=(N+1)/2、b=(N−1)/2。 -/
theorem trivial_pair {N a b : ℕ} (hab : a = b + 1) (h : a ^ 2 = N + b ^ 2) :
    2 * a = N + 1 := by
  subst hab
  nlinarith

/-- 硬定理 3.3：N 奇时因子对两数皆奇（即 x,y 同奇偶的"同奇"分支）。 -/
theorem pair_odd {N u v : ℕ} (hN : Odd N) (h : u * v = N) : Odd u ∧ Odd v := by
  have h' : Odd (u * v) := h ▸ hN
  exact Nat.odd_mul.mp h'

/-! ## 第四层：a 的上沿由最小因子对给出 -/

/-- 硬定理 4.1：任一非平凡解的 a 都不超过最小因子对给出的上沿（平方形式）。 -/
theorem amax_sq_bound {N : ℕ} (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0)
    (hcomp : IsCompositeN N) {a b : ℕ} (hb : b ≤ a) (hsq : a ^ 2 = N + b ^ 2)
    (hnt : 1 < a - b) :
    a ^ 2 ≤ N + ((N / N.minFac - N.minFac) / 2) ^ 2 := by
  have hbnd := b_le_minFac_bound hN hodd h3 hcomp hb hsq hnt
  nlinarith

/-- 硬定理 4.2：该上沿确实被取到，故 a_max 恰为最小因子对那一支。 -/
theorem amax_attained {N : ℕ} (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0)
    (hcomp : IsCompositeN N) :
    ∃ a : ℕ, a ^ 2 = N + ((N / N.minFac - N.minFac) / 2) ^ 2 := by
  obtain ⟨a, -, ha, -⟩ := minFac_sol_attained hN hodd h3 hcomp
  exact ⟨a, ha⟩

/-! ## 第四层补充：a 的窗口宽度（定量版）

    a 落在 [√N, (p+N/p)/2]。窗口宽度不是常数，而是 (√q − √p)²/2，
    q = N/p。因子越均衡，窗口越窄；p 小时窗口可宽。 -/

/-- 硬定理 4.3：由 N ≤ a² 得 √N ≤ a。 -/
theorem sqrt_le_of_le_sq {N a : ℕ} (h : (N : ℝ) ≤ (a : ℝ) ^ 2) :
    Real.sqrt (N : ℝ) ≤ (a : ℝ) := by
  have h0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
  calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((a : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = (a : ℝ) := Real.sqrt_sq h0

/-- 硬定理 4.4：由 a² ≤ X 得 a ≤ √X。 -/
theorem le_sqrt_of_sq_le {X a : ℕ} (h : (a : ℝ) ^ 2 ≤ (X : ℝ)) :
    (a : ℝ) ≤ Real.sqrt (X : ℝ) := by
  have h0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
  calc (a : ℝ) = Real.sqrt ((a : ℝ) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt h

/-- 硬定理 4.5：窗口宽度的代数恒等式。 -/
theorem window_width {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p + q) / 2 - Real.sqrt (p * q) = (Real.sqrt q - Real.sqrt p) ^ 2 / 2 := by
  rw [Real.sqrt_mul hp]
  have hp' : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have hq' : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q]

/-- 硬定理 4.6：把 p 取成 N 的最小素因子，窗口宽度 = (√(N/p) − √p)²/2。 -/
theorem window_width_minFac {N : ℕ} (_hN : 0 < N) :
    ((N.minFac : ℝ) + ((N / N.minFac : ℕ) : ℝ)) / 2 - Real.sqrt (N : ℝ)
      = (Real.sqrt ((N / N.minFac : ℕ) : ℝ) - Real.sqrt (N.minFac : ℝ)) ^ 2 / 2 := by
  have hp : (0 : ℝ) ≤ (N.minFac : ℝ) := by positivity
  have hq : (0 : ℝ) ≤ ((N / N.minFac : ℕ) : ℝ) := by positivity
  have hmul : (N.minFac : ℝ) * ((N / N.minFac : ℕ) : ℝ) = (N : ℝ) := by
    have h := Nat.mul_div_cancel' (Nat.minFac_dvd N)
    have hcast : ((N.minFac * (N / N.minFac) : ℕ) : ℝ) = (N : ℝ) := by rw [h]
    push_cast at hcast
    exact hcast
  have hw := window_width hp hq
  rw [hmul] at hw
  exact hw

/-- 硬定理 4.7：因子比不超过 4（q ≤ 4p）时，窗口宽度不超过 p/2；
    因 p ≤ √N，这就是"均衡分支窗口宽 O(√N)"的精确定量。 -/
theorem window_le_half {p q : ℝ} (hp : 0 ≤ p) (_hq : 0 ≤ q) (h4 : q ≤ 4 * p) :
    (Real.sqrt q - Real.sqrt p) ^ 2 / 2 ≤ p / 2 := by
  have hq2 : Real.sqrt q ≤ 2 * Real.sqrt p := by
    have h1 : Real.sqrt q ≤ Real.sqrt (4 * p) := Real.sqrt_le_sqrt h4
    have h4s : Real.sqrt (4 : ℝ) = 2 := by
      have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4eq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt (4 * p) = 2 * Real.sqrt p := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4s]
    rwa [h2] at h1
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hp' : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have key : Real.sqrt q * Real.sqrt q ≤ Real.sqrt q * (2 * Real.sqrt p) :=
    mul_le_mul_of_nonneg_left hq2 hsq
  nlinarith [key, hp', hsp, hsq]

/-! ## 第九层：3-轨道钉死（A/B 双向的模 3 依据） -/

/-- 辅助：3 | x² ⟹ 3 | x。 -/
theorem three_dvd_of_sq_mod_three_zero {x : ℕ} (h : x ^ 2 % 3 = 0) : 3 ∣ x := by
  exact Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)

/-- 硬定理 9.1（B 向钉死）：N ≡ 1 (mod 6) 时，任何轨道解的 b 都被 3 整除。 -/
theorem three_dvd_b_of_mod_six_one {N a b : ℕ} (hN : N % 6 = 1) (h : a ^ 2 = N + b ^ 2) :
    3 ∣ b := by
  apply three_dvd_of_sq_mod_three_zero
  have ha := sq_mod_three a
  have hb := sq_mod_three b
  have hN3 : N % 3 = 1 := channel_B_mod3 hN
  have hmod : a ^ 2 % 3 = (N + b ^ 2) % 3 := by rw [h]
  rw [Nat.add_mod, hN3] at hmod
  omega

/-- 硬定理 9.2（A 向钉死）：N ≡ 5 (mod 6) 时，任何轨道解的 a 都被 3 整除。 -/
theorem three_dvd_a_of_mod_six_five {N a b : ℕ} (hN : N % 6 = 5) (h : a ^ 2 = N + b ^ 2) :
    3 ∣ a := by
  apply three_dvd_of_sq_mod_three_zero
  have ha := sq_mod_three a
  have hb := sq_mod_three b
  have hN3 : N % 3 = 2 := channel_A_mod3 hN
  have hmod : a ^ 2 % 3 = (N + b ^ 2) % 3 := by rw [h]
  rw [Nat.add_mod, hN3] at hmod
  omega

/-- 硬定理 9.3：任一平方数模 8 只能取 0、1、4。 -/
theorem sq_mod_eight (k : ℕ) : k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by
  set r := k % 8 with hr
  have hr8 : r < 8 := by rw [hr]; exact Nat.mod_lt _ (by norm_num)
  have h : k ^ 2 % 8 = r ^ 2 % 8 := by rw [hr, Nat.pow_mod]
  rw [h]
  interval_cases r <;> norm_num

/-- 硬定理 9.4（三通道）：(3k)² 模 24 只能落在 0、9、12 三个值上。

    注意：**不是**两个值。k=2 时 (3·2)²=36，36 mod 24 = 12。
    三值分别对应 3k 的三种奇偶/模 12 状态，这正是"三通道"的准确形式。 -/
theorem sq_three_mod_24 (k : ℕ) :
    (3 * k) ^ 2 % 24 = 0 ∨ (3 * k) ^ 2 % 24 = 9 ∨ (3 * k) ^ 2 % 24 = 12 := by
  have hsq : (3 * k) ^ 2 = 9 * (k ^ 2) := by ring
  rw [hsq]
  rcases sq_mod_eight k with h | h | h
  · left
    obtain ⟨m, hm⟩ : 8 ∣ k ^ 2 := Nat.dvd_of_mod_eq_zero h
    rw [hm]
    omega
  · right; left
    have hd := Nat.div_add_mod (k ^ 2) 8
    rw [h] at hd
    rw [← hd]
    omega
  · right; right
    have hd := Nat.div_add_mod (k ^ 2) 8
    rw [h] at hd
    rw [← hd]
    omega

/-- 硬定理 9.5：k 为奇数时 (3k)² ≡ 9 (mod 24)，即"中间那条通道"。 -/
theorem sq_three_mod_24_of_odd {k : ℕ} (hk : Odd k) : (3 * k) ^ 2 % 24 = 9 := by
  obtain ⟨m, rfl⟩ := hk
  have hsq : (3 * (2 * m + 1)) ^ 2 = 36 * m * m + 36 * m + 9 := by ring
  rw [hsq]
  have heven : (2 : ℕ) ∣ m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (m + 1), by rw [ht]; ring⟩
    · refine ⟨m * (t + 1), ?_⟩
      rw [ht]; ring
  obtain ⟨t, ht⟩ := heven
  have h36 : 36 * m * m + 36 * m = 72 * t := by
    have : 36 * m * m + 36 * m = 36 * (m * (m + 1)) := by ring
    rw [this, ht]; ring
  rw [h36]
  omega

/-! ## 第十层：跳步 —— 相邻候选之间无解 -/

/-- 辅助：3 | b ⟹ 9 | b²。 -/
theorem nine_dvd_sq_of_three_dvd {b : ℕ} (h : 3 ∣ b) : 9 ∣ b ^ 2 := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t ^ 2, by ring⟩

/-- 硬定理 10.1（B 组的模 9 必要条件）：b 被 3 整除时，a² ≡ N (mod 9)。

    这是 `b = 3t` 代入 `a² = N + 9t²` 的真正内容——不是"步长"，是 a² 被钉在 N 的模 9 余类上。 -/
theorem orbit_mod_nine {N a b : ℕ} (h : a ^ 2 = N + b ^ 2) (hb : 3 ∣ b) :
    a ^ 2 % 9 = N % 9 := by
  have h9 : b ^ 2 % 9 = 0 := Nat.mod_eq_zero_of_dvd (nine_dvd_sq_of_three_dvd hb)
  rw [h, Nat.add_mod, h9, Nat.add_zero,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))]

/-- 硬定理 10.2（A 组跳步）：N ≡ 5 (mod 6) 时，两个相邻候选 a 之间不存在任何解。

    注意可变的是 **a**，不是 b。A 组的 3 约束落在 a 上，故 a 的枚举可以安全地以 3 为步长。 -/
theorem group_A_stride {N a b : ℕ} (hN : N % 6 = 5) (h : a ^ 2 = N + b ^ 2) :
    ∀ a', a < a' → a' < a + 3 → ¬ ∃ b', a' ^ 2 = N + b' ^ 2 := by
  intro a' h1 h2 ⟨b', hb'⟩
  have h3 : 3 ∣ a' := three_dvd_a_of_mod_six_five hN hb'
  have h3a : 3 ∣ a := three_dvd_a_of_mod_six_five hN h
  omega

/-- 硬定理 10.3（B 组跳步）：N ≡ 1 (mod 6) 时，两个相邻候选 b 之间不存在任何解。

    注意可变的是 **b**，不是 a。B 组的 3 约束落在 b 上——这正是两组不对称的地方。 -/
theorem group_B_stride {N a b : ℕ} (hN : N % 6 = 1) (h : a ^ 2 = N + b ^ 2) :
    ∀ b', b < b' → b' < b + 3 → ¬ ∃ a', a' ^ 2 = N + b' ^ 2 := by
  intro b' h1 h2 ⟨a', ha'⟩
  have h3 : 3 ∣ b' := three_dvd_b_of_mod_six_one hN ha'
  have h3b : 3 ∣ b := three_dvd_b_of_mod_six_one hN h
  omega

/-- 硬定理 10.4（区间计数）：[0, 3n) 内 3 的倍数恰有 n 个。 -/
theorem card_multiples_of_three (n : ℕ) :
    ((Finset.range (3 * n)).filter (fun x => 3 ∣ x)).card = n := by
  have hset : (Finset.range (3 * n)).filter (fun x => 3 ∣ x)
      = (Finset.range n).image (fun k => 3 * k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, k, rfl⟩
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, k, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun a' b' hab => by omega)]
  exact Finset.card_range n

/-- 硬定理 10.5（步长比）：区间 [0, 3n) 上，跳步法的试除次数恰为盲扫的三分之一。 -/
theorem stride_ratio (n : ℕ) :
    ((Finset.range (3 * n)).filter (fun x => 3 ∣ x)).card * 3 = 3 * n := by
  rw [card_multiples_of_three]
  ring

/-! ## 第十一层：模 9 筛 × 3-通道跳步 = 加速搜索 -/

/-- A 组候选序列：从 a₀ 起、步长 3、共 n 项，覆盖区间 `[a₀, a₀+3n)`。 -/
def scanA (a0 n : ℕ) : List ℕ := (List.range n).map (fun t => a0 + 3 * t)

/-- B 组候选序列：从 b₀ 起、步长 3、共 n 项。 -/
def scanB (b0 n : ℕ) : List ℕ := (List.range n).map (fun t => b0 + 3 * t)

/-- 硬定理 11.1（枚举长度）：候选序列长度恰为 n。 -/
theorem scanA_length (a0 n : ℕ) : (scanA a0 n).length = n := by
  simp [scanA]

theorem scanB_length (b0 n : ℕ) : (scanB b0 n).length = n := by
  simp [scanB]

/-- 硬定理 11.2（覆盖宽度）：n 项候选铺满 3n 宽的区间，密度恰为 1/3。 -/
theorem scanA_span (a0 n : ℕ) : (scanA a0 n).length * 3 = 3 * n := by
  rw [scanA_length]
  ring

/-- 硬定理 11.3（A 组完备性）：a₀ 已对齐 3 时，区间 `[a₀, a₀+3n)` 内任何真解 a 必被扫到。
    这是"跳步不出错"的完整陈述——不是"大概不丢"，是不丢。 -/
theorem scanA_complete {N a b a0 n : ℕ} (hN : N % 6 = 5) (h : a ^ 2 = N + b ^ 2)
    (ha0 : 3 ∣ a0) (hlo : a0 ≤ a) (hhi : a < a0 + 3 * n) :
    a ∈ scanA a0 n := by
  have h3a : 3 ∣ a := three_dvd_a_of_mod_six_five hN h
  obtain ⟨u, hu⟩ := h3a
  obtain ⟨v, hv⟩ := ha0
  have hlt : u - v < n := by omega
  simp only [scanA]
  exact List.mem_map.mpr ⟨u - v, List.mem_range.mpr hlt, by omega⟩

/-- 硬定理 11.4（B 组完备性）：b₀ 已对齐 3 时，区间内任何真解 b 必被扫到。 -/
theorem scanB_complete {N a b b0 n : ℕ} (hN : N % 6 = 1) (h : a ^ 2 = N + b ^ 2)
    (hb0 : 3 ∣ b0) (hlo : b0 ≤ b) (hhi : b < b0 + 3 * n) :
    b ∈ scanB b0 n := by
  have h3b : 3 ∣ b := three_dvd_b_of_mod_six_one hN h
  obtain ⟨u, hu⟩ := h3b
  obtain ⟨v, hv⟩ := hb0
  have hlt : u - v < n := by omega
  simp only [scanB]
  exact List.mem_map.mpr ⟨u - v, List.mem_range.mpr hlt, by omega⟩

/-- 硬定理 11.5（B 组：模 9 筛是冗余的）：枚举 b 且 3|b 时，a² ≡ N (mod 9) 自动成立，
    不需要再对 a 做一次模 9 过滤。 -/
theorem scanB_mod_nine {N a b : ℕ} (hb : b % 3 = 0) (h : a ^ 2 = N + b ^ 2) :
    a ^ 2 % 9 = N % 9 :=
  orbit_mod_nine h (Nat.dvd_of_mod_eq_zero hb)

/-- 硬定理 11.6（A 组：模 9 筛落在 b 身上）：枚举 a 且 3|a 时，b² 的模 9 余类被 N 唯一钉死。
    这是 A 组在算平方根之前的快速失败判据。 -/
theorem scanA_mod_nine {N a b : ℕ} (ha : 3 ∣ a) (h : a ^ 2 = N + b ^ 2) :
    b ^ 2 % 9 = (9 - N % 9) % 9 := by
  have ha9 : a ^ 2 % 9 = 0 := Nat.mod_eq_zero_of_dvd (nine_dvd_sq_of_three_dvd ha)
  have hsum : (N % 9 + b ^ 2 % 9) % 9 = 0 := by
    rw [← Nat.add_mod, ← h, ha9]
  omega

/-- 硬定理 11.7（B 组总候选数）：只需要 `⌈(σ+1)/3⌉` 项就覆盖 `[0, σ]` 内的全部真解。
    这是"σ 步压到 σ/3"的完整陈述，与推论 4.5 的 σ=(N/u*−u*)/2 直接相乘即得总代价。 -/
theorem scanB_covers {N a b σ : ℕ} (hN : N % 6 = 1) (h : a ^ 2 = N + b ^ 2)
    (hb : b ≤ σ) : b ∈ scanB 0 ((σ + 3) / 3) := by
  have h3 : 3 ∣ 0 := dvd_zero 3
  have hlt : b < 0 + 3 * ((σ + 3) / 3) := by omega
  exact scanB_complete hN h h3 (Nat.zero_le b) hlt

/-- 硬定理 11.8（A 组总候选数）：`a₀` 对齐 3、区间宽 σ 时，`⌈(σ+1)/3⌉` 项覆盖全部真解。 -/
theorem scanA_covers {N a b σ a0 : ℕ} (hN : N % 6 = 5) (h : a ^ 2 = N + b ^ 2)
    (ha0 : 3 ∣ a0) (hlo : a0 ≤ a) (hhi : a ≤ a0 + σ) :
    a ∈ scanA a0 ((σ + 3) / 3) := by
  have hlt : a < a0 + 3 * ((σ + 3) / 3) := by omega
  exact scanA_complete hN h ha0 hlo hlt

/-! ## 第五层：六模指纹 —— 可计算定义与有限性 -/

/-- 六模指纹向量：六个**分量** `(N mod 6, 8, 12, 24, 36, 48)`。

    字段名用 `modN` 而不是 `mN`：每个字段只是"在模 N 上的余数"这一分量，
    不是"N 是六模的底"。六模的最小公共底是 **144**（见 `fingerprint_eq_of_modEq`）；
    分层是 `{6,8,12,24}` → **24**，加 36 → **72**，再加 48 → **144**。
    `mod48` 单独存在只是因为 48 是六模之一，不是因为它能定六模（36 ∤ 48）。 -/
structure Fingerprint where
  mod6 : ℕ
  mod8 : ℕ
  mod12 : ℕ
  mod24 : ℕ
  mod36 : ℕ
  mod48 : ℕ
  deriving DecidableEq, Repr

/-- 指纹算子。 -/
def fingerprint (N : ℕ) : Fingerprint :=
  ⟨N % 6, N % 8, N % 12, N % 24, N % 36, N % 48⟩

/-- 硬定理 5.1（有限性来源）：N ≡ M (mod 144) 时六模指纹完全相同。
    lcm(6,8,12,24,36,48) = 144，故指纹只有至多 144 类。 -/
theorem fingerprint_eq_of_modEq {N M : ℕ} (h : N ≡ M [MOD 144]) :
    fingerprint N = fingerprint M := by
  have h6 : N % 6 = M % 6 := by
    rw [← Nat.mod_mod_of_dvd N (show 6 ∣ 144 by norm_num), h,
      Nat.mod_mod_of_dvd M (show 6 ∣ 144 by norm_num)]
  have h8 : N % 8 = M % 8 := by
    rw [← Nat.mod_mod_of_dvd N (show 8 ∣ 144 by norm_num), h,
      Nat.mod_mod_of_dvd M (show 8 ∣ 144 by norm_num)]
  have h12 : N % 12 = M % 12 := by
    rw [← Nat.mod_mod_of_dvd N (show 12 ∣ 144 by norm_num), h,
      Nat.mod_mod_of_dvd M (show 12 ∣ 144 by norm_num)]
  have h24 : N % 24 = M % 24 := by
    rw [← Nat.mod_mod_of_dvd N (show 24 ∣ 144 by norm_num), h,
      Nat.mod_mod_of_dvd M (show 24 ∣ 144 by norm_num)]
  have h36 : N % 36 = M % 36 := by
    rw [← Nat.mod_mod_of_dvd N (show 36 ∣ 144 by norm_num), h,
      Nat.mod_mod_of_dvd M (show 36 ∣ 144 by norm_num)]
  have h48 : N % 48 = M % 48 := by
    rw [← Nat.mod_mod_of_dvd N (show 48 ∣ 144 by norm_num), h,
      Nat.mod_mod_of_dvd M (show 48 ∣ 144 by norm_num)]
  simp only [fingerprint, Fingerprint.mk.injEq]
  exact ⟨h6, h8, h12, h24, h36, h48⟩

/-- 硬定理 5.2：任意样本集的指纹像的势不超过 144。
    这把"指纹台账"从"无穷多样本"压成"有限张表"。 -/
theorem fingerprint_card_le (s : Finset ℕ) : (s.image fingerprint).card ≤ 144 := by
  have hsub : s.image fingerprint ⊆ (Finset.range 144).image fingerprint := by
    intro x hx
    simp only [Finset.mem_image] at hx ⊢
    obtain ⟨n, -, rfl⟩ := hx
    refine ⟨n % 144, Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
    have hmodeq : n ≡ n % 144 [MOD 144] := (Nat.mod_mod n 144).symm
    exact (fingerprint_eq_of_modEq hmodeq).symm
  calc (s.image fingerprint).card
      ≤ ((Finset.range 144).image fingerprint).card := Finset.card_le_card hsub
    _ ≤ (Finset.range 144).card := Finset.card_image_le
    _ = 144 := by simp

/-! ## 第六层：台账字段（定稿 schema，防止字段漂移） -/

/-- 台账一行。字段与框架第九节一一对应，不多不少。 -/
structure LedgerRow where
  /-- 指纹向量 -/
  fp : Fingerprint
  /-- 样本数量 -/
  samples : ℕ
  /-- 组内最小 a -/
  minA : ℕ
  /-- 组内最小 b -/
  minB : ℕ
  /-- min(a/√N) 的有理下沿 -/
  ratioA : ℚ
  /-- min(b/√N) 的有理下沿 -/
  ratioB : ℚ
  /-- 组标记 -/
  channel : Channel
  /-- 样本是否为完全平方数 -/
  square : Bool
  /-- 命中次数 -/
  hits : ℕ
  /-- 未命中次数 -/
  misses : ℕ

/-! ## 第七层：经验层的隔离装置

    下面的 EmpiricalCell 只装数据，不装定理。任何"下沿""优势"的说法
    以 EmpiricalCell 形式存放，类型系统上就不可能与 theorem 混淆。
    严禁为其补一条 axiom 或 sorry 来"证明"经验规律。 -/

/-- 证据状态。proved 仅指本文件与 LaoChenOrbit 中的 theorem，其余不得引用为已证。 -/
inductive Evidence
  | proved
  | measured
  | conjectured
  deriving DecidableEq, Repr

/-- 经验数据格：指纹 × 字段名 × 数值 × 证据状态。 -/
structure EmpiricalCell where
  fp : Fingerprint
  field : String
  value : ℚ
  evidence : Evidence

end Charter
end LaoChen


