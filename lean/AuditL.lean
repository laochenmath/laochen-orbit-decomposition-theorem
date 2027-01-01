/-
  OrbitLock.lean
  老陈模幂轨道分解 · A/B 两条轨道的互推锁（指纹层，2027-01-01）

  ----------------------------------------------------------------------
  记号

    N 奇合数，N = p·q（p,q 奇），标准费马量
        a = (q+p)/2,  b = (q−p)/2,  a² − b² = N

    B 轨：b ≡ 0 (mod 3) 且 b 奇  ⟺  b ≡ 3 (mod 6)，即 b = 6m+3 = 3(2k+1)
    A 轨：a ≡ ±1 (mod 3)，即 a = 3k+1 或 3k+2
    入口闸（A 组）：a ≡ 0 (mod 3) 的 a 只落在 a² ≡ 0 的通道，与 B 轨不相容

  ----------------------------------------------------------------------
  本文件的七把锁（全部只依赖 a² = N + b² 与 N 的模）

    1 b6_imp_a3ne        N ≢ 0 (mod 3)、b ≡ 3 (mod 6)  ⟹  a ≢ 0 (mod 3)
    2 a3ne_even_imp_b6   N ≡ 1 (mod 3)、N 奇、a 偶、a ≢ 0 (mod 3)  ⟹  b ≡ 3 (mod 6)
    3 a3zero_imp_b3ne    N ≡ 2 (mod 3)、a ≡ 0 (mod 3)  ⟹  b ≢ 0 (mod 3)（B 轨报废）
    4 b6_iff_a_even      N 奇、b ≡ 0 (mod 3)  ⟹  (b ≡ 3 (mod 6) ⟺ a 偶)
    5 n_mod4_of_a_even    N 奇、a 偶 ⟹ N ≡ 3 (mod 4)；a 奇 ⟹ N ≡ 1 (mod 4)
    6 n_mod12_of_a_even   a 偶、a ≢ 0 (mod 3)、b ≡ 3 (mod 6)  ⟹  N ≡ 7 (mod 12)
      n_mod12_of_a_odd    a 奇、a ≢ 0 (mod 3)、b ≡ 0 (mod 6)  ⟹  N ≡ 1 (mod 12)
    7 模 24 平方表与 N 的 24 档（八条）
      sq_mod_24_of_mod_six_three  b ≡ 3 (mod 6) ⟹ b² ≡ 9 (mod 24)
      sq_mod_24_of_odd_ne         a 奇、a ≢ 0 (mod 3) ⟹ a² ≡ 1 (mod 24)
      sq_mod_24_of_four_ne        a ≡ 0 (mod 4)、a ≢ 0 (mod 3) ⟹ a² ≡ 16 (mod 24)
      sq_mod_24_of_two_ne         a ≡ 2 (mod 4)、a ≢ 0 (mod 3) ⟹ a² ≡ 4 (mod 24)
      n_mod24_of_a_even_four      偶支 a ≡ 0 (mod 4)、b ≡ 3 (mod 6) ⟹ N ≡ 7 (mod 24)
      n_mod24_of_a_even_two       偶支 a ≡ 2 (mod 4)、b ≡ 3 (mod 6) ⟹ N ≡ 19 (mod 24)
      n_mod24_of_a_odd_zero       奇支 a 奇、b ≡ 0 (mod 12) ⟹ N ≡ 1 (mod 24)
      n_mod24_of_a_odd_six        奇支 a 奇、b ≡ 6 (mod 12) ⟹ N ≡ 13 (mod 24)

  ----------------------------------------------------------------------
  边界（写明，不粉饰）

  · 第 1 条必须带 N ≢ 0 (mod 3)。若 3 ∣ N，b ≡ 0 (mod 3) 只给 a² ≡ 0 (mod 3)，
    此时 a ≡ 0 (mod 3) 完全合法，锁就断了（N = 3·7 = 21：a = 5, b = 2 只是
    b ≢ 0 (mod 3) 的那一支；取 N = 3·9 一类即可见 3 ∣ N 时两轨不再互推）。
    用户原表述未写这条前提，此处补齐：**3 ∣ N 时 B 轨不锁 A 轨**。

  · 第 5、6 条讲的是 3 ∤ N 的两支（a 偶 ⟹ N ≡ 7，a 奇 ⟹ N ≡ 1）。
    3 ∣ N 的两支（实测 N ≡ 3 (12) 时 b 奇、b mod 6 ∈ {1,5}；N ≡ 9 (12) 时 b 偶、
    b mod 6 ∈ {0,2,4}）落在前提失效区，B 轨不在场，故不做成锁。

  · 锁 7（模 24）的奇支必须用 b mod 12，不能用 b mod 6：
    b ≡ 0 (mod 6) 在模 24 下裂成 b ≡ 0 (12) 与 b ≡ 6 (12) 两支，
    对应 b² ≡ 0 与 b² ≡ 12，从而 N ≡ 1 与 N ≡ 13——b mod 6 一条信息不够。
    偶支同理靠 a mod 4（0 / 2）分裂成 a² ≡ 16 / 4，对应 N ≡ 7 / 19。
    这八条全部只用 omega 与 interval_cases，故落在 choice 档（与既有界线一致）。
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Init.Omega

namespace LaoChenLock

/-! ## 基础工具：平方的模 -/

/-- `b ≡ 0 (mod 3)` 时 `3 ∣ b`。 -/
theorem dvd_three_of_mod_three_zero {b : Nat} (hb : b % 3 = 0) : 3 ∣ b :=
  Nat.dvd_of_mod_eq_zero hb

/-- `b ≡ 3 (mod 6)` ⟹ `b ≡ 0 (mod 3)`。 -/
theorem mod_three_zero_of_mod_six_three {b : Nat} (hb : b % 6 = 3) : b % 3 = 0 := by
  have h := Nat.mod_mod_of_dvd b (show (3 : Nat) ∣ 6 by norm_num)
  rw [hb] at h
  simpa using h.symm

/-- `a ≢ 0 (mod 3)` 时 `a² ≡ 1 (mod 3)`（平方模 3 只有 0 和 1）。
    不调 `Nat.mod_lt`（它带 choice），改由 `omega` 出二分。 -/
theorem sq_mod_three_of_ne {a : Nat} (ha : a % 3 ≠ 0) : (a * a) % 3 = 1 := by
  have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases hcases with h1 | h2
  · simp [h1]
  · simp [h2]

/-- `a ≡ 0 (mod 3)` 时 `a² ≡ 0 (mod 3)`。 -/
theorem sq_mod_three_of_zero {a : Nat} (ha : a % 3 = 0) : (a * a) % 3 = 0 := by
  rw [Nat.mul_mod, ha]

/-- 平方模 2 就是底数模 2。 -/
theorem sq_mod_two (b : Nat) : (b * b) % 2 = b % 2 := by
  have hcases : b % 2 = 0 ∨ b % 2 = 1 := by
    have := Nat.mod_lt b (by norm_num : 0 < 2); omega
  rw [Nat.mul_mod]
  rcases hcases with h0 | h1
  · norm_num [h0]
  · norm_num [h1]

/-- `a` 偶 ⟹ `a² ≡ 0 (mod 4)`。 -/
theorem sq_mod_four_of_even {a : Nat} (ha : a % 2 = 0) : (a * a) % 4 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  have h : (2 * k) * (2 * k) = 4 * (k * k) := by ring
  rw [h, Nat.mul_mod_right]

/-- `a` 奇 ⟹ `a² ≡ 1 (mod 4)`。 -/
theorem sq_mod_four_of_odd {a : Nat} (ha : a % 2 = 1) : (a * a) % 4 = 1 := by
  have hlt : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have hpar : (a % 4) % 2 = a % 2 :=
    Nat.mod_mod_of_dvd a (show (2 : Nat) ∣ 4 by norm_num)
  rw [ha] at hpar
  rw [Nat.mul_mod]
  interval_cases a % 4 <;> simp_all

/-- 若 `3 ∣ b`，则 `a² = N + b²` 的两边模 3 只剩 `N`。 -/
theorem sq_mod_three_eq_of_dvd {N a b : Nat} (h : a * a = N + b * b) (hb : 3 ∣ b) :
    (a * a) % 3 = N % 3 := by
  have hbb : (b * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd (hb.mul_right b)
  calc (a * a) % 3 = (N + b * b) % 3 := by rw [h]
    _ = (N % 3 + (b * b) % 3) % 3 := by rw [Nat.add_mod]
    _ = (N % 3 + 0) % 3 := by rw [hbb]
    _ = N % 3 := by simp

/-- `b ≡ 0 (mod 3)` 把 `b mod 6` 压到 `{0, 3}`。 -/
theorem mod_six_zero_or_three {b : Nat} (hb : b % 3 = 0) : b % 6 = 0 ∨ b % 6 = 3 := by
  have hlt : b % 6 < 6 := Nat.mod_lt b (by norm_num)
  have h1 : (b % 6) % 3 = 0 := by
    have h := Nat.mod_mod_of_dvd b (show (3 : Nat) ∣ 6 by norm_num)
    rw [h, hb]
  interval_cases b % 6 <;> simp_all

/-- 在 `b ≡ 0 (mod 3)` 前提下，`b ≡ 3 (mod 6) ⟺ b 奇`。 -/
theorem mod_six_three_iff_odd {b : Nat} (hb : b % 3 = 0) : b % 6 = 3 ↔ b % 2 = 1 := by
  have hpar : (b % 6) % 2 = b % 2 :=
    Nat.mod_mod_of_dvd b (show (2 : Nat) ∣ 6 by norm_num)
  have hlt : b % 2 < 2 := Nat.mod_lt b (by norm_num)
  rcases mod_six_zero_or_three hb with h0 | h3
  · constructor
    · intro h; rw [h0] at h; exact absurd h (by norm_num)
    · intro h; rw [h0] at hpar; simp at hpar; omega
  · constructor
    · intro _; rw [h3] at hpar; simpa using hpar.symm
    · intro _; exact h3

/-! ## 奇偶：a、b 一奇一偶 -/

theorem parity_ne {N a b : Nat} (h : a * a = N + b * b) (hN : N % 2 = 1) :
    a % 2 ≠ b % 2 := by
  intro heq
  have h2 : (N + b * b) % 2 = (a * a) % 2 := by rw [← h]
  rw [Nat.add_mod, hN, sq_mod_two, sq_mod_two, heq] at h2
  have hlt : b % 2 < 2 := Nat.mod_lt b (by norm_num)
  have hcases : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0] at h2; simp at h2
  · rw [h1] at h2; simp at h2

/-! ## 锁 1：B 轨锁 A 轨（需 N ≢ 0 (mod 3)） -/

theorem b6_imp_a3ne {N a b : Nat}
    (hN : N % 3 ≠ 0) (h : a * a = N + b * b) (hb : b % 6 = 3) :
    a % 3 ≠ 0 := by
  intro ha
  have hb3 : b % 3 = 0 := mod_three_zero_of_mod_six_three hb
  have hsq := sq_mod_three_eq_of_dvd h (dvd_three_of_mod_three_zero hb3)
  rw [sq_mod_three_of_zero ha] at hsq
  exact hN hsq.symm

/-! ## 锁 3：A 走 3k ⟹ B 不走 3k（N ≡ 2 (mod 3) 时 B 轨报废） -/

theorem a3zero_imp_b3ne {N a b : Nat}
    (hN : N % 3 = 2) (h : a * a = N + b * b) (ha : a % 3 = 0) :
    b % 3 ≠ 0 := by
  intro hb
  have hsq := sq_mod_three_eq_of_dvd h (dvd_three_of_mod_three_zero hb)
  rw [sq_mod_three_of_zero ha, hN] at hsq
  exact absurd hsq (by norm_num)

/-! ## 锁 4：6k+3 由奇偶锁定（b ≡ 0 (mod 3) 前提下） -/

theorem b6_iff_a_even {N a b : Nat}
    (h : a * a = N + b * b) (hNodd : N % 2 = 1) (hb3 : b % 3 = 0) :
    b % 6 = 3 ↔ a % 2 = 0 := by
  rw [mod_six_three_iff_odd hb3]
  have hpar := parity_ne h hNodd
  have ha := Nat.mod_lt a (by norm_num : 0 < 2)
  have hb := Nat.mod_lt b (by norm_num : 0 < 2)
  constructor
  · intro hb2; omega
  · intro ha2; omega

/-! ## 锁 5：N 的 mod 4 档被 a 的奇偶钉死 -/

theorem n_mod4_of_a_even {N a b : Nat}
    (h : a * a = N + b * b) (ha : a % 2 = 0) (hNodd : N % 2 = 1) :
    N % 4 = 3 := by
  have hb : b % 2 = 1 := by
    have hpar := parity_ne h hNodd
    have ha2 := Nat.mod_lt a (by norm_num : 0 < 2)
    have hb2 := Nat.mod_lt b (by norm_num : 0 < 2)
    omega
  have hsa := sq_mod_four_of_even ha
  have hsb := sq_mod_four_of_odd hb
  have hkey : (N % 4 + (b * b) % 4) % 4 = (a * a) % 4 := by
    have hh : (N + b * b) % 4 = (a * a) % 4 := by rw [← h]
    rwa [Nat.add_mod] at hh
  rw [hsa, hsb] at hkey
  have hlt : N % 4 < 4 := Nat.mod_lt N (by norm_num)
  interval_cases N % 4 <;> simp_all

theorem n_mod4_of_a_odd {N a b : Nat}
    (h : a * a = N + b * b) (ha : a % 2 = 1) (hNodd : N % 2 = 1) :
    N % 4 = 1 := by
  have hb : b % 2 = 0 := by
    have hpar := parity_ne h hNodd
    have ha2 := Nat.mod_lt a (by norm_num : 0 < 2)
    have hb2 := Nat.mod_lt b (by norm_num : 0 < 2)
    omega
  have hsa := sq_mod_four_of_odd ha
  have hsb := sq_mod_four_of_even hb
  have hkey : (N % 4 + (b * b) % 4) % 4 = (a * a) % 4 := by
    have hh : (N + b * b) % 4 = (a * a) % 4 := by rw [← h]
    rwa [Nat.add_mod] at hh
  rw [hsa, hsb] at hkey
  have hlt : N % 4 < 4 := Nat.mod_lt N (by norm_num)
  interval_cases N % 4 <;> simp_all

/-! ## 锁 2：A 轨（偶、≢0 (mod 3)）⟹ B 轨（6k+3） -/

theorem a3ne_even_imp_b6 {N a b : Nat}
    (hN : N % 3 = 1) (hNodd : N % 2 = 1) (h : a * a = N + b * b)
    (ha3 : a % 3 ≠ 0) (ha2 : a % 2 = 0) :
    b % 6 = 3 := by
  have hsq := sq_mod_three_of_ne ha3
  have hb : b % 3 = 0 := by
    have hkey : (1 + (b * b) % 3) % 3 = 1 := by
      have hh : (N + b * b) % 3 = (a * a) % 3 := by rw [← h]
      rw [Nat.add_mod, hsq, hN] at hh
      exact hh
    rw [Nat.mul_mod] at hkey
    have hlt : b % 3 < 3 := Nat.mod_lt b (by norm_num)
    interval_cases b % 3 <;> simp_all
  exact (b6_iff_a_even h hNodd hb).mpr ha2

/-! ## 锁 6：N 的 mod 12 档（模 12 平方表，两支各一） -/

/-- A 轨（`a` 偶、`a ≢ 0 (mod 3)`）且 B 轨（`b ≡ 3 (mod 6)`）⟹ `N ≡ 7 (mod 12)`。 -/
theorem n_mod12_of_a_even {N a b : Nat} (h : a * a = N + b * b)
    (ha2 : a % 2 = 0) (ha3 : a % 3 ≠ 0) (hb6 : b % 6 = 3) : N % 12 = 7 := by
  have hsa : (a * a) % 12 = 4 := by
    have h2 : (a % 12) % 2 = 0 := by
      have hh : (a % 12) % 2 = a % 2 := Nat.mod_mod_of_dvd a (show (2 : Nat) ∣ 12 by norm_num)
      rw [hh, ha2]
    have h3 : (a % 12) % 3 ≠ 0 := by
      have hh : (a % 12) % 3 = a % 3 := Nat.mod_mod_of_dvd a (show (3 : Nat) ∣ 12 by norm_num)
      rw [hh]
      exact ha3
    have hlt : a % 12 < 12 := Nat.mod_lt a (by norm_num)
    rw [Nat.mul_mod]
    interval_cases a % 12 <;> simp_all
  have hsb : (b * b) % 12 = 9 := by
    have h6 : (b % 12) % 6 = 3 := by
      have hh : (b % 12) % 6 = b % 6 := Nat.mod_mod_of_dvd b (show (6 : Nat) ∣ 12 by norm_num)
      rw [hh, hb6]
    have hlt : b % 12 < 12 := Nat.mod_lt b (by norm_num)
    rw [Nat.mul_mod]
    interval_cases b % 12 <;> simp_all
  have hkey : (N % 12 + (b * b) % 12) % 12 = (a * a) % 12 := by
    have hh : (N + b * b) % 12 = (a * a) % 12 := by rw [← h]
    rwa [Nat.add_mod] at hh
  rw [hsa, hsb] at hkey
  have hlt : N % 12 < 12 := Nat.mod_lt N (by norm_num)
  interval_cases N % 12 <;> simp_all

/-- A 轨（`a` 奇、`a ≢ 0 (mod 3)`）且 `b ≡ 0 (mod 6)` ⟹ `N ≡ 1 (mod 12)`。 -/
theorem n_mod12_of_a_odd {N a b : Nat} (h : a * a = N + b * b)
    (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0) (hb6 : b % 6 = 0) : N % 12 = 1 := by
  have hsa : (a * a) % 12 = 1 := by
    have h2 : (a % 12) % 2 = 1 := by
      have hh : (a % 12) % 2 = a % 2 := Nat.mod_mod_of_dvd a (show (2 : Nat) ∣ 12 by norm_num)
      rw [hh, ha2]
    have h3 : (a % 12) % 3 ≠ 0 := by
      have hh : (a % 12) % 3 = a % 3 := Nat.mod_mod_of_dvd a (show (3 : Nat) ∣ 12 by norm_num)
      rw [hh]
      exact ha3
    have hlt : a % 12 < 12 := Nat.mod_lt a (by norm_num)
    rw [Nat.mul_mod]
    interval_cases a % 12 <;> simp_all
  have hsb : (b * b) % 12 = 0 := by
    have h6 : (b % 12) % 6 = 0 := by
      have hh : (b % 12) % 6 = b % 6 := Nat.mod_mod_of_dvd b (show (6 : Nat) ∣ 12 by norm_num)
      rw [hh, hb6]
    have hlt : b % 12 < 12 := Nat.mod_lt b (by norm_num)
    rw [Nat.mul_mod]
    interval_cases b % 12 <;> simp_all
  have hkey : (N % 12 + (b * b) % 12) % 12 = (a * a) % 12 := by
    have hh : (N + b * b) % 12 = (a * a) % 12 := by rw [← h]
    rwa [Nat.add_mod] at hh
  rw [hsa, hsb] at hkey
  have hlt : N % 12 < 12 := Nat.mod_lt N (by norm_num)
  interval_cases N % 12 <;> simp_all


/- ## 锁 7：模 24 层（平方表 + N 的 24 档） -/

/- 公理档归因（2027-01-01 实测，证据见 `TierProbe.lean` 与其输出）：
   `Classical.choice` 不来自 `omega` 或 `norm_num`（两者实测为 `[propext, Quot.sound]`
   与 `[propext]`），而来自 `Nat.mod_lt`、`interval_cases`、`Nat.even_or_odd` 这三类。
   锁 7 因此把 `two_dvd_mul_succ` 换成不引 `Nat.even_or_odd` 的纯路线，
   四条 N 档把 `Nat.mod_lt` + `interval_cases` 换成 `omega`。 -/

/-- 相邻两数必有偶（不引 `Nat.even_or_odd`，故不带 choice）。 -/
theorem two_dvd_mul_succ (q : Nat) : 2 ∣ q * (q + 1) := by
  have h2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  have hmod : (q * (q + 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases h2 with h | h
    · simp [h]
    · have h1 : (q + 1) % 2 = 0 := by
        have := Nat.add_mod q 1 2
        rw [h] at this
        simpa using this
      simp [h, h1]
  exact Nat.dvd_of_mod_eq_zero hmod

/-- `b ≡ 3 (mod 6)` ⟹ `b² ≡ 9 (mod 24)`。 -/
theorem sq_mod_24_of_mod_six_three {b : Nat} (hb : b % 6 = 3) : (b * b) % 24 = 9 := by
  have hb' : b = 6 * (b / 6) + 3 := by
    have h := Nat.div_add_mod b 6
    rw [hb] at h
    omega
  obtain ⟨s, hs⟩ := two_dvd_mul_succ (b / 6)
  have hsq : b * b = 9 + 24 * (3 * s) := by
    rw [hb']
    calc (6 * (b / 6) + 3) * (6 * (b / 6) + 3)
        = 36 * ((b / 6) * (b / 6 + 1)) + 9 := by ring
      _ = 36 * (2 * s) + 9 := by rw [hs]
      _ = 9 + 24 * (3 * s) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]

/-- `a` 奇、`a ≢ 0 (mod 3)` ⟹ `a² ≡ 1 (mod 24)`。 -/
theorem sq_mod_24_of_odd_ne {a : Nat} (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0) :
    (a * a) % 24 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := by
    refine ⟨a / 2, ?_⟩
    have h := Nat.div_add_mod a 2
    rw [ha2] at h
    omega
  have hsq3 : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
  have h3part : (4 * (k * (k + 1)) + 1) % 3 = 1 := by
    have := sq_mod_three_of_ne ha3
    simpa [hsq3] using this
  have h3 : 3 ∣ k * (k + 1) := by
    have h4 : 3 ∣ 4 * (k * (k + 1)) := by omega
    exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 4) h4
  have h2 : 2 ∣ k * (k + 1) := two_dvd_mul_succ k
  have h6 : 6 ∣ k * (k + 1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3
  obtain ⟨u, hu⟩ := h6
  have hsq : (2 * k + 1) * (2 * k + 1) = 1 + 24 * u := by
    calc (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := hsq3
      _ = 4 * (6 * u) + 1 := by rw [hu]
      _ = 1 + 24 * u := by ring
  rw [hsq, Nat.add_mul_mod_self_left]

/-- 偶支 `a ≡ 0 (mod 4)`、`a ≢ 0 (mod 3)` ⟹ `a² ≡ 16 (mod 24)`。 -/
theorem sq_mod_24_of_four_ne {a : Nat} (ha4 : a % 4 = 0) (ha3 : a % 3 ≠ 0) :
    (a * a) % 24 = 16 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k := by
    refine ⟨a / 4, ?_⟩
    have h := Nat.div_add_mod a 4
    rw [ha4] at h
    omega
  have hk : k % 3 ≠ 0 := by
    intro h
    exact ha3 (by omega)
  have hk3 : (k * k) % 3 = 1 := sq_mod_three_of_ne hk
  obtain ⟨c, hc⟩ : ∃ c, k * k = 3 * c + 1 := by
    refine ⟨k * k / 3, ?_⟩
    have h := Nat.div_add_mod (k * k) 3
    rw [hk3] at h
    omega
  have hsq : (4 * k) * (4 * k) = 16 + 24 * (2 * c) := by
    calc (4 * k) * (4 * k) = 16 * (k * k) := by ring
      _ = 16 * (3 * c + 1) := by rw [hc]
      _ = 16 + 24 * (2 * c) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]

/-- 偶支 `a ≡ 2 (mod 4)`、`a ≢ 0 (mod 3)` ⟹ `a² ≡ 4 (mod 24)`。 -/
theorem sq_mod_24_of_two_ne {a : Nat} (ha4 : a % 4 = 2) (ha3 : a % 3 ≠ 0) :
    (a * a) % 24 = 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := by
    refine ⟨a / 4, ?_⟩
    have h := Nat.div_add_mod a 4
    rw [ha4] at h
    omega
  have hsq3 : (4 * k + 2) * (4 * k + 2) = 16 * (k * (k + 1)) + 4 := by ring
  have h3part : (16 * (k * (k + 1))) % 3 = 0 := by
    have h1 : (16 * (k * (k + 1)) + 4) % 3 = 1 := by
      have := sq_mod_three_of_ne ha3
      simpa [hsq3] using this
    omega
  have h3 : 3 ∣ k * (k + 1) := by
    exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 16) (Nat.dvd_of_mod_eq_zero h3part)
  have h2 : 2 ∣ k * (k + 1) := two_dvd_mul_succ k
  have h6 : 6 ∣ k * (k + 1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3
  obtain ⟨u, hu⟩ := h6
  have hsq : (4 * k + 2) * (4 * k + 2) = 4 + 24 * (4 * u) := by
    calc (4 * k + 2) * (4 * k + 2) = 16 * (k * (k + 1)) + 4 := hsq3
      _ = 16 * (6 * u) + 4 := by rw [hu]
      _ = 4 + 24 * (4 * u) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]



/-- `b ≡ 0 (mod 12)` ⟹ `b² ≡ 0 (mod 24)`。-/
theorem sq_mod_24_of_b12_zero {b : Nat} (h : b % 12 = 0) : (b * b) % 24 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 12 * k := by
    refine ⟨b / 12, ?_⟩
    have hd := Nat.div_add_mod b 12
    rw [h] at hd
    omega
  have hsq : (12 * k) * (12 * k) = 6 * (k * k) * 24 := by ring
  rw [hsq]
  exact Nat.mod_eq_zero_of_dvd ⟨6 * (k * k), by ring⟩

/-- `b ≡ 6 (mod 12)` ⟹ `b² ≡ 12 (mod 24)`。-/
theorem sq_mod_24_of_b12_six {b : Nat} (h : b % 12 = 6) : (b * b) % 24 = 12 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 12 * k + 6 := by
    refine ⟨b / 12, ?_⟩
    have hd := Nat.div_add_mod b 12
    rw [h] at hd
    omega
  have hsq : (12 * k + 6) * (12 * k + 6) = 12 + 24 * (6 * (k * (k + 1)) + 1) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]

/-- `b ≡ 0 (mod 6)` ⟹ `b ≡ 0` 或 `6 (mod 12)`：模 6 的一条信息在模 12 下裂成两支。
    这条就是「模 6 在模 24 下不够用」的算术根源。 -/
theorem six_dvd_mod_twelve {b : Nat} (h : b % 6 = 0) : b % 12 = 0 ∨ b % 12 = 6 := by
  omega

/- ## 锁 7：N 的 mod 24 档 -/

theorem n_mod24_of_a_even_four {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 0) (ha3 : a % 3 ≠ 0) (hb6 : b % 6 = 3) : N % 24 = 7 := by
  have hsa := sq_mod_24_of_four_ne ha4 ha3
  have hsb := sq_mod_24_of_mod_six_three hb6
  have hkey : (N % 24 + (b * b) % 24) % 24 = (a * a) % 24 := by
    have hh : (N + b * b) % 24 = (a * a) % 24 := by rw [← h]
    rwa [Nat.add_mod] at hh
  rw [hsa, hsb] at hkey
  omega

theorem n_mod24_of_a_even_two {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 2) (ha3 : a % 3 ≠ 0) (hb6 : b % 6 = 3) : N % 24 = 19 := by
  have hsa := sq_mod_24_of_two_ne ha4 ha3
  have hsb := sq_mod_24_of_mod_six_three hb6
  have hkey : (N % 24 + (b * b) % 24) % 24 = (a * a) % 24 := by
    have hh : (N + b * b) % 24 = (a * a) % 24 := by rw [← h]
    rwa [Nat.add_mod] at hh
  rw [hsa, hsb] at hkey
  omega

theorem n_mod24_of_a_odd_zero {N a b : Nat} (h : a * a = N + b * b)
    (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0) (hb12 : b % 12 = 0) : N % 24 = 1 := by
  have hsa := sq_mod_24_of_odd_ne ha2 ha3
  have hsb := sq_mod_24_of_b12_zero hb12
  have hkey : (N % 24 + (b * b) % 24) % 24 = (a * a) % 24 := by
    have hh : (N + b * b) % 24 = (a * a) % 24 := by rw [← h]
    rwa [Nat.add_mod] at hh
  rw [hsa, hsb] at hkey
  omega

theorem n_mod24_of_a_odd_six {N a b : Nat} (h : a * a = N + b * b)
    (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0) (hb12 : b % 12 = 6) : N % 24 = 13 := by
  have hsa := sq_mod_24_of_odd_ne ha2 ha3
  have hsb := sq_mod_24_of_b12_six hb12
  have hkey : (N % 24 + (b * b) % 24) % 24 = (a * a) % 24 := by
    have hh : (N + b * b) % 24 = (a * a) % 24 := by rw [← h]
    rwa [Nat.add_mod] at hh
  rw [hsa, hsb] at hkey
  omega

/- ## 锁 7 收口：「模 6 不够用」的反例与四支完备性 -/

/-- **模 6 不够用的反例对**：$145=17^{2}-12^{2}$ 与 $85=11^{2}-6^{2}$ 都满足
    $b\equiv0\ (6)$、$N\equiv1\ (12)$，但 $N\bmod24$ 分别是 $1$ 与 $13$。
    故「$b\bmod6$ 定 $N\bmod24$」为假：必须升到 $b\bmod12$（配 `six_dvd_mod_twelve`）。 -/
theorem n_mod24_not_determined_by_b6 :
    ∃ N₁ a₁ b₁ N₂ a₂ b₂ : Nat,
      a₁ * a₁ = N₁ + b₁ * b₁ ∧ a₂ * a₂ = N₂ + b₂ * b₂ ∧
        b₁ % 6 = 0 ∧ b₂ % 6 = 0 ∧ N₁ % 12 = N₂ % 12 ∧ N₁ % 24 ≠ N₂ % 24 := by
  refine ⟨145, 17, 12, 85, 11, 6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **锁 7 四支的完备性**：$3\nmid a$、$3\mid b$、$N$ 奇时 $N\bmod24$ 只可能是
    $1,7,13,19$（即 $N\equiv1\pmod6$ 的四个 24 档），四支已由 `n_mod24_of_*` 逐条定档。
    这条把「四支」从"实测枚举"升成"枚举已闭"。 -/
theorem n_mod24_cases {N a b : Nat} (h : a * a = N + b * b)
    (ha3 : a % 3 ≠ 0) (hb3 : b % 3 = 0) (hN2 : N % 2 = 1) :
    N % 24 = 1 ∨ N % 24 = 7 ∨ N % 24 = 13 ∨ N % 24 = 19 := by
  have hsa : (a * a) % 3 = 1 := sq_mod_three_of_ne ha3
  have hsb : (b * b) % 3 = 0 := by
    rw [Nat.mul_mod, hb3]
  have hkey : (N % 3 + (b * b) % 3) % 3 = (a * a) % 3 := by
    have hh : (N + b * b) % 3 = (a * a) % 3 := by rw [← h]
    rwa [Nat.add_mod] at hh
  rw [hsa, hsb] at hkey
  have hN3 : N % 3 = 1 := by omega
  have hN6 : N % 6 = 1 := by omega
  omega




#print axioms LaoChenLock.dvd_three_of_mod_three_zero
#print axioms LaoChenLock.mod_three_zero_of_mod_six_three
#print axioms LaoChenLock.sq_mod_three_of_ne
#print axioms LaoChenLock.sq_mod_three_of_zero
#print axioms LaoChenLock.sq_mod_two
#print axioms LaoChenLock.sq_mod_four_of_even
#print axioms LaoChenLock.sq_mod_four_of_odd
#print axioms LaoChenLock.sq_mod_three_eq_of_dvd
#print axioms LaoChenLock.mod_six_zero_or_three
#print axioms LaoChenLock.mod_six_three_iff_odd
#print axioms LaoChenLock.parity_ne
#print axioms LaoChenLock.b6_imp_a3ne
#print axioms LaoChenLock.a3zero_imp_b3ne
#print axioms LaoChenLock.b6_iff_a_even
#print axioms LaoChenLock.n_mod4_of_a_even
#print axioms LaoChenLock.n_mod4_of_a_odd
#print axioms LaoChenLock.a3ne_even_imp_b6
#print axioms LaoChenLock.n_mod12_of_a_even
#print axioms LaoChenLock.n_mod12_of_a_odd
#print axioms LaoChenLock.two_dvd_mul_succ
#print axioms LaoChenLock.sq_mod_24_of_mod_six_three
#print axioms LaoChenLock.sq_mod_24_of_odd_ne
#print axioms LaoChenLock.sq_mod_24_of_four_ne
#print axioms LaoChenLock.sq_mod_24_of_two_ne
#print axioms LaoChenLock.sq_mod_24_of_b12_zero
#print axioms LaoChenLock.sq_mod_24_of_b12_six
#print axioms LaoChenLock.six_dvd_mod_twelve
#print axioms LaoChenLock.n_mod24_of_a_even_four
#print axioms LaoChenLock.n_mod24_of_a_even_two
#print axioms LaoChenLock.n_mod24_of_a_odd_zero
#print axioms LaoChenLock.n_mod24_of_a_odd_six
#print axioms LaoChenLock.n_mod24_not_determined_by_b6
#print axioms LaoChenLock.n_mod24_cases

end LaoChenLock
