/-
  老陈模幂轨道分解定理 —— 符号化证明（Mathlib）
  Lean 4.36.0 / Mathlib v4.36.0

  第一部分：轨道锁定与主定理（§2–§3）
  第二部分：计数闭式 s(N) = ⌈d(N)/2⌉ − 1（§4.2）
  第三部分：素数判据 素数 ⟺ 无非平凡解（§4.2 推论）
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases

namespace LaoChen

/-! ## 第一部分：轨道与主定理 -/

/-- 轨道：b² + 1 ≡ N (mod 3)，等价于 b² ≡ N − 1，但避开了 ℕ 上的减法。 -/
def Orbit (N : ℕ) : Set ℕ := {b | (b ^ 2 + 1) % 3 = N % 3}

/-- 非平凡轨道解 -/
def NonTrivOrbitSol (N : ℕ) : Prop :=
  ∃ b ∈ Orbit N, ∃ a : ℕ, b ≤ a ∧ a ^ 2 = N + b ^ 2 ∧ 1 < a - b

/-- 合数：存在非平凡因子对 -/
def IsCompositeN (N : ℕ) : Prop := ∃ u v : ℕ, 1 < u ∧ u ≤ v ∧ u * v = N

/-- 引理 2.2：模 3 平方表 -/
theorem sq_mod_three (x : ℕ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h <;>
    · rw [Nat.pow_mod, h]
      norm_num

/-- 引理 2.4（轨道锁定）：若 3 ∤ N 且 a² = N + b²，则 b ∈ Orbit N。 -/
theorem orbit_lock {N a b : ℕ} (h3 : N % 3 ≠ 0) (h : a ^ 2 = N + b ^ 2) :
    b ∈ Orbit N := by
  have ha := sq_mod_three a
  have hb := sq_mod_three b
  have hN : (N + b ^ 2) % 3 = a ^ 2 % 3 := by rw [← h]
  rw [Nat.add_mod] at hN
  show (b ^ 2 + 1) % 3 = N % 3
  rw [Nat.add_mod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

/-- 引理 2.3（正向）：非平凡轨道解给出非平凡因子对。 -/
theorem diff_sq_to_pair {N a b : ℕ} (hb : b ≤ a) (h : a ^ 2 = N + b ^ 2)
    (hlt : 1 < a - b) : IsCompositeN N := by
  obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
  have hN : N = c * (2 * b + c) := by nlinarith [h]
  exact ⟨c, 2 * b + c, by omega, by omega, by rw [hN]⟩

/-- 引理 2.3（反向）：奇数 N 的非平凡因子对给出非平凡轨道解。 -/
theorem pair_to_diff_sq {N u v : ℕ} (hNodd : Odd N) (huv : u * v = N)
    (hu : 1 < u) (hle : u ≤ v) :
    ∃ a b, b ≤ a ∧ a ^ 2 = N + b ^ 2 ∧ 1 < a - b := by
  have hodd : Odd (u * v) := by rw [huv]; exact hNodd
  rw [Nat.odd_mul] at hodd
  obtain ⟨huodd, hvodd⟩ := hodd
  obtain ⟨x, rfl⟩ := huodd
  obtain ⟨y, rfl⟩ := hvodd
  have hxy : x ≤ y := by omega
  refine ⟨x + y + 1, y - x, by omega, ?_, by omega⟩
  have h1 : y - x + x = y := by omega
  nlinarith [h1, hxy, huv]

/-- 定理 3.1：老陈模幂轨道分解定理。 -/
theorem orbit_decomposition {N : ℕ} (_hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0) :
    IsCompositeN N ↔ NonTrivOrbitSol N := by
  constructor
  · rintro ⟨u, v, hu, hle, huvN⟩
    obtain ⟨a, b, hba, hsq, hlt⟩ := pair_to_diff_sq hodd huvN hu hle
    exact ⟨b, orbit_lock h3 hsq, a, hba, hsq, hlt⟩
  · rintro ⟨b, hb, a, hba, hsq, hlt⟩
    exact diff_sq_to_pair hba hsq hlt

/-- b = 0 通道：0 ∈ B(N) 当且仅当 N ≡ 1 (mod 3)。
    结合 b=0 是 p² 的唯一非平凡解，此式即"p² 反例必然出现"的根源。 -/
theorem orbit_zero {N : ℕ} : (0 : ℕ) ∈ Orbit N ↔ N % 3 = 1 := by
  simp [Orbit]
  omega

/-! ## 第二部分：计数闭式 -/

/-- 非平凡因子对集合：u·v = N 且 1 < u ≤ v。 -/
def FactorPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  N.divisorsAntidiagonal.filter fun p => 1 < p.1 ∧ p.1 ≤ p.2

lemma mem_FactorPairs {N : ℕ} {p : ℕ × ℕ} :
    p ∈ FactorPairs N ↔ p.1 * p.2 = N ∧ N ≠ 0 ∧ 1 < p.1 ∧ p.1 ≤ p.2 := by
  unfold FactorPairs
  rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩,
         fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩⟩

/-- 反对角线的元素个数即约数个数 d(N)。 -/
lemma card_divisorsAntidiagonal_eq (N : ℕ) (hN : N ≠ 0) :
    N.divisorsAntidiagonal.card = N.divisors.card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact Nat.fst_mem_divisors_of_mem_antidiagonal hp
  · intro p hp q hq hpq
    have hpN := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hqN := (Nat.mem_divisorsAntidiagonal.mp hq).1
    have hp0 : 0 < p.1 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).1
    have heq : p.1 * p.2 = p.1 * q.2 := by rw [hpN, hpq, hqN]
    exact Prod.ext hpq (Nat.eq_of_mul_eq_mul_left hp0 heq)
  · intro u hu
    refine ⟨(u, N / u), ?_, rfl⟩
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu), hN⟩

/-- 交换坐标给出 {u<v} 与 {v<u} 之间的双射，故两者元素个数相等。 -/
lemma card_lt_eq_card_gt (N : ℕ) :
    (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2)).card
      = (N.divisorsAntidiagonal.filter (fun p => p.2 < p.1)).card := by
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpA, hlt⟩ := Finset.mem_filter.mp hp
    have hprod : p.swap.1 * p.swap.2 = N := by
      have h := (Nat.mem_divisorsAntidiagonal.mp hpA).1
      simpa [mul_comm] using h
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hprod, (Nat.mem_divisorsAntidiagonal.mp hpA).2⟩,
        by simpa using hlt⟩
  · intro p _ q _ h
    have h1 : p.2 = q.2 := by simpa using congrArg Prod.fst h
    have h2 : p.1 = q.1 := by simpa using congrArg Prod.snd h
    exact Prod.ext h2 h1
  · intro q hq
    obtain ⟨hqA, hlt⟩ := Finset.mem_filter.mp hq
    have hprod : q.swap.1 * q.swap.2 = N := by
      have h := (Nat.mem_divisorsAntidiagonal.mp hqA).1
      simpa [mul_comm] using h
    refine ⟨q.swap, ?_, by simp⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hprod, (Nat.mem_divisorsAntidiagonal.mp hqA).2⟩,
        by simpa using hlt⟩

/-- 反对角线按 u<v、u>v、u=v 三分。 -/
lemma card_antidiag_split (N : ℕ) :
    N.divisorsAntidiagonal.card
      = (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2)).card
        + (N.divisorsAntidiagonal.filter (fun p => p.2 < p.1)).card
        + (N.divisorsAntidiagonal.filter (fun p => p.1 = p.2)).card := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := N.divisorsAntidiagonal) (p := fun p : ℕ × ℕ => p.1 < p.2)
  have h2 : (N.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2))
      = (N.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => p.2 < p.1))
        ∪ (N.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => p.1 = p.2)) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr (fun p _ => by omega)
  have hdisj : Disjoint (N.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => p.2 < p.1))
      (N.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => p.1 = p.2)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  rw [h2, Finset.card_union_of_disjoint hdisj] at h1
  omega

/-- 对角元素 u = v 至多一个（由 u² = N 唯一确定）。 -/
lemma card_diag_le_one (N : ℕ) :
    (N.divisorsAntidiagonal.filter (fun p => p.1 = p.2)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  obtain ⟨hpA, hpe⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqA, hqe⟩ := Finset.mem_filter.mp hq
  have hpN := (Nat.mem_divisorsAntidiagonal.mp hpA).1
  have hqN := (Nat.mem_divisorsAntidiagonal.mp hqA).1
  have hp1 : p.1 * p.1 = N := by rw [← hpe] at hpN; exact hpN
  have hq1 : q.1 * q.1 = N := by rw [← hqe] at hqN; exact hqN
  have hpq : p.1 = q.1 := Nat.mul_self_inj.mp (by rw [hp1, hq1])
  exact Prod.ext hpq (by rw [← hpe, hpq, hqe])

/-- 把"1 < u"的对子中剔除的恰是 (1, N) 一个元素。 -/
lemma card_lt_filter_one_lt (N : ℕ) (hN : 1 < N) :
    (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2 ∧ 1 < p.1)).card
      = (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2)).card - 1 := by
  have hN0 : N ≠ 0 := by omega
  have hsingle : N.divisorsAntidiagonal.filter (fun p => p.1 < p.2)
      = (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2 ∧ 1 < p.1)) ∪ {(1, N)} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨hprod, hN0'⟩, hlt⟩
      by_cases h1 : 1 < p.1
      · exact Or.inl ⟨⟨hprod, hN0'⟩, hlt, h1⟩
      · have hp1 : p.1 = 1 := by
          have hpos : p.1 ≠ 0 := by
            intro h0
            rw [h0] at hprod
            simp at hprod
            omega
          omega
        have hp2 : p.2 = N := by rw [hp1] at hprod; simpa using hprod
        exact Or.inr (Prod.ext hp1 hp2)
    · rintro (⟨⟨hprod, hN0'⟩, hlt, h1⟩ | heq)
      · exact ⟨⟨hprod, hN0'⟩, hlt⟩
      · rw [Prod.mk.injEq] at heq
        refine ⟨⟨?_, hN0⟩, ?_⟩
        · rw [heq.1, heq.2]; simp
        · rw [heq.1, heq.2]; exact hN
  have hdisj : Disjoint (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2 ∧ 1 < p.1))
      {(1, N)} := by
    rw [Finset.disjoint_singleton_right]
    simp
  have hcard : (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2)).card
      = (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2 ∧ 1 < p.1)).card + 1 := by
    conv_lhs => rw [hsingle]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  omega

/-- FactorPairs 分解为"u<v 且 u>1"与"u=v"两块。 -/
lemma factorPairs_eq (N : ℕ) (hN : 1 < N) :
    FactorPairs N
      = (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2 ∧ 1 < p.1))
        ∪ (N.divisorsAntidiagonal.filter (fun p => p.1 = p.2)) := by
  ext p
  rw [mem_FactorPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
    Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨hprod, hN0, h1, h12⟩
    rcases lt_or_eq_of_le h12 with h | h
    · exact Or.inl ⟨⟨hprod, hN0⟩, h, h1⟩
    · exact Or.inr ⟨⟨hprod, hN0⟩, h⟩
  · rintro (⟨⟨hprod, hN0⟩, hlt, h1⟩ | ⟨⟨hprod, hN0⟩, heq⟩)
    · exact ⟨hprod, hN0, h1, le_of_lt hlt⟩
    · have hp1 : p.1 * p.1 = N := by
        rw [heq] at hprod
        rw [heq]
        exact hprod
      exact ⟨hprod, hN0, by nlinarith, by rw [heq]⟩

/-- 计数引理的中间形式。 -/
lemma card_factorPairs_aux (N : ℕ) (hN : 1 < N) :
    (FactorPairs N).card
      = (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2)).card - 1
        + (N.divisorsAntidiagonal.filter (fun p => p.1 = p.2)).card := by
  have hsingle := card_lt_filter_one_lt N hN
  have hdisj : Disjoint (N.divisorsAntidiagonal.filter (fun p => p.1 < p.2 ∧ 1 < p.1))
      (N.divisorsAntidiagonal.filter (fun p => p.1 = p.2)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  rw [factorPairs_eq N hN, Finset.card_union_of_disjoint hdisj, hsingle]

/-- 推论 4.2（计数闭式）：非平凡因子对个数 s(N) = ⌈d(N)/2⌉ − 1。 -/
theorem card_FactorPairs (N : ℕ) (hN : 1 < N) :
    (FactorPairs N).card = (N.divisors.card + 1) / 2 - 1 := by
  have hN0 : N ≠ 0 := by omega
  set B := (N.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => p.1 < p.2)).card with hB
  set C := (N.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => p.2 < p.1)).card with hC
  set E := (N.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => p.1 = p.2)).card with hEdef
  have hsplit : N.divisors.card = B + C + E := by
    rw [← card_divisorsAntidiagonal_eq N hN0, card_antidiag_split, ← hB, ← hC, ← hEdef]
  have hBC : B = C := by rw [hB, hC]; exact card_lt_eq_card_gt N
  have hE : E ≤ 1 := by rw [hEdef]; exact card_diag_le_one N
  have hP : (FactorPairs N).card = B - 1 + E := by
    rw [card_factorPairs_aux N hN, ← hB, ← hEdef]
  have hBpos : 1 ≤ B := by
    rw [hB]
    have hm : (1, N) ∈ N.divisorsAntidiagonal.filter (fun p : ℕ × ℕ => p.1 < p.2) := by
      rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨by simp, hN0⟩, hN⟩
    exact Finset.card_pos.mpr ⟨_, hm⟩
  have hd : N.divisors.card = 2 * B + E := by omega
  rcases Nat.eq_or_lt_of_le hE with hE1 | hE0
  · have hdiv : (N.divisors.card + 1) / 2 = B + 1 := by
      rw [hd, hE1]
      exact Nat.div_eq_of_lt_le (n := 2) (m := 2 * B + 2) (k := B + 1)
        (by omega) (by omega)
    rw [hdiv, hP]
    omega
  · have hE0' : E = 0 := by omega
    have hdiv : (N.divisors.card + 1) / 2 = B := by
      rw [hd, hE0']
      exact Nat.div_eq_of_lt_le (n := 2) (m := 2 * B + 1) (k := B) (by omega) (by omega)
    rw [hdiv, hP]
    omega

/-! ## 第三部分：素数判据 -/

/-- 推论（素数判据）：奇数 N > 1 是素数，当且仅当 a² = N + b²（a−b>1）无解。 -/
theorem not_prime_iff_exists_sol (N : ℕ) (hN : 1 < N) (hodd : Odd N) :
    ¬ Nat.Prime N ↔ ∃ a b : ℕ, b ≤ a ∧ a ^ 2 = N + b ^ 2 ∧ 1 < a - b := by
  constructor
  · intro hnp
    obtain ⟨m, hmdvd, hm1, hmN⟩ := Nat.exists_dvd_of_not_prime (by omega : 2 ≤ N) hnp
    obtain ⟨k, hk⟩ : ∃ k, N = m * k := hmdvd
    have hm0 : m ≠ 0 := by rintro rfl; simp at hk; omega
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have hk1 : 1 < k := by
      rcases Nat.lt_or_ge 1 k with h | h
      · exact h
      · have hk1' : k = 1 := by omega
        rw [hk1'] at hk
        simp at hk
        omega
    have hm1' : 1 < m := by omega
    rcases le_total m k with hle | hle
    · exact pair_to_diff_sq hodd hk.symm hm1' hle
    · exact pair_to_diff_sq hodd (by rw [mul_comm]; exact hk.symm) hk1 hle
  · rintro ⟨a, b, hba, hsq, hlt⟩ hp
    obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
    have hNfac : N = c * (2 * b + c) := by nlinarith [hsq]
    have hc1 : 1 < c := by omega
    have hcN : c ≠ N := by nlinarith
    have hdvd : c ∣ N := ⟨2 * b + c, hNfac⟩
    rcases Nat.Prime.eq_one_or_self_of_dvd hp c hdvd with h | h <;> omega

/-- 定理 3.1 的等价改写：素数 ⟺ 无非平凡轨道解。 -/
theorem prime_iff_no_orbit_sol (N : ℕ) (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0) :
    Nat.Prime N ↔ ¬ NonTrivOrbitSol N := by
  have hequiv : (∃ a b : ℕ, b ≤ a ∧ a ^ 2 = N + b ^ 2 ∧ 1 < a - b) ↔ NonTrivOrbitSol N := by
    constructor
    · rintro ⟨a, b, hba, hsq, hlt⟩
      exact ⟨b, orbit_lock h3 hsq, a, hba, hsq, hlt⟩
    · rintro ⟨b, _, a, hba, hsq, hlt⟩
      exact ⟨a, b, hba, hsq, hlt⟩
  have key := not_prime_iff_exists_sol N (by omega) hodd
  constructor
  · intro hp hnos
    exact (key.mpr (hequiv.mpr hnos)) hp
  · intro hnos
    by_contra hnp
    exact hnos (hequiv.mp (key.mp hnp))

/-! ## 第四部分：枚举上界（引理 2.5）与判定—分解合一 -/

/-- 引理 2.5（枚举上界）：N > 3 奇、3 ∤ N 且合数时，必存在非平凡轨道解，
    且其 b 不超过 (N−25)/10。这正是"扫到 (N−25)/10 就够"的形式化表述。

    证明要点：取最小素因子 p = N.minFac。N 奇且 3 ∤ N 给出 p ≥ 5；
    由 p ≤ N/p（minFac_le_div）可写 p = 2x+1、N/p = 2y+1 且 x ≤ y；
    解为 a = x+y+1、b = y−x。上界来自恒等式
      N − (10b + 25) = 4(x−2)(y+3) ≥ 0，
    等号即 p = 5 的情形（与 `b ≤ (N−25)/10` 取等一致）。 -/
theorem exists_sol_bounded {N : ℕ} (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0)
    (hcomp : IsCompositeN N) :
    ∃ b : ℕ, b ∈ Orbit N ∧ b ≤ (N - 25) / 10 ∧
      ∃ a : ℕ, b ≤ a ∧ a ^ 2 = N + b ^ 2 ∧ 1 < a - b := by
  obtain ⟨u, w, hu1, huw, huwN⟩ := hcomp
  have hnp : ¬ Nat.Prime N := by
    intro hp
    have hdvd : u ∣ N := ⟨w, huwN.symm⟩
    rcases Nat.Prime.eq_one_or_self_of_dvd hp u hdvd with h | h
    · omega
    · have hN0 : 0 < N := by omega
      rw [h] at huwN
      have hw1 : w = 1 := by
        have hprod : N * w = N * 1 := by rw [Nat.mul_one]; exact huwN
        exact Nat.eq_of_mul_eq_mul_left hN0 hprod
      omega
  set p := N.minFac with hpdef
  have hpprime : Nat.Prime p := by rw [hpdef]; exact Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := by rw [hpdef]; exact Nat.minFac_dvd N
  have hpge2 : 2 ≤ p := hpprime.two_le
  have hpne2 : p ≠ 2 := by
    intro h
    have h2dvd : 2 ∣ N := h ▸ hpdvd
    have hmod : N % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
    have hodd2 : N % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hpne3 : p ≠ 3 := by
    intro h
    have h3dvd : 3 ∣ N := h ▸ hpdvd
    have hmod : N % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3dvd
    omega
  have hpodd : Odd p := by
    rcases hpprime.eq_two_or_odd' with h | h
    · exact absurd h hpne2
    · exact h
  have hpv : p * (N / p) = N := Nat.mul_div_cancel' hpdvd
  have hle_pv : p ≤ N / p := by rw [hpdef]; exact Nat.minFac_le_div (by omega) hnp
  have hvodd : Odd (N / p) := (Nat.odd_mul.mp (by rw [hpv]; exact hodd)).2
  obtain ⟨x, hx⟩ : ∃ x, p = 2 * x + 1 := hpodd
  obtain ⟨y, hy⟩ : ∃ y, N / p = 2 * y + 1 := hvodd
  have hxy : x ≤ y := by omega
  have hx2 : 2 ≤ x := by omega
  have hNfac : N = (2 * x + 1) * (2 * y + 1) := by
    rw [← hx, ← hy]
    exact hpv.symm
  have hsq : (x + y + 1) ^ 2 = N + (y - x) ^ 2 := by
    have h1 : y - x + x = y := by omega
    nlinarith [hNfac, h1, hxy]
  have hbound : y - x ≤ (N - 25) / 10 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 10)]
    have h1 : y - x + x = y := by omega
    have hkey : 10 * (y - x) + 25 ≤ N := by nlinarith [hNfac, h1, hxy, hx2]
    omega
  exact ⟨y - x, orbit_lock h3 hsq, hbound, x + y + 1, by omega, hsq, by omega⟩

/-- 推论 4.1（判定—分解合一）：若 b ≤ (N−25)/10 的整个上界内都无非平凡解，
    则 N 必为素数。也就是说该枚举同时承担判定与分解，不需要任何兜底步骤。 -/
theorem prime_of_no_bounded_sol {N : ℕ} (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0)
    (h : ∀ b : ℕ, b ≤ (N - 25) / 10 → ∀ a : ℕ, a ^ 2 = N + b ^ 2 → a - b ≤ 1) :
    Nat.Prime N := by
  by_contra hnp
  obtain ⟨a, b, hba, hsq, hlt⟩ :=
    (not_prime_iff_exists_sol N (by omega) hodd).mp hnp
  obtain ⟨b', _, hb'b, a', _, hsq', hlt'⟩ :=
    exists_sol_bounded hN hodd h3 (diff_sq_to_pair hba hsq hlt)
  exact absurd (h b' hb'b a' hsq') (by omega)

/-! ## 第五部分：搜索区间的计数上界（代价模型） -/

/-- 扫描区间长度：区间 `b = 0, 1, …, (N−25)/10` 中真正落在轨道上的候选个数，
    也就是算法实际要做的试除次数。注意 `b = 0` 必须计入——它是 `N = p²` 的唯一解。
    谓词写成 `(b^2+1) % 3 = N % 3` 而非 `b ∈ Orbit N`，只为让 `Finset.filter` 可判定，
    两者定义上相同。 -/
def searchIntervalLength (N : ℕ) : ℕ :=
  ((Finset.range ((N - 25) / 10 + 1)).filter (fun b => (b ^ 2 + 1) % 3 = N % 3)).card

/-- 步数上界：候选数不超过区间长度，即 `≤ (N−25)/10 + 1`。 -/
theorem searchIntervalLength_le (N : ℕ) :
    searchIntervalLength N ≤ (N - 25) / 10 + 1 := by
  unfold searchIntervalLength
  calc ((Finset.range ((N - 25) / 10 + 1)).filter (fun b => (b ^ 2 + 1) % 3 = N % 3)).card
      ≤ (Finset.range ((N - 25) / 10 + 1)).card := Finset.card_filter_le _ _
    _ = (N - 25) / 10 + 1 := Finset.card_range _

/-- 当 `N ≢ 1 (mod 3)` 时 `b = 0` 不在轨道上（`0^2+1 ≡ 1`），于是 +1 消失：
    候选数 `≤ (N−25)/10`。也就是说，字面形式 `≤ (N−25)/10` 只在 `3 ∣ N−1` 时失效。 -/
theorem searchIntervalLength_le_of_ne_one (N : ℕ) (h : N % 3 ≠ 1) :
    searchIntervalLength N ≤ (N - 25) / 10 := by
  have h0 : (0 : ℕ) ∉
      (Finset.range ((N - 25) / 10 + 1)).filter (fun b => (b ^ 2 + 1) % 3 = N % 3) := by
    intro hb
    rw [Finset.mem_filter] at hb
    have h1 : (0 ^ 2 + 1) % 3 = N % 3 := hb.2
    norm_num at h1
    omega
  have hsub : (Finset.range ((N - 25) / 10 + 1)).filter (fun b => (b ^ 2 + 1) % 3 = N % 3)
      ⊆ (Finset.range ((N - 25) / 10 + 1)).erase 0 := by
    intro b hb
    rw [Finset.mem_filter] at hb
    refine Finset.mem_erase.mpr ⟨?_, hb.1⟩
    rintro rfl
    exact h0 (Finset.mem_filter.mpr hb)
  unfold searchIntervalLength
  calc ((Finset.range ((N - 25) / 10 + 1)).filter (fun b => (b ^ 2 + 1) % 3 = N % 3)).card
      ≤ ((Finset.range ((N - 25) / 10 + 1)).erase 0).card := Finset.card_le_card hsub
    _ = (N - 25) / 10 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos _)), Finset.card_range]
        omega

/-- 字面形式 `≤ (N−25)/10` 在 `N = 25` 处确实不成立：`b = 0` 是 `25 = 5²` 的唯一解，
    把它剔掉就会把 `p²` 判成素数。故上界必须写成 `+1`（或单列一次 `b = 0` 特判）。 -/
theorem searchIntervalLength_25 : searchIntervalLength 25 = 1 := by
  unfold searchIntervalLength
  decide

/-- 合数时区间内必有候选命中：扫描在 `≤ (N−25)/10 + 1` 步之内一定停下并给出因子对。 -/
theorem exists_scan_hit {N : ℕ} (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0)
    (hcomp : IsCompositeN N) :
    ∃ b ∈ Finset.range ((N - 25) / 10 + 1), b ∈ Orbit N ∧
      ∃ a : ℕ, b ≤ a ∧ a ^ 2 = N + b ^ 2 ∧ 1 < a - b := by
  obtain ⟨b, hb, hle, a, hba, hsq, hlt⟩ := exists_sol_bounded hN hodd h3 hcomp
  exact ⟨b, Finset.mem_range.mpr (by omega), hb, a, hba, hsq, hlt⟩

/-! ## 第六部分：代价模型（开方按 O(log N) 计） -/

/-- 只跑 `b ≥ 1` 的那部分循环的候选数。`b = 0` 已被"判平方"特判拿走，
    所以循环次数严格不超过 `(N−25)/10`，不带 `+1`。 -/
def searchIntervalLengthPos (N : ℕ) : ℕ :=
  ((Finset.Icc 1 ((N - 25) / 10)).filter (fun b => (b ^ 2 + 1) % 3 = N % 3)).card

/-- 循环次数上界：`b ≥ 1` 的候选数 `≤ (N−25)/10`（无条件）。 -/
theorem searchIntervalLengthPos_le (N : ℕ) :
    searchIntervalLengthPos N ≤ (N - 25) / 10 := by
  unfold searchIntervalLengthPos
  calc ((Finset.Icc 1 ((N - 25) / 10)).filter (fun b => (b ^ 2 + 1) % 3 = N % 3)).card
      ≤ (Finset.Icc 1 ((N - 25) / 10)).card := Finset.card_filter_le _ _
    _ = (N - 25) / 10 := by rw [Nat.card_Icc]; omega

/-- `b = 0` 通道就是平方判定：解与"`N` 是非平凡完全平方"等价。 -/
theorem zero_channel_is_square (N : ℕ) :
    (∃ a : ℕ, 1 < a ∧ a ^ 2 = N) ↔ ∃ p : ℕ, 1 < p ∧ p * p = N := by
  constructor
  · rintro ⟨a, ha, hsq⟩
    exact ⟨a, ha, by rw [← hsq, pow_two]⟩
  · rintro ⟨p, hp, hmul⟩
    exact ⟨p, hp, by rw [pow_two, hmul]⟩

/-- 开方项被循环吞掉：`N ≥ 85` 时 `log2 N ≤ (N−25)/10`。
    也就是说，按"开方 O(log N)"计价，开方不改变量级——主导项始终是循环。
    `85` 是精确阈值：`N = 84` 时 `log2 84 = 6 > 5 = (84−25)/10`。 -/
theorem sqrt_cost_absorbed (N : ℕ) (hN : 85 ≤ N) :
    Nat.log2 N ≤ (N - 25) / 10 := by
  rw [Nat.log2_eq_log_two]
  have hnp : N ≠ 0 := by omega
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow hnp
  have hkey : ∀ d : ℕ, 10 * (6 + d) + 35 < 2 ^ (6 + d + 1) := by
    intro d
    induction d with
    | zero => norm_num
    | succ j ih =>
        have hstep : 2 ^ (6 + (j + 1) + 1) = 2 * 2 ^ (6 + j + 1) := by
          rw [show 6 + (j + 1) + 1 = (6 + j + 1) + 1 by omega, pow_succ]
          ring
        nlinarith [ih]
  have hL6 : 6 ≤ (N - 25) / 10 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hL6
  have hbig : 10 * ((N - 25) / 10) + 35 < 2 ^ ((N - 25) / 10 + 1) := by
    rw [hd]
    exact hkey d
  have hNlt : N < 10 * ((N - 25) / 10) + 35 := by
    have h1 : N - 25 < ((N - 25) / 10 + 1) * 10 :=
      (Nat.div_lt_iff_lt_mul (k := 10) (x := N - 25) (y := (N - 25) / 10 + 1)
        (by norm_num)).mp (Nat.lt_succ_self _)
    have h2 : ((N - 25) / 10 + 1) * 10 = 10 * ((N - 25) / 10) + 10 := by ring
    omega
  calc N < 10 * ((N - 25) / 10) + 35 := hNlt
    _ < 2 ^ ((N - 25) / 10 + 1) := hbig

/-- 总代价：开方（`log2 N` 步）+ 循环（`≤ (N−25)/10` 步），
    在 `N ≥ 85` 时不超过 `2·(N−25)/10`。开方项占不到一半，量级即为循环的量级。 -/
theorem total_cost_le (N : ℕ) (hN : 85 ≤ N) :
    Nat.log2 N + searchIntervalLengthPos N ≤ 2 * ((N - 25) / 10) := by
  have h1 := sqrt_cost_absorbed N hN
  have h2 := searchIntervalLengthPos_le N
  omega

/-- 阈值 `85` 不能降到 `84`：该点开方项恰好反超。 -/
theorem sqrt_cost_sharp : ¬ (Nat.log2 84 ≤ (84 - 25) / 10) := by
  decide

/-! ## 第七部分：最坏情形定位（$b$ 关于小因子反序） -/

/-- `b` 关于小因子反序：同一个 `N` 的两组因子对，小因子越小，`b = (v−u)/2` 越大。
    这正是"最小素因子给出最大 `b`"的全部内容。 -/
theorem b_anti {N u v u' v' : ℕ} (huv : u * v = N) (hu'v' : u' * v' = N)
    (hu : 0 < u) (hu' : 0 < u') (huu' : u ≤ u') :
    (v' - u') / 2 ≤ (v - u) / 2 := by
  have hvv' : v' ≤ v := by
    by_contra h
    have h1 : v < v' := by omega
    nlinarith [huv, hu'v']
  exact Nat.div_le_div_right (by omega)

/-- 最坏情形上界：<span>任何**非平凡**轨道解的 `b` 都不超过最小素因子所对应的
    `b* = (N/p − p)/2`（`p = N.minFac`）。故 `b*` 是全部非平凡解中 `b` 的最大者。
    注意非平凡条件不可省：平凡解 `a−b = 1` 给出 `b = (N−1)/2`，远大于 `b*`。 -/
theorem b_le_minFac_bound {N : ℕ} (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0)
    (hcomp : IsCompositeN N) {a b : ℕ} (hb : b ≤ a) (hsq : a ^ 2 = N + b ^ 2)
    (hnt : 1 < a - b) :
    b ≤ (N / N.minFac - N.minFac) / 2 := by
  have hnp : ¬ Nat.Prime N := by
    obtain ⟨u, w, hu1, huw, huwN⟩ := hcomp
    intro hp
    have hdvd : u ∣ N := ⟨w, huwN.symm⟩
    rcases Nat.Prime.eq_one_or_self_of_dvd hp u hdvd with h | h
    · omega
    · have hN0 : 0 < N := by omega
      rw [h] at huwN
      have hw1 : w = 1 := by
        have hprod : N * w = N * 1 := by rw [Nat.mul_one]; exact huwN
        exact Nat.eq_of_mul_eq_mul_left hN0 hprod
      omega
  -- 令 c = a − b，则 N = c·(2b+c)
  obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
  have hc : 2 ≤ c := by omega
  have hNfac : N = c * (2 * b + c) := by nlinarith [hsq]
  set p := N.minFac with hpdef
  have hpprime : Nat.Prime p := by rw [hpdef]; exact Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := by rw [hpdef]; exact Nat.minFac_dvd N
  have hpv : p * (N / p) = N := Nat.mul_div_cancel' hpdvd
  have hmin : p ≤ c := by
    rw [hpdef]
    exact Nat.minFac_le_of_dvd hc ⟨2 * b + c, hNfac⟩
  have hp2 : 0 < p := hpprime.pos
  have hkey := b_anti (u := p) (v := N / p) (u' := c) (v' := 2 * b + c)
    hpv hNfac.symm hp2 (by omega) hmin
  have h2b : 2 * b + c - c = 2 * b := by omega
  rw [h2b] at hkey
  have h2bb : 2 * b / 2 = b :=
    Nat.mul_div_right b (m := 2) (by norm_num)
  rw [h2bb] at hkey
  exact hkey

/-- 上界可取到：最小素因子那一对因子确实给出一个非平凡解，其 `b` 恰为
    `b* = (N/p − p)/2`。与 `b_le_minFac_bound` 合起来：`b*` 就是全体非平凡解中
    `b` 的最大值，也就是最坏情形下枚举必须走到的那一点。 -/
theorem minFac_sol_attained {N : ℕ} (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0)
    (hcomp : IsCompositeN N) :
    ∃ a : ℕ, (N / N.minFac - N.minFac) / 2 ≤ a ∧
      a ^ 2 = N + ((N / N.minFac - N.minFac) / 2) ^ 2 ∧
      1 < a - (N / N.minFac - N.minFac) / 2 := by
  have hnp : ¬ Nat.Prime N := by
    obtain ⟨u, w, hu1, huw, huwN⟩ := hcomp
    intro hp
    have hdvd : u ∣ N := ⟨w, huwN.symm⟩
    rcases Nat.Prime.eq_one_or_self_of_dvd hp u hdvd with h | h
    · omega
    · have hN0 : 0 < N := by omega
      rw [h] at huwN
      have hw1 : w = 1 := by
        have hprod : N * w = N * 1 := by rw [Nat.mul_one]; exact huwN
        exact Nat.eq_of_mul_eq_mul_left hN0 hprod
      omega
  set p := N.minFac with hpdef
  have hpprime : Nat.Prime p := by rw [hpdef]; exact Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := by rw [hpdef]; exact Nat.minFac_dvd N
  have hpne2 : p ≠ 2 := by
    intro h
    have h2dvd : 2 ∣ N := h ▸ hpdvd
    have hmod : N % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
    have hodd2 : N % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hpodd : Odd p := by
    rcases hpprime.eq_two_or_odd' with h | h
    · exact absurd h hpne2
    · exact h
  have hpv : p * (N / p) = N := Nat.mul_div_cancel' hpdvd
  have hvodd : Odd (N / p) := (Nat.odd_mul.mp (by rw [hpv]; exact hodd)).2
  obtain ⟨x, hx⟩ : ∃ x, p = 2 * x + 1 := hpodd
  obtain ⟨y, hy⟩ : ∃ y, N / p = 2 * y + 1 := hvodd
  have hxy : x ≤ y := by
    have hle : p ≤ N / p := by rw [hpdef]; exact Nat.minFac_le_div (by omega) hnp
    omega
  have hNfac : N = (2 * x + 1) * (2 * y + 1) := by
    rw [← hx, ← hy]
    exact hpv.symm
  have hsq : (x + y + 1) ^ 2 = N + (y - x) ^ 2 := by
    have h1 : y - x + x = y := by omega
    nlinarith [hNfac, h1, hxy]
  have hb_eq : (N / p - p) / 2 = y - x := by
    rw [hy, hx]
    have h3 : 2 * y + 1 - (2 * x + 1) = 2 * (y - x) := by omega
    rw [h3]
    exact Nat.mul_div_right (y - x) (m := 2) (by norm_num)
  have hbN : (N / N.minFac - N.minFac) / 2 = y - x := by
    rw [← hpdef]
    exact hb_eq
  rw [hbN]
  refine ⟨x + y + 1, by omega, hsq, ?_⟩
  have hpge2 : 2 ≤ p := hpprime.two_le
  have hx1 : 1 ≤ x := by omega
  have hhh : x + y + 1 - (y - x) = 2 * x + 1 := by omega
  rw [hhh]
  omega

/-- 最坏样本核对：`N = 99995 = 5·7·2857`，最小因子对给出 `b* = (19999 − 5)/2 = 9997`。 -/
example : (99995 / 5 - 5) / 2 = 9997 := by norm_num

/-! ## 第八部分：首中步数（扫描实际停在哪个 `b`）

第七部分钉住的是**最大解** `b*`；升序扫描停在**首个**命中，即最小解 `b_*`。
这一部分给出 `b_*` 的精确值：它由"最靠近 `√N` 的那个真除子"决定。 -/

/-- 最大真除子：满足 `u ∣ N`、`2 ≤ u`、`u·u ≤ N` 的最大 `u`，
    即 `√N` 以下最大的非平凡除子（`N` 素数时为 `0`）。 -/
def uMax (N : ℕ) : ℕ := Nat.findGreatest (fun u => u ∣ N ∧ 2 ≤ u ∧ u * u ≤ N) N

/-- `uMax` 的三条基本性质：它确实整除 `N`、非平凡、并且不超过 `√N`。 -/
theorem uMax_spec {N : ℕ} (hcomp : IsCompositeN N) :
    uMax N ∣ N ∧ 2 ≤ uMax N ∧ uMax N * uMax N ≤ N := by
  obtain ⟨u, v, hu1, huv, huvN⟩ := hcomp
  have hdvd : u ∣ N := ⟨v, huvN.symm⟩
  have hle : u ≤ N := Nat.le_of_dvd (by nlinarith) hdvd
  exact Nat.findGreatest_spec (P := fun u => u ∣ N ∧ 2 ≤ u ∧ u * u ≤ N) hle
    ⟨hdvd, by omega, by nlinarith⟩

/-- `uMax` 的极大性：任何满足三条限制的除子都不超过它。 -/
theorem le_uMax {N u : ℕ} (h : u ∣ N) (h2 : 2 ≤ u) (hsq : u * u ≤ N) :
    u ≤ uMax N := by
  have hN0 : 0 < N := by nlinarith
  exact Nat.le_findGreatest (Nat.le_of_dvd hN0 h) ⟨h, h2, hsq⟩

/-- 任一组因子对都给出一个非平凡解，其 `b = (v−u)/2`。 -/
theorem sol_of_pair {N u v : ℕ} (hNodd : Odd N) (huv : u * v = N) (hu : 2 ≤ u)
    (hle : u ≤ v) :
    ∃ a : ℕ, a ^ 2 = N + ((v - u) / 2) ^ 2 ∧ 1 < a - (v - u) / 2 := by
  have huodd : Odd u := (Nat.odd_mul.mp (by rw [huv]; exact hNodd)).1
  have hvodd : Odd v := (Nat.odd_mul.mp (by rw [huv]; exact hNodd)).2
  obtain ⟨x, hx⟩ : ∃ x, u = 2 * x + 1 := huodd
  obtain ⟨y, hy⟩ : ∃ y, v = 2 * y + 1 := hvodd
  have hxy : x ≤ y := by omega
  have hNfac : N = (2 * x + 1) * (2 * y + 1) := by
    rw [← hx, ← hy]
    exact huv.symm
  have hsq : (x + y + 1) ^ 2 = N + (y - x) ^ 2 := by
    have h1 : y - x + x = y := by omega
    nlinarith [hNfac, h1, hxy]
  have hb : (v - u) / 2 = y - x := by
    rw [hy, hx]
    have h3 : 2 * y + 1 - (2 * x + 1) = 2 * (y - x) := by omega
    rw [h3]
    exact Nat.mul_div_right (y - x) (m := 2) (by norm_num)
  rw [hb]
  refine ⟨x + y + 1, hsq, ?_⟩
  have hx1 : 1 ≤ x := by omega
  have hh : x + y + 1 - (y - x) = 2 * x + 1 := by omega
  rw [hh]
  omega

/-- 首中步数被取到：`b_* = (N/uMax − uMax)/2` 本身就是解。 -/
theorem first_hit_attained {N : ℕ} (hN : 3 < N) (hodd : Odd N) (hcomp : IsCompositeN N) :
    ∃ a : ℕ, a ^ 2 = N + ((N / uMax N - uMax N) / 2) ^ 2 ∧
      1 < a - (N / uMax N - uMax N) / 2 := by
  obtain ⟨hdvd, h2, hsq⟩ := uMax_spec hcomp
  have huN : uMax N * (N / uMax N) = N := Nat.mul_div_cancel' hdvd
  have hpos : 0 < uMax N := by omega
  have hle : uMax N ≤ N / uMax N := by
    rw [Nat.le_div_iff_mul_le hpos]
    rw [Nat.mul_comm]
    exact hsq
  exact sol_of_pair hodd huN h2 hle

/-- 首中步数是最小解：任何非平凡解的 `b` 都不小于 `(N/uMax − uMax)/2`。 -/
theorem first_hit_le {N : ℕ} (hN : 3 < N) (hodd : Odd N) (hcomp : IsCompositeN N)
    {a b : ℕ} (hb : b ≤ a) (hs : a ^ 2 = N + b ^ 2) (hnt : 1 < a - b) :
    (N / uMax N - uMax N) / 2 ≤ b := by
  obtain ⟨hdvd, h2, hsq⟩ := uMax_spec hcomp
  obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
  have hc : 2 ≤ c := by omega
  have hNfac : N = c * (2 * b + c) := by nlinarith [hs]
  have hcdvd : c ∣ N := ⟨2 * b + c, hNfac⟩
  have hcsq : c * c ≤ N := by
    have h1 : c * c ≤ c * (2 * b + c) := Nat.mul_le_mul_left c (by omega)
    omega
  have hcle : c ≤ uMax N := le_uMax hcdvd hc hcsq
  have huN : uMax N * (N / uMax N) = N := Nat.mul_div_cancel' hdvd
  have hkey := b_anti (u := c) (v := 2 * b + c) (u' := uMax N) (v' := N / uMax N)
    hNfac.symm huN (by omega) (by omega) hcle
  have h2b : 2 * b + c - c = 2 * b := by omega
  rw [h2b, Nat.mul_div_right b (m := 2) (by norm_num)] at hkey
  exact hkey

/-- 首中定位：`b_* = (N/uMax − uMax)/2` 既是解，又是全部非平凡解中最小的那个。
    与推论 4.6 合起来：`b_* ≤ b` 对每个解成立，`b ≤ b*` 亦然，二者只在 `N` 恰有
    一对非平凡因子（`N = 5q` 型）时重合。 -/
theorem first_hit_spec {N : ℕ} (hN : 3 < N) (hodd : Odd N) (hcomp : IsCompositeN N) :
    (∃ a : ℕ, a ^ 2 = N + ((N / uMax N - uMax N) / 2) ^ 2 ∧
        1 < a - (N / uMax N - uMax N) / 2) ∧
      ∀ a b : ℕ, b ≤ a → a ^ 2 = N + b ^ 2 → 1 < a - b → (N / uMax N - uMax N) / 2 ≤ b :=
  ⟨first_hit_attained hN hodd hcomp, fun _ _ hb hs hnt => first_hit_le hN hodd hcomp hb hs hnt⟩

/-- 首中不超过最坏：`b_* ≤ b*`，等号当且仅当因子对唯一（此处只证 `≤`）。 -/
theorem first_hit_le_worst {N : ℕ} (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0)
    (hcomp : IsCompositeN N) :
    (N / uMax N - uMax N) / 2 ≤ (N / N.minFac - N.minFac) / 2 := by
  obtain ⟨a, hsq, hnt⟩ := first_hit_attained hN hodd hcomp
  have hb : (N / uMax N - uMax N) / 2 ≤ a := by
    have hle2 : ((N / uMax N - uMax N) / 2) ^ 2 ≤ a ^ 2 := by rw [hsq]; omega
    nlinarith
  exact b_le_minFac_bound hN hodd h3 hcomp hb hsq hnt

/-- 数值抽查：`99985 = 5·19997`，只有一对非平凡因子，`b_* = b* = 9996`。 -/
example : uMax 99985 = 5 := by native_decide
example : (99985 / 5 - 5) / 2 = 9996 := by norm_num
/-- 多因子样本：`99995 = 5·7·2857`，首中 `b_* = 1411 < 9997 = b*`。 -/
example : uMax 99995 = 35 := by native_decide

/-! ## 第八部分半：复杂度类别（§7.4 的 Θ 那一半）

§4.7 钉住的是**常数因子**：`b_* = σ(N) = (N/u* − u*)/2`（`u* = uMax N`）。
这一部分补上**复杂度类别**，即把"最坏 Θ(N)、均衡 O(√N)"从经验判断变成定理。

三条主线：
1. `sigma_cost_le_tenth`：所有 `6k±1` 型合数满足 `10σ ≤ N − 25`（线性上界，常数 1/10）；
2. `uMax_five_mul` + `sigma_five_mul` + `worst_case_linear`：`N = 5p`（`p` 素数）时 `u* = 5`、
   `σ = (p−5)/2`，上界**逐点取等**，且这样的 `N` 无穷多 ⇒ 最坏情形是 `Θ(N)`，
   `O(√N)` 不可能对全体合数成立；
3. `balanced_sublinear`：因子均衡（`N ≤ 4u²`）时 `v − u ≤ 3u`，取 `u = u*` 得 `σ ≤ 3√N/2`
   ⇒ 次线性只在均衡分支成立，这就是"`O(√N)` 的条件"的准确含义。 -/

/-- 线性族的最大真除子：`N = 5p`（`p` 素数、`p ≥ 7`）时 `u* = 5`。
    证明用 `gcd(u,5)` 分两支：互素则 `u ∣ p`，否则 `u = 5` 或 `u = 5p`，后者违反 `u² ≤ N`。 -/
theorem uMax_five_mul {p : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) : uMax (5 * p) = 5 := by
  have hcomp : IsCompositeN (5 * p) := ⟨5, p, by norm_num, by omega, rfl⟩
  have h5le : 5 ≤ uMax (5 * p) := by
    refine le_uMax (N := 5 * p) ⟨p, rfl⟩ (by norm_num) ?_
    nlinarith
  obtain ⟨hdvd, h2, hsq⟩ := uMax_spec (N := 5 * p) hcomp
  set u := uMax (5 * p) with hu
  have hg : Nat.gcd u 5 = 1 ∨ Nat.gcd u 5 = 5 :=
    Nat.Prime.eq_one_or_self_of_dvd Nat.prime_five _ (Nat.gcd_dvd_right u 5)
  rcases hg with hg | hg
  · have hcop : Nat.Coprime u 5 := hg
    have hudvd : u ∣ p := Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
    rcases Nat.Prime.eq_one_or_self_of_dvd hp u hudvd with h | h
    · rw [h] at h2
      omega
    · rw [h] at hsq
      nlinarith
  · have h5dvd : 5 ∣ u := by
      have h := Nat.gcd_dvd_left u 5
      rwa [hg] at h
    obtain ⟨t, ht⟩ := h5dvd
    have hdvd' : 5 * t ∣ 5 * p := by rw [← ht]; exact hdvd
    have htpdvd : t ∣ p := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 5) hdvd'
    rcases Nat.Prime.eq_one_or_self_of_dvd hp t htpdvd with h | h
    · rw [ht, h]
    · rw [ht, h] at hsq
      nlinarith

/-- 线性族的首中步数：`N = 5p`（`p` 素数、`p ≥ 7`）时 `σ = (p − 5)/2`。 -/
theorem sigma_five_mul {p : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    (5 * p / uMax (5 * p) - uMax (5 * p)) / 2 = (p - 5) / 2 := by
  rw [uMax_five_mul hp hp7]
  have h5 : 5 * p / 5 = p := Nat.mul_div_right p (by norm_num : 0 < 5)
  rw [h5]

/-- **线性上界**：任何 `6k±1` 型合数都满足 `10σ ≤ N − 25`。
    中间用小因子 `p = N.minFac ≥ 5`：`2σ ≤ N/p − p ≤ N/5 − 5`。 -/
theorem sigma_cost_le_tenth {N : ℕ} (hN : 3 < N) (hodd : Odd N) (h3 : N % 3 ≠ 0)
    (hcomp : IsCompositeN N) :
    10 * ((N / uMax N - uMax N) / 2) ≤ N - 25 := by
  set p := N.minFac with hpdef
  have hpprime : Nat.Prime p := by rw [hpdef]; exact Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := by rw [hpdef]; exact Nat.minFac_dvd N
  have hp2 : p ≠ 2 := by
    intro h
    have h2dvd : 2 ∣ N := h ▸ hpdvd
    have hN2 : N % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
    have hodd2 : N % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hoddp : p % 2 = 1 := by
    rcases hpprime.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hp3 : p ≠ 3 := by
    intro h
    have h3dvd : 3 ∣ N := h ▸ hpdvd
    have hN3 : N % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3dvd
    exact h3 hN3
  have hp5 : 5 ≤ p := by
    have h2 : 2 ≤ p := hpprime.two_le
    omega
  have hworst := first_hit_le_worst hN hodd h3 hcomp
  have h2sigma : 2 * ((N / uMax N - uMax N) / 2) ≤ N / p - p := by
    have h1 : 2 * ((N / uMax N - uMax N) / 2) ≤ 2 * ((N / p - p) / 2) :=
      Nat.mul_le_mul_left 2 hworst
    have h2 : 2 * ((N / p - p) / 2) ≤ N / p - p := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self (N / p - p) 2
    omega
  have hNp : N / p ≤ N / 5 := Nat.div_le_div_left hp5 (by norm_num)
  have hsub : N / p - p ≤ N / 5 - 5 := by omega
  have hstep : 5 * (2 * ((N / uMax N - uMax N) / 2)) ≤ N - 25 := by
    have h := Nat.mul_le_mul_left 5 (le_trans h2sigma hsub)
    have hdist : 5 * (N / 5 - 5) = 5 * (N / 5) - 25 := by rw [Nat.mul_sub]
    rw [hdist] at h
    have hdiv : 5 * (N / 5) ≤ N := by
      have h' := Nat.div_mul_le_self N 5
      omega
    omega
  calc 10 * ((N / uMax N - uMax N) / 2)
      = 5 * (2 * ((N / uMax N - uMax N) / 2)) := by
        rw [show (10 : ℕ) = 5 * 2 from by norm_num, Nat.mul_assoc]
    _ ≤ N - 25 := hstep

/-- **最坏情形是线性的**：对任意上界 `X` 都有 `N ≥ X` 使线性上界取等。
    取 `N = 5p`（`p` 为大于 `max(X,7)` 的素数，由 `Nat.exists_infinite_primes` 保证）。 -/
theorem worst_case_linear (X : ℕ) :
    ∃ N, X ≤ N ∧ IsCompositeN N ∧ (N - 25) / 10 = (N / uMax N - uMax N) / 2 := by
  obtain ⟨p, hXp, hp⟩ := Nat.exists_infinite_primes (max X 7)
  have hp7 : 7 ≤ p := le_trans (le_max_right X 7) hXp
  refine ⟨5 * p, by omega, ⟨5, p, by norm_num, by omega, rfl⟩, ?_⟩
  rw [sigma_five_mul hp hp7]
  have hsub : 5 * p - 25 = 5 * (p - 5) := by omega
  rw [hsub, show (10 : ℕ) = 2 * 5 from by norm_num, Nat.mul_comm 5 (p - 5),
    Nat.mul_div_mul_right (p - 5) 2 (by norm_num : 0 < 5)]

/-- **均衡分支的次线性**：若 `N ≤ 4u²`（大因子没有失控），则 `v − u ≤ 3u`。
    取 `u = u*` 即得 `σ ≤ 3u*/2 ≤ 3√N/2`——这就是"`O(√N)` 只在因子均衡时成立"的机器版本。 -/
theorem balanced_sublinear {N u v : ℕ} (huv : u * v = N) (hu : 0 < u)
    (hbal : N ≤ 4 * (u * u)) : v - u ≤ 3 * u := by
  have hv : v ≤ 4 * u := by
    have h1 : u * v ≤ u * (4 * u) := by nlinarith [huv, hbal]
    exact Nat.le_of_mul_le_mul_left h1 hu
  omega

/-! ### 定理 4.11：取等的充要条件是 `u* = 5`

定理 4.9 只证了充分方向（`N = 5p ⇒` 取等）。这一条把逆方向补上，于是
"上界逐点取等"有了完整的充要刻画，`125 = 5³` 这类非 `5p` 的点也不再是例外。

代数只有一步：设 `u = u*`、`m = N/u`、`N = um`，则 `10σ = 5(m − u)`，
`5(m−u) = N − 25` 两边乘以 `u` 得 `5um − 5u² = uN − 25u`，即
`(5 − u)(m + 5) = 0`；由 `m + 5 > 0` 得 `u = 5`。 -/

/-- 无除法版核心：`u ∣ N`、`2 ≤ u`、`u² ≤ N`、`25 ≤ N` 时 `5·(N/u − u) = N − 25 ↔ u = 5`。 -/
theorem five_mul_sub_iff {N u : ℕ} (hN : 25 ≤ N) (hdvd : u ∣ N) (h2 : 2 ≤ u)
    (hsq : u * u ≤ N) : 5 * (N / u - u) = N - 25 ↔ u = 5 := by
  have hu0 : 0 < u := by omega
  have huN : u * (N / u) = N := Nat.mul_div_cancel' hdvd
  have hmge : u ≤ N / u := by
    rw [Nat.le_div_iff_mul_le hu0, Nat.mul_comm]
    exact hsq
  constructor
  · intro h
    have hcast : (5 : ℤ) * ((N / u : ℕ) : ℤ) - 5 * (u : ℤ) = (N : ℤ) - 25 := by
      have h1 : ((5 * (N / u - u) : ℕ) : ℤ) = ((N - 25 : ℕ) : ℤ) := by rw [h]
      push_cast at h1
      rw [Nat.cast_sub hmge] at h1
      have hNc : ((N - 25 : ℕ) : ℤ) = (N : ℤ) - 25 := by
        rw [Nat.cast_sub hN]
        norm_num
      rw [hNc] at h1
      linarith
    have hcast2 : (N : ℤ) = (u : ℤ) * ((N / u : ℕ) : ℤ) := by
      have h3 := congrArg (Nat.cast : ℕ → ℤ) huN
      push_cast at h3
      exact h3.symm
    have hfac : (5 - (u : ℤ)) * (((N / u : ℕ) : ℤ) + 5) = 0 := by nlinarith
    have hpos : ((N / u : ℕ) : ℤ) + 5 ≠ 0 := by
      have hnn : (0 : ℤ) ≤ ((N / u : ℕ) : ℤ) := Nat.cast_nonneg _
      intro hz
      linarith
    have h5 : (5 - (u : ℤ)) = 0 := by
      rcases mul_eq_zero.mp hfac with h' | h'
      · exact h'
      · exact absurd h' hpos
    omega
  · intro h
    subst h
    have h5 : 5 * (N / 5) = N := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hdvd
    rw [Nat.mul_sub]
    omega

/-- **定理 4.11（取等充要）**：`N` 奇、合数、`N ≥ 25` 时，`10σ(N) = N − 25 ⇔ u*(N) = 5`。
    与定理 4.8（`10σ ≤ N − 25`）合起来，上界在哪些 `N` 上恰好取等被完全刻画。 -/
theorem sigma_eq_iff_umax_five {N : ℕ} (hN : 25 ≤ N) (hodd : Odd N) (hcomp : IsCompositeN N) :
    10 * ((N / uMax N - uMax N) / 2) = N - 25 ↔ uMax N = 5 := by
  obtain ⟨hdvd, h2, hsq⟩ := uMax_spec hcomp
  have hmN : uMax N * (N / uMax N) = N := Nat.mul_div_cancel' hdvd
  have hodd' : Odd (uMax N * (N / uMax N)) := by rw [hmN]; exact hodd
  have huodd : Odd (uMax N) := (Nat.odd_mul.mp hodd').1
  have hmodd : Odd (N / uMax N) := (Nat.odd_mul.mp hodd').2
  obtain ⟨x, hx⟩ := huodd
  obtain ⟨y, hy⟩ := hmodd
  have hd : N / uMax N - uMax N = (y - x) + (y - x) := by
    rw [hy, hx]
    omega
  have hA : 10 * ((N / uMax N - uMax N) / 2) = 5 * (N / uMax N - uMax N) := by
    rw [hd]
    have hhalf : ((y - x) + (y - x)) / 2 = y - x := by omega
    rw [hhalf]
    ring
  rw [hA]
  exact five_mul_sub_iff hN hdvd h2 hsq

/-- 数值抽查：`125 = 5³` 不是 `5p` 形，但 `u* = 5`，故同样取等——T30 的那一个"例外"其实是正例。 -/
example : uMax 125 = 5 := by native_decide
example : 10 * ((125 / uMax 125 - uMax 125) / 2) = 125 - 25 := by native_decide

/-! ### 引理 4.13：奇素数三次方的一步平方差

`a=(p²+p)/2`、`b=(p²-p)/2`，则 `a²-b²=p³`。这对每个合数 `N=pq` 都成立（`a-b=p` 是最小因子、
`a+b=N/p`），因此它给的是**平凡因子对**、不是"取等"的证据；`p³` 取等只在 `p=5`（`125`）。
证明手法：先写闭式 `p²±p = 2(·)`，用 `Nat.mul_div_cancel` 消掉 `/2`，再用 `Nat.sq_sub_sq`
与两条线性的差/和公式收尾——`omega` 只在不带 `/2` 的闭式上工作，这正是草稿卡住的地方。 -/

/-- 引理 4.13：奇素数三次方的一步平方差。 -/
theorem cube_eq_sq_sub_sq (p : ℕ) (hp : Odd p) :
    ((p ^ 2 + p) / 2) ^ 2 - ((p ^ 2 - p) / 2) ^ 2 = p ^ 3 := by
  obtain ⟨k, rfl⟩ := hp
  have eA : (2 * k + 1) ^ 2 + (2 * k + 1) = 2 * (2 * k ^ 2 + 3 * k + 1) := by ring
  have eB : (2 * k + 1) ^ 2 - (2 * k + 1) = 2 * (2 * k ^ 2 + k) := by
    have e : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + k) + (2 * k + 1) := by ring
    rw [e, Nat.add_sub_cancel]
  have hA : ((2 * k + 1) ^ 2 + (2 * k + 1)) / 2 = 2 * k ^ 2 + 3 * k + 1 := by
    rw [eA]; exact Nat.mul_div_right _ (by norm_num)
  have hB : ((2 * k + 1) ^ 2 - (2 * k + 1)) / 2 = 2 * k ^ 2 + k := by
    rw [eB]; exact Nat.mul_div_right _ (by norm_num)
  rw [hA, hB]
  have h1 : 2 * k ^ 2 + 3 * k + 1 - (2 * k ^ 2 + k) = 2 * k + 1 := by omega
  have h2 : 2 * k ^ 2 + 3 * k + 1 + (2 * k ^ 2 + k) = (2 * k + 1) ^ 2 := by ring
  rw [Nat.sq_sub_sq, h1, h2]
  ring

/-- 推论 4.13.1 的代数核：`(p³-25)-5(p²-p)=(p-5)(p²+5)`，即 `(N-25)-10σ=(p-5)(p²+5)`，
故 `p³` 取等当且仅当 `p=5`（注意被减数顺序：写成 `10σ-(N-25)` 会差一个符号）。 -/
example (p : ℤ) : (p ^ 3 - 25) - 5 * (p ^ 2 - p) = (p - 5) * (p ^ 2 + 5) := by ring

example : ((7 ^ 2 + 7) / 2) ^ 2 - ((7 ^ 2 - 7) / 2) ^ 2 = 7 ^ 3 := by native_decide
example : ((11 ^ 2 + 11) / 2) ^ 2 - ((11 ^ 2 - 11) / 2) ^ 2 = 11 ^ 3 := by native_decide

/-! ### 引理 4.14：奇次幂的一步平方差（引理 4.13 的 $k$ 次推广）

因子对 `{p, p^(2k)}` 给出的那一步：`A=(p^(2k)+p)/2`、`B=(p^(2k)-p)/2`，
则 `A-B=p`、`A+B=p^(2k)`、`A²-B²=p^(2k+1)`。`k=1` 即引理 4.13。

只主张**充分**（这个平方差存在，即 `p^(2k+1)` 必是平方差可分解数），不主张它是首中：
`p=7,k=1` 时 `A=28`、`B=21`，`⌈√343⌉=19`，故这一步是第 10 步，且恰为 `343` 的首中；
`p=7,k=2` 时 `A=(2401+7)/2=1204`、`⌈√16807⌉=130`，这一步是第 1075 步，
而 `16807` 的首中在第 67 步（`a=196=(343+49)/2`，因子对取 `{49,343}` 而非 `{7,2401}`）；
`p=3,k=1` 时 `A=6=⌈√27⌉`，这才是真正的"首步命中"。逆方向（首中 ⇒ 奇次幂）不成立，不证。 -/

/-- 引理 4.14：奇数 `p` 的奇次幂 `p^(2k+1)`（`k ≥ 1`）是平方差可分解数，
分步为 `((p^(2k)+p)/2)² - ((p^(2k)-p)/2)² = p^(2k+1)`。 -/
theorem odd_power_one_step (p k : ℕ) (hp : Odd p) (hk : 1 ≤ k) :
    ((p ^ (2 * k) + p) / 2) ^ 2 - ((p ^ (2 * k) - p) / 2) ^ 2 = p ^ (2 * k + 1) := by
  set x := p ^ (2 * k) with hx
  have hxodd : Odd x := hp.pow
  have hpx : p ≤ x := Nat.le_self_pow (by omega) p
  have hA : 2 * ((x + p) / 2) = x + p := by
    have h := Nat.div_mul_cancel (even_iff_two_dvd.mp (hxodd.add_odd hp))
    rw [Nat.mul_comm]
    exact h
  have hB : 2 * ((x - p) / 2) = x - p := by
    have h := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.Odd.sub_odd hxodd hp))
    rw [Nat.mul_comm]
    exact h
  have hG1 : (x - p) / 2 + p = (x + p) / 2 := by
    apply Nat.mul_left_cancel (by norm_num : 0 < 2)
    rw [Nat.mul_add, hB, hA]
    omega
  have hsub : (x + p) / 2 - (x - p) / 2 = p := by omega
  have hG2 : (x + p) / 2 + (x - p) / 2 = x := by
    apply Nat.mul_left_cancel (by norm_num : 0 < 2)
    rw [Nat.mul_add, hA, hB]
    omega
  rw [Nat.sq_sub_sq, hG2, hsub, hx, pow_succ]

example : ((3 ^ 4 + 3) / 2) ^ 2 - ((3 ^ 4 - 3) / 2) ^ 2 = 3 ^ 5 := by native_decide
example : ((7 ^ 4 + 7) / 2) ^ 2 - ((7 ^ 4 - 7) / 2) ^ 2 = 7 ^ 5 := by native_decide
example : ((5 ^ 2 + 5) / 2) ^ 2 - ((5 ^ 2 - 5) / 2) ^ 2 = 5 ^ 3 := by native_decide

/-! ### 引理 4.12：取等点的完整刻画（升入定理档）

`uMax N = 5` 时 `N` 只有两种可能：`N = 5p`（`p` 素数）或 `N = 125`。
证明思路（三条闸门，全部可陈述）：

1. `N = 5m`，`m` 合数则 `5 ∣ m`：写 `m = a·b`（`2 ≤ a ≤ b`），则 `a ∣ N`、`a² ≤ ab = m ≤ N`，
   故 `a ≤ uMax N = 5`；再由 `N` 奇（`a ≠ 2,4`）与 `3 ∤ N`（`a ≠ 3`）逼出 `a = 5`。
2. `N = 25k` 时 `N < 625`：否则 `25` 是满足 `25² ≤ N` 的除子，与 `uMax N = 5` 冲突。
3. `k ≥ 7` 时 `k` 也是合格除子（`k² ≤ 25k`），再次冲突；于是 `k ≤ 6`，配上 `k` 奇、`3 ∤ k`
   只剩 `k = 5`。

注意 `3 ∤ N` 不可省：`45 = 5·9`、`75 = 5·15` 也取等（此时 `3 ∣ N`）。 -/

/-- 引理 4.12 的核心方向：`uMax N = 5` 强制 `N = 5p`（`p` 素数）或 `N = 125`。 -/
theorem uMax_five_classification {N : ℕ} (hN : 25 ≤ N) (hodd : Odd N) (h3 : ¬ 3 ∣ N)
    (hcomp : IsCompositeN N) (hu : uMax N = 5) :
    (∃ p : ℕ, p.Prime ∧ N = 5 * p) ∨ N = 125 := by
  obtain ⟨hdvd, -, -⟩ := uMax_spec hcomp
  rw [hu] at hdvd
  obtain ⟨m, rfl⟩ : ∃ m, N = 5 * m := hdvd
  have hm2 : 2 ≤ m := by omega
  by_cases hmp : m.Prime
  · exact Or.inl ⟨m, hmp, rfl⟩
  · right
    -- 第一步：`m` 合数则 `5 ∣ m`
    have h5m : 5 ∣ m := by
      obtain ⟨a, b, ha2, hle, hab⟩ : ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ a * b = m := by
        obtain ⟨a, b, ha_lt, hb_lt, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hm2).1 hmp
        have ha0 : a ≠ 0 := by
          rintro rfl
          rw [Nat.zero_mul] at hab
          omega
        have hb0 : b ≠ 0 := by
          rintro rfl
          rw [Nat.mul_zero] at hab
          omega
        have ha2 : 2 ≤ a := by
          rcases Nat.lt_or_ge a 2 with h | h
          · interval_cases a
            · exact absurd rfl ha0
            · rw [Nat.one_mul] at hab
              omega
          · exact h
        have hb2 : 2 ≤ b := by
          rcases Nat.lt_or_ge b 2 with h | h
          · interval_cases b
            · exact absurd rfl hb0
            · rw [Nat.mul_one] at hab
              omega
          · exact h
        rcases le_total a b with h | h
        · exact ⟨a, b, ha2, h, hab⟩
        · exact ⟨b, a, hb2, h, by rw [Nat.mul_comm]; exact hab⟩
      have hdvd : a ∣ 5 * m := ⟨5 * b, by rw [← hab]; ring⟩
      have hsq : a * a ≤ 5 * m := by nlinarith
      have hle5 : a ≤ 5 := by
        have h := le_uMax hdvd ha2 hsq
        rwa [hu] at h
      have ha5 : a = 5 := by
        interval_cases a
        · obtain ⟨c, hc⟩ : 2 ∣ m := ⟨b, hab.symm⟩
          obtain ⟨c', hc'⟩ := hodd
          omega
        · exact absurd (dvd_mul_of_dvd_right (⟨b, hab.symm⟩ : 3 ∣ m) 5) h3
        · have h2m : 2 ∣ m := ⟨2 * b, by rw [← hab]; ring⟩
          obtain ⟨c, hc⟩ := h2m
          obtain ⟨c', hc'⟩ := hodd
          omega
        · rfl
      exact ⟨b, by rw [← hab, ha5]⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = 5 * k := h5m
    have hN25 : 5 * (5 * k) = 25 * k := by ring
    rw [hN25] at hN hodd h3 hu ⊢
    have hk1 : 1 ≤ k := by omega
    have hk2 : 2 ≤ k := by
      rcases Nat.eq_or_lt_of_le hk1 with h | h
      · obtain rfl : k = 1 := h.symm
        exact absurd (by decide : Nat.Prime (5 * 1)) hmp
      · omega
    -- 第二步：`N < 625`，否则 `25` 是坏除子
    have hlt : 25 * k < 625 := by
      by_contra h
      push Not at h
      have hle : 25 ≤ uMax (25 * k) :=
        le_uMax (dvd_mul_right 25 k) (by norm_num) (by nlinarith)
      rw [hu] at hle
      omega
    -- 第三步：`k ≥ 7` 同样是坏除子
    have hk6 : k ≤ 6 := by
      by_contra h
      push Not at h
      have hle : k ≤ uMax (25 * k) :=
        le_uMax (dvd_mul_left k 25) hk2 (by nlinarith)
      rw [hu] at hle
      omega
    -- 第四步：`k` 奇、`3 ∤ k`，故 `k = 5`
    have hoddk : Odd k := (Nat.odd_mul.mp hodd).2
    have h3k : ¬ 3 ∣ k := fun h => h3 (dvd_mul_of_dvd_right h 25)
    obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := hoddk
    have h3t : ¬ 3 ∣ 2 * t + 1 := by
      rw [← ht]
      exact h3k
    rw [ht] at hk2 hk6 ⊢
    have ht1 : 1 ≤ t := by omega
    have ht2 : t ≤ 2 := by omega
    interval_cases t
    · exact absurd (by norm_num : (3 : ℕ) ∣ 3) h3t
    · norm_num

/-- 引理 4.12（完整刻画，双向）：在 `N` 奇、`3 ∤ N`、合数、`N ≥ 25` 的域内，
`10σ(N) = N − 25` 当且仅当 `N = 5p`（`p` 素数）或 `N = 125`。
反方向按 `p ∈ {2,3,5}`（`decide` 收口）与 `p ≥ 7`（`uMax_five_mul`）两支处理。 -/
theorem equal_set_classification {N : ℕ} (hN : 25 ≤ N) (hodd : Odd N) (h3 : ¬ 3 ∣ N)
    (hcomp : IsCompositeN N) :
    10 * ((N / uMax N - uMax N) / 2) = N - 25 ↔
      (∃ p : ℕ, p.Prime ∧ N = 5 * p) ∨ N = 125 := by
  rw [sigma_eq_iff_umax_five hN hodd hcomp]
  constructor
  · intro hu
    exact uMax_five_classification hN hodd h3 hcomp hu
  · rintro (⟨p, hp, rfl⟩ | rfl)
    · rcases Nat.lt_or_ge p 7 with h | h
      · have hp2 : 2 ≤ p := hp.two_le
        rcases Nat.lt_or_ge p 3 with hlt3 | hge3
        · have hp2' : p = 2 := by omega
          rw [hp2'] at hodd
          obtain ⟨c, hc⟩ := hodd
          omega
        rcases Nat.lt_or_ge p 5 with hlt5 | hge5
        · rcases Nat.lt_or_ge p 4 with hlt4 | hge4
          · have hp3' : p = 3 := by omega
            rw [hp3'] at h3
            exact absurd (by norm_num : (3 : ℕ) ∣ 5 * 3) h3
          · have hp4' : p = 4 := by omega
            rw [hp4'] at hp
            exact absurd hp (by decide)
        · rcases Nat.lt_or_ge p 6 with hlt6 | hge6
          · have hp5' : p = 5 := by omega
            rw [hp5']
            decide
          · have hp6' : p = 6 := by omega
            rw [hp6'] at hp
            exact absurd hp (by decide)
      · exact uMax_five_mul hp h
    · decide

/-! ## 第九部分：模数扩张（通用定义 + 模 5、模 8）

`Orbit` 是模 3 的特例。这一部分给出任意模数的轨道定义、万能"不漏解"定理，
以及模 5（双通道，密度 3/5）与模 8（单通道，密度 1/4 或 1/2）的基数表。 -/

/-- 模 `m` 的平方剩余集（含 0）。 -/
def sqRes (m : ℕ) : Finset ℕ := (Finset.range m).image (fun x => x ^ 2 % m)

/-- 模 `m` 的轨道：使 `N + b²` 在模 `m` 下为平方剩余的剩余类 `b`。
    这是 `Orbit` 的推广——把"模 3 的单一同余式"换成"平方剩余判据"。 -/
def OrbitMod (m N : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun b => (N + b ^ 2) % m ∈ sqRes m)

/-- 每个平方都是平方剩余。 -/
theorem mem_sqRes {m x : ℕ} (hm : 0 < m) : x ^ 2 % m ∈ sqRes m := by
  refine Finset.mem_image.mpr ⟨x % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  show (x % m) ^ 2 % m = x ^ 2 % m
  exact (Nat.pow_mod x 2 m).symm

/-- **万能不漏解定理**：无论取哪个模数 `m`，任何真解的 `b` 都落在 `OrbitMod m N` 里。
    这就是"多模筛可以叠加"的合法性来源——筛只剪枝，绝不丢掉真解。 -/
theorem orbit_lock_mod {m N a b : ℕ} (hm : 0 < m) (h : a ^ 2 = N + b ^ 2) :
    b % m ∈ OrbitMod m N := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  have h1 : (N + (b % m) ^ 2) % m = (N + b ^ 2) % m := by
    have e1 : (N + (b % m) ^ 2) % m = (N % m + (b % m) ^ 2 % m) % m := Nat.add_mod ..
    have e2 : (N + b ^ 2) % m = (N % m + b ^ 2 % m) % m := Nat.add_mod ..
    have e3 : (b % m) ^ 2 % m = b ^ 2 % m := (Nat.pow_mod b 2 m).symm
    rw [e1, e2, e3]
  rw [h1, ← h]
  exact mem_sqRes hm

/-- 轨道只看 `N` 的剩余类。 -/
theorem OrbitMod_mod (m N : ℕ) : OrbitMod m N = OrbitMod m (N % m) := by
  unfold OrbitMod
  refine Finset.filter_congr ?_
  intro b _
  have e1 : (N + b ^ 2) % m = (N % m + b ^ 2 % m) % m := Nat.add_mod ..
  have e2 : (N % m + b ^ 2) % m = (N % m + b ^ 2 % m) % m := by
    rw [Nat.add_mod, Nat.mod_mod]
  rw [e2, e1]

/-- 模 3：`N ≢ 0` 时候选数为 1（`N≡1`）或 2（`N≡2`）——单通道，与原 `Orbit` 一致。 -/
theorem card_orbitMod_three (N : ℕ) (h : N % 3 ≠ 0) :
    (OrbitMod 3 N).card = if N % 3 = 1 then 1 else 2 := by
  rw [OrbitMod_mod]
  have key : ∀ k < 3, k ≠ 0 → (OrbitMod 3 k).card = (if k = 1 then 1 else 2) := by
    intro k hk h0
    interval_cases k <;> simp_all <;> decide
  exact key (N % 3) (Nat.mod_lt _ (by norm_num)) (by simpa using h)

/-- 模 5：`N ≡ ±1` 时 3 个候选（密度 3/5），`N ≡ ±2` 时 2 个（密度 2/5）。 -/
theorem card_orbitMod_five (N : ℕ) (h : N % 5 ≠ 0) :
    (OrbitMod 5 N).card = if N % 5 = 1 ∨ N % 5 = 4 then 3 else 2 := by
  rw [OrbitMod_mod]
  have key : ∀ k < 5, k ≠ 0 →
      (OrbitMod 5 k).card = (if k = 1 ∨ k = 4 then 3 else 2) := by
    intro k hk h0
    interval_cases k <;> simp_all <;> decide
  exact key (N % 5) (Nat.mod_lt _ (by norm_num)) (by simpa using h)

/-- 模 5 的 `N ≡ 1` 支是**双通道**：`b² ≡ 0` 与 `b² ≡ 4` 两类都可行，
    这与模 3 的单通道根本不同（模 3 时 `b²` 被 `N` 唯一钉死）。 -/
theorem channel_five_one {N b : ℕ} (h : N % 5 = 1) :
    b % 5 ∈ OrbitMod 5 N ↔ (b ^ 2 % 5 = 0 ∨ b ^ 2 % 5 = 4) := by
  rw [OrbitMod_mod, h]
  have key : ∀ j < 5, (j ∈ OrbitMod 5 1 ↔ (j ^ 2 % 5 = 0 ∨ j ^ 2 % 5 = 4)) := by
    intro j hj
    interval_cases j <;> decide
  have hkey := key (b % 5) (Nat.mod_lt _ (by norm_num))
  simpa [Nat.pow_mod, Nat.mod_mod] using hkey

/-- 模 8：`N ≡ 1,5` 时 2 个候选（密度 1/4），`N ≡ 3,7` 时 4 个（密度 1/2）。 -/
theorem card_orbitMod_eight (N : ℕ) (h2 : N % 2 = 1) :
    (OrbitMod 8 N).card = if N % 8 = 1 ∨ N % 8 = 5 then 2 else 4 := by
  rw [OrbitMod_mod]
  have key : ∀ k < 8, k % 2 = 1 →
      (OrbitMod 8 k).card = (if k = 1 ∨ k = 5 then 2 else 4) := by
    intro k hk ho
    interval_cases k <;> simp_all <;> decide
  exact key (N % 8) (Nat.mod_lt _ (by norm_num))
    (by rw [Nat.mod_mod_of_dvd N (b := 8) (c := 2) (by norm_num)]; exact h2)

/-- 模 8 的通道值：`N` 的剩余类决定唯一的 `b²` 通道。 -/
def chEight (N : ℕ) : ℕ := if N % 8 = 1 then 0 else if N % 8 = 5 then 4 else 1

/-- **模 8 是单通道**：`b` 可行当且仅当 `b²` 落在由 `N mod 8` 唯一确定的那个平方类。
    这就是"与模 3 同构"的精确含义——结构相同，只是通道宽度从 1/2 个剩余变为 2/4 个剩余。 -/
theorem channel_eight {N b : ℕ} (h2 : N % 2 = 1) :
    b % 8 ∈ OrbitMod 8 N ↔ b ^ 2 % 8 = chEight N := by
  rw [OrbitMod_mod]
  have key : ∀ k < 8, k % 2 = 1 → ∀ j < 8,
      (j ∈ OrbitMod 8 k ↔ j ^ 2 % 8 = chEight k) := by
    intro k hk ho j hj
    interval_cases k <;> interval_cases j <;> simp_all [chEight] <;> decide
  have hN8 : N % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have ho8 : (N % 8) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd N (b := 8) (c := 2) (by norm_num)]
    exact h2
  have hb8 : b % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h := key (N % 8) hN8 ho8 (b % 8) hb8
  simpa [chEight, Nat.pow_mod, Nat.mod_mod] using h

/-- 模 16：单通道且密度均匀为 1/4，比模 8 的 3/8 更紧。 -/
theorem card_orbitMod_sixteen (N : ℕ) (h2 : N % 2 = 1) :
    (OrbitMod 16 N).card = 4 := by
  rw [OrbitMod_mod]
  have key : ∀ k < 16, k % 2 = 1 → (OrbitMod 16 k).card = 4 := by
    intro k hk ho
    interval_cases k <;> simp_all <;> decide
  exact key (N % 16) (Nat.mod_lt _ (by norm_num))
    (by rw [Nat.mod_mod_of_dvd N (b := 16) (c := 2) (by norm_num)]; exact h2)

/-- **被整除时筛子完全失效**：若 `m ∣ N`，则 `N + b² ≡ b²` 恒为平方剩余，
    轨道退化为全体剩余类，候选数 `= m`（密度 1）。这就是"小素数模对自身倍数无效"的一般形式。 -/
theorem card_orbitMod_of_dvd (m N : ℕ) (hm : 0 < m) (h : m ∣ N) :
    (OrbitMod m N).card = m := by
  have hfilter : OrbitMod m N = Finset.range m := by
    unfold OrbitMod
    refine Finset.filter_true_of_mem ?_
    intro b _
    refine Finset.mem_image.mpr ⟨b % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
    show (b % m) ^ 2 % m = (N + b ^ 2) % m
    have e1 : (N + b ^ 2) % m = (N % m + b ^ 2 % m) % m := Nat.add_mod ..
    have e2 : N % m = 0 := Nat.mod_eq_zero_of_dvd h
    rw [e1, e2, Nat.zero_add, Nat.mod_mod]
    exact (Nat.pow_mod b 2 m).symm
  rw [hfilter, Finset.card_range]

/-- 模 7：`N` 为模 7 二次剩余（`1,2,4`）时 3 个候选（密度 3/7），否则 4 个（密度 4/7）。 -/
theorem card_orbitMod_seven (N : ℕ) (h : N % 7 ≠ 0) :
    (OrbitMod 7 N).card = if N % 7 = 1 ∨ N % 7 = 2 ∨ N % 7 = 4 then 3 else 4 := by
  rw [OrbitMod_mod]
  have key : ∀ k < 7, k ≠ 0 →
      (OrbitMod 7 k).card = (if k = 1 ∨ k = 2 ∨ k = 4 then 3 else 4) := by
    intro k hk h0
    interval_cases k <;> simp_all <;> decide
  exact key (N % 7) (Nat.mod_lt _ (by norm_num)) (by simpa using h)

/-- 通道集：轨道上所有可行的 `a² ≡ N + b²` 取值。通道数 `= card channels m N`。 -/
def channels (m N : ℕ) : Finset ℕ := (OrbitMod m N).image (fun b => (N + b ^ 2) % m)

/-- 通道集只依赖 `N` 的剩余类。 -/
theorem channels_mod (m N : ℕ) : channels m N = channels m (N % m) := by
  unfold channels
  rw [OrbitMod_mod]
  refine Finset.image_congr ?_
  intro b _
  simp only [Nat.add_mod, Nat.mod_mod]

/-- 模 7 **恒为双通道**（`7 ∤ N`）：轨道上的 `a²` 只取两个值。 -/
theorem channel_seven (N : ℕ) (h : N % 7 ≠ 0) : (channels 7 N).card = 2 := by
  rw [channels_mod]
  have key : ∀ k < 7, k ≠ 0 → (channels 7 k).card = 2 := by
    intro k hk h0
    interval_cases k <;> simp_all <;> decide
  exact key (N % 7) (Nat.mod_lt _ (by norm_num)) (by simpa using h)

/-- 模 11：`N` 为模 11 二次剩余（`1,3,4,5,9`）时 5 个候选（密度 5/11），否则 6 个（密度 6/11）。 -/
theorem card_orbitMod_eleven (N : ℕ) (h : N % 11 ≠ 0) :
    (OrbitMod 11 N).card =
      if N % 11 = 1 ∨ N % 11 = 3 ∨ N % 11 = 4 ∨ N % 11 = 5 ∨ N % 11 = 9 then 5 else 6 := by
  rw [OrbitMod_mod]
  have key : ∀ k < 11, k ≠ 0 →
      (OrbitMod 11 k).card =
        (if k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 9 then 5 else 6) := by
    intro k hk h0
    interval_cases k <;> simp_all <;> decide
  exact key (N % 11) (Nat.mod_lt _ (by norm_num)) (by simpa using h)

/-- 模 11 **恒为三通道**（`11 ∤ N`）。 -/
theorem channel_eleven (N : ℕ) (h : N % 11 ≠ 0) : (channels 11 N).card = 3 := by
  rw [channels_mod]
  have key : ∀ k < 11, k ≠ 0 → (channels 11 k).card = 3 := by
    intro k hk h0
    interval_cases k <;> simp_all <;> decide
  exact key (N % 11) (Nat.mod_lt _ (by norm_num)) (by simpa using h)

/-! ### 第 46 条：联合筛的密度乘积性与正下界 -/

/-- `N + b²` 模 `m` 只依赖 `b % m`。 -/
theorem add_sq_modEq (m N b : ℕ) : (N + b ^ 2) ≡ (N + (b % m) ^ 2) [MOD m] :=
  Nat.ModEq.add_left _ ((Nat.mod_modEq b m).symm.pow 2)

/-- **联合筛的密度乘积性（CRT 双射）**：`m1`、`m2` 互素时，
    联合轨道 `B_{m1·m2}(N)` 与积 `B_{m1}(N) × B_{m2}(N)` 等势，候选数相乘。

    这是"有限联合筛密度恒为正、永不塌缩"的严格来源：
    `ρ_{m1·m2} = ρ_{m1} · ρ_{m2}`，只要每个因子非空，联合就非空。

    注意口径：本定理只断言**关于 `N` 一致的正性**，
    不断言"随模数个数增加乘数不下降"——后者为假（每加一个素数模约乘 1/2）。 -/
theorem card_orbitMod_mul {m1 m2 N : ℕ} (hco : m1.Coprime m2) (h1 : 0 < m1) (h2 : 0 < m2) :
    (OrbitMod (m1 * m2) N).card = (OrbitMod m1 N).card * (OrbitMod m2 N).card := by
  have hm1 : m1 ≠ 0 := Nat.pos_iff_ne_zero.mp h1
  have hm2 : m2 ≠ 0 := Nat.pos_iff_ne_zero.mp h2
  have h12 : 0 < m1 * m2 := Nat.mul_pos h1 h2
  have hdvd1 : m1 ∣ m1 * m2 := dvd_mul_right m1 m2
  have hdvd2 : m2 ∣ m1 * m2 := dvd_mul_left m2 m1
  refine le_antisymm ?_ ?_
  · -- 一、联合 → 积：`b ↦ (b % m1, b % m2)` 单射
    refine le_trans (Finset.card_le_card_of_injOn (s := OrbitMod (m1 * m2) N)
      (t := (OrbitMod m1 N) ×ˢ (OrbitMod m2 N)) (fun b => (b % m1, b % m2)) ?_ ?_) ?_
    · intro b hb
      have hmem : (N + b ^ 2) % (m1 * m2) ∈ sqRes (m1 * m2) := (Finset.mem_filter.mp hb).2
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hmem
      have hw1 : (N + b ^ 2) ≡ w ^ 2 [MOD m1] := Nat.ModEq.of_dvd hdvd1 hw.symm
      have hw2 : (N + b ^ 2) ≡ w ^ 2 [MOD m2] := Nat.ModEq.of_dvd hdvd2 hw.symm
      have e1 : (N + (b % m1) ^ 2) ≡ w ^ 2 [MOD m1] := (add_sq_modEq m1 N b).symm.trans hw1
      have e2 : (N + (b % m2) ^ 2) ≡ w ^ 2 [MOD m2] := (add_sq_modEq m2 N b).symm.trans hw2
      have m1mem : (N + (b % m1) ^ 2) % m1 ∈ sqRes m1 := by
        refine Finset.mem_image.mpr ⟨w % m1, Finset.mem_range.mpr (Nat.mod_lt _ h1), ?_⟩
        show (w % m1) ^ 2 % m1 = (N + (b % m1) ^ 2) % m1
        rw [← Nat.pow_mod]
        exact e1.symm
      have m2mem : (N + (b % m2) ^ 2) % m2 ∈ sqRes m2 := by
        refine Finset.mem_image.mpr ⟨w % m2, Finset.mem_range.mpr (Nat.mod_lt _ h2), ?_⟩
        show (w % m2) ^ 2 % m2 = (N + (b % m2) ^ 2) % m2
        rw [← Nat.pow_mod]
        exact e2.symm
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h1), m1mem⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h2), m2mem⟩⟩
    · intro b hb b' hb' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have hlt : b < m1 * m2 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hlt' : b' < m1 * m2 := Finset.mem_range.mp (Finset.mem_filter.mp hb').1
      have hm : b % (m1 * m2) = b' % (m1 * m2) :=
        (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨e1, e2⟩
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at hm
      exact hm
    · rw [Finset.card_product]
  · -- 二、积 → 联合：CRT 合成单射
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (s := (OrbitMod m1 N) ×ˢ (OrbitMod m2 N))
      (t := OrbitMod (m1 * m2) N) (fun p : ℕ × ℕ => (Nat.chineseRemainder hco p.1 p.2 : ℕ)) ?_ ?_
    · intro p hp
      obtain ⟨b1, b2⟩ := p
      dsimp only
      obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hp
      obtain ⟨x1, -, hx1⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb1).2
      obtain ⟨x2, -, hx2⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb2).2
      have hc1 : (Nat.chineseRemainder hco b1 b2 : ℕ) ≡ b1 [MOD m1] :=
        (Nat.chineseRemainder hco b1 b2).prop.1
      have hc2 : (Nat.chineseRemainder hco b1 b2 : ℕ) ≡ b2 [MOD m2] :=
        (Nat.chineseRemainder hco b1 b2).prop.2
      have hx1' : (Nat.chineseRemainder hco x1 x2 : ℕ) ≡ x1 [MOD m1] :=
        (Nat.chineseRemainder hco x1 x2).prop.1
      have hx2' : (Nat.chineseRemainder hco x1 x2 : ℕ) ≡ x2 [MOD m2] :=
        (Nat.chineseRemainder hco x1 x2).prop.2
      have hs1 : (Nat.chineseRemainder hco x1 x2 : ℕ) ^ 2
          ≡ N + (Nat.chineseRemainder hco b1 b2 : ℕ) ^ 2 [MOD m1] :=
        (hx1'.pow 2).trans (hx1.trans (Nat.ModEq.add_left N (hc1.symm.pow 2)))
      have hs2 : (Nat.chineseRemainder hco x1 x2 : ℕ) ^ 2
          ≡ N + (Nat.chineseRemainder hco b1 b2 : ℕ) ^ 2 [MOD m2] :=
        (hx2'.pow 2).trans (hx2.trans (Nat.ModEq.add_left N (hc2.symm.pow 2)))
      have hcomb : (Nat.chineseRemainder hco x1 x2 : ℕ) ^ 2
          ≡ N + (Nat.chineseRemainder hco b1 b2 : ℕ) ^ 2 [MOD m1 * m2] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨hs1, hs2⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.chineseRemainder_lt_mul hco b1 b2 hm1 hm2), ?_⟩
      refine Finset.mem_image.mpr
        ⟨(Nat.chineseRemainder hco x1 x2 : ℕ) % (m1 * m2),
          Finset.mem_range.mpr (Nat.mod_lt _ h12), ?_⟩
      show ((Nat.chineseRemainder hco x1 x2 : ℕ) % (m1 * m2)) ^ 2 % (m1 * m2)
        = (N + (Nat.chineseRemainder hco b1 b2 : ℕ) ^ 2) % (m1 * m2)
      rw [← Nat.pow_mod]
      exact hcomb
    · intro p hp q hq he
      obtain ⟨b1, b2⟩ := p
      obtain ⟨b1', b2'⟩ := q
      dsimp only at he ⊢
      obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hp
      obtain ⟨hb1', hb2'⟩ := Finset.mem_product.mp hq
      have b1lt : b1 < m1 := Finset.mem_range.mp (Finset.mem_filter.mp hb1).1
      have b2lt : b2 < m2 := Finset.mem_range.mp (Finset.mem_filter.mp hb2).1
      have b1lt' : b1' < m1 := Finset.mem_range.mp (Finset.mem_filter.mp hb1').1
      have b2lt' : b2' < m2 := Finset.mem_range.mp (Finset.mem_filter.mp hb2').1
      have e1 : (Nat.chineseRemainder hco b1 b2 : ℕ) % m1 = b1 := by
        rw [(Nat.chineseRemainder hco b1 b2).prop.1, Nat.mod_eq_of_lt b1lt]
      have e1' : (Nat.chineseRemainder hco b1' b2' : ℕ) % m1 = b1' := by
        rw [(Nat.chineseRemainder hco b1' b2').prop.1, Nat.mod_eq_of_lt b1lt']
      have e2 : (Nat.chineseRemainder hco b1 b2 : ℕ) % m2 = b2 := by
        rw [(Nat.chineseRemainder hco b1 b2).prop.2, Nat.mod_eq_of_lt b2lt]
      have e2' : (Nat.chineseRemainder hco b1' b2' : ℕ) % m2 = b2' := by
        rw [(Nat.chineseRemainder hco b1' b2').prop.2, Nat.mod_eq_of_lt b2lt']
      refine Prod.ext ?_ ?_
      · rw [← e1, he, e1']
      · rw [← e2, he, e2']

/-- 候选密度：候选数占模数的比（有理数）。 -/
noncomputable def density (m N : ℕ) : ℚ := ((OrbitMod m N).card : ℚ) / (m : ℚ)

/-- 密度的乘积性：`ρ_{m1·m2}(N) = ρ_{m1}(N) · ρ_{m2}(N)`。 -/
theorem density_mul {m1 m2 N : ℕ} (hco : m1.Coprime m2) (h1 : 0 < m1) (h2 : 0 < m2) :
    density (m1 * m2) N = density m1 N * density m2 N := by
  have hc : ((OrbitMod (m1 * m2) N).card : ℚ)
      = ((OrbitMod m1 N).card : ℚ) * ((OrbitMod m2 N).card : ℚ) := by
    rw [card_orbitMod_mul hco h1 h2]
    push_cast
    ring
  unfold density
  rw [hc]
  push_cast
  rw [div_mul_div_comm]

/-- **正下界**：每个因子的候选数都非零，则联合筛的候选集非空、密度严格为正。
    这与关于 `N` 的一致性合起来，就是"有限联合筛永不塌缩"的完整陈述。 -/
theorem density_pos_of_forall {m1 m2 N : ℕ} (hco : m1.Coprime m2) (h1 : 0 < m1) (h2 : 0 < m2)
    (hA : 0 < (OrbitMod m1 N).card) (hB : 0 < (OrbitMod m2 N).card) :
    0 < density (m1 * m2) N := by
  have hcard : 0 < (OrbitMod (m1 * m2) N).card := by
    rw [card_orbitMod_mul hco h1 h2]
    exact Nat.mul_pos hA hB
  have hq : (0 : ℚ) < ((OrbitMod (m1 * m2) N).card : ℚ) := by exact_mod_cast hcard
  have hqm : (0 : ℚ) < ((m1 * m2 : ℕ) : ℚ) := by
    have hp : (0 : ℚ) < (m1 : ℚ) * (m2 : ℚ) :=
      mul_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
    simpa using hp
  unfold density
  exact div_pos hq hqm

/-- 具体落地：模 `24 = 3·8` 的候选数是两模候选数之积（对一切 `N`）。 -/
theorem card_orbitMod_24 (N : ℕ) :
    (OrbitMod 24 N).card = (OrbitMod 3 N).card * (OrbitMod 8 N).card := by
  have h := card_orbitMod_mul (m1 := 3) (m2 := 8) (N := N) (by decide) (by norm_num) (by norm_num)
  simpa using h

/-- 具体落地：模 `168 = 24·7` 的候选数等于三模候选数之积。 -/
theorem card_orbitMod_168 (N : ℕ) :
    (OrbitMod 168 N).card
      = (OrbitMod 3 N).card * (OrbitMod 8 N).card * (OrbitMod 7 N).card := by
  have h := card_orbitMod_mul (m1 := 24) (m2 := 7) (N := N) (by decide) (by norm_num) (by norm_num)
  rw [show (168 : ℕ) = 24 * 7 from by norm_num, h, card_orbitMod_24]

/-- 具体落地：模 `1848 = 168·11` 的候选数等于四模候选数之积。 -/
theorem card_orbitMod_1848 (N : ℕ) :
    (OrbitMod 1848 N).card
      = (OrbitMod 3 N).card * (OrbitMod 8 N).card * (OrbitMod 7 N).card
        * (OrbitMod 11 N).card := by
  have h := card_orbitMod_mul (m1 := 168) (m2 := 11) (N := N) (by decide) (by norm_num) (by norm_num)
  rw [show (1848 : ℕ) = 168 * 11 from by norm_num, h, card_orbitMod_168]

/-- 具体落地：模 `24024 = 1848·13`（论文图 8.1 的第五点）的候选数等于五模候选数之积。 -/
theorem card_orbitMod_24024 (N : ℕ) :
    (OrbitMod 24024 N).card
      = (OrbitMod 3 N).card * (OrbitMod 8 N).card * (OrbitMod 7 N).card
        * (OrbitMod 11 N).card * (OrbitMod 13 N).card := by
  have h := card_orbitMod_mul (m1 := 1848) (m2 := 13) (N := N) (by decide) (by norm_num) (by norm_num)
  rw [show (24024 : ℕ) = 1848 * 13 from by norm_num, h, card_orbitMod_1848]

/-! ## 数值抽查 -/

example : (FactorPairs 175).card = 2 := by native_decide
example : (FactorPairs 325).card = 2 := by native_decide
example : (FactorPairs 15).card = 1 := by native_decide
example : (FactorPairs 25).card = 1 := by native_decide
example : (FactorPairs 45).card = 2 := by native_decide
example : (FactorPairs 105).card = 3 := by native_decide
example : (FactorPairs 1001).card = 3 := by native_decide

end LaoChen
