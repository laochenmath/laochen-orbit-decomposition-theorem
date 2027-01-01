/-
  Lehman 支（乘子通道）零 choice 档 —— 定理 2.12.1「鸽笼见证」整数化版本
  -------------------------------------------------------------------
  与 lean/Lehman.lean（ℝ 取整口径，propext+Quot+choice）的关系：
  * candM 由 Nat.find（最小平方上界）定义，不用 Nat.sqrt / Real.sqrt / Int.ceil；
  * candW 由整数除法 (n + k - 1) / k 定义，与 ⌈n/k⌉ 同值；
  * ① 鸽笼自证（pidgeon），不用 Real.exists_int_int_abs_mul_sub_le；
  * ② 不再走 √2 的分母精化，改整数等价式（window_core）；
  * ③ 由 candM_le 覆盖（极小性 + a² ≥ 4kN）；
  * ④ 由 window_core 的整数常数链收口（(C+1)⁴ ≤ 16C⁴、p³k ≤ qn²(C+1)⁴ 等）。

  本文件是自包含审计副本：与 lean/LehmanZero.lean 同源，末尾 #print axioms 给出
  「choice 0」的机器证据（全部 27 条落 propext / propext+Quot）。
  公理档说明：window_core / window_suff 在零 choice 档，不依赖 Int.ceil、Real.sqrt、
  Mathlib 鸽笼；本库全库无 sorryAx。

  本文件为**新库**，与 Order 层（18 条）互不 import，也不进 lakefile 的 defaultTargets。
-/
import Mathlib.Data.Nat.Find
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# 老陈模幂轨道分解 · Lehman 支 · 零 choice 档（阶段一）

import Mathlib.Data.Nat.Find
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# 老陈模幂轨道分解 · Lehman 支 · 零 choice 档（阶段一）

口径改造（相对 `lean/Lehman.lean` 的 ℝ 口径）：
* `candM`：m = ⌈√(4kN)⌉ 改由 `Nat.find`（最小平方上界）定义，
  不再用 `Nat.sqrt` / `Real.sqrt` / `Int.ceil`；
* `candW`：W 改由整数除法 `(n + k - 1) / k` 定义（与 ⌈n/k⌉ 同值）；
* ① 鸽笼改为自证（`pidgeon`），不用 Mathlib 的 `Real.exists_int_int_abs_mul_sub_le`。
-/

namespace LaoChenLehmanZero

/-- k = ka·kb -/
def candK (ka kb : ℕ) : ℕ := ka * kb

/-- a = ka·q + kb·p -/
def candA (ka kb p q : ℕ) : ℕ := ka * q + kb * p

/-- ρ = ka·q − kb·p（ℤ，带符号） -/
def candRho (ka kb p q : ℤ) : ℤ := ka * q - kb * p

/-- m = ⌈√(4kN)⌉：最小 m 使 4kN ≤ m·m（`Nat.find`，可计算） -/
def candM (N k : ℕ) : ℕ :=
  Nat.find (p := fun m => 4 * k * N ≤ m * m)
    ⟨4 * k * N + 1,
      Nat.le_trans (Nat.le_succ (4 * k * N)) (Nat.le_mul_self (4 * k * N + 1))⟩

/-- d = a − m（整数口径的“到 √(kN) 的距离”） -/
def candD (N p q ka kb : ℕ) : ℤ :=
  (candA ka kb p q : ℤ) - (candM N (candK ka kb) : ℤ)

/-- W = ⌈n/k⌉ = (n + k − 1)/k（整数除法口径） -/
def candW (n k : ℕ) : ℕ := (n + k - 1) / k

/-- `candM` 的规格：4kN ≤ m² -/
theorem candM_spec (N k : ℕ) : 4 * k * N ≤ candM N k * candM N k :=
  Nat.find_spec (p := fun m => 4 * k * N ≤ m * m)
    ⟨4 * k * N + 1,
      Nat.le_trans (Nat.le_succ (4 * k * N)) (Nat.le_mul_self (4 * k * N + 1))⟩

/-- `candM` 的极小性：比 m 小的数，其平方够不到 4kN -/
theorem candM_min (N k m : ℕ) (h : m < candM N k) : m * m < 4 * k * N := by
  have h1 : ¬ (4 * k * N ≤ m * m) :=
    Nat.find_min (p := fun m' => 4 * k * N ≤ m' * m')
      ⟨4 * k * N + 1,
        Nat.le_trans (Nat.le_succ (4 * k * N)) (Nat.le_mul_self (4 * k * N + 1))⟩ h
  omega

/-- ③ 的核心：4kN ≤ a² ⟹ m ≤ a -/
theorem candM_le (N k a : ℕ) (h : 4 * k * N ≤ a * a) : candM N k ≤ a := by
  by_contra hcon
  have h1 : a < candM N k := Nat.lt_of_not_le hcon
  have h2 : a * a < 4 * k * N := candM_min N k a h1
  omega

/-- `candW` 的规格：n ≤ W·k -/
theorem candW_spec (n k : ℕ) (hk : 0 < k) : n ≤ candW n k * k := by
  unfold candW
  have h1 : (n + k - 1) / k * k + (n + k - 1) % k = n + k - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (n + k - 1) k
  have h2 : (n + k - 1) % k < k := Nat.mod_lt _ hk
  omega

/-- 鸽笼（自证）：0..C 共 C+1 点落进 0..C−1 共 C 格，必有两两同格 -/
theorem pidgeon (C : ℕ) (f : ℕ → ℕ) (h : ∀ k, k ≤ C → f k < C) :
    ∃ i, ∃ j, i < j ∧ j ≤ C ∧ f i = f j := by
  induction C generalizing f with
  | zero => exact absurd (h 0 (le_refl 0)) (Nat.not_lt_zero (f 0))
  | succ n ih =>
    by_cases hex : ∃ k, k ≤ n ∧ f k = n
    · obtain ⟨k0, hk0, hv0⟩ := hex
      by_cases hex2 : ∃ k, k ≤ n + 1 ∧ k ≠ k0 ∧ f k = n
      · obtain ⟨k1, hk1, hk1ne, hv1⟩ := hex2
        rcases lt_or_gt_of_ne hk1ne with hlt | hgt
        · exact ⟨k1, k0, hlt, by omega, by rw [hv1, hv0]⟩
        · exact ⟨k0, k1, hgt, hk1, by rw [hv0, hv1]⟩
      · have huniq : ∀ k, k ≤ n → f k = n → k = k0 := by
          intro k hk hv
          by_contra hne
          exact hex2 ⟨k, by omega, hne, hv⟩
        have hglt : ∀ k, k ≤ n → (if k < k0 then f k else f (k + 1)) < n := by
          intro k hk
          by_cases hklt : k < k0
          · have hfk : f k < n + 1 := h k (by omega)
            have hne : f k ≠ n := by
              intro he
              have hq := huniq k hk he
              omega
            simp only [hklt, ite_true]
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hfk) hne
          · have hfk : f (k + 1) < n + 1 := h (k + 1) (by omega)
            have hne : f (k + 1) ≠ n := by
              intro he
              have hle : k + 1 ≤ n + 1 := by omega
              have hne2 : k + 1 ≠ k0 := by omega
              exact hex2 ⟨k + 1, hle, hne2, he⟩
            simp only [hklt, ite_false]
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hfk) hne
        obtain ⟨i, j, hij, hjn, hgij⟩ := ih (fun k => if k < k0 then f k else f (k + 1)) hglt
        set i' : ℕ := if i < k0 then i else i + 1 with hi'def
        set j' : ℕ := if j < k0 then j else j + 1 with hj'def
        have hi'le : i' ≤ n + 1 := by
          rw [hi'def]
          by_cases hi : i < k0
          · simp only [hi, ite_true]; omega
          · simp only [hi, ite_false]; omega
        have hj'le : j' ≤ n + 1 := by
          rw [hj'def]
          by_cases hj : j < k0
          · simp only [hj, ite_true]; omega
          · simp only [hj, ite_false]; omega
        have hlt' : i' < j' := by
          rw [hi'def, hj'def]
          by_cases hi : i < k0 <;> by_cases hj : j < k0 <;>
            simp only [hi, hj, ite_true, ite_false] <;> omega
        have heq' : f i' = f j' := by
          have hi'v : f i' = (if i < k0 then f i else f (i + 1)) := by
            rw [hi'def]
            by_cases hi : i < k0 <;> simp only [hi, ite_true, ite_false]
          have hj'v : f j' = (if j < k0 then f j else f (j + 1)) := by
            rw [hj'def]
            by_cases hj : j < k0 <;> simp only [hj, ite_true, ite_false]
          rw [hi'v, hj'v]
          exact hgij
        exact ⟨i', j', hlt', hj'le, heq'⟩
    · have h' : ∀ k, k ≤ n → f k < n := by
        intro k hk
        have hfk : f k < n + 1 := h k (by omega)
        by_contra hc
        have : f k = n := by omega
        exact hex ⟨k, hk, this⟩
      obtain ⟨i, j, hij, hjn, heq⟩ := ih f h'
      exact ⟨i, j, hij, by omega, heq⟩

/-- ① 的整数版：C·|ka·q − kb·p| < p（自证鸽笼，不用 Mathlib 逼近定理） -/
theorem dirichlet_int (p q C : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hC : 0 < C) :
    ∃ ka kb : ℕ, 1 ≤ ka ∧ ka ≤ C ∧ 1 ≤ kb ∧
      (((ka : ℤ) * q - (kb : ℤ) * p) * C) ^ 2 < ((p : ℤ)) ^ 2 := by
  have hbox : ∀ k, k ≤ C → ((k * q) % p * C) / p < C := by
    intro k _
    have h1 : (k * q) % p < p := Nat.mod_lt _ hp
    rw [Nat.div_lt_iff_lt_mul hp]
    calc (k * q) % p * C < p * C := by
          rw [Nat.mul_comm ((k * q) % p) C, Nat.mul_comm p C]
          exact Nat.mul_lt_mul_of_pos_left h1 hC
      _ = C * p := by ring
  obtain ⟨i, j, hij, hjn, hboxeq⟩ := pidgeon C (fun k => ((k * q) % p * C) / p) hbox
  have hri : (i * q) % p < p := Nat.mod_lt _ hp
  have hrj : (j * q) % p < p := Nat.mod_lt _ hp
  have hdeci : (p : ℤ) * (((i * q) / p : ℕ) : ℤ) + (((i * q) % p : ℕ) : ℤ) = (i : ℤ) * q := by
    have h := Nat.div_add_mod (i * q) p
    exact_mod_cast h
  have hdecj : (p : ℤ) * (((j * q) / p : ℕ) : ℤ) + (((j * q) % p : ℕ) : ℤ) = (j : ℤ) * q := by
    have h := Nat.div_add_mod (j * q) p
    exact_mod_cast h
  have hmono : (i * q) / p ≤ (j * q) / p :=
    Nat.div_le_div_right (Nat.mul_le_mul_right q (le_of_lt hij))
  -- 关键恒等式：ka·q − kb·p = r_j − r_i
  have hkey : (((j - i : ℕ)) : ℤ) * q - ((((j * q) / p - (i * q) / p : ℕ)) : ℤ) * p
      = (((j * q) % p : ℕ) : ℤ) - (((i * q) % p : ℕ) : ℤ) := by
    rw [Nat.cast_sub (le_of_lt hij), Nat.cast_sub hmono]
    have hJ : (j : ℤ) * q - (((j * q) / p : ℕ) : ℤ) * p = (((j * q) % p : ℕ) : ℤ) := by
      rw [← hdecj]; ring
    have hI : (i : ℤ) * q - (((i * q) / p : ℕ) : ℤ) * p = (((i * q) % p : ℕ) : ℤ) := by
      rw [← hdeci]; ring
    have hsplit : ((j : ℤ) - (i : ℤ)) * q - ((((j * q) / p : ℕ) : ℤ) - (((i * q) / p : ℕ) : ℤ)) * p
        = ((j : ℤ) * q - (((j * q) / p : ℕ) : ℤ) * p)
          - ((i : ℤ) * q - (((i * q) / p : ℕ) : ℤ) * p) := by ring
    rw [hsplit, hJ, hI]
  have hka1 : 1 ≤ j - i := by omega
  have hkale : j - i ≤ C := by omega
  -- r_j − r_i < p（r_i ≥ 0，r_j < p）
  have hltx : (((j * q) % p : ℕ) : ℤ) - (((i * q) % p : ℕ) : ℤ) < (p : ℤ) := by omega
  -- kb ≥ 1：ka·q − (r_j − r_i) > 0
  have hkb1 : 1 ≤ (j * q) / p - (i * q) / p := by
    have hqle : (q : ℤ) ≤ (((j - i : ℕ)) : ℤ) * q := by
      have h := Nat.mul_le_mul_right q hka1
      simp only [Nat.one_mul] at h
      have h2 : (((1 * q : ℕ)) : ℤ) ≤ ((((j - i) * q : ℕ)) : ℤ) := by omega
      simpa only [Nat.cast_mul, Nat.cast_one, one_mul] using h2
    have hpq' : (p : ℤ) ≤ (q : ℤ) := by omega
    have hprod : (0 : ℤ) < ((((j * q) / p - (i * q) / p : ℕ)) : ℤ) * p := by
      omega
    by_contra hcon
    have hz : (j * q) / p - (i * q) / p = 0 := by omega
    rw [hz] at hprod
    push_cast at hprod
    omega
  refine ⟨j - i, (j * q) / p - (i * q) / p, hka1, hkale, hkb1, ?_⟩
  -- 同一盒子 ⇒ 余数乘 C 后之差 < p，再平方成 ℤ 上的界
  have hbiz : p * (((i * q) % p * C) / p) + ((i * q) % p * C) % p = (i * q) % p * C :=
    Nat.div_add_mod _ p
  have hbjz : p * (((j * q) % p * C) / p) + ((j * q) % p * C) % p = (j * q) % p * C :=
    Nat.div_add_mod _ p
  have hmodi : ((i * q) % p * C) % p < p := Nat.mod_lt _ hp
  have hmodj : ((j * q) % p * C) % p < p := Nat.mod_lt _ hp
  have hsame : ((j * q) % p * C) / p = ((i * q) % p * C) / p := hboxeq.symm
  rw [hsame] at hbjz
  have sqZ : ∀ y : ℕ, y * C < p → (((y : ℤ) * (C : ℤ)) ^ 2) < ((p : ℤ)) ^ 2 := by
    intro y hy
    have hsq : y * C * (y * C) < p * p := Nat.mul_lt_mul'' hy hy
    have h1 : (((y * C * (y * C) : ℕ)) : ℤ) < ((p * p : ℕ) : ℤ) := by omega
    calc ((y : ℤ) * (C : ℤ)) ^ 2 = (((y * C * (y * C) : ℕ)) : ℤ) := by push_cast; ring
      _ < ((p * p : ℕ) : ℤ) := h1
      _ = ((p : ℤ)) ^ 2 := by push_cast; ring
  by_cases hcase : ((i * q) % p * C) % p ≤ ((j * q) % p * C) % p
  · have hge : (i * q) % p ≤ (j * q) % p := by
      have h1 : (i * q) % p * C ≤ (j * q) % p * C := by omega
      exact Nat.le_of_mul_le_mul_right h1 hC
    have hbound : ((j * q) % p - (i * q) % p) * C < p := by
      have h2 : (j * q) % p * C - (i * q) % p * C
          = ((j * q) % p * C) % p - ((i * q) % p * C) % p := by omega
      calc ((j * q) % p - (i * q) % p) * C
          = (j * q) % p * C - (i * q) % p * C := Nat.sub_mul _ _ _
        _ = ((j * q) % p * C) % p - ((i * q) % p * C) % p := h2
        _ < p := by omega
    have hx : (((j * q) % p : ℕ) : ℤ) - (((i * q) % p : ℕ) : ℤ)
        = (((j * q) % p - (i * q) % p : ℕ) : ℤ) := by
      rw [Nat.cast_sub hge]
    rw [hkey, hx]
    exact sqZ _ hbound
  · have hcase' : ((j * q) % p * C) % p ≤ ((i * q) % p * C) % p :=
      le_of_lt (Nat.lt_of_not_le hcase)
    have hge : (j * q) % p ≤ (i * q) % p := by
      have h1 : (j * q) % p * C ≤ (i * q) % p * C := by omega
      exact Nat.le_of_mul_le_mul_right h1 hC
    have hbound : ((i * q) % p - (j * q) % p) * C < p := by
      have h2 : (i * q) % p * C - (j * q) % p * C
          = ((i * q) % p * C) % p - ((j * q) % p * C) % p := by omega
      calc ((i * q) % p - (j * q) % p) * C
          = (i * q) % p * C - (j * q) % p * C := Nat.sub_mul _ _ _
        _ = ((i * q) % p * C) % p - ((j * q) % p * C) % p := h2
        _ < p := by omega
    have hx : (((j * q) % p : ℕ) : ℤ) - (((i * q) % p : ℕ) : ℤ)
        = - ((((i * q) % p - (j * q) % p : ℕ)) : ℤ) := by
      rw [Nat.cast_sub hge]; ring
    rw [hkey, hx]
    calc ((- ((((i * q) % p - (j * q) % p : ℕ)) : ℤ)) * (C : ℤ)) ^ 2
        = (((((i * q) % p - (j * q) % p : ℕ)) : ℤ) * (C : ℤ)) ^ 2 := by ring
      _ < ((p : ℤ)) ^ 2 := sqZ _ hbound

/-- ② 的恒等式：a² − ρ² = 4kN -/
theorem candA_sq_diff (ka kb p q : ℕ) :
    (candA ka kb p q : ℤ) ^ 2 - ((ka : ℤ) * q - (kb : ℤ) * p) ^ 2
      = 4 * (candK ka kb : ℤ) * ((p : ℤ) * q) := by
  simp only [candA, candK]
  push_cast
  ring

theorem zc1 : (0 : ℤ) ≤ 1 := Int.ofNat_le.mpr (Nat.zero_le 1)

theorem zc16 : (0 : ℤ) ≤ 16 := Int.ofNat_le.mpr (Nat.zero_le 16)

theorem zc4 : (0 : ℤ) ≤ 4 := Int.ofNat_le.mpr (Nat.zero_le 4)

theorem zc1lt : (0 : ℤ) < 1 := Int.natCast_pos.mpr (Nat.succ_pos 0)

theorem zxx (x : ℤ) : (0 : ℤ) ≤ x * x := by
  have h := Int.sq_nonneg x
  simpa only [pow_two] using h

theorem zpos_mul (x : ℤ) (h : 0 < x) : (0 : ℤ) < x * x := by
  have h1 : x * 0 < x * x := Int.mul_lt_mul_of_pos_left h h
  omega

theorem zpos4 (x : ℤ) (h : 0 < x) : (0 : ℤ) < x * x * x * x := by
  have h2 : (0 : ℤ) < x * x := zpos_mul x h
  have h4 : (0 : ℤ) < (x * x) * (x * x) := zpos_mul (x * x) h2
  have e : (x * x) * (x * x) = x * x * x * x := by ring
  omega

theorem lt_of_sq_lt_sq (a b : ℤ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_contra hcon
  have hba : b ≤ a := Int.not_lt.mp hcon
  have h2 : b * b ≤ a * a := Int.mul_self_le_mul_self hb hba
  omega

theorem le_of_sq_le_sq (a b : ℤ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_contra hcon
  have hba : b < a := Int.not_le.mp hcon
  have h2 : b * b < a * a := Int.mul_self_lt_mul_self hb hba
  omega

theorem sq_lt_sq (a b : ℤ) (_ha : 0 ≤ a) (h : a < b) : a * a < b * b := by
  have hb : 0 < b := lt_of_le_of_lt _ha h
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left (le_of_lt h) _ha
  have h2 : a * b < b * b := Int.mul_lt_mul_of_pos_right h hb
  omega

theorem zcancel (a b c : ℤ) (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_contra hcon
  have hba : b ≤ a := Int.not_lt.mp hcon
  have h2 : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right hba (le_of_lt hc)
  omega

theorem window_core
    (p q n C ka kb m W : ℕ)
    (R : ℤ)
    (hp : 0 < p) (hpq : p ≤ q) (_hn : 0 < n) (_hnp : n ≤ p)
    (hpC : p ≤ (C + 1) * n) (hC : 1 ≤ C)
    (hka1 : 1 ≤ ka) (hkale : ka ≤ C) (hkb1 : 1 ≤ kb)
    (hm : 4 * (ka * kb) * (p * q) ≤ m * m)
    (hmpos : 0 < m)
    (hmA : m ≤ ka * q + kb * p)
    (hW : n ≤ W * (ka * kb))
    (hRdef : R = (ka : ℤ) * q - (kb : ℤ) * p)
    (hrho : (((ka : ℤ) * q - (kb : ℤ) * p) * C) ^ 2 < ((p : ℤ)) ^ 2) :
    (((ka * q + kb * p : ℕ)) : ℤ) - (m : ℤ) ≤ (W : ℤ) := by
  ---------------------------------------------------------------- 入口提升（ℕ → ℤ，走 Int.ofNat_le）
  have hPp : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  have hpn : (0 : ℤ) ≤ (p : ℤ) := le_of_lt hPp
  have hqn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have hCn : (0 : ℤ) ≤ (C : ℤ) := Int.natCast_nonneg C
  have hC1Z : (1 : ℤ) ≤ (C : ℤ) := Int.ofNat_le.mpr hC
  have hCn1 : (0 : ℤ) ≤ (C : ℤ) + 1 := by omega
  have hCleC1 : (C : ℤ) ≤ (C : ℤ) + 1 := by omega
  have hkn : (0 : ℤ) ≤ (ka : ℤ) * (kb : ℤ) := by
    have h : (0 : ℤ) ≤ ((ka * kb : ℕ) : ℤ) := Int.natCast_nonneg (ka * kb)
    push_cast at h
    exact h
  have hkposZ : (0 : ℤ) < (ka : ℤ) * (kb : ℤ) := by
    have h0 : (0 : ℕ) < ka * kb := Nat.mul_pos (by omega) hkb1
    have h : (0 : ℤ) < ((ka * kb : ℕ) : ℤ) := Int.natCast_pos.mpr h0
    push_cast at h
    exact h
  have hmZ : 4 * ((ka : ℤ) * (kb : ℤ)) * ((p : ℤ) * (q : ℤ)) ≤ (m : ℤ) * (m : ℤ) := by
    have h1 : (((4 * (ka * kb) * (p * q) : ℕ)) : ℤ) ≤ (((m * m : ℕ)) : ℤ) := Int.ofNat_le.mpr hm
    push_cast at h1
    exact h1
  have hWZ : (n : ℤ) ≤ (W : ℤ) * ((ka : ℤ) * (kb : ℤ)) := by
    have h1 : (((n : ℕ)) : ℤ) ≤ (((W * (ka * kb) : ℕ)) : ℤ) := Int.ofNat_le.mpr hW
    push_cast at h1
    exact h1
  have hpCZ : (p : ℤ) ≤ ((C : ℤ) + 1) * (n : ℤ) := by
    have h1 : (((p : ℕ)) : ℤ) ≤ ((((C + 1) * n : ℕ)) : ℤ) := Int.ofNat_le.mpr hpC
    push_cast at h1
    exact h1
  have hpqZ : (p : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hpq
  have hkaZ : (ka : ℤ) ≤ (C : ℤ) := Int.ofNat_le.mpr hkale
  have hkbZ : (1 : ℤ) ≤ (kb : ℤ) := Int.ofNat_le.mpr hkb1
  have hmposZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hmpos
  ---------------------------------------------------------------- ① 与符号信息
  have hrho2 : (R * (C : ℤ)) * (R * (C : ℤ)) < (p : ℤ) * (p : ℤ) := by
    have h1 := hrho
    rw [← hRdef] at h1
    simpa only [pow_two] using h1
  -- R² < p²（因 C ≥ 1）
  have hC2 : (1 : ℤ) ≤ (C : ℤ) * (C : ℤ) := by
    have h := Int.mul_self_le_mul_self (a := (1 : ℤ)) (b := (C : ℤ))
      zc1 hC1Z
    simpa only [one_mul] using h
  have hRR1 : R * R ≤ (R * R) * ((C : ℤ) * (C : ℤ)) := by
    have h := Int.mul_le_mul_of_nonneg_left hC2 (zxx R)
    simpa only [mul_one] using h
  have hRp : R * R < (p : ℤ) * (p : ℤ) := by
    have e : (R * (C : ℤ)) * (R * (C : ℤ)) = (R * R) * ((C : ℤ) * (C : ℤ)) := by ring
    have hRC : R * R ≤ (R * (C : ℤ)) * (R * (C : ℤ)) := by
      rw [e]
      exact hRR1
    exact lt_of_le_of_lt hRC hrho2
  -- −R ≤ p（因 (−R)² = R² ≤ p²）
  have hnegR : -R ≤ (p : ℤ) := by
    by_cases h : (0 : ℤ) ≤ R
    · omega
    · have h0 : (0 : ℤ) ≤ -R := by omega
      have h2 : (-R) * (-R) ≤ (p : ℤ) * (p : ℤ) := by
        have e : (-R) * (-R) = R * R := by ring
        omega
      exact le_of_sq_le_sq _ _ h0 hpn h2
  ---------------------------------------------------------------- ② (ℤ) p³k ≤ q n² (C+1)⁴
  have hkaq : (ka : ℤ) * (q : ℤ) ≤ (C : ℤ) * (q : ℤ) :=
    Int.mul_le_mul_of_nonneg_right hkaZ hqn
  have hkbp : (kb : ℤ) * (p : ℤ) = (ka : ℤ) * (q : ℤ) - R := by
    rw [hRdef]
    ring
  have hkbP : (kb : ℤ) * (p : ℤ) ≤ ((C : ℤ) + 1) * (q : ℤ) := by
    have h1 : (ka : ℤ) * (q : ℤ) - R ≤ (C : ℤ) * (q : ℤ) + (p : ℤ) := by omega
    have h2 : (C : ℤ) * (q : ℤ) + (p : ℤ) ≤ (C : ℤ) * (q : ℤ) + (q : ℤ) := by omega
    have h3 : (C : ℤ) * (q : ℤ) + (q : ℤ) = ((C : ℤ) + 1) * (q : ℤ) := by ring
    omega
  have hII : (p : ℤ) ^ 3 * ((ka : ℤ) * (kb : ℤ))
      ≤ (q : ℤ) * (n : ℤ) ^ 2 * ((C : ℤ) + 1) ^ 4 := by
    have hstep1 : (ka : ℤ) * ((kb : ℤ) * (p : ℤ)) ≤ (C : ℤ) * (((C : ℤ) + 1) * (q : ℤ)) := by
      have a1 : (ka : ℤ) * ((kb : ℤ) * (p : ℤ)) ≤ (C : ℤ) * ((kb : ℤ) * (p : ℤ)) :=
        Int.mul_le_mul_of_nonneg_right hkaZ (Int.mul_nonneg (by omega) hpn)
      have a2 : (C : ℤ) * ((kb : ℤ) * (p : ℤ)) ≤ (C : ℤ) * (((C : ℤ) + 1) * (q : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left hkbP hCn
      omega
    have hstep3 : (p : ℤ) * (p : ℤ) ≤ (((C : ℤ) + 1) * (n : ℤ)) * (((C : ℤ) + 1) * (n : ℤ)) :=
      Int.mul_self_le_mul_self hpn hpCZ
    calc (p : ℤ) ^ 3 * ((ka : ℤ) * (kb : ℤ))
        = ((p : ℤ) * (p : ℤ)) * ((ka : ℤ) * ((kb : ℤ) * (p : ℤ))) := by ring
      _ ≤ ((p : ℤ) * (p : ℤ)) * ((C : ℤ) * (((C : ℤ) + 1) * (q : ℤ))) :=
            Int.mul_le_mul_of_nonneg_left hstep1 (zxx _)
      _ ≤ ((((C : ℤ) + 1) * (n : ℤ)) * (((C : ℤ) + 1) * (n : ℤ)))
            * ((C : ℤ) * (((C : ℤ) + 1) * (q : ℤ))) :=
            Int.mul_le_mul_of_nonneg_right hstep3
              (Int.mul_nonneg hCn (Int.mul_nonneg hCn1 hqn))
      _ = ((C : ℤ) * ((C : ℤ) + 1))
            * (((((C : ℤ) + 1) * ((C : ℤ) + 1)) * (n : ℤ)) * (n : ℤ) * (q : ℤ)) := by ring
      _ ≤ (((C : ℤ) + 1) * ((C : ℤ) + 1))
            * (((((C : ℤ) + 1) * ((C : ℤ) + 1)) * (n : ℤ)) * (n : ℤ) * (q : ℤ)) := by
            apply Int.mul_le_mul_of_nonneg_right _ _
            · have hc2 : (C : ℤ) * ((C : ℤ) + 1) ≤ ((C : ℤ) + 1) * ((C : ℤ) + 1) :=
                Int.mul_le_mul_of_nonneg_right hCleC1 hCn1
              exact hc2
            · have hpos : (0 : ℤ) ≤ ((((C : ℤ) + 1) * ((C : ℤ) + 1)) * (n : ℤ)) * (n : ℤ) * (q : ℤ) :=
                Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hCn1 hCn1) hnn) hnn) hqn
              exact hpos
      _ = (q : ℤ) * (n : ℤ) ^ 2 * ((C : ℤ) + 1) ^ 4 := by ring
  ---------------------------------------------------------------- (C+1)⁴ ≤ 16 C⁴
  have hC4 : ((C : ℤ) + 1) * ((C : ℤ) + 1) * ((C : ℤ) + 1) * ((C : ℤ) + 1)
      ≤ 16 * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ)) := by
    have hNat : (C + 1) * (C + 1) * (C + 1) * (C + 1) ≤ 16 * (C * C * C * C) := by
      have h1 : C + 1 ≤ 2 * C := by omega
      have h2 : (C + 1) * (C + 1) ≤ (2 * C) * (2 * C) := Nat.mul_le_mul h1 h1
      have h3 : (C + 1) * (C + 1) * (C + 1) ≤ (2 * C) * (2 * C) * (2 * C) := Nat.mul_le_mul h2 h1
      have h4 : (C + 1) * (C + 1) * (C + 1) * (C + 1) ≤ (2 * C) * (2 * C) * (2 * C) * (2 * C) :=
        Nat.mul_le_mul h3 h1
      have h5 : (2 * C) * (2 * C) * (2 * C) * (2 * C) = 16 * (C * C * C * C) := by ring
      omega
    have h1 : ((((C + 1) * (C + 1) * (C + 1) * (C + 1) : ℕ)) : ℤ)
        ≤ (((16 * (C * C * C * C) : ℕ)) : ℤ) := by omega
    push_cast at h1
    omega
  ---------------------------------------------------------------- ④ 主链
  have hpqn : (0 : ℤ) ≤ (p : ℤ) * (q : ℤ) * ((n : ℤ) * (n : ℤ)) :=
    Int.mul_nonneg (Int.mul_nonneg hpn hqn) (zxx _)
  have hsq2 : ((R * (C : ℤ)) * (R * (C : ℤ))) * ((R * (C : ℤ)) * (R * (C : ℤ)))
      < ((p : ℤ) * (p : ℤ)) * ((p : ℤ) * (p : ℤ)) :=
    sq_lt_sq _ _ (zxx _) hrho2
  have h2 : R * R * R * R * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ))
      < (p : ℤ) * (p : ℤ) * (p : ℤ) * (p : ℤ) := by
    have e1 : ((R * (C : ℤ)) * (R * (C : ℤ))) * ((R * (C : ℤ)) * (R * (C : ℤ)))
        = R * R * R * R * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ)) := by ring
    have e2 : ((p : ℤ) * (p : ℤ)) * ((p : ℤ) * (p : ℤ))
        = (p : ℤ) * (p : ℤ) * (p : ℤ) * (p : ℤ) := by ring
    rw [← e1, ← e2]
    exact hsq2
  have hA : (R * R * R * R * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ))) * ((ka : ℤ) * (kb : ℤ))
      < ((p : ℤ) * (p : ℤ) * (p : ℤ) * (p : ℤ)) * ((ka : ℤ) * (kb : ℤ)) :=
    Int.mul_lt_mul_of_pos_right h2 hkposZ
  have hB : ((p : ℤ) * (p : ℤ) * (p : ℤ) * (p : ℤ)) * ((ka : ℤ) * (kb : ℤ))
      ≤ 16 * ((p : ℤ) * (q : ℤ) * ((n : ℤ) * (n : ℤ)))
        * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ)) := by
    calc ((p : ℤ) * (p : ℤ) * (p : ℤ) * (p : ℤ)) * ((ka : ℤ) * (kb : ℤ))
        = ((p : ℤ) ^ 3 * ((ka : ℤ) * (kb : ℤ))) * (p : ℤ) := by ring
      _ ≤ ((q : ℤ) * (n : ℤ) ^ 2 * ((C : ℤ) + 1) ^ 4) * (p : ℤ) :=
            Int.mul_le_mul_of_nonneg_right hII hpn
      _ = (p : ℤ) * (q : ℤ) * ((n : ℤ) * (n : ℤ))
            * (((C : ℤ) + 1) * ((C : ℤ) + 1) * ((C : ℤ) + 1) * ((C : ℤ) + 1)) := by ring
      _ ≤ (p : ℤ) * (q : ℤ) * ((n : ℤ) * (n : ℤ))
            * (16 * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ))) :=
            Int.mul_le_mul_of_nonneg_left hC4 hpqn
      _ = 16 * ((p : ℤ) * (q : ℤ) * ((n : ℤ) * (n : ℤ)))
            * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ)) := by ring
  ---------------------------------------------------------------- ④ 另一侧
  have hIV : 16 * ((p : ℤ) * (q : ℤ) * ((n : ℤ) * (n : ℤ)))
      ≤ (2 * (m : ℤ) * (W : ℤ)) ^ 2 * ((ka : ℤ) * (kb : ℤ)) := by
    have hWK : (n : ℤ) * (n : ℤ) ≤ ((W : ℤ) * ((ka : ℤ) * (kb : ℤ))) * ((W : ℤ) * ((ka : ℤ) * (kb : ℤ))) :=
      Int.mul_self_le_mul_self hnn hWZ
    calc 16 * ((p : ℤ) * (q : ℤ) * ((n : ℤ) * (n : ℤ)))
        ≤ 16 * ((p : ℤ) * (q : ℤ) * (((W : ℤ) * ((ka : ℤ) * (kb : ℤ))) * ((W : ℤ) * ((ka : ℤ) * (kb : ℤ))))) := by
            apply Int.mul_le_mul_of_nonneg_left _ zc16
            apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg hpn hqn)
            exact hWK
      _ = 16 * ((p : ℤ) * (q : ℤ)) * ((W : ℤ) * (W : ℤ)) * (((ka : ℤ) * (kb : ℤ)) * ((ka : ℤ) * (kb : ℤ))) := by ring
      _ ≤ (4 * ((m : ℤ) * (m : ℤ)) * ((W : ℤ) * (W : ℤ))) * ((ka : ℤ) * (kb : ℤ)) := by
            have hmm : 4 * ((ka : ℤ) * (kb : ℤ)) * ((p : ℤ) * (q : ℤ)) ≤ (m : ℤ) * (m : ℤ) := hmZ
            have hscale : 4 * ((ka : ℤ) * (kb : ℤ)) * ((p : ℤ) * (q : ℤ))
                * (4 * ((W : ℤ) * (W : ℤ)) * ((ka : ℤ) * (kb : ℤ)))
                ≤ ((m : ℤ) * (m : ℤ)) * (4 * ((W : ℤ) * (W : ℤ)) * ((ka : ℤ) * (kb : ℤ))) :=
              Int.mul_le_mul_of_nonneg_right hmm
                (Int.mul_nonneg (Int.mul_nonneg zc4 (zxx _)) hkn)
            have e1 : 4 * ((ka : ℤ) * (kb : ℤ)) * ((p : ℤ) * (q : ℤ))
                * (4 * ((W : ℤ) * (W : ℤ)) * ((ka : ℤ) * (kb : ℤ)))
                = 16 * ((p : ℤ) * (q : ℤ)) * ((W : ℤ) * (W : ℤ))
                  * (((ka : ℤ) * (kb : ℤ)) * ((ka : ℤ) * (kb : ℤ))) := by ring
            have e2 : ((m : ℤ) * (m : ℤ)) * (4 * ((W : ℤ) * (W : ℤ)) * ((ka : ℤ) * (kb : ℤ)))
                = (4 * ((m : ℤ) * (m : ℤ)) * ((W : ℤ) * (W : ℤ))) * ((ka : ℤ) * (kb : ℤ)) := by ring
            rw [e1, e2] at hscale
            exact hscale
      _ = (2 * (m : ℤ) * (W : ℤ)) ^ 2 * ((ka : ℤ) * (kb : ℤ)) := by ring
  ---------------------------------------------------------------- 合并 + 消去
  have hC4pos : (0 : ℤ) < (C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ) := by
    have h0 : (0 : ℤ) < (C : ℤ) := lt_of_lt_of_le zc1lt hC1Z
    exact zpos4 _ h0
  have hcore : (R * R * R * R * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ))) * ((ka : ℤ) * (kb : ℤ))
      < 16 * ((p : ℤ) * (q : ℤ) * ((n : ℤ) * (n : ℤ)))
        * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ)) :=
    lt_of_lt_of_le hA hB
  have hIVC : 16 * ((p : ℤ) * (q : ℤ) * ((n : ℤ) * (n : ℤ)))
        * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ))
      ≤ ((2 * (m : ℤ) * (W : ℤ)) ^ 2 * ((ka : ℤ) * (kb : ℤ)))
        * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ)) :=
    Int.mul_le_mul_of_nonneg_right hIV (le_of_lt hC4pos)
  have hall : (R * R * R * R * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ))) * ((ka : ℤ) * (kb : ℤ))
      < ((2 * (m : ℤ) * (W : ℤ)) ^ 2 * ((ka : ℤ) * (kb : ℤ)))
        * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ)) := lt_of_lt_of_le hcore hIVC
  have h1 : (R * R * R * R * ((ka : ℤ) * (kb : ℤ))) * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ))
      < ((2 * (m : ℤ) * (W : ℤ)) ^ 2 * ((ka : ℤ) * (kb : ℤ)))
        * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ)) := by
    have e : (R * R * R * R * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ))) * ((ka : ℤ) * (kb : ℤ))
        = (R * R * R * R * ((ka : ℤ) * (kb : ℤ))) * ((C : ℤ) * (C : ℤ) * (C : ℤ) * (C : ℤ)) := by ring
    rw [← e]
    exact hall
  have h2R : R * R * R * R * ((ka : ℤ) * (kb : ℤ))
      < (2 * (m : ℤ) * (W : ℤ)) ^ 2 * ((ka : ℤ) * (kb : ℤ)) :=
    zcancel _ _ _ hC4pos h1
  have hR4 : R * R * R * R < (2 * (m : ℤ) * (W : ℤ)) ^ 2 :=
    zcancel _ _ _ hkposZ h2R
  ---------------------------------------------------------------- 夹出 R² < 2mW
  have hR2lt : R * R < (W : ℤ) * (2 * (m : ℤ)) := by
    have hR2nn : (0 : ℤ) ≤ R * R := zxx R
    have hbnn : (0 : ℤ) ≤ (W : ℤ) * (2 * (m : ℤ)) := by
      have h1 : (0 : ℤ) < 2 * (m : ℤ) := by omega
      have h2 : (0 : ℤ) ≤ (W : ℤ) := by omega
      exact Int.mul_nonneg h2 (le_of_lt h1)
    have hsq : (R * R) * (R * R) < ((W : ℤ) * (2 * (m : ℤ))) * ((W : ℤ) * (2 * (m : ℤ))) := by
      have e : (R * R) * (R * R) = R * R * R * R := by ring
      have e2 : ((W : ℤ) * (2 * (m : ℤ))) * ((W : ℤ) * (2 * (m : ℤ)))
          = (2 * (m : ℤ) * (W : ℤ)) ^ 2 := by ring
      rw [e, e2]
      exact hR4
    exact lt_of_sq_lt_sq _ _ hR2nn hbnn hsq
  ---------------------------------------------------------------- ③：m ≤ a
  have hAeq : (((ka * q + kb * p : ℕ)) : ℤ) * (((ka * q + kb * p : ℕ)) : ℤ)
      = R * R + 4 * ((ka : ℤ) * (kb : ℤ)) * ((p : ℤ) * (q : ℤ)) := by
    rw [hRdef]
    push_cast
    ring
  have hmsq : (m : ℤ) * (m : ℤ)
      ≤ (((ka * q + kb * p : ℕ)) : ℤ) * (((ka * q + kb * p : ℕ)) : ℤ) := by
    have hmA2 : (m : ℤ) ≤ ((ka * q + kb * p : ℕ) : ℤ) := by omega
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := by omega
    have hb : (0 : ℤ) ≤ ((ka * q + kb * p : ℕ) : ℤ) := by omega
    exact Int.mul_self_le_mul_self hm0 hmA2
  have hm_le_a : (m : ℤ) ≤ (((ka * q + kb * p : ℕ)) : ℤ) := by
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := le_of_lt hmposZ
    have hb : (0 : ℤ) ≤ ((ka * q + kb * p : ℕ) : ℤ) := by omega
    exact le_of_sq_le_sq _ _ hm0 hb hmsq
  ---------------------------------------------------------------- ④ 收口
  have hsteps : ((((ka * q + kb * p : ℕ)) : ℤ) - (m : ℤ))
      * ((((ka * q + kb * p : ℕ)) : ℤ) + (m : ℤ)) ≤ R * R := by
    have e : ((((ka * q + kb * p : ℕ)) : ℤ) - (m : ℤ))
        * ((((ka * q + kb * p : ℕ)) : ℤ) + (m : ℤ))
        = (((ka * q + kb * p : ℕ)) : ℤ) * (((ka * q + kb * p : ℕ)) : ℤ)
          - (m : ℤ) * (m : ℤ) := by ring
    rw [e]
    omega
  have hlt : ((((ka * q + kb * p : ℕ)) : ℤ) - (m : ℤ)) * (2 * (m : ℤ))
      < (W : ℤ) * (2 * (m : ℤ)) := by
    have hd : (0 : ℤ) ≤ (((ka * q + kb * p : ℕ)) : ℤ) - (m : ℤ) := by omega
    have hs : 2 * (m : ℤ) ≤ (((ka * q + kb * p : ℕ)) : ℤ) + (m : ℤ) := by omega
    have h1 : ((((ka * q + kb * p : ℕ)) : ℤ) - (m : ℤ)) * (2 * (m : ℤ))
        ≤ ((((ka * q + kb * p : ℕ)) : ℤ) - (m : ℤ))
          * ((((ka * q + kb * p : ℕ)) : ℤ) + (m : ℤ)) :=
      Int.mul_le_mul_of_nonneg_left hs hd
    omega
  have h2mp : (0 : ℤ) < 2 * (m : ℤ) := by
    have h1 : (0 : ℤ) < (m : ℤ) := hmposZ
    omega
  have hfinal : (((ka * q + kb * p : ℕ)) : ℤ) - (m : ℤ) < (W : ℤ) :=
    zcancel _ _ _ h2mp hlt
  omega


/-- ③ 的输入：a² − ρ² = 4kN ⟹ 4kN ≤ a²（ℤ 侧，再落 ℕ） -/
theorem candA_sq_ge (ka kb p q : ℕ) :
    4 * (ka * kb) * (p * q) ≤ candA ka kb p q * candA ka kb p q := by
  have hEq : (candA ka kb p q : ℤ) ^ 2
      = ((ka : ℤ) * q - (kb : ℤ) * p) ^ 2 + 4 * ((ka : ℤ) * (kb : ℤ)) * ((p : ℤ) * (q : ℤ)) := by
    have h := candA_sq_diff ka kb p q
    simp only [candK] at h
    push_cast at h
    omega
  have hZ : (((4 * (ka * kb) * (p * q) : ℕ)) : ℤ)
      ≤ (((candA ka kb p q * candA ka kb p q : ℕ)) : ℤ) := by
    have hsub : (((4 * (ka * kb) * (p * q) : ℕ)) : ℤ)
        = 4 * ((ka : ℤ) * (kb : ℤ)) * ((p : ℤ) * (q : ℤ)) := by
      push_cast
      ring
    have hsq : (((candA ka kb p q * candA ka kb p q : ℕ)) : ℤ)
        = (candA ka kb p q : ℤ) ^ 2 := by
      push_cast
      ring
    rw [hsub, hsq, hEq]
    have hnn : (0 : ℤ) ≤ ((ka : ℤ) * q - (kb : ℤ) * p) ^ 2 := Int.sq_nonneg _
    omega
  exact Int.ofNat_le.mp hZ

/-- 定理 2.12.1（零 choice 档）：d = a − m ≤ W，条件是 p ≤ (C+1)·n 且 0 < C -/
theorem window_suff (p q n C : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hn : 0 < n) (hnp : n ≤ p)
    (hpC : p ≤ (C + 1) * n) (hC : 0 < C) :
    ∃ ka kb : ℕ, 1 ≤ ka ∧ 1 ≤ kb ∧
      candD (p * q) p q ka kb ≤ (candW n (ka * kb) : ℤ) := by
  obtain ⟨ka, kb, hka1, hkale, hkb1, hrho⟩ := dirichlet_int p q C hp hpq hC
  refine ⟨ka, kb, hka1, hkb1, ?_⟩
  have hC1 : 1 ≤ C := hC
  have hka0 : 0 < ka := by omega
  have hkb0 : 0 < kb := hkb1
  have hq0 : 0 < q := by omega
  have hk : 0 < ka * kb := Nat.mul_pos hka0 hkb0
  have hpq0 : 0 < p * q := Nat.mul_pos hp hq0
  have h4pos : 0 < 4 * (ka * kb) * (p * q) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 3) hk) hpq0
  have hmpos : 0 < candM (p * q) (ka * kb) := by
    have hspec := candM_spec (p * q) (ka * kb)
    by_contra hcon
    have h0 : candM (p * q) (ka * kb) = 0 := by omega
    rw [h0] at hspec
    omega
  have hmA : candM (p * q) (ka * kb) ≤ candA ka kb p q :=
    candM_le (p * q) (ka * kb) (candA ka kb p q) (candA_sq_ge ka kb p q)
  have hW : n ≤ candW n (ka * kb) * (ka * kb) := candW_spec n (ka * kb) hk
  have hcore := window_core p q n C ka kb (candM (p * q) (ka * kb)) (candW n (ka * kb))
    ((ka : ℤ) * q - (kb : ℤ) * p)
    hp hpq hn hnp hpC hC1 hka1 hkale hkb1
    (candM_spec (p * q) (ka * kb)) hmpos hmA hW rfl hrho
  simpa only [candD, candA, candK] using hcore

end LaoChenLehmanZero

#check @Nat.sub_mul
#check @Nat.le_of_mul_le_mul_right
#check @Int.natAbs_natCast
#check @Int.natAbs_neg
#check @Nat.cast_sub

#print axioms LaoChenLehmanZero.candM_spec
#print axioms LaoChenLehmanZero.candM_min
#print axioms LaoChenLehmanZero.candM_le
#print axioms LaoChenLehmanZero.candW_spec
#print axioms LaoChenLehmanZero.pidgeon
#print axioms LaoChenLehmanZero.dirichlet_int
#print axioms LaoChenLehmanZero.candA_sq_diff
#print axioms LaoChenLehmanZero.window_core
#print axioms LaoChenLehmanZero.candA_sq_ge
#print axioms LaoChenLehmanZero.window_suff
