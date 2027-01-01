import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Init.Omega

/-!
  TierProbe.lean — 公理档归因实验（2027-01-01）

  背景：`OrbitLock.lean` 文件头与 README §2.8 曾写「只要碰 `omega` 或 `interval_cases`
  就进 choice 档」。锁 7 的 `sq_mod_24_of_b12_zero` / `_six` 实测停在
  `[propext, Quot.sound]`（其中用了 `omega`），与该说法冲突。本文件用七条最小探针
  把 `Classical.choice` 的来源逐项分开。

  跑法： `lake env lean TierProbe.lean`（输出落 `tier_probe_output.txt`）
-/

namespace TierProbe

/-- 探针 1：`omega` 证**唯一值**（`a ≡ 0 (12) ⟹ a ≡ 0 (3)`）。 -/
theorem omega_value {a : Nat} (h : a % 12 = 0) : a % 3 = 0 := by omega

/-- 探针 2：`omega` 证**析取**（`a ≢ 0 (3) ⟹ a ≡ 1 或 2`）。 -/
theorem omega_disj {a : Nat} (h : a % 3 ≠ 0) : a % 3 = 1 ∨ a % 3 = 2 := by omega

/-- 探针 3：`interval_cases` + `simp_all`（`a ≡ 2 (3) ⟹ a² ≡ 1 (3)`）。 -/
theorem interval_cases_only {a : Nat} (h : a % 3 = 2) : (a * a) % 3 = 1 := by
  rw [Nat.mul_mod]
  have hlt : a % 3 < 3 := Nat.mod_lt a (by norm_num)
  interval_cases a % 3 <;> simp_all

/-- 探针 4：闭合数值上的 `decide`（$17^{2}=145+12^{2}$）。 -/
theorem decide_numerals : 17 * 17 = 145 + 12 * 12 := by decide

/-- 探针 5：引 `Nat.even_or_odd`（相邻两数必有偶）。 -/
theorem even_or_odd_lem (q : Nat) : 2 ∣ q * (q + 1) := by
  rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (q + 1), by rw [ht]; ring⟩
  · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩

/-- 探针 6：**不引** `Nat.even_or_odd` 的同一结论（`omega` 出奇偶二分 + `Nat.add_mod`）。 -/
theorem two_dvd_mul_succ_pure (q : Nat) : 2 ∣ q * (q + 1) := by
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

/-- 探针 7：`norm_num` 收尾（`a² ≡ 0 (2)`）。 -/
theorem norm_num_close {a : Nat} (h : a % 2 = 0) : (a * a) % 2 = 0 := by
  rw [Nat.mul_mod, h]

end TierProbe

#print axioms TierProbe.omega_value
#print axioms TierProbe.omega_disj
#print axioms TierProbe.interval_cases_only
#print axioms TierProbe.decide_numerals
#print axioms TierProbe.even_or_odd_lem
#print axioms TierProbe.two_dvd_mul_succ_pure
#print axioms TierProbe.norm_num_close

namespace TierProbe2

/-- `Nat.mod_lt` 本身带不带 choice？ -/
theorem mod_lt_only {a : Nat} : a % 3 < 3 := Nat.mod_lt a (by norm_num)

/-- `sq_mod_three_of_ne` 的原样正文（用来确认它是 choice 档）。 -/
theorem sq_mod_three_copy {a : Nat} (ha : a % 3 ≠ 0) : (a * a) % 3 = 1 := by
  have hlt : a % 3 < 3 := Nat.mod_lt a (by norm_num)
  have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases hcases with h1 | h2
  · norm_num [h1]
  · norm_num [h2]

/-- 同命题，但 `Nat.mod_lt` 换成 `omega` 能推的形式（`a % 3 ≤ 2`），不再调 `Nat.mod_lt`。 -/
theorem sq_mod_three_alt {a : Nat} (ha : a % 3 ≠ 0) : (a * a) % 3 = 1 := by
  have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases hcases with h1 | h2
  · simp [h1]
  · simp [h2]

end TierProbe2

#print axioms TierProbe2.mod_lt_only
#print axioms TierProbe2.sq_mod_three_copy
#print axioms TierProbe2.sq_mod_three_alt
