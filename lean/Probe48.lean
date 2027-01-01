import Mathlib

namespace Probe48

/-- 只调 Nat.dvd_of_mod_eq_zero -/
theorem dvd_only {a : Nat} (h : a % 4 = 0) : 4 ∣ a := Nat.dvd_of_mod_eq_zero h

/-- 只调 Nat.div_add_mod -/
theorem divaddmod_only (a : Nat) : 4 * (a / 4) + a % 4 = a := Nat.div_add_mod a 4

/-- obtain 出 4∣a 的见证 -/
theorem obtain_dvd {a : Nat} (h : a % 4 = 0) : ∃ k, a = 4 * k := Nat.dvd_of_mod_eq_zero h

/-- omega 处理 (a-2)%4=0 -/
theorem omega_shift {a : Nat} (h : a % 4 = 2) : (a - 2) % 4 = 0 := by omega

/-- 用 dvd_of_mod_eq_zero 造 4k+2 形式（先用 omega 降成 a-2） -/
theorem obtain_two {a : Nat} (h : a % 4 = 2) : ∃ k, a = 4 * k + 2 := by
  have hle : 2 ≤ a := by omega
  have hshift : (a - 2) % 4 = 0 := by omega
  obtain ⟨k, hk⟩ : 4 ∣ a - 2 := Nat.dvd_of_mod_eq_zero hshift
  exact ⟨k, by omega⟩

end Probe48

#print axioms Probe48.dvd_only
#print axioms Probe48.divaddmod_only
#print axioms Probe48.obtain_dvd
#print axioms Probe48.omega_shift
#print axioms Probe48.obtain_two
