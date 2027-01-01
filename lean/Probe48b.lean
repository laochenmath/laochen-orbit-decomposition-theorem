import Mathlib

namespace Probe48b

theorem mulmod_only (a b : Nat) : (a * b) % 3 = ((a % 3) * (b % 3)) % 3 := Nat.mul_mod a b 3

theorem nlinarith_only {k c : Nat} (h : k * k = 3 * c + 1) :
    (4 * k) * (4 * k) = 16 + 48 * c := by nlinarith [h]

theorem nlinarith_two {k c : Nat} (h : k * (k + 1) = 3 * c) :
    (4 * k + 2) * (4 * k + 2) = 4 + 48 * c := by nlinarith [h]

theorem divmod_exist {k : Nat} (h : k * k % 3 = 1) : ∃ c, k * k = 3 * c + 1 := by
  refine ⟨k * k / 3, ?_⟩
  have hh := Nat.div_add_mod (k * k) 3
  rw [h] at hh
  omega

end Probe48b

#print axioms Probe48b.mulmod_only
#print axioms Probe48b.nlinarith_only
#print axioms Probe48b.nlinarith_two
#print axioms Probe48b.divmod_exist
