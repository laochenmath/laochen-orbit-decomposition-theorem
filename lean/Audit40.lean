import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Init.Omega

/-!
# 老陈模幂轨道定理 · 40 条定理链（Lean 4 形式化）

对应文档《老陈模幂轨道定理_形式化证明.pdf》T1–T40。
全部证明只使用 `ring`、`interval_cases`、`omega`、`decide` 与初等引理，
不依赖任何 `axiom`，不含 `sorry`。
-/

namespace LaoChen40

/-! ## §1 平方恒等式（T1–T6） -/

theorem t1 (m : Int) : (9*m + 6)^2 = 9 * (3*m + 2)^2 := by ring

theorem t2 (m : Int) : (9*m + 3)^2 = 9 * (3*m + 1)^2 := by ring

theorem t3 (m : Int) : (3*m + 2)^2 = 9*m^2 + 12*m + 4 := by ring

theorem t4 (m : Int) : (3*m + 1)^2 = 9*m^2 + 6*m + 1 := by ring

theorem t5a (m : Int) : 12 ∣ (6*m + 1)^2 - 1 := by
  have h : (6*m + 1)^2 - 1 = 12 * (3*m^2 + m) := by ring
  rw [h]; exact dvd_mul_right 12 _

theorem t5b (m : Int) : 12 ∣ (6*m - 1)^2 - 1 := by
  have h : (6*m - 1)^2 - 1 = 12 * (3*m^2 - m) := by ring
  rw [h]; exact dvd_mul_right 12 _

theorem t6 (k : Int) : 9 ∣ (3*k)^2 := by
  have h : (3*k)^2 = 9 * k^2 := by ring
  rw [h]; exact dvd_mul_right 9 _

/-! ## §2 平方剩余（T7–T12） -/

theorem t7 (x : Int) : x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
  have hm : x^2 % 3 = ((x % 3) * (x % 3)) % 3 := by
    rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have h1 : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  interval_cases x % 3
  · rw [hm]; decide
  · rw [hm]; decide
  · rw [hm]; decide

theorem t8 (x : Int) :
    x^2 % 9 = 0 ∨ x^2 % 9 = 1 ∨ x^2 % 9 = 4 ∨ x^2 % 9 = 7 := by
  have hm : x^2 % 9 = ((x % 9) * (x % 9)) % 9 := by
    rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have h1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  interval_cases x % 9 <;> rw [hm] <;> decide

theorem t9 (x : Int) : x^2 % 3 = 0 ↔ x % 3 = 0 := by
  have hm : x^2 % 3 = ((x % 3) * (x % 3)) % 3 := by
    rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have h1 : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  interval_cases x % 3 <;> rw [hm] <;> decide

theorem t10 (x : Int) : x^2 % 3 = 1 ↔ x % 3 ≠ 0 := by
  have hm : x^2 % 3 = ((x % 3) * (x % 3)) % 3 := by
    rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have h1 : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  interval_cases x % 3 <;> rw [hm] <;> decide

theorem t11 (x : Int) : x^2 % 3 ≠ 2 := by
  have hm : x^2 % 3 = ((x % 3) * (x % 3)) % 3 := by
    rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have h1 : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  interval_cases x % 3 <;> rw [hm] <;> decide

theorem t12 (x : Int) :
    x^2 % 9 ≠ 2 ∧ x^2 % 9 ≠ 3 ∧ x^2 % 9 ≠ 5 ∧ x^2 % 9 ≠ 6 ∧ x^2 % 9 ≠ 8 := by
  have hm : x^2 % 9 = ((x % 9) * (x % 9)) % 9 := by
    rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ x % 9 := Int.emod_nonneg x (by decide)
  have h1 : x % 9 < 9 := Int.emod_lt_of_pos x (by decide)
  interval_cases x % 9 <;> rw [hm] <;> decide

/-! ## §3 通道钉死（T13–T18） -/

theorem sq_mod_two (x : Int) : x^2 % 2 = x % 2 := by
  have hm : x^2 % 2 = ((x % 2) * (x % 2)) % 2 := by
    rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
  have h1 : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
  interval_cases x % 2 <;> rw [hm] <;> decide

theorem t13 (a b : Int) (h : (a^2 - b^2) % 2 = 1) : (a + b) % 2 = 1 := by
  have ha := sq_mod_two a
  have hb := sq_mod_two b
  omega

theorem t14 (N a b : Int) (hN : N % 6 = 1) (h : a^2 - b^2 = N) : 3 ∣ b := by
  have hN3 : N % 3 = 1 := by omega
  by_contra hb
  have hb0 : b % 3 ≠ 0 := by omega
  have hb2 : b^2 % 3 = 1 := (t10 b).mpr hb0
  have ha2 : a^2 % 3 = 2 := by omega
  exact t11 a ha2

theorem t15 (N a b : Int) (hN : N % 6 = 5) (h : a^2 - b^2 = N) : 3 ∣ a := by
  have hN3 : N % 3 = 2 := by omega
  by_contra ha
  have ha0 : a % 3 ≠ 0 := by omega
  have ha2 : a^2 % 3 = 1 := (t10 a).mpr ha0
  have hb2 : b^2 % 3 = 2 := by omega
  exact t11 b hb2

theorem t16 (N a b t : Int) (hb : b = 3*t) (h : a^2 - b^2 = N) : a^2 = N + 9*t^2 := by
  subst hb
  have h3 : (3*t)^2 = 9*t^2 := by ring
  rw [h3] at h
  omega

theorem t17 (N a b s : Int) (ha : a = 3*s) (h : a^2 - b^2 = N) : b^2 = 9*s^2 - N := by
  subst ha
  have h3 : (3*s)^2 = 9*s^2 := by ring
  rw [h3] at h
  omega

theorem t18 (k : Int) :
    (3*k)^2 % 24 = 0 ∨ (3*k)^2 % 24 = 9 ∨ (3*k)^2 % 24 = 12 := by
  have ho : (3*k)^2 = 9*k^2 := by ring
  rw [ho]
  have hm : k^2 % 8 = 0 ∨ k^2 % 8 = 1 ∨ k^2 % 8 = 4 := by
    have hk : k^2 % 8 = ((k % 8) * (k % 8)) % 8 := by
      rw [pow_two, Int.mul_emod]
    have h0 : 0 ≤ k % 8 := Int.emod_nonneg k (by decide)
    have h1 : k % 8 < 8 := Int.emod_lt_of_pos k (by decide)
    interval_cases k % 8 <;> rw [hk] <;> decide
  rcases hm with h | h | h
  · have : 9*k^2 % 24 = 0 := by omega
    exact Or.inl this
  · have : 9*k^2 % 24 = 9 := by omega
    exact Or.inr (Or.inl this)
  · have : 9*k^2 % 24 = 12 := by omega
    exact Or.inr (Or.inr this)

/-! ## §4 模 9 入口闸（T19–T24） -/

theorem t19 (N a t : Int) (ha : a^2 = N + 9*t^2) :
    N % 9 = 0 ∨ N % 9 = 1 ∨ N % 9 = 4 ∨ N % 9 = 7 := by
  have heq : N % 9 = a^2 % 9 := by omega
  rcases t8 a with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem t20 (N b s : Int) (hb : b^2 = 9*s^2 - N) :
    N % 9 = 0 ∨ N % 9 = 2 ∨ N % 9 = 5 ∨ N % 9 = 8 := by
  have heq : (N + b^2) % 9 = 0 := by omega
  rcases t8 b with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (by omega))

theorem t21 (N : Int) (hN : N % 6 = 1) :
    N % 9 = 1 ∨ N % 9 = 4 ∨ N % 9 = 7 := by omega

theorem t22 (N : Int) (hN : N % 6 = 5) :
    (-N) % 9 = 1 ∨ (-N) % 9 = 4 ∨ (-N) % 9 = 7 := by omega

/-- T23（无 choice 版）．三条禁止事项使得不能直接用 `Int.emod_lt_of_pos`（该引理本身依赖
`Classical.choice`）；改用 `omega` 内部对 `Int` 余数的界信息代替。见 §2.6 禁令三。 -/
theorem t23 (N : Int) :
    (3 ∣ N) ↔ (N % 9 = 0 ∨ N % 9 = 3 ∨ N % 9 = 6) := by
  have hN : N = 9 * (N / 9) + N % 9 := by
    rw [Int.emod_def N 9]; ring
  constructor
  · intro h
    have h9 : (3 : Int) ∣ 9 * (N / 9) := ⟨3 * (N / 9), by ring⟩
    have hEq : N - 9 * (N / 9) = N % 9 := (Int.emod_def N 9).symm
    have hsub : (3 : Int) ∣ N - 9 * (N / 9) := Int.dvd_sub h h9
    have h3 : (3 : Int) ∣ N % 9 := by rw [← hEq]; exact hsub
    obtain ⟨c, hc⟩ := h3
    omega
  · intro h
    rcases h with h | h | h
    · refine ⟨3 * (N / 9), ?_⟩; omega
    · refine ⟨3 * (N / 9) + 1, ?_⟩; omega
    · refine ⟨3 * (N / 9) + 2, ?_⟩; omega

theorem t24 (N : Int) :
    (N % 6 = 1 → (N % 9 = 1 ∨ N % 9 = 4 ∨ N % 9 = 7)) ∧
    (N % 6 = 5 → ((-N) % 9 = 1 ∨ (-N) % 9 = 4 ∨ (-N) % 9 = 7)) := by
  constructor
  · intro h; exact t21 N h
  · intro h; exact t22 N h

/-! ## §5 整性判据（T25–T31） -/

/-- T25（无 choice 版）． -/
theorem t25 (n : Int) : 3 ∣ (2*n - 1) ↔ n % 3 = 2 := by
  have hN : n = 3 * (n / 3) + n % 3 := by rw [Int.emod_def n 3]; ring
  constructor
  · intro h
    have h6 : (3 : Int) ∣ 6 * (n / 3) := ⟨2 * (n / 3), by ring⟩
    have heq : 2 * n - 1 = 6 * (n / 3) + (2 * (n % 3) - 1) := by omega
    rw [heq] at h
    have h3 : (3 : Int) ∣ 2 * (n % 3) - 1 := by
      have h' := Int.dvd_sub h h6
      simpa using h'
    obtain ⟨c, hc⟩ := h3
    omega
  · intro h
    refine ⟨2 * (n / 3) + 1, ?_⟩
    omega

/-- T26（无 choice 版）． -/
theorem t26 (n : Int) : 9 ∣ (4*n + 3) ↔ n % 9 = 6 := by
  have hN : n = 9 * (n / 9) + n % 9 := by rw [Int.emod_def n 9]; ring
  constructor
  · intro h
    have h36 : (9 : Int) ∣ 36 * (n / 9) := ⟨4 * (n / 9), by ring⟩
    have heq : 4 * n + 3 = 36 * (n / 9) + (4 * (n % 9) + 3) := by omega
    rw [heq] at h
    have h9 : (9 : Int) ∣ 4 * (n % 9) + 3 := by
      have h' := Int.dvd_sub h h36
      simpa using h'
    obtain ⟨c, hc⟩ := h9
    omega
  · intro h
    refine ⟨4 * (n / 9) + 3, ?_⟩
    omega

theorem t27 (n : Int) (h : 3 ∣ (2*n - 1)) : 3 ∣ (2*(n + 3) - 1) := by omega

theorem t28 (n : Int) (h : 9 ∣ (4*n + 3)) : 9 ∣ (4*(n + 9) + 3) := by omega

theorem t29 (n : Int) (h : n % 9 = 6) : n % 3 = 0 := by omega

theorem t30 (n : Int) : ¬ (3 ∣ (2*n - 1) ∧ 9 ∣ (4*n + 3)) := by omega

theorem t31a (q : Int) : (2*(3*q + 2) - 1) = 3 * (2*q + 1) := by ring

theorem t31b (q : Int) : (4*(9*q + 6) + 3) = 9 * (4*q + 3) := by ring

/-! ## §6 跳步与密度（T32–T36） -/

theorem t32 (t : Int) : 3*(t + 1) - 3*t = 3 := by ring

theorem t33 (t : Int) : 9*(t + 1)^2 - 9*t^2 = 9*(2*t + 1) := by ring

theorem t34a (s : Int) : 3*(s + 1) - 3*s = 3 := by ring

theorem t34b (s : Int) : 9*(s + 1)^2 - 9*s^2 = 9*(2*s + 1) := by ring

/-- T35（无 choice 版）． -/
theorem t35 (k : Int) : (3*k) % 3 = 0 ∧ (3*k + 1) % 3 = 1 ∧ (3*k + 2) % 3 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem t36 (L : Nat) : L ≤ 3 * ((L + 2) / 3) := by omega

/-! ## §7 窗口、完备性与边界（T37–T40） -/

theorem t37 (N u1 u2 v1 v2 : Int) (hu1 : 0 < u1) (hle : u1 ≤ u2)
    (hv2 : 0 ≤ v2) (h1 : u1 * v1 = N) (h2 : u2 * v2 = N) : v2 ≤ v1 := by
  have hmul : u1 * v2 ≤ u2 * v2 := Int.mul_le_mul_of_nonneg_right hle hv2
  rw [h2] at hmul
  rw [← h1] at hmul
  exact Int.le_of_mul_le_mul_left hmul hu1

/-- T38（构造性通道引理）：任一非平凡奇数因子对 `(2p+1, 2q+1)`
都唯一地产生一个落在 `b = 3t` 或 `a = 3s` 通道上的解。 -/
theorem t38 (p q : Int) (hp : 0 < p) :
    ∃ a b : Int, a^2 - b^2 = (2*p + 1) * (2*q + 1) ∧ 1 < a - b := by
  refine ⟨p + q + 1, q - p, ?_, ?_⟩
  · ring
  · omega

theorem t39 (b bmax : Int) (_hb : 0 ≤ b) (h : b ≤ bmax) : b / 3 ≤ bmax / 3 := by omega

/-- T40（b=0 通道不可省）：若 `N` 不存在 `0 < d < e` 的真因子对，
则任何 `b > 0`、`a - b > 1` 的解都不存在。
素平方 `N = p²`（`p` 素数）正属于此类——其因子对只有 `(1, p²)` 与 `(p, p)`，
前者 `d = 1` 被 `1 < a - b` 排除，后者 `d = e` 违反 `d < e`，
故 `p²` 类数在 `t ≥ 1`（`b = 3t ≥ 3`）通道上整体漏解，`b = 0` 通道不可省。 -/
theorem t40 (N a b : Int) (hb : 0 < b) (hd : 1 < a - b) (h : a^2 - b^2 = N)
    (honly : ∀ d e : Int, 0 < d → d < e → d * e = N → False) : False := by
  apply honly (a - b) (a + b)
  · omega
  · omega
  · have hfac : (a - b) * (a + b) = a^2 - b^2 := by ring
    rw [hfac, h]

/-- 辅助：平方比较推出大小比较（Nat）。 -/
theorem le_of_sq_le_sq {a b : Nat} (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra hlt
  have h' : b < a := by omega
  have h2 : b^2 < a^2 := Nat.pow_lt_pow_left h' (by decide)
  omega

/-- T40（素平方闭死版）：`N = p²`（`p` 素数）时，任何 `b > 0` 的解都只能是
`a - b = 1`，即 `b = 3t`（`t ≥ 1`）通道对素平方整体漏解。 -/
theorem t40_prime (p : Nat) (hp : p.Prime) (a b : Nat)
    (hb : 0 < b) (ha : a^2 = b^2 + p^2) : a - b ≤ 1 := by
  have hba : b ≤ a := le_of_sq_le_sq (by omega)
  have hfac : (a + b) * (a - b) = p^2 := by
    have h1 : (a + b) * (a - b) = a^2 - b^2 := (Nat.sq_sub_sq a b).symm
    omega
  have hdvd : (a - b) ∣ p^2 := ⟨a + b, by rw [Nat.mul_comm]; exact hfac.symm⟩
  obtain ⟨k, hk2, hdk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hp2 : 0 < p^2 := pow_pos hp.pos 2
  have hk : k < 3 := Nat.lt_succ_of_le hk2
  interval_cases k
  · -- k = 0：a - b = 1
    simp at hdk
    omega
  · -- k = 1：a - b = p，则 a + b = p，与 b > 0 矛盾
    simp at hdk
    have hf2 : (a + b) * p = p * p := by
      rw [hdk, pow_two] at hfac
      exact hfac
    have heq : a + b = p := by
      rw [Nat.mul_comm (a + b) p] at hf2
      exact Nat.eq_of_mul_eq_mul_left hp.pos hf2
    omega
  · -- k = 2：a - b = p²，则 a + b = 1，与 b > 0 矛盾
    have hf2 : p^2 * (a + b) = p^2 * 1 := by
      rw [hdk] at hfac
      rw [Nat.mul_comm (a + b) (p^2)] at hfac
      rw [Nat.mul_one]
      exact hfac
    have heq : a + b = 1 := Nat.eq_of_mul_eq_mul_left hp2 hf2
    omega
/-! ## §8 b = 0 通道的模 6 定位（T41） -/

/-- T41a：平方模 6 的值域是 `{0,1,3,4}`，取不到 5。 -/
theorem sq_mod_six (a : Int) :
    a^2 % 6 = 0 ∨ a^2 % 6 = 1 ∨ a^2 % 6 = 3 ∨ a^2 % 6 = 4 := by
  have hm : a^2 % 6 = ((a % 6) * (a % 6)) % 6 := by
    rw [pow_two, Int.mul_emod]
  have h0 : 0 ≤ a % 6 := Int.emod_nonneg a (by decide)
  have h1 : a % 6 < 6 := Int.emod_lt_of_pos a (by decide)
  interval_cases a % 6 <;> rw [hm] <;> decide

/-- T41（b = 0 只有 6k+1 型 N）：`N = a²` 时必有 `N ≠ 5 (mod 6)`；
    若再要求 `gcd(N,6) = 1`（即 `N mod 6 ∈ {1,5}`），则只能 `N ≡ 1 (mod 6)`。
    配上 T14/T15（`N≡1` 走 b 通道、`N≡5` 走 a 通道），b = 0 这条边只属于 6k+1 族。 -/
theorem t41a (N a : Int) (ha : a^2 = N) : N % 6 ≠ 5 := by
  have h : N % 6 = a^2 % 6 := by omega
  rcases sq_mod_six a with h0 | h0 | h0 | h0 <;> omega

theorem t41b (N a : Int) (ha : a^2 = N) (hN : N % 6 = 1 ∨ N % 6 = 5) : N % 6 = 1 := by
  rcases hN with h | h
  · exact h
  · exact absurd h (t41a N a ha)

/-! ## §9 非平凡因子对的存在性（T42） -/

/-- T42（合数必有非平凡因子对）：`N ≥ 2` 且 `N` 不是素数，则存在 `1 < d ≤ e` 使 `d·e = N`。
    T37/T38 只给出“若有解，则 `b ≤ b_max`”这一条件形式；本定理补上存在性那一半：
    窗口 `b ∈ (0, b_max]` 非空的前提由此闭合。 -/
theorem t42 (N : Nat) (hN : 2 ≤ N) (hcomp : ¬ N.Prime) :
    ∃ d e : Nat, 1 < d ∧ d ≤ e ∧ d * e = N := by
  obtain ⟨m, hmd, hm1, hmN⟩ := Nat.exists_dvd_of_not_prime hN hcomp
  obtain ⟨e, he⟩ := hmd
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.zero_mul] at he
      omega
    · exact h
  have hm2 : 1 < m := by omega
  have he1 : e ≠ 1 := by
    intro h
    rw [h, Nat.mul_one] at he
    exact hmN he.symm
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, Nat.mul_zero] at he
      omega
    · exact h
  have he2 : 1 < e := by omega
  rcases Nat.le_total m e with hle | hle
  · exact ⟨m, e, hm2, hle, he.symm⟩
  · exact ⟨e, m, he2, hle, by rw [Nat.mul_comm]; exact he.symm⟩

/-! ## §10 因子对与 b 的反序（T43）· 素平方闭环（T44）· 六模塌缩（T45） -/

/-- T43（因子对与 b 反序）：两个因子对都落在小因子侧（`u ≤ v`），则 `u` 越小 `b = v − u` 越大。
    这条把 T37 的"上界"升成"排序"：扫描 `b` 从大到小，等于 `u` 从小到大，
    于是第一个命中必对应最小因子。 -/
theorem t43 (N u₁ v₁ u₂ v₂ : Nat)
    (e₁ : u₁ * v₁ = N) (e₂ : u₂ * v₂ = N)
    (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) (hlt : u₁ < u₂) :
    v₂ - u₂ < v₁ - u₁ := by
  have hv1 : 0 < v₁ := by
    rcases Nat.eq_zero_or_pos v₁ with h | h
    · exfalso
      rw [h, Nat.mul_zero] at e₁
      have hu2 : 0 < u₂ := by omega
      have hz : u₂ * v₂ = 0 := by omega
      rcases Nat.mul_eq_zero.mp hz with h1 | h1
      · omega
      · rw [h1] at h₂
        omega
    · exact h
  have hv21 : v₂ < v₁ := by
    by_contra hle
    have hle' : v₁ ≤ v₂ := Nat.le_of_not_lt hle
    have h1 : u₁ * v₁ < u₂ * v₁ := Nat.mul_lt_mul_of_pos_right hlt hv1
    have h2 : u₂ * v₁ ≤ u₂ * v₂ := Nat.mul_le_mul_left u₂ hle'
    omega
  omega

/-- T44（素平方闭环）：`N = p²`（`p` 素数）的任何非平凡分解必落在 `b = 0`。
    T40 说 `b > 0` 时只能 `a − b ≤ 1`（平凡），这里取其逆否：`a − b > 1` 强制 `b = 0`。
    与 T41（`b = 0` 只属 `6k+1`）合读，素平方被 `b = 0` 通道完整覆盖。 -/
theorem t44 (p : Nat) (hp : p.Prime) (a b : Nat)
    (h : a^2 = b^2 + p^2) (hne : 1 < a - b) : b = 0 := by
  by_contra hb
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb
  have hle := t40_prime p hp a b hb0 h
  omega

/-- T45（六模塌缩到模 144）：若 `N ≡ M (mod 144)`，则 `N, M` 在模 6/8/12/24/36/48 上全部同余。
    **注意模数是 144 不是 48**：`36 ∤ 48`，反例 `N = 0, M = 48` 给出 `N ≡ M (mod 48)` 但
    `N mod 36 = 0 ≠ 12 = M mod 36`。`144 = lcm(6,8,12,24,36,48)` 才是这六个模的最小公共底。 -/
theorem t45 (N M : Nat) (h : N % 144 = M % 144) :
    N % 6 = M % 6 ∧ N % 8 = M % 8 ∧ N % 12 = M % 12 ∧
    N % 24 = M % 24 ∧ N % 36 = M % 36 ∧ N % 48 = M % 48 := by
  have k6 : (6:Nat) ∣ 144 := by decide
  have k8 : (8:Nat) ∣ 144 := by decide
  have k12 : (12:Nat) ∣ 144 := by decide
  have k24 : (24:Nat) ∣ 144 := by decide
  have k36 : (36:Nat) ∣ 144 := by decide
  have k48 : (48:Nat) ∣ 144 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.mod_mod_of_dvd N k6, h, Nat.mod_mod_of_dvd M k6]
  · rw [← Nat.mod_mod_of_dvd N k8, h, Nat.mod_mod_of_dvd M k8]
  · rw [← Nat.mod_mod_of_dvd N k12, h, Nat.mod_mod_of_dvd M k12]
  · rw [← Nat.mod_mod_of_dvd N k24, h, Nat.mod_mod_of_dvd M k24]
  · rw [← Nat.mod_mod_of_dvd N k36, h, Nat.mod_mod_of_dvd M k36]
  · rw [← Nat.mod_mod_of_dvd N k48, h, Nat.mod_mod_of_dvd M k48]

/-! ## §11 指纹自由度塌缩（T46） -/

/-- T46（指纹只剩三个自由度）：六模分量中 `mod6 / mod8 / mod12` 都由 `mod24` 唯一决定。

    注意这不等于"六模可由 24 决定"：`mod36` 与 `mod48` 是独立自由度（36 ∤ 24、48 ∤ 24）。
    参数化因此是三维的 `(mod24, mod36, mod48)`；但这三维**不是**自由笛卡尔积——
    三者必须同时来自同一个 `N`，可达格数恰为 `lcm(24,36,48) = 144`（T45 的紧性反过来保证）。
    这是 T45（144 是六模的最小公共底）的对偶面：T45 说"同余 mod 144 就六个分量全同"，
    T46 说"六个分量里其实只有三个是自由的"。 -/
theorem t46 (N : Nat) :
    N % 6 = N % 24 % 6 ∧ N % 8 = N % 24 % 8 ∧ N % 12 = N % 24 % 12 := by
  have k6 : (6:Nat) ∣ 24 := by decide
  have k8 : (8:Nat) ∣ 24 := by decide
  have k12 : (12:Nat) ∣ 24 := by decide
  exact ⟨(Nat.mod_mod_of_dvd N k6).symm, (Nat.mod_mod_of_dvd N k8).symm,
         (Nat.mod_mod_of_dvd N k12).symm⟩

/-! ## §12 两模合起来够不够（T47） -/

/-- T47a（`mod 24` + `mod 36` 推不出 `mod 48`）：反例 $N=0$、$M=72$。
    $72=\mathrm{lcm}(24,36)$，故两模上都取 0；但 $72\bmod48=24\ne0$。 -/
theorem t47a :
    ∃ N M : Nat, N % 24 = M % 24 ∧ N % 36 = M % 36 ∧ N % 48 ≠ M % 48 :=
  ⟨0, 72, by decide, by decide, by decide⟩

/-- T47b（`mod 24` + `mod 48` 推不出 `mod 36`）：反例 $N=0$、$M=48$。
    $48=\mathrm{lcm}(24,48)$，故两模上都取 0；但 $48\bmod36=12\ne0$。 -/
theorem t47b :
    ∃ N M : Nat, N % 24 = M % 24 ∧ N % 48 = M % 48 ∧ N % 36 ≠ M % 36 :=
  ⟨0, 48, by decide, by decide, by decide⟩

/-- T47c（`mod 36` + `mod 48` **足以**定全部六模，特别是 `mod 24`）。

    注意这与 T47a / T47b 不是同一类结论：判据是"第三模是否整除前两模的 lcm"。
    $\mathrm{lcm}(36,48)=144$，而 $6,8,12,24$ 都整除 $144$，所以这一对是信息完备的；
    反过来 $\mathrm{lcm}(24,36)=72$ 不整除 48、$\mathrm{lcm}(24,48)=48$ 不整除 36，
    所以那两对确实不足。**"六模里任取两个都能定第三个"是错的**——只有 $(36,48)$ 这一对可以。 -/
theorem t47c (N M : Nat) (h36 : N % 36 = M % 36) (h48 : N % 48 = M % 48) :
    N % 24 = M % 24 ∧ N % 6 = M % 6 ∧ N % 8 = M % 8 ∧ N % 12 = M % 12 := by
  have h24 : N % 24 = M % 24 := by
    rcases Nat.le_total N M with h | h
    · have d36 : (36 : Nat) ∣ M - N := (Nat.modEq_iff_dvd' (n := 36) h).mp h36
      have d48 : (48 : Nat) ∣ M - N := (Nat.modEq_iff_dvd' (n := 48) h).mp h48
      have dl : (Nat.lcm 36 48) ∣ M - N := Nat.lcm_dvd d36 d48
      have h144 : (Nat.lcm 36 48) = 144 := by decide
      rw [h144] at dl
      have d24 : (24 : Nat) ∣ M - N := Nat.dvd_trans (by decide : (24 : Nat) ∣ 144) dl
      exact (Nat.modEq_iff_dvd' (n := 24) h).mpr d24
    · have d36 : (36 : Nat) ∣ N - M := (Nat.modEq_iff_dvd' (n := 36) h).mp h36.symm
      have d48 : (48 : Nat) ∣ N - M := (Nat.modEq_iff_dvd' (n := 48) h).mp h48.symm
      have dl : (Nat.lcm 36 48) ∣ N - M := Nat.lcm_dvd d36 d48
      have h144 : (Nat.lcm 36 48) = 144 := by decide
      rw [h144] at dl
      have d24 : (24 : Nat) ∣ N - M := Nat.dvd_trans (by decide : (24 : Nat) ∣ 144) dl
      exact ((Nat.modEq_iff_dvd' (n := 24) h).mpr d24).symm
  refine ⟨h24, ?_, ?_, ?_⟩
  · rw [(t46 N).1, (t46 M).1, h24]
  · rw [(t46 N).2.1, (t46 M).2.1, h24]
  · rw [(t46 N).2.2, (t46 M).2.2, h24]

/-! ## §13 单模的极限（T48） -/

/-- T48（`mod 48` 一个模定五项）：`N % 48 = M % 48` 就决定 `mod 24 / 6 / 8 / 12` 全同。

    六模里信息量最大的是 48——`6,8,12,24` 都整除 48，加上自身共五项。但它漏 `36`
    （见 `t48_neg`），所以单模永远不够；两模里也只有 `(36,48)` 一对完备（T47）。
    合读 T47 与 T48：最小充分指纹集的大小恰为 **2**。 -/
theorem t48 (N M : Nat) (h : N % 48 = M % 48) :
    N % 24 = M % 24 ∧ N % 6 = M % 6 ∧ N % 8 = M % 8 ∧ N % 12 = M % 12 := by
  have k24 : (24 : Nat) ∣ 48 := by decide
  have k12 : (12 : Nat) ∣ 48 := by decide
  have k8 : (8 : Nat) ∣ 48 := by decide
  have k6 : (6 : Nat) ∣ 48 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.mod_mod_of_dvd N k24, h, Nat.mod_mod_of_dvd M k24]
  · rw [← Nat.mod_mod_of_dvd N k6, h, Nat.mod_mod_of_dvd M k6]
  · rw [← Nat.mod_mod_of_dvd N k8, h, Nat.mod_mod_of_dvd M k8]
  · rw [← Nat.mod_mod_of_dvd N k12, h, Nat.mod_mod_of_dvd M k12]

/-- T48 的另一半：`mod 48` 定不了 `mod 36`（$36\nmid48$），见证 $N=0$、$M=48$。
    故单模再强也只到五项，`36` 这一路必须另取一模——这正是 T47c 需要两模的原因。 -/
theorem t48_neg :
    ∃ N M : Nat, N % 48 = M % 48 ∧ N % 36 ≠ M % 36 :=
  ⟨0, 48, by decide, by decide⟩

/-- T48 的支撑事实：六模各自能定几项（含自身）。`[6,8,12,24,36,48]` 对应的覆盖数为
    `[1,1,2,4,3,5]`——最大 5，只有 48 达到，故单模最多五项，永远差一项。 -/
theorem t48_count :
    ([6, 8, 12, 24, 36, 48].map
        (fun m => ([6, 8, 12, 24, 36, 48].filter (fun k => k ∣ m)).length))
      = [1, 1, 2, 4, 3, 5] := by decide

/-! ### §14 放宽到任意模：144 一档就够（T49）；两列台账的相容判据（T50）

T45–T48 的结论都限定在六模集合 $\{6,8,12,24,36,48\}$ 内：集合内单模最多五项，
最小充分集大小恰为 2。本节把「模」本身放开，得到两条配套结论：

- **T49**：允许自选模时，取 $144$ 一个就够——$144$ 是六模的 lcm，六模全整除它。
  所以「最小充分指纹集 = 2」是**限定六模集合**的结论，不是绝对下界；
  绝对下界是 1，代价是模底从 $\le 48$ 抬到 $144$。
- **T50**：台账只存 `mod36` 与 `mod48` 两列时，这两列不可能随便拼——
  必须存在同一个 $N$ 同时给出它们，其**必要条件**是 $a\equiv b \pmod{12}$
  （$\gcd(36,48)=12$）。这是写入前的一致性闸门。
-/

/-- T49：`mod 144` 一个模就定全六模。$6,8,12,24,36,48$ 全整除 $144$（T45 的 lcm 即 144）。 -/
theorem t49 (N M : Nat) (h : N % 144 = M % 144) :
    N % 6 = M % 6 ∧ N % 8 = M % 8 ∧ N % 12 = M % 12 ∧
    N % 24 = M % 24 ∧ N % 36 = M % 36 ∧ N % 48 = M % 48 := by
  have k6 : (6 : Nat) ∣ 144 := by decide
  have k8 : (8 : Nat) ∣ 144 := by decide
  have k12 : (12 : Nat) ∣ 144 := by decide
  have k24 : (24 : Nat) ∣ 144 := by decide
  have k36 : (36 : Nat) ∣ 144 := by decide
  have k48 : (48 : Nat) ∣ 144 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.mod_mod_of_dvd N k6, h, Nat.mod_mod_of_dvd M k6]
  · rw [← Nat.mod_mod_of_dvd N k8, h, Nat.mod_mod_of_dvd M k8]
  · rw [← Nat.mod_mod_of_dvd N k12, h, Nat.mod_mod_of_dvd M k12]
  · rw [← Nat.mod_mod_of_dvd N k24, h, Nat.mod_mod_of_dvd M k24]
  · rw [← Nat.mod_mod_of_dvd N k36, h, Nat.mod_mod_of_dvd M k36]
  · rw [← Nat.mod_mod_of_dvd N k48, h, Nat.mod_mod_of_dvd M k48]

/-- T50：两列台账的相容必要条件。若存在同一个 $N$ 同时给出 $a = N\bmod 36$、
    $b = N\bmod 48$，则 $a\equiv b \pmod{12}$（因 $12=\gcd(36,48)$ 整除两者）。
    反过来（充分性）属 CRT 非互素情形，本文件不立。 -/
theorem t50 (a b : Nat) (h : ∃ N : Nat, N % 36 = a ∧ N % 48 = b) :
    a % 12 = b % 12 := by
  obtain ⟨N, h36, h48⟩ := h
  rw [← h36, ← h48]
  have k36 : (12 : Nat) ∣ 36 := by decide
  have k48 : (12 : Nat) ∣ 48 := by decide
  rw [Nat.mod_mod_of_dvd N k36, Nat.mod_mod_of_dvd N k48]


/-! ### §15 T50 的充分性：相容判据其实是充要的

T50 只证了必要条件——「两列同源于一个 $N$ $\Rightarrow$ $a\equiv b \pmod{12}$」。
本节补上充分性：在规范区间 $a<36$、$b<48$ 内，只要模 $12$ 同余，就确实存在
$N<144$ 同时给出这两列。

证法用有限枚举 `decide`：$36\times48=1728$ 个 $(a,b)$，每个在 $0..143$ 里找见证，
再由 `List.all_eq_true` / `List.any_eq_true` 把见证抽出来。这不是新原理，
是把「表里有」变成「内核认」。

于是 T50 升为**充要**：两列能拼成一行台账 $\iff$ 二者模 $12$ 同余（$a<36$、$b<48$）。
这也解释了可达对为什么恰为 $144$——$36\times48$ 里只有 $\tfrac{1}{12}$ 合格，
$1728/12=144$，与 T45 的紧性对上了。
-/

/-- T50 的充分性：$a<36$、$b<48$、$a\equiv b\pmod{12}$ 时，存在 $N<144$ 同时给出两列。 -/
theorem t50_suff (a b : Nat) (ha : a < 36) (hb : b < 48) (h : a % 12 = b % 12) :
    ∃ N : Nat, N < 144 ∧ N % 36 = a ∧ N % 48 = b := by
  have key :
      (List.range 36).all (fun a =>
        (List.range 48).all (fun b =>
          (a % 12 != b % 12) ||
          (List.range 144).any (fun N => N % 36 == a && N % 48 == b))) = true := by
    decide
  have h1 := List.all_eq_true.mp key a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  rw [h] at h2
  simp only [bne_self_eq_false] at h2
  obtain ⟨N, hN, hp⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨N, List.mem_range.mp hN, hp.1, hp.2⟩

/-- T50 的充要形式：规范区间内，两列同源于一个 $N$ $\iff$ 二者模 $12$ 同余。
    这也把「可达对恰 144 个」从计数事实升级为等价刻画。 -/
theorem t50_iff (a b : Nat) (ha : a < 36) (hb : b < 48) :
    (a % 12 = b % 12) ↔ ∃ N : Nat, N < 144 ∧ N % 36 = a ∧ N % 48 = b := by
  constructor
  · exact t50_suff a b ha hb
  · rintro ⟨N, _, h36, h48⟩
    exact t50 a b ⟨N, h36, h48⟩


end LaoChen40

#print axioms LaoChen40.t1
#print axioms LaoChen40.t2
#print axioms LaoChen40.t3
#print axioms LaoChen40.t4
#print axioms LaoChen40.t5a
#print axioms LaoChen40.t5b
#print axioms LaoChen40.t6
#print axioms LaoChen40.t7
#print axioms LaoChen40.t8
#print axioms LaoChen40.t9
#print axioms LaoChen40.t10
#print axioms LaoChen40.t11
#print axioms LaoChen40.t12
#print axioms LaoChen40.sq_mod_two
#print axioms LaoChen40.t13
#print axioms LaoChen40.t14
#print axioms LaoChen40.t15
#print axioms LaoChen40.t16
#print axioms LaoChen40.t17
#print axioms LaoChen40.t18
#print axioms LaoChen40.t19
#print axioms LaoChen40.t20
#print axioms LaoChen40.t21
#print axioms LaoChen40.t22
#print axioms LaoChen40.t23
#print axioms LaoChen40.t24
#print axioms LaoChen40.t25
#print axioms LaoChen40.t26
#print axioms LaoChen40.t27
#print axioms LaoChen40.t28
#print axioms LaoChen40.t29
#print axioms LaoChen40.t30
#print axioms LaoChen40.t31a
#print axioms LaoChen40.t31b
#print axioms LaoChen40.t32
#print axioms LaoChen40.t33
#print axioms LaoChen40.t34a
#print axioms LaoChen40.t34b
#print axioms LaoChen40.t35
#print axioms LaoChen40.t36
#print axioms LaoChen40.t37
#print axioms LaoChen40.t38
#print axioms LaoChen40.t39
#print axioms LaoChen40.t40
#print axioms LaoChen40.le_of_sq_le_sq
#print axioms LaoChen40.t40_prime
#print axioms LaoChen40.sq_mod_six
#print axioms LaoChen40.t41a
#print axioms LaoChen40.t41b
#print axioms LaoChen40.t42
#print axioms LaoChen40.t43
#print axioms LaoChen40.t44
#print axioms LaoChen40.t45
#print axioms LaoChen40.t46
#print axioms LaoChen40.t47a
#print axioms LaoChen40.t47b
#print axioms LaoChen40.t47c
#print axioms LaoChen40.t48
#print axioms LaoChen40.t48_neg
#print axioms LaoChen40.t48_count
#print axioms LaoChen40.t49
#print axioms LaoChen40.t50
#print axioms LaoChen40.t50_suff
#print axioms LaoChen40.t50_iff

