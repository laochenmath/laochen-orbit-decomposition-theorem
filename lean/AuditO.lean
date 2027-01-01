/-
  Order 支（阶/周期导引）第一层 —— 模 48 的平方周期
  ---------------------------------------------------------------
  对象：费马量 a = (q+p)/2、b = (q-p)/2，N = a² - b²，N 奇、3∤N。

  本层只做一件事：把「a² mod 48 的周期」钉成可证的量，再用它选步长。
  轨道步长 s = 6（A/B 通道都是 6 的倍数走），故：

    a 偶（b 奇，b%6=3）：周期 12 ⟹ 12/6 = 2 步一指纹复现
    a 奇（b 偶，b%12∈{0,6}）：周期 24 ⟹ 24/6 = 4 步一指纹复现
    不分档时：周期 24

  为什么不用乘法阶 ord？因为 a 偶时 (a,48)≠1，a 不是 ZMod 48 的单位，
  ord 不存在。平方周期对所有 a 都有定义，且照样给出「走几步复现」——
  这就是本层替掉 ord 的理由，写在文档里，不冒充。

  与锁 8（Orbit48.lean）的关系：锁 8 给的是静态的八格表（哪格配哪个 N%48），
  本层给的是动态的「这些格怎么循环」。两者互不 import。

  说明：本文件不在 lakefile 的 lean_lib 内，用 `lake env lean Order.lean` 单跑，
  不产 olean；审计用「全文拼接 + #print axioms」另建 AuditO.lean。
-/

import Mathlib

namespace LaoChenOrder

/-! ## 一、周期的定义（两条） -/

/-- k 是模 m 的平方周期：k>0，且对所有 a 都有 (a+k)² ≡ a² (mod m)。 -/
def IsSqPeriod (m k : Nat) : Prop :=
  0 < k ∧ ∀ a : Nat, (a + k) * (a + k) ≡ a * a [MOD m]

/-- 分档版：只在谓词 P 成立的 a 上要求 (a+k)² ≡ a² (mod m)。 -/
def IsSqPeriodOn (m k : Nat) (P : Nat → Prop) : Prop :=
  0 < k ∧ ∀ a : Nat, P a → (a + k) * (a + k) ≡ a * a [MOD m]

/-! ## 二、模数本身永远是平方周期（不漏解的退路） -/

/-- (a+m)² 与 a² 差 m·(2a+m)，故模 m 同余。 -/
theorem sq_add_self (m a : Nat) : (a + m) * (a + m) ≡ a * a [MOD m] := by
  have h : (a + m) * (a + m) = a * a + m * (2 * a + m) := by ring
  rw [h, Nat.ModEq]
  exact Nat.add_mul_mod_self_left (a * a) m (2 * a + m)

theorem self_is_period (m : Nat) (hm : 0 < m) : IsSqPeriod m m :=
  ⟨hm, fun a => sq_add_self m a⟩

/-! ## 三、模 48：不分档周期 24 -/

/-- (a+24)² - a² = 48·(a+12)，故 24 是模 48 的平方周期（对全部 a）。 -/
theorem sq_add_24 (a : Nat) : (a + 24) * (a + 24) ≡ a * a [MOD 48] := by
  have h : (a + 24) * (a + 24) = a * a + 48 * (a + 12) := by ring
  rw [h, Nat.ModEq]
  exact Nat.add_mul_mod_self_left (a * a) 48 (a + 12)

theorem period_48 : IsSqPeriod 48 24 :=
  ⟨by decide, fun a => sq_add_24 a⟩

/-! ## 四、偶支：周期 12（b 奇、b%6=3 那一支） -/

/-- a 偶 ⟹ (a+12)² - a² = 24·(a+6) 是 48 的倍数，故 12 是偶支的周期。 -/
theorem sq_add_12_even {a : Nat} (ha : a % 2 = 0) :
    (a + 12) * (a + 12) ≡ a * a [MOD 48] := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  have h : (2 * c + 12) * (2 * c + 12) = 2 * c * (2 * c) + 48 * (c + 3) := by ring
  rw [h, Nat.ModEq]
  exact Nat.add_mul_mod_self_left (2 * c * (2 * c)) 48 (c + 3)

theorem period_48_even : IsSqPeriodOn 48 12 (fun a => a % 2 = 0) :=
  ⟨by decide, fun _ ha => sq_add_12_even ha⟩

theorem period_48_odd : IsSqPeriodOn 48 24 (fun a => a % 2 = 1) :=
  ⟨by decide, fun a _ => sq_add_24 a⟩

/-! ## 五、把周期换算成步数（步长 s = 6） -/

/-- 偶支：走两步（6×2 = 12）后 a² 复现。这一条就是「周期整除轨道长」的落地形式。 -/
theorem two_steps_even {a : Nat} (ha : a % 2 = 0) :
    (a + 6 * 2) * (a + 6 * 2) ≡ a * a [MOD 48] := by
  have h : a + 6 * 2 = a + 12 := by norm_num
  rw [h]
  exact sq_add_12_even ha

/-- 全支：走四步（6×4 = 24）后 a² 复现。 -/
theorem four_steps_all (a : Nat) :
    (a + 6 * 4) * (a + 6 * 4) ≡ a * a [MOD 48] := by
  have h : a + 6 * 4 = a + 24 := by norm_num
  rw [h]
  exact sq_add_24 a

/-! ## 六、周期的必要条件（最小性的一半，只证能证的那半） -/

/-- 周期必须满足 48 ∣ k²（取 a = 0 即得）。故 k 有下界，不能任意压小。 -/
theorem dvd_sq_of_period {k : Nat} (h : IsSqPeriod 48 k) : 48 ∣ k * k := by
  have hh : (k * k) % 48 = 0 := by
    have h0 := h.2 0
    simpa [Nat.ModEq] using h0
  exact Nat.dvd_of_mod_eq_zero hh

/-! ## 七、更小的 k 全被反例否掉（有限枚举，不做一般最小性定理） -/

/-- 偶支：k=6 不行（反例 a=2，(8)²=64≡16 而 4）。 -/
theorem not_period_48_6_even : ¬ IsSqPeriodOn 48 6 (fun a => a % 2 = 0) := by
  intro h
  exact absurd (h.2 2 (by decide)) (by decide)

/-- 偶支：k=4 不行（反例 a=2，(6)²=36 而 4）。 -/
theorem not_period_48_4_even : ¬ IsSqPeriodOn 48 4 (fun a => a % 2 = 0) := by
  intro h
  exact absurd (h.2 2 (by decide)) (by decide)

/-- 偶支：k=2 不行（反例 a=2，(4)²=16 而 4）。 -/
theorem not_period_48_2_even : ¬ IsSqPeriodOn 48 2 (fun a => a % 2 = 0) := by
  intro h
  exact absurd (h.2 2 (by decide)) (by decide)

/-- 奇支：k=12 不行（反例 a=7，(19)²=361≡25 而 49≡1）。这一条最要紧：
偶支的 12 搬到奇支就失效，正是「两支周期不同」的证据。 -/
theorem not_period_48_12_odd : ¬ IsSqPeriodOn 48 12 (fun a => a % 2 = 1) := by
  intro h
  exact absurd (h.2 7 (by decide)) (by decide)

/-- 奇支：k=8 不行（反例 a=7，(15)²=225≡33 而 1）。故「看 a%8」不能当周期用。 -/
theorem not_period_48_8_odd : ¬ IsSqPeriodOn 48 8 (fun a => a % 2 = 1) := by
  intro h
  exact absurd (h.2 7 (by decide)) (by decide)

/-- 奇支：k=6 不行（反例 a=7，(13)²=169≡25 而 1）。 -/
theorem not_period_48_6_odd : ¬ IsSqPeriodOn 48 6 (fun a => a % 2 = 1) := by
  intro h
  exact absurd (h.2 7 (by decide)) (by decide)

/-! ## 八、陪集结构：解集在 a ↦ -a 下封闭（{±1} 作用） -/

/-- 模 m 里 x ↦ -x 保持平方：解集以 ±a 成对出现，这是「陪集」的最小形式。 -/
theorem sq_neg (m : Nat) (x : ZMod m) : (-x) ^ 2 = x ^ 2 := by
  ring

/-- 整数侧同一结论，供轨道对 (a, m-a) 直接引用。 -/
theorem sq_neg_int (x : Int) : (-x) ^ 2 = x ^ 2 := by
  ring


#print axioms LaoChenOrder.sq_add_self
#print axioms LaoChenOrder.self_is_period
#print axioms LaoChenOrder.sq_add_24
#print axioms LaoChenOrder.period_48
#print axioms LaoChenOrder.sq_add_12_even
#print axioms LaoChenOrder.period_48_even
#print axioms LaoChenOrder.period_48_odd
#print axioms LaoChenOrder.two_steps_even
#print axioms LaoChenOrder.four_steps_all
#print axioms LaoChenOrder.dvd_sq_of_period
#print axioms LaoChenOrder.not_period_48_6_even
#print axioms LaoChenOrder.not_period_48_4_even
#print axioms LaoChenOrder.not_period_48_2_even
#print axioms LaoChenOrder.not_period_48_12_odd
#print axioms LaoChenOrder.not_period_48_8_odd
#print axioms LaoChenOrder.not_period_48_6_odd
#print axioms LaoChenOrder.sq_neg
#print axioms LaoChenOrder.sq_neg_int

end LaoChenOrder
