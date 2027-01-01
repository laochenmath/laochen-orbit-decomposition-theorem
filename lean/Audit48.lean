/-
  锁 8（模 48 层）第一片 —— even 支
  ---------------------------------------------------------------
  对象：N = a² - b²，a 偶、3∤a、3∣b（b 奇 ⟹ b%6=3），N 奇。

  本片证明的结构（全部经 3003 例数值摸底确认，违例 0）：
    a%4  -> a²%48 : 0 -> 16 , 2 -> 4          （单值）
    b%24 -> b²%48 : 3 -> 9 , 9 -> 33 , 15 -> 33 , 21 -> 9 （单值）
    (a%4 , b%24) -> N%48 单值，八格全实现：
        (0,3)=7  (0,9)=31  (0,15)=31  (0,21)=7
        (2,3)=43 (2,9)=19  (2,15)=19  (2,21)=43
  ⟹ even 支 N%48 ∈ {7,19,31,43}（完备）。

  本片的主结论（层间递进的同构）：
    上一层（模 24）是「b % 6 不够用」，这一层是「b % 12 不够用」——
    必须升到 b % 24；反例对 7 = 4²-3²（b%12=3, b%24=3, N%48=7）
    与 175 = 20²-15²（b%12=3, b%24=15, N%48=31），a%4 同为 0。

  说明：本文件与 OrbitLock.lean 互不 import（无 olean、不在 lake_lib），
  把需要的三个小工具就地复刻，并在此标注来源为 OrbitLock 同名定理。
-/

import Mathlib

namespace LaoChen48

/-- 复刻自 OrbitLock：3∤k ⟹ k² ≡ 1 (mod 3)。 -/
theorem sq_mod_three_of_ne {k : Nat} (h : k % 3 ≠ 0) : (k * k) % 3 = 1 := by
  have h2 : k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hsq : (k * k) % 3 = ((k % 3) * (k % 3)) % 3 := by rw [Nat.mul_mod]
  rcases h2 with h1 | h1 <;> rw [hsq, h1]

/-- 平方差对模 48 的桥式：N = a²-b² ⟹ (N%48 + b²%48)%48 = a²%48。 -/
theorem key_diff_mod48 {N a b : Nat} (h : a * a = N + b * b) :
    (N % 48 + (b * b) % 48) % 48 = (a * a) % 48 := by
  have hh : (N + b * b) % 48 = (a * a) % 48 := by rw [← h]
  rwa [Nat.add_mod] at hh

/-! ## 一、平方表：a%4 -> a²%48 -/

/-- a%4=0、3∤a ⟹ a² ≡ 16 (mod 48)。 -/
theorem sq_mod_48_of_a_four_ne {a : Nat} (h4 : a % 4 = 0) (h3 : a % 3 ≠ 0) :
    (a * a) % 48 = 16 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k := by
    refine ⟨a / 4, ?_⟩
    have h := Nat.div_add_mod a 4
    rw [h4] at h
    omega
  have hk : k % 3 ≠ 0 := by
    intro hk0
    apply h3
    have hh : (4 * k) % 3 = ((4 % 3) * (k % 3)) % 3 := Nat.mul_mod 4 k 3
    rw [hh, hk0]
  have hsq3 : (k * k) % 3 = 1 := sq_mod_three_of_ne hk
  obtain ⟨c, hc⟩ : ∃ c, k * k = 3 * c + 1 := by
    refine ⟨k * k / 3, ?_⟩
    have h := Nat.div_add_mod (k * k) 3
    rw [hsq3] at h
    omega
  have h16 : 16 * (k * k) = 16 + 48 * c := by rw [hc]; ring
  have hsq : (4 * k) * (4 * k) = 16 * (k * k) := by ring
  rw [hsq, h16, Nat.add_mul_mod_self_left]

/-- a%4=2、3∤a ⟹ a² ≡ 4 (mod 48)。 -/
theorem sq_mod_48_of_a_two_ne {a : Nat} (h4 : a % 4 = 2) (h3 : a % 3 ≠ 0) :
    (a * a) % 48 = 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := by
    refine ⟨a / 4, ?_⟩
    have h := Nat.div_add_mod a 4
    rw [h4] at h
    omega
  have hk3 : (2 * k + 1) % 3 ≠ 0 := by
    intro h0
    apply h3
    have hh : (4 * k + 2) % 3 = (2 * (2 * k + 1)) % 3 := by ring_nf
    rw [Nat.mul_mod] at hh
    rw [hh, h0]
  have hk : k % 3 = 0 ∨ k % 3 = 2 := by omega
  have h3k : 3 ∣ k * (k + 1) := by
    rcases hk with h0 | h2
    · exact (Nat.dvd_of_mod_eq_zero h0).mul_right (k + 1)
    · have h1 : (k + 1) % 3 = 0 := by
        rw [Nat.add_mod k 1 3, h2]
      exact (Nat.dvd_of_mod_eq_zero h1).mul_left k
  obtain ⟨c, hc⟩ := h3k
  have h16 : 16 * (k * (k + 1)) = 48 * c := by rw [hc]; ring
  have hsq : (4 * k + 2) * (4 * k + 2) = 4 + 16 * (k * (k + 1)) := by ring
  rw [hsq, h16, Nat.add_mul_mod_self_left]

/-! ## 二、平方表：b%24 -> b²%48（b 奇、3∣b，故 b%24 ∈ {3,9,15,21}） -/

theorem sq_mod_48_of_b24_three {b : Nat} (h : b % 24 = 3) : (b * b) % 48 = 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 24 * k + 3 := by
    refine ⟨b / 24, ?_⟩
    have hh := Nat.div_add_mod b 24
    rw [h] at hh
    omega
  have hsq : (24 * k + 3) * (24 * k + 3) = 9 + 48 * (12 * k * k + 3 * k) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]

theorem sq_mod_48_of_b24_nine {b : Nat} (h : b % 24 = 9) : (b * b) % 48 = 33 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 24 * k + 9 := by
    refine ⟨b / 24, ?_⟩
    have hh := Nat.div_add_mod b 24
    rw [h] at hh
    omega
  have hsq : (24 * k + 9) * (24 * k + 9) = 33 + 48 * (12 * k * k + 9 * k + 1) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]

theorem sq_mod_48_of_b24_fifteen {b : Nat} (h : b % 24 = 15) : (b * b) % 48 = 33 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 24 * k + 15 := by
    refine ⟨b / 24, ?_⟩
    have hh := Nat.div_add_mod b 24
    rw [h] at hh
    omega
  have hsq : (24 * k + 15) * (24 * k + 15) = 33 + 48 * (12 * k * k + 15 * k + 4) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]

theorem sq_mod_48_of_b24_twentyone {b : Nat} (h : b % 24 = 21) : (b * b) % 48 = 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 24 * k + 21 := by
    refine ⟨b / 24, ?_⟩
    have hh := Nat.div_add_mod b 24
    rw [h] at hh
    omega
  have hsq : (24 * k + 21) * (24 * k + 21) = 9 + 48 * (12 * k * k + 21 * k + 9) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]

/-! ## 三、N 档：八格（(a%4 , b%24) -> N%48） -/

theorem n_mod48_of_a_even_four_three {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 0) (ha3 : a % 3 ≠ 0) (hb : b % 24 = 3) : N % 48 = 7 := by
  have hsa := sq_mod_48_of_a_four_ne ha4 ha3
  have hsb := sq_mod_48_of_b24_three hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_even_four_nine {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 0) (ha3 : a % 3 ≠ 0) (hb : b % 24 = 9) : N % 48 = 31 := by
  have hsa := sq_mod_48_of_a_four_ne ha4 ha3
  have hsb := sq_mod_48_of_b24_nine hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_even_four_fifteen {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 0) (ha3 : a % 3 ≠ 0) (hb : b % 24 = 15) : N % 48 = 31 := by
  have hsa := sq_mod_48_of_a_four_ne ha4 ha3
  have hsb := sq_mod_48_of_b24_fifteen hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_even_four_twentyone {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 0) (ha3 : a % 3 ≠ 0) (hb : b % 24 = 21) : N % 48 = 7 := by
  have hsa := sq_mod_48_of_a_four_ne ha4 ha3
  have hsb := sq_mod_48_of_b24_twentyone hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_even_two_three {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 2) (ha3 : a % 3 ≠ 0) (hb : b % 24 = 3) : N % 48 = 43 := by
  have hsa := sq_mod_48_of_a_two_ne ha4 ha3
  have hsb := sq_mod_48_of_b24_three hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_even_two_nine {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 2) (ha3 : a % 3 ≠ 0) (hb : b % 24 = 9) : N % 48 = 19 := by
  have hsa := sq_mod_48_of_a_two_ne ha4 ha3
  have hsb := sq_mod_48_of_b24_nine hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_even_two_fifteen {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 2) (ha3 : a % 3 ≠ 0) (hb : b % 24 = 15) : N % 48 = 19 := by
  have hsa := sq_mod_48_of_a_two_ne ha4 ha3
  have hsb := sq_mod_48_of_b24_fifteen hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_even_two_twentyone {N a b : Nat} (h : a * a = N + b * b)
    (ha4 : a % 4 = 2) (ha3 : a % 3 ≠ 0) (hb : b % 24 = 21) : N % 48 = 43 := by
  have hsa := sq_mod_48_of_a_two_ne ha4 ha3
  have hsb := sq_mod_48_of_b24_twentyone hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

/-! ## 四、层间不足：b%12 在模 48 下不够用（内核可验、零公理） -/

/-- b%12 与 a%4 全同，N%48 仍可分裂：7 与 175。 -/
theorem n_mod48_not_determined_by_b12 :
    ∃ (N₁ a₁ b₁ N₂ a₂ b₂ : Nat),
      a₁ * a₁ = N₁ + b₁ * b₁ ∧ a₂ * a₂ = N₂ + b₂ * b₂ ∧
      b₁ % 12 = b₂ % 12 ∧ a₁ % 4 = a₂ % 4 ∧ N₁ % 48 ≠ N₂ % 48 := by
  refine ⟨7, 4, 3, 175, 20, 15, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 五、完备性：even 支 N%48 只取四值 -/

theorem n_mod48_cases_even {N a b : Nat} (h : a * a = N + b * b)
    (ha2 : a % 2 = 0) (ha3 : a % 3 ≠ 0) (hb6 : b % 6 = 3) :
    N % 48 = 7 ∨ N % 48 = 19 ∨ N % 48 = 31 ∨ N % 48 = 43 := by
  have ha4 : a % 4 = 0 ∨ a % 4 = 2 := by omega
  have hb24 : b % 24 = 3 ∨ b % 24 = 9 ∨ b % 24 = 15 ∨ b % 24 = 21 := by omega
  have hsa : (a * a) % 48 = 16 ∨ (a * a) % 48 = 4 := by
    rcases ha4 with h4 | h4
    · exact Or.inl (sq_mod_48_of_a_four_ne h4 ha3)
    · exact Or.inr (sq_mod_48_of_a_two_ne h4 ha3)
  have hsb : (b * b) % 48 = 9 ∨ (b * b) % 48 = 33 := by
    rcases hb24 with h24 | h24 | h24 | h24
    · exact Or.inl (sq_mod_48_of_b24_three h24)
    · exact Or.inr (sq_mod_48_of_b24_nine h24)
    · exact Or.inr (sq_mod_48_of_b24_fifteen h24)
    · exact Or.inl (sq_mod_48_of_b24_twentyone h24)
  have hkey := key_diff_mod48 h
  rcases hsa with hsa | hsa <;> rcases hsb with hsb | hsb <;>
    (rw [hsa, hsb] at hkey; omega)

/-! ## 六、odd 支：a%8 -> a²%48（a 奇、3∤a）
   数值结构：a%8 = 1 -> 1，3 -> 25，5 -> 25，7 -> 1。
   b 侧在这一支走 b%12：0 -> 0，6 -> 36（b 偶、3∣b）。
   下令 N%48 ∈ {1,13,25,37}，取值由 (a%8, b%12) 八格定。 -/

/-- a%8=1、3∤a ⟹ a² ≡ 1 (mod 48)。 -/
theorem sq_mod_48_of_odd_one {a : Nat} (h8 : a % 8 = 1) (h3 : a % 3 ≠ 0) :
    (a * a) % 48 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 8 * k + 1 := by
    refine ⟨a / 8, ?_⟩
    have hh := Nat.div_add_mod a 8
    rw [h8] at hh
    omega
  have hsq3 : (8 * k + 1) * (8 * k + 1) % 3 = 1 := sq_mod_three_of_ne h3
  obtain ⟨s, hs⟩ : ∃ s, (8 * k + 1) * (8 * k + 1) = 1 + 3 * s := by
    refine ⟨(8 * k + 1) * (8 * k + 1) / 3, ?_⟩
    have hh := Nat.div_add_mod ((8 * k + 1) * (8 * k + 1)) 3
    rw [hsq3] at hh
    omega
  have hu : (8 * k + 1) * (8 * k + 1) = 1 + 16 * (k * (4 * k + 1)) := by ring
  have hdiv : 3 ∣ k * (4 * k + 1) := by
    have h16 : 3 ∣ 16 * (k * (4 * k + 1)) := ⟨s, by omega⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 16) h16
  obtain ⟨v, hv⟩ := hdiv
  rw [hu, hv]
  have hfx : 1 + 16 * (3 * v) = 1 + 48 * v := by ring
  rw [hfx, Nat.add_mul_mod_self_left]

/-- a%8=7、3∤a ⟹ a² ≡ 1 (mod 48)。 -/
theorem sq_mod_48_of_odd_seven {a : Nat} (h8 : a % 8 = 7) (h3 : a % 3 ≠ 0) :
    (a * a) % 48 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 8 * k + 7 := by
    refine ⟨a / 8, ?_⟩
    have hh := Nat.div_add_mod a 8
    rw [h8] at hh
    omega
  have hsq3 : (8 * k + 7) * (8 * k + 7) % 3 = 1 := sq_mod_three_of_ne h3
  obtain ⟨s, hs⟩ : ∃ s, (8 * k + 7) * (8 * k + 7) = 1 + 3 * s := by
    refine ⟨(8 * k + 7) * (8 * k + 7) / 3, ?_⟩
    have hh := Nat.div_add_mod ((8 * k + 7) * (8 * k + 7)) 3
    rw [hsq3] at hh
    omega
  have hu : (8 * k + 7) * (8 * k + 7) = 1 + 16 * (4 * k * k + 7 * k + 3) := by ring
  have hdiv : 3 ∣ 4 * k * k + 7 * k + 3 := by
    have h16 : 3 ∣ 16 * (4 * k * k + 7 * k + 3) := ⟨s, by omega⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 16) h16
  obtain ⟨v, hv⟩ := hdiv
  rw [hu, hv]
  have hfx : 1 + 16 * (3 * v) = 1 + 48 * v := by ring
  rw [hfx, Nat.add_mul_mod_self_left]

/-- a%8=3、3∤a ⟹ a² ≡ 25 (mod 48)。 -/
theorem sq_mod_48_of_odd_three {a : Nat} (h8 : a % 8 = 3) (h3 : a % 3 ≠ 0) :
    (a * a) % 48 = 25 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 8 * k + 3 := by
    refine ⟨a / 8, ?_⟩
    have hh := Nat.div_add_mod a 8
    rw [h8] at hh
    omega
  have hk0 : k % 3 ≠ 0 := by
    intro h0
    apply h3
    have hh : (8 * k + 3) % 3 = (2 * k) % 3 := by
      have h1 : 8 * k + 3 = 2 * k + 3 * (2 * k + 1) := by omega
      rw [h1, Nat.add_mul_mod_self_left]
    rw [hh, Nat.mul_mod, h0]
  have hu_eq : k * (4 * k + 3) = k * k + 3 * (k * k + k) := by ring
  have hu3 : (k * (4 * k + 3)) % 3 = 1 := by
    rw [hu_eq, Nat.add_mul_mod_self_left]
    exact sq_mod_three_of_ne hk0
  obtain ⟨v, hv⟩ : ∃ v, k * (4 * k + 3) = 3 * v + 1 := by
    refine ⟨k * (4 * k + 3) / 3, ?_⟩
    have hh := Nat.div_add_mod (k * (4 * k + 3)) 3
    rw [hu3] at hh
    omega
  have hu : (8 * k + 3) * (8 * k + 3) = 9 + 16 * (k * (4 * k + 3)) := by ring
  rw [hu, hv]
  have hfx : 9 + 16 * (3 * v + 1) = 25 + 48 * v := by ring
  rw [hfx, Nat.add_mul_mod_self_left]

/-- a%8=5、3∤a ⟹ a² ≡ 25 (mod 48)。 -/
theorem sq_mod_48_of_odd_five {a : Nat} (h8 : a % 8 = 5) (h3 : a % 3 ≠ 0) :
    (a * a) % 48 = 25 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 8 * k + 5 := by
    refine ⟨a / 8, ?_⟩
    have hh := Nat.div_add_mod a 8
    rw [h8] at hh
    omega
  have hk : k % 3 = 0 ∨ k % 3 = 1 := by
    have hk2 : k % 3 ≠ 2 := by
      intro h2
      apply h3
      have hh : (8 * k + 5) % 3 = (2 * (k + 1)) % 3 := by
        have h1 : 8 * k + 5 = 2 * (k + 1) + 3 * (2 * k + 1) := by omega
        rw [h1, Nat.add_mul_mod_self_left]
      have hk1 : (k + 1) % 3 = 0 := by
        rw [Nat.add_mod k 1 3, h2]
      rw [hh, Nat.mul_mod, hk1]
    omega
  have hu_eq : k * (4 * k + 5) = k * (k + 2) + 3 * (k * k + k) := by ring
  have hu3 : (k * (4 * k + 5)) % 3 = 0 := by
    rw [hu_eq, Nat.add_mul_mod_self_left]
    rcases hk with h0 | h1
    · exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h0).mul_right (k + 2))
    · have hk2 : (k + 2) % 3 = 0 := by
        rw [Nat.add_mod k 2 3, h1]
      exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hk2).mul_left k)
  obtain ⟨v, hv⟩ : ∃ v, k * (4 * k + 5) = 3 * v := Nat.dvd_of_mod_eq_zero hu3
  have hu : (8 * k + 5) * (8 * k + 5) = 25 + 16 * (k * (4 * k + 5)) := by ring
  rw [hu, hv]
  have hfx : 25 + 16 * (3 * v) = 25 + 48 * v := by ring
  rw [hfx, Nat.add_mul_mod_self_left]

/-- b%12=0 ⟹ b² ≡ 0 (mod 48)。 -/
theorem sq_mod_48_of_b12_zero {b : Nat} (h : b % 12 = 0) : (b * b) % 48 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 12 * k := by
    refine ⟨b / 12, ?_⟩
    have hh := Nat.div_add_mod b 12
    rw [h] at hh
    omega
  have hd : 48 ∣ (12 * k) * (12 * k) := ⟨3 * k * k, by ring⟩
  exact Nat.mod_eq_zero_of_dvd hd

/-- b%12=6 ⟹ b² ≡ 36 (mod 48)。 -/
theorem sq_mod_48_of_b12_six {b : Nat} (h : b % 12 = 6) : (b * b) % 48 = 36 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 12 * k + 6 := by
    refine ⟨b / 12, ?_⟩
    have hh := Nat.div_add_mod b 12
    rw [h] at hh
    omega
  have hsq : (12 * k + 6) * (12 * k + 6) = 36 + 48 * (3 * k * k + 3 * k) := by ring
  rw [hsq, Nat.add_mul_mod_self_left]

/-! ## 七、odd 支 N 档：八格（(a%8 , b%12) -> N%48） -/

theorem n_mod48_of_a_odd_one_zero {N a b : Nat} (h : a * a = N + b * b)
    (ha8 : a % 8 = 1) (ha3 : a % 3 ≠ 0) (hb : b % 12 = 0) : N % 48 = 1 := by
  have hsa := sq_mod_48_of_odd_one ha8 ha3
  have hsb := sq_mod_48_of_b12_zero hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_odd_one_six {N a b : Nat} (h : a * a = N + b * b)
    (ha8 : a % 8 = 1) (ha3 : a % 3 ≠ 0) (hb : b % 12 = 6) : N % 48 = 13 := by
  have hsa := sq_mod_48_of_odd_one ha8 ha3
  have hsb := sq_mod_48_of_b12_six hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_odd_seven_zero {N a b : Nat} (h : a * a = N + b * b)
    (ha8 : a % 8 = 7) (ha3 : a % 3 ≠ 0) (hb : b % 12 = 0) : N % 48 = 1 := by
  have hsa := sq_mod_48_of_odd_seven ha8 ha3
  have hsb := sq_mod_48_of_b12_zero hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_odd_seven_six {N a b : Nat} (h : a * a = N + b * b)
    (ha8 : a % 8 = 7) (ha3 : a % 3 ≠ 0) (hb : b % 12 = 6) : N % 48 = 13 := by
  have hsa := sq_mod_48_of_odd_seven ha8 ha3
  have hsb := sq_mod_48_of_b12_six hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_odd_three_zero {N a b : Nat} (h : a * a = N + b * b)
    (ha8 : a % 8 = 3) (ha3 : a % 3 ≠ 0) (hb : b % 12 = 0) : N % 48 = 25 := by
  have hsa := sq_mod_48_of_odd_three ha8 ha3
  have hsb := sq_mod_48_of_b12_zero hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_odd_three_six {N a b : Nat} (h : a * a = N + b * b)
    (ha8 : a % 8 = 3) (ha3 : a % 3 ≠ 0) (hb : b % 12 = 6) : N % 48 = 37 := by
  have hsa := sq_mod_48_of_odd_three ha8 ha3
  have hsb := sq_mod_48_of_b12_six hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_odd_five_zero {N a b : Nat} (h : a * a = N + b * b)
    (ha8 : a % 8 = 5) (ha3 : a % 3 ≠ 0) (hb : b % 12 = 0) : N % 48 = 25 := by
  have hsa := sq_mod_48_of_odd_five ha8 ha3
  have hsb := sq_mod_48_of_b12_zero hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

theorem n_mod48_of_a_odd_five_six {N a b : Nat} (h : a * a = N + b * b)
    (ha8 : a % 8 = 5) (ha3 : a % 3 ≠ 0) (hb : b % 12 = 6) : N % 48 = 37 := by
  have hsa := sq_mod_48_of_odd_five ha8 ha3
  have hsb := sq_mod_48_of_b12_six hb
  have hkey := key_diff_mod48 h
  rw [hsa, hsb] at hkey
  omega

/-! ## 八、闭支：odd 支 N%48 只取四值 -/

theorem n_mod48_cases_odd {N a b : Nat} (h : a * a = N + b * b)
    (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0) (hb : b % 12 = 0 ∨ b % 12 = 6) :
    N % 48 = 1 ∨ N % 48 = 13 ∨ N % 48 = 25 ∨ N % 48 = 37 := by
  have h8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have hsa : (a * a) % 48 = 1 ∨ (a * a) % 48 = 25 := by
    rcases h8 with h1 | h3 | h5 | h7
    · exact Or.inl (sq_mod_48_of_odd_one h1 ha3)
    · exact Or.inr (sq_mod_48_of_odd_three h3 ha3)
    · exact Or.inr (sq_mod_48_of_odd_five h5 ha3)
    · exact Or.inl (sq_mod_48_of_odd_seven h7 ha3)
  have hsb : (b * b) % 48 = 0 ∨ (b * b) % 48 = 36 := by
    rcases hb with h0 | h6
    · exact Or.inl (sq_mod_48_of_b12_zero h0)
    · exact Or.inr (sq_mod_48_of_b12_six h6)
  have hkey := key_diff_mod48 h
  rcases hsa with hsa | hsa <;> rcases hsb with hsb | hsb <;>
    (rw [hsa, hsb] at hkey; omega)


#print axioms LaoChen48.sq_mod_three_of_ne
#print axioms LaoChen48.key_diff_mod48
#print axioms LaoChen48.sq_mod_48_of_a_four_ne
#print axioms LaoChen48.sq_mod_48_of_a_two_ne
#print axioms LaoChen48.sq_mod_48_of_b24_three
#print axioms LaoChen48.sq_mod_48_of_b24_nine
#print axioms LaoChen48.sq_mod_48_of_b24_fifteen
#print axioms LaoChen48.sq_mod_48_of_b24_twentyone
#print axioms LaoChen48.n_mod48_of_a_even_four_three
#print axioms LaoChen48.n_mod48_of_a_even_four_nine
#print axioms LaoChen48.n_mod48_of_a_even_four_fifteen
#print axioms LaoChen48.n_mod48_of_a_even_four_twentyone
#print axioms LaoChen48.n_mod48_of_a_even_two_three
#print axioms LaoChen48.n_mod48_of_a_even_two_nine
#print axioms LaoChen48.n_mod48_of_a_even_two_fifteen
#print axioms LaoChen48.n_mod48_of_a_even_two_twentyone
#print axioms LaoChen48.n_mod48_not_determined_by_b12
#print axioms LaoChen48.n_mod48_cases_even
#print axioms LaoChen48.sq_mod_48_of_odd_one
#print axioms LaoChen48.sq_mod_48_of_odd_seven
#print axioms LaoChen48.sq_mod_48_of_odd_three
#print axioms LaoChen48.sq_mod_48_of_odd_five
#print axioms LaoChen48.sq_mod_48_of_b12_zero
#print axioms LaoChen48.sq_mod_48_of_b12_six
#print axioms LaoChen48.n_mod48_of_a_odd_one_zero
#print axioms LaoChen48.n_mod48_of_a_odd_one_six
#print axioms LaoChen48.n_mod48_of_a_odd_seven_zero
#print axioms LaoChen48.n_mod48_of_a_odd_seven_six
#print axioms LaoChen48.n_mod48_of_a_odd_three_zero
#print axioms LaoChen48.n_mod48_of_a_odd_three_six
#print axioms LaoChen48.n_mod48_of_a_odd_five_zero
#print axioms LaoChen48.n_mod48_of_a_odd_five_six
#print axioms LaoChen48.n_mod48_cases_odd
end LaoChen48
