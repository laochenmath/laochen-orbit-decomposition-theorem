/-
  Lehman 支（乘子通道）第一层 —— 定理 2.12.1「鸽笼见证」
  ---------------------------------------------------------------
  对象：N = pq，p 为素因子、n ≤ p ≤ √N，n = ⌊N^{1/3}⌋；C = ⌊p/n⌋。
  拆分：a = k_a q + k_b p，ρ = k_a q - k_b p，k = k_a k_b，
        d = a - ⌈2√(kN)⌉，W = ⌈n/k⌉。

  本层只做一件事：把「存在 k_a ≤ C 使 0 ≤ d ≤ W」钉成可证的量。
  四步（与 README §2.12.1 同口径）：
    ① 鸽笼      : |k_a α - j| ≤ 1/(C+1)（Dirichlet，直接取 Mathlib）
    ② 代数恒等  : a² - ρ² = 4kN
    ③ 取整白给  : a ≥ 2√(kN) ⟹ d = a - ⌈2√(kN)⌉ ≥ 0；上界向 d ≤ a - 2√(kN)
    ④ 对齐 W    : pk_a < n(C+1)²、k_b p ≤ 4k_a q ⟹ a - 2√(kN) ≤ ρ²/(2√(kN)) < W+1

  说明：本文件为**新库**，与 Order 层（18 条）互不 import。
  import 只取两个模块（鸽笼引理 + 实开方），不引整包 Mathlib，以压缩编译时间
  （实测：整包 Mathlib 冷读一次约 20 min，窄导入整文件约 4 min）。
-/

import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxHeartbeats 1000000

noncomputable section

namespace LaoChenLehman

/-! ## 一、记号 -/

/-- $k=k_ak_b$。 -/
def candK (ka kb : ℕ) : ℕ := ka * kb

/-- $a=k_aq+k_bp$。 -/
def candA (p q ka kb : ℕ) : ℕ := ka * q + kb * p

/-- $\rho=k_aq-k_bp$（带符号）。 -/
def candRho (p q ka kb : ℕ) : ℤ := (ka : ℤ) * (q : ℤ) - (kb : ℤ) * (p : ℤ)

/-- $d=a-\lceil 2\sqrt{kN}\rceil$。 -/
def candD (N p q ka kb : ℕ) : ℤ :=
  (candA p q ka kb : ℤ) - ⌈(2 * Real.sqrt ((candK ka kb : ℝ) * (N : ℝ)))⌉

/-- 窗 $W=\lceil n/k\rceil$（$\mathbb{R}$ 上取整口径；整数除法式 $n/k+1$ 更强）。 -/
def candW (n k : ℕ) : ℤ := ⌈(n : ℝ) / (k : ℝ)⌉

/-! ## 二、第 ① 步：鸽笼（Dirichlet） -/

/-- 对任意实数 $\alpha$ 与 $C>0$，存在整数 $j$ 与 $1\le k\le C$ 使
$|k\alpha-j|\le 1/(C+1)$。这是 Mathlib 的 Dirichlet 逼近定理直接取用。 -/
theorem dirichlet_witness (α : ℝ) {C : ℕ} (hC : 0 < C) :
    ∃ j k : ℤ, 0 < k ∧ k ≤ (C : ℤ) ∧ |(k : ℝ) * α - (j : ℝ)| ≤ 1 / ((C : ℝ) + 1) := by
  obtain ⟨j, k, h1, h2, h3⟩ := Real.exists_int_int_abs_mul_sub_le α hC
  exact ⟨j, k, h1, by exact_mod_cast h2, by simpa using h3⟩

/-! ## 三、第 ② 步：代数恒等式 -/

/-- $a^2-\rho^2=4k_aqk_bp=4kN$（对任意拆分成立，只需 $N=pq$）。 -/
theorem cand_sq_diff (N p q ka kb : ℕ) (hN : p * q = N) :
    (candA p q ka kb : ℤ) ^ 2 - (candRho p q ka kb) ^ 2
      = 4 * (candK ka kb : ℤ) * (N : ℤ) := by
  have hpq : (N : ℤ) = (p : ℤ) * (q : ℤ) := by
    rw [← hN]; push_cast; ring
  rw [hpq]
  simp only [candA, candRho, candK]
  push_cast
  ring

/-- $\rho^2$ 与 $|\rho|^2$ 是同一个量（模平方，符号无关）。 -/
theorem cand_abs_sq (p q ka kb : ℕ) :
    (((candRho p q ka kb).natAbs : ℕ) : ℤ) ^ 2 = (candRho p q ka kb) ^ 2 := by
  rw [Int.natCast_natAbs, sq_abs]

/-! ## 四、第 ④ 步的对齐引理（纯 $\mathbb{N}$） -/

/-- $p\le(C+1)n$：$C=\lfloor p/n\rfloor$ 的直接推论。 -/
theorem le_div_succ_mul {p n : ℕ} (hn : 0 < n) : p ≤ (p / n + 1) * n := by
  have h1 : n * (p / n) + p % n = p := Nat.div_add_mod p n
  have h2 : p % n < n := Nat.mod_lt p hn
  calc p ≤ n * (p / n) + n := by omega
    _ = (p / n + 1) * n := by ring

/-- $pk_a<n(C+1)^2$：由 $p\le(C+1)n$ 与 $k_a\le C$ 相乘，再用 $C<C+1$。 -/
theorem pk_lt (p n C ka : ℕ) (hn : 0 < n) (hCeq : C = p / n) (hka : ka ≤ C) :
    p * ka < n * (C + 1) ^ 2 := by
  have h1 : p ≤ (C + 1) * n := by
    have h := le_div_succ_mul (p := p) (n := n) hn
    rwa [← hCeq] at h
  have h2 : p * ka ≤ (C + 1) * n * C := Nat.mul_le_mul h1 hka
  have h3 : (C + 1) * n * C = n * (C + 1) * C := by ring
  have h4 : n * (C + 1) * C < n * (C + 1) * (C + 1) := by
    have hpos : 0 < n * (C + 1) := Nat.mul_pos hn (by omega)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  have h5 : n * (C + 1) * (C + 1) = n * (C + 1) ^ 2 := by ring
  omega

/-! ## 五、第 ③④ 步：窗充分性（定理 2.12.1） -/

/-- **定理 2.12.1（鸽笼见证）**：设 $N=pq$、$0<p\le q$、$n=\lfloor N^{1/3}\rfloor\le p$，
则存在 $k_a\le\lfloor p/n\rfloor$、$k_b>0$ 使 $0\le d\le W(k_ak_b)$。

注：本命题是纯算术的，对 $p,q$ 的素性无要求；它只证「候选枚举不漏见证点」，
不含「命中之后如何抽出因子」（后者沿用 Lehman 检验与本项目 A 侧实例化）。 -/
theorem window_sufficiency
    (N n p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hN : p * q = N)
    (hn : 0 < n) (hnp : n ≤ p) (hpq : p ≤ q) :
    ∃ ka kb : ℕ, 0 < ka ∧ ka ≤ p / n ∧ 0 < kb ∧
      0 ≤ candD N p q ka kb ∧ candD N p q ka kb ≤ candW n (candK ka kb) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpqR : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  have hNpos : 0 < N := by rw [← hN]; exact Nat.mul_pos hp hq
  have hC : 0 < p / n := Nat.div_pos hnp hn
  have hCR : (2 : ℝ) ≤ ((p / n : ℕ) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ ((p / n : ℕ) : ℝ) := by exact_mod_cast hC
    linarith
  have hCpos : (0 : ℝ) < ((p / n : ℕ) : ℝ) + 1 := by
    have h1 : (0 : ℝ) ≤ ((p / n : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le (p / n)
    linarith
  -- ① 鸽笼：取 (j, kZ)
  obtain ⟨j, kZ, hk0, hkC, hdir⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((q : ℝ) / (p : ℝ)) hC
  have hk1 : (1 : ℤ) ≤ kZ := hk0
  set ka : ℕ := kZ.toNat with hka_def
  set kb : ℕ := j.toNat with hkb_def
  have hkaZ : (ka : ℤ) = kZ := Int.toNat_of_nonneg hk0.le
  have hkaR : (ka : ℝ) = (kZ : ℝ) := by exact_mod_cast hkaZ
  have hka0 : 0 < ka := by
    have h : (0 : ℤ) < (ka : ℤ) := by rw [hkaZ]; exact hk0
    exact_mod_cast h
  have hkaC : ka ≤ p / n := Int.ofNat_le.mp (by rw [hkaZ]; exact hkC)
  have hka1 : (1 : ℝ) ≤ (ka : ℝ) := by exact_mod_cast hka0
  have hkaR' : (0 : ℝ) < (ka : ℝ) := by exact_mod_cast hka0
  -- k_b 为正：Dirichlet 给的下界使 j > 0
  have hkq_ge : (1 : ℝ) ≤ (kZ : ℝ) * ((q : ℝ) / (p : ℝ)) := by
    have hp_le : (p : ℝ) ≤ (kZ : ℝ) * (q : ℝ) := by nlinarith [hk1, hpqR]
    rw [show (1 : ℝ) = (p : ℝ) / (p : ℝ) from (div_self hpR.ne').symm]
    rw [div_le_iff₀ hpR]
    calc (p : ℝ) ≤ (kZ : ℝ) * (q : ℝ) := hp_le
      _ = (kZ : ℝ) * ((q : ℝ) / (p : ℝ)) * (p : ℝ) := by field_simp
  have hhalf : (1 : ℝ) / (((p / n : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((p / n : ℕ) : ℝ) + 1)]
    nlinarith [hCR]
  have hjR : (0 : ℝ) < (j : ℝ) := by
    have h1 : (kZ : ℝ) * ((q : ℝ) / (p : ℝ)) - (j : ℝ)
        ≤ 1 / (((p / n : ℕ) : ℝ) + 1) := (abs_le.mp hdir).2
    linarith [h1, hkq_ge, hhalf]
  have hjZ : (0 : ℤ) < j := by exact_mod_cast hjR
  have hkbZ : (kb : ℤ) = j := Int.toNat_of_nonneg hjZ.le
  have hkbR : (kb : ℝ) = (j : ℝ) := by exact_mod_cast hkbZ
  have hkb0 : 0 < kb := by
    have h : (0 : ℤ) < (kb : ℤ) := by rw [hkbZ]; exact hjZ
    exact_mod_cast h
  have hkbR' : (0 : ℝ) < (kb : ℝ) := by exact_mod_cast hkb0
  have hdir' : |(ka : ℝ) * ((q : ℝ) / (p : ℝ)) - (kb : ℝ)|
      ≤ 1 / (((p / n : ℕ) : ℝ) + 1) := by
    rw [hkaR, hkbR]
    exact hdir
  -- ② 恒等式（ℝ 版）
  have hidZ : (candA p q ka kb : ℤ) ^ 2 - (candRho p q ka kb) ^ 2
      = 4 * (candK ka kb : ℤ) * (N : ℤ) := cand_sq_diff N p q ka kb hN
  have hidR : ((candA p q ka kb : ℕ) : ℝ) ^ 2 - ((candRho p q ka kb : ℤ) : ℝ) ^ 2
      = 4 * ((candK ka kb : ℕ) : ℝ) * (N : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hidZ
    push_cast at h ⊢
    linarith [h]
  -- ③ a ≥ 2√(kN)
  set s : ℝ := Real.sqrt (((candK ka kb : ℕ) : ℝ) * (N : ℝ)) with hs_def
  have hKpos : 0 < candK ka kb := Nat.mul_pos hka0 hkb0
  have hkN_pos : (0 : ℝ) < ((candK ka kb : ℕ) : ℝ) * (N : ℝ) := by
    exact mul_pos (by exact_mod_cast hKpos) (by exact_mod_cast hNpos)
  have hkR_pos : (0 : ℝ) < ((candK ka kb : ℕ) : ℝ) := by exact_mod_cast hKpos
  have hsq : s ^ 2 = ((candK ka kb : ℕ) : ℝ) * (N : ℝ) := Real.sq_sqrt hkN_pos.le
  have h4s : (2 * s) ^ 2 = 4 * (((candK ka kb : ℕ) : ℝ) * (N : ℝ)) := by
    rw [mul_pow, hsq]; ring
  have ha2 : (2 * s) ^ 2 ≤ ((candA p q ka kb : ℕ) : ℝ) ^ 2 := by
    rw [h4s]
    nlinarith [hidR, sq_nonneg ((candRho p q ka kb : ℤ) : ℝ)]
  have h2s_le_a : 2 * s ≤ ((candA p q ka kb : ℕ) : ℝ) := by
    have hx : (0 : ℝ) ≤ 2 * s := by positivity
    have hy : (0 : ℝ) ≤ ((candA p q ka kb : ℕ) : ℝ) := by positivity
    have h := sq_le_sq.mp ha2
    rwa [abs_of_nonneg hx, abs_of_nonneg hy] at h
  have ha_ceil : ⌈(2 * s)⌉ ≤ ((candA p q ka kb : ℕ) : ℤ) := by
    have hle : (2 * s) ≤ (((candA p q ka kb : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_natCast]; exact h2s_le_a
    exact Int.ceil_le.mpr hle
  have hd_eq : candD N p q ka kb = (candA p q ka kb : ℤ) - ⌈(2 * s)⌉ := by
    have harg : (2 * Real.sqrt ((candK ka kb : ℝ) * (N : ℝ))) = 2 * s := by
      rw [← hs_def]
    simp only [candD]
    rw [harg]
  have hd0 : 0 ≤ candD N p q ka kb := by
    rw [hd_eq]; omega
  -- ④ 上界：a - 2s ≤ ρ²/(2s) < W+1
  have hfac : (((candA p q ka kb : ℕ) : ℝ) - 2 * s) * (((candA p q ka kb : ℕ) : ℝ) + 2 * s)
      = ((candRho p q ka kb : ℤ) : ℝ) ^ 2 := by
    have hkey : ((candRho p q ka kb : ℤ) : ℝ) ^ 2
        = ((candA p q ka kb : ℕ) : ℝ) ^ 2 - (2 * s) ^ 2 := by
      rw [h4s]; linarith [hidR]
    rw [hkey]; ring
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hkN_pos
  have hnum_nonneg : 0 ≤ ((candA p q ka kb : ℕ) : ℝ) - 2 * s := by linarith [h2s_le_a]
  have hden_ge : 2 * s ≤ ((candA p q ka kb : ℕ) : ℝ) + 2 * s := by
    have h : (0 : ℝ) ≤ ((candA p q ka kb : ℕ) : ℝ) := by positivity
    linarith
  have hd_le_rho : ((candA p q ka kb : ℕ) : ℝ) - 2 * s
      ≤ ((candRho p q ka kb : ℤ) : ℝ) ^ 2 / (2 * s) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)]
    nlinarith [hfac, hden_ge, hnum_nonneg]
  -- ρ 的整数界：|ρ| ≤ p/(C+1)
  have heq_p : (p : ℝ) * ((ka : ℝ) * ((q : ℝ) / (p : ℝ)) - (kb : ℝ))
      = (ka : ℝ) * (q : ℝ) - (kb : ℝ) * (p : ℝ) := by
    field_simp
  have hdir_p : |(ka : ℝ) * (q : ℝ) - (kb : ℝ) * (p : ℝ)|
      ≤ (p : ℝ) / (((p / n : ℕ) : ℝ) + 1) := by
    have hmul : (p : ℝ) * |(ka : ℝ) * ((q : ℝ) / (p : ℝ)) - (kb : ℝ)|
        ≤ (p : ℝ) * (1 / (((p / n : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hdir' hpR.le
    have h1 : |(p : ℝ) * ((ka : ℝ) * ((q : ℝ) / (p : ℝ)) - (kb : ℝ))|
        = (p : ℝ) * |(ka : ℝ) * ((q : ℝ) / (p : ℝ)) - (kb : ℝ)| := by
      rw [abs_mul, abs_of_pos hpR]
    calc |(ka : ℝ) * (q : ℝ) - (kb : ℝ) * (p : ℝ)|
        = |(p : ℝ) * ((ka : ℝ) * ((q : ℝ) / (p : ℝ)) - (kb : ℝ))| := by rw [heq_p]
      _ = (p : ℝ) * |(ka : ℝ) * ((q : ℝ) / (p : ℝ)) - (kb : ℝ)| := h1
      _ ≤ (p : ℝ) * (1 / (((p / n : ℕ) : ℝ) + 1)) := hmul
      _ = (p : ℝ) / (((p / n : ℕ) : ℝ) + 1) := by ring
  have hpm : (p : ℝ) / (((p / n : ℕ) : ℝ) + 1) ≤ (p : ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_left hhalf hpR.le
    calc (p : ℝ) / (((p / n : ℕ) : ℝ) + 1) = (p : ℝ) * (1 / (((p / n : ℕ) : ℝ) + 1)) := by ring
      _ ≤ (p : ℝ) * (1 / 2) := h
      _ = (p : ℝ) / 2 := by ring
  have hF2R : (kb : ℝ) * (p : ℝ) ≤ 4 * (ka : ℝ) * (q : ℝ) := by
    have h3 := (abs_le.mp hdir_p).1
    have hkq : (q : ℝ) ≤ (ka : ℝ) * (q : ℝ) := by
      have h : (0 : ℝ) ≤ ((ka : ℝ) - 1) * (q : ℝ) := mul_nonneg (by linarith) hqR.le
      nlinarith [h]
    nlinarith [h3, hpm, hpqR, hkq, hpR]
  -- F2 ⟹ k_bp ≤ 2s ⟹ np/k_a ≤ 2(n/k)s
  have hkR : ((candK ka kb : ℕ) : ℝ) = (ka : ℝ) * (kb : ℝ) := by
    simp only [candK]; push_cast; ring
  have hsqF2 : ((kb : ℝ) * (p : ℝ)) ^ 2 ≤ 4 * (((candK ka kb : ℕ) : ℝ) * (N : ℝ)) := by
    have hN' : (N : ℝ) = (p : ℝ) * (q : ℝ) := by
      rw [← hN]; push_cast; ring
    rw [hN', hkR]
    have hmul := mul_le_mul_of_nonneg_right hF2R (by positivity : (0 : ℝ) ≤ (kb : ℝ) * (p : ℝ))
    nlinarith [hmul]
  have hkb2s : (kb : ℝ) * (p : ℝ) ≤ 2 * s := by
    have hx : (0 : ℝ) ≤ (kb : ℝ) * (p : ℝ) := by positivity
    have hy : (0 : ℝ) ≤ 2 * s := by positivity
    have hstep : ((kb : ℝ) * (p : ℝ)) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith [hsqF2, h4s]
    have h := sq_le_sq.mp hstep
    rwa [abs_of_nonneg hx, abs_of_nonneg hy] at h
  have hkey : (p : ℝ) / (ka : ℝ) ≤ 2 * s / ((candK ka kb : ℕ) : ℝ) := by
    rw [div_le_iff₀ hkaR']
    rw [div_mul_eq_mul_div, le_div_iff₀ hkR_pos, hkR]
    have hmul := mul_le_mul_of_nonneg_left hkb2s hkaR'.le
    nlinarith [hmul]
  have hmid : (n : ℝ) * (p : ℝ) / (ka : ℝ)
      ≤ 2 * ((n : ℝ) / ((candK ka kb : ℕ) : ℝ)) * s := by
    have e1 : (n : ℝ) * (p : ℝ) / (ka : ℝ) = (n : ℝ) * ((p : ℝ) / (ka : ℝ)) := by ring
    have e2 : 2 * ((n : ℝ) / ((candK ka kb : ℕ) : ℝ)) * s
        = (n : ℝ) * (2 * s / ((candK ka kb : ℕ) : ℝ)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hkey (by positivity)
  have hW_ge : ((candW n (candK ka kb) : ℤ) : ℝ) ≥ (n : ℝ) / ((candK ka kb : ℕ) : ℝ) := by
    simp only [candW]
    exact Int.le_ceil _
  have h2 : 2 * ((n : ℝ) / ((candK ka kb : ℕ) : ℝ)) * s
      ≤ 2 * (((candW n (candK ka kb) : ℤ) : ℝ) + 1) * s := by
    have h1 : (n : ℝ) / ((candK ka kb : ℕ) : ℝ)
        ≤ ((candW n (candK ka kb) : ℤ) : ℝ) + 1 := by linarith [hW_ge]
    have := mul_le_mul_of_nonneg_right h1 hs_pos.le
    nlinarith [this]
  have hpr : (p : ℝ) ^ 2 / (((p / n : ℕ) : ℝ) + 1) ^ 2 < (n : ℝ) * (p : ℝ) / (ka : ℝ) := by
    have hpk := pk_lt p n (p / n) ka hn rfl hkaC
    have hpkR : (p : ℝ) * (ka : ℝ)
        < (n : ℝ) * (((p / n : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast hpk
    have hcross : (p : ℝ) ^ 2 * (ka : ℝ)
        < (n : ℝ) * (p : ℝ) * (((p / n : ℕ) : ℝ) + 1) ^ 2 := by
      have := mul_lt_mul_of_pos_left hpkR hpR
      nlinarith [this]
    have hden : (0 : ℝ) < (((p / n : ℕ) : ℝ) + 1) ^ 2 := by positivity
    rw [div_lt_iff₀ hden, div_mul_eq_mul_div, lt_div_iff₀ hkaR']
    linarith [hcross]
  have hmain : ((candRho p q ka kb : ℤ) : ℝ) ^ 2
      < 2 * (((candW n (candK ka kb) : ℤ) : ℝ) + 1) * s := by
    have hρeq : ((candRho p q ka kb : ℤ) : ℝ)
        = (ka : ℝ) * (q : ℝ) - (kb : ℝ) * (p : ℝ) := by
      simp only [candRho]; push_cast; ring
    have hρ2 : ((candRho p q ka kb : ℤ) : ℝ) ^ 2
        ≤ ((p : ℝ) / (((p / n : ℕ) : ℝ) + 1)) ^ 2 := by
      have hpos : (0 : ℝ) < (p : ℝ) / (((p / n : ℕ) : ℝ) + 1) := div_pos hpR hCpos
      rw [hρeq, sq_le_sq, abs_of_pos hpos]
      exact hdir_p
    have heq2 : ((p : ℝ) / (((p / n : ℕ) : ℝ) + 1)) ^ 2
        = (p : ℝ) ^ 2 / (((p / n : ℕ) : ℝ) + 1) ^ 2 := by
      rw [div_pow]
    linarith [hρ2, hpr, hmid, h2, heq2]
  -- 收口
  have hd_le_as : ((candD N p q ka kb : ℤ) : ℝ)
      ≤ ((candA p q ka kb : ℕ) : ℝ) - 2 * s := by
    have h1 : ((candD N p q ka kb : ℤ) : ℝ)
        = ((candA p q ka kb : ℕ) : ℝ) - ((⌈(2 * s)⌉ : ℤ) : ℝ) := by
      rw [hd_eq]; push_cast; ring
    have hceil : (2 * s) ≤ ((⌈(2 * s)⌉ : ℤ) : ℝ) := Int.le_ceil _
    linarith
  have hd_lt : ((candD N p q ka kb : ℤ) : ℝ)
      < ((candW n (candK ka kb) : ℤ) : ℝ) + 1 := by
    have h2 : ((candRho p q ka kb : ℤ) : ℝ) ^ 2 / (2 * s)
        < ((candW n (candK ka kb) : ℤ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * s)]
      linarith [hmain]
    linarith [hd_le_as, hd_le_rho, h2]
  have hdW : candD N p q ka kb ≤ candW n (candK ka kb) := by
    by_contra hcon
    have hne : candW n (candK ka kb) < candD N p q ka kb := by omega
    have hle : ((candW n (candK ka kb) : ℤ) : ℝ) + 1 ≤ ((candD N p q ka kb : ℤ) : ℝ) := by
      have h1 : candW n (candK ka kb) + 1 ≤ candD N p q ka kb := by omega
      exact_mod_cast h1
    linarith [hd_lt, hle]
  exact ⟨ka, kb, hka0, hkaC, hkb0, hd0, hdW⟩


#print axioms LaoChenLehman.candK
#print axioms LaoChenLehman.candA
#print axioms LaoChenLehman.candRho
#print axioms LaoChenLehman.candD
#print axioms LaoChenLehman.candW
#print axioms LaoChenLehman.dirichlet_witness
#print axioms LaoChenLehman.cand_sq_diff
#print axioms LaoChenLehman.cand_abs_sq
#print axioms LaoChenLehman.le_div_succ_mul
#print axioms LaoChenLehman.pk_lt
#print axioms LaoChenLehman.window_sufficiency
end LaoChenLehman