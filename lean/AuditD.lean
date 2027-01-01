/-
  DynamicB.lean
  老陈模幂轨道分解 · 动态 B 搜索区间的可证性质（D1–D3）

  ----------------------------------------------------------------------
  模型

  活区间 Live = [lo, hi]（Nat 闭区间，lo > hi 表示空）。
  每一步失败，从活区间的一端剥掉一整段步长 d：

      fwd d —— 正向失败，剥掉下端 d 个格点（lo := lo + d）
      rev d —— 反向失败，剥掉上端 d 个格点（hi := hi - d）

  关键结构：fwd 只动 lo，rev 只动 hi，两者互不干扰。于是任意交错次序
  的整段运行，其结果只取决于两个方向各自的步长总和。这一点把"逐步
  传递测试点必在活区间内"的麻烦整体消掉——只需一次算术。

  ----------------------------------------------------------------------
  三条主定理

  D1  monotonic    lo 单调不减，hi 单调不增（无需任何前提）
  D2  run_mem      真解 B 始终落在活区间内（前提：剥离不越过 B）
  D3  failures_bound  等步长 s 下，失败步数满足 n·s + 1 ≤ 初始宽度

  ----------------------------------------------------------------------
  边界（写明，不粉饰）

  · 本文件证明的是"区间账本"层的性质：区间怎么收缩、真解为什么不掉出去。
    它不形式化 C 程序的循环控制流，也不形式化"为什么剥离不越过 B"。
    后者由轨道定理承担（因子对与 b 反序，见 Framework40 的 t43），
    本文件以假设 hF / hR 的形式接收。

  · "每次失败恰好剥掉一个完整步长块"是格点跳步纪律的建模前提，不是自然律。
    若某次失败只剥掉一格却把整段步长都划走，模型就与实现脱钩。

  · D3 给的是常数层：总剥离量 < 初始宽度。量级层（最坏仍 Θ(N)）不变。
-/
import Init.Omega

namespace LaoChenDyn

/-! ## 基本对象 -/

/-- 活区间：闭区间 [lo, hi]。lo > hi 表示区间已空。 -/
structure Live where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- 一次失败剥离：fwd 剥下端，rev 剥上端。 -/
inductive Step where
  | fwd (d : Nat)
  | rev (d : Nat)
  deriving DecidableEq, Repr

/-- 施加一步。 -/
def apply : Step → Live → Live
  | .fwd d, l => ⟨l.lo + d, l.hi⟩
  | .rev d, l => ⟨l.lo, l.hi - d⟩

/-- 按序施加一串失败剥离。 -/
def run : List Step → Live → Live
  | [], l => l
  | s :: rest, l => run rest (apply s l)

/-- 所有 fwd 步的步长总和。 -/
def fwdSum : List Step → Nat
  | [] => 0
  | .fwd d :: rest => d + fwdSum rest
  | .rev _ :: rest => fwdSum rest

/-- 所有 rev 步的步长总和。 -/
def revSum : List Step → Nat
  | [] => 0
  | .rev d :: rest => d + revSum rest
  | .fwd _ :: rest => revSum rest

/-- 活区间内整数个数；空区间为 0。 -/
def size (l : Live) : Nat := l.hi + 1 - l.lo

/-! ## 运行结果只取决于两方向步长总和 -/

theorem run_lo (steps : List Step) (l : Live) :
    (run steps l).lo = l.lo + fwdSum steps := by
  induction steps generalizing l with
  | nil => simp [run, fwdSum]
  | cons s rest ih =>
    cases s with
    | fwd d =>
      have ih' := ih ⟨l.lo + d, l.hi⟩
      simp only [run, apply, fwdSum]
      rw [ih']
      show l.lo + d + fwdSum rest = l.lo + (d + fwdSum rest)
      omega
    | rev d =>
      have ih' := ih ⟨l.lo, l.hi - d⟩
      simp only [run, apply, fwdSum]
      rw [ih']

theorem run_hi (steps : List Step) (l : Live) :
    (run steps l).hi = l.hi - revSum steps := by
  induction steps generalizing l with
  | nil => simp [run, revSum]
  | cons s rest ih =>
    cases s with
    | fwd d =>
      have ih' := ih ⟨l.lo + d, l.hi⟩
      simp only [run, apply, revSum]
      rw [ih']
    | rev d =>
      have ih' := ih ⟨l.lo, l.hi - d⟩
      simp only [run, apply, revSum]
      rw [ih']
      show l.hi - d - revSum rest = l.hi - (d + revSum rest)
      rw [Nat.sub_sub]

/-! ## D1：单调收缩（无条件） -/

theorem lo_mono (steps : List Step) (l : Live) : l.lo ≤ (run steps l).lo := by
  rw [run_lo]; exact Nat.le_add_right _ _

theorem hi_mono (steps : List Step) (l : Live) : (run steps l).hi ≤ l.hi := by
  rw [run_hi]; exact Nat.sub_le _ _

/-- 逐步版本的 D1：单步必然朝内收，不回退。 -/
theorem lo_mono_step (s : Step) (l : Live) : l.lo ≤ (apply s l).lo := by
  cases s with
  | fwd d => simp only [apply]; exact Nat.le_add_right _ _
  | rev d => simp only [apply]; exact Nat.le_refl _

theorem hi_mono_step (s : Step) (l : Live) : (apply s l).hi ≤ l.hi := by
  cases s with
  | fwd d => simp only [apply]; exact Nat.le_refl _
  | rev d => simp only [apply]; exact Nat.sub_le _ _

/-! ## D2：真解不掉出区间 -/

/-- 单步版：若 B 在区间内，且这一步没越过 B，则 B 仍在新区间内。 -/
theorem mem_step (s : Step) (l : Live) (B : Nat)
    (hlo : l.lo ≤ B) (hhi : B ≤ l.hi)
    (hfwd : ∀ d, s = .fwd d → l.lo + d ≤ B)
    (hrev : ∀ d, s = .rev d → B + d ≤ l.hi) :
    (apply s l).lo ≤ B ∧ B ≤ (apply s l).hi := by
  cases s with
  | fwd d =>
    have := hfwd d rfl
    simp only [apply]
    exact ⟨this, hhi⟩
  | rev d =>
    have := hrev d rfl
    simp only [apply]
    exact ⟨hlo, by omega⟩

/-- 整段版（D2 主定理）：hF / hR 是"剥离不越过 B"的聚合形式。
    真解 B 在初始区间内，则跑完全部失败步之后 B 仍在区间内。
    注：l.lo ≤ B 与 B ≤ l.hi 不必单列——它们由 hF / hR 在 fwdSum, revSum = 0 时
    自然得到，故本定理以更强的假设形式呈现。 -/
theorem run_mem (steps : List Step) (l : Live) (B : Nat)
    (hF : l.lo + fwdSum steps ≤ B)
    (hR : B + revSum steps ≤ l.hi) :
    (run steps l).lo ≤ B ∧ B ≤ (run steps l).hi := by
  have h1 := run_lo steps l
  have h2 := run_hi steps l
  constructor
  · rw [h1]; omega
  · rw [h2]; omega

/-- D2 的推论：只要 B 还在，区间就不可能被跑空。
    这是"算法不会在没命中的情况下耗尽区间"的形式表述。 -/
theorem not_empty_of_mem (steps : List Step) (l : Live) (B : Nat)
    (hF : l.lo + fwdSum steps ≤ B)
    (hR : B + revSum steps ≤ l.hi) :
    (run steps l).lo ≤ (run steps l).hi := by
  have h := run_mem steps l B hF hR
  omega

/-! ## D3：终止与计数 -/

/-- 等步长：每一步的步长都是 s。 -/
def UniStride (s : Nat) : List Step → Prop
  | [] => True
  | .fwd d :: rest => d = s ∧ UniStride s rest
  | .rev d :: rest => d = s ∧ UniStride s rest

theorem sum_eq (steps : List Step) (s : Nat) (h : UniStride s steps) :
    fwdSum steps + revSum steps = steps.length * s := by
  induction steps with
  | nil => simp [fwdSum, revSum]
  | cons st rest ih =>
    cases st with
    | fwd d =>
      obtain ⟨hd, hr⟩ := h
      have ih' := ih hr
      simp only [fwdSum, revSum, List.length_cons]
      rw [hd, Nat.add_one_mul]
      omega
    | rev d =>
      obtain ⟨hd, hr⟩ := h
      have ih' := ih hr
      simp only [fwdSum, revSum, List.length_cons]
      rw [hd, Nat.add_one_mul]
      omega

/-- 区间宽度按总剥离量精确递减（在区间未被跑空、且上端剥离不越界的前提下；
    后者是必要的：Nat 减法截断会把"已跑空"伪装成"还剩一格"）。 -/
theorem size_run (steps : List Step) (l : Live)
    (hR : revSum steps ≤ l.hi)
    (hne : l.lo + fwdSum steps ≤ l.hi - revSum steps) :
    size (run steps l) = size l - (fwdSum steps + revSum steps) := by
  have h1 := run_lo steps l
  have h2 := run_hi steps l
  simp only [size]
  rw [h1, h2]
  omega

/-- D3 主定理：等步长 s 下，失败步数 n 满足 n·s + 1 ≤ 初始宽度。
    也就是说总剥离量严格小于初始宽度——区间至少还剩一格给真解。 -/
theorem failures_bound (steps : List Step) (l : Live) (B : Nat) (s : Nat)
    (hs : UniStride s steps)
    (hF : l.lo + fwdSum steps ≤ B)
    (hR : B + revSum steps ≤ l.hi) :
    steps.length * s + 1 ≤ size l := by
  have hne : (run steps l).lo ≤ (run steps l).hi := not_empty_of_mem steps l B hF hR
  have h1 := run_lo steps l
  have h2 := run_hi steps l
  have hne' : l.lo + fwdSum steps ≤ l.hi - revSum steps := by
    rw [h1, h2] at hne
    omega
  have hsz := size_run steps l (by omega) hne'
  have hsum := sum_eq steps s hs
  have hpos : 1 ≤ size (run steps l) := by
    simp only [size]; omega
  omega

/-! ## 与轨道定理的接口：b 对因子反序

  D2 的前提 hF / hR 说"剥离不越过 B"。这条不是假设出来的自然律，
  它来自因子对与 b 的严格反序：p 越大，b = (q−p)/2 越小。
  故"反向剥离只排除 p < p_min 的因子"、"正向剥离只排除 p > p_min 的因子"，
  两端都不会碰到 p_min 对应的 B*。

  下面这条乘法形式的引理（不用除法，避开 Nat 截断）就是那个反序。
  与 Framework40 的 t43 同源；此处独立复述，以便本文件自洽。 -/

/-- 因子对与 b 的严格反序（乘法形式，避开除法与 Nat 截断）。

    注意：这里必须带 `u₁ ≤ v₁`、`u₂ ≤ v₂`（即 u 是较小因子）。若允许 u > v，
    `v - u` 会被截断成 0，`b` 退化为 0，反序就成了假命题
    （反例 u₁=3,v₁=2 / u₂=6,v₂=1：两 b 都被截断为 0，b₂ = b₁ 而非 b₂ < b₁）。
    在算法里这对因子恒有序（p < √N < q），故假设是实的，不是补丁。 -/
theorem b_anti {u₁ v₁ u₂ v₂ b₁ b₂ : Nat}
    (hprod : u₁ * v₁ = u₂ * v₂) (hpos : 0 < u₁ * v₁)
    (hu : u₁ < u₂)
    (hle₁ : u₁ ≤ v₁) (hle₂ : u₂ ≤ v₂)
    (hb₁ : 2 * b₁ = v₁ - u₁) (hb₂ : 2 * b₂ = v₂ - u₂) :
    b₂ < b₁ := by
  have e₁ : 2 * b₁ + u₁ = v₁ := by rw [hb₁, Nat.sub_add_cancel hle₁]
  have e₂ : 2 * b₂ + u₂ = v₂ := by rw [hb₂, Nat.sub_add_cancel hle₂]
  have hv₁ : 0 < v₁ := by
    rcases Nat.eq_zero_or_pos v₁ with h | h
    · rw [h] at hpos; simp at hpos
    · exact h
  have hv : v₂ < v₁ := by
    rcases Nat.lt_or_ge v₂ v₁ with h | h
    · exact h
    · exfalso
      have h1 : u₂ * v₁ ≤ u₂ * v₂ := Nat.mul_le_mul_left u₂ h
      have h2 : u₁ * v₁ < u₂ * v₁ := Nat.mul_lt_mul_of_pos_right hu hv₁
      omega
  omega

/-! ## 两通道可任意交错：fwd 与 rev 交换

  A 通道（平方差自 √N 上扫）剥下端、B 通道（反向试除）剥上端。
  两条通道在实现里谁先跑、跑几步、怎么交错，都不影响账本——因为
  两个动作各只写一个坐标。这条是"并行推进也可以"的形式依据。 -/

theorem apply_fwd_rev_comm (d e : Nat) (l : Live) :
    apply (.fwd d) (apply (.rev e) l) = apply (.rev e) (apply (.fwd d) l) := rfl

/-! ## A 域：同一套 D 引理在 a 一侧的实例化

  上一节的 Live 是抽象区间；A 通道的活区间就是 a 域上的闭区间。
  这里把三条主引理按 a 域重新命名落一次，避免下游再手写一遍前提。 -/

/-- A 侧活区间（a 域闭区间 $[lo, hi]$）。 -/
def aLive (lo hi : Nat) : Live := ⟨lo, hi⟩

/-- A 侧：单方向上升扫描，失败只剥下端，故 $a^{*}$ 不会掉出区间（D2 的 A 版）。 -/
theorem a_scan_star_stays (steps : List Step) (lo hi B : Nat)
    (hF : lo + fwdSum steps ≤ B) (hR : B + revSum steps ≤ hi) :
    (run steps (aLive lo hi)).lo ≤ B ∧ B ≤ (run steps (aLive lo hi)).hi :=
  run_mem steps (aLive lo hi) B (by simpa [aLive] using hF) (by simpa [aLive] using hR)

/-- A 侧：区间只朝内收（D1 的 A 版）。 -/
theorem a_scan_lo_mono (steps : List Step) (lo hi : Nat) :
    lo ≤ (run steps (aLive lo hi)).lo := by
  have h := lo_mono steps (aLive lo hi)
  simpa [aLive] using h

/-- A 侧：等步长 $s$ 下 $n\cdot s+1\le W_0$（D3 的 A 版）。 -/
theorem a_scan_steps_bound (steps : List Step) (lo hi B s : Nat)
    (hs : UniStride s steps) (hF : lo + fwdSum steps ≤ B) (hR : B + revSum steps ≤ hi) :
    steps.length * s + 1 ≤ size (aLive lo hi) :=
  failures_bound steps (aLive lo hi) B s hs
    (by simpa [aLive] using hF) (by simpa [aLive] using hR)

/-! ## 公理足迹：17 条逐条打印 -/

#print axioms LaoChenDyn.run_lo
#print axioms LaoChenDyn.run_hi
#print axioms LaoChenDyn.lo_mono
#print axioms LaoChenDyn.hi_mono
#print axioms LaoChenDyn.lo_mono_step
#print axioms LaoChenDyn.hi_mono_step
#print axioms LaoChenDyn.mem_step
#print axioms LaoChenDyn.run_mem
#print axioms LaoChenDyn.not_empty_of_mem
#print axioms LaoChenDyn.sum_eq
#print axioms LaoChenDyn.size_run
#print axioms LaoChenDyn.failures_bound
#print axioms LaoChenDyn.b_anti
#print axioms LaoChenDyn.apply_fwd_rev_comm
#print axioms LaoChenDyn.a_scan_star_stays
#print axioms LaoChenDyn.a_scan_lo_mono
#print axioms LaoChenDyn.a_scan_steps_bound

end LaoChenDyn
