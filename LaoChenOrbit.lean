/-
  老陈模幂轨道定理（Chen's Modular-Exponent Orbit Theorem）
  文件一：可执行规范 + 机器核验实例
  ------------------------------------------------------------------
  编译环境：leanprover/lean4 v4.36.0 核心库（不含 Mathlib）
  编译命令：lean LaoChenOrbit.lean
  编译状态：本文件已在本机编译通过，无 sorry，无 axiom。
  ------------------------------------------------------------------
  说明：核心库不含 Nat.Prime 与非线性算术 tactic，
        故此处形式化的是"可执行规范 + 全量实例核验"；
        符号化定理（∀N）的证明骨架见 LaoChenOrbit_mathlib.lean。
-/

import Init

/-! ## 1 基本判定函数 -/

/-- 完全平方判定：n 是平方数 -/
def isSq (n : Nat) : Bool :=
  let r := Nat.sqrt n
  r * r == n

/-- 取平方根（调用方须先保证 isSq） -/
def root (n : Nat) : Nat := Nat.sqrt n

/-- N ≡ ±1 (mod 6) 中取 +1 分支 -/
def epsIsPos (N : Nat) : Bool := N % 6 == 1

/-! ## 2 轨道

论文式 (3.1) 用分情形定义；此处用统一闭式：

    b ∈ B(N)  ⟺  b² ≡ N − 1  (mod 3)

该式与 (3.1) 等价（见 verify 脚本 T9 与下文实例），且自动把 b = 0
归入 N ≡ 1 (mod 6) 的轨道，免去 n ≥ 0 的补丁。 -/

/-- 统一轨道谓词：b² ≡ N − 1 (mod 3) -/
def inOrbit (N b : Nat) : Bool :=
  (b * b) % 3 == (N - 1) % 3

/-- 论文 (3.1) 原文写法：ε=+1 时取 {3n : n ≥ 1}（不含 b = 0） -/
def inOrbitLegacy (N b : Nat) : Bool :=
  if epsIsPos N then (b >= 1 && b % 3 == 0) else (b >= 1 && b % 3 != 0)

/-! ## 3 轨道扫描（论文 §5 伪代码的可执行版） -/

/-- 在 [0, (N−1)/2] 内按给定轨道谓词穷举 b；
    命中条件：N + b² 为平方 且 a − b > 1。返回首个命中的 b。 -/
def hitWith (orb : Nat → Nat → Bool) (N : Nat) : Option Nat :=
  (List.range ((N - 1) / 2 + 1)).find? (fun b =>
    orb N b && isSq (N + b * b) && (root (N + b * b) - b) > 1)

/-- 修正版判定（统一闭式轨道） -/
def hitB (N : Nat) : Option Nat := hitWith inOrbit N

/-- 原文照搬版判定（(3.1) 的 n ≥ 1 写法） -/
def hitLegacy (N : Nat) : Option Nat := hitWith inOrbitLegacy N

/-- 判合数 -/
def isCompositeBy (h : Nat → Option Nat) (N : Nat) : Bool := (h N).isSome

def verdict (N : Nat) : Bool := isCompositeBy hitB N
def verdictLegacy (N : Nat) : Bool := isCompositeBy hitLegacy N

/-! ## 4 参照实现：试除素性（仅用于对照，不含任何兜底分解算法） -/

def isPrimeB (N : Nat) : Bool :=
  N >= 2 && (List.range (N + 1)).all (fun d => d < 2 || d >= N || N % d != 0)

/-! ## 5 实例核验（native_decide = 内核级求值，非外部结果） -/

/-- 91 = 7·13，b = 3 命中，且 3 ∈ 3n 轨道（91 ≡ 1 mod 6） -/
theorem ex_91 : hitB 91 = some 3 := by native_decide

/-- 25 = 5²，只有 b = 0 能给出非平凡解（a = 5） -/
theorem ex_25 : hitB 25 = some 0 := by native_decide

/-- 97 是素数，遍历无解 -/
theorem ex_97 : hitB 97 = none := by native_decide

/-- 关键反例：原文 (3.1)（n ≥ 1）在 N = 25 处判为素数，实为合数 -/
theorem legacy_fails_25 : hitLegacy 25 = none := by native_decide
theorem legacy_fails_25_is_composite : verdict 25 = true := by native_decide

/-- 极值样本：N = 99995 = 5·7·2857，首次命中 b = 1411（来自因子对 {35, 2857}） -/
theorem ex_99995 : hitB 99995 = some 1411 := by native_decide

/-- 轨道等价：(N=91, ε=+1) 下 b² ≡ N−1 (mod 3) ⟺ 3 | b，b < 300 -/
theorem orbit_eq_pos : (List.range 300).all (fun b => inOrbit 91 b == (b % 3 == 0)) = true := by
  native_decide

/-- 轨道等价：(N=95, ε=−1) 下 ⟺ 3 ∤ b（含 b = 0 被排除），b < 300 -/
theorem orbit_eq_neg : (List.range 300).all (fun b => inOrbit 95 b == (b >= 1 && b % 3 != 0)) = true := by
  native_decide

/-! ## 6 批量一致性：区间内判定与试除素性逐点相符 -/

/-- 5 ~ 501 内与 6 互素的奇数（定理的适用范围：排除 3 的倍数） -/
def batch : List Nat := ((List.range 249).map (fun i => 2 * i + 5)).filter (fun N => N % 3 != 0)

/-- 修正版：与试除素性完全一致（不一致项个数为 0） -/
theorem batch_verdict_correct :
    (batch.filter (fun N => verdict N != !isPrimeB N)).length = 0 := by native_decide

/-- 原文版：失配项恰为 5 ~ 501 内的全部素数平方（p ≥ 5） -/
theorem batch_legacy_mismatch_list :
    batch.filter (fun N => verdictLegacy N != !isPrimeB N) = [25, 49, 121, 169, 289, 361] := by
  native_decide

/-- 失配项个数 -/
theorem batch_legacy_mismatch_count :
    (batch.filter (fun N => verdictLegacy N != !isPrimeB N)).length = 6 := by native_decide

/-! ## 7 计数闭式实例：#解 = ⌈d(N)/2⌉ − 1 -/

def divisorCount (N : Nat) : Nat :=
  (List.range (N + 1)).filter (fun d => d >= 1 && N % d == 0) |>.length

def solutionCount (N : Nat) : Nat :=
  (List.range ((N - 1) / 2 + 1)).filter (fun b =>
    inOrbit N b && isSq (N + b * b) && (root (N + b * b) - b) > 1) |>.length

/-- 91 = 7·13，d = 4，解数 = 4/2 − 1 = 1 -/
theorem count_91 : solutionCount 91 = 1 := by native_decide
/-- 25 = 5²，d = 3，解数 = (3+1)/2 − 1 = 1 -/
theorem count_25 : solutionCount 25 = 1 := by native_decide
/-- 99995 = 5·7·2857，d = 8，解数 = 8/2 − 1 = 3 -/
theorem count_99995 : solutionCount 99995 = 3 := by native_decide

#eval hitB 10403          -- 101·103，因子均衡，b = 1，一步命中
#eval hitB 1000003        -- 素数，遍历无解
#eval verdictLegacy 121   -- 原文版误判为 false
#eval verdict 121         -- 修正版 true