/-
  老陈模幂轨道分解 —— 台账读取器

  本模块与定理库严格隔离：它只 `import Framework` 取用类型
  (`Fingerprint` / `Channel`)，不向定理库回吐任何声明，
  因此台账代码出任何问题都不会污染 17+5 条硬定理的证明链。

  CSV 列序（15 列，首行为表头，读取时跳过）。
  列名沿用 `m6..m48`，与 Lean 字段 `Fingerprint.mod6..mod48` 一一对应；
  列名里的 `m` 指"这一列是模 N 的分量"，不代表 N 是六模的底（六模的底是 144）：
    0 m6   1 m8   2 m12  3 m24  4 m36  5 m48
    6 samples  7 minA  8 minB  9 ratioA  10 ratioB
    11 channel("A"/"B")  12 square(1/0)  13 hits  14 misses
-/
import Framework

namespace LaoChen.Ledger

open LaoChen.Charter

/-- 台账一行：一条六模指纹 + 该格样本统计 + 该格的轨道归类。 -/
structure Row where
  fp : Fingerprint
  samples : ℕ
  minA : ℕ
  minB : ℕ
  ratioA : ℚ
  ratioB : ℚ
  channel : Channel
  square : Bool
  hits : ℕ
  misses : ℕ
  deriving Repr

/-! ### 字段解析 -/

/-- 空白判定（只认 ASCII 空白，避免依赖版本相关的 `String.trim`）。 -/
def isBlank (c : Char) : Bool := c = ' ' || c = '\t' || c = '\r' || c = '\n'

/-- 去首部空白。 -/
def dropBlank : List Char → List Char
  | [] => []
  | c :: cs => if isBlank c then dropBlank cs else c :: cs

/-- 去首尾空白。 -/
def trim (s : String) : String :=
  let cs := dropBlank s.toList
  String.ofList (dropBlank cs.reverse).reverse

/-- 自然数字段。 -/
def parseNat (s : String) : Except String ℕ :=
  match (trim s).toNat? with
  | some n => .ok n
  | none => .error s!"不是自然数: 「{s}」"

/-- 有理数字段，接受 `3`、`1/3`、`0/1` 三种写法。拒绝分母为零。 -/
def parseRat (s : String) : Except String ℚ :=
  let t := trim s
  match t.splitOn "/" with
  | [a, b] =>
      match (trim a).toNat?, (trim b).toNat? with
      | some x, some y =>
          if y = 0 then .error s!"分母为零: 「{s}」"
          else .ok ((x : ℚ) / (y : ℚ))
      | _, _ => .error s!"不是分数: 「{s}」"
  | [a] =>
      match (trim a).toNat? with
      | some x => .ok (x : ℚ)
      | none => .error s!"不是数: 「{s}」"
  | _ => .error s!"不是分数: 「{s}」"

/-- 组标记字段，只接受 A/B。 -/
def parseChannel (s : String) : Except String Channel :=
  match trim s with
  | "A" => .ok .A
  | "B" => .ok .B
  | _ => .error s!"组标记只接受 A/B: 「{s}」"

/-- 布尔字段，接受 1/0、true/false、Y/N。 -/
def parseBool (s : String) : Except String Bool :=
  match trim s with
  | "1" | "true" | "Y" => .ok true
  | "0" | "false" | "N" => .ok false
  | _ => .error s!"布尔字段只接受 1/0/true/false/Y/N: 「{s}」"

/-! ### 行与整表解析 -/

/-- 解析一行。字段数不符直接报错并给出实得数目。 -/
def parseRow (line : String) : Except String Row := do
  let f := (line.splitOn ",").toArray
  if f.size != 15 then
    throw s!"字段数应为 15，实得 {f.size}"
  let m6 ← parseNat (f[0]!)
  let m8 ← parseNat (f[1]!)
  let m12 ← parseNat (f[2]!)
  let m24 ← parseNat (f[3]!)
  let m36 ← parseNat (f[4]!)
  let m48 ← parseNat (f[5]!)
  let samples ← parseNat (f[6]!)
  let minA ← parseNat (f[7]!)
  let minB ← parseNat (f[8]!)
  let ratioA ← parseRat (f[9]!)
  let ratioB ← parseRat (f[10]!)
  let channel ← parseChannel (f[11]!)
  let square ← parseBool (f[12]!)
  let hits ← parseNat (f[13]!)
  let misses ← parseNat (f[14]!)
  return {
    fp := ⟨m6, m8, m12, m24, m36, m48⟩
    samples := samples
    minA := minA
    minB := minB
    ratioA := ratioA
    ratioB := ratioB
    channel := channel
    square := square
    hits := hits
    misses := misses }

/-- 解析整表。首行视为表头跳过，空行忽略（严格模式：任一行坏则整表失败）。 -/
def parseCsv (text : String) : Except String (List Row) := do
  let lines := (text.splitOn "\n").map trim |>.filter (fun l => l ≠ "")
  let body := lines.drop 1
  body.mapM parseRow

/-- 宽松模式：坏行只记录不改判，返回 (好行, 坏行清单)。真实台账用这个。 -/
def parseCsvLenient (text : String) : List Row × List (ℕ × String) :=
  let lines := (text.splitOn "\n").map trim |>.filter (fun l => l ≠ "")
  let body := lines.drop 1
  let rec go : List String → ℕ → List Row → List (ℕ × String) → List Row × List (ℕ × String)
    | [], _, good, bad => (good.reverse, bad.reverse)
    | l :: ls, i, good, bad =>
        match parseRow l with
        | .ok r => go ls (i + 1) (r :: good) bad
        | .error e => go ls (i + 1) good ((i, e) :: bad)
  go body 2 [] []

/-! ### 表级不变式（可计算校验，非定理） -/

/-- 一行自洽：hits + misses 必须等于 samples。 -/
def selfConsistent (r : Row) : Bool := r.hits + r.misses == r.samples

/-- 一行与真实 N 的指纹是否吻合。 -/
def matchesN (N : ℕ) (r : Row) : Bool := fingerprint N == r.fp

/-- 全表校验，返回所有不合格行的序号与原因。 -/
def audit (rows : List Row) : List (ℕ × String) :=
  let rec go : List Row → ℕ → List (ℕ × String)
    | [], _ => []
    | r :: rs, i =>
        let here :=
          (if selfConsistent r then [] else [(i, "hits+misses ≠ samples")])
        here ++ go rs (i + 1)
  go rows 0

/-- 指纹直方图：144 类上限的实测分布。 -/
def histogram (rows : List Row) : List (Fingerprint × ℕ) :=
  rows.foldl (fun acc r =>
    match acc.find? (fun p => p.1 == r.fp) with
    | some _ => acc.map (fun p => if p.1 == r.fp then (p.1, p.2 + 1) else p)
    | none => acc ++ [(r.fp, 1)]) []

/-- 抽样自测：一条合法行、一条分母为零、一条字段数不足。 -/
def demo : String :=
  "m6,m8,m12,m24,m36,m48,samples,minA,minB,ratioA,ratioB,channel,square,hits,misses\n" ++
  "5,5,5,5,5,5,1200,3,1,3/2,1/2,B,0,900,300\n" ++
  "1,1,1,1,1,1,40,2,1,2/0,1/2,A,1,40,0\n" ++
  "1,1,1"

#eval match parseRow "5,5,5,5,5,5,1200,3,1,3/2,1/2,B,0,900,300" with
  | .ok r => repr r
  | .error e => e

#eval match parseRow "1,1,1,1,1,1,40,2,1,2/0,1/2,A,1,40,0" with
  | .ok r => repr r
  | .error e => e

#eval match parseRow "1,1,1" with
  | .ok r => repr r
  | .error e => e

#eval match parseCsv demo with
  | .ok rows => s!"行数 {rows.length}，审计 {repr (audit rows)}"
  | .error e => e

/-- 全合法两行，用于验证宽松模式不误伤。 -/
def demoOk : String :=
  "m6,m8,m12,m24,m36,m48,samples,minA,minB,ratioA,ratioB,channel,square,hits,misses\n" ++
  "1,1,1,1,1,1,800,4,2,2/1,1/1,B,1,800,0\n" ++
  "5,5,5,5,5,5,1200,3,1,3/2,1/2,A,0,900,300\n"

#eval let (good, bad) := parseCsvLenient demo
      s!"好行 {good.length}，坏行 {bad.length}：{repr bad}"

#eval let (good, bad) := parseCsvLenient demoOk
      s!"好行 {good.length}，坏行 {bad.length}，自洽失败 {repr (audit good)}"

#eval repr (histogram (parseCsvLenient demoOk).1)

end LaoChen.Ledger



