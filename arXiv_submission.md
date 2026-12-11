# arXiv 投稿材料（v1.0.0）

## 标题

```
The Orbit Decomposition Theorem for a Mod-3 Power Residue Test:
Decidability Criterion, Exact Scan Cost, and Machine-Checked Proofs
```

中文标题：老陈模幂轨道分解定理：判定判据、精确扫描代价与机器验证

## 摘要（英文，直接粘贴）

We study the following criterion. Let $N>3$ be odd with $\gcd(N,6)=1$, and let
$B(N)=\{b\in\mathbb{N}:\ b^{2}\equiv N-1 \pmod 3\}$. Then $N$ is composite if and only if
there exist $b\in B(N)$ and $a>b$ with $a^{2}=N+b^{2}$ and $a-b>1$.

We give four results. (i) A corrected statement: the original case-split definition in the
source manuscript omits $b=0$ when $\varepsilon=+1$, which misclassifies all $N=p^{2}$ with
$p\ge 5$ as prime; 63 counterexamples occur below $10^{5}$, the smallest being $25$. Replacing
the case split by the single congruence above removes the defect, and we verify zero
misclassifications on the full range. (ii) An exact cost formula: writing
$\sigma(N)=(N/u^{*}-u^{*})/2$ with $u^{*}$ the largest divisor $\le\sqrt N$, the scan length is
$\sigma$, and $10\sigma(N)\le N-25$ for every composite $N$ in the class, with equality if and
only if $u^{*}(N)=5$ — a complete characterisation that explains the previously puzzling case
$125=5^{3}$. (iii) A complexity classification: the worst case is $\Theta(N)$, attained on the
infinite family $N=5p$, while the balanced branch satisfies $v-u\le 3u$, giving
$\sigma\le 3\sqrt N/2$; we stress that the criterion is dominated by trial division in the worst
case and is slower than the $O(N^{1/3})$ methods of Lehman and Hart by a factor $N^{2/3}$.
(iv) A modulus extension: for the orbit sets $B_{m}(N)=\{b \bmod m:\ \exists a,\ a^{2}\equiv
N+b^{2} \pmod m\}$ we prove that no admissible $b$ is ever lost, that
$|B_{m_{1}m_{2}}(N)|=|B_{m_{1}}(N)|\cdot|B_{m_{2}}(N)|$ for coprime $m_{1},m_{2}$, and that the
average density over odd prime moduli is exactly $1/2$ — so prime moduli change the channel
partition but not the pruning volume; the joint-modulus curve has its knee at $m=8$.
We also prove a small odd-power lemma: for odd $p$ and $k\ge1$,
$p^{2k+1}=A^{2}-B^{2}$ with $A=(p^{2k}+p)/2$, $B=(p^{2k}-p)/2$, i.e. every odd power of an odd
number is a difference of squares in one step — while we stress that this step is in general
*not* the first hit of the scan (for $k\ge2$ it is the least balanced factor pair), and the
converse direction is left open.

All 72 propositions (64 theorems, 8 lemmas) are formalised in Lean 4 with Mathlib; the build
completes with 2088 jobs and every proposition depends only on `propext`, `Classical.choice`
and `Quot.sound`. A companion numerical layer (T1–T34, Python) re-verifies every quantitative
claim on a fixed sample of 23,742 composites. We also give an explicit comparison with Fermat
factorisation, Lehman's method, Hart's one-line method, the wheel sieve, and CFRAC/QS.

## 分类

- primary: `math.NT`（Number Theory）
- cross-list: `cs.LO`（Logic in Computer Science — 形式化验证）, `cs.DS`（可选）

## 关键词

modular power orbit; Fermat factorisation; wheel sieve; exact scan cost; complexity class;
Lean 4; Mathlib; machine-checked proof

## 提交清单

1. `老陈模幂轨道定理_形式化证明.pdf` → 主 PDF（32 页）。若要用 LaTeX 源，§9 的 ①–⑪ 块可直接粘进 `.tex`。
2. `LaoChenOrbit_mathlib.lean` → 作为 ancillary file 上传（1,540 行 / 75,073 字节）。
3. 建议同时上传 `lc_*_output.txt` 中的关键几份（T21–T30），便于审稿人比对。

## 注意事项

- arXiv 首次提交 `math.NT` 可能需要 endorsement，提前找一位有提交权限的人。
- 摘要里已写明"worst case $\Theta(N)$，慢于 Lehman/Hart"，这是主动划界，不要删——删了反而给审稿人留了攻击面。
- 若审稿意见要求把 §8.8 的比较表扩成相关工作一节，文献页码须逐条核对原文（当前来自模型知识，未联网核实）。