# lean/ —— 可复现的形式化工程

本目录是 `LaoChenOrbit.lean` 的完整构建上下文：`lean-toolchain`（v4.36.0）、`lakefile.toml`、`lake-manifest.json`，以及源码本身（72 条命题 = 64 `theorem` + 8 `lemma`，1,540 行 / 75,073 字节）。

## 构建

```bash
# 1) 取 Mathlib 对齐版本（v4.36.0 / commit fc4f59e5），放在本仓库根目录：
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4 && git checkout v4.36.0

# 2) 回到 lean/ 构建
cd ../lean
lake build          # 预期：Build completed successfully (2088 jobs)
```

`lakefile.toml` 用的是相对路径依赖 `path = "../mathlib4"`，所以 Mathlib 必须放在**仓库根目录**（`mathlib4/`，已被 `.gitignore` 排除），不要塞进 `lean/` 里面。

Mathlib 首次拉取体积约 6.8 GB；若本机已有，直接软链或复制到仓库根即可，无需重新下载。

## 核验公理

```bash
lake env lean --stdin <<'EOF'
import LaoChenOrbit
open LaoChen
#print axioms odd_power_one_step
#print axioms equal_set_classification
EOF
```

每条命题的 `#print axioms` 均应只出现 `propext`、`Classical.choice`、`Quot.sound`；全库 0 个 `sorry`、0 个 `admit`。

## 口径

`native_decide` 共 16 处，全部位于 `example`；定理体内另有 5 处内核 `decide`（`Nat.Prime 5/4/6`、`uMax 25`、`uMax 125`）用于数值收口。分类（`stat_lean.py` 逐块解析）：decide 型 16 / 算术型 40 / 结构型 16。