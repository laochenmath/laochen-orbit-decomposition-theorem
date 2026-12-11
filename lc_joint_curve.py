# -*- coding: utf-8 -*-
"""lc_joint_curve.py —— 联合模数 vs 精确试除次数 曲线图（论文配图，五点版）
数据：T21/T22（3/24/168/1848）、T24（24024）、T25（13 支分解）。
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter

plt.rcParams["font.family"] = ["Microsoft YaHei"]
plt.rcParams["axes.unicode_minus"] = False

BROWN, SIENNA, TAN, SAND, GREY = "#4A3728", "#A0522D", "#C8A165", "#EDE3D4", "#8C8074"

labels = ["模 3", "模 +8", "模 +7", "模 +11", "模 +13"]
X = [3, 24, 168, 1848, 24024]
Y = [13705985, 5148923, 3172297, 1723297, 917137]
MULT = [None, 0.3757, 0.6161, 0.5432, 0.5322]

fig = plt.figure(figsize=(7.0, 3.35), dpi=320)
gs = fig.add_gridspec(1, 2, width_ratios=[1.42, 1.0], wspace=0.30,
                      left=0.085, right=0.985, top=0.83, bottom=0.17)

# ---------------- 左：log-log 主曲线 ----------------
ax = fig.add_subplot(gs[0, 0])
ax.set_facecolor("#FCFAF6")
for sp in ("top", "right"):
    ax.spines[sp].set_visible(False)
for sp in ("left", "bottom"):
    ax.spines[sp].set_color(GREY)
ax.grid(True, which="both", color=SAND, lw=0.7, zorder=0)

ref = [Y[1] / (2 ** i) for i in range(4)]
ax.plot(X[1:], ref, ls=(0, (4, 3)), color=GREY, lw=1.1, zorder=2,
        label="此后每模只乘 1/2 的下包络")

ax.plot(X, Y, "-o", color=SIENNA, lw=2.0, ms=6.2, mfc="white", mew=2.0,
        zorder=4, label="精确试除总次数")
ax.plot(X, Y, "o", color=SIENNA, ms=3.0, zorder=5)

ax.set_xscale("log")
ax.set_yscale("log")
ax.set_xticks(X)
ax.set_xticklabels(labels, fontsize=7.9, color=BROWN)
ax.set_xlim(2.0, 42000)
ax.set_ylim(3.0e5, 3.2e7)
ax.set_ylabel("精确试除总次数", fontsize=8.6, color=BROWN)
ax.set_xlabel("联合模数（互素模数之积）", fontsize=8.6, color=BROWN)


def fmt(v, p):
    if v >= 1e6:
        return "%gM" % (v / 1e6)
    if v >= 1e3:
        return "%gk" % (v / 1e3)
    return "%g" % v


ax.yaxis.set_major_formatter(FuncFormatter(fmt))
ax.tick_params(colors=GREY, labelsize=7.6)

cfg = [(8, 12, "left"), (-7, -28, "left"), (-3, 28, "center"),
       (-6, 30, "right"), (-8, 30, "right")]
for i, (x, y) in enumerate(zip(X, Y)):
    txt = "{:,}".format(y)
    if MULT[i] is not None:
        txt += "\n×%.3f" % MULT[i]
    ax.annotate(txt, (x, y), textcoords="offset points", xytext=cfg[i][:2],
                fontsize=7.2, color=BROWN, ha=cfg[i][2], va="center",
                linespacing=1.32)

ax.legend(loc="upper right", fontsize=6.9, frameon=True, facecolor="white",
          edgecolor=SAND, framealpha=0.95)
ax.set_title("(a) 联合模数 → 精确试除次数（双对数）", fontsize=8.8, color=BROWN,
             pad=6, loc="left")

# ---------------- 右：逐级乘数 ----------------
ax2 = fig.add_subplot(gs[0, 1])
ax2.set_facecolor("#FCFAF6")
for sp in ("top", "right"):
    ax2.spines[sp].set_visible(False)
for sp in ("left", "bottom"):
    ax2.spines[sp].set_color(GREY)
ax2.grid(True, axis="y", color=SAND, lw=0.7, zorder=0)

names = ["+8\n2 幂", "+7", "+11", "+13"]
vals = MULT[1:]
colors = [TAN, SIENNA, SIENNA, SIENNA]
bars = ax2.bar(names, vals, color=colors, width=0.62, zorder=3,
               edgecolor="white", lw=0.8)
ax2.axhline(0.5, color=GREY, ls=(0, (4, 3)), lw=1.1, zorder=4)
ax2.axhline(1.0, color=GREY, lw=0.6, zorder=2)

for b, v in zip(bars, vals):
    ax2.text(b.get_x() + b.get_width() / 2, v + 0.02, "%.3f" % v,
             ha="center", va="bottom", fontsize=7.0, color=BROWN)

ax2.set_ylim(0, 1.10)
ax2.set_yticks([0, 0.375, 0.5, 0.75, 1.0])
ax2.set_yticklabels(["0", "3/8", "1/2", "3/4", "1"], fontsize=7.6, color=GREY)
ax2.tick_params(axis="x", labelsize=7.4, colors=BROWN)
ax2.set_ylabel("相对上一级的乘数", fontsize=8.4, color=BROWN)
ax2.set_title("(b) 每加一个模数的增益", fontsize=8.8, color=BROWN, pad=6, loc="left")

fig.text(0.085, 0.935,
         "23742 个 6k±1 型合数（5~10⁵）：模 8 是拐点（3/8），此后四个素数模只值 0.616 / 0.543 / 0.532，单调压向 1/2",
         fontsize=7.7, color=BROWN, ha="left", va="center")

fig.savefig("lc_joint_curve.png", dpi=320, facecolor="white")
print("saved lc_joint_curve.png (5 points)")
print("乘数：", ["%.4f" % v for v in vals])