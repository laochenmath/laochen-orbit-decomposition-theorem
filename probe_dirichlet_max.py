# -*- coding: utf-8 -*-
"""
probe_dirichlet_max.py -- 极值构造核验：让 min_{k<=c} ||k*q/p|| 尽量大

反向上轮的对抗批：上一批让 q/p 贴半整数，结果 ||2a||≈0（最好情形）。
真正能把 d/W 顶高的是 min_k ||k a|| 尽可能大的那批 p —— 即丢番图坏逼近型
（alpha 的连分数部分商全为 1，黄金比 (sqrt5-1)/2 = 0.6180... 是标准极值）。

三个族：
  Family G1: p 素数贴 c*n，frac(q/p) 取 0.618 黄金比邻域
  Family G2: p 精确取 Fibonacci 数 F_j，r = F_{j-1}（精确黄金型，非素数也照测，
             因为 d<=W 是纯算术命题，与 p 素性无关）
  Family H : frac(q/p) ≈ 1/(c+1)，此时 min_k||k a|| 恰在 k=1 取到 1/(c+1)

每组同时记录 c*min||k a|| —— 鸽笼给的是 <= 1，这个量贴着 1 就说明鸽笼常数吃满。
判据全精确整数式。p = c*n 口径，n = icbrt(N)。
"""
import sys
from math import isqrt

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def fibs_upto(x):
    a, b, out = 1, 1, []
    while a <= x:
        out.append(a)
        a, b = b, a + b
    return out


PHI = 0.6180339887498949


def witness(N, p, q, cnum):
    """cnum = 允许的 k_a 上限（整数）。返回 (ka, kb, d, W, k, d/W, cnum*min||k a||)。"""
    n = L.icbrt(N)
    alpha = q % p
    best_k, best_m = None, None
    for k in range(1, cnum + 1):
        m = (k * alpha) % p
        r = min(m, p - m)
        if best_m is None or r < best_m:
            best_m, best_k = r, k
    ka = best_k
    kb = max(1, round(ka * q / p))
    k = ka * kb
    A = ka * q + kb * p
    m4 = 4 * k * N
    a0 = isqrt(m4)
    if a0 * a0 < m4:
        a0 += 1
    dd = A - a0
    W = n // k + 1 if k <= n else 0
    return ka, kb, dd, W, k, (dd / W if W > 0 else float("inf")), cnum * best_m / p


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 116)
    w("probe_dirichlet_max.py  极值构造：min_{k<=c}||k*q/p|| 取最大（黄金型坏逼近 p）")
    w("=" * 116)

    worst_all = 0.0
    closest = 0.0  # c*min||k a|| 的最大值，鸽笼给 <= 1
    for fam in ("G1(素数p,黄金邻域)", "G2(精确Fibonacci)", "H(a≈1/(c+1))"):
        w("\n[%s]" % fam)
        w("%-5s %-8s %-10s %-6s %-10s %-8s %-10s %-8s %-7s %-7s" %
          ("c", "N", "p", "ka*", "kb*", "k", "d", "W", "d/W", "c*min"))
        for Nbase in (10 ** 9, 10 ** 11, 10 ** 13, 10 ** 15):
            n = L.icbrt(Nbase)
            cmax = isqrt(Nbase) // n
            for c in (1, 2, 4, 8, 16, 32, 64, 128, 280):
                if c > cmax:
                    continue
                pt = c * n
                if fam.startswith("G2"):
                    f = fibs_upto(pt)
                    if len(f) < 3:
                        continue
                    p = f[-1]
                    r = f[-2] % p
                else:
                    p = L.prime_near(pt)
                    r = round((PHI if fam.startswith("G1") else 1.0 / (c + 1)) * p)
                if p < 2 or r < 1:
                    continue
                cn = p // n
                if cn < 1:
                    cn = 1
                m = (n ** 3) // (p * p)  # q/p ≈ m + r/p，q ≈ n^3/p = N/p
                q = m * p + r
                if q <= p:
                    continue
                if not fam.startswith("G2"):
                    q = L.prime_near(q)
                    if q <= p:
                        continue
                res = witness(p * q, p, q, cn)
                ka, kb, dd, W, k, ratio, close = res
                if W == 0:
                    w("%-5d 1e%-2d %-10d %-6d %-10d %-8d %-10d %-8d (k>n 跳过)" %
                      (cn, len(str(Nbase)) - 1, p, ka, kb, k, dd, W))
                    continue
                worst_all = max(worst_all, ratio)
                closest = max(closest, close)
                w("%-5d 1e%-2d %-10d %-6d %-10d %-8d %-10d %-8d %-7.3f %-7.3f" %
                  (cn, len(str(Nbase)) - 1, p, ka, kb, k, dd, W, ratio, close))

    w("\n全局最大 d/W        = %.3f  ⇒ %s" %
      (worst_all, "全部 d<=W（极值构造下仍有余量）" if worst_all < 1 else "触界/反例"))
    w("最大 c*min||k a||   = %.3f  ⇒ %s" %
      (closest, "未吃满鸽笼常数 1（安全因子 >= %.2f）" % (1.0 / closest if closest else 99)))

    txt = "\n".join(out)
    print("")
    with open("probe_dirichlet_max_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
