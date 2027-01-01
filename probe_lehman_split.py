# -*- coding: utf-8 -*-
"""
probe_lehman_split.py -- 标签器升级：把 k 也拆成素因子，枚举 {2,2} ∪ Fact(k) ∪ {p,q} 的全部二分组。
靶子：c=45, k=172=4*43。打印所有分配（含 gap、d、W、是否 d<=W），不给族起名。
"""
import sys
from math import isqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def factor(n):
    f = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            f.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f.append(n)
    return f


def allocs(k, p, q):
    """枚举 {2,2} ∪ Fact(k) ∪ {p,q} 的所有二分组（p、q 各自可独立入组）。"""
    items = [("2a", 2), ("2b", 2)] + [("k%d" % i, f) for i, f in enumerate(factor(k), 1)] + [("p", p), ("q", q)]
    n = len(items)
    res = []
    for mask in range(1 << n):
        u = 1
        lu = []
        for i in range(n):
            if mask >> i & 1:
                u *= items[i][1]
                lu.append(items[i][0])
        v = 1
        lv = []
        for i in range(n):
            if not (mask >> i & 1):
                v *= items[i][1]
                lv.append(items[i][0])
        if u > v:
            continue
        res.append((u, v, "*".join(lu) or "1", "*".join(lv) or "1"))
    return res


def classify(lu, lv):
    """只按结构分类，不给族起名。"""
    s = set((lu + "|" + lv).replace("*", "|").split("|"))
    has_p_l, has_q_l = "p" in s and lu.count("p") > 0, False
    left = lu.split("|") if lu else []
    right = lv.split("|") if lv else []
    lp = "p" in left
    lq = "q" in left
    rp = "p" in right
    rq = "q" in right
    if lp and rq:
        return "p·q 交叉（p 左 q 右）"
    if lq and rp:
        return "p·q 交叉（q 左 p 右）"
    return "同侧"


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    Nbase = 10 ** 13
    n13 = L.icbrt(Nbase)
    w("=" * 108)
    w("probe_lehman_split.py  靶子 c=45 (p≈%d)：k 拆因子后的全部分配" % int(45 * n13))
    w("=" * 108)

    # 复现之前 c=45 的实例：p = prime_near(45*n13*(1+0.004*i)), q = prime_near(N/p*(1+0.01*i))
    printed = 0
    for i in range(1, 30):
        p = L.prime_near(int(45 * n13 * (1.0 + 0.004 * i)))
        q = L.prime_near(int(Nbase / p * (1.0 + 0.01 * i)))
        N = p * q
        if p <= L.icbrt(N) or p > isqrt(N) or q < p:
            continue
        # 用 k 窗跑一遍拿命中 k
        n13N = L.icbrt(N)
        hit = None
        for k in range(1, n13N + 1):
            m = 4 * k * N
            a0 = isqrt(m)
            if a0 * a0 < m:
                a0 += 1
            wd = n13N // (2 * k) + 1
            for dd in range(0, wd + 1):
                a = a0 + dd
                b2 = a * a - m
                if b2 < 0:
                    continue
                b = isqrt(b2)
                if b * b == b2:
                    g = gcd(a + b, N)
                    if 1 < g < N:
                        hit = (k, dd, wd, a, b)
                        break
                    g = gcd(a - b, N)
                    if 1 < g < N:
                        hit = (k, dd, wd, a, b)
                        break
            if hit:
                break
        if not hit:
            continue
        k, dd, wd, a, b = hit
        if k == 43 or k == 172 or k == 86 or k == 4:
            printed += 1
            m = 4 * k * N
            a0 = isqrt(m)
            if a0 * a0 < m:
                a0 += 1
            w1 = n13N // k + 1
            w("")
            w("实例 #%d  p=%d  q=%d  k_hit=%d  命中 d=%d（W(1/2 常数)=%d, W(1 常数)=%d）"
              % (printed, p, q, k, dd, wd, w1))
            w("  实测 (u,v) = (%d, %d)   uv==4kN: %s   Factor(k)=%s"
              % (a - b, a + b, (a - b) * (a + b) == m, factor(k)))
            w("  %-26s %-26s %-14s %-8s %-8s %-8s" % ("左组", "右组", "结构", "gap", "d", "d<=W?"))

            al = allocs(k, p, q)
            # 只列出与实测匹配的那条 + gap 最小的前 6 条
            u_real, v_real = a - b, a + b
            rows = []
            for u, v, lu, lv in al:
                gap = v - u
                aa = (u + v) // 2 if (u + v) % 2 == 0 else None
                dd2 = (aa - a0) if aa is not None else None
                rows.append((gap, u, v, lu, lv, dd2))
            rows.sort()
            for gap, u, v, lu, lv, dd2 in rows[:8]:
                tag = "★实测" if (u == u_real and v == v_real) else ""
                w("  %-26s %-26s %-14s %-8d %-8s %-8s %s" %
                  (lu, lv, classify(lu, lv), gap,
                   str(dd2) if dd2 is not None else "-",
                   ("Y" if (dd2 is not None and dd2 <= w1) else "n"), tag))
        if printed >= 3:
            break

    w("\n说明：只列 gap 最小的前 8 条分配；★ 标的是实际命中的那条；d<=W? 用取用版 W=ceil(N^(1/3)/k)。")
    txt = "\n".join(out)
    print("")
    with open("probe_lehman_split_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
