# -*- coding: utf-8 -*-
"""
probe_lehman_exact.py -- 舍入误差记账 + 命中身份判定
恒等式（仅当命中落在"靶式" a = k*p + q 时成立）：
    d = (sqrt(k*p) - sqrt(q))^2 - theta,  theta = ceil(2*sqrt(k*N)) - 2*sqrt(k*N) in [0,1)
故 d = floor( (sqrt(kp)-sqrt(q))^2 ) 的上整数式：
    d_target = (k*p + q) - ceil(sqrt(4*k*N))
逐例判定：实测命中 (k_hit,d_hit) 是否等于 (k_bal,d_target)。
"""
import sys
from math import isqrt, gcd, sqrt

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def exact_hit(N):
    """返回首个命中 (k, d, u, v)。"""
    n13 = L.icbrt(N)
    for pp in L.PRIMES:
        if pp > n13:
            break
        if N % pp == 0:
            return None
    for k in range(1, n13 + 1):
        m = 4 * k * N
        a0 = isqrt(m)
        if a0 * a0 < m:
            a0 += 1
        W = n13 // k + 1
        for dd in range(0, W + 1):
            a = a0 + dd
            b2 = a * a - m
            if b2 < 0:
                continue
            b = isqrt(b2)
            if b * b == b2:
                for g in (gcd(a + b, N), gcd(a - b, N)):
                    if 1 < g < N:
                        return k, dd, a - b, a + b
    return None


def d_target(k, p, q):
    """靶式：a = k*p + q。返回 (d 的理论整数位置, D 实数, theta)。"""
    A = k * p + q
    m = 4 * k * p * q
    x0 = sqrt(m)
    a0 = isqrt(m)
    if a0 * a0 < m:
        a0 += 1
    D = A - x0
    theta = a0 - x0
    return A - a0, D, theta


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 118)
    w("probe_lehman_exact.py  舍入误差记账 + 靶式命中身份判定")
    w("恒等式 d = (sqrt(kp)-sqrt(q))^2 - theta, 0 <= theta < 1")
    w("=" * 118)

    stat = []
    for Nbase in (10 ** 9, 10 ** 11):
        n13 = L.icbrt(Nbase)
        w("\n[N≈%d, N^(1/3)=%d]" % (Nbase, n13))
        w("%-5s %-9s %-7s %-8s %-9s %-9s %-8s %-6s %-8s %-6s" %
          ("c", "p", "k_bal", "d_target", "W(k_bal)", "W/dtgt", "k_hit", "d_hit", "身份", "W/d"))
        for c in (1.5, 2.0, 2.5, 3.0, 5.0, 8.0, 12.0, 16.0, 20.0, 32.0):
            got = 0
            i = 0
            while got < 5 and i < 400:
                i += 1
                p = L.prime_near(int(c * n13 * (1.0 + 0.004 * i)))
                q = L.prime_near(int(Nbase / p))
                N = p * q
                if p <= L.icbrt(N) or p > isqrt(N) or q < p:
                    continue
                got += 1
                kbal = max(1, round(q / p))
                dt, D, th = d_target(kbal, p, q)
                W = n13 // kbal + 1
                hit = exact_hit(N)
                if hit is None:
                    w("%-5.1f %-9d %-7d %-8d %-9d %-8s %-6s %-8s %-6s %-6s" %
                      (c, p, kbal, dt, W, "%.2f" % (W / max(1, dt)), "-", "-", "MISS", "-"))
                    stat.append((c, None, None, None))
                    continue
                kh, dh, u, v = hit
                Wh = n13 // max(1, kh) + 1
                if kh == kbal and dh == dt:
                    tag = "靶式"
                elif kh == kbal:
                    tag = "同k偏d"
                else:
                    tag = "异k"
                w("%-5.1f %-9d %-7d %-8d %-9d %-8.2f %-6d %-8d %-6s %-6.2f" %
                  (c, p, kbal, dt, W, W / max(1, dt), kh, dh, tag, Wh / max(1, dh)))
                stat.append((c, tag, W / max(1, dt), Wh / max(1, dh)))

    w("\n" + "=" * 118)
    w("汇总：按 c 统计身份与比值")
    w("%-6s %-6s %-8s %-10s %-10s %-10s" % ("c", "例数", "靶式数", "min W/dtgt", "min W/dhit", "min(d/D)"))
    cs = sorted(set(s[0] for s in stat))
    for c in cs:
        rows = [s for s in stat if s[0] == c]
        n = len(rows)
        nt = sum(1 for s in rows if s[1] == "靶式")
        rt = [s[2] for s in rows if s[2] is not None]
        rh = [s[3] for s in rows if s[3] is not None]
        w("%-6.1f %-6d %-8d %-10.2f %-10.2f %-10s" %
          (c, n, nt, min(rt) if rt else -1, min(rh) if rh else -1, "-"))

    txt = "\n".join(out)
    print("")
    with open("probe_lehman_exact_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
