# -*- coding: utf-8 -*-
"""
probe_equidist.py -- 相位的等分布判向（不进仓库口径，仅取数）
相位 alpha = (q mod p)/p，点集 xi_k = {k*alpha}, k=1..c
命中判据（精确）: min(m, p-m) * sqrt(k*c) <= 2p,  m = k*alpha mod p
三张表：
  A 间隙结构（三间隙定理）：不同间隙种类数、最大间隙
  B 最坏 p 的连分数：min 余量比 最大的那批 p 的 q/p 部分商
  C 尺度 4/sqrt(c) 上的偏差 Δ(c) 与指数
"""
import sys
from math import isqrt, sqrt, gcd

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def cf_partial_quotients(a, b, n=10):
    """a/b 的连分数部分商（欧几里得）。"""
    out = []
    while b and len(out) < n:
        out.append(a // b)
        a, b = b, a % b
    return out


def gaps_of_orbit(alpha_num, p, c):
    """返回排序后的间隙列表（单位 1/p 的整数，便于精确比较）与种类数。"""
    pts = sorted((k * alpha_num) % p for k in range(1, c + 1))
    gs = [pts[i + 1] - pts[i] for i in range(len(pts) - 1)]
    gs.append(pts[0] + p - pts[-1])          # 圆环上的最后一格
    return pts, gs


def slack_min(alpha_num, p, c):
    """min over k<=c of ||k*alpha|| / (2/sqrt(k*c))；>1 表示该 p 无可用段。"""
    best = None
    for k in range(1, c + 1):
        m = (k * alpha_num) % p
        d = min(m, p - m)
        ratio = (d / p) / (2.0 / sqrt(k * c))
        if best is None or ratio < best:
            best = ratio
    return best


def discrepancy_scale(alpha_num, p, c):
    """在尺度 delta=4/sqrt(c) 上等分 [0,1) 计点，返回 max|cnt - c*delta| / c。"""
    delta = 4.0 / sqrt(c)
    nb = max(1, int(1.0 / delta))
    cnt = [0] * nb
    for k in range(1, c + 1):
        x = ((k * alpha_num) % p) / p
        j = int(x * nb)
        if j >= nb:
            j = nb - 1
        cnt[j] += 1
    exp = c * delta
    dev = max(abs(v - exp) for v in cnt)
    return dev / c, delta, nb


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 114)
    w("probe_equidist.py  相位 xi_k = {k*q/p} 的等分布判向")
    w("=" * 114)

    for Nbase in (10 ** 9, 10 ** 11):
        n = L.icbrt(Nbase)
        cmax = isqrt(Nbase) // n
        w("\n[N≈%d, n=N^(1/3)=%d, c 上限 N^(1/6)=%d]" % (Nbase, n, cmax))

        # ---------- 表 A：间隙结构 ----------
        w("\n表 A  间隙结构（三间隙定理：种类数应 <= 3），c=32，每档 20 例")
        w("  %-5s %-9s %-10s %-8s %-10s %-10s %-10s" %
          ("c", "p", "间隙种类", "样本数", "max间隙/p", "min间隙/p", "1/c 对照"))
        for c in [x for x in (32,) if x <= cmax]:
            i = 0
            got = 0
            kinds = []
            while got < 20 and i < 200:
                i += 1
                p = L.prime_near(int(c * n * (1.0 + 0.02 * i)))
                q = L.prime_near(int(Nbase / p))
                if q < p:
                    continue
                got += 1
                a = q % p
                pts, gs = gaps_of_orbit(a, p, c)
                kinds.append(len(set(gs)))
                if got <= 5:
                    w("  %-5d %-9d %-10d %-8d %-10.4f %-10.4f %-10.4f" %
                      (c, p, len(set(gs)), got, max(gs) / p, min(gs) / p, 1.0 / c))
            if not kinds:
                kinds = [0]
            w("  ⇒ 20 例的间隙种类数分布：%s（最大 %d 种）" %
              (sorted(set(kinds)), max(kinds)))

        # ---------- 表 B：最坏 p 的连分数 ----------
        w("\n表 B  最坏 p 的连分数（min 余量比 最大者），每档 60 例")
        w("  %-5s %-9s %-11s %-10s %-9s %-9s %s" %
          ("c", "p", "min 余量比", "q/p 前 8 商", "max 商", "min 商", "种子校验"))
        for c in [x for x in (16, 32, 64) if x <= cmax]:
            if c > isqrt(Nbase) // n:
                continue
            rows = []
            i = 0
            got = 0
            while got < 60 and i < 400:
                i += 1
                p = L.prime_near(int(c * n * (1.0 + 0.011 * i)))
                q = L.prime_near(int(Nbase / p))
                if q < p or p <= n:
                    continue
                got += 1
                a = q % p
                rows.append((slack_min(a, p, c), p, q, a))
            rows.sort(reverse=True)
            for s, p, q, a in rows[:3]:
                cf = cf_partial_quotients(q, p, 8)
                w("  %-5d %-9d %-11.4f %-10s %-9d %-9d %s" %
                  (c, p, s, str(cf), max(cf), min(cf), "gcd=1" if gcd(q, p) == 1 else "BAD"))
            sl = [r[0] for r in rows]
            w("  ⇒ %d 例：min 余量比 中位 %.3f、最大 %.3f、最小 %.3f；其中 >1（无可用段）的 %d 例" %
              (len(sl), sorted(sl)[len(sl) // 2], max(sl), min(sl), sum(1 for x in sl if x > 1)))

        # ---------- 表 C：Δ(c) 的实测衰减 ----------
        w("\n表 C  尺度 4/sqrt(c) 上的偏差 Δ(c)（每档 30 例取均值与最大）")
        w("  %-6s %-8s %-9s %-10s %-10s %-10s %-10s" %
          ("c", "delta", "块数", "Δ 均值", "Δ 最大", "c^-1/2", "Δ·c^1/2"))
        for c in [x for x in (16, 24, 32, 48, 64, 96) if x <= cmax]:
            if c > isqrt(Nbase) // n:
                continue
            ds = []
            i = 0
            got = 0
            nb = dlt = 0
            while got < 30 and i < 300:
                i += 1
                p = L.prime_near(int(c * n * (1.0 + 0.02 * i)))
                q = L.prime_near(int(Nbase / p))
                if q < p or p <= n:
                    continue
                got += 1
                a = q % p
                d, dlt, nb = discrepancy_scale(a, p, c)
                ds.append(d)
            if not ds:
                continue
            w("  %-6d %-8.4f %-9d %-10.4f %-10.4f %-10.4f %-10.3f" %
              (c, dlt, nb, sum(ds) / len(ds), max(ds), c ** -0.5,
               (sum(ds) / len(ds)) * c ** 0.5))

    txt = "\n".join(out)
    print("")
    with open("probe_equidist_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
