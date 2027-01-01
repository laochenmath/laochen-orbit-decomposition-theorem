# -*- coding: utf-8 -*-
"""
probe_dirichlet.py -- 鸽笼见证点的实测核验
命题候选：对任意 c=p/N^(1/3)，取 k_a* = argmin_{1<=k<=c} ||k*q/p||，则
    d(k_a*, k_b*) <= W(k_a* k_b*),  k_b* = nearest integer to k_a* q/p
判据全精确整数式。另造对抗样本：||q/p|| 贴 1/2（A 族最坏），看是否仍有余量。
"""
import sys
from math import isqrt, sqrt

sys.stdout.reconfigure(encoding="utf-8")

import probe_lehman as L


def witness(N, p, q, c):
    """返回 (ka*, kb*, d, W, k, 余量比)。"""
    n = L.icbrt(N)
    best_k, best_d = None, None
    for k in range(1, c + 1):
        m = (k * (q % p)) % p
        d = min(m, p - m)
        if best_d is None or d < best_d:
            best_d, best_k = d, k
    ka = best_k
    kb = max(1, round(ka * q / p))
    k = ka * kb
    if k > n:
        return None
    A = ka * q + kb * p
    m4 = 4 * k * N
    a0 = isqrt(m4)
    if a0 * a0 < m4:
        a0 += 1
    dd = A - a0
    W = n // k + 1
    return ka, kb, dd, W, k, (dd / W if W > 0 else 9e9)


def sample_pair(Nbase, c, j, adversarial=False):
    n = L.icbrt(Nbase)
    if adversarial:
        # 取 q 使 q/p 贴 (m+1/2)：先定 p，再让 N = p*q 使 q/p ≈ 半整数
        p = L.prime_near(int(c * n * (1.0 + 0.003 * j)))
        m = max(1, round(0.5 * Nbase / p / p * 2 - 0.5))
        target = int((m + 0.5) * p)
        q = L.prime_near(target)
    else:
        p = L.prime_near(int(c * n * (1.0 + 0.004 * j)))
        q = L.prime_near(int(Nbase / p))
    if q < p:
        return None
    return p, q


def main():
    out = []

    def w(s=""):
        out.append(s)
        print(s)

    w("=" * 112)
    w("probe_dirichlet.py  鸽笼见证点 d<=W 的实测核验（含半整数对抗样本）")
    w("=" * 112)

    worst_all = 0.0
    for mode, tag in ((False, "随机批"), (True, "对抗批(||q/p||贴1/2)")):
        w("\n[%s]" % tag)
        w("%-6s %-9s %-8s %-8s %-7s %-9s %-9s %-8s" %
          ("c", "p", "ka*", "kb*", "k", "d", "W", "d/W"))
        for Nbase in (10 ** 9, 10 ** 11, 10 ** 13):
            n = L.icbrt(Nbase)
            cmax = isqrt(Nbase) // n
            for c in [x for x in (2, 8, 16, 32, 64, 128, 280) if x <= cmax]:
                worst = 0.0
                cnt = 0
                shown = 0
                for j in range(1, 25):
                    pr = sample_pair(Nbase, c, j, adversarial=mode)
                    if pr is None:
                        continue
                    p, q = pr
                    N = p * q
                    if p <= L.icbrt(N) or p > isqrt(N):
                        continue
                    r = witness(N, p, q, c)
                    if r is None:
                        continue
                    cnt += 1
                    ka, kb, dd, W, k, ratio = r
                    worst = max(worst, ratio)
                    if shown < 2:
                        shown += 1
                        w("%-6d %-9d %-8d %-8d %-7d %-9d %-9d %-8.3f" %
                          (c, p, ka, kb, k, dd, W, ratio))
                if cnt:
                    w("  ⇒ c=%-4d N=1e%-2d %d 例：最大 d/W = %.3f（%s）" %
                      (c, len(str(Nbase)) - 1, cnt, worst,
                       "PASS" if worst <= 1.0 else "FAIL"))
                    worst_all = max(worst_all, worst)
    w("\n全局最大 d/W = %.3f  ⇒ %s" % (worst_all, "全部 d<=W（鸽笼见证点成立）" if worst_all <= 1.0 else "存在反例"))

    txt = "\n".join(out)
    print("")
    with open("probe_dirichlet_output.txt", "w", encoding="utf-8") as f:
        f.write(txt + "\n")


if __name__ == "__main__":
    main()
