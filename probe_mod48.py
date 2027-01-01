# -*- coding: utf-8 -*-
"""probe_mod48.py — 模 48 层的结构摸底（只做数值，为 Lean 定理定型）

跑法： D:\Py\python.exe probe_mod48.py [上界]
"""

import sys
from sympy import primerange


def semiprimes(bound):
    ps = [p for p in primerange(3, bound)]
    out = []
    for i, p in enumerate(ps):
        for q in ps[i:]:
            N = p * q
            if N % 2 == 0:
                continue
            out.append((N, p, q, (p + q) // 2, (q - p) // 2))
    return out


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    cases = semiprimes(bound)
    print("半素数取样 %d 例（p<=q<=%d）" % (len(cases), bound))

    # 只保留轨道结构：3∤a、3|b
    orb = [(N, a, b) for N, p, q, a, b in cases if a % 3 != 0 and b % 3 == 0]
    print("轨道实例（3∤a、3|b）：%d 例" % len(orb))

    even = [(N, a, b) for N, a, b in orb if a % 2 == 0]
    odd = [(N, a, b) for N, a, b in orb if a % 2 == 1]
    print("  a 偶（even 支，b 奇）：%d 例；a 奇（odd 支，b 偶）：%d 例" % (len(even), len(odd)))

    def table(name, rows):
        multi = {k: sorted(v) for k, v in rows.items() if len(v) > 1}
        print("  %s：多值档 %d 个 %s" % (name, len(multi), multi))
        for k in sorted(rows):
            print("    %s -> %s" % (k, sorted(rows[k])))

    # even 支：a%4, b%24 -> N%48
    t = {}
    for N, a, b in even:
        t.setdefault((a % 4, b % 24), set()).add(N % 48)
    table("even 支 (a%4, b%24) -> N%48", t)

    # even 支的平方表
    t2 = {}
    for N, a, b in even:
        t2.setdefault(a % 4, set()).add(a * a % 48)
    table("even 支 a%4 -> a^2%48", t2)
    t3 = {}
    for N, a, b in even:
        t3.setdefault(b % 24, set()).add(b * b % 48)
    table("even 支 b%24 -> b^2%48", t3)

    # odd 支：a%8, b%12 -> N%48
    t4 = {}
    for N, a, b in odd:
        t4.setdefault((a % 8, b % 12), set()).add(N % 48)
    table("odd 支 (a%8, b%12) -> N%48", t4)

    t5 = {}
    for N, a, b in odd:
        t5.setdefault(a % 8, set()).add(a * a % 48)
    table("odd 支 a%8 -> a^2%48", t5)

    t6 = {}
    for N, a, b in odd:
        t6.setdefault(b % 12, set()).add(b * b % 48)
    table("odd 支 b%12 -> b^2%48", t6)

    # 是否还有更粗的刻画：even 支 a%4+b%12 够不够
    t7 = {}
    for N, a, b in even:
        t7.setdefault((a % 4, b % 12), set()).add(N % 48)
    table("even 支 (a%4, b%12) -> N%48（试更粗）", t7)


if __name__ == "__main__":
    main()
