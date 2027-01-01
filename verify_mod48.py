# -*- coding: utf-8 -*-
"""verify_mod48.py — 锁 8（模 48 层）实例门禁

对应 Lean 文件 Orbit48.lean（35 条 = even 支 18 + odd 支 17）：
  even 支：a%4 -> a²%48 : 0->16 , 2->4
           b%24 -> b²%48 : 3->9 , 9->33 , 15->33 , 21->9
           N 档八格 (a%4,b%24) -> N%48 : 7 / 31 / 31 / 7 / 43 / 19 / 19 / 43
           层间不足：b%12 不够用（7 与 175）
           完备性：N%48 ∈ {7,19,31,43}
  odd 支：a%8 -> a²%48 : 1->1 , 3->25 , 5->25 , 7->1
          b%12 -> b²%48 : 0->0 , 6->36
          N 档八格 (a%8,b%12) -> N%48 : 1 / 13 / 25 / 37 / 25 / 37 / 1 / 13
          完备性：N%48 ∈ {1,13,25,37}

跑法： D:\\Py\\python.exe verify_mod48.py [上界]
"""

import sys
from sympy import primerange

A_SQ = {0: 16, 2: 4}
B_SQ = {3: 9, 9: 33, 15: 33, 21: 9}

# (a%4, b%24) -> N%48
N_TAB = {
    (0, 3): 7, (0, 9): 31, (0, 15): 31, (0, 21): 7,
    (2, 3): 43, (2, 9): 19, (2, 15): 19, (2, 21): 43,
}

NAMES = {
    (0, 3): "n_mod48_of_a_even_four_three",
    (0, 9): "n_mod48_of_a_even_four_nine",
    (0, 15): "n_mod48_of_a_even_four_fifteen",
    (0, 21): "n_mod48_of_a_even_four_twentyone",
    (2, 3): "n_mod48_of_a_even_two_three",
    (2, 9): "n_mod48_of_a_even_two_nine",
    (2, 15): "n_mod48_of_a_even_two_fifteen",
    (2, 21): "n_mod48_of_a_even_two_twentyone",
}

# odd 支
A_SQ_ODD = {1: 1, 3: 25, 5: 25, 7: 1}
B_SQ_ODD = {0: 0, 6: 36}
N_TAB_ODD = {
    (1, 0): 1, (1, 6): 13, (3, 0): 25, (3, 6): 37,
    (5, 0): 25, (5, 6): 37, (7, 0): 1, (7, 6): 13,
}
NAMES_ODD = {
    (1, 0): "n_mod48_of_a_odd_one_zero",
    (1, 6): "n_mod48_of_a_odd_one_six",
    (3, 0): "n_mod48_of_a_odd_three_zero",
    (3, 6): "n_mod48_of_a_odd_three_six",
    (5, 0): "n_mod48_of_a_odd_five_zero",
    (5, 6): "n_mod48_of_a_odd_five_six",
    (7, 0): "n_mod48_of_a_odd_seven_zero",
    (7, 6): "n_mod48_of_a_odd_seven_six",
}



def cases(bound):
    ps = [p for p in primerange(3, bound)]
    out = []
    for i, p in enumerate(ps):
        for q in ps[i:]:
            N = p * q
            if N % 2 == 0:
                continue
            out.append((N, (p + q) // 2, (q - p) // 2))
    return out


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    cs = cases(bound)
    ev = [(N, a, b) for N, a, b in cs if a % 3 != 0 and b % 3 == 0 and a % 2 == 0]
    print("半素数 %d 例；even 支轨道实例 %d 例" % (len(cs), len(ev)))

    bad = 0
    cnt_sq = {}
    cnt_tab = {}
    for N, a, b in ev:
        # 平方表
        if a % 4 not in A_SQ or a * a % 48 != A_SQ[a % 4]:
            print("  [失败] a 平方档: N=%d a=%d a%%4=%d a^2%%48=%d" % (N, a, a % 4, a * a % 48))
            bad += 1
        if b % 24 not in B_SQ or b * b % 48 != B_SQ[b % 24]:
            print("  [失败] b 平方档: N=%d b=%d b%%24=%d b^2%%48=%d" % (N, b, b % 24, b * b % 48))
            bad += 1
        key = (a % 4, b % 24)
        if key not in N_TAB or N % 48 != N_TAB[key]:
            print("  [失败] N 档: N=%d a%%4=%d b%%24=%d N%%48=%d" % (N, a % 4, b % 24, N % 48))
            bad += 1
        cnt_sq[key] = cnt_sq.get(key, 0) + 1
        cnt_tab[N % 48] = cnt_tab.get(N % 48, 0) + 1

    print("平方表 + N 档八格：失败 %d 处" % bad)
    for key in sorted(NAMES):
        print("  %-36s (a%%4=%d, b%%24=%2d) -> N%%48=%-2d  实例 %4d 例"
              % (NAMES[key], key[0], key[1], N_TAB[key], cnt_sq.get(key, 0)))
    print("N%%48 分布：%s" % {k: cnt_tab[k] for k in sorted(cnt_tab)})

    # 完备性：even 支只取四值
    outside = [(N, a, b) for N, a, b in ev if N % 48 not in (7, 19, 31, 43)]
    print("完备性：even 支 %d 例，N%%48 越界 %d 例" % (len(ev), len(outside)))
    for N, a, b in outside[:5]:
        print("  越界 N=%d N%%48=%d" % (N, N % 48))

    # 层间不足：b%12 不够用（同一 b%12、同一 a%4，N%48 分裂）
    split = {}
    for N, a, b in ev:
        split.setdefault((a % 4, b % 12), set()).add(N % 48)
    multi = {k: sorted(v) for k, v in split.items() if len(v) > 1}
    print("b%%12 不够用：多值档 %d 个 -> %s" % (len(multi), multi))

    # Lean 反例对内核复核：7 = 4²-3²、175 = 20²-15²
    w = [(7, 4, 3), (175, 20, 15)]
    ok = all(a * a == N + b * b for N, a, b in w)
    print("反例对：7=4²-3²=%s, 175=20²-15²=%s, b%%12=%s, a%%4=%s, N%%48=%s"
          % (w[0][1] ** 2 - w[0][2] ** 2, w[1][1] ** 2 - w[1][2] ** 2,
             [b % 12 for _, _, b in w], [a % 4 for _, a, _ in w],
             [N % 48 for N, _, _ in w]))
    print("反例对恒等式成立：%s；N%%48 相异：%s" % (ok, w[0][0] % 48 != w[1][0] % 48))

    # ---------- odd 支 ----------
    od = [(N, a, b) for N, a, b in cs if a % 3 != 0 and b % 3 == 0 and a % 2 == 1]
    print("")
    print("odd 支轨道实例 %d 例（a 奇、3∤a、3∣b）" % len(od))

    bad_odd = 0
    cnt_sq_o = {}
    cnt_tab_o = {}
    for N, a, b in od:
        if a % 8 not in A_SQ_ODD or a * a % 48 != A_SQ_ODD[a % 8]:
            print("  [失败] a 平方档(odd): N=%d a=%d a%%8=%d a^2%%48=%d"
                  % (N, a, a % 8, a * a % 48))
            bad_odd += 1
        if b % 12 not in B_SQ_ODD or b * b % 48 != B_SQ_ODD[b % 12]:
            print("  [失败] b 平方档(odd): N=%d b=%d b%%12=%d b^2%%48=%d"
                  % (N, b, b % 12, b * b % 48))
            bad_odd += 1
        key = (a % 8, b % 12)
        if key not in N_TAB_ODD or N % 48 != N_TAB_ODD[key]:
            print("  [失败] N 档(odd): N=%d a%%8=%d b%%12=%d N%%48=%d"
                  % (N, a % 8, b % 12, N % 48))
            bad_odd += 1
        cnt_sq_o[key] = cnt_sq_o.get(key, 0) + 1
        cnt_tab_o[N % 48] = cnt_tab_o.get(N % 48, 0) + 1

    print("odd 支平方表 + N 档八格：失败 %d 处" % bad_odd)
    for key in sorted(NAMES_ODD):
        print("  %-36s (a%%8=%d, b%%12=%d) -> N%%48=%-2d  实例 %4d 例"
              % (NAMES_ODD[key], key[0], key[1], N_TAB_ODD[key], cnt_sq_o.get(key, 0)))
    print("odd 支 N%%48 分布：%s" % {k: cnt_tab_o[k] for k in sorted(cnt_tab_o)})

    outside_o = [(N, a, b) for N, a, b in od if N % 48 not in (1, 13, 25, 37)]
    print("odd 支完备性：%d 例，N%%48 越界 %d 例" % (len(od), len(outside_o)))

    total_bad = (bad + len(outside) + bad_odd + len(outside_o)
                 + (0 if ok and w[0][0] % 48 != w[1][0] % 48 else 1))
    print("")
    print("总判定：%s（违例合计 %d）" % ("PASS" if total_bad == 0 else "FAIL", total_bad))
    return 0 if total_bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
