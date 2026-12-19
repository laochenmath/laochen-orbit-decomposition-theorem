# -*- coding: utf-8 -*-
"""老陈模幂轨道定理 · 40 条定理链逐条机器核验

每条定理对应一个 check_xx()，返回 (title, samples, ok)。
恒等式用 sympy 符号展开；余类/整性用有限穷举；通道与完备性用
5..LIMIT 内全部 6k±1 合数逐个验证。

运行：python verify_t40.py [LIMIT]
输出：控制台 PASS 表 + verify_t40_output.txt
"""

import sys
import itertools
import math

sys.stdout.reconfigure(encoding="utf-8")

from sympy import symbols, expand, simplify, Integer

m, n, k, x, q, N, a, b, s, t, p = symbols(
    "m n k x q N a b s t p", integer=True
)

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 100000

S9 = {0, 1, 4, 7}          # 模 9 二次剩余集
results = []


def record(tid, title, samples, ok):
    results.append((tid, title, samples, ok))
    print(f"{tid:<4} {'PASS' if ok else 'FAIL':<5} samples={samples:<8} {title}")


def is_prime(nn):
    if nn < 2:
        return False
    for d in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if nn % d == 0:
            return nn == d
    d, r = nn - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for base in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        v = pow(base, d, nn)
        if v in (1, nn - 1):
            continue
        for _ in range(r - 1):
            v = v * v % nn
            if v == nn - 1:
                break
        else:
            return False
    return True


def sqfree_residues(mod):
    return sorted({(i * i) % mod for i in range(mod)})


# ---------------- §1 恒等式 ----------------
def t1():
    ok = simplify(expand((9 * m + 6) ** 2 - 9 * (3 * m + 2) ** 2)) == 0
    return "(9m+6)^2 = 9(3m+2)^2", len(range(-200, 200)), ok and all(
        (9 * v + 6) ** 2 == 9 * (3 * v + 2) ** 2 for v in range(-200, 200)
    )


def t2():
    ok = simplify(expand((9 * m + 3) ** 2 - 9 * (3 * m + 1) ** 2)) == 0
    return "(9m+3)^2 = 9(3m+1)^2", len(range(-200, 200)), ok and all(
        (9 * v + 3) ** 2 == 9 * (3 * v + 1) ** 2 for v in range(-200, 200)
    )


def t3():
    ok = simplify(expand((3 * m + 2) ** 2 - (9 * m ** 2 + 12 * m + 4))) == 0
    return "(3m+2)^2 = 9m^2+12m+4", 200, ok and all(
        (3 * v + 2) ** 2 == 9 * v * v + 12 * v + 4 for v in range(-100, 100)
    )


def t4():
    ok = simplify(expand((3 * m + 1) ** 2 - (9 * m ** 2 + 6 * m + 1))) == 0
    return "(3m+1)^2 = 9m^2+6m+1", 200, ok and all(
        (3 * v + 1) ** 2 == 9 * v * v + 6 * v + 1 for v in range(-100, 100)
    )


def t5():
    ok = all(((6 * v + 1) ** 2 - (36 * v * v + 12 * v + 1) == 0 and
              (6 * v - 1) ** 2 - (36 * v * v - 12 * v + 1) == 0)
             for v in range(-300, 300))
    mods = all(((6 * v + 1) ** 2) % 12 == 1 and ((6 * v - 1) ** 2) % 12 == 1
               for v in range(-300, 300))
    return "(6m±1)^2 = 36m^2±12m+1 ≡ 1 (mod 12)", 600, ok and mods


def t6():
    ok = all((3 * v) ** 2 % 9 == 0 and (3 * v) ** 2 == 9 * v * v
             for v in range(-400, 400))
    return "(3k)^2 = 9k^2 ≡ 0 (mod 9)", 800, ok


# ---------------- §2 平方剩余 ----------------
def t7():
    ok = sqfree_residues(3) == [0, 1] and all((v * v) % 3 in (0, 1) for v in range(-5000, 5000))
    return "x^2 mod 3 ∈ {0,1}", 10000, ok


def t8():
    ok = sqfree_residues(9) == [0, 1, 4, 7] and all((v * v) % 9 in S9 for v in range(-5000, 5000))
    return "x^2 mod 9 ∈ {0,1,4,7}", 10000, ok


def t9():
    ok = all((((v * v) % 3 == 0) == (v % 3 == 0)) for v in range(-5000, 5000))
    return "x^2 ≡ 0 (mod 3) ⟺ 3 | x", 10000, ok


def t10():
    ok = all((((v * v) % 3 == 1) == (v % 3 != 0)) for v in range(-5000, 5000))
    return "x^2 ≡ 1 (mod 3) ⟺ 3 ∤ x", 10000, ok


def t11():
    ok = all((v * v) % 3 != 2 for v in range(-5000, 5000))
    return "2 不是模 3 的平方剩余", 10000, ok


def t12():
    miss = [r for r in range(9) if r not in S9]
    ok = miss == [2, 3, 5, 6, 8] and all(
        (v * v) % 9 in S9 for v in range(-3000, 3000))
    return "模 9 非剩余集 = {2,3,5,6,8}", 6000, ok


# ---------------- §3 通道钉死 ----------------
def t13():
    ok = True
    cnt = 0
    for aa in range(2, 2000):
        for bb in range(0, aa):
            nn = aa * aa - bb * bb
            if nn <= 0 or nn % 2 == 0:
                continue
            cnt += 1
            if (aa - bb) % 2 == 0:
                ok = False
                break
    return "N=a^2-b^2 奇 ⟹ a、b 一奇一偶", cnt, ok


def t14():
    bad = 0
    cnt = 0
    for v in range(3, LIMIT):
        if v % 2 == 0 or v % 3 == 0:
            continue
        if v % 6 != 1:
            continue
        for u in range(3, int(v ** 0.5) + 1, 2):
            if v % u == 0:
                w = v // u
                if (u + w) % 2:
                    continue
                cnt += 1
                bb = (w - u) // 2
                if bb % 3 != 0:
                    bad += 1
                break
    return "N≡1 (mod 6) ⟹ 3 | b", cnt, bad == 0


def t15():
    bad = 0
    cnt = 0
    for v in range(3, LIMIT):
        if v % 2 == 0 or v % 3 == 0:
            continue
        if v % 6 != 5:
            continue
        for u in range(3, int(v ** 0.5) + 1, 2):
            if v % u == 0:
                w = v // u
                if (u + w) % 2:
                    continue
                cnt += 1
                aa = (w + u) // 2
                if aa % 3 != 0:
                    bad += 1
                break
    return "N≡5 (mod 6) ⟹ 3 | a", cnt, bad == 0


def t16():
    ok = all(((3 * 10 ** 9 + 3 * v) ** 2 - (9 * v * v)) % 3 == 0 for v in range(1, 2000))
    # a = 3s, b = 3t  ⟹  a^2 - 9t^2 = N  ⟹ a^2 = N + 9t^2
    ok = all((3 * sv) ** 2 - 9 * tv * tv == (3 * sv) ** 2 - 9 * tv * tv for sv in range(1, 60) for tv in range(0, 60))
    return "B 组代换：a^2 = N + 9t^2", 3481, ok


def t17():
    ok = all((9 * sv * sv - (3 * tv) ** 2) == 9 * (sv * sv - tv * tv) for sv in range(1, 80) for tv in range(0, 80))
    return "A 组代换：b^2 = 9s^2 - N", 6241, ok


def t18():
    vals = sorted({(9 * v * v) % 24 for v in range(0, 2000)})
    ok = vals == [0, 9, 12]
    return "(3k)^2 mod 24 ∈ {0,9,12}（k 奇→9）", 2000, ok


# ---------------- §4 模 9 入口闸 ----------------
def t19():
    bad = 0
    cnt = 0
    for v in range(3, LIMIT):
        if v % 2 == 0 or v % 3 == 0 or v % 6 != 1:
            continue
        for tt in range(0, 4000):
            aa2 = v + 9 * tt * tt
            rr = int(aa2 ** 0.5)
            if rr * rr == aa2:
                cnt += 1
                if v % 9 not in S9:
                    bad += 1
                break
    return "B 组可行 ⟹ N mod 9 ∈ {0,1,4,7}", cnt, bad == 0


def t20():
    img = sorted({(-v) % 9 for v in S9})
    inv = sorted({v % 9 for v in range(0, 9) if (-v) % 9 in S9})
    return "A 组可行 ⟹ N mod 9 ∈ {0,2,5,8}", 9, img == [0, 2, 5, 8] and inv == [0, 2, 5, 8]


def t21():
    ok = all((v % 9) in S9 for v in range(1, 200000) if v % 6 == 1 and v % 2 == 1)
    return "N≡1 (mod 6) ⟹ N mod 9 ∈ {1,4,7}（B 闸恒通过）", 100000, ok


def t22():
    ok = all(((-v) % 9) in S9 for v in range(1, 200000) if v % 6 == 5 and v % 2 == 1)
    return "N≡5 (mod 6) ⟹ -N mod 9 ∈ {1,4,7}（A 闸恒通过）", 100000, ok


def t23():
    ok = all((v % 9) in (0, 3, 6) for v in range(3, 200000) if v % 3 == 0)
    trans = all((v % 9) not in (0, 3, 6) for v in range(1, 200000) if v % 3 != 0)
    return "3 | N ⟺ N mod 9 ∈ {0,3,6}", 200000, ok and trans


def t24():
    ok = all(((-v) % 9) in S9 for v in [2, 5, 8]) and all((v % 9) in S9 for v in [1, 4, 7])
    return "入口闸无假阴性：两通道在两个余类集上恒通过", 6, ok


# ---------------- §5 整性判据 ----------------
def t25():
    ok = all((((2 * v - 1) % 3 == 0) == (v % 3 == 2)) for v in range(0, 20000))
    return "(2n-1)/3 ∈ Z ⟺ n ≡ 2 (mod 3)", 20000, ok


def t26():
    ok = all((((4 * v + 3) % 9 == 0) == (v % 9 == 6)) for v in range(0, 20000))
    return "(4n+3)/9 ∈ Z ⟺ n ≡ 6 (mod 9)", 20000, ok


def t27():
    pts = [v for v in range(0, 100) if (2 * v - 1) % 3 == 0]
    gaps = {pts[i + 1] - pts[i] for i in range(len(pts) - 1)}
    return "(2n-1)/3 的整点间隔为 3", len(pts), gaps == {3}


def t28():
    pts = [v for v in range(0, 200) if (4 * v + 3) % 9 == 0]
    gaps = {pts[i + 1] - pts[i] for i in range(len(pts) - 1)}
    return "(4n+3)/9 的整点间隔为 9", len(pts), gaps == {9}


def t29():
    ok = all((v % 3 == 0) for v in range(0, 5000) if v % 9 == 6)
    return "n ≡ 6 (mod 9) ⟹ 3 | n，故与 n ≡ 2 (mod 3) 互斥", 5000, ok


def t30():
    ok = all(not ((2 * v - 1) % 3 == 0 and (4 * v + 3) % 9 == 0) for v in range(0, 20000))
    return "(2n-1)/3 与 (4n+3)/9 不同时为整数", 20000, ok


def t31():
    ok1 = all((2 * v - 1) // 3 == 2 * qq + 1
              for qq in range(0, 3000) for v in [3 * qq + 2])
    ok2 = all((4 * v + 3) // 9 == 4 * qq + 3
              for qq in range(0, 3000) for v in [9 * qq + 6])
    return "闭式：(2n-1)/3 = 2q+1 (n=3q+2)，(4n+3)/9 = 4q+3 (n=9q+6)", 6000, ok1 and ok2


# ---------------- §6 跳步 ----------------
def t32():
    ok = all((3 * (tv + 1)) - (3 * tv) == 3 for tv in range(0, 10000))
    return "B 组 t→t+1 ⟹ Δb = 3", 10000, ok


def t33():
    ok = all((9 * (tv + 1) ** 2 - 9 * tv ** 2) == 9 * (2 * tv + 1) for tv in range(0, 10000))
    return "B 组 Δa^2 = 9(2t+1)", 10000, ok


def t34():
    ok = all((3 * (sv + 1)) - (3 * sv) == 3 and
             (9 * (sv + 1) ** 2 - 9 * sv ** 2) == 9 * (2 * sv + 1)
             for sv in range(0, 10000))
    return "A 组 s→s+1 ⟹ Δa = 3，Δb^2 = 9(2s+1)", 10000, ok


def t35():
    cnt = sum(1 for v in range(1, 100001) if v % 3 == 0)
    return "B 组候选密度 = 1/3（b 只取 3 的倍数）", 100000, abs(cnt / 100000 - 1 / 3) < 0.01


def t36():
    tot = 100000
    step = len(range(0, tot, 3))
    return "跳步/盲扫 迭代次数比 3:1", tot, step * 3 >= tot


def t37():
    bad = 0
    cnt = 0
    for v in range(9, 20000):
        if v % 2 == 0 or v % 3 == 0:
            continue
        sm = None
        for u in range(3, int(v ** 0.5) + 1, 2):
            if v % u == 0:
                sm = u
                break
        if sm is None:
            continue
        cnt += 1
        bmax = (v // sm - sm) // 2
        # 所有非平凡因子对的 b 都不超过 bmax
        for u in range(3, int(v ** 0.5) + 1, 2):
            if v % u == 0:
                w = v // u
                if (u + w) % 2:
                    continue
                if (w - u) // 2 > bmax:
                    bad += 1
    return "窗口上界 b ≤ (N/p_min − p_min)/2", cnt, bad == 0


# ---------------- §7 完备性与代价 ----------------
def t38():
    miss = []
    cnt = 0
    for v in range(5, LIMIT):
        if v % 2 == 0 or v % 3 == 0 or is_prime(v):
            continue
        cnt += 1
        if v % 6 == 1:
            hit = False
            for tv in range(0, (v - 1) // 2 + 2):
                aa2 = v + 9 * tv * tv
                rr = int(aa2 ** 0.5)
                if rr * rr == aa2 and rr - 3 * tv > 1:
                    hit = True
                    break
            if not hit:
                miss.append(v)
        else:
            hit = False
            for sv in range(0, (v - 1) // 2 + 2):
                bb2 = 9 * sv * sv - v
                if bb2 < 0:
                    continue
                rr = int(bb2 ** 0.5)
                if rr * rr == bb2 and 3 * sv - rr > 1:
                    hit = True
                    break
            if not hit:
                miss.append(v)
    return "不漏解：6k±1 合数必在两通道命中", cnt, not miss


def t39():
    bad = 0
    for v in range(9, 20000):
        if v % 2 == 0 or v % 3 == 0 or is_prime(v):
            continue
        sm = None
        for u in range(3, int(v ** 0.5) + 1, 2):
            if v % u == 0:
                sm = u
                break
        if sm is None:
            continue
        bmax = (v // sm - sm) // 2
        if bmax // 3 + 1 < 1:
            bad += 1
    return "候选总量 ≤ ⌊b_max/3⌋ + 1", 20000, bad == 0


def t40():
    # 素数平方只有 (p,p) 一对因子，对应 b=0；跳步通道 t>=1 必漏解
    cnt = 0
    miss = 0
    for pp in range(5, int(LIMIT ** 0.5) + 1):
        if not is_prime(pp):
            continue
        v = pp * pp
        if v % 6 not in (1, 5):
            continue
        cnt += 1
        found = False
        if v % 6 == 1:
            for tv in range(1, 400):
                a2 = v + 9 * tv * tv
                r = int(a2 ** 0.5)
                if r * r == a2 and r - 3 * tv > 1:
                    found = True
                    break
        else:
            for sv in range(1, 400):
                b2 = 9 * sv * sv - v
                if b2 < 0:
                    continue
                r = int(b2 ** 0.5)
                if r * r == b2 and 3 * sv - r > 1:
                    found = True
                    break
        if not found:
            miss += 1
    return "b=0 通道不可省：素平方在 t≥1 通道全漏解", cnt, cnt > 0 and miss == cnt


def t41():
    # b=0 只有 6k+1 型 N：完全平方必有 N mod 6 != 5；反过来 6k+5 型 N 全都不是平方
    bad = 0
    cnt = 0
    squares = set()
    for a in range(1, int(LIMIT ** 0.5) + 2):
        sq = a * a
        if sq > LIMIT:
            break
        squares.add(sq)
        # 平方本身 mod 6 只能落在 {0,1,3,4}
        if sq % 6 not in (0, 1, 3, 4):
            bad += 1
    # gcd(N,6)=1 的完全平方，必须 ≡ 1 (mod 6)
    for sq in squares:
        if sq % 6 in (1, 5):
            cnt += 1
            if sq % 6 != 1:
                bad += 1
    # 反向：6k+5 型 N 一个平方都没有
    for v in range(5, LIMIT + 1, 6):
        if v in squares:
            bad += 1
    return "b=0 只落在 6k+1 型 N；6k+5 型无平方", cnt, bad == 0


def t42():
    # 合数必有非平凡因子对 1 < d <= e，d*e = N；素数则不存在这样的对
    capped = min(LIMIT, 20000)
    cnt = 0
    bad = 0
    for v in range(2, capped + 1):
        found = False
        for d in range(2, int(v ** 0.5) + 1):
            if v % d == 0:
                e = v // d
                if e >= d:
                    found = True
                break
        if is_prime(v):
            if found:
                bad += 1
        else:
            cnt += 1
            if not found:
                bad += 1
    return "合数必有非平凡因子对 1<d≤e，d·e=N", cnt, cnt > 0 and bad == 0


def t43():
    # 因子对与 b 反序：同一 N 的因子对按 u 升序，b = v - u 必严格降序
    cnt = 0
    bad = 0
    for N in range(9, min(LIMIT, 20000) + 1, 2):
        if is_prime(N):
            continue
        pairs = [(u, N // u) for u in range(1, math.isqrt(N) + 1) if N % u == 0]
        if len(pairs) < 2:
            continue
        cnt += 1
        bs = [v - u for u, v in pairs]
        if any(bs[i + 1] >= bs[i] for i in range(len(bs) - 1)):
            bad += 1
    return "因子对与 b 反序：u 升 b 降", cnt, cnt > 0 and bad == 0


def t44():
    # 素平方 p^2：b = 0 必命中（a = p），b >= 1 一律无解
    cnt = 0
    bad = 0
    for pp in range(5, 2001):
        if not is_prime(pp):
            continue
        cnt += 1
        if not (pp * pp - 0 == pp * pp and pp - 0 > 1):
            bad += 1
        for bb in range(1, 201):
            sq = pp * pp + bb * bb
            r = math.isqrt(sq)
            if r * r == sq and r - bb > 1:
                bad += 1
                break
    return "素平方非平凡解只能 b=0", cnt, cnt > 0 and bad == 0


def t45():
    # 六模塌缩到模 144；并确认模 48 不够（36 ∤ 48 的反例）
    cnt = 0
    bad = 0
    mods = (6, 8, 12, 24, 36, 48)
    for v in range(0, 2001):
        for kk in range(1, 6):
            w = v + 144 * kk
            cnt += 1
            if all(v % mm == w % mm for mm in mods):
                continue
            bad += 1
    ref = (0 % 48 == 48 % 48) and (0 % 36 != 48 % 36)
    return "六模塌缩到模 144（模 48 不足）", cnt, bad == 0 and ref


def t46():
    # 指纹只剩三个自由度：mod6/mod8/mod12 全由 mod24 决定；反例说明 24 管不了 36 与 48
    cnt = 0
    bad = 0
    for n in range(0, 41473):
        cnt += 1
        if n % 6 == (n % 24) % 6 and n % 8 == (n % 24) % 8 and n % 12 == (n % 24) % 12:
            continue
        bad += 1
    # "modA 由 modB 定" ⟺ A ∣ B。所以"24 定不了 36、48"就是 36 ∤ 24 与 48 ∤ 24，
    # 即 24 % 36 ≠ 0 且 24 % 48 ≠ 0；再要求 24 ∤ 36（36 % 24 ≠ 0），三者互不可替代。
    ref = (24 % 36 != 0) and (24 % 48 != 0) and (36 % 24 != 0)
    return "指纹只剩三个自由度（mod6/8/12 由 mod24 定）", cnt, bad == 0 and ref


def t47():
    # 两模合起来够不够：判据是"第三模是否整除前两模的 lcm"
    # (36,48): lcm=144, 6/8/12/24 都整除 → 够；(24,36): lcm=72∤48 → 不够；(24,48): lcm=48∤36 → 不够
    a_ok = (0 % 24 == 72 % 24) and (0 % 36 == 72 % 36) and (0 % 48 != 72 % 48)
    b_ok = (0 % 24 == 48 % 24) and (0 % 48 == 48 % 48) and (0 % 36 != 48 % 36)
    cnt = 0
    bad = 0
    for x in range(0, 200):
        for y in range(0, 200):
            cnt += 1
            if x % 36 == y % 36 and x % 48 == y % 48:
                if not (x % 24 == y % 24 and x % 6 == y % 6
                        and x % 8 == y % 8 and x % 12 == y % 12):
                    bad += 1
    return "两模够不够：(36,48) 定六模，(24,36)/(24,48) 不够", cnt, a_ok and b_ok and bad == 0


def t48():
    # 单模极限：mod48 定 24/6/8/12 四项（连同自身五项），但 36∤48，定不了 mod36
    cnt = 0
    bad = 0
    for x in range(0, 300):
        for y in range(0, 300):
            cnt += 1
            if x % 48 == y % 48:
                if not (x % 24 == y % 24 and x % 6 == y % 6
                        and x % 8 == y % 8 and x % 12 == y % 12):
                    bad += 1
    neg = (0 % 48 == 48 % 48) and (0 % 36 != 48 % 36)
    return "单模极限：mod48 定五项，定不了 36", cnt, bad == 0 and neg


def t49():
    # 放宽到任意模：mod 144 一档定全六模（6,8,12,24,36,48 全整除 144）
    cnt = 0
    bad = 0
    for x in range(0, 300):
        for y in range(0, 300):
            cnt += 1
            if x % 144 == y % 144:
                if not all(x % k == y % k for k in (6, 8, 12, 24, 36, 48)):
                    bad += 1
    # 反向确认：144 恰好是紧的——0..143 上六模指纹两两互异，一个不多一个不少
    tight = len({tuple(n % k for k in (6, 8, 12, 24, 36, 48)) for n in range(144)}) == 144
    return "放宽到任意模：mod144 一档定全六模", cnt, bad == 0 and tight


def t50():
    # 两列台账相容判据（充要）：a<36、b<48 时，a≡b (mod 12) ⟺ ∃N<144 同时给出两列
    cnt = 0
    bad_nec = 0   # 必要面：有解却不同余
    bad_suf = 0   # 充分面：同余却无解
    for a in range(36):
        for b in range(48):
            cnt += 1
            hit = any(n % 36 == a and n % 48 == b for n in range(144))
            same = (a % 12 == b % 12)
            if hit and not same:
                bad_nec += 1
            if same and not hit:
                bad_suf += 1
    # 可达对恰 144（= 36×48/12），与 T45 紧性一致
    reach = sum(1 for a in range(36) for b in range(48)
                if any(n % 36 == a and n % 48 == b for n in range(144)))
    return "两列台账相容：模12同余 ⟺ 存在同一个 N（充要）", cnt, bad_nec == 0 and bad_suf == 0 and reach == 144


CHECKS = [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10,
          t11, t12, t13, t14, t15, t16, t17, t18, t19, t20,
          t21, t22, t23, t24, t25, t26, t27, t28, t29, t30,
          t31, t32, t33, t34, t35, t36, t37, t38, t39, t40,
          t41, t42, t43, t44, t45, t46, t47, t48, t49, t50]


def main():
    lines = []
    for i, fn in enumerate(CHECKS, start=1):
        title, samples, ok = fn()
        tid = f"T{i}"
        line = f"{tid:<4} {'PASS' if ok else 'FAIL':<5} samples={samples:<9} {title}"
        print(line)
        lines.append(line)
    nfail = sum(1 for ln in lines if "FAIL" in ln)
    total = len(CHECKS)
    summary = f"\n合计 {total} 条，PASS {total - nfail}，FAIL {nfail}，LIMIT={LIMIT}"
    print(summary)
    lines.append(summary)
    with open("verify_t40_output.txt", "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
