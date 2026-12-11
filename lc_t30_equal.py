"""T30：复核"取等 <=> u* = 5"是否成立（文档把逆方向列为未证，这里做全量反例搜索）"""
import math

LIM = 100000
sieve = bytearray([1]) * (LIM + 1)
sieve[0:2] = b"\x00\x00"
for i in range(2, int(LIM ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(range(i * i, LIM + 1, i)))

def umax(n):
    r = int(math.isqrt(n))
    for u in range(r, 1, -1):
        if n % u == 0:
            return u
    return 1

eq_both = eq_u5 = eq_notu5 = neq_u5 = 0
bad = []
for n in range(25, LIM + 1, 2):
    if n % 3 == 0 or sieve[n]:
        continue
    u = umax(n)
    sigma = (n // u - u) // 2
    eq = (10 * sigma == n - 25)
    if eq and u == 5:
        eq_both += 1
    elif eq and u != 5:
        eq_notu5 += 1; bad.append(("取等但u*≠5", n, u))
    elif (not eq) and u == 5:
        neq_u5 += 1; bad.append(("u*=5但不取等", n, u))

print("T30  取等 <=> u*=5  全量搜索 5~%d 的 6k±1 型合数" % LIM)
print("  取等且 u*=5        :", eq_both)
print("  取等但 u*≠5（反例）:", eq_notu5)
print("  u*=5 但不等（反例）:", neq_u5)
print("  反例清单:", bad[:10])
print()
print("  代数核验：设 u=u*，10σ=5(N/u-u)。")
print("  10σ=N-25 ⇔ 5N/u-5u=N-25 ⇔ 5N=Nu+5u²-25u ⇔ N(5-u)=5u(u-5)")
print("           ⇔ (u≠5 时 N=-5u，矛盾) ⇒ u=5。")