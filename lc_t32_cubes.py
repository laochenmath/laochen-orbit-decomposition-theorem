import math

def is_prime(n):
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True

def ustar(N):
    r = 1
    for u in range(2, math.isqrt(N) + 1):
        if N % u == 0:
            r = u
    return r

def sigma(N):
    u = ustar(N)
    return (N // u - u) // 2

def eq(N):
    return 10 * sigma(N) == N - 25

def fermat_steps(N, cap=200):
    a = math.isqrt(N) + 1
    for k in range(1, cap + 1):
        d = a * a - N
        r = math.isqrt(d)
        if r * r == d:
            return k, a, r
        a += 1
    return None

print("=== 1. 奇素数三次方 p^3 是否取等 ===")
print(f"{'p':>4} {'N=p^3':>8} {'u*':>4} {'sigma':>6} {'10σ':>7} {'N-25':>7} {'取等':>5}  费马命中(a,b,步)")
bad = []
for p in range(3, 100):
    if not is_prime(p):
        continue
    N = p ** 3
    fs = fermat_steps(N)
    print(f"{p:>4} {N:>8} {ustar(N):>4} {sigma(N):>6} {10*sigma(N):>7} {N-25:>7} {str(eq(N)):>5}  "
          f"{('a=%d,b=%d,第%d步' % (fs[1], fs[2], fs[0])) if fs else '—'}")
    if eq(N):
        bad.append(p)
print("取等的三次方只有 p =", bad, "（即 125 = 5^3）")

print("\n=== 2. 343 = 7^3 细算 ===")
N = 343
u = ustar(N)
print(f"N=343, 因子 7*49, u*={u}, sigma=({49}-{7})/2={(49-7)//2}, 10σ={10*sigma(N)}, N-25={N-25}, 取等={eq(N)}")
print("28^2-21^2 =", 28**2 - 21**2, "=(28-21)(28+21)=", (28-21)*(28+21), "-> 费马命中，但 u*=7≠5，故非取等点")

print("\n=== 3. 10^5 内取等集的完整枚举 ===")
LIM = 10 ** 5
comp = []
for n in range(25, LIM + 1, 2):
    if n % 3 == 0:
        continue
    if any(n % d == 0 for d in range(5, math.isqrt(n) + 1, 2)):
        comp.append(n)
eqset = [n for n in comp if eq(n)]
fam_5p = [n for n in comp if n % 5 == 0 and is_prime(n // 5)]
pred = sorted(set(fam_5p) | {125})
print("样本合数 =", len(comp), "| 取等 =", len(eqset), "| 5p ∪ {125} =", len(pred))
print("取等集 == {5p} ∪ {125} ?", set(eqset) == set(pred))
print("差集（取等但不在预测） =", sorted(set(eqset) - set(pred)))
print("差集（预测但非取等） =", sorted(set(pred) - set(eqset)))
print("u*=5 的样本合数 =", sum(1 for n in comp if ustar(n) == 5), "| 取等 =", len(eqset))
print("最小几个取等点 =", eqset[:8])