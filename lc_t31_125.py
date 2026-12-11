import math

def ustar(N):
    r = 1
    for u in range(2, math.isqrt(N) + 1):
        if N % u == 0:
            r = u
    return r

def sigma(N):
    u = ustar(N)
    return (N // u - u) // 2

# ---- 1. N = 125 的逐步核算 ----
N = 125
print("N =", N, "| u* =", ustar(N), "| sigma =", sigma(N), "| 10σ =", 10 * sigma(N),
      "| N-25 =", N - 25, "| 取等 =", 10 * sigma(N) == N - 25)
a0 = math.isqrt(N) + 1
print("a 起点 = ceil(sqrt(125)) =", a0)
steps = 0
for a in range(a0, a0 + 10):
    d = a * a - N
    r = math.isqrt(d)
    hit = (r * r == d)
    steps += 1
    print(f"  a={a}: a^2-N={d:4d}" + (f" = {r}^2  <== 命中" if hit else ""))
    if hit:
        b = r
        print(f"  分解: {a}^2 - {b}^2 = ({a-b})({a+b}) = {(a-b)*(a+b)}")
        print(f"  命中步数 = {steps}, a-b = {a-b} (>1 成立)")
        break

# ---- 2. 包含关系：{5p : p 素数} 与 {N <= 1e5 : 取等} ----
LIM = 10 ** 5
comp = []          # 6k±1 型合数
for n in range(5, LIM + 1, 2):
    if n % 3 == 0 or n < 25:
        continue
    if any(n % d == 0 for d in range(5, math.isqrt(n) + 1, 2)):
        comp.append(n)
eq = [n for n in comp if 10 * sigma(n) == n - 25]
eq5p = [n for n in comp if n % 5 == 0 and ustar(n) == 5]
five_p = [n for n in comp if n % 5 == 0 and ustar(n) == 5 and (n // 5) > 1
          and all((n // 5) % d for d in range(2, math.isqrt(n // 5) + 1))]
diff = sorted(set(eq) - set(five_p))
print("\n样本合数 =", len(comp), "| 取等 =", len(eq), "| 其中 u*=5 =", len(eq5p))
print("5p (p 素数) 个数 =", len(five_p))
print("取等但非 5p 的个数 =", len(diff), "| 前 10 个 =", diff[:10])
print("125 in 取等:", 125 in eq, "| 125 in 5p:", 125 in five_p, "| 125 in 差集:", 125 in diff)
print("5p ⊂ 取等:", set(five_p) <= set(eq))
print("取等 ⊂ u*=5:", all(ustar(n) == 5 for n in eq))
print("u*=5 ⊂ 取等:", all(10 * sigma(n) == n - 25 for n in eq5p))
print("n=125: u*=5 但 25 非素数 ->", ustar(125) == 5, (125 // 5) == 25,
      all(25 % d for d in range(2, math.isqrt(25) + 1)))