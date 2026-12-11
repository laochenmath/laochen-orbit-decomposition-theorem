import math

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))

def ustar(N):
    r = 1
    for u in range(2, math.isqrt(N) + 1):
        if N % u == 0:
            r = u
    return r

print("=== 1. 恒等式 a^2-b^2=p^3（a=(p^2+p)/2, b=(p^2-p)/2） ===")
ok = True
for p in range(3, 200, 2):
    if not is_prime(p):
        continue
    a, b = (p * p + p) // 2, (p * p - p) // 2
    if a * a - b * b != p ** 3 or a - b != p or a + b != p * p:
        ok = False
        print("  反例 p =", p)
print("  奇素数 p<200 全部成立:", ok)

print("\n=== 2. 但 sigma(p^3)=b，取等要求 10σ=N-25，差 (p-5)(p^2+5) ===")
print(f"{'p':>4} {'p^3':>7} {'σ':>5} {'10σ':>7} {'N-25':>7} {'差':>6} {'(p-5)(p²+5)':>12} {'取等':>5}")
for p in [3, 5, 7, 11, 13, 17, 19, 23, 29]:
    N = p ** 3
    s = (N // ustar(N) - ustar(N)) // 2
    diff = (N - 25) - 10 * s
    print(f"{p:>4} {N:>7} {s:>5} {10*s:>7} {N-25:>7} {diff:>6} {(p-5)*(p*p+5):>12} "
          f"{str(10*s == N-25):>5}")
print("\n  差恒等于 (p-5)(p^2+5)，故取等 ⟺ p=5（在奇素数中）")
print("  逐个数核到 p<1000：", [p for p in range(3, 1000, 2)
                              if is_prime(p) and 10*((p**3//ustar(p**3)-ustar(p**3))//2) == p**3 - 25])