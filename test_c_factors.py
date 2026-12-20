"""End-to-end check of lc_factor.exe: feed numbers, parse the factor list,
verify the product equals the input and every factor is prime.

Run: python test_c_factors.py
"""

import random
import subprocess
import sys

EXE = r"lc_factor.exe"


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n):
    while not is_prime(n):
        n += 1
    return n


def run(n):
    out = subprocess.run([EXE, "--quiet", str(n)],
                         capture_output=True, text=True, encoding="utf-8")
    line = ""
    for ln in out.stdout.splitlines():
        if ln.startswith("  结果："):
            line = ln
    if not line:
        return None, out.stdout
    body = line.split("结果：", 1)[1].strip()
    facs = [int(x) for x in body.split("×")]
    return facs, out.stdout


def main():
    random.seed(20261218)
    cases = []

    for _ in range(30):
        a = next_prime(random.randint(3, 50))
        b = next_prime(random.randint(3, 50))
        cases.append(a * b)

    for _ in range(30):
        a = next_prime(random.randint(10**4, 10**5))
        b = next_prime(random.randint(10**4, 10**5))
        cases.append(a * b)

    for _ in range(20):
        a = next_prime(random.randint(10**8, 10**9))
        b = next_prime(random.randint(10**8, 10**9))
        cases.append(a * b)

    for _ in range(10):
        p = next_prime(random.randint(10**6, 10**7))
        cases.append((2 ** random.randint(1, 40)) * p)

    for _ in range(10):
        p = next_prime(random.randint(10**5, 10**6))
        cases.append(p * p * p)

    bad = 0
    for n in cases:
        facs, raw = run(n)
        if facs is None:
            print("NO RESULT for", n)
            bad += 1
            continue
        prod = 1
        for f in facs:
            prod *= f
        if prod != n:
            print("PRODUCT MISMATCH", n, facs, prod)
            bad += 1
        elif not all(is_prime(f) for f in facs):
            print("COMPOSITE FACTOR LEFT", n, facs)
            bad += 1

    print("cases:", len(cases), " failures:", bad)
    if bad == 0:
        print("PASS: every factor list multiplies back and is fully prime")


if __name__ == "__main__":
    main()
