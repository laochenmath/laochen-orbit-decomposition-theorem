"""End-to-end check of lc_factor.exe.

The program's reach is NOT "every N < 2^125". Its search is Fermat-type:
it walks (a, b) with a^2 - b^2 = N, so a semiprime N = p*q settles in about
(sqrt(q) - sqrt(p))^2 / 2 steps. Reach therefore depends on the *gap between
the two factors*, not on the size of N. Two primes near 1e9 give a gap around
1e9 and are out of reach at any reasonable time; two primes near 1e5 settle
immediately even though N is large.

So this suite keeps two classes apart, and decides membership from the step
count itself (fermat_steps below, cutoff STEPS_LIMIT) rather than from a
hand-written list of "easy" shapes:

  IN REACH    -> require completeness: product == N and every factor prime.
  OUT OF REACH-> require only soundness: product == N, every factor divides N,
                 and any composite factor is a proper divisor (never N itself).
                 A leftover composite here is the documented boundary, not a bug.

Note what this means for shapes: two primes of similar size (1e8, 1e9) ARE in
reach even though N is huge, and p^3 for p around 1e5..1e6 is NOT, because its
split p * p^2 is maximally unbalanced.

Exit code is non-zero only for a real error (product mismatch, non-divisor,
composite factor in an in-reach case, or no result at all).

Run: python test_c_factors.py
"""

import random
import subprocess
import time

EXE = r"lc_factor.exe"
SEED = 20261218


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


def fermat_steps(p, q):
    """Fermat-type search length for N = p*q: about (sqrt q - sqrt p)^2 / 2.

    This, not the size of N, is what decides reach. Two primes of similar size
    (say 1e8 and 1e9) are cheap; a highly unbalanced split like p^3 = p * p^2
    is hopeless because sqrt(p^2) - sqrt(p) is large.
    """
    return ((q ** 0.5 - p ** 0.5) ** 2) / 2.0


STEPS_LIMIT = 5e7


def run_verbose(n):
    """Full (non-quiet) run, used only to confirm the 未分解 warning is present."""
    out = subprocess.run([EXE, str(n)],
                         capture_output=True, text=True, encoding="utf-8")
    return out.stdout


def build_cases():
    """(number, factors, label) — reach is derived, never assumed."""
    random.seed(SEED)
    cases = []

    for _ in range(30):
        a = next_prime(random.randint(3, 50))
        b = next_prime(random.randint(3, 50))
        cases.append((a * b, (a, b), "tiny semiprime"))

    for _ in range(30):
        a = next_prime(random.randint(10**4, 10**5))
        b = next_prime(random.randint(10**4, 10**5))
        cases.append((a * b, (a, b), "mid semiprime 1e4..1e5"))

    for _ in range(20):
        a = next_prime(random.randint(10**8, 10**9))
        b = next_prime(random.randint(10**8, 10**9))
        cases.append((a * b, (a, b), "wide semiprime 1e8..1e9"))

    for _ in range(10):
        p = next_prime(random.randint(10**6, 10**7))
        cases.append(((2 ** random.randint(1, 40)) * p, (p,), "2^k * p"))

    for _ in range(10):
        p = next_prime(random.randint(10**5, 10**6))
        cases.append((p * p * p, (p, p * p), "p^3"))

    return cases


def main():
    cases = build_cases()
    errors = []          # real errors: exit code becomes 1
    in_reach_ok = 0
    out_full = 0
    out_partial = []

    t0 = time.time()
    for n, factors, label in cases:
        steps = fermat_steps(*factors) if len(factors) == 2 else 0.0
        in_reach = steps <= STEPS_LIMIT
        facs, raw = run(n)
        if facs is None:
            errors.append(("NO RESULT", n, label))
            continue

        prod = 1
        for f in facs:
            prod *= f
        if prod != n:
            errors.append(("PRODUCT MISMATCH", n, facs, prod))
            continue

        nondiv = [f for f in facs if n % f != 0]
        if nondiv:
            errors.append(("NON-DIVISOR IN OUTPUT", n, nondiv))
            continue

        composite = [f for f in facs if not is_prime(f)]
        if in_reach:
            if composite:
                errors.append(("COMPOSITE LEFT IN IN-REACH CASE", n, facs))
            else:
                in_reach_ok += 1
        else:
            if not composite:
                out_full += 1
            else:
                # Out of reach is acceptable, but only if the program SAYS so.
                # In --quiet mode the result line alone cannot distinguish
                # "N is prime" from "gave up and left N unfactored", so the
                # verbose run must carry the 未分解 warning; otherwise the
                # output is misleading and counts as an error.
                raw_v = run_verbose(n)
                if "未分解" in raw_v:
                    out_partial.append((n, label, composite))
                    print("OUT OF REACH (boundary confirmed) {}  leftover {}".format(n, composite))
                else:
                    errors.append(("COMPOSITE LEFT WITHOUT 未分解 WARNING", n, facs))

    elapsed = time.time() - t0
    print()
    print("cases: {}   in-reach fully factored: {}   "
          "out-of-reach fully factored: {}   out-of-reach partial: {}   errors: {}".format(
              len(cases), in_reach_ok, out_full, len(out_partial), len(errors)))
    print("elapsed: {:.0f}s".format(elapsed))

    if errors:
        print()
        for e in errors:
            print("ERROR:", e)
        print("FAIL: {} real error(s)".format(len(errors)))
        raise SystemExit(1)

    print("PASS: in-reach all prime; out-of-reach leftovers each carry the 未分解 warning")


if __name__ == "__main__":
    main()
