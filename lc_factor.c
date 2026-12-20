/* ==========================================================================
 *  lc_factor.c
 *  Lao Chen's modular orbit decomposition -- general integer factorisation
 *
 *  Criterion (orbit theorem):
 *      N > 3, N odd, gcd(N,6) = 1.
 *      N is composite  <=>  exists b with b^2 = N - 1 (mod 3)
 *                           and a^2 = N + b^2, a - b > 1.
 *
 *  Channel split (three-orbit pinning):
 *      N = 1 (mod 6)  ->  B channel, 3 | b,  b = 3t,  a^2 = N + 9 t^2
 *      N = 5 (mod 6)  ->  A channel, 3 | a,  a = 3s,  b^2 = 9 s^2 - N
 *  Both sequences advance with step 3, so the candidate density is 1/3.
 *
 *  Gate stack:
 *      entry : mod 9 quadratic-residue test on the free variable
 *      loop  : mod 5, 7, 11, 13 residue-class gates
 *
 *  Range  : 3 < N < 2^125  (<= 37 decimal digits)
 *  Build  : gcc -O2 -std=gnu11 -o lc_factor lc_factor.c
 *
 *  Console output is UTF-8 (SetConsoleOutputCP) so Chinese labels render.
 * ========================================================================== */

#define _CRT_SECURE_NO_WARNINGS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#ifdef _WIN32
#include <windows.h>
#endif

typedef unsigned __int128 u128;
typedef unsigned long long   u64;

#define U128_MAX  (~(u128)0)
#define N_LIMIT   ((u128)1 << 125)      /* supported ceiling for N       */
#define GATE_N 4

static const int GATE_Q[GATE_N] = { 5, 7, 11, 13 };
static unsigned char gate_tab[GATE_N][16];

/* ------------------------------------------------------------------ */
/* console                                                            */
/* ------------------------------------------------------------------ */
static void console_utf8(void)
{
#ifdef _WIN32
    SetConsoleOutputCP(65001);
    SetConsoleCP(65001);
#endif
}

/* ------------------------------------------------------------------ */
/* u128 <-> text                                                      */
/* ------------------------------------------------------------------ */
static void u128_str(u128 v, char *buf)
{
    char tmp[48];
    int n = 0, i;
    if (v == 0) { buf[0] = '0'; buf[1] = 0; return; }
    while (v) { tmp[n++] = (char)('0' + (int)(v % 10)); v /= 10; }
    for (i = 0; i < n; ++i) buf[i] = tmp[n - 1 - i];
    buf[n] = 0;
}

static const char *s128(u128 v)
{
    static char ring[4][48];
    static int slot = 0;
    char *b = ring[slot];
    slot = (slot + 1) & 3;
    u128_str(v, b);
    return b;
}

static int parse_u128(const char *s, u128 *out)
{
    u128 v = 0;
    int any = 0;
    while (*s == ' ' || *s == '\t') ++s;
    if (*s == '+') ++s;
    for (; *s; ++s) {
        unsigned d;
        if (*s < '0' || *s > '9') break;
        d = (unsigned)(*s - '0');
        if (v > (U128_MAX - d) / 10) return 0;
        v = v * 10 + d;
        any = 1;
    }
    if (!any) return 0;
    *out = v;
    return 1;
}

/* ------------------------------------------------------------------ */
/* 256-bit accumulator (only what the scan needs)                     */
/* ------------------------------------------------------------------ */
typedef struct { u128 hi, lo; } u256;

static u256 mul_u128(u128 a, u128 b)
{
    u64 a0 = (u64)a, a1 = (u64)(a >> 64);
    u64 b0 = (u64)b, b1 = (u64)(b >> 64);
    u128 p00 = (u128)a0 * b0;
    u128 p01 = (u128)a0 * b1;
    u128 p10 = (u128)a1 * b0;
    u128 p11 = (u128)a1 * b1;
    u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10;
    u256 r;
    r.lo = ((u128)(u64)p00) | (((u128)(u64)mid) << 64);
    r.hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    return r;
}

static u256 add_u256_u128(u256 a, u128 b)
{
    u256 r;
    r.lo = a.lo + b;
    r.hi = a.hi + (r.lo < a.lo ? 1 : 0);
    return r;
}

static u256 sub_u256_u128(u256 a, u128 b)
{
    u256 r;
    u128 old = a.lo;
    r.lo = a.lo - b;
    r.hi = a.hi - (old < b ? 1 : 0);
    return r;
}

static int cmp_u256(u256 a, u256 b)
{
    if (a.hi != b.hi) return a.hi < b.hi ? -1 : 1;
    if (a.lo != b.lo) return a.lo < b.lo ? -1 : 1;
    return 0;
}

/* ------------------------------------------------------------------ */
/* integer square roots                                               */
/* ------------------------------------------------------------------ */
/* floor(sqrt(n)) for n < 2^126 */
static u128 isqrt128(u128 n)
{
    int bits = 0;
    u128 t = n, x;
    if (n == 0) return 0;
    while (t) { t >>= 1; ++bits; }
    x = (u128)1 << ((bits + 1) / 2);
    for (;;) {
        u128 y = (x + n / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    while (x * x > n) --x;
    return x;
}

/* floor(sqrt(n)) for a 256-bit n, result fits in 128 bits.
 * Digit-by-digit; the running remainder needs 130 bits, so it is kept in a
 * u256 (hi is 0 or 1 in practice) instead of a u128 -- shifting a u128
 * remainder left by 2 would wrap. */
static u128 isqrt_u256(u256 n)
{
    u128 res = 0;
    u256 rem;
    int i;
    rem.hi = 0;
    rem.lo = 0;
    for (i = 127; i >= 0; --i) {
        int pos = 2 * i;
        unsigned bits;
        u128 cand;
        rem.hi = (rem.hi << 2) | (rem.lo >> 126);
        rem.lo <<= 2;
        if (pos < 128) bits = (unsigned)((n.lo >> pos) & 3);
        else           bits = (unsigned)((n.hi >> (pos - 128)) & 3);
        rem.lo |= bits;
        res <<= 1;
        cand = (res << 1) | 1;          /* 2 * new_res + 1 */
        if (rem.hi > 0 || rem.lo >= cand) {
            u128 old = rem.lo;
            rem.lo -= cand;
            if (rem.hi) rem.hi -= (old < cand ? 1 : 0);
            res |= 1;
        }
    }
    return res;
}

/* ------------------------------------------------------------------ */
/* modular arithmetic on 128-bit values (safe for m < 2^126)          */
/* ------------------------------------------------------------------ */
static u128 mulmod(u128 a, u128 b, u128 m)
{
    u128 r = 0;
    a %= m;
    while (b) {
        if (b & 1) { r += a; if (r >= m) r -= m; }
        b >>= 1;
        a <<= 1; if (a >= m) a -= m;
    }
    return r;
}

static u128 powmod(u128 a, u128 e, u128 m)
{
    u128 r = 1 % m;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}

static const u64 MR_BASE[12] = { 2,3,5,7,11,13,17,19,23,29,31,37 };

/* Miller-Rabin with the first 12 prime bases.
 * For N < 3.3e24 this is deterministic; above that it is a strong
 * probable-prime test and the label "probable prime" is used. */
static int is_probable_prime(u128 n)
{
    u128 d;
    int s = 0, i, j;
    if (n < 2) return 0;
    for (i = 0; i < 12; ++i) {
        if (n % MR_BASE[i] == 0) return n == MR_BASE[i];
    }
    d = n - 1;
    while (!(d & 1)) { d >>= 1; ++s; }
    for (i = 0; i < 12; ++i) {
        u128 a = MR_BASE[i] % n;
        u128 x = powmod(a, d, n);
        int witness = 1;
        if (x == 1 || x == n - 1) continue;
        for (j = 1; j < s; ++j) {
            x = mulmod(x, x, n);
            if (x == n - 1) { witness = 0; break; }
        }
        if (witness) return 0;
    }
    return 1;
}

/* ------------------------------------------------------------------ */
/* quadratic-residue gates                                            */
/* ------------------------------------------------------------------ */
static int qr_mod(int v, int q)
{
    int x;
    v = ((v % q) + q) % q;
    for (x = 0; x < q; ++x) if ((x * x) % q == v) return 1;
    return 0;
}

static int qr_mod9(int v)
{
    v = ((v % 9) + 9) % 9;
    return v == 0 || v == 1 || v == 4 || v == 7;
}

/* isA = 1 : A channel, d = 9 s^2 - N  (free variable s)
 * isA = 0 : B channel, d = N + 9 t^2  (free variable t) */
static void build_gates(u128 N, int isA)
{
    int g, r, q;
    for (g = 0; g < GATE_N; ++g) {
        int nmod;
        q = GATE_Q[g];
        nmod = (int)(N % (u128)q);
        memset(gate_tab[g], 0, sizeof(gate_tab[g]));
        for (r = 0; r < q; ++r) {
            int v;
            if (isA) v = (9 * r * r - nmod) % q;
            else     v = (nmod + 9 * r * r) % q;
            gate_tab[g][r] = (unsigned char)qr_mod(v, q);
        }
    }
}

/* ------------------------------------------------------------------ */
/* scan statistics                                                    */
/* ------------------------------------------------------------------ */
typedef struct {
    unsigned long long cand;          /* candidates examined           */
    unsigned long long pass[GATE_N + 1]; /* pass[i] = survived gate i  */
    unsigned long long roots;         /* exact squares confirmed       */
} ScanStats;

/* ------------------------------------------------------------------ */
/* A channel: N = 5 (mod 6), a = 3s, b^2 = 9 s^2 - N                   */
/* ------------------------------------------------------------------ */
typedef struct {
    int found;
    u128 a, b;
    u128 steps;
} ScanResult;

static ScanResult scan_A(u128 N, u128 max_steps, ScanStats *st, int verbose)
{
    ScanResult rs;
    u128 r, s0, s;
    int rm[GATE_N];
    int g;

    rs.found = 0; rs.a = 0; rs.b = 0; rs.steps = 0;
    memset(st, 0, sizeof(*st));

    /* entry gate: b^2 = -N (mod 9) must be a quadratic residue mod 9 */
    if (!qr_mod9((int)((9 - (N % 9)) % 9))) {
        if (verbose) printf("    入口闸（模 9）：(-N) mod 9 非二次剩余 -> A 通道无解\n");
        return rs;
    }
    if (verbose) {
        printf("    入口闸（模 9）：(-N) mod 9 = %d，属二次剩余集 {0,1,4,7} -> 通过\n",
               (int)((9 - (N % 9)) % 9));
    }

    r = isqrt128(N);
    if (r * r < N) ++r;
    s0 = (r + 2) / 3;                 /* a = 3 s >= ceil(sqrt N) */

    build_gates(N, 1);
    for (g = 0; g < GATE_N; ++g) rm[g] = (int)(s0 % (u128)GATE_Q[g]);

    for (s = s0; rs.steps < max_steps; ++s, ++rs.steps) {
        u128 a = 3 * s;
        u256 d = sub_u256_u128(mul_u128(a, a), N);
        int survived = 1;

        st->cand++;
        st->pass[0]++;
        for (g = 0; g < GATE_N; ++g) {
            if (!survived) break;
            if (gate_tab[g][rm[g]]) st->pass[g + 1]++;
            else survived = 0;
        }
        for (g = 0; g < GATE_N; ++g) rm[g] = (rm[g] + 1) % GATE_Q[g];
        if (!survived) continue;

        {
            u128 w = isqrt_u256(d);
            if (cmp_u256(mul_u128(w, w), d) == 0) {
                st->roots++;
                if (w + 1 < a) {       /* a - b > 1, non-trivial */
                    rs.found = 1; rs.a = a; rs.b = w;
                    return rs;
                }
            }
        }
    }
    return rs;
}

/* ------------------------------------------------------------------ */
/* B channel: N = 1 (mod 6), b = 3t, a^2 = N + 9 t^2                   */
/* ------------------------------------------------------------------ */
static ScanResult scan_B(u128 N, u128 max_steps, ScanStats *st, int verbose)
{
    ScanResult rs;
    u128 t, t0 = 0;
    int rm[GATE_N];
    int g;

    rs.found = 0; rs.a = 0; rs.b = 0; rs.steps = 0;
    memset(st, 0, sizeof(*st));

    if (!qr_mod9((int)(N % 9))) {
        if (verbose) printf("    入口闸（模 9）：N mod 9 非二次剩余 -> B 通道无解\n");
        return rs;
    }
    if (verbose) {
        printf("    入口闸（模 9）：N mod 9 = %d，属二次剩余集 {0,1,4,7} -> 通过\n",
               (int)(N % 9));
    }

    build_gates(N, 0);
    for (g = 0; g < GATE_N; ++g) rm[g] = 0;

    for (t = t0; rs.steps < max_steps; ++t, ++rs.steps) {
        u128 b = 3 * t;
        u256 d = add_u256_u128(mul_u128(b, b), N);
        int survived = 1;
        u128 w;

        st->cand++;
        st->pass[0]++;
        for (g = 0; g < GATE_N; ++g) {
            if (!survived) break;
            if (gate_tab[g][rm[g]]) st->pass[g + 1]++;
            else survived = 0;
        }
        for (g = 0; g < GATE_N; ++g) rm[g] = (rm[g] + 1) % GATE_Q[g];
        if (!survived) continue;

        w = isqrt_u256(d);
        if (cmp_u256(mul_u128(w, w), d) == 0) {
            st->roots++;
            if (w > b + 1) {           /* a - b > 1 */
                rs.found = 1; rs.a = w; rs.b = b;
                return rs;
            }
        }
    }
    return rs;
}

/* ------------------------------------------------------------------ */
/* small-factor stripping                                             */
/* ------------------------------------------------------------------ */
static u128 g_limit = 100000;

static void strip_small(u128 *n, u128 *fac, int *nf, int maxf)
{
    u128 N = *n, d;
    while (N > 1 && (N % 2) == 0) { if (*nf < maxf) fac[(*nf)++] = 2; N /= 2; }
    while (N > 1 && (N % 3) == 0) { if (*nf < maxf) fac[(*nf)++] = 3; N /= 3; }
    for (d = 5; d <= g_limit && d * d <= N; d += 2) {
        if (d % 3 == 0) continue;
        while (N > 1 && (N % d) == 0) { if (*nf < maxf) fac[(*nf)++] = d; N /= d; }
    }
    *n = N;
}

/* ------------------------------------------------------------------ */
/* recursive factorisation                                            */
/* ------------------------------------------------------------------ */
static u128 g_max_steps = 200000000ULL;
static u128 g_factors[128];
static int   g_nf = 0;
static double g_elapsed = 0.0;

static void push_factor(u128 f)
{
    if (g_nf < 128) g_factors[g_nf++] = f;
}

static void factor_rec(u128 N, int depth, int verbose, const char *tag)
{
    u128 p = 0, q = 0, rem = N;
    int nf = 0, i;
    u128 small[64];
    clock_t t0;
    ScanStats st;
    ScanResult rs;

    if (N <= 1) return;
    if (N <= 3 || is_probable_prime(N)) {
        push_factor(N);
        if (verbose) printf("%s%s（终判）\n", tag, s128(N));
        return;
    }

    /* strip small primes */
    strip_small(&rem, small, &nf, 64);
    if (nf) {
        if (verbose) {
            printf("%s[1] 小因子剥离  上限 %s\n%s    剥出：", tag, s128(g_limit), tag);
            for (i = 0; i < nf; ++i) printf("%s%s", i ? " × " : "", s128(small[i]));
            printf("  →  剩余 %s\n", s128(rem));
        }
        for (i = 0; i < nf; ++i) push_factor(small[i]);
    }
    if (rem == 1) return;
    if (is_probable_prime(rem)) {
        push_factor(rem);
        if (verbose) printf("%s    剩余 %s 判为 probable prime\n", tag, s128(rem));
        return;
    }

    /* channel selection */
    if (rem % 6 == 1) {
        if (verbose) printf("%s[2] 通道 B（N ≡ 1 mod 6）：b = 3t，a² = N + 9t²\n", tag);
        t0 = clock();
        rs = scan_B(rem, g_max_steps, &st, verbose);
        g_elapsed += (double)(clock() - t0) / CLOCKS_PER_SEC;
    } else {
        if (verbose) printf("%s[2] 通道 A（N ≡ 5 mod 6）：a = 3s，b² = 9s² − N\n", tag);
        t0 = clock();
        rs = scan_A(rem, g_max_steps, &st, verbose);
        g_elapsed += (double)(clock() - t0) / CLOCKS_PER_SEC;
    }

    if (verbose) {
        int g;
        printf("%s    步数 %s\n", tag, s128(rs.steps));
        printf("%s    闸门统计（逐阶，击杀率相对进入该闸的候选）\n", tag);
        printf("%s      候选总数            %llu\n", tag, st.cand);
        for (g = 0; g < GATE_N; ++g) {
            unsigned long long in = st.pass[g];
            unsigned long long out = st.pass[g + 1];
            double kill = in ? 100.0 * (double)(in - out) / (double)in : 0.0;
            printf("%s      模 %-2d  进入 %10llu  通过 %10llu  击杀 %6.2f%%\n",
                   tag, GATE_Q[g], in, out, kill);
        }
        printf("%s      精确开方次数        %llu\n", tag, st.pass[GATE_N]);
    }

    if (!rs.found) {
        printf("%s    扫描未命中（步数上限 %s），剩余 %s 未分解\n",
               tag, s128(g_max_steps), s128(rem));
        push_factor(rem);            /* kept as an unfactored composite */
        return;
    }

    p = rs.a - rs.b;
    q = rs.a + rs.b;
    if (verbose) {
        printf("%s[3] 命中  a = %s  b = %s   a−b = %s   a+b = %s\n",
               tag, s128(rs.a), s128(rs.b), s128(p), s128(q));
    }
    if (p <= 1 || mul_u128(p, q).hi != 0 || mul_u128(p, q).lo != rem) {
        /* never recurse on a pair that does not multiply back to rem */
        printf("%s    内部校验失败：a−b、a+b 不构成 rem 的因子对，已中止\n", tag);
        push_factor(rem);
        return;
    }
    factor_rec(p, depth + 1, verbose, tag);
    factor_rec(q, depth + 1, verbose, tag);
}

/* ------------------------------------------------------------------ */
/* comparison sort for the factor list                                */
/* ------------------------------------------------------------------ */
static int cmp_u128(const void *x, const void *y)
{
    u128 a = *(const u128 *)x, b = *(const u128 *)y;
    return (a > b) - (a < b);
}

/* ------------------------------------------------------------------ */
/* one full report                                                    */
/* ------------------------------------------------------------------ */
static void run_one(u128 N, int verbose)
{
    clock_t t0;
    int i;
    char buf[48];

    g_nf = 0;
    g_elapsed = 0.0;

    u128_str(N, buf);
    printf("==================================================\n");
    printf("N = %s   （%d 位十进制）\n", buf, (int)strlen(buf));
    if (N < 4) {
        printf("N 过小，N > 3 才有轨道判据意义。\n");
        return;
    }
    t0 = clock();
    factor_rec(N, 0, verbose, "  ");

    qsort(g_factors, (size_t)g_nf, sizeof(u128), cmp_u128);
    printf("  结果：");
    for (i = 0; i < g_nf; ++i) printf("%s%s", i ? " × " : "", s128(g_factors[i]));
    printf("\n");
    printf("  总耗时 %.3f s（轨道扫描 %.3f s），因子数 %d\n",
           (double)(clock() - t0) / CLOCKS_PER_SEC, g_elapsed, g_nf);
    printf("\n");
}

/* ------------------------------------------------------------------ */
/* main                                                               */
/* ------------------------------------------------------------------ */
int main(int argc, char **argv)
{
    int i, verbose = 1;
    u128 val;
    int have = 0;

    console_utf8();
    setvbuf(stdout, NULL, _IONBF, 0);

    for (i = 1; i < argc; ++i) {
        if (strncmp(argv[i], "--limit=", 8) == 0) {
            u128 t;
            if (parse_u128(argv[i] + 8, &t)) g_limit = t;
        } else if (strncmp(argv[i], "--steps=", 8) == 0) {
            u128 t;
            if (parse_u128(argv[i] + 8, &t)) g_max_steps = t;
        } else if (strcmp(argv[i], "--quiet") == 0) {
            verbose = 0;
        } else if (parse_u128(argv[i], &val)) {
            have = 1;
            break;
        }
    }

    printf("老陈模幂轨道分解 · 通用整数分解\n");
    printf("判据：N>3 奇、gcd(N,6)=1 时，N 合数 ⇔ 存在 b，b² ≡ N−1 (mod 3) 且 a² = N+b²、a−b>1\n");
    printf("通道：N≡1 (mod 6) 走 B 组 b=3t；N≡5 (mod 6) 走 A 组 a=3s；跳步步长恒为 3\n");
    printf("闸门：入口模 9 二次剩余，循环模 5/7/11/13\n");
    printf("范围：3 < N < 2^125（≤ 37 位十进制）\n");
    printf("\n");

    if (have) {
        if (val >= N_LIMIT) {
            printf("输入超出支持范围（≥ 2^125），请缩小规模。\n");
            return 2;
        }
        run_one(val, verbose);
        return 0;
    }

    {
        char line[128];
        printf("逐行输入十进制整数（空行或 Ctrl+Z 结束）：\n");
        while (fgets(line, sizeof(line), stdin)) {
            char *p = line;
            while (*p == ' ' || *p == '\t') ++p;
            if (*p == '\n' || *p == '\r' || *p == 0) break;
            if (!parse_u128(p, &val)) { printf("解析失败：%s", line); continue; }
            if (val >= N_LIMIT) { printf("超出范围（≥ 2^125）：%s", line); continue; }
            run_one(val, verbose);
        }
    }
    return 0;
}
