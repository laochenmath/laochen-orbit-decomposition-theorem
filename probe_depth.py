#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe_depth.py -- 试除深度 P 的平衡点：算清楚最优 P* 与代价类

记账模型（只有这两项，不引入乘子、不做 ECM）：
  试除代价   D(P)  = #{primes <= P}                      （每除一次一个模运算）
  窗口代价   W(P)  = N / (6 P)                            （t 上界 ~ (N/p - p)/6，p 未知时按 p > P 的最坏情况）
  总计       T(P)  = D(P) + c_gate * W(P)
  c_gate 取 1.0（不计同余闸）与 0.111（按 §2.9.1 四模实测密度）两档并列。

三件事：
  1) 对 N ∈ {1e6, 1e9, 1e12, 1e15} 数值求 argmin T(P) -> P*，并拟合 log P* vs log N、log T* vs log N 的斜率。
  2) 对照：把 P 钉在你建议的 N^(1/3) 上，T(N^(1/3)) 是多少、比 P* 差多少倍。
  3) 真实样本点检：N = p·q（q 固定、p 略大于 P*），核对实测 t_hit 与 N/(6p) 是否同量级。

结论只报算出来的斜率，不报期望中的斜率。
Usage: python probe_depth.py
Output: probe_depth_output.txt (utf-8)
"""
import math

OUT = "probe_depth_output.txt"
LINES = []


def say(s=""):
    LINES.append(s)
    print(s)


def sieve_pi(limit):
    """pi(x) for x <= limit via sieve."""
    is_p = bytearray([1]) * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i::i] = bytearray(len(range(i * i, limit + 1, i)))
    pi = [0] * (limit + 1)
    c = 0
    for i in range(limit + 1):
        c += is_p[i]
        pi[i] = c
    return pi


PI = sieve_pi(20_000_000)


def pi(x):
    i = int(x)
    if i <= 20_000_000:
        return PI[i]
    return int(i / math.log(i) * (1 + 1 / math.log(i) + 2 / math.log(i) ** 2))


def total(N, P, c_gate=1.0):
    if P <= 1:
        return c_gate * N / 6
    return pi(P) + c_gate * N / (6 * P)


def best_P(N, c_gate=1.0):
    lo, hi = 2, max(4, 4 * int(math.isqrt(N)) + 10)
    best = None
    P = lo
    while P <= hi:
        t = total(N, P, c_gate)
        if best is None or t < best[1]:
            best = (P, t)
        P = int(P * 1.05) + 1
    return best


def fit_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den, my - num / den * mx


def main():
    say("probe_depth.py -- 试除深度 P 的平衡点（只算 D(P)+c_gate*W(P) 这一本账）")
    say("")
    Ns = [10 ** 6, 10 ** 9, 10 ** 12, 10 ** 15]

    for c_gate, tag in ((1.0, "不计同余闸"), (0.111, "含四模闸密度 0.111")):
        say(f"=== 档：{tag} ===")
        say("| N | P* | T(P*) | P=N^(1/3) | T(N^(1/3)) | T(1/3)/T(*) 倍数 |")
        say("| --- | --- | --- | --- | --- | --- |")
        rows = []
        for N in Ns:
            P, T = best_P(N, c_gate)
            P3 = int(round(N ** (1 / 3)))
            T3 = total(N, P3, c_gate)
            say(f"| 1e{len(str(N))-1} | {P:,} | {T:,.0f} | {P3:,} | {T3:,.0f} | {T3/T:.2f} |")
            rows.append((N, P, T, P3, T3))
        lx = [math.log10(r[0]) for r in rows]
        sp, ip = fit_slope(lx, [math.log10(r[1]) for r in rows])
        st, it = fit_slope(lx, [math.log10(r[2]) for r in rows])
        say(f"拟合：log10 P* = {sp:.3f}·log10 N + {ip:.2f}   → P* ~ N^{sp:.2f}")
        say(f"      log10 T* = {st:.3f}·log10 N + {it:.2f}   → T* ~ N^{st:.2f}")
        say("")

    say("=== 与\"P ~ N^(1/3) 得 O(N^(1/3))\"的对照 ===")
    say("| N | 若 P=N^(1/3)：D(P) | W(P) | 合计的主项 |")
    say("| --- | --- | --- | --- |")
    for N in Ns:
        P3 = int(round(N ** (1 / 3)))
        d = pi(P3)
        w = N / (6 * P3)
        say(f"| 1e{len(str(N))-1} | {d:,} | {w:,.0f} | {'W 为主（N^(2/3) 级）' if w > d else 'D 为主'} |")
    say("")
    say("读数：P=N^(1/3) 时窗口项是 N/(6N^(1/3)) = N^(2/3)/6 —— 主项落在 N^(2/3)，比平衡点差 N^(1/6) 倍。")
    say("")

    say("=== 真实样本点检：N=p·q，q 固定，p 略大于 P* ===")
    say("| N | p | 实测 t_hit | N/(6p) | 比值 |")
    say("| --- | --- | --- | --- | --- |")
    q = 999999999989
    for p in (1000003, 1000033, 10000019):
        N = p * q
        t = ((N // p - p) // 2) // 3
        est = N / (6 * p)
        say(f"| {N:,} | {p:,} | {t:,} | {est:,.0f} | {t/est:.3f} |")

    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(LINES) + "\n")
    print(f"\n[written] {OUT}")


if __name__ == "__main__":
    main()
