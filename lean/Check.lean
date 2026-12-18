import Framework

open LaoChen.Charter

#print axioms prime_mod_six
#print axioms not_prime_of_bad_channel
#print axioms channel_B_mod3
#print axioms channel_A_mod3
#print axioms sq_gt_sqrt
#print axioms trivial_pair
#print axioms pair_odd
#print axioms amax_sq_bound
#print axioms amax_attained
#print axioms sqrt_le_of_le_sq
#print axioms le_sqrt_of_sq_le
#print axioms window_width
#print axioms window_width_minFac
#print axioms window_le_half
#print axioms fingerprint_eq_of_modEq
#print axioms fingerprint_card_le
#print axioms group_does_not_change_orbit
#print axioms three_dvd_of_sq_mod_three_zero
#print axioms three_dvd_b_of_mod_six_one
#print axioms three_dvd_a_of_mod_six_five
#print axioms sq_mod_eight
#print axioms sq_three_mod_24
#print axioms sq_three_mod_24_of_odd
#print axioms nine_dvd_sq_of_three_dvd
#print axioms orbit_mod_nine
#print axioms group_A_stride
#print axioms group_B_stride
#print axioms card_multiples_of_three
#print axioms stride_ratio

-- 抽样自检：分组读数
#eval (channelOf 7, channelOf 11, channelOf 13, channelOf 15, channelOf 21)
-- 抽样自检：指纹只依赖 mod 144
#eval (fingerprint 1000001 == fingerprint (1000001 % 144))
-- 抽样自检：三通道实测（k=0..11）
#eval ((List.range 12).map (fun k => (3 * k) ^ 2 % 24))
-- 抽样自检：区间计数，n=6 → 区间 [0,18) 内 3 的倍数应为 6 个
#eval ((Finset.range 18).filter (fun x => 3 ∣ x)).card
#print axioms scanA_length
#print axioms scanB_length
#print axioms scanA_span
#print axioms scanA_complete
#print axioms scanB_complete
#print axioms scanB_mod_nine
#print axioms scanA_mod_nine
-- 抽样自检：A 组候选序列，a0=3, n=5 → 3,6,9,12,15
#eval scanA 3 5
-- 抽样自检：B 组候选序列，b0=3, n=4 → 3,6,9,12
#eval scanB 3 4
#print axioms scanB_covers
#print axioms scanA_covers

/-! ### 指纹分层自检（模 24 / 48 / 144 三层，别混）

- 四模 `{6,8,12,24}`：最小公共底是 **24**（`6|24`、`8|24`、`12|24`）。用 48 也可（是 24 的倍数），但 24 已足够。
- 五模加 `36`：底变成 `lcm(24,36)=72`。
- 六模加 `48`：底是 `lcm(24,36,48)=144`（= T45）。
- **48 定不了六模**：`36 ∤ 48`，`N=0, M=48` 即反例。差 48 的两个数，六个模里有五个相同、只有 `mod36` 不同。
-/

-- 四模的最小底是 24：每个模都整除 24，且 (n % 24) % m = n % m
#eval [6, 8, 12, 24].all (fun m => 24 % m == 0)
  && (List.range 96).all (fun n => [6, 8, 12, 24].all (fun m => n % 24 % m == n % m))

-- 差 48：五个模相同、mod36 不同 → 指纹不同；差 144 → 指纹相同
#eval (fingerprint 48 == fingerprint 96, fingerprint 48 == fingerprint 192)

-- 模 48 同余但模 36 不同余（0 与 48）
#eval ((0 : Nat) % 48 == 48 % 48, (0 : Nat) % 36 == 48 % 36)

