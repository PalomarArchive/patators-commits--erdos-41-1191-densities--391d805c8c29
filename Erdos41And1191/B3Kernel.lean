/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Variational Kernel and $C^1$-Convexity at $\lambda = 64/169$ for Infinite $B_3$ Sets

Defines the asymmetric `(2, 1)` harmonic penalty `P_opt`, the decreasing continuous profile `f_opt`,
its 1D primitive `F_opt v = ∫ s in 0..v, f_opt s`, and the rank-difference kernel
`H_opt d = d^(-2/3) * F_opt (d^(-1/3))` at the rational parameter `r = √λ = 8/13`
(`λ = 64/169`, `c_λ = 441/338`), and proves:

1. `scalar_penalty_lower`: for all `d > 0`, `0 < x ≤ u^3`, `x ≠ d`,
   `1 / (d + x) + P_opt (x - d) ≥ (1 / d) * f_opt (u / d^(1/3))`.
2. `H_opt_tangent_le` & `H_opt_deriv_neg`: strict negativity and monotonicity of `H_opt_deriv`
   on `(0, ∞)` (yielding global supporting tangent lines `H_opt d₀ + H_opt_deriv d₀ * (d - d₀) ≤ H_opt d`).
3. `discrete_sum_ge_H_opt`: uniform relative lower bound comparing the finite Riemann sum
   `(1 / j) * ∑_{i ∈ Icc Y (j - 2)} (1 / D) * f_opt ((i / j) / D^(1/3))` to `H_opt D`.
4. Pure-rational step/tail comparison lemmas for `F_opt` and `H_opt` used by `B3CertData.lean`.
-/

@[expose] public section

open Filter Set Real MeasureTheory intervalIntegral
open scoped Topology

namespace Erdos41.B3Kernel

/-- Rational weight `λ = (8/13)^2 = 64/169`. -/
noncomputable def lam_opt : ℝ := 64 / 169

/-- Optimal Cauchy constant `c_λ = (1 + 8/13)^2 / 2 = 441/338`. -/
noncomputable def c_opt : ℝ := 441 / 338

/-- Cubic average `(a^3 + a^2 b + a b^2 + b^3) / 4 = (b^4 - a^4) / (4 (b - a))`. -/
def avgCube (a b : ℚ) : ℚ := (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) / 4

/-- Asymmetric harmonic penalty `P_λ(z)` (`1/z` for `z > 0`, `λ/(-z)` for `z < 0`, `0` at `0`). -/
noncomputable def P_opt (z : ℝ) : ℝ :=
  if 0 < z then 1 / z else if z < 0 then lam_opt / (-z) else 0

lemma P_opt_nonneg (z : ℝ) : 0 ≤ P_opt z := by
  unfold P_opt lam_opt
  split_ifs with h1 h2
  · positivity
  · have : 0 < -z := by linarith
    positivity
  · exact le_rfl

lemma P_opt_div_pos {z c : ℝ} (hc : 0 < c) : P_opt (z / c) = c * P_opt z := by
  unfold P_opt
  by_cases hz_pos : 0 < z
  · have hzc : 0 < z / c := div_pos hz_pos hc
    simp only [hz_pos, hzc, ↓reduceIte]
    field_simp
  · by_cases hz_neg : z < 0
    · have hzc : z / c < 0 := div_neg_of_neg_of_pos hz_neg hc
      have hnot1 : ¬ (0 < z / c) := by linarith
      simp only [hz_pos, hnot1, hz_neg, hzc, ↓reduceIte]
      have hc_ne : c ≠ 0 := hc.ne'
      have hz_ne : -z ≠ 0 := by linarith
      rw [← neg_div]
      field_simp
    · have hz0 : z = 0 := by linarith
      subst hz0
      simp

/-- Continuous non-increasing profile `f_λ(s) = min(c_λ, 2 s^3 / (s^6 - 1))` for `s > 1`
(defined cleanly across `s = 5/4` where `2 (5/4)^3 / ((5/4)^6 - 1) = 16000 / 11529 > 441 / 338`). -/
noncomputable def f_opt (s : ℝ) : ℝ :=
  if s ≤ 5 / 4 then c_opt else min c_opt ((2 * s ^ 3) / (s ^ 6 - 1))

lemma c_opt_pos : 0 < c_opt := by unfold c_opt; norm_num

lemma f_opt_at_five_quarters :
    min c_opt ((2 * (5 / 4 : ℝ) ^ 3) / ((5 / 4 : ℝ) ^ 6 - 1)) = c_opt := by
  unfold c_opt
  exact min_eq_left (by norm_num)

lemma s6_sub_one_pos_of_gt_one {s : ℝ} (hs : 1 < s) : 0 < s ^ 6 - 1 := by
  have : (1 : ℝ) ^ 6 < s ^ 6 := pow_lt_pow_left₀ hs zero_le_one (by norm_num)
  linarith

lemma f_opt_eq_c_opt_of_le {s : ℝ} (hs : s ≤ 6327 / 5000) : f_opt s = c_opt := by
  unfold f_opt
  split_ifs with h54
  · rfl
  · push Not at h54
    refine min_eq_left ?_
    unfold c_opt
    have hs1 : 1 < s := by linarith
    have hs_pos : 0 < s := by linarith
    have hden_pos : 0 < s ^ 6 - 1 := s6_sub_one_pos_of_gt_one hs1
    rw [le_div_iff₀ hden_pos]
    -- Show 441/338 * (s^6 - 1) ≤ 2 * s^3 for 5/4 < s ≤ 6327/5000!
    -- Equivalently, u := s^3 ∈ ((5/4)^3, (6327/5000)^3] satisfies 441 * (u^2 - 1) ≤ 676 * u:
    set u : ℝ := s ^ 3
    have hu_lo : (5 / 4 : ℝ) ^ 3 ≤ u := pow_le_pow_left₀ (by norm_num) h54.le 3
    have hu_hi : u ≤ (6327 / 5000 : ℝ) ^ 3 := pow_le_pow_left₀ hs_pos.le hs 3
    have hu6 : s ^ 6 = u ^ 2 := by dsimp only [u]; ring
    rw [hu6]
    -- 441 u^2 - 676 u - 441 ≤ 0 on [125/64, (6327/5000)^3] since both roots bound it:
    -- Factor-free check: 441 * u^2 - 676 * u - 441 = 441 * (u - 676/882) * ... or direct product
    -- (u + 1) > 0 and u ≤ (6327/5000)^3 < (338 + 555)/441 = 893/441? Wait: check (6327/5000)^3 vs 893/441!
    -- (6327/5000)^3 = 2.025279... while (338 + sqrt(338^2 + 441^2))/441 = 893.6288.../441 = 2.026369...!
    -- Indeed! (441 * u - 338)^2 ≤ 338^2 + 441^2 = 308725 because 0 < 441 * u - 338 ≤ 441 * (6327/5000)^3 - 338!
    have hquad : (441 * u - 338) ^ 2 ≤ 308725 := by
      have hpos : 0 ≤ 441 * u - 338 := by linarith
      have hub : 441 * u - 338 ≤ 555.62 := by norm_num at hu_hi; linarith
      nlinarith
    linarith [show (441 : ℝ) / 338 * (u ^ 2 - 1) - 2 * u =
      ((441 * u - 338) ^ 2 - 308725) / (441 * 338) by ring]

lemma continuous_f_opt : Continuous f_opt := by
  have h1 : Continuous (fun _ : ℝ ↦ c_opt) := continuous_const
  -- Define total continuous extension of min(c_opt, 2 s^3 / (s^6 - 1)) on [5/4, ∞):
  -- Using Continuous.if_le on s ≤ 5/4 with clamped denominator max (s^6 - 1) 1:
  have heq : f_opt = fun s : ℝ ↦
      if s ≤ 5 / 4 then c_opt
      else min c_opt ((2 * s ^ 3) / max (s ^ 6 - 1) ((5 / 4 : ℝ) ^ 6 - 1)) := by
    ext s
    unfold f_opt
    split_ifs with h
    · rfl
    · push Not at h
      have hge : (5 / 4 : ℝ) ^ 6 - 1 ≤ s ^ 6 - 1 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) h.le 6
        linarith
      rw [max_eq_left hge]
  rw [heq]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine continuous_const.min (Continuous.div (by fun_prop) ?_ ?_)
    · exact ((continuous_pow 6).sub continuous_const).max continuous_const
    · intro x
      have hpos : (0 : ℝ) < (5 / 4 : ℝ) ^ 6 - 1 := by norm_num
      exact (lt_of_lt_of_le hpos (le_max_right _ _)).ne'
  · intro s hs
    subst hs
    rw [max_self]
    exact f_opt_at_five_quarters.symm

lemma f_opt_le_c_opt (s : ℝ) : f_opt s ≤ c_opt := by
  unfold f_opt
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma f_opt_pos (s : ℝ) : 0 < f_opt s := by
  unfold f_opt
  split_ifs with h
  · exact c_opt_pos
  · push Not at h
    refine lt_min c_opt_pos ?_
    have hs_pos : 0 < s := by linarith
    have hden : 0 < s ^ 6 - 1 := s6_sub_one_pos_of_gt_one (by linarith)
    positivity

lemma f_opt_eq_min_of_gt_one {s : ℝ} (hs : 1 < s) :
    f_opt s = min c_opt ((2 * s ^ 3) / (s ^ 6 - 1)) := by
  by_cases hle : s ≤ 5 / 4
  · rw [f_opt_eq_c_opt_of_le (by linarith)]
    symm
    refine min_eq_left ?_
    unfold c_opt
    have hden : 0 < s ^ 6 - 1 := s6_sub_one_pos_of_gt_one hs
    rw [le_div_iff₀ hden]
    set u : ℝ := s ^ 3
    have hu_lo : 1 < u := by
      calc (1 : ℝ) = 1 ^ 3 := by norm_num
        _ < s ^ 3 := pow_lt_pow_left₀ hs zero_le_one (by norm_num)
    have hu_hi : u ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
    have hu6 : s ^ 6 = u ^ 2 := by dsimp only [u]; ring
    rw [hu6]
    nlinarith
  · push Not at hle
    unfold f_opt
    simp [not_le.2 hle]

lemma antitone_f_opt : Antitone f_opt := by
  intro a b hab
  by_cases hb : b ≤ 5 / 4
  · have hfa : f_opt a = c_opt := f_opt_eq_c_opt_of_le (hab.trans (hb.trans (by norm_num)))
    have hfb : f_opt b = c_opt := f_opt_eq_c_opt_of_le (hb.trans (by norm_num))
    rw [hfa, hfb]
  · push Not at hb
    by_cases ha : a ≤ 5 / 4
    · have hfa : f_opt a = c_opt := f_opt_eq_c_opt_of_le (ha.trans (by norm_num))
      rw [hfa]
      exact f_opt_le_c_opt b
    · push Not at ha
      unfold f_opt
      simp only [not_le.2 ha, not_le.2 hb, ↓reduceIte]
      refine min_le_min_left c_opt ?_
      have ha1 : 1 < a := by linarith
      have hb1 : 1 < b := by linarith
      have hda : 0 < a ^ 6 - 1 := s6_sub_one_pos_of_gt_one ha1
      have hdb : 0 < b ^ 6 - 1 := s6_sub_one_pos_of_gt_one hb1
      rw [div_le_div_iff₀ hdb hda]
      set ua : ℝ := a ^ 3
      set ub : ℝ := b ^ 3
      have hua_pos : 0 < ua := by dsimp only [ua]; positivity
      have hub_pos : 0 < ub := by dsimp only [ub]; positivity
      have hub_ge : ua ≤ ub := pow_le_pow_left₀ (by linarith) hab 3
      have hdiff : (2 * ua) * (ub ^ 2 - 1) - (2 * ub) * (ua ^ 2 - 1) =
          2 * (ub - ua) * (ua * ub + 1) := by ring
      have hprod : 0 ≤ 2 * (ub - ua) * (ua * ub + 1) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg hua_pos.le hub_pos.le) zero_le_one)
      have ha6 : a ^ 6 = ua ^ 2 := by dsimp only [ua]; ring
      have hb6 : b ^ 6 = ub ^ 2 := by dsimp only [ub]; ring
      rw [ha6, hb6]
      linarith

/-- **Lemma 2(b) (Scalar Variational Lower Bound):**
For all `d > 0`, `x > 0`, `u > 0` with `x ≤ u ^ 3` and `x ≠ d`,
`1 / (d + x) + P_opt (x - d) ≥ (1 / d) * f_opt (u / d ^ (1 / 3 : ℝ))`. -/
theorem scalar_penalty_lower {d x u : ℝ} (hd : 0 < d) (hx : 0 < x) (hu : 0 < u)
    (hxu : x ≤ u ^ 3) (hne : x ≠ d) :
    (1 / d) * f_opt (u / d ^ (1 / 3 : ℝ)) ≤ 1 / (d + x) + P_opt (x - d) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Case 1: 0 < x < d, so P_opt (x - d) = lam_opt / (d - x):
    have hneg : x - d < 0 := by linarith
    have hnot_pos : ¬ (0 < x - d) := by linarith
    have hP : P_opt (x - d) = lam_opt / (d - x) := by
      unfold P_opt
      simp only [hnot_pos, hneg, ↓reduceIte, neg_sub]
    rw [hP]
    have hcs : c_opt / d ≤ 1 / (d + x) + lam_opt / (d - x) := by
      unfold c_opt lam_opt
      have h1 : 0 < d + x := by linarith
      have h2 : 0 < d - x := by linarith
      have h3 : 0 < d ^ 2 - x ^ 2 := by nlinarith
      have hid : (1 / (d + x) + (64 / 169 : ℝ) / (d - x)) - (441 / 338 : ℝ) / d =
          ((21 / 13 : ℝ) * x - (5 / 13 : ℝ) * d) ^ 2 / (2 * d * (d ^ 2 - x ^ 2)) := by
        field_simp
        ring
      have hnonneg : 0 ≤ ((21 / 13 : ℝ) * x - (5 / 13 : ℝ) * d) ^ 2 /
          (2 * d * (d ^ 2 - x ^ 2)) := by positivity
      linarith
    calc (1 / d) * f_opt (u / d ^ (1 / 3 : ℝ))
        ≤ (1 / d) * c_opt := mul_le_mul_of_nonneg_left (f_opt_le_c_opt _) (by positivity)
      _ = c_opt / d := by ring
      _ ≤ 1 / (d + x) + lam_opt / (d - x) := hcs
  · -- Case 2: d < x ≤ u^3, so P_opt (x - d) = 1 / (x - d) and s = u / d^(1/3) > 1:
    have hpos : 0 < x - d := by linarith
    have hP : P_opt (x - d) = 1 / (x - d) := by
      unfold P_opt
      simp only [hpos, ↓reduceIte]
    rw [hP]
    set d13 : ℝ := d ^ (1 / 3 : ℝ)
    have hd13_pos : 0 < d13 := Real.rpow_pos_of_pos hd _
    have hd13_cube : d13 ^ 3 = d := by
      dsimp only [d13]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
      norm_num
    set s : ℝ := u / d13
    have hs_cube : s ^ 3 = u ^ 3 / d := by
      dsimp only [s]
      rw [div_pow, hd13_cube]
    have hd_lt_u3 : d < u ^ 3 := hgt.trans_le hxu
    have hs_gt1 : 1 < s := by
      by_contra hle
      push Not at hle
      have hs_pos : 0 < s := div_pos hu hd13_pos
      have : s ^ 3 ≤ 1 := by
        calc s ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hs_pos.le hle 3
          _ = 1 := by norm_num
      rw [hs_cube, div_le_one hd] at this
      linarith
    rw [f_opt_eq_min_of_gt_one hs_gt1]
    have hmin_le : min c_opt ((2 * s ^ 3) / (s ^ 6 - 1)) ≤ (2 * s ^ 3) / (s ^ 6 - 1) :=
      min_le_right _ _
    have hval_eq : (1 / d) * ((2 * s ^ 3) / (s ^ 6 - 1)) = (2 * u ^ 3) / ((u ^ 3) ^ 2 - d ^ 2) := by
      have hs6 : s ^ 6 = (s ^ 3) ^ 2 := by ring
      rw [hs6, hs_cube]
      have hd_ne : d ≠ 0 := hd.ne'
      have hden_ne : (u ^ 3) ^ 2 - d ^ 2 ≠ 0 := by nlinarith
      field_simp
    have hrat_mono : (2 * u ^ 3) / ((u ^ 3) ^ 2 - d ^ 2) ≤ 1 / (d + x) + 1 / (x - d) := by
      have hdx : 0 < x ^ 2 - d ^ 2 := by nlinarith
      have hdu : 0 < (u ^ 3) ^ 2 - d ^ 2 := by nlinarith
      have hsum : 1 / (d + x) + 1 / (x - d) = (2 * x) / (x ^ 2 - d ^ 2) := by
        have h1 : d + x ≠ 0 := by linarith
        have h2 : x - d ≠ 0 := by linarith
        have h3 : x ^ 2 - d ^ 2 ≠ 0 := hdx.ne'
        field_simp
        ring
      rw [hsum, div_le_div_iff₀ hdu hdx]
      have hfac : (2 * x) * ((u ^ 3) ^ 2 - d ^ 2) - (2 * u ^ 3) * (x ^ 2 - d ^ 2) =
          2 * (u ^ 3 - x) * (u ^ 3 * x + d ^ 2) := by ring
      have hpos_fac : 0 ≤ 2 * (u ^ 3 - x) * (u ^ 3 * x + d ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    calc (1 / d) * min c_opt ((2 * s ^ 3) / (s ^ 6 - 1))
        ≤ (1 / d) * ((2 * s ^ 3) / (s ^ 6 - 1)) :=
          mul_le_mul_of_nonneg_left hmin_le (by positivity)
      _ = (2 * u ^ 3) / ((u ^ 3) ^ 2 - d ^ 2) := hval_eq
      _ ≤ 1 / (d + x) + 1 / (x - d) := hrat_mono

/-! ### 1D Primitive `F_opt` and Rank-Difference Kernel `H_opt` -/

/-- 1D primitive `F_opt v = ∫ s in 0..v, f_opt s`. -/
noncomputable def F_opt (v : ℝ) : ℝ := ∫ s in (0 : ℝ)..v, f_opt s

/-- Rank-difference kernel `H_opt d = d^(-2/3) * F_opt (d^(-1/3))` (`d > 0`). -/
noncomputable def H_opt (d : ℝ) : ℝ :=
  d ^ (-(2 / 3 : ℝ)) * F_opt (d ^ (-(1 / 3 : ℝ)))

/-- Exact first derivative of `H_opt` on `(0, ∞)`. -/
noncomputable def H_opt_deriv (d : ℝ) : ℝ :=
  -(d ^ (-(5 / 3 : ℝ)) / 3) *
    (2 * F_opt (d ^ (-(1 / 3 : ℝ))) + d ^ (-(1 / 3 : ℝ)) * f_opt (d ^ (-(1 / 3 : ℝ))))

lemma hasDerivAt_F_opt (v : ℝ) : HasDerivAt F_opt (f_opt v) v :=
  (continuous_f_opt.integral_hasStrictDerivAt 0 v).hasDerivAt

lemma F_opt_eq_mul_of_le {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 6327 / 5000) :
    F_opt v = c_opt * v := by
  unfold F_opt
  have hcongr : EqOn f_opt (fun _ ↦ c_opt) (uIcc 0 v) := by
    rw [uIcc_of_le hv0]
    intro s hs
    exact f_opt_eq_c_opt_of_le (hs.2.trans hv)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp [mul_comm]

lemma monotoneOn_F_opt : MonotoneOn F_opt (Ici 0) := by
  intro a ha b hb hab
  unfold F_opt
  have hint1 : IntervalIntegrable f_opt volume 0 a := continuous_f_opt.intervalIntegrable _ _
  have hint2 : IntervalIntegrable f_opt volume a b := continuous_f_opt.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hnonneg : 0 ≤ ∫ s in a..b, f_opt s :=
    intervalIntegral.integral_nonneg hab (fun s _ ↦ (f_opt_pos s).le)
  linarith

lemma F_opt_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ F_opt v := by
  have h0 : F_opt 0 = 0 := by unfold F_opt; simp
  rw [← h0]
  exact monotoneOn_F_opt (le_rfl : (0 : ℝ) ∈ Ici 0) hv hv

lemma F_opt_pos {v : ℝ} (hv : 0 < v) : 0 < F_opt v := by
  by_cases hle : v ≤ 1
  · rw [F_opt_eq_mul_of_le hv.le (hle.trans (by norm_num))]
    exact mul_pos c_opt_pos hv
  · push Not at hle
    have h1 : F_opt 1 = c_opt := by
      rw [F_opt_eq_mul_of_le zero_le_one (by norm_num), mul_one]
    have hmon : F_opt 1 ≤ F_opt v := monotoneOn_F_opt zero_le_one hv.le hle.le
    linarith [c_opt_pos]

lemma hasDerivAt_H_opt {d : ℝ} (hd : 0 < d) : HasDerivAt H_opt (H_opt_deriv d) d := by
  unfold H_opt H_opt_deriv
  have hp1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ)))
      ((-(2 / 3 : ℝ)) * d ^ (-(2 / 3 : ℝ) - 1)) d :=
    Real.hasDerivAt_rpow_const (Or.inl hd.ne')
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ)))
      ((-(1 / 3 : ℝ)) * d ^ (-(1 / 3 : ℝ) - 1)) d :=
    Real.hasDerivAt_rpow_const (Or.inl hd.ne')
  have hcomp0 := (hasDerivAt_F_opt (d ^ (-(1 / 3 : ℝ)))).comp d hp2
  have hcomp : HasDerivAt (fun x : ℝ ↦ F_opt (x ^ (-(1 / 3 : ℝ))))
      (f_opt (d ^ (-(1 / 3 : ℝ))) * ((-(1 / 3 : ℝ)) * d ^ (-(1 / 3 : ℝ) - 1))) d := hcomp0
  have hmul := hp1.mul hcomp
  refine hmul.congr_deriv ?_
  have he1 : (-(2 / 3 : ℝ) - 1) = -(5 / 3 : ℝ) := by norm_num
  have he2 : d ^ (-(2 / 3 : ℝ)) * d ^ (-(1 / 3 : ℝ) - 1) = d ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hd]
    norm_num
  have he3 : d ^ (-(5 / 3 : ℝ)) * d ^ (-(1 / 3 : ℝ)) = d ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hd]
    norm_num
  rw [he1]
  calc -(2 / 3 : ℝ) * d ^ (-(5 / 3 : ℝ)) * F_opt (d ^ (-(1 / 3 : ℝ))) +
        d ^ (-(2 / 3 : ℝ)) *
          (f_opt (d ^ (-(1 / 3 : ℝ))) * (-(1 / 3 : ℝ) * d ^ (-(1 / 3 : ℝ) - 1)))
      = -(2 / 3 : ℝ) * d ^ (-(5 / 3 : ℝ)) * F_opt (d ^ (-(1 / 3 : ℝ))) -
          (1 / 3 : ℝ) * (d ^ (-(2 / 3 : ℝ)) * d ^ (-(1 / 3 : ℝ) - 1)) *
            f_opt (d ^ (-(1 / 3 : ℝ))) := by ring
    _ = -(2 / 3 : ℝ) * d ^ (-(5 / 3 : ℝ)) * F_opt (d ^ (-(1 / 3 : ℝ))) -
          (1 / 3 : ℝ) * (d ^ (-(5 / 3 : ℝ)) * d ^ (-(1 / 3 : ℝ))) *
            f_opt (d ^ (-(1 / 3 : ℝ))) := by rw [he2, he3]
    _ = -(d ^ (-(5 / 3 : ℝ)) / 3) *
          (2 * F_opt (d ^ (-(1 / 3 : ℝ))) + d ^ (-(1 / 3 : ℝ)) * f_opt (d ^ (-(1 / 3 : ℝ)))) := by
        ring

lemma H_opt_deriv_neg {d : ℝ} (hd : 0 < d) : H_opt_deriv d < 0 := by
  unfold H_opt_deriv
  have hv_pos : 0 < d ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hd _
  have hd53_pos : 0 < d ^ (-(5 / 3 : ℝ)) := Real.rpow_pos_of_pos hd _
  have hF : 0 < F_opt (d ^ (-(1 / 3 : ℝ))) := F_opt_pos hv_pos
  have hf : 0 < f_opt (d ^ (-(1 / 3 : ℝ))) := f_opt_pos _
  have hinner : 0 < 2 * F_opt (d ^ (-(1 / 3 : ℝ))) +
      d ^ (-(1 / 3 : ℝ)) * f_opt (d ^ (-(1 / 3 : ℝ))) := by positivity
  nlinarith

/-- Second-derivative-free proof that `H_opt_deriv` is monotone increasing on `(0, ∞)`:
`-3 * H_opt_deriv d = 2 * v^5 * F_opt v + v^6 * f_opt v` (`v = d^(-1/3)`), which is monotone
increasing in `v ≥ 0` on both `[0, b_opt]` and `[b_opt, ∞)`. -/
lemma monotoneOn_H_opt_deriv : MonotoneOn H_opt_deriv (Ioi 0) := by
  let G : ℝ → ℝ := fun v ↦ 2 * v ^ 5 * F_opt v + v ^ 6 * f_opt v
  -- Breakpoint B_opt = (1 + √(1 + c_opt^2)) / c_opt > 2, b_opt = B_opt^(1/3) > 1:
  let B_opt : ℝ := (1 + Real.sqrt (1 + c_opt ^ 2)) / c_opt
  have hc_pos : 0 < c_opt := c_opt_pos
  have hB_gt2 : 2 < B_opt := by
    dsimp only [B_opt]
    unfold c_opt
    rw [lt_div_iff₀ (by norm_num)]
    have hsq : (555 / 338 : ℝ) < Real.sqrt (1 + (441 / 338 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 555 / 338)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hB_eq : c_opt * (B_opt ^ 2 - 1) = 2 * B_opt := by
    have h1 : c_opt * B_opt - 1 = Real.sqrt (1 + c_opt ^ 2) := by
      dsimp only [B_opt]
      rw [mul_div_cancel₀ _ hc_pos.ne']
      ring
    have h2 : (c_opt * B_opt - 1) ^ 2 = 1 + c_opt ^ 2 := by
      rw [h1, Real.sq_sqrt (by positivity)]
    have hc_ne : c_opt ≠ 0 := hc_pos.ne'
    nlinarith
  let b_opt : ℝ := B_opt ^ (1 / 3 : ℝ)
  have hb_pos : 0 < b_opt := Real.rpow_pos_of_pos (by linarith) _
  have hb_cube : b_opt ^ 3 = B_opt := by
    dsimp only [b_opt]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ B_opt)]
    norm_num
  have hb_gt1 : 1 < b_opt := by
    by_contra hle
    push Not at hle
    have : b_opt ^ 3 ≤ 1 := by
      calc b_opt ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hb_pos.le hle 3
        _ = 1 := by norm_num
    linarith
  -- Characterize f_opt on (0, b_opt] vs [b_opt, ∞):
  have hf_le_b : ∀ v : ℝ, 0 ≤ v → v ≤ b_opt → f_opt v = c_opt := by
    intro v hv0 hvb
    by_cases hv1 : v ≤ 5 / 4
    · exact f_opt_eq_c_opt_of_le (by linarith)
    · push Not at hv1
      rw [f_opt_eq_min_of_gt_one (by linarith), min_eq_left]
      have hv_cube : v ^ 3 ≤ B_opt := by
        rw [← hb_cube]
        exact pow_le_pow_left₀ hv0 hvb 3
      have hden : 0 < v ^ 6 - 1 := s6_sub_one_pos_of_gt_one (by linarith)
      rw [le_div_iff₀ hden]
      set u : ℝ := v ^ 3
      have hu_gt1 : 1 < u := by
        calc (1 : ℝ) = 1 ^ 3 := by norm_num
          _ < v ^ 3 := pow_lt_pow_left₀ (by linarith) zero_le_one (by norm_num)
      have hu6 : v ^ 6 = u ^ 2 := by dsimp only [u]; ring
      rw [hu6]
      -- Since c_opt * (B_opt^2 - 1) = 2 * B_opt and 1 < u ≤ B_opt,
      -- c_opt * (u^2 - 1) - 2 * u = (u - B_opt) * (c_opt * (u + B_opt) - 2):
      have hfac : c_opt * (u ^ 2 - 1) - 2 * u =
          (c_opt * (B_opt ^ 2 - 1) - 2 * B_opt) +
            (u - B_opt) * (c_opt * (u + B_opt) - 2) := by ring
      rw [hB_eq] at hfac
      have hpos2 : 0 ≤ c_opt * (u + B_opt) - 2 := by
        unfold c_opt
        linarith
      nlinarith
  have hf_ge_b : ∀ v : ℝ, b_opt ≤ v → f_opt v = (2 * v ^ 3) / (v ^ 6 - 1) := by
    intro v hvb
    have hv1 : 1 < v := hb_gt1.trans_le hvb
    rw [f_opt_eq_min_of_gt_one hv1, min_eq_right]
    have hv_cube : B_opt ≤ v ^ 3 := by
      rw [← hb_cube]
      exact pow_le_pow_left₀ hb_pos.le hvb 3
    have hden : 0 < v ^ 6 - 1 := s6_sub_one_pos_of_gt_one hv1
    rw [div_le_iff₀ hden]
    set u : ℝ := v ^ 3
    have hu6 : v ^ 6 = u ^ 2 := by dsimp only [u]; ring
    rw [hu6]
    have hfac : c_opt * (u ^ 2 - 1) - 2 * u =
        (c_opt * (B_opt ^ 2 - 1) - 2 * B_opt) +
          (u - B_opt) * (c_opt * (u + B_opt) - 2) := by ring
    rw [hB_eq] at hfac
    have hpos2 : 0 ≤ c_opt * (u + B_opt) - 2 := by
      unfold c_opt
      linarith
    nlinarith
  -- Show G is monotone on [0, b_opt] and on [b_opt, ∞):
  have hG_le : MonotoneOn G (Icc 0 b_opt) := by
    intro x hx y hy hxy
    have hFx : F_opt x = c_opt * x := by
      unfold F_opt
      have hcongr : EqOn f_opt (fun _ ↦ c_opt) (uIcc 0 x) := by
        rw [uIcc_of_le hx.1]
        exact fun s hs ↦ hf_le_b s hs.1 (hs.2.trans hx.2)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp [mul_comm]
    have hFy : F_opt y = c_opt * y := by
      unfold F_opt
      have hcongr : EqOn f_opt (fun _ ↦ c_opt) (uIcc 0 y) := by
        rw [uIcc_of_le hy.1]
        exact fun s hs ↦ hf_le_b s hs.1 (hs.2.trans hy.2)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp [mul_comm]
    dsimp only [G]
    rw [hFx, hFy, hf_le_b x hx.1 hx.2, hf_le_b y hy.1 hy.2]
    have hpow : x ^ 6 ≤ y ^ 6 := pow_le_pow_left₀ hx.1 hxy 6
    linarith [mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 3 * c_opt by positivity),
      show 2 * x ^ 5 * (c_opt * x) + x ^ 6 * c_opt = (3 * c_opt) * x ^ 6 by ring,
      show 2 * y ^ 5 * (c_opt * y) + y ^ 6 * c_opt = (3 * c_opt) * y ^ 6 by ring]
  have hG_ge : MonotoneOn G (Ici b_opt) := by
    intro x hx y hy hxy
    dsimp only [G]
    have hx0 : 0 ≤ x := hb_pos.le.trans hx
    have hy0 : 0 ≤ y := hb_pos.le.trans hy
    have hterm1 : 2 * x ^ 5 * F_opt x ≤ 2 * y ^ 5 * F_opt y := by
      have hp : 2 * x ^ 5 ≤ 2 * y ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxy 5) (by norm_num)
      have hF : F_opt x ≤ F_opt y := monotoneOn_F_opt hx0 hy0 hxy
      exact mul_le_mul hp hF (F_opt_nonneg hx0) (by positivity)
    have hterm2 : x ^ 6 * f_opt x ≤ y ^ 6 * f_opt y := by
      rw [hf_ge_b x hx, hf_ge_b y hy]
      set ux : ℝ := x ^ 3
      set uy : ℝ := y ^ 3
      have hux_gt2 : 2 < ux := by
        calc (2 : ℝ) < B_opt := hB_gt2
          _ = b_opt ^ 3 := hb_cube.symm
          _ ≤ x ^ 3 := pow_le_pow_left₀ hb_pos.le hx 3
      have hux_le_uy : ux ≤ uy := pow_le_pow_left₀ hx0 hxy 3
      have hdx : 0 < ux ^ 2 - 1 := by nlinarith
      have hdy : 0 < uy ^ 2 - 1 := by nlinarith
      have hx6 : x ^ 6 = ux ^ 2 := by dsimp only [ux]; ring
      have hy6 : y ^ 6 = uy ^ 2 := by dsimp only [uy]; ring
      rw [hx6, hy6, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hdx hdy]
      have hrewx : ux ^ 2 * (2 * ux) = 2 * ux ^ 3 := by ring
      have hrewy : uy ^ 2 * (2 * uy) = 2 * uy ^ 3 := by ring
      rw [hrewx, hrewy]
      have hdiff : (2 * uy ^ 3) * (ux ^ 2 - 1) - (2 * ux ^ 3) * (uy ^ 2 - 1) =
          2 * (uy - ux) * (ux ^ 2 * uy ^ 2 - (ux ^ 2 + ux * uy + uy ^ 2)) := by ring
      have hpoly : 0 ≤ ux ^ 2 * uy ^ 2 - (ux ^ 2 + ux * uy + uy ^ 2) := by
        have hux2 : 4 ≤ ux ^ 2 := by nlinarith
        have h1 : 4 * uy ^ 2 ≤ ux ^ 2 * uy ^ 2 := mul_le_mul_of_nonneg_right hux2 (sq_nonneg uy)
        have h2 : ux * uy ≤ uy ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hux_le_uy (by linarith)
        have h3 : ux ^ 2 ≤ uy ^ 2 := pow_le_pow_left₀ (by linarith) hux_le_uy 2
        linarith
      have hprod : 0 ≤ 2 * (uy - ux) * (ux ^ 2 * uy ^ 2 - (ux ^ 2 + ux * uy + uy ^ 2)) :=
        mul_nonneg (by linarith) hpoly
      linarith
    linarith
  have hG_mono : MonotoneOn G (Ici 0) := by
    intro x hx y hy hxy
    by_cases hyb : y ≤ b_opt
    · exact hG_le ⟨hx, hxy.trans hyb⟩ ⟨hy, hyb⟩ hxy
    · push Not at hyb
      by_cases hxb : x ≤ b_opt
      · exact (hG_le ⟨hx, hxb⟩ ⟨hb_pos.le, le_rfl⟩ hxb).trans
          (hG_ge le_rfl hyb.le hyb.le)
      · push Not at hxb
        exact hG_ge hxb.le hyb.le hxy
  -- Relate H_opt_deriv d = -(1 / 3) * G (d ^ (-1/3)):
  intro d₁ hd₁ d₂ hd₂ hd12
  rw [mem_Ioi] at hd₁ hd₂
  let v₁ : ℝ := d₁ ^ (-(1 / 3 : ℝ))
  let v₂ : ℝ := d₂ ^ (-(1 / 3 : ℝ))
  have hv₁_pos : 0 < v₁ := Real.rpow_pos_of_pos hd₁ _
  have hv₂_pos : 0 < v₂ := Real.rpow_pos_of_pos hd₂ _
  have hv21 : v₂ ≤ v₁ := by
    dsimp only [v₁, v₂]
    rw [Real.rpow_neg hd₁.le, Real.rpow_neg hd₂.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hd₁ _)
      (Real.rpow_le_rpow hd₁.le hd12 (by norm_num))
  have hrel : ∀ d > (0 : ℝ), H_opt_deriv d = -(1 / 3 : ℝ) * G (d ^ (-(1 / 3 : ℝ))) := by
    intro d hd
    unfold H_opt_deriv
    dsimp only [G]
    set v : ℝ := d ^ (-(1 / 3 : ℝ))
    have hv5 : v ^ 5 = d ^ (-(5 / 3 : ℝ)) := by
      dsimp only [v]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
      norm_num
    have hv6 : v ^ 6 = d ^ (-(5 / 3 : ℝ)) * v := by
      calc v ^ 6 = v ^ 5 * v := by ring
        _ = d ^ (-(5 / 3 : ℝ)) * v := by rw [hv5]
    rw [hv5, hv6]
    ring
  rw [hrel d₁ hd₁, hrel d₂ hd₂]
  have hG21 : G v₂ ≤ G v₁ := hG_mono hv₂_pos.le hv₁_pos.le hv21
  linarith

/-- **Lemma 3 (Global Supporting Tangent Inequality for `H_opt` on `(0, ∞)`):**
For all `d₀ > 0` and `d > 0`, `H_opt d₀ + H_opt_deriv d₀ * (d - d₀) ≤ H_opt d`. -/
theorem H_opt_tangent_le {d₀ d : ℝ} (hd₀ : 0 < d₀) (hd : 0 < d) :
    H_opt d₀ + H_opt_deriv d₀ * (d - d₀) ≤ H_opt d := by
  rcases le_total d₀ d with hle | hge
  · -- Apply fencing theorem on [d₀, d] to f(x) = H_opt d₀ + H_opt_deriv d₀ * (x - d₀) ≤ H_opt x:
    let f : ℝ → ℝ := fun x ↦ H_opt d₀ + H_opt_deriv d₀ * (x - d₀)
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (H_opt_deriv d₀) x := fun x ↦ by
      have h1 : HasDerivAt (fun _ : ℝ ↦ H_opt d₀) 0 x := hasDerivAt_const x (H_opt d₀)
      have h2 : HasDerivAt (fun z : ℝ ↦ H_opt_deriv d₀ * (z - d₀)) (H_opt_deriv d₀ * 1) x :=
        ((hasDerivAt_id x).sub_const d₀).const_mul (H_opt_deriv d₀)
      simpa only [zero_add, mul_one] using h1.fun_add h2
    have hH_cont : ContinuousOn H_opt (Icc d₀ d) := fun x hx ↦
      (hasDerivAt_H_opt (lt_of_lt_of_le hd₀ hx.1)).continuousAt.continuousWithinAt
    have hH_deriv : ∀ x ∈ Ico d₀ d, HasDerivWithinAt H_opt (H_opt_deriv x) (Ici x) x :=
      fun x hx ↦ (hasDerivAt_H_opt (lt_of_lt_of_le hd₀ hx.1)).hasDerivWithinAt
    have hf_cont : ContinuousOn f (Icc d₀ d) := fun x _ ↦
      (hf_deriv x).continuousAt.continuousWithinAt
    have hf_w : ∀ x ∈ Ico d₀ d, HasDerivWithinAt f (H_opt_deriv d₀) (Ici x) x :=
      fun x _ ↦ (hf_deriv x).hasDerivWithinAt
    have hbound : ∀ x ∈ Ico d₀ d, H_opt_deriv d₀ ≤ H_opt_deriv x :=
      fun x hx ↦ monotoneOn_H_opt_deriv hd₀ (lt_of_lt_of_le hd₀ hx.1) hx.1
    have ha : f d₀ ≤ H_opt d₀ := by dsimp only [f]; ring_nf; exact le_rfl
    exact image_le_of_deriv_right_le_deriv_boundary hf_cont hf_w ha hH_cont hH_deriv hbound
      ⟨hle, le_rfl⟩
  · -- Apply fencing theorem on [d, d₀] to H_opt x ≤ H_opt d + H_opt_deriv d₀ * (x - d):
    let g : ℝ → ℝ := fun x ↦ H_opt d + H_opt_deriv d₀ * (x - d)
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (H_opt_deriv d₀) x := fun x ↦ by
      have h1 : HasDerivAt (fun _ : ℝ ↦ H_opt d) 0 x := hasDerivAt_const x (H_opt d)
      have h2 : HasDerivAt (fun z : ℝ ↦ H_opt_deriv d₀ * (z - d)) (H_opt_deriv d₀ * 1) x :=
        ((hasDerivAt_id x).sub_const d).const_mul (H_opt_deriv d₀)
      simpa only [zero_add, mul_one] using h1.fun_add h2
    have hH_cont : ContinuousOn H_opt (Icc d d₀) := fun x hx ↦
      (hasDerivAt_H_opt (lt_of_lt_of_le hd hx.1)).continuousAt.continuousWithinAt
    have hH_w : ∀ x ∈ Ico d d₀, HasDerivWithinAt H_opt (H_opt_deriv x) (Ici x) x :=
      fun x hx ↦ (hasDerivAt_H_opt (lt_of_lt_of_le hd hx.1)).hasDerivWithinAt
    have hg_cont : ContinuousOn g (Icc d d₀) := fun x _ ↦
      (hg_deriv x).continuousAt.continuousWithinAt
    have hg_w : ∀ x ∈ Ico d d₀, HasDerivWithinAt g (H_opt_deriv d₀) (Ici x) x :=
      fun x _ ↦ (hg_deriv x).hasDerivWithinAt
    have hbound : ∀ x ∈ Ico d d₀, H_opt_deriv x ≤ H_opt_deriv d₀ :=
      fun x hx ↦ monotoneOn_H_opt_deriv (lt_of_lt_of_le hd hx.1) hd₀ hx.2.le
    have ha : H_opt d ≤ g d := by dsimp only [g]; ring_nf; exact le_rfl
    have hres := image_le_of_deriv_right_le_deriv_boundary hH_cont hH_w ha hg_cont hg_w hbound
      ⟨hge, le_rfl⟩
    dsimp only [g] at hres
    have hsign : H_opt_deriv d₀ * (d₀ - d) = -(H_opt_deriv d₀ * (d - d₀)) := by ring
    linarith

/-! ### Discrete Riemann Sum to `H_opt` Comparison (`Lemma 4(b)`) -/

lemma H_opt_eq_unit_integral {D : ℝ} (hD : 0 < D) :
    (∫ u in (0 : ℝ)..1, (1 / D) * f_opt (u / D ^ (1 / 3 : ℝ))) = H_opt D := by
  unfold H_opt F_opt
  set c : ℝ := D ^ (1 / 3 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hD _
  have hinv_c : (1 : ℝ) / c = D ^ (-(1 / 3 : ℝ)) := by
    dsimp only [c]
    rw [one_div, ← Real.rpow_neg hD.le]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x ↦ f_opt x) hc_pos.ne', smul_eq_mul, zero_div, hinv_c]
  have hpow : (1 / D) * c = D ^ (-(2 / 3 : ℝ)) := by
    dsimp only [c]
    have hD1 : (1 / D) = D ^ (-(1 : ℝ)) := by rw [one_div, Real.rpow_neg_one]
    rw [hD1, ← Real.rpow_add hD]
    norm_num
  rw [← mul_assoc, hpow]

lemma H_opt_lower_min {D : ℝ} (hD : 0 < D) :
    (c_opt / D) * min 1 (D ^ (1 / 3 : ℝ)) ≤ H_opt D := by
  unfold H_opt
  set v : ℝ := D ^ (-(1 / 3 : ℝ))
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hD _
  by_cases hD1 : 1 ≤ D
  · have hv_le1 : v ≤ 1 := by
      dsimp only [v]
      rw [Real.rpow_neg hD.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hD1 (by norm_num))
    have hD13_ge1 : 1 ≤ D ^ (1 / 3 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    rw [min_eq_left hD13_ge1, mul_one, F_opt_eq_mul_of_le hv_pos.le (hv_le1.trans (by norm_num))]
    have hprod : D ^ (-(2 / 3 : ℝ)) * (c_opt * D ^ (-(1 / 3 : ℝ))) = c_opt / D := by
      calc D ^ (-(2 / 3 : ℝ)) * (c_opt * D ^ (-(1 / 3 : ℝ)))
          = c_opt * (D ^ (-(2 / 3 : ℝ)) * D ^ (-(1 / 3 : ℝ))) := by ring
        _ = c_opt * D ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hD]; norm_num
        _ = c_opt / D := by rw [Real.rpow_neg_one, div_eq_mul_inv]
    linarith
  · push Not at hD1
    have hv_ge1 : 1 ≤ v := by
      dsimp only [v]
      rw [Real.rpow_neg hD.le]
      exact one_le_inv₀ (Real.rpow_pos_of_pos hD _) |>.2
        (Real.rpow_le_one hD.le hD1.le (by norm_num))
    have hD13_le1 : D ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hD.le hD1.le (by norm_num)
    rw [min_eq_right hD13_le1]
    have hF1 : c_opt ≤ F_opt v := by
      have : F_opt 1 = c_opt := by
        rw [F_opt_eq_mul_of_le zero_le_one (by norm_num), mul_one]
      rw [← this]
      exact monotoneOn_F_opt zero_le_one hv_pos.le hv_ge1
    have hpow : (c_opt / D) * D ^ (1 / 3 : ℝ) = c_opt * D ^ (-(2 / 3 : ℝ)) := by
      have hD1' : 1 / D = D ^ (-(1 : ℝ)) := by rw [one_div, Real.rpow_neg_one]
      calc (c_opt / D) * D ^ (1 / 3 : ℝ) = c_opt * ((1 / D) * D ^ (1 / 3 : ℝ)) := by ring
        _ = c_opt * (D ^ (-(1 : ℝ)) * D ^ (1 / 3 : ℝ)) := by rw [hD1']
        _ = c_opt * D ^ (-(2 / 3 : ℝ)) := by rw [← Real.rpow_add hD]; norm_num
    rw [hpow, mul_comm c_opt]
    exact mul_le_mul_of_nonneg_left hF1 (Real.rpow_nonneg hD.le _)

/-- **Lemma 4(b) (Discrete Sum vs. Full Kernel `H_opt`):**
For `1 ≤ Y`, `Y + 2 ≤ j`, and `D > 0` satisfying `κ ≤ D * (j : ℝ)^2` (with `0 < κ ≤ 1`),
`((1 : ℝ) - ((Y + 1 : ℕ) : ℝ) / (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ))) * H_opt D ≤
  (1 / (j : ℝ)) * ∑ i ∈ Finset.Icc Y (j - 2), (1 / D) * f_opt (((i : ℝ) / (j : ℝ)) / D ^ (1 / 3 : ℝ))`. -/
theorem discrete_sum_ge_H_opt {Y j : ℕ} (hY : 1 ≤ Y) (hj : Y + 2 ≤ j)
    {D κ : ℝ} (hD : 0 < D) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hD_lo : κ / (j : ℝ) ^ 2 ≤ D) :
    (1 - (((Y + 1 : ℕ) : ℝ) / (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ)))) * H_opt D ≤
      (1 / (j : ℝ)) * ∑ i ∈ Finset.Icc Y (j - 2),
        (1 / D) * f_opt (((i : ℝ) / (j : ℝ)) / D ^ (1 / 3 : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  set g : ℝ → ℝ := fun u ↦ (1 / D) * f_opt (u / D ^ (1 / 3 : ℝ))
  have hg_cont : Continuous g := by
    dsimp only [g]
    have hc : 0 < D ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hD _
    exact continuous_const.mul (continuous_f_opt.comp (continuous_id.div_const _))
  have hg_anti : Antitone g := by
    intro u₁ u₂ hu
    dsimp only [g]
    have hc : 0 < D ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hD _
    exact mul_le_mul_of_nonneg_left
      (antitone_f_opt (div_le_div_of_nonneg_right hu hc.le)) (by positivity)
  -- Each discrete term at i dominates ∫ u in (i/j)..((i+1)/j), g u:
  have hbox : ∀ i ∈ Finset.Icc Y (j - 2),
      (∫ u in ((i : ℝ) / (j : ℝ))..(((i + 1 : ℕ) : ℝ) / (j : ℝ)), g u) ≤
        (1 / (j : ℝ)) * g ((i : ℝ) / (j : ℝ)) := by
    intro i _
    have hab : (i : ℝ) / (j : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hj_pos.le
    have h1 : ∀ u ∈ Icc ((i : ℝ) / (j : ℝ)) (((i + 1 : ℕ) : ℝ) / (j : ℝ)),
        g u ≤ g ((i : ℝ) / (j : ℝ)) := fun u hu ↦ hg_anti hu.1
    calc (∫ u in ((i : ℝ) / (j : ℝ))..(((i + 1 : ℕ) : ℝ) / (j : ℝ)), g u)
        ≤ ∫ _u in ((i : ℝ) / (j : ℝ))..(((i + 1 : ℕ) : ℝ) / (j : ℝ)), g ((i : ℝ) / (j : ℝ)) :=
          intervalIntegral.integral_mono_on hab (hg_cont.intervalIntegrable _ _)
            intervalIntegrable_const h1
      _ = ((((i + 1 : ℕ) : ℝ) / (j : ℝ)) - ((i : ℝ) / (j : ℝ))) * g ((i : ℝ) / (j : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = (1 / (j : ℝ)) * g ((i : ℝ) / (j : ℝ)) := by push_cast; field_simp; ring
  -- Telescope ∑_{i ∈ Icc Y (j - 2)} ∫ u in (i/j)..((i+1)/j), g u = ∫ u in (Y/j)..((j - 1)/j), g u:
  have hsum_int :
      (∫ u in ((Y : ℝ) / (j : ℝ))..(((j - 1 : ℕ) : ℝ) / (j : ℝ)), g u) =
        ∑ i ∈ Finset.Icc Y (j - 2),
          (∫ u in ((i : ℝ) / (j : ℝ))..(((i + 1 : ℕ) : ℝ) / (j : ℝ)), g u) := by
    have hjm2 : Y ≤ j - 2 := by omega
    have hsub_eq : j - 2 + 1 = j - 1 := by omega
    rw [← hsub_eq]
    generalize j - 2 = M at hjm2 ⊢
    induction M, hjm2 using Nat.le_induction with
    | base =>
        simp
    | succ m hm ih =>
        have hins : Finset.Icc Y (m + 1) = insert (m + 1) (Finset.Icc Y m) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : (m + 1) ∉ Finset.Icc Y m := by simp [Finset.mem_Icc]
        rw [hins, Finset.sum_insert hnot, ← ih]
        have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := (Y : ℝ) / (j : ℝ)) (b := ((m + 1 : ℕ) : ℝ) / (j : ℝ))
          (c := ((m + 1 + 1 : ℕ) : ℝ) / (j : ℝ))
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
        linarith
  have hdisc_ge_mid :
      (∫ u in ((Y : ℝ) / (j : ℝ))..(((j - 1 : ℕ) : ℝ) / (j : ℝ)), g u) ≤
        (1 / (j : ℝ)) * ∑ i ∈ Finset.Icc Y (j - 2), g ((i : ℝ) / (j : ℝ)) := by
    rw [hsum_int, Finset.mul_sum]
    exact Finset.sum_le_sum hbox
  -- Bound missing boundary pieces [0, Y/j] and [(j - 1)/j, 1] by (c_opt / D) * ((Y + 1) / j):
  have hg_le : ∀ u : ℝ, g u ≤ c_opt / D := fun u ↦ by
    dsimp only [g]
    calc (1 / D) * f_opt (u / D ^ (1 / 3 : ℝ))
        ≤ (1 / D) * c_opt := mul_le_mul_of_nonneg_left (f_opt_le_c_opt _) (by positivity)
      _ = c_opt / D := by ring
  have hleft_le : (∫ u in (0 : ℝ)..((Y : ℝ) / (j : ℝ)), g u) ≤ (c_opt / D) * ((Y : ℝ) / (j : ℝ)) := by
    have hab : (0 : ℝ) ≤ (Y : ℝ) / (j : ℝ) := by positivity
    calc (∫ u in (0 : ℝ)..((Y : ℝ) / (j : ℝ)), g u)
        ≤ ∫ _u in (0 : ℝ)..((Y : ℝ) / (j : ℝ)), (c_opt / D) :=
          intervalIntegral.integral_mono_on hab (hg_cont.intervalIntegrable _ _)
            intervalIntegrable_const (fun u _ ↦ hg_le u)
      _ = (c_opt / D) * ((Y : ℝ) / (j : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hright_le : (∫ u in (((j - 1 : ℕ) : ℝ) / (j : ℝ))..1, g u) ≤
      (c_opt / D) * (1 / (j : ℝ)) := by
    have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hab : ((j - 1 : ℕ) : ℝ) / (j : ℝ) ≤ 1 := by
      rw [hjm1, div_le_one hj_pos]; linarith
    calc (∫ u in (((j - 1 : ℕ) : ℝ) / (j : ℝ))..1, g u)
        ≤ ∫ _u in (((j - 1 : ℕ) : ℝ) / (j : ℝ))..1, (c_opt / D) :=
          intervalIntegral.integral_mono_on hab (hg_cont.intervalIntegrable _ _)
            intervalIntegrable_const (fun u _ ↦ hg_le u)
      _ = (1 - (((j - 1 : ℕ) : ℝ) / (j : ℝ))) * (c_opt / D) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = (c_opt / D) * (1 / (j : ℝ)) := by
          rw [hjm1]; field_simp; ring
  have hfull_split :
      H_opt D = (∫ u in (0 : ℝ)..((Y : ℝ) / (j : ℝ)), g u) +
        (∫ u in ((Y : ℝ) / (j : ℝ))..(((j - 1 : ℕ) : ℝ) / (j : ℝ)), g u) +
        (∫ u in (((j - 1 : ℕ) : ℝ) / (j : ℝ))..1, g u) := by
    rw [← H_opt_eq_unit_integral hD]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := (Y : ℝ) / (j : ℝ)) (c := ((j - 1 : ℕ) : ℝ) / (j : ℝ))
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := ((j - 1 : ℕ) : ℝ) / (j : ℝ)) (c := (1 : ℝ))
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    linarith
  -- Compare (c_opt / D) * ((Y + 1) / j) with H_opt D using H_opt_lower_min:
  have hmin_ge : κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (-(2 / 3 : ℝ)) ≤ min 1 (D ^ (1 / 3 : ℝ)) := by
    refine le_min ?_ ?_
    · have h1 : κ ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hκ0.le hκ1 (by norm_num)
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have h2 : (j : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hj_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hj1 (by norm_num))
      nlinarith [Real.rpow_nonneg hκ0.le (1 / 3 : ℝ), Real.rpow_nonneg hj_pos.le (-(2 / 3 : ℝ))]
    · calc κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (-(2 / 3 : ℝ))
          = (κ / (j : ℝ) ^ 2) ^ (1 / 3 : ℝ) := by
            rw [Real.div_rpow hκ0.le (sq_nonneg _), ← Real.rpow_natCast (j : ℝ) 2,
              ← Real.rpow_mul hj_pos.le,
              show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num,
              Real.rpow_neg hj_pos.le]
            ring
        _ ≤ D ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hD_lo (by norm_num)
  have hH_lo : (c_opt / D) * (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (-(2 / 3 : ℝ))) ≤ H_opt D :=
    (mul_le_mul_of_nonneg_left hmin_ge (div_nonneg c_opt_pos.le hD.le)).trans (H_opt_lower_min hD)
  have hbdry_le : (c_opt / D) * (((Y + 1 : ℕ) : ℝ) / (j : ℝ)) ≤
      (((Y + 1 : ℕ) : ℝ) / (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ))) * H_opt D := by
    have hκ13_pos : 0 < κ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hκ0 _
    have hj13_pos : 0 < (j : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hj_pos _
    have hj_id : ((Y + 1 : ℕ) : ℝ) / (j : ℝ) =
        (((Y + 1 : ℕ) : ℝ) / (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ))) *
          (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (-(2 / 3 : ℝ))) := by
      have hj_pow : (j : ℝ) ^ (1 / 3 : ℝ) * (j : ℝ) ^ (2 / 3 : ℝ) = (j : ℝ) := by
        rw [← Real.rpow_add hj_pos]; norm_num
      rw [Real.rpow_neg hj_pos.le]
      have hne1 := hκ13_pos.ne'
      have hne2 := hj13_pos.ne'
      have hne3 : (j : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
      have hne4 := hj_pos.ne'
      field_simp
      exact hj_pow
    have hrew : (c_opt / D) *
        ((((Y + 1 : ℕ) : ℝ) / (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ))) *
          (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (-(2 / 3 : ℝ)))) =
        (((Y + 1 : ℕ) : ℝ) / (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ))) *
          ((c_opt / D) * (κ ^ (1 / 3 : ℝ) * (j : ℝ) ^ (-(2 / 3 : ℝ)))) := by ring
    rw [hj_id, hrew]
    exact mul_le_mul_of_nonneg_left hH_lo (by positivity)
  have hsum_bdry :
      (∫ u in (0 : ℝ)..((Y : ℝ) / (j : ℝ)), g u) +
        (∫ u in (((j - 1 : ℕ) : ℝ) / (j : ℝ))..1, g u) ≤
      (c_opt / D) * (((Y + 1 : ℕ) : ℝ) / (j : ℝ)) := by
    have : (c_opt / D) * ((Y : ℝ) / (j : ℝ)) + (c_opt / D) * (1 / (j : ℝ)) =
        (c_opt / D) * (((Y + 1 : ℕ) : ℝ) / (j : ℝ)) := by push_cast; ring
    linarith
  linarith

/-! ### Rational Evaluation Helpers for `B3CertData.lean` -/

lemma F_opt_step_ge {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    F_opt a + min c_opt ((2 * b ^ 3) / (b ^ 6 - 1)) * (b - a) ≤ F_opt b := by
  have hb1 : 1 < b := ha.trans_le hab
  unfold F_opt
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_f_opt.intervalIntegrable 0 a) (continuous_f_opt.intervalIntegrable a b)]
  have hstep : min c_opt ((2 * b ^ 3) / (b ^ 6 - 1)) * (b - a) ≤ ∫ s in a..b, f_opt s := by
    rw [← f_opt_eq_min_of_gt_one hb1]
    calc f_opt b * (b - a)
        = ∫ _s in a..b, f_opt b := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ s in a..b, f_opt s :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (continuous_f_opt.intervalIntegrable a b) (fun s hs ↦ antitone_f_opt hs.2)
  linarith

lemma F_opt_tail_ge {w : ℝ} (hw : 3 / 2 ≤ w) :
    F_opt (3 / 2) + ((4 / 9 : ℝ) - 1 / w ^ 2) +
      (1 / 4 : ℝ) * ((4 / 9 : ℝ) ^ 4 - 1 / w ^ 8) ≤ F_opt w := by
  unfold F_opt
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_f_opt.intervalIntegrable 0 (3 / 2))
    (continuous_f_opt.intervalIntegrable (3 / 2) w)]
  let g : ℝ → ℝ := fun v ↦ 2 / v ^ 3 + 2 / v ^ 9
  let G : ℝ → ℝ := fun v ↦ (-1 : ℝ) * v ^ (-(2 : ℝ)) + (-(1 / 4 : ℝ)) * v ^ (-(8 : ℝ))
  have hG_deriv : ∀ v ∈ uIcc (3 / 2 : ℝ) w, HasDerivAt G (g v) v := by
    intro v hv
    rw [uIcc_of_le hw] at hv
    have hv_pos : 0 < v := by linarith [hv.1]
    have hv_ne : v ≠ 0 := hv_pos.ne'
    dsimp only [G, g]
    have hp2 := (Real.hasDerivAt_rpow_const (x := v) (p := -(2 : ℝ)) (Or.inl hv_ne)).const_mul (-1 : ℝ)
    have hp8 := (Real.hasDerivAt_rpow_const (x := v) (p := -(8 : ℝ)) (Or.inl hv_ne)).const_mul (-(1 / 4 : ℝ))
    refine (hp2.fun_add hp8).congr_deriv ?_
    have hr3 : v ^ (-(2 : ℝ) - 1) = (v ^ 3)⁻¹ := by
      rw [show -(2 : ℝ) - 1 = -(3 : ℝ) by norm_num, Real.rpow_neg hv_pos.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hr9 : v ^ (-(8 : ℝ) - 1) = (v ^ 9)⁻¹ := by
      rw [show -(8 : ℝ) - 1 = -(9 : ℝ) by norm_num, Real.rpow_neg hv_pos.le,
        show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hr3, hr9]
    field_simp
    ring
  have hg_int : IntervalIntegrable g volume (3 / 2) w := by
    refine ContinuousOn.intervalIntegrable (fun v hv ↦ ?_)
    rw [uIcc_of_le hw] at hv
    have hv_ne : v ≠ 0 := by linarith [hv.1]
    dsimp only [g]
    exact ((continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hv_ne)).add
      (continuousAt_const.div (continuousAt_id.pow 9) (pow_ne_zero 9 hv_ne))).continuousWithinAt
  have hftc : (∫ v in (3 / 2 : ℝ)..w, g v) = G w - G (3 / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hg_int
  have hpw : ∀ v ∈ Icc (3 / 2 : ℝ) w, g v ≤ f_opt v := by
    intro v hv
    have hv1 : 1 < v := by linarith [hv.1]
    rw [f_opt_eq_min_of_gt_one hv1]
    refine le_min ?_ ?_
    · -- On [3/2, ∞), 2/v^3 + 2/v^9 ≤ 2/(3/2)^3 + 2/(3/2)^9 < 441/338 = c_opt:
      dsimp only [g]
      unfold c_opt
      have h1 : v ^ 3 ≥ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hv.1 3
      have h2 : v ^ 9 ≥ (3 / 2 : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hv.1 9
      have hd1 : 2 / v ^ 3 ≤ 2 / (3 / 2 : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
      have hd2 : 2 / v ^ 9 ≤ 2 / (3 / 2 : ℝ) ^ 9 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
      linarith [show (2 : ℝ) / (3 / 2 : ℝ) ^ 3 + 2 / (3 / 2 : ℝ) ^ 9 < 441 / 338 by norm_num]
    · dsimp only [g]
      have hv_pos : 0 < v := by linarith [hv.1]
      have hden : 0 < v ^ 6 - 1 := s6_sub_one_pos_of_gt_one hv1
      have hv_ne : v ≠ 0 := hv_pos.ne'
      have hden_ne : v ^ 6 - 1 ≠ 0 := hden.ne'
      have hid : (2 * v ^ 3) / (v ^ 6 - 1) - (2 / v ^ 3 + 2 / v ^ 9) =
          2 / (v ^ 9 * (v ^ 6 - 1)) := by
        field_simp
        ring
      have hpos : 0 ≤ 2 / (v ^ 9 * (v ^ 6 - 1)) :=
        div_nonneg zero_le_two (mul_nonneg (pow_nonneg hv_pos.le 9) hden.le)
      linarith
  have hint_le : (∫ v in (3 / 2 : ℝ)..w, g v) ≤ ∫ v in (3 / 2 : ℝ)..w, f_opt v :=
    intervalIntegral.integral_mono_on hw hg_int
      (continuous_f_opt.intervalIntegrable (3 / 2) w) hpw
  rw [hftc] at hint_le
  have hG_diff : G w - G (3 / 2) =
      ((4 / 9 : ℝ) - 1 / w ^ 2) + (1 / 4 : ℝ) * ((4 / 9 : ℝ) ^ 4 - 1 / w ^ 8) := by
    have hw_pos : (0 : ℝ) < w := by linarith
    have h1 : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / x ^ 2 := fun x hx ↦ by
      rw [Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have h2 : ∀ x : ℝ, 0 < x → x ^ (-(8 : ℝ)) = 1 / x ^ 8 := fun x hx ↦ by
      rw [Real.rpow_neg hx.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    dsimp only [G]
    rw [h1 w hw_pos, h2 w hw_pos, h1 (3 / 2) (by norm_num), h2 (3 / 2) (by norm_num)]
    norm_num
    ring
  linarith

lemma H_opt_eq_div_of_one_le {d : ℝ} (hd : 1 ≤ d) : H_opt d = c_opt / d := by
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  unfold H_opt
  have hv_pos : 0 < d ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  have hv_le1 : d ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hd_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd (by norm_num))
  rw [F_opt_eq_mul_of_le hv_pos.le (hv_le1.trans (by norm_num))]
  calc d ^ (-(2 / 3 : ℝ)) * (c_opt * d ^ (-(1 / 3 : ℝ)))
      = c_opt * (d ^ (-(2 / 3 : ℝ)) * d ^ (-(1 / 3 : ℝ))) := by ring
    _ = c_opt * d ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hd_pos]; norm_num
    _ = c_opt / d := by rw [Real.rpow_neg_one, div_eq_mul_inv]

lemma H_opt_antitone : AntitoneOn H_opt (Ioi 0) := by
  intro a ha b hb hab
  rw [mem_Ioi] at ha hb
  have htan := H_opt_tangent_le hb ha
  have hneg := H_opt_deriv_neg hb
  have hnonpos : H_opt_deriv b * (a - b) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos hneg.le (by linarith)
  linarith

lemma H_opt_ge_of_le_cube {d u : ℝ} (hd : 0 < d) (hu : 0 < u) (hdu : d ≤ u ^ 3) :
    F_opt (1 / u) / u ^ 2 ≤ H_opt d := by
  have hu3_pos : 0 < u ^ 3 := pow_pos hu 3
  have h1 : H_opt (u ^ 3) ≤ H_opt d := H_opt_antitone hd hu3_pos hdu
  have h2 : H_opt (u ^ 3) = F_opt (1 / u) / u ^ 2 := by
    unfold H_opt
    have hr1 : (u ^ 3) ^ (-(2 / 3 : ℝ)) = 1 / u ^ 2 := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu.le]
      have : ((3 : ℕ) : ℝ) * -(2 / 3 : ℝ) = -(2 : ℝ) := by norm_num
      rw [this, Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div]
    have hr2 : (u ^ 3) ^ (-(1 / 3 : ℝ)) = 1 / u := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu.le]
      have : ((3 : ℕ) : ℝ) * -(1 / 3 : ℝ) = -(1 : ℝ) := by norm_num
      rw [this, Real.rpow_neg_one, one_div]
    rw [hr1, hr2]
    ring
  rwa [h2] at h1

end Erdos41.B3Kernel
