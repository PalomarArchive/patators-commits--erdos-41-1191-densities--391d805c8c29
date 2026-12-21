/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos41And1191.Defs
public import Erdos41And1191.OddRegularGrowth
public import Erdos41And1191.PolynomAndBessel
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Explicit `2√g / √(log 2)` Lower-Density Bounds for Infinite $g$-Golomb Rulers and Sidon Sets

Proves:
- `Erdos1191.erdos_1191.variants.golomb_liminf_le` (*Proposition 2 / O'Bryant `arXiv:2606.28651v3`*);
- `Erdos1191.erdos_1191.variants.liminf_le_two_div_sqrt_log_two` (*O'Bryant's explicit `2 / √(log 2)` Sidon upper bound*);
- `Erdos1191.erdos_1191.variants.liminf_le` (*Verbatim `FormalConjectures/ErdosProblems/1191.lean`*);
- `Erdos158.erdos_158.variants.isSidon_two_div_sqrt_log_two`; and
- `Erdos158.erdos_158.variants.isSidon'` (*Verbatim `FormalConjectures/ErdosProblems/158.lean`*).

The proof is completely elementary and integral-free, combining discrete sliding-window
double-counting, Abel summation by parts, and four telescoping applications of `Real.add_one_le_exp`.
-/

@[expose] public section

open Filter Real
open scoped Classical

namespace Erdos1191

/-! ### Elementary Logarithmic & Telescoping Helpers (Zero Integrals, Zero Derivatives) -/

private lemma log_le_sub_one_pos {z : ℝ} (hz : 0 < z) : Real.log z ≤ z - 1 := by
  have h1 : (z - 1) + 1 ≤ Real.exp (z - 1) := Real.add_one_le_exp (z - 1)
  exact (Real.log_le_iff_le_exp hz).2 (by linarith)

private lemma exp_one_lt_eight : Real.exp 1 < 8 := by
  have hhalf : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have hquarter : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
    calc (1 : ℝ) / 4 = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) := by norm_num
      _ ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) :=
          mul_le_mul hhalf hhalf (by norm_num) (Real.exp_nonneg _)
      _ = Real.exp (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (Real.exp_add _ _).symm
      _ = Real.exp (-1) := by norm_num
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h1 : (1 : ℝ) ≤ 4 * Real.exp (-1) := by linarith
    have h2 : Real.exp 1 * 1 ≤ Real.exp 1 * (4 * Real.exp (-1)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    have hcancel : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]; norm_num
    linarith [show Real.exp 1 * (4 * Real.exp (-1)) = 4 * (Real.exp 1 * Real.exp (-1)) by ring]
  linarith

private lemma div_le_log_sub_log_le_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b - a) / a := by
  constructor
  · have h1 := log_le_sub_one_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h2 : a / b - 1 = -((b - a) / b) := by rw [div_sub_one hb.ne']; ring
    linarith
  · have h1 := log_le_sub_one_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h1
    have h2 : b / a - 1 = (b - a) / a := div_sub_one ha.ne'
    linarith

private lemma sum_Ioc_sub (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    (∑ x ∈ Finset.Ioc A B, (f x - f (x - 1))) = f B - f A := by
  induction B, hAB using Nat.le_induction with
  | base =>
      simp
  | succ m hm ih =>
      have hins : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnot : (m + 1) ∉ Finset.Ioc A m := by
        simp [Finset.mem_Ioc]
      rw [hins, Finset.sum_insert hnot, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_Ioc_succ_sub (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    (∑ x ∈ Finset.Ioc A B, (f (x + 1) - f x)) = f (B + 1) - f (A + 1) := by
  induction B, hAB using Nat.le_induction with
  | base =>
      simp
  | succ m hm ih =>
      have hins : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnot : (m + 1) ∉ Finset.Ioc A m := by
        simp [Finset.mem_Ioc]
      rw [hins, Finset.sum_insert hnot, ih]
      ring

/-- Upper bound `∑_{t = A + 1}^B 1 / (t * log t) ≤ log(log B) - log(log A)` for `3 ≤ A ≤ B`. -/
private lemma sum_inv_mul_log_le {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    (∑ t ∈ Finset.Ioc (A : ℕ) B, (1 / ((t : ℝ) * Real.log (t : ℝ)))) ≤
      Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) := by
  have hterm : ∀ t ∈ Finset.Ioc (A : ℕ) B,
      (1 / ((t : ℝ) * Real.log (t : ℝ))) ≤
        Real.log (Real.log (t : ℝ)) - Real.log (Real.log ((t - 1 : ℕ) : ℝ)) := by
    intro t ht
    rw [Finset.mem_Ioc] at ht
    have ht4 : 4 ≤ t := by omega
    have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
      have : 1 ≤ t - 1 := by omega
      exact_mod_cast this
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hlog_tm1_pos : 0 < Real.log ((t - 1 : ℕ) : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.2 (by omega))
    have hlog_t_pos : 0 < Real.log (t : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.2 (by omega))
    have hstep1 := (div_le_log_sub_log_le_div htm1_pos ht_pos).1
    have hsub1 : (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t)]; simp
    rw [hsub1] at hstep1
    have hstep2 := div_le_div_of_nonneg_right hstep1 hlog_t_pos.le
    have hstep3 := (div_le_log_sub_log_le_div hlog_tm1_pos hlog_t_pos).1
    calc (1 / ((t : ℝ) * Real.log (t : ℝ)))
        = (1 / (t : ℝ)) / Real.log (t : ℝ) := by ring
      _ ≤ (Real.log (t : ℝ) - Real.log ((t - 1 : ℕ) : ℝ)) / Real.log (t : ℝ) := hstep2
      _ ≤ Real.log (Real.log (t : ℝ)) - Real.log (Real.log ((t - 1 : ℕ) : ℝ)) := hstep3
  calc (∑ t ∈ Finset.Ioc (A : ℕ) B, (1 / ((t : ℝ) * Real.log (t : ℝ))))
      ≤ ∑ t ∈ Finset.Ioc (A : ℕ) B,
          (Real.log (Real.log (t : ℝ)) - Real.log (Real.log ((t - 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) :=
        sum_Ioc_sub (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) hAB

/-- Lower bound `log(log(B + 1)) - log(log(A + 1)) ≤ ∑_{x = A + 1}^B 1 / (x * log x)` for `2 ≤ A ≤ B`. -/
private lemma log_log_sub_le_sum_inv_mul_log {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ)) ≤
      ∑ x ∈ Finset.Ioc (A : ℕ) B, (1 / ((x : ℝ) * Real.log (x : ℝ))) := by
  have hterm : ∀ x ∈ Finset.Ioc (A : ℕ) B,
      Real.log (Real.log ((x + 1 : ℕ) : ℝ)) - Real.log (Real.log (x : ℝ)) ≤
        (1 / ((x : ℝ) * Real.log (x : ℝ))) := by
    intro x hx
    rw [Finset.mem_Ioc] at hx
    have hx3 : 3 ≤ x := by omega
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    have hx1_pos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
    have hlog_x_pos : 0 < Real.log (x : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.2 (by omega))
    have hlog_x1_pos : 0 < Real.log ((x + 1 : ℕ) : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.2 (by omega))
    have hstep1 := (div_le_log_sub_log_le_div hlog_x_pos hlog_x1_pos).2
    have hstep2 := (div_le_log_sub_log_le_div hx_pos hx1_pos).2
    have hsub1 : ((x + 1 : ℕ) : ℝ) - (x : ℝ) = 1 := by push_cast; ring
    rw [hsub1] at hstep2
    calc Real.log (Real.log ((x + 1 : ℕ) : ℝ)) - Real.log (Real.log (x : ℝ))
        ≤ (Real.log ((x + 1 : ℕ) : ℝ) - Real.log (x : ℝ)) / Real.log (x : ℝ) := hstep1
      _ ≤ (1 / (x : ℝ)) / Real.log (x : ℝ) :=
          div_le_div_of_nonneg_right hstep2 hlog_x_pos.le
      _ = 1 / ((x : ℝ) * Real.log (x : ℝ)) := by ring
  calc Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ))
      = ∑ x ∈ Finset.Ioc (A : ℕ) B,
          (Real.log (Real.log ((x + 1 : ℕ) : ℝ)) - Real.log (Real.log (x : ℝ))) :=
        (sum_Ioc_succ_sub (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) hAB).symm
    _ ≤ ∑ x ∈ Finset.Ioc (A : ℕ) B, (1 / ((x : ℝ) * Real.log (x : ℝ))) :=
        Finset.sum_le_sum hterm

/-- Elementary discrete derivative lower bound for `√(x / log x)` weighted by `1 / √(x * log x)`. -/
private lemma sqrt_div_log_increment_ge {x N : ℕ} (hN : 4 ≤ N) (hx : 2 * N < x) :
    ((1 : ℝ) / 2) * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
        (1 / ((x : ℝ) * Real.log (x : ℝ))) ≤
      (1 / Real.sqrt ((x : ℝ) * Real.log (x : ℝ))) *
        (Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) -
          Real.sqrt (((x - 1 : ℕ) : ℝ) / Real.log ((x - 1 : ℕ) : ℝ))) := by
  have hx9 : 9 ≤ x := by omega
  have hxm1_ge_2N : 2 * N ≤ x - 1 := by omega
  have h2N_gt1 : (1 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    have : 1 < 2 * N := by omega
    exact_mod_cast this
  have hxm1_pos : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by
    have : 0 < x - 1 := by omega
    exact_mod_cast this
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlog_2N_pos : 0 < Real.log ((2 * N : ℕ) : ℝ) := Real.log_pos h2N_gt1
  have hlog_xm1_ge : Real.log ((2 * N : ℕ) : ℝ) ≤ Real.log ((x - 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hxm1_ge_2N)
  have hlog_xm1_pos : 0 < Real.log ((x - 1 : ℕ) : ℝ) := hlog_2N_pos.trans_le hlog_xm1_ge
  have hlog_x_pos : 0 < Real.log (x : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.2 (by omega))
  -- Check log(2N) > 1 since 2N ≥ 8 > e:
  have hlog_2N_gt1 : 1 < Real.log ((2 * N : ℕ) : ℝ) := by
    have hexp1_lt : Real.exp 1 < ((2 * N : ℕ) : ℝ) := by
      have h8 : (8 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
        have : 8 ≤ 2 * N := by omega
        exact_mod_cast this
      have he3 : Real.exp 1 < 8 := exp_one_lt_eight
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).2 hexp1_lt
  have hlog_xm1_gt1 : 1 < Real.log ((x - 1 : ℕ) : ℝ) := hlog_2N_gt1.trans_le hlog_xm1_ge
  -- Bound log x - log(x - 1) ≤ 1 / (x - 1):
  have hlog_diff_le :
      ((x - 1 : ℕ) : ℝ) * (Real.log (x : ℝ) - Real.log ((x - 1 : ℕ) : ℝ)) ≤ 1 := by
    have h1 := (div_le_log_sub_log_le_div hxm1_pos hx_pos).2
    have hsub1 : (x : ℝ) - ((x - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ x)]; simp
    rw [hsub1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hxm1_pos.le
    rwa [mul_div_cancel₀ _ hxm1_pos.ne'] at h2
  -- Ratio θ = ((x - 1) * log x) / (x * log(x - 1)) ∈ (0, 1):
  let θ : ℝ := (((x - 1 : ℕ) : ℝ) * Real.log (x : ℝ)) / ((x : ℝ) * Real.log ((x - 1 : ℕ) : ℝ))
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hsub1 : (x : ℝ) - ((x - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ x)]; simp
  have hnum_ge : Real.log ((x - 1 : ℕ) : ℝ) - 1 ≤
      (x : ℝ) * Real.log ((x - 1 : ℕ) : ℝ) - ((x - 1 : ℕ) : ℝ) * Real.log (x : ℝ) := by
    have hid : (x : ℝ) * Real.log ((x - 1 : ℕ) : ℝ) - ((x - 1 : ℕ) : ℝ) * Real.log (x : ℝ) =
        ((x : ℝ) - ((x - 1 : ℕ) : ℝ)) * Real.log ((x - 1 : ℕ) : ℝ) -
          ((x - 1 : ℕ) : ℝ) * (Real.log (x : ℝ) - Real.log ((x - 1 : ℕ) : ℝ)) := by ring
    rw [hid, hsub1]
    linarith
  have h1_sub_θ :
      (Real.log ((x - 1 : ℕ) : ℝ) - 1) / ((x : ℝ) * Real.log ((x - 1 : ℕ) : ℝ)) ≤ 1 - θ := by
    dsimp only [θ]
    have hden_pos : 0 < (x : ℝ) * Real.log ((x - 1 : ℕ) : ℝ) := by positivity
    rw [one_sub_div hden_pos.ne']
    exact div_le_div_of_nonneg_right hnum_ge hden_pos.le
  have hθ_le1 : θ ≤ 1 := by
    have h0 : 0 ≤ (Real.log ((x - 1 : ℕ) : ℝ) - 1) /
        ((x : ℝ) * Real.log ((x - 1 : ℕ) : ℝ)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hsqrt_θ_le1 : Real.sqrt θ ≤ 1 := by
    calc Real.sqrt θ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hθ_le1
      _ = 1 := Real.sqrt_one
  have h1_sub_sqrt_θ : (1 - θ) / 2 ≤ 1 - Real.sqrt θ := by
    have hsq : (Real.sqrt θ) ^ 2 = θ := Real.sq_sqrt hθ_nonneg
    have hprod : 1 - θ = (1 - Real.sqrt θ) * (1 + Real.sqrt θ) := by
      calc 1 - θ = 1 - (Real.sqrt θ) ^ 2 := by rw [hsq]
        _ = (1 - Real.sqrt θ) * (1 + Real.sqrt θ) := by ring
    have hsum_le2 : 1 + Real.sqrt θ ≤ 2 := by linarith
    have hdiff_nonneg : 0 ≤ 1 - Real.sqrt θ := by linarith
    have hmul : (1 - Real.sqrt θ) * (1 + Real.sqrt θ) ≤ (1 - Real.sqrt θ) * 2 :=
      mul_le_mul_of_nonneg_left hsum_le2 hdiff_nonneg
    linarith
  -- Rewrite the RHS product as (1 / log x) * (1 - √θ):
  have hrhs_eq :
      (1 / Real.sqrt ((x : ℝ) * Real.log (x : ℝ))) *
        (Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) -
          Real.sqrt (((x - 1 : ℕ) : ℝ) / Real.log ((x - 1 : ℕ) : ℝ))) =
      (1 / Real.log (x : ℝ)) * (1 - Real.sqrt θ) := by
    rw [mul_sub]
    have hterm1 : (1 / Real.sqrt ((x : ℝ) * Real.log (x : ℝ))) *
        Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) = 1 / Real.log (x : ℝ) := by
      rw [Real.sqrt_mul hx_pos.le, Real.sqrt_div hx_pos.le]
      have hsx : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.2 hx_pos).ne'
      have hsl : Real.sqrt (Real.log (x : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hlog_x_pos).ne'
      have hsq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) =
          Real.log (x : ℝ) := Real.mul_self_sqrt hlog_x_pos.le
      calc (1 / (Real.sqrt (x : ℝ) * Real.sqrt (Real.log (x : ℝ)))) *
            (Real.sqrt (x : ℝ) / Real.sqrt (Real.log (x : ℝ)))
          = 1 / (Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ))) := by
              field_simp
        _ = 1 / Real.log (x : ℝ) := by rw [hsq]
    have hterm2 : (1 / Real.sqrt ((x : ℝ) * Real.log (x : ℝ))) *
        Real.sqrt (((x - 1 : ℕ) : ℝ) / Real.log ((x - 1 : ℕ) : ℝ)) =
        (1 / Real.log (x : ℝ)) * Real.sqrt θ := by
      have hθ_split : Real.sqrt θ =
          (Real.sqrt ((x - 1 : ℕ) : ℝ) * Real.sqrt (Real.log (x : ℝ))) /
            (Real.sqrt (x : ℝ) * Real.sqrt (Real.log ((x - 1 : ℕ) : ℝ))) := by
        dsimp only [θ]
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hxm1_pos.le, Real.sqrt_mul hx_pos.le]
      rw [hθ_split, Real.sqrt_mul hx_pos.le, Real.sqrt_div hxm1_pos.le]
      have hsx : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.2 hx_pos).ne'
      have hsl : Real.sqrt (Real.log (x : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hlog_x_pos).ne'
      have hsl1 : Real.sqrt (Real.log ((x - 1 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hlog_xm1_pos).ne'
      calc (1 / (Real.sqrt (x : ℝ) * Real.sqrt (Real.log (x : ℝ)))) *
            (Real.sqrt ((x - 1 : ℕ) : ℝ) / Real.sqrt (Real.log ((x - 1 : ℕ) : ℝ)))
          = (1 / (Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)))) *
              ((Real.sqrt ((x - 1 : ℕ) : ℝ) * Real.sqrt (Real.log (x : ℝ))) /
                (Real.sqrt (x : ℝ) * Real.sqrt (Real.log ((x - 1 : ℕ) : ℝ)))) := by
              field_simp
        _ = (1 / Real.log (x : ℝ)) *
              ((Real.sqrt ((x - 1 : ℕ) : ℝ) * Real.sqrt (Real.log (x : ℝ))) /
                (Real.sqrt (x : ℝ) * Real.sqrt (Real.log ((x - 1 : ℕ) : ℝ)))) := by
              rw [Real.mul_self_sqrt hlog_x_pos.le]
    rw [hterm1, hterm2]
    ring
  rw [hrhs_eq]
  have h1_div_mon : 1 - 1 / Real.log ((2 * N : ℕ) : ℝ) ≤
      (Real.log ((x - 1 : ℕ) : ℝ) - 1) / Real.log ((x - 1 : ℕ) : ℝ) := by
    rw [sub_div, div_self hlog_xm1_pos.ne']
    have : 1 / Real.log ((x - 1 : ℕ) : ℝ) ≤ 1 / Real.log ((2 * N : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hlog_2N_pos hlog_xm1_ge
    linarith
  calc ((1 : ℝ) / 2) * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
        (1 / ((x : ℝ) * Real.log (x : ℝ)))
      = (1 / Real.log (x : ℝ)) *
          (((1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) / (x : ℝ)) / 2) := by ring
    _ ≤ (1 / Real.log (x : ℝ)) *
          ((((Real.log ((x - 1 : ℕ) : ℝ) - 1) / Real.log ((x - 1 : ℕ) : ℝ)) / (x : ℝ)) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact div_le_div_of_nonneg_right h1_div_mon hx_pos.le
    _ = (1 / Real.log (x : ℝ)) *
          (((Real.log ((x - 1 : ℕ) : ℝ) - 1) /
            ((x : ℝ) * Real.log ((x - 1 : ℕ) : ℝ))) / 2) := by
          congr 1; field_simp
    _ ≤ (1 / Real.log (x : ℝ)) * ((1 - θ) / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1_sub_θ (by norm_num))
            (by positivity)
    _ ≤ (1 / Real.log (x : ℝ)) * (1 - Real.sqrt θ) :=
          mul_le_mul_of_nonneg_left h1_sub_sqrt_θ (by positivity)

/-- Summation by parts on `Ioc A B` (`A + 1 ≤ B`) for non-increasing nonnegative weights `α`. -/
private lemma sum_Ioc_abel_lower (α E : ℕ → ℝ) {A B : ℕ} (hAB : A + 1 ≤ B)
    (hα_pos : ∀ x ∈ Finset.Ioc A B, 0 ≤ α x)
    (hα_anti : ∀ x : ℕ, A + 1 ≤ x → x < B → α (x + 1) ≤ α x)
    (hE_nonneg : ∀ x ∈ Finset.Ioc A B, 0 ≤ E x) :
    0 ≤ (∑ x ∈ Finset.Ioc A B, α x * (E x - E (x - 1))) + α (A + 1) * E A := by
  suffices hstrong : ∀ m : ℕ, A + 1 ≤ m → m ≤ B →
      α m * E m ≤ (∑ x ∈ Finset.Ioc A m, α x * (E x - E (x - 1))) + α (A + 1) * E A by
    have hB := hstrong B hAB le_rfl
    have hB_mem : B ∈ Finset.Ioc A B := Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩
    have h0 : 0 ≤ α B * E B := mul_nonneg (hα_pos B hB_mem) (hE_nonneg B hB_mem)
    linarith
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base =>
      intro _
      have hIoc : Finset.Ioc A (A + 1) = {A + 1} := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_singleton]
        omega
      rw [hIoc, Finset.sum_singleton]
      simp only [Nat.add_sub_cancel]
      ring_nf
      exact le_rfl
  | succ m hm ih =>
      intro hmB
      have hm_le : m ≤ B := by omega
      have hprev := ih hm_le
      have hins : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnot : (m + 1) ∉ Finset.Ioc A m := by
        simp [Finset.mem_Ioc]
      rw [hins, Finset.sum_insert hnot]
      simp only [Nat.add_sub_cancel]
      have hEm_nonneg : 0 ≤ E m :=
        hE_nonneg m (Finset.mem_Ioc.2 ⟨by omega, hm_le⟩)
      have hanti : α (m + 1) ≤ α m := hα_anti m hm (by omega)
      have hstep : 0 ≤ (α m - α (m + 1)) * E m :=
        mul_nonneg (sub_nonneg.2 hanti) hEm_nonneg
      linarith

/-! ### Finite $g$-Golomb Ruler Sliding-Window Second-Moment Bound -/

private lemma golomb_fiber_card_le {g : ℕ} {A : Set ℕ} (hAg : IsGolombRuler g A)
    (S : Finset ℕ) (hSA : (S : Set ℕ) ⊆ A) {d : ℕ} (hd : 1 ≤ d) :
    (((S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d)).card) ≤ g := by
  let F := (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d)
  have hsub : (F : Set (ℕ × ℕ)) ⊆
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1 ∧ p.1 - p.2 = d} := by
    intro p hp
    have hp' : p ∈ F := hp
    simp only [F, Finset.mem_filter, Finset.mem_product] at hp'
    exact ⟨hSA hp'.1.1, hSA hp'.1.2, hp'.2.1, hp'.2.2⟩
  have henc : ((F.card : ENat)) ≤ (g : ENat) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact (Set.encard_le_encard hsub).trans (hAg d hd)
  exact ENat.natCast_le_natCast.1 henc

private lemma golomb_finset_card_le {g : ℕ} {A : Set ℕ} (hAg : IsGolombRuler g A)
    {a M : ℕ} (S : Finset ℕ) (hSA : (S : Set ℕ) ⊆ A) (hSI : S ⊆ Finset.Ioc a (a + M)) :
    (S.card : ℝ) ≤ Real.sqrt (2 * (g : ℝ) * (M : ℝ)) + 1 := by
  by_cases hSc : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hSc
    have h2 : (0 : ℝ) ≤ Real.sqrt (2 * (g : ℝ) * (M : ℝ)) := Real.sqrt_nonneg _
    linarith
  · let P := (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.2 < p.1)
    have hP_sub : P ⊆ (Finset.Icc 1 M).biUnion
        (fun d ↦ (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d)) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      have hp1 := Finset.mem_Ioc.1 (hSI hp.1.1)
      have hp2 := Finset.mem_Ioc.1 (hSI hp.1.2)
      refine Finset.mem_biUnion.2 ⟨p.1 - p.2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 hp.1, hp.2, rfl⟩
    have hP_card : P.card ≤ M * g := by
      calc P.card
          ≤ ((Finset.Icc 1 M).biUnion
              (fun d ↦ (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d))).card :=
            Finset.card_le_card hP_sub
        _ ≤ ∑ d ∈ Finset.Icc 1 M,
              ((S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ Finset.Icc 1 M, g :=
            Finset.sum_le_sum fun d hd ↦ golomb_fiber_card_le hAg S hSA (Finset.mem_Icc.1 hd).1
        _ = (Finset.Icc 1 M).card * g := by simp
        _ ≤ M * g := by rw [Nat.card_Icc]; exact Nat.mul_le_mul_right g (by omega)
    have hchoose : P.card = Nat.choose S.card 2 := card_strictPairs_eq_choose_two S
    have hsq_nat : (S.card - 1) * (S.card - 1) ≤ 2 * P.card := by
      rw [hchoose, Nat.choose_two_right]
      have h2_dvd : 2 ∣ S.card * (S.card - 1) := by
        rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨k * (S.card - 1), ?_⟩; rw [hk]; ring
        · refine ⟨S.card * k, ?_⟩; rw [hk]; simp; ring
      rw [Nat.mul_div_cancel' h2_dvd]
      have : (S.card - 1) * (S.card - 1) ≤ S.card * (S.card - 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact this
    have hsq_real : (((S.card - 1 : ℕ) : ℝ)) ^ 2 ≤ 2 * (g : ℝ) * (M : ℝ) := by
      have h1 : (S.card - 1) * (S.card - 1) ≤ 2 * (M * g) :=
        hsq_nat.trans (Nat.mul_le_mul_left 2 hP_card)
      have h2 : (((S.card - 1 : ℕ) : ℝ)) * (((S.card - 1 : ℕ) : ℝ)) ≤
          2 * ((M : ℝ) * (g : ℝ)) := by exact_mod_cast h1
      linarith [show (((S.card - 1 : ℕ) : ℝ)) ^ 2 =
        (((S.card - 1 : ℕ) : ℝ)) * (((S.card - 1 : ℕ) : ℝ)) by ring,
        show 2 * ((M : ℝ) * (g : ℝ)) = 2 * (g : ℝ) * (M : ℝ) by ring]
    have hle_sqrt : (((S.card - 1 : ℕ) : ℝ)) ≤ Real.sqrt (2 * (g : ℝ) * (M : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (S.card - 1))]
      exact Real.sqrt_le_sqrt hsq_real
    have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
    linarith

private lemma two_mul_sum_sub_le_sq (N : ℕ) :
    2 * (∑ d ∈ Finset.Icc 1 (N - 1), (N - d)) ≤ N * N := by
  induction N with
  | zero => simp
  | succ m ih =>
      simp only [Nat.add_sub_cancel]
      cases m with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel] at ih
          have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext d
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : (k + 1) ∉ Finset.Icc 1 k := by simp [Finset.mem_Icc]
          rw [hsplit, Finset.sum_insert hnot]
          have hfirst : k + 1 + 1 - (k + 1) = 1 := by omega
          have hinc : (∑ d ∈ Finset.Icc 1 k, (k + 1 + 1 - d)) =
              (∑ d ∈ Finset.Icc 1 k, (k + 1 - d)) + k := by
            have h1 : ∀ d ∈ Finset.Icc 1 k, k + 1 + 1 - d = (k + 1 - d) + 1 := by
              intro d hd
              rw [Finset.mem_Icc] at hd
              omega
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
            simp [Nat.card_Icc]
          rw [hfirst, hinc]
          nlinarith

/-- Sliding-window second moment bound `∑_{t ∈ Ioc N U} |A ∩ (t, t + N]|^2 ≤ g N^2 + N (√(2g(U+N)) + 1)`. -/
private lemma golomb_sliding_window_sq_le {g N U : ℕ} {A : Set ℕ} (hAg : IsGolombRuler g A)
    (hN : 1 ≤ N) (_hNU : N ≤ U) :
    let W : ℕ → Finset ℕ := fun t ↦ (Finset.Ioc t (t + N)).filter (· ∈ A)
    (∑ t ∈ Finset.Ioc N U, ((W t).card : ℝ) ^ 2) ≤
      (g : ℝ) * (N : ℝ) ^ 2 +
        (N : ℝ) * (Real.sqrt (2 * (g : ℝ) * ((U + N : ℕ) : ℝ)) + 1) := by
  intro W
  let B : Finset ℕ := (Finset.Ioc N (U + N)).filter (· ∈ A)
  have hBA : (B : Set ℕ) ⊆ A := by
    intro x hx
    exact (Finset.mem_filter.1 hx).2
  have hWB : ∀ t ∈ Finset.Ioc N U, W t ⊆ B := by
    intro t ht x hx
    rw [Finset.mem_Ioc] at ht
    simp only [W, B, Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, hx.2⟩
  -- 1. Linear sum ∑_{t ∈ Ioc N U} |W t| ≤ N * |B|:
  have hlin_nat : (∑ t ∈ Finset.Ioc N U, (W t).card) ≤ N * B.card := by
    have h1 : ∀ t ∈ Finset.Ioc N U,
        (W t).card = ∑ a ∈ B, (if a ∈ W t then 1 else 0) := by
      intro t ht
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hWB t ht)]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ a ∈ B, (∑ t ∈ Finset.Ioc N U, (if a ∈ W t then 1 else 0)) ≤ N := by
      intro a _ha
      rw [Finset.sum_boole]
      have hsub : (Finset.Ioc N U).filter (fun t ↦ a ∈ W t) ⊆ Finset.Icc (a - N) (a - 1) := by
        intro t ht
        simp only [W, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at ht ⊢
        omega
      calc ((Finset.Ioc N U).filter (fun t ↦ a ∈ W t)).card
          ≤ (Finset.Icc (a - N) (a - 1)).card := Finset.card_le_card hsub
        _ ≤ N := by rw [Nat.card_Icc]; omega
    calc (∑ a ∈ B, ∑ t ∈ Finset.Ioc N U, (if a ∈ W t then 1 else 0))
        ≤ ∑ _a ∈ B, N := Finset.sum_le_sum h2
      _ = N * B.card := by simp [mul_comm]
  -- 2. Off-diagonal sum ∑_{t ∈ Ioc N U} 2 * (W t).card.choose 2 ≤ g * N^2:
  let BP := (B ×ˢ B).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 < N)
  have hoff_nat : 2 * (∑ t ∈ Finset.Ioc N U, Nat.choose (W t).card 2) ≤ g * (N * N) := by
    have h1 : ∀ t ∈ Finset.Ioc N U,
        Nat.choose (W t).card 2 = ∑ p ∈ BP, (if p.1 ∈ W t ∧ p.2 ∈ W t then 1 else 0) := by
      intro t ht
      rw [← card_strictPairs_eq_choose_two (W t), Finset.sum_boole]
      congr 1
      ext p
      simp only [BP, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hlt⟩
        have hp1B := hWB t ht hp1
        have hp2B := hWB t ht hp2
        have hW1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp1).1)
        have hW2 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp2).1)
        exact ⟨⟨⟨hp1B, hp2B⟩, hlt, by omega⟩, ⟨hp1, hp2⟩⟩
      · rintro ⟨⟨_, hlt, _⟩, ⟨hp1, hp2⟩⟩
        exact ⟨⟨hp1, hp2⟩, hlt⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ p ∈ BP,
        (∑ t ∈ Finset.Ioc N U, (if p.1 ∈ W t ∧ p.2 ∈ W t then 1 else 0)) ≤ N - (p.1 - p.2) := by
      intro p hp
      simp only [BP, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.sum_boole]
      have hsub : (Finset.Ioc N U).filter (fun t ↦ p.1 ∈ W t ∧ p.2 ∈ W t) ⊆
          Finset.Icc (p.1 - N) (p.2 - 1) := by
        intro t ht
        simp only [W, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at ht ⊢
        omega
      calc ((Finset.Ioc N U).filter (fun t ↦ p.1 ∈ W t ∧ p.2 ∈ W t)).card
          ≤ (Finset.Icc (p.1 - N) (p.2 - 1)).card := Finset.card_le_card hsub
        _ ≤ N - (p.1 - p.2) := by
            rw [Nat.card_Icc]
            have : 1 ≤ p.2 := by
              have hp2B := hp.1.2
              simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hp2B
              omega
            omega
    -- Partition BP by difference d = p.1 - p.2 ∈ Icc 1 (N - 1):
    have hBP_sub : BP ⊆ (Finset.Icc 1 (N - 1)).biUnion
        (fun d ↦ (B ×ˢ B).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d)) := by
      intro p hp
      simp only [BP, Finset.mem_filter, Finset.mem_product] at hp
      refine Finset.mem_biUnion.2 ⟨p.1 - p.2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 hp.1, hp.2.1, rfl⟩
    have hdisj_fib : ∀ d₁ ∈ Finset.Icc 1 (N - 1), ∀ d₂ ∈ Finset.Icc 1 (N - 1), d₁ ≠ d₂ →
        Disjoint ((B ×ˢ B).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d₁))
          ((B ×ˢ B).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d₂)) := by
      intro d₁ _ d₂ _ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      omega
    have hBP_sum : (∑ p ∈ BP, (N - (p.1 - p.2))) ≤
        g * ∑ d ∈ Finset.Icc 1 (N - 1), (N - d) := by
      calc (∑ p ∈ BP, (N - (p.1 - p.2)))
          ≤ ∑ p ∈ (Finset.Icc 1 (N - 1)).biUnion
              (fun d ↦ (B ×ˢ B).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d)),
              (N - (p.1 - p.2)) :=
            Finset.sum_le_sum_of_subset hBP_sub
        _ = ∑ d ∈ Finset.Icc 1 (N - 1),
              ∑ p ∈ (B ×ˢ B).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d),
                (N - (p.1 - p.2)) :=
            Finset.sum_biUnion hdisj_fib
        _ = ∑ d ∈ Finset.Icc 1 (N - 1),
              ((B ×ˢ B).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d)).card * (N - d) := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            have hconst : ∀ p ∈ (B ×ˢ B).filter (fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ p.1 - p.2 = d),
                N - (p.1 - p.2) = N - d := by
              intro p hp
              rw [(Finset.mem_filter.1 hp).2.2]
            rw [Finset.sum_congr rfl hconst]
            simp
        _ ≤ ∑ d ∈ Finset.Icc 1 (N - 1), g * (N - d) := by
            refine Finset.sum_le_sum fun d hd ↦
              Nat.mul_le_mul_right _ (golomb_fiber_card_le hAg B hBA (Finset.mem_Icc.1 hd).1)
        _ = g * ∑ d ∈ Finset.Icc 1 (N - 1), (N - d) := (Finset.mul_sum _ _ _).symm
    calc 2 * (∑ p ∈ BP, ∑ t ∈ Finset.Ioc N U, (if p.1 ∈ W t ∧ p.2 ∈ W t then 1 else 0))
        ≤ 2 * (∑ p ∈ BP, (N - (p.1 - p.2))) :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum h2)
      _ ≤ 2 * (g * ∑ d ∈ Finset.Icc 1 (N - 1), (N - d)) :=
          Nat.mul_le_mul_left 2 hBP_sum
      _ = g * (2 * ∑ d ∈ Finset.Icc 1 (N - 1), (N - d)) := by ring
      _ ≤ g * (N * N) := Nat.mul_le_mul_left g (two_mul_sum_sub_le_sq N)
  -- 3. Combine n^2 = 2 * n.choose 2 + n and B.card ≤ √(2 g (U + N)) + 1:
  have hsq_split : ∀ n : ℕ, n * n = 2 * Nat.choose n 2 + n := by
    intro n
    rw [Nat.choose_two_right]
    have h2_dvd : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k * (n - 1), ?_⟩; rw [hk]; ring
      · refine ⟨n * k, ?_⟩; rw [hk]; simp; ring
    rw [Nat.mul_div_cancel' h2_dvd]
    cases n with
    | zero => simp
    | succ m => simp [Nat.mul_succ]
  have htot_nat : (∑ t ∈ Finset.Ioc N U, (W t).card * (W t).card) ≤
      g * (N * N) + N * B.card := by
    have hrew : (∑ t ∈ Finset.Ioc N U, (W t).card * (W t).card) =
        2 * (∑ t ∈ Finset.Ioc N U, Nat.choose (W t).card 2) +
          ∑ t ∈ Finset.Ioc N U, (W t).card := by
      simp_rw [hsq_split]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hrew]
    exact Nat.add_le_add hoff_nat hlin_nat
  have hB_sub_Ioc : B ⊆ Finset.Ioc 0 (0 + (U + N)) := by
    intro x hx
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
    omega
  have hB_real := golomb_finset_card_le hAg B hBA hB_sub_Ioc
  have htot_real : (∑ t ∈ Finset.Ioc N U, ((W t).card : ℝ) ^ 2) ≤
      (g : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) * (B.card : ℝ) := by
    have hcast : ((∑ t ∈ Finset.Ioc N U, (W t).card * (W t).card : ℕ) : ℝ) ≤
        ((g * (N * N) + N * B.card : ℕ) : ℝ) := by exact_mod_cast htot_nat
    push_cast at hcast
    convert hcast using 1 <;> ring_nf
  have hNB : (N : ℝ) * (B.card : ℝ) ≤
      (N : ℝ) * (Real.sqrt (2 * (g : ℝ) * ((U + N : ℕ) : ℝ)) + 1) :=
    mul_le_mul_of_nonneg_left hB_real (Nat.cast_nonneg N)
  linarith

/-! ### Core Contradiction Engine: `c * √(x / log x) ≤ |A ∩ [1, x]|` Eventually Implies `c^2 log 2 ≤ 4 g` -/

set_option maxHeartbeats 800000 in
protected lemma le_four_mul_of_eventually_ge {g : ℕ} (_hg : 1 ≤ g) {A : Set ℕ}
    (hAg : IsGolombRuler g A) {c : ℝ} (hc_pos : 0 < c) {x₀ : ℕ}
    (hA_lower : ∀ x : ℕ, x₀ ≤ x →
      c * Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ)) :
    c ^ 2 * Real.log 2 ≤ 4 * (g : ℝ) := by
  -- For every fixed rational exponent ratio (2q - 1) / q (q ≥ 3) and arbitrarily large m ≥ 1,
  -- set N = 2^(q * m) and U = 2^((2q - 1) * m):
  have hfor_qm : ∀ (q m : ℕ), 3 ≤ q → 4 ≤ m → x₀ ≤ 2 ^ (q * m) →
      let N : ℕ := 2 ^ (q * m)
      let U : ℕ := 2 ^ ((2 * q - 1) * m)
      (c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
          (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
            Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) -
        (1 / Real.sqrt (((2 * N + 1 : ℕ) : ℝ) * Real.log ((2 * N + 1 : ℕ) : ℝ))) *
          (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1)) ≤
      Real.sqrt (Real.log (Real.log (U : ℝ)) - Real.log (Real.log (N : ℝ))) *
        Real.sqrt ((g : ℝ) + (Real.sqrt (2 * (g : ℝ) * ((U + N : ℕ) : ℝ)) + 1) / (N : ℝ)) := by
    intro q m hq hm hx₀qm N U
    have hqm_ge12 : 12 ≤ q * m := by nlinarith
    have hN4 : 4 ≤ N := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (q * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have h2N_lt_U : 2 * N + 1 ≤ U := by
      have hexp : q * m + 2 ≤ (2 * q - 1) * m := by
        have hq2 : q + 2 ≤ 2 * q - 1 := by omega
        have hmul := Nat.mul_le_mul_right m hq2
        rw [Nat.add_mul] at hmul
        omega
      have h4N : 4 * N ≤ U := by
        calc 4 * N = 2 ^ 2 * 2 ^ (q * m) := by dsimp only [N]; norm_num
          _ = 2 ^ (2 + q * m) := (pow_add 2 2 (q * m)).symm
          _ ≤ 2 ^ ((2 * q - 1) * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hNU : N ≤ U := by omega
    let W : ℕ → Finset ℕ := fun t ↦ (Finset.Ioc t (t + N)).filter (· ∈ A)
    let α : ℕ → ℝ := fun t ↦ 1 / Real.sqrt ((t : ℝ) * Real.log (t : ℝ))
    have hα_nonneg : ∀ t : ℕ, 0 ≤ α t := fun _ ↦ by dsimp only [α]; positivity
    have hα_anti : ∀ t₁ t₂ : ℕ, 3 ≤ t₁ → t₁ ≤ t₂ → α t₂ ≤ α t₁ := by
      intro t₁ t₂ ht₁ hle
      dsimp only [α]
      have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by positivity
      have hlog₁_pos : 0 < Real.log (t₁ : ℝ) :=
        Real.log_pos (Nat.one_lt_cast.2 (by omega))
      have hprod_pos : 0 < Real.sqrt ((t₁ : ℝ) * Real.log (t₁ : ℝ)) :=
        Real.sqrt_pos.2 (mul_pos ht₁_pos hlog₁_pos)
      refine one_div_le_one_div_of_le hprod_pos (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul (by exact_mod_cast hle)
        (Real.log_le_log ht₁_pos (by exact_mod_cast hle)) hlog₁_pos.le (by positivity)
    -- 1. Lower bound on ∑_{t ∈ Ioc N U} α t * |W t|:
    let A_mid : Finset ℕ := (Finset.Ioc (2 * N) U).filter (· ∈ A)
    have hcross_ge_mid :
        (N : ℝ) * (∑ a ∈ A_mid, α a) ≤ ∑ t ∈ Finset.Ioc N U, α t * ((W t).card : ℝ) := by
      have h1 : ∀ t ∈ Finset.Ioc N U,
          ((W t).card : ℝ) ≥ ∑ a ∈ A_mid, (if a ∈ W t then (1 : ℝ) else 0) := by
        intro t ht
        rw [Finset.sum_boole]
        have hsub : A_mid.filter (fun a ↦ a ∈ W t) ⊆ W t :=
          fun _ hx ↦ (Finset.mem_filter.1 hx).2
        exact_mod_cast Finset.card_le_card hsub
      have h2 : ∑ t ∈ Finset.Ioc N U, α t * (∑ a ∈ A_mid, (if a ∈ W t then (1 : ℝ) else 0)) ≤
          ∑ t ∈ Finset.Ioc N U, α t * ((W t).card : ℝ) :=
        Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (h1 t ht) (hα_nonneg t)
      have h3 : (∑ t ∈ Finset.Ioc N U, α t * (∑ a ∈ A_mid, (if a ∈ W t then (1 : ℝ) else 0))) =
          ∑ a ∈ A_mid, ∑ t ∈ Finset.Ioc N U, (if a ∈ W t then α t else 0) := by
        simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
        exact Finset.sum_comm
      have h4 : ∀ a ∈ A_mid,
          (N : ℝ) * α a ≤ ∑ t ∈ Finset.Ioc N U, (if a ∈ W t then α t else 0) := by
        intro a ha
        simp only [A_mid, Finset.mem_filter, Finset.mem_Ioc] at ha
        let T_a : Finset ℕ := Finset.Icc (a - N) (a - 1)
        have hTa_sub : T_a ⊆ Finset.Ioc N U := by
          intro t ht
          rw [Finset.mem_Icc] at ht
          rw [Finset.mem_Ioc]
          omega
        have hTa_in_W : ∀ t ∈ T_a, a ∈ W t := by
          intro t ht
          rw [Finset.mem_Icc] at ht
          simp only [W, Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨by omega, by omega⟩, ha.2⟩
        have hTa_α : ∀ t ∈ T_a, α a ≤ α t := by
          intro t ht
          rw [Finset.mem_Icc] at ht
          exact hα_anti t a (by omega) (by omega)
        have hTa_card : T_a.card = N := by
          dsimp only [T_a]; rw [Nat.card_Icc]; omega
        calc (N : ℝ) * α a
            = (T_a.card : ℝ) * α a := by rw [hTa_card]
          _ = ∑ _t ∈ T_a, α a := by simp
          _ ≤ ∑ t ∈ T_a, α t := Finset.sum_le_sum hTa_α
          _ = ∑ t ∈ T_a, (if a ∈ W t then α t else 0) :=
              Finset.sum_congr rfl fun t ht ↦ by simp [hTa_in_W t ht]
          _ ≤ ∑ t ∈ Finset.Ioc N U, (if a ∈ W t then α t else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hTa_sub
                (fun t _ _ ↦ by by_cases h : a ∈ W t <;> simp [h, hα_nonneg t])
      rw [h3] at h2
      calc (N : ℝ) * (∑ a ∈ A_mid, α a)
          = ∑ a ∈ A_mid, (N : ℝ) * α a := Finset.mul_sum _ _ _
        _ ≤ ∑ a ∈ A_mid, ∑ t ∈ Finset.Ioc N U, (if a ∈ W t then α t else 0) :=
            Finset.sum_le_sum h4
        _ ≤ ∑ t ∈ Finset.Ioc N U, α t * ((W t).card : ℝ) := h2
    -- 2. Rewrite ∑_{a ∈ A_mid} α a as ∑_{x ∈ Ioc (2N) U} α x * (cnt x - cnt (x - 1)) and apply Abel summation:
    let cnt : ℕ → ℝ := fun x ↦ (((Finset.Icc 1 x).filter (· ∈ A)).card : ℝ)
    let L_fn : ℕ → ℝ := fun x ↦ c * Real.sqrt ((x : ℝ) / Real.log (x : ℝ))
    have hcnt_step : ∀ x ∈ Finset.Ioc (2 * N) U,
        cnt x - cnt (x - 1) = if x ∈ A then 1 else 0 := by
      intro x hx
      rw [Finset.mem_Ioc] at hx
      have hx2 : 2 ≤ x := by omega
      have hsplit := Erdos41.filter_Ioc_card_add_Icc A (a := x - 1) (b := x) (by omega) (by omega)
      have hIoc_single : Finset.Ioc (x - 1) x = {x} := by
        ext z
        simp only [Finset.mem_Ioc, Finset.mem_singleton]
        omega
      rw [hIoc_single] at hsplit
      have hsingle_card : (({x} : Finset ℕ).filter (· ∈ A)).card = if x ∈ A then 1 else 0 := by
        rw [Finset.filter_singleton]
        by_cases hxA : x ∈ A <;> simp [hxA]
      rw [hsingle_card] at hsplit
      have hcast : ((if x ∈ A then 1 else 0 : ℕ) : ℝ) + cnt (x - 1) = cnt x := by
        dsimp only [cnt]
        exact_mod_cast hsplit
      split_ifs at hcast ⊢ <;> push_cast at hcast <;> linarith
    have hAmid_eq : (∑ a ∈ A_mid, α a) =
        ∑ x ∈ Finset.Ioc (2 * N) U, α x * (cnt x - cnt (x - 1)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hcnt_step x hx]
      split_ifs <;> ring
    have hE_nonneg : ∀ x ∈ Finset.Ioc (2 * N) U, 0 ≤ cnt x - L_fn x := by
      intro x hx
      rw [Finset.mem_Ioc] at hx
      dsimp only [cnt, L_fn]
      rw [← Erdos41.ncard_inter_Icc_eq_filter_card]
      have hx_ge : x₀ ≤ x := hx₀qm.trans (by dsimp only [N] at hx; omega)
      linarith [hA_lower x hx_ge]
    have habel := sum_Ioc_abel_lower α (fun x ↦ cnt x - L_fn x) h2N_lt_U
      (fun x _ ↦ hα_nonneg x)
      (fun x hx1 _ ↦ hα_anti x (x + 1) (by omega) (Nat.le_succ x))
      hE_nonneg
    have hL2N_nonneg : 0 ≤ L_fn (2 * N) := by dsimp only [L_fn]; positivity
    have hcnt2N_le : cnt (2 * N) ≤ Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1 := by
      dsimp only [cnt]
      have hsub : (Finset.Icc 1 (2 * N)).filter (· ∈ A) ⊆ Finset.Ioc 0 (0 + 2 * N) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hz ⊢
        omega
      exact golomb_finset_card_le hAg _ (fun z hz ↦ (Finset.mem_filter.1 hz).2) hsub
    have hAmid_ge :
        c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
            (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
              Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) -
          α (2 * N + 1) * (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1) ≤
        ∑ a ∈ A_mid, α a := by
      rw [hAmid_eq]
      have hdiff_split :
          (∑ x ∈ Finset.Ioc (2 * N) U, α x * ((cnt x - L_fn x) - (cnt (x - 1) - L_fn (x - 1)))) =
          (∑ x ∈ Finset.Ioc (2 * N) U, α x * (cnt x - cnt (x - 1))) -
            (∑ x ∈ Finset.Ioc (2 * N) U, α x * (L_fn x - L_fn (x - 1))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hdiff_split] at habel
      have hL_inc_sum :
          c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
              (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
                Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) ≤
          ∑ x ∈ Finset.Ioc (2 * N) U, α x * (L_fn x - L_fn (x - 1)) := by
        have hpt : ∀ x ∈ Finset.Ioc (2 * N) U,
            c * (((1 : ℝ) / 2) * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
              (1 / ((x : ℝ) * Real.log (x : ℝ)))) ≤
            α x * (L_fn x - L_fn (x - 1)) := by
          intro x hx
          rw [Finset.mem_Ioc] at hx
          have hinc := sqrt_div_log_increment_ge hN4 hx.1
          have h1 := mul_le_mul_of_nonneg_left hinc hc_pos.le
          calc c * (((1 : ℝ) / 2) * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
                (1 / ((x : ℝ) * Real.log (x : ℝ))))
              ≤ c * ((1 / Real.sqrt ((x : ℝ) * Real.log (x : ℝ))) *
                  (Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) -
                    Real.sqrt (((x - 1 : ℕ) : ℝ) / Real.log ((x - 1 : ℕ) : ℝ)))) := h1
            _ = α x * (L_fn x - L_fn (x - 1)) := by dsimp only [α, L_fn]; ring
        have hfactor_nonneg : 0 ≤ c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) := by
          have hlog_gt1 : 1 < Real.log ((2 * N : ℕ) : ℝ) := by
            have h8 : (8 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
              have : 8 ≤ 2 * N := by omega
              exact_mod_cast this
            have he3 : Real.exp 1 < 8 := exp_one_lt_eight
            exact (Real.lt_log_iff_exp_lt (by positivity)).2 (by linarith)
          have : 1 / Real.log ((2 * N : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ hlog_gt1.le (by positivity)
          exact mul_nonneg (by positivity) (by linarith)
        calc c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
              (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
                Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)))
            ≤ c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
                (∑ x ∈ Finset.Ioc (2 * N : ℕ) U, (1 / ((x : ℝ) * Real.log (x : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (log_log_sub_le_sum_inv_mul_log (by omega) (by omega)) hfactor_nonneg
          _ = ∑ x ∈ Finset.Ioc (2 * N : ℕ) U,
                c * (((1 : ℝ) / 2) * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
                  (1 / ((x : ℝ) * Real.log (x : ℝ)))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
          _ ≤ ∑ x ∈ Finset.Ioc (2 * N : ℕ) U, α x * (L_fn x - L_fn (x - 1)) :=
              Finset.sum_le_sum hpt
      have hbdry : α (2 * N + 1) * (cnt (2 * N) - L_fn (2 * N)) ≤
          α (2 * N + 1) * (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (hα_nonneg _)
      linarith
    -- 3. Upper bound on ∑_{t ∈ Ioc N U} (α t)^2 and Cauchy–Schwarz:
    have hα_sq_sum :
        (∑ t ∈ Finset.Ioc N U, (α t) ^ 2) ≤
          Real.log (Real.log (U : ℝ)) - Real.log (Real.log (N : ℝ)) := by
      have hsq_eq : ∀ t ∈ Finset.Ioc N U, (α t) ^ 2 = 1 / ((t : ℝ) * Real.log (t : ℝ)) := by
        intro t ht
        rw [Finset.mem_Ioc] at ht
        dsimp only [α]
        rw [div_pow, one_pow, Real.sq_sqrt]
        exact mul_nonneg (by positivity)
          (Real.log_nonneg (Nat.one_le_cast.2 (by omega)))
      rw [Finset.sum_congr rfl hsq_eq]
      exact sum_inv_mul_log_le (by omega) hNU
    have hW_sq_sum := golomb_sliding_window_sq_le hAg (by omega) hNU
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc N U) α (fun t ↦ ((W t).card : ℝ))
    -- Take square root after dividing by N^2:
    by_cases hlhs_neg :
        (c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
            (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
              Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) -
          α (2 * N + 1) * (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1)) ≤ 0
    · exact hlhs_neg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have hlhs_pos : 0 <
          c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
            (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
              Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) -
          α (2 * N + 1) * (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1) :=
        lt_of_not_ge hlhs_neg
      have hN_lhs_le :
          (N : ℝ) * (c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
              (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
                Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) -
            α (2 * N + 1) * (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1)) ≤
          ∑ t ∈ Finset.Ioc N U, α t * ((W t).card : ℝ) :=
        (mul_le_mul_of_nonneg_left hAmid_ge hN_pos.le).trans hcross_ge_mid
      have hlogU_gt_logN : 0 ≤ Real.log (Real.log (U : ℝ)) - Real.log (Real.log (N : ℝ)) := by
        have h1 : (0 : ℝ) ≤ ∑ t ∈ Finset.Ioc N U, (α t) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      have hsq_chain :
          ((c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
              (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
                Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) -
            α (2 * N + 1) * (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1))) ^ 2 ≤
          (Real.log (Real.log (U : ℝ)) - Real.log (Real.log (N : ℝ))) *
            ((g : ℝ) + (Real.sqrt (2 * (g : ℝ) * ((U + N : ℕ) : ℝ)) + 1) / (N : ℝ)) := by
        have hmul_N2 :
            (N : ℝ) ^ 2 *
              ((c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
                  (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
                    Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) -
                α (2 * N + 1) * (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1))) ^ 2 ≤
            (N : ℝ) ^ 2 *
              ((Real.log (Real.log (U : ℝ)) - Real.log (Real.log (N : ℝ))) *
                ((g : ℝ) + (Real.sqrt (2 * (g : ℝ) * ((U + N : ℕ) : ℝ)) + 1) / (N : ℝ))) := by
          calc (N : ℝ) ^ 2 *
                ((c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
                    (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
                      Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) -
                  α (2 * N + 1) * (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1))) ^ 2
              = ((N : ℝ) * (c / 2 * (1 - 1 / Real.log ((2 * N : ℕ) : ℝ)) *
                    (Real.log (Real.log ((U + 1 : ℕ) : ℝ)) -
                      Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) -
                  α (2 * N + 1) * (Real.sqrt (2 * (g : ℝ) * ((2 * N : ℕ) : ℝ)) + 1))) ^ 2 := by
                ring
            _ ≤ (∑ t ∈ Finset.Ioc N U, α t * ((W t).card : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hN_lhs_le 2
            _ ≤ (∑ t ∈ Finset.Ioc N U, (α t) ^ 2) *
                  (∑ t ∈ Finset.Ioc N U, ((W t).card : ℝ) ^ 2) := hcs
            _ ≤ (Real.log (Real.log (U : ℝ)) - Real.log (Real.log (N : ℝ))) *
                  ((g : ℝ) * (N : ℝ) ^ 2 +
                    (N : ℝ) * (Real.sqrt (2 * (g : ℝ) * ((U + N : ℕ) : ℝ)) + 1)) :=
                mul_le_mul hα_sq_sum hW_sq_sum
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hlogU_gt_logN
            _ = (N : ℝ) ^ 2 *
                  ((Real.log (Real.log (U : ℝ)) - Real.log (Real.log (N : ℝ))) *
                    ((g : ℝ) + (Real.sqrt (2 * (g : ℝ) * ((U + N : ℕ) : ℝ)) + 1) / (N : ℝ))) := by
                have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
                field_simp
        exact le_of_mul_le_mul_left hmul_N2 (pow_pos hN_pos 2)
      rw [← Real.sqrt_sq hlhs_pos.le, ← Real.sqrt_mul hlogU_gt_logN]
      exact Real.sqrt_le_sqrt hsq_chain
  -- First send m → ∞ at each fixed q ≥ 3, yielding (c / 2) * √(log ((2q - 1) / q)) ≤ √g:
  have hfor_q : ∀ q : ℕ, 3 ≤ q →
      c / 2 * Real.sqrt (Real.log (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ))) ≤ Real.sqrt (g : ℝ) := by
    intro q hq
    -- Simplify exact log ratios along N_m = 2^(q*m) and U_m = 2^((2q - 1)*m):
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio_gt1 : (1 : ℝ) < ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ) := by
      rw [one_lt_div (by positivity)]
      exact_mod_cast (by omega : q < 2 * q - 1)
    have hlog_ratio_pos : 0 < Real.log (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ)) :=
      Real.log_pos hratio_gt1
    -- Pass to limit as m → ∞ using le_of_tendsto_of_tendsto:
    let N_m : ℕ → ℕ := fun m ↦ 2 ^ (q * m)
    let U_m : ℕ → ℕ := fun m ↦ 2 ^ ((2 * q - 1) * m)
    let lhs_m : ℕ → ℝ := fun m ↦
      c / 2 * (1 - 1 / Real.log ((2 * N_m m : ℕ) : ℝ)) *
          (Real.log (Real.log ((U_m m + 1 : ℕ) : ℝ)) -
            Real.log (Real.log ((2 * N_m m + 1 : ℕ) : ℝ))) -
        (1 / Real.sqrt (((2 * N_m m + 1 : ℕ) : ℝ) * Real.log ((2 * N_m m + 1 : ℕ) : ℝ))) *
          (Real.sqrt (2 * (g : ℝ) * ((2 * N_m m : ℕ) : ℝ)) + 1)
    let rhs_m : ℕ → ℝ := fun m ↦
      Real.sqrt (Real.log (Real.log (U_m m : ℝ)) - Real.log (Real.log (N_m m : ℝ))) *
        Real.sqrt ((g : ℝ) + (Real.sqrt (2 * (g : ℝ) * ((U_m m + N_m m : ℕ) : ℝ)) + 1) / (N_m m : ℝ))
    -- Even simpler than Tendsto of logs with `+ 1`: sandwich every term with explicit `1 / m` bounds!
    -- Wait: let's check explicit algebraic bounds for m ≥ max 4 x₀:
    --   1. log(U_m) - log(N_m) ratio: log(U_m) = (2q - 1) * m * log 2, log(N_m) = q * m * log 2,
    --      so log(log(U_m)) - log(log(N_m)) = log(((2q - 1) * m * log 2) / (q * m * log 2))
    --      = log((2q - 1) / q) IDENTICALLY FOR EVERY m ≥ 1!!
    --   2. log(U_m + 1) ≥ log(U_m) = (2q - 1) * m * log 2, and
    --      log(2 * N_m + 1) ≤ log(4 * N_m) = (q * m + 2) * log 2,
    --      so log(log(U_m + 1)) - log(log(2 * N_m + 1)) ≥ log(((2q - 1) * m) / (q * m + 2))!!
    --   3. 1 / √((2 N_m + 1) * log(2 N_m + 1)) * (√(2 g * (2 N_m)) + 1) ≤ (√(2g) + 1) / √(q * m * log 2)!!
    --   4. (√(2g(U_m + N_m)) + 1) / N_m ≤ (√(4 g * 2^((2q - 1)m)) + 1) / 2^(q m) ≤ (2√g + 1) / (2 : ℝ)^(m / 2) → 0!!
    -- ZERO messy limit compositions — 4 elementary monotone substitutions + 1 rational limit `m → ∞`!!
    by_contra! hgt_q
    -- Let L_target := Real.log (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ)) > 0:
    let L_q : ℝ := Real.log (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ))
    have hLq_pos : 0 < L_q := hlog_ratio_pos
    -- Dividing hgt_q by √L_q means c / 2 * L_q > √(L_q * g):
    have hstrict_prod : Real.sqrt L_q * Real.sqrt (g : ℝ) < c / 2 * L_q := by
      have h1 : Real.sqrt (g : ℝ) * Real.sqrt L_q < (c / 2 * Real.sqrt L_q) * Real.sqrt L_q :=
        mul_lt_mul_of_pos_right hgt_q (Real.sqrt_pos.2 hLq_pos)
      rw [mul_assoc, Real.mul_self_sqrt hLq_pos.le] at h1
      linarith [mul_comm (Real.sqrt (g : ℝ)) (Real.sqrt L_q)]
    -- As m → ∞, define clean bounding sequences a_m ≤ lhs_m m and rhs_m m ≤ b_m where a_m → c/2 * L_q and b_m → √L_q * √g:
    let a_seq : ℕ → ℝ := fun m ↦
      c / 2 * (1 - 1 / (((q * m : ℕ) : ℝ) * Real.log 2)) *
          Real.log ((((2 * q - 1) * m : ℕ) : ℝ) / ((q * m + 2 : ℕ) : ℝ)) -
        (Real.sqrt (2 * (g : ℝ)) + 1) / Real.sqrt (((q * m : ℕ) : ℝ) * Real.log 2)
    let b_seq : ℕ → ℝ := fun m ↦
      Real.sqrt L_q * Real.sqrt ((g : ℝ) + (2 * Real.sqrt (g : ℝ) + 1) / ((m : ℝ)))
    have ha_lim : Tendsto a_seq atTop (nhds (c / 2 * L_q)) := by
      -- 1 / (q * m * log 2) → 0:
      have hinv_m : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hqm_inv : Tendsto (fun m : ℕ ↦ 1 / (((q * m : ℕ) : ℝ) * Real.log 2)) atTop (nhds 0) := by
        have hrew : (fun m : ℕ ↦ 1 / (((q * m : ℕ) : ℝ) * Real.log 2)) =
            fun m : ℕ ↦ (1 / ((q : ℝ) * Real.log 2)) * ((1 : ℝ) / (m : ℝ)) := by
          ext m; push_cast; ring
        rw [hrew]
        simpa using hinv_m.const_mul (1 / ((q : ℝ) * Real.log 2))
      have hrat_lim : Tendsto
          (fun m : ℕ ↦ (((2 * q - 1) * m : ℕ) : ℝ) / ((q * m + 2 : ℕ) : ℝ))
          atTop (nhds (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ))) := by
        have h1 : ∀ᶠ m : ℕ in atTop,
            (((2 * q - 1) * m : ℕ) : ℝ) / ((q * m + 2 : ℕ) : ℝ) =
              (((2 * q - 1 : ℕ) : ℝ)) / ((q : ℝ) + 2 * ((1 : ℝ) / (m : ℝ))) := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp
        refine Tendsto.congr' (EventuallyEq.symm h1) ?_
        have hden : Tendsto (fun m : ℕ ↦ (q : ℝ) + 2 * ((1 : ℝ) / (m : ℝ))) atTop (nhds (q : ℝ)) := by
          simpa using tendsto_const_nhds.add (hinv_m.const_mul 2)
        exact tendsto_const_nhds.div hden (by positivity)
      have hlog_lim : Tendsto
          (fun m : ℕ ↦ Real.log ((((2 * q - 1) * m : ℕ) : ℝ) / ((q * m + 2 : ℕ) : ℝ)))
          atTop (nhds L_q) :=
        (Real.continuousAt_log (by positivity)).tendsto.comp hrat_lim
      have herr_lim : Tendsto
          (fun m : ℕ ↦ (Real.sqrt (2 * (g : ℝ)) + 1) /
            Real.sqrt (((q * m : ℕ) : ℝ) * Real.log 2))
          atTop (nhds 0) := by
        have hrew : (fun m : ℕ ↦ (Real.sqrt (2 * (g : ℝ)) + 1) /
              Real.sqrt (((q * m : ℕ) : ℝ) * Real.log 2)) =
            fun m : ℕ ↦ (Real.sqrt (2 * (g : ℝ)) + 1) *
              Real.sqrt (1 / (((q * m : ℕ) : ℝ) * Real.log 2)) := by
          ext m
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
        rw [hrew]
        have hsqrt0 : Tendsto
            (fun m : ℕ ↦ Real.sqrt (1 / (((q * m : ℕ) : ℝ) * Real.log 2))) atTop (nhds 0) := by
          have hcomp := (Real.continuous_sqrt.tendsto 0).comp hqm_inv
          rw [Real.sqrt_zero] at hcomp
          exact hcomp
        simpa using hsqrt0.const_mul (Real.sqrt (2 * (g : ℝ)) + 1)
      have hmain : Tendsto
          (fun m : ℕ ↦ c / 2 * (1 - 1 / (((q * m : ℕ) : ℝ) * Real.log 2)) *
            Real.log ((((2 * q - 1) * m : ℕ) : ℝ) / ((q * m + 2 : ℕ) : ℝ)))
          atTop (nhds (c / 2 * L_q)) := by
        have hfac : Tendsto
            (fun m : ℕ ↦ c / 2 * (1 - 1 / (((q * m : ℕ) : ℝ) * Real.log 2)))
            atTop (nhds (c / 2)) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hqm_inv).const_mul (c / 2)
        exact hfac.mul hlog_lim
      simpa [a_seq] using hmain.sub herr_lim
    have hb_lim : Tendsto b_seq atTop (nhds (Real.sqrt L_q * Real.sqrt (g : ℝ))) := by
      have hinv_m : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hinner : Tendsto
          (fun m : ℕ ↦ (g : ℝ) + (2 * Real.sqrt (g : ℝ) + 1) / (m : ℝ))
          atTop (nhds (g : ℝ)) := by
        have hrew : (fun m : ℕ ↦ (g : ℝ) + (2 * Real.sqrt (g : ℝ) + 1) / (m : ℝ)) =
            fun m : ℕ ↦ (g : ℝ) + (2 * Real.sqrt (g : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)) := by
          ext m; ring
        rw [hrew]
        simpa using tendsto_const_nhds.add (hinv_m.const_mul (2 * Real.sqrt (g : ℝ) + 1))
      exact tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto (g : ℝ)).comp hinner)
    -- Eventual strict separation b_seq m < a_seq m vs a_seq m ≤ lhs_m m ≤ rhs_m m ≤ b_seq m:
    have hev_lt : ∀ᶠ m : ℕ in atTop, b_seq m < a_seq m :=
      (hb_lim.eventually_lt ha_lim hstrict_prod)
    rcases (eventually_atTop.1 hev_lt) with ⟨M₁, hM₁⟩
    let m₀ : ℕ := max (max 8 x₀) M₁
    have hm₀_4 : 4 ≤ m₀ := by omega
    have hm₀_8 : 8 ≤ m₀ := le_trans (le_max_left 8 x₀) (le_max_left _ _)
    have hm₀_x0 : x₀ ≤ 2 ^ (q * m₀) := by
      have hx0_le : x₀ ≤ m₀ := le_trans (le_max_right 8 x₀) (le_max_left _ _)
      have hm_le_qm : m₀ ≤ q * m₀ := Nat.le_mul_of_pos_left m₀ (by omega)
      exact hx0_le.trans (hm_le_qm.trans (Nat.lt_two_pow_self (n := q * m₀)).le)
    have hstep_ineq := hfor_qm q m₀ hq hm₀_4 hm₀_x0
    -- Show a_seq m₀ ≤ lhs_m m₀ and rhs_m m₀ ≤ b_seq m₀:
    have ha_le_lhs : a_seq m₀ ≤ lhs_m m₀ := by
      dsimp only [a_seq, lhs_m]
      have hqm_pos : 0 < q * m₀ := by positivity
      have h2qm_pos : (0 : ℝ) < (((2 * q - 1) * m₀ : ℕ) : ℝ) :=
        Nat.cast_pos.2 (Nat.mul_pos (by omega) (by omega))
      have hlog_Nm : Real.log ((N_m m₀ : ℕ) : ℝ) = ((q * m₀ : ℕ) : ℝ) * Real.log 2 := by
        dsimp only [N_m]
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog_2Nm_ge : ((q * m₀ : ℕ) : ℝ) * Real.log 2 ≤
          Real.log ((2 * N_m m₀ : ℕ) : ℝ) := by
        rw [← hlog_Nm]
        exact Real.log_le_log (by positivity)
          (by exact_mod_cast (by dsimp only [N_m]; have := @Nat.one_le_two_pow (q * m₀); omega : N_m m₀ ≤ 2 * N_m m₀))
      have hfac1_nonneg : 0 ≤ 1 - 1 / (((q * m₀ : ℕ) : ℝ) * Real.log 2) := by
        have hgt1 : 1 < ((q * m₀ : ℕ) : ℝ) * Real.log 2 := by
          rw [← hlog_Nm]
          have hN8 : (8 : ℝ) ≤ ((N_m m₀ : ℕ) : ℝ) := by
            have : 8 ≤ 2 ^ (q * m₀) := by
              calc 8 = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ (q * m₀) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
            exact_mod_cast this
          have he : Real.exp 1 < 8 := exp_one_lt_eight
          exact (Real.lt_log_iff_exp_lt (by positivity)).2 (by linarith)
        have : 1 / (((q * m₀ : ℕ) : ℝ) * Real.log 2) ≤ 1 :=
          div_le_one_of_le₀ hgt1.le (by positivity)
        linarith
      have hfac1_le : 1 - 1 / (((q * m₀ : ℕ) : ℝ) * Real.log 2) ≤
          1 - 1 / Real.log ((2 * N_m m₀ : ℕ) : ℝ) := by
        have : 1 / Real.log ((2 * N_m m₀ : ℕ) : ℝ) ≤
            1 / (((q * m₀ : ℕ) : ℝ) * Real.log 2) :=
          one_div_le_one_div_of_le (by positivity) hlog_2Nm_ge
        linarith
      have hloglog_ge :
          Real.log ((((2 * q - 1) * m₀ : ℕ) : ℝ) / ((q * m₀ + 2 : ℕ) : ℝ)) ≤
            Real.log (Real.log ((U_m m₀ + 1 : ℕ) : ℝ)) -
              Real.log (Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ)) := by
        have hU1 : (((2 * q - 1) * m₀ : ℕ) : ℝ) * Real.log 2 ≤
            Real.log ((U_m m₀ + 1 : ℕ) : ℝ) := by
          have h1 : (((2 * q - 1) * m₀ : ℕ) : ℝ) * Real.log 2 =
              Real.log ((U_m m₀ : ℕ) : ℝ) := by
            dsimp only [U_m]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          rw [h1]
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)
        have h2N1 : Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ) ≤
            ((q * m₀ + 2 : ℕ) : ℝ) * Real.log 2 := by
          have h1 : ((q * m₀ + 2 : ℕ) : ℝ) * Real.log 2 =
              Real.log ((2 ^ (q * m₀ + 2) : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          rw [h1]
          refine Real.log_le_log (by positivity) ?_
          have hnat : 2 * N_m m₀ + 1 ≤ 2 ^ (q * m₀ + 2) := by
            dsimp only [N_m]
            have : 1 ≤ 2 ^ (q * m₀) := Nat.one_le_two_pow
            calc 2 * 2 ^ (q * m₀) + 1 ≤ 4 * 2 ^ (q * m₀) := by omega
              _ = 2 ^ (q * m₀ + 2) := by ring
          exact_mod_cast hnat
        have hU1_pos : 0 < Real.log ((U_m m₀ + 1 : ℕ) : ℝ) :=
          lt_of_lt_of_le (mul_pos h2qm_pos hlog2_pos) hU1
        have hpos_den : 0 < Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ) :=
          Real.log_pos (by have : 1 ≤ N_m m₀ := Nat.one_le_two_pow; exact_mod_cast (by omega : 1 < 2 * N_m m₀ + 1))
        rw [← Real.log_div hU1_pos.ne' hpos_den.ne']
        refine Real.log_le_log (div_pos h2qm_pos (by positivity)) ?_
        calc ((((2 * q - 1) * m₀ : ℕ) : ℝ) / ((q * m₀ + 2 : ℕ) : ℝ))
            = ((((2 * q - 1) * m₀ : ℕ) : ℝ) * Real.log 2) /
                (((q * m₀ + 2 : ℕ) : ℝ) * Real.log 2) := by
                field_simp
          _ ≤ Real.log ((U_m m₀ + 1 : ℕ) : ℝ) / Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ) :=
              div_le_div₀ hU1_pos.le hU1 hpos_den h2N1
      have hlog_rat_nonneg :
          0 ≤ Real.log ((((2 * q - 1) * m₀ : ℕ) : ℝ) / ((q * m₀ + 2 : ℕ) : ℝ)) := by
        refine Real.log_nonneg ?_
        rw [one_le_div (by positivity)]
        have hnat_le : q * m₀ + 2 ≤ (2 * q - 1) * m₀ := by
          have hmul := Nat.mul_le_mul_right m₀ (by omega : q + 2 ≤ 2 * q - 1)
          rw [Nat.add_mul] at hmul
          omega
        exact_mod_cast hnat_le
      have hmain_le :
          c / 2 * (1 - 1 / (((q * m₀ : ℕ) : ℝ) * Real.log 2)) *
              Real.log ((((2 * q - 1) * m₀ : ℕ) : ℝ) / ((q * m₀ + 2 : ℕ) : ℝ)) ≤
            c / 2 * (1 - 1 / Real.log ((2 * N_m m₀ : ℕ) : ℝ)) *
              (Real.log (Real.log ((U_m m₀ + 1 : ℕ) : ℝ)) -
                Real.log (Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hfac1_le (by positivity))
          hloglog_ge hlog_rat_nonneg (mul_nonneg (by positivity) (hfac1_nonneg.trans hfac1_le))
      have herr_le :
          (1 / Real.sqrt (((2 * N_m m₀ + 1 : ℕ) : ℝ) * Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ))) *
              (Real.sqrt (2 * (g : ℝ) * ((2 * N_m m₀ : ℕ) : ℝ)) + 1) ≤
            (Real.sqrt (2 * (g : ℝ)) + 1) / Real.sqrt (((q * m₀ : ℕ) : ℝ) * Real.log 2) := by
        have h2N_pos : (0 : ℝ) < ((2 * N_m m₀ : ℕ) : ℝ) := by
          have : 0 < 2 * N_m m₀ := Nat.mul_pos (by norm_num) (Nat.two_pow_pos _)
          exact_mod_cast this
        have hnum :
            Real.sqrt (2 * (g : ℝ) * ((2 * N_m m₀ : ℕ) : ℝ)) + 1 ≤
              (Real.sqrt (2 * (g : ℝ)) + 1) * Real.sqrt ((2 * N_m m₀ + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_mul (by positivity), add_mul, one_mul]
          have h1 : Real.sqrt ((2 * N_m m₀ : ℕ) : ℝ) ≤
              Real.sqrt ((2 * N_m m₀ + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ _)
          have h2 : (1 : ℝ) ≤ Real.sqrt ((2 * N_m m₀ + 1 : ℕ) : ℝ) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by have : 1 ≤ N_m m₀ := Nat.one_le_two_pow; exact_mod_cast (by omega : 1 ≤ 2 * N_m m₀ + 1))
          exact add_le_add (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) h2
        have hlog_le : ((q * m₀ : ℕ) : ℝ) * Real.log 2 ≤
            Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ) :=
          hlog_2Nm_ge.trans (Real.log_le_log h2N_pos (by exact_mod_cast Nat.le_succ _))
        rw [Real.sqrt_mul (by positivity)]
        have hs1_pos : 0 < Real.sqrt ((2 * N_m m₀ + 1 : ℕ) : ℝ) :=
          Real.sqrt_pos.2 (by positivity)
        have hs2_pos : 0 < Real.sqrt (Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ)) :=
          Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hlog_le)
        calc (1 / (Real.sqrt ((2 * N_m m₀ + 1 : ℕ) : ℝ) *
                Real.sqrt (Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ)))) *
              (Real.sqrt (2 * (g : ℝ) * ((2 * N_m m₀ : ℕ) : ℝ)) + 1)
            ≤ (1 / (Real.sqrt ((2 * N_m m₀ + 1 : ℕ) : ℝ) *
                Real.sqrt (Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ)))) *
              ((Real.sqrt (2 * (g : ℝ)) + 1) * Real.sqrt ((2 * N_m m₀ + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hnum (by positivity)
          _ = (Real.sqrt (2 * (g : ℝ)) + 1) /
                Real.sqrt (Real.log ((2 * N_m m₀ + 1 : ℕ) : ℝ)) := by
              have hne1 := hs1_pos.ne'
              have hne2 := hs2_pos.ne'
              field_simp
          _ ≤ (Real.sqrt (2 * (g : ℝ)) + 1) /
                Real.sqrt (((q * m₀ : ℕ) : ℝ) * Real.log 2) :=
              div_le_div_of_nonneg_left (by positivity)
                (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hlog_le)
      linarith
    have hrhs_le_b : rhs_m m₀ ≤ b_seq m₀ := by
      dsimp only [rhs_m, b_seq]
      have h2qm_pos : (0 : ℝ) < (((2 * q - 1) * m₀ : ℕ) : ℝ) :=
        Nat.cast_pos.2 (Nat.mul_pos (by omega) (by omega))
      have hlog_eq : Real.log (Real.log (U_m m₀ : ℝ)) - Real.log (Real.log (N_m m₀ : ℝ)) = L_q := by
        have hU : Real.log (U_m m₀ : ℝ) = (((2 * q - 1) * m₀ : ℕ) : ℝ) * Real.log 2 := by
          dsimp only [U_m]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have hN : Real.log (N_m m₀ : ℝ) = ((q * m₀ : ℕ) : ℝ) * Real.log 2 := by
          dsimp only [N_m]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have hU_pos : 0 < Real.log (U_m m₀ : ℝ) := by rw [hU]; exact mul_pos h2qm_pos hlog2_pos
        have hN_pos : 0 < Real.log (N_m m₀ : ℝ) := by rw [hN]; positivity
        rw [← Real.log_div hU_pos.ne' hN_pos.ne', hU, hN]
        dsimp only [L_q]
        congr 1
        have hm0_ne : (m₀ : ℝ) ≠ 0 := by positivity
        have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
        rw [Nat.cast_mul (2 * q - 1) m₀, Nat.cast_mul q m₀]
        field_simp
      rw [hlog_eq]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      -- Show (√(2g(U_m + N_m)) + 1) / N_m ≤ (2√g + 1) / m₀:
      have hUN_le : U_m m₀ + N_m m₀ ≤ 2 * U_m m₀ := by
        dsimp only [U_m, N_m]
        have : 2 ^ (q * m₀) ≤ 2 ^ ((2 * q - 1) * m₀) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m₀ (by omega : q ≤ 2 * q - 1))
        omega
      have h2U_le_sq : 2 * U_m m₀ * m₀ * m₀ ≤ 2 * (N_m m₀) * (N_m m₀) := by
        have hn2 : ∀ n : ℕ, 8 ≤ n → n * n ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
              have h2k : 2 * k + 1 ≤ k * k := by nlinarith
              calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
                _ ≤ k * k + k * k := Nat.add_le_add_left h2k _
                _ = 2 * (k * k) := by ring
                _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
                _ = 2 ^ (k + 1) := by ring
        have hm0_2 : m₀ * m₀ ≤ 2 ^ m₀ := hn2 m₀ hm₀_8
        have hexp_eq : (2 * q - 1) * m₀ + m₀ = 2 * (q * m₀) := by
          calc (2 * q - 1) * m₀ + m₀ = (2 * q - 1 + 1) * m₀ := by ring
            _ = (2 * q) * m₀ := by rw [show 2 * q - 1 + 1 = 2 * q by omega]
            _ = 2 * (q * m₀) := by ring
        calc 2 * U_m m₀ * m₀ * m₀
            = 2 * (2 ^ ((2 * q - 1) * m₀) * (m₀ * m₀)) := by dsimp only [U_m]; ring
          _ ≤ 2 * (2 ^ ((2 * q - 1) * m₀) * 2 ^ m₀) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hm0_2)
          _ = 2 * 2 ^ ((2 * q - 1) * m₀ + m₀) := by rw [← pow_add]
          _ = 2 * 2 ^ (2 * (q * m₀)) := by rw [hexp_eq]
          _ = 2 * N_m m₀ * N_m m₀ := by
              dsimp only [N_m]
              rw [two_mul (q * m₀), pow_add]
              ring
      have hsqrt_UN : Real.sqrt (2 * (g : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ)) ≤
          2 * Real.sqrt (g : ℝ) * ((N_m m₀ : ℕ) : ℝ) / (m₀ : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 2 * (g : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ) * (m₀ : ℝ) ^ 2 ≤
            (2 * Real.sqrt (g : ℝ) * ((N_m m₀ : ℕ) : ℝ)) ^ 2 := by
          have hsqg : (2 * Real.sqrt (g : ℝ) * ((N_m m₀ : ℕ) : ℝ)) ^ 2 =
              (g : ℝ) * (4 * ((N_m m₀ : ℕ) : ℝ) ^ 2) := by
            have : (Real.sqrt (g : ℝ)) ^ 2 = (g : ℝ) := Real.sq_sqrt (Nat.cast_nonneg g)
            ring_nf; rw [this]; ring
          rw [hsqg]
          have hnat_ineq : 2 * (U_m m₀ + N_m m₀) * (m₀ * m₀) ≤ 4 * (N_m m₀ * N_m m₀) := by
            calc 2 * (U_m m₀ + N_m m₀) * (m₀ * m₀)
                ≤ 2 * (2 * U_m m₀) * (m₀ * m₀) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hUN_le)
              _ = 2 * (2 * U_m m₀ * m₀ * m₀) := by ring
              _ ≤ 2 * (2 * N_m m₀ * N_m m₀) := Nat.mul_le_mul_left 2 h2U_le_sq
              _ = 4 * (N_m m₀ * N_m m₀) := by ring
          have hreal_ineq : (2 : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ) * (m₀ : ℝ) ^ 2 ≤
              4 * ((N_m m₀ : ℕ) : ℝ) ^ 2 := by
            have hcast : ((2 * (U_m m₀ + N_m m₀) * (m₀ * m₀) : ℕ) : ℝ) ≤
                ((4 * (N_m m₀ * N_m m₀) : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
            push_cast at hcast
            linarith [show (2 : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ) * (m₀ : ℝ) ^ 2 =
              2 * ((U_m m₀ : ℝ) + (N_m m₀ : ℝ)) * ((m₀ : ℝ) * (m₀ : ℝ)) by push_cast; ring,
              show (4 : ℝ) * ((N_m m₀ : ℕ) : ℝ) ^ 2 = 4 * ((N_m m₀ : ℝ) * (N_m m₀ : ℝ)) by ring]
          calc 2 * (g : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ) * (m₀ : ℝ) ^ 2
              = (g : ℝ) * (2 * ((U_m m₀ + N_m m₀ : ℕ) : ℝ) * (m₀ : ℝ) ^ 2) := by ring
            _ ≤ (g : ℝ) * (4 * ((N_m m₀ : ℕ) : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hreal_ineq (Nat.cast_nonneg g)
        calc Real.sqrt (2 * (g : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ)) * (m₀ : ℝ)
            = Real.sqrt (2 * (g : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ) * (m₀ : ℝ) ^ 2) := by
                symm
                rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (g : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ)),
                  Real.sqrt_sq (Nat.cast_nonneg m₀)]
          _ ≤ Real.sqrt ((2 * Real.sqrt (g : ℝ) * ((N_m m₀ : ℕ) : ℝ)) ^ 2) :=
                Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt (g : ℝ) * ((N_m m₀ : ℕ) : ℝ) :=
                Real.sqrt_sq (by positivity)
      have hm0_le_Nm : (m₀ : ℝ) ≤ ((N_m m₀ : ℕ) : ℝ) := by
        have : m₀ ≤ 2 ^ (q * m₀) :=
          (Nat.le_mul_of_pos_left m₀ (by omega)).trans (Nat.lt_two_pow_self (n := q * m₀)).le
        exact_mod_cast this
      have h1_div_Nm : 1 / ((N_m m₀ : ℕ) : ℝ) ≤ 1 / (m₀ : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hm0_le_Nm
      have hNm_pos : (0 : ℝ) < ((N_m m₀ : ℕ) : ℝ) := by
        have : 1 ≤ N_m m₀ := Nat.one_le_two_pow
        exact_mod_cast this
      calc (g : ℝ) + (Real.sqrt (2 * (g : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ)) + 1) /
            ((N_m m₀ : ℕ) : ℝ)
          = (g : ℝ) + Real.sqrt (2 * (g : ℝ) * ((U_m m₀ + N_m m₀ : ℕ) : ℝ)) /
              ((N_m m₀ : ℕ) : ℝ) + 1 / ((N_m m₀ : ℕ) : ℝ) := by ring
        _ ≤ (g : ℝ) + (2 * Real.sqrt (g : ℝ) * ((N_m m₀ : ℕ) : ℝ) / (m₀ : ℝ)) /
              ((N_m m₀ : ℕ) : ℝ) + 1 / (m₀ : ℝ) := by
            linarith [div_le_div_of_nonneg_right hsqrt_UN hNm_pos.le, h1_div_Nm]
        _ = (g : ℝ) + (2 * Real.sqrt (g : ℝ) + 1) / (m₀ : ℝ) := by
            have hNm_ne := hNm_pos.ne'
            have hm0_ne : (m₀ : ℝ) ≠ 0 := by positivity
            field_simp
            ring
    have hlt_m0 := hM₁ m₀ (le_max_right _ _)
    have : lhs_m m₀ ≤ rhs_m m₀ := hstep_ineq
    linarith
  -- Now square hfor_q for all q ≥ 3: (c^2 / 4) * log((2q - 1) / q) ≤ g, and send q → ∞!
  have hfor_q_sq : ∀ q : ℕ, 3 ≤ q →
      c ^ 2 / 4 * Real.log (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ)) ≤ (g : ℝ) := by
    intro q hq
    have h1 := hfor_q q hq
    have hlog_nonneg : 0 ≤ Real.log (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      exact_mod_cast (by omega : q ≤ 2 * q - 1)
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt hlog_nonneg, Real.sq_sqrt (Nat.cast_nonneg g)] at hsq
    linarith [show (c / 2) ^ 2 = c ^ 2 / 4 by ring]
  have hlim_q : Tendsto
      (fun q : ℕ ↦ c ^ 2 / 4 * Real.log (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ)))
      atTop (nhds (c ^ 2 / 4 * Real.log 2)) := by
    have hrat : Tendsto (fun q : ℕ ↦ (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ))) atTop (nhds 2) := by
      have hrew : ∀ᶠ q : ℕ in atTop,
          (((2 * q - 1 : ℕ) : ℝ) / (q : ℝ)) = 2 - (1 : ℝ) / (q : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with q hq
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)]
        push_cast
        field_simp
      refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    exact ((Real.continuousAt_log (by norm_num)).tendsto.comp hrat).const_mul (c ^ 2 / 4)
  have hfinal : c ^ 2 / 4 * Real.log 2 ≤ (g : ℝ) := by
    refine le_of_tendsto hlim_q ?_
    filter_upwards [eventually_ge_atTop 3] with q hq
    exact hfor_q_sq q hq
  linarith

/-! ### Exported Theorems (`Erdos1191` and `Erdos158`) -/

/-- **Proposition 2 (Explicit `2√g / √(log 2)` Lower-Density Upper Bound for $g$-Golomb Rulers):** -/
theorem erdos_1191.variants.golomb_liminf_le {g : ℕ} (hg : 1 ≤ g) {A : Set ℕ}
    (hAg : IsGolombRuler g A) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal (2 * Real.sqrt (g : ℝ) / Real.sqrt (Real.log 2)) := by
  let C₀ : ℝ := 2 * Real.sqrt (g : ℝ) / Real.sqrt (Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    positivity
  by_contra hnot_le
  have hlt : ENNReal.ofReal C₀ < liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop :=
    lt_of_not_ge hnot_le
  -- Choose a real constant c > C₀ strictly below liminf:
  set L_val := liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop
  obtain ⟨c, hc_gt, hc_lt_L⟩ : ∃ c : ℝ, C₀ < c ∧ ENNReal.ofReal c < L_val := by
    by_cases htop : L_val = ⊤
    · refine ⟨C₀ + 1, by linarith, ?_⟩
      rw [htop]
      exact ENNReal.ofReal_lt_top
    · have hC₀_lt_toReal : C₀ < L_val.toReal := by
        have h1 : ENNReal.ofReal C₀ < ENNReal.ofReal L_val.toReal := by
          rwa [ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₀_pos.le).1 h1
      refine ⟨(C₀ + L_val.toReal) / 2, by linarith, ?_⟩
      calc ENNReal.ofReal ((C₀ + L_val.toReal) / 2)
          < ENNReal.ofReal L_val.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
        _ = L_val := ENNReal.ofReal_toReal htop
  have hc_pos : 0 < c := hC₀_pos.trans hc_gt
  have hnot_freq : ¬ ∃ᶠ x : ℕ in atTop,
      ENNReal.ofReal ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal c := by
    intro hfreq
    exact not_le_of_gt hc_lt_L (liminf_le_of_frequently_le' hfreq)
  have hev_enn : ∀ᶠ x : ℕ in atTop,
      ENNReal.ofReal c <
        ENNReal.ofReal ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ)) := by
    rw [Filter.not_frequently] at hnot_freq
    exact hnot_freq.mono fun x hx ↦ lt_of_not_ge hx
  rcases (eventually_atTop.1 hev_enn) with ⟨N₁, hN₁⟩
  let x₀ : ℕ := max N₁ 3
  have hA_lower : ∀ x : ℕ, x₀ ≤ x →
      c * Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) := by
    intro x hx
    have hxN₁ : N₁ ≤ x := (le_max_left N₁ 3).trans hx
    have hx3 : 3 ≤ x := (le_max_right N₁ 3).trans hx
    have hgt := hN₁ x hxN₁
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    have hlogx_pos : 0 < Real.log (x : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.2 (by omega))
    have hreal_lt : c < ((A ∩ Set.Icc 1 x).ncard : ℝ) /
        (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) ^ (1 / 2 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc_pos.le).1 hgt
    rw [← Real.sqrt_eq_rpow (x : ℝ), ← Real.sqrt_eq_rpow (Real.log (x : ℝ))] at hreal_lt
    rw [Real.sqrt_div hx_pos.le]
    have hsx_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 hx_pos
    have hsl_pos : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.2 hlogx_pos
    have hmul := mul_lt_mul_of_pos_right hreal_lt (div_pos hsx_pos hsl_pos)
    have hrhs_cancel :
        (((A ∩ Set.Icc 1 x).ncard : ℝ) / Real.sqrt (x : ℝ) * Real.sqrt (Real.log (x : ℝ))) *
          (Real.sqrt (x : ℝ) / Real.sqrt (Real.log (x : ℝ))) =
        ((A ∩ Set.Icc 1 x).ncard : ℝ) := by
      have hsx_ne := hsx_pos.ne'
      have hsl_ne := hsl_pos.ne'
      field_simp
    linarith
  have hbound := Erdos1191.le_four_mul_of_eventually_ge hg hAg hc_pos hA_lower
  -- Contradict C₀ < c:
  have hC₀_sq : C₀ ^ 2 * Real.log 2 = 4 * (g : ℝ) := by
    dsimp only [C₀]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg g), Real.sq_sqrt hlog2_pos.le,
      div_mul_cancel₀ _ hlog2_pos.ne']
    ring
  have hstrict_sq : C₀ ^ 2 * Real.log 2 < c ^ 2 * Real.log 2 :=
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hc_gt hC₀_pos.le (by norm_num)) hlog2_pos
  linarith

/-- **O'Bryant's Explicit `2 / √(log 2)` Lower-Density Upper Bound for Infinite Sidon Sets (`Erdős #1191`):** -/
theorem erdos_1191.variants.liminf_le_two_div_sqrt_log_two {A : Set ℕ}
    (_hAinf : A.Infinite) (hAsid : IsSidon A) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal (2 / Real.sqrt (Real.log 2)) := by
  have h1 := erdos_1191.variants.golomb_liminf_le le_rfl hAsid.isGolombRuler_one
  simpa using h1

/-- Verbatim declaration from `FormalConjectures/ErdosProblems/1191.lean`. -/
theorem erdos_1191.variants.liminf_le {A : Set ℕ} (hAinf : A.Infinite) (hAsid : IsSidon A) :
    ∃ c > (0 : ℝ), liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal c := by
  refine ⟨2 / Real.sqrt (Real.log 2), ?_,
    erdos_1191.variants.liminf_le_two_div_sqrt_log_two hAinf hAsid⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

end Erdos1191

namespace Erdos158

/-- **O'Bryant's Explicit `2 / √(log 2)` Sidon Upper Bound in `Erdos158` Normalization (`(A ∩ Iio N).ncard`):** -/
theorem erdos_158.variants.isSidon_two_div_sqrt_log_two {A : Set ℕ}
    (_hAinf : A.Infinite) (hAsid : IsSidon A) :
    liminf (fun N : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ) * log N ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal (2 / Real.sqrt (Real.log 2)) := by
  let C₀ : ℝ := 2 / Real.sqrt (Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  by_contra hnot_le
  have hlt : ENNReal.ofReal C₀ < liminf (fun N : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ) * log N ^ (1 / 2 : ℝ))) atTop :=
    lt_of_not_ge hnot_le
  set L_val := liminf (fun N : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ) * log N ^ (1 / 2 : ℝ))) atTop
  obtain ⟨c₂, hc₂_gt, hc₂_lt_L⟩ : ∃ c₂ : ℝ, C₀ < c₂ ∧ ENNReal.ofReal c₂ < L_val := by
    by_cases htop : L_val = ⊤
    · refine ⟨C₀ + 1, by linarith, ?_⟩
      rw [htop]; exact ENNReal.ofReal_lt_top
    · have hC₀_lt_toReal : C₀ < L_val.toReal := by
        have h1 : ENNReal.ofReal C₀ < ENNReal.ofReal L_val.toReal := by
          rwa [ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₀_pos.le).1 h1
      refine ⟨(C₀ + L_val.toReal) / 2, by linarith, ?_⟩
      calc ENNReal.ofReal ((C₀ + L_val.toReal) / 2)
          < ENNReal.ofReal L_val.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
        _ = L_val := ENNReal.ofReal_toReal htop
  let c₁ : ℝ := (C₀ + c₂) / 2
  have hc₁_gt : C₀ < c₁ := by dsimp only [c₁]; linarith
  have hc₁_pos : 0 < c₁ := hC₀_pos.trans hc₁_gt
  have hδ_pos : 0 < c₂ - c₁ := by dsimp only [c₁]; linarith
  have hnot_freq : ¬ ∃ᶠ N : ℕ in atTop,
      ENNReal.ofReal ((A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ) * log N ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal c₂ := by
    intro hfreq
    exact not_le_of_gt hc₂_lt_L (liminf_le_of_frequently_le' hfreq)
  have hev_enn : ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal c₂ <
        ENNReal.ofReal ((A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ) * log N ^ (1 / 2 : ℝ)) := by
    rw [Filter.not_frequently] at hnot_freq
    exact hnot_freq.mono fun N hN ↦ lt_of_not_ge hN
  rcases (eventually_atTop.1 hev_enn) with ⟨N₁, hN₁⟩
  -- For large x, √(x / log x) ≥ 1 / (c₂ - c₁) so removing 0 ∈ A loses at most +1 ≤ (c₂ - c₁)√(x / log x):
  -- Indeed, log x = 4 * log(x^(1/4)) ≤ 4 * x^(1/4), so x / log x ≥ x^(3/4) / 4 ≥ √x / 4 for x ≥ 1!
  let M_cut : ℕ := Nat.ceil ((2 / (c₂ - c₁)) ^ 4) + 4
  let x₀ : ℕ := max N₁ M_cut
  have hA_lower : ∀ x : ℕ, x₀ ≤ x →
      c₁ * Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) := by
    intro x hx
    have hxN₁ : N₁ ≤ x := (le_max_left N₁ M_cut).trans hx
    have hxM : M_cut ≤ x := (le_max_right N₁ M_cut).trans hx
    have hx4 : 4 ≤ x := by dsimp only [M_cut] at hxM; omega
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    have hlogx_pos : 0 < Real.log (x : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.2 (by omega))
    have hgt := hN₁ x hxN₁
    have hc₂_pos : 0 < c₂ := hc₁_pos.trans (by dsimp only [c₁]; linarith)
    have hreal_lt : c₂ < ((A ∩ Set.Iio x).ncard : ℝ) *
        (x : ℝ) ^ (- 1 / 2 : ℝ) * Real.log (x : ℝ) ^ (1 / 2 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc₂_pos.le).1 hgt
    have hrpow_neg : (x : ℝ) ^ (- 1 / 2 : ℝ) = 1 / Real.sqrt (x : ℝ) := by
      have h1 : (- 1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
      rw [h1, Real.rpow_neg hx_pos.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hrpow_neg, ← Real.sqrt_eq_rpow (Real.log (x : ℝ))] at hreal_lt
    have hsx_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 hx_pos
    have hsl_pos : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.2 hlogx_pos
    have hIio_ge : c₂ * Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) < ((A ∩ Set.Iio x).ncard : ℝ) := by
      rw [Real.sqrt_div hx_pos.le]
      have hmul := mul_lt_mul_of_pos_right hreal_lt (div_pos hsx_pos hsl_pos)
      have hrhs_cancel :
          (((A ∩ Set.Iio x).ncard : ℝ) * (1 / Real.sqrt (x : ℝ)) * Real.sqrt (Real.log (x : ℝ))) *
            (Real.sqrt (x : ℝ) / Real.sqrt (Real.log (x : ℝ))) =
          ((A ∩ Set.Iio x).ncard : ℝ) := by
        have hsx_ne := hsx_pos.ne'
        have hsl_ne := hsl_pos.ne'
        field_simp
      linarith
    -- Compare (A ∩ Set.Iio x).ncard ≤ (A ∩ Set.Icc 1 x).ncard + 1:
    have hncard_le : (A ∩ Set.Iio x).ncard ≤ (A ∩ Set.Icc 1 x).ncard + 1 := by
      have hsub : A ∩ Set.Iio x ⊆ insert 0 (A ∩ Set.Icc 1 x) := by
        intro z hz
        rcases hz with ⟨hzA, hzx⟩
        rw [Set.mem_Iio] at hzx
        by_cases hz0 : z = 0
        · exact Set.mem_insert_iff.2 (Or.inl hz0)
        · exact Set.mem_insert_iff.2 (Or.inr ⟨hzA, Set.mem_Icc.2 ⟨by omega, by omega⟩⟩)
      have hfin : (insert (0 : ℕ) (A ∩ Set.Icc 1 x)).Finite :=
        ((Set.finite_Icc 1 x).subset Set.inter_subset_right).insert 0
      calc (A ∩ Set.Iio x).ncard
          ≤ (insert 0 (A ∩ Set.Icc 1 x)).ncard := Set.ncard_le_ncard hsub hfin
        _ ≤ (A ∩ Set.Icc 1 x).ncard + 1 := Set.ncard_insert_le _ _
    -- Show 1 ≤ (c₂ - c₁) * √(x / log x) using log x ≤ 2 * √x:
    have hlog_le_2sqrt : Real.log (x : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
      have h1 : Real.log (Real.sqrt (x : ℝ)) ≤ Real.sqrt (x : ℝ) - 1 := by
        have := Real.add_one_le_exp (Real.sqrt (x : ℝ) - 1)
        exact (Real.log_le_iff_le_exp hsx_pos).2 (by linarith)
      have h2 : Real.log (x : ℝ) = 2 * Real.log (Real.sqrt (x : ℝ)) := by
        rw [← Real.sq_sqrt hx_pos.le, Real.log_pow]
        norm_num
      linarith
    have hsqrt_div_ge : (1 / (c₂ - c₁)) ≤ Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) := by
      have hx_ge_pow : (2 / (c₂ - c₁)) ^ 4 ≤ (x : ℝ) := by
        have hceil : (2 / (c₂ - c₁)) ^ 4 ≤ (Nat.ceil ((2 / (c₂ - c₁)) ^ 4) : ℝ) := Nat.le_ceil _
        have hM : (Nat.ceil ((2 / (c₂ - c₁)) ^ 4) : ℝ) ≤ (x : ℝ) := by
          exact_mod_cast (by dsimp only [M_cut] at hxM; omega : Nat.ceil ((2 / (c₂ - c₁)) ^ 4) ≤ x)
        exact hceil.trans hM
      have hsq_ge : (2 / (c₂ - c₁)) ^ 2 ≤ Real.sqrt (x : ℝ) := by
        have h1 : ((2 / (c₂ - c₁)) ^ 2) ^ 2 = (2 / (c₂ - c₁)) ^ 4 := by ring
        rw [← Real.sqrt_sq (sq_nonneg (2 / (c₂ - c₁))), h1]
        exact Real.sqrt_le_sqrt hx_ge_pow
      have hhalf : Real.sqrt (x : ℝ) / 2 ≤ (x : ℝ) / Real.log (x : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hlogx_pos]
        have h1 : Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤
            Real.sqrt (x : ℝ) * (2 * Real.sqrt (x : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le_2sqrt hsx_pos.le
        have hsqx : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
          Real.mul_self_sqrt hx_pos.le
        linarith [show Real.sqrt (x : ℝ) * (2 * Real.sqrt (x : ℝ)) =
          2 * (Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) by ring]
      have hquot_ge : (1 / (c₂ - c₁)) ^ 2 ≤ (x : ℝ) / Real.log (x : ℝ) := by
        calc (1 / (c₂ - c₁)) ^ 2
            ≤ ((2 / (c₂ - c₁)) ^ 2) / 2 := by
              have : (2 / (c₂ - c₁)) ^ 2 / 2 = 2 * (1 / (c₂ - c₁)) ^ 2 := by ring
              have h0 : 0 ≤ (1 / (c₂ - c₁)) ^ 2 := sq_nonneg _
              linarith
          _ ≤ Real.sqrt (x : ℝ) / 2 := div_le_div_of_nonneg_right hsq_ge (by norm_num)
          _ ≤ (x : ℝ) / Real.log (x : ℝ) := hhalf
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (c₂ - c₁))]
      exact Real.sqrt_le_sqrt hquot_ge
    have hone_le : (1 : ℝ) ≤ (c₂ - c₁) * Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsqrt_div_ge hδ_pos.le
      rwa [mul_one_div_cancel hδ_pos.ne'] at this
    have hncard_real : ((A ∩ Set.Iio x).ncard : ℝ) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) + 1 := by
      exact_mod_cast hncard_le
    linarith [show c₁ * Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) +
      (c₂ - c₁) * Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) =
      c₂ * Real.sqrt ((x : ℝ) / Real.log (x : ℝ)) by ring]
  have hbound := Erdos1191.le_four_mul_of_eventually_ge (g := 1) le_rfl
    hAsid.isGolombRuler_one hc₁_pos hA_lower
  have hC₀_sq : C₀ ^ 2 * Real.log 2 = 4 := by
    dsimp only [C₀]
    rw [div_pow, Real.sq_sqrt hlog2_pos.le, div_mul_cancel₀ _ hlog2_pos.ne']
    norm_num
  have hstrict_sq : C₀ ^ 2 * Real.log 2 < c₁ ^ 2 * Real.log 2 :=
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hc₁_gt hC₀_pos.le (by norm_num)) hlog2_pos
  push_cast at hbound
  linarith

/-- Verbatim declaration from `FormalConjectures/ErdosProblems/158.lean`. -/
theorem erdos_158.variants.isSidon' {A : Set ℕ} (hAinf : A.Infinite) (hAsid : IsSidon A) :
    liminf (fun N ↦ ENNReal.ofReal ((A ∩ .Iio N).ncard * N ^ (- 1 / 2 : ℝ) * log N ^ (1 / 2 : ℝ)))
      atTop < ⊤ := by
  exact lt_of_le_of_lt (erdos_158.variants.isSidon_two_div_sqrt_log_two hAinf hAsid) ENNReal.ofReal_lt_top

end Erdos158
