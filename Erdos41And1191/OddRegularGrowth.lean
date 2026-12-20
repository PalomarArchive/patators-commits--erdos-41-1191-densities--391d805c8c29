/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos41And1191.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Odd $B_{2k+1}$ Signed-Difference Injectivity and Impossibility of Positive Regular Growth

Proves:
- `Erdos41.erdos_41.variants.signed_multiset_diff_injective` (*Lemma 1*):
  Global injectivity of `(P, Q) ↦ (P.sum : ℤ) - (Q.sum : ℤ)` on disjoint multisets of sizes
  `(p, q)` supported in any `B_{p+q}` set `A ⊆ ℕ`.
- `Erdos41.erdos_41.variants.no_positive_regular_limit_odd` (*Theorem 1(b)*):
  For every `k ≥ 1` (`h = 2k + 1 ≥ 3` odd) and every `B_{2k+1}` set `A ⊆ ℕ`, if
  `|A ∩ [1, N]| / N^(1 / (2k + 1)) → c`, then `c = 0`.
- `Erdos41.erdos_41.variants.no_positive_regular_limit`:
  Specialization to infinite `B_3` sets matching `FormalConjectures/ErdosProblems/41.lean`.
-/

@[expose] public section

open Filter
open scoped Classical

namespace Erdos41

/-- **Lemma 1 (Global Signed $(p, q)$-Multiset Difference Injectivity on $B_{p+q}$ Sets):** -/
theorem erdos_41.variants.signed_multiset_diff_injective {A : Set ℕ} {p q : ℕ}
    (hA : NtupleCondition A (p + q))
    {P Q P' Q' : Multiset ℕ}
    (hPA : ∀ x ∈ P, x ∈ A) (hQA : ∀ y ∈ Q, y ∈ A)
    (hP'A : ∀ x ∈ P', x ∈ A) (hQ'A : ∀ y ∈ Q', y ∈ A)
    (hPc : P.card = p) (hQc : Q.card = q)
    (hP'c : P'.card = p) (hQ'c : Q'.card = q)
    (hdisj : Disjoint P Q) (hdisj' : Disjoint P' Q')
    (hdiff : (P.sum : ℤ) - (Q.sum : ℤ) = (P'.sum : ℤ) - (Q'.sum : ℤ)) :
    P = P' ∧ Q = Q' := by
  have hnat : P.sum + Q'.sum = P'.sum + Q.sum := by omega
  have hsum : (P + Q').sum = (P' + Q).sum := by
    simpa [Multiset.sum_add] using hnat
  have hmem1 : ∀ x ∈ P + Q', x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    · exact hPA x h
    · exact hQ'A x h
  have hmem2 : ∀ x ∈ P' + Q, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    · exact hP'A x h
    · exact hQA x h
  have hcard1 : (P + Q').card = p + q := by
    simp [Multiset.card_add, hPc, hQ'c]
  have hcard2 : (P' + Q).card = p + q := by
    simp [Multiset.card_add, hP'c, hQc]
  have heq : P + Q' = P' + Q := hA (P + Q') (P' + Q) hmem1 hmem2 hcard1 hcard2 hsum
  have hcount : ∀ a : ℕ, P.count a = P'.count a ∧ Q.count a = Q'.count a := by
    intro a
    have hc : P.count a + Q'.count a = P'.count a + Q.count a := by
      simpa [Multiset.count_add] using congr_arg (Multiset.count a) heq
    have hd1 : P.count a = 0 ∨ Q.count a = 0 := by
      by_cases h : a ∈ P
      · exact Or.inr (Multiset.count_eq_zero.2 (Multiset.disjoint_left.1 hdisj h))
      · exact Or.inl (Multiset.count_eq_zero.2 h)
    have hd2 : P'.count a = 0 ∨ Q'.count a = 0 := by
      by_cases h : a ∈ P'
      · exact Or.inr (Multiset.count_eq_zero.2 (Multiset.disjoint_left.1 hdisj' h))
      · exact Or.inl (Multiset.count_eq_zero.2 h)
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> omega
  exact ⟨Multiset.ext.2 (fun a ↦ (hcount a).1), Multiset.ext.2 (fun a ↦ (hcount a).2)⟩

/-! ### Elementary Algebraic Helpers (Zero Calculus, Zero `Real.log`) -/

private lemma pow_sub_pow_le_mul_sub {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    ∀ {h : ℕ}, 1 ≤ h → u ^ h - v ^ h ≤ (h : ℝ) * u ^ (h - 1) * (u - v) := by
  intro h hh
  induction h, hh using Nat.le_induction with
  | base =>
      simp
  | succ m hm ih =>
      have hu : 0 ≤ u := hv.trans hvu
      have huv : 0 ≤ u - v := sub_nonneg.2 hvu
      have hvm : v ^ m ≤ u ^ m := pow_le_pow_left₀ hv hvu m
      have hstep1 : u * (u ^ m - v ^ m) ≤ u * ((m : ℝ) * u ^ (m - 1) * (u - v)) :=
        mul_le_mul_of_nonneg_left ih hu
      have hpow_m : u * u ^ (m - 1) = u ^ m := by
        cases m with
        | zero => omega
        | succ m' => simp [pow_succ, mul_comm]
      have hstep1' : u * (u ^ m - v ^ m) ≤ (m : ℝ) * u ^ m * (u - v) := by
        calc u * (u ^ m - v ^ m)
            ≤ u * ((m : ℝ) * u ^ (m - 1) * (u - v)) := hstep1
          _ = (m : ℝ) * (u * u ^ (m - 1)) * (u - v) := by ring
          _ = (m : ℝ) * u ^ m * (u - v) := by rw [hpow_m]
      have hstep2 : (u - v) * v ^ m ≤ u ^ m * (u - v) := by
        calc (u - v) * v ^ m ≤ (u - v) * u ^ m := mul_le_mul_of_nonneg_left hvm huv
          _ = u ^ m * (u - v) := mul_comm _ _
      calc u ^ (m + 1) - v ^ (m + 1)
          = u * (u ^ m - v ^ m) + (u - v) * v ^ m := by ring
        _ ≤ (m : ℝ) * u ^ m * (u - v) + u ^ m * (u - v) := add_le_add hstep1' hstep2
        _ = ((m + 1 : ℕ) : ℝ) * u ^ ((m + 1) - 1) * (u - v) := by
            push_cast
            ring

private lemma rpow_inv_natCast_pow_eq {x : ℝ} (hx : 0 ≤ x) {h : ℕ} (hh : 1 ≤ h) :
    (x ^ (1 / (h : ℝ))) ^ h = x := by
  have hh0 : (h : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hh0, Real.rpow_one]

private lemma nat_pow_rpow_inv_eq (m : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    (((m ^ h : ℕ) : ℝ)) ^ (1 / (h : ℝ)) = (m : ℝ) := by
  have hh0 : (h : ℝ) ≠ 0 := by positivity
  push_cast
  rw [← Real.rpow_natCast (m : ℝ) h, ← Real.rpow_mul (Nat.cast_nonneg m),
    mul_one_div_cancel hh0, Real.rpow_one]

private lemma rpow_inv_le_of_le_pow {b M : ℕ} {h : ℕ} (hh : 1 ≤ h) (hle : b ≤ M ^ h) :
    (b : ℝ) ^ (1 / (h : ℝ)) ≤ (M : ℝ) := by
  calc (b : ℝ) ^ (1 / (h : ℝ))
      ≤ (((M ^ h : ℕ) : ℝ)) ^ (1 / (h : ℝ)) := by
        exact Real.rpow_le_rpow (Nat.cast_nonneg b) (by exact_mod_cast hle) (by positivity)
    _ = (M : ℝ) := nat_pow_rpow_inv_eq M hh

private lemma rpow_inv_sub_ge {a b M h : ℕ} (hh : 1 ≤ h) (hab : a ≤ b)
    (hbM : b ≤ M ^ h) (hM : 1 ≤ M) :
    (((b - a : ℕ) : ℝ)) / ((h : ℝ) * (M : ℝ) ^ (h - 1)) ≤
      (b : ℝ) ^ (1 / (h : ℝ)) - (a : ℝ) ^ (1 / (h : ℝ)) := by
  let u : ℝ := (b : ℝ) ^ (1 / (h : ℝ))
  let v : ℝ := (a : ℝ) ^ (1 / (h : ℝ))
  have hv0 : 0 ≤ v := by positivity
  have hvu : v ≤ u :=
    Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) (by positivity)
  have huM : u ≤ (M : ℝ) := rpow_inv_le_of_le_pow hh hbM
  have hu0 : 0 ≤ u := hv0.trans hvu
  have hupow : u ^ (h - 1) ≤ (M : ℝ) ^ (h - 1) := pow_le_pow_left₀ hu0 huM (h - 1)
  have hdiff_pow : (b : ℝ) - (a : ℝ) ≤ (h : ℝ) * (M : ℝ) ^ (h - 1) * (u - v) := by
    have h1 := pow_sub_pow_le_mul_sub hv0 hvu hh
    rw [rpow_inv_natCast_pow_eq (Nat.cast_nonneg b) hh,
      rpow_inv_natCast_pow_eq (Nat.cast_nonneg a) hh] at h1
    calc (b : ℝ) - (a : ℝ)
        ≤ (h : ℝ) * u ^ (h - 1) * (u - v) := h1
      _ ≤ (h : ℝ) * (M : ℝ) ^ (h - 1) * (u - v) := by
          have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := by positivity
          have huv_nonneg : 0 ≤ u - v := sub_nonneg.2 hvu
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hupow hh_nonneg) huv_nonneg
  have hdenom_pos : (0 : ℝ) < (h : ℝ) * (M : ℝ) ^ (h - 1) := by positivity
  rw [div_le_iff₀ hdenom_pos, Nat.cast_sub hab]
  linarith

/-- Elementary dyadic harmonic bound `∑_{z=1}^{2^M} 1/z ≤ M + 1` (zero `Real.log`). -/
private lemma harmonic_two_pow_le (M : ℕ) :
    (∑ z ∈ Finset.Icc (1 : ℕ) (2 ^ M), (1 / (z : ℝ))) ≤ (M : ℝ) + 1 := by
  induction M with
  | zero =>
      norm_num
  | succ m ih =>
      have hsub : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
          Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2m_le : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
        omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [Finset.mem_Icc] at hz1
        rw [Finset.mem_Ioc] at hz2
        omega
      rw [hsub, Finset.sum_union hdisj]
      have htail :
          (∑ z ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 / (z : ℝ))) ≤ 1 := by
        have hterm : ∀ z ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)),
            (1 / (z : ℝ)) ≤ 1 / ((2 ^ m : ℕ) : ℝ) := by
          intro z hz
          rw [Finset.mem_Ioc] at hz
          have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
          exact one_div_le_one_div_of_le hpos (by exact_mod_cast hz.1.le)
        have hcard : (Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
          rw [Nat.card_Ioc, pow_succ]
          omega
        calc (∑ z ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 / (z : ℝ)))
            ≤ ∑ _z ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 / ((2 ^ m : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ)) := by
              simp
          _ = 1 := by
              rw [hcard]
              have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
              exact mul_one_div_cancel hne
      calc (∑ z ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 / (z : ℝ))) +
            (∑ z ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 / (z : ℝ)))
          ≤ ((m : ℝ) + 1) + 1 := add_le_add ih htail
        _ = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- Binomial lower bound `(N - r)^r ≤ r! * N.choose r` in `ℝ`. -/
private lemma pow_sub_le_factorial_mul_choose (N r : ℕ) :
    (((N - r : ℕ) : ℝ)) ^ r ≤ (Nat.factorial r : ℝ) * (Nat.choose N r : ℝ) := by
  have hnat : (N - r) ^ r ≤ Nat.descFactorial N r := by
    by_cases hlt : N < r
    · have hsub : N - r = 0 := Nat.sub_eq_zero_of_le hlt.le
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp [hsub, zero_pow hr0]
    · calc (N - r) ^ r
          = ∏ _i ∈ Finset.range r, (N - r) := by simp
        _ ≤ ∏ i ∈ Finset.range r, (N - i) := by
            refine Finset.prod_le_prod fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            omega
        _ = Nat.descFactorial N r := (Nat.descFactorial_eq_prod_range N r).symm
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hnat
  exact_mod_cast hnat

lemma ncard_inter_Icc_eq_filter_card (A : Set ℕ) (N : ℕ) :
    (A ∩ Set.Icc 1 N).ncard = ((Finset.Icc 1 N).filter (· ∈ A)).card := by
  have hset : (((Finset.Icc 1 N).filter (· ∈ A) : Finset ℕ) : Set ℕ) = A ∩ Set.Icc 1 N := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Icc]
    tauto
  rw [← hset, Set.ncard_coe_finset]

lemma filter_Ioc_card_add_Icc (A : Set ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter (· ∈ A)).card + ((Finset.Icc 1 a).filter (· ∈ A)).card =
      ((Finset.Icc 1 b).filter (· ∈ A)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    constructor
    · intro hx
      rcases hx with ⟨⟨h1, h2⟩, hxA⟩ | ⟨⟨h1, h2⟩, hxA⟩
      · exact ⟨⟨by omega, h2⟩, hxA⟩
      · exact ⟨⟨h1, by omega⟩, hxA⟩
    · intro hx
      rcases hx with ⟨⟨h1, h2⟩, hxA⟩
      by_cases hxa : x ≤ a
      · exact Or.inr ⟨⟨h1, hxa⟩, hxA⟩
      · exact Or.inl ⟨⟨by omega, h2⟩, hxA⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hx1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx2
    omega

set_option maxHeartbeats 800000 in
/-- **Theorem 1(b) (Impossibility of Positive Regular Growth for All Odd $B_{2k+1}$ Sets):** -/
theorem erdos_41.variants.no_positive_regular_limit_odd (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hA : NtupleCondition A (2 * k + 1)) {c : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ ((A ∩ Set.Icc 1 N).ncard : ℝ) /
      (N : ℝ) ^ (1 / ((2 * k + 1 : ℕ) : ℝ))) atTop (nhds c)) :
    c = 0 := by
  let h : ℕ := 2 * k + 1
  have hh1 : 1 ≤ h := by omega
  have hc_nonneg : 0 ≤ c := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    positivity
  by_contra hc_ne
  have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne)
  let B : ℕ := 2 * k + 5
  have hB1 : 1 ≤ B := by omega
  let q_exp : ℕ := 2 * k + 6
  let D_const : ℝ := (4 : ℝ) * (h : ℝ) * (B : ℝ) ^ (h - 1)
  have hD_pos : 0 < D_const := by positivity
  let γ : ℝ := c / D_const
  have hγ_pos : 0 < γ := div_pos hc_pos hD_pos
  let fac_prod : ℝ := (Nat.factorial (k + 1) : ℝ) * (Nat.factorial (k - 1) : ℝ)
  have hfac_pos : 0 < fac_prod := by positivity
  let κ : ℝ := (γ / 2) ^ h / fac_prod
  have hκ_pos : 0 < κ := div_pos (pow_pos (half_pos hγ_pos) h) hfac_pos
  obtain ⟨K, hK_gt⟩ : ∃ K : ℕ, ((q_exp * h + 1 : ℕ) : ℝ) < (K : ℝ) * κ := by
    obtain ⟨K, hK⟩ := exists_nat_gt (((q_exp * h + 1 : ℕ) : ℝ) / κ)
    exact ⟨K, (div_lt_iff₀ hκ_pos).1 hK⟩
  let ε : ℝ := γ / ((2 ^ (K + 2) : ℕ) : ℝ) / (B : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hev : ∀ᶠ N : ℕ in atTop,
      |((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / (h : ℝ)) - c| ≤ ε := by
    have hball : Metric.closedBall c ε ∈ nhds c := Metric.closedBall_mem_nhds c hε_pos
    filter_upwards [hlim hball] with N hN
    rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq] at hN
    dsimp only [h]
    exact hN
  rcases (eventually_atTop.1 hev) with ⟨N₀, hN₀⟩
  let M_base : ℕ := N₀ + 1 + Nat.ceil ((2 * ((k + 1 : ℕ) : ℝ)) / γ)
  have hM_base_pos : 1 ≤ M_base := by omega
  let m : ℕ → ℕ := fun r ↦ 2 ^ (K + 2) * M_base * (2 ^ q_exp) ^ r
  let T : ℕ → ℕ := fun r ↦ (m r) ^ h
  have hm_pos : ∀ r : ℕ, 1 ≤ m r := by
    intro r
    exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) hM_base_pos) (Nat.pow_pos (by positivity))
  have hT_ge_m : ∀ r : ℕ, m r ≤ T r := by
    intro r
    exact Nat.le_self_pow (by omega) (m r)
  have hT_ge_N0 : ∀ r : ℕ, N₀ ≤ T r := by
    intro r
    have h1 : M_base ≤ m r := by
      calc M_base = 1 * M_base * 1 := by ring
        _ ≤ 2 ^ (K + 2) * M_base * (2 ^ q_exp) ^ r :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.one_le_two_pow)
            (Nat.one_le_pow _ _ (by positivity))
    exact (by omega : N₀ ≤ M_base).trans (h1.trans (hT_ge_m r))
  let A_oc : ℕ → ℕ → Finset ℕ := fun a b ↦ (Finset.Ioc a b).filter (· ∈ A)
  have h2pow_dvd_T : ∀ (r ℓ : ℕ), ℓ ≤ K + 2 → 2 ^ ℓ ∣ T r := by
    intro r ℓ hℓ
    have hdvd_m : 2 ^ ℓ ∣ m r := by
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
      exact Nat.pow_dvd_pow 2 hℓ
    exact dvd_trans hdvd_m (dvd_pow_self (m r) (by omega : h ≠ 0))
  have hcard_lower : ∀ (r ℓ a b : ℕ), 1 ≤ ℓ → ℓ ≤ K + 1 →
      T r ≤ a → a ≤ b → b ≤ B * T r → 2 ^ ℓ * (b - a) = T r →
      (2 * γ * (m r : ℝ)) / ((2 ^ ℓ : ℕ) : ℝ) ≤ ((A_oc a b).card : ℝ) := by
    intro r ℓ a b _hℓ1 hℓK haT hab hbBT hwidth
    have ha1 : 1 ≤ a := (Nat.le_trans (hm_pos r) (hT_ge_m r)).trans haT
    have haN0 : N₀ ≤ a := (hT_ge_N0 r).trans haT
    have hbN0 : N₀ ≤ b := haN0.trans hab
    have hb1 : 1 ≤ b := ha1.trans hab
    have hb_pow : b ≤ (B * m r) ^ h := by
      rw [Nat.mul_pow]
      have hBBh : B ≤ B ^ h := Nat.le_self_pow (by omega) B
      calc b ≤ B * T r := hbBT
        _ ≤ B ^ h * (m r) ^ h := Nat.mul_le_mul_right _ hBBh
    have hBM_pos : 1 ≤ B * m r := Nat.mul_pos hB1 (hm_pos r)
    have hrpow_diff := rpow_inv_sub_ge hh1 hab hb_pow hBM_pos
    let ub : ℝ := (b : ℝ) ^ (1 / (h : ℝ))
    let ua : ℝ := (a : ℝ) ^ (1 / (h : ℝ))
    have hub_pos : 0 < ub := by positivity
    have hua_pos : 0 < ua := by positivity
    have hub_le : ub ≤ ((B * m r : ℕ) : ℝ) := rpow_inv_le_of_le_pow hh1 hb_pow
    have hua_le : ua ≤ ((B * m r : ℕ) : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) (by positivity)).trans hub_le
    have hAb_approx := (abs_le.1 (hN₀ b hbN0)).1
    have hAa_approx := (abs_le.1 (hN₀ a haN0)).2
    have hAb_ge : (c - ε) * ub ≤ (((Finset.Icc 1 b).filter (· ∈ A)).card : ℝ) := by
      rw [← ncard_inter_Icc_eq_filter_card]
      exact (le_div_iff₀ hub_pos).1
        (by linarith : c - ε ≤ ((A ∩ Set.Icc 1 b).ncard : ℝ) / ub)
    have hAa_le : (((Finset.Icc 1 a).filter (· ∈ A)).card : ℝ) ≤ (c + ε) * ua := by
      rw [← ncard_inter_Icc_eq_filter_card]
      exact (div_le_iff₀ hua_pos).1
        (by linarith : ((A ∩ Set.Icc 1 a).ncard : ℝ) / ua ≤ c + ε)
    have hsplit_nat := filter_Ioc_card_add_Icc A ha1 hab
    have hsplit_real : ((A_oc a b).card : ℝ) =
        (((Finset.Icc 1 b).filter (· ∈ A)).card : ℝ) -
          (((Finset.Icc 1 a).filter (· ∈ A)).card : ℝ) := by
      have : ((A_oc a b).card : ℝ) + (((Finset.Icc 1 a).filter (· ∈ A)).card : ℝ) =
          (((Finset.Icc 1 b).filter (· ∈ A)).card : ℝ) := by exact_mod_cast hsplit_nat
      linarith
    have hwidth_real : ((b - a : ℕ) : ℝ) = ((m r : ℝ) ^ h) / ((2 ^ ℓ : ℕ) : ℝ) := by
      have h2pos : (0 : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) := by positivity
      rw [eq_div_iff h2pos.ne', mul_comm]
      have hcast : ((2 ^ ℓ : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) = (T r : ℝ) := by exact_mod_cast hwidth
      simpa [T] using hcast
    have hmain_gap : (4 * γ * (m r : ℝ)) / ((2 ^ ℓ : ℕ) : ℝ) ≤ c * (ub - ua) := by
      have hmr_ne : (m r : ℝ) ≠ 0 := by positivity
      have hmr_pow : (m r : ℝ) ^ h / (m r : ℝ) ^ (h - 1) = (m r : ℝ) := by
        cases hh_eq : h with
        | zero => omega
        | succ h' =>
            simp [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero h' hmr_ne)]
      have h1 : (((b - a : ℕ) : ℝ)) / ((h : ℝ) * ((B * m r : ℕ) : ℝ) ^ (h - 1)) =
          (m r : ℝ) / (((2 ^ ℓ : ℕ) : ℝ) * (h : ℝ) * (B : ℝ) ^ (h - 1)) := by
        rw [hwidth_real]
        push_cast
        rw [mul_pow]
        calc ((m r : ℝ) ^ h / (2 : ℝ) ^ ℓ) /
              ((h : ℝ) * ((B : ℝ) ^ (h - 1) * (m r : ℝ) ^ (h - 1)))
            = ((m r : ℝ) ^ h / (m r : ℝ) ^ (h - 1)) /
                ((2 : ℝ) ^ ℓ * (h : ℝ) * (B : ℝ) ^ (h - 1)) := by ring
          _ = (m r : ℝ) / ((2 : ℝ) ^ ℓ * (h : ℝ) * (B : ℝ) ^ (h - 1)) := by rw [hmr_pow]
      have h2 := mul_le_mul_of_nonneg_left hrpow_diff hc_pos.le
      rw [h1] at h2
      have h3 : c * ((m r : ℝ) / (((2 ^ ℓ : ℕ) : ℝ) * (h : ℝ) * (B : ℝ) ^ (h - 1))) =
          (4 * γ * (m r : ℝ)) / ((2 ^ ℓ : ℕ) : ℝ) := by
        simp only [γ, D_const]
        field_simp
      linarith
    have herr_bound : ε * (ub + ua) ≤ (2 * γ * (m r : ℝ)) / ((2 ^ ℓ : ℕ) : ℝ) := by
      have hub_ua : ub + ua ≤ 2 * (B : ℝ) * (m r : ℝ) := by
        have : ((B * m r : ℕ) : ℝ) = (B : ℝ) * (m r : ℝ) := by push_cast; ring
        linarith
      have hpow_le : ((2 ^ ℓ : ℕ) : ℝ) ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hℓK
      have h2K2 : ((2 ^ (K + 2) : ℕ) : ℝ) = 2 * ((2 ^ (K + 1) : ℕ) : ℝ) := by
        push_cast; ring
      calc ε * (ub + ua)
          ≤ ε * (2 * (B : ℝ) * (m r : ℝ)) := mul_le_mul_of_nonneg_left hub_ua hε_pos.le
        _ = (2 * γ * (m r : ℝ)) / ((2 ^ (K + 2) : ℕ) : ℝ) := by
            simp only [ε]
            field_simp
        _ ≤ (2 * γ * (m r : ℝ)) / ((2 ^ ℓ : ℕ) : ℝ) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have h0 : (0 : ℝ) ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by positivity
            linarith
    have hexpand : (c - ε) * ub - (c + ε) * ua = c * (ub - ua) - ε * (ub + ua) := by ring
    have h42 : (4 * γ * (m r : ℝ)) / ((2 ^ ℓ : ℕ) : ℝ) -
        (2 * γ * (m r : ℝ)) / ((2 ^ ℓ : ℕ) : ℝ) =
        (2 * γ * (m r : ℝ)) / ((2 ^ ℓ : ℕ) : ℝ) := by ring
    linarith
  have hlinear_bound : ∀ L : ℕ, 1 ≤ L →
      (L : ℝ) * ((K : ℝ) * κ) ≤
        (((K + 6 + M_base + L * q_exp) * h : ℕ) : ℝ) + 1 := by
    intro L _hL1
    let w : ℕ → ℕ → ℕ := fun r ℓ ↦ T r / 2 ^ (ℓ + 1)
    have hw_mul : ∀ r ℓ : ℕ, ℓ ≤ K → 2 ^ (ℓ + 1) * w r ℓ = T r := by
      intro r ℓ hℓ
      exact Nat.mul_div_cancel' (h2pow_dvd_T r (ℓ + 1) (by omega))
    have hw_pos : ∀ r ℓ : ℕ, ℓ ≤ K → 1 ≤ w r ℓ := by
      intro r ℓ hℓ
      have h1 := hw_mul r ℓ hℓ
      have hT1 : 1 ≤ T r := (hm_pos r).trans (hT_ge_m r)
      by_contra hw0
      have : w r ℓ = 0 := by omega
      rw [this, mul_zero] at h1
      omega
    let SP : ℕ → Finset ℕ := fun r ↦ A_oc (2 * T r) (3 * T r)
    let SQ : ℕ → Finset ℕ := fun r ↦ A_oc (T r) (2 * T r)
    let JY : ℕ → ℕ → Finset ℕ → Finset ℕ → Finset ℕ := fun r ℓ B_set C_set ↦
      let s' := (∑ x ∈ B_set, x) - (∑ z ∈ C_set, z)
      A_oc (s' + w r ℓ) (s' + 2 * w r ℓ)
    let rlBox : Finset (ℕ × ℕ) := Finset.Icc 1 L ×ˢ Finset.Icc 1 K
    let bcBox : ℕ × ℕ → Finset (Finset ℕ × Finset ℕ) := fun rl ↦
      (SP rl.1).powersetCard (k + 1) ×ˢ (SQ rl.1).powersetCard (k - 1)
    let stage1 : Finset (Σ _rl : ℕ × ℕ, Finset ℕ × Finset ℕ) := rlBox.sigma bcBox
    let Configs : Finset (Σ s : (Σ _rl : ℕ × ℕ, Finset ℕ × Finset ℕ), ℕ) :=
      stage1.sigma (fun s ↦ JY s.1.1 s.1.2 s.2.1 s.2.2)
    let φ : (Σ s : (Σ _rl : ℕ × ℕ, Finset ℕ × Finset ℕ), ℕ) → ℕ :=
      fun cfg ↦ cfg.2 + (∑ z ∈ cfg.1.2.2, z) - (∑ x ∈ cfg.1.2.1, x)
    have hgeom : ∀ cfg ∈ Configs,
        let r := cfg.1.1.1
        let ℓ := cfg.1.1.2
        let B_set := cfg.1.2.1
        let C_set := cfg.1.2.2
        let y := cfg.2
        1 ≤ r ∧ r ≤ L ∧ 1 ≤ ℓ ∧ ℓ ≤ K ∧
        B_set.card = k + 1 ∧ C_set.card = k - 1 ∧
        (∀ x ∈ B_set, x ∈ A ∧ 2 * T r < x ∧ x ≤ 3 * T r) ∧
        (∀ z ∈ C_set, z ∈ A ∧ T r < z ∧ z ≤ 2 * T r) ∧
        y ∈ A ∧ 4 * T r < (∑ x ∈ B_set, x) - (∑ z ∈ C_set, z) ∧
        (∑ z ∈ C_set, z) + 4 * T r < ∑ x ∈ B_set, x ∧
        ((∑ x ∈ B_set, x) - (∑ z ∈ C_set, z)) ≤ (2 * k + 4) * T r ∧
        w r ℓ < φ cfg ∧ φ cfg ≤ 2 * w r ℓ ∧
        4 * T r < y ∧ y ≤ B * T r := by
      intro cfg hcfg
      rcases cfg with ⟨s, y_val⟩
      rcases Finset.mem_sigma.1 hcfg with ⟨hs, hy⟩
      rcases s with ⟨rl, bc_val⟩
      rcases Finset.mem_sigma.1 hs with ⟨hrl, hbc⟩
      simp only [rlBox, Finset.mem_product, Finset.mem_Icc] at hrl
      simp only [bcBox, Finset.mem_product, Finset.mem_powersetCard] at hbc
      rcases hrl with ⟨⟨hr1, hrL⟩, ⟨hℓ1, hℓK⟩⟩
      rcases hbc with ⟨⟨hBsub, hBcard⟩, ⟨hCsub, hCcard⟩⟩
      have hBmem : ∀ x ∈ bc_val.1, x ∈ A ∧ 2 * T rl.1 < x ∧ x ≤ 3 * T rl.1 := by
        intro x hx
        have hx' := hBsub hx
        simp only [SP, A_oc, Finset.mem_filter, Finset.mem_Ioc] at hx'
        exact ⟨hx'.2, hx'.1.1, hx'.1.2⟩
      have hCmem : ∀ z ∈ bc_val.2, z ∈ A ∧ T rl.1 < z ∧ z ≤ 2 * T rl.1 := by
        intro z hz
        have hz' := hCsub hz
        simp only [SQ, A_oc, Finset.mem_filter, Finset.mem_Ioc] at hz'
        exact ⟨hz'.2, hz'.1.1, hz'.1.2⟩
      have hBsum_gt : (k + 1) * (2 * T rl.1) < ∑ x ∈ bc_val.1, x := by
        have hBne : bc_val.1.Nonempty := Finset.card_pos.1 (by omega)
        have hlt := Finset.sum_lt_sum_of_nonempty hBne (f := fun _ ↦ 2 * T rl.1) (g := id)
          (fun x hx ↦ (hBmem x hx).2.1)
        simpa [hBcard] using hlt
      have hBsum_le : (∑ x ∈ bc_val.1, x) ≤ (k + 1) * (3 * T rl.1) := by
        have hle := Finset.sum_le_sum (s := bc_val.1) (f := id) (g := fun _ ↦ 3 * T rl.1)
          (fun x hx ↦ (hBmem x hx).2.2)
        simpa [hBcard] using hle
      have hCsum_ge : (k - 1) * T rl.1 ≤ ∑ z ∈ bc_val.2, z := by
        have hle := Finset.sum_le_sum (s := bc_val.2) (f := fun _ ↦ T rl.1) (g := id)
          (fun z hz ↦ (hCmem z hz).2.1.le)
        simpa [hCcard] using hle
      have hCsum_le : (∑ z ∈ bc_val.2, z) ≤ (k - 1) * (2 * T rl.1) := by
        have hle := Finset.sum_le_sum (s := bc_val.2) (f := id) (g := fun _ ↦ 2 * T rl.1)
          (fun z hz ↦ (hCmem z hz).2.2)
        simpa [hCcard] using hle
      have h4T : (∑ z ∈ bc_val.2, z) + 4 * T rl.1 < ∑ x ∈ bc_val.1, x := by
        have h1 : (k - 1) * (2 * T rl.1) + 4 * T rl.1 = (k + 1) * (2 * T rl.1) := by
          cases k with
          | zero => omega
          | succ k' => simp; ring
        omega
      have hs'_gt : 4 * T rl.1 < (∑ x ∈ bc_val.1, x) - (∑ z ∈ bc_val.2, z) := by omega
      have hs'_le : (∑ x ∈ bc_val.1, x) - (∑ z ∈ bc_val.2, z) ≤ (2 * k + 4) * T rl.1 := by
        have h1 : (k + 1) * (3 * T rl.1) = (2 * k + 4) * T rl.1 + (k - 1) * T rl.1 := by
          cases k with
          | zero => omega
          | succ k' => simp only [Nat.add_sub_cancel]; ring
        omega
      simp only [JY, A_oc, Finset.mem_filter, Finset.mem_Ioc] at hy
      have h2w_le_T : 2 * w rl.1 rl.2 ≤ T rl.1 := by
        have hmul := hw_mul rl.1 rl.2 hℓK
        have h2pow : 2 ≤ 2 ^ (rl.2 + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (rl.2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 * w rl.1 rl.2 ≤ 2 ^ (rl.2 + 1) * w rl.1 rl.2 := Nat.mul_le_mul_right _ h2pow
          _ = T rl.1 := hmul
      have hφ_gt : w rl.1 rl.2 < φ ⟨⟨rl, bc_val⟩, y_val⟩ := by
        dsimp only [φ]
        omega
      have hφ_le : φ ⟨⟨rl, bc_val⟩, y_val⟩ ≤ 2 * w rl.1 rl.2 := by
        dsimp only [φ]
        omega
      have hy_gt : 4 * T rl.1 < y_val := by omega
      have hy_le : y_val ≤ B * T rl.1 := by
        have : (2 * k + 4) * T rl.1 + T rl.1 = B * T rl.1 := by
          dsimp only [B]; ring
        omega
      exact ⟨hr1, hrL, hℓ1, hℓK, hBcard, hCcard, hBmem, hCmem, hy.2,
        hs'_gt, h4T, hs'_le, hφ_gt, hφ_le, hy_gt, hy_le⟩
    have hscale_sep : ∀ r₁ r₂ : ℕ, r₁ < r₂ → 3 * T r₁ < 2 * T r₂ := by
      intro r₁ r₂ hlt
      have hQ_ge8 : 8 ≤ 2 ^ q_exp := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ q_exp := Nat.pow_le_pow_right (by norm_num) (by dsimp only [q_exp]; omega)
      have hm_step : 8 * m r₁ ≤ m r₂ := by
        have hq8 : 8 ≤ (2 ^ q_exp) ^ (r₂ - r₁) := by
          calc 8 ≤ (2 ^ q_exp) ^ 1 := by simpa using hQ_ge8
            _ ≤ (2 ^ q_exp) ^ (r₂ - r₁) :=
              Nat.pow_le_pow_right (by positivity) (by omega)
        have hsplit : (2 ^ q_exp) ^ r₂ = (2 ^ q_exp) ^ r₁ * (2 ^ q_exp) ^ (r₂ - r₁) := by
          rw [← pow_add]
          congr 1
          omega
        calc 8 * m r₁
            = 2 ^ (K + 2) * M_base * ((2 ^ q_exp) ^ r₁ * 8) := by ring
          _ ≤ 2 ^ (K + 2) * M_base * ((2 ^ q_exp) ^ r₁ * (2 ^ q_exp) ^ (r₂ - r₁)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq8)
          _ = m r₂ := by dsimp only [m]; rw [hsplit]
      have h8h : 8 * T r₁ ≤ T r₂ := by
        have h8pow : 8 ≤ 8 ^ h := by
          calc 8 = 8 ^ 1 := by norm_num
            _ ≤ 8 ^ h := Nat.pow_le_pow_right (by norm_num) hh1
        calc 8 * T r₁ ≤ 8 ^ h * (m r₁) ^ h := Nat.mul_le_mul_right _ h8pow
          _ = (8 * m r₁) ^ h := (Nat.mul_pow 8 (m r₁) h).symm
          _ ≤ (m r₂) ^ h := Nat.pow_le_pow_left hm_step h
      have hT_pos : 1 ≤ T r₁ := (hm_pos r₁).trans (hT_ge_m r₁)
      omega
    have hinj : Set.InjOn φ (Configs : Set _) := by
      intro c1 hc1 c2 hc2 hφeq
      have g1 := hgeom c1 hc1
      have g2 := hgeom c2 hc2
      rcases g1 with ⟨_, _, _, hℓ1_hi, hB1c, hC1c, hB1m, hC1m, hy1A,
        _, h4T1, _, hw1_lt, hw1_le, hy1_gt, _⟩
      rcases g2 with ⟨_, _, _, hℓ2_hi, hB2c, hC2c, hB2m, hC2m, hy2A,
        _, h4T2, _, hw2_lt, hw2_le, hy2_gt, _⟩
      have hy1_not_C1 : c1.2 ∉ c1.1.2.2 := by
        intro hmem
        have := (hC1m c1.2 hmem).2.2
        omega
      have hy2_not_C2 : c2.2 ∉ c2.1.2.2 := by
        intro hmem
        have := (hC2m c2.2 hmem).2.2
        omega
      let Q1 : Finset ℕ := insert c1.2 c1.1.2.2
      let Q2 : Finset ℕ := insert c2.2 c2.1.2.2
      have hQ1c : Q1.val.card = k := by
        change Q1.card = k
        rw [Finset.card_insert_of_notMem hy1_not_C1, hC1c]
        omega
      have hQ2c : Q2.val.card = k := by
        change Q2.card = k
        rw [Finset.card_insert_of_notMem hy2_not_C2, hC2c]
        omega
      have hval_sum : ∀ S : Finset ℕ, S.val.sum = ∑ x ∈ S, x := by
        intro S
        rw [Finset.sum, Multiset.map_id']
      have hQ1sum : Q1.val.sum = c1.2 + ∑ z ∈ c1.1.2.2, z := by
        rw [hval_sum, Finset.sum_insert hy1_not_C1]
      have hQ2sum : Q2.val.sum = c2.2 + ∑ z ∈ c2.1.2.2, z := by
        rw [hval_sum, Finset.sum_insert hy2_not_C2]
      have hdisj1 : Disjoint c1.1.2.1.val Q1.val := by
        rw [Multiset.disjoint_left]
        intro x hxB hxQ
        have hxB' := hB1m x hxB
        rcases Finset.mem_insert.1 hxQ with rfl | hxC
        · omega
        · have hxC' := hC1m x hxC
          omega
      have hdisj2 : Disjoint c2.1.2.1.val Q2.val := by
        rw [Multiset.disjoint_left]
        intro x hxB hxQ
        have hxB' := hB2m x hxB
        rcases Finset.mem_insert.1 hxQ with rfl | hxC
        · omega
        · have hxC' := hC2m x hxC
          omega
      have hA_pq : NtupleCondition A ((k + 1) + k) := by
        have : (k + 1) + k = 2 * k + 1 := by omega
        rwa [this]
      have hdiff_int : (c1.1.2.1.val.sum : ℤ) - (Q1.val.sum : ℤ) =
          (c2.1.2.1.val.sum : ℤ) - (Q2.val.sum : ℤ) := by
        rw [hval_sum c1.1.2.1, hval_sum c2.1.2.1, hQ1sum, hQ2sum]
        dsimp only [φ] at hw1_lt hw2_lt hφeq
        have hpos1 : 0 < c1.2 + (∑ z ∈ c1.1.2.2, z) - (∑ x ∈ c1.1.2.1, x) :=
          lt_of_le_of_lt (Nat.zero_le _) hw1_lt
        have hpos2 : 0 < c2.2 + (∑ z ∈ c2.1.2.2, z) - (∑ x ∈ c2.1.2.1, x) :=
          lt_of_le_of_lt (Nat.zero_le _) hw2_lt
        have hle1 : (∑ x ∈ c1.1.2.1, x) ≤ c1.2 + (∑ z ∈ c1.1.2.2, z) :=
          (Nat.lt_of_sub_pos hpos1).le
        have hle2 : (∑ x ∈ c2.1.2.1, x) ≤ c2.2 + (∑ z ∈ c2.1.2.2, z) :=
          (Nat.lt_of_sub_pos hpos2).le
        omega
      have hPQ_eq := erdos_41.variants.signed_multiset_diff_injective hA_pq
        (fun x hx ↦ (hB1m x hx).1)
        (fun z hz ↦ by
          rcases Finset.mem_insert.1 hz with rfl | hzC
          · exact hy1A
          · exact (hC1m z hzC).1)
        (fun x hx ↦ (hB2m x hx).1)
        (fun z hz ↦ by
          rcases Finset.mem_insert.1 hz with rfl | hzC
          · exact hy2A
          · exact (hC2m z hzC).1)
        hB1c hQ1c hB2c hQ2c hdisj1 hdisj2 hdiff_int
      have hBeq : c1.1.2.1 = c2.1.2.1 := Finset.val_inj.1 hPQ_eq.1
      have hQeq : Q1 = Q2 := Finset.val_inj.1 hPQ_eq.2
      have hreq : c1.1.1.1 = c2.1.1.1 := by
        have hBne : c1.1.2.1.Nonempty := Finset.card_pos.1 (by omega)
        rcases hBne with ⟨x, hx1⟩
        have hx2 : x ∈ c2.1.2.1 := hBeq ▸ hx1
        have hx1b := (hB1m x hx1).2
        have hx2b := (hB2m x hx2).2
        rcases lt_trichotomy c1.1.1.1 c2.1.1.1 with hlt | heq | hgt
        · have := hscale_sep _ _ hlt; omega
        · exact heq
        · have := hscale_sep _ _ hgt; omega
      have hyeq : c1.2 = c2.2 := by
        have hy1_in_Q2 : c1.2 ∈ Q2 := hQeq ▸ Finset.mem_insert_self c1.2 c1.1.2.2
        rcases Finset.mem_insert.1 hy1_in_Q2 with heq | hC2
        · exact heq
        · have := (hC2m c1.2 hC2).2.2
          rw [← hreq] at this
          omega
      have hCeq : c1.1.2.2 = c2.1.2.2 := by
        have he1 : Q1.erase c1.2 = c1.1.2.2 := Finset.erase_insert hy1_not_C1
        have he2 : Q2.erase c2.2 = c2.1.2.2 := Finset.erase_insert hy2_not_C2
        rw [← he1, ← he2, hQeq, hyeq]
      have hℓeq : c1.1.1.2 = c2.1.1.2 := by
        rw [hreq] at hw1_lt hw1_le
        rw [hφeq] at hw1_lt hw1_le
        rcases lt_trichotomy c1.1.1.2 c2.1.1.2 with hlt | heq | hgt
        · have hw_step : 2 * w c2.1.1.1 c2.1.1.2 ≤ w c2.1.1.1 c1.1.1.2 := by
            have hm1 := hw_mul c2.1.1.1 c1.1.1.2 hℓ1_hi
            have hm2 := hw_mul c2.1.1.1 c2.1.1.2 hℓ2_hi
            have hpow_le : 2 ^ (c1.1.1.2 + 1) * 2 ≤ 2 ^ (c2.1.1.2 + 1) := by
              calc 2 ^ (c1.1.1.2 + 1) * 2 = 2 ^ (c1.1.1.2 + 2) := by ring
                _ ≤ 2 ^ (c2.1.1.2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have : 2 ^ (c1.1.1.2 + 1) * (2 * w c2.1.1.1 c2.1.1.2) ≤
                2 ^ (c1.1.1.2 + 1) * w c2.1.1.1 c1.1.1.2 := by
              calc 2 ^ (c1.1.1.2 + 1) * (2 * w c2.1.1.1 c2.1.1.2)
                  = (2 ^ (c1.1.1.2 + 1) * 2) * w c2.1.1.1 c2.1.1.2 := by ring
                _ ≤ 2 ^ (c2.1.1.2 + 1) * w c2.1.1.1 c2.1.1.2 := Nat.mul_le_mul_right _ hpow_le
                _ = 2 ^ (c1.1.1.2 + 1) * w c2.1.1.1 c1.1.1.2 := hm2.trans hm1.symm
            exact Nat.le_of_mul_le_mul_left this (by positivity)
          omega
        · exact heq
        · have hw_step : 2 * w c2.1.1.1 c1.1.1.2 ≤ w c2.1.1.1 c2.1.1.2 := by
            have hm1 := hw_mul c2.1.1.1 c1.1.1.2 hℓ1_hi
            have hm2 := hw_mul c2.1.1.1 c2.1.1.2 hℓ2_hi
            have hpow_le : 2 ^ (c2.1.1.2 + 1) * 2 ≤ 2 ^ (c1.1.1.2 + 1) := by
              calc 2 ^ (c2.1.1.2 + 1) * 2 = 2 ^ (c2.1.1.2 + 2) := by ring
                _ ≤ 2 ^ (c1.1.1.2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have : 2 ^ (c2.1.1.2 + 1) * (2 * w c2.1.1.1 c1.1.1.2) ≤
                2 ^ (c2.1.1.2 + 1) * w c2.1.1.1 c2.1.1.2 := by
              calc 2 ^ (c2.1.1.2 + 1) * (2 * w c2.1.1.1 c1.1.1.2)
                  = (2 ^ (c2.1.1.2 + 1) * 2) * w c2.1.1.1 c1.1.1.2 := by ring
                _ ≤ 2 ^ (c1.1.1.2 + 1) * w c2.1.1.1 c1.1.1.2 := Nat.mul_le_mul_right _ hpow_le
                _ = 2 ^ (c2.1.1.2 + 1) * w c2.1.1.1 c2.1.1.2 := hm1.trans hm2.symm
            exact Nat.le_of_mul_le_mul_left this (by positivity)
          omega
      rcases c1 with ⟨⟨⟨r1, ℓ1⟩, ⟨B1, C1⟩⟩, y1⟩
      rcases c2 with ⟨⟨⟨r2, ℓ2⟩, ⟨B2, C2⟩⟩, y2⟩
      dsimp only at hreq hℓeq hBeq hCeq hyeq
      subst hreq hℓeq hBeq hCeq hyeq
      rfl
    let M_exp : ℕ := (K + 6 + M_base + L * q_exp) * h
    have himg_sub : Configs.image φ ⊆ Finset.Icc (1 : ℕ) (2 ^ M_exp) := by
      intro z hz
      rcases Finset.mem_image.1 hz with ⟨cfg, hcfg, rfl⟩
      have g := hgeom cfg hcfg
      rcases g with ⟨_, hrL, _, hℓK, _, _, _, _, _, _, _, _, _, hw_le, _, _⟩
      rw [Finset.mem_Icc]
      refine ⟨by have := hw_pos cfg.1.1.1 cfg.1.1.2 hℓK; have := (hgeom cfg hcfg).2.2.2.2.2.2.2.2.2.2.2.2.1; omega, ?_⟩
      have h2w_le_T : 2 * w cfg.1.1.1 cfg.1.1.2 ≤ T cfg.1.1.1 := by
        have hmul := hw_mul cfg.1.1.1 cfg.1.1.2 hℓK
        have h2pow : 2 ≤ 2 ^ (cfg.1.1.2 + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (cfg.1.1.2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 * w cfg.1.1.1 cfg.1.1.2
            ≤ 2 ^ (cfg.1.1.2 + 1) * w cfg.1.1.1 cfg.1.1.2 := Nat.mul_le_mul_right _ h2pow
          _ = T cfg.1.1.1 := hmul
      have hm_le_2pow : m cfg.1.1.1 ≤ 2 ^ (K + 6 + M_base + L * q_exp) := by
        have hMb : M_base ≤ 2 ^ M_base := (Nat.lt_two_pow_self (n := M_base)).le
        have hqr : (2 ^ q_exp) ^ cfg.1.1.1 ≤ 2 ^ (L * q_exp) := by
          rw [← pow_mul, mul_comm q_exp]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hrL)
        calc m cfg.1.1.1
            = 2 ^ (K + 2) * M_base * (2 ^ q_exp) ^ cfg.1.1.1 := rfl
          _ ≤ 2 ^ (K + 2) * 2 ^ M_base * 2 ^ (L * q_exp) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hMb) hqr
          _ = 2 ^ (K + 2 + M_base + L * q_exp) := by
            rw [← pow_add, ← pow_add]
          _ ≤ 2 ^ (K + 6 + M_base + L * q_exp) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
      have hT_le_2M : T cfg.1.1.1 ≤ 2 ^ M_exp := by
        calc T cfg.1.1.1 = (m cfg.1.1.1) ^ h := rfl
          _ ≤ (2 ^ (K + 6 + M_base + L * q_exp)) ^ h := Nat.pow_le_pow_left hm_le_2pow h
          _ = 2 ^ M_exp := (pow_mul 2 _ h).symm
      exact hw_le.trans (h2w_le_T.trans hT_le_2M)
    have hupper :
        (∑ cfg ∈ Configs, (1 / (φ cfg : ℝ))) ≤ (M_exp : ℝ) + 1 := by
      calc (∑ cfg ∈ Configs, (1 / (φ cfg : ℝ)))
          = ∑ z ∈ Configs.image φ, (1 / (z : ℝ)) :=
            (Finset.sum_image (f := fun z : ℕ ↦ (1 / (z : ℝ))) hinj).symm
        _ ≤ ∑ z ∈ Finset.Icc (1 : ℕ) (2 ^ M_exp), (1 / (z : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
        _ ≤ (M_exp : ℝ) + 1 := harmonic_two_pow_le M_exp
    have hlower : (L : ℝ) * ((K : ℝ) * κ) ≤ ∑ cfg ∈ Configs, (1 / (φ cfg : ℝ)) := by
      rw [Finset.sum_sigma, Finset.sum_sigma]
      have hfiber_rl : ∀ rl ∈ rlBox,
          κ ≤ ∑ bc ∈ bcBox rl, ∑ y ∈ JY rl.1 rl.2 bc.1 bc.2,
            (1 / ((φ ⟨⟨rl, bc⟩, y⟩ : ℕ) : ℝ)) := by
        intro rl hrl
        simp only [rlBox, Finset.mem_product, Finset.mem_Icc] at hrl
        rcases hrl with ⟨⟨hr1, hrL⟩, ⟨hℓ1, hℓK⟩⟩
        let r := rl.1
        let ℓ := rl.2
        have hhalf_dvd : 2 ^ 1 * (T r / 2) = T r := by
          simpa using Nat.mul_div_cancel' (h2pow_dvd_T r 1 (by omega))
        have hhalf_le : T r / 2 ≤ T r := Nat.div_le_self _ _
        have hSQ_card : γ * (m r : ℝ) ≤ ((SQ r).card : ℝ) := by
          have hsub : A_oc (T r) (T r + T r / 2) ⊆ SQ r := by
            intro x hx
            simp only [SQ, A_oc, Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
            exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
          have h1 := hcard_lower r 1 (T r) (T r + T r / 2) le_rfl (by omega)
            le_rfl (Nat.le_add_right _ _)
            (by calc T r + T r / 2 ≤ 2 * T r := by omega
                  _ ≤ B * T r := Nat.mul_le_mul_right _ (by dsimp only [B]; omega))
            (by simpa using hhalf_dvd)
          have h1' : γ * (m r : ℝ) ≤ ((A_oc (T r) (T r + T r / 2)).card : ℝ) := by
            have : (2 * γ * (m r : ℝ)) / ((2 ^ 1 : ℕ) : ℝ) = γ * (m r : ℝ) := by push_cast; ring
            linarith
          exact h1'.trans (by exact_mod_cast Finset.card_le_card hsub)
        have hSP_card : γ * (m r : ℝ) ≤ ((SP r).card : ℝ) := by
          have hsub : A_oc (2 * T r) (2 * T r + T r / 2) ⊆ SP r := by
            intro x hx
            simp only [SP, A_oc, Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
            exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
          have h1 := hcard_lower r 1 (2 * T r) (2 * T r + T r / 2) le_rfl (by omega)
            (by omega) (Nat.le_add_right _ _)
            (by calc 2 * T r + T r / 2 ≤ 3 * T r := by omega
                  _ ≤ B * T r := Nat.mul_le_mul_right _ (by dsimp only [B]; omega))
            (by simpa using hhalf_dvd)
          have h1' : γ * (m r : ℝ) ≤ ((A_oc (2 * T r) (2 * T r + T r / 2)).card : ℝ) := by
            have : (2 * γ * (m r : ℝ)) / ((2 ^ 1 : ℕ) : ℝ) = γ * (m r : ℝ) := by push_cast; ring
            linarith
          exact h1'.trans (by exact_mod_cast Finset.card_le_card hsub)
        have hγm_ge : 2 * ((k + 1 : ℕ) : ℝ) ≤ γ * (m r : ℝ) := by
          have hceil_le : (2 * ((k + 1 : ℕ) : ℝ)) / γ ≤ (M_base : ℝ) := by
            have h1 : Nat.ceil ((2 * ((k + 1 : ℕ) : ℝ)) / γ) ≤ M_base := by
              dsimp only [M_base]; omega
            exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
          have hMb_le_mr : (M_base : ℝ) ≤ (m r : ℝ) := by
            have hnat : M_base ≤ m r := by
              calc M_base = 1 * M_base * 1 := by ring
                _ ≤ 2 ^ (K + 2) * M_base * (2 ^ q_exp) ^ r :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.one_le_two_pow)
                    (Nat.one_le_pow _ _ (by positivity))
            exact_mod_cast hnat
          have := (div_le_iff₀ hγ_pos).1 (hceil_le.trans hMb_le_mr)
          linarith
        have hchoose_SP :
            (γ / 2 * (m r : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤
              (((SP r).powersetCard (k + 1)).card : ℝ) := by
          rw [Finset.card_powersetCard, div_le_iff₀ (by positivity)]
          have hsub_ge : γ / 2 * (m r : ℝ) ≤ (((SP r).card - (k + 1) : ℕ) : ℝ) := by
            have hcard_ge : k + 1 ≤ (SP r).card := by
              have : ((k + 1 : ℕ) : ℝ) ≤ ((SP r).card : ℝ) := by linarith
              exact_mod_cast this
            rw [Nat.cast_sub hcard_ge]
            linarith
          calc (γ / 2 * (m r : ℝ)) ^ (k + 1)
              ≤ (((SP r).card - (k + 1) : ℕ) : ℝ) ^ (k + 1) :=
                pow_le_pow_left₀ (by positivity) hsub_ge (k + 1)
            _ ≤ ((SP r).card.choose (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
                linarith [pow_sub_le_factorial_mul_choose (SP r).card (k + 1)]
        have hchoose_SQ :
            (γ / 2 * (m r : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) ≤
              (((SQ r).powersetCard (k - 1)).card : ℝ) := by
          rw [Finset.card_powersetCard, div_le_iff₀ (by positivity)]
          have hsub_ge : γ / 2 * (m r : ℝ) ≤ (((SQ r).card - (k - 1) : ℕ) : ℝ) := by
            have hk_le : ((k - 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : k - 1 ≤ k + 1)
            have hcard_ge : k - 1 ≤ (SQ r).card := by
              have : ((k - 1 : ℕ) : ℝ) ≤ ((SQ r).card : ℝ) := by linarith
              exact_mod_cast this
            rw [Nat.cast_sub hcard_ge]
            linarith
          calc (γ / 2 * (m r : ℝ)) ^ (k - 1)
              ≤ (((SQ r).card - (k - 1) : ℕ) : ℝ) ^ (k - 1) :=
                pow_le_pow_left₀ (by positivity) hsub_ge (k - 1)
            _ ≤ ((SQ r).card.choose (k - 1) : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
                linarith [pow_sub_le_factorial_mul_choose (SQ r).card (k - 1)]
        have hinner_bc : ∀ bc ∈ bcBox rl,
            (γ / 2 * (m r : ℝ)) / (T r : ℝ) ≤
              ∑ y ∈ JY r ℓ bc.1 bc.2, (1 / ((φ ⟨⟨rl, bc⟩, y⟩ : ℕ) : ℝ)) := by
          intro bc hbc
          have hbc' := hbc
          simp only [bcBox, Finset.mem_product, Finset.mem_powersetCard] at hbc'
          rcases hbc' with ⟨⟨hBsub, hBcard⟩, ⟨hCsub, hCcard⟩⟩
          let s' : ℕ := (∑ x ∈ bc.1, x) - (∑ z ∈ bc.2, z)
          have hBsum_gt : (k + 1) * (2 * T r) < ∑ x ∈ bc.1, x := by
            have hBne : bc.1.Nonempty := Finset.card_pos.1 (by omega)
            have hlt := Finset.sum_lt_sum_of_nonempty hBne (f := fun _ ↦ 2 * T r) (g := id)
              (fun x hx ↦ by
                have hx' := hBsub hx
                simp only [SP, A_oc, Finset.mem_filter, Finset.mem_Ioc] at hx'
                exact hx'.1.1)
            simpa [hBcard] using hlt
          have hBsum_le : (∑ x ∈ bc.1, x) ≤ (k + 1) * (3 * T r) := by
            have hle := Finset.sum_le_sum (s := bc.1) (f := id) (g := fun _ ↦ 3 * T r)
              (fun x hx ↦ by
                have hx' := hBsub hx
                simp only [SP, A_oc, Finset.mem_filter, Finset.mem_Ioc] at hx'
                exact hx'.1.2)
            simpa [hBcard] using hle
          have hCsum_ge : (k - 1) * T r ≤ ∑ z ∈ bc.2, z := by
            have hle := Finset.sum_le_sum (s := bc.2) (f := fun _ ↦ T r) (g := id)
              (fun z hz ↦ by
                have hz' := hCsub hz
                simp only [SQ, A_oc, Finset.mem_filter, Finset.mem_Ioc] at hz'
                exact hz'.1.1.le)
            simpa [hCcard] using hle
          have hCsum_le : (∑ z ∈ bc.2, z) ≤ (k - 1) * (2 * T r) := by
            have hle := Finset.sum_le_sum (s := bc.2) (f := id) (g := fun _ ↦ 2 * T r)
              (fun z hz ↦ by
                have hz' := hCsub hz
                simp only [SQ, A_oc, Finset.mem_filter, Finset.mem_Ioc] at hz'
                exact hz'.1.2)
            simpa [hCcard] using hle
          have hs'_gt : 4 * T r < s' := by
            have h1 : (k - 1) * (2 * T r) + 4 * T r = (k + 1) * (2 * T r) := by
              cases k with
              | zero => omega
              | succ k' => simp; ring
            dsimp only [s']; omega
          have hs'_le : s' ≤ (2 * k + 4) * T r := by
            have h1 : (k + 1) * (3 * T r) = (2 * k + 4) * T r + (k - 1) * T r := by
              cases k with
              | zero => omega
              | succ k' => simp only [Nat.add_sub_cancel]; ring
            dsimp only [s']; omega
          have h2w_le_T : 2 * w r ℓ ≤ T r := by
            have hmul := hw_mul r ℓ hℓK
            have h2pow : 2 ≤ 2 ^ (ℓ + 1) := by
              calc 2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            calc 2 * w r ℓ ≤ 2 ^ (ℓ + 1) * w r ℓ := Nat.mul_le_mul_right _ h2pow
              _ = T r := hmul
          have hJY_card := hcard_lower r (ℓ + 1) (s' + w r ℓ) (s' + 2 * w r ℓ)
            (by omega) (by omega) (by omega) (by omega)
            (by have : (2 * k + 4) * T r + T r = B * T r := by dsimp only [B]; ring
                omega)
            (by have : (s' + 2 * w r ℓ) - (s' + w r ℓ) = w r ℓ := by omega
                rw [this]; exact hw_mul r ℓ hℓK)
          have hterm_ge : ∀ y ∈ JY r ℓ bc.1 bc.2,
              (((2 ^ ℓ : ℕ) : ℝ) / (T r : ℝ)) ≤ (1 / ((φ ⟨⟨rl, bc⟩, y⟩ : ℕ) : ℝ)) := by
            intro y hy
            have hcfg_mem : (⟨⟨rl, bc⟩, y⟩ : Σ s : (Σ _rl : ℕ × ℕ, Finset ℕ × Finset ℕ), ℕ) ∈
                Configs := by
              refine Finset.mem_sigma.2 ⟨Finset.mem_sigma.2 ⟨?_, hbc⟩, hy⟩
              simp only [rlBox, Finset.mem_product, Finset.mem_Icc]
              exact ⟨⟨hr1, hrL⟩, ⟨hℓ1, hℓK⟩⟩
            have g := hgeom _ hcfg_mem
            have hφ_pos : 0 < φ ⟨⟨rl, bc⟩, y⟩ := by
              have := hw_pos r ℓ hℓK
              have := g.2.2.2.2.2.2.2.2.2.2.2.2.1
              omega
            have hφ_le_2w : φ ⟨⟨rl, bc⟩, y⟩ ≤ 2 * w r ℓ := g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have h2ℓ_2w : (2 ^ ℓ) * (2 * w r ℓ) = T r := by
              calc (2 ^ ℓ) * (2 * w r ℓ) = 2 ^ (ℓ + 1) * w r ℓ := by ring
                _ = T r := hw_mul r ℓ hℓK
            have h1 : (((2 ^ ℓ : ℕ) : ℝ) / (T r : ℝ)) = 1 / ((2 * w r ℓ : ℕ) : ℝ) := by
              have hw_ne : ((2 * w r ℓ : ℕ) : ℝ) ≠ 0 := by
                have := hw_pos r ℓ hℓK; positivity
              have hT_eq : (T r : ℝ) = ((2 ^ ℓ : ℕ) : ℝ) * ((2 * w r ℓ : ℕ) : ℝ) := by
                exact_mod_cast h2ℓ_2w.symm
              rw [hT_eq]
              field_simp
            rw [h1]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hφ_le_2w)
          calc (γ / 2 * (m r : ℝ)) / (T r : ℝ)
              ≤ (γ * (m r : ℝ)) / (T r : ℝ) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  have hm_nn : (0 : ℝ) ≤ (m r : ℝ) := by positivity
                  nlinarith
            _ = (((2 * γ * (m r : ℝ)) / ((2 ^ (ℓ + 1) : ℕ) : ℝ)) *
                  (((2 ^ ℓ : ℕ) : ℝ) / (T r : ℝ))) := by
                  have h2_eq : ((2 ^ (ℓ + 1) : ℕ) : ℝ) = 2 * ((2 ^ ℓ : ℕ) : ℝ) := by
                    push_cast; ring
                  have h2ℓ_ne : ((2 ^ ℓ : ℕ) : ℝ) ≠ 0 := by positivity
                  rw [h2_eq]
                  field_simp
            _ ≤ ((JY r ℓ bc.1 bc.2).card : ℝ) * (((2 ^ ℓ : ℕ) : ℝ) / (T r : ℝ)) :=
                  mul_le_mul_of_nonneg_right hJY_card (by positivity)
            _ = ∑ _y ∈ JY r ℓ bc.1 bc.2, (((2 ^ ℓ : ℕ) : ℝ) / (T r : ℝ)) := by simp
            _ ≤ ∑ y ∈ JY r ℓ bc.1 bc.2, (1 / ((φ ⟨⟨rl, bc⟩, y⟩ : ℕ) : ℝ)) :=
                  Finset.sum_le_sum hterm_ge
        have hbc_card_ge :
            ((γ / 2 * (m r : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
              ((γ / 2 * (m r : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) ≤
              ((bcBox rl).card : ℝ) := by
          have hprod : ((bcBox rl).card : ℝ) =
              (((SP r).powersetCard (k + 1)).card : ℝ) *
                (((SQ r).powersetCard (k - 1)).card : ℝ) := by
            dsimp only [bcBox]
            rw [Finset.card_product, Nat.cast_mul]
          rw [hprod]
          exact mul_le_mul hchoose_SP hchoose_SQ (by positivity) (by positivity)
        have hκ_ident :
            ((γ / 2 * (m r : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
              ((γ / 2 * (m r : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) *
              ((γ / 2 * (m r : ℝ)) / (T r : ℝ)) = κ := by
          have hk_sum : (k + 1) + (k - 1) + 1 = h := by dsimp only [h]; omega
          have hpow_comb :
              (γ / 2 * (m r : ℝ)) ^ (k + 1) * (γ / 2 * (m r : ℝ)) ^ (k - 1) *
                (γ / 2 * (m r : ℝ)) = (γ / 2) ^ h * ((m r : ℝ) ^ h) := by
            calc (γ / 2 * (m r : ℝ)) ^ (k + 1) * (γ / 2 * (m r : ℝ)) ^ (k - 1) *
                  (γ / 2 * (m r : ℝ))
                = (γ / 2 * (m r : ℝ)) ^ ((k + 1) + (k - 1) + 1) := by
                    rw [← pow_add, ← pow_succ]
              _ = (γ / 2 * (m r : ℝ)) ^ h := by rw [hk_sum]
              _ = (γ / 2) ^ h * ((m r : ℝ) ^ h) := mul_pow _ _ _
          have hT_cast : (T r : ℝ) = (m r : ℝ) ^ h := by dsimp only [T]; push_cast; rfl
          have hT_ne : (m r : ℝ) ^ h ≠ 0 := pow_ne_zero h (by positivity)
          dsimp only [κ, fac_prod]
          rw [hT_cast]
          calc ((γ / 2 * (m r : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
                ((γ / 2 * (m r : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) *
                ((γ / 2 * (m r : ℝ)) / (m r : ℝ) ^ h)
              = ((γ / 2 * (m r : ℝ)) ^ (k + 1) * (γ / 2 * (m r : ℝ)) ^ (k - 1) *
                  (γ / 2 * (m r : ℝ))) /
                (((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (k - 1) : ℝ)) *
                  (m r : ℝ) ^ h) := by ring
            _ = ((γ / 2) ^ h * (m r : ℝ) ^ h) /
                (((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (k - 1) : ℝ)) *
                  (m r : ℝ) ^ h) := by rw [hpow_comb]
            _ = (γ / 2) ^ h / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (k - 1) : ℝ)) := by
                field_simp
        calc κ
            = ((γ / 2 * (m r : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
                ((γ / 2 * (m r : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) *
                ((γ / 2 * (m r : ℝ)) / (T r : ℝ)) := hκ_ident.symm
          _ ≤ ((bcBox rl).card : ℝ) * ((γ / 2 * (m r : ℝ)) / (T r : ℝ)) :=
              mul_le_mul_of_nonneg_right hbc_card_ge (by positivity)
          _ = ∑ _bc ∈ bcBox rl, ((γ / 2 * (m r : ℝ)) / (T r : ℝ)) := by simp
          _ ≤ ∑ bc ∈ bcBox rl, ∑ y ∈ JY r ℓ bc.1 bc.2,
                (1 / ((φ ⟨⟨rl, bc⟩, y⟩ : ℕ) : ℝ)) := Finset.sum_le_sum hinner_bc
      have hrlBox_card : (rlBox.card : ℝ) = (L : ℝ) * (K : ℝ) := by
        dsimp only [rlBox]
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        have hL' : L + 1 - 1 = L := by omega
        have hK' : K + 1 - 1 = K := by
          by_cases hK0 : K = 0
          · subst hK0
            have h0 : (0 : ℝ) ≤ ((q_exp * h + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            have hlt0 : ((q_exp * h + 1 : ℕ) : ℝ) < 0 := by simpa using hK_gt
            linarith
          · omega
        rw [hL', hK', Nat.cast_mul]
      calc (L : ℝ) * ((K : ℝ) * κ)
          = (rlBox.card : ℝ) * κ := by rw [hrlBox_card]; ring
        _ = ∑ _rl ∈ rlBox, κ := by simp
        _ ≤ ∑ rl ∈ rlBox, ∑ bc ∈ bcBox rl, ∑ y ∈ JY rl.1 rl.2 bc.1 bc.2,
              (1 / ((φ ⟨⟨rl, bc⟩, y⟩ : ℕ) : ℝ)) := Finset.sum_le_sum hfiber_rl
    exact hlower.trans hupper
  let δ_gain : ℝ := (K : ℝ) * κ - ((q_exp * h : ℕ) : ℝ)
  have hδ_gt_one : 1 < δ_gain := by
    dsimp only [δ_gain]
    rw [Nat.cast_add, Nat.cast_one] at hK_gt
    linarith
  let A_const : ℕ := K + 6 + M_base
  let C_init : ℕ := A_const * h + 2
  have hspec : (C_init : ℝ) * ((K : ℝ) * κ) ≤
      (((A_const + C_init * q_exp) * h : ℕ) : ℝ) + 1 :=
    hlinear_bound C_init (by dsimp only [C_init]; omega)
  have h1 : (C_init : ℝ) * (1 : ℝ) < (C_init : ℝ) * δ_gain :=
    mul_lt_mul_of_pos_left hδ_gt_one (by dsimp only [C_init]; positivity)
  have h2 : (C_init : ℝ) * δ_gain ≤ (((A_const * h : ℕ) : ℝ)) + 1 := by
    dsimp only [δ_gain]
    have hcast_eq : (((A_const + C_init * q_exp) * h : ℕ) : ℝ) =
        ((A_const * h : ℕ) : ℝ) + (C_init : ℝ) * ((q_exp * h : ℕ) : ℝ) := by
      have hnat : (A_const + C_init * q_exp) * h = A_const * h + C_init * (q_exp * h) := by ring
      rw [hnat, Nat.cast_add, Nat.cast_mul C_init (q_exp * h)]
    linarith
  have h3 : (((A_const * h : ℕ) : ℝ)) + 1 < (C_init : ℝ) := by
    have hnat : C_init = A_const * h + 2 := rfl
    rw [hnat, Nat.cast_add, Nat.cast_ofNat]
    linarith
  linarith

/-- **Theorem 1(b) Specialized to Infinite $B_3$ Sets (`FormalConjectures/ErdosProblems/41.lean`):** -/
theorem erdos_41.variants.no_positive_regular_limit (A : Set ℕ)
    (h_triple : NtupleCondition A 3) (_h_infinite : A.Infinite) {c : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ))
      atTop (nhds c)) :
    c = 0 := by
  have hlim' : Tendsto (fun N : ℕ ↦ ((A ∩ Set.Icc 1 N).ncard : ℝ) /
      (N : ℝ) ^ (1 / ((2 * 1 + 1 : ℕ) : ℝ))) atTop (nhds c) := by
    have h3 : ((2 * 1 + 1 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rwa [h3]
  exact erdos_41.variants.no_positive_regular_limit_odd A le_rfl h_triple hlim'

end Erdos41
