/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos41And1191.B3CertData
public import Erdos41And1191.OddRegularGrowth
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Unconditional Upper Bound `< 53 / 46` on Lower Density of Infinite $B_3$ Sets (`Erdős #41`)

Proves **Theorem 2** of the companion paper: for every infinite $B_3$ set $A \subseteq \mathbb{N}$
(`Erdos41.NtupleCondition A 3`),
$$\liminf_{N \to \infty} \frac{|A \cap [1, N]|}{N^{1/3}} \;<\; \frac{53}{46}$$
both in the verbatim `ℝ` signature of `FormalConjectures/ErdosProblems/41.lean`
(`Erdos41.erdos_41.variants.liminf_lt_53_div_46`, together with explicit `IsBoundedUnder`
verification) and in `ENNReal` (`Erdos41.erdos_41.variants.ennreal_liminf_lt_53_div_46`).
-/

@[expose] public section

open Filter Set Real
open scoped Classical Topology

namespace Erdos41

open Erdos41.B3Kernel Erdos41.B3CertData

/-! ### Elementary List, Logarithmic, and Polynomial Telescoping Helpers -/

private lemma list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (hfg : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg a (List.mem_cons_self ..))
      (ih (fun x hx ↦ hfg x (List.mem_cons_of_mem a hx)))

private lemma list_map_const_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map (fun x ↦ c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_mul_const {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map (fun x ↦ f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x ↦ f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma finset_sum_list_map_sum {α β : Type*} (S : Finset β) (l : List α)
    (f : α → β → ℝ) :
    (∑ j ∈ S, (l.map (fun a ↦ f a j)).sum) = (l.map (fun a ↦ ∑ j ∈ S, f a j)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma rat_cast_list_sum {α : Type*} (l : List α) (f : α → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map (fun x ↦ ((f x : ℚ) : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]

private lemma list_shell_sum_le {l : List (ℚ × ℚ)} {lo hi : ℚ} {j : ℕ}
    (hlo : 0 ≤ lo) {g : ℕ → ℝ} (hg : ∀ k : ℕ, 0 ≤ g k)
    (hvalid : ∀ p ∈ l, lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi)
    (hpair : List.Pairwise (fun p q : ℚ × ℚ ↦ p.2 ≤ q.1) l) :
    (l.map (fun p ↦
      ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊, g k)).sum ≤
      ∑ k ∈ Finset.Ioc ⌊(lo : ℝ) * (j : ℝ)⌋₊ ⌊(hi : ℝ) * (j : ℝ)⌋₊, g k := by
  induction l generalizing lo with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Finset.sum_nonneg (fun k _ ↦ hg k)
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp := hvalid p (List.mem_cons_self ..)
    have hpair_cons := List.pairwise_cons.1 hpair
    have hrest_valid : ∀ q ∈ rest, p.2 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ hi := fun q hq ↦ by
      have hqv := hvalid q (List.mem_cons_of_mem p hq)
      exact ⟨hpair_cons.1 q hq, hqv.2.1, hqv.2.2⟩
    have hih := ih (hlo.trans (hp.1.trans hp.2.1.le)) hrest_valid hpair_cons.2
    have hdisj : Disjoint
        (Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊)
        (Finset.Ioc ⌊(p.2 : ℝ) * (j : ℝ)⌋₊ ⌊(hi : ℝ) * (j : ℝ)⌋₊) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Ioc] at hk1 hk2
      omega
    have hlo_le : ⌊(lo : ℝ) * (j : ℝ)⌋₊ ≤ ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.1) (Nat.cast_nonneg j))
    have hp12_le : ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ≤ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2.1.le) (Nat.cast_nonneg j))
    have hhi_le : ⌊(p.2 : ℝ) * (j : ℝ)⌋₊ ≤ ⌊(hi : ℝ) * (j : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2.2) (Nat.cast_nonneg j))
    have hsub :
        Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊ ∪
          Finset.Ioc ⌊(p.2 : ℝ) * (j : ℝ)⌋₊ ⌊(hi : ℝ) * (j : ℝ)⌋₊ ⊆
        Finset.Ioc ⌊(lo : ℝ) * (j : ℝ)⌋₊ ⌊(hi : ℝ) * (j : ℝ)⌋₊ := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk1 | hk2
      · rw [Finset.mem_Ioc] at hk1 ⊢; omega
      · rw [Finset.mem_Ioc] at hk2 ⊢; omega
    calc (∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊, g k) +
          (rest.map (fun q ↦
            ∑ k ∈ Finset.Ioc ⌊(q.1 : ℝ) * (j : ℝ)⌋₊ ⌊(q.2 : ℝ) * (j : ℝ)⌋₊, g k)).sum
        ≤ (∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊, g k) +
          (∑ k ∈ Finset.Ioc ⌊(p.2 : ℝ) * (j : ℝ)⌋₊ ⌊(hi : ℝ) * (j : ℝ)⌋₊, g k) :=
          add_le_add le_rfl hih
      _ = ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊ ∪
            Finset.Ioc ⌊(p.2 : ℝ) * (j : ℝ)⌋₊ ⌊(hi : ℝ) * (j : ℝ)⌋₊, g k :=
          (Finset.sum_union hdisj).symm
      _ ≤ ∑ k ∈ Finset.Ioc ⌊(lo : ℝ) * (j : ℝ)⌋₊ ⌊(hi : ℝ) * (j : ℝ)⌋₊, g k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ hg k)

private lemma log_le_sub_one {z : ℝ} (hz : 0 < z) : Real.log z ≤ z - 1 := by
  have h1 := Real.add_one_le_exp (z - 1)
  exact (Real.log_le_iff_le_exp hz).2 (by linarith)

private lemma sum_Ioc_sub_nat (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    (∑ x ∈ Finset.Ioc A B, (f x - f (x - 1))) = f B - f A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hins : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : (m + 1) ∉ Finset.Ioc A m := by simp [Finset.mem_Ioc]
    rw [hins, Finset.sum_insert hnot, ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_Ico_succ_sub_nat (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    (∑ x ∈ Finset.Ico A B, (f (x + 1) - f x)) = f B - f A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hins : Finset.Ico A (m + 1) = insert m (Finset.Ico A m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m ∉ Finset.Ico A m := by simp [Finset.mem_Ico]
    rw [hins, Finset.sum_insert hnot, ih]
    ring

/-- Harmonic upper bound `∑_{z=1}^M 1 / z ≤ log M + 1` for `1 ≤ M`. -/
private lemma harmonic_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    (∑ z ∈ Finset.Icc 1 M, (1 / (z : ℝ))) ≤ Real.log (M : ℝ) + 1 := by
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hnot : (1 : ℕ) ∉ Finset.Ioc 1 M := by simp [Finset.mem_Ioc]
  rw [hsplit, Finset.sum_insert hnot]
  have hterm : ∀ z ∈ Finset.Ioc 1 M,
      (1 / (z : ℝ)) ≤ Real.log (z : ℝ) - Real.log ((z - 1 : ℕ) : ℝ) := by
    intro z hz
    rw [Finset.mem_Ioc] at hz
    have hzm1_pos : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < z - 1)
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have h1 := log_le_sub_one (div_pos hzm1_pos hz_pos)
    rw [Real.log_div hzm1_pos.ne' hz_pos.ne'] at h1
    have hsub : ((z - 1 : ℕ) : ℝ) / (z : ℝ) - 1 = -(1 / (z : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one]
      field_simp; ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [sum_Ioc_sub_nat (fun x : ℕ ↦ Real.log (x : ℝ)) hM] at hsum
  simp only [Nat.cast_one, div_self one_ne_zero, Real.log_one, sub_zero] at hsum ⊢
  linarith

/-- Harmonic lower bound `log (B + 1) - log A ≤ ∑_{j=A}^B 1 / j` for `1 ≤ A ≤ B`. -/
private lemma log_sub_le_sum_Icc_inv {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log ((B + 1 : ℕ) : ℝ) - Real.log (A : ℝ) ≤
      ∑ j ∈ Finset.Icc A B, (1 / (j : ℝ)) := by
  have heq : Finset.Icc A B = Finset.Ico A (B + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [heq]
  have hterm : ∀ j ∈ Finset.Ico A (B + 1),
      Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ 1 / (j : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have h1 := log_le_sub_one (div_pos hj1_pos hj_pos)
    rw [Real.log_div hj1_pos.ne' hj_pos.ne'] at h1
    have hsub : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = 1 / (j : ℝ) := by
      push_cast; field_simp; ring
    linarith
  calc Real.log ((B + 1 : ℕ) : ℝ) - Real.log (A : ℝ)
      = ∑ j ∈ Finset.Ico A (B + 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) :=
        (sum_Ico_succ_sub_nat (fun x : ℕ ↦ Real.log (x : ℝ)) (by omega : A ≤ B + 1)).symm
    _ ≤ ∑ j ∈ Finset.Ico A (B + 1), (1 / (j : ℝ)) := Finset.sum_le_sum hterm

/-- Convergent Basel bound `∑_{n=A}^B 1 / n^2 ≤ 2` for all `A, B`. -/
private lemma sum_inv_sq_le_two (A B : ℕ) :
    (∑ n ∈ Finset.Icc A B, (1 / (n : ℝ) ^ 2)) ≤ 2 := by
  by_cases hB : B = 0
  · subst hB
    have hsub : Finset.Icc A 0 ⊆ {0} := fun x hx ↦ by
      rw [Finset.mem_Icc] at hx; rw [Finset.mem_singleton]; omega
    calc (∑ n ∈ Finset.Icc A 0, (1 / (n : ℝ) ^ 2))
        ≤ ∑ n ∈ ({0} : Finset ℕ), (1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = 0 := by simp
      _ ≤ 2 := by norm_num
  · have hB1 : 1 ≤ B := by omega
    have hsub0 : Finset.Icc A B ⊆ insert 0 (insert 1 (Finset.Ioc 1 B)) := fun x hx ↦ by
      rw [Finset.mem_Icc] at hx
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    calc (∑ n ∈ Finset.Icc A B, (1 / (n : ℝ) ^ 2))
        ≤ ∑ n ∈ insert 0 (insert 1 (Finset.Ioc 1 B)), (1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun _ _ _ ↦ by positivity)
      _ = 0 + (1 + ∑ n ∈ Finset.Ioc 1 B, (1 / (n : ℝ) ^ 2)) := by
          rw [Finset.sum_insert (by simp [Finset.mem_Ioc]),
            Finset.sum_insert (by simp [Finset.mem_Ioc])]
          norm_num
      _ ≤ 2 := by
          have hterm : ∀ n ∈ Finset.Ioc 1 B,
              (1 / (n : ℝ) ^ 2) ≤ (-(1 / (n : ℝ))) - (-(1 / ((n - 1 : ℕ) : ℝ))) := by
            intro n hn
            rw [Finset.mem_Ioc] at hn
            have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < n - 1)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hid : ((-(1 / (n : ℝ))) - (-(1 / ((n - 1 : ℕ) : ℝ)))) - 1 / (n : ℝ) ^ 2 =
                1 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              have hne1 : (n : ℝ) - 1 ≠ 0 := by
                rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]; exact hnm1.ne'
              have hne2 := hn_pos.ne'
              field_simp; ring
            have hpos : 0 ≤ 1 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by positivity
            linarith
          have hsum := Finset.sum_le_sum hterm
          rw [sum_Ioc_sub_nat (fun x : ℕ ↦ -(1 / (x : ℝ))) hB1] at hsum
          have hB_nonneg : 0 ≤ 1 / (B : ℝ) := by positivity
          simp only [Nat.cast_one, div_self one_ne_zero] at hsum
          linarith

/-- Polynomial upper step `1 / j^5 ≤ (1 / 4) * (1 / (j - 1)^4 - 1 / j^4)` for `2 ≤ j`. -/
private lemma inv_pow5_le_quarter_sub {j : ℕ} (hj : 2 ≤ j) :
    (1 / (j : ℝ) ^ 5) ≤
      (1 / 4 : ℝ) * (1 / ((j - 1 : ℕ) : ℝ) ^ 4 - 1 / (j : ℝ) ^ 4) := by
  set m : ℝ := ((j - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := by dsimp only [m]; exact_mod_cast (by omega : 0 < j - 1)
  have hj_eq : (j : ℝ) = m + 1 := by
    dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; ring
  rw [hj_eq]
  have hm1_pos : 0 < m + 1 := by linarith
  have hm_ne := hm_pos.ne'
  have hm1_ne := hm1_pos.ne'
  have hid : (1 / 4 : ℝ) * (1 / m ^ 4 - 1 / (m + 1) ^ 4) - 1 / (m + 1) ^ 5 =
      (10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1) / (4 * m ^ 4 * (m + 1) ^ 5) := by
    field_simp; ring
  have hpos : 0 ≤ (10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1) / (4 * m ^ 4 * (m + 1) ^ 5) := by
    positivity
  linarith

/-- Polynomial lower step `(1 / 4) * (1 / j^4 - 1 / (j + 1)^4) ≤ 1 / j^5` for `1 ≤ j`. -/
private lemma quarter_sub_le_inv_pow5 {j : ℕ} (hj : 1 ≤ j) :
    (1 / 4 : ℝ) * (1 / (j : ℝ) ^ 4 - 1 / ((j + 1 : ℕ) : ℝ) ^ 4) ≤ 1 / (j : ℝ) ^ 5 := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj_ne := hj_pos.ne'
  have hj1_ne := hj1_pos.ne'
  have hid : 1 / (j : ℝ) ^ 5 - (1 / 4 : ℝ) * (1 / (j : ℝ) ^ 4 - 1 / ((j + 1 : ℕ) : ℝ) ^ 4) =
      (10 * (j : ℝ) ^ 3 + 20 * (j : ℝ) ^ 2 + 15 * (j : ℝ) + 4) /
        (4 * (j : ℝ) ^ 5 * ((j + 1 : ℕ) : ℝ) ^ 4) := by
    push_cast; field_simp; ring
  have hpos : 0 ≤ (10 * (j : ℝ) ^ 3 + 20 * (j : ℝ) ^ 2 + 15 * (j : ℝ) + 4) /
      (4 * (j : ℝ) ^ 5 * ((j + 1 : ℕ) : ℝ) ^ 4) := by positivity
  linarith

private lemma inv_sub_two_pow4_le {x : ℝ} (hx : 4 ≤ x) :
    1 / (x - 2) ^ 4 ≤ 1 / x ^ 4 + 128 / x ^ 5 := by
  set y : ℝ := x - 4
  have hy : 0 ≤ y := by dsimp only [y]; linarith
  have hx_eq : x = y + 4 := by dsimp only [y]; ring
  have hx2_eq : x - 2 = y + 2 := by dsimp only [y]; ring
  rw [hx2_eq, hx_eq]
  have hp1 : 0 < y + 4 := by linarith
  have hp2 : 0 < y + 2 := by linarith
  have hne1 := hp1.ne'
  have hne2 := hp2.ne'
  have hid : (1 / (y + 4) ^ 4 + 128 / (y + 4) ^ 5) - 1 / (y + 2) ^ 4 =
      (120 * y ^ 4 + 920 * y ^ 3 + 2560 * y ^ 2 + 2960 * y + 1088) /
        ((y + 4) ^ 5 * (y + 2) ^ 4) := by
    field_simp; ring
  have hpos : 0 ≤ (120 * y ^ 4 + 920 * y ^ 3 + 2560 * y ^ 2 + 2960 * y + 1088) /
      ((y + 4) ^ 5 * (y + 2) ^ 4) := by positivity
  linarith

private lemma inv_add_one_pow4_ge {x : ℝ} (hx : 0 < x) :
    1 / x ^ 4 - 4 / x ^ 5 ≤ 1 / (x + 1) ^ 4 := by
  have hx1 : 0 < x + 1 := by linarith
  have hne1 := hx.ne'
  have hne2 := hx1.ne'
  have hid : 1 / (x + 1) ^ 4 - (1 / x ^ 4 - 4 / x ^ 5) =
      (10 * x ^ 3 + 20 * x ^ 2 + 15 * x + 4) / (x ^ 5 * (x + 1) ^ 4) := by
    field_simp; ring
  have hpos : 0 ≤ (10 * x ^ 3 + 20 * x ^ 2 + 15 * x + 4) / (x ^ 5 * (x + 1) ^ 4) := by
    positivity
  linarith

/-- Swapped `k`-sum upper bound: for `1 < ta < tb ≤ 512`, `2048 ≤ Y`, `k > Y`,
`∑_{j ∈ Icc Y M : k ∈ Ioc ⌊ta * j⌋₊ ⌊tb * j⌋₊} 1 / j^5 ≤
  ((tb - ta) * avgCube ta tb) / k^4 + (32 * tb^5) / k^5`. -/
private lemma sum_j_inv_pow5_for_k_le {ta tb : ℚ} {Y M k : ℕ}
    (hta : 1 < ta) (htab : ta < tb) (htb : tb ≤ 512) (hY : 2048 ≤ Y) (hk : Y < k) :
    (∑ j ∈ (Finset.Icc Y M).filter
        (fun j : ℕ ↦ k ∈ Finset.Ioc ⌊(ta : ℝ) * (j : ℝ)⌋₊ ⌊(tb : ℝ) * (j : ℝ)⌋₊),
      (1 / (j : ℝ) ^ 5)) ≤
      ((((tb - ta) * avgCube ta tb : ℚ) : ℝ)) / (k : ℝ) ^ 4 +
        (32 * (tb : ℝ) ^ 5) / (k : ℝ) ^ 5 := by
  have hta_pos : (0 : ℝ) < (ta : ℝ) := by exact_mod_cast (zero_lt_one.trans hta)
  have htb_pos : (0 : ℝ) < (tb : ℝ) := by exact_mod_cast (zero_lt_one.trans (hta.trans htab))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set S := (Finset.Icc Y M).filter
    (fun j : ℕ ↦ k ∈ Finset.Ioc ⌊(ta : ℝ) * (j : ℝ)⌋₊ ⌊(tb : ℝ) * (j : ℝ)⌋₊)
  have hrhs_alg :
      ((((tb - ta) * avgCube ta tb : ℚ) : ℝ)) / (k : ℝ) ^ 4 =
        (1 / 4 : ℝ) * ((tb : ℝ) ^ 4 / (k : ℝ) ^ 4 - (ta : ℝ) ^ 4 / (k : ℝ) ^ 4) := by
    unfold avgCube; push_cast; ring
  by_cases hS : S.Nonempty
  · set x : ℝ := (k : ℝ) / (tb : ℝ)
    have hx_ge4 : 4 ≤ x := by
      dsimp only [x]
      rw [le_div_iff₀ htb_pos]
      have h1 : (tb : ℝ) ≤ 512 := by exact_mod_cast htb
      have h2 : (2048 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2048 < k)
      linarith
    let A : ℕ := ⌊x⌋₊ - 1
    let B : ℕ := ⌊(k : ℝ) / (ta : ℝ)⌋₊
    have hfloor_x : 4 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by positivity)).2 hx_ge4
    have hS_sub : S ⊆ Finset.Ioc A B := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hj ⊢
      have hj_pos : 0 ≤ (ta : ℝ) * (j : ℝ) := by positivity
      have hj_pos2 : 0 ≤ (tb : ℝ) * (j : ℝ) := by positivity
      have hlt : (ta : ℝ) * (j : ℝ) < (k : ℝ) := (Nat.floor_lt hj_pos).1 hj.2.1
      have hle : (k : ℝ) ≤ (tb : ℝ) * (j : ℝ) := (Nat.le_floor_iff hj_pos2).1 hj.2.2
      have hj_ge_x : x ≤ (j : ℝ) := (div_le_iff₀ htb_pos).2 (by linarith)
      have hfx_le_j : ⌊x⌋₊ ≤ j := Nat.floor_le_of_le hj_ge_x
      have hj_le_div : (j : ℝ) ≤ (k : ℝ) / (ta : ℝ) := (le_div_iff₀ hta_pos).2 (by linarith)
      have hj_le_B : j ≤ B := (Nat.le_floor_iff (by positivity)).2 hj_le_div
      exact ⟨by dsimp only [A]; omega, hj_le_B⟩
    rcases hS with ⟨j₀, hj₀⟩
    have hj₀_mem := Finset.mem_Ioc.1 (hS_sub hj₀)
    have hAB : A ≤ B := by omega
    have hsum_step :
        (∑ j ∈ S, (1 / (j : ℝ) ^ 5)) ≤ (1 / 4 : ℝ) * (1 / (A : ℝ) ^ 4 - 1 / (B : ℝ) ^ 4) := by
      calc (∑ j ∈ S, (1 / (j : ℝ) ^ 5))
          ≤ ∑ j ∈ Finset.Ioc A B, (1 / (j : ℝ) ^ 5) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ j ∈ Finset.Ioc A B,
              ((1 / 4 : ℝ) * (1 / ((j - 1 : ℕ) : ℝ) ^ 4 - 1 / (j : ℝ) ^ 4)) :=
            Finset.sum_le_sum (fun j hj ↦ inv_pow5_le_quarter_sub (by
              have := (Finset.mem_Ioc.1 hj).1; dsimp only [A] at this; omega))
        _ = (1 / 4 : ℝ) * (1 / (A : ℝ) ^ 4 - 1 / (B : ℝ) ^ 4) := by
            rw [← Finset.mul_sum]
            have htel := sum_Ioc_sub_nat (fun n : ℕ ↦ -(1 / (n : ℝ) ^ 4)) hAB
            have hcongr : (∑ j ∈ Finset.Ioc A B,
                (1 / ((j - 1 : ℕ) : ℝ) ^ 4 - 1 / (j : ℝ) ^ 4)) =
                ∑ j ∈ Finset.Ioc A B,
                  (-(1 / (j : ℝ) ^ 4) - (-(1 / ((j - 1 : ℕ) : ℝ) ^ 4))) :=
              Finset.sum_congr rfl (fun _ _ ↦ by ring)
            rw [hcongr, htel]; ring
    have hA_ge : x - 2 ≤ (A : ℝ) := by
      have h1 : x - 1 < (⌊x⌋₊ : ℝ) := sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one x)
      have h2 : (A : ℝ) = (⌊x⌋₊ : ℝ) - 1 := by
        dsimp only [A]; rw [Nat.cast_sub (by omega : 1 ≤ ⌊x⌋₊), Nat.cast_one]
      linarith
    have hA_inv : 1 / (A : ℝ) ^ 4 ≤ 1 / (x - 2) ^ 4 := by
      have hx2_pos : 0 < x - 2 := by linarith
      exact one_div_le_one_div_of_le (pow_pos hx2_pos 4) (pow_le_pow_left₀ hx2_pos.le hA_ge 4)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by dsimp only [A] at hj₀_mem; omega : 0 < B)
    have hB_le : (B : ℝ) ≤ (k : ℝ) / (ta : ℝ) := Nat.floor_le (by positivity)
    have hB_inv : (ta : ℝ) ^ 4 / (k : ℝ) ^ 4 ≤ 1 / (B : ℝ) ^ 4 := by
      have h1 : (B : ℝ) ^ 4 ≤ ((k : ℝ) / (ta : ℝ)) ^ 4 := pow_le_pow_left₀ hB_pos.le hB_le 4
      have h2 := one_div_le_one_div_of_le (pow_pos hB_pos 4) h1
      have h3 : 1 / ((k : ℝ) / (ta : ℝ)) ^ 4 = (ta : ℝ) ^ 4 / (k : ℝ) ^ 4 := by
        rw [div_pow]; field_simp
      rwa [h3] at h2
    have hx_step := inv_sub_two_pow4_le hx_ge4
    have hx4_eq : 1 / x ^ 4 = (tb : ℝ) ^ 4 / (k : ℝ) ^ 4 := by
      dsimp only [x]; rw [div_pow]; field_simp
    have hx5_eq : 128 / x ^ 5 = 128 * (tb : ℝ) ^ 5 / (k : ℝ) ^ 5 := by
      dsimp only [x]; rw [div_pow]; field_simp
    have h32 : (1 / 4 : ℝ) * (128 * (tb : ℝ) ^ 5 / (k : ℝ) ^ 5) =
        (32 * (tb : ℝ) ^ 5) / (k : ℝ) ^ 5 := by ring
    rw [hrhs_alg]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS, Finset.sum_empty, hrhs_alg]
    have hta_lt_tb : (ta : ℝ) < (tb : ℝ) := by exact_mod_cast htab
    have hp4 : (ta : ℝ) ^ 4 ≤ (tb : ℝ) ^ 4 := pow_le_pow_left₀ hta_pos.le hta_lt_tb.le 4
    have h1 : 0 ≤ (1 / 4 : ℝ) * ((tb : ℝ) ^ 4 / (k : ℝ) ^ 4 - (ta : ℝ) ^ 4 / (k : ℝ) ^ 4) := by
      have : (ta : ℝ) ^ 4 / (k : ℝ) ^ 4 ≤ (tb : ℝ) ^ 4 / (k : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right hp4 (by positivity)
      linarith
    have h2 : 0 ≤ (32 * (tb : ℝ) ^ 5) / (k : ℝ) ^ 5 := by positivity
    linarith

/-- Swapped `i`-sum lower bound: for `1/2000 ≤ ua < ub ≤ 1999/2000` and `Y ≤ i ≤ M / 2000`,
`(((ub - ua) * avgCube ua ub) / i^4 - 1 / i^5) ≤
  ∑_{j ∈ Icc Y M : i ∈ Ioc ⌊ua * j⌋₊ ⌊ub * j⌋₊} 1 / j^5`. -/
private lemma sum_j_inv_pow5_for_i_ge {ua ub : ℚ} {Y M i : ℕ}
    (hua : (1 / 2000 : ℚ) ≤ ua) (huab : ua < ub) (hub : ub ≤ (1999 / 2000 : ℚ))
    (hY : 1 ≤ Y) (hiY : Y ≤ i) (hiM : i ≤ M / 2000) :
    ((((ub - ua) * avgCube ua ub : ℚ) : ℝ)) / (i : ℝ) ^ 4 - 1 / (i : ℝ) ^ 5 ≤
      ∑ j ∈ (Finset.Icc Y M).filter
          (fun j : ℕ ↦ i ∈ Finset.Ioc ⌊(ua : ℝ) * (j : ℝ)⌋₊ ⌊(ub : ℝ) * (j : ℝ)⌋₊),
        (1 / (j : ℝ) ^ 5) := by
  have hua_pos : (0 : ℝ) < (ua : ℝ) := by
    have : (0 : ℚ) < ua := lt_of_lt_of_le (by norm_num) hua
    exact_mod_cast this
  have hub_pos : (0 : ℝ) < (ub : ℝ) := by
    have : (0 : ℚ) < ub := lt_of_lt_of_le (by norm_num) (hua.trans huab.le)
    exact_mod_cast this
  have hub_lt1 : (ub : ℝ) < 1 := by
    have : ub < 1 := lt_of_le_of_lt hub (by norm_num)
    exact_mod_cast this
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  set x : ℝ := (i : ℝ) / (ub : ℝ)
  set y : ℝ := (i : ℝ) / (ua : ℝ)
  have hx_pos : 0 < x := div_pos hi_pos hub_pos
  have hxy : x ≤ y := by
    dsimp only [x, y]
    exact div_le_div_of_nonneg_left hi_pos.le hua_pos (by exact_mod_cast huab.le)
  let A : ℕ := ⌈x⌉₊
  let B : ℕ := ⌈y⌉₊
  have hAB : A ≤ B := Nat.ceil_mono hxy
  have hA1 : 1 ≤ A := by
    have hx1 : (1 : ℝ) ≤ x := by
      dsimp only [x]
      rw [one_le_div hub_pos]
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
      linarith
    exact Nat.one_le_cast.1 (hx1.trans (Nat.le_ceil x))
  have hy_le_M : y ≤ (M : ℝ) := by
    dsimp only [y]
    rw [div_le_iff₀ hua_pos]
    have hua_r0 : ((1 / 2000 : ℚ) : ℝ) ≤ (ua : ℝ) := by exact_mod_cast hua
    have hua_r : (1 / 2000 : ℝ) ≤ (ua : ℝ) := by push_cast at hua_r0; exact hua_r0
    have hi_r : (i : ℝ) ≤ (M : ℝ) / 2000 := by
      have h1 : 2000 * i ≤ M := by omega
      have h2 : (2000 : ℝ) * (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      linarith
    calc (i : ℝ) ≤ (M : ℝ) / 2000 := hi_r
      _ = (M : ℝ) * (1 / 2000 : ℝ) := by ring
      _ ≤ (M : ℝ) * (ua : ℝ) := mul_le_mul_of_nonneg_left hua_r (Nat.cast_nonneg M)
  have hB_le_M : B ≤ M := Nat.ceil_le.2 hy_le_M
  have hsub : Finset.Ico A B ⊆ (Finset.Icc Y M).filter
      (fun j : ℕ ↦ i ∈ Finset.Ioc ⌊(ua : ℝ) * (j : ℝ)⌋₊ ⌊(ub : ℝ) * (j : ℝ)⌋₊) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hj_ge_x : x ≤ (j : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hj.1)
    have hj_lt_y : (j : ℝ) < y := by
      by_contra hge
      push Not at hge
      have : B ≤ j := Nat.ceil_le.2 hge
      omega
    have hi_le_ubj : (i : ℝ) ≤ (ub : ℝ) * (j : ℝ) := by
      have := (div_le_iff₀ hub_pos).1 hj_ge_x; linarith
    have huaj_lt_i : (ua : ℝ) * (j : ℝ) < (i : ℝ) := by
      have := (lt_div_iff₀ hua_pos).1 hj_lt_y; linarith
    have hj_ge_i : (i : ℝ) ≤ (j : ℝ) := by
      have : (ub : ℝ) * (j : ℝ) ≤ 1 * (j : ℝ) :=
        mul_le_mul_of_nonneg_right hub_lt1.le (Nat.cast_nonneg j)
      linarith
    have hj_ge_Y : Y ≤ j := hiY.trans (by exact_mod_cast hj_ge_i)
    refine ⟨⟨hj_ge_Y, by omega⟩, ?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).2 huaj_lt_i
    · exact (Nat.le_floor_iff (by positivity)).2 hi_le_ubj
  have hsum_ge :
      (1 / 4 : ℝ) * (1 / (A : ℝ) ^ 4 - 1 / (B : ℝ) ^ 4) ≤
        ∑ j ∈ (Finset.Icc Y M).filter
            (fun j : ℕ ↦ i ∈ Finset.Ioc ⌊(ua : ℝ) * (j : ℝ)⌋₊ ⌊(ub : ℝ) * (j : ℝ)⌋₊),
          (1 / (j : ℝ) ^ 5) := by
    calc (1 / 4 : ℝ) * (1 / (A : ℝ) ^ 4 - 1 / (B : ℝ) ^ 4)
        = ∑ j ∈ Finset.Ico A B,
            ((1 / 4 : ℝ) * (1 / (j : ℝ) ^ 4 - 1 / ((j + 1 : ℕ) : ℝ) ^ 4)) := by
          rw [← Finset.mul_sum]
          have htel := sum_Ico_succ_sub_nat (fun n : ℕ ↦ -(1 / (n : ℝ) ^ 4)) hAB
          have hcongr : (∑ j ∈ Finset.Ico A B,
              (1 / (j : ℝ) ^ 4 - 1 / ((j + 1 : ℕ) : ℝ) ^ 4)) =
              ∑ j ∈ Finset.Ico A B,
                (-(1 / ((j + 1 : ℕ) : ℝ) ^ 4) - (-(1 / (j : ℝ) ^ 4))) :=
            Finset.sum_congr rfl (fun _ _ ↦ by ring)
          rw [hcongr, htel]; ring
      _ ≤ ∑ j ∈ Finset.Ico A B, (1 / (j : ℝ) ^ 5) :=
          Finset.sum_le_sum (fun j hj ↦ quarter_sub_le_inv_pow5 (hA1.trans (Finset.mem_Ico.1 hj).1))
      _ ≤ ∑ j ∈ (Finset.Icc Y M).filter
            (fun j : ℕ ↦ i ∈ Finset.Ioc ⌊(ua : ℝ) * (j : ℝ)⌋₊ ⌊(ub : ℝ) * (j : ℝ)⌋₊),
          (1 / (j : ℝ) ^ 5) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
  have hA_le : (A : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
  have hA_inv : 1 / (x + 1) ^ 4 ≤ 1 / (A : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (pow_pos hA_pos 4) (pow_le_pow_left₀ hA_pos.le hA_le 4)
  have hy_pos : 0 < y := div_pos hi_pos hua_pos
  have hB_ge : y ≤ (B : ℝ) := Nat.le_ceil y
  have hB_inv : 1 / (B : ℝ) ^ 4 ≤ 1 / y ^ 4 :=
    one_div_le_one_div_of_le (pow_pos hy_pos 4) (pow_le_pow_left₀ hy_pos.le hB_ge 4)
  have hx_step := inv_add_one_pow4_ge hx_pos
  have hx4_eq : 1 / x ^ 4 = (ub : ℝ) ^ 4 / (i : ℝ) ^ 4 := by
    dsimp only [x]; rw [div_pow]; field_simp
  have hy4_eq : 1 / y ^ 4 = (ua : ℝ) ^ 4 / (i : ℝ) ^ 4 := by
    dsimp only [y]; rw [div_pow]; field_simp
  have hx5_le : 4 / x ^ 5 ≤ 4 / (i : ℝ) ^ 5 := by
    have : 4 / x ^ 5 = 4 * (ub : ℝ) ^ 5 / (i : ℝ) ^ 5 := by
      dsimp only [x]; rw [div_pow]; field_simp
    rw [this]
    have hub5 : (ub : ℝ) ^ 5 ≤ 1 := by
      calc (ub : ℝ) ^ 5 ≤ 1 ^ 5 := pow_le_pow_left₀ hub_pos.le hub_lt1.le 5
        _ = 1 := by norm_num
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have halg : ((((ub - ua) * avgCube ua ub : ℚ) : ℝ)) / (i : ℝ) ^ 4 =
      (1 / 4 : ℝ) * ((ub : ℝ) ^ 4 / (i : ℝ) ^ 4 - (ua : ℝ) ^ 4 / (i : ℝ) ^ 4) := by
    unfold avgCube; push_cast; ring
  have h14 : (1 / 4 : ℝ) * (4 / (i : ℝ) ^ 5) = 1 / (i : ℝ) ^ 5 := by ring
  rw [halg]
  linarith

/-! ### Clean-Set Reduction & Joint Harmonic Budget on $B_3$ Sets (`Lemma 2(a)`) -/

private lemma triple_list_multiset_eq_strict {u₁ v₁ w₁ u₂ v₂ w₂ : ℕ}
    (h1 : u₁ < v₁) (h2 : v₁ < w₁) (h3 : u₂ < v₂) (h4 : v₂ < w₂)
    (heq : ([u₁, v₁, w₁] : Multiset ℕ) = ([u₂, v₂, w₂] : Multiset ℕ)) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  have hmem_u1 : u₁ ∈ ([u₂, v₂, w₂] : List ℕ) := by
    rw [← Multiset.mem_coe, ← heq]; simp
  have hmem_w1 : w₁ ∈ ([u₂, v₂, w₂] : List ℕ) := by
    rw [← Multiset.mem_coe, ← heq]; simp
  have hmem_u2 : u₂ ∈ ([u₁, v₁, w₁] : List ℕ) := by
    rw [← Multiset.mem_coe, heq]; simp
  have hmem_w2 : w₂ ∈ ([u₁, v₁, w₁] : List ℕ) := by
    rw [← Multiset.mem_coe, heq]; simp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_u1 hmem_w1 hmem_u2 hmem_w2
  have hu : u₁ = u₂ := by
    rcases hmem_u1 with rfl | rfl | rfl <;> rcases hmem_u2 with h | h | h <;> omega
  have hw : w₁ = w₂ := by
    rcases hmem_w1 with rfl | rfl | rfl <;> rcases hmem_w2 with h | h | h <;> omega
  have hsum : u₁ + v₁ + w₁ = u₂ + v₂ + w₂ := by
    have := congr_arg Multiset.sum heq
    simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil] at this
    omega
  exact ⟨hu, by omega, hw⟩

private lemma multiset_add_three_perm (a b c : ℕ) :
    ([a, c] : Multiset ℕ) + ([b] : Multiset ℕ) = ([a, b, c] : Multiset ℕ) ∧
      ([b, c] : Multiset ℕ) + ([a] : Multiset ℕ) = ([a, b, c] : Multiset ℕ) ∧
      ([a, b] : Multiset ℕ) + ([c] : Multiset ℕ) = ([a, b, c] : Multiset ℕ) := by
  refine ⟨?_, ?_, rfl⟩
  · exact Multiset.coe_eq_coe.2 (List.Perm.cons a (List.Perm.swap _ _ []))
  · exact Multiset.coe_eq_coe.2
      ((List.Perm.cons b (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ [c]))

/-- Passing from an infinite $B_3$ set `A ⊆ ℕ` to a subset `A' ⊆ A` with `∀ x ∈ A', 1 ≤ x`,
no sum-triples `x + y = z` (`x < y < z`), `A'.Infinite`, and `|(A ∩ [1, N])| ≤ |(A' ∩ [1, N])| + 1`. -/
private lemma clean_b3_subset {A : Set ℕ} (hA : NtupleCondition A 3) (hinf : A.Infinite) :
    ∃ A' : Set ℕ,
      NtupleCondition A' 3 ∧
      A'.Infinite ∧
      (∀ x ∈ A', 1 ≤ x) ∧
      (∀ x ∈ A', ∀ y ∈ A', ∀ z ∈ A', x < y → y < z → x + y ≠ z) ∧
      (∀ N : ℕ, (A ∩ Icc 1 N).ncard ≤ (A' ∩ Icc 1 N).ncard + 1) := by
  let A₁ : Set ℕ := A \ {0}
  have hA₁_sub : A₁ ⊆ A := Set.sdiff_subset
  have hA₁_b3 : NtupleCondition A₁ 3 := fun I J hI hJ hcI hcJ hsum ↦
    hA I J (fun i hi ↦ hA₁_sub (hI i hi)) (fun j hj ↦ hA₁_sub (hJ j hj)) hcI hcJ hsum
  have hA₁_inf : A₁.Infinite := hinf.sdiff (finite_singleton 0)
  have hA₁_pos : ∀ x ∈ A₁, 1 ≤ x := fun x hx ↦ by
    have : x ≠ 0 := hx.2; omega
  have hA₁_inter : ∀ N : ℕ, A ∩ Icc 1 N = A₁ ∩ Icc 1 N := fun N ↦ by
    ext x; simp only [A₁, mem_inter_iff, mem_Icc, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨hxA, h1, h2⟩; exact ⟨⟨hxA, by omega⟩, h1, h2⟩
    · rintro ⟨⟨hxA, _⟩, h1, h2⟩; exact ⟨hxA, h1, h2⟩
  have hz_unique : ∀ z₁ ∈ A₁, ∀ x₁ ∈ A₁, ∀ y₁ ∈ A₁, x₁ < y₁ → y₁ < z₁ → x₁ + y₁ = z₁ →
      ∀ z₂ ∈ A₁, ∀ x₂ ∈ A₁, ∀ y₂ ∈ A₁, x₂ < y₂ → y₂ < z₂ → x₂ + y₂ = z₂ → z₁ = z₂ := by
    intro z₁ hz₁ x₁ hx₁ y₁ hy₁ hxy₁ hyz₁ hsum₁ z₂ hz₂ x₂ hx₂ y₂ hy₂ hxy₂ hyz₂ hsum₂
    let P₁ : Multiset ℕ := ([x₁, y₁] : List ℕ)
    let Q₁ : Multiset ℕ := ([z₁] : List ℕ)
    let P₂ : Multiset ℕ := ([x₂, y₂] : List ℕ)
    let Q₂ : Multiset ℕ := ([z₂] : List ℕ)
    have hinj := erdos_41.variants.signed_multiset_diff_injective (p := 2) (q := 1) hA₁_b3
      (P := P₁) (Q := Q₁) (P' := P₂) (Q' := Q₂)
      (by intro u hu; simp only [P₁, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> assumption)
      (by intro u hu; simp only [Q₁, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu; exact hz₁)
      (by intro u hu; simp only [P₂, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> assumption)
      (by intro u hu; simp only [Q₂, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu; exact hz₂)
      rfl rfl rfl rfl
      (by rw [Multiset.disjoint_left]; intro u hu1 hu2
          simp only [P₁, Q₁, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hu1 hu2
          omega)
      (by rw [Multiset.disjoint_left]; intro u hu1 hu2
          simp only [P₂, Q₂, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hu1 hu2
          omega)
      (by simp only [P₁, Q₁, P₂, Q₂, Multiset.sum_coe, List.sum_cons, List.sum_nil]; omega)
    have hQ : ([z₁] : Multiset ℕ) = ([z₂] : Multiset ℕ) := hinj.2
    have hsum_eq := congr_arg Multiset.sum hQ
    simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil] at hsum_eq
    omega
  by_cases hex : ∃ z ∈ A₁, ∃ x ∈ A₁, ∃ y ∈ A₁, x < y ∧ y < z ∧ x + y = z
  · obtain ⟨z₀, hz₀, x₀, hx₀, y₀, hy₀, hxy₀, hyz₀, hsum₀⟩ := hex
    let A₂ : Set ℕ := A₁ \ {z₀}
    refine ⟨A₂, ?_, hA₁_inf.sdiff (finite_singleton z₀),
      fun x hx ↦ hA₁_pos x hx.1, ?_, ?_⟩
    · exact fun I J hI hJ hcI hcJ hsum ↦
        hA₁_b3 I J (fun i hi ↦ (hI i hi).1) (fun j hj ↦ (hJ j hj).1) hcI hcJ hsum
    · intro x hx y hy z hz hxy hyz hsum
      have := hz_unique z hz.1 x hx.1 y hy.1 hxy hyz hsum z₀ hz₀ x₀ hx₀ y₀ hy₀ hxy₀ hyz₀ hsum₀
      exact hz.2 this
    · intro N
      rw [hA₁_inter N]
      have hsub : A₁ ∩ Icc 1 N ⊆ insert z₀ (A₂ ∩ Icc 1 N) := fun u hu ↦ by
        by_cases huz : u = z₀
        · exact mem_insert_iff.2 (Or.inl huz)
        · exact mem_insert_iff.2 (Or.inr ⟨⟨hu.1, huz⟩, hu.2⟩)
      have hfin : (insert z₀ (A₂ ∩ Icc 1 N)).Finite :=
        ((finite_Icc 1 N).subset inter_subset_right).insert z₀
      calc (A₁ ∩ Icc 1 N).ncard
          ≤ (insert z₀ (A₂ ∩ Icc 1 N)).ncard := ncard_le_ncard hsub hfin
        _ ≤ (A₂ ∩ Icc 1 N).ncard + 1 := ncard_insert_le _ _
  · refine ⟨A₁, hA₁_b3, hA₁_inf, hA₁_pos, ?_, fun N ↦ by rw [hA₁_inter N]; omega⟩
    intro x hx y hy z hz hxy hyz hsum
    exact hex ⟨z, hz, x, hx, y, hy, hxy, hyz, hsum⟩

/-- **Lemma 2(a) (Joint Asymmetric `(2, 1)` Harmonic Budget on Clean $B_3$ Prefixes):** -/
private lemma b3_joint_harmonic_budget {A' : Set ℕ}
    (hA' : NtupleCondition A' 3)
    (hpos : ∀ x ∈ A', 1 ≤ x)
    (hnosum : ∀ x ∈ A', ∀ y ∈ A', ∀ z ∈ A', x < y → y < z → x + y ≠ z)
    {R : ℕ} (hR : 1 ≤ R) (b : ℕ → ℕ)
    (hb_mem : ∀ r ∈ Finset.Icc 1 R, b r ∈ A')
    (hb_mono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ < r₂ → r₂ ≤ R → b r₁ < b r₂) :
    let Tri := ((Finset.Icc 1 R ×ˢ Finset.Icc 1 R) ×ˢ Finset.Icc 1 R).filter
      (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1 < t.1.2 ∧ t.1.2 < t.2)
    (∑ t ∈ Tri,
      (1 / ((b t.2 - b t.1.2 + b t.1.1 : ℕ) : ℝ) +
        P_opt ((b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ)) +
        1 / ((b t.2 + b t.1.2 - b t.1.1 : ℕ) : ℝ))) ≤
      (1 + lam_opt) * Real.log (b R : ℝ) + 3 := by
  intro Tri
  have hbR_pos : 1 ≤ b R := hpos (b R) (hb_mem R (Finset.mem_Icc.2 ⟨hR, le_rfl⟩))
  have hb_le_R : ∀ r ∈ Finset.Icc 1 R, b r ≤ b R := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact le_rfl
    · exact (hb_mono r R hr.1 hlt le_rfl).le
  have hb_inj_triple : ∀ t₁ ∈ Tri, ∀ t₂ ∈ Tri,
      ([b t₁.1.1, b t₁.1.2, b t₁.2] : Multiset ℕ) = ([b t₂.1.1, b t₂.1.2, b t₂.2] : Multiset ℕ) →
      t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hmeq
    simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht₁ ht₂
    have h12_1 := hb_mono t₁.1.1 t₁.1.2 ht₁.1.1.1.1 ht₁.2.1 ht₁.1.1.2.2
    have h23_1 := hb_mono t₁.1.2 t₁.2 ht₁.1.1.2.1 ht₁.2.2 ht₁.1.2.2
    have h12_2 := hb_mono t₂.1.1 t₂.1.2 ht₂.1.1.1.1 ht₂.2.1 ht₂.1.1.2.2
    have h23_2 := hb_mono t₂.1.2 t₂.2 ht₂.1.1.2.1 ht₂.2.2 ht₂.1.2.2
    have ⟨eu, ev, ew⟩ := triple_list_multiset_eq_strict h12_1 h23_1 h12_2 h23_2 hmeq
    have hi : t₁.1.1 = t₂.1.1 := by
      rcases lt_trichotomy t₁.1.1 t₂.1.1 with h | h | h
      · exact absurd (hb_mono _ _ ht₁.1.1.1.1 h ht₂.1.1.1.2) (by omega)
      · exact h
      · exact absurd (hb_mono _ _ ht₂.1.1.1.1 h ht₁.1.1.1.2) (by omega)
    have hj : t₁.1.2 = t₂.1.2 := by
      rcases lt_trichotomy t₁.1.2 t₂.1.2 with h | h | h
      · exact absurd (hb_mono _ _ ht₁.1.1.2.1 h ht₂.1.1.2.2) (by omega)
      · exact h
      · exact absurd (hb_mono _ _ ht₂.1.1.2.1 h ht₁.1.1.2.2) (by omega)
    have hk : t₁.2 = t₂.2 := by
      rcases lt_trichotomy t₁.2 t₂.2 with h | h | h
      · exact absurd (hb_mono _ _ ht₁.1.2.1 h ht₂.1.2.2) (by omega)
      · exact h
      · exact absurd (hb_mono _ _ ht₂.1.2.1 h ht₁.1.2.2) (by omega)
    rcases t₁ with ⟨⟨i₁, j₁⟩, k₁⟩
    rcases t₂ with ⟨⟨i₂, j₂⟩, k₂⟩
    dsimp only at hi hj hk
    subst hi hj hk; rfl
  let Tri_neg := Tri.filter (fun t : (ℕ × ℕ) × ℕ ↦ b t.1.1 + b t.1.2 < b t.2)
  have hP_split : ∀ t ∈ Tri,
      P_opt ((b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ)) =
        (if b t.2 < b t.1.1 + b t.1.2 then 1 / ((b t.1.1 + b t.1.2 - b t.2 : ℕ) : ℝ) else 0) +
        (if b t.1.1 + b t.1.2 < b t.2 then
          lam_opt * (1 / ((b t.2 - (b t.1.1 + b t.1.2) : ℕ) : ℝ)) else 0) := by
    intro t ht
    simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht
    have hbi := hb_mem t.1.1 ht.1.1.1
    have hbj := hb_mem t.1.2 ht.1.1.2
    have hbk := hb_mem t.2 ht.1.2
    have h12 := hb_mono t.1.1 t.1.2 (Finset.mem_Icc.1 ht.1.1.1).1 ht.2.1 (Finset.mem_Icc.1 ht.1.1.2).2
    have h23 := hb_mono t.1.2 t.2 (Finset.mem_Icc.1 ht.1.1.2).1 ht.2.2 (Finset.mem_Icc.1 ht.1.2).2
    have hne := hnosum (b t.1.1) hbi (b t.1.2) hbj (b t.2) hbk h12 h23
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot1 : ¬ (b t.2 < b t.1.1 + b t.1.2) := by omega
      have hneg_r : (b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ) < 0 := by
        have : ((b t.1.1 + b t.1.2 : ℕ) : ℝ) < (b t.2 : ℝ) := by exact_mod_cast hlt
        push_cast at this; linarith
      have hnot_pos : ¬ (0 < (b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ)) := by linarith
      unfold P_opt
      simp only [hnot_pos, hneg_r, hnot1, hlt, ↓reduceIte, zero_add]
      have hcast : -((b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ)) =
          ((b t.2 - (b t.1.1 + b t.1.2) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hlt.le, Nat.cast_add]; ring
      rw [hcast, mul_one_div]
    · have hnot2 : ¬ (b t.1.1 + b t.1.2 < b t.2) := by omega
      have hpos_r : 0 < (b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ) := by
        have : (b t.2 : ℝ) < ((b t.1.1 + b t.1.2 : ℕ) : ℝ) := by exact_mod_cast hgt
        push_cast at this; linarith
      unfold P_opt
      simp only [hpos_r, hgt, hnot2, ↓reduceIte, add_zero]
      have hcast : (b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ) =
          ((b t.1.1 + b t.1.2 - b t.2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hgt.le, Nat.cast_add]
      rw [hcast]
  let PosDom := ((Finset.range 3) ×ˢ Tri).filter
    (fun p : ℕ × ((ℕ × ℕ) × ℕ) ↦ p.1 = 0 ∨ p.1 = 2 ∨ (p.1 = 1 ∧ b p.2.2 < b p.2.1.1 + b p.2.1.2))
  let posVal : ℕ × ((ℕ × ℕ) × ℕ) → ℕ := fun p ↦
    if p.1 = 0 then b p.2.2 - b p.2.1.2 + b p.2.1.1
    else if p.1 = 1 then b p.2.1.1 + b p.2.1.2 - b p.2.2
    else b p.2.2 + b p.2.1.2 - b p.2.1.1
  have hpos_range : ∀ p ∈ PosDom, posVal p ∈ Finset.Icc 1 (2 * b R) := by
    intro p hp
    simp only [PosDom, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have ht := hp.1.2
    simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht
    have hbi_le := hb_le_R p.2.1.1 ht.1.1.1
    have hbj_le := hb_le_R p.2.1.2 ht.1.1.2
    have hbk_le := hb_le_R p.2.2 ht.1.2
    have hbi_pos := hpos _ (hb_mem _ ht.1.1.1)
    have h12 := hb_mono _ _ (Finset.mem_Icc.1 ht.1.1.1).1 ht.2.1 (Finset.mem_Icc.1 ht.1.1.2).2
    have h23 := hb_mono _ _ (Finset.mem_Icc.1 ht.1.1.2).1 ht.2.2 (Finset.mem_Icc.1 ht.1.2).2
    rw [Finset.mem_Icc]
    dsimp only [posVal]
    rcases hp.2 with h0 | h2 | ⟨h1, hgt⟩
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h2, Nat.reduceEqDiff, ↓reduceIte]; omega
    · simp only [h1, Nat.reduceEqDiff, ↓reduceIte]; omega
  have hpos_inj : Set.InjOn posVal (PosDom : Set (ℕ × ((ℕ × ℕ) × ℕ))) := by
    intro p₁ hp₁ p₂ hp₂ heq_val
    have hp₁' : p₁ ∈ PosDom := hp₁
    have hp₂' : p₂ ∈ PosDom := hp₂
    simp only [PosDom, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁' hp₂'
    let mkPQ : ℕ × ((ℕ × ℕ) × ℕ) → Multiset ℕ × Multiset ℕ := fun p ↦
      if p.1 = 0 then (([b p.2.1.1, b p.2.2] : List ℕ), ([b p.2.1.2] : List ℕ))
      else if p.1 = 1 then (([b p.2.1.1, b p.2.1.2] : List ℕ), ([b p.2.2] : List ℕ))
      else (([b p.2.1.2, b p.2.2] : List ℕ), ([b p.2.1.1] : List ℕ))
    have hPQ_props : ∀ p ∈ PosDom,
        (∀ x ∈ (mkPQ p).1, x ∈ A') ∧ (∀ y ∈ (mkPQ p).2, y ∈ A') ∧
        (mkPQ p).1.card = 2 ∧ (mkPQ p).2.card = 1 ∧
        Disjoint (mkPQ p).1 (mkPQ p).2 ∧
        ((mkPQ p).1.sum : ℤ) - ((mkPQ p).2.sum : ℤ) = (posVal p : ℤ) ∧
        (mkPQ p).1 + (mkPQ p).2 = ([b p.2.1.1, b p.2.1.2, b p.2.2] : Multiset ℕ) := by
      intro p hp
      simp only [PosDom, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have ht := hp.1.2
      simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht
      have hbi := hb_mem _ ht.1.1.1
      have hbj := hb_mem _ ht.1.1.2
      have hbk := hb_mem _ ht.1.2
      have h12 := hb_mono _ _ (Finset.mem_Icc.1 ht.1.1.1).1 ht.2.1 (Finset.mem_Icc.1 ht.1.1.2).2
      have h23 := hb_mono _ _ (Finset.mem_Icc.1 ht.1.1.2).1 ht.2.2 (Finset.mem_Icc.1 ht.1.2).2
      have hperms := multiset_add_three_perm (b p.2.1.1) (b p.2.1.2) (b p.2.2)
      dsimp only [mkPQ, posVal]
      rcases hp.2 with h0 | h2 | ⟨h1, hgt⟩
      · simp only [h0, ↓reduceIte]
        refine ⟨?_, ?_, rfl, rfl, ?_, ?_, hperms.1⟩
        · intro x hx
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro y hy
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact hbj
        · rw [Multiset.disjoint_left]; intro x hx1 hx2
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
          omega
        · simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil]; omega
      · simp only [h2, Nat.reduceEqDiff, ↓reduceIte]
        refine ⟨?_, ?_, rfl, rfl, ?_, ?_, hperms.2.1⟩
        · intro x hx
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro y hy
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact hbi
        · rw [Multiset.disjoint_left]; intro x hx1 hx2
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
          omega
        · simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil]; omega
      · simp only [h1, Nat.reduceEqDiff, ↓reduceIte]
        refine ⟨?_, ?_, rfl, rfl, ?_, ?_, hperms.2.2⟩
        · intro x hx
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro y hy
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact hbk
        · rw [Multiset.disjoint_left]; intro x hx1 hx2
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
          omega
        · simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil]; omega
    have pr1 := hPQ_props p₁ hp₁
    have pr2 := hPQ_props p₂ hp₂
    have hPQ_eq := erdos_41.variants.signed_multiset_diff_injective (p := 2) (q := 1) hA'
      pr1.1 pr1.2.1 pr2.1 pr2.2.1 pr1.2.2.1 pr1.2.2.2.1 pr2.2.2.1 pr2.2.2.2.1
      pr1.2.2.2.2.1 pr2.2.2.2.2.1
      (by rw [pr1.2.2.2.2.2.1, pr2.2.2.2.2.2.1, heq_val])
    have htri_eq : p₁.2 = p₂.2 := by
      apply hb_inj_triple p₁.2 hp₁'.1.2 p₂.2 hp₂'.1.2
      rw [← pr1.2.2.2.2.2.2, ← pr2.2.2.2.2.2.2, hPQ_eq.1, hPQ_eq.2]
    have ht := hp₁'.1.2
    simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht
    have h12 := hb_mono _ _ (Finset.mem_Icc.1 ht.1.1.1).1 ht.2.1 (Finset.mem_Icc.1 ht.1.1.2).2
    have h23 := hb_mono _ _ (Finset.mem_Icc.1 ht.1.1.2).1 ht.2.2 (Finset.mem_Icc.1 ht.1.2).2
    have hQ_sum := congr_arg Multiset.sum hPQ_eq.2
    dsimp only [mkPQ] at hQ_sum
    rw [← htri_eq] at hQ_sum
    have htag_eq : p₁.1 = p₂.1 := by
      have hr1 : p₁.1 = 0 ∨ p₁.1 = 1 ∨ p₁.1 = 2 := by omega
      have hr2 : p₂.1 = 0 ∨ p₂.1 = 1 ∨ p₂.1 = 2 := by omega
      rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2 <;>
        simp only [h1, h2, ↓reduceIte, Nat.reduceEqDiff, Multiset.sum_coe, List.sum_cons,
          List.sum_nil] at hQ_sum ⊢ <;>
        omega
    exact Prod.ext htag_eq htri_eq
  have hpos_sum_le :
      (∑ p ∈ PosDom, (1 / (posVal p : ℝ))) ≤ ∑ z ∈ Finset.Icc 1 (2 * b R), (1 / (z : ℝ)) := by
    rw [← Finset.sum_image (f := fun z : ℕ ↦ (1 / (z : ℝ))) hpos_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨p, hp, rfl⟩
    exact hpos_range p hp
  have hpos_sum_eq :
      (∑ t ∈ Tri, (1 / ((b t.2 - b t.1.2 + b t.1.1 : ℕ) : ℝ) +
        (if b t.2 < b t.1.1 + b t.1.2 then 1 / ((b t.1.1 + b t.1.2 - b t.2 : ℕ) : ℝ) else 0) +
        1 / ((b t.2 + b t.1.2 - b t.1.1 : ℕ) : ℝ))) =
      ∑ p ∈ PosDom, (1 / (posVal p : ℝ)) := by
    have hdom_split :
        (∑ p ∈ (Finset.range 3) ×ˢ Tri,
          if (p.1 = 0 ∨ p.1 = 2 ∨ (p.1 = 1 ∧ b p.2.2 < b p.2.1.1 + b p.2.1.2))
          then (1 / (posVal p : ℝ)) else 0) =
        ∑ p ∈ PosDom, (1 / (posVal p : ℝ)) := by
      rw [← Finset.sum_filter]
    rw [← hdom_split, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    have hr3 : Finset.range 3 = {0, 1, 2} := by decide
    rw [hr3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton, posVal, ↓reduceIte, true_or, false_or,
      true_and]
    ring
  let negVal : (ℕ × ℕ) × ℕ → ℕ := fun t ↦ b t.2 - (b t.1.1 + b t.1.2)
  have hneg_range : ∀ t ∈ Tri_neg, negVal t ∈ Finset.Icc 1 (b R) := by
    intro t ht
    simp only [Tri_neg, Tri, Finset.mem_filter, Finset.mem_product] at ht
    have hbk_le := hb_le_R t.2 ht.1.1.2
    rw [Finset.mem_Icc]; dsimp only [negVal]; omega
  have hneg_inj : Set.InjOn negVal (Tri_neg : Set ((ℕ × ℕ) × ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq_val
    have ht₁' : t₁ ∈ Tri_neg := ht₁
    have ht₂' : t₂ ∈ Tri_neg := ht₂
    simp only [Tri_neg, Finset.mem_filter] at ht₁' ht₂'
    have htri1 := ht₁'.1
    have htri2 := ht₂'.1
    simp only [Tri, Finset.mem_filter, Finset.mem_product] at htri1 htri2
    have h12_1 := hb_mono _ _ (Finset.mem_Icc.1 htri1.1.1.1).1 htri1.2.1 (Finset.mem_Icc.1 htri1.1.1.2).2
    have h23_1 := hb_mono _ _ (Finset.mem_Icc.1 htri1.1.1.2).1 htri1.2.2 (Finset.mem_Icc.1 htri1.1.2).2
    have h12_2 := hb_mono _ _ (Finset.mem_Icc.1 htri2.1.1.1).1 htri2.2.1 (Finset.mem_Icc.1 htri2.1.1.2).2
    have h23_2 := hb_mono _ _ (Finset.mem_Icc.1 htri2.1.1.2).1 htri2.2.2 (Finset.mem_Icc.1 htri2.1.2).2
    have hPQ_eq := erdos_41.variants.signed_multiset_diff_injective (p := 2) (q := 1) hA'
      (P := ([b t₁.1.1, b t₁.1.2] : List ℕ)) (Q := ([b t₁.2] : List ℕ))
      (P' := ([b t₂.1.1, b t₂.1.2] : List ℕ)) (Q' := ([b t₂.2] : List ℕ))
      (by intro x hx; simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl; exact hb_mem _ htri1.1.1.1; exact hb_mem _ htri1.1.1.2)
      (by intro y hy; simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact hb_mem _ htri1.1.2)
      (by intro x hx; simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl; exact hb_mem _ htri2.1.1.1; exact hb_mem _ htri2.1.1.2)
      (by intro y hy; simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact hb_mem _ htri2.1.2)
      rfl rfl rfl rfl
      (by rw [Multiset.disjoint_left]; intro x hx1 hx2
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; omega)
      (by rw [Multiset.disjoint_left]; intro x hx1 hx2
          simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; omega)
      (by dsimp only [negVal] at heq_val
          simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil]; omega)
    apply hb_inj_triple t₁ ht₁'.1 t₂ ht₂'.1
    have hsum1 : ([b t₁.1.1, b t₁.1.2] : Multiset ℕ) + ([b t₁.2] : Multiset ℕ) =
        ([b t₁.1.1, b t₁.1.2, b t₁.2] : Multiset ℕ) := rfl
    have hsum2 : ([b t₂.1.1, b t₂.1.2] : Multiset ℕ) + ([b t₂.2] : Multiset ℕ) =
        ([b t₂.1.1, b t₂.1.2, b t₂.2] : Multiset ℕ) := rfl
    rw [← hsum1, ← hsum2, hPQ_eq.1, hPQ_eq.2]
  have hneg_sum_le :
      (∑ t ∈ Tri, if b t.1.1 + b t.1.2 < b t.2 then
          lam_opt * (1 / ((b t.2 - (b t.1.1 + b t.1.2) : ℕ) : ℝ)) else 0) ≤
        lam_opt * ∑ z ∈ Finset.Icc 1 (b R), (1 / (z : ℝ)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold lam_opt; norm_num)
    change (∑ t ∈ Tri_neg, (1 / (negVal t : ℝ))) ≤ ∑ z ∈ Finset.Icc 1 (b R), (1 / (z : ℝ))
    rw [← Finset.sum_image (f := fun z : ℕ ↦ (1 / (z : ℝ))) hneg_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨t, ht, rfl⟩
    exact hneg_range t ht
  have htotal_eq :
      (∑ t ∈ Tri,
        (1 / ((b t.2 - b t.1.2 + b t.1.1 : ℕ) : ℝ) +
          P_opt ((b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ)) +
          1 / ((b t.2 + b t.1.2 - b t.1.1 : ℕ) : ℝ))) =
      (∑ p ∈ PosDom, (1 / (posVal p : ℝ))) +
        (∑ t ∈ Tri, if b t.1.1 + b t.1.2 < b t.2 then
          lam_opt * (1 / ((b t.2 - (b t.1.1 + b t.1.2) : ℕ) : ℝ)) else 0) := by
    rw [← hpos_sum_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t ht ↦ ?_)
    rw [hP_split t ht]; ring
  rw [htotal_eq]
  have hh1 := harmonic_le_log_add_one (by omega : 1 ≤ 2 * b R)
  have hh2 := harmonic_le_log_add_one hbR_pos
  have hlog2 : Real.log ((2 * b R : ℕ) : ℝ) ≤ Real.log (b R : ℝ) + 1 := by
    have hbR_r : (0 : ℝ) < (b R : ℝ) := by exact_mod_cast hbR_pos
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hbR_r.ne']
    have := log_le_sub_one (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlam_range : (0 : ℝ) ≤ lam_opt ∧ lam_opt ≤ 1 := by
    unfold lam_opt; constructor <;> norm_num
  have hlog_nonneg : 0 ≤ Real.log (b R : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hbR_pos)
  nlinarith

/-! ### Finite-$B_3$ Counting Upper Bound (`IsBoundedUnder (· ≤ ·) atTop`) -/

private lemma b3_density_le_six {A : Set ℕ} (hA : NtupleCondition A 3) {N : ℕ} (hN : 1 ≤ N) :
    ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) ≤ 6 := by
  rw [ncard_inter_Icc_eq_filter_card]
  let S := (Finset.Icc 1 N).filter (· ∈ A)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  rw [div_le_iff₀ hrpow_pos]
  by_cases hSc : S.card ≤ 3
  · have h1 : (S.card : ℝ) ≤ 3 := by exact_mod_cast hSc
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    linarith
  · push Not at hSc
    let T := S.powersetCard 3
    let sumFn : Finset ℕ → ℕ := fun U ↦ U.val.sum
    have hsum_range : ∀ U ∈ T, sumFn U ∈ Finset.Icc 1 (3 * N) := by
      intro U hU
      rcases Finset.mem_powersetCard.1 hU with ⟨hUS, hUc⟩
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
      have hx₀1 : 1 ≤ x₀ := (Finset.mem_Icc.1 (Finset.mem_filter.1 (hUS hx₀)).1).1
      have hsum_eq_fs : sumFn U = ∑ x ∈ U, x := by
        dsimp only [sumFn]; rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
      have hlo : 1 ≤ sumFn U := by
        rw [hsum_eq_fs]
        exact hx₀1.trans (Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hx₀)
      have hhi : sumFn U ≤ 3 * N := by
        rw [hsum_eq_fs]
        calc (∑ x ∈ U, x) ≤ ∑ _x ∈ U, N := Finset.sum_le_sum (fun x hx ↦
              (Finset.mem_Icc.1 (Finset.mem_filter.1 (hUS hx)).1).2)
          _ = U.card * N := by simp
          _ = 3 * N := by rw [hUc]
      exact Finset.mem_Icc.2 ⟨hlo, hhi⟩
    have hsum_inj : Set.InjOn sumFn (T : Set (Finset ℕ)) := by
      intro U hU V hV hsum_eq
      rcases Finset.mem_powersetCard.1 hU with ⟨hUS, hUc⟩
      rcases Finset.mem_powersetCard.1 hV with ⟨hVS, hVc⟩
      have hm_eq := hA U.val V.val
        (fun x hx ↦ (Finset.mem_filter.1 (hUS hx)).2)
        (fun y hy ↦ (Finset.mem_filter.1 (hVS hy)).2)
        (by simpa using hUc) (by simpa using hVc) hsum_eq
      exact Finset.val_inj.1 hm_eq
    have hchoose_le : Nat.choose S.card 3 ≤ 3 * N := by
      have hc1 : T.card = Nat.choose S.card 3 := Finset.card_powersetCard 3 S
      rw [← hc1, ← Finset.card_image_of_injOn hsum_inj]
      calc (T.image sumFn).card ≤ (Finset.Icc 1 (3 * N)).card :=
            Finset.card_le_card (fun z hz ↦ by
              rcases Finset.mem_image.1 hz with ⟨U, hU, rfl⟩; exact hsum_range U hU)
        _ = 3 * N := by rw [Nat.card_Icc]; omega
    have hdesc : (S.card - 3) ^ 3 ≤ 6 * Nat.choose S.card 3 := by
      calc (S.card - 3) ^ 3
          = (S.card - 3) * (S.card - 3) * (S.card - 3) := by ring
        _ ≤ S.card * (S.card - 1) * (S.card - 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = Nat.descFactorial S.card 3 := by
            simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
            ring
        _ = 6 * Nat.choose S.card 3 := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
    have hcube_le : (((S.card - 3 : ℕ) : ℝ)) ^ 3 ≤ (3 * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
      have h1 : (S.card - 3) ^ 3 ≤ 18 * N := hdesc.trans (by omega)
      have h2 : (((S.card - 3 : ℕ) : ℝ)) ^ 3 ≤ 18 * (N : ℝ) := by exact_mod_cast h1
      have h3 : (3 * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 27 * (N : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul hN_pos.le]
        norm_num
      linarith
    have hbase_le : ((S.card - 3 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 3 : ℝ) := by
      by_contra hgt
      push Not at hgt
      have : (3 * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (((S.card - 3 : ℕ) : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      linarith
    have hsub_cast : ((S.card - 3 : ℕ) : ℝ) = (S.card : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ S.card)]; norm_num
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    linarith

/-! ### Top-Level O(1) Shell Error Constants & Discrete Shell Transfer Lemmas -/

private noncomputable def c2_val : ℝ := 144 / 125

private lemma c2_val_pos : 0 < c2_val := by unfold c2_val; norm_num

private noncomputable def kappa_min : ℝ :=
  c2_val ^ 3 * (((500000000000021 / 500000000000000 - 1 : ℚ) : ℝ))

private lemma kappa_min_pos : 0 < kappa_min := by
  unfold kappa_min c2_val; push_cast; norm_num

private lemma kappa_min_le_one : kappa_min ≤ 1 := by
  unfold kappa_min c2_val; push_cast; norm_num

private noncomputable def kShellErr (p : ℚ × ℚ) : ℝ :=
  let d_s : ℝ := ((avgCube p.1 p.2 - 1 : ℚ) : ℝ)
  let α_s : ℝ := H_opt d_s
  let β_s : ℝ := -H_opt_deriv d_s
  2 * (α_s + d_s * β_s) + 2 * β_s + 64 * β_s * (p.2 : ℝ) ^ 5 +
    512 * β_s * (((p.2 - p.1 : ℚ) : ℝ)) * (d_s + 1)

private noncomputable def C_K_const : ℝ :=
  c2_val ^ 3 * (1 - 1 / 10000 : ℝ) * (kShells.map kShellErr).sum

private noncomputable def jBoxErr (pt pu : ℚ × ℚ) : ℝ :=
  let e : ℝ := ((avgCube pt.1 pt.2 + 1 - avgCube pu.1 pu.2 : ℚ) : ℝ)
  let dt : ℝ := ((pt.2 - pt.1 : ℚ) : ℝ)
  let du : ℝ := ((pu.2 - pu.1 : ℚ) : ℝ)
  (2 / e) * (2 * (dt + du + 1)) +
    (1 / e ^ 2) * (2 * (dt + du + 1) + 2 * (512 : ℝ) ^ 4 +
      64 * du * (pt.2 : ℝ) ^ 5 + 512 * dt * du * ((avgCube pt.1 pt.2 : ℚ) : ℝ) +
      4 * dt + 2 + 2000 * dt * du * ((avgCube pu.1 pu.2 : ℚ) : ℝ))

private noncomputable def C_J_const : ℝ :=
  c2_val ^ 3 *
    (jTShells.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxErr pt pu)).sum)).sum

set_option maxHeartbeats 800000 in
/-- **Part A (Discrete-to-Shell Transfer for `K`):** -/
private lemma k_sum_lower_bound {A' : Set ℕ}
    (hA'_nosum : ∀ x ∈ A', ∀ y ∈ A', ∀ z ∈ A', x < y → y < z → x + y ≠ z)
    {Y₀ Y₁ R : ℕ} (hY₀ : 2 ≤ Y₀) (hY₁_2048 : 2048 ≤ Y₁) (hY₁_Y0 : Y₀ + 2 ≤ Y₁)
    (hR : 2048000 * (Y₁ + 4) ≤ R)
    (hdisc_err : ∀ {j : ℕ}, Y₁ ≤ j →
      (((Y₀ + 1 : ℕ) : ℝ) / (kappa_min ^ (1 / 3 : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ))) ≤ 1 / 10000)
    (b : ℕ → ℕ)
    (hb_mem : ∀ r ∈ Finset.Icc 1 R, b r ∈ A')
    (hb_pos : ∀ r ∈ Finset.Icc 1 R, 1 ≤ b r)
    (hb_mono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ < r₂ → r₂ ≤ R → b r₁ < b r₂)
    (hb_diff_ge : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ R → r₂ - r₁ ≤ b r₂ - b r₁)
    (hb_upper : ∀ r : ℕ, Y₀ ≤ r → r ≤ R → (b r : ℝ) ≤ ((r : ℝ) / c2_val) ^ 3)
    (hc2b_upper : ∀ r : ℕ, Y₀ ≤ r → r ≤ R → c2_val ^ 3 * (b r : ℝ) ≤ (r : ℝ) ^ 3) :
    c2_val ^ 3 * (1 - 1 / 10000 : ℝ) * K_shell_val *
        (∑ j ∈ Finset.Icc Y₁ ((R / 512) / 2000), (1 / (j : ℝ))) - C_K_const ≤
      ∑ j ∈ Finset.Icc Y₁ (R / 512), ∑ k ∈ Finset.Ioc j (512 * j),
        ∑ i ∈ Finset.Icc Y₀ (j - 2),
          (1 / ((b k - b j + b i : ℕ) : ℝ) +
            P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ))) := by
  have hc₂_pos := c2_val_pos
  let M : ℕ := R / 512
  let M_u : ℕ := M / 2000
  have hY₁_le_Mu : Y₁ ≤ M_u := by dsimp only [M_u, M]; omega
  have hMu_le_M : M_u ≤ M := Nat.div_le_self M 2000
  have h512M_le_R : 512 * M ≤ R := Nat.mul_div_le R 512
  let D_jk : ℕ → ℕ → ℝ := fun j k ↦ c2_val ^ 3 * ((b k : ℝ) - (b j : ℝ)) / (j : ℝ) ^ 3
  have hA1 : ∀ j ∈ Finset.Icc Y₁ M, ∀ p ∈ kShells,
      ∀ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
      (c2_val ^ 3 * (1 - 1 / 10000 : ℝ)) * (H_opt (D_jk j k) / (j : ℝ) ^ 2) ≤
        ∑ i ∈ Finset.Icc Y₀ (j - 2),
          (1 / ((b k - b j + b i : ℕ) : ℝ) +
            P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ))) := by
    intro j hj p hp k hk
    have hj_I := Finset.mem_Icc.1 hj
    have hp_v := kShells_valid p hp
    have hk_I := Finset.mem_Ioc.1 hk
    have hp1_gt1 : (1 : ℝ) < (p.1 : ℝ) := by
      have : (1 : ℚ) < p.1 := lt_of_lt_of_le (by norm_num) hp_v.1
      exact_mod_cast this
    have hp2_pos : (0 : ℝ) < (p.2 : ℝ) :=
      zero_lt_one.trans (hp1_gt1.trans (by exact_mod_cast hp_v.2.1))
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hjk_lt_r : (p.1 : ℝ) * (j : ℝ) < (k : ℝ) := (Nat.floor_lt (by positivity)).1 hk_I.1
    have hjk : j < k := by exact_mod_cast (by nlinarith : (j : ℝ) < (k : ℝ))
    have hk_le_512j : k ≤ 512 * j := by
      have h1 : (k : ℝ) ≤ (p.2 : ℝ) * (j : ℝ) := (Nat.le_floor_iff (by positivity)).1 hk_I.2
      have h2 : (p.2 : ℝ) ≤ 512 := by exact_mod_cast hp_v.2.2
      exact_mod_cast (h1.trans (mul_le_mul_of_nonneg_right h2 hj_pos.le))
    have hk_le_R : k ≤ R := hk_le_512j.trans (by omega)
    have hbj_lt_bk : b j < b k := hb_mono j k (by omega) hjk hk_le_R
    set d : ℝ := (b k : ℝ) - (b j : ℝ)
    have hd_pos : 0 < d := by dsimp only [d]; exact sub_pos.2 (by exact_mod_cast hbj_lt_bk)
    have hD_pos : 0 < D_jk j k := by dsimp only [D_jk]; positivity
    have hD_lo : kappa_min / (j : ℝ) ^ 2 ≤ D_jk j k := by
      have hdiff_nat := hb_diff_ge j k (by omega) hjk.le hk_le_R
      have hdiff_r : (k : ℝ) - (j : ℝ) ≤ d := by
        dsimp only [d]
        have : ((k - j : ℕ) : ℝ) ≤ ((b k - b j : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
        rw [Nat.cast_sub hjk.le, Nat.cast_sub hbj_lt_bk.le] at this
        exact this
      have hp1_ge : ((500000000000021 / 500000000000000 : ℚ) : ℝ) ≤ (p.1 : ℝ) := by
        exact_mod_cast hp_v.1
      have hkj_ge : (((500000000000021 / 500000000000000 - 1 : ℚ) : ℝ)) * (j : ℝ) ≤
          (k : ℝ) - (j : ℝ) := by
        push_cast at hp1_ge ⊢; nlinarith
      dsimp only [D_jk]
      unfold kappa_min
      calc (c2_val ^ 3 * (((500000000000021 / 500000000000000 - 1 : ℚ) : ℝ))) / (j : ℝ) ^ 2
          = (c2_val ^ 3 * ((((500000000000021 / 500000000000000 - 1 : ℚ) : ℝ)) * (j : ℝ))) /
              (j : ℝ) ^ 3 := by field_simp
        _ ≤ (c2_val ^ 3 * d) / (j : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hkj_ge.trans hdiff_r) (pow_nonneg hc₂_pos.le 3))
              (by positivity)
    have hpw : ∀ i ∈ Finset.Icc Y₀ (j - 2),
        (c2_val ^ 3 / (j : ℝ) ^ 3) *
            ((1 / D_jk j k) * f_opt (((i : ℝ) / (j : ℝ)) / (D_jk j k) ^ (1 / 3 : ℝ))) ≤
          1 / ((b k - b j + b i : ℕ) : ℝ) +
            P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ)) := by
      intro i hi
      have hi_I := Finset.mem_Icc.1 hi
      have hij : i < j := by omega
      have hbi_pos : (0 : ℝ) < (b i : ℝ) := by
        exact_mod_cast (hb_pos i (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      have hu_pos : 0 < (i : ℝ) / c2_val := div_pos (by exact_mod_cast (by omega : 0 < i)) hc₂_pos
      have hbi_le := hb_upper i hi_I.1 (by omega)
      have hne_d : (b i : ℝ) ≠ d := by
        intro heq
        have hnat : b i + b j = b k := by
          dsimp only [d] at heq
          have : (b i : ℝ) + (b j : ℝ) = (b k : ℝ) := by linarith
          exact_mod_cast this
        exact hA'_nosum (b i) (hb_mem i (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
          (b j) (hb_mem j (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
          (b k) (hb_mem k (Finset.mem_Icc.2 ⟨by omega, hk_le_R⟩))
          (hb_mono i j (by omega) hij (by omega)) hbj_lt_bk hnat
      have hsp := scalar_penalty_lower hd_pos hbi_pos hu_pos hbi_le hne_d
      have hcast1 : ((b k - b j + b i : ℕ) : ℝ) = d + (b i : ℝ) := by
        dsimp only [d]; rw [Nat.cast_add, Nat.cast_sub hbj_lt_bk.le]
      have hcast2 : (b i : ℝ) + (b j : ℝ) - (b k : ℝ) = (b i : ℝ) - d := by
        dsimp only [d]; ring
      have hD_inv : (c2_val ^ 3 / (j : ℝ) ^ 3) * (1 / D_jk j k) = 1 / d := by
        dsimp only [D_jk, d]
        have hc_ne := (pow_pos hc₂_pos 3).ne'
        have hj_ne := hj_pos.ne'
        have hd_ne : (b k : ℝ) - (b j : ℝ) ≠ 0 := by dsimp only [d] at hd_pos; exact hd_pos.ne'
        field_simp
      have hD_arg : ((i : ℝ) / (j : ℝ)) / (D_jk j k) ^ (1 / 3 : ℝ) =
          ((i : ℝ) / c2_val) / d ^ (1 / 3 : ℝ) := by
        have hrp : (D_jk j k) ^ (1 / 3 : ℝ) = (c2_val / (j : ℝ)) * d ^ (1 / 3 : ℝ) := by
          dsimp only [D_jk]
          have hrew : c2_val ^ 3 * d / (j : ℝ) ^ 3 = ((c2_val / (j : ℝ)) ^ 3) * d := by field_simp
          rw [hrew, Real.mul_rpow (by positivity) hd_pos.le,
            ← Real.rpow_natCast (c2_val / (j : ℝ)) 3, ← Real.rpow_mul (by positivity),
            show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
        rw [hrp]
        have hc_ne := hc₂_pos.ne'
        have hj_ne := hj_pos.ne'
        have hd13_ne := (Real.rpow_pos_of_pos hd_pos (1 / 3 : ℝ)).ne'
        field_simp
      rw [hcast1, hcast2, ← mul_assoc, hD_inv, hD_arg]
      exact hsp
    have hdisc := discrete_sum_ge_H_opt (Y := Y₀) (j := j) (by omega)
      (hY₁_Y0.trans hj_I.1) hD_pos kappa_min_pos kappa_min_le_one hD_lo
    have herr_le := hdisc_err hj_I.1
    have hH_nonneg : 0 ≤ H_opt (D_jk j k) := by
      unfold H_opt
      exact mul_nonneg (Real.rpow_nonneg hD_pos.le _)
        (F_opt_nonneg (Real.rpow_nonneg hD_pos.le _))
    have h1 : (1 - 1 / 10000 : ℝ) * H_opt (D_jk j k) ≤
        (1 / (j : ℝ)) * ∑ i ∈ Finset.Icc Y₀ (j - 2),
          (1 / D_jk j k) * f_opt (((i : ℝ) / (j : ℝ)) / (D_jk j k) ^ (1 / 3 : ℝ)) :=
      (mul_le_mul_of_nonneg_right (by linarith) hH_nonneg).trans hdisc
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c2_val ^ 3 / (j : ℝ) ^ 2 by positivity)
    calc (c2_val ^ 3 * (1 - 1 / 10000 : ℝ)) * (H_opt (D_jk j k) / (j : ℝ) ^ 2)
        = (c2_val ^ 3 / (j : ℝ) ^ 2) * ((1 - 1 / 10000 : ℝ) * H_opt (D_jk j k)) := by ring
      _ ≤ (c2_val ^ 3 / (j : ℝ) ^ 2) * ((1 / (j : ℝ)) * ∑ i ∈ Finset.Icc Y₀ (j - 2),
            (1 / D_jk j k) * f_opt (((i : ℝ) / (j : ℝ)) / (D_jk j k) ^ (1 / 3 : ℝ))) := h2
      _ = ∑ i ∈ Finset.Icc Y₀ (j - 2),
            (c2_val ^ 3 / (j : ℝ) ^ 3) *
              ((1 / D_jk j k) * f_opt (((i : ℝ) / (j : ℝ)) / (D_jk j k) ^ (1 / 3 : ℝ))) := by
          rw [← mul_assoc, show (c2_val ^ 3 / (j : ℝ) ^ 2) * (1 / (j : ℝ)) =
            c2_val ^ 3 / (j : ℝ) ^ 3 by field_simp, Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.Icc Y₀ (j - 2),
            (1 / ((b k - b j + b i : ℕ) : ℝ) +
              P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ))) := Finset.sum_le_sum hpw
  have hA2 : ∀ p ∈ kShells,
      kTerm p * (∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ))) - kShellErr p ≤
        ∑ j ∈ Finset.Icc Y₁ M,
          ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
            (H_opt (D_jk j k) / (j : ℝ) ^ 2) := by
    intro p hp
    have hp_v := kShells_valid p hp
    have hp1_gt1 : (1 : ℚ) < p.1 := lt_of_lt_of_le (by norm_num) hp_v.1
    have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (zero_lt_one.trans hp1_gt1)
    have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (hp1_gt1.trans hp_v.2.1))
    set dt : ℝ := ((p.2 - p.1 : ℚ) : ℝ)
    have hdt_pos : 0 < dt := by dsimp only [dt]; exact_mod_cast (sub_pos.2 hp_v.2.1)
    set d_s : ℝ := ((avgCube p.1 p.2 - 1 : ℚ) : ℝ)
    have hd_s_pos : 0 < d_s := by
      dsimp only [d_s]
      have hp2_1 : (1 : ℚ) < p.2 := hp1_gt1.trans hp_v.2.1
      have havg_gt1 : (1 : ℚ) < avgCube p.1 p.2 := by
        unfold avgCube
        have h1 : 1 < p.1 ^ 3 := by
          simpa using pow_lt_pow_left₀ hp1_gt1 zero_le_one (by norm_num : 3 ≠ 0)
        have h2 : 1 < p.2 ^ 3 := by
          simpa using pow_lt_pow_left₀ hp2_1 zero_le_one (by norm_num : 3 ≠ 0)
        have hp1_sq : 1 < p.1 ^ 2 := by nlinarith
        have hp2_sq : 1 < p.2 ^ 2 := by nlinarith
        have h3 : 1 < p.1 ^ 2 * p.2 := by nlinarith
        have h4 : 1 < p.1 * p.2 ^ 2 := by nlinarith
        linarith
      exact_mod_cast (sub_pos.2 havg_gt1)
    set α_s : ℝ := H_opt d_s
    set β_s : ℝ := -H_opt_deriv d_s
    have hα_pos : 0 < α_s := by
      dsimp only [α_s]; unfold H_opt
      exact mul_pos (Real.rpow_pos_of_pos hd_s_pos _)
        (F_opt_pos (Real.rpow_pos_of_pos hd_s_pos _))
    have hβ_pos : 0 < β_s := neg_pos.2 (H_opt_deriv_neg hd_s_pos)
    have htan_sum :
        (∑ j ∈ Finset.Icc Y₁ M,
          (((α_s + d_s * β_s) *
              (((Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊).card : ℝ) /
                (j : ℝ) ^ 2)) +
            (β_s * (c2_val ^ 3 * (b j : ℝ)) *
              (((Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊).card : ℝ) /
                (j : ℝ) ^ 5)))) -
        (β_s * ∑ j ∈ Finset.Icc Y₁ M,
          ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
            ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) ≤
        ∑ j ∈ Finset.Icc Y₁ M,
          ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
            (H_opt (D_jk j k) / (j : ℝ) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      have hj_I := Finset.mem_Icc.1 hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      let Ik := Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊
      have hcard_sum :
          ((α_s + d_s * β_s) * ((Ik.card : ℝ) / (j : ℝ) ^ 2) +
            β_s * (c2_val ^ 3 * (b j : ℝ)) * ((Ik.card : ℝ) / (j : ℝ) ^ 5)) -
            β_s * (∑ k ∈ Ik, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) =
          ∑ k ∈ Ik, (((α_s + d_s * β_s) - β_s * D_jk j k) / (j : ℝ) ^ 2) := by
        dsimp only [D_jk]
        have hj_ne := hj_pos.ne'
        have h1 : ∀ k : ℕ, (((α_s + d_s * β_s) -
            β_s * (c2_val ^ 3 * ((b k : ℝ) - (b j : ℝ)) / (j : ℝ) ^ 3)) / (j : ℝ) ^ 2) =
            ((α_s + d_s * β_s) / (j : ℝ) ^ 2 +
              β_s * (c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 5) -
              β_s * ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5) := fun _ ↦ by
          field_simp; ring
        simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hcard_sum]
      refine Finset.sum_le_sum (fun k hk ↦ ?_)
      have hk_I := Finset.mem_Ioc.1 hk
      have hjk_lt_r : (p.1 : ℝ) * (j : ℝ) < (k : ℝ) := (Nat.floor_lt (by positivity)).1 hk_I.1
      have hp1_r : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp1_gt1
      have hjk : j < k := by exact_mod_cast (by nlinarith : (j : ℝ) < (k : ℝ))
      have hk_le_R : k ≤ R := by
        have h1 : (k : ℝ) ≤ (p.2 : ℝ) * (j : ℝ) := (Nat.le_floor_iff (by positivity)).1 hk_I.2
        have h2 : (p.2 : ℝ) ≤ 512 := by exact_mod_cast hp_v.2.2
        have h4 : k ≤ 512 * j := by
          exact_mod_cast (h1.trans (mul_le_mul_of_nonneg_right h2 hj_pos.le))
        omega
      have hbj_lt_bk : b j < b k := hb_mono j k (by omega) hjk hk_le_R
      have hD_pos : 0 < D_jk j k := by
        dsimp only [D_jk]
        have : (0 : ℝ) < (b k : ℝ) - (b j : ℝ) := sub_pos.2 (by exact_mod_cast hbj_lt_bk)
        positivity
      have htan := H_opt_tangent_le hd_s_pos hD_pos
      have hrew : (α_s + d_s * β_s) - β_s * D_jk j k =
          H_opt d_s + H_opt_deriv d_s * (D_jk j k - d_s) := by
        dsimp only [α_s, β_s]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right htan (sq_nonneg _)
    have hcard_ge : ∀ j ∈ Finset.Icc Y₁ M,
        dt * (j : ℝ) - 1 ≤
          ((Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊).card : ℝ) := by
      intro j _
      have hle_fl : ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ≤ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hp_v.2.1.le) (Nat.cast_nonneg j))
      rw [Nat.card_Ioc, Nat.cast_sub hle_fl]
      have h1 : (p.2 : ℝ) * (j : ℝ) - 1 < (⌊(p.2 : ℝ) * (j : ℝ)⌋₊ : ℝ) :=
        sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)
      have h2 : (⌊(p.1 : ℝ) * (j : ℝ)⌋₊ : ℝ) ≤ (p.1 : ℝ) * (j : ℝ) :=
        Nat.floor_le (mul_nonneg (by exact_mod_cast (zero_lt_one.trans hp1_gt1).le) (Nat.cast_nonneg j))
      have hdtj : dt * (j : ℝ) = (p.2 : ℝ) * (j : ℝ) - (p.1 : ℝ) * (j : ℝ) := by
        dsimp only [dt]; push_cast; ring
      linarith
    have hpos_part :
        (α_s + d_s * β_s) * dt * (∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ))) +
          β_s * dt * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) -
          (2 * (α_s + d_s * β_s) + 2 * β_s) ≤
        ∑ j ∈ Finset.Icc Y₁ M,
          (((α_s + d_s * β_s) *
              (((Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊).card : ℝ) /
                (j : ℝ) ^ 2)) +
            (β_s * (c2_val ^ 3 * (b j : ℝ)) *
              (((Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊).card : ℝ) /
                (j : ℝ) ^ 5))) := by
      have hbasel := sum_inv_sq_le_two Y₁ M
      have hterm : ∀ j ∈ Finset.Icc Y₁ M,
          (α_s + d_s * β_s) * dt * (1 / (j : ℝ)) +
            β_s * dt * ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4) -
            ((α_s + d_s * β_s) + β_s) * (1 / (j : ℝ) ^ 2) ≤
          ((α_s + d_s * β_s) *
              (((Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊).card : ℝ) /
                (j : ℝ) ^ 2)) +
            (β_s * (c2_val ^ 3 * (b j : ℝ)) *
              (((Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊).card : ℝ) /
                (j : ℝ) ^ 5)) := by
        intro j hj
        have hj_I := Finset.mem_Icc.1 hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have hj_ne := hj_pos.ne'
        have hcg := hcard_ge j hj
        have hbj_pos : (0 : ℝ) ≤ c2_val ^ 3 * (b j : ℝ) := by positivity
        have hbj_up : c2_val ^ 3 * (b j : ℝ) ≤ (j : ℝ) ^ 3 :=
          hc2b_upper j (by omega) (hj_I.2.trans (by omega))
        have h1 : (α_s + d_s * β_s) * ((dt * (j : ℝ) - 1) / (j : ℝ) ^ 2) ≤
            (α_s + d_s * β_s) *
              (((Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊).card : ℝ) /
                (j : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcg (sq_nonneg _)) (by positivity)
        have h2 : β_s * (c2_val ^ 3 * (b j : ℝ)) * ((dt * (j : ℝ) - 1) / (j : ℝ) ^ 5) ≤
            β_s * (c2_val ^ 3 * (b j : ℝ)) *
              (((Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊).card : ℝ) /
                (j : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcg (by positivity))
            (mul_nonneg hβ_pos.le hbj_pos)
        have h3 : (c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 5 ≤ 1 / (j : ℝ) ^ 2 := by
          calc (c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 5
              ≤ (j : ℝ) ^ 3 / (j : ℝ) ^ 5 := div_le_div_of_nonneg_right hbj_up (by positivity)
            _ = 1 / (j : ℝ) ^ 2 := by field_simp
        have hrew1 : (α_s + d_s * β_s) * ((dt * (j : ℝ) - 1) / (j : ℝ) ^ 2) =
            (α_s + d_s * β_s) * dt * (1 / (j : ℝ)) - (α_s + d_s * β_s) * (1 / (j : ℝ) ^ 2) := by
          field_simp
        have hrew2 : β_s * (c2_val ^ 3 * (b j : ℝ)) * ((dt * (j : ℝ) - 1) / (j : ℝ) ^ 5) =
            β_s * dt * ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4) -
              β_s * ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 5) := by
          field_simp
        have h3' : β_s * ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 5) ≤ β_s * (1 / (j : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hβ_pos.le
        linarith
      have hsum_t := Finset.sum_le_sum hterm
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_t ⊢
      have herr_mul : ((α_s + d_s * β_s) + β_s) * (∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ) ^ 2)) ≤
          2 * (α_s + d_s * β_s) + 2 * β_s := by
        have := mul_le_mul_of_nonneg_left hbasel (show 0 ≤ (α_s + d_s * β_s) + β_s by positivity)
        linarith
      linarith
    have hneg_part :
        (∑ j ∈ Finset.Icc Y₁ M,
          ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
            ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) ≤
        dt * (d_s + 1) * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
          64 * (p.2 : ℝ) ^ 5 + 512 * dt * (d_s + 1) := by
      have hk_in_range : ∀ j ∈ Finset.Icc Y₁ M,
          ∀ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
          k ∈ Finset.Ioc Y₁ R := by
        intro j hj k hk
        have hj_I := Finset.mem_Icc.1 hj
        have hk_I := Finset.mem_Ioc.1 hk
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have h1 : (p.1 : ℝ) * (j : ℝ) < (k : ℝ) := (Nat.floor_lt (by positivity)).1 hk_I.1
        have hp1_r : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp1_gt1
        have hjk : j < k := by exact_mod_cast (by nlinarith : (j : ℝ) < (k : ℝ))
        have h2 : (k : ℝ) ≤ (p.2 : ℝ) * (j : ℝ) := (Nat.le_floor_iff (by positivity)).1 hk_I.2
        have h3 : (p.2 : ℝ) ≤ 512 := by exact_mod_cast hp_v.2.2
        have hk512 : k ≤ 512 * j := by
          exact_mod_cast (h2.trans (mul_le_mul_of_nonneg_right h3 hj_pos.le))
        exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
      have hswap :
          (∑ j ∈ Finset.Icc Y₁ M,
            ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
              ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) =
          ∑ k ∈ Finset.Ioc Y₁ R,
            (c2_val ^ 3 * (b k : ℝ)) *
              (∑ j ∈ (Finset.Icc Y₁ M).filter
                (fun j : ℕ ↦ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊),
                (1 / (j : ℝ) ^ 5)) := by
        trans (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc Y₁ R,
          if k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊
          then (c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5 else 0)
        · refine Finset.sum_congr rfl (fun j hj ↦ ?_)
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 (fun k hk ↦ hk_in_range j hj k hk)]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ ↦ ?_)
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
      rw [hswap]
      have hterm_k : ∀ k ∈ Finset.Ioc Y₁ R,
          (c2_val ^ 3 * (b k : ℝ)) *
            (∑ j ∈ (Finset.Icc Y₁ M).filter
              (fun j : ℕ ↦ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊),
              (1 / (j : ℝ) ^ 5)) ≤
          dt * (d_s + 1) * ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4) +
            32 * (p.2 : ℝ) ^ 5 * (1 / (k : ℝ) ^ 2) := by
        intro k hk
        have hk_I := Finset.mem_Ioc.1 hk
        have hstep := sum_j_inv_pow5_for_k_le (M := M) hp1_gt1 hp_v.2.1 hp_v.2.2 hY₁_2048 hk_I.1
        have hbk_pos : 0 ≤ c2_val ^ 3 * (b k : ℝ) := by positivity
        have hbk_up : c2_val ^ 3 * (b k : ℝ) ≤ (k : ℝ) ^ 3 :=
          hc2b_upper k (by omega) hk_I.2
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hmul := mul_le_mul_of_nonneg_left hstep hbk_pos
        have halg_d : ((((p.2 - p.1) * avgCube p.1 p.2 : ℚ) : ℝ)) = dt * (d_s + 1) := by
          dsimp only [dt, d_s]; push_cast; ring
        have htail_k : (c2_val ^ 3 * (b k : ℝ)) * ((32 * (p.2 : ℝ) ^ 5) / (k : ℝ) ^ 5) ≤
            32 * (p.2 : ℝ) ^ 5 * (1 / (k : ℝ) ^ 2) := by
          have hp2_pos : 0 ≤ (p.2 : ℝ) := by
            exact_mod_cast (zero_lt_one.trans (hp1_gt1.trans hp_v.2.1)).le
          calc (c2_val ^ 3 * (b k : ℝ)) * ((32 * (p.2 : ℝ) ^ 5) / (k : ℝ) ^ 5)
              ≤ (k : ℝ) ^ 3 * ((32 * (p.2 : ℝ) ^ 5) / (k : ℝ) ^ 5) :=
                mul_le_mul_of_nonneg_right hbk_up (by positivity)
            _ = 32 * (p.2 : ℝ) ^ 5 * (1 / (k : ℝ) ^ 2) := by
                have hk_ne := hk_pos.ne'; field_simp
        rw [mul_add, halg_d] at hmul
        linarith [show (c2_val ^ 3 * (b k : ℝ)) * ((dt * (d_s + 1)) / (k : ℝ) ^ 4) =
          dt * (d_s + 1) * ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4) by ring]
      have hsum_k := Finset.sum_le_sum hterm_k
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_k
      have hbasel_k : (∑ k ∈ Finset.Ioc Y₁ R, (1 / (k : ℝ) ^ 2)) ≤ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega)
          (fun _ _ _ ↦ by positivity)).trans (sum_inv_sq_le_two Y₁ R)
      have hsplit_MR :
          (∑ k ∈ Finset.Ioc Y₁ R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4)) ≤
          (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) + 512 := by
        have hsub_u : Finset.Ioc Y₁ R ⊆ Finset.Icc Y₁ M ∪ Finset.Ioc M R := fun k hk ↦ by
          rw [Finset.mem_Ioc] at hk
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
        have hdisj_u : Disjoint (Finset.Icc Y₁ M) (Finset.Ioc M R) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega
        have htail_MR : (∑ k ∈ Finset.Ioc M R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4)) ≤ 512 := by
          have hM_pos : 1 ≤ M := le_trans (by omega : 1 ≤ Y₁) (hY₁_le_Mu.trans hMu_le_M)
          have hterm_t : ∀ k ∈ Finset.Ioc M R,
              ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4) ≤ 1 / (M : ℝ) := by
            intro k hk
            have hk_I := Finset.mem_Ioc.1 hk
            have hbk_up := hc2b_upper k (by omega) hk_I.2
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
            calc ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4)
                ≤ (k : ℝ) ^ 3 / (k : ℝ) ^ 4 := div_le_div_of_nonneg_right hbk_up (by positivity)
              _ = 1 / (k : ℝ) := by have hk_ne := hk_pos.ne'; field_simp
              _ ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hM_r (by exact_mod_cast hk_I.1.le)
          calc (∑ k ∈ Finset.Ioc M R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4))
              ≤ ∑ _k ∈ Finset.Ioc M R, (1 / (M : ℝ)) := Finset.sum_le_sum hterm_t
            _ = ((Finset.Ioc M R).card : ℝ) * (1 / (M : ℝ)) := by simp
            _ ≤ 512 := by
                rw [Nat.card_Ioc]
                have hRM : R - M ≤ 512 * M := by dsimp only [M]; omega
                have hRM_r : ((R - M : ℕ) : ℝ) ≤ 512 * (M : ℝ) := by exact_mod_cast hRM
                have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
                calc ((R - M : ℕ) : ℝ) * (1 / (M : ℝ))
                    ≤ (512 * (M : ℝ)) * (1 / (M : ℝ)) :=
                      mul_le_mul_of_nonneg_right hRM_r (by positivity)
                  _ = 512 := by field_simp
        calc (∑ k ∈ Finset.Ioc Y₁ R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4))
            ≤ ∑ k ∈ Finset.Icc Y₁ M ∪ Finset.Ioc M R,
                ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ ↦ by positivity)
          _ = (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
                (∑ k ∈ Finset.Ioc M R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4)) :=
              Finset.sum_union hdisj_u
          _ ≤ (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) + 512 := by linarith
      have hp2_pos : 0 ≤ (p.2 : ℝ) ^ 5 := by
        have : (0 : ℝ) ≤ (p.2 : ℝ) := by
          exact_mod_cast (zero_lt_one.trans (hp1_gt1.trans hp_v.2.1)).le
        positivity
      have h1 := mul_le_mul_of_nonneg_left hsplit_MR (show 0 ≤ dt * (d_s + 1) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hbasel_k (show 0 ≤ 32 * (p.2 : ℝ) ^ 5 by positivity)
      linarith
    have hbj_le_inv_j :
        (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) ≤
          ∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ)) := by
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      have hj_I := Finset.mem_Icc.1 hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hbj_up := hc2b_upper j (by omega) (hj_I.2.trans (by omega))
      calc (c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4
          ≤ (j : ℝ) ^ 3 / (j : ℝ) ^ 4 := div_le_div_of_nonneg_right hbj_up (by positivity)
        _ = 1 / (j : ℝ) := by have hj_ne := hj_pos.ne'; field_simp
    have hMu_sub_sum :
        (∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ))) ≤ ∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hj.2.trans hMu_le_M⟩)
        (fun _ _ _ ↦ by positivity)
    have hneg_mul := mul_le_mul_of_nonneg_left hneg_part hβ_pos.le
    have hbj_cancel := mul_le_mul_of_nonneg_left hbj_le_inv_j
      (show 0 ≤ β_s * dt * d_s by positivity)
    have hα_sub := mul_le_mul_of_nonneg_left hMu_sub_sum
      (show 0 ≤ α_s * dt by positivity)
    have hkTerm_eq : kTerm p = α_s * dt := rfl
    have hkErr_eq : kShellErr p =
        2 * (α_s + d_s * β_s) + 2 * β_s + 64 * β_s * (p.2 : ℝ) ^ 5 +
          512 * β_s * dt * (d_s + 1) := rfl
    rw [hkTerm_eq, hkErr_eq]
    linarith
  have hsum_shells :
      K_shell_val * (∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ))) -
          (kShells.map kShellErr).sum ≤
        ∑ j ∈ Finset.Icc Y₁ M,
          (kShells.map (fun p ↦
            ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
              (H_opt (D_jk j k) / (j : ℝ) ^ 2))).sum := by
    rw [finset_sum_list_map_sum]
    have hmap := list_map_sum_le kShells
      (fun p ↦ kTerm p * (∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ))) - kShellErr p)
      (fun p ↦ ∑ j ∈ Finset.Icc Y₁ M,
        ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
          (H_opt (D_jk j k) / (j : ℝ) ^ 2)) hA2
    rw [list_map_sum_sub, list_map_mul_const] at hmap
    exact hmap
  have hmul_shells := mul_le_mul_of_nonneg_left hsum_shells
    (show 0 ≤ c2_val ^ 3 * (1 - 1 / 10000 : ℝ) by positivity)
  have hpack :
      (c2_val ^ 3 * (1 - 1 / 10000 : ℝ)) *
        (∑ j ∈ Finset.Icc Y₁ M,
          (kShells.map (fun p ↦
            ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
              (H_opt (D_jk j k) / (j : ℝ) ^ 2))).sum) ≤
      ∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
        ∑ i ∈ Finset.Icc Y₀ (j - 2),
          (1 / ((b k - b j + b i : ℕ) : ℝ) +
            P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj ↦ ?_)
    rw [← list_map_const_mul]
    have h1 : (kShells.map (fun p ↦
        (c2_val ^ 3 * (1 - 1 / 10000 : ℝ)) *
          ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
            (H_opt (D_jk j k) / (j : ℝ) ^ 2))).sum ≤
        (kShells.map (fun p ↦
          ∑ k ∈ Finset.Ioc ⌊(p.1 : ℝ) * (j : ℝ)⌋₊ ⌊(p.2 : ℝ) * (j : ℝ)⌋₊,
            ∑ i ∈ Finset.Icc Y₀ (j - 2),
              (1 / ((b k - b j + b i : ℕ) : ℝ) +
                P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ))))).sum := by
      refine list_map_sum_le kShells _ _ (fun p hp ↦ ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k hk ↦ hA1 j hj p hp k hk)
    have h2 := list_shell_sum_le (l := kShells) (lo := 1) (hi := 512) (j := j)
      zero_le_one
      (g := fun k ↦ ∑ i ∈ Finset.Icc Y₀ (j - 2),
        (1 / ((b k - b j + b i : ℕ) : ℝ) +
          P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ))))
      (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ add_nonneg (by positivity) (P_opt_nonneg _)))
      (fun p hp ↦ by
        have hv := kShells_valid p hp
        exact ⟨le_trans (by norm_num) hv.1, hv.2.1, hv.2.2⟩)
      kShells_pairwise
    have hfl1 : ⌊((1 : ℚ) : ℝ) * (j : ℝ)⌋₊ = j := by push_cast; simp
    have hfl512 : ⌊((512 : ℚ) : ℝ) * (j : ℝ)⌋₊ = 512 * j := by
      have : ((512 : ℚ) : ℝ) * (j : ℝ) = ((512 * j : ℕ) : ℝ) := by push_cast; rfl
      rw [this, Nat.floor_natCast]
    rw [hfl1, hfl512] at h2
    exact h1.trans h2
  unfold C_K_const
  dsimp only [M, M_u] at hmul_shells hpack
  rw [mul_sub, ← mul_assoc] at hmul_shells
  exact hmul_shells.trans hpack

set_option maxHeartbeats 800000 in
/-- **Part B (Discrete-to-Shell Transfer for `J`):** -/
private lemma j_sum_lower_bound
    {Y₀ Y₁ R : ℕ} (hY₁_2048 : 2048 ≤ Y₁) (hY₁_Y0 : 2000 * (Y₀ + 2) ≤ Y₁)
    (hR : 2048000 * (Y₁ + 4) ≤ R)
    (b : ℕ → ℕ)
    (hb_mono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ < r₂ → r₂ ≤ R → b r₁ < b r₂)
    (hc2b_upper : ∀ r : ℕ, Y₀ ≤ r → r ≤ R → c2_val ^ 3 * (b r : ℝ) ≤ (r : ℝ) ^ 3) :
    c2_val ^ 3 * (J_shell_rat : ℝ) *
        (∑ j ∈ Finset.Icc Y₁ ((R / 512) / 2000), (1 / (j : ℝ))) - C_J_const ≤
      ∑ j ∈ Finset.Icc Y₁ (R / 512), ∑ k ∈ Finset.Ioc j (512 * j),
        ∑ i ∈ Finset.Icc Y₀ (j - 1),
          (1 / ((b k + b j - b i : ℕ) : ℝ)) := by
  have hc₂_pos := c2_val_pos
  let M : ℕ := R / 512
  let M_u : ℕ := M / 2000
  have hY₁_le_Mu : Y₁ ≤ M_u := by dsimp only [M_u, M]; omega
  have hMu_le_M : M_u ≤ M := Nat.div_le_self M 2000
  have h512M_le_R : 512 * M ≤ R := Nat.mul_div_le R 512
  have hB_box : ∀ pt ∈ jTShells, ∀ pu ∈ jUShells,
      ((jBoxTerm pt pu : ℚ) : ℝ) * (∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ))) -
          jBoxErr pt pu ≤
        ∑ j ∈ Finset.Icc Y₁ M,
          ∑ k ∈ Finset.Ioc ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊,
            ∑ i ∈ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊,
              (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ))) := by
    intro pt hpt pu hpu
    have hpt_v := jTShells_valid pt hpt
    have hpu_v := jUShells_valid pu hpu
    have hpt1_gt1 : (1 : ℚ) < pt.1 := lt_of_lt_of_le (by norm_num) hpt_v.1
    have hpt1_pos : (0 : ℝ) < (pt.1 : ℝ) := by exact_mod_cast (zero_lt_one.trans hpt1_gt1)
    have hpt2_pos : (0 : ℝ) < (pt.2 : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (hpt1_gt1.trans hpt_v.2.1))
    have hpu1_pos : (0 : ℝ) < (pu.1 : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1 / 2000) hpu_v.1)
    have hpu2_pos : (0 : ℝ) < (pu.2 : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1 / 2000)
        (hpu_v.1.trans hpu_v.2.1.le))
    set dt : ℝ := ((pt.2 - pt.1 : ℚ) : ℝ)
    set du : ℝ := ((pu.2 - pu.1 : ℚ) : ℝ)
    have hdt_pos : 0 < dt := by dsimp only [dt]; exact_mod_cast (sub_pos.2 hpt_v.2.1)
    have hdu_pos : 0 < du := by dsimp only [du]; exact_mod_cast (sub_pos.2 hpu_v.2.1)
    set tc3 : ℝ := ((avgCube pt.1 pt.2 : ℚ) : ℝ)
    set uc3 : ℝ := ((avgCube pu.1 pu.2 : ℚ) : ℝ)
    have htc3_gt1 : 1 < tc3 := by
      dsimp only [tc3]
      have hp2_1 : (1 : ℚ) < pt.2 := hpt1_gt1.trans hpt_v.2.1
      have havg : (1 : ℚ) < avgCube pt.1 pt.2 := by
        unfold avgCube
        have h1 : 1 < pt.1 ^ 3 := by
          simpa using pow_lt_pow_left₀ hpt1_gt1 zero_le_one (by norm_num : 3 ≠ 0)
        have h2 : 1 < pt.2 ^ 3 := by
          simpa using pow_lt_pow_left₀ hp2_1 zero_le_one (by norm_num : 3 ≠ 0)
        have hpt1_sq : 1 < pt.1 ^ 2 := by nlinarith
        have hpt2_sq : 1 < pt.2 ^ 2 := by nlinarith
        have h3 : 1 < pt.1 ^ 2 * pt.2 := by nlinarith
        have h4 : 1 < pt.1 * pt.2 ^ 2 := by nlinarith
        linarith
      exact_mod_cast havg
    have huc3_pos : 0 < uc3 := by
      dsimp only [uc3]
      have hu1 : (0 : ℚ) < pu.1 := lt_of_lt_of_le (by norm_num) hpu_v.1
      have hu2 : (0 : ℚ) < pu.2 := hu1.trans hpu_v.2.1
      have : (0 : ℚ) < avgCube pu.1 pu.2 := by unfold avgCube; positivity
      exact_mod_cast this
    have huc3_lt1 : uc3 < 1 := by
      dsimp only [uc3]
      have hu10 : (0 : ℚ) ≤ pu.1 := le_trans (by norm_num) hpu_v.1
      have hu1 : pu.1 < 1 := lt_of_lt_of_le hpu_v.2.1 (le_trans hpu_v.2.2 (by norm_num))
      have hu2 : pu.2 < 1 := lt_of_le_of_lt hpu_v.2.2 (by norm_num)
      have h1 : pu.1 ^ 3 < 1 := by
        calc pu.1 ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hu1 hu10 (by norm_num)
          _ = 1 := by norm_num
      have h2 : pu.2 ^ 3 < 1 := by
        calc pu.2 ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hu2 (hu10.trans hpu_v.2.1.le) (by norm_num)
          _ = 1 := by norm_num
      have h3 : pu.1 ^ 2 * pu.2 ≤ 1 := by
        have : pu.1 ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have h4 : pu.1 * pu.2 ^ 2 ≤ 1 := by
        have : pu.2 ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have havg : avgCube pu.1 pu.2 < 1 := by unfold avgCube; linarith
      exact_mod_cast havg
    set e : ℝ := ((avgCube pt.1 pt.2 + 1 - avgCube pu.1 pu.2 : ℚ) : ℝ)
    have he_eq : e = tc3 + 1 - uc3 := by dsimp only [e, tc3, uc3]; push_cast; ring
    have he_pos : 0 < e := by linarith
    let It : ℕ → Finset ℕ := fun j ↦ Finset.Ioc ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊
    let Iu : ℕ → Finset ℕ := fun j ↦ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊
    have htan_J :
        (∑ j ∈ Finset.Icc Y₁ M,
          ((2 / e) * (((It j).card : ℝ) * ((Iu j).card : ℝ) / (j : ℝ) ^ 3) -
            (1 / e ^ 2) * ((c2_val ^ 3 * (b j : ℝ)) *
              (((It j).card : ℝ) * ((Iu j).card : ℝ) / (j : ℝ) ^ 6)) -
            (1 / e ^ 2) * (((Iu j).card : ℝ) *
              (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6))) +
            (1 / e ^ 2) * (((It j).card : ℝ) *
              (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6))))) ≤
        ∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ It j, ∑ i ∈ Iu j,
          (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      have hj_I := Finset.mem_Icc.1 hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj_ne := hj_pos.ne'
      have hexp_j :
          ((2 / e) * (((It j).card : ℝ) * ((Iu j).card : ℝ) / (j : ℝ) ^ 3) -
            (1 / e ^ 2) * ((c2_val ^ 3 * (b j : ℝ)) *
              (((It j).card : ℝ) * ((Iu j).card : ℝ) / (j : ℝ) ^ 6)) -
            (1 / e ^ 2) * (((Iu j).card : ℝ) *
              (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6))) +
            (1 / e ^ 2) * (((It j).card : ℝ) *
              (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6)))) =
          ∑ k ∈ It j, ∑ i ∈ Iu j,
            ((1 / (j : ℝ) ^ 3) *
              (2 / e - (c2_val ^ 3 * ((b k : ℝ) + (b j : ℝ) - (b i : ℝ)) / (j : ℝ) ^ 3) / e ^ 2)) := by
        have h1 : ∀ k i : ℕ,
            (1 / (j : ℝ) ^ 3) *
              (2 / e - (c2_val ^ 3 * ((b k : ℝ) + (b j : ℝ) - (b i : ℝ)) / (j : ℝ) ^ 3) / e ^ 2) =
            ((2 / e) / (j : ℝ) ^ 3 -
              (1 / e ^ 2) * ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 6)) -
              (1 / e ^ 2) * ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6) +
              (1 / e ^ 2) * ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6) := fun _ _ ↦ by
          have he_ne := he_pos.ne'
          field_simp; ring
        simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hexp_j]
      refine Finset.sum_le_sum (fun k hk ↦ Finset.sum_le_sum (fun i hi ↦ ?_))
      have hk_I := Finset.mem_Ioc.1 hk
      have hi_I := Finset.mem_Ioc.1 hi
      have hjk : j < k := by
        have h1 : (pt.1 : ℝ) * (j : ℝ) < (k : ℝ) := (Nat.floor_lt (by positivity)).1 hk_I.1
        have h2 : (1 : ℝ) < (pt.1 : ℝ) := by exact_mod_cast hpt1_gt1
        exact_mod_cast (by nlinarith : (j : ℝ) < (k : ℝ))
      have hk_le_R : k ≤ R := by
        have h1 : (k : ℝ) ≤ (pt.2 : ℝ) * (j : ℝ) := (Nat.le_floor_iff (by positivity)).1 hk_I.2
        have h2 : (pt.2 : ℝ) ≤ 512 := by exact_mod_cast hpt_v.2.2
        have h3 : k ≤ 512 * j := by
          exact_mod_cast (h1.trans (mul_le_mul_of_nonneg_right h2 hj_pos.le))
        omega
      have hij : i < j := by
        have h1 : (i : ℝ) ≤ (pu.2 : ℝ) * (j : ℝ) := (Nat.le_floor_iff (by positivity)).1 hi_I.2
        have h20 : ((pu.2 : ℚ) : ℝ) ≤ ((1999 / 2000 : ℚ) : ℝ) := by exact_mod_cast hpu_v.2.2
        have h2 : (pu.2 : ℝ) ≤ 1999 / 2000 := by push_cast at h20; exact h20
        exact_mod_cast (by nlinarith : (i : ℝ) < (j : ℝ))
      have hi_ge1 : 1 ≤ i := by
        have h1 : (pu.1 : ℝ) * (j : ℝ) < (i : ℝ) := (Nat.floor_lt (by positivity)).1 hi_I.1
        have h20 : ((1 / 2000 : ℚ) : ℝ) ≤ (pu.1 : ℝ) := by exact_mod_cast hpu_v.1
        have h2 : (1 / 2000 : ℝ) ≤ (pu.1 : ℝ) := by push_cast at h20; exact h20
        have h3 : (2000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2000 ≤ j)
        have : (1 : ℝ) < (i : ℝ) := by nlinarith
        exact_mod_cast this.le
      have hbi_lt_bj : b i < b j := hb_mono i j hi_ge1 hij (by omega)
      have hbj_lt_bk : b j < b k := hb_mono j k (by omega) hjk hk_le_R
      have hnat_sub : ((b k + b j - b i : ℕ) : ℝ) = (b k : ℝ) + (b j : ℝ) - (b i : ℝ) := by
        rw [Nat.cast_sub (by omega : b i ≤ b k + b j), Nat.cast_add]
      rw [hnat_sub]
      set E : ℝ := c2_val ^ 3 * ((b k : ℝ) + (b j : ℝ) - (b i : ℝ)) / (j : ℝ) ^ 3
      have hE_pos : 0 < E := by
        dsimp only [E]
        have : (0 : ℝ) < (b k : ℝ) + (b j : ℝ) - (b i : ℝ) := by
          have : (b i : ℝ) < (b j : ℝ) := by exact_mod_cast hbi_lt_bj
          have : (b j : ℝ) < (b k : ℝ) := by exact_mod_cast hbj_lt_bk
          linarith
        positivity
      have halg_sq : 2 / e - E / e ^ 2 ≤ 1 / E := by
        have he_ne := he_pos.ne'
        have hE_ne := hE_pos.ne'
        have hid : 1 / E - (2 / e - E / e ^ 2) = (E - e) ^ 2 / (E * e ^ 2) := by
          field_simp; ring
        have hpos : 0 ≤ (E - e) ^ 2 / (E * e ^ 2) := by positivity
        linarith
      have h1 := mul_le_mul_of_nonneg_left halg_sq (show 0 ≤ 1 / (j : ℝ) ^ 3 by positivity)
      have hrhs : (1 / (j : ℝ) ^ 3) * (1 / E) =
          1 / (c2_val ^ 3 * ((b k : ℝ) + (b j : ℝ) - (b i : ℝ))) := by
        dsimp only [E]
        have hc_ne := (pow_pos hc₂_pos 3).ne'
        have hsum_ne : (b k : ℝ) + (b j : ℝ) - (b i : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (b k : ℝ) + (b j : ℝ) - (b i : ℝ) := by
            have : (b i : ℝ) < (b j : ℝ) := by exact_mod_cast hbi_lt_bj
            have : (b j : ℝ) < (b k : ℝ) := by exact_mod_cast hbj_lt_bk
            linarith
          exact this.ne'
        field_simp
      rwa [hrhs] at h1
    have hIt_bounds : ∀ j ∈ Finset.Icc Y₁ M,
        dt * (j : ℝ) - 1 ≤ ((It j).card : ℝ) ∧ ((It j).card : ℝ) ≤ dt * (j : ℝ) + 1 := by
      intro j _
      have hle_fl : ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ≤ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hpt_v.2.1.le) (Nat.cast_nonneg j))
      dsimp only [It]
      rw [Nat.card_Ioc, Nat.cast_sub hle_fl]
      have h1 : (pt.2 : ℝ) * (j : ℝ) - 1 < (⌊(pt.2 : ℝ) * (j : ℝ)⌋₊ : ℝ) :=
        sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)
      have h2 : (⌊(pt.2 : ℝ) * (j : ℝ)⌋₊ : ℝ) ≤ (pt.2 : ℝ) * (j : ℝ) :=
        Nat.floor_le (mul_nonneg (by exact_mod_cast (zero_lt_one.trans (hpt1_gt1.trans hpt_v.2.1)).le) (Nat.cast_nonneg j))
      have h3 : (pt.1 : ℝ) * (j : ℝ) - 1 < (⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ : ℝ) :=
        sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)
      have h4 : (⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ : ℝ) ≤ (pt.1 : ℝ) * (j : ℝ) :=
        Nat.floor_le (mul_nonneg (by exact_mod_cast (zero_lt_one.trans hpt1_gt1).le) (Nat.cast_nonneg j))
      have hdtj : dt * (j : ℝ) = (pt.2 : ℝ) * (j : ℝ) - (pt.1 : ℝ) * (j : ℝ) := by
        dsimp only [dt]; push_cast; ring
      constructor <;> linarith
    have hIu_bounds : ∀ j ∈ Finset.Icc Y₁ M,
        du * (j : ℝ) - 1 ≤ ((Iu j).card : ℝ) ∧ ((Iu j).card : ℝ) ≤ du * (j : ℝ) + 1 := by
      intro j _
      have hpu1_0 : (0 : ℝ) ≤ (pu.1 : ℝ) := by
        exact_mod_cast (le_trans (by norm_num : (0 : ℚ) ≤ 1 / 2000) hpu_v.1)
      have hpu2_0 : (0 : ℝ) ≤ (pu.2 : ℝ) :=
        hpu1_0.trans (by exact_mod_cast hpu_v.2.1.le)
      have hle_fl : ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ≤ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hpu_v.2.1.le) (Nat.cast_nonneg j))
      dsimp only [Iu]
      rw [Nat.card_Ioc, Nat.cast_sub hle_fl]
      have h1 : (pu.2 : ℝ) * (j : ℝ) - 1 < (⌊(pu.2 : ℝ) * (j : ℝ)⌋₊ : ℝ) :=
        sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)
      have h2 : (⌊(pu.2 : ℝ) * (j : ℝ)⌋₊ : ℝ) ≤ (pu.2 : ℝ) * (j : ℝ) :=
        Nat.floor_le (mul_nonneg hpu2_0 (Nat.cast_nonneg j))
      have h3 : (pu.1 : ℝ) * (j : ℝ) - 1 < (⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ : ℝ) :=
        sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)
      have h4 : (⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ : ℝ) ≤ (pu.1 : ℝ) * (j : ℝ) :=
        Nat.floor_le (mul_nonneg hpu1_0 (Nat.cast_nonneg j))
      have hduj : du * (j : ℝ) = (pu.2 : ℝ) * (j : ℝ) - (pu.1 : ℝ) * (j : ℝ) := by
        dsimp only [du]; push_cast; ring
      constructor <;> linarith
    have hprod_bounds : ∀ j ∈ Finset.Icc Y₁ M,
        dt * du * (j : ℝ) ^ 2 - (dt + du + 1) * (j : ℝ) ≤ ((It j).card : ℝ) * ((Iu j).card : ℝ) ∧
        ((It j).card : ℝ) * ((Iu j).card : ℝ) ≤ dt * du * (j : ℝ) ^ 2 + (dt + du + 1) * (j : ℝ) := by
      intro j hj
      have hj_I := Finset.mem_Icc.1 hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have ⟨ht1, ht2⟩ := hIt_bounds j hj
      have ⟨hu1, hu2⟩ := hIu_bounds j hj
      constructor
      · by_cases hpos_l : 0 ≤ dt * (j : ℝ) - 1 ∧ 0 ≤ du * (j : ℝ) - 1
        · have hm := mul_le_mul ht1 hu1 hpos_l.2 (Nat.cast_nonneg _)
          nlinarith
        · have h0 : 0 ≤ ((It j).card : ℝ) * ((Iu j).card : ℝ) := by positivity
          rcases not_and_or.1 hpos_l with h1 | h2
          · push Not at h1
            have hm : (dt * (j : ℝ)) * (du * (j : ℝ)) ≤ 1 * (du * (j : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have hsq : dt * du * (j : ℝ) ^ 2 ≤ du * (j : ℝ) := by
              linarith [show (dt * (j : ℝ)) * (du * (j : ℝ)) = dt * du * (j : ℝ) ^ 2 by ring]
            have hdtj_nn : 0 ≤ (dt + 1) * (j : ℝ) := by positivity
            linarith
          · push Not at h2
            have hm : (du * (j : ℝ)) * (dt * (j : ℝ)) ≤ 1 * (dt * (j : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have hsq : dt * du * (j : ℝ) ^ 2 ≤ dt * (j : ℝ) := by
              linarith [show (du * (j : ℝ)) * (dt * (j : ℝ)) = dt * du * (j : ℝ) ^ 2 by ring]
            have hduj_nn : 0 ≤ (du + 1) * (j : ℝ) := by positivity
            linarith
      · have hm := mul_le_mul ht2 hu2 (Nat.cast_nonneg _) (by positivity)
        nlinarith
    have hbasel_j := sum_inv_sq_le_two Y₁ M
    have hJ1 :
        (2 / e) * dt * du * (∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ))) -
            (2 / e) * (2 * (dt + du + 1)) ≤
          ∑ j ∈ Finset.Icc Y₁ M,
            (2 / e) * (((It j).card : ℝ) * ((Iu j).card : ℝ) / (j : ℝ) ^ 3) := by
      have hterm : ∀ j ∈ Finset.Icc Y₁ M,
          (2 / e) * dt * du * (1 / (j : ℝ)) -
            (2 / e) * (dt + du + 1) * (1 / (j : ℝ) ^ 2) ≤
          (2 / e) * (((It j).card : ℝ) * ((Iu j).card : ℝ) / (j : ℝ) ^ 3) := by
        intro j hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega : 0 < j)
        have hj_ne := hj_pos.ne'
        have h1 := (hprod_bounds j hj).1
        have h2 := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (j : ℝ) ^ 3))
          (show 0 ≤ 2 / e by positivity)
        have hrew : (2 / e) * ((dt * du * (j : ℝ) ^ 2 - (dt + du + 1) * (j : ℝ)) / (j : ℝ) ^ 3) =
            (2 / e) * dt * du * (1 / (j : ℝ)) -
              (2 / e) * (dt + du + 1) * (1 / (j : ℝ) ^ 2) := by
          field_simp
        linarith
      have hs := Finset.sum_le_sum hterm
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs ⊢
      have herr := mul_le_mul_of_nonneg_left hbasel_j
        (show 0 ≤ (2 / e) * (dt + du + 1) by positivity)
      linarith
    have hJ2 :
        (∑ j ∈ Finset.Icc Y₁ M,
          (1 / e ^ 2) * ((c2_val ^ 3 * (b j : ℝ)) *
            (((It j).card : ℝ) * ((Iu j).card : ℝ) / (j : ℝ) ^ 6))) ≤
        (1 / e ^ 2) * dt * du * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
          (1 / e ^ 2) * (2 * (dt + du + 1)) := by
      have hterm : ∀ j ∈ Finset.Icc Y₁ M,
          (1 / e ^ 2) * ((c2_val ^ 3 * (b j : ℝ)) *
            (((It j).card : ℝ) * ((Iu j).card : ℝ) / (j : ℝ) ^ 6)) ≤
          (1 / e ^ 2) * dt * du * ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4) +
            (1 / e ^ 2) * (dt + du + 1) * (1 / (j : ℝ) ^ 2) := by
        intro j hj
        have hj_I := Finset.mem_Icc.1 hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have hj_ne := hj_pos.ne'
        have hbj_up := hc2b_upper j (by omega) (hj_I.2.trans (by omega))
        have h1 := (hprod_bounds j hj).2
        have h2 := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (j : ℝ) ^ 6))
          (show 0 ≤ (1 / e ^ 2) * (c2_val ^ 3 * (b j : ℝ)) by positivity)
        have h3 : (c2_val ^ 3 * (b j : ℝ)) * ((dt + du + 1) * (j : ℝ) / (j : ℝ) ^ 6) ≤
            (dt + du + 1) * (1 / (j : ℝ) ^ 2) := by
          calc (c2_val ^ 3 * (b j : ℝ)) * ((dt + du + 1) * (j : ℝ) / (j : ℝ) ^ 6)
              ≤ (j : ℝ) ^ 3 * ((dt + du + 1) * (j : ℝ) / (j : ℝ) ^ 6) :=
                mul_le_mul_of_nonneg_right hbj_up (by positivity)
            _ = (dt + du + 1) * (1 / (j : ℝ) ^ 2) := by field_simp
        have h3' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / e ^ 2 by positivity)
        have hrew : ((1 / e ^ 2) * (c2_val ^ 3 * (b j : ℝ))) *
            ((dt * du * (j : ℝ) ^ 2 + (dt + du + 1) * (j : ℝ)) / (j : ℝ) ^ 6) =
            (1 / e ^ 2) * dt * du * ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4) +
              (1 / e ^ 2) * ((c2_val ^ 3 * (b j : ℝ)) * ((dt + du + 1) * (j : ℝ) / (j : ℝ) ^ 6)) := by
          field_simp
        linarith
      have hs := Finset.sum_le_sum hterm
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs ⊢
      have herr := mul_le_mul_of_nonneg_left hbasel_j
        (show 0 ≤ (1 / e ^ 2) * (dt + du + 1) by positivity)
      linarith
    have hJ3 :
        (∑ j ∈ Finset.Icc Y₁ M,
          (1 / e ^ 2) * (((Iu j).card : ℝ) *
            (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6)))) ≤
        (1 / e ^ 2) * dt * du * tc3 *
            (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
          (1 / e ^ 2) * (2 * (512 : ℝ) ^ 4 + 64 * du * (pt.2 : ℝ) ^ 5 + 512 * dt * du * tc3) := by
      have hstep_u :
          (∑ j ∈ Finset.Icc Y₁ M,
            (((Iu j).card : ℝ) * (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6)))) ≤
          du * (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) +
            2 * (512 : ℝ) ^ 4 := by
        have hterm : ∀ j ∈ Finset.Icc Y₁ M,
            (((Iu j).card : ℝ) * (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6))) ≤
            du * (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) +
              (512 : ℝ) ^ 4 * (1 / (j : ℝ) ^ 2) := by
          intro j hj
          have hj_I := Finset.mem_Icc.1 hj
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          have hj_ne := hj_pos.ne'
          have hu2 := (hIu_bounds j hj).2
          have hsum_nn : 0 ≤ ∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6) :=
            Finset.sum_nonneg (fun _ _ ↦ by positivity)
          have h1 := mul_le_mul_of_nonneg_right hu2 hsum_nn
          have hmain_j : (du * (j : ℝ)) * (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6)) =
              du * (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) := by
            rw [mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl (fun k _ ↦ by field_simp)
          have herr_j : (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6)) ≤
              (512 : ℝ) ^ 4 * (1 / (j : ℝ) ^ 2) := by
            have hcard_It : ((It j).card : ℝ) ≤ 512 * (j : ℝ) := by
              have ht2 := (hIt_bounds j hj).2
              have hdt511 : dt ≤ 511 := by
                dsimp only [dt]
                have : pt.2 - pt.1 ≤ 511 := by linarith [hpt1_gt1, hpt_v.2.2]
                exact_mod_cast this
              have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
              nlinarith
            have hterm_k : ∀ k ∈ It j,
                ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6) ≤ (512 : ℝ) ^ 3 / (j : ℝ) ^ 3 := by
              intro k hk
              have hk_I := Finset.mem_Ioc.1 hk
              have h1' : (k : ℝ) ≤ (pt.2 : ℝ) * (j : ℝ) := (Nat.le_floor_iff (by positivity)).1 hk_I.2
              have h2' : (pt.2 : ℝ) ≤ 512 := by exact_mod_cast hpt_v.2.2
              have hk512_r : (k : ℝ) ≤ 512 * (j : ℝ) :=
                h1'.trans (mul_le_mul_of_nonneg_right h2' hj_pos.le)
              have hk512 : k ≤ 512 * j := by exact_mod_cast hk512_r
              have hjk : j < k := by
                have ha : (pt.1 : ℝ) * (j : ℝ) < (k : ℝ) := (Nat.floor_lt (by positivity)).1 hk_I.1
                have hb : (1 : ℝ) < (pt.1 : ℝ) := by exact_mod_cast hpt1_gt1
                exact_mod_cast (by nlinarith : (j : ℝ) < (k : ℝ))
              have hbk_up := hc2b_upper k (by omega) (by omega)
              have hk3 : (k : ℝ) ^ 3 ≤ (512 : ℝ) ^ 3 * (j : ℝ) ^ 3 := by
                have := pow_le_pow_left₀ (Nat.cast_nonneg k) hk512_r 3
                linarith [show (512 * (j : ℝ)) ^ 3 = (512 : ℝ) ^ 3 * (j : ℝ) ^ 3 by ring]
              calc (c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6
                  ≤ ((512 : ℝ) ^ 3 * (j : ℝ) ^ 3) / (j : ℝ) ^ 6 :=
                    div_le_div_of_nonneg_right (hbk_up.trans hk3) (by positivity)
                _ = (512 : ℝ) ^ 3 / (j : ℝ) ^ 3 := by field_simp
            calc (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6))
                ≤ ∑ _k ∈ It j, ((512 : ℝ) ^ 3 / (j : ℝ) ^ 3) := Finset.sum_le_sum hterm_k
              _ = ((It j).card : ℝ) * ((512 : ℝ) ^ 3 / (j : ℝ) ^ 3) := by simp
              _ ≤ (512 * (j : ℝ)) * ((512 : ℝ) ^ 3 / (j : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_right hcard_It (by positivity)
              _ = ((512 : ℝ) * (512 : ℝ) ^ 3 * (j : ℝ)) / (j : ℝ) ^ 3 := by ring
              _ = ((512 : ℝ) ^ 4 * (j : ℝ)) / (j : ℝ) ^ 3 := by norm_num
              _ = (512 : ℝ) ^ 4 * (1 / (j : ℝ) ^ 2) := by field_simp
          linarith [show (du * (j : ℝ) + 1) * (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6)) =
            (du * (j : ℝ)) * (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6)) +
              (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6)) by ring]
        have hs := Finset.sum_le_sum hterm
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
        linarith
      have hk_swap_bound :
          (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) ≤
          dt * tc3 * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
            64 * (pt.2 : ℝ) ^ 5 + 512 * dt * tc3 := by
        have hk_in_range : ∀ j ∈ Finset.Icc Y₁ M, ∀ k ∈ It j, k ∈ Finset.Ioc Y₁ R := by
          intro j hj k hk
          have hj_I := Finset.mem_Icc.1 hj
          have hk_I := Finset.mem_Ioc.1 hk
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          have h1 : (pt.1 : ℝ) * (j : ℝ) < (k : ℝ) := (Nat.floor_lt (by positivity)).1 hk_I.1
          have hp1_r : (1 : ℝ) < (pt.1 : ℝ) := by exact_mod_cast hpt1_gt1
          have hjk : j < k := by exact_mod_cast (by nlinarith : (j : ℝ) < (k : ℝ))
          have h2 : (k : ℝ) ≤ (pt.2 : ℝ) * (j : ℝ) := (Nat.le_floor_iff (by positivity)).1 hk_I.2
          have h3 : (pt.2 : ℝ) ≤ 512 := by exact_mod_cast hpt_v.2.2
          have hk512 : k ≤ 512 * j := by
            exact_mod_cast (h2.trans (mul_le_mul_of_nonneg_right h3 hj_pos.le))
          exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
        have hswap :
            (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) =
            ∑ k ∈ Finset.Ioc Y₁ R,
              (c2_val ^ 3 * (b k : ℝ)) *
                (∑ j ∈ (Finset.Icc Y₁ M).filter (fun j : ℕ ↦ k ∈ It j), (1 / (j : ℝ) ^ 5)) := by
          trans (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc Y₁ R,
            if k ∈ It j then (c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5 else 0)
          · refine Finset.sum_congr rfl (fun j hj ↦ ?_)
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.2 (fun k hk ↦ hk_in_range j hj k hk)]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ ↦ ?_)
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
        rw [hswap]
        have hterm_k : ∀ k ∈ Finset.Ioc Y₁ R,
            (c2_val ^ 3 * (b k : ℝ)) *
              (∑ j ∈ (Finset.Icc Y₁ M).filter (fun j : ℕ ↦ k ∈ It j), (1 / (j : ℝ) ^ 5)) ≤
            dt * tc3 * ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4) +
              32 * (pt.2 : ℝ) ^ 5 * (1 / (k : ℝ) ^ 2) := by
          intro k hk
          have hk_I := Finset.mem_Ioc.1 hk
          have hstep := sum_j_inv_pow5_for_k_le (M := M) hpt1_gt1 hpt_v.2.1 hpt_v.2.2 hY₁_2048 hk_I.1
          have hbk_pos : 0 ≤ c2_val ^ 3 * (b k : ℝ) := by positivity
          have hbk_up := hc2b_upper k (by omega) hk_I.2
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hmul := mul_le_mul_of_nonneg_left hstep hbk_pos
          have halg_d : ((((pt.2 - pt.1) * avgCube pt.1 pt.2 : ℚ) : ℝ)) = dt * tc3 := by
            dsimp only [dt, tc3]; push_cast; ring
          have htail_k : (c2_val ^ 3 * (b k : ℝ)) * ((32 * (pt.2 : ℝ) ^ 5) / (k : ℝ) ^ 5) ≤
              32 * (pt.2 : ℝ) ^ 5 * (1 / (k : ℝ) ^ 2) := by
            have hp2_pos : 0 ≤ (pt.2 : ℝ) := by
              exact_mod_cast (zero_lt_one.trans (hpt1_gt1.trans hpt_v.2.1)).le
            calc (c2_val ^ 3 * (b k : ℝ)) * ((32 * (pt.2 : ℝ) ^ 5) / (k : ℝ) ^ 5)
                ≤ (k : ℝ) ^ 3 * ((32 * (pt.2 : ℝ) ^ 5) / (k : ℝ) ^ 5) :=
                  mul_le_mul_of_nonneg_right hbk_up (by positivity)
              _ = 32 * (pt.2 : ℝ) ^ 5 * (1 / (k : ℝ) ^ 2) := by
                  have hk_ne := hk_pos.ne'; field_simp
          dsimp only [It] at hmul ⊢
          rw [mul_add, halg_d] at hmul
          linarith [show (c2_val ^ 3 * (b k : ℝ)) * ((dt * tc3) / (k : ℝ) ^ 4) =
            dt * tc3 * ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4) by ring]
        have hsum_k := Finset.sum_le_sum hterm_k
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_k
        have hbasel_k : (∑ k ∈ Finset.Ioc Y₁ R, (1 / (k : ℝ) ^ 2)) ≤ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega)
            (fun _ _ _ ↦ by positivity)).trans (sum_inv_sq_le_two Y₁ R)
        have hsplit_MR :
            (∑ k ∈ Finset.Ioc Y₁ R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4)) ≤
            (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) + 512 := by
          have hsub_u : Finset.Ioc Y₁ R ⊆ Finset.Icc Y₁ M ∪ Finset.Ioc M R := fun k hk ↦ by
            rw [Finset.mem_Ioc] at hk
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
          have hdisj_u : Disjoint (Finset.Icc Y₁ M) (Finset.Ioc M R) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega
          have htail_MR : (∑ k ∈ Finset.Ioc M R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4)) ≤ 512 := by
            have hM_pos : 1 ≤ M := le_trans (by omega : 1 ≤ Y₁) (hY₁_le_Mu.trans hMu_le_M)
            have hterm_t : ∀ k ∈ Finset.Ioc M R,
                ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4) ≤ 1 / (M : ℝ) := by
              intro k hk
              have hk_I := Finset.mem_Ioc.1 hk
              have hbk_up := hc2b_upper k (by omega) hk_I.2
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
              have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
              calc ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4)
                  ≤ (k : ℝ) ^ 3 / (k : ℝ) ^ 4 := div_le_div_of_nonneg_right hbk_up (by positivity)
                _ = 1 / (k : ℝ) := by have hk_ne := hk_pos.ne'; field_simp
                _ ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hM_r (by exact_mod_cast hk_I.1.le)
            calc (∑ k ∈ Finset.Ioc M R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4))
                ≤ ∑ _k ∈ Finset.Ioc M R, (1 / (M : ℝ)) := Finset.sum_le_sum hterm_t
              _ = ((Finset.Ioc M R).card : ℝ) * (1 / (M : ℝ)) := by simp
              _ ≤ 512 := by
                  rw [Nat.card_Ioc]
                  have hRM : R - M ≤ 512 * M := by dsimp only [M]; omega
                  have hRM_r : ((R - M : ℕ) : ℝ) ≤ 512 * (M : ℝ) := by exact_mod_cast hRM
                  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
                  calc ((R - M : ℕ) : ℝ) * (1 / (M : ℝ))
                      ≤ (512 * (M : ℝ)) * (1 / (M : ℝ)) :=
                        mul_le_mul_of_nonneg_right hRM_r (by positivity)
                    _ = 512 := by field_simp
          calc (∑ k ∈ Finset.Ioc Y₁ R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4))
              ≤ ∑ k ∈ Finset.Icc Y₁ M ∪ Finset.Ioc M R,
                  ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ ↦ by positivity)
            _ = (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
                  (∑ k ∈ Finset.Ioc M R, ((c2_val ^ 3 * (b k : ℝ)) / (k : ℝ) ^ 4)) :=
                Finset.sum_union hdisj_u
            _ ≤ (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) + 512 := by linarith
        have hp2_pos : 0 ≤ (pt.2 : ℝ) ^ 5 := by
          have : (0 : ℝ) ≤ (pt.2 : ℝ) := by
            exact_mod_cast (zero_lt_one.trans (hpt1_gt1.trans hpt_v.2.1)).le
          positivity
        have h1 := mul_le_mul_of_nonneg_left hsplit_MR (show 0 ≤ dt * tc3 by positivity)
        have h2 := mul_le_mul_of_nonneg_left hbasel_k (show 0 ≤ 32 * (pt.2 : ℝ) ^ 5 by positivity)
        linarith
      rw [← Finset.mul_sum]
      have hm1 :
          du * (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 5)) ≤
          dt * du * tc3 * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
            64 * du * (pt.2 : ℝ) ^ 5 + 512 * dt * du * tc3 := by
        have h := mul_le_mul_of_nonneg_left hk_swap_bound hdu_pos.le
        linarith [show du * (dt * tc3 *
            (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
            64 * (pt.2 : ℝ) ^ 5 + 512 * dt * tc3) =
          dt * du * tc3 * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
            64 * du * (pt.2 : ℝ) ^ 5 + 512 * dt * du * tc3 by ring]
      have hm1' :
          (∑ j ∈ Finset.Icc Y₁ M,
            (((Iu j).card : ℝ) * (∑ k ∈ It j, ((c2_val ^ 3 * (b k : ℝ)) / (j : ℝ) ^ 6)))) ≤
          dt * du * tc3 * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
            (2 * (512 : ℝ) ^ 4 + 64 * du * (pt.2 : ℝ) ^ 5 + 512 * dt * du * tc3) := by
        linarith [hstep_u, hm1]
      have hm2 := mul_le_mul_of_nonneg_left hm1' (show 0 ≤ 1 / e ^ 2 by positivity)
      linarith [show (1 / e ^ 2) *
          (dt * du * tc3 * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
            (2 * (512 : ℝ) ^ 4 + 64 * du * (pt.2 : ℝ) ^ 5 + 512 * dt * du * tc3)) =
        (1 / e ^ 2) * dt * du * tc3 *
            (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
          (1 / e ^ 2) * (2 * (512 : ℝ) ^ 4 + 64 * du * (pt.2 : ℝ) ^ 5 + 512 * dt * du * tc3) by ring]
    have hJ4 :
        (1 / e ^ 2) * dt * du * uc3 *
            (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) -
          (1 / e ^ 2) * (2 + 2 * dt + 2000 * dt * du * uc3) ≤
        ∑ j ∈ Finset.Icc Y₁ M,
          (1 / e ^ 2) * (((It j).card : ℝ) *
            (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6))) := by
      have hstep_t :
          dt * (∑ j ∈ Finset.Icc Y₁ M, ∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 5)) - 2 ≤
            ∑ j ∈ Finset.Icc Y₁ M,
              (((It j).card : ℝ) * (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6))) := by
        have hterm : ∀ j ∈ Finset.Icc Y₁ M,
            dt * (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 5)) - 1 / (j : ℝ) ^ 2 ≤
              (((It j).card : ℝ) * (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6))) := by
          intro j hj
          have hj_I := Finset.mem_Icc.1 hj
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          have hj_ne := hj_pos.ne'
          have ht1 := (hIt_bounds j hj).1
          have hsum_nn : 0 ≤ ∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6) :=
            Finset.sum_nonneg (fun _ _ ↦ by positivity)
          have h1 := mul_le_mul_of_nonneg_right ht1 hsum_nn
          have hmain_j : (dt * (j : ℝ)) * (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6)) =
              dt * (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 5)) := by
            rw [mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl (fun _ _ ↦ by field_simp)
          have herr_j : (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6)) ≤ 1 / (j : ℝ) ^ 2 := by
            have hcard_Iu : ((Iu j).card : ℝ) ≤ (j : ℝ) := by
              have hu2 := (hIu_bounds j hj).2
              have hdu_le0 : ((pu.2 - pu.1 : ℚ) : ℝ) ≤ ((1998 / 2000 : ℚ) : ℝ) := by
                have : pu.2 - pu.1 ≤ 1998 / 2000 := by linarith [hpu_v.1, hpu_v.2.2]
                exact_mod_cast this
              have hdu_le : du ≤ 1998 / 2000 := by dsimp only [du]; push_cast at hdu_le0 ⊢; exact hdu_le0
              have hj2000 : (2000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2000 ≤ j)
              nlinarith
            have hterm_i : ∀ i ∈ Iu j,
                ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6) ≤ 1 / (j : ℝ) ^ 3 := by
              intro i hi
              have hi_I := Finset.mem_Ioc.1 hi
              have hi_ge_Y0 : Y₀ ≤ i := by
                have h1' : (pu.1 : ℝ) * (j : ℝ) < (i : ℝ) := (Nat.floor_lt (by positivity)).1 hi_I.1
                have h20 : ((1 / 2000 : ℚ) : ℝ) ≤ (pu.1 : ℝ) := by exact_mod_cast hpu_v.1
                have h2' : (1 / 2000 : ℝ) ≤ (pu.1 : ℝ) := by push_cast at h20; exact h20
                have h3' : ((2000 * (Y₀ + 2) : ℕ) : ℝ) ≤ (j : ℝ) := by
                  exact_mod_cast (hY₁_Y0.trans hj_I.1)
                push_cast at h3'
                have hgt : ((Y₀ + 2 : ℕ) : ℝ) < (i : ℝ) := by
                  push_cast; nlinarith
                have : Y₀ + 2 < i := by exact_mod_cast hgt
                omega
              have hij : i < j := by
                have h1' : (i : ℝ) ≤ (pu.2 : ℝ) * (j : ℝ) := (Nat.le_floor_iff (by positivity)).1 hi_I.2
                have h20 : ((pu.2 : ℚ) : ℝ) ≤ ((1999 / 2000 : ℚ) : ℝ) := by exact_mod_cast hpu_v.2.2
                have h2' : (pu.2 : ℝ) ≤ 1999 / 2000 := by push_cast at h20; exact h20
                exact_mod_cast (by nlinarith : (i : ℝ) < (j : ℝ))
              have hbi_up := hc2b_upper i hi_ge_Y0 (by omega)
              have hi3 : (i : ℝ) ^ 3 ≤ (j : ℝ) ^ 3 :=
                pow_le_pow_left₀ (Nat.cast_nonneg i) (by exact_mod_cast hij.le) 3
              calc (c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6
                  ≤ (j : ℝ) ^ 3 / (j : ℝ) ^ 6 :=
                    div_le_div_of_nonneg_right (hbi_up.trans hi3) (by positivity)
                _ = 1 / (j : ℝ) ^ 3 := by field_simp
            calc (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6))
                ≤ ∑ _i ∈ Iu j, (1 / (j : ℝ) ^ 3) := Finset.sum_le_sum hterm_i
              _ = ((Iu j).card : ℝ) * (1 / (j : ℝ) ^ 3) := by simp
              _ ≤ (j : ℝ) * (1 / (j : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_right hcard_Iu (by positivity)
              _ = 1 / (j : ℝ) ^ 2 := by field_simp
          linarith [show (dt * (j : ℝ) - 1) * (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6)) =
            (dt * (j : ℝ)) * (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6)) -
              (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6)) by ring]
        have hs := Finset.sum_le_sum hterm
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
        linarith
      have hi_swap_bound :
          du * uc3 * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) -
              (2 + 2000 * du * uc3) ≤
            ∑ j ∈ Finset.Icc Y₁ M, ∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 5) := by
        have hsub_i :
            (∑ i ∈ Finset.Icc Y₁ M_u,
              (c2_val ^ 3 * (b i : ℝ)) *
                (∑ j ∈ (Finset.Icc Y₁ M).filter (fun j : ℕ ↦ i ∈ Iu j), (1 / (j : ℝ) ^ 5))) ≤
            ∑ j ∈ Finset.Icc Y₁ M, ∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 5) := by
          trans (∑ j ∈ Finset.Icc Y₁ M, ∑ i ∈ Finset.Icc Y₁ M_u,
            if i ∈ Iu j then (c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 5 else 0)
          · rw [Finset.sum_comm]
            refine le_of_eq (Finset.sum_congr rfl (fun i _ ↦ ?_))
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
          · refine Finset.sum_le_sum (fun j _ ↦ ?_)
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun i hi ↦ (Finset.mem_filter.1 hi).2)
              (fun _ _ _ ↦ by positivity)
        have hterm_i : ∀ i ∈ Finset.Icc Y₁ M_u,
            du * uc3 * ((c2_val ^ 3 * (b i : ℝ)) / (i : ℝ) ^ 4) - 1 / (i : ℝ) ^ 2 ≤
              (c2_val ^ 3 * (b i : ℝ)) *
                (∑ j ∈ (Finset.Icc Y₁ M).filter (fun j : ℕ ↦ i ∈ Iu j), (1 / (j : ℝ) ^ 5)) := by
          intro i hi
          have hi_I := Finset.mem_Icc.1 hi
          have hstep := sum_j_inv_pow5_for_i_ge (M := M) hpu_v.1 hpu_v.2.1 hpu_v.2.2
            (by omega) hi_I.1 hi_I.2
          have hbi_pos : 0 ≤ c2_val ^ 3 * (b i : ℝ) := by positivity
          have hbi_up := hc2b_upper i (by omega) (by omega)
          have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
          have hmul := mul_le_mul_of_nonneg_left hstep hbi_pos
          have halg_u : ((((pu.2 - pu.1) * avgCube pu.1 pu.2 : ℚ) : ℝ)) = du * uc3 := by
            dsimp only [du, uc3]; push_cast; ring
          have htail_i : (c2_val ^ 3 * (b i : ℝ)) * (1 / (i : ℝ) ^ 5) ≤ 1 / (i : ℝ) ^ 2 := by
            calc (c2_val ^ 3 * (b i : ℝ)) * (1 / (i : ℝ) ^ 5)
                ≤ (i : ℝ) ^ 3 * (1 / (i : ℝ) ^ 5) :=
                  mul_le_mul_of_nonneg_right hbi_up (by positivity)
              _ = 1 / (i : ℝ) ^ 2 := by have hi_ne := hi_pos.ne'; field_simp
          dsimp only [Iu] at hmul ⊢
          rw [mul_sub, halg_u] at hmul
          linarith [show (c2_val ^ 3 * (b i : ℝ)) * ((du * uc3) / (i : ℝ) ^ 4) =
            du * uc3 * ((c2_val ^ 3 * (b i : ℝ)) / (i : ℝ) ^ 4) by ring]
        have hsum_i := (Finset.sum_le_sum hterm_i).trans hsub_i
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_i
        have hbasel_i := sum_inv_sq_le_two Y₁ M_u
        have hsplit_MuM :
            (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) ≤
            (∑ i ∈ Finset.Icc Y₁ M_u, ((c2_val ^ 3 * (b i : ℝ)) / (i : ℝ) ^ 4)) + 2000 := by
          have hsub_u : Finset.Icc Y₁ M ⊆ Finset.Icc Y₁ M_u ∪ Finset.Ioc M_u M := fun j hj ↦ by
            rw [Finset.mem_Icc] at hj
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
          have hdisj_u : Disjoint (Finset.Icc Y₁ M_u) (Finset.Ioc M_u M) := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            rw [Finset.mem_Icc] at hj1; rw [Finset.mem_Ioc] at hj2; omega
          have htail_Mu : (∑ j ∈ Finset.Ioc M_u M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) ≤ 2000 := by
            have hMu_pos : 1 ≤ M_u := le_trans (by omega : 1 ≤ Y₁) hY₁_le_Mu
            have hMu_r : (0 : ℝ) < (M_u : ℝ) := by exact_mod_cast hMu_pos
            have hterm_t : ∀ j ∈ Finset.Ioc M_u M,
                ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4) ≤ 1 / (M_u : ℝ) := by
              intro j hj
              have hj_I := Finset.mem_Ioc.1 hj
              have hbj_up := hc2b_upper j (by omega) (by omega)
              have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
              calc ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)
                  ≤ (j : ℝ) ^ 3 / (j : ℝ) ^ 4 := div_le_div_of_nonneg_right hbj_up (by positivity)
                _ = 1 / (j : ℝ) := by have hj_ne := hj_pos.ne'; field_simp
                _ ≤ 1 / (M_u : ℝ) := one_div_le_one_div_of_le hMu_r (by exact_mod_cast hj_I.1.le)
            calc (∑ j ∈ Finset.Ioc M_u M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4))
                ≤ ∑ _j ∈ Finset.Ioc M_u M, (1 / (M_u : ℝ)) := Finset.sum_le_sum hterm_t
              _ = ((Finset.Ioc M_u M).card : ℝ) * (1 / (M_u : ℝ)) := by simp
              _ ≤ 2000 := by
                  rw [Nat.card_Ioc]
                  have hMMu : M - M_u ≤ 2000 * M_u := by dsimp only [M_u]; omega
                  have hMMu_r : ((M - M_u : ℕ) : ℝ) ≤ 2000 * (M_u : ℝ) := by exact_mod_cast hMMu
                  calc ((M - M_u : ℕ) : ℝ) * (1 / (M_u : ℝ))
                      ≤ (2000 * (M_u : ℝ)) * (1 / (M_u : ℝ)) :=
                        mul_le_mul_of_nonneg_right hMMu_r (by positivity)
                    _ = 2000 := by field_simp
          calc (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4))
              ≤ ∑ j ∈ Finset.Icc Y₁ M_u ∪ Finset.Ioc M_u M,
                  ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ ↦ by positivity)
            _ = (∑ i ∈ Finset.Icc Y₁ M_u, ((c2_val ^ 3 * (b i : ℝ)) / (i : ℝ) ^ 4)) +
                  (∑ j ∈ Finset.Ioc M_u M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) :=
                Finset.sum_union hdisj_u
            _ ≤ (∑ i ∈ Finset.Icc Y₁ M_u, ((c2_val ^ 3 * (b i : ℝ)) / (i : ℝ) ^ 4)) + 2000 := by linarith
        have h1 := mul_le_mul_of_nonneg_left hsplit_MuM (show 0 ≤ du * uc3 by positivity)
        linarith
      rw [← Finset.mul_sum]
      have hm1 := mul_le_mul_of_nonneg_left hi_swap_bound hdt_pos.le
      have hm2 := mul_le_mul_of_nonneg_left (by linarith :
        dt * du * uc3 * (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) -
          (2 + 2 * dt + 2000 * dt * du * uc3) ≤
        ∑ j ∈ Finset.Icc Y₁ M,
          (((It j).card : ℝ) * (∑ i ∈ Iu j, ((c2_val ^ 3 * (b i : ℝ)) / (j : ℝ) ^ 6))))
        (show 0 ≤ 1 / e ^ 2 by positivity)
      linarith
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at htan_J
    have hbj_le_inv_j :
        (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) ≤
          ∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ)) := by
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      have hj_I := Finset.mem_Icc.1 hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hbj_up := hc2b_upper j (by omega) (hj_I.2.trans (by omega))
      calc (c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4
          ≤ (j : ℝ) ^ 3 / (j : ℝ) ^ 4 := div_le_div_of_nonneg_right hbj_up (by positivity)
        _ = 1 / (j : ℝ) := by have hj_ne := hj_pos.ne'; field_simp
    have hMu_sub_sum :
        (∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ))) ≤ ∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hj.2.trans hMu_le_M⟩)
        (fun _ _ _ ↦ by positivity)
    have he_cancel : (1 / e ^ 2) * dt * du * (1 + tc3 - uc3) = (1 / e) * dt * du := by
      have : 1 + tc3 - uc3 = e := by linarith [he_eq]
      rw [this]
      have he_ne := he_pos.ne'; field_simp
    have hbj_cancel :
        (1 / e ^ 2) * dt * du * (1 + tc3 - uc3) *
            (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) ≤
          (1 / e) * dt * du * (∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ))) := by
      rw [he_cancel]
      exact mul_le_mul_of_nonneg_left hbj_le_inv_j (by positivity)
    have hjBox_eq : ((jBoxTerm pt pu : ℚ) : ℝ) = (1 / e) * dt * du := by
      unfold jBoxTerm; dsimp only [dt, du, e]; push_cast; ring
    have hmain_sub := mul_le_mul_of_nonneg_left hMu_sub_sum
      (show 0 ≤ (1 / e) * dt * du by positivity)
    have hjErr_le :
        (2 / e) * (2 * (dt + du + 1)) +
          (1 / e ^ 2) * (2 * (dt + du + 1)) +
          (1 / e ^ 2) * (2 * (512 : ℝ) ^ 4 + 64 * du * (pt.2 : ℝ) ^ 5 + 512 * dt * du * tc3) +
          (1 / e ^ 2) * (2 + 2 * dt + 2000 * dt * du * uc3) ≤
        jBoxErr pt pu := by
      unfold jBoxErr
      dsimp only [dt, du, e, tc3, uc3]
      have hdt_nn : 0 ≤ (1 / e ^ 2) * (2 * dt) := by positivity
      linarith only [hdt_nn]
    have hbj_dist :
        (1 / e ^ 2) * dt * du * (1 + tc3 - uc3) *
            (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) =
          (1 / e ^ 2) * dt * du *
              (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) +
            (1 / e ^ 2) * dt * du * tc3 *
              (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) -
            (1 / e ^ 2) * dt * du * uc3 *
              (∑ j ∈ Finset.Icc Y₁ M, ((c2_val ^ 3 * (b j : ℝ)) / (j : ℝ) ^ 4)) := by
      ring
    have h2e :
        (2 / e) * dt * du * (∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ))) -
            (1 / e) * dt * du * (∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ))) =
          (1 / e) * dt * du * (∑ j ∈ Finset.Icc Y₁ M, (1 / (j : ℝ))) := by
      ring
    have htan_J_rhs :
        (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ It j, ∑ i ∈ Iu j,
          (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ)))) =
        (∑ j ∈ Finset.Icc Y₁ M,
          ∑ k ∈ Finset.Ioc ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊,
            ∑ i ∈ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊,
              (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ)))) := rfl
    rw [htan_J_rhs] at htan_J
    rw [hjBox_eq]
    linarith only [htan_J, hJ1, hJ2, hJ3, hJ4, hbj_cancel, hbj_dist, h2e, hmain_sub, hjErr_le]
  have hsum_J_boxes :
      (J_shell_rat : ℝ) * (∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ))) -
          (jTShells.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxErr pt pu)).sum)).sum ≤
        ∑ j ∈ Finset.Icc Y₁ M,
          (jTShells.map (fun pt ↦
            (jUShells.map (fun pu ↦
              ∑ k ∈ Finset.Ioc ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊,
                ∑ i ∈ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊,
                  (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ))))).sum)).sum := by
    rw [finset_sum_list_map_sum]
    have hrat_cast : (J_shell_rat : ℝ) =
        (jTShells.map (fun pt ↦
          (jUShells.map (fun pu ↦ ((jBoxTerm pt pu : ℚ) : ℝ))).sum)).sum := by
      unfold J_shell_rat
      rw [rat_cast_list_sum]
      congr 1
      apply List.map_congr_left
      intro pt _
      exact rat_cast_list_sum jUShells _
    rw [hrat_cast]
    have hpt_le : ∀ pt ∈ jTShells,
        (jUShells.map (fun pu ↦ ((jBoxTerm pt pu : ℚ) : ℝ))).sum *
            (∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ))) -
          (jUShells.map (fun pu ↦ jBoxErr pt pu)).sum ≤
        ∑ j ∈ Finset.Icc Y₁ M,
          (jUShells.map (fun pu ↦
            ∑ k ∈ Finset.Ioc ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊,
              ∑ i ∈ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊,
                (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ))))).sum := by
      intro pt hpt
      rw [finset_sum_list_map_sum]
      have hm := list_map_sum_le jUShells
        (fun pu ↦ ((jBoxTerm pt pu : ℚ) : ℝ) * (∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ))) -
          jBoxErr pt pu)
        (fun pu ↦ ∑ j ∈ Finset.Icc Y₁ M,
          ∑ k ∈ Finset.Ioc ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊,
            ∑ i ∈ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊,
              (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ))))
        (fun pu hpu ↦ hB_box pt hpt pu hpu)
      rw [list_map_sum_sub, list_map_mul_const] at hm
      exact hm
    have hm_all := list_map_sum_le jTShells _ _ hpt_le
    rw [list_map_sum_sub, list_map_mul_const] at hm_all
    exact hm_all
  have hmul_J := mul_le_mul_of_nonneg_left hsum_J_boxes (pow_nonneg hc₂_pos.le 3)
  have hpack_J :
      c2_val ^ 3 *
        (∑ j ∈ Finset.Icc Y₁ M,
          (jTShells.map (fun pt ↦
            (jUShells.map (fun pu ↦
              ∑ k ∈ Finset.Ioc ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊,
                ∑ i ∈ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊,
                  (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ))))).sum)).sum) ≤
      ∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
        ∑ i ∈ Finset.Icc Y₀ (j - 1), (1 / ((b k + b j - b i : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj ↦ ?_)
    have hj_I := Finset.mem_Icc.1 hj
    rw [← list_map_const_mul]
    have h_inner_u : ∀ pt ∈ jTShells,
        c2_val ^ 3 *
          (jUShells.map (fun pu ↦
            ∑ k ∈ Finset.Ioc ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊,
              ∑ i ∈ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊,
                (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ))))).sum ≤
        ∑ k ∈ Finset.Ioc ⌊(pt.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pt.2 : ℝ) * (j : ℝ)⌋₊,
          ∑ i ∈ Finset.Icc Y₀ (j - 1), (1 / ((b k + b j - b i : ℕ) : ℝ)) := by
      intro pt _
      rw [← finset_sum_list_map_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ ↦ ?_)
      rw [← list_map_const_mul]
      have hcancel_c2 : ∀ pu ∈ jUShells,
          c2_val ^ 3 * ∑ i ∈ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊,
            (1 / (c2_val ^ 3 * ((b k + b j - b i : ℕ) : ℝ))) ≤
          ∑ i ∈ Finset.Ioc ⌊(pu.1 : ℝ) * (j : ℝ)⌋₊ ⌊(pu.2 : ℝ) * (j : ℝ)⌋₊,
            (1 / ((b k + b j - b i : ℕ) : ℝ)) := by
        intro pu _
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl (fun i _ ↦ ?_))
        have hc_ne := (pow_pos hc₂_pos 3).ne'
        field_simp
      have hu1 := list_map_sum_le jUShells _ _ hcancel_c2
      have hu2 := list_shell_sum_le (l := jUShells) (lo := 1 / 2000) (hi := 1999 / 2000) (j := j)
        (by norm_num) (g := fun i ↦ 1 / ((b k + b j - b i : ℕ) : ℝ))
        (fun _ ↦ by positivity) jUShells_valid jUShells_pairwise
      have hsub_u_Icc :
          Finset.Ioc ⌊((1 / 2000 : ℚ) : ℝ) * (j : ℝ)⌋₊ ⌊((1999 / 2000 : ℚ) : ℝ) * (j : ℝ)⌋₊ ⊆
            Finset.Icc Y₀ (j - 1) := by
        intro i hi
        rw [Finset.mem_Ioc] at hi; rw [Finset.mem_Icc]
        have h1 : ((1 / 2000 : ℚ) : ℝ) * (j : ℝ) < (i : ℝ) :=
          (Nat.floor_lt (mul_nonneg (by norm_num) (Nat.cast_nonneg j))).1 hi.1
        have h2 : (i : ℝ) ≤ ((1999 / 2000 : ℚ) : ℝ) * (j : ℝ) :=
          (Nat.le_floor_iff (mul_nonneg (by norm_num) (Nat.cast_nonneg j))).1 hi.2
        have hj_Y0_r : ((2000 * (Y₀ + 2) : ℕ) : ℝ) ≤ (j : ℝ) := by
          exact_mod_cast (hY₁_Y0.trans hj_I.1)
        push_cast at h1 h2 hj_Y0_r
        have hi_gt : ((Y₀ + 2 : ℕ) : ℝ) < (i : ℝ) := by push_cast; linarith
        have hi_lt : (i : ℝ) < (j : ℝ) := by linarith
        have hnat1 : Y₀ + 2 < i := by exact_mod_cast hi_gt
        have hnat2 : i < j := by exact_mod_cast hi_lt
        omega
      exact (hu1.trans hu2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_u_Icc (fun _ _ _ ↦ by positivity))
    have ht1 := list_map_sum_le jTShells _ _ h_inner_u
    have ht2 := list_shell_sum_le (l := jTShells) (lo := 1) (hi := 512) (j := j)
      zero_le_one
      (g := fun k ↦ ∑ i ∈ Finset.Icc Y₀ (j - 1), (1 / ((b k + b j - b i : ℕ) : ℝ)))
      (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ by positivity))
      (fun pt hpt ↦ by
        have hv := jTShells_valid pt hpt
        exact ⟨le_trans (by norm_num) hv.1, hv.2.1, hv.2.2⟩)
      jTShells_pairwise
    have hfl1 : ⌊((1 : ℚ) : ℝ) * (j : ℝ)⌋₊ = j := by push_cast; simp
    have hfl512 : ⌊((512 : ℚ) : ℝ) * (j : ℝ)⌋₊ = 512 * j := by
      have : ((512 : ℚ) : ℝ) * (j : ℝ) = ((512 * j : ℕ) : ℝ) := by push_cast; rfl
      rw [this, Nat.floor_natCast]
    rw [hfl1, hfl512] at ht2
    exact ht1.trans ht2
  unfold C_J_const
  dsimp only [M, M_u] at hmul_J hpack_J
  rw [mul_sub, ← mul_assoc] at hmul_J
  exact hmul_J.trans hpack_J

/-! ### Core Variational Contradiction at `c₁ = 11521 / 10000 < 53 / 46` -/

private noncomputable def c1_val : ℝ := 11521 / 10000

private lemma c1_val_pos : 0 < c1_val := by unfold c1_val; norm_num

private noncomputable def L_coef_val : ℝ :=
  c2_val ^ 3 * ((1 - 1 / 10000 : ℝ) * K_shell_val + (J_shell_rat : ℝ))

private noncomputable def C_upper_extra_val : ℝ :=
  (699 / 169 : ℝ) * Real.log (1 / c2_val) + 3

private noncomputable def C_lower_shift_fn (Y₁ : ℕ) : ℝ :=
  L_coef_val * (Real.log (2048000 : ℝ) + Real.log (Y₁ : ℝ)) + C_K_const + C_J_const

private lemma dist_L_rhs (a b k j s : ℝ) :
    (a * (b * k + j)) * s = a * b * k * s + a * j * s := by ring

private lemma sub_sub_add_eq (a b c d : ℝ) :
    a - b - (c + d) = a - (b + c + d) := by ring

private lemma add_sub_add_eq (a b c d : ℝ) :
    (a + b) - (c + d) = (a - c) + (b - d) := by ring

set_option maxHeartbeats 800000 in
/-- No infinite $B_3$ set `A ⊆ ℕ` can eventually satisfy
`11521 / 10000 ≤ |A ∩ [1, N]| / N^(1/3)` as `N → ∞`. -/
private theorem not_eventually_ge_11521_div_10000 {A : Set ℕ}
    (hA : NtupleCondition A 3) (hinf : A.Infinite) :
    ¬ ∀ᶠ N : ℕ in atTop,
        (11521 / 10000 : ℝ) ≤ ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) := by
  intro hev
  obtain ⟨A', hA', _hA'_inf, hA'_pos, hA'_nosum, hA'_ncard⟩ := clean_b3_subset hA hinf
  rcases eventually_atTop.1 hev with ⟨N₀, hN₀⟩
  have hc₁_pos := c1_val_pos
  have hc₂_pos := c2_val_pos
  let Y₀ : ℕ := max 60 (N₀ + 2)
  have hY₀_ge2 : 2 ≤ Y₀ := by dsimp only [Y₀]; omega
  have hrank_bound : ∀ {N_cut : ℕ},
      let S := (Finset.Icc 1 N_cut).filter (· ∈ A')
      ∀ (idx : Fin S.card), Y₀ ≤ idx.val + 1 →
        ((S.orderEmbOfFin rfl idx : ℕ) : ℝ) ≤ (((idx.val + 1 : ℕ) : ℝ) / c2_val) ^ 3 := by
    intro N_cut S idx hidx
    set r : ℕ := idx.val + 1
    set br : ℕ := S.orderEmbOfFin rfl idx
    have hr_ge60 : 60 ≤ r := (le_max_left 60 (N₀ + 2)).trans hidx
    have hr_ge_N0 : N₀ + 2 ≤ r := (le_max_right 60 (N₀ + 2)).trans hidx
    have hbr_mem : br ∈ S := S.orderEmbOfFin_mem rfl idx
    have hbr_Icc := Finset.mem_Icc.1 (Finset.mem_filter.1 hbr_mem).1
    by_cases hbr_small : br - 1 < N₀
    · have h1 : (br : ℝ) ≤ (r : ℝ) := by
        have : br ≤ r := by omega
        exact_mod_cast this
      have hr1 : (60 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge60
      have h2 : (r : ℝ) ≤ ((r : ℝ) / c2_val) ^ 3 := by
        unfold c2_val
        have : (r : ℝ) ^ 2 ≥ 60 ^ 2 := pow_le_pow_left₀ (by norm_num) hr1 2
        nlinarith
      exact h1.trans h2
    · push Not at hbr_small
      have hstrict : ∀ (m : ℕ) (hm : m < S.card), m + 1 ≤ S.orderEmbOfFin rfl ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero =>
          intro hm
          exact (Finset.mem_Icc.1 (Finset.mem_filter.1
            (S.orderEmbOfFin_mem rfl ⟨0, hm⟩)).1).1
        | succ m' ihm =>
          intro hm
          have hlt : S.orderEmbOfFin rfl ⟨m', by omega⟩ <
              S.orderEmbOfFin rfl ⟨m' + 1, hm⟩ :=
            (S.orderEmbOfFin rfl).strictMono (by show m' < m' + 1; omega)
          have hprev := ihm (by omega)
          omega
      have hr_le_br : r ≤ br := hstrict idx.val idx.isLt
      have hN_ge1 : 1 ≤ br - 1 := by omega
      have hcard_lt : (A' ∩ Icc 1 (br - 1)).ncard = idx.val := by
        rw [ncard_inter_Icc_eq_filter_card]
        have hsub_eq : (Finset.Icc 1 (br - 1)).filter (· ∈ A') =
            (Finset.univ.filter (fun j : Fin S.card ↦ j < idx)).image (S.orderEmbOfFin rfl) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨⟨hx1, hx2⟩, hxA'⟩
            have hxS : x ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hx1, by omega⟩, hxA'⟩
            have hx_range : x ∈ Set.range (S.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact hxS
            rcases hx_range with ⟨j, rfl⟩
            refine ⟨j, ?_, rfl⟩
            by_contra hge
            push Not at hge
            have : br ≤ S.orderEmbOfFin rfl j := (S.orderEmbOfFin rfl).monotone hge
            omega
          · rintro ⟨j, hj_lt, rfl⟩
            have hjS := S.orderEmbOfFin_mem rfl j
            have hjI := Finset.mem_Icc.1 (Finset.mem_filter.1 hjS).1
            have hlt_br : S.orderEmbOfFin rfl j < br := (S.orderEmbOfFin rfl).strictMono hj_lt
            exact ⟨⟨hjI.1, by omega⟩, (Finset.mem_filter.1 hjS).2⟩
        rw [hsub_eq, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective]
        have hset_eq : Finset.univ.filter (fun j : Fin S.card ↦ j < idx) = Finset.Iio idx := by
          ext j; simp [Finset.mem_Iio]
        rw [hset_eq, Fin.card_Iio]
      have hdens : c1_val ≤ ((A ∩ Icc 1 (br - 1)).ncard : ℝ) / ((br - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
        unfold c1_val; exact hN₀ (br - 1) hbr_small
      have hnc_A := hA'_ncard (br - 1)
      rw [hcard_lt] at hnc_A
      have hbrm1_pos : (0 : ℝ) < ((br - 1 : ℕ) : ℝ) := by exact_mod_cast hN_ge1
      have hrpow_pos : (0 : ℝ) < ((br - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_pos_of_pos hbrm1_pos _
      have hle_r : c1_val * ((br - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (r : ℝ) := by
        have h1 := (le_div_iff₀ hrpow_pos).1 hdens
        have h2 : ((A ∩ Icc 1 (br - 1)).ncard : ℝ) ≤ (r : ℝ) := by
          dsimp only [r]; exact_mod_cast hnc_A
        linarith
      have hcube : c1_val ^ 3 * ((br - 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 3 := by
        have h1 := pow_le_pow_left₀ (by positivity) hle_r 3
        rw [mul_pow, ← Real.rpow_natCast (((br - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul hbrm1_pos.le,
          show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        exact h1
      have hbr_le1 : (br : ℝ) ≤ (r : ℝ) ^ 3 / c1_val ^ 3 + 1 := by
        have hc1_3 : (0 : ℝ) < c1_val ^ 3 := pow_pos hc₁_pos 3
        have hdiv : ((br - 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 3 / c1_val ^ 3 :=
          (le_div_iff₀ hc1_3).2 (by rw [mul_comm]; exact hcube)
        rw [Nat.cast_sub (by omega : 1 ≤ br), Nat.cast_one] at hdiv
        linarith
      have hgap : (r : ℝ) ^ 3 / c1_val ^ 3 + 1 ≤ ((r : ℝ) / c2_val) ^ 3 := by
        unfold c1_val c2_val
        have hr60_r : (60 : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr_ge60) 3
        rw [div_pow]
        linarith
      exact hbr_le1.trans hgap

  have hκ13_pos : 0 < kappa_min ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos kappa_min_pos _
  obtain ⟨Y₁, hY₁_2048, hY₁_Y0, hdisc_err⟩ :
      ∃ Y₁ : ℕ, 2048 ≤ Y₁ ∧ 2000 * (Y₀ + 2) ≤ Y₁ ∧
        ∀ {j : ℕ}, Y₁ ≤ j →
          (((Y₀ + 1 : ℕ) : ℝ) / (kappa_min ^ (1 / 3 : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ))) ≤ 1 / 10000 := by
    obtain ⟨Y_disc, hY_disc⟩ :=
      exists_nat_gt (((10000 * ((Y₀ + 1 : ℕ) : ℝ)) / kappa_min ^ (1 / 3 : ℝ)) ^ 3)
    refine ⟨max (max 2048 (2000 * (Y₀ + 2))) (Y_disc + 1),
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), ?_⟩
    intro j hj
    have hj_gt : (((10000 * ((Y₀ + 1 : ℕ) : ℝ)) / kappa_min ^ (1 / 3 : ℝ)) ^ 3) < (j : ℝ) := by
      refine hY_disc.trans_le ?_
      have : Y_disc ≤ j := (Nat.le_succ Y_disc).trans ((le_max_right _ _).trans hj)
      exact_mod_cast this
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have h2048 : 2048 ≤ j := ((le_max_left _ _).trans (le_max_left _ _)).trans hj
      exact_mod_cast (by omega : 0 < j)
    have hj13_pos : 0 < (j : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hj_pos _
    have hbase : (10000 * ((Y₀ + 1 : ℕ) : ℝ)) / kappa_min ^ (1 / 3 : ℝ) ≤ (j : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hj_gt.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    rw [div_le_iff₀ (mul_pos hκ13_pos hj13_pos)]
    have hbm := (div_le_iff₀ hκ13_pos).1 hbase
    rw [mul_comm ((j : ℝ) ^ (1 / 3 : ℝ))] at hbm
    linarith

  have hcert : (699 / 169 : ℝ) + 2 / 1000 ≤ L_coef_val := by
    unfold L_coef_val c2_val
    exact b3_variational_cert_gt
  have hL_pos : 0 < L_coef_val := by linarith only [hcert]
  obtain ⟨R, hR_ge, hlogR_gt⟩ :
      ∃ R : ℕ, 2048000 * (Y₁ + 4) ≤ R ∧
        (|C_upper_extra_val| + |C_lower_shift_fn Y₁| + 10) * 1000 < Real.log (R : ℝ) := by
    obtain ⟨R_big, hR_big⟩ :=
      exists_nat_gt (Real.exp ((|C_upper_extra_val| + |C_lower_shift_fn Y₁| + 10) * 1000))
    refine ⟨max (2048000 * (Y₁ + 4)) (R_big + 1), le_max_left _ _, ?_⟩
    have hR_pos : (0 : ℝ) < ((max (2048000 * (Y₁ + 4)) (R_big + 1) : ℕ) : ℝ) := by
      have : 0 < max (2048000 * (Y₁ + 4)) (R_big + 1) := by omega
      exact_mod_cast this
    refine (Real.lt_log_iff_exp_lt hR_pos).2 (hR_big.trans_le ?_)
    have : R_big ≤ max (2048000 * (Y₁ + 4)) (R_big + 1) :=
      (Nat.le_succ R_big).trans (le_max_right _ _)
    exact_mod_cast this

  have hR_ge1 : 1 ≤ R := by omega
  obtain ⟨N_cut, hS_card_ge_R⟩ :
      ∃ N_cut : ℕ, R ≤ ((Finset.Icc 1 N_cut).filter (· ∈ A')).card := by
    let Nc : ℕ := max N₀ (Nat.ceil (((R + 2 : ℕ) : ℝ) / c1_val) ^ 3 + 1)
    refine ⟨Nc, ?_⟩
    have hNc_N0 : N₀ ≤ Nc := le_max_left _ _
    have hNc_pos : 1 ≤ Nc := by
      have : 1 ≤ Nat.ceil (((R + 2 : ℕ) : ℝ) / c1_val) ^ 3 + 1 := by omega
      exact this.trans (le_max_right _ _)
    have hdens : c1_val ≤ ((A ∩ Icc 1 Nc).ncard : ℝ) / (Nc : ℝ) ^ (1 / 3 : ℝ) := by
      unfold c1_val; exact hN₀ Nc hNc_N0
    have hrpow_pos : (0 : ℝ) < (Nc : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hNc_pos) _
    have h1 := (le_div_iff₀ hrpow_pos).1 hdens
    have hbase : (((R + 2 : ℕ) : ℝ) / c1_val) ≤ (Nc : ℝ) ^ (1 / 3 : ℝ) := by
      have hceil : (((R + 2 : ℕ) : ℝ) / c1_val) ≤ (Nat.ceil (((R + 2 : ℕ) : ℝ) / c1_val) : ℝ) :=
        Nat.le_ceil _
      have hpow : ((Nat.ceil (((R + 2 : ℕ) : ℝ) / c1_val) : ℝ)) ^ 3 ≤ (Nc : ℝ) := by
        have : Nat.ceil (((R + 2 : ℕ) : ℝ) / c1_val) ^ 3 ≤ Nc :=
          (Nat.le_succ _).trans (le_max_right _ _)
        exact_mod_cast this
      have hrp := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hrp
      exact hceil.trans hrp
    have hmul : ((R + 2 : ℕ) : ℝ) ≤ c1_val * (Nc : ℝ) ^ (1 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbase hc₁_pos.le
      rwa [mul_div_cancel₀ _ hc₁_pos.ne'] at this
    have hnc := hA'_ncard Nc
    rw [ncard_inter_Icc_eq_filter_card A' Nc] at hnc
    have hnc_r : ((A ∩ Icc 1 Nc).ncard : ℝ) ≤
        (((Finset.Icc 1 Nc).filter (· ∈ A')).card : ℝ) + 1 := by exact_mod_cast hnc
    have hR2 : ((R + 2 : ℕ) : ℝ) ≤ (((Finset.Icc 1 Nc).filter (· ∈ A')).card : ℝ) + 1 := by
      linarith
    have hR2_nat : R + 2 ≤ ((Finset.Icc 1 Nc).filter (· ∈ A')).card + 1 := by exact_mod_cast hR2
    omega

  let S_fin := (Finset.Icc 1 N_cut).filter (· ∈ A')
  have hS_fin_ge : R ≤ S_fin.card := hS_card_ge_R
  let b : ℕ → ℕ := fun r ↦
    if h : 1 ≤ r ∧ r ≤ R then S_fin.orderEmbOfFin rfl ⟨r - 1, by omega⟩ else 0
  have hb_mem : ∀ r ∈ Finset.Icc 1 R, b r ∈ A' := fun r hr ↦ by
    have hr' := Finset.mem_Icc.1 hr
    dsimp only [b]; simp only [hr', and_self, ↓reduceDIte]
    exact (Finset.mem_filter.1 (S_fin.orderEmbOfFin_mem rfl _)).2
  have hb_mono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ < r₂ → r₂ ≤ R → b r₁ < b r₂ := by
    intro r₁ r₂ hr1 h12 hr2
    have h1 : 1 ≤ r₁ ∧ r₁ ≤ R := ⟨hr1, by omega⟩
    have h2 : 1 ≤ r₂ ∧ r₂ ≤ R := ⟨by omega, hr2⟩
    dsimp only [b]; simp only [h1, h2, and_self, ↓reduceDIte]
    exact (S_fin.orderEmbOfFin rfl).strictMono (by show r₁ - 1 < r₂ - 1; omega)
  have hb_pos : ∀ r ∈ Finset.Icc 1 R, 1 ≤ b r := fun r hr ↦ hA'_pos _ (hb_mem r hr)
  have hb_diff_ge : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ R → r₂ - r₁ ≤ b r₂ - b r₁ := by
    intro r₁ r₂ hr1 hle hr2
    have hrec : ∀ d : ℕ, r₁ + d ≤ R → d ≤ b (r₁ + d) - b r₁ := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d' ih =>
        intro hdR
        have hprev := ih (by omega)
        have hlt := hb_mono (r₁ + d') (r₁ + (d' + 1)) (by omega) (by omega) hdR
        have hle1 : b r₁ ≤ b (r₁ + d') := by
          rcases eq_or_lt_of_le (Nat.le_add_right r₁ d') with heq | hlt0
          · rw [← heq]
          · exact (hb_mono r₁ (r₁ + d') hr1 hlt0 (by omega)).le
        omega
    have := hrec (r₂ - r₁) (by omega)
    rwa [Nat.add_sub_of_le hle] at this
  have hb_upper : ∀ r : ℕ, Y₀ ≤ r → r ≤ R → (b r : ℝ) ≤ ((r : ℝ) / c2_val) ^ 3 := by
    intro r hrY hrR
    have hr1 : 1 ≤ r := (by omega : 1 ≤ Y₀).trans hrY
    have hr_cond : 1 ≤ r ∧ r ≤ R := ⟨hr1, hrR⟩
    dsimp only [b]; simp only [hr_cond, and_self, ↓reduceDIte]
    have h1 := hrank_bound (N_cut := N_cut) ⟨r - 1, by omega⟩ (by show Y₀ ≤ (r - 1) + 1; omega)
    have hr_sub : r - 1 + 1 = r := by omega
    simpa [hr_sub] using h1
  have hc2b_upper : ∀ r : ℕ, Y₀ ≤ r → r ≤ R → c2_val ^ 3 * (b r : ℝ) ≤ (r : ℝ) ^ 3 := by
    intro r hrY hrR
    have h1 := mul_le_mul_of_nonneg_left (hb_upper r hrY hrR) (pow_nonneg hc₂_pos.le 3)
    rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero 3 hc₂_pos.ne')] at h1

  let Tri := ((Finset.Icc 1 R ×ˢ Finset.Icc 1 R) ×ˢ Finset.Icc 1 R).filter
    (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1 < t.1.2 ∧ t.1.2 < t.2)
  have hbudget := b3_joint_harmonic_budget hA' hA'_pos hA'_nosum hR_ge1 b hb_mem hb_mono
  have hbudget_R :
      (∑ t ∈ Tri,
        (1 / ((b t.2 - b t.1.2 + b t.1.1 : ℕ) : ℝ) +
          P_opt ((b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ)) +
          1 / ((b t.2 + b t.1.2 - b t.1.1 : ℕ) : ℝ))) ≤
        (699 / 169 : ℝ) * Real.log (R : ℝ) + C_upper_extra_val := by
    have hbR1 : (1 : ℝ) ≤ (b R : ℝ) := by
      exact_mod_cast (hb_pos R (Finset.mem_Icc.2 ⟨hR_ge1, le_rfl⟩))
    have hbR_up := hb_upper R (by omega) le_rfl
    have hlog_bR : Real.log (b R : ℝ) ≤ 3 * Real.log (R : ℝ) + 3 * Real.log (1 / c2_val) := by
      have h1 := Real.log_le_log (by positivity) hbR_up
      rw [Real.log_pow, div_eq_mul_one_div,
        Real.log_mul (by exact_mod_cast (by omega : R ≠ 0)) (one_div_ne_zero hc₂_pos.ne')] at h1
      push_cast at h1; linarith
    have hbudget' :
        (∑ t ∈ Tri,
          (1 / ((b t.2 - b t.1.2 + b t.1.1 : ℕ) : ℝ) +
            P_opt ((b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ)) +
            1 / ((b t.2 + b t.1.2 - b t.1.1 : ℕ) : ℝ))) ≤
          (1 + lam_opt) * Real.log (b R : ℝ) + 3 := hbudget
    have hlam_val : 1 + lam_opt = (233 / 169 : ℝ) := by unfold lam_opt; norm_num
    rw [hlam_val] at hbudget'
    unfold C_upper_extra_val
    linarith only [hbudget', hlog_bR]

  let M : ℕ := R / 512
  let M_u : ℕ := M / 2000
  have hY₁_le_Mu : Y₁ ≤ M_u := by dsimp only [M_u, M]; omega
  have h512M_le_R : 512 * M ≤ R := Nat.mul_div_le R 512

  let SubTri := ((Finset.Icc 1 R ×ˢ Finset.Icc Y₁ M) ×ˢ Finset.Icc 1 R).filter
    (fun t : (ℕ × ℕ) × ℕ ↦
      Y₀ ≤ t.1.1 ∧ t.1.1 < t.1.2 ∧ t.1.2 < t.2 ∧ t.2 ≤ 512 * t.1.2)
  have hSub_sub_Tri : SubTri ⊆ Tri := by
    intro t ht
    simp only [SubTri, Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1, ⟨by omega, by omega⟩⟩, ht.1.2⟩, ht.2.2.1, ht.2.2.2.1⟩
  have htri_ge_sub :
      (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
        ∑ i ∈ Finset.Icc Y₀ (j - 2),
          (1 / ((b k - b j + b i : ℕ) : ℝ) +
            P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ)))) +
      (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
        ∑ i ∈ Finset.Icc Y₀ (j - 1),
          (1 / ((b k + b j - b i : ℕ) : ℝ))) ≤
      ∑ t ∈ Tri,
        (1 / ((b t.2 - b t.1.2 + b t.1.1 : ℕ) : ℝ) +
          P_opt ((b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ)) +
          1 / ((b t.2 + b t.1.2 - b t.1.1 : ℕ) : ℝ)) := by
    have hnonneg_all : ∀ t : (ℕ × ℕ) × ℕ,
        0 ≤ 1 / ((b t.2 - b t.1.2 + b t.1.1 : ℕ) : ℝ) +
          P_opt ((b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ)) +
          1 / ((b t.2 + b t.1.2 - b t.1.1 : ℕ) : ℝ) := fun t ↦ by
      have := P_opt_nonneg ((b t.1.1 : ℝ) + (b t.1.2 : ℝ) - (b t.2 : ℝ))
      positivity
    have hstep1 := Finset.sum_le_sum_of_subset_of_nonneg hSub_sub_Tri
      (fun t _ _ ↦ hnonneg_all t)
    let Box := (Finset.Icc Y₁ M).biUnion (fun j ↦
      (Finset.Ioc j (512 * j)).biUnion (fun k ↦
        (Finset.Icc Y₀ (j - 1)).image (fun i ↦ ((i, j), k))))
    have hBox_eq : Box = SubTri := by
      ext ⟨⟨i, j⟩, k⟩
      simp only [Box, SubTri, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ioc,
        Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨j', hj', k', hk', i', hi', ⟨rfl, rfl⟩, rfl⟩
        refine ⟨⟨⟨⟨by omega, by omega⟩, hj'⟩, ⟨by omega, by omega⟩⟩, hi'.1, by omega, hk'.1, hk'.2⟩
      · rintro ⟨⟨⟨_, hj⟩, _⟩, hiY, hij, hjk, hk512⟩
        exact ⟨j, hj, k, ⟨hjk, hk512⟩, i, ⟨hiY, by omega⟩, ⟨rfl, rfl⟩, rfl⟩
    have hBox_sum : ∀ f : ((ℕ × ℕ) × ℕ) → ℝ,
        (∑ t ∈ SubTri, f t) =
          ∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
            ∑ i ∈ Finset.Icc Y₀ (j - 1), f ((i, j), k) := by
      intro f
      rw [← hBox_eq]
      dsimp only [Box]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl (fun k _ ↦ ?_)
          rw [Finset.sum_image]
          intro i₁ _ i₂ _ heq
          simpa using heq
        · intro k₁ _ k₂ _ hk_ne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          rcases Finset.mem_image.1 ht1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.1 ht2 with ⟨_, _, heq⟩
          exact hk_ne (congr_arg Prod.snd heq).symm
      · intro j₁ _ j₂ _ hj_ne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_biUnion.1 ht1 with ⟨_, _, ht1'⟩
        rcases Finset.mem_image.1 ht1' with ⟨_, _, rfl⟩
        rcases Finset.mem_biUnion.1 ht2 with ⟨_, _, ht2'⟩
        rcases Finset.mem_image.1 ht2' with ⟨_, _, heq⟩
        exact hj_ne (congr_arg (fun x : (ℕ × ℕ) × ℕ ↦ x.1.2) heq).symm
    rw [hBox_sum] at hstep1
    have hsplit_inner :
        (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
          ∑ i ∈ Finset.Icc Y₀ (j - 1),
            (1 / ((b k - b j + b i : ℕ) : ℝ) +
              P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ)) +
              1 / ((b k + b j - b i : ℕ) : ℝ))) =
        (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
          ∑ i ∈ Finset.Icc Y₀ (j - 1),
            (1 / ((b k - b j + b i : ℕ) : ℝ) +
              P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ)))) +
        (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
          ∑ i ∈ Finset.Icc Y₀ (j - 1),
            (1 / ((b k + b j - b i : ℕ) : ℝ))) := by
      simp only [Finset.sum_add_distrib]
    have hdrop_jm1 :
        (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
          ∑ i ∈ Finset.Icc Y₀ (j - 2),
            (1 / ((b k - b j + b i : ℕ) : ℝ) +
              P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ)))) ≤
        (∑ j ∈ Finset.Icc Y₁ M, ∑ k ∈ Finset.Ioc j (512 * j),
          ∑ i ∈ Finset.Icc Y₀ (j - 1),
            (1 / ((b k - b j + b i : ℕ) : ℝ) +
              P_opt ((b i : ℝ) + (b j : ℝ) - (b k : ℝ)))) := by
      refine Finset.sum_le_sum (fun j _ ↦ Finset.sum_le_sum (fun k _ ↦ ?_))
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun i _ _ ↦ add_nonneg (by positivity) (P_opt_nonneg _))
    linarith

  have hK_lower := k_sum_lower_bound hA'_nosum hY₀_ge2 hY₁_2048 (by omega) hR_ge hdisc_err
    b hb_mem hb_pos hb_mono hb_diff_ge hb_upper hc2b_upper
  have hJ_lower := j_sum_lower_bound hY₁_2048 hY₁_Y0 hR_ge b hb_mono hc2b_upper

  have hharm_lower :
      Real.log (R : ℝ) - (Real.log (2048000 : ℝ) + Real.log (Y₁ : ℝ)) ≤
        ∑ j ∈ Finset.Icc Y₁ M_u, (1 / (j : ℝ)) := by
    have h1 := log_sub_le_sum_Icc_inv (by omega : 1 ≤ Y₁) hY₁_le_Mu
    have hMu_ge : (R : ℝ) / 2048000 ≤ ((M_u + 1 : ℕ) : ℝ) := by
      have hnat : R ≤ 2048000 * (M_u + 1) := by dsimp only [M_u, M]; omega
      have hr : (R : ℝ) ≤ 2048000 * ((M_u + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hlog_ge : Real.log (R : ℝ) - Real.log (2048000 : ℝ) ≤ Real.log ((M_u + 1 : ℕ) : ℝ) := by
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_ge1
      rw [← Real.log_div hR_pos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) hMu_ge
    linarith
  have hcomb_lower :
      L_coef_val * Real.log (R : ℝ) - C_lower_shift_fn Y₁ ≤
        (699 / 169 : ℝ) * Real.log (R : ℝ) + C_upper_extra_val := by
    have h1 := mul_le_mul_of_nonneg_left hharm_lower hL_pos.le
    dsimp only [M_u, M] at h1 htri_ge_sub
    rw [mul_sub] at h1
    have h1_rhs :
        L_coef_val * (∑ j ∈ Finset.Icc Y₁ ((R / 512) / 2000), (1 / (j : ℝ))) =
          c2_val ^ 3 * (1 - 1 / 10000 : ℝ) * K_shell_val *
              (∑ j ∈ Finset.Icc Y₁ ((R / 512) / 2000), (1 / (j : ℝ))) +
            c2_val ^ 3 * (J_shell_rat : ℝ) *
              (∑ j ∈ Finset.Icc Y₁ ((R / 512) / 2000), (1 / (j : ℝ))) :=
      dist_L_rhs (c2_val ^ 3) (1 - 1 / 10000 : ℝ) K_shell_val (J_shell_rat : ℝ) _
    rw [h1_rhs] at h1
    have h2 := sub_le_sub_right h1 (C_K_const + C_J_const)
    rw [sub_sub_add_eq, add_sub_add_eq] at h2
    exact (h2.trans (add_le_add hK_lower hJ_lower)).trans (htri_ge_sub.trans hbudget_R)
  have hgap_log : (2 / 1000 : ℝ) * Real.log (R : ℝ) ≤ C_upper_extra_val + C_lower_shift_fn Y₁ := by
    have hmc := mul_le_mul_of_nonneg_right hcert
      (Real.log_nonneg (x := (R : ℝ)) (by exact_mod_cast hR_ge1))
    have hcd : ((699 / 169 : ℝ) + 2 / 1000) * Real.log (R : ℝ) =
        (699 / 169 : ℝ) * Real.log (R : ℝ) + (2 / 1000 : ℝ) * Real.log (R : ℝ) := by
      ring
    linarith only [hmc, hcd, hcomb_lower]
  have habs1 : C_upper_extra_val ≤ |C_upper_extra_val| := le_abs_self _
  have habs2 : C_lower_shift_fn Y₁ ≤ |C_lower_shift_fn Y₁| := le_abs_self _
  have hnn1 : 0 ≤ |C_upper_extra_val| := abs_nonneg _
  have hnn2 : 0 ≤ |C_lower_shift_fn Y₁| := abs_nonneg _
  linarith only [hlogR_gt, hgap_log, habs1, habs2, hnn1, hnn2]

/-! ### Exported Flagship Theorems (`ℝ` and `ENNReal`) -/

/-- Explicit `IsBoundedUnder` verification for the $B_3$ scaled counting function in `ℝ`,
ensuring `Filter.atTop.liminf` on `ConditionallyCompleteLattice ℝ` never evaluates a junk `sSup`. -/
theorem erdos_41.variants.b3_density_isBoundedUnder (A : Set ℕ)
    (h_triple : NtupleCondition A 3) :
    IsBoundedUnder (· ≤ ·) atTop
        (fun N : ℕ ↦ ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) ∧
      IsBoundedUnder (· ≥ ·) atTop
        (fun N : ℕ ↦ ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) := by
  constructor
  · refine ⟨6, eventually_atTop.2 ⟨1, fun N hN ↦ b3_density_le_six h_triple hN⟩⟩
  · refine ⟨0, eventually_atTop.2 ⟨1, fun N _ ↦
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩⟩

/-- **Theorem 2 (`FormalConjectures/ErdosProblems/41.lean` Verbatim `ℝ` Signature):**
For every infinite $B_3$ set `A ⊆ ℕ` (`NtupleCondition A 3`),
`liminf_{N → ∞} |A ∩ [1, N]| / N^(1/3) < 53 / 46`. -/
theorem erdos_41.variants.liminf_lt_53_div_46 (A : Set ℕ)
    (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N : ℕ ↦ ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) <
      53 / 46 := by
  have hnot_ev := not_eventually_ge_11521_div_10000 h_triple h_infinite
  have hfreq : ∃ᶠ N : ℕ in atTop,
      ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) ≤ (11521 / 10000 : ℝ) := by
    rw [Filter.not_eventually] at hnot_ev
    exact hnot_ev.mono (fun N hN ↦ le_of_lt (lt_of_not_ge hN))
  have hbdd := (erdos_41.variants.b3_density_isBoundedUnder A h_triple).2
  have hle : Filter.atTop.liminf
      (fun N : ℕ ↦ ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) ≤ 11521 / 10000 :=
    Filter.liminf_le_of_frequently_le hfreq hbdd
  exact lt_of_le_of_lt hle (by norm_num)

/-- **Theorem 2 (`ENNReal` Normalization):**
For every infinite $B_3$ set `A ⊆ ℕ` (`NtupleCondition A 3`),
`liminf_{N → ∞} ENNReal.ofReal (|A ∩ [1, N]| / N^(1/3)) < ENNReal.ofReal (53 / 46)`. -/
theorem erdos_41.variants.ennreal_liminf_lt_53_div_46 (A : Set ℕ)
    (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf
        (fun N : ℕ ↦ ENNReal.ofReal (((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ))) <
      ENNReal.ofReal (53 / 46) := by
  have hnot_ev := not_eventually_ge_11521_div_10000 h_triple h_infinite
  have hfreq : ∃ᶠ N : ℕ in atTop,
      ENNReal.ofReal (((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) ≤
        ENNReal.ofReal (11521 / 10000 : ℝ) := by
    rw [Filter.not_eventually] at hnot_ev
    exact hnot_ev.mono (fun N hN ↦ ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_not_ge hN)))
  have hle : Filter.atTop.liminf
      (fun N : ℕ ↦ ENNReal.ofReal (((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ))) ≤
      ENNReal.ofReal (11521 / 10000 : ℝ) :=
    liminf_le_of_frequently_le' hfreq
  exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))

end Erdos41
