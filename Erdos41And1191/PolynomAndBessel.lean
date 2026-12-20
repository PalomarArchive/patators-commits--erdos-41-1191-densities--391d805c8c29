/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos41And1191.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Sidon / $1$-Golomb Equivalence, Lagrange `ℚ[X]` Kernel Extraction, and Multi-Block Bessel Orthogonality

Proves:
- `IsSidon.isGolombRuler_one`: every Sidon set `A ⊆ ℕ` is a `1`-Golomb ruler (`IsGolombRuler 1 A`);
- `Erdos1191.erdos_1191.variants.lagrange_sq_polynomial_iff` (*Theorem 3(b)*); and
- `Erdos1191.erdos_1191.variants.multi_block_bessel` (*Theorem 4(c)*).
-/

@[expose] public section

open Finset

lemma IsSidon.isGolombRuler_one {A : Set ℕ} (hA : IsSidon A) : IsGolombRuler 1 A := by
  intro d _hd
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
  rcases h₁ with ⟨ha₁, hb₁, hlt₁, hsub₁⟩
  rcases h₂ with ⟨ha₂, hb₂, hlt₂, hsub₂⟩
  dsimp only at ha₁ hb₁ hlt₁ hsub₁ ha₂ hb₂ hlt₂ hsub₂
  have hsum : a₁ + b₂ = a₂ + b₁ := by omega
  rcases hA a₁ ha₁ a₂ ha₂ b₂ hb₂ b₁ hb₁ hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · omega

namespace Erdos1191

/-- Helper: cardinality of strict lower-triangular pairs `{(a, b) ∈ S × S : b < a}` is `S.card.choose 2`. -/
lemma card_strictPairs_eq_choose_two (S : Finset ℕ) :
    ((S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.2 < p.1)).card = Nat.choose S.card 2 := by
  let L := (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.2 < p.1)
  let U := (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  let D := (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.1 = p.2)
  have hU_card : U.card = L.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [U, L, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by cases p; rfl⟩
      simp only [U, L, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hD_card : D.card = S.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [D, mem_filter, mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [D, mem_filter] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
    · intro a ha
      refine ⟨(a, a), ?_, rfl⟩
      simp only [D, mem_filter, mem_product]
      exact ⟨⟨ha, ha⟩, trivial⟩
  have hdisj_LU : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro p hpL hpU
    simp only [L, U, mem_filter] at hpL hpU
    omega
  have hdisj_LUD : Disjoint (L ∪ U) D := by
    rw [Finset.disjoint_left]
    intro p hpLU hpD
    simp only [L, U, D, mem_union, mem_filter] at hpLU hpD
    rcases hpLU with hpL | hpU <;> omega
  have hunion : (L ∪ U) ∪ D = S ×ˢ S := by
    ext p
    simp only [L, U, D, mem_union, mem_filter, mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy p.2 p.1 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq.symm⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
  have htot : 2 * L.card + S.card = S.card * S.card := by
    have h1 : ((L ∪ U) ∪ D).card = (S ×ˢ S).card := congr_arg Finset.card hunion
    rw [card_union_of_disjoint hdisj_LUD, card_union_of_disjoint hdisj_LU,
      hU_card, hD_card, card_product] at h1
    omega
  rw [Nat.choose_two_right]
  have hmul : S.card * (S.card - 1) = L.card * 2 := by
    cases hS : S.card with
    | zero =>
        rw [hS] at htot
        omega
    | succ m =>
        rw [hS] at htot
        calc (m + 1) * (m + 1 - 1) = (m + 1) * (m + 1) - (m + 1) := by
              simp [Nat.mul_succ]
          _ = L.card * 2 := by omega
  rw [hmul, Nat.mul_div_cancel _ (by norm_num)]

/-- **Theorem 3(b) (Unscaled `ℚ[X]` Squared-Polynomial Equivalence):** -/
theorem erdos_1191.variants.lagrange_sq_polynomial_iff {L g : ℕ} (_hL : 2 ≤ L) (r : ℕ → ℕ) :
    (∀ P : Polynomial ℚ,
      (∑ d ∈ Finset.Icc 1 (L - 1), (r d : ℝ) * ((P.eval (d : ℚ) : ℚ) : ℝ) ^ 2) ≤
        (g : ℝ) * ∑ d ∈ Finset.Icc 1 (L - 1), ((P.eval (d : ℚ) : ℚ) : ℝ) ^ 2) ↔
    (∀ d ∈ Finset.Icc 1 (L - 1), r d ≤ g) := by
  constructor
  · intro hpoly d₀ hd₀
    let S : Finset ℕ := (Finset.Icc 1 (L - 1)).erase d₀
    let P : Polynomial ℚ := ∏ j ∈ S, (Polynomial.X - Polynomial.C (j : ℚ))
    have heval : ∀ d : ℕ, P.eval (d : ℚ) = ∏ j ∈ S, ((d : ℚ) - (j : ℚ)) := by
      intro d
      simp [P, Polynomial.eval_prod]
    have hzero : ∀ d ∈ Finset.Icc 1 (L - 1), d ≠ d₀ → P.eval (d : ℚ) = 0 := by
      intro d hd hne
      rw [heval]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hd⟩) (sub_self _)
    have hnonzero : P.eval (d₀ : ℚ) ≠ 0 := by
      rw [heval, Finset.prod_ne_zero_iff]
      intro j hj
      have hjne : j ≠ d₀ := (Finset.mem_erase.1 hj).1
      exact sub_ne_zero.2 (Nat.cast_injective.ne hjne.symm)
    have hpos : 0 < ((P.eval (d₀ : ℚ) : ℚ) : ℝ) ^ 2 := by
      have hreal_ne : ((P.eval (d₀ : ℚ) : ℚ) : ℝ) ≠ 0 := by
        exact_mod_cast hnonzero
      exact sq_pos_of_ne_zero hreal_ne
    have hspec := hpoly P
    have hlhs :
        (∑ d ∈ Finset.Icc 1 (L - 1), (r d : ℝ) * ((P.eval (d : ℚ) : ℚ) : ℝ) ^ 2) =
          (r d₀ : ℝ) * ((P.eval (d₀ : ℚ) : ℚ) : ℝ) ^ 2 := by
      refine Finset.sum_eq_single d₀ (fun d hd hne ↦ ?_) (fun hnot ↦ absurd hd₀ hnot)
      rw [hzero d hd hne]
      simp
    have hrhs :
        (∑ d ∈ Finset.Icc 1 (L - 1), ((P.eval (d : ℚ) : ℚ) : ℝ) ^ 2) =
          ((P.eval (d₀ : ℚ) : ℚ) : ℝ) ^ 2 := by
      refine Finset.sum_eq_single d₀ (fun d hd hne ↦ ?_) (fun hnot ↦ absurd hd₀ hnot)
      rw [hzero d hd hne]
      simp
    rw [hlhs, hrhs] at hspec
    have hle_real : (r d₀ : ℝ) ≤ (g : ℝ) := le_of_mul_le_mul_right hspec hpos
    exact Nat.cast_le.1 hle_real
  · intro hr P
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hr d hd)) (sq_nonneg _)

/-- **Theorem 4(c) (Multi-Block Sidon Bessel Orthogonality Inequality):** -/
theorem erdos_1191.variants.multi_block_bessel {A : Set ℕ} (hAsid : IsSidon A)
    {s : ℕ} (B : Fin s → Finset ℕ)
    (hBA : ∀ i : Fin s, (B i : Set ℕ) ⊆ A)
    (hcard : ∀ i : Fin s, 2 ≤ (B i).card)
    (hdisj : Pairwise (fun i j : Fin s ↦ Disjoint (B i) (B j)))
    (D : Finset ℕ)
    (hD : ∀ i : Fin s,
      (((B i) ×ˢ (B i)).filter (fun p : ℕ × ℕ ↦ p.2 < p.1)).image (fun p : ℕ × ℕ ↦ p.1 - p.2) ⊆ D)
    (w : ℕ → ℝ) :
    (∑ i : Fin s,
      (∑ d ∈ (((B i) ×ˢ (B i)).filter (fun p : ℕ × ℕ ↦ p.2 < p.1)).image
        (fun p : ℕ × ℕ ↦ p.1 - p.2), w d) ^ 2 /
      ((Nat.choose (B i).card 2 : ℕ) : ℝ)) ≤
      ∑ d ∈ D, (w d) ^ 2 := by
  let pairs : Fin s → Finset (ℕ × ℕ) :=
    fun i ↦ ((B i) ×ˢ (B i)).filter (fun p : ℕ × ℕ ↦ p.2 < p.1)
  let Di : Fin s → Finset ℕ := fun i ↦ (pairs i).image (fun p : ℕ × ℕ ↦ p.1 - p.2)
  have hinj : ∀ i : Fin s, Set.InjOn (fun p : ℕ × ℕ ↦ p.1 - p.2) (pairs i : Set (ℕ × ℕ)) := by
    intro i p₁ hp₁ p₂ hp₂ hsub
    dsimp only at hsub
    have hp₁' : p₁ ∈ pairs i := hp₁
    have hp₂' : p₂ ∈ pairs i := hp₂
    simp only [pairs, mem_filter, mem_product] at hp₁' hp₂'
    have ha₁ : p₁.1 ∈ A := hBA i hp₁'.1.1
    have hb₁ : p₁.2 ∈ A := hBA i hp₁'.1.2
    have ha₂ : p₂.1 ∈ A := hBA i hp₂'.1.1
    have hb₂ : p₂.2 ∈ A := hBA i hp₂'.1.2
    have hlt₁ : p₁.2 < p₁.1 := hp₁'.2
    have hlt₂ : p₂.2 < p₂.1 := hp₂'.2
    have hsum : p₁.1 + p₂.2 = p₂.1 + p₁.2 := by omega
    rcases hAsid p₁.1 ha₁ p₂.1 ha₂ p₂.2 hb₂ p₁.2 hb₁ hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2.symm
    · omega
  have hDi_card : ∀ i : Fin s, (Di i).card = Nat.choose (B i).card 2 := by
    intro i
    rw [Finset.card_image_of_injOn (hinj i)]
    exact card_strictPairs_eq_choose_two (B i)
  have hDi_disj : ∀ i ∈ (Finset.univ : Finset (Fin s)), ∀ j ∈ (Finset.univ : Finset (Fin s)),
      i ≠ j → Disjoint (Di i) (Di j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro d hdi hdj
    rcases Finset.mem_image.1 hdi with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.1 hdj with ⟨p₂, hp₂, hsub⟩
    simp only [pairs, mem_filter, mem_product] at hp₁ hp₂
    have ha₁ : p₁.1 ∈ A := hBA i hp₁.1.1
    have hb₁ : p₁.2 ∈ A := hBA i hp₁.1.2
    have ha₂ : p₂.1 ∈ A := hBA j hp₂.1.1
    have hb₂ : p₂.2 ∈ A := hBA j hp₂.1.2
    have hlt₁ : p₁.2 < p₁.1 := hp₁.2
    have hlt₂ : p₂.2 < p₂.1 := hp₂.2
    have hsum : p₁.1 + p₂.2 = p₂.1 + p₁.2 := by omega
    rcases hAsid p₁.1 ha₁ p₂.1 ha₂ p₂.2 hb₂ p₁.2 hb₁ hsum with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hp₂_in_Bi : p₂.1 ∈ B i := h1 ▸ hp₁.1.1
      exact Finset.disjoint_left.1 (hdisj hij) hp₂_in_Bi hp₂.1.1
    · omega
  have hblock_cs : ∀ i : Fin s,
      (∑ d ∈ Di i, w d) ^ 2 / ((Nat.choose (B i).card 2 : ℕ) : ℝ) ≤ ∑ d ∈ Di i, (w d) ^ 2 := by
    intro i
    have hchoose_pos : 0 < Nat.choose (B i).card 2 :=
      Nat.choose_pos (hcard i)
    have hpos_real : (0 : ℝ) < ((Nat.choose (B i).card 2 : ℕ) : ℝ) := by
      exact_mod_cast hchoose_pos
    rw [div_le_iff₀ hpos_real, ← hDi_card i]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Di i) (fun _ ↦ (1 : ℝ)) w
    simpa [mul_comm] using hcs
  calc
    (∑ i : Fin s, (∑ d ∈ Di i, w d) ^ 2 / ((Nat.choose (B i).card 2 : ℕ) : ℝ))
        ≤ ∑ i : Fin s, ∑ d ∈ Di i, (w d) ^ 2 := by
          exact Finset.sum_le_sum fun i _ ↦ hblock_cs i
    _ = ∑ d ∈ (Finset.univ : Finset (Fin s)).biUnion Di, (w d) ^ 2 := by
          rw [Finset.sum_biUnion hDi_disj]
    _ ≤ ∑ d ∈ D, (w d) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
          intro d hd
          rcases Finset.mem_biUnion.1 hd with ⟨i, _, hdi⟩
          exact hD i hdi

end Erdos1191
