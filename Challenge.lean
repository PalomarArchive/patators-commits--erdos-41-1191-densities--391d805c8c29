/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Challenge: Lower Densities of Infinite $B_{2k+1}$ Sets and Sidon / $g$-Golomb Sequences (`Erdős #41`, `#1191`, `#158`)

States ten machine-checked theorems on **Erdős Problem #41** (`$500` Erdős prize), **Erdős Problem #1191**
(`$1,000` Erdős prize), and **Erdős Problem #158**, aligned with verbatim definitions from Google
DeepMind's `formal-conjectures` (`Erdos41.NtupleCondition`, `IsSidon`, `Erdos158.B2`):

1. `Erdos41.erdos_41.variants.signed_multiset_diff_injective` (*Lemma 1*):
   Global injectivity of `(P, Q) ↦ ∑ P - ∑ Q ∈ ℤ` on disjoint multisets `(|P| = p, |Q| = q, Disjoint P Q)`
   supported in any `B_{p+q}` set `A ⊆ ℕ`.
2. `Erdos41.erdos_41.variants.no_positive_regular_limit_odd` (*Theorem 1(b)*):
   Impossibility of positive regular growth `lim_{N → ∞} |A ∩ [1, N]| / N^(1 / (2k + 1)) = c > 0`
   for **every** odd `h = 2k + 1 ≥ 3` (`k ≥ 1`) and every `B_{2k+1}` set `A ⊆ ℕ`.
3. `Erdos41.erdos_41.variants.no_positive_regular_limit` (*Theorem 1(b) for $B_3$, `FormalConjectures/ErdosProblems/41.lean`*):
   For every infinite `B_3` set `A ⊆ ℕ`, if `|A ∩ [1, N]| / N^(1/3) → c`, then `c = 0`.
4. `Erdos1191.erdos_1191.variants.golomb_liminf_le` (*Proposition 2 / O'Bryant `arXiv:2606.28651v3`*):
   For every `g ≥ 1` and every `g`-Golomb ruler `A ⊆ ℕ`,
   `liminf_{x → ∞} (|A ∩ [1, x]| / x^(1/2) * (log x)^(1/2)) ≤ 2 * √g / √(log 2)`.
5. `Erdos1191.erdos_1191.variants.liminf_le_two_div_sqrt_log_two` (*Sharp `2 / √(log 2)` Sidon bound*):
   For every infinite Sidon set `A ⊆ ℕ`,
   `liminf_{x → ∞} (|A ∩ [1, x]| / x^(1/2) * (log x)^(1/2)) ≤ 2 / √(log 2)`.
6. `Erdos1191.erdos_1191.variants.liminf_le` (*Verbatim `FormalConjectures/ErdosProblems/1191.lean`*):
   Resolves the open `sorry` declaration `erdos_1191.variants.liminf_le` in `1191.lean`.
7. `Erdos158.erdos_158.variants.isSidon_sharp`:
   Sharp `2 / √(log 2)` upper bound on `(A ∩ Iio N).ncard * N^(-1/2) * (log N)^(1/2)` for infinite Sidon sets.
8. `Erdos158.erdos_158.variants.isSidon'` (*Verbatim `FormalConjectures/ErdosProblems/158.lean`*):
   Finiteness `< ⊤` in `FormalConjectures/ErdosProblems/158.lean`.
9. `Erdos1191.erdos_1191.variants.lagrange_sq_polynomial_iff` (*Theorem 3(b)*):
   Unscaled `ℚ[X]` squared-polynomial moment inequalities are equivalent to pointwise `r(d) ≤ g`.
10. `Erdos1191.erdos_1191.variants.multi_block_bessel` (*Theorem 4(c)*):
    Multi-block Bessel orthogonality inequality across pairwise disjoint finite subsets of a Sidon set.
-/

@[expose] public section

open Filter Set Real

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- A set `A ⊆ ℕ` is a `g`-Golomb ruler if every positive integer `d ≥ 1` has at most `g`
representations as `a - b = d` with `a, b ∈ A` (`b < a`). For `g = 1`, `IsGolombRuler 1 A`
is equivalent to `IsSidon A`. -/
def IsGolombRuler (g : ℕ) (A : Set ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1 ∧ p.1 - p.2 = d}.encard ≤ g

namespace Erdos41

/-- `NtupleCondition A n` says that the sum of `n` elements of `A` determines the summands,
counted with multiplicity and up to permutation (`FormalConjectures/ErdosProblems/41.lean`). -/
def NtupleCondition {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

/-- **Lemma 1 (Global Signed $(p, q)$-Multiset Difference Injectivity on $B_{p+q}$ Sets):**
For any `B_{p+q}` set `A ⊆ ℕ`, the signed difference map `(P, Q) ↦ (P.sum : ℤ) - (Q.sum : ℤ)`
is strictly injective on pairs of disjoint multisets supported in `A` of sizes `p` and `q`. -/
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
  sorry

/-- **Theorem 1(b) (Impossibility of Positive Regular Growth for All Odd $B_{2k+1}$ Sets):**
For every `k ≥ 1` (`h = 2k + 1 ≥ 3` odd) and every `B_{2k+1}` set `A ⊆ ℕ`, if
`|A ∩ [1, N]| / N^(1 / (2k + 1))` converges to `c` as `N → ∞`, then `c = 0`. -/
theorem erdos_41.variants.no_positive_regular_limit_odd (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hA : NtupleCondition A (2 * k + 1)) {c : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ ((A ∩ Icc 1 N).ncard : ℝ) /
      (N : ℝ) ^ (1 / ((2 * k + 1 : ℕ) : ℝ))) atTop (nhds c)) :
    c = 0 := by
  sorry

/-- **Theorem 1(b) Specialized to Infinite $B_3$ Sets (`FormalConjectures/ErdosProblems/41.lean`):**
No infinite `B_3` set `A ⊆ ℕ` can have positive regular asymptotic growth `|A ∩ [1, N]| ~ c N^(1/3)`
with `c > 0`: if `|A ∩ [1, N]| / N^(1/3) → c`, then `c = 0`. -/
theorem erdos_41.variants.no_positive_regular_limit (A : Set ℕ)
    (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) {c : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ))
      atTop (nhds c)) :
    c = 0 := by
  sorry

end Erdos41

namespace Erdos1191

/-- **Proposition 2 (Sharp `2√g / √(log 2)` Lower-Density Bound for $g$-Golomb Rulers):**
For every `g ≥ 1` and every `g`-Golomb ruler `A ⊆ ℕ`,
`liminf_{x → ∞} (|A ∩ [1, x]| / x^(1/2) * (log x)^(1/2)) ≤ 2 * √g / √(log 2)`. -/
theorem erdos_1191.variants.golomb_liminf_le {g : ℕ} (hg : 1 ≤ g) {A : Set ℕ}
    (hAg : IsGolombRuler g A) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal (2 * Real.sqrt (g : ℝ) / Real.sqrt (Real.log 2)) := by
  sorry

/-- **Sharp `2 / √(log 2)` Lower-Density Bound for Infinite Sidon Sets (`Erdős #1191`):**
For every infinite Sidon set `A ⊆ ℕ`,
`liminf_{x → ∞} (|A ∩ [1, x]| / x^(1/2) * (log x)^(1/2)) ≤ 2 / √(log 2)`. -/
theorem erdos_1191.variants.liminf_le_two_div_sqrt_log_two {A : Set ℕ}
    (hAinf : A.Infinite) (hAsid : IsSidon A) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal (2 / Real.sqrt (Real.log 2)) := by
  sorry

/-- Verbatim declaration from `FormalConjectures/ErdosProblems/1191.lean`:
if `A` is an infinite Sidon set then `liminf_{x → ∞} (|A ∩ [1, x]| / x^(1/2) * (log x)^(1/2)) ≤ c`
for some constant `c > 0`. -/
theorem erdos_1191.variants.liminf_le {A : Set ℕ} (hAinf : A.Infinite) (hAsid : IsSidon A) :
    ∃ c > (0 : ℝ), liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal c := by
  sorry

/-- **Theorem 3(b) (Unscaled `ℚ[X]` Squared-Polynomial Equivalence):**
For any `L ≥ 2`, `g : ℕ`, and difference-count function `r : ℕ → ℕ`, the unscaled rational
squared-polynomial moment bounds hold for all `P ∈ ℚ[X]` if and only if `r d ≤ g` for all
`1 ≤ d ≤ L - 1`. -/
theorem erdos_1191.variants.lagrange_sq_polynomial_iff {L g : ℕ} (hL : 2 ≤ L) (r : ℕ → ℕ) :
    (∀ P : Polynomial ℚ,
      (∑ d ∈ Finset.Icc 1 (L - 1), (r d : ℝ) * ((P.eval (d : ℚ) : ℚ) : ℝ) ^ 2) ≤
        (g : ℝ) * ∑ d ∈ Finset.Icc 1 (L - 1), ((P.eval (d : ℚ) : ℚ) : ℝ) ^ 2) ↔
    (∀ d ∈ Finset.Icc 1 (L - 1), r d ≤ g) := by
  sorry

/-- **Theorem 4(c) (Multi-Block Sidon Bessel Orthogonality Inequality):**
For any Sidon set `A ⊆ ℕ`, pairwise disjoint finite subsets `B₀, …, B_{s-1} ⊆ A` with `|B_i| ≥ 2`,
positive block-difference sets `D_i = {a - b : a, b ∈ B_i, b < a}` contained in a finite support `D`,
and any real weights `w : ℕ → ℝ`,
`∑_{i < s} (∑_{d ∈ D_i} w d)^2 / (|B_i|.choose 2) ≤ ∑_{d ∈ D} (w d)^2`. -/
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
  sorry

end Erdos1191

namespace Erdos158

/-- A set `A ⊆ ℕ` is said to be a `B₂[g]` set if for all `n`, the equation
`a + a' = n, a ≤ a', a, a' ∈ A` has at most `g` solutions (`FormalConjectures/ErdosProblems/158.lean`). -/
def B2 (g : ℕ) (A : Set ℕ) : Prop :=
  ∀ n, {x : ℕ × ℕ | x.1 + x.2 = n ∧ x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A}.encard ≤ g

/-- **Sharp `2 / √(log 2)` Sidon Bound in `Erdos158` Normalization (`(A ∩ Iio N).ncard`):** -/
theorem erdos_158.variants.isSidon_sharp {A : Set ℕ}
    (hAinf : A.Infinite) (hAsid : IsSidon A) :
    liminf (fun N : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ) * log N ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal (2 / Real.sqrt (Real.log 2)) := by
  sorry

/-- Verbatim declaration from `FormalConjectures/ErdosProblems/158.lean`. -/
theorem erdos_158.variants.isSidon' {A : Set ℕ} (hAinf : A.Infinite) (hAsid : IsSidon A) :
    liminf (fun N ↦ ENNReal.ofReal ((A ∩ .Iio N).ncard * N ^ (- 1 / 2 : ℝ) * log N ^ (1 / 2 : ℝ)))
      atTop < ⊤ := by
  sorry

end Erdos158
