/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Verbatim $B_h$, Sidon, and Golomb-Ruler Definitions Aligned with `google-deepmind/formal-conjectures`

Verbatim definitions of:
- `IsSidon` (`FormalConjecturesForMathlib/Combinatorics/Basic.lean`),
- `Erdos41.NtupleCondition` (`FormalConjectures/ErdosProblems/41.lean`),
- `Erdos158.B2` (`FormalConjectures/ErdosProblems/158.lean`), and
- `IsGolombRuler` ($g$-Golomb ruler difference-multiplicity bound $r_A(d) \le g$ for all $d \ge 1$).
-/

@[expose] public section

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
variable {α : Type} [AddCommMonoid α]

/--
`NtupleCondition A n` says that the sum of `n` elements of `A` determines the summands,
counted with multiplicity and up to permutation.

Multisets allow a summand to occur more than once, while multiset equality identifies precisely the
trivial coincidences obtained by reordering the summands.
-/
def NtupleCondition (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

end Erdos41

namespace Erdos158

/-- A set `A ⊆ ℕ` is said to be a `B₂[g]` set if for all `n`, the equation
`a + a' = n, a ≤ a', a, a' ∈ A` has at most `g` solutions. This is defined in [ESS94]. -/
def B2 (g : ℕ) (A : Set ℕ) : Prop :=
  ∀ n, {x : ℕ × ℕ | x.1 + x.2 = n ∧ x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A}.encard ≤ g

end Erdos158
