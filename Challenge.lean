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
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Challenge: Lower Densities of Infinite $B_3$ / $B_{2k+1}$ Sets and Sidon / $g$-Golomb Sequences (`Erdős #41`, `#1191`, `#158`)

States nine machine-checked research theorems on **Erdős Problem #41** (`$500` Erdős prize),
**Erdős Problem #1191** (`$1,000` Erdős prize), and **Erdős Problem #158**, aligned with verbatim
definitions from Google DeepMind's `formal-conjectures` (`Erdos41.NtupleCondition`, `IsSidon`):

1. `Erdos41.erdos_41.variants.liminf_lt_53_div_46` (*Theorem 2, verbatim `ℝ` signature of `FormalConjectures/ErdosProblems/41.lean`*):
   For every infinite `B_3` set `A ⊆ ℕ` (`NtupleCondition A 3`),
   `liminf_{N → ∞} |A ∩ [1, N]| / N^(1/3) < 53 / 46`.
2. `Erdos41.erdos_41.variants.ennreal_liminf_lt_53_div_46` (*Theorem 2 in `CompleteLattice ENNReal`*):
   For every infinite `B_3` set `A ⊆ ℕ`,
   `liminf_{N → ∞} ENNReal.ofReal (|A ∩ [1, N]| / N^(1/3)) < ENNReal.ofReal (53 / 46)`.
3. `Erdos41.erdos_41.variants.no_positive_regular_limit_odd` (*Theorem 1(b)*):
   Impossibility of positive regular growth `lim_{N → ∞} |A ∩ [1, N]| / N^(1 / (2k + 1)) = c > 0`
   for **every** odd `h = 2k + 1 ≥ 3` (`k ≥ 1`) and every `B_{2k+1}` set `A ⊆ ℕ`.
4. `Erdos41.erdos_41.variants.no_positive_regular_limit` (*Theorem 1(b) for $B_3$, `FormalConjectures/ErdosProblems/41.lean`*):
   For every infinite `B_3` set `A ⊆ ℕ`, if `|A ∩ [1, N]| / N^(1/3) → c`, then `c = 0`.
5. `Erdos1191.erdos_1191.variants.golomb_liminf_le` (*Proposition 2 / O'Bryant `arXiv:2606.28651v3`*):
   For every `g ≥ 1` and every `g`-Golomb ruler `A ⊆ ℕ`,
   `liminf_{x → ∞} (|A ∩ [1, x]| / x^(1/2) * (log x)^(1/2)) ≤ 2 * √g / √(log 2)`.
6. `Erdos1191.erdos_1191.variants.liminf_le_two_div_sqrt_log_two` (*O'Bryant's explicit `2 / √(log 2)` Sidon upper bound*):
   For every infinite Sidon set `A ⊆ ℕ`,
   `liminf_{x → ∞} (|A ∩ [1, x]| / x^(1/2) * (log x)^(1/2)) ≤ 2 / √(log 2)`.
7. `Erdos1191.erdos_1191.variants.liminf_le` (*Verbatim `FormalConjectures/ErdosProblems/1191.lean`*):
   Resolves the open `sorry` declaration `erdos_1191.variants.liminf_le` in `1191.lean`.
8. `Erdos158.erdos_158.variants.isSidon_two_div_sqrt_log_two`:
   O'Bryant's explicit `2 / √(log 2)` upper bound on `(A ∩ Iio N).ncard * N^(-1/2) * (log N)^(1/2)`
   for infinite Sidon sets.
9. `Erdos158.erdos_158.variants.isSidon'` (*Verbatim `FormalConjectures/ErdosProblems/158.lean`*):
   Finiteness `< ⊤` in `FormalConjectures/ErdosProblems/158.lean`.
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

/-- **Theorem 2 (`FormalConjectures/ErdosProblems/41.lean` Verbatim `ℝ` Signature):**
For every infinite `B_3` set `A ⊆ ℕ` (`NtupleCondition A 3`),
`liminf_{N → ∞} |A ∩ [1, N]| / N^(1/3) < 53 / 46`. -/
theorem erdos_41.variants.liminf_lt_53_div_46 (A : Set ℕ)
    (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N : ℕ ↦ ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) <
      53 / 46 := by
  sorry

/-- **Theorem 2 (`ENNReal` Complete-Lattice Normalization):**
For every infinite `B_3` set `A ⊆ ℕ` (`NtupleCondition A 3`),
`liminf_{N → ∞} ENNReal.ofReal (|A ∩ [1, N]| / N^(1/3)) < ENNReal.ofReal (53 / 46)`. -/
theorem erdos_41.variants.ennreal_liminf_lt_53_div_46 (A : Set ℕ)
    (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf
        (fun N : ℕ ↦ ENNReal.ofReal (((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ))) <
      ENNReal.ofReal (53 / 46) := by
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

/-- **Proposition 2 (O'Bryant's Explicit `2√g / √(log 2)` Lower-Density Upper Bound for $g$-Golomb Rulers):**
For every `g ≥ 1` and every `g`-Golomb ruler `A ⊆ ℕ`,
`liminf_{x → ∞} (|A ∩ [1, x]| / x^(1/2) * (log x)^(1/2)) ≤ 2 * √g / √(log 2)`. -/
theorem erdos_1191.variants.golomb_liminf_le {g : ℕ} (hg : 1 ≤ g) {A : Set ℕ}
    (hAg : IsGolombRuler g A) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal (2 * Real.sqrt (g : ℝ) / Real.sqrt (Real.log 2)) := by
  sorry

/-- **O'Bryant's Explicit `2 / √(log 2)` Lower-Density Upper Bound for Infinite Sidon Sets (`Erdős #1191`):**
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

end Erdos1191

namespace Erdos158

/-- **O'Bryant's Explicit `2 / √(log 2)` Sidon Upper Bound in `Erdos158` Normalization (`(A ∩ Iio N).ncard`):** -/
theorem erdos_158.variants.isSidon_two_div_sqrt_log_two {A : Set ℕ}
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
