/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import Erdos41And1191.B3Kernel

/-!
# Rational Variational Shell Certificate for Infinite $B_3$ Sets (`< 53 / 46`)

Certifies in Lean 4 (`0 sorry`, `0 native_decide`) that at `λ = 64 / 169` and
`c₂ = 144 / 125 < 11521 / 10000 < 53 / 46`, the finite disjoint rational shell sums
`K_shell_val` and `J_shell_rat` satisfy
`(699 / 169 : ℝ) + 2 / 1000 ≤ (144 / 125 : ℝ) ^ 3 * ((1 - 1 / 10000 : ℝ) * K_shell_val + (J_shell_rat : ℝ))`.
-/

@[expose] public section

namespace Erdos41.B3CertData

open Erdos41.B3Kernel

/-- Ordered shell list bounded inside `[lo, hi]`: every shell has `lo ≤ p.1 < p.2 ≤ hi`
and shells are pairwise ordered `p.2 ≤ q.1`. -/
private def BoundedOrdered (lo hi : ℚ) (l : List (ℚ × ℚ)) : Prop :=
  (∀ p ∈ l, lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi) ∧
    List.Pairwise (fun p q : ℚ × ℚ ↦ p.2 ≤ q.1) l

private lemma boundedOrdered_nil (lo hi : ℚ) : BoundedOrdered lo hi [] :=
  ⟨(by intro p hp; cases hp), List.Pairwise.nil⟩

private lemma boundedOrdered_cons {lo a b hi : ℚ} {rest : List (ℚ × ℚ)}
    (hlo : lo ≤ a) (hab : a < b) (hbhi : b ≤ hi)
    (hrest : BoundedOrdered b hi rest) :
    BoundedOrdered lo hi ((a, b) :: rest) := by
  refine ⟨?_, List.pairwise_cons.2 ⟨?_, hrest.2⟩⟩
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hmem
    · exact ⟨hlo, hab, hbhi⟩
    · have ⟨h1, h2, h3⟩ := hrest.1 p hmem
      exact ⟨(hlo.trans hab.le).trans h1, h2, h3⟩
  · intro q hq
    exact (hrest.1 q hq).1

private lemma boundedOrdered_append {lo mid hi : ℚ} {l₁ l₂ : List (ℚ × ℚ)}
    (h₂ : BoundedOrdered mid hi l₂) (hlo : lo ≤ mid) (hhi : mid ≤ hi)
    (h₁ : BoundedOrdered lo mid l₁) :
    BoundedOrdered lo hi (l₁ ++ l₂) := by
  refine ⟨?_, List.pairwise_append.2 ⟨h₁.2, h₂.2, ?_⟩⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp1 | hp2
    · have ⟨ha, hb, hc⟩ := h₁.1 p hp1
      exact ⟨ha, hb, hc.trans hhi⟩
    · have ⟨ha, hb, hc⟩ := h₂.1 p hp2
      exact ⟨hlo.trans ha, hb, hc⟩
  · intro p hp q hq
    exact (h₁.1 p hp).2.2.trans (h₂.1 q hq).1

private lemma f_grid_0 :
    (1651010059 : ℝ) / 1000000000 ≤ F_opt ((6327 / 5000 : ℚ) : ℝ) := by
  push_cast
  rw [F_opt_eq_mul_of_le (by norm_num) (by norm_num)]
  unfold c_opt; norm_num

private lemma f_grid_1 :
    (1653541854 : ℝ) / 1000000000 ≤ F_opt ((253471 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_0
  have hstep := F_opt_step_ge (a := ((6327 / 5000 : ℚ) : ℝ)) (b := ((253471 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1653541854 : ℝ) / 1000000000 ≤ (1651010059 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((253471 / 200000 : ℚ) : ℝ) ^ 3) / (((253471 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((253471 / 200000 : ℚ) : ℝ) - ((6327 / 5000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_2 :
    (1656054611 : ℝ) / 1000000000 ≤ F_opt ((126931 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_1
  have hstep := F_opt_step_ge (a := ((253471 / 200000 : ℚ) : ℝ)) (b := ((126931 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1656054611 : ℝ) / 1000000000 ≤ (1653541854 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((126931 / 100000 : ℚ) : ℝ) ^ 3) / (((126931 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((126931 / 100000 : ℚ) : ℝ) - ((253471 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_3 :
    (1658548589 : ℝ) / 1000000000 ≤ F_opt ((254253 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_2
  have hstep := F_opt_step_ge (a := ((126931 / 100000 : ℚ) : ℝ)) (b := ((254253 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1658548589 : ℝ) / 1000000000 ≤ (1656054611 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((254253 / 200000 : ℚ) : ℝ) ^ 3) / (((254253 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((254253 / 200000 : ℚ) : ℝ) - ((126931 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_4 :
    (1661024043 : ℝ) / 1000000000 ≤ F_opt ((63661 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_3
  have hstep := F_opt_step_ge (a := ((254253 / 200000 : ℚ) : ℝ)) (b := ((63661 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1661024043 : ℝ) / 1000000000 ≤ (1658548589 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((63661 / 50000 : ℚ) : ℝ) ^ 3) / (((63661 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((63661 / 50000 : ℚ) : ℝ) - ((254253 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_5 :
    (1663481222 : ℝ) / 1000000000 ≤ F_opt ((51007 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_4
  have hstep := F_opt_step_ge (a := ((63661 / 50000 : ℚ) : ℝ)) (b := ((51007 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1663481222 : ℝ) / 1000000000 ≤ (1661024043 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((51007 / 40000 : ℚ) : ℝ) ^ 3) / (((51007 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((51007 / 40000 : ℚ) : ℝ) - ((63661 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_6 :
    (1665920371 : ℝ) / 1000000000 ≤ F_opt ((127713 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_5
  have hstep := F_opt_step_ge (a := ((51007 / 40000 : ℚ) : ℝ)) (b := ((127713 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1665920371 : ℝ) / 1000000000 ≤ (1663481222 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((127713 / 100000 : ℚ) : ℝ) ^ 3) / (((127713 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((127713 / 100000 : ℚ) : ℝ) - ((51007 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_7 :
    (1668341728 : ℝ) / 1000000000 ≤ F_opt ((255817 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_6
  have hstep := F_opt_step_ge (a := ((127713 / 100000 : ℚ) : ℝ)) (b := ((255817 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1668341728 : ℝ) / 1000000000 ≤ (1665920371 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((255817 / 200000 : ℚ) : ℝ) ^ 3) / (((255817 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((255817 / 200000 : ℚ) : ℝ) - ((127713 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_8 :
    (1670745528 : ℝ) / 1000000000 ≤ F_opt ((16013 / 12500 : ℚ) : ℝ) := by
  have hprev := f_grid_7
  have hstep := F_opt_step_ge (a := ((255817 / 200000 : ℚ) : ℝ)) (b := ((16013 / 12500 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1670745528 : ℝ) / 1000000000 ≤ (1668341728 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((16013 / 12500 : ℚ) : ℝ) ^ 3) / (((16013 / 12500 : ℚ) : ℝ) ^ 6 - 1)) * (((16013 / 12500 : ℚ) : ℝ) - ((255817 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_9 :
    (1673131999 : ℝ) / 1000000000 ≤ F_opt ((256599 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_8
  have hstep := F_opt_step_ge (a := ((16013 / 12500 : ℚ) : ℝ)) (b := ((256599 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1673131999 : ℝ) / 1000000000 ≤ (1670745528 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((256599 / 200000 : ℚ) : ℝ) ^ 3) / (((256599 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((256599 / 200000 : ℚ) : ℝ) - ((16013 / 12500 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_10 :
    (1675501367 : ℝ) / 1000000000 ≤ F_opt ((25699 / 20000 : ℚ) : ℝ) := by
  have hprev := f_grid_9
  have hstep := F_opt_step_ge (a := ((256599 / 200000 : ℚ) : ℝ)) (b := ((25699 / 20000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1675501367 : ℝ) / 1000000000 ≤ (1673131999 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((25699 / 20000 : ℚ) : ℝ) ^ 3) / (((25699 / 20000 : ℚ) : ℝ) ^ 6 - 1)) * (((25699 / 20000 : ℚ) : ℝ) - ((256599 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_11 :
    (1677853852 : ℝ) / 1000000000 ≤ F_opt ((257381 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_10
  have hstep := F_opt_step_ge (a := ((25699 / 20000 : ℚ) : ℝ)) (b := ((257381 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1677853852 : ℝ) / 1000000000 ≤ (1675501367 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((257381 / 200000 : ℚ) : ℝ) ^ 3) / (((257381 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((257381 / 200000 : ℚ) : ℝ) - ((25699 / 20000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_12 :
    (1680189669 : ℝ) / 1000000000 ≤ F_opt ((64443 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_11
  have hstep := F_opt_step_ge (a := ((257381 / 200000 : ℚ) : ℝ)) (b := ((64443 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1680189669 : ℝ) / 1000000000 ≤ (1677853852 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((64443 / 50000 : ℚ) : ℝ) ^ 3) / (((64443 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((64443 / 50000 : ℚ) : ℝ) - ((257381 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_13 :
    (1682509030 : ℝ) / 1000000000 ≤ F_opt ((258163 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_12
  have hstep := F_opt_step_ge (a := ((64443 / 50000 : ℚ) : ℝ)) (b := ((258163 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1682509030 : ℝ) / 1000000000 ≤ (1680189669 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((258163 / 200000 : ℚ) : ℝ) ^ 3) / (((258163 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((258163 / 200000 : ℚ) : ℝ) - ((64443 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_14 :
    (1684812143 : ℝ) / 1000000000 ≤ F_opt ((129277 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_13
  have hstep := F_opt_step_ge (a := ((258163 / 200000 : ℚ) : ℝ)) (b := ((129277 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1684812143 : ℝ) / 1000000000 ≤ (1682509030 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((129277 / 100000 : ℚ) : ℝ) ^ 3) / (((129277 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((129277 / 100000 : ℚ) : ℝ) - ((258163 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_15 :
    (1687099211 : ℝ) / 1000000000 ≤ F_opt ((51789 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_14
  have hstep := F_opt_step_ge (a := ((129277 / 100000 : ℚ) : ℝ)) (b := ((51789 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1687099211 : ℝ) / 1000000000 ≤ (1684812143 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((51789 / 40000 : ℚ) : ℝ) ^ 3) / (((51789 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((51789 / 40000 : ℚ) : ℝ) - ((129277 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_16 :
    (1689370434 : ℝ) / 1000000000 ≤ F_opt ((32417 / 25000 : ℚ) : ℝ) := by
  have hprev := f_grid_15
  have hstep := F_opt_step_ge (a := ((51789 / 40000 : ℚ) : ℝ)) (b := ((32417 / 25000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1689370434 : ℝ) / 1000000000 ≤ (1687099211 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((32417 / 25000 : ℚ) : ℝ) ^ 3) / (((32417 / 25000 : ℚ) : ℝ) ^ 6 - 1)) * (((32417 / 25000 : ℚ) : ℝ) - ((51789 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_17 :
    (1691626007 : ℝ) / 1000000000 ≤ F_opt ((259727 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_16
  have hstep := F_opt_step_ge (a := ((32417 / 25000 : ℚ) : ℝ)) (b := ((259727 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1691626007 : ℝ) / 1000000000 ≤ (1689370434 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((259727 / 200000 : ℚ) : ℝ) ^ 3) / (((259727 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((259727 / 200000 : ℚ) : ℝ) - ((32417 / 25000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_18 :
    (1693866122 : ℝ) / 1000000000 ≤ F_opt ((130059 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_17
  have hstep := F_opt_step_ge (a := ((259727 / 200000 : ℚ) : ℝ)) (b := ((130059 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1693866122 : ℝ) / 1000000000 ≤ (1691626007 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((130059 / 100000 : ℚ) : ℝ) ^ 3) / (((130059 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((130059 / 100000 : ℚ) : ℝ) - ((259727 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_19 :
    (1696090967 : ℝ) / 1000000000 ≤ F_opt ((260509 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_18
  have hstep := F_opt_step_ge (a := ((130059 / 100000 : ℚ) : ℝ)) (b := ((260509 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1696090967 : ℝ) / 1000000000 ≤ (1693866122 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((260509 / 200000 : ℚ) : ℝ) ^ 3) / (((260509 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((260509 / 200000 : ℚ) : ℝ) - ((130059 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_20 :
    (1698300728 : ℝ) / 1000000000 ≤ F_opt ((2609 / 2000 : ℚ) : ℝ) := by
  have hprev := f_grid_19
  have hstep := F_opt_step_ge (a := ((260509 / 200000 : ℚ) : ℝ)) (b := ((2609 / 2000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1698300728 : ℝ) / 1000000000 ≤ (1696090967 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((2609 / 2000 : ℚ) : ℝ) ^ 3) / (((2609 / 2000 : ℚ) : ℝ) ^ 6 - 1)) * (((2609 / 2000 : ℚ) : ℝ) - ((260509 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_21 :
    (1700495585 : ℝ) / 1000000000 ≤ F_opt ((261291 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_20
  have hstep := F_opt_step_ge (a := ((2609 / 2000 : ℚ) : ℝ)) (b := ((261291 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1700495585 : ℝ) / 1000000000 ≤ (1698300728 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((261291 / 200000 : ℚ) : ℝ) ^ 3) / (((261291 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((261291 / 200000 : ℚ) : ℝ) - ((2609 / 2000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_22 :
    (1702675716 : ℝ) / 1000000000 ≤ F_opt ((130841 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_21
  have hstep := F_opt_step_ge (a := ((261291 / 200000 : ℚ) : ℝ)) (b := ((130841 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1702675716 : ℝ) / 1000000000 ≤ (1700495585 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((130841 / 100000 : ℚ) : ℝ) ^ 3) / (((130841 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((130841 / 100000 : ℚ) : ℝ) - ((261291 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_23 :
    (1704841296 : ℝ) / 1000000000 ≤ F_opt ((262073 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_22
  have hstep := F_opt_step_ge (a := ((130841 / 100000 : ℚ) : ℝ)) (b := ((262073 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1704841296 : ℝ) / 1000000000 ≤ (1702675716 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((262073 / 200000 : ℚ) : ℝ) ^ 3) / (((262073 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((262073 / 200000 : ℚ) : ℝ) - ((130841 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_24 :
    (1706992496 : ℝ) / 1000000000 ≤ F_opt ((4101 / 3125 : ℚ) : ℝ) := by
  have hprev := f_grid_23
  have hstep := F_opt_step_ge (a := ((262073 / 200000 : ℚ) : ℝ)) (b := ((4101 / 3125 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1706992496 : ℝ) / 1000000000 ≤ (1704841296 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((4101 / 3125 : ℚ) : ℝ) ^ 3) / (((4101 / 3125 : ℚ) : ℝ) ^ 6 - 1)) * (((4101 / 3125 : ℚ) : ℝ) - ((262073 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_25 :
    (1709129485 : ℝ) / 1000000000 ≤ F_opt ((52571 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_24
  have hstep := F_opt_step_ge (a := ((4101 / 3125 : ℚ) : ℝ)) (b := ((52571 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1709129485 : ℝ) / 1000000000 ≤ (1706992496 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((52571 / 40000 : ℚ) : ℝ) ^ 3) / (((52571 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((52571 / 40000 : ℚ) : ℝ) - ((4101 / 3125 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_26 :
    (1711252428 : ℝ) / 1000000000 ≤ F_opt ((131623 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_25
  have hstep := F_opt_step_ge (a := ((52571 / 40000 : ℚ) : ℝ)) (b := ((131623 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1711252428 : ℝ) / 1000000000 ≤ (1709129485 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((131623 / 100000 : ℚ) : ℝ) ^ 3) / (((131623 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((131623 / 100000 : ℚ) : ℝ) - ((52571 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_27 :
    (1713361487 : ℝ) / 1000000000 ≤ F_opt ((263637 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_26
  have hstep := F_opt_step_ge (a := ((131623 / 100000 : ℚ) : ℝ)) (b := ((263637 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1713361487 : ℝ) / 1000000000 ≤ (1711252428 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((263637 / 200000 : ℚ) : ℝ) ^ 3) / (((263637 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((263637 / 200000 : ℚ) : ℝ) - ((131623 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_28 :
    (1715456822 : ℝ) / 1000000000 ≤ F_opt ((66007 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_27
  have hstep := F_opt_step_ge (a := ((263637 / 200000 : ℚ) : ℝ)) (b := ((66007 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1715456822 : ℝ) / 1000000000 ≤ (1713361487 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((66007 / 50000 : ℚ) : ℝ) ^ 3) / (((66007 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((66007 / 50000 : ℚ) : ℝ) - ((263637 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_29 :
    (1717538589 : ℝ) / 1000000000 ≤ F_opt ((264419 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_28
  have hstep := F_opt_step_ge (a := ((66007 / 50000 : ℚ) : ℝ)) (b := ((264419 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1717538589 : ℝ) / 1000000000 ≤ (1715456822 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((264419 / 200000 : ℚ) : ℝ) ^ 3) / (((264419 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((264419 / 200000 : ℚ) : ℝ) - ((66007 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_30 :
    (1719606942 : ℝ) / 1000000000 ≤ F_opt ((26481 / 20000 : ℚ) : ℝ) := by
  have hprev := f_grid_29
  have hstep := F_opt_step_ge (a := ((264419 / 200000 : ℚ) : ℝ)) (b := ((26481 / 20000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1719606942 : ℝ) / 1000000000 ≤ (1717538589 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((26481 / 20000 : ℚ) : ℝ) ^ 3) / (((26481 / 20000 : ℚ) : ℝ) ^ 6 - 1)) * (((26481 / 20000 : ℚ) : ℝ) - ((264419 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_31 :
    (1721662033 : ℝ) / 1000000000 ≤ F_opt ((265201 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_30
  have hstep := F_opt_step_ge (a := ((26481 / 20000 : ℚ) : ℝ)) (b := ((265201 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1721662033 : ℝ) / 1000000000 ≤ (1719606942 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((265201 / 200000 : ℚ) : ℝ) ^ 3) / (((265201 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((265201 / 200000 : ℚ) : ℝ) - ((26481 / 20000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_32 :
    (1723704009 : ℝ) / 1000000000 ≤ F_opt ((33199 / 25000 : ℚ) : ℝ) := by
  have hprev := f_grid_31
  have hstep := F_opt_step_ge (a := ((265201 / 200000 : ℚ) : ℝ)) (b := ((33199 / 25000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1723704009 : ℝ) / 1000000000 ≤ (1721662033 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((33199 / 25000 : ℚ) : ℝ) ^ 3) / (((33199 / 25000 : ℚ) : ℝ) ^ 6 - 1)) * (((33199 / 25000 : ℚ) : ℝ) - ((265201 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_33 :
    (1725733017 : ℝ) / 1000000000 ≤ F_opt ((265983 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_32
  have hstep := F_opt_step_ge (a := ((33199 / 25000 : ℚ) : ℝ)) (b := ((265983 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1725733017 : ℝ) / 1000000000 ≤ (1723704009 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((265983 / 200000 : ℚ) : ℝ) ^ 3) / (((265983 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((265983 / 200000 : ℚ) : ℝ) - ((33199 / 25000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_34 :
    (1727749200 : ℝ) / 1000000000 ≤ F_opt ((133187 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_33
  have hstep := F_opt_step_ge (a := ((265983 / 200000 : ℚ) : ℝ)) (b := ((133187 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1727749200 : ℝ) / 1000000000 ≤ (1725733017 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((133187 / 100000 : ℚ) : ℝ) ^ 3) / (((133187 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((133187 / 100000 : ℚ) : ℝ) - ((265983 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_35 :
    (1729752699 : ℝ) / 1000000000 ≤ F_opt ((53353 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_34
  have hstep := F_opt_step_ge (a := ((133187 / 100000 : ℚ) : ℝ)) (b := ((53353 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1729752699 : ℝ) / 1000000000 ≤ (1727749200 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((53353 / 40000 : ℚ) : ℝ) ^ 3) / (((53353 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((53353 / 40000 : ℚ) : ℝ) - ((133187 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_36 :
    (1731743653 : ℝ) / 1000000000 ≤ F_opt ((66789 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_35
  have hstep := F_opt_step_ge (a := ((53353 / 40000 : ℚ) : ℝ)) (b := ((66789 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1731743653 : ℝ) / 1000000000 ≤ (1729752699 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((66789 / 50000 : ℚ) : ℝ) ^ 3) / (((66789 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((66789 / 50000 : ℚ) : ℝ) - ((53353 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_37 :
    (1733722198 : ℝ) / 1000000000 ≤ F_opt ((267547 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_36
  have hstep := F_opt_step_ge (a := ((66789 / 50000 : ℚ) : ℝ)) (b := ((267547 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1733722198 : ℝ) / 1000000000 ≤ (1731743653 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((267547 / 200000 : ℚ) : ℝ) ^ 3) / (((267547 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((267547 / 200000 : ℚ) : ℝ) - ((66789 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_38 :
    (1735688468 : ℝ) / 1000000000 ≤ F_opt ((133969 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_37
  have hstep := F_opt_step_ge (a := ((267547 / 200000 : ℚ) : ℝ)) (b := ((133969 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1735688468 : ℝ) / 1000000000 ≤ (1733722198 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((133969 / 100000 : ℚ) : ℝ) ^ 3) / (((133969 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((133969 / 100000 : ℚ) : ℝ) - ((267547 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_39 :
    (1737642595 : ℝ) / 1000000000 ≤ F_opt ((268329 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_38
  have hstep := F_opt_step_ge (a := ((133969 / 100000 : ℚ) : ℝ)) (b := ((268329 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1737642595 : ℝ) / 1000000000 ≤ (1735688468 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((268329 / 200000 : ℚ) : ℝ) ^ 3) / (((268329 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((268329 / 200000 : ℚ) : ℝ) - ((133969 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_40 :
    (1739584708 : ℝ) / 1000000000 ≤ F_opt ((3359 / 2500 : ℚ) : ℝ) := by
  have hprev := f_grid_39
  have hstep := F_opt_step_ge (a := ((268329 / 200000 : ℚ) : ℝ)) (b := ((3359 / 2500 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1739584708 : ℝ) / 1000000000 ≤ (1737642595 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((3359 / 2500 : ℚ) : ℝ) ^ 3) / (((3359 / 2500 : ℚ) : ℝ) ^ 6 - 1)) * (((3359 / 2500 : ℚ) : ℝ) - ((268329 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_41 :
    (1741514935 : ℝ) / 1000000000 ≤ F_opt ((269111 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_40
  have hstep := F_opt_step_ge (a := ((3359 / 2500 : ℚ) : ℝ)) (b := ((269111 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1741514935 : ℝ) / 1000000000 ≤ (1739584708 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((269111 / 200000 : ℚ) : ℝ) ^ 3) / (((269111 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((269111 / 200000 : ℚ) : ℝ) - ((3359 / 2500 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_42 :
    (1743433401 : ℝ) / 1000000000 ≤ F_opt ((134751 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_41
  have hstep := F_opt_step_ge (a := ((269111 / 200000 : ℚ) : ℝ)) (b := ((134751 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1743433401 : ℝ) / 1000000000 ≤ (1741514935 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((134751 / 100000 : ℚ) : ℝ) ^ 3) / (((134751 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((134751 / 100000 : ℚ) : ℝ) - ((269111 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_43 :
    (1745340229 : ℝ) / 1000000000 ≤ F_opt ((269893 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_42
  have hstep := F_opt_step_ge (a := ((134751 / 100000 : ℚ) : ℝ)) (b := ((269893 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1745340229 : ℝ) / 1000000000 ≤ (1743433401 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((269893 / 200000 : ℚ) : ℝ) ^ 3) / (((269893 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((269893 / 200000 : ℚ) : ℝ) - ((134751 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_44 :
    (1747235541 : ℝ) / 1000000000 ≤ F_opt ((67571 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_43
  have hstep := F_opt_step_ge (a := ((269893 / 200000 : ℚ) : ℝ)) (b := ((67571 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1747235541 : ℝ) / 1000000000 ≤ (1745340229 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((67571 / 50000 : ℚ) : ℝ) ^ 3) / (((67571 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((67571 / 50000 : ℚ) : ℝ) - ((269893 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_45 :
    (1749119456 : ℝ) / 1000000000 ≤ F_opt ((10827 / 8000 : ℚ) : ℝ) := by
  have hprev := f_grid_44
  have hstep := F_opt_step_ge (a := ((67571 / 50000 : ℚ) : ℝ)) (b := ((10827 / 8000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1749119456 : ℝ) / 1000000000 ≤ (1747235541 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((10827 / 8000 : ℚ) : ℝ) ^ 3) / (((10827 / 8000 : ℚ) : ℝ) ^ 6 - 1)) * (((10827 / 8000 : ℚ) : ℝ) - ((67571 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_46 :
    (1750992091 : ℝ) / 1000000000 ≤ F_opt ((135533 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_45
  have hstep := F_opt_step_ge (a := ((10827 / 8000 : ℚ) : ℝ)) (b := ((135533 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1750992091 : ℝ) / 1000000000 ≤ (1749119456 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((135533 / 100000 : ℚ) : ℝ) ^ 3) / (((135533 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((135533 / 100000 : ℚ) : ℝ) - ((10827 / 8000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_47 :
    (1752853562 : ℝ) / 1000000000 ≤ F_opt ((271457 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_46
  have hstep := F_opt_step_ge (a := ((135533 / 100000 : ℚ) : ℝ)) (b := ((271457 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1752853562 : ℝ) / 1000000000 ≤ (1750992091 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((271457 / 200000 : ℚ) : ℝ) ^ 3) / (((271457 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((271457 / 200000 : ℚ) : ℝ) - ((135533 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_48 :
    (1754703983 : ℝ) / 1000000000 ≤ F_opt ((33981 / 25000 : ℚ) : ℝ) := by
  have hprev := f_grid_47
  have hstep := F_opt_step_ge (a := ((271457 / 200000 : ℚ) : ℝ)) (b := ((33981 / 25000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1754703983 : ℝ) / 1000000000 ≤ (1752853562 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((33981 / 25000 : ℚ) : ℝ) ^ 3) / (((33981 / 25000 : ℚ) : ℝ) ^ 6 - 1)) * (((33981 / 25000 : ℚ) : ℝ) - ((271457 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_49 :
    (1756543466 : ℝ) / 1000000000 ≤ F_opt ((272239 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_48
  have hstep := F_opt_step_ge (a := ((33981 / 25000 : ℚ) : ℝ)) (b := ((272239 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1756543466 : ℝ) / 1000000000 ≤ (1754703983 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((272239 / 200000 : ℚ) : ℝ) ^ 3) / (((272239 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((272239 / 200000 : ℚ) : ℝ) - ((33981 / 25000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_50 :
    (1758372121 : ℝ) / 1000000000 ≤ F_opt ((27263 / 20000 : ℚ) : ℝ) := by
  have hprev := f_grid_49
  have hstep := F_opt_step_ge (a := ((272239 / 200000 : ℚ) : ℝ)) (b := ((27263 / 20000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1758372121 : ℝ) / 1000000000 ≤ (1756543466 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((27263 / 20000 : ℚ) : ℝ) ^ 3) / (((27263 / 20000 : ℚ) : ℝ) ^ 6 - 1)) * (((27263 / 20000 : ℚ) : ℝ) - ((272239 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_51 :
    (1760190057 : ℝ) / 1000000000 ≤ F_opt ((273021 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_50
  have hstep := F_opt_step_ge (a := ((27263 / 20000 : ℚ) : ℝ)) (b := ((273021 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1760190057 : ℝ) / 1000000000 ≤ (1758372121 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((273021 / 200000 : ℚ) : ℝ) ^ 3) / (((273021 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((273021 / 200000 : ℚ) : ℝ) - ((27263 / 20000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_52 :
    (1761997381 : ℝ) / 1000000000 ≤ F_opt ((68353 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_51
  have hstep := F_opt_step_ge (a := ((273021 / 200000 : ℚ) : ℝ)) (b := ((68353 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1761997381 : ℝ) / 1000000000 ≤ (1760190057 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((68353 / 50000 : ℚ) : ℝ) ^ 3) / (((68353 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((68353 / 50000 : ℚ) : ℝ) - ((273021 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_53 :
    (1763794197 : ℝ) / 1000000000 ≤ F_opt ((273803 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_52
  have hstep := F_opt_step_ge (a := ((68353 / 50000 : ℚ) : ℝ)) (b := ((273803 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1763794197 : ℝ) / 1000000000 ≤ (1761997381 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((273803 / 200000 : ℚ) : ℝ) ^ 3) / (((273803 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((273803 / 200000 : ℚ) : ℝ) - ((68353 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_54 :
    (1765580610 : ℝ) / 1000000000 ≤ F_opt ((137097 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_53
  have hstep := F_opt_step_ge (a := ((273803 / 200000 : ℚ) : ℝ)) (b := ((137097 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1765580610 : ℝ) / 1000000000 ≤ (1763794197 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((137097 / 100000 : ℚ) : ℝ) ^ 3) / (((137097 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((137097 / 100000 : ℚ) : ℝ) - ((273803 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_55 :
    (1767356721 : ℝ) / 1000000000 ≤ F_opt ((54917 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_54
  have hstep := F_opt_step_ge (a := ((137097 / 100000 : ℚ) : ℝ)) (b := ((54917 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1767356721 : ℝ) / 1000000000 ≤ (1765580610 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((54917 / 40000 : ℚ) : ℝ) ^ 3) / (((54917 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((54917 / 40000 : ℚ) : ℝ) - ((137097 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_56 :
    (1769122631 : ℝ) / 1000000000 ≤ F_opt ((8593 / 6250 : ℚ) : ℝ) := by
  have hprev := f_grid_55
  have hstep := F_opt_step_ge (a := ((54917 / 40000 : ℚ) : ℝ)) (b := ((8593 / 6250 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1769122631 : ℝ) / 1000000000 ≤ (1767356721 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((8593 / 6250 : ℚ) : ℝ) ^ 3) / (((8593 / 6250 : ℚ) : ℝ) ^ 6 - 1)) * (((8593 / 6250 : ℚ) : ℝ) - ((54917 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_57 :
    (1770878439 : ℝ) / 1000000000 ≤ F_opt ((275367 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_56
  have hstep := F_opt_step_ge (a := ((8593 / 6250 : ℚ) : ℝ)) (b := ((275367 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1770878439 : ℝ) / 1000000000 ≤ (1769122631 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((275367 / 200000 : ℚ) : ℝ) ^ 3) / (((275367 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((275367 / 200000 : ℚ) : ℝ) - ((8593 / 6250 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_58 :
    (1772624243 : ℝ) / 1000000000 ≤ F_opt ((137879 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_57
  have hstep := F_opt_step_ge (a := ((275367 / 200000 : ℚ) : ℝ)) (b := ((137879 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1772624243 : ℝ) / 1000000000 ≤ (1770878439 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((137879 / 100000 : ℚ) : ℝ) ^ 3) / (((137879 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((137879 / 100000 : ℚ) : ℝ) - ((275367 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_59 :
    (1774360138 : ℝ) / 1000000000 ≤ F_opt ((276149 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_58
  have hstep := F_opt_step_ge (a := ((137879 / 100000 : ℚ) : ℝ)) (b := ((276149 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1774360138 : ℝ) / 1000000000 ≤ (1772624243 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((276149 / 200000 : ℚ) : ℝ) ^ 3) / (((276149 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((276149 / 200000 : ℚ) : ℝ) - ((137879 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_60 :
    (1776086220 : ℝ) / 1000000000 ≤ F_opt ((13827 / 10000 : ℚ) : ℝ) := by
  have hprev := f_grid_59
  have hstep := F_opt_step_ge (a := ((276149 / 200000 : ℚ) : ℝ)) (b := ((13827 / 10000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1776086220 : ℝ) / 1000000000 ≤ (1774360138 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((13827 / 10000 : ℚ) : ℝ) ^ 3) / (((13827 / 10000 : ℚ) : ℝ) ^ 6 - 1)) * (((13827 / 10000 : ℚ) : ℝ) - ((276149 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_61 :
    (1777802581 : ℝ) / 1000000000 ≤ F_opt ((276931 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_60
  have hstep := F_opt_step_ge (a := ((13827 / 10000 : ℚ) : ℝ)) (b := ((276931 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1777802581 : ℝ) / 1000000000 ≤ (1776086220 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((276931 / 200000 : ℚ) : ℝ) ^ 3) / (((276931 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((276931 / 200000 : ℚ) : ℝ) - ((13827 / 10000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_62 :
    (1779509314 : ℝ) / 1000000000 ≤ F_opt ((138661 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_61
  have hstep := F_opt_step_ge (a := ((276931 / 200000 : ℚ) : ℝ)) (b := ((138661 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1779509314 : ℝ) / 1000000000 ≤ (1777802581 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((138661 / 100000 : ℚ) : ℝ) ^ 3) / (((138661 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((138661 / 100000 : ℚ) : ℝ) - ((276931 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_63 :
    (1781206509 : ℝ) / 1000000000 ≤ F_opt ((277713 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_62
  have hstep := F_opt_step_ge (a := ((138661 / 100000 : ℚ) : ℝ)) (b := ((277713 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1781206509 : ℝ) / 1000000000 ≤ (1779509314 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((277713 / 200000 : ℚ) : ℝ) ^ 3) / (((277713 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((277713 / 200000 : ℚ) : ℝ) - ((138661 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_64 :
    (1782894255 : ℝ) / 1000000000 ≤ F_opt ((34763 / 25000 : ℚ) : ℝ) := by
  have hprev := f_grid_63
  have hstep := F_opt_step_ge (a := ((277713 / 200000 : ℚ) : ℝ)) (b := ((34763 / 25000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1782894255 : ℝ) / 1000000000 ≤ (1781206509 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((34763 / 25000 : ℚ) : ℝ) ^ 3) / (((34763 / 25000 : ℚ) : ℝ) ^ 6 - 1)) * (((34763 / 25000 : ℚ) : ℝ) - ((277713 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_65 :
    (1784572641 : ℝ) / 1000000000 ≤ F_opt ((55699 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_64
  have hstep := F_opt_step_ge (a := ((34763 / 25000 : ℚ) : ℝ)) (b := ((55699 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1784572641 : ℝ) / 1000000000 ≤ (1782894255 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((55699 / 40000 : ℚ) : ℝ) ^ 3) / (((55699 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((55699 / 40000 : ℚ) : ℝ) - ((34763 / 25000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_66 :
    (1786241753 : ℝ) / 1000000000 ≤ F_opt ((139443 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_65
  have hstep := F_opt_step_ge (a := ((55699 / 40000 : ℚ) : ℝ)) (b := ((139443 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1786241753 : ℝ) / 1000000000 ≤ (1784572641 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((139443 / 100000 : ℚ) : ℝ) ^ 3) / (((139443 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((139443 / 100000 : ℚ) : ℝ) - ((55699 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_67 :
    (1787901677 : ℝ) / 1000000000 ≤ F_opt ((279277 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_66
  have hstep := F_opt_step_ge (a := ((139443 / 100000 : ℚ) : ℝ)) (b := ((279277 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1787901677 : ℝ) / 1000000000 ≤ (1786241753 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((279277 / 200000 : ℚ) : ℝ) ^ 3) / (((279277 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((279277 / 200000 : ℚ) : ℝ) - ((139443 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_68 :
    (1789552497 : ℝ) / 1000000000 ≤ F_opt ((69917 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_67
  have hstep := F_opt_step_ge (a := ((279277 / 200000 : ℚ) : ℝ)) (b := ((69917 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1789552497 : ℝ) / 1000000000 ≤ (1787901677 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((69917 / 50000 : ℚ) : ℝ) ^ 3) / (((69917 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((69917 / 50000 : ℚ) : ℝ) - ((279277 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_69 :
    (1791194296 : ℝ) / 1000000000 ≤ F_opt ((280059 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_68
  have hstep := F_opt_step_ge (a := ((69917 / 50000 : ℚ) : ℝ)) (b := ((280059 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1791194296 : ℝ) / 1000000000 ≤ (1789552497 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((280059 / 200000 : ℚ) : ℝ) ^ 3) / (((280059 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((280059 / 200000 : ℚ) : ℝ) - ((69917 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_70 :
    (1792827156 : ℝ) / 1000000000 ≤ F_opt ((5609 / 4000 : ℚ) : ℝ) := by
  have hprev := f_grid_69
  have hstep := F_opt_step_ge (a := ((280059 / 200000 : ℚ) : ℝ)) (b := ((5609 / 4000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1792827156 : ℝ) / 1000000000 ≤ (1791194296 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((5609 / 4000 : ℚ) : ℝ) ^ 3) / (((5609 / 4000 : ℚ) : ℝ) ^ 6 - 1)) * (((5609 / 4000 : ℚ) : ℝ) - ((280059 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_71 :
    (1794451158 : ℝ) / 1000000000 ≤ F_opt ((280841 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_70
  have hstep := F_opt_step_ge (a := ((5609 / 4000 : ℚ) : ℝ)) (b := ((280841 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1794451158 : ℝ) / 1000000000 ≤ (1792827156 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((280841 / 200000 : ℚ) : ℝ) ^ 3) / (((280841 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((280841 / 200000 : ℚ) : ℝ) - ((5609 / 4000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_72 :
    (1796066381 : ℝ) / 1000000000 ≤ F_opt ((17577 / 12500 : ℚ) : ℝ) := by
  have hprev := f_grid_71
  have hstep := F_opt_step_ge (a := ((280841 / 200000 : ℚ) : ℝ)) (b := ((17577 / 12500 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1796066381 : ℝ) / 1000000000 ≤ (1794451158 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((17577 / 12500 : ℚ) : ℝ) ^ 3) / (((17577 / 12500 : ℚ) : ℝ) ^ 6 - 1)) * (((17577 / 12500 : ℚ) : ℝ) - ((280841 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_73 :
    (1797672904 : ℝ) / 1000000000 ≤ F_opt ((281623 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_72
  have hstep := F_opt_step_ge (a := ((17577 / 12500 : ℚ) : ℝ)) (b := ((281623 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1797672904 : ℝ) / 1000000000 ≤ (1796066381 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((281623 / 200000 : ℚ) : ℝ) ^ 3) / (((281623 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((281623 / 200000 : ℚ) : ℝ) - ((17577 / 12500 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_74 :
    (1799270805 : ℝ) / 1000000000 ≤ F_opt ((141007 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_73
  have hstep := F_opt_step_ge (a := ((281623 / 200000 : ℚ) : ℝ)) (b := ((141007 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1799270805 : ℝ) / 1000000000 ≤ (1797672904 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((141007 / 100000 : ℚ) : ℝ) ^ 3) / (((141007 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((141007 / 100000 : ℚ) : ℝ) - ((281623 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_75 :
    (1800860160 : ℝ) / 1000000000 ≤ F_opt ((56481 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_74
  have hstep := F_opt_step_ge (a := ((141007 / 100000 : ℚ) : ℝ)) (b := ((56481 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1800860160 : ℝ) / 1000000000 ≤ (1799270805 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((56481 / 40000 : ℚ) : ℝ) ^ 3) / (((56481 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((56481 / 40000 : ℚ) : ℝ) - ((141007 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_76 :
    (1802441045 : ℝ) / 1000000000 ≤ F_opt ((70699 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_75
  have hstep := F_opt_step_ge (a := ((56481 / 40000 : ℚ) : ℝ)) (b := ((70699 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1802441045 : ℝ) / 1000000000 ≤ (1800860160 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((70699 / 50000 : ℚ) : ℝ) ^ 3) / (((70699 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((70699 / 50000 : ℚ) : ℝ) - ((56481 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_77 :
    (1804013534 : ℝ) / 1000000000 ≤ F_opt ((283187 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_76
  have hstep := F_opt_step_ge (a := ((70699 / 50000 : ℚ) : ℝ)) (b := ((283187 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1804013534 : ℝ) / 1000000000 ≤ (1802441045 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((283187 / 200000 : ℚ) : ℝ) ^ 3) / (((283187 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((283187 / 200000 : ℚ) : ℝ) - ((70699 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_78 :
    (1805577701 : ℝ) / 1000000000 ≤ F_opt ((141789 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_77
  have hstep := F_opt_step_ge (a := ((283187 / 200000 : ℚ) : ℝ)) (b := ((141789 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1805577701 : ℝ) / 1000000000 ≤ (1804013534 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((141789 / 100000 : ℚ) : ℝ) ^ 3) / (((141789 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((141789 / 100000 : ℚ) : ℝ) - ((283187 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_79 :
    (1807133618 : ℝ) / 1000000000 ≤ F_opt ((283969 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_78
  have hstep := F_opt_step_ge (a := ((141789 / 100000 : ℚ) : ℝ)) (b := ((283969 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1807133618 : ℝ) / 1000000000 ≤ (1805577701 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((283969 / 200000 : ℚ) : ℝ) ^ 3) / (((283969 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((283969 / 200000 : ℚ) : ℝ) - ((141789 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_80 :
    (1808681356 : ℝ) / 1000000000 ≤ F_opt ((7109 / 5000 : ℚ) : ℝ) := by
  have hprev := f_grid_79
  have hstep := F_opt_step_ge (a := ((283969 / 200000 : ℚ) : ℝ)) (b := ((7109 / 5000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1808681356 : ℝ) / 1000000000 ≤ (1807133618 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((7109 / 5000 : ℚ) : ℝ) ^ 3) / (((7109 / 5000 : ℚ) : ℝ) ^ 6 - 1)) * (((7109 / 5000 : ℚ) : ℝ) - ((283969 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_81 :
    (1810220986 : ℝ) / 1000000000 ≤ F_opt ((284751 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_80
  have hstep := F_opt_step_ge (a := ((7109 / 5000 : ℚ) : ℝ)) (b := ((284751 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1810220986 : ℝ) / 1000000000 ≤ (1808681356 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((284751 / 200000 : ℚ) : ℝ) ^ 3) / (((284751 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((284751 / 200000 : ℚ) : ℝ) - ((7109 / 5000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_82 :
    (1811752578 : ℝ) / 1000000000 ≤ F_opt ((142571 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_81
  have hstep := F_opt_step_ge (a := ((284751 / 200000 : ℚ) : ℝ)) (b := ((142571 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1811752578 : ℝ) / 1000000000 ≤ (1810220986 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((142571 / 100000 : ℚ) : ℝ) ^ 3) / (((142571 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((142571 / 100000 : ℚ) : ℝ) - ((284751 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_83 :
    (1813276200 : ℝ) / 1000000000 ≤ F_opt ((285533 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_82
  have hstep := F_opt_step_ge (a := ((142571 / 100000 : ℚ) : ℝ)) (b := ((285533 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1813276200 : ℝ) / 1000000000 ≤ (1811752578 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((285533 / 200000 : ℚ) : ℝ) ^ 3) / (((285533 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((285533 / 200000 : ℚ) : ℝ) - ((142571 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_84 :
    (1814791920 : ℝ) / 1000000000 ≤ F_opt ((71481 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_83
  have hstep := F_opt_step_ge (a := ((285533 / 200000 : ℚ) : ℝ)) (b := ((71481 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1814791920 : ℝ) / 1000000000 ≤ (1813276200 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((71481 / 50000 : ℚ) : ℝ) ^ 3) / (((71481 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((71481 / 50000 : ℚ) : ℝ) - ((285533 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_85 :
    (1816299806 : ℝ) / 1000000000 ≤ F_opt ((57263 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_84
  have hstep := F_opt_step_ge (a := ((71481 / 50000 : ℚ) : ℝ)) (b := ((57263 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1816299806 : ℝ) / 1000000000 ≤ (1814791920 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((57263 / 40000 : ℚ) : ℝ) ^ 3) / (((57263 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((57263 / 40000 : ℚ) : ℝ) - ((71481 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_86 :
    (1817799923 : ℝ) / 1000000000 ≤ F_opt ((143353 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_85
  have hstep := F_opt_step_ge (a := ((57263 / 40000 : ℚ) : ℝ)) (b := ((143353 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1817799923 : ℝ) / 1000000000 ≤ (1816299806 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((143353 / 100000 : ℚ) : ℝ) ^ 3) / (((143353 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((143353 / 100000 : ℚ) : ℝ) - ((57263 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_87 :
    (1819292336 : ℝ) / 1000000000 ≤ F_opt ((287097 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_86
  have hstep := F_opt_step_ge (a := ((143353 / 100000 : ℚ) : ℝ)) (b := ((287097 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1819292336 : ℝ) / 1000000000 ≤ (1817799923 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((287097 / 200000 : ℚ) : ℝ) ^ 3) / (((287097 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((287097 / 200000 : ℚ) : ℝ) - ((143353 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_88 :
    (1820777110 : ℝ) / 1000000000 ≤ F_opt ((4492 / 3125 : ℚ) : ℝ) := by
  have hprev := f_grid_87
  have hstep := F_opt_step_ge (a := ((287097 / 200000 : ℚ) : ℝ)) (b := ((4492 / 3125 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1820777110 : ℝ) / 1000000000 ≤ (1819292336 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((4492 / 3125 : ℚ) : ℝ) ^ 3) / (((4492 / 3125 : ℚ) : ℝ) ^ 6 - 1)) * (((4492 / 3125 : ℚ) : ℝ) - ((287097 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_89 :
    (1822254308 : ℝ) / 1000000000 ≤ F_opt ((287879 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_88
  have hstep := F_opt_step_ge (a := ((4492 / 3125 : ℚ) : ℝ)) (b := ((287879 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1822254308 : ℝ) / 1000000000 ≤ (1820777110 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((287879 / 200000 : ℚ) : ℝ) ^ 3) / (((287879 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((287879 / 200000 : ℚ) : ℝ) - ((4492 / 3125 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_90 :
    (1823723994 : ℝ) / 1000000000 ≤ F_opt ((28827 / 20000 : ℚ) : ℝ) := by
  have hprev := f_grid_89
  have hstep := F_opt_step_ge (a := ((287879 / 200000 : ℚ) : ℝ)) (b := ((28827 / 20000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1823723994 : ℝ) / 1000000000 ≤ (1822254308 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((28827 / 20000 : ℚ) : ℝ) ^ 3) / (((28827 / 20000 : ℚ) : ℝ) ^ 6 - 1)) * (((28827 / 20000 : ℚ) : ℝ) - ((287879 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_91 :
    (1825186229 : ℝ) / 1000000000 ≤ F_opt ((288661 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_90
  have hstep := F_opt_step_ge (a := ((28827 / 20000 : ℚ) : ℝ)) (b := ((288661 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1825186229 : ℝ) / 1000000000 ≤ (1823723994 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((288661 / 200000 : ℚ) : ℝ) ^ 3) / (((288661 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((288661 / 200000 : ℚ) : ℝ) - ((28827 / 20000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_92 :
    (1826641074 : ℝ) / 1000000000 ≤ F_opt ((72263 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_91
  have hstep := F_opt_step_ge (a := ((288661 / 200000 : ℚ) : ℝ)) (b := ((72263 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1826641074 : ℝ) / 1000000000 ≤ (1825186229 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((72263 / 50000 : ℚ) : ℝ) ^ 3) / (((72263 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((72263 / 50000 : ℚ) : ℝ) - ((288661 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_93 :
    (1828088590 : ℝ) / 1000000000 ≤ F_opt ((289443 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_92
  have hstep := F_opt_step_ge (a := ((72263 / 50000 : ℚ) : ℝ)) (b := ((289443 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1828088590 : ℝ) / 1000000000 ≤ (1826641074 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((289443 / 200000 : ℚ) : ℝ) ^ 3) / (((289443 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((289443 / 200000 : ℚ) : ℝ) - ((72263 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_94 :
    (1829528836 : ℝ) / 1000000000 ≤ F_opt ((144917 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_93
  have hstep := F_opt_step_ge (a := ((289443 / 200000 : ℚ) : ℝ)) (b := ((144917 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1829528836 : ℝ) / 1000000000 ≤ (1828088590 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((144917 / 100000 : ℚ) : ℝ) ^ 3) / (((144917 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((144917 / 100000 : ℚ) : ℝ) - ((289443 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_95 :
    (1830961872 : ℝ) / 1000000000 ≤ F_opt ((11609 / 8000 : ℚ) : ℝ) := by
  have hprev := f_grid_94
  have hstep := F_opt_step_ge (a := ((144917 / 100000 : ℚ) : ℝ)) (b := ((11609 / 8000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1830961872 : ℝ) / 1000000000 ≤ (1829528836 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((11609 / 8000 : ℚ) : ℝ) ^ 3) / (((11609 / 8000 : ℚ) : ℝ) ^ 6 - 1)) * (((11609 / 8000 : ℚ) : ℝ) - ((144917 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_96 :
    (1832387756 : ℝ) / 1000000000 ≤ F_opt ((36327 / 25000 : ℚ) : ℝ) := by
  have hprev := f_grid_95
  have hstep := F_opt_step_ge (a := ((11609 / 8000 : ℚ) : ℝ)) (b := ((36327 / 25000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1832387756 : ℝ) / 1000000000 ≤ (1830961872 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((36327 / 25000 : ℚ) : ℝ) ^ 3) / (((36327 / 25000 : ℚ) : ℝ) ^ 6 - 1)) * (((36327 / 25000 : ℚ) : ℝ) - ((11609 / 8000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_97 :
    (1833806545 : ℝ) / 1000000000 ≤ F_opt ((291007 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_96
  have hstep := F_opt_step_ge (a := ((36327 / 25000 : ℚ) : ℝ)) (b := ((291007 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1833806545 : ℝ) / 1000000000 ≤ (1832387756 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((291007 / 200000 : ℚ) : ℝ) ^ 3) / (((291007 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((291007 / 200000 : ℚ) : ℝ) - ((36327 / 25000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_98 :
    (1835218296 : ℝ) / 1000000000 ≤ F_opt ((145699 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_97
  have hstep := F_opt_step_ge (a := ((291007 / 200000 : ℚ) : ℝ)) (b := ((145699 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1835218296 : ℝ) / 1000000000 ≤ (1833806545 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((145699 / 100000 : ℚ) : ℝ) ^ 3) / (((145699 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((145699 / 100000 : ℚ) : ℝ) - ((291007 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_99 :
    (1836623065 : ℝ) / 1000000000 ≤ F_opt ((291789 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_98
  have hstep := F_opt_step_ge (a := ((145699 / 100000 : ℚ) : ℝ)) (b := ((291789 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1836623065 : ℝ) / 1000000000 ≤ (1835218296 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((291789 / 200000 : ℚ) : ℝ) ^ 3) / (((291789 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((291789 / 200000 : ℚ) : ℝ) - ((145699 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_100 :
    (1838020908 : ℝ) / 1000000000 ≤ F_opt ((14609 / 10000 : ℚ) : ℝ) := by
  have hprev := f_grid_99
  have hstep := F_opt_step_ge (a := ((291789 / 200000 : ℚ) : ℝ)) (b := ((14609 / 10000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1838020908 : ℝ) / 1000000000 ≤ (1836623065 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((14609 / 10000 : ℚ) : ℝ) ^ 3) / (((14609 / 10000 : ℚ) : ℝ) ^ 6 - 1)) * (((14609 / 10000 : ℚ) : ℝ) - ((291789 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_101 :
    (1839411880 : ℝ) / 1000000000 ≤ F_opt ((292571 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_100
  have hstep := F_opt_step_ge (a := ((14609 / 10000 : ℚ) : ℝ)) (b := ((292571 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1839411880 : ℝ) / 1000000000 ≤ (1838020908 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((292571 / 200000 : ℚ) : ℝ) ^ 3) / (((292571 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((292571 / 200000 : ℚ) : ℝ) - ((14609 / 10000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_102 :
    (1840796034 : ℝ) / 1000000000 ≤ F_opt ((146481 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_101
  have hstep := F_opt_step_ge (a := ((292571 / 200000 : ℚ) : ℝ)) (b := ((146481 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1840796034 : ℝ) / 1000000000 ≤ (1839411880 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((146481 / 100000 : ℚ) : ℝ) ^ 3) / (((146481 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((146481 / 100000 : ℚ) : ℝ) - ((292571 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_103 :
    (1842173424 : ℝ) / 1000000000 ≤ F_opt ((293353 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_102
  have hstep := F_opt_step_ge (a := ((146481 / 100000 : ℚ) : ℝ)) (b := ((293353 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1842173424 : ℝ) / 1000000000 ≤ (1840796034 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((293353 / 200000 : ℚ) : ℝ) ^ 3) / (((293353 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((293353 / 200000 : ℚ) : ℝ) - ((146481 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_104 :
    (1843544103 : ℝ) / 1000000000 ≤ F_opt ((18359 / 12500 : ℚ) : ℝ) := by
  have hprev := f_grid_103
  have hstep := F_opt_step_ge (a := ((293353 / 200000 : ℚ) : ℝ)) (b := ((18359 / 12500 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1843544103 : ℝ) / 1000000000 ≤ (1842173424 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((18359 / 12500 : ℚ) : ℝ) ^ 3) / (((18359 / 12500 : ℚ) : ℝ) ^ 6 - 1)) * (((18359 / 12500 : ℚ) : ℝ) - ((293353 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_105 :
    (1844908124 : ℝ) / 1000000000 ≤ F_opt ((58827 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_104
  have hstep := F_opt_step_ge (a := ((18359 / 12500 : ℚ) : ℝ)) (b := ((58827 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1844908124 : ℝ) / 1000000000 ≤ (1843544103 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((58827 / 40000 : ℚ) : ℝ) ^ 3) / (((58827 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((58827 / 40000 : ℚ) : ℝ) - ((18359 / 12500 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_106 :
    (1846265538 : ℝ) / 1000000000 ≤ F_opt ((147263 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_105
  have hstep := F_opt_step_ge (a := ((58827 / 40000 : ℚ) : ℝ)) (b := ((147263 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1846265538 : ℝ) / 1000000000 ≤ (1844908124 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((147263 / 100000 : ℚ) : ℝ) ^ 3) / (((147263 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((147263 / 100000 : ℚ) : ℝ) - ((58827 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_107 :
    (1847616395 : ℝ) / 1000000000 ≤ F_opt ((294917 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_106
  have hstep := F_opt_step_ge (a := ((147263 / 100000 : ℚ) : ℝ)) (b := ((294917 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1847616395 : ℝ) / 1000000000 ≤ (1846265538 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((294917 / 200000 : ℚ) : ℝ) ^ 3) / (((294917 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((294917 / 200000 : ℚ) : ℝ) - ((147263 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_108 :
    (1848960747 : ℝ) / 1000000000 ≤ F_opt ((73827 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_107
  have hstep := F_opt_step_ge (a := ((294917 / 200000 : ℚ) : ℝ)) (b := ((73827 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1848960747 : ℝ) / 1000000000 ≤ (1847616395 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((73827 / 50000 : ℚ) : ℝ) ^ 3) / (((73827 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((73827 / 50000 : ℚ) : ℝ) - ((294917 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_109 :
    (1850298643 : ℝ) / 1000000000 ≤ F_opt ((295699 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_108
  have hstep := F_opt_step_ge (a := ((73827 / 50000 : ℚ) : ℝ)) (b := ((295699 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1850298643 : ℝ) / 1000000000 ≤ (1848960747 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((295699 / 200000 : ℚ) : ℝ) ^ 3) / (((295699 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((295699 / 200000 : ℚ) : ℝ) - ((73827 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_110 :
    (1851630133 : ℝ) / 1000000000 ≤ F_opt ((29609 / 20000 : ℚ) : ℝ) := by
  have hprev := f_grid_109
  have hstep := F_opt_step_ge (a := ((295699 / 200000 : ℚ) : ℝ)) (b := ((29609 / 20000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1851630133 : ℝ) / 1000000000 ≤ (1850298643 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((29609 / 20000 : ℚ) : ℝ) ^ 3) / (((29609 / 20000 : ℚ) : ℝ) ^ 6 - 1)) * (((29609 / 20000 : ℚ) : ℝ) - ((295699 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_111 :
    (1852955265 : ℝ) / 1000000000 ≤ F_opt ((296481 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_110
  have hstep := F_opt_step_ge (a := ((29609 / 20000 : ℚ) : ℝ)) (b := ((296481 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1852955265 : ℝ) / 1000000000 ≤ (1851630133 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((296481 / 200000 : ℚ) : ℝ) ^ 3) / (((296481 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((296481 / 200000 : ℚ) : ℝ) - ((29609 / 20000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_112 :
    (1854274087 : ℝ) / 1000000000 ≤ F_opt ((37109 / 25000 : ℚ) : ℝ) := by
  have hprev := f_grid_111
  have hstep := F_opt_step_ge (a := ((296481 / 200000 : ℚ) : ℝ)) (b := ((37109 / 25000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1854274087 : ℝ) / 1000000000 ≤ (1852955265 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((37109 / 25000 : ℚ) : ℝ) ^ 3) / (((37109 / 25000 : ℚ) : ℝ) ^ 6 - 1)) * (((37109 / 25000 : ℚ) : ℝ) - ((296481 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_113 :
    (1855586647 : ℝ) / 1000000000 ≤ F_opt ((297263 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_112
  have hstep := F_opt_step_ge (a := ((37109 / 25000 : ℚ) : ℝ)) (b := ((297263 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1855586647 : ℝ) / 1000000000 ≤ (1854274087 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((297263 / 200000 : ℚ) : ℝ) ^ 3) / (((297263 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((297263 / 200000 : ℚ) : ℝ) - ((37109 / 25000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_114 :
    (1856892992 : ℝ) / 1000000000 ≤ F_opt ((148827 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_113
  have hstep := F_opt_step_ge (a := ((297263 / 200000 : ℚ) : ℝ)) (b := ((148827 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1856892992 : ℝ) / 1000000000 ≤ (1855586647 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((148827 / 100000 : ℚ) : ℝ) ^ 3) / (((148827 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((148827 / 100000 : ℚ) : ℝ) - ((297263 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_115 :
    (1858193169 : ℝ) / 1000000000 ≤ F_opt ((59609 / 40000 : ℚ) : ℝ) := by
  have hprev := f_grid_114
  have hstep := F_opt_step_ge (a := ((148827 / 100000 : ℚ) : ℝ)) (b := ((59609 / 40000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1858193169 : ℝ) / 1000000000 ≤ (1856892992 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((59609 / 40000 : ℚ) : ℝ) ^ 3) / (((59609 / 40000 : ℚ) : ℝ) ^ 6 - 1)) * (((59609 / 40000 : ℚ) : ℝ) - ((148827 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_116 :
    (1859487223 : ℝ) / 1000000000 ≤ F_opt ((74609 / 50000 : ℚ) : ℝ) := by
  have hprev := f_grid_115
  have hstep := F_opt_step_ge (a := ((59609 / 40000 : ℚ) : ℝ)) (b := ((74609 / 50000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1859487223 : ℝ) / 1000000000 ≤ (1858193169 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((74609 / 50000 : ℚ) : ℝ) ^ 3) / (((74609 / 50000 : ℚ) : ℝ) ^ 6 - 1)) * (((74609 / 50000 : ℚ) : ℝ) - ((59609 / 40000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_117 :
    (1860775200 : ℝ) / 1000000000 ≤ F_opt ((298827 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_116
  have hstep := F_opt_step_ge (a := ((74609 / 50000 : ℚ) : ℝ)) (b := ((298827 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1860775200 : ℝ) / 1000000000 ≤ (1859487223 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((298827 / 200000 : ℚ) : ℝ) ^ 3) / (((298827 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((298827 / 200000 : ℚ) : ℝ) - ((74609 / 50000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_118 :
    (1862057145 : ℝ) / 1000000000 ≤ F_opt ((149609 / 100000 : ℚ) : ℝ) := by
  have hprev := f_grid_117
  have hstep := F_opt_step_ge (a := ((298827 / 200000 : ℚ) : ℝ)) (b := ((149609 / 100000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1862057145 : ℝ) / 1000000000 ≤ (1860775200 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((149609 / 100000 : ℚ) : ℝ) ^ 3) / (((149609 / 100000 : ℚ) : ℝ) ^ 6 - 1)) * (((149609 / 100000 : ℚ) : ℝ) - ((298827 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_119 :
    (1863333103 : ℝ) / 1000000000 ≤ F_opt ((299609 / 200000 : ℚ) : ℝ) := by
  have hprev := f_grid_118
  have hstep := F_opt_step_ge (a := ((149609 / 100000 : ℚ) : ℝ)) (b := ((299609 / 200000 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1863333103 : ℝ) / 1000000000 ≤ (1862057145 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((299609 / 200000 : ℚ) : ℝ) ^ 3) / (((299609 / 200000 : ℚ) : ℝ) ^ 6 - 1)) * (((299609 / 200000 : ℚ) : ℝ) - ((149609 / 100000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma f_grid_120 :
    (1864603118 : ℝ) / 1000000000 ≤ F_opt ((3 / 2 : ℚ) : ℝ) := by
  have hprev := f_grid_119
  have hstep := F_opt_step_ge (a := ((299609 / 200000 : ℚ) : ℝ)) (b := ((3 / 2 : ℚ) : ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
  unfold c_opt at hstep
  have hnum : (1864603118 : ℝ) / 1000000000 ≤ (1863333103 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * ((3 / 2 : ℚ) : ℝ) ^ 3) / (((3 / 2 : ℚ) : ℝ) ^ 6 - 1)) * (((3 / 2 : ℚ) : ℝ) - ((299609 / 200000 : ℚ) : ℝ)) := by push_cast; norm_num
  linarith

private lemma k_shell_ge1 {ta tb : ℚ} {c : ℤ}
    (hd : (1 : ℝ) ≤ ((avgCube ta tb - 1 : ℚ) : ℝ))
    (hc : (c : ℝ) / 1000000000 ≤ ((441 / 338 : ℝ) / ((avgCube ta tb - 1 : ℚ) : ℝ)) * ((tb - ta : ℚ) : ℝ)) :
    (c : ℝ) / 1000000000 ≤ H_opt (((avgCube ta tb - 1 : ℚ) : ℝ)) * ((tb - ta : ℚ) : ℝ) := by
  rw [H_opt_eq_div_of_one_le hd]
  unfold c_opt
  exact hc

private lemma k_shell_le_slo {ta tb u : ℚ} {c : ℤ}
    (hd0 : (0 : ℝ) < ((avgCube ta tb - 1 : ℚ) : ℝ))
    (hu0 : (0 : ℝ) < (u : ℝ))
    (hdu : ((avgCube ta tb - 1 : ℚ) : ℝ) ≤ (u : ℝ) ^ 3)
    (htop : (1 : ℝ) / (u : ℝ) ≤ 6327 / 5000)
    (hdt : (0 : ℝ) ≤ ((tb - ta : ℚ) : ℝ))
    (hc : (c : ℝ) / 1000000000 ≤ (((441 / 338 : ℝ) * (1 / (u : ℝ))) / (u : ℝ) ^ 2) * ((tb - ta : ℚ) : ℝ)) :
    (c : ℝ) / 1000000000 ≤ H_opt (((avgCube ta tb - 1 : ℚ) : ℝ)) * ((tb - ta : ℚ) : ℝ) := by
  have hH := H_opt_ge_of_le_cube hd0 hu0 hdu
  rw [F_opt_eq_mul_of_le (by positivity) htop] at hH
  unfold c_opt at hH
  exact hc.trans (mul_le_mul_of_nonneg_right hH hdt)

private lemma k_shell_mid {ta tb u s0 : ℚ} {f0 c : ℤ}
    (hd0 : (0 : ℝ) < ((avgCube ta tb - 1 : ℚ) : ℝ))
    (hu0 : (0 : ℝ) < (u : ℝ))
    (hdu : ((avgCube ta tb - 1 : ℚ) : ℝ) ≤ (u : ℝ) ^ 3)
    (hs0 : (1 : ℝ) < (s0 : ℝ))
    (hstop : (s0 : ℝ) ≤ 1 / (u : ℝ))
    (hf0 : (f0 : ℝ) / 1000000000 ≤ F_opt (s0 : ℝ))
    (hdt : (0 : ℝ) ≤ ((tb - ta : ℚ) : ℝ))
    (hc : (c : ℝ) / 1000000000 ≤ ((((f0 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * (1 / (u : ℝ)) ^ 3) / ((1 / (u : ℝ)) ^ 6 - 1)) * ((1 / (u : ℝ)) - (s0 : ℝ)))) / (u : ℝ) ^ 2) * ((tb - ta : ℚ) : ℝ)) :
    (c : ℝ) / 1000000000 ≤ H_opt (((avgCube ta tb - 1 : ℚ) : ℝ)) * ((tb - ta : ℚ) : ℝ) := by
  have hH := H_opt_ge_of_le_cube hd0 hu0 hdu
  have hstep := F_opt_step_ge hs0 hstop
  unfold c_opt at hstep
  have hF : (f0 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * (1 / (u : ℝ)) ^ 3) / ((1 / (u : ℝ)) ^ 6 - 1)) * ((1 / (u : ℝ)) - (s0 : ℝ)) ≤ F_opt (1 / (u : ℝ)) := by linarith
  have hdiv : ((f0 : ℝ) / 1000000000 + min (441 / 338 : ℝ) ((2 * (1 / (u : ℝ)) ^ 3) / ((1 / (u : ℝ)) ^ 6 - 1)) * ((1 / (u : ℝ)) - (s0 : ℝ))) / (u : ℝ) ^ 2 ≤ F_opt (1 / (u : ℝ)) / (u : ℝ) ^ 2 := div_le_div_of_nonneg_right hF (sq_nonneg _)
  exact hc.trans (mul_le_mul_of_nonneg_right (hdiv.trans hH) hdt)

private lemma k_shell_tail {ta tb u : ℚ} {c : ℤ}
    (hd0 : (0 : ℝ) < ((avgCube ta tb - 1 : ℚ) : ℝ))
    (hu0 : (0 : ℝ) < (u : ℝ))
    (hdu : ((avgCube ta tb - 1 : ℚ) : ℝ) ≤ (u : ℝ) ^ 3)
    (htop : (3 / 2 : ℝ) ≤ 1 / (u : ℝ))
    (hdt : (0 : ℝ) ≤ ((tb - ta : ℚ) : ℝ))
    (hc : (c : ℝ) / 1000000000 ≤ (((1864603118 : ℝ) / 1000000000 + ((4 / 9 : ℝ) - 1 / (1 / (u : ℝ)) ^ 2) + (1 / 4 : ℝ) * ((4 / 9 : ℝ) ^ 4 - 1 / (1 / (u : ℝ)) ^ 8)) / (u : ℝ) ^ 2) * ((tb - ta : ℚ) : ℝ)) :
    (c : ℝ) / 1000000000 ≤ H_opt (((avgCube ta tb - 1 : ℚ) : ℝ)) * ((tb - ta : ℚ) : ℝ) := by
  have hH := H_opt_ge_of_le_cube hd0 hu0 hdu
  have htail := F_opt_tail_ge htop
  have hfend : (1864603118 : ℝ) / 1000000000 ≤ F_opt (3 / 2 : ℝ) := by simpa using f_grid_120
  have hF : (1864603118 : ℝ) / 1000000000 + ((4 / 9 : ℝ) - 1 / (1 / (u : ℝ)) ^ 2) + (1 / 4 : ℝ) * ((4 / 9 : ℝ) ^ 4 - 1 / (1 / (u : ℝ)) ^ 8) ≤ F_opt (1 / (u : ℝ)) := by linarith
  have hdiv : ((1864603118 : ℝ) / 1000000000 + ((4 / 9 : ℝ) - 1 / (1 / (u : ℝ)) ^ 2) + (1 / 4 : ℝ) * ((4 / 9 : ℝ) ^ 4 - 1 / (1 / (u : ℝ)) ^ 8)) / (u : ℝ) ^ 2 ≤ F_opt (1 / (u : ℝ)) / (u : ℝ) ^ 2 := div_le_div_of_nonneg_right hF (sq_nonneg _)
  exact hc.trans (mul_le_mul_of_nonneg_right (hdiv.trans hH) hdt)

def kChunk_0 : List (ℚ × ℚ) := [((500000000000021 / 500000000000000 : ℚ), (1000000000000047 / 1000000000000000 : ℚ)), ((1000000000000047 / 1000000000000000 : ℚ), (250000000000013 / 250000000000000 : ℚ)), ((250000000000013 / 250000000000000 : ℚ), (500000000000029 / 500000000000000 : ℚ)), ((500000000000029 / 500000000000000 : ℚ), (200000000000013 / 200000000000000 : ℚ)), ((200000000000013 / 200000000000000 : ℚ), (1000000000000073 / 1000000000000000 : ℚ)), ((1000000000000073 / 1000000000000000 : ℚ), (500000000000041 / 500000000000000 : ℚ)), ((500000000000041 / 500000000000000 : ℚ), (1000000000000091 / 1000000000000000 : ℚ)), ((1000000000000091 / 1000000000000000 : ℚ), (500000000000051 / 500000000000000 : ℚ)), ((500000000000051 / 500000000000000 : ℚ), (500000000000057 / 500000000000000 : ℚ)), ((500000000000057 / 500000000000000 : ℚ), (7812500000001 / 7812500000000 : ℚ)), ((7812500000001 / 7812500000000 : ℚ), (500000000000071 / 500000000000000 : ℚ)), ((500000000000071 / 500000000000000 : ℚ), (6250000000001 / 6250000000000 : ℚ)), ((6250000000001 / 6250000000000 : ℚ), (500000000000089 / 500000000000000 : ℚ)), ((500000000000089 / 500000000000000 : ℚ), (5000000000001 / 5000000000000 : ℚ)), ((5000000000001 / 5000000000000 : ℚ), (1000000000000223 / 1000000000000000 : ℚ)), ((1000000000000223 / 1000000000000000 : ℚ), (4000000000001 / 4000000000000 : ℚ))]
private lemma kBO_0 : BoundedOrdered (500000000000021 / 500000000000000 : ℚ) (4000000000001 / 4000000000000 : ℚ) kChunk_0 := by
  dsimp only [kChunk_0]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_1 : List (ℚ × ℚ) := [((4000000000001 / 4000000000000 : ℚ), (1000000000000279 / 1000000000000000 : ℚ)), ((1000000000000279 / 1000000000000000 : ℚ), (125000000000039 / 125000000000000 : ℚ)), ((125000000000039 / 125000000000000 : ℚ), (1000000000000349 / 1000000000000000 : ℚ)), ((1000000000000349 / 1000000000000000 : ℚ), (1000000000000391 / 1000000000000000 : ℚ)), ((1000000000000391 / 1000000000000000 : ℚ), (1000000000000437 / 1000000000000000 : ℚ)), ((1000000000000437 / 1000000000000000 : ℚ), (125000000000061 / 125000000000000 : ℚ)), ((125000000000061 / 125000000000000 : ℚ), (500000000000273 / 500000000000000 : ℚ)), ((500000000000273 / 500000000000000 : ℚ), (1000000000000611 / 1000000000000000 : ℚ)), ((1000000000000611 / 1000000000000000 : ℚ), (1000000000000683 / 1000000000000000 : ℚ)), ((1000000000000683 / 1000000000000000 : ℚ), (250000000000191 / 250000000000000 : ℚ)), ((250000000000191 / 250000000000000 : ℚ), (200000000000171 / 200000000000000 : ℚ)), ((200000000000171 / 200000000000000 : ℚ), (250000000000239 / 250000000000000 : ℚ)), ((250000000000239 / 250000000000000 : ℚ), (1000000000001069 / 1000000000000000 : ℚ)), ((1000000000001069 / 1000000000000000 : ℚ), (250000000000299 / 250000000000000 : ℚ)), ((250000000000299 / 250000000000000 : ℚ), (1000000000001337 / 1000000000000000 : ℚ)), ((1000000000001337 / 1000000000000000 : ℚ), (200000000000299 / 200000000000000 : ℚ))]
private lemma kBO_1 : BoundedOrdered (4000000000001 / 4000000000000 : ℚ) (200000000000299 / 200000000000000 : ℚ) kChunk_1 := by
  dsimp only [kChunk_1]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_2 : List (ℚ × ℚ) := [((200000000000299 / 200000000000000 : ℚ), (125000000000209 / 125000000000000 : ℚ)), ((125000000000209 / 125000000000000 : ℚ), (100000000000187 / 100000000000000 : ℚ)), ((100000000000187 / 100000000000000 : ℚ), (250000000000523 / 250000000000000 : ℚ)), ((250000000000523 / 250000000000000 : ℚ), (50000000000117 / 50000000000000 : ℚ)), ((50000000000117 / 50000000000000 : ℚ), (125000000000327 / 125000000000000 : ℚ)), ((125000000000327 / 125000000000000 : ℚ), (500000000001463 / 500000000000000 : ℚ)), ((500000000001463 / 500000000000000 : ℚ), (125000000000409 / 125000000000000 : ℚ)), ((125000000000409 / 125000000000000 : ℚ), (50000000000183 / 50000000000000 : ℚ)), ((50000000000183 / 50000000000000 : ℚ), (1000000000004093 / 1000000000000000 : ℚ)), ((1000000000004093 / 1000000000000000 : ℚ), (500000000002289 / 500000000000000 : ℚ)), ((500000000002289 / 500000000000000 : ℚ), (195312500001 / 195312500000 : ℚ)), ((195312500001 / 195312500000 : ℚ), (500000000002863 / 500000000000000 : ℚ)), ((500000000002863 / 500000000000000 : ℚ), (250000000001601 / 250000000000000 : ℚ)), ((250000000001601 / 250000000000000 : ℚ), (500000000003581 / 500000000000000 : ℚ)), ((500000000003581 / 500000000000000 : ℚ), (100000000000801 / 100000000000000 : ℚ)), ((100000000000801 / 100000000000000 : ℚ), (500000000004479 / 500000000000000 : ℚ))]
private lemma kBO_2 : BoundedOrdered (200000000000299 / 200000000000000 : ℚ) (500000000004479 / 500000000000000 : ℚ) kChunk_2 := by
  dsimp only [kChunk_2]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_3 : List (ℚ × ℚ) := [((500000000004479 / 500000000000000 : ℚ), (500000000005009 / 500000000000000 : ℚ)), ((500000000005009 / 500000000000000 : ℚ), (200000000002241 / 200000000000000 : ℚ)), ((200000000002241 / 200000000000000 : ℚ), (1000000000012531 / 1000000000000000 : ℚ)), ((1000000000012531 / 1000000000000000 : ℚ), (500000000007007 / 500000000000000 : ℚ)), ((500000000007007 / 500000000000000 : ℚ), (500000000007837 / 500000000000000 : ℚ)), ((500000000007837 / 500000000000000 : ℚ), (1000000000017529 / 1000000000000000 : ℚ)), ((1000000000017529 / 1000000000000000 : ℚ), (250000000004901 / 250000000000000 : ℚ)), ((250000000004901 / 250000000000000 : ℚ), (40000000000877 / 40000000000000 : ℚ)), ((40000000000877 / 40000000000000 : ℚ), (1000000000024521 / 1000000000000000 : ℚ)), ((1000000000024521 / 1000000000000000 : ℚ), (31250000000857 / 31250000000000 : ℚ)), ((31250000000857 / 31250000000000 : ℚ), (100000000003067 / 100000000000000 : ℚ)), ((100000000003067 / 100000000000000 : ℚ), (500000000017151 / 500000000000000 : ℚ)), ((500000000017151 / 500000000000000 : ℚ), (500000000019181 / 500000000000000 : ℚ)), ((500000000019181 / 500000000000000 : ℚ), (125000000005363 / 125000000000000 : ℚ)), ((125000000005363 / 125000000000000 : ℚ), (1000000000047983 / 1000000000000000 : ℚ)), ((1000000000047983 / 1000000000000000 : ℚ), (31250000001677 / 31250000000000 : ℚ))]
private lemma kBO_3 : BoundedOrdered (500000000004479 / 500000000000000 : ℚ) (31250000001677 / 31250000000000 : ℚ) kChunk_3 := by
  dsimp only [kChunk_3]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_4 : List (ℚ × ℚ) := [((31250000001677 / 31250000000000 : ℚ), (1000000000060017 / 1000000000000000 : ℚ)), ((1000000000060017 / 1000000000000000 : ℚ), (500000000033561 / 500000000000000 : ℚ)), ((500000000033561 / 500000000000000 : ℚ), (250000000018767 / 250000000000000 : ℚ)), ((250000000018767 / 250000000000000 : ℚ), (250000000020989 / 250000000000000 : ℚ)), ((250000000020989 / 250000000000000 : ℚ), (200000000018779 / 200000000000000 : ℚ)), ((200000000018779 / 200000000000000 : ℚ), (1000000000105011 / 1000000000000000 : ℚ)), ((1000000000105011 / 1000000000000000 : ℚ), (500000000058721 / 500000000000000 : ℚ)), ((500000000058721 / 500000000000000 : ℚ), (500000000065673 / 500000000000000 : ℚ)), ((500000000065673 / 500000000000000 : ℚ), (62500000009181 / 62500000000000 : ℚ)), ((62500000009181 / 62500000000000 : ℚ), (500000000082143 / 500000000000000 : ℚ)), ((500000000082143 / 500000000000000 : ℚ), (125000000022967 / 125000000000000 : ℚ)), ((125000000022967 / 125000000000000 : ℚ), (1000000000205487 / 1000000000000000 : ℚ)), ((1000000000205487 / 1000000000000000 : ℚ), (500000000114907 / 500000000000000 : ℚ)), ((500000000114907 / 500000000000000 : ℚ), (500000000128511 / 500000000000000 : ℚ)), ((500000000128511 / 500000000000000 : ℚ), (1000000000287449 / 1000000000000000 : ℚ)), ((1000000000287449 / 1000000000000000 : ℚ), (25000000008037 / 25000000000000 : ℚ))]
private lemma kBO_4 : BoundedOrdered (31250000001677 / 31250000000000 : ℚ) (25000000008037 / 25000000000000 : ℚ) kChunk_4 := by
  dsimp only [kChunk_4]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_5 : List (ℚ × ℚ) := [((25000000008037 / 25000000000000 : ℚ), (1000000000359539 / 1000000000000000 : ℚ)), ((1000000000359539 / 1000000000000000 : ℚ), (125000000050263 / 125000000000000 : ℚ)), ((125000000050263 / 125000000000000 : ℚ), (1000000000449707 / 1000000000000000 : ℚ)), ((1000000000449707 / 1000000000000000 : ℚ), (1000000000502947 / 1000000000000000 : ℚ)), ((1000000000502947 / 1000000000000000 : ℚ), (1000000000562489 / 1000000000000000 : ℚ)), ((1000000000562489 / 1000000000000000 : ℚ), (25000000015727 / 25000000000000 : ℚ)), ((25000000015727 / 25000000000000 : ℚ), (200000000140711 / 200000000000000 : ℚ)), ((200000000140711 / 200000000000000 : ℚ), (1000000000786847 / 1000000000000000 : ℚ)), ((1000000000786847 / 1000000000000000 : ℚ), (1000000000879999 / 1000000000000000 : ℚ)), ((1000000000879999 / 1000000000000000 : ℚ), (1000000000984179 / 1000000000000000 : ℚ)), ((1000000000984179 / 1000000000000000 : ℚ), (1000000001100693 / 1000000000000000 : ℚ)), ((1000000001100693 / 1000000000000000 : ℚ), (1000000001231001 / 1000000000000000 : ℚ)), ((1000000001231001 / 1000000000000000 : ℚ), (200000000275347 / 200000000000000 : ℚ)), ((200000000275347 / 200000000000000 : ℚ), (1000000001539723 / 1000000000000000 : ℚ)), ((1000000001539723 / 1000000000000000 : ℚ), (200000000344401 / 200000000000000 : ℚ)), ((200000000344401 / 200000000000000 : ℚ), (250000000481467 / 250000000000000 : ℚ))]
private lemma kBO_5 : BoundedOrdered (25000000008037 / 25000000000000 : ℚ) (250000000481467 / 250000000000000 : ℚ) kChunk_5 := by
  dsimp only [kChunk_5]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_6 : List (ℚ × ℚ) := [((250000000481467 / 250000000000000 : ℚ), (500000001076933 / 500000000000000 : ℚ)), ((500000001076933 / 500000000000000 : ℚ), (200000000481771 / 200000000000000 : ℚ)), ((200000000481771 / 200000000000000 : ℚ), (62500000168377 / 62500000000000 : ℚ)), ((62500000168377 / 62500000000000 : ℚ), (100000000301297 / 100000000000000 : ℚ)), ((100000000301297 / 100000000000000 : ℚ), (500000001684833 / 500000000000000 : ℚ)), ((500000001684833 / 500000000000000 : ℚ), (100000000376859 / 100000000000000 : ℚ)), ((100000000376859 / 100000000000000 : ℚ), (500000002107371 / 500000000000000 : ℚ)), ((500000002107371 / 500000000000000 : ℚ), (62500000294607 / 62500000000000 : ℚ)), ((62500000294607 / 62500000000000 : ℚ), (500000002635877 / 500000000000000 : ℚ)), ((500000002635877 / 500000000000000 : ℚ), (50000000294793 / 50000000000000 : ℚ)), ((50000000294793 / 50000000000000 : ℚ), (1000000006593853 / 1000000000000000 : ℚ)), ((1000000006593853 / 1000000000000000 : ℚ), (500000003687239 / 500000000000000 : ℚ)), ((500000003687239 / 500000000000000 : ℚ), (6250000051547 / 6250000000000 : ℚ)), ((6250000051547 / 6250000000000 : ℚ), (500000004611959 / 500000000000000 : ℚ)), ((500000004611959 / 500000000000000 : ℚ), (250000002578977 / 250000000000000 : ℚ)), ((250000002578977 / 250000000000000 : ℚ), (125000001442147 / 125000000000000 : ℚ))]
private lemma kBO_6 : BoundedOrdered (250000000481467 / 250000000000000 : ℚ) (125000001442147 / 125000000000000 : ℚ) kChunk_6 := by
  dsimp only [kChunk_6]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_7 : List (ℚ × ℚ) := [((125000001442147 / 125000000000000 : ℚ), (1000000012903027 / 1000000000000000 : ℚ)), ((1000000012903027 / 1000000000000000 : ℚ), (62500000901911 / 62500000000000 : ℚ)), ((62500000901911 / 62500000000000 : ℚ), (1000000016138967 / 1000000000000000 : ℚ)), ((1000000016138967 / 1000000000000000 : ℚ), (125000002256201 / 125000000000000 : ℚ)), ((125000002256201 / 125000000000000 : ℚ), (200000004037289 / 200000000000000 : ℚ)), ((200000004037289 / 200000000000000 : ℚ), (200000004515251 / 200000000000000 : ℚ)), ((200000004515251 / 200000000000000 : ℚ), (1000000025248987 / 1000000000000000 : ℚ)), ((1000000025248987 / 1000000000000000 : ℚ), (125000003529767 / 125000000000000 : ℚ)), ((125000003529767 / 125000000000000 : ℚ), (25000000789529 / 25000000000000 : ℚ)), ((25000000789529 / 25000000000000 : ℚ), (200000007063991 / 200000000000000 : ℚ)), ((200000007063991 / 200000000000000 : ℚ), (500000019750687 / 500000000000000 : ℚ)), ((500000019750687 / 500000000000000 : ℚ), (500000022088909 / 500000000000000 : ℚ)), ((500000022088909 / 500000000000000 : ℚ), (250000012351973 / 250000000000000 : ℚ)), ((250000012351973 / 250000000000000 : ℚ), (500000027628569 / 500000000000000 : ℚ)), ((500000027628569 / 500000000000000 : ℚ), (500000030899429 / 500000000000000 : ℚ)), ((500000030899429 / 500000000000000 : ℚ), (1000000069115031 / 1000000000000000 : ℚ))]
private lemma kBO_7 : BoundedOrdered (125000001442147 / 125000000000000 : ℚ) (1000000069115031 / 1000000000000000 : ℚ) kChunk_7 := by
  dsimp only [kChunk_7]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_8 : List (ℚ × ℚ) := [((1000000069115031 / 1000000000000000 : ℚ), (1000000077297343 / 1000000000000000 : ℚ)), ((1000000077297343 / 1000000000000000 : ℚ), (500000043224167 / 500000000000000 : ℚ)), ((500000043224167 / 500000000000000 : ℚ), (500000048341341 / 500000000000000 : ℚ)), ((500000048341341 / 500000000000000 : ℚ), (100000010813 / 100000000000 : ℚ)), ((100000010813 / 100000000000 : ℚ), (100000012093 / 100000000000 : ℚ)), ((100000012093 / 100000000000 : ℚ), (4000000541 / 4000000000 : ℚ)), ((4000000541 / 4000000000 : ℚ), (50000007563 / 50000000000 : ℚ)), ((50000007563 / 50000000000 : ℚ), (25000004229 / 25000000000 : ℚ)), ((25000004229 / 25000000000 : ℚ), (100000018919 / 100000000000 : ℚ)), ((100000018919 / 100000000000 : ℚ), (100000021159 / 100000000000 : ℚ)), ((100000021159 / 100000000000 : ℚ), (6250001479 / 6250000000 : ℚ)), ((6250001479 / 6250000000 : ℚ), (20000005293 / 20000000000 : ℚ)), ((20000005293 / 20000000000 : ℚ), (50000014799 / 50000000000 : ℚ)), ((50000014799 / 50000000000 : ℚ), (100000033103 / 100000000000 : ℚ)), ((100000033103 / 100000000000 : ℚ), (100000037021 / 100000000000 : ℚ)), ((100000037021 / 100000000000 : ℚ), (25000010351 / 25000000000 : ℚ))]
private lemma kBO_8 : BoundedOrdered (1000000069115031 / 1000000000000000 : ℚ) (25000010351 / 25000000000 : ℚ) kChunk_8 := by
  dsimp only [kChunk_8]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_9 : List (ℚ × ℚ) := [((25000010351 / 25000000000 : ℚ), (50000023153 / 50000000000 : ℚ)), ((50000023153 / 50000000000 : ℚ), (25000012947 / 25000000000 : ℚ)), ((25000012947 / 25000000000 : ℚ), (100000057919 / 100000000000 : ℚ)), ((100000057919 / 100000000000 : ℚ), (12500008097 / 12500000000 : ℚ)), ((12500008097 / 12500000000 : ℚ), (20000014489 / 20000000000 : ℚ)), ((20000014489 / 20000000000 : ℚ), (100000081021 / 100000000000 : ℚ)), ((100000081021 / 100000000000 : ℚ), (100000090613 / 100000000000 : ℚ)), ((100000090613 / 100000000000 : ℚ), (5000005067 / 5000000000 : ℚ)), ((5000005067 / 5000000000 : ℚ), (50000056669 / 50000000000 : ℚ)), ((50000056669 / 50000000000 : ℚ), (20000025351 / 20000000000 : ℚ)), ((20000025351 / 20000000000 : ℚ), (100000141761 / 100000000000 : ℚ)), ((100000141761 / 100000000000 : ℚ), (6250009909 / 6250000000 : ℚ)), ((6250009909 / 6250000000 : ℚ), (50000088657 / 50000000000 : ℚ)), ((50000088657 / 50000000000 : ℚ), (20000039661 / 20000000000 : ℚ)), ((20000039661 / 20000000000 : ℚ), (50000110891 / 50000000000 : ℚ)), ((50000110891 / 50000000000 : ℚ), (50000124019 / 50000000000 : ℚ))]
private lemma kBO_9 : BoundedOrdered (25000010351 / 25000000000 : ℚ) (50000124019 / 50000000000 : ℚ) kChunk_9 := by
  dsimp only [kChunk_9]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_10 : List (ℚ × ℚ) := [((50000124019 / 50000000000 : ℚ), (100000277403 / 100000000000 : ℚ)), ((100000277403 / 100000000000 : ℚ), (100000310243 / 100000000000 : ℚ)), ((100000310243 / 100000000000 : ℚ), (25000086743 / 25000000000 : ℚ)), ((25000086743 / 25000000000 : ℚ), (100000388049 / 100000000000 : ℚ)), ((100000388049 / 100000000000 : ℚ), (100000433989 / 100000000000 : ℚ)), ((100000433989 / 100000000000 : ℚ), (12500060671 / 12500000000 : ℚ)), ((12500060671 / 12500000000 : ℚ), (100000542829 / 100000000000 : ℚ)), ((100000542829 / 100000000000 : ℚ), (100000607093 / 100000000000 : ℚ)), ((100000607093 / 100000000000 : ℚ), (25000169741 / 25000000000 : ℚ)), ((25000169741 / 25000000000 : ℚ), (20000151869 / 20000000000 : ℚ)), ((20000151869 / 20000000000 : ℚ), (100000849241 / 100000000000 : ℚ)), ((100000849241 / 100000000000 : ℚ), (5000047489 / 5000000000 : ℚ)), ((5000047489 / 5000000000 : ℚ), (50000531 / 50000000 : ℚ)), ((50000531 / 50000000 : ℚ), (25000297 / 25000000 : ℚ)), ((25000297 / 25000000 : ℚ), (100001329 / 100000000 : ℚ)), ((100001329 / 100000000 : ℚ), (50000743 / 50000000 : ℚ))]
private lemma kBO_10 : BoundedOrdered (50000124019 / 50000000000 : ℚ) (50000743 / 50000000 : ℚ) kChunk_10 := by
  dsimp only [kChunk_10]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_11 : List (ℚ × ℚ) := [((50000743 / 50000000 : ℚ), (50000831 / 50000000 : ℚ)), ((50000831 / 50000000 : ℚ), (100001859 / 100000000 : ℚ)), ((100001859 / 100000000 : ℚ), (100002079 / 100000000 : ℚ)), ((100002079 / 100000000 : ℚ), (4000093 / 4000000 : ℚ)), ((4000093 / 4000000 : ℚ), (500013 / 500000 : ℚ)), ((500013 / 500000 : ℚ), (25000727 / 25000000 : ℚ)), ((25000727 / 25000000 : ℚ), (25000813 / 25000000 : ℚ)), ((25000813 / 25000000 : ℚ), (100003637 / 100000000 : ℚ)), ((100003637 / 100000000 : ℚ), (100004067 / 100000000 : ℚ)), ((100004067 / 100000000 : ℚ), (100004549 / 100000000 : ℚ)), ((100004549 / 100000000 : ℚ), (100005087 / 100000000 : ℚ)), ((100005087 / 100000000 : ℚ), (10000569 / 10000000 : ℚ)), ((10000569 / 10000000 : ℚ), (100006363 / 100000000 : ℚ)), ((100006363 / 100000000 : ℚ), (100007117 / 100000000 : ℚ)), ((100007117 / 100000000 : ℚ), (100007959 / 100000000 : ℚ)), ((100007959 / 100000000 : ℚ), (50004451 / 50000000 : ℚ))]
private lemma kBO_11 : BoundedOrdered (50000743 / 50000000 : ℚ) (50004451 / 50000000 : ℚ) kChunk_11 := by
  dsimp only [kChunk_11]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_12 : List (ℚ × ℚ) := [((50004451 / 50000000 : ℚ), (20001991 / 20000000 : ℚ)), ((20001991 / 20000000 : ℚ), (50005567 / 50000000 : ℚ)), ((50005567 / 50000000 : ℚ), (25003113 / 25000000 : ℚ)), ((25003113 / 25000000 : ℚ), (50006963 / 50000000 : ℚ)), ((50006963 / 50000000 : ℚ), (4000623 / 4000000 : ℚ)), ((4000623 / 4000000 : ℚ), (100017419 / 100000000 : ℚ)), ((100017419 / 100000000 : ℚ), (100019481 / 100000000 : ℚ)), ((100019481 / 100000000 : ℚ), (100021787 / 100000000 : ℚ)), ((100021787 / 100000000 : ℚ), (50012183 / 50000000 : ℚ)), ((50012183 / 50000000 : ℚ), (100027251 / 100000000 : ℚ)), ((100027251 / 100000000 : ℚ), (100030477 / 100000000 : ℚ)), ((100030477 / 100000000 : ℚ), (20006817 / 20000000 : ℚ)), ((20006817 / 20000000 : ℚ), (100038121 / 100000000 : ℚ)), ((100038121 / 100000000 : ℚ), (50021317 / 50000000 : ℚ)), ((50021317 / 50000000 : ℚ), (100047681 / 100000000 : ℚ)), ((100047681 / 100000000 : ℚ), (50026663 / 50000000 : ℚ))]
private lemma kBO_12 : BoundedOrdered (50004451 / 50000000 : ℚ) (50026663 / 50000000 : ℚ) kChunk_12 := by
  dsimp only [kChunk_12]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_13 : List (ℚ × ℚ) := [((50026663 / 50000000 : ℚ), (100059639 / 100000000 : ℚ)), ((100059639 / 100000000 : ℚ), (100066699 / 100000000 : ℚ)), ((100066699 / 100000000 : ℚ), (25018649 / 25000000 : ℚ)), ((25018649 / 25000000 : ℚ), (100083427 / 100000000 : ℚ)), ((100083427 / 100000000 : ℚ), (100093303 / 100000000 : ℚ)), ((100093303 / 100000000 : ℚ), (12513 / 12500 : ℚ)), ((12513 / 12500 : ℚ), (100117 / 100000 : ℚ)), ((100117 / 100000 : ℚ), (100131 / 100000 : ℚ)), ((100131 / 100000 : ℚ), (50073 / 50000 : ℚ)), ((50073 / 50000 : ℚ), (100163 / 100000 : ℚ)), ((100163 / 100000 : ℚ), (100183 / 100000 : ℚ)), ((100183 / 100000 : ℚ), (25051 / 25000 : ℚ)), ((25051 / 25000 : ℚ), (25057 / 25000 : ℚ)), ((25057 / 25000 : ℚ), (20051 / 20000 : ℚ)), ((20051 / 20000 : ℚ), (50143 / 50000 : ℚ)), ((50143 / 50000 : ℚ), (100319 / 100000 : ℚ))]
private lemma kBO_13 : BoundedOrdered (50026663 / 50000000 : ℚ) (100319 / 100000 : ℚ) kChunk_13 := by
  dsimp only [kChunk_13]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_14 : List (ℚ × ℚ) := [((100319 / 100000 : ℚ), (100357 / 100000 : ℚ)), ((100357 / 100000 : ℚ), (251 / 250 : ℚ)), ((251 / 250 : ℚ), (100447 / 100000 : ℚ)), ((100447 / 100000 : ℚ), (201 / 200 : ℚ)), ((201 / 200 : ℚ), (100559 / 100000 : ℚ)), ((100559 / 100000 : ℚ), (161 / 160 : ℚ)), ((161 / 160 : ℚ), (100699 / 100000 : ℚ)), ((100699 / 100000 : ℚ), (50391 / 50000 : ℚ)), ((50391 / 50000 : ℚ), (50437 / 50000 : ℚ)), ((50437 / 50000 : ℚ), (50489 / 50000 : ℚ)), ((50489 / 50000 : ℚ), (50547 / 50000 : ℚ)), ((50547 / 50000 : ℚ), (101223 / 100000 : ℚ)), ((101223 / 100000 : ℚ), (12671 / 12500 : ℚ)), ((12671 / 12500 : ℚ), (10153 / 10000 : ℚ)), ((10153 / 10000 : ℚ), (101711 / 100000 : ℚ)), ((101711 / 100000 : ℚ), (50957 / 50000 : ℚ))]
private lemma kBO_14 : BoundedOrdered (100319 / 100000 : ℚ) (50957 / 50000 : ℚ) kChunk_14 := by
  dsimp only [kChunk_14]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_15 : List (ℚ × ℚ) := [((50957 / 50000 : ℚ), (5107 / 5000 : ℚ)), ((5107 / 5000 : ℚ), (51197 / 50000 : ℚ)), ((51197 / 50000 : ℚ), (102677 / 100000 : ℚ)), ((102677 / 100000 : ℚ), (51497 / 50000 : ℚ)), ((51497 / 50000 : ℚ), (25837 / 25000 : ℚ)), ((25837 / 25000 : ℚ), (20749 / 20000 : ℚ)), ((20749 / 20000 : ℚ), (26047 / 25000 : ℚ)), ((26047 / 25000 : ℚ), (26171 / 25000 : ℚ)), ((26171 / 25000 : ℚ), (105239 / 100000 : ℚ)), ((105239 / 100000 : ℚ), (105859 / 100000 : ℚ)), ((105859 / 100000 : ℚ), (13319 / 12500 : ℚ)), ((13319 / 12500 : ℚ), (3354 / 3125 : ℚ)), ((3354 / 3125 : ℚ), (27049 / 25000 : ℚ)), ((27049 / 25000 : ℚ), (54583 / 50000 : ℚ)), ((54583 / 50000 : ℚ), (110251 / 100000 : ℚ)), ((110251 / 100000 : ℚ), (22293 / 20000 : ℚ))]
private lemma kBO_15 : BoundedOrdered (50957 / 50000 : ℚ) (22293 / 20000 : ℚ) kChunk_15 := by
  dsimp only [kChunk_15]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_16 : List (ℚ × ℚ) := [((22293 / 20000 : ℚ), (56411 / 50000 : ℚ)), ((56411 / 50000 : ℚ), (5717 / 5000 : ℚ)), ((5717 / 5000 : ℚ), (116037 / 100000 : ℚ)), ((116037 / 100000 : ℚ), (7371 / 6250 : ℚ)), ((7371 / 6250 : ℚ), (120059 / 100000 : ℚ)), ((120059 / 100000 : ℚ), (61217 / 50000 : ℚ)), ((61217 / 50000 : ℚ), (12509 / 10000 : ℚ)), ((12509 / 10000 : ℚ), (31489 / 25000 : ℚ)), ((31489 / 25000 : ℚ), (63 / 50 : ℚ)), ((63 / 50 : ℚ), (1317 / 1000 : ℚ)), ((1317 / 1000 : ℚ), (1377 / 1000 : ℚ)), ((1377 / 1000 : ℚ), (1439 / 1000 : ℚ)), ((1439 / 1000 : ℚ), (188 / 125 : ℚ)), ((188 / 125 : ℚ), (393 / 250 : ℚ)), ((393 / 250 : ℚ), (1643 / 1000 : ℚ)), ((1643 / 1000 : ℚ), (1717 / 1000 : ℚ))]
private lemma kBO_16 : BoundedOrdered (22293 / 20000 : ℚ) (1717 / 1000 : ℚ) kChunk_16 := by
  dsimp only [kChunk_16]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_17 : List (ℚ × ℚ) := [((1717 / 1000 : ℚ), (359 / 200 : ℚ)), ((359 / 200 : ℚ), (469 / 250 : ℚ)), ((469 / 250 : ℚ), (1961 / 1000 : ℚ)), ((1961 / 1000 : ℚ), (41 / 20 : ℚ)), ((41 / 20 : ℚ), (2143 / 1000 : ℚ)), ((2143 / 1000 : ℚ), (56 / 25 : ℚ)), ((56 / 25 : ℚ), (2341 / 1000 : ℚ)), ((2341 / 1000 : ℚ), (2447 / 1000 : ℚ)), ((2447 / 1000 : ℚ), (1279 / 500 : ℚ)), ((1279 / 500 : ℚ), (1337 / 500 : ℚ)), ((1337 / 500 : ℚ), (559 / 200 : ℚ)), ((559 / 200 : ℚ), (2921 / 1000 : ℚ)), ((2921 / 1000 : ℚ), (3053 / 1000 : ℚ)), ((3053 / 1000 : ℚ), (3191 / 1000 : ℚ)), ((3191 / 1000 : ℚ), (667 / 200 : ℚ)), ((667 / 200 : ℚ), (1743 / 500 : ℚ))]
private lemma kBO_17 : BoundedOrdered (1717 / 1000 : ℚ) (1743 / 500 : ℚ) kChunk_17 := by
  dsimp only [kChunk_17]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_18 : List (ℚ × ℚ) := [((1743 / 500 : ℚ), (3643 / 1000 : ℚ)), ((3643 / 1000 : ℚ), (3807 / 1000 : ℚ)), ((3807 / 1000 : ℚ), (3979 / 1000 : ℚ)), ((3979 / 1000 : ℚ), (4159 / 1000 : ℚ)), ((4159 / 1000 : ℚ), (4347 / 1000 : ℚ)), ((4347 / 1000 : ℚ), (4543 / 1000 : ℚ)), ((4543 / 1000 : ℚ), (1187 / 250 : ℚ)), ((1187 / 250 : ℚ), (2481 / 500 : ℚ)), ((2481 / 500 : ℚ), (2593 / 500 : ℚ)), ((2593 / 500 : ℚ), (271 / 50 : ℚ)), ((271 / 50 : ℚ), (708 / 125 : ℚ)), ((708 / 125 : ℚ), (5919 / 1000 : ℚ)), ((5919 / 1000 : ℚ), (3093 / 500 : ℚ)), ((3093 / 500 : ℚ), (1293 / 200 : ℚ)), ((1293 / 200 : ℚ), (1689 / 250 : ℚ)), ((1689 / 250 : ℚ), (7061 / 1000 : ℚ))]
private lemma kBO_18 : BoundedOrdered (1743 / 500 : ℚ) (7061 / 1000 : ℚ) kChunk_18 := by
  dsimp only [kChunk_18]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_19 : List (ℚ × ℚ) := [((7061 / 1000 : ℚ), (7379 / 1000 : ℚ)), ((7379 / 1000 : ℚ), (964 / 125 : ℚ)), ((964 / 125 : ℚ), (403 / 50 : ℚ)), ((403 / 50 : ℚ), (8423 / 1000 : ℚ)), ((8423 / 1000 : ℚ), (8803 / 1000 : ℚ)), ((8803 / 1000 : ℚ), (46 / 5 : ℚ)), ((46 / 5 : ℚ), (1923 / 200 : ℚ)), ((1923 / 200 : ℚ), (1256 / 125 : ℚ)), ((1256 / 125 : ℚ), (10501 / 1000 : ℚ)), ((10501 / 1000 : ℚ), (5487 / 500 : ℚ)), ((5487 / 500 : ℚ), (2867 / 250 : ℚ)), ((2867 / 250 : ℚ), (2397 / 200 : ℚ)), ((2397 / 200 : ℚ), (501 / 40 : ℚ)), ((501 / 40 : ℚ), (13089 / 1000 : ℚ)), ((13089 / 1000 : ℚ), (13679 / 1000 : ℚ)), ((13679 / 1000 : ℚ), (2859 / 200 : ℚ))]
private lemma kBO_19 : BoundedOrdered (7061 / 1000 : ℚ) (2859 / 200 : ℚ) kChunk_19 := by
  dsimp only [kChunk_19]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_20 : List (ℚ × ℚ) := [((2859 / 200 : ℚ), (14939 / 1000 : ℚ)), ((14939 / 1000 : ℚ), (3903 / 250 : ℚ)), ((3903 / 250 : ℚ), (3263 / 200 : ℚ)), ((3263 / 200 : ℚ), (341 / 20 : ℚ)), ((341 / 20 : ℚ), (8909 / 500 : ℚ)), ((8909 / 500 : ℚ), (931 / 50 : ℚ)), ((931 / 50 : ℚ), (9729 / 500 : ℚ)), ((9729 / 500 : ℚ), (10167 / 500 : ℚ)), ((10167 / 500 : ℚ), (85 / 4 : ℚ)), ((85 / 4 : ℚ), (22207 / 1000 : ℚ)), ((22207 / 1000 : ℚ), (23207 / 1000 : ℚ)), ((23207 / 1000 : ℚ), (6063 / 250 : ℚ)), ((6063 / 250 : ℚ), (3168 / 125 : ℚ)), ((3168 / 125 : ℚ), (5297 / 200 : ℚ)), ((5297 / 200 : ℚ), (27677 / 1000 : ℚ)), ((27677 / 1000 : ℚ), (28923 / 1000 : ℚ))]
private lemma kBO_20 : BoundedOrdered (2859 / 200 : ℚ) (28923 / 1000 : ℚ) kChunk_20 := by
  dsimp only [kChunk_20]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_21 : List (ℚ × ℚ) := [((28923 / 1000 : ℚ), (1209 / 40 : ℚ)), ((1209 / 40 : ℚ), (15793 / 500 : ℚ)), ((15793 / 500 : ℚ), (4126 / 125 : ℚ)), ((4126 / 125 : ℚ), (17247 / 500 : ℚ)), ((17247 / 500 : ℚ), (36047 / 1000 : ℚ)), ((36047 / 1000 : ℚ), (3767 / 100 : ℚ)), ((3767 / 100 : ℚ), (19683 / 500 : ℚ)), ((19683 / 500 : ℚ), (20569 / 500 : ℚ)), ((20569 / 500 : ℚ), (4299 / 100 : ℚ)), ((4299 / 100 : ℚ), (1797 / 40 : ℚ)), ((1797 / 40 : ℚ), (46947 / 1000 : ℚ)), ((46947 / 1000 : ℚ), (2453 / 50 : ℚ)), ((2453 / 50 : ℚ), (12817 / 250 : ℚ)), ((12817 / 250 : ℚ), (6697 / 125 : ℚ)), ((6697 / 125 : ℚ), (55987 / 1000 : ℚ)), ((55987 / 1000 : ℚ), (58507 / 1000 : ℚ))]
private lemma kBO_21 : BoundedOrdered (28923 / 1000 : ℚ) (58507 / 1000 : ℚ) kChunk_21 := by
  dsimp only [kChunk_21]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_22 : List (ℚ × ℚ) := [((58507 / 1000 : ℚ), (3057 / 50 : ℚ)), ((3057 / 50 : ℚ), (15973 / 250 : ℚ)), ((15973 / 250 : ℚ), (8346 / 125 : ℚ)), ((8346 / 125 : ℚ), (69773 / 1000 : ℚ)), ((69773 / 1000 : ℚ), (72913 / 1000 : ℚ)), ((72913 / 1000 : ℚ), (15239 / 200 : ℚ)), ((15239 / 200 : ℚ), (9953 / 125 : ℚ)), ((9953 / 125 : ℚ), (10401 / 125 : ℚ)), ((10401 / 125 : ℚ), (86953 / 1000 : ℚ)), ((86953 / 1000 : ℚ), (45433 / 500 : ℚ)), ((45433 / 500 : ℚ), (18991 / 200 : ℚ)), ((18991 / 200 : ℚ), (24807 / 250 : ℚ)), ((24807 / 250 : ℚ), (51847 / 500 : ℚ)), ((51847 / 500 : ℚ), (108361 / 1000 : ℚ)), ((108361 / 1000 : ℚ), (56619 / 500 : ℚ)), ((56619 / 500 : ℚ), (59167 / 500 : ℚ))]
private lemma kBO_22 : BoundedOrdered (58507 / 1000 : ℚ) (59167 / 500 : ℚ) kChunk_22 := by
  dsimp only [kChunk_22]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_23 : List (ℚ × ℚ) := [((59167 / 500 : ℚ), (6183 / 50 : ℚ)), ((6183 / 50 : ℚ), (5169 / 40 : ℚ)), ((5169 / 40 : ℚ), (135041 / 1000 : ℚ)), ((135041 / 1000 : ℚ), (70559 / 500 : ℚ)), ((70559 / 500 : ℚ), (147469 / 1000 : ℚ)), ((147469 / 1000 : ℚ), (77053 / 500 : ℚ)), ((77053 / 500 : ℚ), (161041 / 1000 : ℚ)), ((161041 / 1000 : ℚ), (21036 / 125 : ℚ)), ((21036 / 125 : ℚ), (175861 / 1000 : ℚ)), ((175861 / 1000 : ℚ), (7351 / 40 : ℚ)), ((7351 / 40 : ℚ), (38409 / 200 : ℚ)), ((38409 / 200 : ℚ), (25086 / 125 : ℚ)), ((25086 / 125 : ℚ), (209719 / 1000 : ℚ)), ((209719 / 1000 : ℚ), (219157 / 1000 : ℚ)), ((219157 / 1000 : ℚ), (11451 / 50 : ℚ)), ((11451 / 50 : ℚ), (119663 / 500 : ℚ))]
private lemma kBO_23 : BoundedOrdered (59167 / 500 : ℚ) (119663 / 500 : ℚ) kChunk_23 := by
  dsimp only [kChunk_23]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_24 : List (ℚ × ℚ) := [((119663 / 500 : ℚ), (31262 / 125 : ℚ)), ((31262 / 125 : ℚ), (261351 / 1000 : ℚ)), ((261351 / 1000 : ℚ), (34139 / 125 : ℚ)), ((34139 / 125 : ℚ), (285403 / 1000 : ℚ)), ((285403 / 1000 : ℚ), (298247 / 1000 : ℚ)), ((298247 / 1000 : ℚ), (311669 / 1000 : ℚ)), ((311669 / 1000 : ℚ), (65139 / 200 : ℚ)), ((65139 / 200 : ℚ), (42544 / 125 : ℚ)), ((42544 / 125 : ℚ), (88917 / 250 : ℚ)), ((88917 / 250 : ℚ), (185837 / 500 : ℚ)), ((185837 / 500 : ℚ), (1942 / 5 : ℚ)), ((1942 / 5 : ℚ), (405879 / 1000 : ℚ)), ((405879 / 1000 : ℚ), (53018 / 125 : ℚ)), ((53018 / 125 : ℚ), (443231 / 1000 : ℚ)), ((443231 / 1000 : ℚ), (463177 / 1000 : ℚ)), ((463177 / 1000 : ℚ), (24201 / 50 : ℚ))]
private lemma kBO_24 : BoundedOrdered (119663 / 500 : ℚ) (24201 / 50 : ℚ) kChunk_24 := by
  dsimp only [kChunk_24]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def kChunk_25 : List (ℚ × ℚ) := [((24201 / 50 : ℚ), (505801 / 1000 : ℚ)), ((505801 / 1000 : ℚ), (512 : ℚ))]
private lemma kBO_25 : BoundedOrdered (24201 / 50 : ℚ) (512 : ℚ) kChunk_25 := by
  dsimp only [kChunk_25]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

/-- Disjoint rational `t`-shells `(ta, tb)` in `(1, 512]` for the `K` kernel sum. -/
def kShells : List (ℚ × ℚ) := kChunk_0 ++ kChunk_1 ++ kChunk_2 ++ kChunk_3 ++ kChunk_4 ++ kChunk_5 ++ kChunk_6 ++ kChunk_7 ++ kChunk_8 ++ kChunk_9 ++ kChunk_10 ++ kChunk_11 ++ kChunk_12 ++ kChunk_13 ++ kChunk_14 ++ kChunk_15 ++ kChunk_16 ++ kChunk_17 ++ kChunk_18 ++ kChunk_19 ++ kChunk_20 ++ kChunk_21 ++ kChunk_22 ++ kChunk_23 ++ kChunk_24 ++ kChunk_25

private lemma kShells_bo : BoundedOrdered (500000000000021 / 500000000000000 : ℚ) (512 : ℚ) kShells := by
  dsimp only [kShells]
  refine boundedOrdered_append kBO_25 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_24 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_23 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_22 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_21 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_20 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_19 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_18 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_17 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_16 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_15 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_14 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_13 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_12 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_11 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_10 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_9 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_8 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_7 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_6 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_5 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_4 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_3 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_2 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append kBO_1 (by norm_num) (by norm_num) ?_
  exact kBO_0

lemma kShells_valid : ∀ p ∈ kShells, (500000000000021 / 500000000000000 : ℚ) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (512 : ℚ) :=
  kShells_bo.1

lemma kShells_pairwise : List.Pairwise (fun p q : ℚ × ℚ ↦ p.2 ≤ q.1) kShells :=
  kShells_bo.2

def jtChunk_0 : List (ℚ × ℚ) := [((5001 / 5000 : ℚ), (101 / 100 : ℚ)), ((101 / 100 : ℚ), (51 / 50 : ℚ)), ((51 / 50 : ℚ), (103 / 100 : ℚ)), ((103 / 100 : ℚ), (26 / 25 : ℚ)), ((26 / 25 : ℚ), (21 / 20 : ℚ)), ((21 / 20 : ℚ), (53 / 50 : ℚ)), ((53 / 50 : ℚ), (107 / 100 : ℚ)), ((107 / 100 : ℚ), (27 / 25 : ℚ)), ((27 / 25 : ℚ), (109 / 100 : ℚ)), ((109 / 100 : ℚ), (11 / 10 : ℚ)), ((11 / 10 : ℚ), (111 / 100 : ℚ)), ((111 / 100 : ℚ), (28 / 25 : ℚ)), ((28 / 25 : ℚ), (113 / 100 : ℚ)), ((113 / 100 : ℚ), (57 / 50 : ℚ)), ((57 / 50 : ℚ), (23 / 20 : ℚ)), ((23 / 20 : ℚ), (29 / 25 : ℚ))]
private lemma jtBO_0 : BoundedOrdered (5001 / 5000 : ℚ) (29 / 25 : ℚ) jtChunk_0 := by
  dsimp only [jtChunk_0]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def jtChunk_1 : List (ℚ × ℚ) := [((29 / 25 : ℚ), (117 / 100 : ℚ)), ((117 / 100 : ℚ), (59 / 50 : ℚ)), ((59 / 50 : ℚ), (119 / 100 : ℚ)), ((119 / 100 : ℚ), (6 / 5 : ℚ)), ((6 / 5 : ℚ), (121 / 100 : ℚ)), ((121 / 100 : ℚ), (319 / 250 : ℚ)), ((319 / 250 : ℚ), (673 / 500 : ℚ)), ((673 / 500 : ℚ), (71 / 50 : ℚ)), ((71 / 50 : ℚ), (749 / 500 : ℚ)), ((749 / 500 : ℚ), (79 / 50 : ℚ)), ((79 / 50 : ℚ), (833 / 500 : ℚ)), ((833 / 500 : ℚ), (1757 / 1000 : ℚ)), ((1757 / 1000 : ℚ), (1853 / 1000 : ℚ)), ((1853 / 1000 : ℚ), (977 / 500 : ℚ)), ((977 / 500 : ℚ), (2061 / 1000 : ℚ)), ((2061 / 1000 : ℚ), (1087 / 500 : ℚ))]
private lemma jtBO_1 : BoundedOrdered (29 / 25 : ℚ) (1087 / 500 : ℚ) jtChunk_1 := by
  dsimp only [jtChunk_1]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def jtChunk_2 : List (ℚ × ℚ) := [((1087 / 500 : ℚ), (2293 / 1000 : ℚ)), ((2293 / 1000 : ℚ), (2419 / 1000 : ℚ)), ((2419 / 1000 : ℚ), (319 / 125 : ℚ)), ((319 / 125 : ℚ), (673 / 250 : ℚ)), ((673 / 250 : ℚ), (71 / 25 : ℚ)), ((71 / 25 : ℚ), (749 / 250 : ℚ)), ((749 / 250 : ℚ), (79 / 25 : ℚ)), ((79 / 25 : ℚ), (3333 / 1000 : ℚ)), ((3333 / 1000 : ℚ), (879 / 250 : ℚ)), ((879 / 250 : ℚ), (3709 / 1000 : ℚ)), ((3709 / 1000 : ℚ), (489 / 125 : ℚ)), ((489 / 125 : ℚ), (4127 / 1000 : ℚ)), ((4127 / 1000 : ℚ), (4353 / 1000 : ℚ)), ((4353 / 1000 : ℚ), (574 / 125 : ℚ)), ((574 / 125 : ℚ), (1211 / 250 : ℚ)), ((1211 / 250 : ℚ), (511 / 100 : ℚ))]
private lemma jtBO_2 : BoundedOrdered (1087 / 500 : ℚ) (511 / 100 : ℚ) jtChunk_2 := by
  dsimp only [jtChunk_2]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def jtChunk_3 : List (ℚ × ℚ) := [((511 / 100 : ℚ), (5391 / 1000 : ℚ)), ((5391 / 1000 : ℚ), (5687 / 1000 : ℚ)), ((5687 / 1000 : ℚ), (5999 / 1000 : ℚ)), ((5999 / 1000 : ℚ), (791 / 125 : ℚ)), ((791 / 125 : ℚ), (1669 / 250 : ℚ)), ((1669 / 250 : ℚ), (7043 / 1000 : ℚ)), ((7043 / 1000 : ℚ), (743 / 100 : ℚ)), ((743 / 100 : ℚ), (3919 / 500 : ℚ)), ((3919 / 500 : ℚ), (8269 / 1000 : ℚ)), ((8269 / 1000 : ℚ), (8723 / 1000 : ℚ)), ((8723 / 1000 : ℚ), (4601 / 500 : ℚ)), ((4601 / 500 : ℚ), (2427 / 250 : ℚ)), ((2427 / 250 : ℚ), (10241 / 1000 : ℚ)), ((10241 / 1000 : ℚ), (2701 / 250 : ℚ)), ((2701 / 250 : ℚ), (5699 / 500 : ℚ)), ((5699 / 500 : ℚ), (1503 / 125 : ℚ))]
private lemma jtBO_3 : BoundedOrdered (511 / 100 : ℚ) (1503 / 125 : ℚ) jtChunk_3 := by
  dsimp only [jtChunk_3]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def jtChunk_4 : List (ℚ × ℚ) := [((1503 / 125 : ℚ), (2537 / 200 : ℚ)), ((2537 / 200 : ℚ), (6691 / 500 : ℚ)), ((6691 / 500 : ℚ), (7059 / 500 : ℚ)), ((7059 / 500 : ℚ), (7447 / 500 : ℚ)), ((7447 / 500 : ℚ), (15713 / 1000 : ℚ)), ((15713 / 1000 : ℚ), (16577 / 1000 : ℚ)), ((16577 / 1000 : ℚ), (2186 / 125 : ℚ)), ((2186 / 125 : ℚ), (18449 / 1000 : ℚ)), ((18449 / 1000 : ℚ), (19463 / 1000 : ℚ)), ((19463 / 1000 : ℚ), (20533 / 1000 : ℚ)), ((20533 / 1000 : ℚ), (10831 / 500 : ℚ)), ((10831 / 500 : ℚ), (22853 / 1000 : ℚ)), ((22853 / 1000 : ℚ), (24109 / 1000 : ℚ)), ((24109 / 1000 : ℚ), (12717 / 500 : ℚ)), ((12717 / 500 : ℚ), (3354 / 125 : ℚ)), ((3354 / 125 : ℚ), (28307 / 1000 : ℚ))]
private lemma jtBO_4 : BoundedOrdered (1503 / 125 : ℚ) (28307 / 1000 : ℚ) jtChunk_4 := by
  dsimp only [jtChunk_4]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def jtChunk_5 : List (ℚ × ℚ) := [((28307 / 1000 : ℚ), (29863 / 1000 : ℚ)), ((29863 / 1000 : ℚ), (6301 / 200 : ℚ)), ((6301 / 200 : ℚ), (33237 / 1000 : ℚ)), ((33237 / 1000 : ℚ), (7013 / 200 : ℚ)), ((7013 / 200 : ℚ), (36993 / 1000 : ℚ)), ((36993 / 1000 : ℚ), (39027 / 1000 : ℚ)), ((39027 / 1000 : ℚ), (41173 / 1000 : ℚ)), ((41173 / 1000 : ℚ), (43437 / 1000 : ℚ)), ((43437 / 1000 : ℚ), (22913 / 500 : ℚ)), ((22913 / 500 : ℚ), (24173 / 500 : ℚ)), ((24173 / 500 : ℚ), (10201 / 200 : ℚ)), ((10201 / 200 : ℚ), (5381 / 100 : ℚ)), ((5381 / 100 : ℚ), (56769 / 1000 : ℚ)), ((56769 / 1000 : ℚ), (59891 / 1000 : ℚ)), ((59891 / 1000 : ℚ), (12637 / 200 : ℚ)), ((12637 / 200 : ℚ), (3333 / 50 : ℚ))]
private lemma jtBO_5 : BoundedOrdered (28307 / 1000 : ℚ) (3333 / 50 : ℚ) jtChunk_5 := by
  dsimp only [jtChunk_5]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def jtChunk_6 : List (ℚ × ℚ) := [((3333 / 50 : ℚ), (35163 / 500 : ℚ)), ((35163 / 500 : ℚ), (74193 / 1000 : ℚ)), ((74193 / 1000 : ℚ), (78273 / 1000 : ℚ)), ((78273 / 1000 : ℚ), (41289 / 500 : ℚ)), ((41289 / 500 : ℚ), (87119 / 1000 : ℚ)), ((87119 / 1000 : ℚ), (9191 / 100 : ℚ)), ((9191 / 100 : ℚ), (19393 / 200 : ℚ)), ((19393 / 200 : ℚ), (51149 / 500 : ℚ)), ((51149 / 500 : ℚ), (26981 / 250 : ℚ)), ((26981 / 250 : ℚ), (113859 / 1000 : ℚ)), ((113859 / 1000 : ℚ), (120121 / 1000 : ℚ)), ((120121 / 1000 : ℚ), (126727 / 1000 : ℚ)), ((126727 / 1000 : ℚ), (16712 / 125 : ℚ)), ((16712 / 125 : ℚ), (141049 / 1000 : ℚ)), ((141049 / 1000 : ℚ), (74403 / 500 : ℚ)), ((74403 / 500 : ℚ), (15699 / 100 : ℚ))]
private lemma jtBO_6 : BoundedOrdered (3333 / 50 : ℚ) (15699 / 100 : ℚ) jtChunk_6 := by
  dsimp only [jtChunk_6]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def jtChunk_7 : List (ℚ × ℚ) := [((15699 / 100 : ℚ), (20703 / 125 : ℚ)), ((20703 / 125 : ℚ), (174733 / 1000 : ℚ)), ((174733 / 1000 : ℚ), (184343 / 1000 : ℚ)), ((184343 / 1000 : ℚ), (194481 / 1000 : ℚ)), ((194481 / 1000 : ℚ), (205177 / 1000 : ℚ)), ((205177 / 1000 : ℚ), (216461 / 1000 : ℚ)), ((216461 / 1000 : ℚ), (114183 / 500 : ℚ)), ((114183 / 500 : ℚ), (120463 / 500 : ℚ)), ((120463 / 500 : ℚ), (31772 / 125 : ℚ)), ((31772 / 125 : ℚ), (53631 / 200 : ℚ)), ((53631 / 200 : ℚ), (282903 / 1000 : ℚ)), ((282903 / 1000 : ℚ), (149231 / 500 : ℚ)), ((149231 / 500 : ℚ), (314877 / 1000 : ℚ)), ((314877 / 1000 : ℚ), (66439 / 200 : ℚ)), ((66439 / 200 : ℚ), (70093 / 200 : ℚ)), ((70093 / 200 : ℚ), (18487 / 50 : ℚ))]
private lemma jtBO_7 : BoundedOrdered (15699 / 100 : ℚ) (18487 / 50 : ℚ) jtChunk_7 := by
  dsimp only [jtChunk_7]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

def jtChunk_8 : List (ℚ × ℚ) := [((18487 / 50 : ℚ), (15603 / 40 : ℚ)), ((15603 / 40 : ℚ), (411529 / 1000 : ℚ)), ((411529 / 1000 : ℚ), (434163 / 1000 : ℚ)), ((434163 / 1000 : ℚ), (458041 / 1000 : ℚ)), ((458041 / 1000 : ℚ), (483233 / 1000 : ℚ)), ((483233 / 1000 : ℚ), (50981 / 100 : ℚ)), ((50981 / 100 : ℚ), (512 : ℚ))]
private lemma jtBO_8 : BoundedOrdered (18487 / 50 : ℚ) (512 : ℚ) jtChunk_8 := by
  dsimp only [jtChunk_8]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

/-- Disjoint rational `t`-shells `(ta, tb)` in `(1, 512]` for the `J` kernel sum. -/
def jTShells : List (ℚ × ℚ) := jtChunk_0 ++ jtChunk_1 ++ jtChunk_2 ++ jtChunk_3 ++ jtChunk_4 ++ jtChunk_5 ++ jtChunk_6 ++ jtChunk_7 ++ jtChunk_8

private lemma jTShells_bo : BoundedOrdered (5001 / 5000 : ℚ) (512 : ℚ) jTShells := by
  dsimp only [jTShells]
  refine boundedOrdered_append jtBO_8 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append jtBO_7 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append jtBO_6 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append jtBO_5 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append jtBO_4 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append jtBO_3 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append jtBO_2 (by norm_num) (by norm_num) ?_
  refine boundedOrdered_append jtBO_1 (by norm_num) (by norm_num) ?_
  exact jtBO_0

lemma jTShells_valid : ∀ p ∈ jTShells, (5001 / 5000 : ℚ) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (512 : ℚ) :=
  jTShells_bo.1

lemma jTShells_pairwise : List.Pairwise (fun p q : ℚ × ℚ ↦ p.2 ≤ q.1) jTShells :=
  jTShells_bo.2

/-- Disjoint rational `u`-shells `(ua, ub)` in `[1/2000, 1999/2000]` for the `J` kernel sum. -/
def jUShells : List (ℚ × ℚ) := [
  ((1 / 2000 : ℚ), (1 / 20 : ℚ)),
  ((1 / 20 : ℚ), (1 / 10 : ℚ)),
  ((1 / 10 : ℚ), (3 / 20 : ℚ)),
  ((3 / 20 : ℚ), (1 / 5 : ℚ)),
  ((1 / 5 : ℚ), (1 / 4 : ℚ)),
  ((1 / 4 : ℚ), (3 / 10 : ℚ)),
  ((3 / 10 : ℚ), (7 / 20 : ℚ)),
  ((7 / 20 : ℚ), (2 / 5 : ℚ)),
  ((2 / 5 : ℚ), (9 / 20 : ℚ)),
  ((9 / 20 : ℚ), (1 / 2 : ℚ)),
  ((1 / 2 : ℚ), (11 / 20 : ℚ)),
  ((11 / 20 : ℚ), (3 / 5 : ℚ)),
  ((3 / 5 : ℚ), (13 / 20 : ℚ)),
  ((13 / 20 : ℚ), (7 / 10 : ℚ)),
  ((7 / 10 : ℚ), (3 / 4 : ℚ)),
  ((3 / 4 : ℚ), (4 / 5 : ℚ)),
  ((4 / 5 : ℚ), (17 / 20 : ℚ)),
  ((17 / 20 : ℚ), (9 / 10 : ℚ)),
  ((9 / 10 : ℚ), (19 / 20 : ℚ)),
  ((19 / 20 : ℚ), (1999 / 2000 : ℚ))
]

private lemma jUShells_bo : BoundedOrdered (1 / 2000 : ℚ) (1999 / 2000 : ℚ) jUShells := by
  dsimp only [jUShells]
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  refine boundedOrdered_cons (by norm_num) (by norm_num) (by norm_num) ?_
  exact boundedOrdered_nil _ _

lemma jUShells_valid : ∀ p ∈ jUShells, (1 / 2000 : ℚ) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (1999 / 2000 : ℚ) :=
  jUShells_bo.1

lemma jUShells_pairwise : List.Pairwise (fun p q : ℚ × ℚ ↦ p.2 ≤ q.1) jUShells :=
  jUShells_bo.2

/-- Shell contribution function for `K`. -/
noncomputable def kTerm (p : ℚ × ℚ) : ℝ :=
  H_opt (((avgCube p.1 p.2 - 1 : ℚ) : ℝ)) * (((p.2 - p.1 : ℚ) : ℝ))

/-- Total `K` shell value. -/
noncomputable def K_shell_val : ℝ := (kShells.map kTerm).sum

/-- Box contribution function for `J` (purely rational!). -/
def jBoxTerm (pt pu : ℚ × ℚ) : ℚ :=
  ((pt.2 - pt.1) * (pu.2 - pu.1)) / (avgCube pt.1 pt.2 + 1 - avgCube pu.1 pu.2)

/-- Total `J` shell value in `ℚ`. -/
def J_shell_rat : ℚ :=
  (jTShells.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum

private lemma k_bd_0 : (4422 : ℝ) / 1000000000 ≤ kTerm ((500000000000021 / 500000000000000 : ℚ), (1000000000000047 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4 / 78125 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_1 : (4127 : ℝ) / 1000000000 ≤ kTerm ((1000000000000047 / 1000000000000000 : ℚ), (250000000000013 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (53 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_2 : (4616 : ℝ) / 1000000000 ≤ kTerm ((250000000000013 / 250000000000000 : ℚ), (500000000000029 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (549 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_3 : (4995 : ℝ) / 1000000000 ≤ kTerm ((500000000000029 / 500000000000000 : ℚ), (200000000000013 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (57 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_4 : (5293 : ℝ) / 1000000000 ≤ kTerm ((200000000000013 / 200000000000000 : ℚ), (1000000000000073 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (37 / 625000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_5 : (5517 : ℝ) / 1000000000 ≤ kTerm ((1000000000000073 / 1000000000000000 : ℚ), (500000000000041 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (123 / 2000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_6 : (5127 : ℝ) / 1000000000 ≤ kTerm ((500000000000041 / 500000000000000 : ℚ), (1000000000000091 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (319 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_7 : (5820 : ℝ) / 1000000000 ≤ kTerm ((1000000000000091 / 1000000000000000 : ℚ), (500000000000051 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (331 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_8 : (5895 : ℝ) / 1000000000 ≤ kTerm ((500000000000051 / 500000000000000 : ℚ), (500000000000057 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (687 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_9 : (6367 : ℝ) / 1000000000 ≤ kTerm ((500000000000057 / 500000000000000 : ℚ), (7812500000001 / 7812500000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (357 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_10 : (5928 : ℝ) / 1000000000 ≤ kTerm ((7812500000001 / 7812500000000 : ℚ), (500000000000071 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (37 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_11 : (7058 : ℝ) / 1000000000 ≤ kTerm ((500000000000071 / 500000000000000 : ℚ), (6250000000001 / 6250000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (769 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_12 : (6554 : ℝ) / 1000000000 ≤ kTerm ((6250000000001 / 6250000000000 : ℚ), (500000000000089 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (399 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_13 : (7440 : ℝ) / 1000000000 ≤ kTerm ((500000000000089 / 500000000000000 : ℚ), (5000000000001 / 5000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (207 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_14 : (7210 : ℝ) / 1000000000 ≤ kTerm ((5000000000001 / 5000000000000 : ℚ), (1000000000000223 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (43 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_15 : (7868 : ℝ) / 1000000000 ≤ kTerm ((1000000000000223 / 1000000000000000 : ℚ), (4000000000001 / 4000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (223 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_16 : (7842 : ℝ) / 1000000000 ≤ kTerm ((4000000000001 / 4000000000000 : ℚ), (1000000000000279 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (463 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_17 : (8285 : ℝ) / 1000000000 ≤ kTerm ((1000000000000279 / 1000000000000000 : ℚ), (125000000000039 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (961 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_18 : (8613 : ℝ) / 1000000000 ≤ kTerm ((125000000000039 / 125000000000000 : ℚ), (1000000000000349 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (499 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_19 : (9073 : ℝ) / 1000000000 ≤ kTerm ((1000000000000349 / 1000000000000000 : ℚ), (1000000000000391 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (259 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_20 : (9230 : ℝ) / 1000000000 ≤ kTerm ((1000000000000391 / 1000000000000000 : ℚ), (1000000000000437 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (43 / 400000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_21 : (9495 : ℝ) / 1000000000 ≤ kTerm ((1000000000000437 / 1000000000000000 : ℚ), (125000000000061 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (279 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_22 : (10029 : ℝ) / 1000000000 ≤ kTerm ((125000000000061 / 125000000000000 : ℚ), (500000000000273 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (579 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_23 : (10432 : ℝ) / 1000000000 ≤ kTerm ((500000000000273 / 500000000000000 : ℚ), (1000000000000611 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (601 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_24 : (10719 : ℝ) / 1000000000 ≤ kTerm ((1000000000000611 / 1000000000000000 : ℚ), (1000000000000683 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (39 / 312500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_25 : (11199 : ℝ) / 1000000000 ≤ kTerm ((1000000000000683 / 1000000000000000 : ℚ), (250000000000191 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (259 / 2000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_26 : (11664 : ℝ) / 1000000000 ≤ kTerm ((250000000000191 / 250000000000000 : ℚ), (200000000000171 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (269 / 2000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_27 : (12017 : ℝ) / 1000000000 ≤ kTerm ((200000000000171 / 200000000000000 : ℚ), (250000000000239 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (349 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_28 : (12479 : ℝ) / 1000000000 ≤ kTerm ((250000000000239 / 250000000000000 : ℚ), (1000000000001069 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1449 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_29 : (13018 : ℝ) / 1000000000 ≤ kTerm ((1000000000001069 / 1000000000000000 : ℚ), (250000000000299 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (47 / 312500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_30 : (13417 : ℝ) / 1000000000 ≤ kTerm ((250000000000299 / 250000000000000 : ℚ), (1000000000001337 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1561 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_31 : (13960 : ℝ) / 1000000000 ≤ kTerm ((1000000000001337 / 1000000000000000 : ℚ), (200000000000299 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (81 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_32 : (14507 : ℝ) / 1000000000 ≤ kTerm ((200000000000299 / 200000000000000 : ℚ), (125000000000209 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (841 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_33 : (15077 : ℝ) / 1000000000 ≤ kTerm ((125000000000209 / 125000000000000 : ℚ), (100000000000187 / 100000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (349 / 2000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_34 : (15678 : ℝ) / 1000000000 ≤ kTerm ((100000000000187 / 100000000000000 : ℚ), (250000000000523 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (453 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_35 : (16253 : ℝ) / 1000000000 ≤ kTerm ((250000000000523 / 250000000000000 : ℚ), (50000000000117 / 50000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1881 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_36 : (16796 : ℝ) / 1000000000 ≤ kTerm ((50000000000117 / 50000000000000 : ℚ), (125000000000327 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (61 / 312500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_37 : (17512 : ℝ) / 1000000000 ≤ kTerm ((125000000000327 / 125000000000000 : ℚ), (500000000001463 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1013 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_38 : (18141 : ℝ) / 1000000000 ≤ kTerm ((500000000001463 / 500000000000000 : ℚ), (125000000000409 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2103 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_39 : (18879 : ℝ) / 1000000000 ≤ kTerm ((125000000000409 / 125000000000000 : ℚ), (50000000000183 / 50000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2183 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_40 : (19553 : ℝ) / 1000000000 ≤ kTerm ((50000000000183 / 50000000000000 : ℚ), (1000000000004093 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1133 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_41 : (20329 : ℝ) / 1000000000 ≤ kTerm ((1000000000004093 / 1000000000000000 : ℚ), (500000000002289 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (147 / 625000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_42 : (21075 : ℝ) / 1000000000 ≤ kTerm ((500000000002289 / 500000000000000 : ℚ), (195312500001 / 195312500000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1221 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_43 : (21883 : ℝ) / 1000000000 ≤ kTerm ((195312500001 / 195312500000 : ℚ), (500000000002863 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1267 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_44 : (22711 : ℝ) / 1000000000 ≤ kTerm ((500000000002863 / 500000000000000 : ℚ), (250000000001601 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2631 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_45 : (23566 : ℝ) / 1000000000 ≤ kTerm ((250000000001601 / 250000000000000 : ℚ), (500000000003581 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2731 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_46 : (24482 : ℝ) / 1000000000 ≤ kTerm ((500000000003581 / 500000000000000 : ℚ), (100000000000801 / 100000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1417 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_47 : (25397 : ℝ) / 1000000000 ≤ kTerm ((100000000000801 / 100000000000000 : ℚ), (500000000004479 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1471 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_48 : (26353 : ℝ) / 1000000000 ≤ kTerm ((500000000004479 / 500000000000000 : ℚ), (500000000005009 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1527 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_49 : (27390 : ℝ) / 1000000000 ≤ kTerm ((500000000005009 / 500000000000000 : ℚ), (200000000002241 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (317 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_50 : (28406 : ℝ) / 1000000000 ≤ kTerm ((200000000002241 / 200000000000000 : ℚ), (1000000000012531 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (329 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_51 : (29486 : ℝ) / 1000000000 ≤ kTerm ((1000000000012531 / 1000000000000000 : ℚ), (500000000007007 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (683 / 2000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_52 : (30629 : ℝ) / 1000000000 ≤ kTerm ((500000000007007 / 500000000000000 : ℚ), (500000000007837 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (709 / 2000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_53 : (31762 : ℝ) / 1000000000 ≤ kTerm ((500000000007837 / 500000000000000 : ℚ), (1000000000017529 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (23 / 62500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_54 : (32972 : ℝ) / 1000000000 ≤ kTerm ((1000000000017529 / 1000000000000000 : ℚ), (250000000004901 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (191 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_55 : (34233 : ℝ) / 1000000000 ≤ kTerm ((250000000004901 / 250000000000000 : ℚ), (40000000000877 / 40000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (793 / 2000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_56 : (35549 : ℝ) / 1000000000 ≤ kTerm ((40000000000877 / 40000000000000 : ℚ), (1000000000024521 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (823 / 2000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_57 : (36884 : ℝ) / 1000000000 ≤ kTerm ((1000000000024521 / 1000000000000000 : ℚ), (31250000000857 / 31250000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (267 / 625000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_58 : (38284 : ℝ) / 1000000000 ≤ kTerm ((31250000000857 / 31250000000000 : ℚ), (100000000003067 / 100000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2217 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_59 : (39766 : ℝ) / 1000000000 ≤ kTerm ((100000000003067 / 100000000000000 : ℚ), (500000000017151 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2301 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_60 : (41255 : ℝ) / 1000000000 ≤ kTerm ((500000000017151 / 500000000000000 : ℚ), (500000000019181 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4777 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_61 : (42827 : ℝ) / 1000000000 ≤ kTerm ((500000000019181 / 500000000000000 : ℚ), (125000000005363 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4959 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_62 : (44456 : ℝ) / 1000000000 ≤ kTerm ((125000000005363 / 125000000000000 : ℚ), (1000000000047983 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5147 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_63 : (46144 : ℝ) / 1000000000 ≤ kTerm ((1000000000047983 / 1000000000000000 : ℚ), (31250000001677 / 31250000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5343 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_64 : (47894 : ℝ) / 1000000000 ≤ kTerm ((31250000001677 / 31250000000000 : ℚ), (1000000000060017 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2773 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_65 : (49709 : ℝ) / 1000000000 ≤ kTerm ((1000000000060017 / 1000000000000000 : ℚ), (500000000033561 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5757 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_66 : (51610 : ℝ) / 1000000000 ≤ kTerm ((500000000033561 / 500000000000000 : ℚ), (250000000018767 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (239 / 400000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_67 : (53580 : ℝ) / 1000000000 ≤ kTerm ((250000000018767 / 250000000000000 : ℚ), (250000000020989 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3101 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_68 : (55603 : ℝ) / 1000000000 ≤ kTerm ((250000000020989 / 250000000000000 : ℚ), (200000000018779 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3219 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_69 : (57712 : ℝ) / 1000000000 ≤ kTerm ((200000000018779 / 200000000000000 : ℚ), (1000000000105011 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6683 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_70 : (59899 : ℝ) / 1000000000 ≤ kTerm ((1000000000105011 / 1000000000000000 : ℚ), (500000000058721 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6937 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_71 : (62192 : ℝ) / 1000000000 ≤ kTerm ((500000000058721 / 500000000000000 : ℚ), (500000000065673 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (9 / 12500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_72 : (64548 : ℝ) / 1000000000 ≤ kTerm ((500000000065673 / 500000000000000 : ℚ), (62500000009181 / 62500000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3737 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_73 : (66998 : ℝ) / 1000000000 ≤ kTerm ((62500000009181 / 62500000000000 : ℚ), (500000000082143 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3879 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_74 : (69562 : ℝ) / 1000000000 ≤ kTerm ((500000000082143 / 500000000000000 : ℚ), (125000000022967 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2013 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_75 : (72200 : ℝ) / 1000000000 ≤ kTerm ((125000000022967 / 125000000000000 : ℚ), (1000000000205487 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4179 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_76 : (74939 : ℝ) / 1000000000 ≤ kTerm ((1000000000205487 / 1000000000000000 : ℚ), (500000000114907 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2169 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_77 : (77785 : ℝ) / 1000000000 ≤ kTerm ((500000000114907 / 500000000000000 : ℚ), (500000000128511 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4503 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_78 : (80739 : ℝ) / 1000000000 ≤ kTerm ((500000000128511 / 500000000000000 : ℚ), (1000000000287449 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2337 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_79 : (83815 : ℝ) / 1000000000 ≤ kTerm ((1000000000287449 / 1000000000000000 : ℚ), (25000000008037 / 25000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (9703 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_80 : (86994 : ℝ) / 1000000000 ≤ kTerm ((25000000008037 / 25000000000000 : ℚ), (1000000000359539 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1259 / 1250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_81 : (90313 : ℝ) / 1000000000 ≤ kTerm ((1000000000359539 / 1000000000000000 : ℚ), (125000000050263 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5227 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_82 : (93729 : ℝ) / 1000000000 ≤ kTerm ((125000000050263 / 125000000000000 : ℚ), (1000000000449707 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2713 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_83 : (97300 : ℝ) / 1000000000 ≤ kTerm ((1000000000449707 / 1000000000000000 : ℚ), (1000000000502947 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (88 / 78125 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_84 : (100997 : ℝ) / 1000000000 ≤ kTerm ((1000000000502947 / 1000000000000000 : ℚ), (1000000000562489 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2923 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_85 : (104840 : ℝ) / 1000000000 ≤ kTerm ((1000000000562489 / 1000000000000000 : ℚ), (25000000015727 / 25000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1517 / 1250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_86 : (108810 : ℝ) / 1000000000 ≤ kTerm ((25000000015727 / 25000000000000 : ℚ), (200000000140711 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6299 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_87 : (112957 : ℝ) / 1000000000 ≤ kTerm ((200000000140711 / 200000000000000 : ℚ), (1000000000786847 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3269 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_88 : (117247 : ℝ) / 1000000000 ≤ kTerm ((1000000000786847 / 1000000000000000 : ℚ), (1000000000879999 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (13573 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_89 : (121699 : ℝ) / 1000000000 ≤ kTerm ((1000000000879999 / 1000000000000000 : ℚ), (1000000000984179 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (14089 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_90 : (126330 : ℝ) / 1000000000 ≤ kTerm ((1000000000984179 / 1000000000000000 : ℚ), (1000000001100693 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (457 / 312500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_91 : (131126 : ℝ) / 1000000000 ≤ kTerm ((1000000001100693 / 1000000000000000 : ℚ), (1000000001231001 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (759 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_92 : (136105 : ℝ) / 1000000000 ≤ kTerm ((1000000001231001 / 1000000000000000 : ℚ), (200000000275347 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (15757 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_93 : (141292 : ℝ) / 1000000000 ≤ kTerm ((200000000275347 / 200000000000000 : ℚ), (1000000001539723 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3271 / 2000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_94 : (146651 : ℝ) / 1000000000 ≤ kTerm ((1000000001539723 / 1000000000000000 : ℚ), (200000000344401 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (16977 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_95 : (152226 : ℝ) / 1000000000 ≤ kTerm ((200000000344401 / 200000000000000 : ℚ), (250000000481467 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (8811 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_96 : (158005 : ℝ) / 1000000000 ≤ kTerm ((250000000481467 / 250000000000000 : ℚ), (500000001076933 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4573 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_97 : (164010 : ℝ) / 1000000000 ≤ kTerm ((500000001076933 / 500000000000000 : ℚ), (200000000481771 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (18987 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_98 : (170252 : ℝ) / 1000000000 ≤ kTerm ((200000000481771 / 200000000000000 : ℚ), (62500000168377 / 62500000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4927 / 2500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_99 : (176719 : ℝ) / 1000000000 ≤ kTerm ((62500000168377 / 62500000000000 : ℚ), (100000000301297 / 100000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (20457 / 10000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_100 : (183441 : ℝ) / 1000000000 ≤ kTerm ((100000000301297 / 100000000000000 : ℚ), (500000001684833 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (10617 / 5000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_101 : (190254 : ℝ) / 1000000000 ≤ kTerm ((500000001684833 / 500000000000000 : ℚ), (100000000376859 / 100000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (441 / 200000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_102 : (197621 : ℝ) / 1000000000 ≤ kTerm ((100000000376859 / 100000000000000 : ℚ), (500000002107371 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (143 / 62500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_103 : (205120 : ℝ) / 1000000000 ≤ kTerm ((500000002107371 / 500000000000000 : ℚ), (62500000294607 / 62500000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (19 / 8000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_104 : (212786 : ℝ) / 1000000000 ≤ kTerm ((62500000294607 / 62500000000000 : ℚ), (500000002635877 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1233 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_105 : (220993 : ℝ) / 1000000000 ≤ kTerm ((500000002635877 / 500000000000000 : ℚ), (50000000294793 / 50000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2559 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_106 : (229433 : ℝ) / 1000000000 ≤ kTerm ((50000000294793 / 50000000000000 : ℚ), (1000000006593853 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (83 / 31250 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_107 : (238139 : ℝ) / 1000000000 ≤ kTerm ((1000000006593853 / 1000000000000000 : ℚ), (500000003687239 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2757 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_108 : (247148 : ℝ) / 1000000000 ≤ kTerm ((500000003687239 / 500000000000000 : ℚ), (6250000051547 / 6250000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1431 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_109 : (256497 : ℝ) / 1000000000 ≤ kTerm ((6250000051547 / 6250000000000 : ℚ), (500000004611959 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2971 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_110 : (266226 : ℝ) / 1000000000 ≤ kTerm ((500000004611959 / 500000000000000 : ℚ), (250000002578977 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (771 / 250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_111 : (276376 : ℝ) / 1000000000 ≤ kTerm ((250000002578977 / 250000000000000 : ℚ), (125000001442147 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3201 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_112 : (286989 : ℝ) / 1000000000 ≤ kTerm ((125000001442147 / 125000000000000 : ℚ), (1000000012903027 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1661 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_113 : (297762 : ℝ) / 1000000000 ≤ kTerm ((1000000012903027 / 1000000000000000 : ℚ), (62500000901911 / 62500000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3449 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_114 : (309088 : ℝ) / 1000000000 ≤ kTerm ((62500000901911 / 62500000000000 : ℚ), (1000000016138967 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (179 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_115 : (320840 : ℝ) / 1000000000 ≤ kTerm ((1000000016138967 / 1000000000000000 : ℚ), (125000002256201 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (929 / 250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_116 : (333068 : ℝ) / 1000000000 ≤ kTerm ((125000002256201 / 125000000000000 : ℚ), (200000004037289 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3857 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_117 : (345822 : ℝ) / 1000000000 ≤ kTerm ((200000004037289 / 200000000000000 : ℚ), (200000004515251 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4003 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_118 : (358810 : ℝ) / 1000000000 ≤ kTerm ((200000004515251 / 200000000000000 : ℚ), (1000000025248987 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1039 / 250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_119 : (372432 : ℝ) / 1000000000 ≤ kTerm ((1000000025248987 / 1000000000000000 : ℚ), (125000003529767 / 125000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2157 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_120 : (386745 : ℝ) / 1000000000 ≤ kTerm ((125000003529767 / 125000000000000 : ℚ), (25000000789529 / 25000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4477 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_121 : (401290 : ℝ) / 1000000000 ≤ kTerm ((25000000789529 / 25000000000000 : ℚ), (200000007063991 / 200000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (581 / 125000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_122 : (416647 : ℝ) / 1000000000 ≤ kTerm ((200000007063991 / 200000000000000 : ℚ), (500000019750687 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (603 / 125000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_123 : (432533 : ℝ) / 1000000000 ≤ kTerm ((500000019750687 / 500000000000000 : ℚ), (500000022088909 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5007 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_124 : (448842 : ℝ) / 1000000000 ≤ kTerm ((500000022088909 / 500000000000000 : ℚ), (250000012351973 / 250000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2599 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_125 : (465988 : ℝ) / 1000000000 ≤ kTerm ((250000012351973 / 250000000000000 : ℚ), (500000027628569 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1079 / 200000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_126 : (483697 : ℝ) / 1000000000 ≤ kTerm ((500000027628569 / 500000000000000 : ℚ), (500000030899429 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7 / 1250 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_127 : (502042 : ℝ) / 1000000000 ≤ kTerm ((500000030899429 / 500000000000000 : ℚ), (1000000069115031 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5813 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_128 : (521101 : ℝ) / 1000000000 ≤ kTerm ((1000000069115031 / 1000000000000000 : ℚ), (1000000077297343 / 1000000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3017 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_129 : (540953 : ℝ) / 1000000000 ≤ kTerm ((1000000077297343 / 1000000000000000 : ℚ), (500000043224167 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6263 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_130 : (561507 : ℝ) / 1000000000 ≤ kTerm ((500000043224167 / 500000000000000 : ℚ), (500000048341341 / 500000000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6501 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_131 : (582919 : ℝ) / 1000000000 ≤ kTerm ((500000048341341 / 500000000000000 : ℚ), (100000010813 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1687 / 250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_132 : (604850 : ℝ) / 1000000000 ≤ kTerm ((100000010813 / 100000000000 : ℚ), (100000012093 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1401 / 200000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_133 : (628070 : ℝ) / 1000000000 ≤ kTerm ((100000012093 / 100000000000 : ℚ), (4000000541 / 4000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7271 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_134 : (651771 : ℝ) / 1000000000 ≤ kTerm ((4000000541 / 4000000000 : ℚ), (50000007563 / 50000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7547 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_135 : (676297 : ℝ) / 1000000000 ≤ kTerm ((50000007563 / 50000000000 : ℚ), (25000004229 / 25000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3917 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_136 : (702496 : ℝ) / 1000000000 ≤ kTerm ((25000004229 / 25000000000 : ℚ), (100000018919 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (8131 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_137 : (729144 : ℝ) / 1000000000 ≤ kTerm ((100000018919 / 100000000000 : ℚ), (100000021159 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (211 / 25000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_138 : (756745 : ℝ) / 1000000000 ≤ kTerm ((100000021159 / 100000000000 : ℚ), (6250001479 / 6250000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (8761 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_139 : (785328 : ℝ) / 1000000000 ≤ kTerm ((6250001479 / 6250000000 : ℚ), (20000005293 / 20000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4547 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_140 : (815371 : ℝ) / 1000000000 ≤ kTerm ((20000005293 / 20000000000 : ℚ), (50000014799 / 50000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (9439 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_141 : (846562 : ℝ) / 1000000000 ≤ kTerm ((50000014799 / 50000000000 : ℚ), (100000033103 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4899 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_142 : (878348 : ℝ) / 1000000000 ≤ kTerm ((100000033103 / 100000000000 : ℚ), (100000037021 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1017 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_143 : (911870 : ℝ) / 1000000000 ≤ kTerm ((100000037021 / 100000000000 : ℚ), (25000010351 / 25000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (10557 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_144 : (946568 : ℝ) / 1000000000 ≤ kTerm ((25000010351 / 25000000000 : ℚ), (50000023153 / 50000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5479 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_145 : (982544 : ℝ) / 1000000000 ≤ kTerm ((50000023153 / 50000000000 : ℚ), (25000012947 / 25000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5687 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_146 : (1019740 : ℝ) / 1000000000 ≤ kTerm ((25000012947 / 25000000000 : ℚ), (100000057919 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (11807 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_147 : (1058627 : ℝ) / 1000000000 ≤ kTerm ((100000057919 / 100000000000 : ℚ), (12500008097 / 12500000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2451 / 200000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_148 : (1098827 : ℝ) / 1000000000 ≤ kTerm ((12500008097 / 12500000000 : ℚ), (20000014489 / 20000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (12721 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_149 : (1140524 : ℝ) / 1000000000 ≤ kTerm ((20000014489 / 20000000000 : ℚ), (100000081021 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3301 / 250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_150 : (1183903 : ℝ) / 1000000000 ≤ kTerm ((100000081021 / 100000000000 : ℚ), (100000090613 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6853 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_151 : (1228789 : ℝ) / 1000000000 ≤ kTerm ((100000090613 / 100000000000 : ℚ), (5000005067 / 5000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (14227 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_152 : (1275523 : ℝ) / 1000000000 ≤ kTerm ((5000005067 / 5000000000 : ℚ), (50000056669 / 50000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (923 / 62500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_153 : (1323876 : ℝ) / 1000000000 ≤ kTerm ((50000056669 / 50000000000 : ℚ), (20000025351 / 20000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (15329 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_154 : (1374314 : ℝ) / 1000000000 ≤ kTerm ((20000025351 / 20000000000 : ℚ), (100000141761 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (15911 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_155 : (1426502 : ℝ) / 1000000000 ≤ kTerm ((100000141761 / 100000000000 : ℚ), (6250009909 / 6250000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4129 / 250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_156 : (1480809 : ℝ) / 1000000000 ≤ kTerm ((6250009909 / 6250000000 : ℚ), (50000088657 / 50000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (17143 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_157 : (1536885 : ℝ) / 1000000000 ≤ kTerm ((50000088657 / 50000000000 : ℚ), (20000039661 / 20000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3559 / 200000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_158 : (1595370 : ℝ) / 1000000000 ≤ kTerm ((20000039661 / 20000000000 : ℚ), (50000110891 / 50000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (18471 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_159 : (1655934 : ℝ) / 1000000000 ≤ kTerm ((50000110891 / 50000000000 : ℚ), (50000124019 / 50000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (19173 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_160 : (1718975 : ℝ) / 1000000000 ≤ kTerm ((50000124019 / 50000000000 : ℚ), (100000277403 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (19901 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_161 : (1784063 : ℝ) / 1000000000 ≤ kTerm ((100000277403 / 100000000000 : ℚ), (100000310243 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (10329 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_162 : (1851891 : ℝ) / 1000000000 ≤ kTerm ((100000310243 / 100000000000 : ℚ), (25000086743 / 25000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (21443 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_163 : (1922367 : ℝ) / 1000000000 ≤ kTerm ((25000086743 / 25000000000 : ℚ), (100000388049 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (22257 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_164 : (1995344 : ℝ) / 1000000000 ≤ kTerm ((100000388049 / 100000000000 : ℚ), (100000433989 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (23103 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_165 : (2071128 : ℝ) / 1000000000 ≤ kTerm ((100000433989 / 100000000000 : ℚ), (12500060671 / 12500000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (23981 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_166 : (2149815 : ℝ) / 1000000000 ≤ kTerm ((12500060671 / 12500000000 : ℚ), (100000542829 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6223 / 250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_167 : (2231457 : ℝ) / 1000000000 ≤ kTerm ((100000542829 / 100000000000 : ℚ), (100000607093 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (12919 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_168 : (2316141 : ℝ) / 1000000000 ≤ kTerm ((100000607093 / 100000000000 : ℚ), (25000169741 / 25000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1341 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_169 : (2404167 : ℝ) / 1000000000 ≤ kTerm ((25000169741 / 25000000000 : ℚ), (20000151869 / 20000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (27839 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_170 : (2495411 : ℝ) / 1000000000 ≤ kTerm ((20000151869 / 20000000000 : ℚ), (100000849241 / 100000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (28897 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_171 : (2590192 : ℝ) / 1000000000 ≤ kTerm ((100000849241 / 100000000000 : ℚ), (5000047489 / 5000000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5999 / 200000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_172 : (2683382 : ℝ) / 1000000000 ≤ kTerm ((5000047489 / 5000000000 : ℚ), (50000531 / 50000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (15567 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_173 : (2796253 : ℝ) / 1000000000 ≤ kTerm ((50000531 / 50000000 : ℚ), (25000297 / 25000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (32317 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_174 : (2903612 : ℝ) / 1000000000 ≤ kTerm ((25000297 / 25000000 : ℚ), (100001329 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (8387 / 250000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_175 : (3000570 : ℝ) / 1000000000 ≤ kTerm ((100001329 / 100000000 : ℚ), (50000743 / 50000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (34823 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_176 : (3122016 : ℝ) / 1000000000 ≤ kTerm ((50000743 / 50000000 : ℚ), (50000831 / 50000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7229 / 200000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_177 : (3242952 : ℝ) / 1000000000 ≤ kTerm ((50000831 / 50000000 : ℚ), (100001859 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (469 / 12500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_178 : (3361061 : ℝ) / 1000000000 ≤ kTerm ((100001859 / 100000000 : ℚ), (100002079 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (19473 / 500000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_179 : (3488129 : ℝ) / 1000000000 ≤ kTerm ((100002079 / 100000000 : ℚ), (4000093 / 4000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1617 / 40000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_180 : (3618885 : ℝ) / 1000000000 ≤ kTerm ((4000093 / 4000000 : ℚ), (500013 / 500000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (41961 / 1000000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_181 : (3761689 : ℝ) / 1000000000 ≤ kTerm ((500013 / 500000 : ℚ), (25000727 / 25000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (8711 / 200000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_182 : (3899151 : ℝ) / 1000000000 ≤ kTerm ((25000727 / 25000000 : ℚ), (25000813 / 25000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4521 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_183 : (4049585 : ℝ) / 1000000000 ≤ kTerm ((25000813 / 25000000 : ℚ), (100003637 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4693 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_184 : (4198085 : ℝ) / 1000000000 ≤ kTerm ((100003637 / 100000000 : ℚ), (100004067 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4871 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_185 : (4367345 : ℝ) / 1000000000 ≤ kTerm ((100004067 / 100000000 : ℚ), (100004549 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (158 / 3125 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_186 : (4522478 : ℝ) / 1000000000 ≤ kTerm ((100004549 / 100000000 : ℚ), (100005087 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5249 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_187 : (4704901 : ℝ) / 1000000000 ≤ kTerm ((100005087 / 100000000 : ℚ), (10000569 / 10000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (681 / 12500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_188 : (4873199 : ℝ) / 1000000000 ≤ kTerm ((10000569 / 10000000 : ℚ), (100006363 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1131 / 20000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_189 : (5066557 : ℝ) / 1000000000 ≤ kTerm ((100006363 / 100000000 : ℚ), (100007117 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (587 / 10000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_190 : (5250704 : ℝ) / 1000000000 ≤ kTerm ((100007117 / 100000000 : ℚ), (100007959 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6093 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_191 : (5456377 : ℝ) / 1000000000 ≤ kTerm ((100007959 / 100000000 : ℚ), (50004451 / 50000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (253 / 4000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_192 : (5654766 : ℝ) / 1000000000 ≤ kTerm ((50004451 / 50000000 : ℚ), (20001991 / 20000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1313 / 20000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_193 : (5876283 : ℝ) / 1000000000 ≤ kTerm ((20001991 / 20000000 : ℚ), (50005567 / 50000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3407 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_194 : (6095843 : ℝ) / 1000000000 ≤ kTerm ((50005567 / 50000000 : ℚ), (25003113 / 25000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7073 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_195 : (6325890 : ℝ) / 1000000000 ≤ kTerm ((25003113 / 25000000 : ℚ), (50006963 / 50000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (3671 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_196 : (6567064 : ℝ) / 1000000000 ≤ kTerm ((50006963 / 50000000 : ℚ), (4000623 / 4000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7621 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_197 : (6813780 : ℝ) / 1000000000 ≤ kTerm ((4000623 / 4000000 : ℚ), (100017419 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7911 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_198 : (7069514 : ℝ) / 1000000000 ≤ kTerm ((100017419 / 100000000 : ℚ), (100019481 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2053 / 25000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_199 : (7336233 : ℝ) / 1000000000 ≤ kTerm ((100019481 / 100000000 : ℚ), (100021787 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2131 / 25000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_200 : (7613004 : ℝ) / 1000000000 ≤ kTerm ((100021787 / 100000000 : ℚ), (50012183 / 50000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (553 / 6250 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_201 : (7902475 : ℝ) / 1000000000 ≤ kTerm ((50012183 / 50000000 : ℚ), (100027251 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (287 / 3125 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_202 : (8199048 : ℝ) / 1000000000 ≤ kTerm ((100027251 / 100000000 : ℚ), (100030477 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (9533 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_203 : (8508655 : ℝ) / 1000000000 ≤ kTerm ((100030477 / 100000000 : ℚ), (20006817 / 20000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1979 / 20000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_204 : (8830983 : ℝ) / 1000000000 ≤ kTerm ((20006817 / 20000000 : ℚ), (100038121 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (10271 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_205 : (9160460 : ℝ) / 1000000000 ≤ kTerm ((100038121 / 100000000 : ℚ), (50021317 / 50000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5331 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_206 : (9504672 : ℝ) / 1000000000 ≤ kTerm ((50021317 / 50000000 : ℚ), (100047681 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (11067 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_207 : (9861885 : ℝ) / 1000000000 ≤ kTerm ((100047681 / 100000000 : ℚ), (50026663 / 50000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (359 / 3125 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_208 : (10230835 : ℝ) / 1000000000 ≤ kTerm ((50026663 / 50000000 : ℚ), (100059639 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (477 / 4000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_209 : (10614225 : ℝ) / 1000000000 ≤ kTerm ((100059639 / 100000000 : ℚ), (100066699 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6189 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_210 : (11012450 : ℝ) / 1000000000 ≤ kTerm ((100066699 / 100000000 : ℚ), (25018649 / 25000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (12849 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_211 : (11423862 : ℝ) / 1000000000 ≤ kTerm ((25018649 / 25000000 : ℚ), (100083427 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (13337 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_212 : (11848239 : ℝ) / 1000000000 ≤ kTerm ((100083427 / 100000000 : ℚ), (100093303 / 100000000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2769 / 20000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_213 : (11916653 : ℝ) / 1000000000 ≤ kTerm ((100093303 / 100000000 : ℚ), (12513 / 12500 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (14363 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_214 : (13417028 : ℝ) / 1000000000 ≤ kTerm ((12513 / 12500 : ℚ), (100117 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (14917 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_215 : (13368783 : ℝ) / 1000000000 ≤ kTerm ((100117 / 100000 : ℚ), (100131 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7751 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_216 : (13295185 : ℝ) / 1000000000 ≤ kTerm ((100131 / 100000 : ℚ), (50073 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4021 / 25000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_217 : (13994992 : ℝ) / 1000000000 ≤ kTerm ((50073 / 50000 : ℚ), (100163 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (8341 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_218 : (15252448 : ℝ) / 1000000000 ≤ kTerm ((100163 / 100000 : ℚ), (100183 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4331 / 25000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_219 : (14846025 : ℝ) / 1000000000 ≤ kTerm ((100183 / 100000 : ℚ), (25051 / 25000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (562 / 3125 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_220 : (15747893 : ℝ) / 1000000000 ≤ kTerm ((25051 / 25000 : ℚ), (25057 / 25000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (18657 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_221 : (16423504 : ℝ) / 1000000000 ≤ kTerm ((25057 / 25000 : ℚ), (20051 / 20000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (9683 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_222 : (17457583 : ℝ) / 1000000000 ≤ kTerm ((20051 / 20000 : ℚ), (50143 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (10057 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_223 : (17221590 : ℝ) / 1000000000 ≤ kTerm ((50143 / 50000 : ℚ), (100319 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (261 / 1250 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_224 : (18385897 : ℝ) / 1000000000 ≤ kTerm ((100319 / 100000 : ℚ), (100357 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (21669 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_225 : (19256740 : ℝ) / 1000000000 ≤ kTerm ((100357 / 100000 : ℚ), (251 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (4501 / 20000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_226 : (19488047 : ℝ) / 1000000000 ≤ kTerm ((251 / 250 : ℚ), (100447 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (2921 / 12500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_227 : (20356459 : ℝ) / 1000000000 ≤ kTerm ((100447 / 100000 : ℚ), (201 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (24257 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_228 : (20982477 : ℝ) / 1000000000 ≤ kTerm ((201 / 200 : ℚ), (100559 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (25183 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_229 : (21733861 : ℝ) / 1000000000 ≤ kTerm ((100559 / 100000 : ℚ), (161 / 160 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (13071 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_230 : (22553907 : ℝ) / 1000000000 ≤ kTerm ((161 / 160 : ℚ), (100699 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (27141 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_231 : (23404113 : ℝ) / 1000000000 ≤ kTerm ((100699 / 100000 : ℚ), (50391 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (28181 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_232 : (23998968 : ℝ) / 1000000000 ≤ kTerm ((50391 / 50000 : ℚ), (50437 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (29259 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_233 : (25088717 : ℝ) / 1000000000 ≤ kTerm ((50437 / 50000 : ℚ), (50489 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1519 / 5000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_234 : (25862054 : ℝ) / 1000000000 ≤ kTerm ((50489 / 50000 : ℚ), (50547 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (631 / 2000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_235 : (26579738 : ℝ) / 1000000000 ≤ kTerm ((50547 / 50000 : ℚ), (101223 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (32761 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_236 : (27600571 : ℝ) / 1000000000 ≤ kTerm ((101223 / 100000 : ℚ), (12671 / 12500 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (1701 / 5000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_237 : (28470603 : ℝ) / 1000000000 ≤ kTerm ((12671 / 12500 : ℚ), (10153 / 10000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (8833 / 25000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_238 : (29358298 : ℝ) / 1000000000 ≤ kTerm ((10153 / 10000 : ℚ), (101711 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7339 / 20000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_239 : (30370150 : ℝ) / 1000000000 ≤ kTerm ((101711 / 100000 : ℚ), (50957 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (7623 / 20000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_240 : (31171120 : ℝ) / 1000000000 ≤ kTerm ((50957 / 50000 : ℚ), (5107 / 5000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (39591 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_241 : (32276402 : ℝ) / 1000000000 ≤ kTerm ((5107 / 5000 : ℚ), (51197 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (5141 / 12500 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_242 : (33107895 : ℝ) / 1000000000 ≤ kTerm ((51197 / 50000 : ℚ), (102677 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (42729 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_243 : (34117614 : ℝ) / 1000000000 ≤ kTerm ((102677 / 100000 : ℚ), (51497 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (11099 / 25000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_244 : (35020929 : ℝ) / 1000000000 ≤ kTerm ((51497 / 50000 : ℚ), (25837 / 25000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (46133 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_245 : (36063048 : ℝ) / 1000000000 ≤ kTerm ((25837 / 25000 : ℚ), (20749 / 20000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (23973 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_246 : (36909760 : ℝ) / 1000000000 ≤ kTerm ((20749 / 20000 : ℚ), (26047 / 25000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (24919 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_247 : (37861140 : ℝ) / 1000000000 ≤ kTerm ((26047 / 25000 : ℚ), (26171 / 25000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (51811 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_248 : (38756336 : ℝ) / 1000000000 ≤ kTerm ((26171 / 25000 : ℚ), (105239 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (26937 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_249 : (39548269 : ℝ) / 1000000000 ≤ kTerm ((105239 / 100000 : ℚ), (105859 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (56029 / 100000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_250 : (40309385 : ℝ) / 1000000000 ≤ kTerm ((105859 / 100000 : ℚ), (13319 / 12500 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (29141 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_251 : (41073876 : ℝ) / 1000000000 ≤ kTerm ((13319 / 12500 : ℚ), (3354 / 3125 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (30321 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_252 : (41707604 : ℝ) / 1000000000 ≤ kTerm ((3354 / 3125 : ℚ), (27049 / 25000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (15779 / 25000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_253 : (42196966 : ℝ) / 1000000000 ≤ kTerm ((27049 / 25000 : ℚ), (54583 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_tail (u := (6571 / 10000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_254 : (42588998 : ℝ) / 1000000000 ≤ kTerm ((54583 / 50000 : ℚ), (110251 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_mid (u := (34217 / 50000 : ℚ)) (s0 := (14609 / 10000 : ℚ)) (f0 := 1838020908) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) f_grid_100 (by norm_num) (by norm_num)
private lemma k_bd_255 : (42821892 : ℝ) / 1000000000 ≤ kTerm ((110251 / 100000 : ℚ), (22293 / 20000 : ℚ)) := by
  unfold kTerm
  exact k_shell_mid (u := (35649 / 50000 : ℚ)) (s0 := (5609 / 4000 : ℚ)) (f0 := 1792827156) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) f_grid_70 (by norm_num) (by norm_num)
private lemma k_bd_256 : (42796002 : ℝ) / 1000000000 ≤ kTerm ((22293 / 20000 : ℚ), (56411 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_mid (u := (74313 / 100000 : ℚ)) (s0 := (269111 / 200000 : ℚ)) (f0 := 1741514935) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) f_grid_41 (by norm_num) (by norm_num)
private lemma k_bd_257 : (42521253 : ℝ) / 1000000000 ≤ kTerm ((56411 / 50000 : ℚ), (5717 / 5000 : ℚ)) := by
  unfold kTerm
  exact k_shell_mid (u := (19373 / 25000 : ℚ)) (s0 := (64443 / 50000 : ℚ)) (f0 := 1680189669) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) f_grid_12 (by norm_num) (by norm_num)
private lemma k_bd_258 : (41898250 : ℝ) / 1000000000 ≤ kTerm ((5717 / 5000 : ℚ), (116037 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_le_slo (u := (5053 / 6250 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_259 : (41214533 : ℝ) / 1000000000 ≤ kTerm ((116037 / 100000 : ℚ), (7371 / 6250 : ℚ)) := by
  unfold kTerm
  exact k_shell_le_slo (u := (42199 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_260 : (40425661 : ℝ) / 1000000000 ≤ kTerm ((7371 / 6250 : ℚ), (120059 / 100000 : ℚ)) := by
  unfold kTerm
  exact k_shell_le_slo (u := (551 / 625 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_261 : (39595235 : ℝ) / 1000000000 ≤ kTerm ((120059 / 100000 : ℚ), (61217 / 50000 : ℚ)) := by
  unfold kTerm
  exact k_shell_le_slo (u := (46077 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_262 : (38680477 : ℝ) / 1000000000 ≤ kTerm ((61217 / 50000 : ℚ), (12509 / 10000 : ℚ)) := by
  unfold kTerm
  exact k_shell_le_slo (u := (48201 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_263 : (11555685 : ℝ) / 1000000000 ≤ kTerm ((12509 / 10000 : ℚ), (31489 / 25000 : ℚ)) := by
  unfold kTerm
  exact k_shell_le_slo (u := (49627 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_264 : (574461 : ℝ) / 1000000000 ≤ kTerm ((31489 / 25000 : ℚ), (63 / 50 : ℚ)) := by
  unfold kTerm
  exact k_shell_le_slo (u := (49989 / 50000 : ℚ)) (by unfold avgCube; norm_num) (by norm_num) (by unfold avgCube; norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma k_bd_265 : (65222049 : ℝ) / 1000000000 ≤ kTerm ((63 / 50 : ℚ), (1317 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_266 : (54167502 : ℝ) / 1000000000 ≤ kTerm ((1317 / 1000 : ℚ), (1377 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_267 : (45124777 : ℝ) / 1000000000 ≤ kTerm ((1377 / 1000 : ℚ), (1439 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_268 : (38763715 : ℝ) / 1000000000 ≤ kTerm ((1439 / 1000 : ℚ), (188 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_269 : (33608931 : ℝ) / 1000000000 ≤ kTerm ((188 / 125 : ℚ), (393 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_270 : (29353339 : ℝ) / 1000000000 ≤ kTerm ((393 / 250 : ℚ), (1643 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_271 : (25788475 : ℝ) / 1000000000 ≤ kTerm ((1643 / 1000 : ℚ), (1717 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_272 : (23038472 : ℝ) / 1000000000 ≤ kTerm ((1717 / 1000 : ℚ), (359 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_273 : (20374984 : ℝ) / 1000000000 ≤ kTerm ((359 / 200 : ℚ), (469 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_274 : (18286304 : ℝ) / 1000000000 ≤ kTerm ((469 / 250 : ℚ), (1961 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_275 : (16424156 : ℝ) / 1000000000 ≤ kTerm ((1961 / 1000 : ℚ), (41 / 20 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_276 : (14762833 : ℝ) / 1000000000 ≤ kTerm ((41 / 20 : ℚ), (2143 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_277 : (13279786 : ℝ) / 1000000000 ≤ kTerm ((2143 / 1000 : ℚ), (56 / 25 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_278 : (11955158 : ℝ) / 1000000000 ≤ kTerm ((56 / 25 : ℚ), (2341 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_279 : (10866541 : ℝ) / 1000000000 ≤ kTerm ((2341 / 1000 : ℚ), (2447 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_280 : (9865741 : ℝ) / 1000000000 ≤ kTerm ((2447 / 1000 : ℚ), (1279 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_281 : (8949594 : ℝ) / 1000000000 ≤ kTerm ((1279 / 500 : ℚ), (1337 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_282 : (8113846 : ℝ) / 1000000000 ≤ kTerm ((1337 / 500 : ℚ), (559 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_283 : (7353586 : ℝ) / 1000000000 ≤ kTerm ((559 / 200 : ℚ), (2921 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_284 : (6710879 : ℝ) / 1000000000 ≤ kTerm ((2921 / 1000 : ℚ), (3053 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_285 : (6114976 : ℝ) / 1000000000 ≤ kTerm ((3053 / 1000 : ℚ), (3191 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_286 : (5565441 : ℝ) / 1000000000 ≤ kTerm ((3191 / 1000 : ℚ), (667 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_287 : (5092307 : ℝ) / 1000000000 ≤ kTerm ((667 / 200 : ℚ), (1743 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_288 : (4622821 : ℝ) / 1000000000 ≤ kTerm ((1743 / 500 : ℚ), (3643 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_289 : (4219462 : ℝ) / 1000000000 ≤ kTerm ((3643 / 1000 : ℚ), (3807 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_290 : (3867279 : ℝ) / 1000000000 ≤ kTerm ((3807 / 1000 : ℚ), (3979 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_291 : (3536799 : ℝ) / 1000000000 ≤ kTerm ((3979 / 1000 : ℚ), (4159 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_292 : (3228948 : ℝ) / 1000000000 ≤ kTerm ((4159 / 1000 : ℚ), (4347 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_293 : (2943896 : ℝ) / 1000000000 ≤ kTerm ((4347 / 1000 : ℚ), (4543 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_294 : (2693509 : ℝ) / 1000000000 ≤ kTerm ((4543 / 1000 : ℚ), (1187 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_295 : (2460180 : ℝ) / 1000000000 ≤ kTerm ((1187 / 250 : ℚ), (2481 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_296 : (2253422 : ℝ) / 1000000000 ≤ kTerm ((2481 / 500 : ℚ), (2593 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_297 : (2060070 : ℝ) / 1000000000 ≤ kTerm ((2593 / 500 : ℚ), (271 / 50 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_298 : (1880439 : ℝ) / 1000000000 ≤ kTerm ((271 / 50 : ℚ), (708 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_299 : (1720754 : ℝ) / 1000000000 ≤ kTerm ((708 / 125 : ℚ), (5919 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_300 : (1577537 : ℝ) / 1000000000 ≤ kTerm ((5919 / 1000 : ℚ), (3093 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_301 : (1443274 : ℝ) / 1000000000 ≤ kTerm ((3093 / 500 : ℚ), (1293 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_302 : (1318277 : ℝ) / 1000000000 ≤ kTerm ((1293 / 200 : ℚ), (1689 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_303 : (1209977 : ℝ) / 1000000000 ≤ kTerm ((1689 / 250 : ℚ), (7061 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_304 : (1104795 : ℝ) / 1000000000 ≤ kTerm ((7061 / 1000 : ℚ), (7379 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_305 : (1013216 : ℝ) / 1000000000 ≤ kTerm ((7379 / 1000 : ℚ), (964 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_306 : (927268 : ℝ) / 1000000000 ≤ kTerm ((964 / 125 : ℚ), (403 / 50 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_307 : (847179 : ℝ) / 1000000000 ≤ kTerm ((403 / 50 : ℚ), (8423 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_308 : (776802 : ℝ) / 1000000000 ≤ kTerm ((8423 / 1000 : ℚ), (8803 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_309 : (710807 : ℝ) / 1000000000 ≤ kTerm ((8803 / 1000 : ℚ), (46 / 5 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_310 : (650815 : ℝ) / 1000000000 ≤ kTerm ((46 / 5 : ℚ), (1923 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_311 : (594835 : ℝ) / 1000000000 ≤ kTerm ((1923 / 200 : ℚ), (1256 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_312 : (545164 : ℝ) / 1000000000 ≤ kTerm ((1256 / 125 : ℚ), (10501 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_313 : (498670 : ℝ) / 1000000000 ≤ kTerm ((10501 / 1000 : ℚ), (5487 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_314 : (456300 : ℝ) / 1000000000 ≤ kTerm ((5487 / 500 : ℚ), (2867 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_315 : (418374 : ℝ) / 1000000000 ≤ kTerm ((2867 / 250 : ℚ), (2397 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_316 : (382825 : ℝ) / 1000000000 ≤ kTerm ((2397 / 200 : ℚ), (501 / 40 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_317 : (350311 : ℝ) / 1000000000 ≤ kTerm ((501 / 40 : ℚ), (13089 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_318 : (321060 : ℝ) / 1000000000 ≤ kTerm ((13089 / 1000 : ℚ), (13679 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_319 : (293681 : ℝ) / 1000000000 ≤ kTerm ((13679 / 1000 : ℚ), (2859 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_320 : (269005 : ℝ) / 1000000000 ≤ kTerm ((2859 / 200 : ℚ), (14939 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_321 : (246298 : ℝ) / 1000000000 ≤ kTerm ((14939 / 1000 : ℚ), (3903 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_322 : (225418 : ℝ) / 1000000000 ≤ kTerm ((3903 / 250 : ℚ), (3263 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_323 : (206494 : ℝ) / 1000000000 ≤ kTerm ((3263 / 200 : ℚ), (341 / 20 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_324 : (189044 : ℝ) / 1000000000 ≤ kTerm ((341 / 20 : ℚ), (8909 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_325 : (172975 : ℝ) / 1000000000 ≤ kTerm ((8909 / 500 : ℚ), (931 / 50 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_326 : (158374 : ℝ) / 1000000000 ≤ kTerm ((931 / 50 : ℚ), (9729 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_327 : (145068 : ℝ) / 1000000000 ≤ kTerm ((9729 / 500 : ℚ), (10167 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_328 : (132912 : ℝ) / 1000000000 ≤ kTerm ((10167 / 500 : ℚ), (85 / 4 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_329 : (121667 : ℝ) / 1000000000 ≤ kTerm ((85 / 4 : ℚ), (22207 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_330 : (111395 : ℝ) / 1000000000 ≤ kTerm ((22207 / 1000 : ℚ), (23207 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_331 : (101998 : ℝ) / 1000000000 ≤ kTerm ((23207 / 1000 : ℚ), (6063 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_332 : (93392 : ℝ) / 1000000000 ≤ kTerm ((6063 / 250 : ℚ), (3168 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_333 : (85505 : ℝ) / 1000000000 ≤ kTerm ((3168 / 125 : ℚ), (5297 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_334 : (78273 : ℝ) / 1000000000 ≤ kTerm ((5297 / 200 : ℚ), (27677 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_335 : (71695 : ℝ) / 1000000000 ≤ kTerm ((27677 / 1000 : ℚ), (28923 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_336 : (65646 : ℝ) / 1000000000 ≤ kTerm ((28923 / 1000 : ℚ), (1209 / 40 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_337 : (60128 : ℝ) / 1000000000 ≤ kTerm ((1209 / 40 : ℚ), (15793 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_338 : (55047 : ℝ) / 1000000000 ≤ kTerm ((15793 / 500 : ℚ), (4126 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_339 : (50405 : ℝ) / 1000000000 ≤ kTerm ((4126 / 125 : ℚ), (17247 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_340 : (46159 : ℝ) / 1000000000 ≤ kTerm ((17247 / 500 : ℚ), (36047 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_341 : (42269 : ℝ) / 1000000000 ≤ kTerm ((36047 / 1000 : ℚ), (3767 / 100 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_342 : (38703 : ℝ) / 1000000000 ≤ kTerm ((3767 / 100 : ℚ), (19683 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_343 : (35433 : ℝ) / 1000000000 ≤ kTerm ((19683 / 500 : ℚ), (20569 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_344 : (32450 : ℝ) / 1000000000 ≤ kTerm ((20569 / 500 : ℚ), (4299 / 100 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_345 : (29709 : ℝ) / 1000000000 ≤ kTerm ((4299 / 100 : ℚ), (1797 / 40 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_346 : (27204 : ℝ) / 1000000000 ≤ kTerm ((1797 / 40 : ℚ), (46947 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_347 : (24911 : ℝ) / 1000000000 ≤ kTerm ((46947 / 1000 : ℚ), (2453 / 50 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_348 : (22810 : ℝ) / 1000000000 ≤ kTerm ((2453 / 50 : ℚ), (12817 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_349 : (20893 : ℝ) / 1000000000 ≤ kTerm ((12817 / 250 : ℚ), (6697 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_350 : (19125 : ℝ) / 1000000000 ≤ kTerm ((6697 / 125 : ℚ), (55987 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_351 : (17516 : ℝ) / 1000000000 ≤ kTerm ((55987 / 1000 : ℚ), (58507 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_352 : (16037 : ℝ) / 1000000000 ≤ kTerm ((58507 / 1000 : ℚ), (3057 / 50 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_353 : (14688 : ℝ) / 1000000000 ≤ kTerm ((3057 / 50 : ℚ), (15973 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_354 : (13451 : ℝ) / 1000000000 ≤ kTerm ((15973 / 250 : ℚ), (8346 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_355 : (12315 : ℝ) / 1000000000 ≤ kTerm ((8346 / 125 : ℚ), (69773 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_356 : (11276 : ℝ) / 1000000000 ≤ kTerm ((69773 / 1000 : ℚ), (72913 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_357 : (10328 : ℝ) / 1000000000 ≤ kTerm ((72913 / 1000 : ℚ), (15239 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_358 : (9456 : ℝ) / 1000000000 ≤ kTerm ((15239 / 200 : ℚ), (9953 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_359 : (8660 : ℝ) / 1000000000 ≤ kTerm ((9953 / 125 : ℚ), (10401 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_360 : (7930 : ℝ) / 1000000000 ≤ kTerm ((10401 / 125 : ℚ), (86953 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_361 : (7260 : ℝ) / 1000000000 ≤ kTerm ((86953 / 1000 : ℚ), (45433 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_362 : (6648 : ℝ) / 1000000000 ≤ kTerm ((45433 / 500 : ℚ), (18991 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_363 : (6088 : ℝ) / 1000000000 ≤ kTerm ((18991 / 200 : ℚ), (24807 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_364 : (5576 : ℝ) / 1000000000 ≤ kTerm ((24807 / 250 : ℚ), (51847 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_365 : (5106 : ℝ) / 1000000000 ≤ kTerm ((51847 / 500 : ℚ), (108361 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_366 : (4675 : ℝ) / 1000000000 ≤ kTerm ((108361 / 1000 : ℚ), (56619 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_367 : (4281 : ℝ) / 1000000000 ≤ kTerm ((56619 / 500 : ℚ), (59167 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_368 : (3920 : ℝ) / 1000000000 ≤ kTerm ((59167 / 500 : ℚ), (6183 / 50 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_369 : (3590 : ℝ) / 1000000000 ≤ kTerm ((6183 / 50 : ℚ), (5169 / 40 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_370 : (3287 : ℝ) / 1000000000 ≤ kTerm ((5169 / 40 : ℚ), (135041 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_371 : (3010 : ℝ) / 1000000000 ≤ kTerm ((135041 / 1000 : ℚ), (70559 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_372 : (2756 : ℝ) / 1000000000 ≤ kTerm ((70559 / 500 : ℚ), (147469 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_373 : (2524 : ℝ) / 1000000000 ≤ kTerm ((147469 / 1000 : ℚ), (77053 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_374 : (2311 : ℝ) / 1000000000 ≤ kTerm ((77053 / 500 : ℚ), (161041 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_375 : (2116 : ℝ) / 1000000000 ≤ kTerm ((161041 / 1000 : ℚ), (21036 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_376 : (1938 : ℝ) / 1000000000 ≤ kTerm ((21036 / 125 : ℚ), (175861 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_377 : (1775 : ℝ) / 1000000000 ≤ kTerm ((175861 / 1000 : ℚ), (7351 / 40 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_378 : (1625 : ℝ) / 1000000000 ≤ kTerm ((7351 / 40 : ℚ), (38409 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_379 : (1488 : ℝ) / 1000000000 ≤ kTerm ((38409 / 200 : ℚ), (25086 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_380 : (1362 : ℝ) / 1000000000 ≤ kTerm ((25086 / 125 : ℚ), (209719 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_381 : (1248 : ℝ) / 1000000000 ≤ kTerm ((209719 / 1000 : ℚ), (219157 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_382 : (1143 : ℝ) / 1000000000 ≤ kTerm ((219157 / 1000 : ℚ), (11451 / 50 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_383 : (1046 : ℝ) / 1000000000 ≤ kTerm ((11451 / 50 : ℚ), (119663 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_384 : (958 : ℝ) / 1000000000 ≤ kTerm ((119663 / 500 : ℚ), (31262 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_385 : (877 : ℝ) / 1000000000 ≤ kTerm ((31262 / 125 : ℚ), (261351 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_386 : (803 : ℝ) / 1000000000 ≤ kTerm ((261351 / 1000 : ℚ), (34139 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_387 : (736 : ℝ) / 1000000000 ≤ kTerm ((34139 / 125 : ℚ), (285403 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_388 : (673 : ℝ) / 1000000000 ≤ kTerm ((285403 / 1000 : ℚ), (298247 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_389 : (617 : ℝ) / 1000000000 ≤ kTerm ((298247 / 1000 : ℚ), (311669 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_390 : (565 : ℝ) / 1000000000 ≤ kTerm ((311669 / 1000 : ℚ), (65139 / 200 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_391 : (517 : ℝ) / 1000000000 ≤ kTerm ((65139 / 200 : ℚ), (42544 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_392 : (473 : ℝ) / 1000000000 ≤ kTerm ((42544 / 125 : ℚ), (88917 / 250 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_393 : (433 : ℝ) / 1000000000 ≤ kTerm ((88917 / 250 : ℚ), (185837 / 500 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_394 : (397 : ℝ) / 1000000000 ≤ kTerm ((185837 / 500 : ℚ), (1942 / 5 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_395 : (363 : ℝ) / 1000000000 ≤ kTerm ((1942 / 5 : ℚ), (405879 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_396 : (333 : ℝ) / 1000000000 ≤ kTerm ((405879 / 1000 : ℚ), (53018 / 125 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_397 : (305 : ℝ) / 1000000000 ≤ kTerm ((53018 / 125 : ℚ), (443231 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_398 : (279 : ℝ) / 1000000000 ≤ kTerm ((443231 / 1000 : ℚ), (463177 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_399 : (255 : ℝ) / 1000000000 ≤ kTerm ((463177 / 1000 : ℚ), (24201 / 50 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_400 : (234 : ℝ) / 1000000000 ≤ kTerm ((24201 / 50 : ℚ), (505801 / 1000 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)
private lemma k_bd_401 : (61 : ℝ) / 1000000000 ≤ kTerm ((505801 / 1000 : ℚ), (512 : ℚ)) := by
  unfold kTerm
  exact k_shell_ge1 (by unfold avgCube; norm_num) (by unfold avgCube; norm_num)

private lemma k_chunk_ge_0 : (94237 : ℝ) / 1000000000 ≤ (kChunk_0.map kTerm).sum := by
  dsimp only [kChunk_0]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (94237 : ℝ) / 1000000000 = ((4422 : ℝ) / 1000000000) + ((4127 : ℝ) / 1000000000) + ((4616 : ℝ) / 1000000000) + ((4995 : ℝ) / 1000000000) + ((5293 : ℝ) / 1000000000) + ((5517 : ℝ) / 1000000000) + ((5127 : ℝ) / 1000000000) + ((5820 : ℝ) / 1000000000) + ((5895 : ℝ) / 1000000000) + ((6367 : ℝ) / 1000000000) + ((5928 : ℝ) / 1000000000) + ((7058 : ℝ) / 1000000000) + ((6554 : ℝ) / 1000000000) + ((7440 : ℝ) / 1000000000) + ((7210 : ℝ) / 1000000000) + ((7868 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_0, k_bd_1, k_bd_2, k_bd_3, k_bd_4, k_bd_5, k_bd_6, k_bd_7, k_bd_8, k_bd_9, k_bd_10, k_bd_11, k_bd_12, k_bd_13, k_bd_14, k_bd_15]

private lemma k_chunk_ge_1 : (171472 : ℝ) / 1000000000 ≤ (kChunk_1.map kTerm).sum := by
  dsimp only [kChunk_1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (171472 : ℝ) / 1000000000 = ((7842 : ℝ) / 1000000000) + ((8285 : ℝ) / 1000000000) + ((8613 : ℝ) / 1000000000) + ((9073 : ℝ) / 1000000000) + ((9230 : ℝ) / 1000000000) + ((9495 : ℝ) / 1000000000) + ((10029 : ℝ) / 1000000000) + ((10432 : ℝ) / 1000000000) + ((10719 : ℝ) / 1000000000) + ((11199 : ℝ) / 1000000000) + ((11664 : ℝ) / 1000000000) + ((12017 : ℝ) / 1000000000) + ((12479 : ℝ) / 1000000000) + ((13018 : ℝ) / 1000000000) + ((13417 : ℝ) / 1000000000) + ((13960 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_16, k_bd_17, k_bd_18, k_bd_19, k_bd_20, k_bd_21, k_bd_22, k_bd_23, k_bd_24, k_bd_25, k_bd_26, k_bd_27, k_bd_28, k_bd_29, k_bd_30, k_bd_31]

private lemma k_chunk_ge_2 : (311839 : ℝ) / 1000000000 ≤ (kChunk_2.map kTerm).sum := by
  dsimp only [kChunk_2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (311839 : ℝ) / 1000000000 = ((14507 : ℝ) / 1000000000) + ((15077 : ℝ) / 1000000000) + ((15678 : ℝ) / 1000000000) + ((16253 : ℝ) / 1000000000) + ((16796 : ℝ) / 1000000000) + ((17512 : ℝ) / 1000000000) + ((18141 : ℝ) / 1000000000) + ((18879 : ℝ) / 1000000000) + ((19553 : ℝ) / 1000000000) + ((20329 : ℝ) / 1000000000) + ((21075 : ℝ) / 1000000000) + ((21883 : ℝ) / 1000000000) + ((22711 : ℝ) / 1000000000) + ((23566 : ℝ) / 1000000000) + ((24482 : ℝ) / 1000000000) + ((25397 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_32, k_bd_33, k_bd_34, k_bd_35, k_bd_36, k_bd_37, k_bd_38, k_bd_39, k_bd_40, k_bd_41, k_bd_42, k_bd_43, k_bd_44, k_bd_45, k_bd_46, k_bd_47]

private lemma k_chunk_ge_3 : (566396 : ℝ) / 1000000000 ≤ (kChunk_3.map kTerm).sum := by
  dsimp only [kChunk_3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (566396 : ℝ) / 1000000000 = ((26353 : ℝ) / 1000000000) + ((27390 : ℝ) / 1000000000) + ((28406 : ℝ) / 1000000000) + ((29486 : ℝ) / 1000000000) + ((30629 : ℝ) / 1000000000) + ((31762 : ℝ) / 1000000000) + ((32972 : ℝ) / 1000000000) + ((34233 : ℝ) / 1000000000) + ((35549 : ℝ) / 1000000000) + ((36884 : ℝ) / 1000000000) + ((38284 : ℝ) / 1000000000) + ((39766 : ℝ) / 1000000000) + ((41255 : ℝ) / 1000000000) + ((42827 : ℝ) / 1000000000) + ((44456 : ℝ) / 1000000000) + ((46144 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_48, k_bd_49, k_bd_50, k_bd_51, k_bd_52, k_bd_53, k_bd_54, k_bd_55, k_bd_56, k_bd_57, k_bd_58, k_bd_59, k_bd_60, k_bd_61, k_bd_62, k_bd_63]

private lemma k_chunk_ge_4 : (1028785 : ℝ) / 1000000000 ≤ (kChunk_4.map kTerm).sum := by
  dsimp only [kChunk_4]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (1028785 : ℝ) / 1000000000 = ((47894 : ℝ) / 1000000000) + ((49709 : ℝ) / 1000000000) + ((51610 : ℝ) / 1000000000) + ((53580 : ℝ) / 1000000000) + ((55603 : ℝ) / 1000000000) + ((57712 : ℝ) / 1000000000) + ((59899 : ℝ) / 1000000000) + ((62192 : ℝ) / 1000000000) + ((64548 : ℝ) / 1000000000) + ((66998 : ℝ) / 1000000000) + ((69562 : ℝ) / 1000000000) + ((72200 : ℝ) / 1000000000) + ((74939 : ℝ) / 1000000000) + ((77785 : ℝ) / 1000000000) + ((80739 : ℝ) / 1000000000) + ((83815 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_64, k_bd_65, k_bd_66, k_bd_67, k_bd_68, k_bd_69, k_bd_70, k_bd_71, k_bd_72, k_bd_73, k_bd_74, k_bd_75, k_bd_76, k_bd_77, k_bd_78, k_bd_79]

private lemma k_chunk_ge_5 : (1868616 : ℝ) / 1000000000 ≤ (kChunk_5.map kTerm).sum := by
  dsimp only [kChunk_5]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (1868616 : ℝ) / 1000000000 = ((86994 : ℝ) / 1000000000) + ((90313 : ℝ) / 1000000000) + ((93729 : ℝ) / 1000000000) + ((97300 : ℝ) / 1000000000) + ((100997 : ℝ) / 1000000000) + ((104840 : ℝ) / 1000000000) + ((108810 : ℝ) / 1000000000) + ((112957 : ℝ) / 1000000000) + ((117247 : ℝ) / 1000000000) + ((121699 : ℝ) / 1000000000) + ((126330 : ℝ) / 1000000000) + ((131126 : ℝ) / 1000000000) + ((136105 : ℝ) / 1000000000) + ((141292 : ℝ) / 1000000000) + ((146651 : ℝ) / 1000000000) + ((152226 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_80, k_bd_81, k_bd_82, k_bd_83, k_bd_84, k_bd_85, k_bd_86, k_bd_87, k_bd_88, k_bd_89, k_bd_90, k_bd_91, k_bd_92, k_bd_93, k_bd_94, k_bd_95]

private lemma k_chunk_ge_6 : (3393020 : ℝ) / 1000000000 ≤ (kChunk_6.map kTerm).sum := by
  dsimp only [kChunk_6]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (3393020 : ℝ) / 1000000000 = ((158005 : ℝ) / 1000000000) + ((164010 : ℝ) / 1000000000) + ((170252 : ℝ) / 1000000000) + ((176719 : ℝ) / 1000000000) + ((183441 : ℝ) / 1000000000) + ((190254 : ℝ) / 1000000000) + ((197621 : ℝ) / 1000000000) + ((205120 : ℝ) / 1000000000) + ((212786 : ℝ) / 1000000000) + ((220993 : ℝ) / 1000000000) + ((229433 : ℝ) / 1000000000) + ((238139 : ℝ) / 1000000000) + ((247148 : ℝ) / 1000000000) + ((256497 : ℝ) / 1000000000) + ((266226 : ℝ) / 1000000000) + ((276376 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_96, k_bd_97, k_bd_98, k_bd_99, k_bd_100, k_bd_101, k_bd_102, k_bd_103, k_bd_104, k_bd_105, k_bd_106, k_bd_107, k_bd_108, k_bd_109, k_bd_110, k_bd_111]

private lemma k_chunk_ge_7 : (6162595 : ℝ) / 1000000000 ≤ (kChunk_7.map kTerm).sum := by
  dsimp only [kChunk_7]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (6162595 : ℝ) / 1000000000 = ((286989 : ℝ) / 1000000000) + ((297762 : ℝ) / 1000000000) + ((309088 : ℝ) / 1000000000) + ((320840 : ℝ) / 1000000000) + ((333068 : ℝ) / 1000000000) + ((345822 : ℝ) / 1000000000) + ((358810 : ℝ) / 1000000000) + ((372432 : ℝ) / 1000000000) + ((386745 : ℝ) / 1000000000) + ((401290 : ℝ) / 1000000000) + ((416647 : ℝ) / 1000000000) + ((432533 : ℝ) / 1000000000) + ((448842 : ℝ) / 1000000000) + ((465988 : ℝ) / 1000000000) + ((483697 : ℝ) / 1000000000) + ((502042 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_112, k_bd_113, k_bd_114, k_bd_115, k_bd_116, k_bd_117, k_bd_118, k_bd_119, k_bd_120, k_bd_121, k_bd_122, k_bd_123, k_bd_124, k_bd_125, k_bd_126, k_bd_127]

private lemma k_chunk_ge_8 : (11193332 : ℝ) / 1000000000 ≤ (kChunk_8.map kTerm).sum := by
  dsimp only [kChunk_8]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (11193332 : ℝ) / 1000000000 = ((521101 : ℝ) / 1000000000) + ((540953 : ℝ) / 1000000000) + ((561507 : ℝ) / 1000000000) + ((582919 : ℝ) / 1000000000) + ((604850 : ℝ) / 1000000000) + ((628070 : ℝ) / 1000000000) + ((651771 : ℝ) / 1000000000) + ((676297 : ℝ) / 1000000000) + ((702496 : ℝ) / 1000000000) + ((729144 : ℝ) / 1000000000) + ((756745 : ℝ) / 1000000000) + ((785328 : ℝ) / 1000000000) + ((815371 : ℝ) / 1000000000) + ((846562 : ℝ) / 1000000000) + ((878348 : ℝ) / 1000000000) + ((911870 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_128, k_bd_129, k_bd_130, k_bd_131, k_bd_132, k_bd_133, k_bd_134, k_bd_135, k_bd_136, k_bd_137, k_bd_138, k_bd_139, k_bd_140, k_bd_141, k_bd_142, k_bd_143]

private lemma k_chunk_ge_9 : (20328735 : ℝ) / 1000000000 ≤ (kChunk_9.map kTerm).sum := by
  dsimp only [kChunk_9]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (20328735 : ℝ) / 1000000000 = ((946568 : ℝ) / 1000000000) + ((982544 : ℝ) / 1000000000) + ((1019740 : ℝ) / 1000000000) + ((1058627 : ℝ) / 1000000000) + ((1098827 : ℝ) / 1000000000) + ((1140524 : ℝ) / 1000000000) + ((1183903 : ℝ) / 1000000000) + ((1228789 : ℝ) / 1000000000) + ((1275523 : ℝ) / 1000000000) + ((1323876 : ℝ) / 1000000000) + ((1374314 : ℝ) / 1000000000) + ((1426502 : ℝ) / 1000000000) + ((1480809 : ℝ) / 1000000000) + ((1536885 : ℝ) / 1000000000) + ((1595370 : ℝ) / 1000000000) + ((1655934 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_144, k_bd_145, k_bd_146, k_bd_147, k_bd_148, k_bd_149, k_bd_150, k_bd_151, k_bd_152, k_bd_153, k_bd_154, k_bd_155, k_bd_156, k_bd_157, k_bd_158, k_bd_159]

private lemma k_chunk_ge_10 : (36914768 : ℝ) / 1000000000 ≤ (kChunk_10.map kTerm).sum := by
  dsimp only [kChunk_10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (36914768 : ℝ) / 1000000000 = ((1718975 : ℝ) / 1000000000) + ((1784063 : ℝ) / 1000000000) + ((1851891 : ℝ) / 1000000000) + ((1922367 : ℝ) / 1000000000) + ((1995344 : ℝ) / 1000000000) + ((2071128 : ℝ) / 1000000000) + ((2149815 : ℝ) / 1000000000) + ((2231457 : ℝ) / 1000000000) + ((2316141 : ℝ) / 1000000000) + ((2404167 : ℝ) / 1000000000) + ((2495411 : ℝ) / 1000000000) + ((2590192 : ℝ) / 1000000000) + ((2683382 : ℝ) / 1000000000) + ((2796253 : ℝ) / 1000000000) + ((2903612 : ℝ) / 1000000000) + ((3000570 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_160, k_bd_161, k_bd_162, k_bd_163, k_bd_164, k_bd_165, k_bd_166, k_bd_167, k_bd_168, k_bd_169, k_bd_170, k_bd_171, k_bd_172, k_bd_173, k_bd_174, k_bd_175]

private lemma k_chunk_ge_11 : (66983114 : ℝ) / 1000000000 ≤ (kChunk_11.map kTerm).sum := by
  dsimp only [kChunk_11]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (66983114 : ℝ) / 1000000000 = ((3122016 : ℝ) / 1000000000) + ((3242952 : ℝ) / 1000000000) + ((3361061 : ℝ) / 1000000000) + ((3488129 : ℝ) / 1000000000) + ((3618885 : ℝ) / 1000000000) + ((3761689 : ℝ) / 1000000000) + ((3899151 : ℝ) / 1000000000) + ((4049585 : ℝ) / 1000000000) + ((4198085 : ℝ) / 1000000000) + ((4367345 : ℝ) / 1000000000) + ((4522478 : ℝ) / 1000000000) + ((4704901 : ℝ) / 1000000000) + ((4873199 : ℝ) / 1000000000) + ((5066557 : ℝ) / 1000000000) + ((5250704 : ℝ) / 1000000000) + ((5456377 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_176, k_bd_177, k_bd_178, k_bd_179, k_bd_180, k_bd_181, k_bd_182, k_bd_183, k_bd_184, k_bd_185, k_bd_186, k_bd_187, k_bd_188, k_bd_189, k_bd_190, k_bd_191]

private lemma k_chunk_ge_12 : (121320555 : ℝ) / 1000000000 ≤ (kChunk_12.map kTerm).sum := by
  dsimp only [kChunk_12]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (121320555 : ℝ) / 1000000000 = ((5654766 : ℝ) / 1000000000) + ((5876283 : ℝ) / 1000000000) + ((6095843 : ℝ) / 1000000000) + ((6325890 : ℝ) / 1000000000) + ((6567064 : ℝ) / 1000000000) + ((6813780 : ℝ) / 1000000000) + ((7069514 : ℝ) / 1000000000) + ((7336233 : ℝ) / 1000000000) + ((7613004 : ℝ) / 1000000000) + ((7902475 : ℝ) / 1000000000) + ((8199048 : ℝ) / 1000000000) + ((8508655 : ℝ) / 1000000000) + ((8830983 : ℝ) / 1000000000) + ((9160460 : ℝ) / 1000000000) + ((9504672 : ℝ) / 1000000000) + ((9861885 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_192, k_bd_193, k_bd_194, k_bd_195, k_bd_196, k_bd_197, k_bd_198, k_bd_199, k_bd_200, k_bd_201, k_bd_202, k_bd_203, k_bd_204, k_bd_205, k_bd_206, k_bd_207]

private lemma k_chunk_ge_13 : (218071295 : ℝ) / 1000000000 ≤ (kChunk_13.map kTerm).sum := by
  dsimp only [kChunk_13]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (218071295 : ℝ) / 1000000000 = ((10230835 : ℝ) / 1000000000) + ((10614225 : ℝ) / 1000000000) + ((11012450 : ℝ) / 1000000000) + ((11423862 : ℝ) / 1000000000) + ((11848239 : ℝ) / 1000000000) + ((11916653 : ℝ) / 1000000000) + ((13417028 : ℝ) / 1000000000) + ((13368783 : ℝ) / 1000000000) + ((13295185 : ℝ) / 1000000000) + ((13994992 : ℝ) / 1000000000) + ((15252448 : ℝ) / 1000000000) + ((14846025 : ℝ) / 1000000000) + ((15747893 : ℝ) / 1000000000) + ((16423504 : ℝ) / 1000000000) + ((17457583 : ℝ) / 1000000000) + ((17221590 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_208, k_bd_209, k_bd_210, k_bd_211, k_bd_212, k_bd_213, k_bd_214, k_bd_215, k_bd_216, k_bd_217, k_bd_218, k_bd_219, k_bd_220, k_bd_221, k_bd_222, k_bd_223]

private lemma k_chunk_ge_14 : (383490600 : ℝ) / 1000000000 ≤ (kChunk_14.map kTerm).sum := by
  dsimp only [kChunk_14]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (383490600 : ℝ) / 1000000000 = ((18385897 : ℝ) / 1000000000) + ((19256740 : ℝ) / 1000000000) + ((19488047 : ℝ) / 1000000000) + ((20356459 : ℝ) / 1000000000) + ((20982477 : ℝ) / 1000000000) + ((21733861 : ℝ) / 1000000000) + ((22553907 : ℝ) / 1000000000) + ((23404113 : ℝ) / 1000000000) + ((23998968 : ℝ) / 1000000000) + ((25088717 : ℝ) / 1000000000) + ((25862054 : ℝ) / 1000000000) + ((26579738 : ℝ) / 1000000000) + ((27600571 : ℝ) / 1000000000) + ((28470603 : ℝ) / 1000000000) + ((29358298 : ℝ) / 1000000000) + ((30370150 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_224, k_bd_225, k_bd_226, k_bd_227, k_bd_228, k_bd_229, k_bd_230, k_bd_231, k_bd_232, k_bd_233, k_bd_234, k_bd_235, k_bd_236, k_bd_237, k_bd_238, k_bd_239]

private lemma k_chunk_ge_15 : (605531234 : ℝ) / 1000000000 ≤ (kChunk_15.map kTerm).sum := by
  dsimp only [kChunk_15]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (605531234 : ℝ) / 1000000000 = ((31171120 : ℝ) / 1000000000) + ((32276402 : ℝ) / 1000000000) + ((33107895 : ℝ) / 1000000000) + ((34117614 : ℝ) / 1000000000) + ((35020929 : ℝ) / 1000000000) + ((36063048 : ℝ) / 1000000000) + ((36909760 : ℝ) / 1000000000) + ((37861140 : ℝ) / 1000000000) + ((38756336 : ℝ) / 1000000000) + ((39548269 : ℝ) / 1000000000) + ((40309385 : ℝ) / 1000000000) + ((41073876 : ℝ) / 1000000000) + ((41707604 : ℝ) / 1000000000) + ((42196966 : ℝ) / 1000000000) + ((42588998 : ℝ) / 1000000000) + ((42821892 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_240, k_bd_241, k_bd_242, k_bd_243, k_bd_244, k_bd_245, k_bd_246, k_bd_247, k_bd_248, k_bd_249, k_bd_250, k_bd_251, k_bd_252, k_bd_253, k_bd_254, k_bd_255]

private lemma k_chunk_ge_16 : (591290345 : ℝ) / 1000000000 ≤ (kChunk_16.map kTerm).sum := by
  dsimp only [kChunk_16]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (591290345 : ℝ) / 1000000000 = ((42796002 : ℝ) / 1000000000) + ((42521253 : ℝ) / 1000000000) + ((41898250 : ℝ) / 1000000000) + ((41214533 : ℝ) / 1000000000) + ((40425661 : ℝ) / 1000000000) + ((39595235 : ℝ) / 1000000000) + ((38680477 : ℝ) / 1000000000) + ((11555685 : ℝ) / 1000000000) + ((574461 : ℝ) / 1000000000) + ((65222049 : ℝ) / 1000000000) + ((54167502 : ℝ) / 1000000000) + ((45124777 : ℝ) / 1000000000) + ((38763715 : ℝ) / 1000000000) + ((33608931 : ℝ) / 1000000000) + ((29353339 : ℝ) / 1000000000) + ((25788475 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_256, k_bd_257, k_bd_258, k_bd_259, k_bd_260, k_bd_261, k_bd_262, k_bd_263, k_bd_264, k_bd_265, k_bd_266, k_bd_267, k_bd_268, k_bd_269, k_bd_270, k_bd_271]

private lemma k_chunk_ge_17 : (186754604 : ℝ) / 1000000000 ≤ (kChunk_17.map kTerm).sum := by
  dsimp only [kChunk_17]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (186754604 : ℝ) / 1000000000 = ((23038472 : ℝ) / 1000000000) + ((20374984 : ℝ) / 1000000000) + ((18286304 : ℝ) / 1000000000) + ((16424156 : ℝ) / 1000000000) + ((14762833 : ℝ) / 1000000000) + ((13279786 : ℝ) / 1000000000) + ((11955158 : ℝ) / 1000000000) + ((10866541 : ℝ) / 1000000000) + ((9865741 : ℝ) / 1000000000) + ((8949594 : ℝ) / 1000000000) + ((8113846 : ℝ) / 1000000000) + ((7353586 : ℝ) / 1000000000) + ((6710879 : ℝ) / 1000000000) + ((6114976 : ℝ) / 1000000000) + ((5565441 : ℝ) / 1000000000) + ((5092307 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_272, k_bd_273, k_bd_274, k_bd_275, k_bd_276, k_bd_277, k_bd_278, k_bd_279, k_bd_280, k_bd_281, k_bd_282, k_bd_283, k_bd_284, k_bd_285, k_bd_286, k_bd_287]

private lemma k_chunk_ge_18 : (41036644 : ℝ) / 1000000000 ≤ (kChunk_18.map kTerm).sum := by
  dsimp only [kChunk_18]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (41036644 : ℝ) / 1000000000 = ((4622821 : ℝ) / 1000000000) + ((4219462 : ℝ) / 1000000000) + ((3867279 : ℝ) / 1000000000) + ((3536799 : ℝ) / 1000000000) + ((3228948 : ℝ) / 1000000000) + ((2943896 : ℝ) / 1000000000) + ((2693509 : ℝ) / 1000000000) + ((2460180 : ℝ) / 1000000000) + ((2253422 : ℝ) / 1000000000) + ((2060070 : ℝ) / 1000000000) + ((1880439 : ℝ) / 1000000000) + ((1720754 : ℝ) / 1000000000) + ((1577537 : ℝ) / 1000000000) + ((1443274 : ℝ) / 1000000000) + ((1318277 : ℝ) / 1000000000) + ((1209977 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_288, k_bd_289, k_bd_290, k_bd_291, k_bd_292, k_bd_293, k_bd_294, k_bd_295, k_bd_296, k_bd_297, k_bd_298, k_bd_299, k_bd_300, k_bd_301, k_bd_302, k_bd_303]

private lemma k_chunk_ge_19 : (9892102 : ℝ) / 1000000000 ≤ (kChunk_19.map kTerm).sum := by
  dsimp only [kChunk_19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (9892102 : ℝ) / 1000000000 = ((1104795 : ℝ) / 1000000000) + ((1013216 : ℝ) / 1000000000) + ((927268 : ℝ) / 1000000000) + ((847179 : ℝ) / 1000000000) + ((776802 : ℝ) / 1000000000) + ((710807 : ℝ) / 1000000000) + ((650815 : ℝ) / 1000000000) + ((594835 : ℝ) / 1000000000) + ((545164 : ℝ) / 1000000000) + ((498670 : ℝ) / 1000000000) + ((456300 : ℝ) / 1000000000) + ((418374 : ℝ) / 1000000000) + ((382825 : ℝ) / 1000000000) + ((350311 : ℝ) / 1000000000) + ((321060 : ℝ) / 1000000000) + ((293681 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_304, k_bd_305, k_bd_306, k_bd_307, k_bd_308, k_bd_309, k_bd_310, k_bd_311, k_bd_312, k_bd_313, k_bd_314, k_bd_315, k_bd_316, k_bd_317, k_bd_318, k_bd_319]

private lemma k_chunk_ge_20 : (2409513 : ℝ) / 1000000000 ≤ (kChunk_20.map kTerm).sum := by
  dsimp only [kChunk_20]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (2409513 : ℝ) / 1000000000 = ((269005 : ℝ) / 1000000000) + ((246298 : ℝ) / 1000000000) + ((225418 : ℝ) / 1000000000) + ((206494 : ℝ) / 1000000000) + ((189044 : ℝ) / 1000000000) + ((172975 : ℝ) / 1000000000) + ((158374 : ℝ) / 1000000000) + ((145068 : ℝ) / 1000000000) + ((132912 : ℝ) / 1000000000) + ((121667 : ℝ) / 1000000000) + ((111395 : ℝ) / 1000000000) + ((101998 : ℝ) / 1000000000) + ((93392 : ℝ) / 1000000000) + ((85505 : ℝ) / 1000000000) + ((78273 : ℝ) / 1000000000) + ((71695 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_320, k_bd_321, k_bd_322, k_bd_323, k_bd_324, k_bd_325, k_bd_326, k_bd_327, k_bd_328, k_bd_329, k_bd_330, k_bd_331, k_bd_332, k_bd_333, k_bd_334, k_bd_335]

private lemma k_chunk_ge_21 : (588408 : ℝ) / 1000000000 ≤ (kChunk_21.map kTerm).sum := by
  dsimp only [kChunk_21]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (588408 : ℝ) / 1000000000 = ((65646 : ℝ) / 1000000000) + ((60128 : ℝ) / 1000000000) + ((55047 : ℝ) / 1000000000) + ((50405 : ℝ) / 1000000000) + ((46159 : ℝ) / 1000000000) + ((42269 : ℝ) / 1000000000) + ((38703 : ℝ) / 1000000000) + ((35433 : ℝ) / 1000000000) + ((32450 : ℝ) / 1000000000) + ((29709 : ℝ) / 1000000000) + ((27204 : ℝ) / 1000000000) + ((24911 : ℝ) / 1000000000) + ((22810 : ℝ) / 1000000000) + ((20893 : ℝ) / 1000000000) + ((19125 : ℝ) / 1000000000) + ((17516 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_336, k_bd_337, k_bd_338, k_bd_339, k_bd_340, k_bd_341, k_bd_342, k_bd_343, k_bd_344, k_bd_345, k_bd_346, k_bd_347, k_bd_348, k_bd_349, k_bd_350, k_bd_351]

private lemma k_chunk_ge_22 : (143775 : ℝ) / 1000000000 ≤ (kChunk_22.map kTerm).sum := by
  dsimp only [kChunk_22]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (143775 : ℝ) / 1000000000 = ((16037 : ℝ) / 1000000000) + ((14688 : ℝ) / 1000000000) + ((13451 : ℝ) / 1000000000) + ((12315 : ℝ) / 1000000000) + ((11276 : ℝ) / 1000000000) + ((10328 : ℝ) / 1000000000) + ((9456 : ℝ) / 1000000000) + ((8660 : ℝ) / 1000000000) + ((7930 : ℝ) / 1000000000) + ((7260 : ℝ) / 1000000000) + ((6648 : ℝ) / 1000000000) + ((6088 : ℝ) / 1000000000) + ((5576 : ℝ) / 1000000000) + ((5106 : ℝ) / 1000000000) + ((4675 : ℝ) / 1000000000) + ((4281 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_352, k_bd_353, k_bd_354, k_bd_355, k_bd_356, k_bd_357, k_bd_358, k_bd_359, k_bd_360, k_bd_361, k_bd_362, k_bd_363, k_bd_364, k_bd_365, k_bd_366, k_bd_367]

private lemma k_chunk_ge_23 : (35139 : ℝ) / 1000000000 ≤ (kChunk_23.map kTerm).sum := by
  dsimp only [kChunk_23]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (35139 : ℝ) / 1000000000 = ((3920 : ℝ) / 1000000000) + ((3590 : ℝ) / 1000000000) + ((3287 : ℝ) / 1000000000) + ((3010 : ℝ) / 1000000000) + ((2756 : ℝ) / 1000000000) + ((2524 : ℝ) / 1000000000) + ((2311 : ℝ) / 1000000000) + ((2116 : ℝ) / 1000000000) + ((1938 : ℝ) / 1000000000) + ((1775 : ℝ) / 1000000000) + ((1625 : ℝ) / 1000000000) + ((1488 : ℝ) / 1000000000) + ((1362 : ℝ) / 1000000000) + ((1248 : ℝ) / 1000000000) + ((1143 : ℝ) / 1000000000) + ((1046 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_368, k_bd_369, k_bd_370, k_bd_371, k_bd_372, k_bd_373, k_bd_374, k_bd_375, k_bd_376, k_bd_377, k_bd_378, k_bd_379, k_bd_380, k_bd_381, k_bd_382, k_bd_383]

private lemma k_chunk_ge_24 : (8584 : ℝ) / 1000000000 ≤ (kChunk_24.map kTerm).sum := by
  dsimp only [kChunk_24]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (8584 : ℝ) / 1000000000 = ((958 : ℝ) / 1000000000) + ((877 : ℝ) / 1000000000) + ((803 : ℝ) / 1000000000) + ((736 : ℝ) / 1000000000) + ((673 : ℝ) / 1000000000) + ((617 : ℝ) / 1000000000) + ((565 : ℝ) / 1000000000) + ((517 : ℝ) / 1000000000) + ((473 : ℝ) / 1000000000) + ((433 : ℝ) / 1000000000) + ((397 : ℝ) / 1000000000) + ((363 : ℝ) / 1000000000) + ((333 : ℝ) / 1000000000) + ((305 : ℝ) / 1000000000) + ((279 : ℝ) / 1000000000) + ((255 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_384, k_bd_385, k_bd_386, k_bd_387, k_bd_388, k_bd_389, k_bd_390, k_bd_391, k_bd_392, k_bd_393, k_bd_394, k_bd_395, k_bd_396, k_bd_397, k_bd_398, k_bd_399]

private lemma k_chunk_ge_25 : (295 : ℝ) / 1000000000 ≤ (kChunk_25.map kTerm).sum := by
  dsimp only [kChunk_25]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (295 : ℝ) / 1000000000 = ((234 : ℝ) / 1000000000) + ((61 : ℝ) / 1000000000) := by norm_num
  linarith [k_bd_400, k_bd_401]

lemma K_shell_val_ge : (2309590002 : ℝ) / 1000000000 ≤ K_shell_val := by
  unfold K_shell_val kShells
  simp only [List.map_append, List.sum_append]
  have hnum : (2309590002 : ℝ) / 1000000000 = ((94237 : ℝ) / 1000000000) + ((171472 : ℝ) / 1000000000) + ((311839 : ℝ) / 1000000000) + ((566396 : ℝ) / 1000000000) + ((1028785 : ℝ) / 1000000000) + ((1868616 : ℝ) / 1000000000) + ((3393020 : ℝ) / 1000000000) + ((6162595 : ℝ) / 1000000000) + ((11193332 : ℝ) / 1000000000) + ((20328735 : ℝ) / 1000000000) + ((36914768 : ℝ) / 1000000000) + ((66983114 : ℝ) / 1000000000) + ((121320555 : ℝ) / 1000000000) + ((218071295 : ℝ) / 1000000000) + ((383490600 : ℝ) / 1000000000) + ((605531234 : ℝ) / 1000000000) + ((591290345 : ℝ) / 1000000000) + ((186754604 : ℝ) / 1000000000) + ((41036644 : ℝ) / 1000000000) + ((9892102 : ℝ) / 1000000000) + ((2409513 : ℝ) / 1000000000) + ((588408 : ℝ) / 1000000000) + ((143775 : ℝ) / 1000000000) + ((35139 : ℝ) / 1000000000) + ((8584 : ℝ) / 1000000000) + ((295 : ℝ) / 1000000000) := by norm_num
  linarith [k_chunk_ge_0, k_chunk_ge_1, k_chunk_ge_2, k_chunk_ge_3, k_chunk_ge_4, k_chunk_ge_5, k_chunk_ge_6, k_chunk_ge_7, k_chunk_ge_8, k_chunk_ge_9, k_chunk_ge_10, k_chunk_ge_11, k_chunk_ge_12, k_chunk_ge_13, k_chunk_ge_14, k_chunk_ge_15, k_chunk_ge_16, k_chunk_ge_17, k_chunk_ge_18, k_chunk_ge_19, k_chunk_ge_20, k_chunk_ge_21, k_chunk_ge_22, k_chunk_ge_23, k_chunk_ge_24, k_chunk_ge_25]

private lemma j_row_0 : (5725838 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((5001 / 5000 : ℚ), (101 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_1 : (5737023 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((101 / 100 : ℚ), (51 / 50 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_2 : (5632270 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((51 / 50 : ℚ), (103 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_3 : (5529480 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((103 / 100 : ℚ), (26 / 25 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_4 : (5428625 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((26 / 25 : ℚ), (21 / 20 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_5 : (5329678 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((21 / 20 : ℚ), (53 / 50 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_6 : (5232611 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((53 / 50 : ℚ), (107 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_7 : (5137398 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((107 / 100 : ℚ), (27 / 25 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_8 : (5044009 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((27 / 25 : ℚ), (109 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_9 : (4952417 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((109 / 100 : ℚ), (11 / 10 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_10 : (4862594 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((11 / 10 : ℚ), (111 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_11 : (4774511 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((111 / 100 : ℚ), (28 / 25 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_12 : (4688142 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((28 / 25 : ℚ), (113 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_13 : (4603457 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((113 / 100 : ℚ), (57 / 50 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_14 : (4520428 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((57 / 50 : ℚ), (23 / 20 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_15 : (4439027 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((23 / 20 : ℚ), (29 / 25 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_16 : (4359227 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((29 / 25 : ℚ), (117 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_17 : (4281000 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((117 / 100 : ℚ), (59 / 50 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_18 : (4204318 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((59 / 50 : ℚ), (119 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_19 : (4129154 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((119 / 100 : ℚ), (6 / 5 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_20 : (4055479 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((6 / 5 : ℚ), (121 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_21 : (24992263 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((121 / 100 : ℚ), (319 / 250 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_22 : (23502568 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((319 / 250 : ℚ), (673 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_23 : (21926627 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((673 / 500 : ℚ), (71 / 50 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_24 : (20314824 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((71 / 50 : ℚ), (749 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_25 : (18709233 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((749 / 500 : ℚ), (79 / 50 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_26 : (17143214 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((79 / 50 : ℚ), (833 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_27 : (15803201 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((833 / 500 : ℚ), (1757 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_28 : (14481443 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((1757 / 1000 : ℚ), (1853 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_29 : (13204556 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((1853 / 1000 : ℚ), (977 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_30 : (12096074 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((977 / 500 : ℚ), (2061 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_31 : (11020404 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((2061 / 1000 : ℚ), (1087 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_32 : (9995757 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((1087 / 500 : ℚ), (2293 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_33 : (9100700 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((2293 / 1000 : ℚ), (2419 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_34 : (8247026 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((2419 / 1000 : ℚ), (319 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_35 : (7445409 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((319 / 125 : ℚ), (673 / 250 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_36 : (6743934 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((673 / 250 : ℚ), (71 / 25 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_37 : (6085084 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((71 / 25 : ℚ), (749 / 250 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_38 : (5474066 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((749 / 250 : ℚ), (79 / 25 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_39 : (4939384 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((79 / 25 : ℚ), (3333 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_40 : (4465839 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((3333 / 1000 : ℚ), (879 / 250 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_41 : (4023022 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((879 / 250 : ℚ), (3709 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_42 : (3613876 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((3709 / 1000 : ℚ), (489 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_43 : (3267385 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((489 / 125 : ℚ), (4127 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_44 : (2931049 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((4127 / 1000 : ℚ), (4353 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_45 : (2644736 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((4353 / 1000 : ℚ), (574 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_46 : (2378462 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((574 / 125 : ℚ), (1211 / 250 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_47 : (2140934 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((1211 / 250 : ℚ), (511 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_48 : (1928043 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((511 / 100 : ℚ), (5391 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_49 : (1731181 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((5391 / 1000 : ℚ), (5687 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_50 : (1555516 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((5687 / 1000 : ℚ), (5999 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_51 : (1398241 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((5999 / 1000 : ℚ), (791 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_52 : (1260406 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((791 / 125 : ℚ), (1669 / 250 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_53 : (1132494 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((1669 / 250 : ℚ), (7043 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_54 : (1017471 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((7043 / 1000 : ℚ), (743 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_55 : (913961 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((743 / 100 : ℚ), (3919 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_56 : (822536 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((3919 / 500 : ℚ), (8269 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_57 : (738137 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((8269 / 1000 : ℚ), (8723 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_58 : (663516 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((8723 / 1000 : ℚ), (4601 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_59 : (597084 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((4601 / 500 : ℚ), (2427 / 250 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_60 : (535773 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((2427 / 250 : ℚ), (10241 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_61 : (482088 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((10241 / 1000 : ℚ), (2701 / 250 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_62 : (433228 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((2701 / 250 : ℚ), (5699 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_63 : (388906 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((5699 / 500 : ℚ), (1503 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_64 : (349790 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((1503 / 125 : ℚ), (2537 / 200 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_65 : (314164 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((2537 / 200 : ℚ), (6691 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_66 : (282552 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((6691 / 500 : ℚ), (7059 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_67 : (253727 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((7059 / 500 : ℚ), (7447 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_68 : (228073 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((7447 / 500 : ℚ), (15713 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_69 : (204916 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((15713 / 1000 : ℚ), (16577 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_70 : (184023 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((16577 / 1000 : ℚ), (2186 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_71 : (165343 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((2186 / 125 : ℚ), (18449 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_72 : (148595 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((18449 / 1000 : ℚ), (19463 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_73 : (133548 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((19463 / 1000 : ℚ), (20533 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_74 : (120010 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((20533 / 1000 : ℚ), (10831 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_75 : (107822 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((10831 / 500 : ℚ), (22853 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_76 : (96843 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((22853 / 1000 : ℚ), (24109 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_77 : (87014 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((24109 / 1000 : ℚ), (12717 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_78 : (78194 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((12717 / 500 : ℚ), (3354 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_79 : (70265 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((3354 / 125 : ℚ), (28307 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_80 : (63131 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((28307 / 1000 : ℚ), (29863 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_81 : (56738 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((29863 / 1000 : ℚ), (6301 / 200 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_82 : (50971 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((6301 / 200 : ℚ), (33237 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_83 : (45815 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((33237 / 1000 : ℚ), (7013 / 200 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_84 : (41152 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((7013 / 200 : ℚ), (36993 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_85 : (36974 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((36993 / 1000 : ℚ), (39027 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_86 : (33223 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((39027 / 1000 : ℚ), (41173 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_87 : (29850 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((41173 / 1000 : ℚ), (43437 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_88 : (26825 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((43437 / 1000 : ℚ), (22913 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_89 : (24097 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((22913 / 500 : ℚ), (24173 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_90 : (21654 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((24173 / 500 : ℚ), (10201 / 200 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_91 : (19453 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((10201 / 200 : ℚ), (5381 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_92 : (17477 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((5381 / 100 : ℚ), (56769 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_93 : (15703 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((56769 / 1000 : ℚ), (59891 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_94 : (14110 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((59891 / 1000 : ℚ), (12637 / 200 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_95 : (12677 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((12637 / 200 : ℚ), (3333 / 50 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_96 : (11389 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((3333 / 50 : ℚ), (35163 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_97 : (10231 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((35163 / 500 : ℚ), (74193 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_98 : (9193 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((74193 / 1000 : ℚ), (78273 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_99 : (8261 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((78273 / 1000 : ℚ), (41289 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_100 : (7421 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((41289 / 500 : ℚ), (87119 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_101 : (6668 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((87119 / 1000 : ℚ), (9191 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_102 : (5991 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((9191 / 100 : ℚ), (19393 / 200 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_103 : (5383 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((19393 / 200 : ℚ), (51149 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_104 : (4836 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((51149 / 500 : ℚ), (26981 / 250 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_105 : (4344 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((26981 / 250 : ℚ), (113859 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_106 : (3904 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((113859 / 1000 : ℚ), (120121 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_107 : (3507 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((120121 / 1000 : ℚ), (126727 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_108 : (3151 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((126727 / 1000 : ℚ), (16712 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_109 : (2831 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((16712 / 125 : ℚ), (141049 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_110 : (2543 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((141049 / 1000 : ℚ), (74403 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_111 : (2285 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((74403 / 500 : ℚ), (15699 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_112 : (2053 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((15699 / 100 : ℚ), (20703 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_113 : (1845 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((20703 / 125 : ℚ), (174733 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_114 : (1657 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((174733 / 1000 : ℚ), (184343 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_115 : (1489 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((184343 / 1000 : ℚ), (194481 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_116 : (1338 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((194481 / 1000 : ℚ), (205177 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_117 : (1202 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((205177 / 1000 : ℚ), (216461 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_118 : (1080 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((216461 / 1000 : ℚ), (114183 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_119 : (970 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((114183 / 500 : ℚ), (120463 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_120 : (871 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((120463 / 500 : ℚ), (31772 / 125 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_121 : (783 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((31772 / 125 : ℚ), (53631 / 200 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_122 : (703 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((53631 / 200 : ℚ), (282903 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_123 : (632 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((282903 / 1000 : ℚ), (149231 / 500 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_124 : (568 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((149231 / 500 : ℚ), (314877 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_125 : (510 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((314877 / 1000 : ℚ), (66439 / 200 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_126 : (458 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((66439 / 200 : ℚ), (70093 / 200 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_127 : (412 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((70093 / 200 : ℚ), (18487 / 50 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_128 : (370 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((18487 / 50 : ℚ), (15603 / 40 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_129 : (332 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((15603 / 40 : ℚ), (411529 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_130 : (298 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((411529 / 1000 : ℚ), (434163 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_131 : (268 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((434163 / 1000 : ℚ), (458041 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_132 : (241 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((458041 / 1000 : ℚ), (483233 / 1000 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_133 : (216 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((483233 / 1000 : ℚ), (50981 / 100 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num
private lemma j_row_134 : (16 / 1000000000 : ℚ) ≤ (jUShells.map (fun pu ↦ jBoxTerm ((50981 / 100 : ℚ), (512 : ℚ)) pu)).sum := by
  dsimp only [jUShells, jBoxTerm, avgCube]
  norm_num

private lemma j_chunk_ge_0 : (81637508 / 1000000000 : ℚ) ≤ (jtChunk_0.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum := by
  dsimp only [jtChunk_0]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (81637508 / 1000000000 : ℚ) = (5725838 / 1000000000 : ℚ) + (5737023 / 1000000000 : ℚ) + (5632270 / 1000000000 : ℚ) + (5529480 / 1000000000 : ℚ) + (5428625 / 1000000000 : ℚ) + (5329678 / 1000000000 : ℚ) + (5232611 / 1000000000 : ℚ) + (5137398 / 1000000000 : ℚ) + (5044009 / 1000000000 : ℚ) + (4952417 / 1000000000 : ℚ) + (4862594 / 1000000000 : ℚ) + (4774511 / 1000000000 : ℚ) + (4688142 / 1000000000 : ℚ) + (4603457 / 1000000000 : ℚ) + (4520428 / 1000000000 : ℚ) + (4439027 / 1000000000 : ℚ) := by norm_num
  linarith [j_row_0, j_row_1, j_row_2, j_row_3, j_row_4, j_row_5, j_row_6, j_row_7, j_row_8, j_row_9, j_row_10, j_row_11, j_row_12, j_row_13, j_row_14, j_row_15]

private lemma j_chunk_ge_1 : (214223585 / 1000000000 : ℚ) ≤ (jtChunk_1.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum := by
  dsimp only [jtChunk_1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (214223585 / 1000000000 : ℚ) = (4359227 / 1000000000 : ℚ) + (4281000 / 1000000000 : ℚ) + (4204318 / 1000000000 : ℚ) + (4129154 / 1000000000 : ℚ) + (4055479 / 1000000000 : ℚ) + (24992263 / 1000000000 : ℚ) + (23502568 / 1000000000 : ℚ) + (21926627 / 1000000000 : ℚ) + (20314824 / 1000000000 : ℚ) + (18709233 / 1000000000 : ℚ) + (17143214 / 1000000000 : ℚ) + (15803201 / 1000000000 : ℚ) + (14481443 / 1000000000 : ℚ) + (13204556 / 1000000000 : ℚ) + (12096074 / 1000000000 : ℚ) + (11020404 / 1000000000 : ℚ) := by norm_num
  linarith [j_row_16, j_row_17, j_row_18, j_row_19, j_row_20, j_row_21, j_row_22, j_row_23, j_row_24, j_row_25, j_row_26, j_row_27, j_row_28, j_row_29, j_row_30, j_row_31]

private lemma j_chunk_ge_2 : (83496663 / 1000000000 : ℚ) ≤ (jtChunk_2.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum := by
  dsimp only [jtChunk_2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (83496663 / 1000000000 : ℚ) = (9995757 / 1000000000 : ℚ) + (9100700 / 1000000000 : ℚ) + (8247026 / 1000000000 : ℚ) + (7445409 / 1000000000 : ℚ) + (6743934 / 1000000000 : ℚ) + (6085084 / 1000000000 : ℚ) + (5474066 / 1000000000 : ℚ) + (4939384 / 1000000000 : ℚ) + (4465839 / 1000000000 : ℚ) + (4023022 / 1000000000 : ℚ) + (3613876 / 1000000000 : ℚ) + (3267385 / 1000000000 : ℚ) + (2931049 / 1000000000 : ℚ) + (2644736 / 1000000000 : ℚ) + (2378462 / 1000000000 : ℚ) + (2140934 / 1000000000 : ℚ) := by norm_num
  linarith [j_row_32, j_row_33, j_row_34, j_row_35, j_row_36, j_row_37, j_row_38, j_row_39, j_row_40, j_row_41, j_row_42, j_row_43, j_row_44, j_row_45, j_row_46, j_row_47]

private lemma j_chunk_ge_3 : (15598581 / 1000000000 : ℚ) ≤ (jtChunk_3.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum := by
  dsimp only [jtChunk_3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (15598581 / 1000000000 : ℚ) = (1928043 / 1000000000 : ℚ) + (1731181 / 1000000000 : ℚ) + (1555516 / 1000000000 : ℚ) + (1398241 / 1000000000 : ℚ) + (1260406 / 1000000000 : ℚ) + (1132494 / 1000000000 : ℚ) + (1017471 / 1000000000 : ℚ) + (913961 / 1000000000 : ℚ) + (822536 / 1000000000 : ℚ) + (738137 / 1000000000 : ℚ) + (663516 / 1000000000 : ℚ) + (597084 / 1000000000 : ℚ) + (535773 / 1000000000 : ℚ) + (482088 / 1000000000 : ℚ) + (433228 / 1000000000 : ℚ) + (388906 / 1000000000 : ℚ) := by norm_num
  linarith [j_row_48, j_row_49, j_row_50, j_row_51, j_row_52, j_row_53, j_row_54, j_row_55, j_row_56, j_row_57, j_row_58, j_row_59, j_row_60, j_row_61, j_row_62, j_row_63]

private lemma j_chunk_ge_4 : (2824879 / 1000000000 : ℚ) ≤ (jtChunk_4.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum := by
  dsimp only [jtChunk_4]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (2824879 / 1000000000 : ℚ) = (349790 / 1000000000 : ℚ) + (314164 / 1000000000 : ℚ) + (282552 / 1000000000 : ℚ) + (253727 / 1000000000 : ℚ) + (228073 / 1000000000 : ℚ) + (204916 / 1000000000 : ℚ) + (184023 / 1000000000 : ℚ) + (165343 / 1000000000 : ℚ) + (148595 / 1000000000 : ℚ) + (133548 / 1000000000 : ℚ) + (120010 / 1000000000 : ℚ) + (107822 / 1000000000 : ℚ) + (96843 / 1000000000 : ℚ) + (87014 / 1000000000 : ℚ) + (78194 / 1000000000 : ℚ) + (70265 / 1000000000 : ℚ) := by norm_num
  linarith [j_row_64, j_row_65, j_row_66, j_row_67, j_row_68, j_row_69, j_row_70, j_row_71, j_row_72, j_row_73, j_row_74, j_row_75, j_row_76, j_row_77, j_row_78, j_row_79]

private lemma j_chunk_ge_5 : (509850 / 1000000000 : ℚ) ≤ (jtChunk_5.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum := by
  dsimp only [jtChunk_5]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (509850 / 1000000000 : ℚ) = (63131 / 1000000000 : ℚ) + (56738 / 1000000000 : ℚ) + (50971 / 1000000000 : ℚ) + (45815 / 1000000000 : ℚ) + (41152 / 1000000000 : ℚ) + (36974 / 1000000000 : ℚ) + (33223 / 1000000000 : ℚ) + (29850 / 1000000000 : ℚ) + (26825 / 1000000000 : ℚ) + (24097 / 1000000000 : ℚ) + (21654 / 1000000000 : ℚ) + (19453 / 1000000000 : ℚ) + (17477 / 1000000000 : ℚ) + (15703 / 1000000000 : ℚ) + (14110 / 1000000000 : ℚ) + (12677 / 1000000000 : ℚ) := by norm_num
  linarith [j_row_80, j_row_81, j_row_82, j_row_83, j_row_84, j_row_85, j_row_86, j_row_87, j_row_88, j_row_89, j_row_90, j_row_91, j_row_92, j_row_93, j_row_94, j_row_95]

private lemma j_chunk_ge_6 : (91938 / 1000000000 : ℚ) ≤ (jtChunk_6.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum := by
  dsimp only [jtChunk_6]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (91938 / 1000000000 : ℚ) = (11389 / 1000000000 : ℚ) + (10231 / 1000000000 : ℚ) + (9193 / 1000000000 : ℚ) + (8261 / 1000000000 : ℚ) + (7421 / 1000000000 : ℚ) + (6668 / 1000000000 : ℚ) + (5991 / 1000000000 : ℚ) + (5383 / 1000000000 : ℚ) + (4836 / 1000000000 : ℚ) + (4344 / 1000000000 : ℚ) + (3904 / 1000000000 : ℚ) + (3507 / 1000000000 : ℚ) + (3151 / 1000000000 : ℚ) + (2831 / 1000000000 : ℚ) + (2543 / 1000000000 : ℚ) + (2285 / 1000000000 : ℚ) := by norm_num
  linarith [j_row_96, j_row_97, j_row_98, j_row_99, j_row_100, j_row_101, j_row_102, j_row_103, j_row_104, j_row_105, j_row_106, j_row_107, j_row_108, j_row_109, j_row_110, j_row_111]

private lemma j_chunk_ge_7 : (16571 / 1000000000 : ℚ) ≤ (jtChunk_7.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum := by
  dsimp only [jtChunk_7]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (16571 / 1000000000 : ℚ) = (2053 / 1000000000 : ℚ) + (1845 / 1000000000 : ℚ) + (1657 / 1000000000 : ℚ) + (1489 / 1000000000 : ℚ) + (1338 / 1000000000 : ℚ) + (1202 / 1000000000 : ℚ) + (1080 / 1000000000 : ℚ) + (970 / 1000000000 : ℚ) + (871 / 1000000000 : ℚ) + (783 / 1000000000 : ℚ) + (703 / 1000000000 : ℚ) + (632 / 1000000000 : ℚ) + (568 / 1000000000 : ℚ) + (510 / 1000000000 : ℚ) + (458 / 1000000000 : ℚ) + (412 / 1000000000 : ℚ) := by norm_num
  linarith [j_row_112, j_row_113, j_row_114, j_row_115, j_row_116, j_row_117, j_row_118, j_row_119, j_row_120, j_row_121, j_row_122, j_row_123, j_row_124, j_row_125, j_row_126, j_row_127]

private lemma j_chunk_ge_8 : (1741 / 1000000000 : ℚ) ≤ (jtChunk_8.map (fun pt ↦ (jUShells.map (fun pu ↦ jBoxTerm pt pu)).sum)).sum := by
  dsimp only [jtChunk_8]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hnum : (1741 / 1000000000 : ℚ) = (370 / 1000000000 : ℚ) + (332 / 1000000000 : ℚ) + (298 / 1000000000 : ℚ) + (268 / 1000000000 : ℚ) + (241 / 1000000000 : ℚ) + (216 / 1000000000 : ℚ) + (16 / 1000000000 : ℚ) := by norm_num
  linarith [j_row_128, j_row_129, j_row_130, j_row_131, j_row_132, j_row_133, j_row_134]

lemma J_shell_rat_ge : (398401316 / 1000000000 : ℚ) ≤ J_shell_rat := by
  unfold J_shell_rat jTShells
  simp only [List.map_append, List.sum_append]
  have hnum : (398401316 / 1000000000 : ℚ) = (81637508 / 1000000000 : ℚ) + (214223585 / 1000000000 : ℚ) + (83496663 / 1000000000 : ℚ) + (15598581 / 1000000000 : ℚ) + (2824879 / 1000000000 : ℚ) + (509850 / 1000000000 : ℚ) + (91938 / 1000000000 : ℚ) + (16571 / 1000000000 : ℚ) + (1741 / 1000000000 : ℚ) := by norm_num
  linarith [j_chunk_ge_0, j_chunk_ge_1, j_chunk_ge_2, j_chunk_ge_3, j_chunk_ge_4, j_chunk_ge_5, j_chunk_ge_6, j_chunk_ge_7, j_chunk_ge_8]

/-- **Main Variational Certificate Inequality at `c₂ = 144 / 125 < 53 / 46`:** -/
theorem b3_variational_cert_gt :
    (699 / 169 : ℝ) + 2 / 1000 ≤
      (144 / 125 : ℝ) ^ 3 * ((1 - 1 / 10000 : ℝ) * K_shell_val + (J_shell_rat : ℝ)) := by
  have hK := K_shell_val_ge
  have hJ0 : ((398401316 / 1000000000 : ℚ) : ℝ) ≤ (J_shell_rat : ℝ) := by exact_mod_cast J_shell_rat_ge
  have hJ : (398401316 : ℝ) / 1000000000 ≤ (J_shell_rat : ℝ) := by push_cast at hJ0; linarith
  have hnum : (699 / 169 : ℝ) + 2 / 1000 ≤ (144 / 125 : ℝ) ^ 3 * ((1 - 1 / 10000 : ℝ) * ((2309590002 : ℝ) / 1000000000) + ((398401316 : ℝ) / 1000000000)) := by norm_num
  nlinarith

end Erdos41.B3CertData
