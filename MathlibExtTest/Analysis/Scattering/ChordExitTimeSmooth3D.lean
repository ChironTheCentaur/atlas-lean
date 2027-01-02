/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D

/-!
# Tests for `ChordExitTimeSmooth3D`

Axiom audits, a negative control (transversality removed, the same closing term fails), and a
non-vacuous instance: the straight-line flow `(x, v) ↦ (v, 0)` from `(0, e₀)` exits the unit
sphere at time `1`.
-/

open scoped RealInnerProductSpace
open Set
open MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The straight-line field. -/
noncomputable def lineField (p : E3 × E3) : E3 × E3 := (p.2, 0)

lemma lipschitz_lineField : LipschitzWith (max 1 0) lineField :=
  LipschitzWith.prod_snd.prodMk (LipschitzWith.const 0)

lemma fwdFlow_lineField (p : E3 × E3) {t : ℝ} (ht : 0 ≤ t) :
    fwdFlow lipschitz_lineField p t = (p.1 + t • p.2, p.2) := by
  refine fwdFlow_eq_of_solution lipschitz_lineField (α := fun s => (p.1 + s • p.2, p.2))
    (by simp) (fun s _ => ?_) ⟨ht, le_rfl⟩
  have h := (((hasDerivAt_id s).smul_const p.2).const_add p.1).prodMk (hasDerivAt_const s p.2)
  simp only [one_smul] at h
  exact h.hasDerivWithinAt

/-- Non-vacuity: one launch with a transversal first exit. -/
example : ∃ U : Set (E3 × E3), IsOpen U ∧ {((0 : E3), EuclideanSpace.single 0 1)} ⊆ U ∧
    ContDiffOn ℝ 2 (exitT lipschitz_lineField 1) U ∧
    (∀ p ∈ ({((0 : E3), EuclideanSpace.single 0 1)} : Set (E3 × E3)),
      exitT lipschitz_lineField 1 p = 1) ∧
    ∃ B, ∀ p ∈ ({((0 : E3), EuclideanSpace.single 0 1)} : Set (E3 × E3)),
      ‖fderiv ℝ (exitT lipschitz_lineField 1) p‖ ≤ B := by
  have hn : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp
  refine exists_contDiffOn_exitT lipschitz_lineField (contDiff_snd.prodMk contDiff_const)
    one_pos isCompact_singleton (T₀ := fun _ => 1) (fun _ _ => one_pos) ?_ ?_ ?_
  · rintro p rfl
    rw [fwdFlow_lineField _ zero_le_one]; simp [hn]
  · rintro p rfl
    rw [fwdFlow_lineField _ zero_le_one]
    simp [lineField, hn]
  · rintro p rfl t ht
    rw [fwdFlow_lineField _ ht.1]
    simp [norm_smul, hn, abs_of_nonneg ht.1, ht.2]

/-- Negative control: without transversality the closing term does not apply. -/
example {X : E3 × E3 → E3 × E3} {K : NNReal} (hX : LipschitzWith K X) (hX2 : ContDiff ℝ 2 X)
    {R' : ℝ} (hR' : 0 < R') {p₀ : E3 × E3} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hex : ‖(fwdFlow hX p₀ t₀).1‖ = R')
    (htr : 0 < ⟪(fwdFlow hX p₀ t₀).1, (X (fwdFlow hX p₀ t₀)).1⟫)
    (hin : ∀ t ∈ Ico 0 t₀, ‖(fwdFlow hX p₀ t).1‖ < R') : exitT hX R' p₀ = t₀ := by
  fail_if_success (clear htr; exact (exitT_local hX hX2 hR' ht₀ hex ‹_› hin).1)
  exact (exitT_local hX hX2 hR' ht₀ hex htr hin).1

/--
info: 'MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D.exists_contDiffOn_exitT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_contDiffOn_exitT

/--
info: 'MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D.chord_exitT_g₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_exitT_g₁

/--
info: 'MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D.exitT_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exitT_local

/--
info: 'MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D.contDiff_twoFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_twoFlow
