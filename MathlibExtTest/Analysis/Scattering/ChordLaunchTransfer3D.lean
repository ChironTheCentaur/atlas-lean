/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D` (K1 transfer lemmas)

Axiom guards, and non-vacuity: the doubling map of `ℝ³` is a launch map meeting every hypothesis of
`map_restrict_absolutelyContinuous` on all of `ℝ³`, and the line `t ↦ t e₀` with the unit-ball
weight meets every hypothesis of `integral_reparam_eq` (weight nonzero on the window).
-/

namespace MathlibExtTest.ChordLaunchTransfer3D

open MeasureTheory Set Metric
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6 symPair)

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D.map_restrict_absolutelyContinuous'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_restrict_absolutelyContinuous

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D.ae_comp_of_map_ac'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_comp_of_map_ac

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D.integral_reparam_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_reparam_eq

/-- Non-vacuity of the a.c. lemma: the doubling map on `ℝ³`. -/
example : ((volume : Measure E3).restrict univ).map (fun x => (2 : ℝ) • x) ≪ volume :=
  map_restrict_absolutelyContinuous volume MeasurableSet.univ (measurable_const_smul 2)
    (f' := fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ E3)
    (fun x _ => ((hasFDerivAt_id x).const_smul (2 : ℝ)).hasFDerivWithinAt)
    (fun x _ y _ h => by simpa using h)
    (fun x _ => by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_smul, LinearMap.det_smul]
      simp)

/-- The direction `e₀`. -/
noncomputable def e0 : E3 := EuclideanSpace.single 0 1

theorem norm_smul_e0 (t : ℝ) : ‖t • e0‖ = |t| := by
  simp [e0, norm_smul]

/-- Non-vacuity of the reparametrisation lemma: the line `t ↦ t e₀` through the unit ball,
weight `1` on the ball, window `[-1, 1]`, `α = 1`, `c = 0`. -/
example (g : E3 → Sym6) :
    ∫ t : ℝ, (ball (0 : E3) 1).indicator (fun _ => (1 : ℂ)) (t • e0) *
        ⟪symPair e0, g (t • e0)⟫_ℂ =
      ((1 : ℝ) : ℂ) * ∫ τ in Icc ((1 : ℝ) * (-1) + 0) ((1 : ℝ) * 1 + 0),
        (ball (0 : E3) 1).indicator (fun _ => (1 : ℂ)) (τ • e0) *
          ⟪symPair e0, g (τ • e0)⟫_ℂ := by
  refine integral_reparam_eq (u := fun τ => τ • e0) (v := fun _ => e0) (cv := fun _ => e0)
    (cγ := fun t => t • e0) (α := 1) (c := 0) (a := -1) (b := 1) one_pos (by norm_num)
    (fun t _ => by simp) fun t ht => ?_
  have h1 : 1 < |t| := by
    rcases not_and_or.1 (show ¬(-1 ≤ t ∧ t ≤ 1) from ht) with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have : t • e0 ∉ ball (0 : E3) 1 := by
    rw [mem_ball_zero_iff, norm_smul_e0]; linarith
  simp [Set.indicator_of_notMem this]

/-- The weight in the example is not identically zero on the window. -/
example : (ball (0 : E3) 1).indicator (fun _ => (1 : ℂ)) ((0 : ℝ) • e0) = 1 := by
  simp

/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D.ae_exists_speed' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_exists_speed

/-- Non-vacuity of `ae_exists_speed`: `s ≠ 1` holds for a.e. `(y, s)` with `s ∈ (1/2, 2)`, so
a.e. `y` has a speed `s ∈ (1/2, 2)` other than `1`. -/
example : ∀ᵐ y : ℝ ∂volume, ∃ s ∈ Ioo (1 / 2 : ℝ) 2, (y, s).2 ≠ 1 := by
  refine ae_exists_speed (μ := (volume : Measure ℝ)) (S := Ioo (1 / 2 : ℝ) 2)
    (P := fun q : ℝ × ℝ => q.2 ≠ 1) measurableSet_Ioo
    (by rw [Real.volume_Ioo]; norm_num) ?_
  have h : (volume.restrict (Ioo (1 / 2 : ℝ) 2)) {(1 : ℝ)} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null inter_subset_left Real.volume_singleton
  have hm : MeasurableSet {q : ℝ × ℝ | q.2 ≠ 1} :=
    (measurableSet_singleton (1 : ℝ)).compl.preimage measurable_snd
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hm).2 (Filter.Eventually.of_forall fun _ => ?_)
  rw [ae_iff]; simp


/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D.ae_ae_not_mem_of_map_ac' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_ae_not_mem_of_map_ac

/-- Non-vacuity of the miss lemma: one launch (`ν = δ₀`), chord `t ↦ t` on `S = (1/2, 2)`, and the
null point `N = {1}`: a.e. time misses it. -/
example : ∀ᵐ m ∂(Measure.dirac (0 : ℝ)), ∀ᵐ t ∂(volume.restrict (Ioo (1 / 2 : ℝ) 2)),
    (m, t).2 ∉ ({1} : Set ℝ) := by
  refine ae_ae_not_mem_of_map_ac (μ := (volume : Measure ℝ)) measurable_snd ?_ (by simp)
  rw [Measure.map_snd_prod]
  simpa using (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)


/--
info: 'MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D.integral_indicator_swap' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_indicator_swap

/-- Non-vacuity of the weight swap: `h = 1_[0,1]` vanishes where `t` is in `[0,2]` but not
`[0,1]`, so the two weights give the same integral. -/
example : ∫ t : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t •
      (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t =
    ∫ t : ℝ, (Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) t •
      (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t := by
  refine integral_indicator_swap (γ := id) (Filter.Eventually.of_forall fun t ht => ?_)
  rcases ht with ⟨h1, h1'⟩ | ⟨_, h2⟩
  · exact absurd (Icc_subset_Icc le_rfl one_le_two h1) h1'
  · exact Set.indicator_of_notMem h2 _

end MathlibExtTest.ChordLaunchTransfer3D
