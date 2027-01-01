/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.TruncatedSpray3D
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for `UnitFamFlow3D` and `TruncatedSpray3D` (unitFam steps 2-4)

Axiom guards on every headline, and non-vacuity on flat space `ℝ³` (`G = ⟪·,·⟫`, `Γ = 0`): the
spray data exist, the band contains the unit launch `(0, e₀)`, and the flow there is the straight
line `t ↦ t e₀` (from `geodesic_of_mem_band` and uniqueness).
-/

namespace MathlibExtTest.TruncatedSpray3D

open MeasureTheory Set Metric
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.UnitFamFlow3D
open MathlibExt.Analysis.Scattering.TruncatedSpray3D

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamFlow3D.isGlobalFlow_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGlobalFlow_flow

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamFlow3D.IsGlobalFlow.dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsGlobalFlow.dist_le

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamFlow3D.IsGlobalFlow.measurable_uncurry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsGlobalFlow.measurable_uncurry

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamFlow3D.measure_image_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measure_image_le

/--
info: 'MathlibExt.Analysis.Scattering.UnitFamFlow3D.map_fst_flow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_fst_flow_le

/--
info: 'MathlibExt.Analysis.Scattering.TruncatedSpray3D.SprayData.energy_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SprayData.energy_const

/--
info: 'MathlibExt.Analysis.Scattering.TruncatedSpray3D.SprayData.geodesic_of_mem_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SprayData.geodesic_of_mem_band

/--
info: 'MathlibExt.Analysis.Scattering.TruncatedSpray3D.SprayData.density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SprayData.density

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Flat spray data** on `ℝ³`. -/
noncomputable def flat : SprayData E3 where
  G := fun _ => innerSL ℝ
  Γ := fun _ => 0
  ρ := cutBump
  R := 0
  cG := 1
  contDiff_G := contDiff_const
  contDiff_Γ := contDiff_const
  contDiff_ρ := cutBump.contDiff
  symm _ u w := real_inner_comm w u
  cG_pos := one_pos
  cG_le_one := le_rfl
  coercive _ v := by
    change 1 * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_sq]
  rest_G _ _ _ _ := rfl
  rest_Γ _ _ := rfl
  koszul _ v := by simp
  ρ_one _ hs := cutBump_one hs
  ρ_zero _ hs := cutBump_zero hs

noncomputable def e0 : E3 := EuclideanSpace.single 0 1

lemma e0_mem_band : ((0 : E3), e0) ∈ flat.band := by
  change ⟪e0, e0⟫_ℝ ∈ Icc (1 / 4 : ℝ) 4
  rw [real_inner_self_eq_norm_sq]
  simp [e0]; norm_num

/-- **Non-vacuity**: on flat space the flow from the unit launch `(0, e₀)` is the straight line. -/
theorem flat_line (t : ℝ) : flat.sflow t ((0 : E3), e0) = (t • e0, e0) := by
  have hg := flat.geodesic_of_mem_band e0_mem_band
  -- the velocity is constant, then the position is affine
  have hv : ∀ t, (flat.sflow t ((0 : E3), e0)).2 = e0 := fun t => by
    have := is_const_of_deriv_eq_zero (f := fun s => (flat.sflow s ((0 : E3), e0)).2)
      (fun s => (hg s).2.differentiableAt) (fun s => by
        rw [(hg s).2.deriv]; simp [flat]) t 0
    rw [this, flat.isGlobalFlow_sflow.zero]
  have hx : ∀ t, (flat.sflow t ((0 : E3), e0)).1 = t • e0 := fun t => by
    have h1 : ∀ s, HasDerivAt (fun s => (flat.sflow s ((0 : E3), e0)).1 - s • e0) 0 s := fun s => by
      convert ((hg s).1).sub ((hasDerivAt_id s).smul_const e0) using 1
      · rfl
      · rw [hv s, one_smul, sub_self]
    have := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
    simp only [zero_smul, sub_zero, flat.isGlobalFlow_sflow.zero] at this
    exact sub_eq_zero.1 this
  exact Prod.ext (hx t) (hv t)

/-- Non-vacuity of the density: the flat band's launch measure is nonzero. -/
example : ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ t, |t| ≤ 1 →
    ((volume.prod volume).restrict flat.band).map (fun p => (flat.sflow t p).1) ≤
      C • (volume : Measure E3) :=
  flat.density volume 1

end MathlibExtTest.TruncatedSpray3D
