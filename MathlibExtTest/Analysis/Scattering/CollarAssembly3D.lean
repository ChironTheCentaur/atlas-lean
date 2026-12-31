/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarAssembly3D

/-! Axiom guards for `CollarAssembly3D`, and interface checks: the witness chart's closure
statement is inhabited at a concrete field (the zero field), and `test_closure` accepts the
constant zero sequence on any `KornOn` set. -/

open MathlibExt.Analysis.Scattering.CollarAssembly3D
open MeasureTheory Filter Topology MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.differentiable_coord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms differentiable_coord

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.frameD_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frameD_sub

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.dsF_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsF_sub

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.setLIntegral_measureF_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setLIntegral_measureF_eq

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.sq_norm_le_frob'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sq_norm_le_frob

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.enorm_sq_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms enorm_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.eLpNorm_sq_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.continuous_frob'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_frob

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.eLpNorm_frameD_sq_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_frameD_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.memLp_restrict'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_restrict

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.eLpNorm_frameD_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_frameD_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.korn_closure_li'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms korn_closure_li

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.test_closure'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test_closure

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.killed_closure_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms killed_closure_zero

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.volume_restrict_ac'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms volume_restrict_ac

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.collar_killed_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collar_killed_zero

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.exists_test_approx_in'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_test_approx_in

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.eLpNorm_le_of_bound''
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_le_of_bound'

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.exists_test_seq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_test_seq

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.c1_closure'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c1_closure

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.kornOn_polar_box'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kornOn_polar_box

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.kornOn_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kornOn_witness

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.witness_c1_closure'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_c1_closure

/-- Interface check: the constant zero sequence meets every hypothesis of `test_closure`
on any compact `S ⊆ region` with Korn. -/
example (ch : ScatChart) (F r A B : ℝ) {S U : Set E3} (hSc : IsCompact S) (hSr : S ⊆ ch.region)
    (hK : KornOn ch F r S A B) (hU : IsOpen U) (hUS : U ⊆ S)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContinuousOn (fun z => θ z i) U) :
    ∃ Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ,
      (∀ j, MathlibExt.Analysis.Scattering.KillingWeakRegularity3D.HasWeakGradOn
        (fun _ : E3 => (0 : ℂ)) (Dv₀ j) U) ∧
      ∀ᵐ z ∂volume.restrict U, MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D.wdsF ch F
        (fun _ => 0) Dv₀ z = 0 := by
  have hD : ch.dsF F (fun _ : E3 => (0 : Vec3C)) = fun _ => 0 := by
    funext z
    exact ch.dsF_eq_zero_of_notMem F (by simp)
  obtain ⟨Dv₀, h1, -, -, h4⟩ := test_closure (r := r) hSc hSr hK hU hUS hθ hθc
    (v := fun _ _ => 0) (fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩)
    (fun _ => by simp) (v₀ := fun _ => 0) aestronglyMeasurable_const
    (g := fun _ => 0) aestronglyMeasurable_const (by simp) (by simp [hD])
  exact ⟨Dv₀, h1, h4⟩

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.collar_killed_zero_loc'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collar_killed_zero_loc

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.toSym6_symD_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toSym6_symD_sub

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.exists_bound_commutator'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_commutator

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.collar_killed_zero_of_graph_limit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collar_killed_zero_of_graph_limit

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.eventually_hsmall'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_hsmall

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.witness_hsmall'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_hsmall


/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.kornOn_of_partition'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kornOn_of_partition

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.kornOn_polar_partition'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kornOn_polar_partition

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.kornOn_witness_partition'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kornOn_witness_partition

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.polar_collar_killed_zero_of_graph_limit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_collar_killed_zero_of_graph_limit

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.xw_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xw_eq

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.small_hbig'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms small_hbig

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.small_hbig''
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms small_hbig'

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.isCompact_smallS'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_smallS

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.smallS_subset_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smallS_subset_region

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.bigBox_subset_smallO'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bigBox_subset_smallO

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.isPreconnected_smallO'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPreconnected_smallO

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.exists_small_cutoff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.witness_step4_instance'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_step4_instance

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.witness_step4_zero_data'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_step4_zero_data

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.bumpField_isTestField'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bumpField_isTestField

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.witness_step4_nonzero_data'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_step4_nonzero_data

/--
info: 'MathlibExt.Analysis.Scattering.CollarAssembly3D.witness_step4_needs_kill'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_step4_needs_kill
