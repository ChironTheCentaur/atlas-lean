/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncCoordinates3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BncCoordinates3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open scoped RealInnerProductSpace

/--
info: 'MathlibExt.Analysis.Scattering.BncCoordinates3D.exists_boundaryNormalCoordinates' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundaryNormalCoordinates

/--
info: 'MathlibExt.Analysis.Scattering.BncCoordinates3D.bncMap_pullback_e0' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncMap_pullback_e0

/--
info: 'MathlibExt.Analysis.Scattering.BncCoordinates3D.hasStrictFDerivAt_bncMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasStrictFDerivAt_bncMap

/--
info: 'MathlibExt.Analysis.Scattering.BncCoordinates3D.metric_gauss_lemma_base_uIcc' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metric_gauss_lemma_base_uIcc

/-- The hypotheses are satisfiable: the Euclidean metric at the origin, cut-off radius `1`. -/
example : ∃ e : OpenPartialHomeomorph (Ed 3) (Ed 3), (0 : Ed 3) ∈ e.source ∧
    ∀ x ∈ e.source, ∀ w : Ed 3,
      ⟪flatCometric 3 (bncMap (isCometric_flat 3) one_pos x)
          (fderiv ℝ (bncMap (isCometric_flat 3) one_pos) x e0),
        fderiv ℝ (bncMap (isCometric_flat 3) one_pos) x w⟫ = w 0 := by
  obtain ⟨e, h0, -, hpb, -, -⟩ := exists_boundaryNormalCoordinates (isCometric_flat 3) one_pos
    (g := flatCometric 3) (fun _ => by ext; simp [flatCometric]) (p := 0) (by simp) (by simp)
  exact ⟨e, h0, hpb⟩
