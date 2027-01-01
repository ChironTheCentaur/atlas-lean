/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CurveTransformChiGuard3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurveTransformChiGuard3D`

Axiom guard; the guarded lemma gives the old `bfCLM_hI` (its premise is weaker); non-vacuity on the
slab family of `CurveTransformL2F3D`, where the guard is not empty (`χ = 0` at `λ = 2`) and the
weight is nonzero at a launch (`slab_curveWeight_ne_zero`).
-/

namespace MathlibExtTest.CurveTransformChiGuard3D

open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.CurveTransformChiGuard3D
open MathlibExt.Analysis.Scattering.CurveTransformL2F3D
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/--
info: 'MathlibExt.Analysis.Scattering.CurveTransformChiGuard3D.bfCLM_hI_of_chi'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bfCLM_hI_of_chi

/-- The guarded lemma implies the unguarded one. -/
example {ch : ScatChart} {fam : TrueKernelFlow3D.FlowCurveFamily ch} {F r : ℝ}
    (hb : TransformBounds fam F r) (v : E3 → Vec3C) (hv : ch.IsTestField v) (f : ch.L2F r)
    (hf : (f : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F v)
    (h0 : ∀ z lam θ, fam.BF F (ch.dsF F v) z lam θ = 0) : bfCLM hb f = 0 :=
  bfCLM_hI_of_chi hb v hv f hf fun z lam θ _ => h0 z lam θ

/-- Non-vacuity: the slab family has transform bounds, the guard excludes some `λ`
(`χ(2) = 0`) and the weight is nonzero at a launch. -/
example (F : ℝ) : Nonempty (TransformBounds slabFlowFamily F 2) ∧ slabχ 2 = 0 ∧
    curveWeight slabFlowFamily.toCurveFamily 2
      (EuclideanSpace.single 0 (-3 / 2 : ℝ), 0, 1) ≠ 0 :=
  ⟨nonempty_transformBounds_slab F, by norm_num [slabχ], slab_curveWeight_ne_zero⟩

end MathlibExtTest.CurveTransformChiGuard3D
