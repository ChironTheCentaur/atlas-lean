/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurveTransformL2F3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurveTransformL2F3D`
-/

namespace MathlibExtTest.Analysis.Scattering.CurveTransformL2F3D

open MeasureTheory MathlibExt.Analysis.Scattering
open ScatTensorDefs3D CurveTransformL2F3D

/-- On the slab model the ray transform is a continuous linear map on `L2F 2` for every `F`. -/
example (F : ℝ) : Nonempty (slabChart.L2F 2 →L[ℂ]
    Lp ℂ 2 (curveMeasure slabFlowFamily.toCurveFamily 2)) :=
  (nonempty_transformBounds_slab F).map bfCLM

/-! Axiom guards. -/

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.lintegral_babs_sq_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lintegral_babs_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.BFform_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BFform_le

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.bfCLM' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bfCLM

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.norm_bfCLM_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_bfCLM_le

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.bfCLM_ae_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bfCLM_ae_eq

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.bfCLM_hI' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bfCLM_hI

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.measurable_dsF' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measurable_dsF

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.nonempty_transformBounds_slab' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nonempty_transformBounds_slab

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.curveMeasure_slab_ne_zero' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms curveMeasure_slab_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.CurveTransformL2F3D.slab_curveWeight_ne_zero' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slab_curveWeight_ne_zero

end MathlibExtTest.Analysis.Scattering.CurveTransformL2F3D
