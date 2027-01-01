/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurveTransformL2F3D

/-!
# `bfCLM_hI` with a `χ`-guarded premise

`CurveTransformL2F3D.bfCLM_hI` asks `B_F(dsF v) = 0` at EVERY launch `(z, λ, θ)`. The repaired
true family (c′) is a geodesic only for `λ ∈ supp χ`, so the data give `B_F = 0` only where
`χ(λ) ≠ 0`. That is enough: `bfCLM` lands in `L²(curveMeasure)`, whose density
`χ(λ)² 1_{(0,2π]}(θ) dens_r(z)` vanishes where `χ(λ) = 0`. `bfCLM_hI_of_chi` is `bfCLM_hI` with
the premise `χ(λ) ≠ 0 → B_F(dsF v)(z, λ, θ) = 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.CurveTransformChiGuard3D

open ScatTensorDefs3D TrueKernelFlow3D CurveTransformL2F3D

variable {ch : ScatChart} {fam : FlowCurveFamily ch} {F r : ℝ} (hb : TransformBounds fam F r)

/-- The curve-data weight vanishes where `χ(λ) = 0`. -/
theorem curveWeight_eq_zero_of_chi {m : E3 × ℝ × ℝ} (h : fam.χ m.2.1 = 0) :
    curveWeight fam.toCurveFamily r m = 0 := by
  simp [curveWeight, h]

/-- **`bfCLM_hI` with the premise guarded by `χ(λ) ≠ 0`.** -/
theorem bfCLM_hI_of_chi (v : E3 → Vec3C) (hv : ch.IsTestField v) (f : ch.L2F r)
    (hf : (f : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F v)
    (h0 : ∀ z lam θ, fam.χ lam ≠ 0 → fam.BF F (ch.dsF F v) z lam θ = 0) : bfCLM hb f = 0 := by
  have h := bfCLM_ae_eq hb (measurable_dsF F hv) hf
  have hz : (fun m : E3 × ℝ × ℝ => fam.BF F (ch.dsF F v) m.1 m.2.1 m.2.2)
      =ᵐ[curveMeasure fam.toCurveFamily r] 0 := by
    rw [Filter.EventuallyEq, curveMeasure,
      ae_withDensity_iff (measurable_curveWeight _ r hb.measurable_χ)]
    refine Filter.Eventually.of_forall fun m hm => h0 _ _ _ fun hχ => hm ?_
    exact curveWeight_eq_zero_of_chi hχ
  exact (Lp.eq_zero_iff_ae_eq_zero).2 (h.trans hz)

end MathlibExt.Analysis.Scattering.CurveTransformChiGuard3D
