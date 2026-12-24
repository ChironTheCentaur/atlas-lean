/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanThm53Uncond3D
public import MathlibExt.Analysis.Scattering.HabermanTestDensity3D
public import MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
public import MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D

/-!
# AH93: Haberman `W^{1,3}` Calderón in 3D, current best wiring (CONDITIONAL)

Joins Haberman's Theorem 5.3 (`habermanGoodFrames_of_memLp_three`, AH81) with the density step
(`HabermanTestDensity3D`) and the Brown/CGO split (`HabermanBrownCGO3D`). The only named
hypotheses left are:

* `HabermanBrownCGO3D.HabermanCGOSolutions a₁ a₂` (the CGO solutions, Haberman §4–6);
* `EqualData → HabermanBrownCGO3D.HabermanBrownIdentityR a₁ a₂` (Brown's identity from the data).

`haberman_w13_calderon_3D_of_cgo_brown_X_conditional` takes the forms agreed by the CGO and Brown
threads (#1112): `HabermanBrownWronskian3D.HabermanCGOSolutionsX` and
`EqualData → HabermanBrownWronskian3D.HabermanBrownIdentityX` (solution pairs whose cross products
`v₂ a₁`, `v₁ a₂` are in `L²_loc`).

Everything else is a regularity hypothesis on `γ_i` (through `f_i = ½ log γ_i`, `a_i = ∇f_i`) and on
the Alessandrini test `w = G h` (`G = g₁g₂`, `h = log g₁ - log g₂`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.HabermanW13Final3D

open MeasureTheory
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **AH93 capstone (CONDITIONAL on the CGO solutions and Brown's identity only).** -/
theorem haberman_w13_calderon_3D_of_cgo_brown_conditional {EqualData : Prop}
    (hdata : EqualData) {γ₁ γ₂ f₁ f₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x)) (hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x))
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : WeakGradZeroR3.HasWeakGrad f₁ a₁) (hw₂ : WeakGradZeroR3.HasWeakGrad f₂ a₂)
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (hm₁ : Measurable a₁) (hm₂ : Measurable a₂)
    (ha₁3 : MemLp a₁ 3) (ha₂3 : MemLp a₂ 3) {R : ℝ}
    (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0)
    (hGpos : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (hwi : Integrable (fun x => G x * h x) volume) {M : ℝ} (hM : ∀ x, |G x * h x| ≤ M)
    (hwc : HasCompactSupport fun x => G x * h x)
    (hdw : MemLp (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) 2 volume)
    (hwg : WeakGradZeroR3.HasWeakGrad (fun x => G x * h x)
      (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))))
    (hS : HabermanBrownCGO3D.HabermanCGOSolutions a₁ a₂)
    (hBrown : EqualData → HabermanBrownCGO3D.HabermanBrownIdentityR a₁ a₂) :
    γ₁ =ᵐ[volume] γ₂ :=
  HabermanTestDensity3D.haberman_w13_calderon_3D_of_brown_weakGrad_conditional hdata hγ₁ hγ₂
    hf₁ hf₂ hw₁ hw₂ ha₁ ha₁' ha₂ ha₂' hGpos hi₁ hi₂ hwi hM hwc hdw hwg
    (habermanGoodFrames_of_memLp_three hm₁ hm₂ ha₁3 ha₂3 hR₁ hR₂) hS hBrown

/-- **AH93 capstone, #1112 interface (CONDITIONAL on `HabermanCGOSolutionsX` and
`EqualData → HabermanBrownIdentityX` only).** This is the form the final wiring consumes:
the CGO thread proves `HabermanCGOSolutionsX a₁ a₂`, the Brown thread proves
`HasEqualWeakH1MeasurableAnisoDtN … → HabermanBrownIdentityX a₁ a₂`. -/
theorem haberman_w13_calderon_3D_of_cgo_brown_X_conditional {EqualData : Prop}
    (hdata : EqualData) {γ₁ γ₂ f₁ f₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x)) (hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x))
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : WeakGradZeroR3.HasWeakGrad f₁ a₁) (hw₂ : WeakGradZeroR3.HasWeakGrad f₂ a₂)
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (hm₁ : Measurable a₁) (hm₂ : Measurable a₂)
    (ha₁3 : MemLp a₁ 3) (ha₂3 : MemLp a₂ 3) {R : ℝ}
    (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0)
    (hGpos : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (hwi : Integrable (fun x => G x * h x) volume) {M : ℝ} (hM : ∀ x, |G x * h x| ≤ M)
    (hwc : HasCompactSupport fun x => G x * h x)
    (hdw : MemLp (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) 2 volume)
    (hwg : WeakGradZeroR3.HasWeakGrad (fun x => G x * h x)
      (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))))
    (hS : HabermanBrownWronskian3D.HabermanCGOSolutionsX a₁ a₂)
    (hBrown : EqualData → HabermanBrownWronskian3D.HabermanBrownIdentityX a₁ a₂) :
    γ₁ =ᵐ[volume] γ₂ :=
  haberman_w13_calderon_3D_of_memLp_three_conditional hdata hγ₁ hγ₂ hf₁ hf₂ hw₁ hw₂
    ha₁ ha₁' ha₂ ha₂' hm₁ hm₂ ha₁3 ha₂3 hR₁ hR₂ hGpos hi₁ hi₂
    (fun d => HabermanBrownWronskian3D.habermanCGOModel_of_brownX hS (hBrown d))
    (habermanAlessandriniBridge_of_density ha₁ ha₁' ha₂ ha₂'
      (HabermanTestDensity3D.habermanTestDensity_of_weakGrad
        ((memLp_two_iff_integrable_sq_norm ha₁.aestronglyMeasurable).2 ha₁')
        ((memLp_two_iff_integrable_sq_norm ha₂.aestronglyMeasurable).2 ha₂') hwi hM hwc hdw hwg))

open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D in
/-- **AH93 capstone from the conductivities themselves (CONDITIONAL on the CGO solutions and
Brown's identity only).** Every regularity hypothesis on `f_i = ½ log γ_i`, `a_i` and the
log-ratio test `w = G h` is derived from `γ_i ∈ W^{1,3}`, `c_i ≤ γ_i ≤ C_i`, `γ_i = 1` off a ball
(`HabermanLogRatioTest3D.habermanLogRatioTest_of_W13`). -/
theorem haberman_w13_calderon_3D_of_cgo_brown_X_of_W13 {EqualData : Prop}
    (hdata : EqualData) {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}
    (hγ₁ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R) (hγ₂ : HabConductivityW13 γ₂ dγ₂ c₂ C₂ R)
    (hS : HabermanBrownWronskian3D.HabermanCGOSolutionsX (habA γ₁ dγ₁) (habA γ₂ dγ₂))
    (hBrown : EqualData →
      HabermanBrownWronskian3D.HabermanBrownIdentityX (habA γ₁ dγ₁) (habA γ₂ dγ₂)) :
    γ₁ =ᵐ[volume] γ₂ := by
  have T := habermanLogRatioTest_of_W13 hγ₁ hγ₂
  obtain ⟨M, hM⟩ := T.hM
  exact haberman_w13_calderon_3D_of_cgo_brown_X_conditional hdata T.hγ₁ T.hγ₂ T.hf₁ T.hf₂
    T.hw₁ T.hw₂ T.ha₁ T.ha₁' T.ha₂ T.ha₂' T.hm₁ T.hm₂ T.ha₁3 T.ha₂3 T.hR₁ T.hR₂ T.hGpos T.hi₁
    T.hi₂ T.hwi hM T.hwc T.hdw T.hwg hS hBrown

end MathlibExt.Analysis.Scattering.HabermanW13Final3D
