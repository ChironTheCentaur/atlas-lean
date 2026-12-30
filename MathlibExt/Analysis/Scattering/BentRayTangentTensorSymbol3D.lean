/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D

/-!
# The bent-ray (tangent) 2-tensor symbol: the plain penalty fails at `ξ = 0` (BR-10f T1)

#1572 (`LaunchCutoffTensorSymbolEllipticity3D`) studies a CHORD model. The true frozen
bent-ray tensor symbol contracts `H` with the ray's TANGENTS at its two ends. The ray
`τ ↦ (τ A e_θ, l τ + α(θ) τ²)` (#1545's `bentCurve`) has tangent `(A e_θ, l + 2 α τ)`
(`hasDerivAt_bentCurve`); in #1545's variables `s = l + α t` the tangents at `τ = 0` and `τ = t`
are `D₋ = (A e_θ, s - α t)` and `D₊ = (A e_θ, s + α t)`, and the symbol is
`Q_tan(ξ, H) = ∫ bpWeight α ψ e^{2πi t ⟨D_A, ξ⟩} ⟨H D₋, D₋⟩ ⟨H D₊, D₊⟩` (`tangentBpSymbol`).

## Main results
* `hasDerivAt_bentCurve`: the tangents above are the derivatives of #1545's ray.
* `tangentBpSymbol_zero_shear`: for every bending `α`, frame `A` and cut-off `ψ` (no regularity),
  `Q_tan(0, e₁ ⊗ e₃ + e₃ ⊗ e₁) = 0`.
* `not_tangent_lower`: hence the BR-10f inequality posed for the tangent symbol,
  `c / √(1 + ‖ξ‖²) · ‖H‖²_F ≤ Re Q_tan(ξ, H) + ‖H ξ‖² / (1 + ‖ξ‖²)^{3/2}`, holds for NO `c > 0`.

## Proof
With `l∓ = s ∓ α t` the weight is `ψ(l₋) e^{-(l₋² + l₊²)/(4α)}`. The map
`(θ, s, t) ↦ (θ, -α t, -s/α)` keeps `l₋`, sends `l₊ ↦ -l₊`, preserves `paramMeasure`
(`measurePreserving_reflectPlus`) and is an involution. At `ξ = 0` the phase is `1`, and for
`H₀ = e₁ ⊗ e₃ + e₃ ⊗ e₁` the factor `⟨H₀ D₊, D₊⟩ = 2 (A e_θ)₁ l₊` is odd, so the integral is minus
itself.

## Scope
* Only the failure of the plain penalty is proved. The repair suggested by Stefanov–Uhlmann–Vasy
  (J. Anal. Math. 136 (2018), arXiv:1410.5145, §3: the gauge term conjugated by `e^{-z x}`, i.e.
  `ξ` shifted by `i z` in the normal direction) is supported by floating-point quadrature only
  and is NOT proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D

open MeasureTheory Real Set Filter Topology
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

/-! ## The tangents of the bent ray -/

/-- The tangent of #1545's ray `τ ↦ (τ A e_θ, l τ + α(θ) τ²)` at `τ` is `(A e_θ, l + 2 α(θ) τ)`. -/
theorem hasDerivAt_bentCurve (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (θ l τ : ℝ) :
    HasDerivAt (fun r => bentCurve α A (θ, l, r)) (anisoDir A θ (l + 2 * α θ * τ)) τ := by
  set u : E3 := anisoDir A θ l
  set v : E3 := !₂[0, 0, α θ]
  have hf : (fun r => bentCurve α A (θ, l, r)) = fun r => r • u + (r ^ 2) • v := by
    funext r; ext i; fin_cases i <;> simp [bentCurve, u, v, anisoDir]
    ring
  have hd := ((hasDerivAt_id τ).smul_const u).add ((hasDerivAt_pow 2 τ).smul_const v)
  rw [hf]
  convert hd using 1
  · rfl
  apply PiLp.ext; intro i
  fin_cases i <;> simp [u, v, anisoDir]
  ring

/-! ## The tangent symbol -/

/-- `⟨H D₋, D₋⟩ ⟨H D₊, D₊⟩` with `D∓ = (A e_θ, s ∓ α(θ) t)`, the tangents at the two ends. -/
def tangentFactor (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  bil H (anisoDir A p.1 (p.2.1 - α p.1 * p.2.2)) (anisoDir A p.1 (p.2.1 - α p.1 * p.2.2)) *
    bil H (anisoDir A p.1 (p.2.1 + α p.1 * p.2.2)) (anisoDir A p.1 (p.2.1 + α p.1 * p.2.2))

/-- **The frozen bent-ray (tangent) 2-tensor symbol with the launch-slope cut-off.** -/
def tangentBpSymbol (α ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : ℂ :=
  ∫ p, (bpWeight α ψ p : ℂ) * genPhase (anisoDir A) ξ p * (tangentFactor α A H p : ℂ)
    ∂paramMeasure

/-! ## The reflection `l₊ ↦ -l₊` -/

/-- `(θ, s, t) ↦ (θ, -α t, -s/α)`: keeps `l₋ = s - α t`, negates `l₊ = s + α t`. -/
def reflectPlus (α : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, -(α p.1 * p.2.2), -(p.2.1 / α p.1))

theorem measurePreserving_fiber {a : ℝ} (ha : a ≠ 0) :
    MeasurePreserving (fun q : ℝ × ℝ => (-(a * q.2), -(q.1 / a)))
      (volume.prod volume) (volume.prod volume) := by
  have hm1 : Measurable fun x : ℝ => -(a * x) := by fun_prop
  have hm2 : Measurable fun x : ℝ => -(x / a) := by fun_prop
  have h1 : Measure.map (fun x : ℝ => -(a * x)) volume = ENNReal.ofReal |a⁻¹| • volume := by
    have : (fun x : ℝ => -(a * x)) = fun x => (-a) * x := by ext x; ring
    rw [this, Real.map_volume_mul_left (neg_ne_zero.2 ha), inv_neg, abs_neg]
  have h2 : Measure.map (fun x : ℝ => -(x / a)) volume = ENNReal.ofReal |a| • volume := by
    have : (fun x : ℝ => -(x / a)) = fun x => (-a⁻¹) * x := by ext x; field_simp
    rw [this, Real.map_volume_mul_left (neg_ne_zero.2 (inv_ne_zero ha)), inv_neg, inv_inv,
      abs_neg]
  have hP : MeasurePreserving (Prod.map (fun x : ℝ => -(a * x)) (fun x : ℝ => -(x / a)))
      (volume.prod volume) (volume.prod volume) := by
    refine ⟨hm1.prodMap hm2, ?_⟩
    rw [← Measure.map_prod_map _ _ hm1 hm2, h1, h2, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
      inv_mul_cancel₀ ha, abs_one, ENNReal.ofReal_one, one_smul]
  exact hP.comp Measure.measurePreserving_swap

theorem measurePreserving_reflectPlus {α : ℝ → ℝ} (hα : Continuous α) (hne : ∀ θ, α θ ≠ 0) :
    MeasurePreserving (reflectPlus α) paramMeasure paramMeasure := by
  have hdiv : Measurable fun p : ℝ × ℝ × ℝ => -(p.2.1 / α p.1) := by
    have := hα.measurable; fun_prop
  exact (MeasurePreserving.id _).skew_product
    (g := fun θ (q : ℝ × ℝ) => (-(α θ * q.2), -(q.1 / α θ)))
    (by have := hα.measurable; fun_prop)
    (Eventually.of_forall fun θ => (measurePreserving_fiber (hne θ)).map_eq)

theorem reflectPlus_reflectPlus {α : ℝ → ℝ} (hne : ∀ θ, α θ ≠ 0) (p : ℝ × ℝ × ℝ) :
    reflectPlus α (reflectPlus α p) = p := by
  obtain ⟨θ, s, t⟩ := p
  have := hne θ
  simp only [reflectPlus, Prod.mk.injEq, true_and]
  constructor <;> field_simp

/-- `reflectPlus` as a measurable equivalence (it is an involution). -/
def reflectPlusEquiv {α : ℝ → ℝ} (hα : Continuous α) (hne : ∀ θ, α θ ≠ 0) :
    ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ where
  toFun := reflectPlus α
  invFun := reflectPlus α
  left_inv := reflectPlus_reflectPlus hne
  right_inv := reflectPlus_reflectPlus hne
  measurable_toFun := (measurePreserving_reflectPlus hα hne).measurable
  measurable_invFun := (measurePreserving_reflectPlus hα hne).measurable

/-! ## The counterexample at `ξ = 0` -/

/-- `e₁ ⊗ e₃ + e₃ ⊗ e₁`. -/
def shearH : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]

theorem bil_shearH (u : E3) : bil shearH u u = 2 * u 0 * u 2 := by
  simp [bil, shearH, Fin.sum_univ_three]; ring

theorem frob_shearH : frob shearH = 2 := by
  simp [frob, shearH, Fin.sum_univ_three]; norm_num

theorem mulVecSq_shearH_zero : mulVecSq shearH 0 = 0 := by
  simp [mulVecSq]

theorem bpWeight_reflectPlus {α : ℝ → ℝ} (hne : ∀ θ, α θ ≠ 0) (ψ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    bpWeight α ψ (reflectPlus α p) = bpWeight α ψ p := by
  obtain ⟨θ, s, t⟩ := p
  have h := hne θ
  simp only [bpWeight, reflectPlus]
  congr 2
  · field_simp; ring
  · field_simp; ring

theorem tangentFactor_shearH_reflectPlus {α : ℝ → ℝ} (hne : ∀ θ, α θ ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ × ℝ) :
    tangentFactor α A shearH (reflectPlus α p) = -tangentFactor α A shearH p := by
  obtain ⟨θ, s, t⟩ := p
  have h := hne θ
  have e1 : -(α θ * t) - α θ * -(s / α θ) = s - α θ * t := by field_simp; ring
  have e2 : -(α θ * t) + α θ * -(s / α θ) = -(s + α θ * t) := by field_simp; ring
  simp only [tangentFactor, reflectPlus, e1, e2, bil_shearH, anisoDir]
  simp; ring

theorem genPhase_zero (D : ℝ → ℝ → E3) (p : ℝ × ℝ × ℝ) : genPhase D 0 p = 1 := by
  simp [genPhase]

/-- **At `ξ = 0` the tangent form vanishes on `e₁ ⊗ e₃ + e₃ ⊗ e₁`**, for every bending, frame and
cut-off. -/
theorem tangentBpSymbol_zero_shear {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : tangentBpSymbol α ψ A 0 shearH = 0 := by
  have hne : ∀ θ, α θ ≠ 0 := fun θ => (hα.pos' θ).ne'
  set F : ℝ × ℝ × ℝ → ℂ := fun p =>
    (bpWeight α ψ p : ℂ) * genPhase (anisoDir A) 0 p * (tangentFactor α A shearH p : ℂ) with hF
  have hm := measurePreserving_reflectPlus hα.cont hne
  have hm' : MeasurePreserving (reflectPlusEquiv hα.cont hne) paramMeasure paramMeasure := hm
  have key := hm'.integral_comp' F
  have hneg : ∀ p, F (reflectPlus α p) = -F p := by
    intro p
    simp only [hF, genPhase_zero, bpWeight_reflectPlus hne, tangentFactor_shearH_reflectPlus hne,
      Complex.ofReal_neg]
    ring
  have h2 : ∫ p, F p ∂paramMeasure = -∫ p, F p ∂paramMeasure := by
    rw [← integral_neg, ← key]
    exact integral_congr_ae (Eventually.of_forall fun p => hneg p)
  have : ∫ p, F p ∂paramMeasure = 0 := by linear_combination h2 / 2
  exact this

/-- **The plain-penalty inequality fails for the tangent symbol**: no `c > 0` gives
`c / √(1 + ‖ξ‖²) · ‖H‖²_F ≤ Re Q_tan(ξ, H) + ‖H ξ‖² / ((1 + ‖ξ‖²) √(1 + ‖ξ‖²))` for all `ξ`
and symmetric `H`, whatever the bending, frame and cut-off. -/
theorem not_tangent_lower {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (ψ : ℝ → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ ∃ c > 0, ∀ (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ), H.IsSymm →
      c / √(1 + ‖ξ‖ ^ 2) * frob H ≤ (tangentBpSymbol α ψ A ξ H).re +
        mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  rintro ⟨c, hc, h⟩
  have hs : shearH.IsSymm := by
    rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have := h 0 shearH hs
  rw [tangentBpSymbol_zero_shear hα, mulVecSq_shearH_zero, frob_shearH] at this
  simp at this
  linarith

end MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D
