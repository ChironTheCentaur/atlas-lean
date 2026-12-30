/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D

/-!
# The bent-ray (tangent) 2-tensor symbol: a sum of squares, and the plain penalty fails (BR-10f T1)

#1572 (`LaunchCutoffTensorSymbolEllipticity3D`) studies a CHORD model. The true frozen
bent-ray tensor symbol contracts `H` with the ray's TANGENTS at its two ends. The ray
`τ ↦ (τ A e_θ, l τ + α(θ) τ²)` (#1545's `bentCurve`) has tangent `(A e_θ, l + 2 α τ)`
(`hasDerivAt_bentCurve`); in #1545's variables `s = l + α t` the tangents at `τ = 0` and `τ = t`
are `D₋ = (A e_θ, s - α t)` and `D₊ = (A e_θ, s + α t)` (Stefanov–Uhlmann–Vasy's factors `S` and
`S + 2α|Y|` in the front-face kernel of `N_z` obtained from their (3.5), the display before (3.9)),
and the symbol is
`Q_tan(ξ, H) = ∫ bpWeight α ψ e^{2πi t ⟨D_A, ξ⟩} ⟨H D₋, D₋⟩ ⟨H D₊, D₊⟩` (`tangentBpSymbol`).

## Main results
* `hasDerivAt_bentCurve`: the tangents above are the derivatives of #1545's ray.
* `tangentBpSymbol_zero_shear`: for every bending `α`, frame `A` and cut-off `ψ` (no regularity),
  `Q_tan(0, e₁ ⊗ e₃ + e₃ ⊗ e₁) = 0`.
* `not_tangent_lower`: hence the BR-10f inequality posed for the tangent symbol,
  `c / √(1 + ‖ξ‖²) · ‖H‖²_F ≤ Re Q_tan(ξ, H) + ‖H ξ‖² / (1 + ‖ξ‖²)^{3/2}`, holds for NO `c > 0`.
* `BendBounds.tangentBpSymbol_one_eq`: with `ψ ≡ 1` (the Gaussian part), the integral is absolutely
  convergent and `Q_tan(ξ, H) = ∫_0^{2π} |G(θ)|² / (2 α(θ)) dθ` with the explicit
  `G(θ) = ∫ e^{-l²/(4α)} e^{2πi (l η(θ)/(2α) + l² ξ₃/(4α))} ⟨H (A e_θ, l), (A e_θ, l)⟩ dl`,
  `η(θ) = ⟨A e_θ, ξ'⟩` (`tanG`); so it is real and `≥ 0` (`tangentBpSymbol_one_re_nonneg`).
* `BendBounds.tanG_eq` (T2): `G` in closed form. With `b = (-1 + 2πi ξ₃)/(4α)`, `c = πi η/α`,
  `m₀ = (π/(-b))^{1/2} e^{-c²/(4b)}`, `m₁ = -c m₀/(2b)` and `m₂ = -(m₀ + c m₁)/(2b)` (the Gaussian
  moments `∫ l^k e^{b l² + c l} dl`, `integral_mom0`, `integral_mom1`, `integral_mom2`),
  `G = p₀ m₀ + p₁ m₁ + p₂ m₂`, where `⟨H (A e_θ, l), (A e_θ, l)⟩ = p₀ + p₁ l + p₂ l²` (`tanL_eq`).

## Proof
With `l∓ = s ∓ α t` the weight is `ψ(l₋) e^{-(l₋² + l₊²)/(4α)}`. The map
`(θ, s, t) ↦ (θ, -α t, -s/α)` keeps `l₋`, sends `l₊ ↦ -l₊`, preserves `paramMeasure`
(`measurePreserving_reflectPlus`) and is an involution. At `ξ = 0` the phase is `1`, and for
`H₀ = e₁ ⊗ e₃ + e₃ ⊗ e₁` the factor `⟨H₀ D₊, D₊⟩ = 2 (A e_θ)₁ l₊` is odd, so the integral is minus
itself.

For the identity: in `(l₋, l₊)` (Jacobian `2α`, `map_fibT`) the phase `t ⟨D_A, ξ⟩` is
`φ(l₊) - φ(l₋)` with `φ(l) = l η/(2α) + l² ξ₃/(4α)`, so the integrand is `conj (g l₋) · g l₊`
(`fiber_integrand_eq`) and the fibre integral factors (`integral_gpair`).

## Scope
* The failure is at LOW frequency (`ξ = 0`, and by continuity near it). Restricting to `|ξ| ≥ R`
  would not repair the statement in the frame used here: in the semiclassical scaling `ξ = 0` is the
  relevant region, which is why Stefanov–Uhlmann–Vasy conjugate by `e^{-z x}` instead.
* Positivity (`≥ 0`) is proved only for `ψ ≡ 1`; a STRICT lower bound is not proved here. Only the
  failure of the plain penalty is proved. The repair suggested by Stefanov–Uhlmann–Vasy
  (J. Anal. Math. 136 (2018), arXiv:1410.5145, §3: the gauge term conjugated by `e^{-z x}`, i.e.
  `ξ` shifted by `i z` in the normal direction) is supported by floating-point quadrature only
  and is NOT proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D

open MeasureTheory Real Set Filter Topology ComplexConjugate
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D
open MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D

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

/-! ## The fibre identity: with `ψ ≡ 1` each `(s, t)` fibre is `|G|² / (2α)` -/

/-- `(s, t) ↦ (l₋, l₊) = (s - a t, s + a t)`. -/
def fibT (a : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ - a • LinearMap.snd ℝ ℝ ℝ).prod
    (LinearMap.fst ℝ ℝ ℝ + a • LinearMap.snd ℝ ℝ ℝ)

theorem fibT_apply (a : ℝ) (q : ℝ × ℝ) : fibT a q = (q.1 - a * q.2, q.1 + a * q.2) := by
  simp [fibT]

theorem det_fibT (a : ℝ) : LinearMap.det (fibT a) = 2 * a := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, fibT_apply, Module.Basis.finTwoProd]
  ring

theorem map_fibT {a : ℝ} (ha : 0 < a) :
    Measure.map (fibT a) ((volume : Measure ℝ).prod volume) =
      ENNReal.ofReal |(2 * a)⁻¹| • ((volume : Measure ℝ).prod volume) := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (ℝ × ℝ)))
    (f := fibT a) (by rw [det_fibT]; positivity)
  rw [det_fibT] at h
  simpa [Measure.volume_eq_prod] using h

/-- `e^{-l²/(4a)} e^{2πi (l η/(2a) + l² ζ/(4a))} L(l)`. -/
def gFun (a η ζ : ℝ) (L : ℝ → ℝ) (l : ℝ) : ℂ :=
  Complex.exp (-(l ^ 2 / (4 * a) : ℝ) +
      2 * π * Complex.I * ((l * η / (2 * a) + l ^ 2 * ζ / (4 * a) : ℝ)))
    * (L l : ℂ)

/-- The pointwise form behind `fiber_eq_sq`. -/
theorem fiber_integrand_eq {a : ℝ} (ha : 0 < a) (η ζ : ℝ) (L : ℝ → ℝ) (q : ℝ × ℝ) :
    (Real.exp (-(q.1 ^ 2 / (2 * a)) - a / 2 * q.2 ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((q.2 * (η + q.1 * ζ) : ℝ))) *
        ((L (q.1 - a * q.2) * L (q.1 + a * q.2) : ℝ) : ℂ) =
      conj (gFun a η ζ L (fibT a q).1) * gFun a η ζ L (fibT a q).2 := by
  rw [fibT_apply]
  simp only [gFun, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  rw [Complex.ofReal_exp]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  calc _ = Complex.exp (((-(q.1 ^ 2 / (2 * a)) - a / 2 * q.2 ^ 2 : ℝ) : ℂ) +
        2 * π * Complex.I * ((q.2 * (η + q.1 * ζ) : ℝ))) *
        ((L (q.1 - a * q.2) : ℂ) * (L (q.1 + a * q.2) : ℂ)) := by
          rw [Complex.exp_add]; push_cast; ring
    _ = _ := by
      rw [show ∀ x y z w : ℂ, Complex.exp x * z * (Complex.exp y * w) =
        Complex.exp (x + y) * (z * w) from fun x y z w => by rw [Complex.exp_add]; ring]
      congr 2
      simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast
      field_simp
      ring

theorem fiber_eq_sq {a : ℝ} (ha : 0 < a) (η ζ : ℝ) {L : ℝ → ℝ} (hL : Continuous L) :
    ∫ q : ℝ × ℝ, (Real.exp (-(q.1 ^ 2 / (2 * a)) - a / 2 * q.2 ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((q.2 * (η + q.1 * ζ) : ℝ))) *
        ((L (q.1 - a * q.2) * L (q.1 + a * q.2) : ℝ) : ℂ) ∂(volume.prod volume) =
      (((2 * a)⁻¹ * Complex.normSq (∫ l, gFun a η ζ L l)) : ℝ) := by
  set Φ : ℝ × ℝ → ℂ := fun x => conj (gFun a η ζ L x.1) * gFun a η ζ L x.2 with hΦ
  have hpt : ∀ q : ℝ × ℝ, (Real.exp (-(q.1 ^ 2 / (2 * a)) - a / 2 * q.2 ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((q.2 * (η + q.1 * ζ) : ℝ))) *
        ((L (q.1 - a * q.2) * L (q.1 + a * q.2) : ℝ) : ℂ) = Φ (fibT a q) :=
    fiber_integrand_eq ha η ζ L
  have hT : Continuous (fibT a) := LinearMap.continuous_of_finiteDimensional _
  have hg : Continuous (gFun a η ζ L) := by unfold gFun; fun_prop
  have hΦc : Continuous Φ := by
    simp only [hΦ]; exact (Complex.continuous_conj.comp (hg.comp continuous_fst)).mul
      (hg.comp continuous_snd)
  calc _ = ∫ q : ℝ × ℝ, Φ (fibT a q) ∂(volume.prod volume) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ x, Φ x ∂(Measure.map (fibT a) (volume.prod volume)) :=
        (integral_map hT.measurable.aemeasurable hΦc.aestronglyMeasurable).symm
    _ = _ := by
        rw [map_fibT ha, integral_smul_measure, hΦ]
        dsimp only
        rw [integral_prod_mul (fun x => conj (gFun a η ζ L x)) (gFun a η ζ L), integral_conj,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), mul_comm (conj _),
          Complex.mul_conj]
        rw [Complex.real_smul]; push_cast; ring

theorem integral_gpair {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ} (hg : Continuous g) :
    ∫ q : ℝ × ℝ, conj (g (fibT a q).1) * g (fibT a q).2 ∂(volume.prod volume) =
      (((2 * a)⁻¹ * Complex.normSq (∫ l, g l)) : ℝ) := by
  set Φ : ℝ × ℝ → ℂ := fun x => conj (g x.1) * g x.2 with hΦ
  have hT : Continuous (fibT a) := LinearMap.continuous_of_finiteDimensional _
  have hΦc : Continuous Φ :=
    (Complex.continuous_conj.comp (hg.comp continuous_fst)).mul (hg.comp continuous_snd)
  calc _ = ∫ q : ℝ × ℝ, Φ (fibT a q) ∂(volume.prod volume) := rfl
    _ = ∫ x, Φ x ∂(Measure.map (fibT a) (volume.prod volume)) :=
        (integral_map hT.measurable.aemeasurable hΦc.aestronglyMeasurable).symm
    _ = _ := by
        rw [map_fibT ha, integral_smul_measure, hΦ]
        dsimp only
        rw [integral_prod_mul (fun x => conj (g x)) g, integral_conj,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), mul_comm (conj _),
          Complex.mul_conj]
        rw [Complex.real_smul]; push_cast; ring

theorem integral_norm_gpair {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ} (hg : Continuous g) :
    ∫ q : ℝ × ℝ, ‖conj (g (fibT a q).1) * g (fibT a q).2‖ ∂(volume.prod volume) =
      (2 * a)⁻¹ * (∫ l, ‖g l‖) ^ 2 := by
  set Ψ : ℝ × ℝ → ℝ := fun x => ‖g x.1‖ * ‖g x.2‖ with hΨ
  have hT : Continuous (fibT a) := LinearMap.continuous_of_finiteDimensional _
  have hΨc : Continuous Ψ := (hg.comp continuous_fst).norm.mul (hg.comp continuous_snd).norm
  calc _ = ∫ q : ℝ × ℝ, Ψ (fibT a q) ∂(volume.prod volume) := by
        congr 1; ext q; simp [hΨ]
    _ = ∫ x, Ψ x ∂(Measure.map (fibT a) (volume.prod volume)) :=
        (integral_map hT.measurable.aemeasurable hΨc.aestronglyMeasurable).symm
    _ = _ := by
        rw [map_fibT ha, integral_smul_measure, hΨ]
        dsimp only
        rw [integral_prod_mul (fun x => ‖g x‖) (fun x => ‖g x‖),
          ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), smul_eq_mul, sq]

theorem integrable_gpair {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ} (hg : Continuous g)
    (hgi : Integrable g) :
    Integrable (fun q : ℝ × ℝ => conj (g (fibT a q).1) * g (fibT a q).2)
      (volume.prod volume) := by
  set Φ : ℝ × ℝ → ℂ := fun x => conj (g x.1) * g x.2 with hΦ
  have hT : Continuous (fibT a) := LinearMap.continuous_of_finiteDimensional _
  have hΦc : Continuous Φ :=
    (Complex.continuous_conj.comp (hg.comp continuous_fst)).mul (hg.comp continuous_snd)
  have hc : Integrable (fun x => conj (g x)) :=
    hgi.norm.mono' (Complex.continuous_conj.comp hg).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  have hΦi : Integrable Φ (volume.prod volume) := hc.mul_prod hgi
  have hm : Integrable Φ (Measure.map (fibT a) (volume.prod volume)) := by
    rw [map_fibT ha]; exact hΦi.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hΦc.aestronglyMeasurable hT.measurable.aemeasurable).1 hm

/-- `‖g‖` is dominated by `K (G + l²) e^{-l²/(4a)}`. -/
theorem norm_gFun_le {a : ℝ} (η ζ : ℝ) {L : ℝ → ℝ} {K G : ℝ} (hLb : ∀ l, |L l| ≤ K * (G + l ^ 2))
    (l : ℝ) : ‖gFun a η ζ L l‖ ≤ K * (G + l ^ 2) * Real.exp (-(1 / (4 * a)) * l ^ 2) := by
  have he : ‖Complex.exp (-(l ^ 2 / (4 * a) : ℝ) +
      2 * π * Complex.I * ((l * η / (2 * a) + l ^ 2 * ζ / (4 * a) : ℝ)))‖ =
      Real.exp (-(1 / (4 * a)) * l ^ 2) := by
    rw [Complex.norm_exp]; congr 1
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_mul_ofReal]
    simp; ring
  rw [gFun, norm_mul, he, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hLb l) (Real.exp_pos _).le

theorem integrable_poly_gauss {b : ℝ} (hb : 0 < b) (K G : ℝ) :
    Integrable fun l : ℝ => K * (G + l ^ 2) * Real.exp (-b * l ^ 2) := by
  have h2 := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simp only [Real.rpow_two] at h2
  have h0 := integrable_exp_neg_mul_sq hb
  have : (fun l : ℝ => K * (G + l ^ 2) * Real.exp (-b * l ^ 2)) =
      fun l => (K * G) * Real.exp (-b * l ^ 2) + K * (l ^ 2 * Real.exp (-b * l ^ 2)) := by
    ext l; ring
  rw [this]
  exact (h0.const_mul _).add (h2.const_mul _)

theorem integrable_gFun {a : ℝ} (ha : 0 < a) (η ζ : ℝ) {L : ℝ → ℝ} (hL : Continuous L) {K G : ℝ}
    (hLb : ∀ l, |L l| ≤ K * (G + l ^ 2)) : Integrable (gFun a η ζ L) := by
  have hg : Continuous (gFun a η ζ L) := by unfold gFun; fun_prop
  exact (integrable_poly_gauss (by positivity : 0 < 1 / (4 * a)) K G).mono'
    hg.aestronglyMeasurable (Filter.Eventually.of_forall fun l => norm_gFun_le η ζ hLb l)

/-! ## The tangent form with `ψ ≡ 1` is an angular average of squares -/

/-- `⟨H D, D⟩` for `D = (A e_θ, l)`. -/
def tanL (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (θ l : ℝ) : ℝ :=
  bil H (anisoDir A θ l) (anisoDir A θ l)

/-- `η(θ) = ⟨A e_θ, ξ'⟩`. -/
def etaTh (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) : ℝ :=
  etaX A ξ * Real.cos θ + etaY A ξ * Real.sin θ

/-- `G(θ) = ∫ e^{-l²/(4α)} e^{2πi (l η(θ)/(2α) + l² ξ₃/(4α))} ⟨H (A e_θ, l), (A e_θ, l)⟩ dl`. -/
def tanG (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (θ : ℝ) : ℂ :=
  ∫ l, gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) l

theorem continuous_tanL (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    Continuous (tanL A H θ) :=
  (continuous_bil H).comp ((continuous_anisoDir A).comp (continuous_const.prodMk continuous_id))

theorem abs_tanL_le (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (θ l : ℝ) :
    |tanL A H θ l| ≤ √(frob H) * (frobSq A + l ^ 2) := by
  have h := tensorFactor_le A H θ l
  have hY : 0 ≤ frobSq A + l ^ 2 := by unfold frobSq; positivity
  have hs := Real.abs_le_sqrt (h := h)
  rwa [Real.sqrt_mul (frob_nonneg H), Real.sqrt_sq hY] at hs

/-- The `ψ ≡ 1` tangent integrand, written on the fibre `θ`. -/
theorem tangentIntegrand_one_eq {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) (q : ℝ × ℝ) :
    (bpWeight α (fun _ => 1) (θ, q) : ℂ) * genPhase (anisoDir A) ξ (θ, q) *
        (tangentFactor α A H (θ, q) : ℂ) =
      conj (gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) (fibT (α θ) q).1) *
        gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) (fibT (α θ) q).2 := by
  rw [← fiber_integrand_eq (hα.pos' θ)]
  simp only [bpWeight, mul_one, genPhase, inner_anisoDir, tangentFactor, tanL, etaTh]
  push_cast
  ring_nf

theorem continuous_gTh (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    Continuous (gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ)) := by
  have h := continuous_tanL A H θ
  unfold gFun; fun_prop

/-! ## Gaussian moments -/
section Moments
variable {b c : ℂ}

theorem norm_cexp_quad (hc : c.re = 0) (x : ℝ) :
    ‖Complex.exp (b * x ^ 2 + c * x)‖ = Real.exp (-(-b.re) * x ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_re]
  simp [hc, -Complex.ofReal_pow]

theorem integrable_mom (hb : b.re < 0) (hc : c.re = 0) (k : ℕ) (hk : k ≤ 2) :
    Integrable fun x : ℝ => (x : ℂ) ^ k * Complex.exp (b * x ^ 2 + c * x) := by
  have hb' : 0 < -b.re := by linarith
  have hI := integrable_rpow_mul_exp_neg_mul_sq hb' (s := 2) (by norm_num)
  have h0 := integrable_exp_neg_mul_sq hb'
  simp only [Real.rpow_two] at hI
  refine ((h0.add hI).const_mul 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_cexp_quad hc, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have he := (Real.exp_pos (-(-b.re) * x ^ 2)).le
  have hx : |x| ^ k ≤ 2 * (1 + x ^ 2) := by
    interval_cases k
    · simp; nlinarith [sq_nonneg x]
    · simp; nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)]
    · rw [sq_abs]; nlinarith [sq_nonneg x]
  calc |x| ^ k * Real.exp (-(-b.re) * x ^ 2) ≤ 2 * (1 + x ^ 2) * Real.exp (-(-b.re) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hx he
    _ = _ := by simp only [Pi.add_apply]; ring

/-- The zeroth moment: `∫ e^{b x² + c x} = (π/(-b))^{1/2} e^{-c²/(4b)}`. -/
noncomputable def mom0 (b c : ℂ) : ℂ := (π / -b) ^ (1 / 2 : ℂ) * Complex.exp (-(c ^ 2 / (4 * b)))

theorem integral_mom0 (hb : b.re < 0) :
    ∫ x : ℝ, Complex.exp (b * x ^ 2 + c * x) = mom0 b c := by
  have := integral_cexp_quadratic hb c 0
  simp only [add_zero, zero_sub] at this
  rw [this, mom0]

theorem hasDerivAt_quadExp (b c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (b * y ^ 2 + c * y))
      ((2 * b * x + c) * Complex.exp (b * x ^ 2 + c * x)) x := by
  have h : HasDerivAt (fun y : ℂ => Complex.exp (b * y ^ 2 + c * y))
      (Complex.exp (b * x ^ 2 + c * x) * (b * (2 * x) + c)) (x : ℂ) := by
    have := (((hasDerivAt_pow 2 (x : ℂ)).const_mul b).add
      ((hasDerivAt_id (x : ℂ)).const_mul c)).cexp
    simpa using this
  convert h.comp_ofReal using 1; ring

theorem hasDerivAt_xQuadExp (b c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.exp (b * y ^ 2 + c * y))
      (Complex.exp (b * x ^ 2 + c * x) +
        (x : ℂ) * ((2 * b * x + c) * Complex.exp (b * x ^ 2 + c * x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id (x : ℂ)).comp_ofReal
  convert h1.mul (hasDerivAt_quadExp b c x) using 1; ring

/-- First moment: `∫ x e^{b x² + c x} = -c/(2b) · mom0`. -/
theorem integral_mom1 (hb : b.re < 0) (hc : c.re = 0) :
    ∫ x : ℝ, (x : ℂ) * Complex.exp (b * x ^ 2 + c * x) = -c / (2 * b) * mom0 b c := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have i0 := integrable_mom hb hc 0 (by norm_num)
  have i1 := integrable_mom hb hc 1 (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_quadExp b c)
    (by
      have : (fun x : ℝ => (2 * b * x + c) * Complex.exp (b * x ^ 2 + c * x)) =
          fun x : ℝ => (2 * b) * ((x : ℂ) * Complex.exp (b * x ^ 2 + c * x)) +
            c * Complex.exp (b * x ^ 2 + c * x) := by ext x; ring
      rw [this]; exact (i1.const_mul _).add (i0.const_mul _)) i0
  have : ∫ x : ℝ, (2 * b * x + c) * Complex.exp (b * x ^ 2 + c * x) =
      (2 * b) * (∫ x : ℝ, (x : ℂ) * Complex.exp (b * x ^ 2 + c * x)) + c * mom0 b c := by
    rw [← integral_mom0 hb, ← integral_const_mul, ← integral_const_mul, ← integral_add
      (i1.const_mul _) (i0.const_mul _)]
    congr 1; ext x; ring
  rw [this] at hz
  generalize (∫ x : ℝ, (x : ℂ) * Complex.exp (b * x ^ 2 + c * x)) = I at hz ⊢
  field_simp
  linear_combination hz

/-- Second moment: `∫ x² e^{b x² + c x} = -(mom0 + c · mom1)/(2b)`. -/
theorem integral_mom2 (hb : b.re < 0) (hc : c.re = 0) :
    ∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (b * x ^ 2 + c * x) =
      -(mom0 b c + c * (-c / (2 * b) * mom0 b c)) / (2 * b) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have i0 := integrable_mom hb hc 0 (by norm_num)
  have i1 := integrable_mom hb hc 1 (by norm_num)
  have i2 := integrable_mom hb hc 2 (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_xQuadExp b c)
    (by
      have : (fun x : ℝ => Complex.exp (b * x ^ 2 + c * x) +
          (x : ℂ) * ((2 * b * x + c) * Complex.exp (b * x ^ 2 + c * x))) =
          fun x : ℝ => Complex.exp (b * x ^ 2 + c * x) +
            ((2 * b) * ((x : ℂ) ^ 2 * Complex.exp (b * x ^ 2 + c * x)) +
            c * ((x : ℂ) * Complex.exp (b * x ^ 2 + c * x))) := by ext x; ring
      rw [this]; exact i0.add ((i2.const_mul _).add (i1.const_mul _))) i1
  have : ∫ x : ℝ, (Complex.exp (b * x ^ 2 + c * x) +
      (x : ℂ) * ((2 * b * x + c) * Complex.exp (b * x ^ 2 + c * x))) =
      mom0 b c + ((2 * b) * (∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (b * x ^ 2 + c * x)) +
        c * (-c / (2 * b) * mom0 b c)) := by
    have i12 : Integrable (fun x : ℝ => (2 * b) * ((x : ℂ) ^ 2 * Complex.exp (b * x ^ 2 + c * x)) +
        c * ((x : ℂ) * Complex.exp (b * x ^ 2 + c * x))) := (i2.const_mul _).add (i1.const_mul _)
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x : ℝ => show
      Complex.exp (b * x ^ 2 + c * x) +
        (x : ℂ) * ((2 * b * x + c) * Complex.exp (b * x ^ 2 + c * x)) =
      Complex.exp (b * x ^ 2 + c * x) +
        ((2 * b) * ((x : ℂ) ^ 2 * Complex.exp (b * x ^ 2 + c * x)) +
        c * ((x : ℂ) * Complex.exp (b * x ^ 2 + c * x))) by ring),
      integral_add i0 i12,
      integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      integral_mom0 hb, integral_mom1 hb hc]
  rw [this] at hz
  generalize (∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (b * x ^ 2 + c * x)) = I at hz ⊢
  rw [eq_div_iff (mul_ne_zero two_ne_zero hb0)]
  linear_combination hz
end Moments

/-! ## The closed form of `G` (T2) -/

/-- The vertical unit vector `e₃`. -/
def e3 : E3 := !₂[0, 0, 1]

/-- `⟨H D, D⟩ = p₀ + p₁ l + p₂ l²` along `D = (A e_θ, l)`. -/
theorem tanL_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (θ l : ℝ) :
    tanL A H θ l = bil H (anisoDir A θ 0) (anisoDir A θ 0) +
      (bil H (anisoDir A θ 0) e3 + bil H e3 (anisoDir A θ 0)) * l + H 2 2 * l ^ 2 := by
  simp [tanL, bil, anisoDir, e3, Fin.sum_univ_three]; ring

/-- The quadratic coefficient of the exponent of `gFun`, `(-1 + 2πi ζ)/(4a)`. -/
def gB (a ζ : ℝ) : ℂ := (-1 + 2 * π * Complex.I * ζ) / (4 * a)

/-- The linear coefficient, `π i η / a`. -/
def gC (a η : ℝ) : ℂ := π * Complex.I * η / a

theorem gB_re (a ζ : ℝ) : (gB a ζ).re = -(1 / (4 * a)) := by
  have h4 : ((4 * a : ℝ) : ℂ) = 4 * (a : ℂ) := by push_cast; ring
  rw [gB, ← h4, Complex.div_ofReal_re]
  simp; ring

theorem gC_re (a η : ℝ) : (gC a η).re = 0 := by
  have h : gC a η = ((π * η / a : ℝ) : ℂ) * Complex.I := by
    rw [gC]; push_cast; ring
  rw [h, Complex.re_ofReal_mul]; simp

theorem gFun_eq {a : ℝ} (ha : 0 < a) (η ζ : ℝ) (L : ℝ → ℝ) (l : ℝ) :
    gFun a η ζ L l = Complex.exp (gB a ζ * l ^ 2 + gC a η * l) * (L l : ℂ) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [gFun, gB, gC]; congr 2; push_cast; field_simp; ring

namespace BendBounds

variable {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
include hα

theorem norm_gTh_le (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (θ l : ℝ) : ‖gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) l‖ ≤
      √(frob H) * (frobSq A + l ^ 2) * Real.exp (-(1 / (4 * α₁)) * l ^ 2) := by
  have h := norm_gFun_le (a := α θ) (etaTh A ξ θ) (ξ 2) (abs_tanL_le A H θ) l
  have hp := hα.pos' θ
  have hK : 0 ≤ √(frob H) * (frobSq A + l ^ 2) := by unfold frobSq; positivity
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
  have : 1 / (4 * α₁) ≤ 1 / (4 * α θ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [hα.hi θ])
  nlinarith [sq_nonneg l]

/-- A bound for `∫ |g_θ|`, uniform in `θ`. -/
def gBound (α₁ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ l, √(frob H) * (frobSq A + l ^ 2) * Real.exp (-(1 / (4 * α₁)) * l ^ 2)

omit hα in
theorem gBound_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ gBound α₁ A H :=
  integral_nonneg fun l => by unfold frobSq; positivity

theorem integral_norm_gTh_le (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    ∫ l, ‖gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) l‖ ≤ gBound α₁ A H := by
  have hb := integrable_poly_gauss (by have := hα.pos₁; positivity : 0 < 1 / (4 * α₁))
    (√(frob H)) (frobSq A)
  have hgi := integrable_gFun (hα.pos' θ) (etaTh A ξ θ) (ξ 2) (continuous_tanL A H θ)
    (abs_tanL_le A H θ)
  exact integral_mono hgi.norm hb fun l => norm_gTh_le hα A ξ H θ l

theorem continuous_tangentIntegrand {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ => (bpWeight α ψ p : ℂ) * genPhase (anisoDir A) ξ p *
      (tangentFactor α A H p : ℂ) := by
  have hc := hα.cont
  have hD := continuous_anisoDir A
  have hB := continuous_bil H
  have hm : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 - α p.1 * p.2.2) := by fun_prop
  have hp : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 + α p.1 * p.2.2) := by fun_prop
  have hT : Continuous (tangentFactor α A H) :=
    (hB.comp (hD.comp hm)).mul (hB.comp (hD.comp hp))
  exact ((Complex.continuous_ofReal.comp (hα.continuous_bpWeight hψ)).mul
    (continuous_genPhase hD ξ)).mul (Complex.continuous_ofReal.comp hT)

theorem integrable_tangentIntegrand_one (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Integrable (fun p : ℝ × ℝ × ℝ => (bpWeight α (fun _ => 1) p : ℂ) *
      genPhase (anisoDir A) ξ p * (tangentFactor α A H p : ℂ)) paramMeasure := by
  have hF := continuous_tangentIntegrand hα (continuous_const (y := (1 : ℝ))) A ξ H
  unfold paramMeasure
  rw [integrable_prod_iff hF.aestronglyMeasurable]
  have hfib : ∀ θ, (fun q : ℝ × ℝ => (bpWeight α (fun _ => 1) (θ, q) : ℂ) *
      genPhase (anisoDir A) ξ (θ, q) * (tangentFactor α A H (θ, q) : ℂ)) =
      fun q => conj (gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) (fibT (α θ) q).1) *
        gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) (fibT (α θ) q).2 :=
    fun θ => funext fun q => tangentIntegrand_one_eq hα A ξ H θ q
  refine ⟨Eventually.of_forall fun θ => ?_, ?_⟩
  · rw [hfib θ]
    exact integrable_gpair (hα.pos' θ) (continuous_gTh α A ξ H θ)
      (integrable_gFun (hα.pos' θ) _ _ (continuous_tanL A H θ) (abs_tanL_le A H θ))
  · refine (integrable_const ((2 * α₀)⁻¹ * gBound α₁ A H ^ 2)).mono'
      hF.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [tangentIntegrand_one_eq hα A ξ H θ]
    rw [Measure.volume_eq_prod, integral_norm_gpair (hα.pos' θ) (continuous_gTh α A ξ H θ)]
    have h1 := integral_norm_gTh_le hα A ξ H θ
    have h0 : 0 ≤ ∫ l, ‖gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) l‖ :=
      integral_nonneg fun _ => norm_nonneg _
    have hp := hα.pos' θ
    have hi : (2 * α θ)⁻¹ ≤ (2 * α₀)⁻¹ :=
      inv_anti₀ (by have := hα.pos; positivity) (by linarith [hα.lo θ])
    exact mul_le_mul hi (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _) (by have := hα.pos; positivity)

/-- **With `ψ ≡ 1` the tangent form is an angular average of squares**:
`Q_tan(ξ, H) = ∫_0^{2π} |G(θ)|² / (2 α(θ)) dθ`, `G` the explicit Gaussian integral `tanG`. -/
theorem tangentBpSymbol_one_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    tangentBpSymbol α (fun _ => 1) A ξ H =
      ((∫ θ in Ioc 0 (2 * π), (2 * α θ)⁻¹ * Complex.normSq (tanG α A ξ H θ) : ℝ) : ℂ) := by
  have hint := integrable_tangentIntegrand_one hα A ξ H
  unfold tangentBpSymbol
  unfold paramMeasure at hint ⊢
  rw [integral_prod _ hint, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only
  rw [show (fun q : ℝ × ℝ => (bpWeight α (fun _ => 1) (θ, q) : ℂ) *
      genPhase (anisoDir A) ξ (θ, q) * (tangentFactor α A H (θ, q) : ℂ)) =
      fun q => conj (gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) (fibT (α θ) q).1) *
        gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) (fibT (α θ) q).2 from
    funext fun q => tangentIntegrand_one_eq hα A ξ H θ q]
  exact integral_gpair (hα.pos' θ) (continuous_gTh α A ξ H θ)

/-- Consequently, with `ψ ≡ 1` the tangent form is real and nonnegative. -/
theorem tangentBpSymbol_one_re_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ (tangentBpSymbol α (fun _ => 1) A ξ H).re ∧
      (tangentBpSymbol α (fun _ => 1) A ξ H).im = 0 := by
  rw [tangentBpSymbol_one_eq hα A ξ H, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun θ _ => ?_, rfl⟩
  have := hα.pos' θ
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

/-- **The closed form of `G`**: with `b = (-1 + 2πi ξ₃)/(4α)`, `c = π i η/α`, `m₀ = (π/(-b))^{1/2}
e^{-c²/(4b)}`, `G = p₀ m₀ + p₁ m₁ + p₂ m₂`, `m₁ = -c m₀/(2b)`, `m₂ = -(m₀ + c m₁)/(2b)`. -/
theorem tanG_eq
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    let b := gB (α θ) (ξ 2)
    let c := gC (α θ) (etaTh A ξ θ)
    let m₀ := mom0 b c
    let m₁ := -c / (2 * b) * m₀
    tanG α A ξ H θ = bil H (anisoDir A θ 0) (anisoDir A θ 0) * m₀ +
      (bil H (anisoDir A θ 0) e3 + bil H e3 (anisoDir A θ 0)) * m₁ +
      H 2 2 * (-(m₀ + c * m₁) / (2 * b)) := by
  intro b c m₀ m₁
  have ha := hα.pos' θ
  have hb : b.re < 0 := by rw [gB_re]; have := ha; simp only [neg_lt_zero]; positivity
  have hc : c.re = 0 := gC_re _ _
  have i0 := integrable_mom hb hc 0 (by norm_num)
  have i1 := integrable_mom hb hc 1 (by norm_num)
  have i2 := integrable_mom hb hc 2 (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  set p₀ := bil H (anisoDir A θ 0) (anisoDir A θ 0)
  set p₁ := bil H (anisoDir A θ 0) e3 + bil H e3 (anisoDir A θ 0)
  have hpt : ∀ l : ℝ, gFun (α θ) (etaTh A ξ θ) (ξ 2) (tanL A H θ) l =
      (p₀ : ℂ) * Complex.exp (b * l ^ 2 + c * l) +
        ((p₁ : ℂ) * ((l : ℂ) * Complex.exp (b * l ^ 2 + c * l)) +
        (H 2 2 : ℂ) * ((l : ℂ) ^ 2 * Complex.exp (b * l ^ 2 + c * l))) := by
    intro l; rw [gFun_eq ha, tanL_eq]; simp only [p₀, p₁, b, c]; push_cast; ring
  have i12 : Integrable (fun l : ℝ => (p₁ : ℂ) * ((l : ℂ) * Complex.exp (b * l ^ 2 + c * l)) +
      (H 2 2 : ℂ) * ((l : ℂ) ^ 2 * Complex.exp (b * l ^ 2 + c * l))) :=
    (i1.const_mul _).add (i2.const_mul _)
  unfold tanG
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add (i0.const_mul _) i12,
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_mom0 hb, integral_mom1 hb hc, integral_mom2 hb hc]
  simp only [m₁, m₀, p₁]; push_cast; ring

end BendBounds

end MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D
