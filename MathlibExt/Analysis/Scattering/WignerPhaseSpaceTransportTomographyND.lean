/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Wigner phase-space transport tomography in `ℝᵈ`

Track R, rung R5. The Wigner transform of a wave function `ψ` on a finite-dimensional real inner
product space `V` (any `d`) is
`W ψ (x, ξ) = ∫ e^{-2πi⟪y, ξ⟫} ψ(x + y/2) conj ψ(x - y/2) dy` (Mathlib's Fourier normalisation
`e^{-2πi⟨x, ξ⟩}`). This file proves the exact phase-space transport facts behind time-of-flight
and transport tomography, and recovery of an absorption plus first-order potential phase from
exit attenuation data.

## Main results

* `conj_wigner`: `W ψ` is real.
* Covariance: `wigner_translate` (`ψ(· - a)` shifts `x`), `wigner_quadPhase` (the phase
  `e^{2πi(⟪b, z⟫ + c‖z‖²/2)}`, i.e. an impulsive linear or harmonic potential kick, shears
  `ξ ↦ ξ - b - c x`).
* Free flight, momentum side: `freeProp t φ ξ = e^{-πit‖ξ‖²} φ(ξ)` (`i∂ₜψ = -(4π)⁻¹Δψ` in this
  normalisation); group law `freeProp_add`, `norm_freeProp`, ODE `hasDerivAt_freeProp`.
  **Exact free transport** `wignerMom_freeProp`: `W[φₜ](x, ξ) = W[φ](x - tξ, ξ)` for the Wigner
  function `wignerMom φ x ξ = wigner φ ξ (-x)` of a momentum-space wave function, and the free
  **Liouville equation** `liouville_wignerMom_freeProp` (`∂ₜWₜ + ξ · ∇ₓWₜ = 0`).
* Marginals: `integral_integral_fourierChar_mul` (Fubini over the measure-preserving shear
  `measurePreserving_halfShear`), `integral_wigner_position` (`∫ W ψ (x, ξ) dx = |𝓕ψ(ξ)|²` for
  `ψ ∈ L¹`), `integral_wignerMom_momentum` (`∫ W φ (x, ξ) dξ = |𝓕⁻φ(x)|²`), and
  `integral_wignerMom_position` (`∫ W φ (x, ξ) dx = |φ(ξ)|²`, under Fourier-inversion
  hypotheses).
* **Time-of-flight identity** `norm_sq_fourierInv_freeProp`:
  `|ψₜ(x)|² = ∫ W[φ](x - tξ, ξ) dξ` for `ψₜ = 𝓕⁻ φₜ`: free-flight position densities are the
  sheared projections of the initial Wigner function.
* Classical transport with complex attenuation `q = a + iν`:
  `attenTransport q f t x ξ = e^{-∫₀ᵗ q(x - sξ) ds} f(x - tξ, ξ)`; it solves
  `d/dt u = -q u` along characteristics (`hasDerivAt_attenTransport_char`); exit attenuation on
  rays crossing the support is the X-ray transform (`attenuation_eq_xray`); the Fourier slice
  identity `fourier_eq_slab_xray` (adapted from the `ℝ³` Stark file to any dimension) gives
  `eq_of_xray_eq` and **`eq_of_attenuation_eq`** in dimension `≥ 2`. For real absorption the
  transported field itself determines the attenuation (`attenuation_eq_of_attenTransport_eq`).
* `wignerPhaseSpaceTransportTomographyND` collects these.

## Scope

All Wigner statements are exact identities. The free flight is stated for the momentum-space
Wigner function `wignerMom φ`; that it equals `wigner (𝓕⁻ φ)` (the Weyl–Wigner duality, e.g. for
Schwartz `φ`) is standard but is not proved here, so the position-side covariance
(`wigner_quadPhase`) and the momentum-side free flight are stated for the two forms separately.
Transport beyond quadratic potentials (the semiclassical Moyal correction), Husimi smoothing,
positivity questions and the reconstruction of `W` itself from time-of-flight data (an inverse
Radon problem in phase space) are not attacked. The potential enters only as a first-order
(straight-ray, eikonal) phase `ν` inside `q`; this is a model-level statement, not derived from
the Schrödinger equation with potential.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND

open MeasureTheory Complex Real FourierTransform Filter Topology
open scoped RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section Wigner

/-- Wigner transform `W ψ (x, ξ) = ∫ e^{-2πi⟪y, ξ⟫} ψ(x + y/2) conj ψ(x - y/2) dy`. -/
def wigner (ψ : V → ℂ) (x ξ : V) : ℂ :=
  ∫ y, 𝐞 (-⟪y, ξ⟫) • (ψ (x + (2⁻¹ : ℝ) • y) * conj (ψ (x - (2⁻¹ : ℝ) • y)))

/-- Wigner function of a momentum-space wave function `φ`:
`W φ (x, ξ) = ∫ e^{2πi⟪η, x⟫} φ(ξ + η/2) conj φ(ξ - η/2) dη`. -/
def wignerMom (φ : V → ℂ) (x ξ : V) : ℂ := wigner φ ξ (-x)

theorem wignerMom_eq (φ : V → ℂ) (x ξ : V) : wignerMom φ x ξ =
    ∫ η, 𝐞 ⟪η, x⟫ • (φ (ξ + (2⁻¹ : ℝ) • η) * conj (φ (ξ - (2⁻¹ : ℝ) • η))) := by
  simp [wignerMom, wigner, inner_neg_right]

theorem conj_fourierChar_smul (a : ℝ) (z : ℂ) : conj (𝐞 a • z) = 𝐞 (-a) • conj z := by
  simp only [Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

theorem fourierChar_smul_smul (a b : ℝ) (z : ℂ) : 𝐞 a • 𝐞 b • z = 𝐞 (a + b) • z := by
  rw [smul_smul, AddChar.map_add_eq_mul]

theorem smul_mul_conj_smul (a b : ℝ) (u v : ℂ) :
    (𝐞 a • u) * conj (𝐞 b • v) = 𝐞 (a - b) • (u * conj v) := by
  simp only [Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-- The Wigner function is real. -/
theorem conj_wigner (ψ : V → ℂ) (x ξ : V) : conj (wigner ψ x ξ) = wigner ψ x ξ := by
  rw [wigner, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [conj_fourierChar_smul, map_mul, Complex.conj_conj, inner_neg_left, neg_neg,
    smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- Translation covariance. -/
theorem wigner_translate (ψ : V → ℂ) (a x ξ : V) :
    wigner (fun z => ψ (z - a)) x ξ = wigner ψ (x - a) ξ := by
  simp only [wigner]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sub_add_eq_add_sub, sub_right_comm]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_add_sq_sub_norm_sub_sq (x y : V) :
    ‖x + (2⁻¹ : ℝ) • y‖ ^ 2 - ‖x - (2⁻¹ : ℝ) • y‖ ^ 2 = 2 * ⟪x, y⟫ := by
  rw [norm_add_sq_real, norm_sub_sq_real, inner_smul_right]; ring

/-- **Quadratic-phase (impulse) covariance**: multiplying `ψ` by the phase
`e^{2πi(⟪b, z⟫ + c‖z‖²/2)}` shears the Wigner function in momentum, `ξ ↦ ξ - b - c x`. -/
theorem wigner_quadPhase (ψ : V → ℂ) (b : V) (c : ℝ) (x ξ : V) :
    wigner (fun z => 𝐞 (⟪b, z⟫ + c * ‖z‖ ^ 2 / 2) • ψ z) x ξ = wigner ψ x (ξ - b - c • x) := by
  simp only [wigner]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hn := norm_add_sq_sub_norm_sub_sq x y
  beta_reduce
  rw [smul_mul_conj_smul, fourierChar_smul_smul]
  congr 2
  simp only [inner_sub_right, inner_add_right, inner_smul_right]
  linear_combination (c / 2) * hn - real_inner_comm b y - c * real_inner_comm x y

/-- Free Schrödinger propagator on the momentum side (`i∂ₜψ = -(4π)⁻¹Δψ`, Mathlib's Fourier
normalisation): `φₜ(ξ) = e^{-πit‖ξ‖²} φ(ξ)`. -/
def freeProp (t : ℝ) (φ : V → ℂ) (ξ : V) : ℂ := 𝐞 (-(t * ‖ξ‖ ^ 2 / 2)) • φ ξ

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem freeProp_zero (φ : V → ℂ) : freeProp 0 φ = φ := by
  funext ξ; simp [freeProp]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem freeProp_add (s t : ℝ) (φ : V → ℂ) :
    freeProp (s + t) φ = freeProp s (freeProp t φ) := by
  funext ξ
  simp only [freeProp, fourierChar_smul_smul]
  congr 2; ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_freeProp (t : ℝ) (φ : V → ℂ) (ξ : V) : ‖freeProp t φ ξ‖ = ‖φ ξ‖ := by
  simp [freeProp, Circle.norm_smul]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The momentum-space free Schrödinger equation `∂ₜφₜ(ξ) = -iπ‖ξ‖² φₜ(ξ)`. -/
theorem hasDerivAt_freeProp (φ : V → ℂ) (ξ : V) (t : ℝ) :
    HasDerivAt (fun t => freeProp t φ ξ) (-(π * ‖ξ‖ ^ 2 : ℝ) * I * freeProp t φ ξ) t := by
  have h : (fun t : ℝ => freeProp t φ ξ) =
      fun t : ℝ => Complex.exp ((t : ℂ) * (-(π * ‖ξ‖ ^ 2 : ℝ) * I)) * φ ξ := by
    funext t
    simp only [freeProp, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 2; push_cast; ring
  rw [h]
  have := (((hasDerivAt_id (t : ℂ)).comp_ofReal (z := t)).mul_const
    (-(π * ‖ξ‖ ^ 2 : ℝ) * I)).cexp.mul_const (φ ξ)
  convert this using 1
  · rfl
  · rw [show freeProp t φ ξ = _ from congrFun h t]
    simp only [id]; ring

/-- **Exact free transport**: under the free Schrödinger flow the Wigner function is sheared,
`W[φₜ](x, ξ) = W[φ](x - tξ, ξ)`. -/
theorem wignerMom_freeProp (t : ℝ) (φ : V → ℂ) (x ξ : V) :
    wignerMom (freeProp t φ) x ξ = wignerMom φ (x - t • ξ) ξ := by
  have h : freeProp t φ = fun z => 𝐞 (⟪(0 : V), z⟫ + (-t) * ‖z‖ ^ 2 / 2) • φ z := by
    funext z; simp only [freeProp, inner_zero_left, zero_add]; congr 2; ring
  rw [wignerMom, h, wigner_quadPhase, wignerMom]
  congr 1; simp only [sub_zero, neg_smul, sub_neg_eq_add, neg_sub]; abel

/-- **Liouville equation along the free flow**: `∂ₜ W[φₜ](x, ξ) = -ξ · ∇ₓ W[φ](x - tξ, ξ)`. -/
theorem hasDerivAt_wignerMom_freeProp (φ : V → ℂ) (x ξ : V) (t : ℝ)
    (hW : DifferentiableAt ℝ (fun z => wignerMom φ z ξ) (x - t • ξ)) :
    HasDerivAt (fun t => wignerMom (freeProp t φ) x ξ)
      (-(fderiv ℝ (fun z => wignerMom φ z ξ) (x - t • ξ) ξ)) t := by
  simp_rw [wignerMom_freeProp]
  have hl : HasDerivAt (fun t : ℝ => x - t • ξ) (-ξ) t := by
    simpa using ((hasDerivAt_id t).smul_const ξ).const_sub x
  have := hW.hasFDerivAt.comp_hasDerivAt t hl
  rw [map_neg] at this
  exact this

/-- **Free Liouville transport equation** `∂ₜWₜ + ξ · ∇ₓWₜ = 0` for `Wₜ = W[φₜ]`. -/
theorem liouville_wignerMom_freeProp (φ : V → ℂ) (ξ : V)
    (hW : Differentiable ℝ (fun z => wignerMom φ z ξ)) (t : ℝ) (x : V) :
    deriv (fun t => wignerMom (freeProp t φ) x ξ) t +
      fderiv ℝ (fun z => wignerMom (freeProp t φ) z ξ) x ξ = 0 := by
  rw [(hasDerivAt_wignerMom_freeProp φ x ξ t (hW _)).deriv]
  simp_rw [wignerMom_freeProp]
  have hl : HasFDerivAt (fun z : V => z - t • ξ) (ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).sub_const _
  have h2 := ((hW _).hasFDerivAt.comp x hl).fderiv
  rw [Function.comp_def] at h2
  rw [h2]
  simp

end Wigner

section Marginals

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fourierChar_smul_mul_smul (a b : ℝ) (u v : ℂ) :
    (𝐞 a • u) * (𝐞 b • v) = 𝐞 (a + b) • (u * v) := by
  simp only [Circle.smul_def, smul_eq_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-- The shear `(x, y) ↦ (x + y/2, x - y/2)` preserves Lebesgue measure on `V × V`. -/
theorem measurePreserving_halfShear :
    MeasurePreserving (fun p : V × V => (p.1 - (2⁻¹ : ℝ) • p.2 + p.2, p.1 - (2⁻¹ : ℝ) • p.2))
      (volume.prod volume) (volume.prod volume) := by
  have h2 : MeasurePreserving (fun p : V × V => (p.1, p.2 - (2⁻¹ : ℝ) • p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (by fun_prop)
      (Eventually.of_forall fun a => (measurePreserving_sub_right volume _).map_eq)
  have hs := (Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap ((volume : Measure V).prod (volume : Measure V)) _)
  have h3 := measurePreserving_prod_add (μ := (volume : Measure V)) (ν := volume)
  have := hs.comp (h3.comp (hs.comp (h2.comp hs)))
  convert this using 1
  funext p
  simp [Function.comp_def, add_comm]

/-- **Marginal identity**: for integrable `f`, `g`,
`∫ₓ ∫_y e^{-2πi⟪y, c⟫} f(x + y/2) g(x - y/2) = 𝓕 f(c) · 𝓕⁻ g(c)`. -/
theorem integral_integral_fourierChar_mul {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g)
    (c : V) : ∫ x, ∫ y, 𝐞 (-⟪y, c⟫) • (f (x + (2⁻¹ : ℝ) • y) * g (x - (2⁻¹ : ℝ) • y)) =
      𝓕 f c * 𝓕⁻ g c := by
  set f' : V → ℂ := fun u => 𝐞 (-⟪u, c⟫) • f u
  set g' : V → ℂ := fun v => 𝐞 ⟪v, c⟫ • g v
  have hf' : Integrable f' := (Real.fourierIntegral_convergent_iff c).2 hf
  have hg' : Integrable g' := by
    simpa [g', inner_neg_right] using (Real.fourierIntegral_convergent_iff (-c)).2 hg
  have hP : Integrable (fun p : V × V => f' p.1 * g' p.2) (volume.prod volume) :=
    hf'.mul_prod hg'
  have hpt : ∀ x y : V, 𝐞 (-⟪y, c⟫) • (f (x + (2⁻¹ : ℝ) • y) * g (x - (2⁻¹ : ℝ) • y)) =
      f' (x + (2⁻¹ : ℝ) • y) * g' (x - (2⁻¹ : ℝ) • y) := by
    intro x y
    simp only [f', g', fourierChar_smul_mul_smul]
    congr 2
    simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  simp_rw [hpt]
  -- integrability in `(x, y)`
  have hF : Integrable (Function.uncurry fun x y : V =>
      f' (x + (2⁻¹ : ℝ) • y) * g' (x - (2⁻¹ : ℝ) • y)) (volume.prod volume) := by
    have := (measurePreserving_halfShear.integrable_comp hP.aestronglyMeasurable).2 hP
    convert this using 1
    funext p
    simp only [Function.uncurry, Function.comp_apply]
    congr 2
    module
  -- integrability in `(y, v)` of `f'(v + y) g'(v)`
  have hG : Integrable (Function.uncurry fun y v : V => f' (v + y) * g' v)
      (volume.prod volume) := by
    have hs := (Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap ((volume : Measure V).prod (volume : Measure V)) _)
    have h3 := measurePreserving_prod_add (μ := (volume : Measure V)) (ν := volume)
    have hm := hs.comp (h3.comp hs)
    have := (hm.integrable_comp hP.aestronglyMeasurable).2 hP
    convert this using 1
    funext p
    simp [Function.uncurry, Function.comp_def, mul_comm]
  rw [integral_integral_swap hF]
  have hx : ∀ y : V, ∫ x, f' (x + (2⁻¹ : ℝ) • y) * g' (x - (2⁻¹ : ℝ) • y) =
      ∫ v, f' (v + y) * g' v := by
    intro y
    rw [← integral_add_right_eq_self (fun x => f' (x + (2⁻¹ : ℝ) • y) * g' (x - (2⁻¹ : ℝ) • y))
      ((2⁻¹ : ℝ) • y)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [add_sub_cancel_right]
    congr 2
    module
  simp_rw [hx]
  rw [integral_integral_swap hG]
  have hy : ∀ v : V, ∫ y, f' (v + y) * g' v = (∫ u, f' u) * g' v := by
    intro v
    rw [integral_mul_const, integral_add_left_eq_self (fun u => f' u) v]
  simp_rw [hy]
  rw [integral_const_mul, Real.fourier_eq, Real.fourierInv_eq]

/-- **Momentum marginal**: `∫ W[ψ](x, ξ) dx = |𝓕ψ(ξ)|²` for integrable `ψ`. -/
theorem integral_wigner_position {ψ : V → ℂ} (hψ : Integrable ψ) (ξ : V) :
    ∫ x, wigner ψ x ξ = ((‖𝓕 ψ ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hc : Integrable (fun z => conj (ψ z)) :=
    Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hψ
  rw [show (fun x => wigner ψ x ξ) = fun x => ∫ y, 𝐞 (-⟪y, ξ⟫) •
      (ψ (x + (2⁻¹ : ℝ) • y) * (fun z => conj (ψ z)) (x - (2⁻¹ : ℝ) • y)) from rfl,
    integral_integral_fourierChar_mul hψ hc ξ]
  have : 𝓕⁻ (fun z => conj (ψ z)) ξ = conj (𝓕 ψ ξ) := by
    rw [Real.fourierInv_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [conj_fourierChar_smul, neg_neg]
  rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Position marginal of a momentum-space Wigner function**:
`∫ W[φ](x, ξ) dξ = |𝓕⁻φ(x)|²` for integrable `φ`. -/
theorem integral_wignerMom_momentum {φ : V → ℂ} (hφ : Integrable φ) (x : V) :
    ∫ ξ, wignerMom φ x ξ = ((‖𝓕⁻ φ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [wignerMom]
  rw [integral_wigner_position hφ, Real.fourierInv_eq_fourier_neg]

/-- **Momentum marginal of a momentum-space Wigner function**, for integrable `φ`, assuming the
`η`-autocorrelation at `ξ` has integrable Fourier transform (Fourier inversion):
`∫ W[φ](x, ξ) dx = |φ(ξ)|²`. -/
theorem integral_wignerMom_position {φ : V → ℂ} (hφ : Continuous φ) (ξ : V)
    (hi : Integrable fun η => φ (ξ + (2⁻¹ : ℝ) • η) * conj (φ (ξ - (2⁻¹ : ℝ) • η)))
    (hfi : Integrable (𝓕 fun η => φ (ξ + (2⁻¹ : ℝ) • η) * conj (φ (ξ - (2⁻¹ : ℝ) • η)))) :
    ∫ x, wignerMom φ x ξ = ((‖φ ξ‖ ^ 2 : ℝ) : ℂ) := by
  set k : V → ℂ := fun η => φ (ξ + (2⁻¹ : ℝ) • η) * conj (φ (ξ - (2⁻¹ : ℝ) • η))
  have hk : Continuous k := by fun_prop
  have hW : (fun x => wignerMom φ x ξ) = 𝓕⁻ k := by
    funext x; rw [wignerMom_eq, Real.fourierInv_eq]
  have h0 := hi.fourier_fourierInv_eq hfi hk.continuousAt (v := 0)
  rw [Real.fourier_eq] at h0
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at h0
  rw [hW, h0]
  simp only [k, smul_zero, add_zero, sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Time-of-flight tomography identity**: the position density of the freely evolved state is
the projection of the initial Wigner function along the sheared lines `x - tξ`:
`|𝓕⁻φₜ(x)|² = ∫ W[φ](x - tξ, ξ) dξ`. -/
theorem norm_sq_fourierInv_freeProp {φ : V → ℂ} (hφ : Integrable φ) (t : ℝ) (x : V) :
    ((‖𝓕⁻ (freeProp t φ) x‖ ^ 2 : ℝ) : ℂ) = ∫ ξ, wignerMom φ (x - t • ξ) ξ := by
  have hi : Integrable (freeProp t φ) := by
    refine hφ.mono ?_ (Eventually.of_forall fun ξ => (norm_freeProp t φ ξ).le)
    exact ((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable).smul
      hφ.aestronglyMeasurable
  rw [← integral_wignerMom_momentum hi]
  simp_rw [wignerMom_freeProp]

end Marginals

section Xray

/-- X-ray transform `X q (ω, x) = ∫ q(x + sω) ds`. -/
def xray (q : V → ℂ) (ω x : V) : ℂ := ∫ s : ℝ, q (x + s • ω)

/-- Phase-space transport with complex attenuation `q = a + iν` (absorption `a`, first-order
potential phase `ν`): `u(t, x, ξ) = e^{-∫₀ᵗ q(x - sξ) ds} f(x - tξ, ξ)`. -/
def attenTransport (q : V → ℂ) (f : V → V → ℂ) (t : ℝ) (x ξ : V) : ℂ :=
  Complex.exp (-∫ s in (0 : ℝ)..t, q (x - s • ξ)) * f (x - t • ξ) ξ

/-- Accumulated attenuation of the ray that ends at `x` with velocity `ξ` after time `t`. -/
def attenuation (q : V → ℂ) (x ξ : V) (t : ℝ) : ℂ := ∫ s in (0 : ℝ)..t, q (x - s • ξ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem attenTransport_eq (q : V → ℂ) (f : V → V → ℂ) (t : ℝ) (x ξ : V) :
    attenTransport q f t x ξ = Complex.exp (-attenuation q x ξ t) * f (x - t • ξ) ξ := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem attenTransport_zero (q : V → ℂ) (f : V → V → ℂ) (x ξ : V) :
    attenTransport q f 0 x ξ = f x ξ := by
  simp [attenTransport]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem attenTransport_char (q : V → ℂ) (f : V → V → ℂ) (t : ℝ) (x ξ : V) :
    attenTransport q f t (x + t • ξ) ξ =
      Complex.exp (-∫ u in (0 : ℝ)..t, q (x + u • ξ)) * f x ξ := by
  simp only [attenTransport, add_sub_cancel_right]
  congr 3
  have := intervalIntegral.integral_comp_sub_left (fun u : ℝ => q (x + u • ξ)) (a := 0) (b := t) t
  simp only [sub_zero, sub_self] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [sub_smul]; congr 1; abel

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **Transport equation with attenuation along characteristics**:
`d/dt u(t, x + tξ, ξ) = -q(x + tξ) u(t, x + tξ, ξ)`. -/
theorem hasDerivAt_attenTransport_char {q : V → ℂ} (hq : Continuous q) (f : V → V → ℂ)
    (t : ℝ) (x ξ : V) :
    HasDerivAt (fun t => attenTransport q f t (x + t • ξ) ξ)
      (-q (x + t • ξ) * attenTransport q f t (x + t • ξ) ξ) t := by
  simp_rw [attenTransport_char]
  have hc : Continuous fun u : ℝ => q (x + u • ξ) := hq.comp (by fun_prop)
  have h1 := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.cexp.mul_const (f x ξ)
  convert h1 using 1
  simp only [Pi.neg_apply]; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Ballistic exit data is the X-ray transform: when the ray of unit speed crosses the whole
support (`T ≥ R + ‖y‖`), the attenuation over `[0, 2T]` is `X q(θ, y)`. -/
theorem attenuation_eq_xray {q : V → ℂ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z, q z ≠ 0 → ‖z‖ ≤ R) {θ : V} (hθ : ‖θ‖ = 1) (y : V) {T : ℝ}
    (hT : R + ‖y‖ < T) : attenuation q (y + T • θ) θ (2 * T) = xray q θ y := by
  have hT0 : 0 < T := by linarith [norm_nonneg y]
  have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ => q (y + u • θ))
    (a := 0) (b := 2 * T) T
  have h2 : T - 2 * T = -T := by ring
  simp only [sub_zero, h2] at h1
  rw [attenuation, xray]
  rw [show (fun s : ℝ => q (y + T • θ - s • θ)) = fun s => q (y + (T - s) • θ) by
    funext s; rw [sub_smul, add_sub_assoc], h1, intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  by_contra hne
  have hb := hR _ hne
  have hu' : T ≤ |u| := by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have : |u| ≤ ‖y + u • θ‖ + ‖y‖ := by
    calc |u| = ‖(y + u • θ) - y‖ := by
          rw [add_sub_cancel_left, norm_smul, hθ, mul_one, Real.norm_eq_abs]
      _ ≤ ‖y + u • θ‖ + ‖y‖ := norm_sub_le _ _
  linarith

/-- A bounded, a.e.-strongly measurable function vanishing off a compact set is integrable. -/
theorem integrable_of_bounded_of_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {F : X → ℂ} (hF : AEStronglyMeasurable F μ)
    {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M) {K : Set X} (hK : IsCompact K) (h0 : ∀ p ∉ K, F p = 0) :
    Integrable F μ :=
  (Measure.integrableOn_of_bounded hK.measure_lt_top.ne hF (ae_of_all _ hM))
    |>.integrable_of_forall_notMem_eq_zero h0

theorem continuous_fourierChar_smul {X : Type*} [TopologicalSpace X] {a : X → ℝ} {g : X → ℂ}
    (ha : Continuous a) (hg : Continuous g) : Continuous fun p => 𝐞 (a p) • g p :=
  (continuous_fourierChar.comp ha).smul hg

/-- **Fourier slice theorem** for the X-ray transform: for `ξ ⊥ ω`, the Fourier transform of `V`
at `ξ` is the integral of `e^{-2πi⟪x, ξ⟫} X V(ω, x)` over the unit slab `0 ≤ ⟪x, ω⟫ ≤ 1`. -/
theorem fourier_eq_slab_xray {q : V → ℂ} (hV : Continuous q) (hVc : HasCompactSupport q)
    {ω ξ : V} (hω : ‖ω‖ = 1) (hξ : ⟪ω, ξ⟫ = 0) :
    𝓕 q ξ = ∫ x, Set.indicator {x : V | ⟪x, ω⟫ ∈ Set.Icc (0 : ℝ) 1}
      (fun x => 𝐞 (-⟪x, ξ⟫) • xray q ω x) x := by
  obtain ⟨R, hR⟩ := hVc.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ y, q y ≠ 0 → ‖y‖ ≤ R := fun y hy => by
    simpa using hR (subset_tsupport q hy)
  obtain ⟨M, hM⟩ := hV.bounded_above_of_compact_support hVc
  set S := {x : V | ⟪x, ω⟫ ∈ Set.Icc (0 : ℝ) 1}
  set G : V → ℝ → ℂ := fun x s => S.indicator (fun x => 𝐞 (-⟪x, ξ⟫) • q (x + s • ω)) x
  set H : ℝ → V → ℂ := fun s y =>
    (Set.Icc (⟪y, ω⟫ - 1) ⟪y, ω⟫).indicator (fun _ => 𝐞 (-⟪y, ξ⟫) • q y) s
  have hS : IsClosed S := isClosed_Icc.preimage (continuous_id.inner continuous_const)
  -- integrability of `G` on `V × ℝ`
  have hGi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
      have he : Function.uncurry G = {p : V × ℝ | ⟪p.1, ω⟫ ∈ Set.Icc (0 : ℝ) 1}.indicator
          (fun p => 𝐞 (-⟪p.1, ξ⟫) • q (p.1 + p.2 • ω)) := by
        funext p; simp only [Function.uncurry, G, Set.indicator, S, Set.mem_ofPred_eq]
      rw [he]
      refine (continuous_fourierChar_smul (by fun_prop) (hV.comp (by fun_prop)))
        |>.aestronglyMeasurable.indicator ?_
      exact (isClosed_Icc.preimage (continuous_fst.inner continuous_const)).measurableSet
    refine integrable_of_bounded_of_compact hm (M := M) (fun p => ?_)
      ((isCompact_closedBall 0 (2 * R + 1)).prod (isCompact_Icc (a := -(R + 1)) (b := R + 1)))
      fun p hp => ?_
    · simp only [Function.uncurry, G, Set.indicator]
      split_ifs
      · rw [Circle.norm_smul]; exact hM _
      · rw [norm_zero]; exact (norm_nonneg _).trans (hM 0)
    · by_contra hne
      simp only [Function.uncurry, G, Set.indicator] at hne
      split_ifs at hne with hpS
      · have hV0 : q (p.1 + p.2 • ω) ≠ 0 := fun h => hne (by rw [h, smul_zero])
        have hy := hsupp _ hV0
        have h1 : |⟪p.1 + p.2 • ω, ω⟫| ≤ R := by
          simpa [hω] using (abs_real_inner_le_norm (p.1 + p.2 • ω) ω).trans (by simpa [hω])
        have h2 : ⟪p.1 + p.2 • ω, ω⟫ = ⟪p.1, ω⟫ + p.2 := by
          simp [inner_add_left, inner_smul_left, hω]
        obtain ⟨hp0, hp1⟩ := hpS
        rw [h2, abs_le] at h1
        have hs : |p.2| ≤ R + 1 := abs_le.2 ⟨by linarith, by linarith⟩
        apply hp; refine ⟨?_, abs_le.1 hs⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖p.1‖ = ‖(p.1 + p.2 • ω) - p.2 • ω‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖p.1 + p.2 • ω‖ + ‖p.2 • ω‖ := norm_sub_le _ _
          _ ≤ R + (R + 1) := by
            rw [norm_smul, hω, mul_one, Real.norm_eq_abs]; exact add_le_add hy hs
          _ = 2 * R + 1 := by ring
      · exact hne rfl
  -- integrability of `H` on `ℝ × V`
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) := by
      have he : Function.uncurry H = {p : ℝ × V | p.1 ∈ Set.Icc (⟪p.2, ω⟫ - 1) ⟪p.2, ω⟫}.indicator
          (fun p => 𝐞 (-⟪p.2, ξ⟫) • q p.2) := by
        funext p; simp only [Function.uncurry, H, Set.indicator, Set.mem_ofPred_eq]
      rw [he]
      refine (continuous_fourierChar_smul (by fun_prop) (hV.comp (by fun_prop)))
        |>.aestronglyMeasurable.indicator ?_
      refine IsClosed.measurableSet ?_
      exact (isClosed_le (by fun_prop) continuous_fst).inter (isClosed_le continuous_fst
        (by fun_prop))
    refine integrable_of_bounded_of_compact hm (M := M) (fun p => ?_)
      ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod (isCompact_closedBall (0 : V) R))
      fun p hp => ?_
    · simp only [Function.uncurry, H, Set.indicator]
      split_ifs
      · rw [Circle.norm_smul]; exact hM _
      · rw [norm_zero]; exact (norm_nonneg _).trans (hM 0)
    · by_contra hne
      simp only [Function.uncurry, H, Set.indicator] at hne
      split_ifs at hne with hpS
      · have hV0 : q p.2 ≠ 0 := fun h => hne (by rw [h, smul_zero])
        have hy := hsupp _ hV0
        have h1 : |⟪p.2, ω⟫| ≤ R := by
          simpa [hω] using (abs_real_inner_le_norm p.2 ω).trans (by simpa [hω])
        obtain ⟨hp0, hp1⟩ := hpS
        rw [abs_le] at h1
        apply hp
        exact ⟨⟨by linarith, by linarith⟩, by simpa using hy⟩
      · exact hne rfl
  -- the computation
  have step1 : (fun x => S.indicator (fun x => 𝐞 (-⟪x, ξ⟫) • xray q ω x) x) =
      fun x => ∫ s, G x s := by
    funext x
    simp only [G, xray, Set.indicator]
    split_ifs
    · simp only [Circle.smul_def]; exact (integral_const_mul _ _).symm
    · simp
  have step3 : ∀ s, ∫ x, G x s = ∫ y, H s y := by
    intro s
    rw [← integral_add_right_eq_self (fun y => H s y) (s • ω)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : ⟪x + s • ω, ω⟫ = ⟪x, ω⟫ + s := by simp [inner_add_left, inner_smul_left, hω]
    have h2 : ⟪x + s • ω, ξ⟫ = ⟪x, ξ⟫ := by simp [inner_add_left, inner_smul_left, hξ]
    simp only [G, H, S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc, h1, h2]
    congr 1
    apply propext; constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  have step5 : ∀ y, ∫ s, H s y = 𝐞 (-⟪y, ξ⟫) • q y := by
    intro y
    simp only [H]
    rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc]
    simp
  rw [step1, integral_integral_swap hGi]
  simp_rw [step3]
  rw [integral_integral_swap hHi]
  simp_rw [step5]
  rfl


omit [MeasurableSpace V] [BorelSpace V] in
/-- In dimension `≥ 2` every `ξ` is orthogonal to some unit vector. -/
theorem exists_unit_perp (hd : 2 ≤ Module.finrank ℝ V) (ξ : V) :
    ∃ ω : V, ‖ω‖ = 1 ∧ ⟪ω, ξ⟫ = 0 := by
  set K := Submodule.span ℝ ((({ξ} : Finset V)) : Set V)
  have hK : Module.finrank ℝ K ≤ 1 := (finrank_span_finset_le_card _).trans (by simp)
  have hsum := K.finrank_add_finrank_orthogonal
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hξ : ξ ∈ K := Submodule.subset_span (by simp)
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · rw [inner_smul_left, real_inner_comm, Submodule.inner_right_of_mem_orthogonal hξ hw]; simp

theorem fourier_sub_eq {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : V) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

/-- Fourier uniqueness for continuous integrable functions. -/
theorem eq_of_fourier_eq {f g : V → ℂ} (hfc : Continuous f) (hgc : Continuous g)
    (hf : Integrable f) (hg : Integrable g) (h : ∀ ξ, 𝓕 f ξ = 𝓕 g ξ) : f = g := by
  have hw0 : 𝓕 (f - g) = 0 := by
    funext ξ
    have := fourier_sub_eq hf hg ξ
    rw [h ξ, sub_self] at this
    exact this
  have hwi : Integrable (𝓕 (f - g)) := by rw [hw0]; exact integrable_zero V ℂ volume
  funext x
  have hx := (hf.sub hg).fourierInv_fourier_eq hwi (hfc.sub hgc).continuousAt (v := x)
  rw [hw0] at hx
  simp [Real.fourierInv_eq] at hx
  exact sub_eq_zero.1 hx.symm

/-- **X-ray uniqueness in dimension `≥ 2`**: the X-ray transform determines a continuous
compactly supported complex attenuation. -/
theorem eq_of_xray_eq (hd : 2 ≤ Module.finrank ℝ V) {q r : V → ℂ} (hq : Continuous q)
    (hqc : HasCompactSupport q) (hr : Continuous r) (hrc : HasCompactSupport r)
    (h : ∀ ω : V, ‖ω‖ = 1 → xray q ω = xray r ω) : q = r := by
  refine eq_of_fourier_eq hq hr (hq.integrable_of_hasCompactSupport hqc)
    (hr.integrable_of_hasCompactSupport hrc) fun ξ => ?_
  obtain ⟨ω, hω, hωξ⟩ := exists_unit_perp hd ξ
  rw [fourier_eq_slab_xray hq hqc hω hωξ, fourier_eq_slab_xray hr hrc hω hωξ, h ω hω]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem exists_support_radius {q : V → ℂ} (hqc : HasCompactSupport q) :
    ∃ R, 0 ≤ R ∧ ∀ z, q z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := hqc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun z hz => ?_⟩
  have := hR (subset_tsupport q hz)
  rw [Metric.mem_closedBall, dist_zero_right] at this
  exact this.trans (le_max_left _ _)

/-- **Transport tomography of absorption and potential**: in dimension `≥ 2`, if two continuous
compactly supported complex attenuations `q = a + iν` produce the same exit attenuation on every
unit-speed ray that crosses the whole support, then they coincide (so both the absorption `a` and
the first-order potential phase `ν` are recovered). -/
theorem eq_of_attenuation_eq (hd : 2 ≤ Module.finrank ℝ V) {q r : V → ℂ} (hq : Continuous q)
    (hqc : HasCompactSupport q) (hr : Continuous r) (hrc : HasCompactSupport r)
    (h : ∀ θ : V, ‖θ‖ = 1 → ∀ y : V, ∀ᶠ T in atTop,
      attenuation q (y + T • θ) θ (2 * T) = attenuation r (y + T • θ) θ (2 * T)) : q = r := by
  obtain ⟨R₁, hR₁0, hR₁⟩ := exists_support_radius hqc
  obtain ⟨R₂, hR₂0, hR₂⟩ := exists_support_radius hrc
  refine eq_of_xray_eq hd hq hqc hr hrc fun θ hθ => funext fun y => ?_
  obtain ⟨T, hT⟩ := ((h θ hθ y).and ((eventually_gt_atTop (R₁ + ‖y‖)).and
    (eventually_gt_atTop (R₂ + ‖y‖)))).exists
  rw [← attenuation_eq_xray hR₁0 hR₁ hθ y hT.2.1, ← attenuation_eq_xray hR₂0 hR₂ hθ y hT.2.2,
    hT.1]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The measured transported field determines the attenuation exponent up to `2πiℤ`; for a real
(pure absorption) attenuation it determines it exactly. -/
theorem attenuation_eq_of_attenTransport_eq {a b : V → ℝ} (f : V → V → ℂ) (t : ℝ) (x ξ : V)
    (hf : f (x - t • ξ) ξ ≠ 0)
    (h : attenTransport (fun z => (a z : ℂ)) f t x ξ =
      attenTransport (fun z => (b z : ℂ)) f t x ξ) :
    attenuation (fun z => (a z : ℂ)) x ξ t = attenuation (fun z => (b z : ℂ)) x ξ t := by
  rw [attenTransport_eq, attenTransport_eq] at h
  have h2 := mul_right_cancel₀ hf h
  simp only [attenuation, intervalIntegral.integral_ofReal] at h2 ⊢
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    Complex.ofReal_inj, Real.exp_eq_exp, neg_inj] at h2
  rw [h2]

end Xray

/-- **Wigner phase-space transport tomography in `ℝᵈ`** (honest core, `V` any finite-dimensional
real inner product space). For integrable wave functions and, in dimension `≥ 2`, continuous
compactly supported complex attenuations `q`, `r` (absorption + first-order potential phase):
1. the Wigner function is real,
2. the free Schrödinger flow transports it exactly along the free shear `x ↦ x - tξ`,
3. a quadratic phase (impulsive linear/harmonic potential) shears it in momentum,
4. its position integral is the momentum density `|𝓕ψ|²`,
5. the position density after free flight is the sheared projection of the initial Wigner
   function (time-of-flight identity),
6. phase-space transport with attenuation solves `d/dt u = -q u` along characteristics, and
7. exit attenuation on rays crossing the support determines `q`. -/
theorem wignerPhaseSpaceTransportTomographyND (hd : 2 ≤ Module.finrank ℝ V) {q r : V → ℂ}
    (hq : Continuous q) (hqc : HasCompactSupport q) (hr : Continuous r)
    (hrc : HasCompactSupport r) :
    (∀ (ψ : V → ℂ) (x ξ : V), conj (wigner ψ x ξ) = wigner ψ x ξ) ∧
    (∀ (t : ℝ) (φ : V → ℂ) (x ξ : V),
      wignerMom (freeProp t φ) x ξ = wignerMom φ (x - t • ξ) ξ) ∧
    (∀ (ψ : V → ℂ) (b : V) (c : ℝ) (x ξ : V),
      wigner (fun z => 𝐞 (⟪b, z⟫ + c * ‖z‖ ^ 2 / 2) • ψ z) x ξ =
        wigner ψ x (ξ - b - c • x)) ∧
    (∀ ψ : V → ℂ, Integrable ψ → ∀ ξ, ∫ x, wigner ψ x ξ = ((‖𝓕 ψ ξ‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ φ : V → ℂ, Integrable φ → ∀ (t : ℝ) (x : V),
      ((‖𝓕⁻ (freeProp t φ) x‖ ^ 2 : ℝ) : ℂ) = ∫ ξ, wignerMom φ (x - t • ξ) ξ) ∧
    (∀ (f : V → V → ℂ) (t : ℝ) (x ξ : V),
      HasDerivAt (fun t => attenTransport q f t (x + t • ξ) ξ)
        (-q (x + t • ξ) * attenTransport q f t (x + t • ξ) ξ) t) ∧
    ((∀ θ : V, ‖θ‖ = 1 → ∀ y : V, ∀ᶠ T in atTop,
      attenuation q (y + T • θ) θ (2 * T) = attenuation r (y + T • θ) θ (2 * T)) → q = r) :=
  ⟨conj_wigner, wignerMom_freeProp, wigner_quadPhase, fun _ hψ => integral_wigner_position hψ,
    fun _ hφ => norm_sq_fourierInv_freeProp hφ, hasDerivAt_attenTransport_char hq,
    eq_of_attenuation_eq hd hq hqc hr hrc⟩

end MathlibExt.Analysis.Scattering.WignerPhaseSpaceTransportTomographyND
