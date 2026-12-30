/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D
public import MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
public import MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D

/-!
# Single-box coercivity of the frozen launch operator plus two small remainders (BR-11d-1)

BR-11d-1. On one box, the curved operator is to be the frozen launch operator `N` plus two
remainders: `N_{Re b}`, the line operator with a smooth real angular amplitude (#1575), and `R`,
a kernel operator with amplitude `C¹` off the diagonal (#1550). BR-11f (in #1549's stack) proves
`c ∫ |𝓕f|² / ⟨ξ⟩ ≤ Re⟨f, N f⟩` with `c = gaussConst α₀ / 2 / √(1 + |A'|²)`, and #1575, #1550
bound the remainders by `ε ∫ |𝓕f|² / √(λ + π²|ξ|²)`. This file adds them up.

* `weightRatio`, `weightRatio_mul_le`, `integral_div_halfWeight_le`:
  `√(λ + π²|ξ|²) ≥ √min(λ, π²) ⟨ξ⟩`, so the `H^{-1/2}_λ` norm is at most `min(λ, π²)^{-1/2}` times
  the `H^{-1/2}` norm.
* `absorb_le`, `absorb_dual_le`: abstract absorption, on real numbers.
* `re_integral_ampOp_eq_adj_trunc`, `re_integral_ampOp_eq_re_ampForm`: for a finite truncation
  the far-end operator is the adjoint (#1542's `factOp_adjoint`), and in the limit over modes
  `Re⟨f, N_{Re b} f⟩` is the real part of #1575's symmetric form, so #1575's bound applies to it.
* `boxForm`: `Re⟨f, N f⟩ + Re⟨f, N_{Re b} f⟩ + r f`, for any remainder form `r`.
* `boxForm_coercive_of`: if `unifConst + ε_d ≤ (c/2) √min(λ, π²)`, then
  `(c/2) ∫ |𝓕f|² / ⟨ξ⟩ ≤ boxForm f` and `(c/2) |∫ φ̄ f|² ≤ ‖φ‖²_{H¹} boxForm f`.
* Headline `exists_box_coercive`: the same with BR-11f's cut-off and constant, for all bendings
  and frames. `boxForm_coercive_offDiag`: #1550's operator gives the remainder form `r`.

## Scope

The smallness condition is stated with both constants explicit. It is not automatic, and at a
fixed `λ` it does not follow from a small box:
- `min(λ, π²)` means that a large `λ` does not loosen the threshold past `λ = π²`;
- #1575's `unifConst` has a gradient term `∝ G₁ / √(λ κ_min)` with no factor `L`, so it is small
  only for small `G₁` or large `λ`; its other terms are `O(√λ L G₁)`;
- #1550's constant is `12π L' √(λ (3 L' C₀)² + 3 (C₁ + 4MC₀ + 2C₀)² / 4)`, small for small `L'`
  at fixed `λ` and `C₁`.
So the condition needs `λ` large and `L`, `L'` small against `λ`, or small amplitudes. By the two
scalings above (prose, not a theorem here), tying `λ ≈ 1/L` balances #1575's terms at about
`G₁ √L`, so a small box may suffice; this assumes that `κ_min`, `K` and the weight norm of `χ`
do not degrade as `λ` grows, which is not checked. Whether the curved remainders on a box
(BR-11a-7) meet it is not decided here; `λ` is a parameter of #1575's
weight, so it has to be the one the split produces.

Only `Re b` is handled: for a complex amplitude the symmetric part of `N_{i·Im b}` is not zero, and
`Im b` is not covered (#1575). The frame `A` of `N_{Re b}` and the launch frame `A'` of `N` are
independent parameters here; a use on a box must instantiate them with the same frame.

Everything is for Schwartz `f`; the extension to `L²` (as #1549 does for `N`) is not done. The
box is a single one: summing over boxes needs the box commutator (BR-11g-4b). The hypotheses of
#1575 (`hcT`, `hsupp`, `h₀`, `hχ`, `hconv`) are carried unchanged. Mathematics classical
(absorption of small perturbations); first formalization here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LocalBoxCurvedCoercivityAssembly3D

open MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D
open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MeasureTheory Real SchwartzMap
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate ContDiff
open Filter Topology

local notation "L2" => Lp (α := E3) ℂ 2

/-! ### Abstract absorption -/

/-- The constant `√min(λ, π²)` comparing the two weights. -/
noncomputable def weightRatio (lam : ℝ) : ℝ := √(min lam (π ^ 2))

theorem weightRatio_pos {lam : ℝ} (hlam : 0 < lam) : 0 < weightRatio lam :=
  Real.sqrt_pos.2 (lt_min hlam (by positivity))

theorem weightRatio_mul_le {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    weightRatio lam * √(1 + ‖ξ‖ ^ 2) ≤ halfWeight lam ξ := by
  unfold weightRatio halfWeight
  rw [← Real.sqrt_mul (le_min hlam.le (by positivity))]
  refine Real.sqrt_le_sqrt ?_
  have h1 : min lam (π ^ 2) ≤ lam := min_le_left _ _
  have h2 : min lam (π ^ 2) ≤ π ^ 2 := min_le_right _ _
  have h3 : 0 ≤ ‖ξ‖ ^ 2 := by positivity
  nlinarith

theorem integral_div_halfWeight_le {lam : ℝ} (hlam : 0 < lam) {g : E3 → ℂ}
    (hg : Integrable fun ξ => ‖g ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2)) :
    ∫ ξ, ‖g ξ‖ ^ 2 / halfWeight lam ξ ≤
      (weightRatio lam)⁻¹ * ∫ ξ, ‖g ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) := by
  have hr := weightRatio_pos hlam
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ξ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (hg.const_mul _) (Filter.Eventually.of_forall fun ξ => ?_)
  have hj : 0 < √(1 + ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hw := weightRatio_mul_le hlam ξ
  have hpos : 0 < weightRatio lam * √(1 + ‖ξ‖ ^ 2) := mul_pos hr hj
  calc ‖g ξ‖ ^ 2 / halfWeight lam ξ ≤ ‖g ξ‖ ^ 2 / (weightRatio lam * √(1 + ‖ξ‖ ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hw
    _ = (weightRatio lam)⁻¹ * (‖g ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2)) := by
        field_simp

/-- **Abstract absorption.** A main part coercive in `H^{-1/2}` (weight `⟨ξ⟩`) plus a remainder
bounded by `ε` in `H^{-1/2}_λ` (weight `√(λ + π²|ξ|²)`) stays coercive, with half the constant,
when `ε ≤ (c/2) √min(λ, π²)`. -/
theorem absorb_le {c ε X Y N R : ℝ} {lam : ℝ} (hlam : 0 < lam) (hX : 0 ≤ X)
    (hY : Y ≤ (weightRatio lam)⁻¹ * X) (hN : c * X ≤ N) (hR : |R| ≤ ε * Y) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c / 2 * weightRatio lam) : c / 2 * X ≤ N + R := by
  have hr := weightRatio_pos hlam
  have h1 : ε * Y ≤ ε * ((weightRatio lam)⁻¹ * X) := mul_le_mul_of_nonneg_left hY hε0
  have h2 : ε * ((weightRatio lam)⁻¹ * X) ≤ c / 2 * X := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hX
    rw [← div_eq_mul_inv, div_le_iff₀ hr]; exact hε
  have h3 := neg_abs_le R
  linarith

/-- The same in the norm dual to `H¹`, from `|∫ φ̄ f|² ≤ X · H`. -/
theorem absorb_dual_le {c ε X Y N R P H : ℝ} {lam : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (hX : 0 ≤ X) (hP : P ≤ X * H) (hH : 0 ≤ H)
    (hY : Y ≤ (weightRatio lam)⁻¹ * X) (hN : c * X ≤ N) (hR : |R| ≤ ε * Y) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c / 2 * weightRatio lam) : c / 2 * P ≤ H * (N + R) := by
  have h := absorb_le hlam hX hY hN hR hε0 hε
  calc c / 2 * P ≤ c / 2 * (X * H) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = H * (c / 2 * X) := by ring
    _ ≤ H * (N + R) := mul_le_mul_of_nonneg_left h hH


/-! ### The far-end operator is the adjoint, and the assembly -/

section Assembly

variable {P : ℝ} (hP : 0 < P) {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
  {b : E3 → ℝ → ℝ → ℂ} {db : E3 → ℝ → ℝ → E3 →L[ℝ] ℂ} {G₁ L : ℝ}
  (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) {z₀ : E3} (h₀ : ∀ θ s, b z₀ θ s = 0)
  (hL : 0 ≤ L) (hsupp : ∀ z, L < ‖z - z₀‖ → ∀ θ s, b z θ s = 0)
  (hcT : ∀ q, (ampCoef hP b q).HasTemperateGrowth) (A : Matrix (Fin 2) (Fin 2) ℝ)

include h hcT in
/-- For a finite truncation, `T_S*` is the adjoint of `T_S`, so the two pairings have the same
real part. -/
theorem re_integral_ampOp_eq_adj_trunc (S : Finset (ℤ × ℤ)) (f : 𝓢(E3, ℂ)) :
    (∫ x, conj (f x) * ampOp A lam κ χ (realAmp hP b S) f x).re =
      (∫ x, conj (f x) * adjAmpOp A lam κ χ (realAmp hP b S) f x).re := by
  have e1 : (fun x => conj (f x) * ampOp A lam κ χ (realAmp hP b S) f x) = fun x =>
      conj (f x) * factOp lam κ χ A (realIdx S) (realCoef (ampCoef hP b)) (realPhi P)
        (f : E3 → ℂ) x := by
    funext x
    rw [factOp_eq_ampOp h A _ (fun i => continuous_realPhi P i) (fun i => abs_realPhi_le P i)]
    rfl
  have e2 : (fun x => conj (f x) * adjAmpOp A lam κ χ (realAmp hP b S) f x) = fun x =>
      conj (f x) * AnisoAdm.factAdj (lam := lam) (κ := κ) (χ := χ) A (realIdx S)
        (realCoef (ampCoef hP b)) (realPhi P) f x := by
    funext x
    rw [factAdj_eq_adjAmpOp h A _ (fun i => continuous_realPhi P i) (fun i => abs_realPhi_le P i)
      (fun i => realCoef_temperate hcT i)]
    rfl
  rw [e1, e2, AnisoAdm.factOp_adjoint h (realIdx S) (fun i => continuous_realPhi P i)
    (fun i => abs_realPhi_le P i) (fun i => realCoef_temperate hcT i) A f f]
  have e3 : (∫ x, conj (AnisoAdm.factAdj (lam := lam) (κ := κ) (χ := χ) A (realIdx S)
      (realCoef (ampCoef hP b)) (realPhi P) f x) * f x) =
      conj (∫ x, conj (f x) * AnisoAdm.factAdj (lam := lam) (κ := κ) (χ := χ) A (realIdx S)
        (realCoef (ampCoef hP b)) (realPhi P) f x) := by
    rw [← integral_conj]; congr 1; funext x; simp [mul_comm]
  rw [e3, Complex.conj_re]

include h H D h₀ hL hsupp hcT in
/-- **The far-end operator is the adjoint in the limit**: `Re⟨f, N_{Re b} f⟩` is the real part of
#1575's symmetric form. -/
theorem re_integral_ampOp_eq_re_ampForm (hχ : ∀ s, P ≤ |s| → χ s = 0)
    (hconv : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
      HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s)) (f : 𝓢(E3, ℂ)) :
    (∫ x, conj (f x) * ampOp A lam κ χ (fun x θ s => (b x θ s).re) f x).re =
      (ampForm A lam κ χ (fun x θ s => (b x θ s).re) f).re := by
  have hc := continuous_realAmp hP hcT
  have hb := abs_realAmp_le hP H D h₀ hL hsupp
  have hl : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
      Tendsto (fun S => realAmp hP b S x θ s) atTop (𝓝 (b x θ s).re) :=
    fun x θ s hθ hs => tendsto_realAmp hP (hconv x θ s hθ hs)
  have hT1 := tendsto_integral_conj_amp h A hχ hc hb hl
    (y := fun x _ => x) continuous_fst f
  have hT2 := tendsto_integral_conj_amp h A hχ hc hb hl
    (y := fun x p => x + p.2.2 • anisoDir A p.1 p.2.1) (continuous_shift2 A) f
  have h1 := (Complex.continuous_re.tendsto _).comp hT1
  have h2 := (Complex.continuous_re.tendsto _).comp hT2
  have heq : (fun S => (∫ x, conj (f x) * ampOp A lam κ χ (realAmp hP b S) f x).re) =
      fun S => (∫ x, conj (f x) * adjAmpOp A lam κ χ (realAmp hP b S) f x).re :=
    funext fun S => re_integral_ampOp_eq_adj_trunc hP h hcT A S f
  have h1' : Tendsto (fun S => (∫ x, conj (f x) * ampOp A lam κ χ (realAmp hP b S) f x).re)
      atTop (𝓝 (∫ x, conj (f x) * ampOp A lam κ χ (fun x θ s => (b x θ s).re) f x).re) := h1
  have h2' : Tendsto (fun S => (∫ x, conj (f x) * adjAmpOp A lam κ χ (realAmp hP b S) f x).re)
      atTop (𝓝 (∫ x, conj (f x) * adjAmpOp A lam κ χ (fun x θ s => (b x θ s).re) f x).re) := h2
  rw [heq] at h1'
  have hlim := tendsto_nhds_unique h1' h2'
  have hre : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = z.re / 2 := fun z => by
    simp [Complex.mul_re]; ring
  unfold ampForm
  rw [mul_add, Complex.add_re, hre, hre, ← hlim]
  ring

/-- The real part of the form of `A = N + N_a + R`: the frozen launch operator `N`, the line
operator `N_a` with real amplitude `a` (#1575), and a remainder whose real form is `r f`
(for #1550's operator `R` on `L²`, `r f = Re⟨R f, f⟩`). -/
def boxForm (α ψ : ℝ → ℝ) (A' : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (κ χ : ℝ → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (a : E3 → ℝ → ℝ → ℝ) (r : 𝓢(E3, ℂ) → ℝ) (f : 𝓢(E3, ℂ)) :
    ℝ :=
  (∫ z, conj (f z) * launchOp α ψ A' f z).re + (∫ x, conj (f x) * ampOp A lam κ χ a f x).re + r f

theorem integrable_div_sqrt (f : 𝓢(E3, ℂ)) :
    Integrable fun ξ => ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) :=
  integrable_div_jbr (𝓕 f)

theorem unifConst_nonneg (lam κm K a₀ P G₁ L : ℝ) (κ χ : ℝ → ℝ) :
    0 ≤ unifConst lam κm K a₀ P G₁ L κ χ :=
  Real.sqrt_nonneg _

/-- #1575's constant is linear in the gradient bound `G₁`. -/
theorem unifConst_mul {δ : ℝ} (hδ : 0 ≤ δ) (lam κm K a₀ P G₁ L : ℝ) (κ χ : ℝ → ℝ) :
    unifConst lam κm K a₀ P (δ * G₁) L κ χ = δ * unifConst lam κm K a₀ P G₁ L κ χ := by
  have key : ∀ X : ℝ, δ * √X = √(δ ^ 2 * X) := fun X => by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ]
  unfold unifConst
  rw [key]
  congr 1
  ring

include h H D h₀ hL hsupp hcT in
/-- **Single-box coercivity, given the main part.** If `N` is coercive in `H^{-1/2}` with constant
`c`, and the two remainder constants satisfy `unifConst + ε_d ≤ (c/2) √min(λ, π²)`, then
`A = N + N_{Re b} + R` is coercive with constant `c/2`, also in the norm dual to `H¹`. -/
theorem boxForm_coercive_of (hχ : ∀ s, P ≤ |s| → χ s = 0)
    (hconv : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
      HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s))
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {c εd : ℝ} (hc : 0 ≤ c) {α ψ : ℝ → ℝ} {A' : Matrix (Fin 2) (Fin 2) ℝ}
    (hN : ∀ f : 𝓢(E3, ℂ), c * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * launchOp α ψ A' f z).re)
    {r : 𝓢(E3, ℂ) → ℝ} (hR : ∀ f : 𝓢(E3, ℂ), |r f| ≤
      εd * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ) (hεd : 0 ≤ εd)
    (hsmall : unifConst lam κm K a₀ P G₁ L κ χ + εd ≤ c / 2 * weightRatio lam)
    (f : 𝓢(E3, ℂ)) :
    c / 2 * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
        boxForm α ψ A' lam κ χ A (fun x θ s => (b x θ s).re) r f ∧
      ∀ φ : 𝓢(E3, ℂ), c / 2 * ‖∫ x, conj (φ x) * f x‖ ^ 2 ≤
        ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) *
          boxForm α ψ A' lam κ χ A (fun x θ s => (b x θ s).re) r f := by
  have hlam := h.lam_pos
  have hX : 0 ≤ ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) :=
    integral_nonneg fun ξ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hY := integral_div_halfWeight_le hlam (integrable_div_sqrt f)
  have hb := norm_ampForm_le_halfSobolev hP h H D h₀ hL hsupp hcT A hχ hconv ha₀ hA f
  have hre := re_integral_ampOp_eq_re_ampForm hP h H D h₀ hL hsupp hcT A hχ hconv f
  have hRb : |(∫ x, conj (f x) * ampOp A lam κ χ (fun x θ s => (b x θ s).re) f x).re +
      r f| ≤ (unifConst lam κm K a₀ P G₁ L κ χ + εd) *
        ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
    rw [hre, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans hb) (hR f))
  have hε0 := add_nonneg (unifConst_nonneg lam κm K a₀ P G₁ L κ χ) hεd
  refine ⟨?_, fun φ => ?_⟩
  · have := absorb_le hlam hX hY (hN f) hRb hε0 hsmall
    unfold boxForm; linarith
  · have hH : 0 ≤ (∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2 :=
      add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
    have := absorb_dual_le hlam hc hX (norm_integral_conj_mul_sq_le f φ) hH hY (hN f) hRb hε0
      hsmall
    unfold boxForm; rw [← add_assoc] at this; exact this

include h H D h₀ hL hsupp hcT in
/-- **Headline (BR-11d-1).** For all bendings `α₀ ≤ α ≤ α₁` and all large launch radii there is
one cut-off `ψ` such that, for every frame `A'` and every remainder form `r` bounded by `ε_d` in
`H^{-1/2}_λ`, the smallness condition `unifConst + ε_d ≤ (c/2) √min(λ, π²)` with
`c = gaussConst α₀ / 2 / √(1 + |A'|²)` makes `N + N_{Re b} + r` coercive with constant `c/2`, in
`H^{-1/2}` and in the norm dual to `H¹`. -/
theorem exists_box_coercive {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁)
    (hχ : ∀ s, P ≤ |s| → χ s = 0)
    (hconv : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
      HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s))
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A' : Matrix (Fin 2) (Fin 2) ℝ)
        (r : 𝓢(E3, ℂ) → ℝ) (εd : ℝ), (∀ f : 𝓢(E3, ℂ), |r f| ≤
          εd * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ) → 0 ≤ εd →
        unifConst lam κm K a₀ P G₁ L κ χ + εd ≤
          gaussConst α₀ / 2 / √(1 + frobSq A') / 2 * weightRatio lam →
        ∀ f : 𝓢(E3, ℂ),
          gaussConst α₀ / 2 / √(1 + frobSq A') / 2 *
              ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
            boxForm α ψ A' lam κ χ A (fun x θ s => (b x θ s).re) r f ∧
          ∀ φ : 𝓢(E3, ℂ), gaussConst α₀ / 2 / √(1 + frobSq A') / 2 *
              ‖∫ x, conj (φ x) * f x‖ ^ 2 ≤
            ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) *
              boxForm α ψ A' lam κ χ A (fun x θ s => (b x θ s).re) r f := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_elliptic hα₀ h01
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, h2, h3, h4, fun α hα A' r εd hR hεd hsmall f => ?_⟩
  have hc : 0 ≤ gaussConst α₀ / 2 / √(1 + frobSq A') :=
    div_nonneg (half_pos (gaussConst_pos hα₀)).le (Real.sqrt_nonneg _)
  exact boxForm_coercive_of hP h H D h₀ hL hsupp hcT A hχ hconv ha₀ hA hc (h5 α hα A') hR hεd
    hsmall f

include h H D h₀ hL hsupp hcT in
/-- **With #1550's remainder.** An amplitude `a(x, y)` known off the diagonal in a ball `B(z₁, L')`,
cut off by `χ'(x) χ'(y)`, gives an operator `R` on `L²` whose form satisfies the hypothesis of
`boxForm_coercive_of` with `ε_d = 12π L' √(λ(3L'C₀)² + 3(C₁ + 4MC₀ + 2C₀)²/4)`. Only the
`H^{-1/2}` conclusion is restated; the `H¹`-dual one is `boxForm_coercive_of` with the same `R`. -/
theorem boxForm_coercive_offDiag (hχ : ∀ s, P ≤ |s| → χ s = 0)
    (hconv : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
      HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s))
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {c : ℝ} (hc : 0 ≤ c) {α ψ : ℝ → ℝ} {A' : Matrix (Fin 2) (Fin 2) ℝ}
    (hN : ∀ f : 𝓢(E3, ℂ), c * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * launchOp α ψ A' f z).re)
    {χ' : E3 → ℝ} {a : E3 × E3 → ℝ} {z₁ : E3} {C₀ C₁ L' M : ℝ}
    (hL' : 0 < L') (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M)
    (hχ' : ContDiff ℝ 1 χ') (hχ'1 : ∀ x, |χ' x| ≤ 1) (hχ'd : ∀ x, ‖fderiv ℝ χ' x‖ ≤ M / L')
    (hχ's : tsupport χ' ⊆ Metric.ball z₁ L')
    (ha : ∀ p : E3 × E3, p.1 ∈ Metric.ball z₁ L' → p.2 ∈ Metric.ball z₁ L' → p.1 ≠ p.2 →
      |a p| ≤ C₀ * ‖p.1 - p.2‖ ∧ ContDiffAt ℝ 1 a p ∧ ‖fderiv ℝ a p‖ ≤ C₁)
    (hsmall : unifConst lam κm K a₀ P G₁ L κ χ +
        12 * π * L' * √(lam * (3 * L' * C₀) ^ 2 + 3 * (C₁ + 4 * M * C₀ + 2 * C₀) ^ 2 / 4) ≤
      c / 2 * weightRatio lam) :
    ∃ R : L2 →L[ℂ] L2,
      (∀ u : L2, R u =ᵐ[volume]
        fun x => ∫ y, ((χ' x * χ' y * a (x, y) * (‖x - y‖ ^ 2)⁻¹ : ℝ) : ℂ) * u y) ∧
      ∀ f : 𝓢(E3, ℂ),
        c / 2 * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
          boxForm α ψ A' lam κ χ A (fun x θ s => (b x θ s).re)
            (fun g => (⟪R (g.toLp 2), g.toLp 2⟫).re) f := by
  obtain ⟨R, hRk, hR⟩ := exists_op_cutAmp_absorbed hL' hC₀ hC₁ hM h.lam_pos hχ' hχ'1 hχ'd hχ's ha
  refine ⟨R, hRk, fun f => ?_⟩
  have hεd : 0 ≤ 12 * π * L' *
      √(lam * (3 * L' * C₀) ^ 2 + 3 * (C₁ + 4 * M * C₀ + 2 * C₀) ^ 2 / 4) := by positivity
  exact (boxForm_coercive_of hP h H D h₀ hL hsupp hcT A hχ hconv ha₀ hA hc hN hR hεd hsmall f).1

end Assembly

end MathlibExt.Analysis.Scattering.LocalBoxCurvedCoercivityAssembly3D
