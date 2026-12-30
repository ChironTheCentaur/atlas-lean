/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D

/-!
# Uniform ellipticity of the bent-ray tangent 2-tensor symbol with the shifted penalty (BR-10f T3)

PARTIAL. Stacked on #1582 (`BentRayTangentTensorSymbol3D`). The target (Wave 125, BR-10f-T2 on the
board) is
`c₀ / √(1 + ‖ξ‖²) · ‖H‖²_F ≤ Re Q_tan(ξ, H) + ‖H (ξ + i c e₃)‖² / (1 + ‖ξ‖²)^{3/2}`
for `ψ ≡ 1`, with `c₀` depending on `c`, on the `BendBounds` constants `α₀, α₁` and on the frame.

## Main results (so far)
* `BendBounds.tanG_eq_mul`: `G(θ) = m₀ · P(θ)`, where `P(θ) = p₀ + p₁ μ + p₂ (μ² + w)` is the
  quadratic `⟨H D, D⟩` averaged against the complex Gaussian of mean `μ = 2πiη/(1 - 2πiξ₃)` and
  variance `w = 2α/(1 - 2πiξ₃)`.
* `normSq_mom0`: `|m₀|² = 4πα/√(1 + 4π²ξ₃²) · e^{-2π²η²/(α(1 + 4π²ξ₃²))}`.
* `BendBounds.tangentBpSymbol_one_eq_wt`: hence
  `Q_tan(ξ, H) = ∫₀^{2π} wt(θ) |P(θ)|² dθ` with the explicit weight
  `wt = 2π/√(1 + 4π²ξ₃²) · e^{-2π²η²/(α(1 + 4π²ξ₃²))}`.

## Not yet done
* The large-`ξ` window estimate, the small-`ξ` regime, and the uniform constant.
* The cut-off `ψ`: only `ψ ≡ 1` is treated.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D

open MeasureTheory Real Set Filter
open MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

theorem one_sub_ne (ζ : ℝ) : (1 - 2 * π * Complex.I * ζ : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

/-- `1 + 4π²ζ² = |1 - 2πiζ|²`. -/
theorem normSq_one_sub (ζ : ℝ) :
    Complex.normSq (1 - 2 * π * Complex.I * ζ) = 1 + 4 * π ^ 2 * ζ ^ 2 := by
  rw [Complex.normSq_apply]; simp; ring

/-- The mean of the complex Gaussian: `μ = 2πiη/(1 - 2πiζ)`. -/
def tMu (η ζ : ℝ) : ℂ := 2 * π * Complex.I * η / (1 - 2 * π * Complex.I * ζ)

/-- The variance: `w = 2a/(1 - 2πiζ)`. -/
def tW (a ζ : ℝ) : ℂ := 2 * a / (1 - 2 * π * Complex.I * ζ)

theorem neg_gC_div {a : ℝ} (ha : 0 < a) (η ζ : ℝ) :
    -gC a η / (2 * gB a ζ) = tMu η ζ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 := one_sub_ne ζ
  have e : (-1 + 2 * π * Complex.I * ζ : ℂ) = -(1 - 2 * π * Complex.I * ζ) := by ring
  rw [gC, gB, tMu, e]; field_simp; ring

theorem neg_inv_two_gB {a : ℝ} (ha : 0 < a) (ζ : ℝ) :
    -1 / (2 * gB a ζ) = tW a ζ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 := one_sub_ne ζ
  have e : (-1 + 2 * π * Complex.I * ζ : ℂ) = -(1 - 2 * π * Complex.I * ζ) := by ring
  rw [gB, tW, e]; field_simp; ring

theorem gC_mul_tW {a : ℝ} (ha : 0 < a) (η ζ : ℝ) : gC a η * tW a ζ = tMu η ζ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [gC, tW, tMu]; field_simp

theorem ofReal_one_add (ζ : ℝ) : (((1 + 4 * π ^ 2 * ζ ^ 2 : ℝ)) : ℂ) =
    (1 - 2 * π * Complex.I * ζ) * (1 + 2 * π * Complex.I * ζ) := by
  push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem inv_one_sub (ζ : ℝ) : (1 - 2 * π * Complex.I * ζ : ℂ)⁻¹ =
    (1 + 2 * π * Complex.I * ζ) / ((1 + 4 * π ^ 2 * ζ ^ 2 : ℝ) : ℂ) := by
  have h1 := one_sub_ne ζ
  have h3 : (1 + 2 * π * Complex.I * ζ : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [ofReal_one_add]; field_simp

theorem exponent_eq {a : ℝ} (ha : 0 < a) (η ζ : ℝ) :
    -(gC a η ^ 2 / (4 * gB a ζ)) =
      (-(π ^ 2 * η ^ 2) / a : ℂ) * (1 + 2 * π * Complex.I * ζ) /
        ((1 + 4 * π ^ 2 * ζ ^ 2 : ℝ) : ℂ) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 := one_sub_ne ζ
  have e : (-1 + 2 * π * Complex.I * ζ : ℂ) = -(1 - 2 * π * Complex.I * ζ) := by ring
  have step : -(gC a η ^ 2 / (4 * gB a ζ)) =
      (-(π ^ 2 * η ^ 2) / a : ℂ) * (1 - 2 * π * Complex.I * ζ)⁻¹ := by
    rw [gC, gB, e]; field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [step, inv_one_sub, mul_div_assoc]

theorem exponent_re {a : ℝ} (ha : 0 < a) (η ζ : ℝ) :
    (-(gC a η ^ 2 / (4 * gB a ζ))).re = -(π ^ 2 * η ^ 2 / (a * (1 + 4 * π ^ 2 * ζ ^ 2))) := by
  rw [exponent_eq ha, Complex.div_ofReal_re]
  have : (-(π ^ 2 * η ^ 2) / a : ℂ) = ((-(π ^ 2 * η ^ 2) / a : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  simp
  field_simp

theorem norm_pi_div_neg_gB {a : ℝ} (ha : 0 < a) (ζ : ℝ) :
    ‖(π : ℂ) / -gB a ζ‖ = 4 * π * a / √(1 + 4 * π ^ 2 * ζ ^ 2) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 := one_sub_ne ζ
  have e : (π : ℂ) / -gB a ζ = ((4 * π * a : ℝ) : ℂ) / (1 - 2 * π * Complex.I * ζ) := by
    rw [gB, show (-1 + 2 * π * Complex.I * ζ : ℂ) = -(1 - 2 * π * Complex.I * ζ) by ring]
    push_cast; field_simp
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    Complex.norm_def, normSq_one_sub]

theorem normSq_mom0 {a : ℝ} (ha : 0 < a) (η ζ : ℝ) :
    Complex.normSq (mom0 (gB a ζ) (gC a η)) =
      4 * π * a / √(1 + 4 * π ^ 2 * ζ ^ 2) *
        Real.exp (-(2 * π ^ 2 * η ^ 2 / (a * (1 + 4 * π ^ 2 * ζ ^ 2)))) := by
  rw [Complex.normSq_eq_norm_sq, mom0, norm_mul, mul_pow, Complex.norm_exp, exponent_re ha,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
    norm_pi_div_neg_gB ha, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- `P(θ) = p₀ + p₁ μ + p₂ (μ² + w)`: the quadratic `⟨H D, D⟩` averaged against the complex
Gaussian of mean `μ` and variance `w`. -/
def tP (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) : ℂ :=
  let μ := tMu (etaTh A ξ θ) (ξ 2)
  (bil H (anisoDir A θ 0) (anisoDir A θ 0) : ℂ) +
    ((bil H (anisoDir A θ 0) e3 + bil H e3 (anisoDir A θ 0) : ℝ) : ℂ) * μ +
    (H 2 2 : ℂ) * (μ ^ 2 + tW (α θ) (ξ 2))

/-- The angular weight `2π/√(1 + 4π²ξ₃²) · e^{-2π² η²/(α (1 + 4π²ξ₃²))}`. -/
def tWt (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) : ℝ :=
  2 * π / √(1 + 4 * π ^ 2 * ξ 2 ^ 2) *
    Real.exp (-(2 * π ^ 2 * etaTh A ξ θ ^ 2 / (α θ * (1 + 4 * π ^ 2 * ξ 2 ^ 2))))

namespace BendBounds
variable {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
include hα

theorem tanG_eq_mul (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (θ : ℝ) :
    tanG α A ξ H θ = mom0 (gB (α θ) (ξ 2)) (gC (α θ) (etaTh A ξ θ)) * tP α A ξ H θ := by
  have ha := hα.pos' θ
  have h := MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.BendBounds.tanG_eq
    hα A ξ H θ
  simp only at h
  rw [h, neg_gC_div ha]
  have hw : ∀ X : ℂ, -X / (2 * gB (α θ) (ξ 2)) = X * tW (α θ) (ξ 2) := by
    intro X; rw [← neg_inv_two_gB ha]; ring
  rw [hw, tP]
  simp only
  rw [← gC_mul_tW ha (etaTh A ξ θ) (ξ 2)]
  push_cast; ring

theorem tangentBpSymbol_one_eq_wt (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    tangentBpSymbol α (fun _ => 1) A ξ H =
      ((∫ θ in Ioc 0 (2 * π), tWt α A ξ θ * Complex.normSq (tP α A ξ H θ) : ℝ) : ℂ) := by
  rw [MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D.BendBounds.tangentBpSymbol_one_eq
    hα]
  refine congrArg (fun x : ℝ => (x : ℂ)) (setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_)
  have ha := hα.pos' θ
  rw [tanG_eq_mul hα, Complex.normSq_mul, normSq_mom0 ha, tWt]
  field_simp
  ring

end BendBounds

end MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D
