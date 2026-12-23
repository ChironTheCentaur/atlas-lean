/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D

/-!
# Caro–Rogers Proposition 4.1 on `𝓢(ℝ³)` (AH74, multiplier rung 3b)

For the convex Carleman weight `φ(x) = τ x₂ + M x₂² / 2` the conjugated operator
`P_φ = crPPhi τ M` splits as `A + B` with `A = -Δ - φ'²` symmetric and `B = 2 φ' ∂₂ + M`
(`φ' = τ + M x₂`). This file proves, for Schwartz functions on `ℝ³`,

* the integration-by-parts identity (`norm_crPPhi_sq`)
  `‖P_φ w‖² = ‖A w‖² + ‖B w‖² + 4 M ‖∂₂ w‖² + 4 M ‖φ' w‖²`;
* the Plancherel form of the `Y¹` norm (`crY_one_sq`)
  `‖w‖²_{Y¹} = M⁻¹ ‖(Δ + τ²) w‖² + M⁻¹ τ² ‖∂₂ w‖² + M τ² ‖w‖²`;
* Caro–Rogers, arXiv:1411.8001, Proposition 4.1 (`crY_one_le_crPPhi`): if `M, R ≥ 1`,
  `τ > 2 M R` and `w` vanishes where `|x₂| > R`, then `‖w‖_{Y¹} ≤ √50 · R · ‖P_φ w‖_{L²}`.

The real pairing `rpair f g = ∫ ⟪f x, g x⟫_ℝ` carries all integrations by parts, and every
`L²` inequality is proved pointwise and then integrated, so no algebra happens inside `Lp`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian
open scoped SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the real `L²` pairing on `𝓢(ℝ³, ℂ)` -/

section Pairing

/-- The real part of the `L²` inner product, `⟪f, g⟫ = ∫ Re (conj f · g)`. -/
def rpair (f g : 𝓢(R3, ℂ)) : ℝ := ∫ x, inner ℝ (f x) (g x)

theorem integrable_inner (f g : 𝓢(R3, ℂ)) : Integrable (fun x ↦ inner ℝ (f x) (g x)) :=
  (pairing (innerSL ℝ) f g).integrable

theorem rpair_comm (f g : 𝓢(R3, ℂ)) : rpair f g = rpair g f := by
  simp only [rpair, real_inner_comm]

theorem rpair_add_left (f g h : 𝓢(R3, ℂ)) : rpair (f + g) h = rpair f h + rpair g h := by
  simp only [rpair, add_apply, inner_add_left]
  exact integral_add (integrable_inner f h) (integrable_inner g h)

theorem rpair_sub_left (f g h : 𝓢(R3, ℂ)) : rpair (f - g) h = rpair f h - rpair g h := by
  simp only [rpair, sub_apply, inner_sub_left]
  exact integral_sub (integrable_inner f h) (integrable_inner g h)

theorem rpair_neg_left (f h : 𝓢(R3, ℂ)) : rpair (-f) h = -rpair f h := by
  simp only [rpair, neg_apply, inner_neg_left, integral_neg]

theorem rpair_smul_left (r : ℝ) (f h : 𝓢(R3, ℂ)) :
    rpair (((r : ℝ) : ℂ) • f) h = r * rpair f h := by
  simp only [rpair, smul_apply, Complex.coe_smul, real_inner_smul_left]
  exact integral_const_mul r _

theorem rpair_add_right (f g h : 𝓢(R3, ℂ)) : rpair h (f + g) = rpair h f + rpair h g := by
  rw [rpair_comm, rpair_add_left, rpair_comm f, rpair_comm g]

theorem rpair_sub_right (f g h : 𝓢(R3, ℂ)) : rpair h (f - g) = rpair h f - rpair h g := by
  rw [rpair_comm, rpair_sub_left, rpair_comm f, rpair_comm g]

theorem rpair_neg_right (f h : 𝓢(R3, ℂ)) : rpair h (-f) = -rpair h f := by
  rw [rpair_comm, rpair_neg_left, rpair_comm]

theorem rpair_smul_right (r : ℝ) (f h : 𝓢(R3, ℂ)) :
    rpair h (((r : ℝ) : ℂ) • f) = r * rpair h f := by
  rw [rpair_comm, rpair_smul_left, rpair_comm]

/-- `⟪f, f⟫ = ‖f‖²_{L²}`. -/
theorem rpair_self (f : 𝓢(R3, ℂ)) : rpair f f = ‖f.toLp 2‖ ^ 2 := by
  rw [norm_toL2_sq, rpair]
  congr 1; funext x; exact real_inner_self_eq_norm_sq _

/-- Integration by parts: `⟪∂ᵥ f, g⟫ = -⟪f, ∂ᵥ g⟫`. -/
theorem rpair_lineDeriv (v : R3) (f g : 𝓢(R3, ℂ)) : rpair (∂_{v} f) g = -rpair f (∂_{v} g) := by
  have := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f g (innerSL ℝ) v
  have h : ∫ x, inner ℝ (f x) (∂_{v} g x) = -∫ x, inner ℝ (∂_{v} f x) (g x) := this
  rw [rpair, rpair, h, neg_neg]

/-- `Δ` is symmetric: `⟪Δ f, g⟫ = ⟪f, Δ g⟫`. -/
theorem rpair_laplacian (f g : 𝓢(R3, ℂ)) : rpair (Δ f) g = rpair f (Δ g) := by
  have := integral_bilinear_laplacian_right_eq_left (μ := volume) f g (innerSL ℝ)
  have h : ∫ x, inner ℝ (f x) (Δ g x) = ∫ x, inner ℝ (Δ f x) (g x) := this
  rw [rpair, rpair, h]

/-- Multiplication by `x₂` is symmetric. -/
theorem rpair_mulX2 (f g : 𝓢(R3, ℂ)) : rpair (mulX2 f) g = rpair f (mulX2 g) := by
  simp only [rpair, mulX2_apply]
  congr 1; funext x
  rw [← Complex.real_smul, ← Complex.real_smul, real_inner_smul_left, real_inner_smul_right]

end Pairing

/-! ## Section 2: commutation relations of `x₂`, `∂ᵥ`, `Δ` -/

section Commutation

theorem fderiv_x2C (ξ v : R3) : fderiv ℝ (fun x : R3 ↦ ((x 2 : ℝ) : ℂ)) ξ v = ((v 2 : ℝ) : ℂ) := by
  have h : (fun x : R3 ↦ ((x 2 : ℝ) : ℂ)) =
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) : R3 → ℂ) := by
    funext x; rfl
  rw [h, ContinuousLinearMap.fderiv]
  rfl

/-- Leibniz rule for `x₂`: `∂ᵥ (x₂ f) = v₂ f + x₂ ∂ᵥ f`. -/
theorem lineDerivOp_mulX2 (v : R3) (f : 𝓢(R3, ℂ)) :
    ∂_{v} (mulX2 f) = ((v 2 : ℝ) : ℂ) • f + mulX2 (∂_{v} f) := by
  rw [mulX2, lineDerivOp_smulLeftCLM hasTemperateGrowth_x2C]
  congr 1
  ext x
  rw [smulLeftCLM_apply_apply (by simp_rw [fderiv_x2C]; exact Function.HasTemperateGrowth.const _),
    fderiv_x2C, smul_apply]

/-- `∂ᵥ` commutes with `Δ` (both are Fourier multipliers). -/
theorem lineDerivOp_laplacian (v : R3) (f : 𝓢(R3, ℂ)) : ∂_{v} (Δ f) = Δ (∂_{v} f) := by
  have hΔ : ∀ (u : 𝓢(R3, ℂ)) (ξ : R3),
      𝓕 (Δ u) ξ = -(2 * π) ^ 2 • ((‖ξ‖ ^ 2 : ℝ) • 𝓕 u ξ) := fun u ξ ↦ by
    rw [laplacian_eq_fourierMultiplierCLM (F := ℂ) u]
    simp [fourierMultiplierCLM_apply,
      smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq R3)]
  have hd : ∀ (u : 𝓢(R3, ℂ)) (ξ : R3),
      𝓕 (∂_{v} u) ξ = (2 * π * Complex.I) • ((inner ℝ ξ v : ℝ) • 𝓕 u ξ) := fun u ξ ↦ by
    rw [fourier_lineDerivOp_eq]
    simp [smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left v)]
  have h : 𝓕 (∂_{v} (Δ f)) = 𝓕 (Δ (∂_{v} f)) := by
    ext ξ
    rw [hd, hΔ, hΔ, hd]
    simp only [smul_eq_mul, Complex.real_smul]
    ring
  have := congrArg (fun f : 𝓢(R3, ℂ) ↦ 𝓕⁻ f) h
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

/-- `Δ (x₂ f) = x₂ Δ f + 2 ∂₂ f`. -/
theorem laplacian_mulX2 (f : 𝓢(R3, ℂ)) :
    Δ (mulX2 f) = mulX2 (Δ f) + (2 : ℂ) • ∂_{e2} f := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb : ∀ i, b i = EuclideanSpace.single i 1 := fun i ↦ by simp [b]
  rw [laplacian_eq_sum b, laplacian_eq_sum b, map_sum]
  simp only [lineDerivOp_mulX2, lineDerivOp_add, lineDerivOp_smul]
  simp only [Fin.sum_univ_three, hb, e2]
  simp
  module

end Commutation

/-! ## Section 3: the symmetric/antisymmetric splitting and the integration-by-parts identity -/

section IBP

variable (τ M : ℝ)

/-- Multiplication by `∂₂φ = τ + M x₂`. -/
def phiD : 𝓢(R3, ℂ) →L[ℂ] 𝓢(R3, ℂ) :=
  ((τ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ + ((M : ℝ) : ℂ) • mulX2

theorem phiD_apply (f : 𝓢(R3, ℂ)) :
    phiD τ M f = ((τ : ℝ) : ℂ) • f + ((M : ℝ) : ℂ) • mulX2 f := rfl

theorem phiD_apply_apply (f : 𝓢(R3, ℂ)) (x : R3) :
    phiD τ M f x = ((τ + M * x 2 : ℝ) : ℂ) * f x := by
  rw [phiD_apply, add_apply, smul_apply, smul_apply, mulX2_apply, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- The formally symmetric part `A = -Δ - |∇φ|²`. -/
def crA (f : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) := -(Δ f) - phiD τ M (phiD τ M f)

/-- The formally antisymmetric part `B = 2 ∇φ·∇ + Δφ = 2 (τ + M x₂) ∂₂ + M`. -/
def crB (f : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) := ((2 : ℝ) : ℂ) • phiD τ M (∂_{e2} f) + ((M : ℝ) : ℂ) • f

theorem crPPhi_eq_crA_add_crB (f : 𝓢(R3, ℂ)) : crPPhi τ M f = crA τ M f + crB τ M f := by
  simp only [crPPhi, crPTau, crA, crB, phiD_apply, map_add, map_smul]
  push_cast
  module

theorem rpair_phiD (f g : 𝓢(R3, ℂ)) : rpair (phiD τ M f) g = rpair f (phiD τ M g) := by
  simp only [phiD_apply, rpair_add_left, rpair_add_right, rpair_smul_left, rpair_smul_right,
    rpair_mulX2]

theorem lineDerivOp_phiD (f : 𝓢(R3, ℂ)) :
    ∂_{e2} (phiD τ M f) = ((M : ℝ) : ℂ) • f + phiD τ M (∂_{e2} f) := by
  simp only [phiD_apply, lineDerivOp_add, lineDerivOp_smul, lineDerivOp_mulX2]
  have : (e2 2 : ℝ) = 1 := by simp [e2]
  rw [this]
  push_cast
  module

theorem laplacian_phiD (f : 𝓢(R3, ℂ)) :
    Δ (phiD τ M f) = phiD τ M (Δ f) + ((2 * M : ℝ) : ℂ) • ∂_{e2} f := by
  have hl : ∀ g : 𝓢(R3, ℂ), Δ g = laplacianCLM ℂ R3 𝓢(R3, ℂ) g := fun g ↦
    (SchwartzMap.laplacianCLM_eq (𝕜 := ℂ) g).symm
  rw [phiD_apply, hl, map_add, map_smul, map_smul, ← hl, ← hl, laplacian_mulX2, phiD_apply]
  push_cast
  module

theorem rpair_lineDeriv_right (f g : 𝓢(R3, ℂ)) :
    rpair f (∂_{e2} g) = -rpair (∂_{e2} f) g := by
  rw [rpair_lineDeriv, neg_neg]

/-- The `Δ`–`B` cross term: `2 ⟪Δw, φ' ∂₂w⟫ = -M ⟪w, Δw⟫ - 2M ‖∂₂w‖²`. -/
theorem rpair_laplacian_phiD_lineDeriv (w : 𝓢(R3, ℂ)) :
    2 * rpair (Δ w) (phiD τ M (∂_{e2} w)) =
      -M * rpair w (Δ w) - 2 * M * rpair (∂_{e2} w) (∂_{e2} w) := by
  have key : rpair (Δ w) (phiD τ M (∂_{e2} w)) =
      -M * rpair w (Δ w) - rpair (phiD τ M (∂_{e2} w)) (Δ w)
        - 2 * M * rpair (∂_{e2} w) (∂_{e2} w) := by
    rw [rpair_laplacian, laplacian_phiD, rpair_add_right, rpair_smul_right, ← rpair_phiD,
      ← lineDerivOp_laplacian, rpair_lineDeriv_right, lineDerivOp_phiD, rpair_add_left,
      rpair_smul_left, rpair_lineDeriv_right]
    ring
  rw [rpair_comm (phiD τ M (∂_{e2} w))] at key
  linarith

/-- The `|∇φ|²`–`B` cross term: `2 ⟪φ'² w, φ' ∂₂w⟫ = -3M ‖φ' w‖²`. -/
theorem rpair_phiD_sq_phiD_lineDeriv (w : 𝓢(R3, ℂ)) :
    2 * rpair (phiD τ M (phiD τ M w)) (phiD τ M (∂_{e2} w)) =
      -3 * M * rpair (phiD τ M w) (phiD τ M w) := by
  set P := phiD τ M
  have h3 : ∂_{e2} (P (P (P w))) =
      ((3 * M : ℝ) : ℂ) • P (P w) + P (P (P (∂_{e2} w))) := by
    simp only [P, lineDerivOp_phiD, map_add, map_smul]
    push_cast
    module
  have key : rpair (P (P w)) (P (∂_{e2} w)) =
      -(3 * M * rpair (P (P w)) w + rpair (P (P (P (∂_{e2} w)))) w) := by
    rw [← rpair_phiD, rpair_lineDeriv_right, h3, rpair_add_left, rpair_smul_left]
  have e1 : rpair (P (P w)) w = rpair (P w) (P w) := rpair_phiD τ M _ _
  have e2 : rpair (P (P (P (∂_{e2} w)))) w = rpair (P (P w)) (P (∂_{e2} w)) :=
    (rpair_phiD τ M _ _).trans ((rpair_phiD τ M _ _).trans (rpair_comm _ _))
  rw [e1, e2] at key
  linarith

/-- **The cross term** `⟪A w, B w⟫ = 2M ‖∂₂w‖² + 2M ‖φ' w‖²`
(this is `∫ [A, B] w w̄ / 2`, the positive commutator). -/
theorem rpair_crA_crB (w : 𝓢(R3, ℂ)) :
    rpair (crA τ M w) (crB τ M w) =
      2 * M * rpair (∂_{e2} w) (∂_{e2} w) + 2 * M * rpair (phiD τ M w) (phiD τ M w) := by
  have h1 := rpair_laplacian_phiD_lineDeriv τ M w
  have h2 := rpair_phiD_sq_phiD_lineDeriv τ M w
  have h3 : rpair (phiD τ M (phiD τ M w)) w = rpair (phiD τ M w) (phiD τ M w) :=
    rpair_phiD τ M _ _
  have h4 : rpair (Δ w) w = rpair w (Δ w) := rpair_comm _ _
  simp only [crA, crB, rpair_sub_left, rpair_neg_left, rpair_add_right, rpair_smul_right]
  rw [h3, h4]
  linarith

/-- **Integration-by-parts identity** (Caro–Rogers (4.1)):
`‖P_φ w‖² = ‖A w‖² + ‖B w‖² + 4M ‖∂₂w‖² + 4M ‖φ' w‖²` for every `w ∈ 𝓢(ℝ³)`. -/
theorem norm_crPPhi_sq (w : 𝓢(R3, ℂ)) :
    ‖(crPPhi τ M w).toLp 2‖ ^ 2 =
      ‖(crA τ M w).toLp 2‖ ^ 2 + ‖(crB τ M w).toLp 2‖ ^ 2
        + 4 * M * ‖(∂_{e2} w).toLp 2‖ ^ 2 + 4 * M * ‖(phiD τ M w).toLp 2‖ ^ 2 := by
  simp only [← rpair_self]
  rw [crPPhi_eq_crA_add_crB, rpair_add_left, rpair_add_right, rpair_add_right,
    rpair_comm (crB τ M w) (crA τ M w), rpair_crA_crB]
  ring

end IBP

/-! ## Section 4: the `Y¹` norm as a sum of `L²` norms (Plancherel) -/

section Y1

variable {M τ : ℝ}

theorem integrable_norm_sq (f : 𝓢(R3, ℂ)) : Integrable (fun x ↦ ‖f x‖ ^ 2) := by
  have := integrable_inner f f
  simpa only [real_inner_self_eq_norm_sq] using this

/-- `‖f‖² ≤ c² ‖g‖²` from a pointwise bound `|f| ≤ c |g|`. -/
theorem norm_toL2_sq_le_of_le {f g : 𝓢(R3, ℂ)} {c : ℝ}
    (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) : ‖f.toLp 2‖ ^ 2 ≤ c ^ 2 * ‖g.toLp 2‖ ^ 2 := by
  rw [norm_toL2_sq, norm_toL2_sq, ← integral_const_mul]
  refine integral_mono (integrable_norm_sq f) ((integrable_norm_sq g).const_mul _) fun x ↦ ?_
  have := h x
  calc ‖f x‖ ^ 2 ≤ (c * ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = c ^ 2 * ‖g x‖ ^ 2 := by ring

/-- `c² ‖g‖² ≤ ‖f‖²` from a pointwise bound `c |g| ≤ |f|`. -/
theorem le_norm_toL2_sq_of_le {f g : 𝓢(R3, ℂ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, c * ‖g x‖ ≤ ‖f x‖) : c ^ 2 * ‖g.toLp 2‖ ^ 2 ≤ ‖f.toLp 2‖ ^ 2 := by
  rw [norm_toL2_sq, norm_toL2_sq, ← integral_const_mul]
  refine integral_mono ((integrable_norm_sq g).const_mul _) (integrable_norm_sq f) fun x ↦ ?_
  have := h x
  calc c ^ 2 * ‖g x‖ ^ 2 = (c * ‖g x‖) ^ 2 := by ring
    _ ≤ ‖f x‖ ^ 2 := pow_le_pow_left₀ (by positivity) this 2

theorem norm_toL2_sq_eq_fourier (f : 𝓢(R3, ℂ)) :
    ‖f.toLp 2‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
  rw [← norm_fourier_toL2_eq, norm_toL2_sq]

theorem fourier_laplacian_apply (u : 𝓢(R3, ℂ)) (ξ : R3) :
    𝓕 (Δ u) ξ = -(2 * π) ^ 2 • ((‖ξ‖ ^ 2 : ℝ) • 𝓕 u ξ) := by
  rw [laplacian_eq_fourierMultiplierCLM (F := ℂ) u]
  simp [fourierMultiplierCLM_apply,
    smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq R3)]

theorem fourier_lineDerivOp_apply (v : R3) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    𝓕 (∂_{v} u) ξ = (2 * π * Complex.I) • ((inner ℝ ξ v : ℝ) • 𝓕 u ξ) := by
  rw [fourier_lineDerivOp_eq]
  simp [smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left v)]

/-- **The `Y¹` norm** (Caro–Rogers' definition):
`‖w‖²_{Y¹} = M⁻¹ ‖Δw + τ²w‖² + M⁻¹ τ² ‖∂₂w‖² + M τ² ‖w‖²`. -/
theorem crY_one_sq (hM : 0 < M) (hτ : 0 < τ) (w : 𝓢(R3, ℂ)) :
    crY M τ 1 w ^ 2 =
      M⁻¹ * ‖(Δ w + ((τ ^ 2 : ℝ) : ℂ) • w).toLp 2‖ ^ 2
        + M⁻¹ * τ ^ 2 * ‖(∂_{e2} w).toLp 2‖ ^ 2 + M * τ ^ 2 * ‖w.toLp 2‖ ^ 2 := by
  rw [crY_sq_eq_integral hM hτ, norm_toL2_sq_eq_fourier, norm_toL2_sq_eq_fourier,
    norm_toL2_sq_eq_fourier, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add, ← integral_add]
  rotate_left
  · exact ((integrable_norm_sq _).const_mul _).add ((integrable_norm_sq _).const_mul _)
  · exact (integrable_norm_sq _).const_mul _
  · exact (integrable_norm_sq _).const_mul _
  · exact (integrable_norm_sq _).const_mul _
  congr 1
  funext ξ
  have hk2 : inner ℝ ξ e2 = ξ 2 := by simp [e2, EuclideanSpace.inner_single_right]
  rw [FourierTransform.fourier_add, add_apply, FourierTransform.fourier_smul, smul_apply,
    fourier_laplacian_apply, fourier_lineDerivOp_apply, hk2, mul_one, crSym_two]
  set z := 𝓕 w ξ
  have e1 : -(2 * π) ^ 2 • ‖ξ‖ ^ 2 • z + ((τ ^ 2 : ℝ) : ℂ) • z =
      ((τ ^ 2 - (2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * z := by
    simp only [smul_eq_mul, Complex.real_smul]; push_cast; ring
  have e2 : (2 * (π : ℂ) * Complex.I) • (ξ 2) • z = Complex.I * (((2 * π * ξ 2) : ℝ) : ℂ) * z := by
    simp only [smul_eq_mul, Complex.real_smul]; push_cast; ring
  have hn : ‖freq ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
    simp [freq, norm_smul, mul_pow, abs_of_pos pi_pos]
  have hk : freq ξ 2 = 2 * π * ξ 2 := by simp [freq]
  rw [e1, e2, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, crSymSq, hn, hk]
  simp only [mul_pow, sq_abs]
  ring

end Y1

/-! ## Section 5: Proposition 4.1 on `𝓢(ℝ³)` -/

section Prop41

variable {M τ R : ℝ}

/-- A Schwartz function vanishing on `{|x₂| > R}` has `∂₂w` vanishing there too. -/
theorem lineDerivOp_eq_zero_of_support {w : 𝓢(R3, ℂ)} (hw : ∀ x : R3, R < |x 2| → w x = 0)
    (v : R3) (x : R3) (hx : R < |x 2|) : ∂_{v} w x = 0 := by
  have hopen : IsOpen {y : R3 | R < |y 2|} :=
    isOpen_lt continuous_const ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).abs
  have hev : (w : R3 → ℂ) =ᶠ[nhds x] fun _ ↦ 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ hw y hy
  rw [lineDerivOp_apply_eq_fderiv, hev.fderiv_eq]
  simp

/-- `‖f‖² ≤ α ‖g‖² + β ‖h‖²` from the pointwise bound. -/
theorem norm_toL2_sq_le_add_of_le {f g h : 𝓢(R3, ℂ)} {α β : ℝ}
    (hp : ∀ x, ‖f x‖ ^ 2 ≤ α * ‖g x‖ ^ 2 + β * ‖h x‖ ^ 2) :
    ‖f.toLp 2‖ ^ 2 ≤ α * ‖g.toLp 2‖ ^ 2 + β * ‖h.toLp 2‖ ^ 2 := by
  rw [norm_toL2_sq, norm_toL2_sq, norm_toL2_sq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_norm_sq g).const_mul _) ((integrable_norm_sq h).const_mul _)]
  exact integral_mono (integrable_norm_sq f)
    (((integrable_norm_sq g).const_mul _).add ((integrable_norm_sq h).const_mul _)) hp

/-- `‖a + b‖² ≥ ‖a‖²/2 - ‖b‖²` in `L²`. -/
theorem half_sq_sub_le (a b : 𝓢(R3, ℂ)) :
    ‖a.toLp 2‖ ^ 2 / 2 - ‖b.toLp 2‖ ^ 2 ≤ ‖(a + b).toLp 2‖ ^ 2 := by
  have := norm_toL2_sq_le_add_of_le (f := a) (g := a + b) (h := b) (α := 2) (β := 2) fun x ↦ by
    have h1 : ‖a x‖ ≤ ‖(a + b) x‖ + ‖b x‖ := by
      rw [add_apply]
      calc ‖a x‖ = ‖(a x + b x) - b x‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    nlinarith [norm_nonneg (a x), norm_nonneg ((a + b) x), norm_nonneg (b x),
      sq_nonneg (‖(a + b) x‖ - ‖b x‖)]
  linarith

/-- **Caro–Rogers Proposition 4.1 on `𝓢(ℝ³)`** (the `Y¹ ← L²` Carleman estimate):
for `M, R ≥ 1`, `τ > 2MR` and `w ∈ 𝓢(ℝ³)` vanishing on `{|x₂| > R}`,
`‖w‖_{Y¹} ≤ √50 R ‖e^{φ}(-Δ)(e^{-φ}w)‖_{L²}`, `φ = τ x₂ + M x₂²/2`. -/
theorem crY_one_le_crPPhi (hM : 1 ≤ M) (hR : 1 ≤ R) (hτ : 2 * M * R < τ) (w : 𝓢(R3, ℂ))
    (hw : ∀ x : R3, R < |x 2| → w x = 0) :
    crY M τ 1 w ≤ Real.sqrt 50 * R * ‖(crPPhi τ M w).toLp 2‖ := by
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := by linarith
  have hτ0 : 0 < τ := by nlinarith
  have hMR : M * R < τ / 2 := by linarith
  -- pointwise facts on the support
  have hφ : ∀ x : R3, |x 2| ≤ R → τ / 2 ≤ |τ + M * x 2| := fun x hx ↦ by
    have : -R ≤ x 2 := by linarith [neg_abs_le (x 2)]
    have : M * (-R) ≤ M * x 2 := mul_le_mul_of_nonneg_left this hM0.le
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have hE : ∀ x : R3, |x 2| ≤ R → |τ ^ 2 - (τ + M * x 2) ^ 2| ≤ 5 / 2 * M * R * τ := fun x hx ↦ by
    have e : τ ^ 2 - (τ + M * x 2) ^ 2 = -(M * x 2) * (2 * τ + M * x 2) := by ring
    rw [e, abs_mul, abs_neg, abs_mul, abs_of_pos hM0]
    have h1 : |2 * τ + M * x 2| ≤ 2 * τ + M * R := by
      rw [abs_le]; constructor
      · nlinarith [neg_abs_le (x 2), mul_le_mul_of_nonneg_left hx hM0.le]
      · nlinarith [le_abs_self (x 2), mul_le_mul_of_nonneg_left hx hM0.le]
    calc M * |x 2| * |2 * τ + M * x 2| ≤ M * R * (2 * τ + M * R) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hx hM0.le) h1 (abs_nonneg _)
          positivity
      _ ≤ 5 / 2 * M * R * τ := by
          have : M * R * (M * R) ≤ M * R * (τ / 2) :=
            mul_le_mul_of_nonneg_left hMR.le (by positivity)
          nlinarith
  set P := phiD τ M
  set D := ∂_{e2} w
  set L := Δ w + ((τ ^ 2 : ℝ) : ℂ) • w
  set E := ((τ ^ 2 : ℝ) : ℂ) • w - P (P w)
  have hAeq : crA τ M w = -L + E := by simp only [crA, L, E]; abel
  have hBeq : crB τ M w = ((2 : ℝ) : ℂ) • P D + ((M : ℝ) : ℂ) • w := rfl
  -- the pieces
  have hId := norm_crPPhi_sq τ M w
  have hY := crY_one_sq hM0 hτ0 w
  have hA : ‖L.toLp 2‖ ^ 2 / 2 - ‖E.toLp 2‖ ^ 2 ≤ ‖(crA τ M w).toLp 2‖ ^ 2 := by
    have h := half_sq_sub_le (-L) E
    have hn : ‖(-L).toLp 2‖ ^ 2 = ‖L.toLp 2‖ ^ 2 := by
      rw [norm_toL2_sq, norm_toL2_sq]; simp
    rw [hn, ← hAeq] at h; exact h
  have hEb : ‖E.toLp 2‖ ^ 2 ≤ (5 / 2 * M * R * τ) ^ 2 * ‖w.toLp 2‖ ^ 2 := by
    refine norm_toL2_sq_le_of_le fun x ↦ ?_
    by_cases hx : R < |x 2|
    · simp [E, hw x hx, P, phiD_apply_apply]
    · push Not at hx
      have : E x = ((τ ^ 2 - (τ + M * x 2) ^ 2 : ℝ) : ℂ) * w x := by
        simp only [E, sub_apply, smul_apply, P, phiD_apply_apply, smul_eq_mul]
        push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hE x hx) (norm_nonneg _)
  have hB : ‖(((2 : ℝ) : ℂ) • P D).toLp 2‖ ^ 2 / 2 - ‖(((M : ℝ) : ℂ) • w).toLp 2‖ ^ 2 ≤
      ‖(crB τ M w).toLp 2‖ ^ 2 := by
    rw [hBeq]; exact half_sq_sub_le _ _
  have h2PD : ‖(((2 : ℝ) : ℂ) • P D).toLp 2‖ ^ 2 = 2 ^ 2 * ‖(P D).toLp 2‖ ^ 2 := by
    rw [norm_toL2_sq, norm_toL2_sq, ← integral_const_mul]
    congr 1; funext x; rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_two]; ring
  have hMw : ‖(((M : ℝ) : ℂ) • w).toLp 2‖ ^ 2 = M ^ 2 * ‖w.toLp 2‖ ^ 2 := by
    rw [norm_toL2_sq, norm_toL2_sq, ← integral_const_mul]
    congr 1; funext x; rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hM0]; ring
  have hPD : (τ / 2) ^ 2 * ‖D.toLp 2‖ ^ 2 ≤ ‖(P D).toLp 2‖ ^ 2 := by
    refine le_norm_toL2_sq_of_le (by positivity) fun x ↦ ?_
    by_cases hx : R < |x 2|
    · simp [D, lineDerivOp_eq_zero_of_support hw e2 x hx]
    · push Not at hx
      rw [show P D x = _ from phiD_apply_apply τ M D x, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hφ x hx) (norm_nonneg _)
  have hPw : (τ / 2) ^ 2 * ‖w.toLp 2‖ ^ 2 ≤ ‖(P w).toLp 2‖ ^ 2 := by
    refine le_norm_toL2_sq_of_le (by positivity) fun x ↦ ?_
    by_cases hx : R < |x 2|
    · simp [hw x hx]
    · push Not at hx
      rw [show P w x = _ from phiD_apply_apply τ M w x, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hφ x hx) (norm_nonneg _)
  -- the algebra
  set a := ‖(crA τ M w).toLp 2‖ ^ 2
  set b := ‖(crB τ M w).toLp 2‖ ^ 2
  set l := ‖L.toLp 2‖ ^ 2
  set e := ‖E.toLp 2‖ ^ 2
  set d := ‖D.toLp 2‖ ^ 2
  set n := ‖w.toLp 2‖ ^ 2
  set q := ‖(P D).toLp 2‖ ^ 2
  set p := ‖(P w).toLp 2‖ ^ 2
  set N := ‖(crPPhi τ M w).toLp 2‖
  have ha0 : 0 ≤ a := by positivity
  have hd0 : 0 ≤ d := by positivity
  have hn0 : 0 ≤ n := by positivity
  have hMi : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hMi0 : 0 < M⁻¹ := inv_pos.mpr hM0
  have hMM : M⁻¹ * M = 1 := inv_mul_cancel₀ hM0.ne'
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hτ2 : 4 * M * R ^ 2 ≤ τ ^ 2 := by
    have h1 : (2 * M * R) ^ 2 < τ ^ 2 := pow_lt_pow_left₀ hτ (by positivity) two_ne_zero
    have h2 : M * R ^ 2 ≤ M ^ 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hM two_ne_zero) (by positivity)
    have h3 : (2 * M * R) ^ 2 = 4 * (M ^ 2 * R ^ 2) := by ring
    linarith
  have hA1 : M⁻¹ * l ≤ 2 * M⁻¹ * a + 2 * M⁻¹ * e := by
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * M⁻¹)
    linarith
  have hA2 : 2 * M⁻¹ * a ≤ 50 * R ^ 2 * a := by
    have : 0 ≤ (50 * R ^ 2 - 2 * M⁻¹) * a := mul_nonneg (by linarith) ha0
    linarith
  have hA3 : 2 * M⁻¹ * e ≤ 25 / 2 * M * R ^ 2 * τ ^ 2 * n := by
    have := mul_le_mul_of_nonneg_left hEb (by positivity : (0 : ℝ) ≤ 2 * M⁻¹)
    calc 2 * M⁻¹ * e ≤ 2 * M⁻¹ * ((5 / 2 * M * R * τ) ^ 2 * n) := this
      _ = 25 / 2 * (M⁻¹ * M) * M * R ^ 2 * τ ^ 2 * n := by ring
      _ = _ := by rw [hMM]; ring
  have hB1 : 50 * R ^ 2 * (2 * q - M ^ 2 * n) ≤ 50 * R ^ 2 * b := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); rw [h2PD, hMw] at hB; linarith
  have hq : 50 * R ^ 2 * (2 * ((τ / 2) ^ 2 * d)) ≤ 50 * R ^ 2 * (2 * q) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have hd : M⁻¹ * τ ^ 2 * d ≤ 25 * R ^ 2 * τ ^ 2 * d := by
    have : M⁻¹ * τ ^ 2 ≤ 25 * R ^ 2 * τ ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show M⁻¹ ≤ 25 * R ^ 2 by linarith)
        (sq_nonneg τ)
      linarith
    exact mul_le_mul_of_nonneg_right this hd0
  have hp : 50 * R ^ 2 * (4 * M * ((τ / 2) ^ 2 * n)) ≤ 50 * R ^ 2 * (4 * M * p) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hPw (by positivity)
  have hdd : 0 ≤ 50 * R ^ 2 * (4 * M * d) := by positivity
  have hnn : M * τ ^ 2 * n + 50 * R ^ 2 * M ^ 2 * n + 25 / 2 * M * R ^ 2 * τ ^ 2 * n ≤
      50 * R ^ 2 * M * τ ^ 2 * n := by
    have k1 : τ ^ 2 ≤ R ^ 2 * τ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hR2 (sq_nonneg τ); linarith
    have k2 : 50 * R ^ 2 * M ≤ 25 / 2 * (R ^ 2 * τ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ 25 / 2 * R ^ 2)
      have k3 : 25 / 2 * R ^ 2 * (4 * M * R ^ 2) = 50 * R ^ 2 * M * R ^ 2 := by ring
      have k4 : 50 * R ^ 2 * M ≤ 50 * R ^ 2 * M * R ^ 2 := by
        have := mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ 50 * R ^ 2 * M)
        linarith
      linarith
    have k : τ ^ 2 + 50 * R ^ 2 * M + 25 / 2 * R ^ 2 * τ ^ 2 ≤ 50 * R ^ 2 * τ ^ 2 := by
      have : 0 ≤ R ^ 2 * τ ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left k (mul_nonneg hM0.le hn0)
    linarith
  have hsq : crY M τ 1 w ^ 2 ≤ 50 * R ^ 2 * N ^ 2 := by
    rw [hY, hId]; linarith
  have hN0 : 0 ≤ Real.sqrt 50 * R * N := by positivity
  have hrhs : (Real.sqrt 50 * R * N) ^ 2 = 50 * R ^ 2 * N ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  exact (pow_le_pow_iff_left₀ (crY_nonneg 1 w) hN0 two_ne_zero).mp (hrhs ▸ hsq)

end Prop41

end MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
