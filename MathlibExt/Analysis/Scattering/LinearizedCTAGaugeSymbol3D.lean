/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTATensor3D

/-!
# The mixed ray symbol of gauge directions and its kernel (`AH103`, rung 2a)

Background `A₀ = diag(e^{2μ(x₁, x₂)}, 1, 1)`, symbol `raySymbol μ S φ = e^{-2μ} ζᵀ S ζ`,
`ζ = dx₀ - i e^{μ}(cos φ dx₁ + sin φ dx₂)`.

* `gaugeMat`: the derivative `J A + A Jᵀ - (tr J) A - ∑ₖ vₖ ∂ₖA` of the push-forward of a
  conductivity `A` by `x + t V`, at one point, in terms of the jet `(v, J) = (V(x), DV(x))`.
* `gaugeSymbol_jet`: at `A₀`, `e^{-2μ} ζᵀ (gaugeMat …) ζ = 2 (∂₀ w - i X w)` for the potential
  `w = V₀ - i e^{μ} (cos φ V₁ + sin φ V₂)`,
  `X = e^{-μ}(cos φ ∂₁ + sin φ ∂₂ + (-μ₁ sin φ + μ₂ cos φ) ∂_φ)`,
  with every derivative of `w` written out through the jet. The potential has Fourier modes
  `0, ±1` in `φ`: a function and a `1`-form.
* `raySymbol_eq_zero_iff`: at a point, a symmetric `S` has zero symbol in every direction iff
  `S = c A₀`. So the symbol determines `S` exactly modulo `A₀`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.LinearizedCTAGaugeSymbol3D

open Real
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D
open MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D

/-! ## The gauge direction at one point -/

/-- Derivative at `t = 0` of the push-forward `(Dψ A Dψᵀ / det Dψ) ∘ ψ⁻¹` of a conductivity `A`
by `ψ = x + t V`, at one point: `J A + A Jᵀ - (tr J) A - ∑ₖ vₖ ∂ₖA`, with `v = V(x)`,
`J i j = ∂ⱼ Vᵢ (x)`, `DA k = ∂ₖ A (x)`. -/
def gaugeMat (A : Matrix (Fin 3) (Fin 3) ℝ) (DA : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  J * A + A * J.transpose - J.trace • A - ∑ k, v k • DA k

/-- `A₀ = diag(E², 1, 1)` at a point, `E = e^{μ}`. -/
def bgMat (E : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![E ^ 2, 1, 1]

/-- `∂ₖ A₀ = diag(2 μₖ E², 0, 0)` (`k = 1, 2`), `∂₀ A₀ = 0`; `m₁ = ∂₁μ`, `m₂ = ∂₂μ`. -/
def bgDMat (E m₁ m₂ : ℝ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![0, Matrix.diagonal ![2 * m₁ * E ^ 2, 0, 0], Matrix.diagonal ![2 * m₂ * E ^ 2, 0, 0]]

/-- `ζ = (1, -i E cos φ, -i E sin φ)`, with `c = cos φ`, `s = sin φ`. -/
def zetaAt (E c s : ℝ) : Fin 3 → ℂ := ![1, -(Complex.I * E * c), -(Complex.I * E * s)]

/-- The symbol quadratic form `e^{-2μ} ζᵀ S ζ` at a point, `Einv = e^{-μ}`. -/
def symAt (Einv : ℝ) (ζ : Fin 3 → ℂ) (S : Matrix (Fin 3) (Fin 3) ℝ) : ℂ :=
  (∑ i, ∑ l, (S i l : ℂ) * ζ i * ζ l) * ((Einv ^ 2 : ℝ) : ℂ)

/-- `∂₀ w` for `w = V₀ - i E (c V₁ + s V₂)`, from the jet. -/
def dw0 (E c s : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) : ℂ :=
  J 0 0 - Complex.I * E * (c * J 1 0 + s * J 2 0)

/-- `∂ⱼ w`, `j = 1, 2`, from the jet; `mⱼ = ∂ⱼ μ` enters through `∂ⱼ E = mⱼ E`. -/
def dwj (E c s mj : ℝ) (v : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : ℂ :=
  J 0 j - Complex.I * E * (mj * (c * v 1 + s * v 2) + c * J 1 j + s * J 2 j)

/-- `∂_φ w = -i E (-s V₁ + c V₂)`. -/
def dwφ (E c s : ℝ) (v : Fin 3 → ℝ) : ℂ := -(Complex.I * E * (-s * v 1 + c * v 2))

/-- `X w = e^{-μ}(c ∂₁ w + s ∂₂ w + (-m₁ s + m₂ c) ∂_φ w)`. -/
def Xw (E Einv c s m₁ m₂ : ℝ) (v : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) : ℂ :=
  Einv * (c * dwj E c s m₁ v J 1 + s * dwj E c s m₂ v J 2 + (-m₁ * s + m₂ * c) * dwφ E c s v)

/-- **The symbol of a gauge direction is `2 (∂₀ - i X) w`.** At one point, with `E = e^{μ}`,
`Einv = e^{-μ}`, `c² + s² = 1`, the symbol of `gaugeMat A₀ ∂A₀ v J` equals
`2 (∂₀ w - i X w)` for `w = V₀ - i E (c V₁ + s V₂)`. -/
theorem gaugeSymbol_jet (E Einv c s m₁ m₂ : ℝ) (hE : E * Einv = 1) (hcs : c ^ 2 + s ^ 2 = 1)
    (v : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    symAt Einv (zetaAt E c s) (gaugeMat (bgMat E) (bgDMat E m₁ m₂) v J) =
      2 * (dw0 E c s J - Complex.I * Xw E Einv c s m₁ m₂ v J) := by
  have hE' : (E : ℂ) * Einv = 1 := by exact_mod_cast hE
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [symAt, zetaAt, gaugeMat, bgMat, bgDMat, dw0, Xw, dwj, dwφ, Fin.sum_univ_three,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.trace_fin_three, Matrix.diagonal_apply, smul_eq_mul]
  simp
  linear_combination
    (-2*E^2*Einv*Complex.I*J 1 0*c - 2*E^2*Einv*Complex.I*J 2 0*s - E*Einv*Complex.I^2*J 0 0*c^2
    - E*Einv*Complex.I^2*J 0 0*s^2 + E*Einv*Complex.I^2*J 1 1*c^2 - E*Einv*Complex.I^2*J 1 1*s^2
    + 2*E*Einv*Complex.I^2*J 1 2*c*s + 2*E*Einv*Complex.I^2*J 2 1*c*s - E*Einv*Complex.I^2*J 2
    2*c^2 + E*Einv*Complex.I^2*J 2 2*s^2 + E*Einv*J 0 0 - E*Einv*J 1 1 - E*Einv*J 2 2 -
    2*E*Einv*m₁*v 1 - 2*E*Einv*m₂*v 2 - 2*E*Complex.I*J 1 0*c - 2*E*Complex.I*J 2 0*s -
    2*Einv*Complex.I*J 0 1*c - 2*Einv*Complex.I*J 0 2*s - Complex.I^2*J 0 0*c^2 - Complex.I^2*J
    0 0*s^2 - Complex.I^2*J 1 1*c^2 - Complex.I^2*J 1 1*s^2 - Complex.I^2*J 2 2*c^2 -
    Complex.I^2*J 2 2*s^2 - 2*Complex.I^2*c^2*m₁*v 1 - 2*Complex.I^2*c^2*m₂*v 2 -
    2*Complex.I^2*m₁*s^2*v 1 - 2*Complex.I^2*m₂*s^2*v 2 + J 0 0 - J 1 1 - J 2 2 - 2*m₁*v 1 -
    2*m₂*v 2) * hE' + (-J 0 0*c^2 - J 0 0*s^2 - J 1 1*c^2 - J 1 1*s^2 - J 2 2*c^2 - J 2 2*s^2 -
    2*c^2*m₁*v 1 - 2*c^2*m₂*v 2 - 2*m₁*s^2*v 1 - 2*m₂*s^2*v 2) * hI + (J 0 0 + J 1 1 + J 2 2 +
    2*m₁*v 1 + 2*m₂*v 2) * hcs'

/-! ## The kernel of the symbol is the line of `A₀` -/

/-- **At a point, the symbol vanishes in every direction iff `S = c A₀`.** -/
theorem symAt_eq_zero_iff {E Einv : ℝ} (hE : E * Einv = 1) {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.IsSymm) :
    (∀ φ : ℝ, symAt Einv (zetaAt E (Real.cos φ) (Real.sin φ)) S = 0) ↔
      ∃ c : ℝ, S = c • bgMat E := by
  have hS01 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS 0) 1
  have hS02 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS 0) 2
  have hS12 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS 1) 2
  have hEi : Einv ≠ 0 := by rintro rfl; simp at hE
  have hEne : E ≠ 0 := by rintro rfl; simp at hE
  -- the symbol at direction `(c, s)`, as real and imaginary parts
  have hform : ∀ c s : ℝ, symAt Einv (zetaAt E c s) S =
      (((S 0 0 - E ^ 2 * (S 1 1 * c ^ 2 + 2 * S 1 2 * c * s + S 2 2 * s ^ 2)) * Einv ^ 2 : ℝ) : ℂ) +
        (((-2 * E * (S 0 1 * c + S 0 2 * s)) * Einv ^ 2 : ℝ) : ℂ) * Complex.I := by
    intro c s
    simp only [symAt, zetaAt, Fin.sum_univ_three]
    simp [hS01, hS02, hS12]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hreim : ∀ {a b : ℝ}, (a : ℂ) + (b : ℂ) * Complex.I = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  have hEi2 : Einv ^ 2 ≠ 0 := pow_ne_zero 2 hEi
  have hE2 : E ^ 2 ≠ 0 := pow_ne_zero 2 hEne
  constructor
  · intro h
    have key : ∀ φ : ℝ,
        (S 0 0 - E ^ 2 * (S 1 1 * Real.cos φ ^ 2 + 2 * S 1 2 * Real.cos φ * Real.sin φ +
          S 2 2 * Real.sin φ ^ 2)) = 0 ∧ S 0 1 * Real.cos φ + S 0 2 * Real.sin φ = 0 := by
      intro φ
      have h1 := h φ
      rw [hform] at h1
      obtain ⟨hre, him⟩ := hreim h1
      refine ⟨(mul_eq_zero.mp hre).resolve_right hEi2, ?_⟩
      have h3 := (mul_eq_zero.mp him).resolve_right hEi2
      have h4 : (-2 * E) * (S 0 1 * Real.cos φ + S 0 2 * Real.sin φ) = 0 := by
        linear_combination h3
      exact (mul_eq_zero.mp h4).resolve_left (by
        intro h5; apply hEne; linarith)
    obtain ⟨a0, b0⟩ := key 0
    obtain ⟨a1, b1⟩ := key (π / 2)
    obtain ⟨a2, -⟩ := key (π / 4)
    rw [Real.cos_zero, Real.sin_zero] at a0 b0
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at a1 b1
    have hc4 : Real.cos (π / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcs4 : Real.cos (π / 4) * Real.sin (π / 4) = 1 / 2 := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four, ← sq, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hs4 : Real.sin (π / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have e2 : S 0 0 - E ^ 2 * (S 1 1 * Real.cos (π / 4) ^ 2 +
        2 * S 1 2 * (Real.cos (π / 4) * Real.sin (π / 4)) + S 2 2 * Real.sin (π / 4) ^ 2) = 0 := by
      linear_combination a2
    rw [hc4, hcs4, hs4] at e2
    have h11 : S 1 1 - S 2 2 = 0 := by
      have : E ^ 2 * (S 1 1 - S 2 2) = 0 := by linear_combination a1 - a0
      exact (mul_eq_zero.mp this).resolve_left hE2
    have h12 : S 1 2 = 0 := by
      have : E ^ 2 * S 1 2 = 0 := by linear_combination a0 - e2 + (E ^ 2 / 2) * h11
      exact (mul_eq_zero.mp this).resolve_left hE2
    have h01 : S 0 1 = 0 := by linear_combination b0
    have h02 : S 0 2 = 0 := by linear_combination b1
    have h00 : S 0 0 = S 2 2 * E ^ 2 := by linear_combination a0 + E ^ 2 * h11
    have h11' : S 1 1 = S 2 2 := by linear_combination h11
    refine ⟨S 2 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bgMat, hS01, hS02, hS12, h00, h11', h12, h01, h02]
  · rintro ⟨c, rfl⟩ φ
    rw [hform]
    have h0 : ((c • bgMat E) 0 0 - E ^ 2 * ((c • bgMat E) 1 1 * Real.cos φ ^ 2 +
        2 * (c • bgMat E) 1 2 * Real.cos φ * Real.sin φ +
        (c • bgMat E) 2 2 * Real.sin φ ^ 2)) * Einv ^ 2 = 0 := by
      simp only [bgMat, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _
        (by decide : (1 : Fin 3) ≠ 2), smul_eq_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(c * E ^ 2 * Einv ^ 2)) * Real.cos_sq_add_sin_sq φ
    have h1 : (-2 * E * ((c • bgMat E) 0 1 * Real.cos φ + (c • bgMat E) 0 2 * Real.sin φ)) *
        Einv ^ 2 = 0 := by
      simp [bgMat, Matrix.diagonal_apply_ne]
    rw [h0, h1]
    simp

end MathlibExt.Analysis.Scattering.LinearizedCTAGaugeSymbol3D
