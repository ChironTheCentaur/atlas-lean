/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D

/-!
# The bent-ray tangent 2-tensor symbol with the conjugated penalty: trivial kernel

The kernel statement of BR-10f-T3 (Wave 127 item 7), as a result on its own. Stacked on #1593
(`BentRayTangentEllipticity3D`), which writes the `ψ ≡ 1` tangent symbol as
`Q_tan(ξ, H) = ∫₀^{2π} wt(θ) |P(θ)|² dθ`.

The penalty is the conjugated one, `‖H (ξ - i c e₃)‖²`. In the `2π` Fourier convention,
`e^{-c' x₃} ∂ e^{c' x₃}` has symbol `2πi (ξ - i c'/(2π) e₃)`. So for the cap weight
`e^{D/h} = e^{ζ₂}` of the scaled chart (`c' = 1`, gauge `δ(e^{2D/h} F) = 0` on `G = e^{D/h} F`)
the constant is `c = 1/(2π)`. That value needs `sup α < 2` in chart units; the Euclidean bend is
`α = 1/2`.

## Main results
* `kernel_eq_zero`: for ANY continuous bend `α` with `0 < α₀ ≤ α ≤ α₁` (not only quadratic ones)
  and `c > 0` with either `α₁ < 4πc ∧ 2πc ≤ 1` or `1 + α₁ ≤ 2πc`: a complex symmetric `H` with
  `P ≡ 0` on `[0, 2π]` and `H (ξ - i c e₃) = 0` is `0`, at every `ξ ∈ ℝ³` (`ξ = 0` included).
  So `c = 1/(2π)` works exactly when `α₁ < 2`.
* `symbol_add_pen_pos`: hence `0 < ∫ wt |P|² + ‖H (ξ - i c e₃)‖²` for every `H ≠ 0` (frame
  coordinates).
* `tangent_symbol_add_pen_pos`: the same for #1593's real symbol in an arbitrary invertible frame
  `A`, with the penalty in FRAME coordinates: `‖H̃ (Aᵀξ', ξ₃ - i c)‖²`, `H̃ = Mᵀ H M`,
  `M = diag(A, 1)`. Frame coordinates are those of an orthonormal frame of the frozen metric;
  there the flat divergence `H̃ ξ̃` is the principal part of the metric divergence.
* `plus_sign_zero`, `plus_sign_form_zero`: the other sign `ξ + i c e₃` has an exact zero, at
  `ξ = (√(c/2π), 0, 0)`, for every bend.
* `threshold_zero`: sharpness. For `α ≡ 2` and `c = 1/(2π)` (so `α₁ = 4πc`) there is a nonzero
  `H` in the kernel, at `ξ = (1/(2π), 0, 0)`.

## The algebra
Rotate `ξ'` to `(ρ, 0)`. `P` is homogeneous of degree two in `(cos θ, sin θ)` up to the bend term,
so three directions give three linear equations, and the penalty gives three more
(`core_eq_zero`). With `d = 1 - 2πiξ₃` and `f₁ = q - ρμ`, `q = ξ₃ - ic`:
`d f₁ = ξ₃(1 - 2πc) - i(2π|ξ|² + c)` (`one_sub_mul_f`) and the `(H₀₂, H₂₂)` block has determinant
`f₁² + 2aρ²/d`, `a` the bend in the direction of `ξ'` (`det_ne`). The other bends drop out.

## Remarks (not formalized)
* A Euclidean penalty with a NON-orthogonal frame moves the threshold. A float check with
  `A = [[1, 0.6], [0, 1]]`, `α ≡ 1.9`, `c = 1/(2π)` drives the least eigenvalue of the `6 × 6`
  form to about `2e-11`. That is why the penalty is stated in frame coordinates. For orthogonal
  `A` the two penalties have the same norm.

## Not covered
* No uniform order `-1` lower bound `c₀ / √(1 + ‖ξ‖²) · ‖H‖² ≤ …`: the statements here are
  pointwise in `ξ`, with no constant.
* The cut-off `ψ`: only `ψ ≡ 1`, as in #1593.
* Everything is at the symbol level. It says nothing about the boundary problem of the gauge on
  the cap's lower face (#1595).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D

open MeasureTheory Real Set
open MathlibExt.Analysis.Scattering.BentRayTangentEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open Matrix
open MathlibExt.Analysis.Scattering.BentRayTangentTensorSymbol3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D

/-! ## The algebraic core -/

/-- The six linear equations in the rotated entries `K` force `K = 0`, given `ρ ≠ 0`,
`f₁ = q - ρμ ≠ 0` and `f₁² + ρ² w₁ ≠ 0`. -/
theorem core_eq_zero {ρ q μ w₁ w₂ w₃ k00 k01 k11 k02 k12 k22 : ℂ} (hρ : ρ ≠ 0)
    (hf : q - ρ * μ ≠ 0) (hdet : (q - ρ * μ) ^ 2 + ρ ^ 2 * w₁ ≠ 0)
    (E1 : k00 + 2 * k02 * μ + k22 * (μ ^ 2 + w₁) = 0)
    (E2 : k11 + k22 * w₂ = 0)
    (E3 : 9 * k00 + 24 * k01 + 16 * k11 + 6 * (3 * k02 + 4 * k12) * μ + k22 * (9 * μ ^ 2 + 25 * w₃)
      = 0)
    (P0 : ρ * k00 + q * k02 = 0) (P1 : ρ * k01 + q * k12 = 0) (P2 : ρ * k02 + q * k22 = 0) :
    k00 = 0 ∧ k01 = 0 ∧ k11 = 0 ∧ k02 = 0 ∧ k12 = 0 ∧ k22 = 0 := by
  have h22 : k22 = 0 := by
    have : k22 * ((q - ρ * μ) ^ 2 + ρ ^ 2 * w₁) = 0 := by
      linear_combination ρ ^ 2 * E1 - ρ * P0 - (2 * ρ * μ - q) * P2
    exact (mul_eq_zero.1 this).resolve_right hdet
  have h02 : k02 = 0 := by
    have : ρ * k02 = 0 := by rw [h22] at P2; simpa using P2
    exact (mul_eq_zero.1 this).resolve_left hρ
  have h00 : k00 = 0 := by
    have : ρ * k00 = 0 := by rw [h02] at P0; simpa using P0
    exact (mul_eq_zero.1 this).resolve_left hρ
  have h11 : k11 = 0 := by rw [h22] at E2; simpa using E2
  have h12 : k12 = 0 := by
    have : k12 * (q - ρ * μ) = 0 := by
      rw [h00, h11, h02, h22] at E3
      linear_combination P1 - ρ * E3 / 24
    exact (mul_eq_zero.1 this).resolve_right hf
  have h01 : k01 = 0 := by
    have : ρ * k01 = 0 := by rw [h12] at P1; simpa using P1
    exact (mul_eq_zero.1 this).resolve_left hρ
  exact ⟨h00, h01, h11, h02, h12, h22⟩

/-- The real inequality behind `det₂ ≠ 0`: with `X = ξ₃ (1 - 2πc)` and `Y = 2π(ξ₃² + ρ²) + c`,
the real and imaginary parts of `(X - iY)² + 2aρ²(1 - 2πiξ₃)` do not vanish together. -/
theorem det_re_im_ne {a c ρ ζ : ℝ} (ha : 0 < a) (hc : 0 < c) (hρ : ρ ≠ 0)
    (hcond : (a < 4 * π * c ∧ 2 * π * c ≤ 1) ∨ 1 + a ≤ 2 * π * c) :
    ¬ ((ζ * (1 - 2 * π * c)) ^ 2 - (2 * π * (ζ ^ 2 + ρ ^ 2) + c) ^ 2 + 2 * a * ρ ^ 2 = 0 ∧
      2 * (ζ * (1 - 2 * π * c)) * (2 * π * (ζ ^ 2 + ρ ^ 2) + c) + 4 * π * a * ρ ^ 2 * ζ = 0) := by
  rintro ⟨hre, him⟩
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hpi := Real.pi_pos
  have ha4 : a < 4 * π * c := by
    rcases hcond with h | h
    · exact h.1
    · nlinarith
  have him' : ζ * ((1 - 2 * π * c) * (2 * π * (ζ ^ 2 + ρ ^ 2) + c) + 2 * π * a * ρ ^ 2) = 0 := by
    linear_combination him / 2
  rcases mul_eq_zero.1 him' with hz | hz
  · subst hz
    nlinarith [sq_nonneg (2 * π * ρ ^ 2 - c), mul_pos (sub_pos.2 ha4) hρ2]
  · rcases hcond with ⟨_, h2⟩ | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) (by positivity : (0:ℝ) ≤ 2 * π * (ζ ^ 2 + ρ ^ 2) + c),
        mul_pos (mul_pos (by positivity : (0:ℝ) < 2 * π) ha) hρ2]
    · have hζ : ζ ≠ 0 := by
        rintro rfl
        nlinarith [sq_nonneg (2 * π * ρ ^ 2 - c), mul_pos (sub_pos.2 ha4) hρ2]
      have hζ2 : 0 < ζ ^ 2 := by positivity
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * π * c - 1 - a)
        (by positivity : (0:ℝ) ≤ 2 * π * (ζ ^ 2 + ρ ^ 2) + c), mul_pos ha hζ2,
        mul_pos (mul_pos ha hζ2) hpi]

/-- `(1 - 2πiζ)(q - ρμ) = X - iY` for `q = ζ - ic`, `μ = 2πiρ/(1 - 2πiζ)`. -/
theorem one_sub_mul_f (c ρ ζ : ℝ) :
    (1 - 2 * π * Complex.I * ζ) * ((ζ - c * Complex.I) - ρ * tMu ρ ζ) =
      ((ζ * (1 - 2 * π * c) : ℝ) : ℂ) - ((2 * π * (ζ ^ 2 + ρ ^ 2) + c : ℝ) : ℂ) * Complex.I := by
  have h1 := one_sub_ne ζ
  rw [tMu]; field_simp; push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem f_ne (c ρ ζ : ℝ) (hc : 0 < c) : (ζ - c * Complex.I) - ρ * tMu ρ ζ ≠ 0 := by
  intro h
  have e := one_sub_mul_f c ρ ζ
  rw [h, mul_zero] at e
  have := congrArg Complex.im e
  simp [pow_two] at this
  nlinarith [Real.pi_pos, sq_nonneg ζ, sq_nonneg ρ]

theorem det_ne {a c ρ ζ : ℝ} (ha : 0 < a) (hc : 0 < c) (hρ : ρ ≠ 0)
    (hcond : (a < 4 * π * c ∧ 2 * π * c ≤ 1) ∨ 1 + a ≤ 2 * π * c) :
    ((ζ - c * Complex.I) - ρ * tMu ρ ζ) ^ 2 + (ρ : ℂ) ^ 2 * tW a ζ ≠ 0 := by
  intro h
  have h1 := one_sub_ne ζ
  have e : (1 - 2 * π * Complex.I * ζ) ^ 2 *
      (((ζ - c * Complex.I) - ρ * tMu ρ ζ) ^ 2 + (ρ : ℂ) ^ 2 * tW a ζ) =
      (((ζ * (1 - 2 * π * c) : ℝ) : ℂ) - ((2 * π * (ζ ^ 2 + ρ ^ 2) + c : ℝ) : ℂ) * Complex.I) ^ 2
        + 2 * a * ρ ^ 2 * (1 - 2 * π * Complex.I * ζ) := by
    rw [← one_sub_mul_f c ρ ζ, tW]; field_simp
  rw [h, mul_zero] at e
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  simp [pow_two] at hre him
  refine det_re_im_ne (ζ := ζ) ha hc hρ hcond ⟨?_, ?_⟩
  · linear_combination -hre
  · linear_combination him

/-! ## The complexified quadratic and the penalty vectors -/

/-- `H(u, v) = ∑ᵢⱼ Hᵢⱼ uᵢ vⱼ` for a complex matrix. -/
def cb (H : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ) : ℂ := ∑ i, ∑ j, H i j * u i * v j

/-- The horizontal direction `(cos θ, sin θ, 0)` (frame coordinates). -/
def dirC (θ : ℝ) : Fin 3 → ℂ := ![(Real.cos θ : ℂ), (Real.sin θ : ℂ), 0]

/-- `e₃`. -/
def e3C : Fin 3 → ℂ := ![0, 0, 1]

/-- `η(θ) = ξ₀ cos θ + ξ₁ sin θ`. -/
def etaC (ξ : E3) (θ : ℝ) : ℝ := ξ 0 * Real.cos θ + ξ 1 * Real.sin θ

/-- The complex-linear extension of `#1593`'s `tP` (frame coordinates, `A = 1`):
`P(θ) = H(D, D) + (H(D, e₃) + H(e₃, D)) μ + H₂₂ (μ² + w)`. -/
def pCa (a : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) : ℂ :=
  cb H (dirC θ) (dirC θ) + (cb H (dirC θ) e3C + cb H e3C (dirC θ)) * tMu (etaC ξ θ) (ξ 2) +
    H 2 2 * (tMu (etaC ξ θ) (ξ 2) ^ 2 + tW a (ξ 2))

/-- `P(θ)` with the bend `α(θ)` of the direction `θ`. -/
def pC (α : ℝ → ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) : ℂ := pCa (α θ) ξ H θ

/-- The conjugated penalty vector `ξ - i c e₃` (the sign of the L²-adjoint of `e^{-c x₃} δ e^{c x₃}`
in the `2π` Fourier convention). -/
def penM (c : ℝ) (ξ : E3) : Fin 3 → ℂ := ![(ξ 0 : ℂ), (ξ 1 : ℂ), (ξ 2 : ℂ) - c * Complex.I]

/-- The other sign, `ξ + i c e₃`, which has an exact zero (`plus_sign_zero`). -/
def penP (c : ℝ) (ξ : E3) : Fin 3 → ℂ := ![(ξ 0 : ℂ), (ξ 1 : ℂ), (ξ 2 : ℂ) + c * Complex.I]

theorem pCa_expand (a : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) :
    pCa a ξ H θ =
      H 0 0 * (Real.cos θ : ℂ) ^ 2 + (H 0 1 + H 1 0) * Real.cos θ * Real.sin θ +
        H 1 1 * (Real.sin θ : ℂ) ^ 2 +
        ((H 0 2 + H 2 0) * Real.cos θ + (H 1 2 + H 2 1) * Real.sin θ) *
          tMu (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) (ξ 2) +
        H 2 2 * (tMu (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) (ξ 2) ^ 2 + tW a (ξ 2)) := by
  simp only [pCa, cb, dirC, e3C, etaC, Fin.sum_univ_three]
  simp
  ring

theorem tMu_zero (ζ : ℝ) : tMu 0 ζ = 0 := by simp [tMu]

theorem tMu_smul (r η ζ : ℝ) : tMu (r * η) ζ = r * tMu η ζ := by
  simp only [tMu]; push_cast; ring

theorem cos_sin_arg34 :
    Real.cos (Complex.arg (3 + 4 * Complex.I)) = 3 / 5 ∧
      Real.sin (Complex.arg (3 + 4 * Complex.I)) = 4 / 5 := by
  have hn : ‖(3 + 4 * Complex.I : ℂ)‖ = 5 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.im_ofNat, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    rw [show (3 * 3 + 4 * 4 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 : (3 + 4 * Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [Complex.cos_arg h0, Complex.sin_arg, hn]
  simp

theorem exists_rep (φ : ℝ) :
    ∃ θ ∈ Icc 0 (2 * π), Real.cos θ = Real.cos φ ∧ Real.sin θ = Real.sin φ := by
  have h := self_sub_toIcoDiv_zsmul two_pi_pos 0 φ
  rw [zsmul_eq_mul] at h
  refine ⟨toIcoMod two_pi_pos 0 φ, Ico_subset_Icc_self (by
    simpa using toIcoMod_mem_Ico two_pi_pos 0 φ), ?_, ?_⟩
  · rw [← h, Real.cos_sub_int_mul_two_pi]
  · rw [← h, Real.sin_sub_int_mul_two_pi]

/-! ## The kernel -/

/-- `P` at `θ` depends on `θ` only through `(cos θ, sin θ)` and the bend `a`. -/
theorem pCa_congr {a : ℝ} {ξ : E3} {H : Matrix (Fin 3) (Fin 3) ℂ} {θ φ : ℝ}
    (hc : Real.cos θ = Real.cos φ) (hs : Real.sin θ = Real.sin φ) :
    pCa a ξ H θ = pCa a ξ H φ := by
  rw [pCa_expand, pCa_expand, hc, hs]

/-- **The kernel is trivial.** Let `α` be any continuous bend with `0 < α₀ ≤ α ≤ α₁`, and `c > 0`
with either `α₁ < 4πc` and `2πc ≤ 1`, or `1 + α₁ ≤ 2πc`. If a complex symmetric `H` has
`P(θ) = 0` for every `θ ∈ [0, 2π]` and `H (ξ - i c e₃) = 0`, then `H = 0`. -/
theorem kernel_eq_zero {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) {c : ℝ} (hc : 0 < c)
    (hcond : (α₁ < 4 * π * c ∧ 2 * π * c ≤ 1) ∨ 1 + α₁ ≤ 2 * π * c) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.transpose = H)
    (hP : ∀ θ ∈ Icc 0 (2 * π), pC α ξ H θ = 0) (hpen : H *ᵥ penM c ξ = 0) : H = 0 := by
  have h01 : H 1 0 = H 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hH 0) 1
  have h02 : H 2 0 = H 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hH 0) 2
  have h12 : H 2 1 = H 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hH 1) 2
  -- every direction gives an equation, with a bend in `[α₀, α₁]`
  have dir : ∀ φ : ℝ, ∃ a : ℝ, α₀ ≤ a ∧ a ≤ α₁ ∧ pCa a ξ H φ = 0 := by
    intro φ
    obtain ⟨θ, hθ, hcθ, hsθ⟩ := exists_rep φ
    exact ⟨α θ, hα.lo θ, hα.hi θ, by rw [← pCa_congr hcθ hsθ]; exact hP θ hθ⟩
  set ζ := ξ 2 with hζ
  set q : ℂ := (ζ : ℂ) - c * Complex.I with hq
  have v0 := congrFun hpen 0
  have v1 := congrFun hpen 1
  have v2 := congrFun hpen 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, penM, Pi.zero_apply] at v0 v1 v2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at v0 v1 v2
  rw [← hζ] at v0 v1 v2
  rw [h01] at v1; rw [h02, h12] at v2
  have hq0 : q ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [hq] at this; linarith
  obtain ⟨b34, hb34c, hb34s⟩ : ∃ β : ℝ, Real.cos β = 3 / 5 ∧ Real.sin β = 4 / 5 :=
    ⟨_, cos_sin_arg34.1, cos_sin_arg34.2⟩
  set z : ℂ := (ξ 0 : ℂ) + ξ 1 * Complex.I with hz
  by_cases hz0 : z = 0
  · -- `ξ' = 0`
    have hx0 : ξ 0 = 0 := by simpa [hz] using congrArg Complex.re hz0
    have hx1 : ξ 1 = 0 := by simpa [hz] using congrArg Complex.im hz0
    rw [hx0, hx1] at v0 v1 v2
    have H02 : H 0 2 = 0 := by
      simp at v0; exact v0.resolve_right hq0
    have H12 : H 1 2 = 0 := by
      simp at v1; exact v1.resolve_right hq0
    have H22 : H 2 2 = 0 := by
      simp at v2; exact v2.resolve_right hq0
    have ev : ∀ φ : ℝ, H 0 0 * (Real.cos φ : ℂ) ^ 2 + 2 * H 0 1 * Real.cos φ * Real.sin φ +
        H 1 1 * (Real.sin φ : ℂ) ^ 2 = 0 := by
      intro φ
      obtain ⟨a, -, -, hφ⟩ := dir φ
      rw [pCa_expand, hx0, hx1, h01, h02, h12, H02, H12, H22] at hφ
      linear_combination hφ
    have e0 := ev 0
    have e1 := ev (π / 2)
    have e2 := ev b34
    rw [Real.cos_zero, Real.sin_zero] at e0
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at e1
    rw [hb34c, hb34s] at e2
    push_cast at e0 e1 e2
    have e0' : H 0 0 = 0 := by linear_combination e0
    have H11 : H 1 1 = 0 := by linear_combination e1
    have H01 : H 0 1 = 0 := by
      linear_combination (25 / 24 : ℂ) * e2 - (9 / 24 : ℂ) * e0' - (16 / 24 : ℂ) * H11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e0', H01, H11, H02, H12, H22, h01, h02, h12]
  · -- `ξ' ≠ 0`: rotate to the frame `(u, u⊥, e₃)` with `u = ξ'/ρ`
    set ρ : ℝ := ‖z‖ with hρdef
    have hρ : ρ ≠ 0 := by simpa [hρdef] using hz0
    have hρ2 : ρ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [hρdef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hz]; ring
    set φ₁ := Complex.arg z
    set u0 : ℝ := ξ 0 / ρ
    set u1 : ℝ := ξ 1 / ρ
    have hc1 : Real.cos φ₁ = u0 := by rw [Complex.cos_arg hz0]; simp [hz, u0, hρdef]
    have hs1 : Real.sin φ₁ = u1 := by rw [Complex.sin_arg]; simp [hz, u1, hρdef]
    have hx0 : ξ 0 = ρ * u0 := by simp only [u0]; field_simp
    have hx1 : ξ 1 = ρ * u1 := by simp only [u1]; field_simp
    have hu : u0 ^ 2 + u1 ^ 2 = 1 := by
      simp only [u0, u1]; field_simp; linarith
    have huC : (u0 : ℂ) ^ 2 + (u1 : ℂ) ^ 2 = 1 := by exact_mod_cast hu
    set μ := tMu ρ ζ with hμ
    -- the three directions
    obtain ⟨a1, ha1l, ha1h, E1⟩ := dir φ₁
    obtain ⟨a2, -, -, E2⟩ := dir (φ₁ + π / 2)
    obtain ⟨a3, -, -, E3⟩ := dir (φ₁ + b34)
    rw [pCa_expand, hc1, hs1, hx0, hx1] at E1
    rw [pCa_expand, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hc1, hs1, hx0, hx1] at E2
    rw [pCa_expand, Real.cos_add, Real.sin_add, hc1, hs1, hb34c, hb34s, hx0, hx1] at E3
    have eta1 : ρ * u0 * u0 + ρ * u1 * u1 = ρ := by linear_combination ρ * hu
    have eta2 : ρ * u0 * -u1 + ρ * u1 * u0 = 0 := by ring
    have eta3 : ρ * u0 * (u0 * (3 / 5) - u1 * (4 / 5)) + ρ * u1 * (u1 * (3 / 5) + u0 * (4 / 5)) =
        3 / 5 * ρ := by linear_combination 3 / 5 * ρ * hu
    rw [eta1] at E1
    rw [eta2, tMu_zero] at E2
    rw [eta3, tMu_smul, ← hμ] at E3
    rw [← hμ] at E1
    rw [h01, h02, h12] at E1 E2 E3
    rw [← hζ] at E1 E2 E3
    rw [hx0, hx1] at v0 v1 v2
    have core := core_eq_zero (ρ := (ρ : ℂ)) (q := q) (μ := μ) (w₁ := tW a1 ζ) (w₂ := tW a2 ζ)
      (w₃ := tW a3 ζ)
      (k00 := H 0 0 * u0 ^ 2 + 2 * H 0 1 * u0 * u1 + H 1 1 * u1 ^ 2)
      (k01 := -(H 0 0 * u0 * u1) + H 0 1 * (u0 ^ 2 - u1 ^ 2) + H 1 1 * u0 * u1)
      (k11 := H 0 0 * u1 ^ 2 - 2 * H 0 1 * u0 * u1 + H 1 1 * u0 ^ 2)
      (k02 := H 0 2 * u0 + H 1 2 * u1) (k12 := -(H 0 2 * u1) + H 1 2 * u0) (k22 := H 2 2)
      (by exact_mod_cast hρ) (f_ne c ρ ζ hc)
      (det_ne (lt_of_lt_of_le hα.pos ha1l) hc hρ (by
        rcases hcond with h | h
        · exact Or.inl ⟨lt_of_le_of_lt ha1h h.1, h.2⟩
        · exact Or.inr (by linarith)))
      (by linear_combination E1) (by push_cast at E2 ⊢; linear_combination E2)
      (by push_cast at E3 ⊢; linear_combination 25 * E3)
      (by push_cast at v0 v1 ⊢; linear_combination (u0 : ℂ) * v0 + (u1 : ℂ) * v1)
      (by push_cast at v0 v1 ⊢; linear_combination -(u1 : ℂ) * v0 + (u0 : ℂ) * v1)
      (by push_cast at v2 ⊢; linear_combination v2)
    obtain ⟨k00, k01, k11, k02, k12, k22⟩ := core
    have H00 : H 0 0 = 0 := by
      linear_combination (u0 : ℂ) ^ 2 * k00 - 2 * (u0 : ℂ) * u1 * k01 + (u1 : ℂ) ^ 2 * k11 -
        H 0 0 * ((u0 : ℂ) ^ 2 + (u1 : ℂ) ^ 2 + 1) * huC
    have H01 : H 0 1 = 0 := by
      linear_combination (u0 : ℂ) * u1 * k00 + ((u0 : ℂ) ^ 2 - (u1 : ℂ) ^ 2) * k01 -
        (u0 : ℂ) * u1 * k11 - H 0 1 * ((u0 : ℂ) ^ 2 + (u1 : ℂ) ^ 2 + 1) * huC
    have H11 : H 1 1 = 0 := by
      linear_combination (u1 : ℂ) ^ 2 * k00 + 2 * (u0 : ℂ) * u1 * k01 + (u0 : ℂ) ^ 2 * k11 -
        H 1 1 * ((u0 : ℂ) ^ 2 + (u1 : ℂ) ^ 2 + 1) * huC
    have H02 : H 0 2 = 0 := by
      linear_combination (u0 : ℂ) * k02 - (u1 : ℂ) * k12 - H 0 2 * huC
    have H12 : H 1 2 = 0 := by
      linear_combination (u1 : ℂ) * k02 + (u0 : ℂ) * k12 - H 1 2 * huC
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H00, H01, H11, H02, H12, k22, h01, h02, h12]

/-! ## Positivity of the symbol plus the penalty -/

/-- `‖v‖² = ∑ᵢ |vᵢ|²` on `ℂ³`. -/
def nsq (v : Fin 3 → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem nsq_nonneg (v : Fin 3 → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem nsq_eq_zero {v : Fin 3 → ℂ} (h : nsq v = 0) : v = 0 := by
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (v j)).1 h k
    (Finset.mem_univ _)
  simpa using this

theorem tWt_pos (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) : 0 < tWt α A ξ θ := by
  rw [tWt]; positivity

theorem continuous_pC {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℂ) : Continuous (pC α ξ H) := by
  have hd := one_sub_ne (ξ 2)
  have e : pC α ξ H = fun θ => pCa (α θ) ξ H θ := rfl
  rw [e]
  simp only [pCa_expand, tMu, tW]
  have := hα.cont
  fun_prop

theorem continuous_tWt {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : Continuous (tWt α A ξ) := by
  have := hα.cont
  have hne : ∀ θ, α θ * (1 + 4 * π ^ 2 * ξ 2 ^ 2) ≠ 0 := fun θ =>
    (mul_pos (hα.pos' θ) (by positivity)).ne'
  unfold tWt etaTh
  exact continuous_const.mul (Real.continuous_exp.comp (Continuous.neg (Continuous.div
    (by fun_prop) (by fun_prop) hne)))

/-- **Order-free positivity, complex form (frame coordinates).** Under the threshold of
`kernel_eq_zero`, every complex symmetric `H ≠ 0` has
`0 < ∫₀^{2π} wt |P|² + ‖H (ξ - i c e₃)‖²`. -/
theorem symbol_add_pen_pos {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) {c : ℝ}
    (hc : 0 < c) (hcond : (α₁ < 4 * π * c ∧ 2 * π * c ≤ 1) ∨ 1 + α₁ ≤ 2 * π * c) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.transpose = H) (hne : H ≠ 0) :
    0 < (∫ θ in Ioc 0 (2 * π), tWt α 1 ξ θ * Complex.normSq (pC α ξ H θ)) +
      nsq (H *ᵥ penM c ξ) := by
  set f : ℝ → ℝ := fun θ => tWt α 1 ξ θ * Complex.normSq (pC α ξ H θ) with hf
  have fcont : Continuous f :=
    (continuous_tWt hα 1 ξ).mul (Complex.continuous_normSq.comp (continuous_pC hα ξ H))
  have fnn : ∀ θ, 0 ≤ f θ := fun θ =>
    mul_nonneg (tWt_pos α 1 ξ θ).le (Complex.normSq_nonneg _)
  have hI : 0 ≤ ∫ θ in Ioc 0 (2 * π), f θ := setIntegral_nonneg measurableSet_Ioc fun θ _ => fnn θ
  rcases (add_nonneg hI (nsq_nonneg _)).lt_or_eq with h | h
  · exact h
  exfalso
  have h1 : ∫ θ in Ioc 0 (2 * π), f θ = 0 := by linarith [nsq_nonneg (H *ᵥ penM c ξ)]
  have h2 : nsq (H *ᵥ penM c ξ) = 0 := by linarith
  have hint : IntegrableOn f (Ioc 0 (2 * π)) :=
    (fcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fnn) hint).1 h1
  have hae' : f =ᵐ[volume.restrict (Icc 0 (2 * π))] 0 := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume (by positivity : (0:ℝ) ≠ 2 * π) hae'
    fcont.continuousOn continuous_const.continuousOn
  apply hne
  refine kernel_eq_zero hα hc hcond ξ H hH (fun θ hθ => ?_) (nsq_eq_zero h2)
  have := heq hθ
  simp only [hf, Pi.zero_apply] at this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (tWt_pos α 1 ξ θ).ne'
  · exact Complex.normSq_eq_zero.1 h

/-! ## The two zeros: the plus sign, and the threshold `α₁ = 4πc` -/

/-- The zero of the plus sign: `ξ = (√(c/2π), 0, 0)`. -/
def xiPlus (c : ℝ) : E3 := !₂[√(c / (2 * π)), 0, 0]

/-- `H = -2πiρ (e₀ ⊗ e₁ + e₁ ⊗ e₀) + (e₁ ⊗ e₂ + e₂ ⊗ e₁)`, which is `-2πi (ξ + i e₃/(2π)) ⊗_s e₁`
up to the factor 2 of the symmetrization. -/
def hPlus (c : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -2 * π * Complex.I * √(c / (2 * π)), 0;
     -2 * π * Complex.I * √(c / (2 * π)), 0, 1;
     0, 1, 0]

theorem hPlus_symm (c : ℝ) : (hPlus c).transpose = hPlus c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hPlus]

theorem hPlus_ne (c : ℝ) : hPlus c ≠ 0 := by
  intro h; have := congrFun (congrFun h 1) 2; simp [hPlus] at this

/-- With the plus sign, `P ≡ 0` for every bend and `H (ξ + i c e₃) = 0`. -/
theorem plus_sign_zero {c : ℝ} (hc : 0 < c) (α : ℝ → ℝ) :
    (∀ θ, pC α (xiPlus c) (hPlus c) θ = 0) ∧ hPlus c *ᵥ penP c (xiPlus c) = 0 := by
  have hρ : (√(c / (2 * π)) : ℝ) ^ 2 = c / (2 * π) := Real.sq_sqrt (by positivity)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨fun θ => ?_, ?_⟩
  · rw [pC, pCa_expand]
    simp [xiPlus, hPlus, tMu]
    ring
  · funext i
    fin_cases i
    · simp [hPlus, penP, xiPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp only [mulVec, dotProduct, hPlus, neg_mul, Fin.mk_one, Fin.isValue, of_apply, cons_val',
        cons_val_fin_one, cons_val_one, cons_val_zero, penP, xiPlus, Complex.ofReal_zero, cons_val,
        zero_add, Fin.sum_univ_three, mul_zero, add_zero, one_mul, Pi.zero_apply]
      have : ((√(c / (2 * π)) : ℝ) : ℂ) ^ 2 = c / (2 * π) := by exact_mod_cast hρ
      linear_combination (norm := skip) (-2 * π * Complex.I) * this
      field_simp
      ring
    · simp [hPlus, penP, xiPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- So the plus-sign form vanishes on a nonzero `H`. -/
theorem plus_sign_form_zero {c : ℝ} (hc : 0 < c) (α : ℝ → ℝ) :
    (∫ θ in Ioc 0 (2 * π), tWt α 1 (xiPlus c) θ * Complex.normSq (pC α (xiPlus c) (hPlus c) θ)) +
      nsq (hPlus c *ᵥ penP c (xiPlus c)) = 0 := by
  obtain ⟨h1, h2⟩ := plus_sign_zero hc α
  simp [h1, h2, nsq]

/-- The threshold zero: `ξ = (1/(2π), 0, 0)`. -/
def xiThr : E3 := !₂[1 / (2 * π), 0, 0]

/-- `H = diag(-1, -4, 1) + i (e₀ ⊗ e₂ + e₂ ⊗ e₀)`. -/
def hThr : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, Complex.I; 0, -4, 0; Complex.I, 0, 1]

theorem hThr_symm : hThr.transpose = hThr := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hThr]

theorem hThr_ne : hThr ≠ 0 := by
  intro h; have := congrFun (congrFun h 2) 2; simp [hThr] at this

/-- **Sharpness.** For the constant bend `α ≡ 2` and `c = 1/(2π)` (so `α₁ = 4πc`), `P ≡ 0` and
`H (ξ - i c e₃) = 0` for `hThr ≠ 0`: `kernel_eq_zero` fails at the threshold. -/
theorem threshold_zero :
    (∀ θ, pC (fun _ => 2) xiThr hThr θ = 0) ∧ hThr *ᵥ penM (1 / (2 * π)) xiThr = 0 := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨fun θ => ?_, ?_⟩
  · rw [pC, pCa_expand]
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hm : tMu (xiThr 0 * Real.cos θ + xiThr 1 * Real.sin θ) (xiThr 2) =
        Complex.I * Real.cos θ := by
      simp [xiThr, tMu]; field_simp
    have hw : tW 2 (xiThr 2) = 4 := by simp [xiThr, tW]; norm_num
    rw [hm, hw]
    simp only [hThr, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      Complex.ofReal_cos, neg_mul, one_mul, cons_val_one, add_zero, zero_mul, Complex.ofReal_sin,
      cons_val]
    push_cast at hcs ⊢
    linear_combination (norm := ring_nf) (-4 : ℂ) * hcs
    rw [Complex.I_sq]; ring
  · funext i
    fin_cases i
    · simp [hThr, penM, xiThr, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring_nf; simp [Complex.I_sq]
    · simp [hThr, penM, xiThr, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [hThr, penM, xiThr, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring

/-- So at the threshold the form vanishes on a nonzero `H`. -/
theorem threshold_form_zero :
    (∫ θ in Ioc 0 (2 * π), tWt (fun _ => 2) 1 xiThr θ *
        Complex.normSq (pC (fun _ => 2) xiThr hThr θ)) +
      nsq (hThr *ᵥ penM (1 / (2 * π)) xiThr) = 0 := by
  obtain ⟨h1, h2⟩ := threshold_zero
  rw [h2]
  simp [h1, nsq]

/-! ## Back to `#1593`'s real symbol, in a general frame -/

/-- `M = diag(A, 1)`. -/
def frameM (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, 1]

/-- The tensor in frame coordinates, `H̃ = Mᵀ H M`. -/
def frameH (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := (frameM A).transpose * H * frameM A

/-- The frequency in frame coordinates, `(Aᵀ ξ', ξ₃)`. -/
def frameXi (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : E3 := !₂[etaX A ξ, etaY A ξ, ξ 2]

theorem tP_eq_pC (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    tP α A ξ H θ = pC α (frameXi A ξ) ((frameH A H).map (↑)) θ := by
  have he : etaTh A ξ θ = frameXi A ξ 0 * Real.cos θ + frameXi A ξ 1 * Real.sin θ := by
    simp [etaTh, frameXi]
  rw [pC, pCa_expand, tP]
  simp only [he]
  have h2 : frameXi A ξ 2 = ξ 2 := by simp [frameXi]
  rw [h2]
  simp [AugmentedSolenoidalTensorEllipticity3D.bil, anisoDir, e3, frameH, frameM, Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

theorem tWt_eq (α : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) :
    tWt α A ξ θ = tWt α 1 (frameXi A ξ) θ := by
  simp [tWt, etaTh, frameXi, etaX, etaY]

theorem frameH_symm (A : Matrix (Fin 2) (Fin 2) ℝ) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.transpose = H) : (frameH A H).transpose = frameH A H := by
  simp [frameH, Matrix.transpose_mul, hH, Matrix.mul_assoc]

theorem det_frameM (A : Matrix (Fin 2) (Fin 2) ℝ) : (frameM A).det = A.det := by
  simp [frameM, Matrix.det_fin_three, Matrix.det_fin_two]

theorem frameH_ne {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hne : H ≠ 0) : frameH A H ≠ 0 := by
  intro h
  apply hne
  have hu : IsUnit (frameM A).det := by rw [det_frameM]; exact hA.isUnit
  have hut : IsUnit (frameM A).transpose.det := by rw [Matrix.det_transpose]; exact hu
  have : H = ((frameM A).transpose)⁻¹ * frameH A H * (frameM A)⁻¹ := by
    rw [frameH, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hut, Matrix.one_mul]
  rw [this, h]; simp

/-- **`#1593`'s real symbol plus the frame-coordinate penalty is positive.** For an invertible
frame `A`, a real symmetric `H ≠ 0` and the threshold of `kernel_eq_zero`,
`0 < Re Q_tan(ξ, H) + ‖H̃ (Aᵀξ', ξ₃ - i c)‖²` with `H̃ = Mᵀ H M`. -/
theorem tangent_symbol_add_pen_pos {α₀ α₁ : ℝ} {α : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) {c : ℝ}
    (hc : 0 < c) (hcond : (α₁ < 4 * π * c ∧ 2 * π * c ≤ 1) ∨ 1 + α₁ ≤ 2 * π * c)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (ξ : E3) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.transpose = H) (hne : H ≠ 0) :
    0 < (tangentBpSymbol α (fun _ => 1) A ξ H).re +
      nsq ((frameH A H).map (↑) *ᵥ penM c (frameXi A ξ)) := by
  rw [BentRayTangentEllipticity3D.BendBounds.tangentBpSymbol_one_eq_wt hα, Complex.ofReal_re]
  have e : (fun θ => tWt α A ξ θ * Complex.normSq (tP α A ξ H θ)) =
      fun θ => tWt α 1 (frameXi A ξ) θ *
        Complex.normSq (pC α (frameXi A ξ) ((frameH A H).map (↑)) θ) := by
    funext θ; rw [tWt_eq, tP_eq_pC]
  rw [e]
  refine symbol_add_pen_pos hα hc hcond _ _ ?_ ?_
  · rw [← Matrix.transpose_map, frameH_symm A hH]
  · intro h
    apply frameH_ne hA hne
    ext i j
    simpa using congrFun (congrFun h i) j

end MathlibExt.Analysis.Scattering.BentRayConjugatedEllipticity3D
