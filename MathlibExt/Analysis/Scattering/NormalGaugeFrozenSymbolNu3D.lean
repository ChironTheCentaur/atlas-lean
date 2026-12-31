/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalGaugeFrozenSymbol3D
public import MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D

/-!
# W6d′ in the frequency variable `ν` of W6a's spaces

Restates `normalGauge_frozen_symbol_lower_bound` at `ζ = 2π ν` with W6a's names
(`NormalGaugeSpaces3D`): `zetaSq F ν = |z|² + e²`, `rho F ν = |z|² / (|z|² + e²)` and
`xWt F k ν = rho F ν ^ k`. The tangential components in the `η`-frame,
`η = 2π (ν₁, ν₂) = e (cos φ, sin φ)`, are ordered as in W6a:
`U 0 = u⊥⊥`, `U 1 = u_η⊥` (unit symmetric tensor), `U 2 = u_ηη`.

Main results:
* `ngFrameCoord` : the three η-frame coordinates `U`.
* `xWeightSq_eq_sum_xWt` : `xWeightSq` is W6a's `∑ₖ xWt F k ν ‖U k‖²`.
* `exists_polar` : every `η` has a polar frame.
* `normalGauge_frozen_symbol_lower_bound_nu` :
  `c² ∑ₖ xWt F k ν ‖U k‖² ≤ zetaSq F ν ‖a_N(2πν) u‖²`.
* `normalGauge_frozen_symbol_lower_bound_nu_chi` : the same with the own-bend `χ` weight.

Credit: Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021), arXiv 1702.03638.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NormalGaugeFrozenSymbolNu3D

open Real
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.NormalGaugeFrozenSymbol3D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 zetaSq)
open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D (xiSq rho xWt)

/-- η-frame coordinates of a tangential tensor, in W6a's order `(⊥⊥, η⊥, ηη)`. -/
noncomputable def ngFrameCoord (φ : ℝ) (u : Fin 6 → ℂ) : Fin 3 → ℂ :=
  ![rotU φ u 2, rotU φ u 5, rotU φ u 1]

lemma exists_polar (x y : ℝ) : ∃ e φ : ℝ, 0 ≤ e ∧ x = e * Real.cos φ ∧ y = e * Real.sin φ := by
  refine ⟨‖(⟨x, y⟩ : ℂ)‖, Complex.arg ⟨x, y⟩, norm_nonneg _, ?_, ?_⟩
  · rw [Complex.norm_mul_cos_arg]
  · rw [Complex.norm_mul_sin_arg]

lemma zetaSq_eq {F e φ : ℝ} {ν : E3} (h1 : 2 * π * ν 1 = e * Real.cos φ)
    (h2 : 2 * π * ν 2 = e * Real.sin φ) :
    zetaSq F ν = ‖zParam F (2 * π * ν 0)‖ ^ 2 + e ^ 2 := by
  unfold zetaSq
  rw [norm_sq_zParam, h1, h2]
  have := Real.cos_sq_add_sin_sq φ
  linear_combination e ^ 2 * this

lemma xWeightSq_eq_sum_xWt {F e φ : ℝ} {ν : E3} (h1 : 2 * π * ν 1 = e * Real.cos φ)
    (h2 : 2 * π * ν 2 = e * Real.sin φ) (u : Fin 6 → ℂ) :
    xWeightSq F (2 * π * ν 0) e (rotU φ u 1) (rotU φ u 2) (rotU φ u 5) =
      ∑ k : Fin 3, xWt F k ν * ‖ngFrameCoord φ u k‖ ^ 2 := by
  have hρ : rho F ν = ‖zParam F (2 * π * ν 0)‖ ^ 2 / (‖zParam F (2 * π * ν 0)‖ ^ 2 + e ^ 2) := by
    unfold rho xiSq; rw [zetaSq_eq h1 h2, norm_sq_zParam]
  unfold xWeightSq
  simp only [Fin.sum_univ_three, xWt, ngFrameCoord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, one_mul, hρ]

/-- **W6d′ in W6a's variables.** For `ζ = 2π ν`, a polar frame `2π (ν₁, ν₂) = e (cos φ, sin φ)`
and tangential `u`: `c² ∑ₖ xWt F k ν ‖U k‖² ≤ zetaSq F ν ‖a_N(ζ) u‖²`,
`c = ngFrozenConst F κ_min κ_max w_min`. -/
theorem normalGauge_frozen_symbol_lower_bound_nu
    {F κ_min κ_max w_min : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hw_min : 0 < w_min)
    (a₁ a₂ b : ℝ) (w : ℝ → ℝ)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (hw_bd : ∀ κ : ℝ, κ_min ≤ κ → κ ≤ κ_max → w_min ≤ w κ)
    (ν : E3) {e φ : ℝ} (he : 0 ≤ e) (h1 : 2 * π * ν 1 = e * Real.cos φ)
    (h2 : 2 * π * ν 2 = e * Real.sin φ)
    (u : Fin 6 → ℂ) (hu0 : u 0 = 0) (hu3 : u 3 = 0) (hu4 : u 4 = 0) :
    ngFrozenConst F κ_min κ_max w_min ^ 2 * ∑ k : Fin 3, xWt F k ν * ‖ngFrameCoord φ u k‖ ^ 2 ≤
      zetaSq F ν *
        normSq6 (scatNormalOpSym F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) w u) := by
  rw [← xWeightSq_eq_sum_xWt h1 h2, zetaSq_eq h1 h2, h1, h2]
  exact normalGauge_frozen_symbol_lower_bound hF hκmin hw_min a₁ a₂ b _ e φ w hbend hw_cont
    hw_bd he u hu0 hu3 hu4

/-- **W6d′ in W6a's variables, own-bend weight** `w = scatChiWeight F S χ`,
`w_min = (π / κ_max) ∫ χ²`. -/
theorem normalGauge_frozen_symbol_lower_bound_nu_chi
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ : 0 < ∫ lam in (-S)..S, χ lam ^ 2)
    (a₁ a₂ b : ℝ)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (ν : E3) {e φ : ℝ} (he : 0 ≤ e) (h1 : 2 * π * ν 1 = e * Real.cos φ)
    (h2 : 2 * π * ν 2 = e * Real.sin φ)
    (u : Fin 6 → ℂ) (hu0 : u 0 = 0) (hu3 : u 3 = 0) (hu4 : u 4 = 0) :
    ngFrozenConst F κ_min κ_max ((Real.pi / κ_max) * ∫ lam in (-S)..S, χ lam ^ 2) ^ 2 *
        ∑ k : Fin 3, xWt F k ν * ‖ngFrameCoord φ u k‖ ^ 2 ≤
      zetaSq F ν * normSq6 (scatNormalOpSym F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1)
        (2 * π * ν 2) (scatChiWeight F S χ) u) := by
  rw [← xWeightSq_eq_sum_xWt h1 h2, zetaSq_eq h1 h2, h1, h2]
  exact normalGauge_frozen_symbol_lower_bound_chi hF hκmin hS hχ_cont hχ a₁ a₂ b _ e φ hbend
    he u hu0 hu3 hu4

end MathlibExt.Analysis.Scattering.NormalGaugeFrozenSymbolNu3D
