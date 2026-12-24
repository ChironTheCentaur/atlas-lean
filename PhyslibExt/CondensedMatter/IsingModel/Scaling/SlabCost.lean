/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Cost of One Central Label (Qiu, Lemma `lem:cost`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Lemma `lem:cost`, eq. `(cost)`:
`‖D_{4h}(B_{j,n}) W_i(z)‖ ≤ C_r (1+|i|)^{-r} h^{-2} J^{o(1)}` on `|Re z| < a₀`, `|Im z| < Y₀ - 1`.

The proof in the paper is a three-lines argument with the multiplier `A^{N f_±(z)}`,
`A = max(I, Q/M)`, `Q = (D^*D)^{1/2}`, `f_±(z) = sinh(μ(Y₀ ± iz)) / sinh(μY₀)`:
the multiplier is unitary on the two vertical sides and the outer horizontal side, it is controlled
by `A^{2N} ≤ I + (Q/M)^{2N}` on the real side, and the maximum principle bounds
`‖A^{N f_±(z)} W(z)‖` throughout; where `N Re f_± ≥ 1`, `‖Q W(z)‖ ≤ M ‖A W(z)‖` is bounded too.

This file proves that argument for an arbitrary bounded self-adjoint `T` (`= Q/M`) on a complex
Hilbert space and an arbitrary vector-valued function `W` holomorphic on the open rectangle
`|Re z| < a`, `|Im z| < Y`, `a = π/(2μ)`, continuous on its closure. All operator powers are those
of a bounded operator (the paper's bounded truncation), and `A^w` is the bounded operator
`cfc (v ↦ max(1,|v|)^w) T = exp (w • log A)`, so no unbounded operator is used.

Main results:
* `norm_apply_le_of_threeLines`: if `‖W z‖ ≤ C₀` on the closed rectangle and
  `‖T^N W x‖ ≤ C₁` on the real side, then `‖T (W z)‖ ≤ √(C₀² + C₁²)` wherever
  `1 ≤ N cos(μ Re z) sinh(μ(Y - |Im z|)) / sinh(μY)`.
* `norm_apply_le_cost`: the paper's form. With `Q` self-adjoint, `M > 0`,
  `‖Q^N W x‖ ≤ C₁ M^N` on the real side, heights `N ≥ K₀ e^{μY}` and
  `1 ≤ K₀ cos(μa₀)(1 - e^{-2μ})`: `‖Q (W z)‖ ≤ M √(C₀² + C₁²)` on `|Re z| ≤ a₀`, `|Im z| ≤ Y - 1`.
* `norm_sqrt_apply`, `sqrt_pow_two_mul`: for `Q = (D^*D)^{1/2}` (`CFC.sqrt`), `‖Q v‖ = ‖D v‖` and
  `Q^{2k} = (D^*D)^k`, so the real-side input is the form of `(D^*D)^N` as in the paper.

The constants `C₀, C₁` carry the paper's `C_r (1+|i|)^{-r}` and the moment bound `(polar)`
(`M = C h^{-2} a_J`), which are inputs here. Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SlabCost

open Complex Set Bornology NormedSpace
open scoped InnerProductSpace Real

/-! ## The multiplier `A^w`, `A = max(1, |T|)` -/

/-- `log max(1, |v|)`, as a complex number. -/
noncomputable def logA (v : ℂ) : ℂ := (Real.log (max 1 ‖v‖) : ℂ)

theorem continuous_logA : Continuous logA := by
  unfold logA
  refine continuous_ofReal.comp ?_
  exact (continuous_const.max continuous_norm).log fun v => by
    have := le_max_left 1 ‖v‖; positivity

theorem logA_re_nonneg (v : ℂ) : 0 ≤ (logA v).re := by
  simp only [logA, ofReal_re]
  exact Real.log_nonneg (le_max_left _ _)

/-- `max(1,|v|)^w`. -/
noncomputable def powA (w : ℂ) (v : ℂ) : ℂ := Complex.exp (w * logA v)

theorem continuous_powA (w : ℂ) : Continuous (powA w) :=
  Complex.continuous_exp.comp (continuous_const.mul continuous_logA)

theorem norm_powA (w v : ℂ) : ‖powA w v‖ = (max 1 ‖v‖) ^ w.re := by
  have hm : 0 < max 1 ‖v‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [powA, Complex.norm_exp, logA]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rw [Real.rpow_def_of_pos hm, mul_comm]

theorem norm_powA_le_one {w : ℂ} (hw : w.re ≤ 0) (v : ℂ) : ‖powA w v‖ ≤ 1 := by
  rw [norm_powA]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) hw

/-- `|max(1,|v|)^w|² ≤ 1 + |v|^{2N}` for `Re w ≤ N`. -/
theorem norm_powA_sq_le {N : ℕ} {w : ℂ} (hwN : w.re ≤ N) (v : ℂ) :
    ‖powA w v‖ ^ 2 ≤ ‖(1 : ℂ)‖ ^ 2 + ‖v ^ N‖ ^ 2 := by
  rw [norm_powA, norm_one, norm_pow]
  have h1 : 1 ≤ max 1 ‖v‖ := le_max_left _ _
  calc ((max 1 ‖v‖) ^ w.re) ^ 2 ≤ ((max 1 ‖v‖) ^ (N : ℝ)) ^ 2 := by
        gcongr
    _ = (max 1 ‖v‖ ^ N) ^ 2 := by rw [Real.rpow_natCast]
    _ ≤ 1 ^ 2 + (‖v‖ ^ N) ^ 2 := by
        rcases le_total ‖v‖ 1 with h | h
        · rw [max_eq_left h]; simp only [one_pow]; linarith [sq_nonneg (‖v‖ ^ N)]
        · rw [max_eq_right h]; linarith [sq_nonneg (1 : ℝ)]

theorem norm_le_norm_powA_one (v : ℂ) : ‖v‖ ≤ ‖powA 1 v‖ := by
  rw [norm_powA, one_re, Real.rpow_one]; exact le_max_right _ _

theorem powA_add (w w' v : ℂ) : powA (w + w') v = powA w v * powA w' v := by
  simp only [powA, add_mul, Complex.exp_add]

/-! ## The multiplier, in any C⋆-algebra -/

section Algebra

variable {A : Type*} [CStarAlgebra A] {T : A}

/-- The multiplier `A^w = cfc (max(1,|·|)^w) T`. -/
noncomputable def mult (T : A) (w : ℂ) : A := cfc (powA w) T

theorem mult_eq_exp (hT : IsSelfAdjoint T) (w : ℂ) :
    mult T w = NormedSpace.exp (w • cfc logA T) := by
  have hn : IsStarNormal (cfc (fun v => w * logA v) T) := cfc_predicate _ _
  rw [mult, ← cfc_const_mul w logA T continuous_logA.continuousOn]
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) hn,
    ← cfc_comp NormedSpace.exp (fun v => w * logA v) T hT.isStarNormal
      NormedSpace.exp_continuous.continuousOn (continuous_const.mul continuous_logA).continuousOn]
  refine cfc_congr fun v _ => ?_
  simp only [powA, Function.comp_apply, Complex.exp_eq_exp_ℂ]

theorem differentiable_mult (hT : IsSelfAdjoint T) : Differentiable ℂ (mult T) := by
  have : mult T = fun w => NormedSpace.exp (w • cfc logA T) := funext (mult_eq_exp hT)
  rw [this]; exact differentiable_exp_smul_const ℂ _

theorem mult_add (w w' : ℂ) : mult T (w + w') = mult T w * mult T w' := by
  rw [mult, mult, mult, ← cfc_mul _ _ T (continuous_powA w).continuousOn
    (continuous_powA w').continuousOn]
  exact cfc_congr fun v _ => powA_add w w' v

theorem norm_mult_le_one {w : ℂ} (hw : w.re ≤ 0) : ‖mult T w‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun v _ => norm_powA_le_one hw v

end Algebra

/-! ## Norm comparison through the functional calculus -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


theorem norm_apply_sq_eq (B : E →L[ℂ] E) (x : E) :
    ‖B x‖ ^ 2 = RCLike.re ⟪x, (star B * B) x⟫_ℂ := by
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, ContinuousLinearMap.star_eq_adjoint]
  rfl

variable {T : (E →L[ℂ] E)}

/-- If `|φ|² ≤ |ψ₁|² + |ψ₂|²` on the spectrum of `T` (normal or not: off normal elements `cfc`
is `0`), then
`‖φ(T) x‖² ≤ ‖ψ₁(T) x‖² + ‖ψ₂(T) x‖²`. -/
theorem norm_cfc_apply_sq_le {φ ψ₁ ψ₂ : ℂ → ℂ} (hφ : Continuous φ)
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    (hle : ∀ v ∈ spectrum ℂ T, ‖φ v‖ ^ 2 ≤ ‖ψ₁ v‖ ^ 2 + ‖ψ₂ v‖ ^ 2) (x : E) :
    ‖cfc φ T x‖ ^ 2 ≤ ‖cfc ψ₁ T x‖ ^ 2 + ‖cfc ψ₂ T x‖ ^ 2 := by
  set χ : ℂ → ℂ := fun v : ℂ => (Real.sqrt (‖ψ₁ v‖ ^ 2 + ‖ψ₂ v‖ ^ 2 - ‖φ v‖ ^ 2 : ℝ) : ℂ) with hχ
  have hχc : Continuous χ := continuous_ofReal.comp
    (((hψ₁.norm.pow 2).add (hψ₂.norm.pow 2)).sub (hφ.norm.pow 2)).sqrt
  have hsq : ∀ g : ℂ → ℂ, Continuous g →
      star (cfc g T) * cfc g T = cfc (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) T := by
    intro g hg
    rw [← cfc_star, ← cfc_mul (fun v => star (g v)) g T (hg.star.continuousOn) hg.continuousOn]
    refine cfc_congr fun v _ => ?_
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  have hid : cfc (fun v => ((‖ψ₁ v‖ ^ 2 : ℝ) : ℂ)) T + cfc (fun v => ((‖ψ₂ v‖ ^ 2 : ℝ) : ℂ)) T =
      cfc (fun v => ((‖φ v‖ ^ 2 : ℝ) : ℂ)) T + cfc (fun v => ((‖χ v‖ ^ 2 : ℝ) : ℂ)) T := by
    have c : ∀ g : ℂ → ℂ, Continuous g →
        ContinuousOn (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) (spectrum ℂ T) := fun g hg =>
      (continuous_ofReal.comp (hg.norm.pow 2)).continuousOn
    rw [← cfc_add (a := T) (fun v => ((‖ψ₁ v‖ ^ 2 : ℝ) : ℂ)) (fun v => ((‖ψ₂ v‖ ^ 2 : ℝ) : ℂ))
        (c ψ₁ hψ₁) (c ψ₂ hψ₂),
      ← cfc_add (a := T) (fun v => ((‖φ v‖ ^ 2 : ℝ) : ℂ)) (fun v => ((‖χ v‖ ^ 2 : ℝ) : ℂ))
        (c φ hφ) (c χ hχc)]
    refine cfc_congr fun v hv => ?_
    have hnn : 0 ≤ ‖ψ₁ v‖ ^ 2 + ‖ψ₂ v‖ ^ 2 - ‖φ v‖ ^ 2 := sub_nonneg.2 (hle v hv)
    have : ‖χ v‖ ^ 2 = ‖ψ₁ v‖ ^ 2 + ‖ψ₂ v‖ ^ 2 - ‖φ v‖ ^ 2 := by
      rw [hχ]; simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt hnn
    rw [this]; push_cast; ring
  have key : ‖cfc ψ₁ T x‖ ^ 2 + ‖cfc ψ₂ T x‖ ^ 2 = ‖cfc φ T x‖ ^ 2 + ‖cfc χ T x‖ ^ 2 := by
    rw [norm_apply_sq_eq, norm_apply_sq_eq, norm_apply_sq_eq (cfc φ T), norm_apply_sq_eq (cfc χ T),
      hsq _ hψ₁, hsq _ hψ₂, hsq _ hφ, hsq _ hχc, ← map_add, ← map_add, ← inner_add_right,
      ← inner_add_right, ← add_apply, ← add_apply, hid]
  rw [key]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- `‖A^w x‖² ≤ ‖x‖² + ‖T^N x‖²` for `Re w ≤ N` (`A^{2N} ≤ I + T^{2N}`). -/
theorem norm_mult_apply_sq_le (hT : IsSelfAdjoint T) {N : ℕ} {w : ℂ}
    (hwN : w.re ≤ N) (x : E) :
    ‖(mult T w : E →L[ℂ] E) x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖(T ^ N : E →L[ℂ] E) x‖ ^ 2 := by
  have h := norm_cfc_apply_sq_le (T := T) (continuous_powA w)
    (continuous_const : Continuous fun _ : ℂ => (1 : ℂ))
    (continuous_pow N : Continuous fun v : ℂ => v ^ N)
    (fun v _ => norm_powA_sq_le hwN v) x
  rwa [cfc_const_one ℂ T, cfc_pow_id T N hT.isStarNormal, one_apply_eq_self] at h

/-- `‖T x‖ ≤ ‖A x‖` (`|T| ≤ A`). -/
theorem norm_apply_le_norm_mult_one (hT : IsSelfAdjoint T) (x : E) :
    ‖T x‖ ≤ ‖(mult T 1 : E →L[ℂ] E) x‖ := by
  have h := norm_cfc_apply_sq_le (T := T) (continuous_id : Continuous fun v : ℂ => v)
    (continuous_powA 1)
    (continuous_const : Continuous fun _ : ℂ => (0 : ℂ))
    (fun v _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_powA_one v) 2) x
  rw [cfc_id ℂ T hT.isStarNormal, cfc_const_zero ℂ T, zero_apply, norm_zero,
    zero_pow two_ne_zero, add_zero] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-! ## The three-lines function `f(z) = sinh(μ(Y + iz)) / sinh(μY)` -/

end Hilbert

/-- Qiu's `f_+`. -/
noncomputable def fUp (μ Y : ℝ) (z : ℂ) : ℂ := Complex.sinh (μ * (Y + I * z)) / Real.sinh (μ * Y)

theorem differentiable_fUp (μ Y : ℝ) : Differentiable ℂ (fUp μ Y) := by
  unfold fUp
  exact (Complex.differentiable_sinh.comp ((differentiable_const _).mul
    ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)))).div_const _

theorem fUp_re (μ Y : ℝ) (z : ℂ) :
    (fUp μ Y z).re = Real.cos (μ * z.re) * Real.sinh (μ * (Y - z.im)) / Real.sinh (μ * Y) := by
  have hz : (μ : ℂ) * (Y + I * z) = ((μ * (Y - z.im) : ℝ) : ℂ) + ((μ * z.re : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast; ring_nf; rw [I_sq]; ring
  rw [fUp, hz, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.div_ofReal_re]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_mul,
    mul_one, add_zero]
  ring

theorem fUp_re_nonneg {μ Y : ℝ} (hμ : 0 < μ) (hY : 0 < Y) {z : ℂ} (hre : |z.re| ≤ π / (2 * μ))
    (him : z.im ≤ Y) : 0 ≤ (fUp μ Y z).re := by
  rw [fUp_re]
  have hc : 0 ≤ Real.cos (μ * z.re) := by
    have := abs_le.1 hre
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : -(π / 2) ≤ μ * z.re := by
        have h := mul_le_mul_of_nonneg_left this.1 hμ.le
        rwa [mul_neg, mul_div_assoc', mul_comm μ π, mul_div_mul_right _ _ hμ.ne'] at h
      linarith
    · have h := mul_le_mul_of_nonneg_left this.2 hμ.le
      rwa [mul_div_assoc', mul_comm μ π, mul_div_mul_right _ _ hμ.ne'] at h
  have hs : 0 ≤ Real.sinh (μ * (Y - z.im)) :=
    Real.sinh_nonneg_iff.2 (mul_nonneg hμ.le (by linarith))
  have hsY : 0 < Real.sinh (μ * Y) := Real.sinh_pos_iff.2 (mul_pos hμ hY)
  positivity

theorem fUp_re_le_one {μ Y : ℝ} (hμ : 0 < μ) (hY : 0 < Y) {z : ℂ} (him : 0 ≤ z.im)
    (him' : z.im ≤ Y) : (fUp μ Y z).re ≤ 1 := by
  rw [fUp_re]
  have hsY : 0 < Real.sinh (μ * Y) := Real.sinh_pos_iff.2 (mul_pos hμ hY)
  have hs : 0 ≤ Real.sinh (μ * (Y - z.im)) :=
    Real.sinh_nonneg_iff.2 (mul_nonneg hμ.le (by linarith))
  rw [div_le_one hsY]
  calc Real.cos (μ * z.re) * Real.sinh (μ * (Y - z.im)) ≤ 1 * Real.sinh (μ * (Y - z.im)) :=
        mul_le_mul_of_nonneg_right (Real.cos_le_one _) hs
    _ ≤ Real.sinh (μ * Y) := by
        rw [one_mul, Real.sinh_le_sinh]; exact mul_le_mul_of_nonneg_left (by linarith) hμ.le

theorem fUp_re_eq_zero_of_im {μ Y : ℝ} {z : ℂ} (him : z.im = Y) : (fUp μ Y z).re = 0 := by
  rw [fUp_re, him, sub_self, mul_zero, Real.sinh_zero, mul_zero, zero_div]

theorem fUp_re_eq_zero_of_re {μ Y : ℝ} (hμ : 0 < μ) {z : ℂ} (hre : |z.re| = π / (2 * μ)) :
    (fUp μ Y z).re = 0 := by
  rw [fUp_re]
  have : Real.cos (μ * z.re) = 0 := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos hμ, hre, mul_div_assoc', mul_comm μ π,
      mul_div_mul_right _ _ hμ.ne', Real.cos_pi_div_two]
  rw [this, zero_mul, zero_div]

/-- The upper half-rectangle `|Re z| < a`, `0 < Im z < Y`. -/
def rectUp (a Y : ℝ) : Set ℂ := Ioo (-a) a ×ℂ Ioo 0 Y

/-- The rectangle `|Re z| < a`, `|Im z| < Y`. -/
def rect (a Y : ℝ) : Set ℂ := Ioo (-a) a ×ℂ Ioo (-Y) Y

theorem mem_closure_rectUp {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) {z : ℂ} :
    z ∈ closure (rectUp a Y) ↔ |z.re| ≤ a ∧ 0 ≤ z.im ∧ z.im ≤ Y := by
  rw [rectUp, closure_reProdIm, closure_Ioo (by linarith), closure_Ioo hY.ne, mem_reProdIm,
    mem_Icc, mem_Icc, abs_le]

theorem mem_closure_rect {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) {z : ℂ} :
    z ∈ closure (rect a Y) ↔ |z.re| ≤ a ∧ |z.im| ≤ Y := by
  rw [rect, closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by linarith), mem_reProdIm,
    mem_Icc, mem_Icc, abs_le, abs_le]

theorem isBounded_rectUp (a Y : ℝ) : IsBounded (rectUp a Y) :=
  (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)

section ThreeLines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E}

/-- **Three lines on the upper half-rectangle** (Qiu, proof of `lem:cost`): with
`F(z) = A^{N f₊(z)} W(z)`, the bound `√(C₀² + C₁²)` on the boundary (unitary multiplier on the
two vertical sides and the top, `A^{2N} ≤ I + T^{2N}` on the real side) holds throughout. -/
theorem norm_mult_fUp_apply_le (hT : IsSelfAdjoint T) {μ Y : ℝ} (hμ : 0 < μ) (hY : 0 < Y)
    {N : ℕ} {W : ℂ → E} {C₀ C₁ : ℝ}
    (hW : DiffContOnCl ℂ W (rectUp (π / (2 * μ)) Y))
    (h₀ : ∀ z : ℂ, |z.re| ≤ π / (2 * μ) → 0 ≤ z.im → z.im ≤ Y → ‖W z‖ ≤ C₀)
    (h₁ : ∀ x : ℝ, |x| ≤ π / (2 * μ) → ‖(T ^ N : E →L[ℂ] E) (W x)‖ ≤ C₁)
    {z : ℂ} (hz : z ∈ closure (rectUp (π / (2 * μ)) Y)) :
    ‖(mult T (N * fUp μ Y z) : E →L[ℂ] E) (W z)‖ ≤ Real.sqrt (C₀ ^ 2 + C₁ ^ 2) := by
  have ha : 0 < π / (2 * μ) := by positivity
  have hd : DiffContOnCl ℂ (fun z => (mult T (N * fUp μ Y z) : E →L[ℂ] E) (W z))
      (rectUp (π / (2 * μ)) Y) := by
    have hm : Differentiable ℂ (fun z => mult T (N * fUp μ Y z)) :=
      (differentiable_mult hT).comp ((differentiable_const _).mul (differentiable_fUp μ Y))
    exact ⟨hm.differentiableOn.clm_apply hW.differentiableOn,
      hm.continuous.continuousOn.clm_apply hW.continuousOn⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_rectUp _ _) hd
    (fun w hw => ?_) hz
  obtain ⟨hwre, hwim0, hwimY⟩ := (mem_closure_rectUp ha hY).1 (frontier_subset_closure hw)
  have hC₀ : C₀ ≤ Real.sqrt (C₀ ^ 2 + C₁ ^ 2) :=
    (le_abs_self C₀).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
  have hW0 := h₀ w hwre hwim0 hwimY
  have unit : (N * fUp μ Y w).re = 0 → ‖(mult T (N * fUp μ Y w) : E →L[ℂ] E) (W w)‖ ≤
      Real.sqrt (C₀ ^ 2 + C₁ ^ 2) := fun h0 =>
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_mult_le_one h0.le))).trans (hW0.trans hC₀)
  have hre : (N * fUp μ Y w).re = N * (fUp μ Y w).re := by simp
  rw [rectUp, frontier_reProdIm, closure_Ioo (by linarith), closure_Ioo hY.ne, frontier_Ioo hY,
    frontier_Ioo (by linarith)] at hw
  rcases hw with ⟨-, hwi⟩ | ⟨hwr, -⟩
  · rcases hwi with hwi | hwi
    · -- the real side
      have hwx : w = ((w.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hwi]
      have hfre0 : 0 ≤ (N * fUp μ Y w).re := by
        rw [hre]; exact mul_nonneg (Nat.cast_nonneg _) (fUp_re_nonneg hμ hY hwre hwimY)
      have hfreN : (N * fUp μ Y w).re ≤ N := by
        rw [hre]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (fUp_re_le_one hμ hY hwim0 hwimY)
      have hsq := norm_mult_apply_sq_le hT hfreN (W w)
      have hT1 := h₁ w.re hwre
      rw [← hwx] at hT1
      refine Real.le_sqrt_of_sq_le (hsq.trans ?_)
      have := norm_nonneg (W w)
      have := norm_nonneg ((T ^ N : E →L[ℂ] E) (W w))
      gcongr
    · exact unit (by rw [hre, fUp_re_eq_zero_of_im hwi, mul_zero])
  · refine unit ?_
    rw [hre, fUp_re_eq_zero_of_re hμ (Y := Y) ?_, mul_zero]
    rcases hwr with h | h
    · rw [h, abs_neg, abs_of_pos ha]
    · rw [Set.mem_singleton_iff.1 h, abs_of_pos ha]

/-- **lem:cost, abstract form.** If `W` is holomorphic on the rectangle `|Re z| < π/(2μ)`,
`|Im z| < Y`, continuous on its closure, `‖W‖ ≤ C₀` there and `‖T^N W(x)‖ ≤ C₁` on the real
side, then `‖T W(z)‖ ≤ √(C₀² + C₁²)` wherever `1 ≤ N cos(μ Re z) sinh(μ(Y - |Im z|)) / sinh(μY)`.
-/
theorem norm_apply_le_of_threeLines (hT : IsSelfAdjoint T) {μ Y : ℝ} (hμ : 0 < μ) (hY : 0 < Y)
    {N : ℕ} {W : ℂ → E} {C₀ C₁ : ℝ}
    (hW : DiffContOnCl ℂ W (rect (π / (2 * μ)) Y))
    (h₀ : ∀ z : ℂ, |z.re| ≤ π / (2 * μ) → |z.im| ≤ Y → ‖W z‖ ≤ C₀)
    (h₁ : ∀ x : ℝ, |x| ≤ π / (2 * μ) → ‖(T ^ N : E →L[ℂ] E) (W x)‖ ≤ C₁)
    {z : ℂ} (hzre : |z.re| ≤ π / (2 * μ)) (hzim : |z.im| ≤ Y)
    (hN : 1 ≤ N * (Real.cos (μ * z.re) * Real.sinh (μ * (Y - |z.im|)) / Real.sinh (μ * Y))) :
    ‖T (W z)‖ ≤ Real.sqrt (C₀ ^ 2 + C₁ ^ 2) := by
  have ha : 0 < π / (2 * μ) := by positivity
  -- reduce to the upper half: `V = W` or `V = W ∘ neg`
  have key : ∀ V : ℂ → E, DiffContOnCl ℂ V (rectUp (π / (2 * μ)) Y) →
      (∀ z : ℂ, |z.re| ≤ π / (2 * μ) → 0 ≤ z.im → z.im ≤ Y → ‖V z‖ ≤ C₀) →
      (∀ x : ℝ, |x| ≤ π / (2 * μ) → ‖(T ^ N : E →L[ℂ] E) (V x)‖ ≤ C₁) →
      ∀ u : ℂ, |u.re| ≤ π / (2 * μ) → 0 ≤ u.im → u.im ≤ Y →
      1 ≤ N * (fUp μ Y u).re → ‖T (V u)‖ ≤ Real.sqrt (C₀ ^ 2 + C₁ ^ 2) := by
    intro V hV hV₀ hV₁ u hure hu0 huY hNu
    have hF := norm_mult_fUp_apply_le hT hμ hY hV hV₀ hV₁
      ((mem_closure_rectUp ha hY).2 ⟨hure, hu0, huY⟩)
    have hsplit : (mult T 1 : E →L[ℂ] E) =
        mult T (1 - N * fUp μ Y u) * mult T (N * fUp μ Y u) := by
      rw [← mult_add, sub_add_cancel]
    have hle1 : ‖(mult T (1 - N * fUp μ Y u) : E →L[ℂ] E)‖ ≤ 1 :=
      norm_mult_le_one (by simp only [sub_re, one_re, mul_re, natCast_re, natCast_im, zero_mul,
        sub_zero] at hNu ⊢; linarith)
    calc ‖T (V u)‖ ≤ ‖(mult T 1 : E →L[ℂ] E) (V u)‖ := norm_apply_le_norm_mult_one hT _
      _ = ‖(mult T (1 - N * fUp μ Y u) : E →L[ℂ] E)
            ((mult T (N * fUp μ Y u) : E →L[ℂ] E) (V u))‖ := by
          rw [hsplit, mul_apply_eq_comp]
      _ ≤ ‖(mult T (N * fUp μ Y u) : E →L[ℂ] E) (V u)‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hle1)
      _ ≤ _ := hF
  have hsub : rectUp (π / (2 * μ)) Y ⊆ rect (π / (2 * μ)) Y := by
    intro w hw
    simp only [rectUp, rect, mem_reProdIm, mem_Ioo] at hw ⊢
    exact ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩
  rcases le_or_gt 0 z.im with hz0 | hz0
  · rw [abs_of_nonneg hz0] at hN hzim
    refine key W (hW.mono hsub) (fun w h1 h2 h3 => h₀ w h1 (abs_le.2 ⟨by linarith, h3⟩)) h₁ z hzre
      hz0 hzim ?_
    simpa [fUp_re, mul_div_assoc] using hN
  · rw [abs_of_neg hz0] at hN hzim
    have hneg : DiffContOnCl ℂ (fun w => W (-w)) (rectUp (π / (2 * μ)) Y) := by
      refine hW.comp differentiable_neg.diffContOnCl fun w hw => ?_
      simp only [rectUp, rect, mem_reProdIm, mem_Ioo, neg_re, neg_im] at hw ⊢
      exact ⟨⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩, by linarith [hw.2.2],
        by linarith [hw.2.1]⟩
    have h := key (fun w => W (-w)) hneg
      (fun w h1 h2 h3 => h₀ (-w) (by simpa using h1)
        (by simp only [neg_im, abs_neg]; exact abs_le.2 ⟨by linarith, h3⟩))
      (fun x hx => by simpa using h₁ (-x) (by simpa using hx))
      (-z) (by simpa using hzre) (by simp; linarith) (by simp; linarith) ?_
    · simpa using h
    · simpa [fUp_re, mul_div_assoc, Real.cos_neg] using hN

/-- `sinh(μ(Y - y)) / sinh(μY) ≥ (1 - e^{-2μ}) e^{-μy}` for `y ≤ Y - 1`, `Y > 0`. -/
theorem sinh_ratio_ge {μ Y y : ℝ} (hμ : 0 < μ) (hY : 0 < Y) (hy : y ≤ Y - 1) :
    (1 - Real.exp (-(2 * μ))) * Real.exp (-(μ * y)) ≤
      Real.sinh (μ * (Y - y)) / Real.sinh (μ * Y) := by
  have hsY : 0 < Real.sinh (μ * Y) := Real.sinh_pos_iff.2 (mul_pos hμ hY)
  rw [le_div_iff₀ hsY, Real.sinh_eq, Real.sinh_eq]
  have hA : Real.exp (-(μ * y)) * Real.exp (μ * Y) = Real.exp (μ * (Y - y)) := by
    rw [← Real.exp_add]; ring_nf
  have hB : Real.exp (-(μ * y)) * Real.exp (-(μ * Y)) = Real.exp (-(μ * (Y + y))) := by
    rw [← Real.exp_add]; ring_nf
  have hc : Real.exp (-(2 * μ)) * Real.exp (μ * (Y - y)) = Real.exp (μ * (Y - y) - 2 * μ) := by
    rw [← Real.exp_add]; ring_nf
  have hD : Real.exp (-(μ * (Y - y))) ≤ Real.exp (μ * (Y - y) - 2 * μ) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hc1 : Real.exp (-(2 * μ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hBnn := (Real.exp_pos (-(μ * (Y + y)))).le
  have e : (1 - Real.exp (-(2 * μ))) * Real.exp (-(μ * y)) *
      ((Real.exp (μ * Y) - Real.exp (-(μ * Y))) / 2) =
      ((1 - Real.exp (-(2 * μ))) * (Real.exp (μ * (Y - y)) - Real.exp (-(μ * (Y + y))))) / 2 := by
    rw [← hA, ← hB]; ring
  rw [e]
  have : (1 - Real.exp (-(2 * μ))) * Real.exp (-(μ * (Y + y))) ≥ 0 :=
    mul_nonneg (by linarith) hBnn
  nlinarith

/-- **lem:cost, Qiu's form.** `Q` self-adjoint (`= (D^*D)^{1/2}`), `M > 0`, real-side moment
input `‖Q^N W(x)‖ ≤ C₁ M^N` (eq. `(polar)` through Lemma `lem:slab`), outer bound `‖W‖ ≤ C₀`,
heights
`N ≥ K₀ e^{μY}` (eq. `(heights)`) with `K₀ cos(μa₀)(1 - e^{-2μ}) ≥ 1`. Then on the smaller rectangle
`|Re z| ≤ a₀`, `|Im z| ≤ Y - 1`: `‖Q W(z)‖ ≤ M √(C₀² + C₁²)`. -/
theorem norm_apply_le_cost {Q : E →L[ℂ] E} (hQ : IsSelfAdjoint Q) {M : ℝ} (hM : 0 < M)
    {μ Y a₀ K₀ : ℝ} (hμ : 0 < μ) (hY : 0 < Y) (ha₀ : a₀ ≤ π / (2 * μ))
    {N : ℕ} (hNK : K₀ * Real.exp (μ * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {W : ℂ → E} {C₀ C₁ : ℝ}
    (hW : DiffContOnCl ℂ W (rect (π / (2 * μ)) Y))
    (h₀ : ∀ z : ℂ, |z.re| ≤ π / (2 * μ) → |z.im| ≤ Y → ‖W z‖ ≤ C₀)
    (h₁ : ∀ x : ℝ, |x| ≤ π / (2 * μ) → ‖(Q ^ N : E →L[ℂ] E) (W x)‖ ≤ C₁ * M ^ N)
    {z : ℂ} (hzre : |z.re| ≤ a₀) (hzim : |z.im| ≤ Y - 1) :
    ‖Q (W z)‖ ≤ M * Real.sqrt (C₀ ^ 2 + C₁ ^ 2) := by
  set c : ℂ := ((M⁻¹ : ℝ) : ℂ)
  have hc : IsSelfAdjoint c := by simp [c, IsSelfAdjoint, Complex.conj_ofReal]
  have hT : IsSelfAdjoint (c • Q) := hc.smul hQ
  have hMpow : 0 < M ^ N := pow_pos hM N
  have hT₁ : ∀ x : ℝ, |x| ≤ π / (2 * μ) → ‖((c • Q) ^ N : E →L[ℂ] E) (W x)‖ ≤ C₁ := by
    intro x hx
    rw [smul_pow, smul_apply, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos hM, inv_pow]
    rw [inv_mul_le_iff₀ hMpow, mul_comm]; exact h₁ x hx
  have hcos : Real.cos (μ * a₀) ≤ Real.cos (μ * z.re) := by
    rw [← Real.cos_abs (μ * z.re), abs_mul, abs_of_pos hμ]
    have h0 : 0 ≤ μ * |z.re| := mul_nonneg hμ.le (abs_nonneg _)
    have h1 : μ * |z.re| ≤ μ * a₀ := mul_le_mul_of_nonneg_left hzre hμ.le
    have h2 : μ * a₀ ≤ π := by
      have h := mul_le_mul_of_nonneg_left ha₀ hμ.le
      rw [mul_div_assoc', mul_comm μ π, mul_div_mul_right _ _ hμ.ne'] at h
      linarith [Real.pi_pos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 h2 h1
  have hsr := sinh_ratio_ge hμ hY (y := |z.im|) hzim
  have hK0 : 0 < K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))) := by linarith
  have hgap : 0 < 1 - Real.exp (-(2 * μ)) := by
    have : Real.exp (-(2 * μ)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_zero] at this
    linarith
  have hexp : 1 ≤ Real.exp (μ * Y) * Real.exp (-(μ * |z.im|)) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [abs_nonneg z.im])
  have hzim' : |z.im| ≤ Y := by linarith
  have hzre' : |z.re| ≤ π / (2 * μ) := hzre.trans ha₀
  have hN : 1 ≤ (N : ℝ) * (Real.cos (μ * z.re) * Real.sinh (μ * (Y - |z.im|)) /
      Real.sinh (μ * Y)) := by
    have hsY : 0 < Real.sinh (μ * Y) := Real.sinh_pos_iff.2 (mul_pos hμ hY)
    have hsn : 0 ≤ Real.sinh (μ * (Y - |z.im|)) / Real.sinh (μ * Y) :=
      div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg hμ.le (by linarith))) hsY.le
    have hcos0' : 0 ≤ Real.cos (μ * a₀) := by
      have ha0 : 0 ≤ a₀ := (abs_nonneg _).trans hzre
      have h := mul_le_mul_of_nonneg_left ha₀ hμ.le
      rw [mul_div_assoc', mul_comm μ π, mul_div_mul_right _ _ hμ.ne'] at h
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos]) h
    rw [mul_div_assoc]
    calc (1 : ℝ) ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))) := hK
      _ ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))) *
            (Real.exp (μ * Y) * Real.exp (-(μ * |z.im|))) :=
          le_mul_of_one_le_right hK0.le hexp
      _ = (K₀ * Real.exp (μ * Y)) * (Real.cos (μ * a₀) *
            ((1 - Real.exp (-(2 * μ))) * Real.exp (-(μ * |z.im|)))) := by ring
      _ ≤ (N : ℝ) * (Real.cos (μ * z.re) *
            (Real.sinh (μ * (Y - |z.im|)) / Real.sinh (μ * Y))) := by
          apply mul_le_mul hNK _ (by positivity) (Nat.cast_nonneg _)
          exact mul_le_mul hcos hsr (by positivity) (hcos0'.trans hcos)
  have h := norm_apply_le_of_threeLines hT hμ hY hW h₀ hT₁ hzre' hzim' hN
  rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_pos hM, inv_mul_le_iff₀ hM] at h
  exact h

/-! ## `Q = (D^*D)^{1/2}` and the truncation limit -/

/-- `Q = (D^*D)^{1/2}` acts with the norm of `D`: `‖Q v‖ = ‖D v‖`. -/
theorem norm_sqrt_apply (D : E →L[ℂ] E) (v : E) : ‖CFC.sqrt (star D * D) v‖ = ‖D v‖ := by
  have hnn : 0 ≤ star D * D := star_mul_self_nonneg D
  have hsa : IsSelfAdjoint (CFC.sqrt (star D * D)) := (CFC.sqrt_nonneg (star D * D)).isSelfAdjoint
  have h : ‖CFC.sqrt (star D * D) v‖ ^ 2 = ‖D v‖ ^ 2 := by
    rw [norm_apply_sq_eq, norm_apply_sq_eq D, hsa.star_eq, CFC.sqrt_mul_sqrt_self _ hnn]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem isSelfAdjoint_sqrt (D : E →L[ℂ] E) : IsSelfAdjoint (CFC.sqrt (star D * D)) :=
  (CFC.sqrt_nonneg (star D * D)).isSelfAdjoint

/-- `Q^{2k} = (D^*D)^k`: the real-side input `‖Q^N W‖² = ⟨(D^*D)^N W, W⟩` of the paper. -/
theorem sqrt_pow_two_mul (D : E →L[ℂ] E) (k : ℕ) :
    CFC.sqrt (star D * D) ^ (2 * k) = (star D * D) ^ k := by
  rw [pow_mul, CFC.sq_sqrt _ (star_mul_self_nonneg D)]

/-- **Truncation removal** (end of the proof of `lem:cost`): slab actions `F k` along bounded
truncations, holomorphic on an open `U`, with `‖F k' z - F k z‖ ≤ ε k` for `k ≤ k'` (the cost
bound for the difference, `M L^{-1/(2N)}`) and `ε k → 0`, converge uniformly on `U` to a
holomorphic limit, which keeps any uniform bound of the `F k`. -/
theorem exists_holomorphic_limit {F : ℕ → ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ k, DifferentiableOn ℂ (F k) U) {ε : ℕ → ℝ} (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hcau : ∀ k k', k ≤ k' → ∀ z ∈ U, ‖F k' z - F k z‖ ≤ ε k) {B : ℝ}
    (hB : ∀ k, ∀ z ∈ U, ‖F k z‖ ≤ B) :
    ∃ G : ℂ → E, DifferentiableOn ℂ G U ∧ TendstoUniformlyOn F G Filter.atTop U ∧
      ∀ z ∈ U, ‖G z‖ ≤ B := by
  have hucs : UniformCauchySeqOn F Filter.atTop U := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro δ hδ
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hε) (δ / 2) (by positivity)
    refine ⟨K, fun m hm n hn z hz => ?_⟩
    have hεK : ε K < δ / 2 := by
      have := hK K le_rfl; rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans_lt this
    rw [dist_eq_norm]
    calc ‖F m z - F n z‖ = ‖(F m z - F K z) - (F n z - F K z)‖ := by congr 1; abel
      _ ≤ ‖F m z - F K z‖ + ‖F n z - F K z‖ := norm_sub_le _ _
      _ ≤ ε K + ε K := add_le_add (hcau K m hm z hz) (hcau K n hn z hz)
      _ < δ := by linarith
  have hlim : ∀ z ∈ U, ∃ g, Filter.Tendsto (fun k => F k z) Filter.atTop (nhds g) := fun z hz =>
    cauchySeq_tendsto_of_complete (hucs.cauchySeq hz)
  choose! G hG using hlim
  have htu : TendstoUniformlyOn F G Filter.atTop U := hucs.tendstoUniformlyOn_of_tendsto hG
  refine ⟨G, htu.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hF) hU,
    htu, fun z hz => ?_⟩
  exact le_of_tendsto (hG z hz).norm (Filter.Eventually.of_forall fun k => hB k z hz)

end ThreeLines

end StatMech.Ising.Scaling.SlabCost
