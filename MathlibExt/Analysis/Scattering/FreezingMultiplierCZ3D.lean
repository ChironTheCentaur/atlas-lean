/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Freezing the coefficient on a box: the multiplier step (tensor rigidity, rung 4d1a)

The operator on box `j` is `c · K_j`, and freezing replaces `c` by its value `c_j = c(b_j)` at the
box base. This file bounds the error `(c - c_j) · K_j` from `L²` to `H¹` of the box, given an
`L² → H¹` bound for `K_j`.

## Main results

* `H1Ball L A B f`: `f` is in `H¹(B_L)` in weak-derivative form, with `‖f‖_{L²(B_L)} ≤ A` and
  `|∫ f ∂ᵥφ| ≤ B ‖v‖ ‖φ‖₂` for every `C¹` test function `φ` supported in `B_L` (the pairing form
  of `DiagonalVanishingKernelL2ToH1_3D.weak_fderiv_kernel_op`).
* `abs_integral_mul_le_sqrt`: Cauchy–Schwarz, `|∫ g h| ≤ ‖g‖₂ ‖h‖₂`.
* `h1Ball_mul` (part (i)): if `|m| ≤ M` and `‖Dm‖ ≤ Lm` on `B_L`, then
  `‖m f‖_{H¹} ≤ (M, M B + Lm A)`. The multiplier is taken `C¹` with a bounded derivative on the
  ball, not merely Lipschitz: that is what the coefficient supplies, and it avoids Rademacher.
* `freezing_assembly` (part (iii)): if `‖Dc‖ ≤ L_c` on `b + s • B_L` and `K` maps `L²` to
  `H¹(B_L)` with norm `κ`, then `(c(b + s • x) - c(b)) · K u` has `L²` bound `L_c s L κ ‖u‖₂` and
  weak-gradient bound `L_c s (L + 1) κ ‖u‖₂`.
* `h1Ball_add`, `h1Ball_sub`, `h1Ball_sum`, `h1Ball_mono`, `box_mul`: `H1Ball` is closed under
  finite sums, and the multiplier step for any `g ∈ H¹(B_L)`.
* `freezing_assembly_entries` (part (iii), `ℂ⁶`-valued): the frozen operator `K = (K_{ab})` and the
  `6 × 6` coefficient `c` are complex; with each real entry `Re K_{ab}`, `Im K_{ab}` mapping `L²`
  to `H¹(B_L)` with norm `κ`, the real and imaginary parts of every component of the error obey
  the scalar bounds times `144 = (6 · 2)²`. `KuRe_add_KuIm` and `errRe_add_errIm` identify the
  real parts with the complex expressions.

## How to instantiate (rung 4f)

The scattering box map is anisotropic (`x_j²` in the normal direction, `x_j` tangentially), so it
is not `x ↦ b + s • x` with `s = x_j R`. Instead take `c' = c ∘ (box map)`, `s = 1`, `L = R`
and `L_c = C x_j` (the frame derivatives of `c` are `O(x_j)` in box coordinates). This gives `L²`
size `C x_j R κ` and weak-gradient size `C x_j (R + 1) κ`, the plan's `O(x_j R)`.
* Control `not_h1Ball_mul_without_derivative_term`: the term `Lm A` cannot be dropped. For
  `f = 1` (weak gradient `0`) and `m x = x₀`, the product has a nonzero weak derivative.

## What is a hypothesis here

The `L² → H¹` bound for the frozen kernel `K_j` (part (ii) of the dispatch) is the hypothesis
`hK` of `freezing_assembly` (`hKr`, `hKi` of `freezing_assembly_entries`). It is to come from the
frozen-symbol route (the upper bound `‖a(ζ)‖ ≤ C / ⟨ζ⟩` on the symbol, then Plancherel), not from
this file. Turning that whole-space Fourier `H¹` bound into the weak pairing on `B_L` (Schwartz
case by Parseval, then mollification to `C¹` test functions) is left to rung 4f.

The kernel class of `DiagonalVanishingKernelL2ToH1_3D` (rung 4c: kernels vanishing on the diagonal,
gradient of order `|Δ|⁻²`) covers only the error kernels, such as the commutator and the
curve-shape error. It never covers the main frozen kernel `e^{-c|Δ|} |Δ|⁻² Ω(Δ̂)`, whose gradient is
of order `|Δ|⁻³`.

## Smoothness used

Only `c ∈ C¹` with `‖Dc‖ ≤ L_c` on the box. So a `C³` metric is more than enough for this rung.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Real Filter

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D

/-- `f ∈ H¹(B_L)` in weak-derivative form: `f ∈ L²(B_L)` with `‖f‖_{L²(B_L)} ≤ A`, and
`|∫ f ∂ᵥφ| ≤ B ‖v‖ ‖φ‖₂` for every `C¹` test function `φ` with support in `B_L`. -/
def H1Ball (L A B : ℝ) (f : E3 → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (ball (0 : E3) L)) ∧
    √(∫ x in ball (0 : E3) L, f x ^ 2) ≤ A ∧
    ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ ball (0 : E3) L → ∀ v : E3,
      |∫ x, f x * fderiv ℝ φ x v| ≤ B * ‖v‖ * √(∫ x, φ x ^ 2)

/-- **Cauchy–Schwarz** for real integrals. -/
theorem abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {g h : α → ℝ}
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    |∫ x, g x * h x ∂μ| ≤ √(∫ x, g x ^ 2 ∂μ) * √(∫ x, h x ^ 2 ∂μ) := by
  have h1 : |∫ x, g x * h x ∂μ| ≤ ∫ x, |g x| * |h x| ∂μ := by
    refine abs_integral_le_integral_abs.trans_eq ?_
    simp_rw [abs_mul]
  have hg' : MemLp (fun x => |g x|) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact hg.abs
  have hh' : MemLp (fun x => |h x|) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact hh.abs
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x => abs_nonneg (g x)) (ae_of_all _ fun x => abs_nonneg (h x)) hg' hh'
  simp only [Real.rpow_two, sq_abs] at h2
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h1.trans h2

theorem eq_zero_of_tsupport {φ : E3 → ℝ} {L : ℝ} (hφs : tsupport φ ⊆ ball (0 : E3) L) {x : E3}
    (hx : x ∉ ball (0 : E3) L) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)

theorem fderiv_eq_zero_of_tsupport {φ : E3 → ℝ} {L : ℝ} (hφs : tsupport φ ⊆ ball (0 : E3) L)
    (v : E3) {x : E3} (hx : x ∉ ball (0 : E3) L) : fderiv ℝ φ x v = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x v)
    fun h => hx (hφs ((tsupport_fderiv_apply_subset ℝ (f := φ) v) h))

theorem hasCompactSupport_of_tsupport {φ : E3 → ℝ} {L : ℝ} (hφs : tsupport φ ⊆ ball (0 : E3) L) :
    HasCompactSupport φ :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 L) (isClosed_tsupport φ)
    (hφs.trans ball_subset_closedBall)

theorem hasCompactSupport_sq {φ : E3 → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport fun x => φ x ^ 2 :=
  hφ.mono fun x hx h => hx (by simp [h])

/-- A function vanishing off `B_L` that is integrable on `B_L` is integrable. -/
theorem integrable_of_ball {g : E3 → ℝ} {L : ℝ} (hg0 : ∀ x ∉ ball (0 : E3) L, g x = 0)
    (hg : IntegrableOn g (ball (0 : E3) L)) : Integrable g :=
  (integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 hg0)).1 hg

/-- The derivative of a product of `C¹` functions, applied to `v`. -/
theorem fderiv_mul_apply {m φ : E3 → ℝ} (hm : ContDiff ℝ 1 m) (hφ : ContDiff ℝ 1 φ) (x v : E3) :
    fderiv ℝ (fun y => m y * φ y) x v = m x * fderiv ℝ φ x v + φ x * fderiv ℝ m x v := by
  change fderiv ℝ (m * φ) x v = _
  rw [((hm.differentiable one_ne_zero x).hasFDerivAt.mul
    (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  simp [smul_eq_mul]

/-- **Part (i): the multiplier bound on `H¹(B_L)`.** If `|m| ≤ M` and `‖Dm‖ ≤ Lm` on `B_L`, then
`m f` has `L²` bound `M A` and weak-gradient bound `M B + Lm A`. -/
theorem h1Ball_mul {L A B M Lm : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hLm : 0 ≤ Lm)
    {m f : E3 → ℝ} (hm : ContDiff ℝ 1 m)
    (hmb : ∀ x ∈ ball (0 : E3) L, |m x| ≤ M)
    (hdm : ∀ x ∈ ball (0 : E3) L, ‖fderiv ℝ m x‖ ≤ Lm)
    (hf : H1Ball L A B f) :
    H1Ball L (M * A) (M * B + Lm * A) (fun x => m x * f x) := by
  obtain ⟨hf2, hA, hfB⟩ := hf
  have hball : MeasurableSet (ball (0 : E3) L) := measurableSet_ball
  have hA0 : 0 ≤ A := (Real.sqrt_nonneg _).trans hA
  have hf2i : IntegrableOn (fun x => f x ^ 2) (ball (0 : E3) L) := hf2.integrable_sq
  refine ⟨?_, ?_, ?_⟩
  · -- the product is in `L²(B_L)`
    refine hf2.of_le_mul (c := M) (hm.continuous.aestronglyMeasurable.mul
      hf2.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hball).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact hmb x hx) (norm_nonneg _)
  · -- the `L²` bound
    have hmf2 : MemLp (fun x => m x * f x) 2 (volume.restrict (ball (0 : E3) L)) := by
      refine hf2.of_le_mul (c := M) (hm.continuous.aestronglyMeasurable.mul
        hf2.aestronglyMeasurable) ?_
      refine (ae_restrict_iff' hball).2 (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact hmb x hx) (norm_nonneg _)
    have hle : ∫ x in ball (0 : E3) L, (m x * f x) ^ 2 ≤
        ∫ x in ball (0 : E3) L, M ^ 2 * f x ^ 2 := by
      refine setIntegral_mono_on hmf2.integrable_sq (hf2i.const_mul _) hball fun x hx => ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (m x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmb x hx) 2
    rw [integral_const_mul] at hle
    calc √(∫ x in ball (0 : E3) L, (m x * f x) ^ 2)
        ≤ √(M ^ 2 * ∫ x in ball (0 : E3) L, f x ^ 2) := Real.sqrt_le_sqrt hle
      _ = M * √(∫ x in ball (0 : E3) L, f x ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
      _ ≤ M * A := mul_le_mul_of_nonneg_left hA hM
  · -- the weak-gradient bound
    intro φ hφ hφs v
    set ψ : E3 → ℝ := fun y => m y * φ y with hψdef
    have hψ : ContDiff ℝ 1 ψ := hm.mul hφ
    have hψs : tsupport ψ ⊆ ball (0 : E3) L := tsupport_mul_subset_right.trans hφs
    have hφc := hasCompactSupport_of_tsupport hφs
    set dm : E3 → ℝ := fun x => fderiv ℝ m x v with hdmdef
    have hdmc : Continuous dm := (hm.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdψc : Continuous fun x => fderiv ℝ ψ x v :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    -- the product rule
    have hsplit : (fun x => m x * f x * fderiv ℝ φ x v) =
        fun x => f x * fderiv ℝ ψ x v - f x * (φ x * dm x) := by
      funext x
      rw [hψdef, fderiv_mul_apply hm hφ x v]
      ring
    -- integrability of the two pieces
    have hψ'2 : MemLp (fun x => fderiv ℝ ψ x v) 2 (volume.restrict (ball (0 : E3) L)) :=
      (hdψc.memLp_of_hasCompactSupport
        ((hasCompactSupport_of_tsupport hψs).fderiv_apply (𝕜 := ℝ) v)).restrict _
    have hφdm2 : MemLp (fun x => φ x * dm x) 2 (volume.restrict (ball (0 : E3) L)) :=
      ((hφ.continuous.mul hdmc).memLp_of_hasCompactSupport hφc.mul_right).restrict _
    have hI1 : Integrable fun x => f x * fderiv ℝ ψ x v := by
      refine integrable_of_ball (fun x hx => ?_) (hf2.integrable_mul hψ'2)
      rw [fderiv_eq_zero_of_tsupport hψs v hx, mul_zero]
    have hI2 : Integrable fun x => f x * (φ x * dm x) := by
      refine integrable_of_ball (fun x hx => ?_) (hf2.integrable_mul hφdm2)
      rw [eq_zero_of_tsupport hφs hx]; ring
    have heq : ∫ x, (fun x => m x * f x) x * fderiv ℝ φ x v =
        (∫ x, f x * fderiv ℝ ψ x v) - ∫ x, f x * (φ x * dm x) := by
      simp only
      rw [hsplit, integral_sub hI1 hI2]
    -- first piece: the weak bound for `f`, tested against `ψ = m φ`
    have hφ2 : Integrable fun x => φ x ^ 2 :=
      (hφ.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hφc)
    have hψ2 : Integrable fun x => ψ x ^ 2 :=
      (hψ.continuous.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq (hasCompactSupport_of_tsupport hψs))
    have hψφ : √(∫ x, ψ x ^ 2) ≤ M * √(∫ x, φ x ^ 2) := by
      have hle : ∫ x, ψ x ^ 2 ≤ ∫ x, M ^ 2 * φ x ^ 2 := by
        refine integral_mono hψ2 (hφ2.const_mul _) fun x => ?_
        simp only [hψdef, mul_pow]
        by_cases hx : x ∈ ball (0 : E3) L
        · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs (m x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hmb x hx) 2
        · rw [eq_zero_of_tsupport hφs hx]; simp
      rw [integral_const_mul] at hle
      calc √(∫ x, ψ x ^ 2) ≤ √(M ^ 2 * ∫ x, φ x ^ 2) := Real.sqrt_le_sqrt hle
        _ = M * √(∫ x, φ x ^ 2) := by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
    have hP1 : |∫ x, f x * fderiv ℝ ψ x v| ≤ M * B * ‖v‖ * √(∫ x, φ x ^ 2) := by
      calc |∫ x, f x * fderiv ℝ ψ x v| ≤ B * ‖v‖ * √(∫ x, ψ x ^ 2) := hfB ψ hψ hψs v
        _ ≤ B * ‖v‖ * (M * √(∫ x, φ x ^ 2)) :=
            mul_le_mul_of_nonneg_left hψφ (mul_nonneg hB (norm_nonneg _))
        _ = M * B * ‖v‖ * √(∫ x, φ x ^ 2) := by ring
    -- second piece: Cauchy–Schwarz on `B_L`
    have hball_eq : ∀ g : E3 → ℝ, (∀ x ∉ ball (0 : E3) L, g x = 0) →
        ∫ x, g x = ∫ x in ball (0 : E3) L, g x := fun g hg =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    have hφdm : ∫ x in ball (0 : E3) L, (φ x * dm x) ^ 2 ≤
        (Lm * ‖v‖) ^ 2 * ∫ x in ball (0 : E3) L, φ x ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hφdm2.integrable_sq (hφ2.integrableOn.const_mul _) hball
        fun x hx => ?_
      rw [mul_pow, mul_comm ((Lm * ‖v‖) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs (dm x)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |dm x| = ‖fderiv ℝ m x v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ m x‖ * ‖v‖ := (fderiv ℝ m x).le_opNorm v
        _ ≤ Lm * ‖v‖ := mul_le_mul_of_nonneg_right (hdm x hx) (norm_nonneg _)
    have hP2 : |∫ x, f x * (φ x * dm x)| ≤ Lm * A * ‖v‖ * √(∫ x, φ x ^ 2) := by
      rw [hball_eq _ (fun x hx => by rw [eq_zero_of_tsupport hφs hx]; ring),
        hball_eq (fun x => φ x ^ 2) (fun x hx => by rw [eq_zero_of_tsupport hφs hx]; ring)]
      calc |∫ x in ball (0 : E3) L, f x * (φ x * dm x)|
          ≤ √(∫ x in ball (0 : E3) L, f x ^ 2) * √(∫ x in ball (0 : E3) L, (φ x * dm x) ^ 2) :=
            abs_integral_mul_le_sqrt hf2 hφdm2
        _ ≤ A * √((Lm * ‖v‖) ^ 2 * ∫ x in ball (0 : E3) L, φ x ^ 2) :=
            mul_le_mul hA (Real.sqrt_le_sqrt hφdm) (Real.sqrt_nonneg _) hA0
        _ = Lm * A * ‖v‖ * √(∫ x in ball (0 : E3) L, φ x ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hLm (norm_nonneg _))]
            ring
    rw [heq]
    calc |(∫ x, f x * fderiv ℝ ψ x v) - ∫ x, f x * (φ x * dm x)|
        ≤ |∫ x, f x * fderiv ℝ ψ x v| + |∫ x, f x * (φ x * dm x)| := abs_sub _ _
      _ ≤ M * B * ‖v‖ * √(∫ x, φ x ^ 2) + Lm * A * ‖v‖ * √(∫ x, φ x ^ 2) := add_le_add hP1 hP2
      _ = (M * B + Lm * A) * ‖v‖ * √(∫ x, φ x ^ 2) := by ring

/-! ## Part (iii): the freezing error on a box -/

/-- The derivative of `x ↦ c (b + s • x) - c b`. -/
theorem hasFDerivAt_boxCoeff {c : E3 → ℝ} (hc : ContDiff ℝ 1 c) (b : E3) (s : ℝ) (x : E3) :
    HasFDerivAt (fun x : E3 => c (b + s • x) - c b)
      ((fderiv ℝ c (b + s • x)).comp (s • ContinuousLinearMap.id ℝ E3)) x := by
  have hin : HasFDerivAt (fun x : E3 => b + s • x) (s • ContinuousLinearMap.id ℝ E3) x :=
    ((hasFDerivAt_id x).const_smul s).const_add b
  exact ((hc.differentiable one_ne_zero _).hasFDerivAt.comp x hin).sub_const (c b)

theorem norm_fderiv_boxCoeff_le {c : E3 → ℝ} (hc : ContDiff ℝ 1 c) (b : E3) {s Lc : ℝ}
    (hs : 0 ≤ s) {x : E3} (hx : ‖fderiv ℝ c (b + s • x)‖ ≤ Lc) :
    ‖fderiv ℝ (fun x : E3 => c (b + s • x) - c b) x‖ ≤ Lc * s := by
  rw [(hasFDerivAt_boxCoeff hc b s x).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul hx ?_ (norm_nonneg _) ((norm_nonneg _).trans hx)
  refine (norm_smul_le s (ContinuousLinearMap.id ℝ E3)).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg hs]
  exact mul_le_of_le_one_right hs ContinuousLinearMap.norm_id_le

/-- **Part (iii): the freezing error on a box.** In coordinates `x ↦ b + s • x` (for the
anisotropic scattering box, use `c ∘ (box map)` with `s = 1`; see the module docstring), let
`‖Dc‖ ≤ L_c` on the box and let `K` map `L²` to `H¹(B_L)` with norm `κ` (the
hypothesis `hK`, part (ii)). Then `(c(b + s • x) - c(b)) · K u` has `L²(B_L)` bound
`L_c s L κ ‖u‖₂` and weak-gradient bound `L_c s (L + 1) κ ‖u‖₂`. -/
theorem freezing_assembly {L s Lc κ : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hLc : 0 ≤ Lc) (hκ : 0 ≤ κ)
    {c : E3 → ℝ} (hc : ContDiff ℝ 1 c) (b : E3)
    (hdc : ∀ x ∈ ball (0 : E3) L, ‖fderiv ℝ c (b + s • x)‖ ≤ Lc)
    {K : (E3 → ℝ) → E3 → ℝ}
    (hK : ∀ u : E3 → ℝ, MemLp u 2 →
      H1Ball L (κ * √(∫ x, u x ^ 2)) (κ * √(∫ x, u x ^ 2)) (K u))
    {u : E3 → ℝ} (hu : MemLp u 2) :
    H1Ball L (Lc * s * L * (κ * √(∫ x, u x ^ 2))) (Lc * s * (L + 1) * (κ * √(∫ x, u x ^ 2)))
      (fun x => (c (b + s • x) - c b) * K u x) := by
  set m : E3 → ℝ := fun x => c (b + s • x) - c b with hmdef
  have hin : ContDiff ℝ 1 (fun x : E3 => b + s • x) := by fun_prop
  have hm : ContDiff ℝ 1 m := (hc.comp hin).sub contDiff_const
  have hdm : ∀ x ∈ ball (0 : E3) L, ‖fderiv ℝ m x‖ ≤ Lc * s := fun x hx =>
    norm_fderiv_boxCoeff_le hc b hs (hdc x hx)
  have hmb : ∀ x ∈ ball (0 : E3) L, |m x| ≤ Lc * s * L := by
    intro x hx
    have h0 : (0 : E3) ∈ ball (0 : E3) L := mem_ball_self hL
    have hmv := (convex_ball (0 : E3) L).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hm.differentiable one_ne_zero y)) hdm h0 hx
    have hm0 : m 0 = 0 := by simp [hmdef]
    rw [hm0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hLc hs))
    exact (mem_ball_zero_iff.1 hx).le
  have hX : 0 ≤ κ * √(∫ x, u x ^ 2) := mul_nonneg hκ (Real.sqrt_nonneg _)
  have key := h1Ball_mul hX (mul_nonneg (mul_nonneg hLc hs) hL.le) (mul_nonneg hLc hs) hm hmb hdm
    (hK u hu)
  have e : Lc * s * L * (κ * √(∫ x, u x ^ 2)) + Lc * s * (κ * √(∫ x, u x ^ 2)) =
      Lc * s * (L + 1) * (κ * √(∫ x, u x ^ 2)) := by ring
  rwa [e] at key

/-! ## Sums, and the `ℂ⁶`-valued operator through real entries -/

/-- `H1Ball` is monotone in its bounds. -/
theorem h1Ball_mono {L A A' B B' : ℝ} (hA : A ≤ A') (hB : B ≤ B') {f : E3 → ℝ}
    (hf : H1Ball L A B f) : H1Ball L A' B' f := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨h1, h2.trans hA, fun φ hφ hφs v => (h3 φ hφ hφs v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    (Real.sqrt_nonneg _)

theorem h1Ball_zero (L : ℝ) : H1Ball L 0 0 (fun _ => 0) := by
  refine ⟨MemLp.zero, by simp, fun φ _ _ v => by simp⟩

theorem h1Ball_neg {L A B : ℝ} {f : E3 → ℝ} (hf : H1Ball L A B f) :
    H1Ball L A B (fun x => -f x) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨h1.neg, by simpa using h2, fun φ hφ hφs v => ?_⟩
  have := h3 φ hφ hφs v
  simpa [neg_mul, integral_neg, abs_neg] using this

/-- The pairing of an `L²(B_L)` function with a test derivative is integrable. -/
theorem integrable_mul_test {L : ℝ} {f : E3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : E3) L)))
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ ball (0 : E3) L) (v : E3) :
    Integrable fun x => f x * fderiv ℝ φ x v := by
  have hdφc : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ'2 : MemLp (fun x => fderiv ℝ φ x v) 2 (volume.restrict (ball (0 : E3) L)) :=
    (hdφc.memLp_of_hasCompactSupport
      ((hasCompactSupport_of_tsupport hφs).fderiv_apply (𝕜 := ℝ) v)).restrict _
  refine integrable_of_ball (fun x hx => ?_) (hf.integrable_mul hφ'2)
  rw [fderiv_eq_zero_of_tsupport hφs v hx, mul_zero]

/-- `H1Ball` is closed under sums (Minkowski for the `L²` part). -/
theorem h1Ball_add {L A A' B B' : ℝ} {f g : E3 → ℝ} (hf : H1Ball L A B f) (hg : H1Ball L A' B' g) :
    H1Ball L (A + A') (B + B') (fun x => f x + g x) := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  refine ⟨hf1.add hg1, ?_, fun φ hφ hφs v => ?_⟩
  · set a := √(∫ x in ball (0 : E3) L, f x ^ 2)
    set b := √(∫ x in ball (0 : E3) L, g x ^ 2)
    have hfg : Integrable (fun x => f x * g x) (volume.restrict (ball (0 : E3) L)) :=
      hf1.integrable_mul hg1
    have hexp : ∫ x in ball (0 : E3) L, (f x + g x) ^ 2 =
        (∫ x in ball (0 : E3) L, f x ^ 2) + 2 * (∫ x in ball (0 : E3) L, f x * g x) +
          ∫ x in ball (0 : E3) L, g x ^ 2 := by
      have e : (fun x => (f x + g x) ^ 2) =
          fun x => (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 := by funext x; ring
      have i1 : Integrable (fun x => f x ^ 2 + 2 * (f x * g x))
          (volume.restrict (ball (0 : E3) L)) := hf1.integrable_sq.add (hfg.const_mul 2)
      rw [e, integral_add i1 hg1.integrable_sq,
        integral_add hf1.integrable_sq (hfg.const_mul 2), integral_const_mul]
    have hcs : ∫ x in ball (0 : E3) L, f x * g x ≤ a * b :=
      (le_abs_self _).trans (abs_integral_mul_le_sqrt hf1 hg1)
    have ha : (∫ x in ball (0 : E3) L, f x ^ 2) = a ^ 2 :=
      (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)).symm
    have hb : (∫ x in ball (0 : E3) L, g x ^ 2) = b ^ 2 :=
      (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)).symm
    have hle : ∫ x in ball (0 : E3) L, (f x + g x) ^ 2 ≤ (a + b) ^ 2 := by
      rw [hexp, ha, hb]; nlinarith
    calc √(∫ x in ball (0 : E3) L, (f x + g x) ^ 2) ≤ √((a + b) ^ 2) := Real.sqrt_le_sqrt hle
      _ = a + b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ A + A' := add_le_add hf2 hg2
  · have e : (fun x => (f x + g x) * fderiv ℝ φ x v) =
        fun x => f x * fderiv ℝ φ x v + g x * fderiv ℝ φ x v := by funext x; ring
    rw [e, integral_add (integrable_mul_test hf1 hφ hφs v) (integrable_mul_test hg1 hφ hφs v)]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ B * ‖v‖ * √(∫ x, φ x ^ 2) + B' * ‖v‖ * √(∫ x, φ x ^ 2) :=
          add_le_add (hf3 φ hφ hφs v) (hg3 φ hφ hφs v)
      _ = (B + B') * ‖v‖ * √(∫ x, φ x ^ 2) := by ring

theorem h1Ball_sub {L A A' B B' : ℝ} {f g : E3 → ℝ} (hf : H1Ball L A B f) (hg : H1Ball L A' B' g) :
    H1Ball L (A + A') (B + B') (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h1Ball_add hf (h1Ball_neg hg)

/-- `H1Ball` is closed under finite sums. -/
theorem h1Ball_sum {ι : Type*} (S : Finset ι) {L : ℝ} {A B : ι → ℝ} {f : ι → E3 → ℝ}
    (h : ∀ i ∈ S, H1Ball L (A i) (B i) (f i)) :
    H1Ball L (∑ i ∈ S, A i) (∑ i ∈ S, B i) (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h1Ball_zero L
  | insert i S hi ih =>
    have e : (fun x => ∑ j ∈ insert i S, f j x) = fun x => f i x + ∑ j ∈ S, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [e, Finset.sum_insert hi, Finset.sum_insert hi]
    exact h1Ball_add (h i (Finset.mem_insert_self i S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **The multiplier on a box**, for any `g ∈ H¹(B_L)`. -/
theorem box_mul {L s Lc A B : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hLc : 0 ≤ Lc) (hB : 0 ≤ B)
    {c : E3 → ℝ} (hc : ContDiff ℝ 1 c) (b : E3)
    (hdc : ∀ x ∈ ball (0 : E3) L, ‖fderiv ℝ c (b + s • x)‖ ≤ Lc)
    {g : E3 → ℝ} (hg : H1Ball L A B g) :
    H1Ball L (Lc * s * L * A) (Lc * s * L * B + Lc * s * A)
      (fun x => (c (b + s • x) - c b) * g x) := by
  set m : E3 → ℝ := fun x => c (b + s • x) - c b with hmdef
  have hin : ContDiff ℝ 1 (fun x : E3 => b + s • x) := by fun_prop
  have hm : ContDiff ℝ 1 m := (hc.comp hin).sub contDiff_const
  have hdm : ∀ x ∈ ball (0 : E3) L, ‖fderiv ℝ m x‖ ≤ Lc * s := fun x hx =>
    norm_fderiv_boxCoeff_le hc b hs (hdc x hx)
  have hmb : ∀ x ∈ ball (0 : E3) L, |m x| ≤ Lc * s * L := by
    intro x hx
    have hmv := (convex_ball (0 : E3) L).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hm.differentiable one_ne_zero y)) hdm (mem_ball_self hL) hx
    have hm0 : m 0 = 0 := by simp [hmdef]
    rw [hm0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le (mul_nonneg hLc hs))
  exact h1Ball_mul hB (mul_nonneg (mul_nonneg hLc hs) hL.le) (mul_nonneg hLc hs) hm hmb hdm hg

/-- The box-coordinate difference `c(b + s • x) - c(b)` of a real coefficient. -/
def dC (c : E3 → ℝ) (b : E3) (s : ℝ) (x : E3) : ℝ := c (b + s • x) - c b

/-- Real part of the `a`-th component of `K u`, for `K = Kr + i Ki` (entries `K_{ab}` acting on
real functions, extended complex-linearly) and `u = ur + i ui`. -/
def KuRe (Kr Ki : Fin 6 → Fin 6 → (E3 → ℝ) → E3 → ℝ) (ur ui : Fin 6 → E3 → ℝ) (a : Fin 6)
    (x : E3) : ℝ :=
  ∑ b, (Kr a b (ur b) x - Ki a b (ui b) x)

/-- Imaginary part of the `a`-th component of `K u`. -/
def KuIm (Kr Ki : Fin 6 → Fin 6 → (E3 → ℝ) → E3 → ℝ) (ur ui : Fin 6 → E3 → ℝ) (a : Fin 6)
    (x : E3) : ℝ :=
  ∑ b, (Kr a b (ui b) x + Ki a b (ur b) x)

/-- Real part of the `a`-th component of the freezing error `(c - c_j) K u`, `c = cr + i ci`. -/
def errRe (cr ci : Fin 6 → Fin 6 → E3 → ℝ) (b : E3) (s : ℝ)
    (Kr Ki : Fin 6 → Fin 6 → (E3 → ℝ) → E3 → ℝ) (ur ui : Fin 6 → E3 → ℝ) (a : Fin 6)
    (x : E3) : ℝ :=
  ∑ a', (dC (cr a a') b s x * KuRe Kr Ki ur ui a' x - dC (ci a a') b s x * KuIm Kr Ki ur ui a' x)

/-- Imaginary part of the `a`-th component of the freezing error. -/
def errIm (cr ci : Fin 6 → Fin 6 → E3 → ℝ) (b : E3) (s : ℝ)
    (Kr Ki : Fin 6 → Fin 6 → (E3 → ℝ) → E3 → ℝ) (ur ui : Fin 6 → E3 → ℝ) (a : Fin 6)
    (x : E3) : ℝ :=
  ∑ a', (dC (cr a a') b s x * KuIm Kr Ki ur ui a' x + dC (ci a a') b s x * KuRe Kr Ki ur ui a' x)

/-- `KuRe + i KuIm` is `∑_b K_{ab} u_b` with `K_{ab} = Kr + i Ki` extended complex-linearly. -/
theorem KuRe_add_KuIm (Kr Ki : Fin 6 → Fin 6 → (E3 → ℝ) → E3 → ℝ) (ur ui : Fin 6 → E3 → ℝ)
    (a : Fin 6) (x : E3) :
    (KuRe Kr Ki ur ui a x : ℂ) + KuIm Kr Ki ur ui a x * Complex.I =
      ∑ b, (((Kr a b (ur b) x : ℂ) + Ki a b (ur b) x * Complex.I) +
        ((Kr a b (ui b) x : ℂ) + Ki a b (ui b) x * Complex.I) * Complex.I) := by
  simp only [KuRe, KuIm]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  linear_combination (-(Ki a b (ui b) x : ℂ)) * Complex.I_sq

/-- `errRe + i errIm` is the `a`-th component of `(c(b + s •) - c(b)) · (K u)`. -/
theorem errRe_add_errIm (cr ci : Fin 6 → Fin 6 → E3 → ℝ) (b : E3) (s : ℝ)
    (Kr Ki : Fin 6 → Fin 6 → (E3 → ℝ) → E3 → ℝ) (ur ui : Fin 6 → E3 → ℝ) (a : Fin 6) (x : E3) :
    (errRe cr ci b s Kr Ki ur ui a x : ℂ) + errIm cr ci b s Kr Ki ur ui a x * Complex.I =
      ∑ a', ((dC (cr a a') b s x : ℂ) + dC (ci a a') b s x * Complex.I) *
        ((KuRe Kr Ki ur ui a' x : ℂ) + KuIm Kr Ki ur ui a' x * Complex.I) := by
  simp only [errRe, errIm]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a' _ => ?_
  linear_combination
    (-((dC (ci a a') b s x : ℂ) * (KuIm Kr Ki ur ui a' x : ℂ))) * Complex.I_sq

/-- **Part (iii), `ℂ⁶`-valued.** The frozen operator is `K = (K_{ab})`, `K_{ab} = Kr a b + i Ki a b`
with each real entry mapping `L²` to `H¹(B_L)` with norm `κ` (the hypotheses `hKr`, `hKi`); the
coefficient is the `6 × 6` matrix `c = cr + i ci` with `‖D cr_{aa'}‖, ‖D ci_{aa'}‖ ≤ L_c` on the
box; and `u = ur + i ui` with `‖ur_b‖₂, ‖ui_b‖₂ ≤ N`. Then the real and imaginary parts of each
component of `(c(b + s •) - c(b)) · K u` have `L²(B_L)` bound `144 L_c s L κ N` and weak-gradient
bound `144 L_c s (L + 1) κ N`: the scalar constants times `(6 · 2)²`. -/
theorem freezing_assembly_entries {L s Lc κ N : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hLc : 0 ≤ Lc)
    (hκ : 0 ≤ κ) (hN : 0 ≤ N)
    {cr ci : Fin 6 → Fin 6 → E3 → ℝ} (hcr : ∀ a a', ContDiff ℝ 1 (cr a a'))
    (hci : ∀ a a', ContDiff ℝ 1 (ci a a')) (b : E3)
    (hdcr : ∀ a a', ∀ x ∈ ball (0 : E3) L, ‖fderiv ℝ (cr a a') (b + s • x)‖ ≤ Lc)
    (hdci : ∀ a a', ∀ x ∈ ball (0 : E3) L, ‖fderiv ℝ (ci a a') (b + s • x)‖ ≤ Lc)
    {Kr Ki : Fin 6 → Fin 6 → (E3 → ℝ) → E3 → ℝ}
    (hKr : ∀ a a' (w : E3 → ℝ), MemLp w 2 →
      H1Ball L (κ * √(∫ x, w x ^ 2)) (κ * √(∫ x, w x ^ 2)) (Kr a a' w))
    (hKi : ∀ a a' (w : E3 → ℝ), MemLp w 2 →
      H1Ball L (κ * √(∫ x, w x ^ 2)) (κ * √(∫ x, w x ^ 2)) (Ki a a' w))
    {ur ui : Fin 6 → E3 → ℝ} (hur : ∀ a, MemLp (ur a) 2) (hui : ∀ a, MemLp (ui a) 2)
    (hNr : ∀ a, √(∫ x, ur a x ^ 2) ≤ N) (hNi : ∀ a, √(∫ x, ui a x ^ 2) ≤ N) (a : Fin 6) :
    H1Ball L (144 * (Lc * s * L * (κ * N))) (144 * (Lc * s * (L + 1) * (κ * N)))
        (errRe cr ci b s Kr Ki ur ui a) ∧
      H1Ball L (144 * (Lc * s * L * (κ * N))) (144 * (Lc * s * (L + 1) * (κ * N)))
        (errIm cr ci b s Kr Ki ur ui a) := by
  have hX : 0 ≤ κ * N := mul_nonneg hκ hN
  have hcap : ∀ (K : Fin 6 → Fin 6 → (E3 → ℝ) → E3 → ℝ),
      (∀ a a' (w : E3 → ℝ), MemLp w 2 →
        H1Ball L (κ * √(∫ x, w x ^ 2)) (κ * √(∫ x, w x ^ 2)) (K a a' w)) →
      ∀ a a' (w : E3 → ℝ), MemLp w 2 → √(∫ x, w x ^ 2) ≤ N →
        H1Ball L (κ * N) (κ * N) (K a a' w) := fun K hK a a' w hw hwN =>
    h1Ball_mono (mul_le_mul_of_nonneg_left hwN hκ) (mul_le_mul_of_nonneg_left hwN hκ) (hK a a' w hw)
  have hsum6 : ∀ {f : Fin 6 → E3 → ℝ} {A B : ℝ}, (∀ i, H1Ball L A B (f i)) →
      H1Ball L (6 * A) (6 * B) (fun x => ∑ i, f i x) := by
    intro f A B h
    simpa using h1Ball_sum Finset.univ (A := fun _ => A) (B := fun _ => B) fun i _ => h i
  have hRe : ∀ a', H1Ball L (12 * (κ * N)) (12 * (κ * N)) (KuRe Kr Ki ur ui a') := by
    intro a'
    have := hsum6 fun b' => h1Ball_sub (hcap Kr hKr a' b' (ur b') (hur b') (hNr b'))
      (hcap Ki hKi a' b' (ui b') (hui b') (hNi b'))
    exact h1Ball_mono (by linarith) (by linarith) this
  have hIm : ∀ a', H1Ball L (12 * (κ * N)) (12 * (κ * N)) (KuIm Kr Ki ur ui a') := by
    intro a'
    have := hsum6 fun b' => h1Ball_add (hcap Kr hKr a' b' (ui b') (hui b') (hNi b'))
      (hcap Ki hKi a' b' (ur b') (hur b') (hNr b'))
    exact h1Ball_mono (by linarith) (by linarith) this
  have h12 : 0 ≤ 12 * (κ * N) := by linarith
  have hprod : ∀ (c : E3 → ℝ), ContDiff ℝ 1 c →
      (∀ x ∈ ball (0 : E3) L, ‖fderiv ℝ c (b + s • x)‖ ≤ Lc) → ∀ {g : E3 → ℝ},
      H1Ball L (12 * (κ * N)) (12 * (κ * N)) g →
      H1Ball L (Lc * s * L * (12 * (κ * N))) (Lc * s * L * (12 * (κ * N)) + Lc * s * (12 * (κ * N)))
        (fun x => dC c b s x * g x) := fun c hc hdc g hg =>
    box_mul hL hs hLc h12 hc b hdc hg
  have hA : 6 * (Lc * s * L * (12 * (κ * N)) + Lc * s * L * (12 * (κ * N))) =
      144 * (Lc * s * L * (κ * N)) := by ring
  have hB : 6 * (Lc * s * L * (12 * (κ * N)) + Lc * s * (12 * (κ * N)) +
      (Lc * s * L * (12 * (κ * N)) + Lc * s * (12 * (κ * N)))) =
      144 * (Lc * s * (L + 1) * (κ * N)) := by ring
  constructor
  · have := hsum6 fun a' => h1Ball_sub (hprod _ (hcr a a') (hdcr a a') (hRe a'))
      (hprod _ (hci a a') (hdci a a') (hIm a'))
    exact h1Ball_mono hA.le hB.le this
  · have := hsum6 fun a' => h1Ball_add (hprod _ (hcr a a') (hdcr a a') (hIm a'))
      (hprod _ (hci a a') (hdci a a') (hRe a'))
    exact h1Ball_mono hA.le hB.le this

/-! ## Control: the derivative term is needed -/

/-- **Control.** The term `Lm A` in `h1Ball_mul` cannot be dropped. The constant `1` is in `H¹(B_L)`
with weak-gradient bound `0`, and `m x = x₀` has `|m| ≤ L` and `‖Dm‖ ≤ 1` on `B_L`; but `m · 1` has
no weak-gradient bound `L · 0`, for any `L²` bound. -/
theorem not_h1Ball_mul_without_derivative_term {L : ℝ} (hL : 0 < L) :
    H1Ball L √(volume.real (ball (0 : E3) L)) 0 (fun _ => 1) ∧
      ∀ A' : ℝ, ¬ H1Ball L A' (L * 0) (fun x : E3 => x 0 * 1) := by
  set P : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) with hPdef
  have hP : ∀ x : E3, P x = x 0 := fun x => rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have : IsFiniteMeasure (volume.restrict (ball (0 : E3) L)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact memLp_const 1
  · simp
  · intro φ hφ hφs v
    have hφc := hasCompactSupport_of_tsupport hφs
    have hψc : Continuous fun x => fderiv ℝ φ x v :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : E3 => (1 : ℝ)) (g := φ) (v := v)
      (by simp) (by simpa using hψc.integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) v))
      (by simpa using hφ.continuous.integrable_of_hasCompactSupport hφc)
      (fun x _ => differentiableAt_const _) (fun x _ => hφ.differentiable one_ne_zero x)
    rw [hibp]
    simp
  · rintro A' ⟨-, -, hB⟩
    let f : ContDiffBump (0 : E3) := ⟨L / 4, L / 2, by positivity, by linarith⟩
    have hφs : tsupport f ⊆ ball (0 : E3) L := by
      rw [f.tsupport_eq]
      exact closedBall_subset_ball (show L / 2 < L by linarith)
    have hφc := hasCompactSupport_of_tsupport hφs
    set v : E3 := EuclideanSpace.single 0 1
    have hfC : ContDiff ℝ 1 (f : E3 → ℝ) := f.contDiff
    have hcontφ : Continuous (f : E3 → ℝ) := hfC.continuous
    have hψc : Continuous fun x => fderiv ℝ f x v :=
      (hfC.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun x : E3 => P x) (g := f) (v := v)
      (by
        simp only [P.fderiv]
        exact (continuous_const.mul hcontφ).integrable_of_hasCompactSupport hφc.mul_left)
      ((P.continuous.mul hψc).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) v).mul_left)
      ((P.continuous.mul hcontφ).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => P.differentiableAt) (fun x _ => (hfC.differentiable one_ne_zero) x)
    have hv : P v = 1 := by simp [hP, v]
    simp only [P.fderiv, hv, one_mul] at hibp
    have h := hB f hfC hφs v
    simp only [mul_one, mul_zero, zero_mul] at h
    have hpos : 0 < ∫ x, f x := f.integral_pos
    have : ∫ x, x 0 * fderiv ℝ f x v = -∫ x, f x := by
      rw [← hibp]; rfl
    rw [this, abs_neg] at h
    linarith [abs_nonneg (∫ x, f x), le_abs_self (∫ x, f x)]

end MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D
