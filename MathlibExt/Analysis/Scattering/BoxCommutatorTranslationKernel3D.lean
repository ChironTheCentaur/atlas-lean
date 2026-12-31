/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D
public import MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D

/-!
# Box commutators of translation-invariant kernels in `H^{-1/2}` (BR-11g-4b)

`BoxCommutatorOffDiagAmp3D` (#1571) bounds the box commutator `boxDefect χ x y · a(x, y) |x − y|⁻²`
of an order `−1` kernel by `O(1/M²)` in `H^{-1/2}`, for amplitudes `a` with compact support. The
model operators of this project (#1573's `launchOp` kernel `wK`) are translation-invariant and have
Gaussian tails. This file gives the two pieces such a kernel splits into.

## Main results

* `TransAmp A A' A₀ A₁ D`, `TransAmp.kernelAmp`, `TransAmp.kernelAmp_transpose`: a bounded amplitude
  `A(z)`, `C¹` off `0` with `‖z‖ ‖A'(z)‖ ≤ A₁` and zero for `‖z‖ ≥ D`, gives `KernelAmp`s
  `A(y - x)` and `A(x - y)`.
* `abs_re_inner_transAmp_le_inv_sq`: the near part. If `L, G ≤ K / M`, the operator with kernel
  `boxDefect χ x y · A(y - x) |x - y|⁻²` satisfies
  `|Re⟨R f, f⟩| ≤ 4πD² (√λ D A₀ / 2 + 2 A₀ + A₁ / 2) (K² / M²) ∫ |𝓕 f|² / √(λ + π²|ξ|²)`.
* `TransTail T T' τ τ₁`, `TransTail.smoothKernel`: a kernel `T(z)`, `C¹` everywhere, with
  `|T| ≤ τ`, `‖T'‖ ≤ τ₁` and `‖z‖² τ`, `‖z‖ τ`, `‖z‖² τ₁` integrable. Then
  `boxDefect χ x y · T(y - x)` is a `SmoothKernel` (`SmoothKernelHalfSobolev3D`) with profiles
  `L²/2 ‖z‖² τ(-z)` and `L G ‖z‖ τ(-z) + L²/2 ‖z‖² τ₁(-z)`.
* `abs_re_inner_transTail_le`, `abs_re_inner_transTail_le_inv_sq`: the tail. With
  `m₂ = ∫ ‖z‖² τ`, `m₁ = ∫ ‖z‖ τ`, `m₂' = ∫ ‖z‖² τ₁`, the bound is
  `(√λ m₂ / 2 + m₁ + m₂' / 2) (K² / M²) ∫ |𝓕 f|² / √(λ + π²|ξ|²)`.
* `abs_re_inner_add_le`: the two bounds add.

Both constants grow like `√λ` (the `L²` part of the `H^{-1/2}` weight `√(λ + π²|ξ|²)`). An
absorption that needs `λ` large must take `M` large in step with `√λ`.

## What is not proved

* No kernel of this project is shown to satisfy `TransAmp` or `TransTail` here. For #1573's
  `wK`, that is the released piece K2 of BR-11g-4 (the near amplitude `‖z‖² wK` is `C¹` off `0`
  with `‖z‖ ‖∇‖` bounded; the Gaussian tail has integrable moments). It is not needed by the
  current flat-cap route of BR-11g-6, so it is not done.
* The identification of #1549's `boxComm` with `⟨R u, u⟩` (released piece K5) is not done.
* Only translation-invariant kernels. The curved cap (#1576's two-sheet kernel) is not covered.
* Constants are not sharp; no mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
open MathlibExt.Analysis.Scattering.BoxCommutatorOffDiagAmp3D
open MathlibExt.Analysis.Scattering.SmoothKernelHalfSobolev3D
open MeasureTheory Real
open scoped ComplexInnerProductSpace

local notation "L2" => Lp (α := E3) ℂ 2

/-! ## The near part: translation-invariant amplitudes -/

section Near

variable {A : E3 → ℝ} {A' : E3 → (E3 →L[ℝ] ℝ)} {A₀ A₁ D : ℝ}

/-- The hypotheses on a translation-invariant amplitude `A(y - x)`: bounded, `C¹` off `0` with
`‖z‖ ‖A'(z)‖ ≤ A₁`, and zero for `‖z‖ ≥ D`. -/
structure TransAmp (A : E3 → ℝ) (A' : E3 → (E3 →L[ℝ] ℝ)) (A₀ A₁ D : ℝ) : Prop where
  D_pos : 0 < D
  A₀_nonneg : 0 ≤ A₀
  A₁_nonneg : 0 ≤ A₁
  meas : Measurable A
  meas' : ∀ v, Measurable fun z => A' z v
  deriv : ∀ z, z ≠ 0 → HasFDerivAt A (A' z) z
  le : ∀ z, |A z| ≤ A₀
  le' : ∀ z, z ≠ 0 → ‖z‖ * ‖A' z‖ ≤ A₁
  supp : ∀ z, D ≤ ‖z‖ → A z = 0 ∧ A' z = 0

/-- `A(y - x)` is a `KernelAmp`. -/
theorem TransAmp.kernelAmp (h : TransAmp A A' A₀ A₁ D) :
    KernelAmp (fun x y => A (y - x)) (fun x y => -A' (y - x)) A₀ A₁ D where
  D_pos := h.D_pos
  A₀_nonneg := h.A₀_nonneg
  A₁_nonneg := h.A₁_nonneg
  meas := h.meas.comp (measurable_snd.sub measurable_fst)
  meas' v := by
    simp only [neg_apply]
    exact ((h.meas' v).comp (measurable_snd.sub measurable_fst)).neg
  deriv x y hxy := by
    have h1 := (h.deriv (y - x) (sub_ne_zero.2 (Ne.symm hxy))).comp x
      ((hasFDerivAt_id x).const_sub y)
    refine h1.congr_fderiv ?_
    ext v; simp
  le x y := h.le _
  le' x y hxy := by
    rw [norm_neg, norm_sub_rev]; exact h.le' _ (sub_ne_zero.2 (Ne.symm hxy))
  supp x y hr := by
    obtain ⟨h1, h2⟩ := h.supp (y - x) (by rwa [norm_sub_rev])
    simp [h1, h2]

/-- `A(x - y)`, the transpose of `A(y - x)`, is a `KernelAmp`. -/
theorem TransAmp.kernelAmp_transpose (h : TransAmp A A' A₀ A₁ D) :
    KernelAmp (fun x y => A (x - y)) (fun x y => A' (x - y)) A₀ A₁ D where
  D_pos := h.D_pos
  A₀_nonneg := h.A₀_nonneg
  A₁_nonneg := h.A₁_nonneg
  meas := h.meas.comp (measurable_fst.sub measurable_snd)
  meas' v := (h.meas' v).comp (measurable_fst.sub measurable_snd)
  deriv x y hxy := by
    have h1 := (h.deriv (x - y) (sub_ne_zero.2 hxy)).comp x ((hasFDerivAt_id x).sub_const y)
    refine h1.congr_fderiv ?_
    ext v; simp
  le x y := h.le _
  le' x y hxy := h.le' _ (sub_ne_zero.2 hxy)
  supp x y hr := h.supp (x - y) hr

variable {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ} {χ' : ι → E3 → (E3 →L[ℝ] ℝ)} {L G : ℝ}

/-- **The near part, `O(1/M²)` in `H^{-1/2}`.** For a translation-invariant amplitude `A(y - x)`
(order `−1` kernel `A(y - x) |x - y|⁻²`) and a partition with `L, G ≤ K / M`, the box commutator
satisfies `|Re⟨R f, f⟩| ≤ (B K² / M²) ∫ |𝓕 f|² / √(λ + π²|ξ|²)`,
`B = 4πD² (√λ D A₀ / 2 + 2 A₀ + A₁ / 2)`. -/
theorem abs_re_inner_transAmp_le_inv_sq (h : TransAmp A A' A₀ A₁ D)
    (hχm : ∀ j, Measurable (χ j)) (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x)
    (hχ'm : ∀ j v, Measurable fun x => χ' j x v) (hL0 : 0 ≤ L) (hG0 : 0 ≤ G)
    (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) {K M : ℝ} (hLK : L ≤ K / M)
    (hGK : G ≤ K / M) {lam : ℝ} (hlam : 0 < lam) (f : SchwartzMap E3 ℂ) :
    |(⟪(offDiagAmplitude_boxAmp h.kernelAmp hχm hχd hχ'm hL0 hG0 hL hG).op (f.toLp 2),
        f.toLp 2⟫).re| ≤
      4 * π * D ^ 2 * (√lam * D * A₀ / 2 + 2 * A₀ + A₁ / 2) * K ^ 2 / M ^ 2 *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ :=
  abs_re_inner_boxAmp_le_inv_sq h.kernelAmp h.kernelAmp_transpose hχm hχd hχ'm hL0 hG0 hL hG
    hLK hGK hlam f

end Near

/-! ## The tail: smooth translation-invariant kernels -/

section Tail

variable {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ} {χ' : ι → E3 → (E3 →L[ℝ] ℝ)} {L G : ℝ}
variable {T : E3 → ℝ} {T' : E3 → (E3 →L[ℝ] ℝ)} {τ τ₁ : E3 → ℝ}

/-- The hypotheses on a smooth translation-invariant kernel `T(y - x)`: `C¹` everywhere with
`|T| ≤ τ`, `‖T'‖ ≤ τ₁`, and the moments `‖z‖² τ`, `‖z‖ τ`, `‖z‖² τ₁` integrable. -/
structure TransTail (T : E3 → ℝ) (T' : E3 → (E3 →L[ℝ] ℝ)) (τ τ₁ : E3 → ℝ) : Prop where
  meas : Measurable T
  meas' : ∀ v, Measurable fun z => T' z v
  deriv : ∀ z, HasFDerivAt T (T' z) z
  le : ∀ z, |T z| ≤ τ z
  le' : ∀ z, ‖T' z‖ ≤ τ₁ z
  int₂ : Integrable fun z => ‖z‖ ^ 2 * τ z
  int₁ : Integrable fun z => ‖z‖ * τ z
  int₂' : Integrable fun z => ‖z‖ ^ 2 * τ₁ z

/-- The `x`-derivative of `boxDefect χ x y · T(y - x)`. -/
def tailDeriv (χ : ι → E3 → ℝ) (χ' : ι → E3 → (E3 →L[ℝ] ℝ)) (T : E3 → ℝ)
    (T' : E3 → (E3 →L[ℝ] ℝ)) (x y : E3) : E3 →L[ℝ] ℝ :=
  T (y - x) • ∑ j, (χ j x - χ j y) • χ' j x - boxDefect χ x y • T' (y - x)

theorem measurable_boxDefect (hχm : ∀ j, Measurable (χ j)) :
    Measurable fun p : E3 × E3 => boxDefect χ p.1 p.2 := by
  unfold boxDefect
  exact (Finset.measurable_sum _ fun j _ =>
    (((hχm j).comp measurable_fst).sub ((hχm j).comp measurable_snd)).pow_const 2).div_const 2

/-- **The box commutator of a smooth kernel is a `SmoothKernel`** with profiles of size
`L²` and `L G + L²`. -/
theorem TransTail.smoothKernel (h : TransTail T T' τ τ₁) (hχm : ∀ j, Measurable (χ j))
    (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x) (hχ'm : ∀ j v, Measurable fun x => χ' j x v)
    (hL0 : 0 ≤ L) (hG0 : 0 ≤ G) (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) :
    SmoothKernel (fun x y => boxDefect χ x y * T (y - x)) (tailDeriv χ χ' T T')
      (fun z => L ^ 2 / 2 * (‖z‖ ^ 2 * τ (-z)))
      (fun z => L * G * (‖z‖ * τ (-z)) + L ^ 2 / 2 * (‖z‖ ^ 2 * τ₁ (-z))) where
  meas := (measurable_boxDefect hχm).mul (h.meas.comp (measurable_snd.sub measurable_fst))
  meas' v := by
    unfold tailDeriv
    simp only [sub_apply, smul_apply,
      sum_apply, smul_eq_mul]
    refine ((h.meas.comp (measurable_snd.sub measurable_fst)).mul ?_).sub
      ((measurable_boxDefect hχm).mul ((h.meas' v).comp (measurable_snd.sub measurable_fst)))
    exact Finset.measurable_sum _ fun j _ =>
      (((hχm j).comp measurable_fst).sub ((hχm j).comp measurable_snd)).mul
        ((hχ'm j v).comp measurable_fst)
  deriv x y := by
    have h1 := (h.deriv (y - x)).comp x ((hasFDerivAt_id x).const_sub y)
    have h2 := (hasFDerivAt_boxDefect hχd x y).mul h1
    refine h2.congr_fderiv ?_
    unfold tailDeriv
    ext v
    simp only [add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      neg_apply, ContinuousLinearMap.id_apply, map_neg, Function.comp_apply]
    ring
  int := ((h.int₂.comp_neg).const_mul (L ^ 2 / 2)).congr (Filter.Eventually.of_forall fun z => by
    simp only [norm_neg])
  int₁ := (((h.int₁.comp_neg).const_mul (L * G)).add
    ((h.int₂'.comp_neg).const_mul (L ^ 2 / 2))).congr
    (Filter.Eventually.of_forall fun z => by simp only [norm_neg, Pi.add_apply])
  le x y := by
    rw [abs_mul, abs_of_nonneg (boxDefect_nonneg _ _), neg_sub]
    have hb := boxDefect_le_sq hL x y
    have hT := h.le (y - x)
    calc _ ≤ L ^ 2 * ‖x - y‖ ^ 2 / 2 * τ (y - x) :=
          mul_le_mul hb hT (abs_nonneg _) (by positivity)
      _ = _ := by ring
  le' x y := by
    unfold tailDeriv
    rw [neg_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (boxDefect_nonneg _ _)]
    have hs := norm_sum_sub_smul_le hL0 hG0 hL hG x y
    have hb := boxDefect_le_sq hL x y
    have hT := h.le (y - x)
    have hT' := h.le' (y - x)
    have hτ : 0 ≤ τ (y - x) := (abs_nonneg _).trans hT
    have hτ₁ : 0 ≤ τ₁ (y - x) := (norm_nonneg _).trans hT'
    have e1 : |T (y - x)| * ‖∑ j, (χ j x - χ j y) • χ' j x‖ ≤
        τ (y - x) * (L * ‖x - y‖ * G) := mul_le_mul hT hs (norm_nonneg _) hτ
    have e2 : boxDefect χ x y * ‖T' (y - x)‖ ≤ L ^ 2 * ‖x - y‖ ^ 2 / 2 * τ₁ (y - x) :=
      mul_le_mul hb hT' (norm_nonneg _) (by positivity)
    linarith

/-- `T(-z)` satisfies the same hypotheses, with the reflected bounds. -/
theorem TransTail.neg (h : TransTail T T' τ τ₁) :
    TransTail (fun z => T (-z)) (fun z => -T' (-z)) (fun z => τ (-z)) (fun z => τ₁ (-z)) where
  meas := h.meas.comp measurable_neg
  meas' v := by simp only [neg_apply]; exact ((h.meas' v).comp measurable_neg).neg
  deriv z := by
    refine ((h.deriv (-z)).comp z (hasFDerivAt_id z).neg).congr_fderiv ?_
    ext v; simp
  le z := h.le (-z)
  le' z := by rw [norm_neg]; exact h.le' (-z)
  int₂ := h.int₂.comp_neg.congr (Filter.Eventually.of_forall fun z => by simp)
  int₁ := h.int₁.comp_neg.congr (Filter.Eventually.of_forall fun z => by simp)
  int₂' := h.int₂'.comp_neg.congr (Filter.Eventually.of_forall fun z => by simp)

theorem integral_comp_neg' (f : E3 → ℝ) : ∫ z, f (-z) = ∫ z, f z :=
  integral_neg_eq_self f volume

/-- **The tail, `O(L² + L G)` in `H^{-1/2}`.** With `m₂ = ∫ ‖z‖² τ`, `m₁ = ∫ ‖z‖ τ` and
`m₂' = ∫ ‖z‖² τ₁`, the operator `R` with kernel `boxDefect χ x y · T(y - x)` satisfies
`|Re⟨R f, f⟩| ≤ √(λ (L² m₂ / 2)² + 3 (L G m₁ + L² m₂' / 2)² / 4) ∫ |𝓕 f|² / √(λ + π²|ξ|²)`. -/
theorem abs_re_inner_transTail_le (h : TransTail T T' τ τ₁) (hχm : ∀ j, Measurable (χ j))
    (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x) (hχ'm : ∀ j v, Measurable fun x => χ' j x v)
    (hL0 : 0 ≤ L) (hG0 : 0 ≤ G) (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) {lam : ℝ} (hlam : 0 < lam) (f : SchwartzMap E3 ℂ) :
    |(⟪(h.smoothKernel hχm hχd hχ'm hL0 hG0 hL hG).op (f.toLp 2), f.toLp 2⟫).re| ≤
      √(lam * (L ^ 2 * (∫ z, ‖z‖ ^ 2 * τ z) / 2) ^ 2 +
        3 * (L * G * (∫ z, ‖z‖ * τ z) + L ^ 2 * (∫ z, ‖z‖ ^ 2 * τ₁ z) / 2) ^ 2 / 4) *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have h₂ := h.neg.smoothKernel hχm hχd hχ'm hL0 hG0 hL hG
  have e : (fun x y => boxDefect χ x y * T (-(y - x))) =
      fun x y => boxDefect χ y x * T (x - y) := by
    funext x y; rw [boxDefect_symm, neg_sub]
  rw [e] at h₂
  have key := (h.smoothKernel hχm hχd hχ'm hL0 hG0 hL hG).abs_re_inner_le h₂ hlam f
  have n2 : ∫ z, ‖z‖ ^ 2 * τ (-z) = ∫ z, ‖z‖ ^ 2 * τ z := by
    simpa using integral_comp_neg' fun z => ‖z‖ ^ 2 * τ z
  have n1 : ∫ z, ‖z‖ * τ (-z) = ∫ z, ‖z‖ * τ z := by
    simpa using integral_comp_neg' fun z => ‖z‖ * τ z
  have n2' : ∫ z, ‖z‖ ^ 2 * τ₁ (-z) = ∫ z, ‖z‖ ^ 2 * τ₁ z := by
    simpa using integral_comp_neg' fun z => ‖z‖ ^ 2 * τ₁ z
  have i1 : ∫ z, L * G * (‖z‖ * τ (-z)) + L ^ 2 / 2 * (‖z‖ ^ 2 * τ₁ (-z)) =
      L * G * (∫ z, ‖z‖ * τ z) + L ^ 2 / 2 * ∫ z, ‖z‖ ^ 2 * τ₁ z := by
    rw [integral_add ((h.neg.int₁).const_mul _) ((h.neg.int₂').const_mul _), integral_const_mul,
      integral_const_mul, n1, n2']
  have i2 : ∫ z, L * G * (‖z‖ * τ z) + L ^ 2 / 2 * (‖z‖ ^ 2 * τ₁ z) =
      L * G * (∫ z, ‖z‖ * τ z) + L ^ 2 / 2 * ∫ z, ‖z‖ ^ 2 * τ₁ z := by
    rw [integral_add (h.int₁.const_mul _) (h.int₂'.const_mul _), integral_const_mul,
      integral_const_mul]
  simp only [neg_neg] at key
  rw [integral_const_mul, integral_const_mul, n2, i1, i2] at key
  refine key.trans_eq ?_
  ring_nf

/-- **The tail, `O(1/M²)`.** If `L ≤ K / M` and `G ≤ K / M`, the tail commutator satisfies
`|Re⟨R f, f⟩| ≤ (B K² / M²) ∫ |𝓕 f|² / √(λ + π²|ξ|²)` with `B = √λ m₂ / 2 + m₁ + m₂' / 2`. -/
theorem abs_re_inner_transTail_le_inv_sq (h : TransTail T T' τ τ₁)
    (hχm : ∀ j, Measurable (χ j)) (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x)
    (hχ'm : ∀ j v, Measurable fun x => χ' j x v) (hL0 : 0 ≤ L) (hG0 : 0 ≤ G)
    (hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) {K M : ℝ} (hLK : L ≤ K / M) (hGK : G ≤ K / M)
    {lam : ℝ} (hlam : 0 < lam) (f : SchwartzMap E3 ℂ) :
    |(⟪(h.smoothKernel hχm hχd hχ'm hL0 hG0 hL hG).op (f.toLp 2), f.toLp 2⟫).re| ≤
      (√lam * (∫ z, ‖z‖ ^ 2 * τ z) / 2 + (∫ z, ‖z‖ * τ z) + (∫ z, ‖z‖ ^ 2 * τ₁ z) / 2) *
        K ^ 2 / M ^ 2 *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  refine (abs_re_inner_transTail_le h hχm hχd hχ'm hL0 hG0 hL hG hlam f).trans ?_
  have hτ : ∀ z, 0 ≤ τ z := fun z => (abs_nonneg _).trans (h.le z)
  have hτ₁ : ∀ z, 0 ≤ τ₁ z := fun z => (norm_nonneg _).trans (h.le' z)
  have m2 : 0 ≤ ∫ z, ‖z‖ ^ 2 * τ z := integral_nonneg fun z => mul_nonneg (by positivity) (hτ z)
  have m1 : 0 ≤ ∫ z, ‖z‖ * τ z := integral_nonneg fun z => mul_nonneg (norm_nonneg _) (hτ z)
  have m2' : 0 ≤ ∫ z, ‖z‖ ^ 2 * τ₁ z :=
    integral_nonneg fun z => mul_nonneg (by positivity) (hτ₁ z)
  have hI : 0 ≤ ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ :=
    integral_nonneg fun ξ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ hI
  have hK : 0 ≤ K / M := hL0.trans hLK
  have hL2 : L ^ 2 ≤ (K / M) ^ 2 := pow_le_pow_left₀ hL0 hLK 2
  have hLG : L * G ≤ (K / M) ^ 2 := by rw [sq]; exact mul_le_mul hLK hGK hG0 hK
  have hs := sqrt_le_add hlam.le (X := L ^ 2 * (∫ z, ‖z‖ ^ 2 * τ z) / 2)
    (Y := L * G * (∫ z, ‖z‖ * τ z) + L ^ 2 * (∫ z, ‖z‖ ^ 2 * τ₁ z) / 2) (by positivity)
    (by positivity)
  have hsl := Real.sqrt_nonneg lam
  have e : (K / M) ^ 2 = K ^ 2 / M ^ 2 := div_pow K M 2
  refine hs.trans ?_
  calc √lam * (L ^ 2 * (∫ z, ‖z‖ ^ 2 * τ z) / 2) +
        (L * G * (∫ z, ‖z‖ * τ z) + L ^ 2 * (∫ z, ‖z‖ ^ 2 * τ₁ z) / 2)
      = (√lam * (∫ z, ‖z‖ ^ 2 * τ z) / 2 + (∫ z, ‖z‖ ^ 2 * τ₁ z) / 2) * L ^ 2 +
        (∫ z, ‖z‖ * τ z) * (L * G) := by ring
    _ ≤ (√lam * (∫ z, ‖z‖ ^ 2 * τ z) / 2 + (∫ z, ‖z‖ ^ 2 * τ₁ z) / 2) * (K / M) ^ 2 +
        (∫ z, ‖z‖ * τ z) * (K / M) ^ 2 := by gcongr
    _ = _ := by rw [e]; ring

end Tail

/-! ## Near plus tail -/

/-- The real part of the form of a sum is bounded by the sum of the bounds. -/
theorem abs_re_inner_add_le (R₁ R₂ : L2 →L[ℂ] L2) (u : L2) {B₁ B₂ : ℝ}
    (h₁ : |(⟪R₁ u, u⟫).re| ≤ B₁) (h₂ : |(⟪R₂ u, u⟫).re| ≤ B₂) :
    |(⟪(R₁ + R₂ : L2 →L[ℂ] L2) u, u⟫).re| ≤ B₁ + B₂ := by
  rw [add_apply, inner_add_left, Complex.add_re]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D
