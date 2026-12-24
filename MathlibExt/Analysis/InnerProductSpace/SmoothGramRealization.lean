/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Smooth Gram realizations of positive semidefinite kernels

A complex kernel `K : X → X → ℂ` is positive semidefinite when every quadratic form
`∑ᵢ ∑ⱼ conj (cᵢ) cⱼ K(xᵢ, xⱼ)` over finitely many points (repeats allowed) and complex weights is
real and nonnegative. Then (Moore–Aronszajn) there are a complex Hilbert space `E` and a map
`v : X → E` with `⟪v x, v y⟫ = K x y`; the space is Mathlib's reproducing kernel Hilbert space
`RKHS.OfKernel`.

For kernels of Hankel form on an interval, `K((a, x), (b, y)) = G a b (x + y)` for `x, y ∈ (-r, r)`
with every `G a b` smooth on `(-2r, 2r)`, the realization is smooth in the real variable: the
difference quotients `(v(t + h) - v t)/h` are Cauchy because their inner products are mixed
second differences of `G` (mean value theorem twice), so they converge in the complete space `E`;
the derivatives again have Hankel Gram kernel `G''`, and induction gives `C^∞`. This is the
smoothness step of Z. Qiu, *Universal rotational invariance of three-dimensional spin models*
(arXiv:2612.26587), proof of Lemma `lem:two-mirrors` ("the difference quotients of `v` are Cauchy,
since the kernel is smooth").

## Main results

* `IsPSDKernel`: positive semidefinite complex kernel (finite families, complex weights).
* `IsPSDKernel.conj_symm`: such a kernel is Hermitian.
* `exists_gram`: Moore–Aronszajn, `⟪v x, v y⟫ = K x y` in a complex Hilbert space.
* `contDiffOn_of_gram`: a Hankel Gram family with smooth kernels is smooth on `(-r, r)`.
* `exists_smoothOn_gram`: realization of a Hankel kernel, smooth on `(-r, r)`.
* `exists_smooth_gram`: the same, smooth on all of `ℝ`, Gram identity on `(-r', r')`, `r' < r`
  (the shape of the vectors of `TwoMirrorWitness`).
* `exists_diag_space`: two complex Hilbert spaces sit orthogonally in one (`WithLp 2 (E₀ × E₁)`),
  with the bounded operator `S = diag(I, -I)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.SmoothGram

open Complex ComplexConjugate Set Filter Topology Metric
open scoped ContDiff ComplexOrder _root_.InnerProductSpace

/-! ## Positive semidefinite kernels -/

/-- A complex kernel is **positive semidefinite** if every quadratic form
`∑ᵢ ∑ⱼ conj (cᵢ) cⱼ K(xᵢ, xⱼ)` over a finite family of points (repeats allowed) and complex
weights is real and nonnegative (`0 ≤ z` in `ℂ` means `z` real and `≥ 0`). -/
def IsPSDKernel {X : Type*} (K : X → X → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ), 0 ≤ ∑ i, ∑ j, conj (c i) * c j * K (x i) (x j)

variable {X : Type*} {K : X → X → ℂ}

/-- A positive semidefinite kernel is Hermitian: `conj (K x y) = K y x`. -/
theorem IsPSDKernel.conj_symm (hK : IsPSDKernel K) (x y : X) : conj (K x y) = K y x := by
  have hx := Complex.le_def.1 (hK 1 ![x] ![1])
  have hy := Complex.le_def.1 (hK 1 ![y] ![1])
  have h1 := Complex.le_def.1 (hK 2 ![x, y] ![1, 1])
  have h2 := Complex.le_def.1 (hK 2 ![x, y] ![1, I])
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_one, one_mul, mul_one, Complex.conj_I, zero_re, zero_im, add_re, add_im, mul_re, mul_im,
    I_re, I_im, neg_re, neg_im] at hx hy h1 h2
  apply Complex.ext <;> simp only [conj_re, conj_im] <;> linarith [hx.2, hy.2, h1.2, h2.2]

/-- The quadratic form of a positive semidefinite kernel over a finite set of distinct points. -/
theorem IsPSDKernel.sum_finset_nonneg (hK : IsPSDKernel K) (s : Finset X) (c : X → ℂ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * K i j := by
  classical
  let e : Fin s.card ≃ s := s.equivFin.symm
  have h := hK s.card (fun i => (e i : X)) (fun i => c (e i))
  have hin : ∀ i : X, ∑ j ∈ s, conj (c i) * c j * K i j =
      ∑ j : Fin s.card, conj (c i) * c (e j) * K i (e j) := by
    intro i
    rw [← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp e (fun j : s => conj (c i) * c j * K i j)).symm
  simp_rw [hin]
  rw [← Finset.sum_coe_sort s]
  rw [← Equiv.sum_comp e (fun i : s => ∑ j : Fin s.card, conj (c i) * c (e j) * K i (e j))]
  exact h

/-! ## Moore–Aronszajn -/

/-- **Moore–Aronszajn.** A positive semidefinite complex kernel is a Gram kernel: there are a
complex Hilbert space `E` and `v : X → E` with `⟪v x, v y⟫ = K x y`. The space is the reproducing
kernel Hilbert space `RKHS.OfKernel` of `K` (scalar kernel `K x y • id`). -/
theorem exists_gram {X : Type} {K : X → X → ℂ} (hK : IsPSDKernel K) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (v : X → E), ∀ x y, ⟪v x, v y⟫_ℂ = K x y := by
  classical
  set M : Matrix X X (ℂ →L[ℂ] ℂ) := Matrix.of fun x y => K x y • ContinuousLinearMap.id ℂ ℂ
    with hM
  have hMpsd : M.PosSemidef := by
    rw [RKHS.posSemidef_iff_re_sum_kernel']
    refine ⟨?_, fun vv => ?_⟩
    · funext x y
      apply ContinuousLinearMap.ext fun z => ?_
      rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint]
      refine ext_inner_right ℂ fun w => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [M, Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, RCLike.inner_apply, map_mul, ← hK.conj_symm x y]
      ring
    · have h := Complex.le_def.1 (hK.sum_finset_nonneg vv.support vv)
      simp only [zero_re] at h
      refine le_of_le_of_eq h.1 ?_
      have hs : (vv.sum fun x w => vv.sum fun x' w' => ⟪M x' x w, w'⟫_ℂ) =
          ∑ i ∈ vv.support, ∑ j ∈ vv.support, conj (vv i) * vv j * K i j := by
        unfold Finsupp.sum
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [M, Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          RCLike.inner_apply, map_mul, hK.conj_symm j i]
        ring
      rw [hs, RCLike.re_to_complex]
  have : Fact M.PosSemidef := ⟨hMpsd⟩
  refine ⟨RKHS.OfKernel M, inferInstance, inferInstance, inferInstance,
    fun x => RKHS.kerFun (RKHS.OfKernel M) x 1, fun x y => ?_⟩
  have h := RKHS.kernel_inner (H := RKHS.OfKernel M) y x (1 : ℂ) 1
  rw [RKHS.OfKernel.kernel_ofKernel] at h
  rw [← h]
  simp only [M, Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one, one_mul, RCLike.inner_apply, hK.conj_symm y x]

/-! ## Mixed second differences -/

/-- **Mixed second differences** of a `C^∞` function: near `s₀`,
`g(s₀+h+h') - g(s₀+h) - g(s₀+h') + g(s₀) = h h' g''(s₀) + o(|h| |h'|)`. -/
theorem second_diff_bound {g : ℝ → ℂ} {J : Set ℝ} (hJ : IsOpen J) (hg : ContDiffOn ℝ ∞ g J)
    {s₀ : ℝ} (hs : s₀ ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h h' : ℝ, |h| < δ → |h'| < δ →
      ‖g (s₀ + h + h') - g (s₀ + h) - g (s₀ + h') + g s₀ - (h * h' : ℝ) * deriv (deriv g) s₀‖
        ≤ ε * (|h| * |h'|) := by
  have hg1 : ContDiffOn ℝ ∞ (deriv g) J := ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 hg).2
  have hg2 : ContDiffOn ℝ ∞ (deriv (deriv g)) J :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 hg1).2
  have hd0 : ∀ z ∈ J, HasDerivAt g (deriv g z) z := fun z hz =>
    ((hg.differentiableOn (by simp)) z hz |>.differentiableAt (hJ.mem_nhds hz)).hasDerivAt
  have hd1 : ∀ z ∈ J, HasDerivAt (deriv g) (deriv (deriv g) z) z := fun z hz =>
    ((hg1.differentiableOn (by simp)) z hz |>.differentiableAt (hJ.mem_nhds hz)).hasDerivAt
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hJ s₀ hs
  have hcont : ContinuousAt (deriv (deriv g)) s₀ :=
    (hg2.continuousOn s₀ hs).continuousAt (hJ.mem_nhds hs)
  obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.1 hcont ε hε
  refine ⟨min δ₀ δ₁ / 2, by positivity, fun h h' hh hh' => ?_⟩
  set c := deriv (deriv g) s₀
  have hmin0 : min δ₀ δ₁ ≤ δ₀ := min_le_left _ _
  have hmin1 : min δ₀ δ₁ ≤ δ₁ := min_le_right _ _
  -- points `s₀ + u + s` with `|u|, |s| < δ` are in `J` and `g''` is `ε`-close to `c` there
  have hpt : ∀ u s : ℝ, |u| < min δ₀ δ₁ / 2 → |s| < min δ₀ δ₁ / 2 →
      s₀ + u + s ∈ J ∧ ‖deriv (deriv g) (s₀ + u + s) - c‖ ≤ ε := by
    intro u s hu hs'
    have hd : dist (s₀ + u + s) s₀ < min δ₀ δ₁ := by
      rw [Real.dist_eq]
      calc |s₀ + u + s - s₀| = |u + s| := by ring_nf
        _ ≤ |u| + |s| := abs_add_le _ _
        _ < min δ₀ δ₁ := by linarith
    refine ⟨hball (lt_of_lt_of_le hd hmin0), ?_⟩
    have := hc (lt_of_lt_of_le hd hmin1)
    rw [dist_eq_norm] at this
    exact this.le
  set δ := min δ₀ δ₁ / 2
  have hS : Convex ℝ (Ioo (-δ) δ) := convex_Ioo _ _
  have memI : ∀ {u : ℝ}, |u| < δ → u ∈ Ioo (-δ) δ := fun hu => abs_lt.1 hu
  have absI : ∀ {u : ℝ}, u ∈ Ioo (-δ) δ → |u| < δ := fun hu => abs_lt.2 hu
  -- inner step: `‖g'(s₀+h+s) - g'(s₀+s) - h c‖ ≤ ε |h|`
  have hinner : ∀ s : ℝ, |s| < δ →
      ‖deriv g (s₀ + h + s) - deriv g (s₀ + s) - (h : ℂ) * c‖ ≤ ε * |h| := by
    intro s hs'
    let Φ : ℝ → ℂ := fun u => deriv g (s₀ + u + s) - (u : ℂ) * c
    have hΦ : ∀ u ∈ Ioo (-δ) δ,
        HasDerivWithinAt Φ (deriv (deriv g) (s₀ + u + s) - c) (Ioo (-δ) δ) u := by
      intro u hu
      have h1 := hd1 _ (hpt u s (absI hu) hs').1
      have h2 : HasDerivAt (fun u : ℝ => s₀ + u + s) 1 u := by
        simpa using ((hasDerivAt_id u).const_add s₀).add_const s
      have h3 := h1.scomp u h2
      have h4 : HasDerivAt (fun u : ℝ => (u : ℂ) * c) c u := by
        simpa using ((hasDerivAt_id' u).ofReal_comp).mul_const c
      have := h3.sub h4
      simp only [one_smul] at this
      exact this.hasDerivWithinAt
    have hb : ∀ u ∈ Ioo (-δ) δ, ‖deriv (deriv g) (s₀ + u + s) - c‖ ≤ ε := fun u hu =>
      (hpt u s (absI hu) hs').2
    have h0δ : |(0:ℝ)| < δ := by rw [abs_zero]; positivity
    have := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hΦ hb (memI h0δ)
      (memI hh)
    simp only [Φ, add_zero, ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs] at this
    convert this using 2
    ring
  -- outer step
  let F : ℝ → ℂ := fun s => g (s₀ + h + s) - g (s₀ + s) - ((h * s : ℝ) : ℂ) * c
  have hF : ∀ s ∈ Ioo (-δ) δ, HasDerivWithinAt F
      (deriv g (s₀ + h + s) - deriv g (s₀ + s) - (h : ℂ) * c) (Ioo (-δ) δ) s := by
    intro s hs'
    have e1 : HasDerivAt (fun s : ℝ => s₀ + h + s) 1 s := by
      simpa using (hasDerivAt_id s).const_add (s₀ + h)
    have e2 : HasDerivAt (fun s : ℝ => s₀ + s) 1 s := by
      simpa using (hasDerivAt_id s).const_add s₀
    have k1 := (hd0 _ (hpt h s hh (absI hs')).1).scomp s e1
    have h0δ : |(0:ℝ)| < δ := by rw [abs_zero]; positivity
    have k2 := (hd0 _ (by simpa using (hpt 0 s h0δ (absI hs')).1)).scomp s e2
    have k3 : HasDerivAt (fun s : ℝ => ((h * s : ℝ) : ℂ) * c) ((h : ℂ) * c) s := by
      have := (((hasDerivAt_id' s).ofReal_comp).const_mul (h : ℂ)).mul_const c
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have := (k1.sub k2).sub k3
    simp only [one_smul] at this
    exact this.hasDerivWithinAt
  have hFb : ∀ s ∈ Ioo (-δ) δ,
      ‖deriv g (s₀ + h + s) - deriv g (s₀ + s) - (h : ℂ) * c‖ ≤ ε * |h| := fun s hs' =>
    hinner s (absI hs')
  have := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hF hFb
    (memI (show |(0:ℝ)| < δ by rw [abs_zero]; positivity)) (memI hh')
  simp only [F, add_zero, mul_zero, ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs] at this
  calc _ = ‖g (s₀ + h + h') - g (s₀ + h') - ((h * h' : ℝ) : ℂ) * c - (g (s₀ + h) - g s₀)‖ := by
          congr 1; ring
    _ ≤ ε * |h| * |h'| := this
    _ = ε * (|h| * |h'|) := by ring


/-! ## Differentiability of a Hankel Gram family -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mem_Ioo_two_mul_of {r x y : ℝ} (hx : x ∈ Ioo (-r) r) (hy : y ∈ Ioo (-r) r) :
    x + y ∈ Ioo (-2 * r) (2 * r) := by
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  constructor <;> linarith

/-- **Difference quotients are Cauchy.** If `⟪v x, v y⟫ = g(x + y)` on `(-r, r)` with `g` smooth
on `(-2r, 2r)`, then `v` is differentiable at every point of `(-r, r)`. -/
theorem exists_hasDerivAt_of_gram [CompleteSpace E] {v : ℝ → E} {g : ℝ → ℂ} {r : ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-2 * r) (2 * r)))
    (hv : ∀ x y, x ∈ Ioo (-r) r → y ∈ Ioo (-r) r → ⟪v x, v y⟫_ℂ = g (x + y))
    {t : ℝ} (ht : t ∈ Ioo (-r) r) : ∃ w, HasDerivAt v w t := by
  set c := deriv (deriv g) (t + t)
  let q : ℝ → E := fun h => ((h⁻¹ : ℝ) : ℂ) • (v (t + h) - v t)
  -- room around `t`
  obtain ⟨ht1, ht2⟩ := ht
  have hρ : 0 < min (r - t) (t + r) := lt_min (by linarith) (by linarith)
  have hroom : ∀ h : ℝ, |h| < min (r - t) (t + r) → t + h ∈ Ioo (-r) r := by
    intro h hh
    have := abs_lt.1 hh
    have h1 := min_le_left (r - t) (t + r); have h2 := min_le_right (r - t) (t + r)
    constructor <;> linarith [this.1, this.2]
  have htI : t ∈ Ioo (-r) r := ⟨ht1, ht2⟩
  -- inner products of difference quotients
  have hq : ∀ h h' : ℝ, h ≠ 0 → h' ≠ 0 → |h| < min (r - t) (t + r) →
      |h'| < min (r - t) (t + r) →
      ⟪q h, q h'⟫_ℂ - c = (((h * h')⁻¹ : ℝ) : ℂ) *
        (g (t + t + h + h') - g (t + t + h) - g (t + t + h') + g (t + t)
          - ((h * h' : ℝ) : ℂ) * c) := by
    intro h h' h0 h0' hh hh'
    have e1 := hv _ _ (hroom h hh) (hroom h' hh')
    have e2 := hv _ _ (hroom h hh) htI
    have e3 := hv _ _ htI (hroom h' hh')
    have e4 := hv _ _ htI htI
    rw [show t + h + (t + h') = t + t + h + h' by ring] at e1
    rw [show t + h + t = t + t + h by ring] at e2
    rw [show t + (t + h') = t + t + h' by ring] at e3
    simp only [q, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      e1, e2, e3, e4, Complex.conj_ofReal]
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast h0
    have hh0' : (h' : ℂ) ≠ 0 := by exact_mod_cast h0'
    push_cast
    field_simp
    ring
  -- Cauchy criterion
  have hcauchy : Cauchy (map q (𝓝[≠] 0)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := second_diff_bound isOpen_Ioo hg (mem_Ioo_two_mul_of htI htI)
      (show 0 < ε ^ 2 / 8 by positivity)
    set ρ := min δ (min (r - t) (t + r))
    have hρ' : 0 < ρ := lt_min hδ hρ
    refine ⟨q '' (ball (0 : ℝ) ρ \ {0}),
      image_mem_map (sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ hρ') _), ?_⟩
    have key : ∀ h h' : ℝ, h ∈ ball (0 : ℝ) ρ \ {0} → h' ∈ ball (0 : ℝ) ρ \ {0} →
        ‖⟪q h, q h'⟫_ℂ - c‖ ≤ ε ^ 2 / 8 := by
      rintro h h' ⟨hh, hh0⟩ ⟨hh', hh0'⟩
      rw [mem_ball, Real.dist_eq, sub_zero] at hh hh'
      have h0 : h ≠ 0 := hh0; have h0' : h' ≠ 0 := hh0'
      rw [hq h h' h0 h0' (hh.trans_le (min_le_right _ _)) (hh'.trans_le (min_le_right _ _)),
        norm_mul, norm_real, Real.norm_eq_abs, abs_inv, abs_mul]
      have hb := hδb h h' (hh.trans_le (min_le_left _ _)) (hh'.trans_le (min_le_left _ _))
      rw [show t + t + h + h' = (t + t) + h + h' by ring] at hb ⊢
      have hpos : 0 < |h| * |h'| := mul_pos (abs_pos.2 h0) (abs_pos.2 h0')
      rw [inv_mul_le_iff₀ hpos]
      linarith
    rintro _ ⟨h, hh, rfl⟩ _ ⟨h', hh', rfl⟩
    rw [dist_eq_norm]
    have hsq : ‖q h - q h'‖ ^ 2 < ε ^ 2 := by
      rw [@norm_sub_sq ℂ, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have k1 := key h h hh hh
      have k2 := key h h' hh hh'
      have k3 := key h' h' hh' hh'
      have r1 := abs_re_le_norm (⟪q h, q h⟫_ℂ - c)
      have r2 := abs_re_le_norm (⟪q h, q h'⟫_ℂ - c)
      have r3 := abs_re_le_norm (⟪q h', q h'⟫_ℂ - c)
      simp only [sub_re, RCLike.re_to_complex] at r1 r2 r3 ⊢
      rw [abs_le] at r1 r2 r3
      have : 0 < ε ^ 2 := by positivity
      nlinarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨w, hw⟩ := CompleteSpace.complete hcauchy
  refine ⟨w, hasDerivAt_iff_tendsto_slope_zero.2 ?_⟩
  refine (show Tendsto q (𝓝[≠] 0) (𝓝 w) from hw).congr' (Eventually.of_forall fun h => ?_)
  simp only [q, Complex.coe_smul]

/-- Derivative of a Gram identity in the left variable. -/
theorem inner_deriv_left_eq {f : ℝ → E} {f' e : E} {H : ℝ → ℂ} {H' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hH : HasDerivAt H H' x) (heq : ∀ᶠ s in 𝓝 x, ⟪f s, e⟫_ℂ = H s) :
    ⟪f', e⟫_ℂ = H' := by
  have h1 := hf.inner ℂ (hasDerivAt_const x e)
  simp only [inner_zero_right, zero_add] at h1
  exact h1.unique (hH.congr_of_eventuallyEq heq)

/-- Derivative of a Gram identity in the right variable. -/
theorem inner_deriv_right_eq {f : ℝ → E} {f' e : E} {H : ℝ → ℂ} {H' : ℂ} {y : ℝ}
    (hf : HasDerivAt f f' y) (hH : HasDerivAt H H' y) (heq : ∀ᶠ s in 𝓝 y, ⟪e, f s⟫_ℂ = H s) :
    ⟪e, f'⟫_ℂ = H' := by
  have h1 := (hasDerivAt_const y e).inner ℂ hf
  simp only [inner_zero_left, add_zero] at h1
  exact h1.unique (hH.congr_of_eventuallyEq heq)

/-- **The derivative family is again a Hankel Gram family**, with kernel `G''`. -/
theorem gram_deriv [CompleteSpace E] {X : Type*} {r : ℝ} {G : X → X → ℝ → ℂ} {v : X → ℝ → E}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (G a b) (Ioo (-2 * r) (2 * r)))
    (hv : ∀ a b x y, x ∈ Ioo (-r) r → y ∈ Ioo (-r) r → ⟪v a x, v b y⟫_ℂ = G a b (x + y)) :
    (∀ a x, x ∈ Ioo (-r) r → HasDerivAt (v a) (deriv (v a) x) x) ∧
    ∀ a b x y, x ∈ Ioo (-r) r → y ∈ Ioo (-r) r →
      ⟪deriv (v a) x, deriv (v b) y⟫_ℂ = deriv (deriv (G a b)) (x + y) := by
  have hdv : ∀ a x, x ∈ Ioo (-r) r → HasDerivAt (v a) (deriv (v a) x) x := by
    intro a x hx
    obtain ⟨w, hw⟩ := exists_hasDerivAt_of_gram (hG a a) (hv a a) hx
    exact hw.differentiableAt.hasDerivAt
  have hJ := (isOpen_Ioo : IsOpen (Ioo (-2 * r) (2 * r)))
  have hG1 : ∀ a b, ContDiffOn ℝ ∞ (deriv (G a b)) (Ioo (-2 * r) (2 * r)) := fun a b =>
    ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 (hG a b)).2
  have hdG : ∀ a b z, z ∈ Ioo (-2 * r) (2 * r) → HasDerivAt (G a b) (deriv (G a b) z) z :=
    fun a b z hz => (((hG a b).differentiableOn (by simp)) z hz |>.differentiableAt
      (hJ.mem_nhds hz)).hasDerivAt
  have hdG1 : ∀ a b z, z ∈ Ioo (-2 * r) (2 * r) →
      HasDerivAt (deriv (G a b)) (deriv (deriv (G a b)) z) z :=
    fun a b z hz => (((hG1 a b).differentiableOn (by simp)) z hz |>.differentiableAt
      (hJ.mem_nhds hz)).hasDerivAt
  -- first: `⟪v_a' x, v_b y⟫ = G'(x + y)`
  have hleft : ∀ a b x y, x ∈ Ioo (-r) r → y ∈ Ioo (-r) r →
      ⟪deriv (v a) x, v b y⟫_ℂ = deriv (G a b) (x + y) := by
    intro a b x y hx hy
    refine inner_deriv_left_eq (H := fun s => G a b (s + y)) (hdv a x hx)
      ((hdG a b _ (mem_Ioo_two_mul_of hx hy)).comp_add_const x y) ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    exact hv a b s y hs hy
  refine ⟨hdv, fun a b x y hx hy => ?_⟩
  refine inner_deriv_right_eq (H := fun s => deriv (G a b) (x + s)) (hdv b y hy)
    ((hdG1 a b _ (mem_Ioo_two_mul_of hx hy)).comp_const_add x y) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with s hs
  exact hleft a b x s hx hs

/-- **Smoothness of a Hankel Gram family.** If `⟪v a x, v b y⟫ = G a b (x + y)` for
`x, y ∈ (-r, r)`, with every `G a b` smooth on `(-2r, 2r)`, then every `v a` is `C^∞` on
`(-r, r)`. -/
theorem contDiffOn_of_gram [CompleteSpace E] {X : Type*} {r : ℝ} {G : X → X → ℝ → ℂ}
    {v : X → ℝ → E} (hG : ∀ a b, ContDiffOn ℝ ∞ (G a b) (Ioo (-2 * r) (2 * r)))
    (hv : ∀ a b x y, x ∈ Ioo (-r) r → y ∈ Ioo (-r) r → ⟪v a x, v b y⟫_ℂ = G a b (x + y))
    (a : X) : ContDiffOn ℝ ∞ (v a) (Ioo (-r) r) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing G v with
  | zero =>
    have hd := (gram_deriv hG hv).1 a
    exact contDiffOn_zero.2 fun x hx => (hd x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    obtain ⟨hdv, hgram⟩ := gram_deriv hG hv
    have hJ := (isOpen_Ioo : IsOpen (Ioo (-2 * r) (2 * r)))
    have hG2 : ∀ a b, ContDiffOn ℝ ∞ (deriv (deriv (G a b))) (Ioo (-2 * r) (2 * r)) :=
      fun a b => ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1
        ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 (hG a b)).2).2
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx => (hdv a x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ih (G := fun a b => deriv (deriv (G a b))) (v := fun a => deriv (v a)) hG2 hgram

/-! ## Smooth realizations -/

/-- **Smooth Gram realization on the interval.** A positive semidefinite Hankel kernel
`G a b (x + y)` on `X × (-r, r)`, with every `G a b` smooth on `(-2r, 2r)`, is the Gram kernel of
a family `v a : ℝ → E` that is `C^∞` on `(-r, r)`, all in one complex Hilbert space. -/
theorem exists_smoothOn_gram {X : Type} {r : ℝ} {G : X → X → ℝ → ℂ}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (G a b) (Ioo (-2 * r) (2 * r)))
    (hK : IsPSDKernel fun p q : X × Ioo (-r) r => G p.1 q.1 (p.2 + q.2)) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (v : X → ℝ → E), (∀ a, ContDiffOn ℝ ∞ (v a) (Ioo (-r) r)) ∧
      ∀ a b x y, x ∈ Ioo (-r) r → y ∈ Ioo (-r) r → ⟪v a x, v b y⟫_ℂ = G a b (x + y) := by
  classical
  obtain ⟨E, i1, i2, i3, u, hu⟩ := exists_gram hK
  let v : X → ℝ → E := fun a x => if hx : x ∈ Ioo (-r) r then u (a, ⟨x, hx⟩) else 0
  have hv : ∀ a b x y, x ∈ Ioo (-r) r → y ∈ Ioo (-r) r → ⟪v a x, v b y⟫_ℂ = G a b (x + y) := by
    intro a b x y hx hy
    simp only [v, hx, hy, ↓reduceDIte]
    exact hu (a, ⟨x, hx⟩) (b, ⟨y, hy⟩)
  exact ⟨E, i1, i2, i3, v, contDiffOn_of_gram hG hv, hv⟩

/-- A smooth map `ℝ → (-r, r)` that is the identity on `[-r', r']`, for `0 < r' < r`. -/
theorem exists_smooth_retract {r r' : ℝ} (hr' : 0 < r') (hr'r : r' < r) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, φ x ∈ Ioo (-r) r) ∧ ∀ x, |x| ≤ r' → φ x = x := by
  let b : ContDiffBump (0 : ℝ) := ⟨r', (r' + r) / 2, hr', by linarith⟩
  refine ⟨fun x => x * b x, contDiff_id.mul b.contDiff, fun x => ?_, fun x hx => ?_⟩
  · have hb0 := b.nonneg (x := x); have hb1 := b.le_one (x := x)
    by_cases hx : (r' + r) / 2 ≤ |x|
    · have : b x = 0 := b.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
      simp only [this, mul_zero]
      exact ⟨by linarith, by linarith⟩
    · rw [not_le] at hx
      have : |x * b x| < r := by
        rw [abs_mul, abs_of_nonneg hb0]
        calc |x| * b x ≤ |x| * 1 := mul_le_mul_of_nonneg_left hb1 (abs_nonneg x)
          _ < r := by linarith
      exact abs_lt.1 this
  · have : b x = 1 := b.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx)
    simp [this]

/-- **Smooth Gram realization (the `TwoMirrorWitness` shape).** A positive semidefinite Hankel
kernel `G a b (x + y)` on `X × (-r, r)`, with every `G a b` smooth on `(-2r, 2r)`, is realized, for
any `0 < r' < r`, by vectors `v a : ℝ → E` in one complex Hilbert space that are `C^∞` on all of
`ℝ`, with `⟪v a x, v b y⟫ = G a b (x + y)` for `|x|, |y| < r'`. -/
theorem exists_smooth_gram {X : Type} {r : ℝ} {G : X → X → ℝ → ℂ}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (G a b) (Ioo (-2 * r) (2 * r)))
    (hK : IsPSDKernel fun p q : X × Ioo (-r) r => G p.1 q.1 (p.2 + q.2))
    {r' : ℝ} (hr' : 0 < r') (hr'r : r' < r) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (v : X → ℝ → E), (∀ a, ContDiff ℝ ∞ (v a)) ∧
      ∀ a b x y, |x| < r' → |y| < r' → ⟪v a x, v b y⟫_ℂ = G a b (x + y) := by
  obtain ⟨E, i1, i2, i3, v, hvs, hv⟩ := exists_smoothOn_gram hG hK
  obtain ⟨φ, hφ, hφI, hφid⟩ := exists_smooth_retract hr' hr'r
  refine ⟨E, i1, i2, i3, fun a => v a ∘ φ, fun a => (hvs a).comp_contDiff hφ hφI,
    fun a b x y hx hy => ?_⟩
  simp only [Function.comp, hφid x hx.le, hφid y hy.le]
  exact hv a b x y (abs_lt.1 (hx.trans hr'r)) (abs_lt.1 (hy.trans hr'r))

/-! ## Two realizations in one space -/

/-- **Orthogonal sum with `diag(I, -I)`.** Two complex Hilbert spaces embed isometrically and
orthogonally (continuous linear `j₀`, `j₁`) in one complex Hilbert space `E = WithLp 2 (E₀ × E₁)`,
which carries a bounded operator `S` with `S (j₀ a) = j₀ a` and `S (j₁ b) = - j₁ b`. -/
theorem exists_diag_space (E₀ E₁ : Type) [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [CompleteSpace E₀] [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (j₀ : E₀ →L[ℂ] E) (j₁ : E₁ →L[ℂ] E) (S : E →L[ℂ] E),
      (∀ a c, ⟪j₀ a, j₀ c⟫_ℂ = ⟪a, c⟫_ℂ) ∧ (∀ b d, ⟪j₁ b, j₁ d⟫_ℂ = ⟪b, d⟫_ℂ) ∧
      (∀ a d, ⟪j₀ a, j₁ d⟫_ℂ = 0) ∧ (∀ b c, ⟪j₁ b, j₀ c⟫_ℂ = 0) ∧
      (∀ a, S (j₀ a) = j₀ a) ∧ (∀ b, S (j₁ b) = -j₁ b) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ E₀ E₁
  let j₀ : E₀ →L[ℂ] WithLp 2 (E₀ × E₁) :=
    (e.symm : E₀ × E₁ →L[ℂ] WithLp 2 (E₀ × E₁)).comp (ContinuousLinearMap.inl ℂ E₀ E₁)
  let j₁ : E₁ →L[ℂ] WithLp 2 (E₀ × E₁) :=
    (e.symm : E₀ × E₁ →L[ℂ] WithLp 2 (E₀ × E₁)).comp (ContinuousLinearMap.inr ℂ E₀ E₁)
  let S : WithLp 2 (E₀ × E₁) →L[ℂ] WithLp 2 (E₀ × E₁) :=
    (e.symm : E₀ × E₁ →L[ℂ] WithLp 2 (E₀ × E₁)).comp
      (((ContinuousLinearMap.id ℂ E₀).prodMap (-ContinuousLinearMap.id ℂ E₁)).comp
        (e : WithLp 2 (E₀ × E₁) →L[ℂ] E₀ × E₁))
  refine ⟨WithLp 2 (E₀ × E₁), inferInstance, inferInstance, inferInstance, j₀, j₁, S,
    fun a c => ?_, fun b d => ?_, fun a d => ?_, fun b c => ?_, fun a => ?_, fun b => ?_⟩
  · simp [j₀, e]
  · simp [j₁, e]
  · simp [j₀, j₁, e]
  · simp [j₀, j₁, e]
  · simp [j₀, S, e]
  · simp [j₁, S, e, ← WithLp.toLp_neg]

end MathlibExt.Analysis.InnerProductSpace.SmoothGram
