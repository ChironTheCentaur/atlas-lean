/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchKernelCoV3D

/-!
# Base-point derivatives of the launch scale and Jacobian (tensor rigidity, K2B-5 / K5c)

`NormalKernelFarDecay3D.sheet_hasFDerivAt_le` bounds the `z`-derivative of one sheet
`a / (s² J)` of `launchKernel` from three inputs: `‖∂_z a‖`, `‖∂_z s‖ ≤ C_s` and `‖∂_z J‖ ≤ C_J`.
Here `s(z) = cylS (D⁻¹ ψ(z, y))` and `J(z) = |d₀ d₁ d₂| · |det ∂_w exp(z, ψ(z, y))|`, where
`ψ` is the joint inverse of the exponential map (#1717 `exists_uniform_C2`, #1750
`exists_uniform_C3`). This file derives the `s` and `J` inputs by the chain rule.

## Main results

* `contDiff_det`: the determinant of a continuous linear endomorphism of `ℝ³` is smooth
  (it is a cubic polynomial in the matrix entries).
* `lipschitzWith_cylS`, `hasFDerivAt_cylS`: `cylS` is `1`-Lipschitz, so its derivative off the
  axis has norm at most `1`.
* `scale_hasFDerivAt_le` (`∂_z s`): if `ψ` has a derivative of norm `≤ M` at `(z, y)` and
  `s(z) ≠ 0`, then `z ↦ s(z)` has a derivative of norm `≤ ‖D⁻¹‖ · M`. So `C_s = ‖D⁻¹‖ · M`
  with the `M` of `exists_uniform_C2`.
* `exists_partial_fst_bound`: a function `C¹` at every point of a compact set has `z`-partial
  derivatives bounded uniformly on it.
* `jac_hasFDerivAt_le` (`∂_z J`): on `{(z, y) : z ∈ K, ‖y - z‖ ≤ r}`, `K` compact, if `ψ` is
  `C²` and `exp` is `C³` at `(z, ψ(z, y))` with nonzero Jacobian there, then
  `z ↦ J(z)` has a derivative of norm `≤ C_J`, one `C_J` for the whole set.
  `exists_uniform_C3` supplies these hypotheses with `r = ρ₁/8` (`ψ` is `C³` for
  `‖y - z‖ < ρ₁/4`, `‖ψ(z, y)‖ ≤ 2 ‖y - z‖ ≤ ρ₁/4 < ρ₁/2`, `expJac > 1/2`).

The amplitude input `‖∂_z a‖` is not derived here: it needs the true amplitude's factors
(the box-kernel thread's `hE`, `hDE`), see `STATUS_K5D.md`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace MathlibExt.Analysis.Scattering.NormalKernelChainRule3D

open MathlibExt.Analysis.Scattering.KernelToBox3D
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The determinant is smooth -/

theorem det_eq_matrix (A : E3 →L[ℝ] E3) : (A : E3 →ₗ[ℝ] E3).det =
    Matrix.det (Matrix.of fun i j => A (EuclideanSpace.single j 1) i) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- **The determinant of a continuous linear endomorphism of `ℝ³` is smooth.** -/
theorem contDiff_det {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun A : E3 →L[ℝ] E3 => (A : E3 →ₗ[ℝ] E3).det) := by
  simp_rw [det_eq_matrix, Matrix.det_fin_three, Matrix.of_apply]
  fun_prop

/-! ## The launch scale `s = cylS (D⁻¹ ψ)` -/

/-- `cylS v = |v₁ + i v₂|`. -/
theorem cylS_eq_norm (v : E3) : cylS v = ‖(⟨v 1, v 2⟩ : ℂ)‖ := by
  rw [cylS, Complex.norm_def, Complex.normSq_mk]; congr 1; ring

/-- **`cylS` is `1`-Lipschitz.** -/
theorem lipschitzWith_cylS : LipschitzWith 1 cylS := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, cylS_eq_norm, cylS_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have hsub : (⟨v 1, v 2⟩ : ℂ) - ⟨w 1, w 2⟩ = ⟨(v - w) 1, (v - w) 2⟩ := by
    apply Complex.ext <;> simp
  rw [hsub, ← cylS_eq_norm, cylS, dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ((v - w) 0)]

/-- **`cylS` is differentiable off the axis, with derivative of norm `≤ 1`.** -/
theorem hasFDerivAt_cylS {v : E3} (hv : cylS v ≠ 0) :
    HasFDerivAt cylS (fderiv ℝ cylS v) v ∧ ‖fderiv ℝ cylS v‖ ≤ 1 := by
  refine ⟨DifferentiableAt.hasFDerivAt ?_, ?_⟩
  · have h0 : v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by
      intro h; apply hv; simp [cylS, h]
    unfold cylS
    exact (by fun_prop : DifferentiableAt ℝ (fun v : E3 => v 1 ^ 2 + v 2 ^ 2) v).sqrt h0
  · simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := v) lipschitzWith_cylS

/-- The frame inverse `D⁻¹` as a continuous linear map. -/
def dinvCLM (d : Fin 3 → ℝ) : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap (diagLin (dinv d))

/-- **K5c input `∂_z s`.** If the joint inverse `ψ` has a derivative `ψ'` with `‖ψ'‖ ≤ M` at
`(z, y)` and the launch scale `s(z) = cylS (D⁻¹ ψ(z, y))` is nonzero, then `z ↦ s(z)` has a
derivative of norm at most `‖D⁻¹‖ · M`. -/
theorem scale_hasFDerivAt_le {d : Fin 3 → ℝ} {ψ : E3 × E3 → E3} {ψ' : E3 × E3 →L[ℝ] E3}
    {z y : E3} {M : ℝ} (hψ : HasFDerivAt ψ ψ' (z, y)) (hM : ‖ψ'‖ ≤ M)
    (hs : cylS (diagLin (dinv d) (ψ (z, y))) ≠ 0) :
    ∃ s' : E3 →L[ℝ] ℝ, HasFDerivAt (fun w => cylS (diagLin (dinv d) (ψ (w, y)))) s' z ∧
      ‖s'‖ ≤ ‖dinvCLM d‖ * M := by
  obtain ⟨hc, hcn⟩ := hasFDerivAt_cylS hs
  have hD : HasFDerivAt (fun w => dinvCLM d (ψ (w, y)))
      ((dinvCLM d).comp (ψ'.comp (ContinuousLinearMap.inl ℝ E3 E3))) z :=
    (dinvCLM d).hasFDerivAt.comp z (hψ.comp z (hasFDerivAt_prodMk_left z y))
  refine ⟨(fderiv ℝ cylS (diagLin (dinv d) (ψ (z, y)))).comp ((dinvCLM d).comp (ψ'.comp
    (ContinuousLinearMap.inl ℝ E3 E3))), ?_, ?_⟩
  · exact hc.comp z hD
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  calc _ ≤ ‖fderiv ℝ cylS (diagLin (dinv d) (ψ (z, y)))‖ *
        (‖dinvCLM d‖ * (‖ψ'‖ * ‖ContinuousLinearMap.inl ℝ E3 E3‖)) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖dinvCLM d‖ * (M * 1)) := by
        gcongr
        exact ContinuousLinearMap.norm_inl_le_one ℝ E3 E3
    _ = ‖dinvCLM d‖ * M := by ring

/-! ## A uniform bound on `z`-partials over a compact set -/

/-- **Uniform `z`-partial bound.** A function `C¹` at every point of a compact set `Kc` has a
`z`-partial derivative at every point of `Kc`, all of norm `≤ C` for one `C ≥ 0`. -/
theorem exists_partial_fst_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 × E3 → F} {Kc : Set (E3 × E3)} (hK : IsCompact Kc)
    (hf : ∀ p ∈ Kc, ContDiffAt ℝ 1 f p) :
    ∃ C ≥ 0, ∀ p ∈ Kc, ∃ f' : E3 →L[ℝ] F, HasFDerivAt (fun w => f (w, p.2)) f' p.1 ∧
      ‖f'‖ ≤ C := by
  have hcont : ContinuousOn (fderiv ℝ f) Kc := fun p hp =>
    ((hf p hp).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun p hp => ?_⟩
  have hd : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2) :=
    ((hf p hp).differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨(fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E3 E3),
    hd.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2), ?_⟩
  calc _ ≤ ‖fderiv ℝ f p‖ * ‖ContinuousLinearMap.inl ℝ E3 E3‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max C 0 * 1 := by
        gcongr
        · exact (hC p hp).trans (le_max_left _ _)
        · exact ContinuousLinearMap.norm_inl_le_one ℝ E3 E3
    _ = max C 0 := mul_one _

/-- The set `{(z, y) : z ∈ K, ‖y - z‖ ≤ r}` is compact for compact `K`. -/
theorem isCompact_nbhdSet {K : Set E3} (hK : IsCompact K) (r : ℝ) :
    IsCompact {p : E3 × E3 | p.1 ∈ K ∧ p.2 ∈ closedBall p.1 r} := by
  have h : {p : E3 × E3 | p.1 ∈ K ∧ p.2 ∈ closedBall p.1 r} =
      (fun q : E3 × E3 => (q.1, q.1 + q.2)) '' (K ×ˢ closedBall 0 r) := by
    ext ⟨z, y⟩
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_closedBall, dist_zero_right, Prod.mk.injEq,
      Prod.exists]
    constructor
    · rintro ⟨hz, hy⟩
      exact ⟨z, y - z, ⟨hz, by rwa [← dist_eq_norm]⟩, rfl, by abel⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
      exact ⟨ha, by rwa [dist_eq_norm, add_sub_cancel_left]⟩
  rw [h]
  exact (hK.prod (isCompact_closedBall 0 r)).image (by fun_prop)

/-! ## The launch Jacobian `J = |d₀ d₁ d₂| · |det ∂_w exp(z, ψ(z, y))|` -/

/-- The launch Jacobian factor at `p = (z, y)`, for an exponential map `E` and its inverse `ψ`. -/
def launchJac (d : Fin 3 → ℝ) (E : E3 × E3 → E3) (ψ : E3 × E3 → E3) (p : E3 × E3) : ℝ :=
  |d 0 * d 1 * d 2| * |(fderiv ℝ (fun w => E (p.1, w)) (ψ p)).det|

/-- The `w`-partial of a jointly differentiable map is the full derivative composed with `inr`. -/
theorem fderiv_partial_snd {E : E3 × E3 → E3} {a b : E3} (h : DifferentiableAt ℝ E (a, b)) :
    fderiv ℝ (fun w => E (a, w)) b = (fderiv ℝ E (a, b)).comp (ContinuousLinearMap.inr ℝ E3 E3) :=
  (h.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).fderiv

/-- **The launch Jacobian is `C¹` (indeed `C²`)** at `p` when `ψ` is `C²` at `p`, `E` is `C³` at
`(z, ψ p)` and the Jacobian `det ∂_w E` is nonzero there. -/
theorem contDiffAt_launchJac {d : Fin 3 → ℝ} {E ψ : E3 × E3 → E3} {p : E3 × E3}
    (hψ : ContDiffAt ℝ 2 ψ p) (hE : ContDiffAt ℝ 3 E (p.1, ψ p))
    (hJ : (fderiv ℝ (fun w => E (p.1, w)) (ψ p)).det ≠ 0) :
    ContDiffAt ℝ 1 (launchJac d E ψ) p := by
  set G : E3 × E3 → E3 →L[ℝ] E3 :=
    fun q => (fderiv ℝ E (q.1, ψ q)).comp (ContinuousLinearMap.inr ℝ E3 E3) with hG
  have hpair : ContDiffAt ℝ 2 (fun q : E3 × E3 => (q.1, ψ q)) p := contDiffAt_fst.prodMk hψ
  have hdE : ContDiffAt ℝ 2 (fderiv ℝ E) (p.1, ψ p) := hE.fderiv_right (by norm_num)
  have hGc : ContDiffAt ℝ 2 G p :=
    (hdE.comp p hpair).clm_comp contDiffAt_const
  -- `G` agrees with the `w`-partial near `p`
  have hev : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun w => E (q.1, w)) (ψ q) = G q := by
    have hdiff : ∀ᶠ r in 𝓝 (p.1, ψ p), DifferentiableAt ℝ E r :=
      (hE.eventually (by simp)).mono fun r hr => hr.differentiableAt (by norm_num)
    have htend : Tendsto (fun q : E3 × E3 => (q.1, ψ q)) (𝓝 p) (𝓝 (p.1, ψ p)) :=
      hpair.continuousAt.tendsto
    exact (htend.eventually hdiff).mono fun q hq => fderiv_partial_snd hq
  have hdet : ContDiffAt ℝ 2 (fun q => (G q : E3 →ₗ[ℝ] E3).det) p :=
    contDiff_det.contDiffAt.comp p hGc
  have hGp : (G p : E3 →ₗ[ℝ] E3).det ≠ 0 := by rwa [← hev.self_of_nhds]
  have habs : ContDiffAt ℝ 2 (fun q => |(G q : E3 →ₗ[ℝ] E3).det|) p :=
    ContDiffAt.comp (g := fun t : ℝ => |t|) p (contDiffAt_abs hGp) hdet
  have hmain : ContDiffAt ℝ 2 (fun q => |d 0 * d 1 * d 2| * |(G q : E3 →ₗ[ℝ] E3).det|) p :=
    contDiffAt_const.mul habs
  refine (hmain.congr_of_eventuallyEq ?_).of_le (by norm_num)
  filter_upwards [hev] with q hq
  simp only [launchJac, hq]

/-- **K5c input `∂_z J`, uniformly.** On `{(z, y) : z ∈ K, ‖y - z‖ ≤ r}`, `K` compact, if `ψ` is
`C²` at each point, `E` is `C³` at `(z, ψ(z, y))` and `det ∂_w E(z, ψ(z, y)) ≠ 0`, there is one
`C_J ≥ 0` such that `z ↦ J(z, y)` has a derivative of norm `≤ C_J` at every point of the set. -/
theorem jac_hasFDerivAt_le {d : Fin 3 → ℝ} {E ψ : E3 × E3 → E3} {K : Set E3} (hK : IsCompact K)
    {r : ℝ}
    (hψ : ∀ p : E3 × E3, p.1 ∈ K → p.2 ∈ closedBall p.1 r → ContDiffAt ℝ 2 ψ p)
    (hE : ∀ p : E3 × E3, p.1 ∈ K → p.2 ∈ closedBall p.1 r → ContDiffAt ℝ 3 E (p.1, ψ p))
    (hJ : ∀ p : E3 × E3, p.1 ∈ K → p.2 ∈ closedBall p.1 r →
      (fderiv ℝ (fun w => E (p.1, w)) (ψ p)).det ≠ 0) :
    ∃ CJ ≥ 0, ∀ z ∈ K, ∀ y ∈ closedBall z r, ∃ J' : E3 →L[ℝ] ℝ,
      HasFDerivAt (fun w => launchJac d E ψ (w, y)) J' z ∧ ‖J'‖ ≤ CJ := by
  obtain ⟨C, hC0, hC⟩ := exists_partial_fst_bound (f := launchJac d E ψ)
    (isCompact_nbhdSet hK r) fun p hp => contDiffAt_launchJac (hψ p hp.1 hp.2) (hE p hp.1 hp.2)
      (hJ p hp.1 hp.2)
  exact ⟨C, hC0, fun z hz y hy => hC (z, y) ⟨hz, hy⟩⟩

/-- **`∂_z J` in the shape `exists_uniform_C3` supplies** (`r = ρ₁/8`): `ψ` is `C³` for
`‖y - z‖ < ρ₁/4`, `‖ψ(z, y)‖ ≤ 2 ‖y - z‖`, `exp` is `C³` on `U × B(0, ρ₁/2)` with Jacobian
`> 1/2` there. -/
theorem jac_hasFDerivAt_le_of_C3 {d : Fin 3 → ℝ} {E ψ : E3 × E3 → E3} {K U : Set E3}
    (hK : IsCompact K) (hKU : K ⊆ U) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hψ3 : ∀ p : E3 × E3, p.1 ∈ U → p.2 ∈ ball p.1 (ρ₁ / 4) → ContDiffAt ℝ 3 ψ p)
    (hψn : ∀ p : E3 × E3, p.1 ∈ U → p.2 ∈ ball p.1 ρ₁ → ‖ψ p‖ ≤ 2 * ‖p.2 - p.1‖)
    (hE3 : ∀ z ∈ U, ∀ w ∈ ball (0 : E3) (ρ₁ / 2), ContDiffAt ℝ 3 E (z, w))
    (hJac : ∀ z ∈ U, ∀ w ∈ ball (0 : E3) (ρ₁ / 2),
      1 / 2 < (fderiv ℝ (fun w => E (z, w)) w).det) :
    ∃ CJ ≥ 0, ∀ z ∈ K, ∀ y ∈ closedBall z (ρ₁ / 8), ∃ J' : E3 →L[ℝ] ℝ,
      HasFDerivAt (fun w => launchJac d E ψ (w, y)) J' z ∧ ‖J'‖ ≤ CJ := by
  have hin : ∀ p : E3 × E3, p.1 ∈ K → p.2 ∈ closedBall p.1 (ρ₁ / 8) →
      ψ p ∈ ball (0 : E3) (ρ₁ / 2) := by
    intro p hp1 hp2
    rw [mem_closedBall, dist_eq_norm] at hp2
    have hb : p.2 ∈ ball p.1 ρ₁ := by
      rw [mem_ball, dist_eq_norm]; linarith
    rw [mem_ball, dist_zero_right]
    have := hψn p (hKU hp1) hb
    linarith
  have hb4 : ∀ p : E3 × E3, p.2 ∈ closedBall p.1 (ρ₁ / 8) → p.2 ∈ ball p.1 (ρ₁ / 4) := by
    intro p hp
    rw [mem_closedBall] at hp; rw [mem_ball]; linarith
  refine jac_hasFDerivAt_le hK (fun p hp1 hp2 => (hψ3 p (hKU hp1) (hb4 p hp2)).of_le
    (by norm_num)) (fun p hp1 hp2 => hE3 p.1 (hKU hp1) _ (hin p hp1 hp2)) fun p hp1 hp2 => ?_
  have := hJac p.1 (hKU hp1) _ (hin p hp1 hp2)
  intro h; rw [h] at this; norm_num at this

end MathlibExt.Analysis.Scattering.NormalKernelChainRule3D
