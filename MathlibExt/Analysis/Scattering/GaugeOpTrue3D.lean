/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeOpLocal3D
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# The true gauge operator and the assembled 4e-op inequality (tensor rigidity rung 4e-op)

Rung 4e-op asks for `‖φ_j A_G^true u - A_{G,j}(φ_j u)‖_{H¹} ≤ (C/R + C x_j R) ‖u‖_{L²}` with
`A_G = d ⟨D⟩⁻³ δ`. `GaugeOpLocal3D` (4e-op-F) proved the commutator `[φ, A_G]` in `H¹`. This file
defines `A_G^true` on `L²` and proves the whole inequality, including the OUTER freezing.

## Regularity: one derivative of the coefficients is enough

`δ^true` is written in divergence form, `δ^true u = Σ_k ∂_k (β_k u) + β_0 u`, and `d^true` in
non-divergence form, `d^true w = Σ_m α_m ∂_m w + α_0 w` (for `d^true = (δ^true)*`,
`α_m = -β_mᵀ`, `α_0 = β_0ᵀ`). Then `⟨D⟩⁻³ δ^true u = Σ_o 𝓕⁻¹ (2πiν)^o ⟨ζ⟩⁻³ 𝓕 (β_o u)` uses no
derivative of `u` or of `β`, and the `H¹` bound of `d^true(⟨D⟩⁻³ δ^true u)` uses only `α`
bounded with bounded gradient (`weak_mul_le`, the product rule tested on Schwartz functions).
No `C²` hypothesis appears anywhere; `α` need not even be `C¹` (differentiable with bounded
derivative suffices), and `β` only bounded and measurable.

## Main results

* `weak_mul_le`: `|⟨∂_m ψ, c h⟩| ≤ (K₀ ‖∂_m h‖ + K₁ ‖h‖) ‖ψ‖` for `|c| ≤ K₀`, `‖∇c‖ ≤ K₁`.
* `trueOp` (`A^true` on `L²`) and `h1_trueOp_le`: its `H¹` norm, for `F ≥ 1`.
* `trueOp_frozen`: with the frozen coefficients `alphaF`, `betaF` of `d_F`, `d_F*`, `trueOp`
  is exactly 4e-op-K's kernel operator `gaugeOp` (checked through the Fourier symbol).
* `h1_locErr_le` (**4e-op**): `φ A^true u - A_G(φ u) = [φ, A_G] u + φ (outer deviation) +
  φ α_F (inner deviation)`, each bounded in `H¹`; one inequality with explicit constants.

## Scope, stated openly

* The inner deviation `g = β - β_F` is bounded GLOBALLY by `δ` (`⟨D⟩⁻³` is non-local). For a box
  this means the coefficients are first cut off to the neighbourhood of the box (the standard
  `β_F + χ_j (β - β_F)` form); the difference to the uncut operator is an off-diagonal term,
  owed to 4f together with the sum over boxes.
* The outer deviation enters through `φ a` only, so it is local: `K₀ ≲ x_j R` on `supp φ`, and
  `K₁ ≲ G sup|a| + M sup|∇a|`, which enters divided by `F`.
* `F ≥ 1` (the semiclassical parameter is large in the application).

No mathematical novelty is claimed. The route follows Stefanov–Uhlmann–Vasy, *Inverting the local
geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugeOpTrue3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.GaugeOpLocal3D
open MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D (dEnt dC dL dEnt_affine gaugeQP_eval
  scatGaugeOpSym_eq gaugeKerMat frozenKernel_gaugeKerMat integrable_gaugeKer fourier_gaugeKerMat)
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (jw jw_pos F_le_jw continuous_jw
  jw_sq jw_eq)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (fourier_toLp_ae_eq)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (mulOp mulOp_ae wSq WInt halfWeight
  measurable_halfWeight)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (CutOff h1Const)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)
open Set MeasureTheory Real Filter FourierTransform LineDeriv
open scoped ComplexInnerProductSpace ComplexConjugate SchwartzMap

local notation "L2" => Lp (α := E3) ℂ 2 (volume : Measure E3)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## Multiplication by bounded functions -/

/-- `f` is a.e.-strongly measurable and bounded. -/
def IsBdd (f : E3 → ℂ) : Prop := AEStronglyMeasurable f ∧ ∃ K, ∀ x, ‖f x‖ ≤ K

open Classical in
/-- Multiplication by `f` on `L²` (zero if `f` is not bounded and measurable). -/
def mulF (f : E3 → ℂ) : L2 →L[ℂ] L2 :=
  if h : IsBdd f then cmulOp h.1 (Classical.choose_spec h.2) else 0

theorem mulF_ae {f : E3 → ℂ} (h : IsBdd f) (u : L2) :
    (mulF f u : E3 → ℂ) =ᵐ[volume] fun x => f x * u x := by
  rw [mulF, dite_eq_left_of_eq_true (eq_true h)]; exact cmulOp_ae _ _ _

theorem norm_mulF_le {f : E3 → ℂ} {K : ℝ} (hm : AEStronglyMeasurable f) (hb : ∀ x, ‖f x‖ ≤ K)
    (u : L2) : ‖mulF f u‖ ≤ K * ‖u‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [mulF_ae ⟨hm, K, hb⟩ u] with x hx
    rw [hx, norm_mul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

/-- Moving a multiplier across the `L²` inner product. -/
theorem inner_mulF {f g : E3 → ℂ} (h : IsBdd f) (hc : IsBdd g) (hg : ∀ x, g x = conj (f x))
    (a b : L2) : ⟪a, mulF f b⟫ = ⟪mulF g a, b⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulF_ae h b, mulF_ae hc a] with x h1 h2
  simp only [inner, h1, h2, hg, star_mul', Complex.star_def, Complex.conj_conj]
  ring

/-! ## Fourier multipliers `Π (2πi ν_k) / ⟨ζ⟩³` -/

/-- `Π_{k ∈ K} (2πi ν_k) / jw(ν)³`. -/
def msym (F : ℝ) (K : List (Fin 3)) (ν : E3) : ℂ :=
  (K.map fun k => 2 * π * Complex.I * ((ν k : ℝ) : ℂ)).prod * (((jw F ν ^ 3)⁻¹ : ℝ) : ℂ)

theorem msym_cons (F : ℝ) (m : Fin 3) (K : List (Fin 3)) (ν : E3) :
    msym F (m :: K) ν = 2 * π * Complex.I * ((ν m : ℝ) : ℂ) * msym F K ν := by
  simp only [msym, List.map_cons, List.prod_cons]; ring

theorem continuous_msym {F : ℝ} (hF : 0 < F) (K : List (Fin 3)) : Continuous (msym F K) := by
  unfold msym
  refine Continuous.mul ?_ ?_
  · exact continuous_list_prod K fun k _ => by fun_prop
  · refine Complex.continuous_ofReal.comp ?_
    exact ((continuous_jw F).pow 3).inv₀ fun ν => (pow_pos (jw_pos hF ν) 3).ne'

theorem coord_le_jw {F : ℝ} (ν : E3) (k : Fin 3) :
    ‖2 * π * Complex.I * ((ν k : ℝ) : ℂ)‖ ≤ jw F ν := by
  have hk : |ν k| ≤ ‖ν‖ := by
    have := PiLp.norm_apply_le (p := 2) ν k
    simpa [Real.norm_eq_abs] using this
  have h2 : (2 * π * ‖ν‖) ^ 2 ≤ jw F ν ^ 2 := by rw [jw_sq]; nlinarith [sq_nonneg F]
  have h3 : 2 * π * ‖ν‖ ≤ jw F ν :=
    abs_le_of_sq_le_sq' h2 (Real.sqrt_nonneg _) |>.2
  simp only [norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pi_pos, mul_one]
  nlinarith [pi_pos]

theorem norm_prod_le {F : ℝ} (ν : E3) (K : List (Fin 3)) :
    ‖(K.map fun k => 2 * π * Complex.I * ((ν k : ℝ) : ℂ)).prod‖ ≤ jw F ν ^ K.length := by
  induction K with
  | nil => simp
  | cons m K ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ, mul_comm (_ ^ _)]
    exact mul_le_mul (coord_le_jw ν m) ih (norm_nonneg _) (Real.sqrt_nonneg _)

theorem norm_msym_le {F : ℝ} (hF : 1 ≤ F) {K : List (Fin 3)} {n : ℕ} (hK : K.length + n ≤ 3)
    (ν : E3) : ‖msym F K ν‖ ≤ (1 / F) ^ n := by
  have hj : F ≤ jw F ν := F_le_jw (by linarith) ν
  have hj1 : 1 ≤ jw F ν := hF.trans hj
  have hjp : 0 < jw F ν := by linarith
  rw [msym, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc ‖(K.map fun k => 2 * π * Complex.I * ((ν k : ℝ) : ℂ)).prod‖ * (jw F ν ^ 3)⁻¹
      ≤ jw F ν ^ K.length * (jw F ν ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right (norm_prod_le ν K) (by positivity)
    _ ≤ jw F ν ^ (3 - n) * (jw F ν ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj1 (by omega)) (by positivity)
    _ = (1 / jw F ν) ^ n := by
        have e : jw F ν ^ 3 = jw F ν ^ (3 - n) * jw F ν ^ n := by
          rw [← pow_add, show 3 - n + n = 3 by omega]
        rw [e, one_div_pow]
        field_simp
    _ ≤ (1 / F) ^ n := by
        gcongr

/-- The Fourier multiplier `msym F K` on `L²`. -/
def pOp (F : ℝ) (K : List (Fin 3)) : L2 →L[ℂ] L2 :=
  (((𝓕₂).symm.toContinuousLinearEquiv : L2 ≃L[ℂ] L2) : L2 →L[ℂ] L2).comp
    ((mulF (msym F K)).comp (((𝓕₂).toContinuousLinearEquiv : L2 ≃L[ℂ] L2) : L2 →L[ℂ] L2))

theorem pOp_apply (F : ℝ) (K : List (Fin 3)) (v : L2) :
    pOp F K v = (𝓕₂).symm (mulF (msym F K) (𝓕₂ v)) := rfl

theorem isBdd_msym {F : ℝ} (hF : 1 ≤ F) {K : List (Fin 3)} (hK : K.length ≤ 3) :
    IsBdd (msym F K) :=
  ⟨(continuous_msym (by linarith) K).aestronglyMeasurable, 1, fun ν => by
    simpa using norm_msym_le hF (n := 0) (by omega) ν⟩

theorem fourier_pOp_ae {F : ℝ} (hF : 1 ≤ F) {K : List (Fin 3)} (hK : K.length ≤ 3) (v : L2) :
    (𝓕₂ (pOp F K v) : E3 → ℂ) =ᵐ[volume] fun ν => msym F K ν * (𝓕₂ v : E3 → ℂ) ν := by
  rw [pOp_apply, LinearIsometryEquiv.apply_symm_apply]; exact mulF_ae (isBdd_msym hF hK) _

/-- Prepending `m` to `K` is the derivative `∂_m` on the Fourier side. -/
theorem fourier_pOp_cons {F : ℝ} (hF : 1 ≤ F) (m : Fin 3) {K : List (Fin 3)}
    (hK : K.length + 1 ≤ 3) (v : L2) :
    (𝓕₂ (pOp F (m :: K) v) : E3 → ℂ) =ᵐ[volume]
      fun ν => 2 * π * Complex.I * ((ν m : ℝ) : ℂ) * (𝓕₂ (pOp F K v) : E3 → ℂ) ν := by
  filter_upwards [fourier_pOp_ae hF (K := m :: K) (by simpa using hK) v,
    fourier_pOp_ae hF (K := K) (by omega) v] with ν h1 h2
  rw [h1, h2, msym_cons, mul_assoc]

theorem norm_pOp_le {F : ℝ} (hF : 1 ≤ F) {K : List (Fin 3)} {n : ℕ} (hK : K.length + n ≤ 3)
    (v : L2) : ‖pOp F K v‖ ≤ (1 / F) ^ n * ‖v‖ := by
  rw [pOp_apply, LinearIsometryEquiv.norm_map]
  have := norm_mulF_le (continuous_msym (by linarith) K).aestronglyMeasurable
    (norm_msym_le hF hK) (𝓕₂ v)
  rwa [LinearIsometryEquiv.norm_map] at this

/-! ## Weak derivatives of products with `C¹` coefficients -/

/-- If `𝓕 H = 2πi ν_m 𝓕 h`, then `⟨∂_m f, h⟩ = -⟨f, H⟩` for `f ∈ L¹ ∩ L²` differentiable with
`∇f ∈ L¹` and `∂_m f ∈ L²` (no Schwartz decay needed). -/
theorem inner_toLp_deriv {f : E3 → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2 volume)
    (hd : Differentiable ℝ f) (hd1 : Integrable (fderiv ℝ f)) (m : Fin 3)
    (hg2 : MemLp (fun x => fderiv ℝ f x (ej m)) 2 volume) {h H : L2}
    (hH : (𝓕₂ H : E3 → ℂ) =ᵐ[volume]
      fun ν => 2 * π * Complex.I * ((ν m : ℝ) : ℂ) * (𝓕₂ h : E3 → ℂ) ν) :
    ⟪hg2.toLp _, h⟫ = -⟪hf2.toLp f, H⟫ := by
  have hg1 : Integrable fun x => fderiv ℝ f x (ej m) := hd1.apply_continuousLinearMap (ej m)
  have hFg : ∀ ν, 𝓕 (fun x => fderiv ℝ f x (ej m)) ν =
      2 * π * Complex.I * ((ν m : ℝ) : ℂ) * 𝓕 f ν := by
    intro ν
    rw [← Real.fourier_continuousLinearMap_apply hd1, Real.fourier_fderiv hf1 hd hd1]
    have hi : (innerSL ℝ ν) (ej m) = ν m := by
      rw [innerSL_apply_apply]; simp [ej, EuclideanSpace.inner_single_right]
    simp [VectorFourier.fourierSMulRight_apply, hi]
    ring
  rw [← (𝓕₂).inner_map_map (hg2.toLp _) h, ← (𝓕₂).inner_map_map (hf2.toLp f) H,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  have e1 : ((𝓕₂ (hg2.toLp _) : L2) : E3 → ℂ) =ᵐ[volume] 𝓕 (fun x => fderiv ℝ f x (ej m)) :=
    fourier_toLp_ae_eq hg1 hg2
  have e2 : ((𝓕₂ (hf2.toLp f) : L2) : E3 → ℂ) =ᵐ[volume] 𝓕 f := fourier_toLp_ae_eq hf1 hf2
  filter_upwards [e1, e2, hH] with ν h1 h2 h3
  simp only [inner, h1, h2, h3, hFg, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

theorem comb_le {N X Y a b c e K K' p : ℝ} (hN : N ≤ X + Y) (h1 : X ≤ a * b) (h2 : Y ≤ c * e)
    (h3 : a ≤ K * p) (h4 : c ≤ K' * p) (hb : 0 ≤ b) (he : 0 ≤ e) :
    N ≤ (K * b + K' * e) * p := by
  nlinarith [mul_le_mul_of_nonneg_right h3 hb, mul_le_mul_of_nonneg_right h4 he]

/-- The test function `c̄ ψ` in the weak identity: `⟨c̄ ∂_m ψ + (∂_m c̄) ψ, h⟩ = -⟨c̄ ψ, H⟩`. -/
theorem inner_conj_mul_deriv {c : E3 → ℂ} {K₀ K₁ : ℝ} (hc : Differentiable ℝ c)
    (hc0 : ∀ x, ‖c x‖ ≤ K₀) (hc1 : ∀ x, ‖fderiv ℝ c x‖ ≤ K₁) {h H : L2} (m : Fin 3)
    (hH : (𝓕₂ H : E3 → ℂ) =ᵐ[volume]
      fun ν => 2 * π * Complex.I * ((ν m : ℝ) : ℂ) * (𝓕₂ h : E3 → ℂ) ν)
    (ψ : 𝓢(E3, ℂ)) {cc d : E3 → ℂ} (hcc : cc = fun x => conj (c x))
    (hdd : d = fun x => conj (fderiv ℝ c x (ej m))) :
    ⟪mulF cc ((∂_{ej m} ψ).toLp 2) + mulF d (ψ.toLp 2), h⟫ = -⟪mulF cc (ψ.toLp 2), H⟫ := by
  have hcd : Differentiable ℝ c := hc
  have hccc : Continuous cc := by rw [hcc]; exact Complex.continuous_conj.comp hcd.continuous
  have hdc : AEStronglyMeasurable d := by
    rw [hdd]
    exact (Complex.continuous_conj.measurable.comp
      (measurable_fderiv_apply_const ℝ c (ej m))).aestronglyMeasurable
  have hcc0 : ∀ x, ‖cc x‖ ≤ K₀ := fun x => by rw [hcc, RCLike.norm_conj]; exact hc0 x
  have hd0 : ∀ x, ‖d x‖ ≤ K₁ := fun x => by
    rw [hdd, RCLike.norm_conj]
    refine ((fderiv ℝ c x).le_opNorm _).trans ?_
    rw [ej, PiLp.norm_single, norm_one, mul_one]; exact hc1 x
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans (hc0 0)
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hc1 0)
  have bc : IsBdd c := ⟨hcd.continuous.aestronglyMeasurable, K₀, hc0⟩
  have bcc : IsBdd cc := ⟨hccc.aestronglyMeasurable, K₀, hcc0⟩
  have bd : IsBdd d := ⟨hdc, K₁, hd0⟩
  -- the test function `f = c̄ ψ` and its derivative
  obtain ⟨f, hf⟩ : ∃ f : E3 → ℂ, f = fun x => cc x * ψ x := ⟨_, rfl⟩
  have hccd : ∀ x, HasFDerivAt cc
      ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ c x)) x := fun x => by
    rw [hcc]; exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp x
      (hcd x).hasFDerivAt
  have hfd : ∀ x, HasFDerivAt f (cc x • fderiv ℝ ψ x +
      ψ x • (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ c x)) x :=
    fun x => by rw [hf]; exact (hccd x).mul (ψ.differentiableAt.hasFDerivAt)
  have hdiff : Differentiable ℝ f := fun x => (hfd x).differentiableAt
  have hfder : ∀ x, fderiv ℝ f x = cc x • fderiv ℝ ψ x +
      ψ x • (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ c x) :=
    fun x => (hfd x).fderiv
  have hfderc : AEStronglyMeasurable (fderiv ℝ f) :=
    (measurable_fderiv ℝ f).aestronglyMeasurable
  have hψd : ∀ x, fderiv ℝ (ψ : E3 → ℂ) x (ej m) = (∂_{ej m} ψ) x := fun x =>
    (SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _).symm
  have hgx : ∀ x, fderiv ℝ f x (ej m) = cc x * (∂_{ej m} ψ) x + d x * ψ x := by
    intro x
    rw [hfder, hdd, ← hψd]
    simp
    ring
  have hfx : ∀ x, f x = cc x * ψ x := fun x => by rw [hf]
  -- `L²` forms
  obtain ⟨L, hL⟩ : ∃ L : L2, L = mulF cc ((∂_{ej m} ψ).toLp 2) + mulF d (ψ.toLp 2) := ⟨_, rfl⟩
  have hgae : (fun x => fderiv ℝ f x (ej m)) =ᵐ[volume] (L : E3 → ℂ) := by
    rw [hL]
    filter_upwards [Lp.coeFn_add (mulF cc ((∂_{ej m} ψ).toLp 2)) (mulF d (ψ.toLp 2)),
      mulF_ae bcc ((∂_{ej m} ψ).toLp 2), mulF_ae bd (ψ.toLp 2),
      (∂_{ej m} ψ).coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, h4, h5, hgx]
  have hg2 : MemLp (fun x => fderiv ℝ f x (ej m)) 2 volume := MemLp.ae_eq hgae.symm (Lp.memLp L)
  have hgL : hg2.toLp _ = L := Lp.ext (hg2.coeFn_toLp.trans hgae)
  have hfae : f =ᵐ[volume] (mulF cc (ψ.toLp 2) : E3 → ℂ) := by
    filter_upwards [mulF_ae bcc (ψ.toLp 2), ψ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2, hfx]
  have hf2 : MemLp f 2 volume := MemLp.ae_eq hfae.symm (Lp.memLp _)
  have hfL : hf2.toLp f = mulF cc (ψ.toLp 2) := Lp.ext (hf2.coeFn_toLp.trans hfae)
  have hf1 : Integrable f := by
    have hfm : AEStronglyMeasurable f := by
      rw [hf]; exact (hccc.mul ψ.continuous).aestronglyMeasurable
    refine (ψ.integrable.norm.const_mul K₀).mono' hfm
      (Eventually.of_forall fun x => ?_)
    rw [hfx, norm_mul]; exact mul_le_mul_of_nonneg_right (hcc0 x) (norm_nonneg _)
  have hd1 : Integrable (fderiv ℝ f) := by
    have hψi : Integrable (fderiv ℝ (ψ : E3 → ℂ)) := by
      rw [← funext (SchwartzMap.fderivCLM_apply ℝ ψ)]
      exact (SchwartzMap.fderivCLM ℝ E3 ℂ ψ).integrable
    refine ((hψi.norm.const_mul K₀).add (ψ.integrable.norm.mul_const K₁)).mono'
      hfderc (Eventually.of_forall fun x => ?_)
    rw [hfder]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hcc0 x) (norm_nonneg _)
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_).trans (hc1 x)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, RCLike.norm_conj]
      exact (fderiv ℝ c x).le_opNorm v
  have hin0 := inner_toLp_deriv hf1 hf2 hdiff hd1 m hg2 hH
  rw [hgL, hfL, hL] at hin0
  exact hin0

/-- **The product rule, weakly.** For a differentiable coefficient `c` with `|c| ≤ K₀`,
`‖∇c‖ ≤ K₁`, and `h ∈ L²` whose `∂_m`-derivative is `H ∈ L²` (on the Fourier side),
`|⟨∂_m ψ, c h⟩| ≤ (K₀ ‖H‖ + K₁ ‖h‖) ‖ψ‖` for every Schwartz `ψ`. Only a bounded
derivative is used (no `C²`, not even continuity of `∇c`). -/
theorem weak_mul_le {c : E3 → ℂ} {K₀ K₁ : ℝ} (hc : Differentiable ℝ c) (hc0 : ∀ x, ‖c x‖ ≤ K₀)
    (hc1 : ∀ x, ‖fderiv ℝ c x‖ ≤ K₁) {h H : L2} (m : Fin 3)
    (hH : (𝓕₂ H : E3 → ℂ) =ᵐ[volume]
      fun ν => 2 * π * Complex.I * ((ν m : ℝ) : ℂ) * (𝓕₂ h : E3 → ℂ) ν)
    (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej m} ψ).toLp 2, mulF c h⟫‖ ≤ (K₀ * ‖H‖ + K₁ * ‖h‖) * ‖ψ.toLp 2‖ := by
  have hcd : Differentiable ℝ c := hc
  obtain ⟨cc, hcc⟩ : ∃ cc : E3 → ℂ, cc = fun x => conj (c x) := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : E3 → ℂ, d = fun x => conj (fderiv ℝ c x (ej m)) := ⟨_, rfl⟩
  have hccc : Continuous cc := by rw [hcc]; exact Complex.continuous_conj.comp hcd.continuous
  have hdc : AEStronglyMeasurable d := by
    rw [hdd]
    exact (Complex.continuous_conj.measurable.comp
      (measurable_fderiv_apply_const ℝ c (ej m))).aestronglyMeasurable
  have hcc0 : ∀ x, ‖cc x‖ ≤ K₀ := fun x => by rw [hcc, RCLike.norm_conj]; exact hc0 x
  have hd0 : ∀ x, ‖d x‖ ≤ K₁ := fun x => by
    rw [hdd, RCLike.norm_conj]
    refine ((fderiv ℝ c x).le_opNorm _).trans ?_
    rw [ej, PiLp.norm_single, norm_one, mul_one]; exact hc1 x
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans (hc0 0)
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hc1 0)
  have bc : IsBdd c := ⟨hcd.continuous.aestronglyMeasurable, K₀, hc0⟩
  have bcc : IsBdd cc := ⟨hccc.aestronglyMeasurable, K₀, hcc0⟩
  have bd : IsBdd d := ⟨hdc, K₁, hd0⟩
  have hin := inner_conj_mul_deriv hc hc0 hc1 m hH ψ hcc hdd
  have e0 : ⟪mulF cc ((∂_{ej m} ψ).toLp 2), h⟫ =
      ⟪mulF cc ((∂_{ej m} ψ).toLp 2) + mulF d (ψ.toLp 2), h⟫ - ⟪mulF d (ψ.toLp 2), h⟫ := by
    rw [inner_add_left]; ring
  have hg : ∀ x, cc x = conj (c x) := fun x => congrFun hcc x
  rw [inner_mulF (f := c) (g := cc) bc bcc hg, e0, hin]
  have a1 := norm_inner_le_norm (𝕜 := ℂ) (mulF cc (ψ.toLp 2)) H
  have a2 := norm_inner_le_norm (𝕜 := ℂ) (mulF d (ψ.toLp 2)) h
  have b1 := norm_mulF_le hccc.aestronglyMeasurable hcc0 (ψ.toLp 2)
  have b2 := norm_mulF_le hdc hd0 (ψ.toLp 2)
  have n1 := norm_sub_le (-⟪mulF cc (ψ.toLp 2), H⟫) ⟪mulF d (ψ.toLp 2), h⟫
  rw [norm_neg] at n1
  exact comb_le n1 a1 a2 b1 b2 (norm_nonneg H) (norm_nonneg h)

/-! ## Derivative data on the Fourier side -/

/-- `H` is the `∂_m`-derivative of `h ∈ L²`, read on the Fourier side: `𝓕 H = 2πi ν_m 𝓕 h`. -/
def HasD (m : Fin 3) (h H : L2) : Prop :=
  (𝓕₂ H : E3 → ℂ) =ᵐ[volume]
    fun ν => 2 * π * Complex.I * ((ν m : ℝ) : ℂ) * (𝓕₂ h : E3 → ℂ) ν

theorem hasD_add {m : Fin 3} {a b A B : L2} (h1 : HasD m a A) (h2 : HasD m b B) :
    HasD m (a + b) (A + B) := by
  unfold HasD at *
  rw [map_add, map_add]
  filter_upwards [Lp.coeFn_add (𝓕₂ A) (𝓕₂ B), Lp.coeFn_add (𝓕₂ a) (𝓕₂ b), h1, h2] with
    ν e1 e2 e3 e4
  rw [e1, Pi.add_apply, e3, e4, e2, Pi.add_apply]; ring

theorem hasD_zero (m : Fin 3) : HasD m 0 0 := by
  unfold HasD; rw [map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E3)] with ν h
  simp

theorem hasD_sum {m : Fin 3} {ι : Type*} (s : Finset ι) {h H : ι → L2}
    (hh : ∀ t ∈ s, HasD m (h t) (H t)) : HasD m (∑ t ∈ s, h t) (∑ t ∈ s, H t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasD_zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasD_add (hh a (Finset.mem_insert_self a s))
      (ih fun t ht => hh t (Finset.mem_insert_of_mem ht))

theorem hasD_pOp {F : ℝ} (hF : 1 ≤ F) (m : Fin 3) {K : List (Fin 3)} (hK : K.length + 1 ≤ 3)
    (v : L2) : HasD m (pOp F K v) (pOp F (m :: K) v) :=
  fourier_pOp_cons hF m hK v

/-! ## `H¹` from weak bounds, and weak bounds of sums -/

theorem h1_of_weak (X : L2) {C₀ C : ℝ} (hC : 0 ≤ C) (h0 : ‖X‖ ≤ C₀)
    (hW : ∀ m (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{ej m} ψ).toLp 2, X⟫‖ ≤ C * ‖ψ.toLp 2‖) :
    WInt (halfWeight 1) (𝓕₂ X) ∧ wSq (halfWeight 1) (𝓕₂ X) ≤ C₀ ^ 2 + 3 * C ^ 2 / 4 := by
  have h := wSq_le_of_weak (lam := 1) zero_le_one X (C := fun _ => C) (fun _ => hC) hW
  refine ⟨h.1, h.2.trans ?_⟩
  have : ‖X‖ ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem norm_inner_sum_le {ι : Type*} (s : Finset ι) (a : L2) (X : ι → L2) :
    ‖⟪a, ∑ t ∈ s, X t⟫‖ ≤ ∑ t ∈ s, ‖⟪a, X t⟫‖ := by
  rw [inner_sum]; exact norm_sum_le _ _

/-! ## The true gauge operator on `L²`

`δ^true u = Σ_k ∂_k (β_k u) + β_0 u` (divergence form) and
`d^true w = Σ_m α_m ∂_m w + α_0 w` (non-divergence form), with the index `o : Option (Fin 3)`:
`none` is the zero-order term, `some k` the `∂_k` term. Then
`⟨D⟩⁻³ δ^true u = Σ_o 𝓕⁻¹ (2πi ν)^o ⟨ζ⟩⁻³ 𝓕 (β_o u)` needs no derivative of `u` or of `β`, and
`A^true = d^true ⟨D⟩⁻³ δ^true` is a bounded operator on `L²`. -/

/-- Component `l` of `∂^K ⟨D⟩⁻³ δ^true u`. -/
def wv (F : ℝ) (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2)
    (K : List (Fin 3)) (l : Fin 3) : L2 :=
  ∑ j, ∑ o : Option (Fin 3), pOp F (K ++ o.toList) (mulF (β o l j) (u j))

/-- Row `i` of `A^true u = d^true ⟨D⟩⁻³ δ^true u`. -/
def trueOp (F : ℝ) (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (i : Fin 6) : L2 :=
  ∑ l, ∑ o : Option (Fin 3), mulF (α o i l) (wv F β u o.toList l)

theorem hasD_wv {F : ℝ} (hF : 1 ≤ F) (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ)
    (u : Fin 6 → L2) (m : Fin 3) {K : List (Fin 3)} (hK : K.length ≤ 1) (l : Fin 3) :
    HasD m (wv F β u K l) (wv F β u (m :: K) l) := by
  unfold wv
  refine hasD_sum _ fun j _ => hasD_sum _ fun o _ => ?_
  have : (K ++ o.toList).length + 1 ≤ 3 := by
    rcases o with _ | k <;> simp <;> omega
  exact hasD_pOp hF m this _

theorem norm_wv_le {F : ℝ} (hF : 1 ≤ F) {β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ} {B : ℝ}
    (hβm : ∀ o l j, AEStronglyMeasurable (β o l j)) (hβ : ∀ o l j x, ‖β o l j x‖ ≤ B)
    (u : Fin 6 → L2) {K : List (Fin 3)} {n : ℕ} (hK : K.length + 1 + n ≤ 3) (l : Fin 3) :
    ‖wv F β u K l‖ ≤ 4 * B * (1 / F) ^ n * ∑ j, ‖u j‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hβ none 0 0 0)
  have term : ∀ j (o : Option (Fin 3)),
      ‖pOp F (K ++ o.toList) (mulF (β o l j) (u j))‖ ≤ (1 / F) ^ n * (B * ‖u j‖) := by
    intro j o
    have hl : (K ++ o.toList).length + n ≤ 3 := by
      rcases o with _ | k <;> simp <;> omega
    exact (norm_pOp_le hF hl _).trans
      (mul_le_mul_of_nonneg_left (norm_mulF_le (hβm o l j) (hβ o l j) _) (by positivity))
  unfold wv
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun o _ => term j o).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

/-- **The true operator in `H¹`.** If the outer coefficients are differentiable with
`|α| ≤ K₀`, `‖∇α‖ ≤ K₁` and the inner ones are bounded by `B` (`β` needs no derivative),
then for `F ≥ 1`, `‖A^true u‖²_{H¹} ≤ (48 B S)² (K₀² + 3 (K₀ + K₁/F)² / 4)`, `S = Σ ‖u_j‖`. -/
theorem h1_trueOp_le {F : ℝ} (hF : 1 ≤ F) {α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ}
    {β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ} {K₀ K₁ B : ℝ}
    (hα : ∀ o i l, Differentiable ℝ (α o i l)) (hα0 : ∀ o i l x, ‖α o i l x‖ ≤ K₀)
    (hα1 : ∀ o i l x, ‖fderiv ℝ (α o i l) x‖ ≤ K₁)
    (hβm : ∀ o l j, AEStronglyMeasurable (β o l j)) (hβ : ∀ o l j x, ‖β o l j x‖ ≤ B)
    (u : Fin 6 → L2) (i : Fin 6) :
    WInt (halfWeight 1) (𝓕₂ (trueOp F α β u i)) ∧
      wSq (halfWeight 1) (𝓕₂ (trueOp F α β u i)) ≤
        (48 * B * ∑ j, ‖u j‖) ^ 2 * (K₀ ^ 2 + 3 * (K₀ + K₁ * (1 / F)) ^ 2 / 4) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hβ none 0 0 0)
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans (hα0 none 0 0 0)
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hα1 none 0 0 0)
  have hS : 0 ≤ ∑ j, ‖u j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hF0 : 0 < F := by linarith
  have hlen : ∀ o : Option (Fin 3), o.toList.length ≤ 1 := fun o => by rcases o <;> simp
  -- `L²` bound
  have h0 : ‖trueOp F α β u i‖ ≤ 48 * B * (∑ j, ‖u j‖) * K₀ := by
    unfold trueOp
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun o _ => (norm_mulF_le (hα o i l).continuous.aestronglyMeasurable
        (hα0 o i l) _).trans (mul_le_mul_of_nonneg_left
          (norm_wv_le hF hβm hβ u (n := 0) (by have := hlen o; omega) l) hK₀))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, pow_zero, mul_one]
    push_cast; ring
  -- weak bound
  have hW : ∀ m (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{ej m} ψ).toLp 2, trueOp F α β u i⟫‖ ≤
      48 * B * (∑ j, ‖u j‖) * (K₀ + K₁ * (1 / F)) * ‖ψ.toLp 2‖ := by
    intro m ψ
    unfold trueOp
    refine (norm_inner_sum_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => (norm_inner_sum_le _ _ _).trans
      (Finset.sum_le_sum fun o _ => (weak_mul_le (hα o i l) (hα0 o i l) (hα1 o i l) m
        (hasD_wv hF β u m (hlen o) l) ψ).trans (mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left (norm_wv_le hF hβm hβ u (n := 0)
            (by have := hlen o; simp; omega) l) hK₀)
          (mul_le_mul_of_nonneg_left (norm_wv_le hF hβm hβ u (n := 1)
            (by have := hlen o; omega) l) hK₁)) (norm_nonneg _)))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, pow_zero, pow_one, mul_one]
    push_cast; ring
  have h := h1_of_weak _ (by positivity) h0 hW
  refine ⟨h.1, h.2.trans_eq ?_⟩
  ring

/-! ## Frozen coefficients give the kernel operator `gaugeOp`

`HasSym X u S` says `𝓕 X(ν) = Σ_j S(ν)_j 𝓕 u_j(ν)` a.e. -/

/-- `X` has symbol `S` against the input `u`. -/
def HasSym (X : L2) (u : Fin 6 → L2) (S : E3 → Fin 6 → ℂ) : Prop :=
  (𝓕₂ X : E3 → ℂ) =ᵐ[volume] fun ν => ∑ j, S ν j * (𝓕₂ (u j) : E3 → ℂ) ν

theorem hasSym_add {X Y : L2} {u : Fin 6 → L2} {S T : E3 → Fin 6 → ℂ} (hX : HasSym X u S)
    (hY : HasSym Y u T) : HasSym (X + Y) u (fun ν j => S ν j + T ν j) := by
  unfold HasSym at *
  rw [map_add]
  filter_upwards [Lp.coeFn_add (𝓕₂ X) (𝓕₂ Y), hX, hY] with ν e1 e2 e3
  rw [e1, Pi.add_apply, e2, e3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem hasSym_smul (c : ℂ) {X : L2} {u : Fin 6 → L2} {S : E3 → Fin 6 → ℂ} (hX : HasSym X u S) :
    HasSym (c • X) u (fun ν j => c * S ν j) := by
  unfold HasSym at *
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (𝓕₂ X), hX] with ν e1 e2
  rw [e1, Pi.smul_apply, e2, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem hasSym_zero (u : Fin 6 → L2) : HasSym 0 u (fun _ _ => 0) := by
  unfold HasSym; rw [map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E3)] with ν h
  simp

theorem hasSym_sum {ι : Type*} (s : Finset ι) {X : ι → L2} {u : Fin 6 → L2}
    {S : ι → E3 → Fin 6 → ℂ} (hX : ∀ t ∈ s, HasSym (X t) u (S t)) :
    HasSym (∑ t ∈ s, X t) u (fun ν j => ∑ t ∈ s, S t ν j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSym_zero u
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h := hasSym_add (hX a (Finset.mem_insert_self a s))
      (ih fun t ht => hX t (Finset.mem_insert_of_mem ht))
    simpa only [Finset.sum_insert ha] using h

theorem hasSym_input (u : Fin 6 → L2) (k : Fin 6) :
    HasSym (u k) u (fun _ j => if j = k then 1 else 0) := by
  unfold HasSym
  filter_upwards with ν
  simp

theorem hasSym_pOp {F : ℝ} (hF : 1 ≤ F) {K : List (Fin 3)} (hK : K.length ≤ 3) {X : L2}
    {u : Fin 6 → L2} {S : E3 → Fin 6 → ℂ} (hX : HasSym X u S) :
    HasSym (pOp F K X) u (fun ν j => msym F K ν * S ν j) := by
  unfold HasSym at *
  filter_upwards [fourier_pOp_ae hF hK X, hX] with ν e1 e2
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mulF_const (c : ℂ) (v : L2) : mulF (fun _ => c) v = c • v := by
  refine Lp.ext ?_
  filter_upwards [mulF_ae ⟨aestronglyMeasurable_const, ‖c‖, fun _ => le_rfl⟩ v,
    Lp.coeFn_smul c v] with x e1 e2
  rw [e1, e2, Pi.smul_apply, smul_eq_mul]

theorem two_pi_I_ne_zero : (2 * π * Complex.I : ℂ) ≠ 0 := by
  simp [pi_ne_zero, Complex.I_ne_zero]

/-- Frozen outer coefficients: `d_F` in the form `Σ_m α_m ∂_m + α_0`. -/
def alphaF (F a₁ a₂ b : ℝ) : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ
  | none, i, l => fun _ => dC F a₁ a₂ b i l
  | some m, i, l => fun _ => dL F a₁ a₂ b i l m / (2 * π * Complex.I)

/-- Frozen inner coefficients: `d_F*` in the form `Σ_k ∂_k β_k + β_0`. -/
def betaF (F a₁ a₂ b : ℝ) : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ
  | none, l, j => fun _ => conj (dC F a₁ a₂ b j l)
  | some k, l, j => fun _ => conj (dL F a₁ a₂ b j l k) / (2 * π * Complex.I)

/-- The product of the `2πi ν_k` over `o`. -/
abbrev pr (ν : E3) (o : Option (Fin 3)) : ℂ :=
  (o.toList.map fun k => 2 * π * Complex.I * ((ν k : ℝ) : ℂ)).prod

theorem msym_append (F : ℝ) (o o' : Option (Fin 3)) (ν : E3) :
    msym F (o.toList ++ o'.toList) ν = pr ν o * pr ν o' * (((jw F ν ^ 3)⁻¹ : ℝ) : ℂ) := by
  simp only [msym, List.map_append, List.prod_append, pr]

theorem sum_alphaF (F a₁ a₂ b : ℝ) (i : Fin 6) (l : Fin 3) (ν : E3) :
    ∑ o : Option (Fin 3), alphaF F a₁ a₂ b o i l 0 * pr ν o = dEnt F a₁ a₂ b i l ν := by
  rw [Fintype.sum_option, dEnt_affine]
  have h := two_pi_I_ne_zero
  simp only [alphaF, pr, Option.toList_none, Option.toList_some, List.map_nil, List.map_cons,
    List.prod_nil, List.prod_cons, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

theorem sum_betaF (F a₁ a₂ b : ℝ) (l : Fin 3) (j : Fin 6) (ν : E3) :
    ∑ o : Option (Fin 3), betaF F a₁ a₂ b o l j 0 * pr ν o = conj (dEnt F a₁ a₂ b j l ν) := by
  rw [Fintype.sum_option, dEnt_affine]
  have h := two_pi_I_ne_zero
  simp only [betaF, pr, Option.toList_none, Option.toList_some, List.map_nil, List.map_cons,
    List.prod_nil, List.prod_cons, mul_one, map_add, map_sum, map_mul, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

theorem weight_jw (F : ℝ) (ν : E3) :
    (((jw F ν ^ 3)⁻¹ : ℝ) : ℂ) = (((F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) := by
  congr 1
  have h0 : 0 ≤ F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2 := by positivity
  rw [jw_eq, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul h0, rpow_neg h0]
  norm_num

/-- **Frozen coefficients give the kernel operator**: with the frozen coefficients
`alphaF`, `betaF` of `d_F` and `d_F*`, the true-operator formula is 4e-op-K's `gaugeOp`. -/
theorem trueOp_frozen {F : ℝ} (hF : 1 ≤ F) (a₁ a₂ b : ℝ) (u : Fin 6 → L2) (i : Fin 6) :
    trueOp F (alphaF F a₁ a₂ b) (betaF F a₁ a₂ b) u i =
      ∑ j, gaugeOp (by linarith : (0 : ℝ) < F) a₁ a₂ b i j (u j) := by
  have hF0 : (0 : ℝ) < F := by linarith
  have hlen : ∀ o o' : Option (Fin 3), (o.toList ++ o'.toList).length ≤ 3 := fun o o' => by
    rcases o <;> rcases o' <;> simp
  -- the symbol of the left side
  have hL : HasSym (trueOp F (alphaF F a₁ a₂ b) (betaF F a₁ a₂ b) u i) u (fun ν k =>
      ∑ l, ∑ o : Option (Fin 3), alphaF F a₁ a₂ b o i l 0 * ∑ j, ∑ o' : Option (Fin 3),
        msym F (o.toList ++ o'.toList) ν *
          (betaF F a₁ a₂ b o' l j 0 * if k = j then 1 else 0)) := by
    unfold trueOp wv
    refine hasSym_sum _ fun l _ => hasSym_sum _ fun o _ => ?_
    have e : alphaF F a₁ a₂ b o i l = fun _ => alphaF F a₁ a₂ b o i l 0 := by
      rcases o <;> rfl
    rw [e, mulF_const]
    refine hasSym_smul _ (hasSym_sum _ fun j _ => hasSym_sum _ fun o' _ => ?_)
    have e' : betaF F a₁ a₂ b o' l j = fun _ => betaF F a₁ a₂ b o' l j 0 := by
      rcases o' <;> rfl
    rw [e', mulF_const]
    exact hasSym_pOp hF (hlen o o') (hasSym_smul _ (hasSym_input u j))
  -- the symbol of the right side
  have hR : (𝓕₂ (∑ j, gaugeOp hF0 a₁ a₂ b i j (u j)) : E3 → ℂ) =ᵐ[volume] fun ν =>
      ∑ j, (∑ l, dEnt F a₁ a₂ b i l ν * conj (dEnt F a₁ a₂ b j l ν)) *
        (((jw F ν ^ 3)⁻¹ : ℝ) : ℂ) * (𝓕₂ (u j) : E3 → ℂ) ν := by
    have hs : HasSym (∑ j, gaugeOp hF0 a₁ a₂ b i j (u j)) u (fun ν k =>
        ∑ j, if k = j then 𝓕 (gaugeKerMat F a₁ a₂ b i j) ν else 0) := by
      refine hasSym_sum _ fun j _ => ?_
      unfold HasSym
      filter_upwards [fourier_op_ae (frozenKernel_gaugeKerMat hF0 a₁ a₂ b i j)
        (integrable_gaugeKer hF0 _) (u j)] with ν e
      unfold gaugeOp; rw [e]; simp
    filter_upwards [hs] with ν e
    rw [e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have := fourier_gaugeKerMat hF0 a₁ a₂ b ν (Pi.single k 1) i
    rw [scatGaugeOpSym_eq] at this
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at this
    rw [← this, gaugeQP_eval, weight_jw]
  refine (𝓕₂).injective (Lp.ext ?_)
  refine hL.trans (hR.trans ?_).symm
  filter_upwards with ν
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hj : ∀ (l : Fin 3) (o : Option (Fin 3)), (∑ j, ∑ o' : Option (Fin 3),
      msym F (o.toList ++ o'.toList) ν * (betaF F a₁ a₂ b o' l j 0 * if k = j then 1 else 0)) =
      ∑ o' : Option (Fin 3), msym F (o.toList ++ o'.toList) ν * betaF F a₁ a₂ b o' l k 0 := by
    intro l o
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o' _ => ?_
    simp
  simp only [hj]
  simp only [msym_append]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sum_alphaF F a₁ a₂ b i l ν, ← sum_betaF F a₁ a₂ b l k ν, Finset.sum_mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o' _ => ?_
  ring

/-! ## Linearity of the true operator in its coefficients -/

theorem mulF_add {f g : E3 → ℂ} (hf : IsBdd f) (hg : IsBdd g) (v : L2) :
    mulF (fun x => f x + g x) v = mulF f v + mulF g v := by
  obtain ⟨Kf, hKf⟩ := hf.2
  obtain ⟨Kg, hKg⟩ := hg.2
  have hfg : IsBdd fun x => f x + g x :=
    ⟨hf.1.add hg.1, Kf + Kg, fun x => (norm_add_le _ _).trans (add_le_add (hKf x) (hKg x))⟩
  refine Lp.ext ?_
  filter_upwards [mulF_ae hfg v, mulF_ae hf v, mulF_ae hg v,
    Lp.coeFn_add (mulF f v) (mulF g v)] with x e1 e2 e3 e4
  rw [e1, e4, Pi.add_apply, e2, e3, add_mul]

theorem mulF_mul {f g : E3 → ℂ} (hf : IsBdd f) (hg : IsBdd g) (v : L2) :
    mulF f (mulF g v) = mulF (fun x => f x * g x) v := by
  obtain ⟨Kf, hKf⟩ := hf.2
  obtain ⟨Kg, hKg⟩ := hg.2
  have hfg : IsBdd fun x => f x * g x :=
    ⟨hf.1.mul hg.1, Kf * Kg, fun x => by
      rw [norm_mul]
      exact mul_le_mul (hKf x) (hKg x) (norm_nonneg _) ((norm_nonneg _).trans (hKf x))⟩
  refine Lp.ext ?_
  filter_upwards [mulF_ae hf (mulF g v), mulF_ae hg v, mulF_ae hfg v] with x e1 e2 e3
  rw [e1, e2, e3, mul_assoc]

theorem mulOp_eq_mulF {φ : E3 → ℝ} {M : ℝ} (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ M) (v : L2) :
    mulOp hm hb v = mulF (fun x => (φ x : ℂ)) v := by
  have h : IsBdd fun x => (φ x : ℂ) :=
    ⟨(Complex.measurable_ofReal.comp hm).aestronglyMeasurable, M, fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hb x⟩
  refine Lp.ext ?_
  filter_upwards [mulOp_ae hm hb v, mulF_ae h v] with x e1 e2
  rw [e1, e2]

theorem trueOp_add_left (F : ℝ) {α₁ α₂ : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ}
    (h₁ : ∀ o i l, IsBdd (α₁ o i l)) (h₂ : ∀ o i l, IsBdd (α₂ o i l))
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (i : Fin 6) :
    trueOp F (fun o i l x => α₁ o i l x + α₂ o i l x) β u i =
      trueOp F α₁ β u i + trueOp F α₂ β u i := by
  unfold trueOp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => mulF_add (h₁ o i l) (h₂ o i l) _

theorem trueOp_add_right (F : ℝ) (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    {β₁ β₂ : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ}
    (h₁ : ∀ o l j, IsBdd (β₁ o l j)) (h₂ : ∀ o l j, IsBdd (β₂ o l j)) (u : Fin 6 → L2)
    (i : Fin 6) :
    trueOp F α (fun o l j x => β₁ o l j x + β₂ o l j x) u i =
      trueOp F α β₁ u i + trueOp F α β₂ u i := by
  have hw : ∀ K l, wv F (fun o l j x => β₁ o l j x + β₂ o l j x) u K l =
      wv F β₁ u K l + wv F β₂ u K l := by
    intro K l
    unfold wv
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [mulF_add (h₁ o l j) (h₂ o l j), map_add]
  unfold trueOp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => by rw [hw, map_add]

theorem mulOp_trueOp {φ : E3 → ℝ} {M : ℝ} (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ M) (F : ℝ)
    {α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ} (hα : ∀ o i l, IsBdd (α o i l))
    (β : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (i : Fin 6) :
    mulOp hm hb (trueOp F α β u i) = trueOp F (fun o i l x => (φ x : ℂ) * α o i l x) β u i := by
  have h : IsBdd fun x => (φ x : ℂ) :=
    ⟨(Complex.measurable_ofReal.comp hm).aestronglyMeasurable, M, fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hb x⟩
  unfold trueOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [mulOp_eq_mulF, mulF_mul h (hα o i l)]

/-! ## `H¹` of a sum of three -/

theorem wSq_add3 {A B C : L2} (hA : WInt (halfWeight 1) (𝓕₂ A))
    (hB : WInt (halfWeight 1) (𝓕₂ B)) (hC : WInt (halfWeight 1) (𝓕₂ C)) :
    WInt (halfWeight 1) (𝓕₂ (A + B + C)) ∧ wSq (halfWeight 1) (𝓕₂ (A + B + C)) ≤
      3 * (wSq (halfWeight 1) (𝓕₂ A) + wSq (halfWeight 1) (𝓕₂ B) +
        wSq (halfWeight 1) (𝓕₂ C)) := by
  have hpt : ∀ᵐ ν ∂(volume : Measure E3),
      halfWeight 1 ν ^ 2 * ‖(𝓕₂ (A + B + C) : E3 → ℂ) ν‖ ^ 2 ≤
        3 * (halfWeight 1 ν ^ 2 * ‖(𝓕₂ A : E3 → ℂ) ν‖ ^ 2 +
          halfWeight 1 ν ^ 2 * ‖(𝓕₂ B : E3 → ℂ) ν‖ ^ 2 +
          halfWeight 1 ν ^ 2 * ‖(𝓕₂ C : E3 → ℂ) ν‖ ^ 2) := by
    rw [map_add, map_add]
    filter_upwards [Lp.coeFn_add (𝓕₂ A + 𝓕₂ B) (𝓕₂ C), Lp.coeFn_add (𝓕₂ A) (𝓕₂ B)] with
      ν e1 e2
    rw [e1, Pi.add_apply, e2, Pi.add_apply]
    have t := norm_add₃_le (a := (𝓕₂ A : E3 → ℂ) ν) (b := (𝓕₂ B : E3 → ℂ) ν)
      (c := (𝓕₂ C : E3 → ℂ) ν)
    have hw : 0 ≤ halfWeight 1 ν ^ 2 := sq_nonneg _
    have h3 : ‖(𝓕₂ A : E3 → ℂ) ν + (𝓕₂ B : E3 → ℂ) ν + (𝓕₂ C : E3 → ℂ) ν‖ ^ 2 ≤
        3 * (‖(𝓕₂ A : E3 → ℂ) ν‖ ^ 2 + ‖(𝓕₂ B : E3 → ℂ) ν‖ ^ 2 +
          ‖(𝓕₂ C : E3 → ℂ) ν‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) t 2
      nlinarith [sq_nonneg (‖(𝓕₂ A : E3 → ℂ) ν‖ - ‖(𝓕₂ B : E3 → ℂ) ν‖),
        sq_nonneg (‖(𝓕₂ B : E3 → ℂ) ν‖ - ‖(𝓕₂ C : E3 → ℂ) ν‖),
        sq_nonneg (‖(𝓕₂ A : E3 → ℂ) ν‖ - ‖(𝓕₂ C : E3 → ℂ) ν‖)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hw]
  have hI : Integrable fun ν => 3 * (halfWeight 1 ν ^ 2 * ‖(𝓕₂ A : E3 → ℂ) ν‖ ^ 2 +
      halfWeight 1 ν ^ 2 * ‖(𝓕₂ B : E3 → ℂ) ν‖ ^ 2 +
      halfWeight 1 ν ^ 2 * ‖(𝓕₂ C : E3 → ℂ) ν‖ ^ 2) :=
    ((hA.add hB).add hC).const_mul 3
  have hm : AEStronglyMeasurable fun ν =>
      halfWeight 1 ν ^ 2 * ‖(𝓕₂ (A + B + C) : E3 → ℂ) ν‖ ^ 2 :=
    (((measurable_halfWeight 1).pow_const 2).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  have hInt : WInt (halfWeight 1) (𝓕₂ (A + B + C)) :=
    hI.mono' hm (by
      filter_upwards [hpt] with ν h
      rw [Real.norm_of_nonneg (by positivity)]; exact h)
  refine ⟨hInt, ?_⟩
  unfold wSq
  refine (integral_mono_ae hInt hI hpt).trans_eq ?_
  have i1 : Integrable (fun ν => halfWeight 1 ν ^ 2 * ‖(𝓕₂ A : E3 → ℂ) ν‖ ^ 2 +
      halfWeight 1 ν ^ 2 * ‖(𝓕₂ B : E3 → ℂ) ν‖ ^ 2) := hA.add hB
  rw [integral_const_mul, integral_add i1 hC, integral_add hA hB]

/-! ## Bounds for the frozen coefficients -/

/-- The bound `2 (2F + 4π + 3κ)` of 4e-op-F for the entries of `d_F`. -/
def dFr (F κ : ℝ) : ℝ := 2 * (2 * F + 4 * π + 3 * κ)

theorem norm_div_two_pi_I_le (z : ℂ) : ‖z / (2 * π * Complex.I)‖ ≤ ‖z‖ := by
  rw [norm_div]
  have h : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [Complex.norm_I, abs_of_pos pi_pos]
  rw [h, div_le_iff₀ (by positivity)]
  have := norm_nonneg z
  nlinarith [pi_gt_three]

theorem norm_alphaF_le {F a₁ a₂ b κ : ℝ} (hF : 0 ≤ F) (ha₁ : |a₁| ≤ κ) (ha₂ : |a₂| ≤ κ)
    (hb : |b| ≤ κ) (o : Option (Fin 3)) (i : Fin 6) (l : Fin 3) (x : E3) :
    ‖alphaF F a₁ a₂ b o i l x‖ ≤ dFr F κ := by
  rcases o with _ | m
  · exact norm_dC_le hF ha₁ ha₂ hb i l
  · exact (norm_div_two_pi_I_le _).trans (norm_dL_le hF ha₁ ha₂ hb i l m)

theorem norm_betaF_le {F a₁ a₂ b κ : ℝ} (hF : 0 ≤ F) (ha₁ : |a₁| ≤ κ) (ha₂ : |a₂| ≤ κ)
    (hb : |b| ≤ κ) (o : Option (Fin 3)) (l : Fin 3) (j : Fin 6) (x : E3) :
    ‖betaF F a₁ a₂ b o l j x‖ ≤ dFr F κ := by
  rcases o with _ | k
  · simp only [betaF, RCLike.norm_conj]; exact norm_dC_le hF ha₁ ha₂ hb j l
  · refine (norm_div_two_pi_I_le _).trans ?_
    rw [RCLike.norm_conj]; exact norm_dL_le hF ha₁ ha₂ hb j l k

theorem isBdd_const (c : ℂ) : IsBdd fun _ : E3 => c :=
  ⟨aestronglyMeasurable_const, ‖c‖, fun _ => le_rfl⟩

theorem isBdd_alphaF (F a₁ a₂ b : ℝ) (o : Option (Fin 3)) (i : Fin 6) (l : Fin 3) :
    IsBdd (alphaF F a₁ a₂ b o i l) := by
  rcases o <;> exact isBdd_const _

theorem isBdd_betaF (F a₁ a₂ b : ℝ) (o : Option (Fin 3)) (l : Fin 3) (j : Fin 6) :
    IsBdd (betaF F a₁ a₂ b o l j) := by
  rcases o <;> exact isBdd_const _

/-- `φ c` for a cut-off `φ` and a constant `c`: bounded by `M ‖c‖`, gradient by `G ‖c‖`. -/
theorem cutOff_mul_const {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G) (c : ℂ) :
    Differentiable ℝ (fun x => (φ x : ℂ) * c) ∧ (∀ x, ‖(φ x : ℂ) * c‖ ≤ M * ‖c‖) ∧
      ∀ x, ‖fderiv ℝ (fun x => (φ x : ℂ) * c) x‖ ≤ G * ‖c‖ := by
  have hd : ∀ x, HasFDerivAt (fun x => (φ x : ℂ) * c)
      (c • (Complex.ofRealCLM.comp (fderiv ℝ φ x))) x := fun x =>
    ((Complex.ofRealCLM.hasFDerivAt.comp x (hφ.diff x).hasFDerivAt)).mul_const c
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_, fun x => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφ.bound x) (norm_nonneg _)
  · rw [(hd x).fderiv, norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]; exact hφ.grad x

/-! ## The assembled 4e-op inequality -/

/-- Row `i` of `φ A^true u - A_G(φ u)`, with true coefficients `α = α_F + a`, `β = β_F + g`. -/
def locErr {F : ℝ} (hF : 0 < F) (a₁ a₂ b : ℝ) {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G)
    (a : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ)
    (g : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ) (u : Fin 6 → L2) (i : Fin 6) : L2 :=
  mulOp hφ.measurable hφ.bound (trueOp F (fun o i l x => alphaF F a₁ a₂ b o i l x + a o i l x)
      (fun o l j x => betaF F a₁ a₂ b o l j x + g o l j x) u i) -
    ∑ j, gaugeOp hF a₁ a₂ b i j (mulOp hφ.measurable hφ.bound (u j))

/-- **Rung 4e-op, assembled.** Let `A^true = d^true ⟨D⟩⁻³ δ^true` have outer coefficients
`α = α_F + a` and inner coefficients `β = β_F + g`, where `α_F`, `β_F` are the frozen ones of
`d_F`, `d_F*` at an admissible bend. Assume

* outer freezing: `φ a` is differentiable, `|φ a| ≤ K₀`, `‖∇(φ a)‖ ≤ K₁` (only one derivative);
* inner freezing: `|g| ≤ δ` and `|β_F + g| ≤ B` (no derivative of `β` at all).

Then, for `F ≥ 1` and `S = Σ_j ‖u_j‖`,
`Σ_i ‖(φ A^true u - A_G(φ u))_i‖²_{H¹} ≤ 3 (36 h1Const(F/4, 2 G A) Σ‖u_j‖²
  + 6 (48 B S)² (K₀² + ¾ (K₀ + K₁/F)²) + 6 (48 δ S)² ((M D)² + ¾ (M D + G D/F)²))`,
with `A = gaugeA F κ_max`, `D = dFr F κ_max`. With `G = C/R`, `K₀ ≲ x_j R` and `δ ≲ x_j R` this
is the `(C/R + C x_j R)` of the 4e-op spec; `K₁` carries `G·sup|a| + M·sup|∇a|`, divided by `F`. -/
theorem h1_locErr_le {F κ_min κ_max a₁ a₂ b : ℝ} (hF : 1 ≤ F) (hκ : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G)
    {a : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ} {K₀ K₁ : ℝ}
    (ha : ∀ o i l, IsBdd (a o i l))
    (hpa : ∀ o i l, Differentiable ℝ fun x => (φ x : ℂ) * a o i l x)
    (hpa0 : ∀ o i l x, ‖(φ x : ℂ) * a o i l x‖ ≤ K₀)
    (hpa1 : ∀ o i l x, ‖fderiv ℝ (fun x => (φ x : ℂ) * a o i l x) x‖ ≤ K₁)
    {g : Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ} {δ B : ℝ}
    (hgm : ∀ o l j, AEStronglyMeasurable (g o l j)) (hg : ∀ o l j x, ‖g o l j x‖ ≤ δ)
    (hB : ∀ o l j x, ‖betaF F a₁ a₂ b o l j x + g o l j x‖ ≤ B) (u : Fin 6 → L2) :
    (∀ i, WInt (halfWeight 1) (𝓕₂ (locErr (one_pos.trans_le hF) a₁ a₂ b hφ a g u i))) ∧
    ∑ i, wSq (halfWeight 1) (𝓕₂ (locErr (one_pos.trans_le hF) a₁ a₂ b hφ a g u i)) ≤
      3 * (36 * h1Const (F / 4) (2 * G * gaugeA F κ_max) * ∑ j, ‖u j‖ ^ 2 +
        6 * ((48 * B * ∑ j, ‖u j‖) ^ 2 * (K₀ ^ 2 + 3 * (K₀ + K₁ * (1 / F)) ^ 2 / 4)) +
        6 * ((48 * δ * ∑ j, ‖u j‖) ^ 2 * ((M * dFr F κ_max) ^ 2 +
          3 * (M * dFr F κ_max + G * dFr F κ_max * (1 / F)) ^ 2 / 4))) := by
  have hF0 : (0 : ℝ) < F := by linarith
  obtain ⟨hb₁, hb₂, hbb⟩ := abs_le_of_bend hκ hbend
  have hD : ∀ o i l x, ‖alphaF F a₁ a₂ b o i l x‖ ≤ dFr F κ_max :=
    norm_alphaF_le hF0.le hb₁ hb₂ hbb
  have hgB : ∀ o l j, IsBdd (g o l j) := fun o l j => ⟨hgm o l j, δ, hg o l j⟩
  -- the decomposition
  have hdec : ∀ i, locErr hF0 a₁ a₂ b hφ a g u i =
      gaugeComm hF0 a₁ a₂ b hφ u i +
      trueOp F (fun o i l x => (φ x : ℂ) * a o i l x)
        (fun o l j x => betaF F a₁ a₂ b o l j x + g o l j x) u i +
      trueOp F (fun o i l x => (φ x : ℂ) * alphaF F a₁ a₂ b o i l x) g u i := by
    intro i
    unfold locErr gaugeComm
    rw [trueOp_add_left F (isBdd_alphaF F a₁ a₂ b) ha, map_add,
      trueOp_add_right F _ (isBdd_betaF F a₁ a₂ b) hgB, map_add,
      trueOp_frozen hF a₁ a₂ b u i,
      mulOp_trueOp _ _ F ha, mulOp_trueOp _ _ F (isBdd_alphaF F a₁ a₂ b)]
    abel
  -- the three pieces
  have hC := h1_gaugeComm_le hF0 hκ hbend hφ u
  have hT1 : ∀ i, _ := fun i => h1_trueOp_le hF (α := fun o i l x => (φ x : ℂ) * a o i l x)
    (β := fun o l j x => betaF F a₁ a₂ b o l j x + g o l j x) hpa hpa0 hpa1
    (fun o l j => ((isBdd_betaF F a₁ a₂ b o l j).1.add (hgm o l j))) hB u i
  have hT2 : ∀ i, _ := fun i => h1_trueOp_le hF
    (α := fun o i l x => (φ x : ℂ) * alphaF F a₁ a₂ b o i l x) (β := g)
    (K₀ := M * dFr F κ_max) (K₁ := G * dFr F κ_max)
    (fun o i l => by
      have e : alphaF F a₁ a₂ b o i l = fun _ => alphaF F a₁ a₂ b o i l 0 := by rcases o <;> rfl
      rw [e]; exact (cutOff_mul_const hφ _).1)
    (fun o i l x => by
      have e : alphaF F a₁ a₂ b o i l = fun _ => alphaF F a₁ a₂ b o i l 0 := by rcases o <;> rfl
      rw [e]
      exact ((cutOff_mul_const hφ _).2.1 x).trans
        (mul_le_mul_of_nonneg_left (hD o i l 0) ((abs_nonneg _).trans (hφ.bound 0))))
    (fun o i l x => by
      have e : alphaF F a₁ a₂ b o i l = fun _ => alphaF F a₁ a₂ b o i l 0 := by rcases o <;> rfl
      rw [e]
      exact ((cutOff_mul_const hφ _).2.2 x).trans
        (mul_le_mul_of_nonneg_left (hD o i l 0) ((norm_nonneg _).trans (hφ.grad 0))))
    hgm hg u i
  have hsplit : ∀ i, WInt (halfWeight 1) (𝓕₂ (locErr hF0 a₁ a₂ b hφ a g u i)) ∧
      wSq (halfWeight 1) (𝓕₂ (locErr hF0 a₁ a₂ b hφ a g u i)) ≤
        3 * (wSq (halfWeight 1) (𝓕₂ (gaugeComm hF0 a₁ a₂ b hφ u i)) +
          (48 * B * ∑ j, ‖u j‖) ^ 2 * (K₀ ^ 2 + 3 * (K₀ + K₁ * (1 / F)) ^ 2 / 4) +
          (48 * δ * ∑ j, ‖u j‖) ^ 2 * ((M * dFr F κ_max) ^ 2 +
            3 * (M * dFr F κ_max + G * dFr F κ_max * (1 / F)) ^ 2 / 4)) := by
    intro i
    rw [hdec i]
    have h := wSq_add3 (hC.1 i) (hT1 i).1 (hT2 i).1
    refine ⟨h.1, h.2.trans ?_⟩
    gcongr
    · exact (hT1 i).2
    · exact (hT2 i).2
  refine ⟨fun i => (hsplit i).1, ?_⟩
  refine (Finset.sum_le_sum fun i _ => (hsplit i).2).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  gcongr
  exact hC.2

end MathlibExt.Analysis.Scattering.GaugeOpTrue3D
