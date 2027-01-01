/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FlatCapCoercivity3D

/-!
# Flat lens-cap coercivity for vector fields

`lensCapCoercivity_euclid` (`FlatCapCoercivity3D`) proves the scalar cap bound
`c h^k (∫ e^{D/h} F φ)² ≤ ‖φ‖²_{H¹} · capForm(F)` for the Euclidean metric. The Stefanov–Uhlmann
gradient system needs it for VECTOR fields `w : ℝ³ → ℝ³` with the weight `P_v`. For the flat metric
the chords are straight, launches have unit speed, and `P_v` is then an isometry constant along the
chord, so the vector form is the sum of the scalar forms of the components. This file proves:

* `inner_householderR`: `⟪P_v a, P_v b⟫ = ‖v‖⁴ ⟪a, b⟫` for `P_v a = ‖v‖² a − 2⟪a, v⟫ v`; for unit
  `v` the integrand of the vector form is `Σᵢ aᵢ bᵢ` (`inner_householderR_unit`).
* `vecLensCapCoercivity_euclid` (headline): with ONE choice of launch weights `W_h`,
  `(c/3) h^k (∫ e^{D/h} ⟪w, φ⟫)² ≤ ‖φ‖²_{H¹} · Σᵢ capForm(wᵢ)` for every bounded measurable
  `w : ℝ³ → ℝ³` supported in the cap and every smooth compactly supported `φ : ℝ³ → ℝ³`.

## Scope (read before using)

* FLAT ONLY: Euclidean metric, straight chords, the cap of `UVLensCapArtificialBoundary3D`.
  No curved `g₁`, no `DΦ₂` factor, no comparison of curved with flat.
* The vector form is DEFINED here as `Σᵢ capForm(wᵢ)` (`vecCapForm`). That it equals the form
  `∫ e^{2D/h} ∫ W ⟪P_v w(z), ∫ P_v w(γ)⟫` of the weighted vector transform is the pointwise identity
  `inner_householderR_unit` plus linearity of the chord integral; the identity of the integrals
  (splitting the integral of a sum) is NOT formalized.
* It is rung "vector flat cap" of `herglotz-d1/br12c2-step2/LENS_FORM_FOR_CAP_LINE.md` (project
  files). The constant loses a factor `3` (Cauchy–Schwarz over the components).

## References

No mathematical novelty is claimed.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D

open MeasureTheory Set Real
open scoped ContDiff InnerProductSpace
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D

/-! ## The weight `P_v` is an isometry for unit `v` -/

/-- `P_v a = ‖v‖² a − 2 ⟪a, v⟫ v`. -/
def householderR (v a : E3) : E3 := (‖v‖ ^ 2) • a - (2 * ⟪a, v⟫_ℝ) • v

/-- `⟪P_v a, P_v b⟫ = ‖v‖⁴ ⟪a, b⟫`. -/
theorem inner_householderR (v a b : E3) :
    ⟪householderR v a, householderR v b⟫_ℝ = ‖v‖ ^ 4 * ⟪a, b⟫_ℝ := by
  simp only [householderR, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  have h2 : ⟪v, b⟫_ℝ = ⟪b, v⟫_ℝ := real_inner_comm _ _
  simp only [h2]
  ring

/-- For unit `v`, the integrand of the vector form is the componentwise sum. -/
theorem inner_householderR_unit {v : E3} (hv : ‖v‖ = 1) (a b : E3) :
    ⟪householderR v a, householderR v b⟫_ℝ = ∑ i, a i * b i := by
  rw [inner_householderR, hv, one_pow, one_mul, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-! ## The vector form and the vector bound -/

/-- The flat vector form: the sum of the scalar cap forms of the components. -/
def vecCapForm (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (x₀ : E3) (d r η : ℝ)
    (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (w : E3 → E3) : ℝ :=
  ∑ i, capForm g Dg r₀ R x₀ d r η W h (fun z => w z i)

theorem sq_sum_three_le (a : Fin 3 → ℝ) : (∑ i, a i) ^ 2 ≤ 3 * ∑ i, a i ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 1 - a 2), sq_nonneg (a 0 - a 2)]

/-- The `H¹` norm of a component is at most that of the field. -/
theorem h1_component_le {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (i : Fin 3) :
    (∫ z, (φ z i) ^ 2) + ∫ z, ‖fderiv ℝ (fun z => φ z i) z‖ ^ 2 ≤
      (∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2 := by
  have hp : ContDiff ℝ ∞ (fun z => φ z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp hφ
  have hpc : HasCompactSupport (fun z => φ z i) :=
    hφc.comp_left (g := fun v : E3 => v i) (by simp)
  have hd : ∀ z, fderiv ℝ (fun z => φ z i) z = (EuclideanSpace.proj i).comp (fderiv ℝ φ z) :=
    fun z => ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp z
      ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv
  have hnd : ∀ z, ‖fderiv ℝ (fun z => φ z i) z‖ ≤ ‖fderiv ℝ φ z‖ := fun z => by
    rw [hd z]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    exact (PiLp.norm_apply_le (fderiv ℝ φ z v) i).trans (ContinuousLinearMap.le_opNorm _ _)
  have i1 : Integrable fun z => (φ z i) ^ 2 :=
    ((continuous_pow 2).comp hp.continuous).integrable_of_hasCompactSupport
      (hpc.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  have i2 : Integrable fun z => ‖φ z‖ ^ 2 :=
    ((continuous_pow 2).comp hφ.continuous.norm).integrable_of_hasCompactSupport
      (hφc.norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  have i3 : Integrable fun z => ‖fderiv ℝ (fun z => φ z i) z‖ ^ 2 :=
    ((continuous_pow 2).comp (hp.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
      ((hpc.fderiv ℝ).norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  have i4 : Integrable fun z => ‖fderiv ℝ φ z‖ ^ 2 :=
    ((continuous_pow 2).comp (hφ.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
      ((hφc.fderiv ℝ).norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  refine add_le_add (integral_mono i1 i2 fun z => ?_) (integral_mono i3 i4 fun z => ?_)
  · have h := PiLp.norm_apply_le (φ z) i
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg (φ z i), sq_abs (φ z i)]
  · exact pow_le_pow_left₀ (norm_nonneg _) (hnd z) 2

/-- A test function with positive `H¹` norm. -/
theorem exists_test_pos : ∃ φ : E3 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    0 < (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2 := by
  let B : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hB : ContDiff ℝ ∞ B := B.contDiff
  refine ⟨B, hB, B.hasCompactSupport, ?_⟩
  have h1 : 0 < ∫ z, (B z) ^ 2 := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      ((continuous_pow 2).comp hB.continuous)
      (B.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
      (fun z => sq_nonneg _) ?_
    have hB0 : B 0 = 1 := B.one_of_mem_closedBall (x := 0) (by simp [B.rIn_pos.le])
    simp [hB0]
  have h2 : 0 ≤ ∫ z, ‖fderiv ℝ B z‖ ^ 2 := integral_nonneg fun z => by positivity
  linarith

/-- **Flat vector cap coercivity (headline).** For the Euclidean metric and one choice of launch
weights `W_h`, every bounded measurable vector field `w` supported in the cap and every smooth
compactly supported `φ : ℝ³ → ℝ³` satisfy
`(c/3) h^k (∫ e^{D/h} ⟪w, φ⟫)² ≤ ‖φ‖²_{H¹} · Σᵢ capForm(wᵢ)` for all small `h`. -/
theorem vecLensCapCoercivity_euclid {R r r₀ d η : ℝ} {x₀ : E3} (hR : 0 < R) (hrR : r ≤ R)
    (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀) (hη : r₀ < r - η) :
    ∃ (S B h₀ c : ℝ) (k : ℕ) (W : ℝ → E3 → Dir → ℝ), 0 < h₀ ∧ 0 < c ∧
      (∀ h z w, |W h z w| ≤ B) ∧
      (∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
        inner ℝ (z + d • x₀) (launch euclidG z w) ^ 2 ≤ S ^ 2 * h) ∧
      ∀ h ∈ Ioo 0 h₀, ∀ w : E3 → E3, Measurable w → (∃ m, ∀ z, ‖w z‖ ≤ m) →
        (∀ z ∉ lensCap x₀ d r η, w z = 0) → ∀ φ : E3 → E3, ContDiff ℝ ∞ φ →
          HasCompactSupport φ →
          c / 3 * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * ⟪w z, φ z⟫_ℝ) ^ 2 ≤
            ((∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
              vecCapForm euclidG euclidDg r₀ R x₀ d r η W h w := by
  obtain ⟨S, B, h₀, c, k, W, hh₀, hc, hWB, hWs, hcoer⟩ :=
    lensCapCoercivity_euclid hR hrR hx hd hr₀ hη
  refine ⟨S, B, h₀, c, k, W, hh₀, hc, hWB, hWs, fun h hh w hw ⟨m, hm⟩ hws φ hφ hφc => ?_⟩
  have hh0 : 0 < h := hh.1
  -- the components
  have hFm : ∀ i : Fin 3, Measurable fun z => w z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.measurable.comp hw
  have hFb : ∀ i : Fin 3, ∃ m, ∀ z, |w z i| ≤ m := fun i =>
    ⟨m, fun z => by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (w z) i).trans (hm z)⟩
  have hFs : ∀ i : Fin 3, ∀ z ∉ lensCap x₀ d r η, w z i = 0 := fun i z hz => by
    rw [hws z hz]; rfl
  have hpc : ∀ i : Fin 3, ContDiff ℝ ∞ fun z => φ z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp hφ
  have hpcc : ∀ i : Fin 3, HasCompactSupport fun z => φ z i := fun i =>
    hφc.comp_left (g := fun v : E3 => v i) (by simp)
  -- each scalar form is nonnegative
  obtain ⟨φ₀, hφ₀, hφ₀c, hN₀⟩ := exists_test_pos
  have hQ : ∀ i : Fin 3, 0 ≤ capForm euclidG euclidDg r₀ R x₀ d r η W h fun z => w z i := by
    intro i
    have h1 := hcoer h hh _ (hFm i) (hFb i) (hFs i) φ₀ hφ₀ hφ₀c
    have h2 : 0 ≤ c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * w z i * φ₀ z) ^ 2 := by
      positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg hN₀ hneg]
  -- the pairing splits over the components
  have hint : ∀ i : Fin 3, Integrable fun z =>
      Real.exp (capDepth x₀ d r η z / h) * w z i * φ z i := by
    intro i
    have hφi : Integrable fun z => φ z i :=
      (hpc i).continuous.integrable_of_hasCompactSupport (hpcc i)
    obtain ⟨mi, hmi⟩ := hFb i
    set K : ℝ := Real.exp ((((1 + d) * r) ^ 2) / 2 / h) * mi
    refine (hφi.bdd_mul (c := K) ?_ (Filter.Eventually.of_forall fun z => ?_))
    · have hce : Continuous fun z => Real.exp (capDepth x₀ d r η z / h) := by
        unfold capDepth; fun_prop
      exact (hce.measurable.mul (hFm i)).aestronglyMeasurable
    · by_cases hz : z ∈ lensCap x₀ d r η
      · have hz1 : ‖z‖ ≤ r := hz.1
        have hn : ‖z + d • x₀‖ ≤ (1 + d) * r := by
          calc ‖z + d • x₀‖ ≤ ‖z‖ + ‖d • x₀‖ := norm_add_le _ _
            _ = ‖z‖ + d * r := by rw [norm_smul, Real.norm_of_nonneg hd, hx]
            _ ≤ (1 + d) * r := by linarith
        have hcd : capDepth x₀ d r η z / h ≤ (((1 + d) * r) ^ 2) / 2 / h := by
          unfold capDepth
          refine div_le_div_of_nonneg_right ?_ hh0.le
          have : ‖z + d • x₀‖ ^ 2 ≤ ((1 + d) * r) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_nonneg ((1 + d) * r - η)]
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
        exact mul_le_mul (Real.exp_le_exp.2 hcd) (hmi z) (abs_nonneg _) (by positivity)
      · rw [hws z hz]
        have : 0 ≤ K := by
          have := (abs_nonneg (w z i)).trans (hmi z); positivity
        simpa using this
  have hpair : (∫ z, Real.exp (capDepth x₀ d r η z / h) * ⟪w z, φ z⟫_ℝ) =
      ∑ i, ∫ z, Real.exp (capDepth x₀ d r η z / h) * w z i * φ z i := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- combine
  set N : ℝ := (∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2
  have hbound : ∀ i : Fin 3, c * h ^ k *
      (∫ z, Real.exp (capDepth x₀ d r η z / h) * w z i * φ z i) ^ 2 ≤
        N * capForm euclidG euclidDg r₀ R x₀ d r η W h fun z => w z i := fun i =>
    (hcoer h hh _ (hFm i) (hFb i) (hFs i) _ (hpc i) (hpcc i)).trans
      (mul_le_mul_of_nonneg_right (h1_component_le hφ hφc i) (hQ i))
  rw [hpair, vecCapForm, Finset.mul_sum]
  have hsq := sq_sum_three_le fun i =>
    ∫ z, Real.exp (capDepth x₀ d r η z / h) * w z i * φ z i
  have hck : 0 ≤ c * h ^ k := by positivity
  calc c / 3 * h ^ k * (∑ i, ∫ z, Real.exp (capDepth x₀ d r η z / h) * w z i * φ z i) ^ 2
      ≤ c / 3 * h ^ k * (3 * ∑ i, (∫ z, Real.exp (capDepth x₀ d r η z / h) * w z i *
          φ z i) ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ∑ i, c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * w z i * φ z i) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hbound i

end MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D
