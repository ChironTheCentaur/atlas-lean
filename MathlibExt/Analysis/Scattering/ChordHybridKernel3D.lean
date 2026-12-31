/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordSheetKernel3D

/-!
# The hybrid form as a kernel form (`BR-13c-V2`)

The direction integral at each chart point of the ball is `∑ᵢ ∑ⱼ Fᵢ(x) kerInt_{ij}(x)`, where
`kerInt` integrates the cut amplitudes against the explicit factor `|ψ|⁻² J` off the diagonal.
These are measurable in `x` and bounded uniformly (the factor is `O(|y - x|⁻²)`, integrable in
`ℝ³`), so the sums come out of the outer integral, and on the ball `kerInt` is `V2`'s kernel.

## Main results

* `abs_integral_le_of_inv_sq`, `abs_kerInt_le`: the uniform bound.
* `stronglyMeasurable_kerInt`: measurability in the base point.
* `integral_sum_swap`: the sums out of the outer integral.
* `kernel_eq_kerInt`: `V2`'s kernel integral is `kerInt` on the ball.
* `direction_integral_eq`: the direction integral at one point, from the per-direction identity.
* `hybridCapForm_eq`: the hybrid form as `V2`'s kernel form.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ChordNoReentry3D
open MathlibExt.Analysis.Scattering.ChordLaunchUnique3D
open MathlibExt.Analysis.Scattering.ChordChartPart3D
open MathlibExt.Analysis.Scattering.ChordWindow3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.ChordAmpMatch3D
open MathlibExt.Analysis.Scattering.CapChartTangency3D

open MathlibExt.Analysis.Scattering.ChordLaunchChart3D
open MathlibExt.Analysis.Scattering.ChordKernelReg3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

open MathlibExt.Analysis.Scattering.ChordDirection3D
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

open MathlibExt.Analysis.Scattering.ChordSheetKernel3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordHybridKernel3D


/-- `|v|⁻²` is integrable on a ball of `ℝ³`. -/
lemma integrableOn_inv_sq_ball (r c : ℝ) :
    IntegrableOn (fun v : E3 => c * (‖v‖ ^ 2)⁻¹) (ball (0 : E3) r) := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun t : ℝ => c * (t ^ 2)⁻¹)]
  refine (integrableOn_const (μ := volume) (s := Ioo (0 : ℝ) r) (C := c)
    measure_Ioo_lt_top.ne).congr_fun (fun t ht => ?_) measurableSet_Ioo
  have : t ≠ 0 := ht.1.ne'
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  field_simp

/-- **A uniform bound for a kernel integral with an `|y - x|⁻²` singularity.** -/
lemma abs_integral_le_of_inv_sq {k : E3 → ℝ} {x x₁ : E3}
    {ρ₁ c : ℝ} (hc : 0 ≤ c) (hx : x ∈ ball x₁ ρ₁) (h0 : ∀ y ∉ ball x₁ ρ₁, k y = 0)
    (hb : ∀ y ∈ ball x₁ ρ₁, |k y| ≤ c * (‖y - x‖ ^ 2)⁻¹) :
    |∫ y, k y| ≤ ∫ v in ball (0 : E3) (2 * ρ₁), c * (‖v‖ ^ 2)⁻¹ := by
  set G0 : E3 → ℝ := (ball (0 : E3) (2 * ρ₁)).indicator fun v => c * (‖v‖ ^ 2)⁻¹
  have hG0 : Integrable G0 :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_inv_sq_ball _ c)
  have hle : ∀ y, ‖k y‖ ≤ G0 (y - x) := fun y => by
    by_cases hy : y ∈ ball x₁ ρ₁
    · have hyx : y - x ∈ ball (0 : E3) (2 * ρ₁) := by
        rw [mem_ball_zero_iff]
        calc ‖y - x‖ = dist y x := (dist_eq_norm _ _).symm
          _ ≤ dist y x₁ + dist x x₁ := dist_triangle_right _ _ _
          _ < ρ₁ + ρ₁ := add_lt_add (mem_ball.1 hy) (mem_ball.1 hx)
          _ = 2 * ρ₁ := by ring
      simp only [G0, indicator_of_mem hyx, Real.norm_eq_abs]
      exact hb y hy
    · rw [h0 y hy, norm_zero]
      exact indicator_nonneg (fun v _ => by positivity) _
  have h1 := norm_integral_le_of_norm_le (hG0.comp_sub_right x) (Eventually.of_forall hle)
  rw [Real.norm_eq_abs, integral_sub_right_eq_self (fun y => G0 y) x,
    integral_indicator measurableSet_ball] at h1
  exact h1


/-- **The sums come out of the outer integral**, for kernel integrals `K i j` that are measurable
and bounded and a field supported in a ball. -/
lemma integral_sum_swap {D : E3 → ℝ} (hD : Continuous D) {F : E3 → E3} (hFm : Measurable F)
    {m : ℝ} (hFb : ∀ x, ‖F x‖ ≤ m) {x₁ : E3} {ρ₁ : ℝ} (hF0 : ∀ x ∉ ball x₁ ρ₁, F x = 0)
    {K : Fin 3 → Fin 3 → E3 → ℝ} (hKm : ∀ i j, AEStronglyMeasurable (K i j) volume) {Mk : ℝ}
    (hKb : ∀ i j x, |K i j x| ≤ Mk) :
    ∫ x, Real.exp (D x) * (∑ i : Fin 3, ∑ j : Fin 3, F x i * K i j x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, Real.exp (D x) * F x i * K i j x := by
  obtain ⟨E, hE⟩ := (isCompact_closedBall x₁ ρ₁).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hD).continuousOn
  have hint : ∀ i j, Integrable fun x => Real.exp (D x) * F x i * K i j x := fun i j => by
    have hzero : (fun x => Real.exp (D x) * F x i * K i j x) =
        (closedBall x₁ ρ₁).indicator fun x => Real.exp (D x) * F x i * K i j x := by
      funext x
      by_cases hx : x ∈ closedBall x₁ ρ₁
      · rw [indicator_of_mem hx]
      · have hxb : x ∉ ball x₁ ρ₁ := fun h => hx (ball_subset_closedBall h)
        rw [indicator_of_notMem hx, hF0 x hxb]
        simp
    rw [hzero, integrable_indicator_iff measurableSet_closedBall]
    have hm : AEStronglyMeasurable (fun x => Real.exp (D x) * F x i * K i j x)
        volume :=
      (((Real.continuous_exp.comp hD).aestronglyMeasurable).mul
        ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable.comp
          hFm).aestronglyMeasurable).mul (hKm i j)
    refine Measure.integrableOn_of_bounded (M := E * m * Mk)
      (measure_closedBall_lt_top (x := x₁) (r := ρ₁)).ne hm ?_
    refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx => ?_)
    have h1 := hE x hx
    have h2 : |F x i| ≤ m := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (F x) i).trans (hFb x)
    have h3 := hKb i j x
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [Real.norm_eq_abs] at h1
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2))
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]


/-- The off-diagonal pairs of a ball. -/
def offDiag (x₁ : E3) (ρ₁ : ℝ) : Set (E3 × E3) :=
  {q | q.1 ∈ ball x₁ ρ₁ ∧ q.2 ∈ ball x₁ ρ₁ ∧ q.1 ≠ q.2}

lemma isOpen_offDiag (x₁ : E3) (ρ₁ : ℝ) : IsOpen (offDiag x₁ ρ₁) :=
  (isOpen_ball.preimage continuous_fst).inter
    ((isOpen_ball.preimage continuous_snd).inter (isOpen_ne_fun continuous_fst continuous_snd))

open Classical in
/-- The explicit factor `|ψ|⁻² J` of the kernel, on the off-diagonal pairs of the ball. -/
noncomputable def kerFac (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ) (x₁ : E3) (ρ₁ : ℝ)
    (q : E3 × E3) : ℝ :=
  (offDiag x₁ ρ₁).indicator (fun q => (‖(offDiag x₁ ρ₁).piecewise ψ 0 q‖ ^ 2)⁻¹ *
    (offDiag x₁ ρ₁).piecewise J 0 q) q

lemma kerFac_of_mem {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {x₁ : E3} {ρ₁ : ℝ} {q : E3 × E3}
    (hq : q ∈ offDiag x₁ ρ₁) : kerFac ψ J x₁ ρ₁ q = (‖ψ q‖ ^ 2)⁻¹ * J q := by
  classical
  simp [kerFac, hq]

lemma kerFac_of_notMem {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {x₁ : E3} {ρ₁ : ℝ} {q : E3 × E3}
    (hq : q ∉ offDiag x₁ ρ₁) : kerFac ψ J x₁ ρ₁ q = 0 := by
  classical
  simp [kerFac, hq]

lemma measurable_kerFac {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {x₁ : E3} {ρ₁ : ℝ}
    (hψ : ContinuousOn ψ (offDiag x₁ ρ₁)) (hJ : ContinuousOn J (offDiag x₁ ρ₁)) :
    Measurable (kerFac ψ J x₁ ρ₁) := by
  classical
  have hU := (isOpen_offDiag x₁ ρ₁).measurableSet
  have h1 : Measurable ((offDiag x₁ ρ₁).piecewise ψ 0) :=
    hψ.measurable_piecewise continuousOn_const hU
  have h2 : Measurable ((offDiag x₁ ρ₁).piecewise J 0) :=
    hJ.measurable_piecewise continuousOn_const hU
  exact (((h1.norm.pow_const 2).inv).mul h2).indicator hU

/-- The kernel integral of entry `(i, j)` with measurable amplitudes `A`. -/
noncomputable def kerInt (A : Bool → E3 × E3 → ℝ) (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ)
    (x₁ : E3) (ρ₁ : ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  ∫ y, (∑ b : Bool, A b (x, y)) * kerFac ψ J x₁ ρ₁ (x, y) * f y

lemma stronglyMeasurable_kerInt {A : Bool → E3 × E3 → ℝ} (hA : ∀ b, Measurable (A b))
    {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {x₁ : E3} {ρ₁ : ℝ}
    (hψ : ContinuousOn ψ (offDiag x₁ ρ₁)) (hJ : ContinuousOn J (offDiag x₁ ρ₁)) {f : E3 → ℝ}
    (hf : Measurable f) : StronglyMeasurable (kerInt A ψ J x₁ ρ₁ f) := by
  have h : Measurable fun q : E3 × E3 =>
      (∑ b : Bool, A b q) * kerFac ψ J x₁ ρ₁ q * f q.2 :=
    ((Finset.measurable_sum _ fun b _ => hA b).mul (measurable_kerFac hψ hJ)).mul
      (hf.comp measurable_snd)
  exact StronglyMeasurable.integral_prod_right' (f := fun q : E3 × E3 =>
    (∑ b : Bool, A b q) * kerFac ψ J x₁ ρ₁ q * f q.2) h.stronglyMeasurable

/-- **A uniform bound on the kernel integrals.** -/
lemma abs_kerInt_le {A : Bool → E3 × E3 → ℝ} {B : ℝ} (hB : ∀ b q, |A b q| ≤ B)
    {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {x₁ : E3} {ρ₁ CJ : ℝ}
    (hψlow : ∀ q ∈ offDiag x₁ ρ₁, ‖q.2 - q.1‖ ≤ 2 * ‖ψ q‖)
    (hCJ : 0 ≤ CJ) (hJb : ∀ q ∈ offDiag x₁ ρ₁, |J q| ≤ CJ) {f : E3 → ℝ} {m : ℝ}
    (hfb : ∀ y, |f y| ≤ m)
    (hf0 : ∀ y ∉ ball x₁ ρ₁, f y = 0) (x : E3) :
    |kerInt A ψ J x₁ ρ₁ f x| ≤
      ∫ v in ball (0 : E3) (2 * ρ₁), (2 * B * CJ * 4 * m) * (‖v‖ ^ 2)⁻¹ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB true 0)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hfb 0)
  have hc : 0 ≤ 2 * B * CJ * 4 * m := by positivity
  by_cases hx : x ∈ ball x₁ ρ₁
  · refine abs_integral_le_of_inv_sq hc hx (fun y hy => by rw [hf0 y hy, mul_zero])
      (fun y hy => ?_)
    by_cases hq : (x, y) ∈ offDiag x₁ ρ₁
    · rw [kerFac_of_mem hq]
      have hyx : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hq.2.2))
      have hl := hψlow _ hq
      simp only at hl
      have hψ0 : 0 < ‖ψ (x, y)‖ := by linarith
      have hinv : (‖ψ (x, y)‖ ^ 2)⁻¹ ≤ 4 * (‖y - x‖ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div,
          div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
        nlinarith [hl, norm_nonneg (y - x)]
      have hA2 : |∑ b : Bool, A b (x, y)| ≤ 2 * B := by
        rw [Fintype.sum_bool]
        exact (abs_add_le _ _).trans (by linarith [hB true (x, y), hB false (x, y)])
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg ‖ψ (x, y)‖))]
      calc |∑ b : Bool, A b (x, y)| * ((‖ψ (x, y)‖ ^ 2)⁻¹ * |J (x, y)|) * |f y|
          ≤ (2 * B) * ((4 * (‖y - x‖ ^ 2)⁻¹) * CJ) * m := by
            gcongr
            · exact hJb _ hq
            · exact hfb y
        _ = 2 * B * CJ * 4 * m * (‖y - x‖ ^ 2)⁻¹ := by ring
    · rw [kerFac_of_notMem hq, mul_zero, zero_mul, abs_zero]
      positivity
  · have h0 : kerInt A ψ J x₁ ρ₁ f x = 0 := by
      have : ∀ y, kerFac ψ J x₁ ρ₁ (x, y) = 0 := fun y =>
        kerFac_of_notMem fun h => hx h.1
      simp [kerInt, this]
    rw [h0, abs_zero]
    exact setIntegral_nonneg measurableSet_ball fun v _ => by positivity


section Cut

variable {G g : Form3D} {DΦ₂ : Weight} {e : OpenPartialHomeomorph E3 E3}
  {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3} {exitT : E3 → E3 → ℝ} {χ : ℝ → ℝ}

/-- On the ball holding the support of `F`, `V2`'s kernel integral is `kerInt` of the cut
amplitudes. -/
lemma kernel_eq_kerInt {x₁ x : E3} {ρ₁ h : ℝ} {J : E3 × E3 → ℝ} (hx : x ∈ ball x₁ ρ₁)
    (hψx : ψ (x, x) = 0) {F : E3 → E3} (hF0 : ∀ y ∉ ball x₁ ρ₁, F y = 0) (i j : Fin 3) :
    ∫ y, (∑ b : Bool, sheetKer χ x₁ 1 h x (ψ (x, y))
        (chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j (x, y) * J (x, y))) * F y j =
      kerInt (fun b => cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j) ψ J x₁ ρ₁ (fun y => F y j)
        x := by
  unfold kerInt
  congr 1
  funext y
  by_cases hy : y ∈ ball x₁ ρ₁
  · by_cases hxy : x = y
    · subst hxy
      have hq : (x, x) ∉ offDiag x₁ ρ₁ := fun h => h.2.2 rfl
      simp [sheetKer, hψx, kerFac_of_notMem hq]
    · have hq : (x, y) ∈ offDiag x₁ ρ₁ := ⟨hx, hy, hxy⟩
      rw [kerFac_of_mem hq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [sheetKer, cutAmp, hx, hy, ne_eq, hxy, not_false_eq_true, and_self, ite_true]
      ring
  · simp [hF0 y hy]


/-- **The direction integral at one chart point**, given the per-direction identity of
`ChordDirection3D` for every direction. -/
theorem direction_integral_eq (hg : SmoothMetric g) {x₁ x : E3} {ρ₁ ρ κ h : ℝ} (hρ : 0 < ρ)
    {r_in R : ℝ}
    (hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (x, w)) w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, 0 < expJac g φ (x, w))
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψ (x, expMap g φ (x, w)) = w) (hκ : 0 < κ)
    (hκg : ∀ u : E3, ‖u‖ = 1 → κ ≤ √(g x u u)) (hx : x ∈ ball x₁ ρ₁)
    (hsub : ∀ y ∈ ball x₁ ρ₁, ψ (x, y) ∈ ball (0 : E3) ρ ∧ expMap g φ (x, ψ (x, y)) = y)
    (hψx : ψ (x, x) = 0) {B : ℝ}
    (hA : ∀ b i j, Measurable (cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j))
    (hB : ∀ b i j q, |cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j q| ≤ B) {F : E3 → E3}
    (hFm : Measurable F) {m : ℝ} (hFb : ∀ y, ‖F y‖ ≤ m) (hF0 : ∀ y ∉ ball x₁ ρ₁, F y = 0)
    (hdir : ∀ w : Dir,
      inner ℝ (F x) (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁ ρ₁ h x w
        (vecChordTransform G (metricDeriv G) DΦ₂ r_in R (pullField e F) (e.symm x)
          (chartLaunch e g x w))) =
      ∑ i : Fin 3, ∑ j : Fin 3, F x i * (√(g x w w))⁻¹ *
        ((∫ u in Ioo 0 (√(g x w w) * ρ), cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h true i j
              (x, expMap g φ (x, u • launch g x w)) * F (expMap g φ (x, u • launch g x w)) j) +
          ∫ u in Ioo 0 (√(g x w w) * ρ), cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h false i j
              (x, expMap g φ (x, (-u) • launch g x w)) *
            F (expMap g φ (x, (-u) • launch g x w)) j)) :
    ∫ w : Dir, inner ℝ (F x) (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁ ρ₁ h x w
        (vecChordTransform G (metricDeriv G) DΦ₂ r_in R (pullField e F) (e.symm x)
          (chartLaunch e g x w))) ∂(volume : Measure E3).toSphere =
      ∑ i : Fin 3, ∑ j : Fin 3, F x i *
        kerInt (fun b => cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j) ψ
          (fun q => (expJac g φ (q.1, ψ q))⁻¹) x₁ ρ₁ (fun y => F y j) x := by
  rw [integral_congr_ae (Eventually.of_forall hdir)]
  rw [sphere_sheets_eq_kernel hg hρ hd hJ hinv hκ (fun ω => hκg ω (by simp)) hA hB hFm hFb]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [kernel_integral_eq (e := e) hd hinv hκg hκ hx hsub hψx hF0 i j]
  exact congrArg (F x i * ·)
    (kernel_eq_kerInt (J := fun q => (expJac g φ (q.1, ψ q))⁻¹) hx hψx hF0 i j)


lemma continuous_capDepth (x₁ : E3) (d r η h : ℝ) :
    Continuous fun x => 2 * capDepth x₁ d r η x / h := by
  unfold capDepth
  fun_prop

/-- **The hybrid form is the kernel form**, given the direction integral at every point of the
ball holding the support of `F` as `kerInt` of the cut amplitudes. -/
theorem hybridCapForm_eq {x₁ : E3} {ρ ρ₁ η h : ℝ} {r_in R : ℝ} {J : E3 × E3 → ℝ}
    {F : E3 → E3} (hFm : Measurable F) {m : ℝ} (hFb : ∀ y, ‖F y‖ ≤ m)
    (hF0 : ∀ y ∉ ball x₁ ρ₁, F y = 0) {B : ℝ}
    (hA : ∀ b i j, Measurable (cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j))
    (hB : ∀ b i j q, |cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j q| ≤ B)
    (hψc : ContinuousOn ψ (offDiag x₁ ρ₁)) (hJc : ContinuousOn J (offDiag x₁ ρ₁))
    (hψlow : ∀ q ∈ offDiag x₁ ρ₁, ‖q.2 - q.1‖ ≤ 2 * ‖ψ q‖) {CJ : ℝ} (hCJ : 0 ≤ CJ)
    (hJb : ∀ q ∈ offDiag x₁ ρ₁, |J q| ≤ CJ) (hψx : ∀ x ∈ ball x₁ ρ₁, ψ (x, x) = 0)
    (hpt : ∀ x ∈ ball x₁ ρ₁,
      ∫ w : Dir, inner ℝ (F x) (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁ ρ₁ h x w
        (vecChordTransform G (metricDeriv G) DΦ₂ r_in R (pullField e F) (e.symm x)
          (chartLaunch e g x w))) ∂(volume : Measure E3).toSphere =
      ∑ i : Fin 3, ∑ j : Fin 3, F x i *
        kerInt (fun b => cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j) ψ J x₁ ρ₁
          (fun y => F y j) x) :
    hybridCapForm G (metricDeriv G) DΦ₂ r_in R e g x₁ ρ η
        (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁ ρ₁) h F =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, Real.exp (2 * capDepth x₁ 1 ρ η x / h) * F x i *
        ∫ y, (∑ b : Bool, sheetKer χ x₁ 1 h x (ψ (x, y))
          (chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j (x, y) * J (x, y))) * F y j := by
  have hfm : ∀ j : Fin 3, Measurable fun y => F y j := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.measurable.comp hFm
  have hfb : ∀ (j : Fin 3) y, |F y j| ≤ m := fun j y => by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (F y) j).trans (hFb y)
  have h1 : ∀ x, ∫ w : Dir, inner ℝ (F x) (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁
      ρ₁ h x w (vecChordTransform G (metricDeriv G) DΦ₂ r_in R (pullField e F) (e.symm x)
          (chartLaunch e g x w))) ∂(volume : Measure E3).toSphere =
      ∑ i : Fin 3, ∑ j : Fin 3, F x i *
        kerInt (fun b => cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j) ψ J x₁ ρ₁
          (fun y => F y j) x := fun x => by
    by_cases hx : x ∈ ball x₁ ρ₁
    · exact hpt x hx
    · simp [hF0 x hx]
  unfold hybridCapForm
  simp_rw [h1]
  rw [integral_sum_swap (continuous_capDepth x₁ 1 ρ η h) hFm hFb hF0
    (K := fun i j => kerInt (fun b => cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j) ψ J x₁ ρ₁
      (fun y => F y j))
    (fun i j =>
      (stronglyMeasurable_kerInt (fun b => hA b i j) hψc hJc (hfm j)).aestronglyMeasurable)
    (fun i j x => abs_kerInt_le (fun b => hB b i j) hψlow hCJ hJb (hfb j)
      (fun y hy => by simp [hF0 y hy]) x)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball x₁ ρ₁
  · simp only
    rw [kernel_eq_kerInt hx (hψx x hx) hF0 i j]
  · simp [hF0 x hx]

end Cut

end MathlibExt.Analysis.Scattering.ChordHybridKernel3D
