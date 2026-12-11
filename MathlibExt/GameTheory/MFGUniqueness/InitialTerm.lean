/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.CubeComparison
public import MathlibExt.Analysis.PDE.HeatSmoothing

/-!
# The initial term of the cube comparison: whole-space heat convolution

Rung V3d (part 2). For bounded continuous `z₀ : (Fin d → ℝ) → ℝ` let
`initTerm z₀ x t = ∫ y, z₀ y Γ_d(x - y, t)` be its whole-space heat convolution, defined through
`heatConvolution` of `MathlibExt.Analysis.PDE.HeatSmoothing` on `EuclideanSpace ℝ (Fin d)` and
transported to coordinates. We prove what `le_initial_add_faces` asks of its initial term:

* `initTerm_contDiffOn`: `C^∞` on `ℝᵈ × (0, ∞)` (so continuous, `Reg2` in space, differentiable in
  time);
* `initTerm_heat_eq`: `∂ₜ I = Δ I` in the coordinate form `divergence (grad ·)`, via
  `divergence_grad_comp_toE` (coordinate Laplacian of `h ∘ toE` = Mathlib's `Δ h`);
* `initTerm_nonneg` for `z₀ ≥ 0`;
* `initTerm_eq_integral_heatD`: `I(x, t) = ∫ y, z₀ y ∏ⱼ Γ₁(xⱼ - yⱼ, t)` (product form);
* `initTerm_bot_lower`: `I ≥ z₀(x₀) - ε` near `(x₀, 0)` at positive time, for `z₀ ≥ 0`
  (Gaussian window mass on a box, `integral_box_heat`, `window_lower_Ioo`).

Assembled: `le_heat_add_faces`, the cube comparison with no abstract term left:
`z ≤ Γ_t * z(·,0) + ∑_{faces} H` on `ball 0 R × (0, t₁]`.
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open scoped ContDiff
open MathlibExt.Probability.FokkerPlanck
open MathlibExt.Analysis.PDE.HeatKernel

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-- Coordinates to Euclidean space. -/
noncomputable abbrev toE (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm

@[simp] lemma toE_apply (v : Fin d → ℝ) (j : Fin d) : toE d v j = v j := rfl

lemma toE_single (k : Fin d) :
    toE d (Pi.single k 1) = EuclideanSpace.basisFun (Fin d) ℝ k := by
  classical
  ext j
  simp [EuclideanSpace.basisFun_apply]

/-! ### Coordinate Laplacian = Euclidean Laplacian -/

lemma pderiv_comp_toE {h : EuclideanSpace ℝ (Fin d) → ℝ} (k : Fin d) (y : Fin d → ℝ) :
    pderiv k (fun y => h (toE d y)) y =
      fderiv ℝ h (toE d y) (EuclideanSpace.basisFun (Fin d) ℝ k) := by
  unfold pderiv
  have := (toE d).comp_right_fderiv (f := h) (x := y)
  rw [show (fun y => h (toE d y)) = h ∘ (toE d) from rfl, this]
  simp

/-- For `h` of class `C²` on Euclidean space, the coordinate Laplacian of `h ∘ toE` is `Δ h`. -/
theorem divergence_grad_comp_toE {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (x : Fin d → ℝ) :
    divergence (grad fun y => h (toE d y)) x = Laplacian.laplacian h (toE d x) := by
  classical
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hb
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h b]
  unfold divergence grad
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdf : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : (fun y => pderiv k (fun y => h (toE d y)) y) =
      fun y => (fun q => fderiv ℝ h q (b k)) (toE d y) := by
    funext y; exact pderiv_comp_toE k y
  rw [h1, pderiv_comp_toE (h := fun q => fderiv ℝ h q (b k)) k x, iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply (hdf _) (differentiableAt_const _)]
  simp [hb, EuclideanSpace.basisFun_apply]

/-! ### The initial term -/

/-- The whole-space heat convolution of `z₀`, in coordinates. -/
noncomputable def initTerm (z0 : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  heatConvolution d (fun y => z0 ((toE d).symm y)) t (toE d x)

section Bounded

variable {z0 : (Fin d → ℝ) → ℝ} (hc : Continuous z0) {M : ℝ} (hM : ∀ y, |z0 y| ≤ M)
include hc hM

theorem initTerm_contDiffOn :
    ContDiffOn ℝ ∞ (fun q : (Fin d → ℝ) × ℝ => initTerm z0 q.1 q.2) (univ ×ˢ Ioi 0) := by
  have hs := heat_convolution_smooth d (g := fun y => z0 ((toE d).symm y))
    (hc.comp (toE d).symm.continuous).aestronglyMeasurable ⟨M, ae_of_all _ fun y => hM _⟩
  have hL : ContDiff ℝ ∞ (fun q : (Fin d → ℝ) × ℝ => (q.2, toE d q.1)) :=
    contDiff_snd.prodMk ((toE d).contDiff.comp contDiff_fst)
  exact hs.comp hL.contDiffOn fun q hq => ⟨hq.2, mem_univ _⟩

theorem initTerm_contDiffAt {x : Fin d → ℝ} {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun q : (Fin d → ℝ) × ℝ => initTerm z0 q.1 q.2) (x, t) :=
  (initTerm_contDiffOn hc hM).contDiffAt
    ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, ht⟩)

theorem initTerm_contDiff_space {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun y => initTerm z0 y t) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  exact ContDiffAt.comp (g := fun q : (Fin d → ℝ) × ℝ => initTerm z0 q.1 q.2)
    (f := fun y : Fin d → ℝ => (y, t)) y (initTerm_contDiffAt hc hM (x := y) ht)
    (contDiffAt_id.prodMk contDiffAt_const)

theorem initTerm_reg2 {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    Reg2 (fun y => initTerm z0 y t) x := by
  have h2 : ContDiff ℝ 2 (fun y => initTerm z0 y t) :=
    (initTerm_contDiff_space hc hM ht).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  refine ⟨Eventually.of_forall fun y => h2.differentiable (by norm_num) y, fun k => ?_⟩
  have hd : Differentiable ℝ (fderiv ℝ fun y => initTerm z0 y t) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact ((hd x).clm_apply (differentiableAt_const _))

theorem initTerm_differentiableAt_time {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (initTerm z0 x) t := by
  have h := (initTerm_contDiffAt hc hM (x := x) ht).differentiableAt (by simp)
  exact h.comp t (differentiableAt_const _ |>.prodMk differentiableAt_id)

theorem initTerm_heat_eq {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    deriv (initTerm z0 x) t = divergence (grad fun y => initTerm z0 y t) x := by
  have hheat := heat_convolution_satisfies_heat_equation d
    (g := fun y => z0 ((toE d).symm y))
    (hc.comp (toE d).symm.continuous).aestronglyMeasurable ⟨M, ae_of_all _ fun y => hM _⟩ ht
    (toE d x)
  have hh : ContDiff ℝ 2 (heatConvolution d (fun y => z0 ((toE d).symm y)) t) := by
    have h2 : ContDiff ℝ 2 (fun y => initTerm z0 y t) :=
      (initTerm_contDiff_space hc hM ht).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    exact h2.comp (toE d).symm.contDiff
  rw [show (fun y => initTerm z0 y t) =
    fun y => heatConvolution d (fun y => z0 ((toE d).symm y)) t (toE d y) from rfl,
    divergence_grad_comp_toE hh x]
  exact hheat

end Bounded

theorem initTerm_nonneg {z0 : (Fin d → ℝ) → ℝ} (hz0 : ∀ y, 0 ≤ z0 y) {t : ℝ} (ht : 0 < t)
    (x : Fin d → ℝ) : 0 ≤ initTerm z0 x t :=
  integral_nonneg fun _ => mul_nonneg (hz0 _) (heatKernel_pos ht _).le

/-! ### Product form of the kernel -/

theorem heatKernel_toE {t : ℝ} (ht : 0 < t) (v : Fin d → ℝ) :
    heatKernel (EuclideanSpace ℝ (Fin d)) t (toE d v) = heatD v t := by
  have hn : ‖toE d v‖ ^ 2 = ∑ j, v j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hsum : -(∑ j, v j ^ 2) / (4 * t) = ∑ j, -v j ^ 2 / (4 * t) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
  have hc : (4 * π * t) ^ (-(d : ℝ) / 2) = ((2 * √π)⁻¹ * (√t)⁻¹) ^ d := by
    have h4 : 0 ≤ 4 * π * t := by positivity
    have hs4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have hs : √(4 * π * t) = 2 * √π * √t := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hs4]
    rw [show -(d : ℝ) / 2 = (1 / 2) * (-(d : ℝ)) by ring, Real.rpow_mul h4,
      ← Real.sqrt_eq_rpow, hs, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow,
      mul_inv]
  unfold heatKernel heatD heat1
  rw [finrank_euclideanSpace_fin, hn, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, hc, hsum]

lemma volume_preserving_toE :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm

theorem integrable_heatD {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    Integrable (fun y => heatD (x - y) t) := by
  have hK := (integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) ht).comp_sub_left (toE d x)
  have := (volume_preserving_toE.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mpr hK
  refine this.congr (ae_of_all _ fun y => ?_)
  show heatKernel _ t (toE d x - toE d y) = heatD (x - y) t
  rw [← map_sub, heatKernel_toE ht]

theorem initTerm_eq_integral_heatD (z0 : (Fin d → ℝ) → ℝ) {t : ℝ} (ht : 0 < t)
    (x : Fin d → ℝ) : initTerm z0 x t = ∫ y : Fin d → ℝ, z0 y * heatD (x - y) t := by
  unfold initTerm heatConvolution
  rw [← volume_preserving_toE.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show z0 ((toE d).symm (toE d y)) * heatKernel _ t (toE d x - toE d y) = z0 y * heatD (x - y) t
  rw [← map_sub, heatKernel_toE ht, ContinuousLinearEquiv.symm_apply_apply]

/-! ### Attainment of the initial datum from below -/

theorem initTerm_bot_lower {z0 : (Fin d → ℝ) → ℝ} (hc : Continuous z0) {M : ℝ}
    (hM : ∀ y, |z0 y| ≤ M) (hz0 : ∀ y, 0 ≤ z0 y) (x0 : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (x0, (0 : ℝ)), 0 < q.2 → z0 x0 - ε ≤ initTerm z0 q.1 q.2 := by
  classical
  by_cases hsmall : z0 x0 ≤ ε
  · exact Eventually.of_forall fun q hq =>
      (sub_nonpos.mpr hsmall).trans (initTerm_nonneg hz0 hq _)
  push Not at hsmall
  set a := z0 x0 - ε / 2 with ha
  have ha0 : 0 < a := by linarith
  obtain ⟨η, hη, hηz⟩ : ∃ η > 0, ∀ y, dist y x0 < η → a ≤ z0 y := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hc x0 (ε / 2) (by linarith)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have := h y hy
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hw : Tendsto (fun τ => a * erfLike (η / 2 / (2 * √τ)) ^ d) (𝓝[>] 0)
      (𝓝 (a * 1 ^ d)) :=
    ((tendsto_erfLike_window (by positivity : 0 < η / 2)).pow d).const_mul a
  rw [one_pow, mul_one] at hw
  obtain ⟨τ0, hτ0, hτ0pos⟩ :=
    ((hw.eventually (lt_mem_nhds (show z0 x0 - ε < a by linarith))).and
      self_mem_nhdsWithin).exists
  have hU : ∀ᶠ q : (Fin d → ℝ) × ℝ in 𝓝 (x0, 0), dist q.1 x0 < η / 2 ∧ q.2 < τ0 := by
    have h1 : ∀ᶠ q : (Fin d → ℝ) × ℝ in 𝓝 (x0, 0), dist q.1 x0 < η / 2 :=
      (continuous_fst.tendsto (x0, (0 : ℝ))).eventually (ball_mem_nhds x0 (by positivity))
    have h2 : ∀ᶠ q : (Fin d → ℝ) × ℝ in 𝓝 (x0, 0), q.2 < τ0 :=
      (continuous_snd.tendsto (x0, (0 : ℝ))).eventually (gt_mem_nhds hτ0pos)
    exact h1.and h2
  filter_upwards [hU] with q hq hqt
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨x, t⟩ := q
  simp only at hq1 hq2 hqt ⊢
  set B : Set (Fin d → ℝ) := univ.pi fun j => Ioo (x0 j - η) (x0 j + η) with hB
  have hint : Integrable (fun y => z0 y * heatD (x - y) t) :=
    (integrable_heatD hqt x).bdd_mul hc.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hM y)
  have hBsub : ∀ y ∈ B, a ≤ z0 y := fun y hy => hηz y <| (dist_pi_lt_iff hη).mpr fun j => by
    have := hy j (mem_univ _)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [this.1, this.2]
  have hu : ∀ j, |x j - x0 j| ≤ η / 2 := fun j => by
    have := (dist_pi_lt_iff (by positivity)).mp hq1 j
    rw [Real.dist_eq] at this
    exact this.le
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun j => measurableSet_Ioo
  calc z0 x0 - ε ≤ a * erfLike (η / 2 / (2 * √τ0)) ^ d := hτ0.le
    _ ≤ a * ∏ j, ∫ y in Ioo (x0 j - η) (x0 j + η), heat1 (x j - y) t := by
        gcongr
        calc erfLike (η / 2 / (2 * √τ0)) ^ d = ∏ _j : Fin d, erfLike (η / 2 / (2 * √τ0)) := by
              simp
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => erfLike_nonneg (by positivity))
              fun j _ => window_lower_Ioo hη.le hqt hq2.le (hu j)
    _ = ∫ y in B, a * heatD (x - y) t := by
        rw [integral_const_mul, hB, ← integral_box_heat]
        rfl
    _ ≤ ∫ y in B, z0 y * heatD (x - y) t :=
        setIntegral_mono_on ((integrable_heatD hqt x).const_mul a).integrableOn
          hint.integrableOn hBm fun y hy =>
            mul_le_mul_of_nonneg_right (hBsub y hy) (heatD_nonneg _ _)
    _ ≤ ∫ y, z0 y * heatD (x - y) t :=
        setIntegral_le_integral hint
          (ae_of_all _ fun y => mul_nonneg (hz0 y) (heatD_nonneg _ _))
    _ = initTerm z0 x t := (initTerm_eq_integral_heatD z0 hqt x).symm

/-! ### The cube comparison with the heat convolution as initial term -/

section Assembly

variable {n : ℕ} {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}

/-- **Cube comparison, V3d complete.** A nonnegative pointwise subsolution `z` of the heat
equation, continuous on `ℝᵈ × [0, T]`, integrable on the `2d` face hyperplanes and with bounded
initial datum, satisfies `z ≤ Γ_t * z(·, 0) + ∑_{faces} H` on `ball 0 R × (0, t₁]`. -/
theorem le_heat_add_faces {t₁ : ℝ} (hR : 0 < R) (hT : 0 ≤ T) (ht1T : t₁ ≤ T)
    (hz0 : ∀ y s, 0 ≤ z y s)
    (hzc : ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2) (univ ×ˢ Icc 0 T))
    (hzx : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁, Reg2 (fun y => z y t) x)
    (hzt : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁, DifferentiableAt ℝ (z x) t)
    (hzsub : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁,
      deriv (z x) t ≤ divergence (grad fun y => z y t) x)
    (hz : AllFacesIntegrable R T z) {M : ℝ} (hM : ∀ y, |z y 0| ≤ M) :
    ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁,
      z x t ≤ initTerm (fun y => z y 0) x t + ∑ j, faceTerm R T z j x t := by
  have hc : Continuous fun y => z y 0 :=
    hzc.comp_continuous (continuous_id.prodMk continuous_const)
      fun y => ⟨mem_univ _, left_mem_Icc.2 hT⟩
  refine le_initial_add_faces hR ht1T hz0 hzc hzx hzt hzsub hz ?_ ?_ ?_ ?_ ?_ ?_
  · exact (initTerm_contDiffOn hc hM).continuousOn.mono fun q hq => ⟨mem_univ _, hq.2.1⟩
  · exact fun x _ t ht => initTerm_reg2 hc hM ht.1 x
  · exact fun x _ t ht => initTerm_differentiableAt_time hc hM ht.1 x
  · exact fun x _ t ht => initTerm_heat_eq hc hM ht.1 x
  · exact fun x _ t ht => initTerm_nonneg (fun y => hz0 y 0) ht.1 x
  · intro x0 _ ε hε
    filter_upwards [initTerm_bot_lower hc hM (fun y => hz0 y 0) x0 hε] with q hq hqD
    exact hq hqD.2.1

end Assembly

end MathlibExt.GameTheory.MFGUniqueness
