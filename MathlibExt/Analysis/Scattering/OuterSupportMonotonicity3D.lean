/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RungeOuterSupport3D
public import MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D

/-!
# Localized potentials in the outer region and the outer-support monotonicity test (3D)

Let `O` be an open preconnected set that reaches outside the closed cube `Q̄_L` (the *outer
region* of an inclusion: the conductivity `σ` equals `1` a.e. on `O`).

* `localized_potentials_outer_3D_H1`: if `M` has positive measure in a ball `B(x₀, r)` with
  `B̄(x₀, 3r) ⊆ O ∩ Q_L°`, and `N ⊆ ℝ³ \ O`, there are `C²` boundary data whose background
  (`σ₀ = 1`) lifts have energy `→ ∞` in `M` and `→ 0` in `N`. Built from Runge density
  (`RungeOuterSupport3D.runge_density`) with the outer region `O \ B̄(x₀, r)`, which stays
  preconnected (`isPreconnected_diff_closedBall`), approximating `t · χ · x₀-coordinate`
  (`χ` a smooth bump equal to `1` near `B̄(x₀, r)`).
* `monotonicity_test_fails_of_outer`: the monotonicity test `Λ_{1 + α χ_B} ≤ Λ_σ` fails as soon as
  `B` has positive measure in such a ball.
* `monotonicity_test_null_outer`: a passing test set is a.e. outside `O`.
* `monotonicity_shape_outer_support_3D_H1`: with the test passing inside the inclusion
  (`monotonicity_test_passes_of_subset`), the union of passing sets is the *outer support*
  (the complement of the outer region) up to null sets.
* `outer_support_two_balls_witness`: for two disjoint balls the outer region is the complement
  of their closures, so the test detects points of the convex hull as outside the inclusion
  (the convex-hull result of `MonotonicityInclusionDetection3D` cannot).

## Attribution

Localized potentials: Gebauer (2008); outer-support characterization by monotonicity: Harrach and
Ullrich (2013, SIAM J. Math. Anal. 45). The route through `runge_density` with a carved-out
ball, and all proofs, are our own.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.OuterSupportMonotonicity3D

/-- `ℝ⁴`, the jet space `(u, ∂₀u, ∂₁u, ∂₂u)`. -/
local notation "E4" => EuclideanSpace ℝ (Fin 4)

open MeasureTheory Filter Topology Real Matrix Set Metric
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D

/-! ## 1. Carving a ball out of a connected open set -/

/-- If `O ⊆ U ∪ W` with `U ⊆ O`, `U, W` open, `O` preconnected and `U ∩ W` preconnected, then
`U` is preconnected. -/
theorem isPreconnected_of_open_cover {X : Type*} [TopologicalSpace X] {O U W : Set X}
    (hO : IsPreconnected O) (hU : IsOpen U) (hW : IsOpen W) (hUO : U ⊆ O) (hcov : O ⊆ U ∪ W)
    (hS : IsPreconnected (U ∩ W)) : IsPreconnected U := by
  intro P₁ P₂ h1 h2 hUP ⟨a, haU, haP⟩ ⟨b, hbU, hbP⟩
  by_contra hne
  have hdisj : ∀ x ∈ U, x ∈ P₁ → x ∈ P₂ → False := fun x hx h1x h2x =>
    hne ⟨x, hx, h1x, h2x⟩
  have key : ∀ {P Q : Set X}, IsOpen P → IsOpen Q → U ⊆ P ∪ Q →
      (∀ x ∈ U, x ∈ P → x ∈ Q → False) → (U ∩ P).Nonempty → (U ∩ Q).Nonempty →
      (∀ x ∈ U ∩ W, x ∉ Q) → False := by
    intro P Q hP hQ hUPQ hd ⟨p, hpU, hpP⟩ ⟨q, hqU, hqQ⟩ hSQ
    obtain ⟨x, -, hx1, hx2⟩ := hO ((P ∩ U) ∪ W) (Q ∩ U) ((hP.inter hU).union hW) (hQ.inter hU)
      (fun x hx => by
        by_cases hxW : x ∈ W
        · exact Or.inl (Or.inr hxW)
        · have hxU : x ∈ U := (hcov hx).resolve_right hxW
          rcases hUPQ hxU with h | h
          · exact Or.inl (Or.inl ⟨h, hxU⟩)
          · exact Or.inr ⟨h, hxU⟩)
      ⟨p, hUO hpU, Or.inl ⟨hpP, hpU⟩⟩ ⟨q, hUO hqU, hqQ, hqU⟩
    rcases hx1 with ⟨hxP, hxU⟩ | hxW
    · exact hd x hxU hxP hx2.1
    · exact hSQ x ⟨hx2.2, hxW⟩ hx2.1
  by_cases hS2 : ∃ x ∈ U ∩ W, x ∈ P₂
  · by_cases hS1 : ∃ x ∈ U ∩ W, x ∈ P₁
    · obtain ⟨y, hyS, hy1⟩ := hS1
      obtain ⟨z, hzS, hz2⟩ := hS2
      obtain ⟨x, hxS, hx1, hx2⟩ :=
        hS P₁ P₂ h1 h2 (fun x hx => hUP hx.1) ⟨y, hyS, hy1⟩ ⟨z, hzS, hz2⟩
      exact hdisj x hxS.1 hx1 hx2
    · push Not at hS1
      exact key h2 h1 (fun x hx => (hUP hx).symm) (fun x hx h₁ h₂ => hdisj x hx h₂ h₁)
        ⟨b, hbU, hbP⟩ ⟨a, haU, haP⟩ hS1
  · push Not at hS2
    exact key h1 h2 hUP hdisj ⟨a, haU, haP⟩ ⟨b, hbU, hbP⟩ hS2

/-- The open shell `{r₁ < |x - x₀| < r₂}` of `ℝ³` (`0 ≤ r₁`) is preconnected. (Same route as
`IsakovTopology3D.isPreconnected_shell`, recentred.) -/
theorem isPreconnected_shell_at (x₀ : R3) {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) :
    IsPreconnected (ball x₀ r₂ \ closedBall x₀ r₁) := by
  have hrank : 1 < Module.rank ℝ R3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num
  have himg : ball x₀ r₂ \ closedBall x₀ r₁ =
      (fun q : R3 × ℝ => x₀ + q.2 • q.1) '' (sphere (0 : R3) 1 ×ˢ Ioo r₁ r₂) := by
    ext x
    simp only [Set.mem_sdiff, mem_ball, mem_closedBall, not_le, mem_image, mem_prod,
      mem_sphere_zero_iff_norm, mem_Ioo, Prod.exists, dist_eq_norm]
    constructor
    · rintro ⟨h2, h1⟩
      have hx : 0 < ‖x - x₀‖ := h0.trans_lt h1
      refine ⟨‖x - x₀‖⁻¹ • (x - x₀), ‖x - x₀‖, ⟨?_, h1, h2⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']
      · rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul, add_sub_cancel]
    · rintro ⟨v, r, ⟨hv, h1, h2⟩, rfl⟩
      have hr : 0 ≤ r := h0.trans h1.le
      rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
      exact ⟨h2, h1⟩
  rw [himg]
  exact ((isPreconnected_sphere hrank 0 1).prod isPreconnected_Ioo).image _
    (continuous_const.add (continuous_snd.smul continuous_fst)).continuousOn

/-- **Carving a ball keeps a connected open set connected (in `ℝ³`).** -/
theorem isPreconnected_diff_closedBall {O : Set R3} (hO : IsOpen O) (hOc : IsPreconnected O)
    {x₀ : R3} {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ < r₂) (hball : ball x₀ r₂ ⊆ O) :
    IsPreconnected (O \ closedBall x₀ r₁) := by
  refine isPreconnected_of_open_cover (W := ball x₀ r₂) hOc (hO.sdiff isClosed_closedBall)
    isOpen_ball sdiff_subset ?_ ?_
  · intro x hx
    by_cases h : x ∈ closedBall x₀ r₁
    · exact Or.inr (mem_ball.mpr ((mem_closedBall.mp h).trans_lt h12))
    · exact Or.inl ⟨hx, h⟩
  · have : (O \ closedBall x₀ r₁) ∩ ball x₀ r₂ = ball x₀ r₂ \ closedBall x₀ r₁ := by
      ext x; constructor
      · rintro ⟨⟨_, h⟩, h2⟩; exact ⟨h2, h⟩
      · rintro ⟨h2, h⟩; exact ⟨⟨hball h2, h⟩, h2⟩
    rw [this]; exact isPreconnected_shell_at x₀ h0

/-! ## 2. Energy comparison on the approximation region -/

lemma gradDot_le_two_mul_add {L : ℝ} (u v : H1Box3 L) (x : R3) :
    gradDot u u x ≤ 2 * gradDot v v x +
      2 * ‖((u.1 x : E4) - v.1 x)‖ ^ 2 := by
  have hn : ‖((u.1 x : E4) - v.1 x)‖ ^ 2 =
      ∑ k : Fin 4, ((u.1 x : E4) k - (v.1 x : E4) k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hn, Fin.sum_univ_succ]
  unfold gradDot h1Grad
  have h0 : 0 ≤ ((u.1 x : E4) 0 - (v.1 x : E4) 0) ^ 2 :=
    sq_nonneg _
  have hle : ∑ i : Fin 3, (u.1 x : E4) i.succ *
      (u.1 x : E4) i.succ ≤ ∑ i : Fin 3,
      (2 * ((v.1 x : E4) i.succ * (v.1 x : E4) i.succ) +
        2 * ((u.1 x : E4) i.succ -
          (v.1 x : E4) i.succ) ^ 2) :=
    Finset.sum_le_sum fun i _ => by
      nlinarith [sq_nonneg ((u.1 x : E4) i.succ -
        2 * (v.1 x : E4) i.succ)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
  nlinarith

/-- `E_S(u) ≤ 2 E_S(v) + 2 ∫_{Q_L \ V} ‖(u, ∇u) - (v, ∇v)‖²` for `S ⊆ Vᶜ`. -/
theorem regionEnergy_le_two_mul_add {L : ℝ} (hL : 0 < L) {S V : Set R3} (hS : MeasurableSet S)
    (hV : MeasurableSet V) (hSV : S ⊆ Vᶜ) (u v : H1Box3 L) :
    regionEnergy L S u ≤ 2 * regionEnergy L S v +
      2 * ∫ x in boxSetND b3 L \ V, ‖((u.1 x : E4) - v.1 x)‖ ^ 2 := by
  set f : R3 → ℝ := fun x => ‖((u.1 x : E4) - v.1 x)‖ ^ 2 with hf
  have hfi : Integrable f (μBox3 L) := by
    have hm : MemLp (fun x => ((u.1 x : E4) - v.1 x)) 2 (μBox3 L) :=
      (Lp.memLp (u.1 : H1Ambient L)).sub (Lp.memLp (v.1 : H1Ambient L))
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hK : ∀ᵐ x ∂(μBox3 L), |indWeight S x| ≤ 1 := Eventually.of_forall fun x => by
    rw [abs_of_nonneg (indWeight_nonneg S x)]; exact indWeight_le_one S x
  have hwm := (measurable_indWeight hS).aestronglyMeasurable (μ := μBox3 L)
  have hμ : ∫ x in boxSetND b3 L \ V, f x = ∫ x, Vᶜ.indicator f x ∂(μBox3 L) := by
    rw [integral_indicator hV.compl, Measure.restrict_restrict hV.compl, Set.sdiff_eq,
      Set.inter_comm]
  rw [hμ, regionEnergy_eq, regionEnergy_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_weight_gradDot hL hwm hK v v).const_mul 2)
      ((hfi.indicator hV.compl).const_mul 2)]
  refine integral_mono_ae (integrable_weight_gradDot hL hwm hK u u)
    (((integrable_weight_gradDot hL hwm hK v v).const_mul 2).add
      ((hfi.indicator hV.compl).const_mul 2)) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S
  · have hxV : x ∈ Vᶜ := hSV hx
    simp only [indWeight, Set.indicator_of_mem hx, Set.indicator_of_mem hxV, one_mul]
    exact gradDot_le_two_mul_add u v x
  · have hfx : 0 ≤ Vᶜ.indicator f x := Set.indicator_nonneg (fun y _ => sq_nonneg _) x
    simp only [indWeight, Set.indicator_of_notMem hx, zero_mul, mul_zero, zero_add]
    linarith

/-! ## 3. The target potential `t χ x₁` -/

/-- The first coordinate as a continuous linear functional. -/
noncomputable def ell0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)

/-- A smooth bump equal to `1` on `B̄(x₀, 2r)` and supported in `B̄(x₀, 3r)`. -/
noncomputable def bump3 (x₀ : R3) {r : ℝ} (hr : 0 < r) : ContDiffBump x₀ :=
  ⟨2 * r, 3 * r, by positivity, by linarith⟩

/-- The target potential `t χ(x) x₁`: equal to `t x₁` near `B̄(x₀, r)`, zero far away. -/
noncomputable def targetPot (x₀ : R3) {r : ℝ} (hr : 0 < r) (t : ℝ) : R3 → ℝ :=
  fun x => t * (bump3 x₀ hr x * ell0 x)

section Target

variable (x₀ : R3) {r : ℝ} (hr : 0 < r) (t : ℝ)

lemma contDiff_targetPot : ContDiff ℝ 3 (targetPot x₀ hr t) :=
  contDiff_const.mul ((bump3 x₀ hr).contDiff.mul ell0.contDiff)

lemma tsupport_targetPot_subset : tsupport (targetPot x₀ hr t) ⊆ closedBall x₀ (3 * r) := by
  have h : tsupport (bump3 x₀ hr) = closedBall x₀ (3 * r) := (bump3 x₀ hr).tsupport_eq
  rw [← h]
  refine closure_mono fun x hx => ?_
  intro h0; apply hx; simp [targetPot, h0]

lemma targetPot_eventuallyEq {y : R3} (hy : y ∈ ball x₀ (2 * r)) :
    targetPot x₀ hr t =ᶠ[𝓝 y] fun z => t * ell0 z := by
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  have : bump3 x₀ hr z = 1 := (bump3 x₀ hr).one_of_mem_closedBall (ball_subset_closedBall hz)
  simp [targetPot, this]

lemma gradVec_targetPot_of_mem {y : R3} (hy : y ∈ ball x₀ (2 * r)) (j : Fin 3) :
    gradVec (targetPot x₀ hr t) y j = t * ell0 (EuclideanSpace.single j 1) := by
  have h := (targetPot_eventuallyEq x₀ hr t hy).fderiv_eq (𝕜 := ℝ)
  have hlin : (fun z => t * ell0 z) = ⇑(t • ell0) := by funext z; simp
  rw [hlin, ContinuousLinearMap.fderiv] at h
  simp [gradVec, h]

lemma ell0_single (j : Fin 3) :
    ell0 (EuclideanSpace.single j (1 : ℝ)) = if j = 0 then 1 else 0 := by
  simp [ell0, EuclideanSpace.single, eq_comm]

lemma tsupport_pd_subset {φ : R3 → ℝ} (j : Fin 3) : tsupport (pd φ j) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => support_fderiv_subset ℝ fun h => hx ?_) (isClosed_tsupport _)
  simp [pd, gradVec, h]

lemma contDiff_pd_targetPot (j : Fin 3) : ContDiff ℝ 2 (pd (targetPot x₀ hr t) j) := by
  unfold pd gradVec
  exact ((contDiff_targetPot x₀ hr t).fderiv_right (m := 2) (by norm_num)).clm_apply
    contDiff_const

/-- `∂_i ∂_j (t χ x₁) = 0` near `B̄(x₀, r)` and outside `B̄(x₀, 3r)`. -/
lemma gradVec_pd_targetPot_eq_zero {x : R3} (hx : x ∈ ball x₀ (2 * r) ∨ x ∉ closedBall x₀ (3 * r))
    (i j : Fin 3) : gradVec (pd (targetPot x₀ hr t) j) x i = 0 := by
  rcases hx with hx | hx
  · have hc : pd (targetPot x₀ hr t) j =ᶠ[𝓝 x] fun _ => t * ell0 (EuclideanSpace.single j 1) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      exact gradVec_targetPot_of_mem x₀ hr t hz j
    have h := hc.fderiv_eq (𝕜 := ℝ)
    simp [gradVec, h]
  · have : x ∉ tsupport (pd (targetPot x₀ hr t) j) := fun h =>
      hx (tsupport_targetPot_subset x₀ hr t (tsupport_pd_subset j h))
    rw [gradVec_eq_zero_of_not_mem_tsupport this]; rfl

end Target

/-- The background `1` is the identity matrix. -/
lemma isoMat3_one_apply (x : R3) : isoMat3 (fun _ => (1 : ℝ)) x = 1 := by
  simp [isoMat3]

/-- **The target potential is harmonic away from the carved outer region.** -/
theorem isHarmonicOffOuter_targetPot {L : ℝ} (hL : 0 < L) {O : Set R3} {x₀ : R3} {r : ℝ}
    (hr : 0 < r) (hball : closedBall x₀ (3 * r) ⊆ O ∩ openBox3 L) (t : ℝ) :
    IsHarmonicOffOuter hL (isoMat3 fun _ => 1) (O \ closedBall x₀ r)
      (embH1 L hL (targetPot x₀ hr t) ((contDiff_targetPot x₀ hr t).of_le (by norm_num))) := by
  intro e _ hjet
  set φ := targetPot x₀ hr t with hφ
  have hφ1 : ContDiff ℝ 1 φ := (contDiff_targetPot x₀ hr t).of_le (by norm_num)
  have hvan : ∀ j, VanishesBoxBdryR L (pd φ j) := fun j => vanishesBoxBdryR_of_tsupport
    ((tsupport_pd_subset j).trans ((tsupport_targetPot_subset x₀ hr t).trans
      (hball.trans inter_subset_right)))
  have hzero : ∀ x, x ∉ O \ closedBall x₀ r → ∀ i j : Fin 3, gradVec (pd φ j) x i = 0 := by
    intro x hx i j
    refine gradVec_pd_targetPot_eq_zero x₀ hr t ?_ i j
    by_cases hxO : x ∈ O
    · have hxr : x ∈ closedBall x₀ r := by
        by_contra h; exact hx ⟨hxO, h⟩
      exact Or.inl (mem_ball.mpr ((mem_closedBall.mp hxr).trans_lt (by linarith)))
    · exact Or.inr fun h => hxO (hball h).1
  have hterm : ∀ j : Fin 3,
      ∫ x, (e.1 x : E4) j.succ * gradVec φ x j ∂(μBox3 L) = 0 := by
    intro j
    have hm := e.2 (pd φ j) (contDiff_pd_targetPot x₀ hr t j) (hvan j) j
    rw [MeasureTheory.L2.inner_def] at hm
    refine (integral_congr_ae ?_).trans hm
    dsimp only [ibpTestLp]
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_ibpTestVec
      ((contDiff_pd_targetPot x₀ hr t j).of_le (by norm_num)) j)).coeFn_toLp, hjet] with x hx hj
    rw [hx, inner_ibpTestVec]
    have h0 : (e.1 x : E4) 0 * gradVec (pd φ j) x j = 0 := by
      by_cases hxV : x ∈ O \ closedBall x₀ r
      · rw [hj hxV]; simp
      · rw [hzero x hxV j j, mul_zero]
    rw [h0, zero_add]; rfl
  rw [h1AnisoBilin_isoMat3]
  have hsum : ∫ x, (1 : ℝ) * gradDot (embH1 L hL φ hφ1) e x ∂(μBox3 L) =
      ∫ x, ∑ j : Fin 3, (e.1 x : E4) j.succ * gradVec φ x j ∂(μBox3 L) := by
    refine integral_congr_ae ?_
    dsimp only [embH1]
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hφ1)).coeFn_toLp] with x hx
    simp only [one_mul, gradDot, h1Grad]
    rw [hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [jet4, mul_comm]
  rw [hsum, integral_finsetSum _ (fun j _ => integrable_coord_mul e.1 j.succ
    (continuous_gradVec_coord_h1 hφ1 j))]
  simp [hterm]

/-- Energy of the target potential in a set inside `B(x₀, 2r)`: `t² |M|`. -/
theorem regionEnergy_targetPot_of_subset {L : ℝ} (hL : 0 < L) {x₀ : R3} {r : ℝ} (hr : 0 < r)
    (t : ℝ) {M : Set R3} (hM : MeasurableSet M) (hMb : M ⊆ ball x₀ (2 * r)) :
    regionEnergy L M (embH1 L hL (targetPot x₀ hr t)
      ((contDiff_targetPot x₀ hr t).of_le (by norm_num))) = t ^ 2 * (μBox3 L).real M := by
  have hφ1 : ContDiff ℝ 1 (targetPot x₀ hr t) := (contDiff_targetPot x₀ hr t).of_le (by norm_num)
  rw [regionEnergy_eq]
  have hae : (fun x => indWeight M x * gradDot (embH1 L hL (targetPot x₀ hr t) hφ1)
      (embH1 L hL (targetPot x₀ hr t) hφ1) x) =ᵐ[μBox3 L] M.indicator fun _ => t ^ 2 := by
    dsimp only [embH1]
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hφ1)).coeFn_toLp] with x hx
    simp only [gradDot, h1Grad]
    rw [hx]
    by_cases hxM : x ∈ M
    · simp only [indWeight, Set.indicator_of_mem hxM, one_mul]
      simp only [jet4, WithLp.ofLp_toLp, Fin.cases_succ]
      simp_rw [gradVec_targetPot_of_mem x₀ hr t (hMb hxM), ell0_single]
      simp; ring
    · simp [indWeight, Set.indicator_of_notMem hxM]
  rw [integral_congr_ae hae, integral_indicator_const _ hM, smul_eq_mul, mul_comm]

/-- The target potential has no energy outside `B̄(x₀, 3r)`. -/
theorem regionEnergy_targetPot_of_disjoint {L : ℝ} (hL : 0 < L) {x₀ : R3} {r : ℝ} (hr : 0 < r)
    (t : ℝ) {N : Set R3} (hN : ∀ x ∈ N, x ∉ closedBall x₀ (3 * r)) :
    regionEnergy L N (embH1 L hL (targetPot x₀ hr t)
      ((contDiff_targetPot x₀ hr t).of_le (by norm_num))) = 0 := by
  have hφ1 : ContDiff ℝ 1 (targetPot x₀ hr t) := (contDiff_targetPot x₀ hr t).of_le (by norm_num)
  rw [regionEnergy_eq]
  refine integral_eq_zero_of_ae ?_
  dsimp only [embH1]
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hφ1)).coeFn_toLp] with x hx
  simp only [gradDot, h1Grad]
  rw [hx]
  by_cases hxN : x ∈ N
  · have : x ∉ tsupport (targetPot x₀ hr t) := fun h =>
      hN x hxN (tsupport_targetPot_subset x₀ hr t h)
    have hg := gradVec_eq_zero_of_not_mem_tsupport this
    simp [jet4, hg]
  · simp [indWeight, Set.indicator_of_notMem hxN]

/-! ## 4. Localized potentials in the outer region -/

/-- **Localized potentials in the outer region (3D, `H¹`).** `O` open, preconnected, reaching
outside the closed cube; `M` measurable with positive measure in `B(x₀, r)`, where
`B̄(x₀, 3r) ⊆ O ∩ Q_L°`; `N` disjoint from `O`. Then there are `C²` boundary data whose
background-`1` lifts have energy `→ ∞` in `M` and `→ 0` in `N`. -/
theorem localized_potentials_outer_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hc : c_min ≤ 1) (hC : 1 ≤ C_max) {O : Set R3} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hOout : (O \ closedBox3 L).Nonempty) {x₀ : R3} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ (3 * r) ⊆ O ∩ openBox3 L) {M N : Set R3} (hM : MeasurableSet M)
    (hMpos : 0 < μBox3 L (M ∩ ball x₀ r)) (hN : MeasurableSet N) (hNO : ∀ x ∈ N, x ∉ O) :
    ∃ g : ℕ → R3 → ℝ, ∃ hg : ∀ n, ContDiff ℝ 2 (g n),
      Tendsto (fun n => regionEnergy L M (weakAnisoDirichletLiftMeas hL hc_min
        (isMeasurableAnisoElliptic_one hc hC) (embH1 L hL (g n) ((hg n).of_le (by norm_num)))))
        atTop atTop ∧
      Tendsto (fun n => regionEnergy L N (weakAnisoDirichletLiftMeas hL hc_min
        (isMeasurableAnisoElliptic_one hc hC) (embH1 L hL (g n) ((hg n).of_le (by norm_num)))))
        atTop (𝓝 0) := by
  have hE1 : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 fun _ => 1) :=
    isMeasurableAnisoElliptic_one hc hC
  set V : Set R3 := O \ closedBall x₀ r with hVdef
  have hVo : IsOpen V := hO.sdiff isClosed_closedBall
  have hVm : MeasurableSet V := hVo.measurableSet
  have hb3 : ball x₀ (3 * r) ⊆ O := fun x hx => (hball (ball_subset_closedBall hx)).1
  have hVc : IsPreconnected V :=
    isPreconnected_diff_closedBall hO hOc hr.le (by linarith) hb3
  have hVout : (V \ closedBox3 L).Nonempty := by
    obtain ⟨y, hyO, hyQ⟩ := hOout
    refine ⟨y, ⟨hyO, fun hy => hyQ ?_⟩, hyQ⟩
    have : closedBall x₀ r ⊆ closedBall x₀ (3 * r) := closedBall_subset_closedBall (by linarith)
    exact boxSetND_subset_closedBox3 L (openBox3_subset L (hball (this hy)).2)
  have hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → isoMat3 (fun _ => (1 : ℝ)) x = 1 :=
    Eventually.of_forall fun x _ => isoMat3_one_apply x
  set M' : Set R3 := M ∩ ball x₀ r with hM'
  have hM'm : MeasurableSet M' := hM.inter measurableSet_ball
  set c : ℝ := (μBox3 L).real M' with hcdef
  have hcpos : 0 < c := by
    rw [hcdef, measureReal_def]
    exact ENNReal.toReal_pos hMpos.ne' (measure_ne_top _ _)
  have hM'V : M' ⊆ Vᶜ := fun x hx hxV => hxV.2 (ball_subset_closedBall hx.2)
  have hNV : N ⊆ Vᶜ := fun x hx hxV => hNO x hx hxV.1
  have hNball : ∀ x ∈ N, x ∉ closedBall x₀ (3 * r) := fun x hx h => hNO x hx (hball h).1
  -- the target potentials and their Runge approximations
  let t : ℕ → ℝ := fun n => Real.sqrt (2 * ((n : ℝ) + 1) / c)
  have ht2 : ∀ n, t n ^ 2 = 2 * ((n : ℝ) + 1) / c := fun n =>
    Real.sq_sqrt (div_nonneg (by positivity) hcpos.le)
  have happrox : ∀ n : ℕ, ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), ∫ x in boxSetND b3 L \ V,
      ‖((weakAnisoDirichletLiftMeas hL hc_min hE1 (embH1 L hL g (hg.of_le (by norm_num)))).1 x -
        (embH1 L hL (targetPot x₀ hr (t n))
          ((contDiff_targetPot x₀ hr (t n)).of_le (by norm_num))).1 x :
            E4)‖ ^ 2 < 1 / ((n : ℝ) + 1) := fun n =>
    runge_density hL hc_min hE1 hVo hVc hVout hAV
      ⟨targetPot x₀ hr (t n), (contDiff_targetPot x₀ hr (t n)).of_le (by norm_num),
        by rw [sub_self]; exact (H10Box3 L hL).zero_mem⟩
      (isHarmonicOffOuter_targetPot hL hr hball (t n)) (by positivity)
  choose g hg hgε using happrox
  refine ⟨g, hg, ?_, ?_⟩
  · -- energy in `M` blows up
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    set u := weakAnisoDirichletLiftMeas hL hc_min hE1
      (embH1 L hL (g n) ((hg n).of_le (by norm_num)))
    set v := embH1 L hL (targetPot x₀ hr (t n))
      ((contDiff_targetPot x₀ hr (t n)).of_le (by norm_num))
    have hlow := regionEnergy_le_two_mul_add hL hM'm hVm hM'V v u
    have hsymm : ∫ x in boxSetND b3 L \ V, ‖((v.1 x : E4) - u.1 x)‖ ^ 2 =
        ∫ x in boxSetND b3 L \ V, ‖((u.1 x : E4) - v.1 x)‖ ^ 2 := by
      congr 1; funext x; rw [norm_sub_rev]
    rw [hsymm, regionEnergy_targetPot_of_subset hL hr (t n) hM'm
      (fun x hx => mem_ball.mpr ((mem_ball.mp hx.2).trans (by linarith))), ht2] at hlow
    have hε := hgε n
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmono : regionEnergy L M' u ≤ regionEnergy L M u := by
      rw [regionEnergy_eq, regionEnergy_eq]
      refine integral_mono_ae ?_ ?_ (Eventually.of_forall fun x => ?_)
      · exact integrable_weight_gradDot hL (measurable_indWeight hM'm).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [abs_of_nonneg (indWeight_nonneg _ x)]; exact indWeight_le_one _ x) u u
      · exact integrable_weight_gradDot hL (measurable_indWeight hM).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [abs_of_nonneg (indWeight_nonneg _ x)]; exact indWeight_le_one _ x) u u
      · refine mul_le_mul_of_nonneg_right ?_ (gradDot_self_nonneg u x)
        by_cases hx : x ∈ M'
        · simp [indWeight, Set.indicator_of_mem hx, Set.indicator_of_mem hx.1]
        · simp only [indWeight, Set.indicator_of_notMem hx]
          exact indWeight_nonneg M x
    have hcalc : 2 * ((n : ℝ) + 1) / c * c = 2 * ((n : ℝ) + 1) := by field_simp
    rw [hcalc] at hlow
    linarith
  · -- energy in `N` vanishes
    have hle : ∀ n, regionEnergy L N (weakAnisoDirichletLiftMeas hL hc_min hE1
        (embH1 L hL (g n) ((hg n).of_le (by norm_num)))) ≤ 2 * (1 / ((n : ℝ) + 1)) := by
      intro n
      have h := regionEnergy_le_two_mul_add hL hN hVm hNV
        (weakAnisoDirichletLiftMeas hL hc_min hE1 (embH1 L hL (g n) ((hg n).of_le (by norm_num))))
        (embH1 L hL (targetPot x₀ hr (t n)) ((contDiff_targetPot x₀ hr (t n)).of_le (by norm_num)))
      rw [regionEnergy_targetPot_of_disjoint hL hr (t n) hNball] at h
      linarith [hgε n]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => regionEnergy_nonneg L N _) hle
    have : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
    simpa using this

/-! ## 5. The monotonicity test fails in the outer region -/

/-- **The test fails in the outer region.** Let `σ = 1` a.e. on the outer region `O` (open,
preconnected, reaching outside the closed cube) and let `B` have positive measure in a ball
`B(x₀, r)` with `B̄(x₀, 3r) ⊆ O ∩ Q_L°`. Then for every `α > 0` the monotonicity test fails. -/
theorem monotonicity_test_fails_of_outer {L c_min C_max α : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hc : c_min ≤ 1) (hC : 1 ≤ C_max) (hα : 0 < α)
    {B : Set R3} {σ : R3 → ℝ} (hBm : MeasurableSet B)
    (hσm : AEStronglyMeasurable σ (μBox3 L)) (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEB : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (testCond α B)))
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {O : Set R3} (hO : IsOpen O) (hOc : IsPreconnected O) (hOout : (O \ closedBox3 L).Nonempty)
    (hfree : ∀ᵐ x ∂(μBox3 L), x ∈ O → σ x = 1)
    {x₀ : R3} {r : ℝ} (hr : 0 < r) (hball : closedBall x₀ (3 * r) ⊆ O ∩ openBox3 L)
    (hBpos : 0 < μBox3 L (B ∩ ball x₀ r)) :
    ¬ MonotonicityTestPasses hL hc_min hEB hEσ := by
  intro htest
  set N : Set R3 := Oᶜ with hN
  have hNm : MeasurableSet N := hO.measurableSet.compl
  obtain ⟨g, hg, hM, hNlim⟩ := localized_potentials_outer_3D_H1 hL hc_min hc hC hO hOc hOout hr
    hball hBm hBpos hNm (fun x hx => hx)
  have hE1 : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 fun _ => 1) :=
    isMeasurableAnisoElliptic_one hc hC
  have hTm : AEStronglyMeasurable (testCond α B) (μBox3 L) :=
    (measurable_const.add (measurable_const.mul (measurable_indWeight hBm))).aestronglyMeasurable
  have hTb : ∀ᵐ x ∂(μBox3 L), c_min ≤ testCond α B x ∧ testCond α B x ≤ C_max := by
    have h := hEB.2
    filter_upwards [h] with x hx
    have hd := hx.2 (Pi.single 0 1)
    rw [show isoMat3 (testCond α B) x = testCond α B x • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      from rfl, dotProduct_smul_one_mulVec'] at hd
    simp only [Fin.isValue, Fin.sum_univ_three, Pi.single_eq_same, one_pow, ne_eq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, OfNat.ofNat_ne_zero, zero_pow, add_zero, Fin.reduceEq,
      mul_one, mul_zero] at hd
    exact ⟨hd.1, hd.2⟩
  set K : ℝ := (C_max - 1) * (1 + α) / α with hK
  have hineq : ∀ n, regionEnergy L B (weakAnisoDirichletLiftMeas hL hc_min hE1
      (embH1 L hL (g n) ((hg n).of_le (by norm_num)))) ≤
      K * regionEnergy L N (weakAnisoDirichletLiftMeas hL hc_min hE1
        (embH1 L hL (g n) ((hg n).of_le (by norm_num)))) := by
    intro n
    set w := embH1 L hL (g n) ((hg n).of_le (by norm_num)) with hw
    set u := weakAnisoDirichletLiftMeas hL hc_min hE1 w with hu
    have hlow := weakAnisoDtNPairingMeas_iso_sub_ge hL hc_min aestronglyMeasurable_const hTm
      (Eventually.of_forall fun _ => ⟨hc, hC⟩) hTb hE1 hEB w
    have hwt : ∀ x, ((1 : ℝ) - 1 ^ 2 / testCond α B x) = α / (1 + α) * indWeight B x := by
      intro x
      unfold testCond indWeight
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx, mul_one]
        have : (1 : ℝ) + α ≠ 0 := by linarith
        field_simp; ring
      · simp [Set.indicator_of_notMem hx]
    simp_rw [hwt] at hlow
    have hEBu : ∫ x, α / (1 + α) * indWeight B x * gradDot u u x ∂(μBox3 L) =
        α / (1 + α) * regionEnergy L B u := by
      rw [regionEnergy_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    rw [hEBu] at hlow
    have hup := weakAnisoDtNPairingMeas_sub_le_bilin hL hc_min hE1 hEσ w
    rw [isoMat3_sub_one, h1AnisoBilin_isoMat3] at hup
    have hσ1m : AEStronglyMeasurable (fun x => σ x - 1) (μBox3 L) :=
      hσm.sub aestronglyMeasurable_const
    have hσ1K : ∀ᵐ x ∂(μBox3 L), |σ x - 1| ≤ C_max + 1 := hσb.mono fun x hx =>
      abs_le.mpr ⟨by linarith [hx.1, hc_min], by linarith [hx.2]⟩
    have hbound : ∫ x, (σ x - 1) * gradDot u u x ∂(μBox3 L) ≤
        (C_max - 1) * regionEnergy L N u := by
      rw [regionEnergy_eq, ← integral_const_mul]
      refine integral_mono_ae (integrable_weight_gradDot hL hσ1m hσ1K u u)
        ((integrable_weight_gradDot hL (measurable_indWeight hNm).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [abs_of_nonneg (indWeight_nonneg N x)]; exact indWeight_le_one N x) u u).const_mul
          (C_max - 1)) ?_
      filter_upwards [hσb, hfree] with x hb hf
      have hg0 := gradDot_self_nonneg u x
      by_cases hx : x ∈ O
      · have hxN : indWeight N x = 0 := by simp [indWeight, hN, hx]
        rw [hf hx, hxN]; simp
      · have hxN : indWeight N x = 1 := by simp [indWeight, hN, hx]
        rw [hxN, one_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [hb.2]) hg0
    have htest_n := htest (g n) (hg n)
    have hαpos : 0 < α / (1 + α) := div_pos hα (by linarith)
    have hchain : α / (1 + α) * regionEnergy L B u ≤ (C_max - 1) * regionEnergy L N u := by
      linarith
    rw [hK]
    have hkey : regionEnergy L B u ≤ (C_max - 1) * regionEnergy L N u / (α / (1 + α)) := by
      rw [le_div_iff₀ hαpos]; linarith
    calc regionEnergy L B u ≤ (C_max - 1) * regionEnergy L N u / (α / (1 + α)) := hkey
      _ = (C_max - 1) * (1 + α) / α * regionEnergy L N u := by field_simp
  have hKN : Tendsto (fun n => K * regionEnergy L N (weakAnisoDirichletLiftMeas hL hc_min hE1
      (embH1 L hL (g n) ((hg n).of_le (by norm_num))))) atTop (𝓝 0) := by
    simpa using hNlim.const_mul K
  have h1 := hKN.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have h2 := hM.eventually (eventually_gt_atTop 1)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  linarith [hineq n]

/-- **A passing test set is a.e. outside the outer region.** -/
theorem monotonicity_test_null_outer {L c_min C_max α : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hc : c_min ≤ 1) (hC : 1 ≤ C_max) (hα : 0 < α)
    {B : Set R3} {σ : R3 → ℝ} (hBm : MeasurableSet B)
    (hσm : AEStronglyMeasurable σ (μBox3 L)) (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEB : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (testCond α B)))
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {O : Set R3} (hO : IsOpen O) (hOc : IsPreconnected O) (hOout : (O \ closedBox3 L).Nonempty)
    (hfree : ∀ᵐ x ∂(μBox3 L), x ∈ O → σ x = 1)
    (htest : MonotonicityTestPasses hL hc_min hEB hEσ) :
    μBox3 L (B ∩ O) = 0 := by
  set S : Set R3 := O ∩ openBox3 L with hS
  have hSo : IsOpen S := hO.inter (isOpen_openBox3 L)
  obtain ⟨Dn, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense R3
  set I : Set (R3 × ℚ) := {p | p.1 ∈ Dn ∧ 0 < (p.2 : ℝ) ∧ closedBall p.1 (3 * p.2) ⊆ S}
  have hIc : I.Countable := by
    refine (hDc.prod (Set.countable_univ (α := ℚ))).mono ?_
    intro p hp
    exact ⟨hp.1, Set.mem_univ _⟩
  have hcover : B ∩ S ⊆ ⋃ p ∈ I, B ∩ ball p.1 (p.2 : ℝ) := by
    rintro y ⟨hyB, hyS⟩
    obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.mp hSo y hyS
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 5 by positivity)
    obtain ⟨d, hdD, hdy⟩ := hDd.exists_dist_lt y hq0
    refine mem_biUnion (x := (d, q)) ⟨hdD, hq0, fun z hz => hδS ?_⟩ ⟨hyB, ?_⟩
    · rw [mem_ball]
      have := dist_triangle z d y
      have hz' : dist z d ≤ 3 * (q : ℝ) := mem_closedBall.mp hz
      have := dist_comm d y
      linarith
    · exact mem_ball.mpr hdy
  have hnull : μBox3 L (⋃ p ∈ I, B ∩ ball p.1 (p.2 : ℝ)) = 0 := by
    refine (measure_biUnion_null_iff hIc).mpr fun p hp => ?_
    by_contra hne
    exact monotonicity_test_fails_of_outer hL hc_min hc hC hα hBm hσm hσb hEB hEσ hO hOc hOout
      hfree hp.2.1 hp.2.2 (pos_iff_ne_zero.mpr hne) htest
  have hbd : μBox3 L (openBox3 L)ᶜ = 0 := by
    have h := ae_μBox3_mem_openBox3 hL
    rwa [ae_iff] at h
  refine measure_mono_null (fun x hx => ?_)
    (measure_union_null (measure_mono_null hcover hnull) hbd)
  by_cases hxo : x ∈ openBox3 L
  · exact Or.inl ⟨hx.1, hx.2, hxo⟩
  · exact Or.inr hxo

/-! ## 6. Outer-support shape reconstruction -/

/-- **Monotonicity shape reconstruction up to the outer support (3D, rough contrast).** Let
`D ⊆ Q_L`, `σ` measurable with values in `[c_min, C_max]`, `σ ≥ 1`, `σ ≥ 1 + c` a.e. on `D` and
`σ = 1` a.e. off `D`, and `0 < α ≤ c`. Let `O` be the connected component of `ℝ³ \ D̄` containing
a point `p` outside the closed cube (the outer region). Then for every measurable `B`:
1. if `B ⊆ D` the monotonicity test passes;
2. if the monotonicity test passes, `B` is a.e. outside `O`, i.e. inside the outer support. -/
theorem monotonicity_shape_outer_support_3D_H1 {L c_min C_max α c : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hcm : c_min ≤ 1) (hα : 0 < α) (hαc : α ≤ c) (hαC : 1 + α ≤ C_max)
    {D : Set R3} (hDQ : D ⊆ boxSetND b3 L) {p : R3} (hp : p ∉ closedBox3 L)
    {σ : R3 → ℝ} (hσm : AEStronglyMeasurable σ (μBox3 L))
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hσ1 : ∀ᵐ x ∂(μBox3 L), 1 ≤ σ x) (hσD : ∀ᵐ x ∂(μBox3 L), x ∈ D → 1 + c ≤ σ x)
    (hσoff : ∀ᵐ x ∂(μBox3 L), x ∉ D → σ x = 1)
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {B : Set R3} (hBm : MeasurableSet B) :
    (B ⊆ D → MonotonicityTestPasses hL hc_min
        (isMeasurableAnisoElliptic_testCond hBm hcm hα.le hαC) hEσ) ∧
      (MonotonicityTestPasses hL hc_min
        (isMeasurableAnisoElliptic_testCond hBm hcm hα.le hαC) hEσ →
        μBox3 L (B ∩ connectedComponentIn (closure D)ᶜ p) = 0) := by
  have hC : 1 ≤ C_max := by linarith
  refine ⟨fun hBD => ?_, fun htest => ?_⟩
  · refine (monotonicity_test_passes_of_subset hL hc_min _ hEσ hσ1 ?_).2
    filter_upwards [hσD] with x hx hxB
    linarith [hx (hBD hxB)]
  · have hcl : closure D ⊆ closedBox3 L :=
      closure_minimal (hDQ.trans (boxSetND_subset_closedBox3 L)) (isCompact_closedBox3 L).isClosed
    have hpD : p ∈ (closure D)ᶜ := fun h => hp (hcl h)
    have hOo : IsOpen (connectedComponentIn (closure D)ᶜ p) :=
      isClosed_closure.isOpen_compl.connectedComponentIn
    have hOc : IsPreconnected (connectedComponentIn (closure D)ᶜ p) :=
      isPreconnected_connectedComponentIn
    have hOout : (connectedComponentIn (closure D)ᶜ p \ closedBox3 L).Nonempty :=
      ⟨p, mem_connectedComponentIn hpD, hp⟩
    have hfree : ∀ᵐ x ∂(μBox3 L), x ∈ connectedComponentIn (closure D)ᶜ p → σ x = 1 := by
      filter_upwards [hσoff] with x hx hxO
      exact hx fun hxD => connectedComponentIn_subset _ _ hxO (subset_closure hxD)
    exact monotonicity_test_null_outer hL hc_min hcm hC hα hBm hσm hσb _ hEσ hOo hOc hOout
      hfree htest

/-! ## 7. Witness: two balls, beyond the convex hull -/

/-- The unit vector `e₁`. -/
noncomputable def e0 : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

/-- Two unit balls centred at `∓2 e₁`. -/
noncomputable def twoBalls : Set R3 := ball ((-2 : ℝ) • e0) 1 ∪ ball ((2 : ℝ) • e0) 1

lemma closure_twoBalls :
    closure twoBalls = closedBall ((-2 : ℝ) • e0) 1 ∪ closedBall ((2 : ℝ) • e0) 1 := by
  rw [twoBalls, closure_union, closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]

lemma norm_two_smul_e0 (s : ℝ) (hs : s = 2 ∨ s = -2) : ‖s • e0‖ = 2 := by
  rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
  rcases hs with rfl | rfl <;> norm_num

/-- The complement of the two closed balls is preconnected. -/
theorem isPreconnected_compl_closure_twoBalls : IsPreconnected (closure twoBalls)ᶜ := by
  set a : R3 := (-2 : ℝ) • e0
  set b : R3 := (2 : ℝ) • e0
  have hab : dist b a = 4 := by
    rw [dist_eq_norm, show b - a = (4 : ℝ) • e0 by
        simp only [a, b]; rw [← sub_smul]; norm_num,
      norm_smul, norm_e0]; norm_num
  have h1 : IsPreconnected (univ \ closedBall a 1) :=
    isPreconnected_diff_closedBall isOpen_univ isPreconnected_univ zero_le_one one_lt_two
      (subset_univ _)
  have h2 : IsPreconnected ((univ \ closedBall a 1) \ closedBall b 1) := by
    refine isPreconnected_diff_closedBall (isOpen_univ.sdiff isClosed_closedBall) h1 zero_le_one
      one_lt_two fun z hz => ⟨mem_univ _, fun hza => ?_⟩
    have := dist_triangle b z a
    rw [mem_ball] at hz; rw [mem_closedBall] at hza
    rw [dist_comm] at hz
    linarith
  have heq : (closure twoBalls)ᶜ = (univ \ closedBall a 1) \ closedBall b 1 := by
    rw [closure_twoBalls]; ext z; simp [a, b]
  rw [heq]; exact h2

/-- **Witness: the outer-support test beats the convex hull.** For the two unit balls at
`∓2 e₁` inside a cube with side `L > 6`, the midpoint `0` lies in their convex hull, but for every
admissible `σ` with this inclusion the monotonicity test fails for every `B` with positive
measure in `B(0, 1/4)`. (The convex-hull theorem `monotonicity_shape_convex_3D_H1` cannot exclude
such `B`.) -/
theorem outer_support_two_balls_witness {L c_min C_max α : ℝ} (hL6 : 6 < L)
    (hc_min : 0 < c_min) (hcm : c_min ≤ 1) (hα : 0 < α) (hαC : 1 + α ≤ C_max)
    {σ : R3 → ℝ} (hσm : AEStronglyMeasurable σ (μBox3 L))
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hσoff : ∀ᵐ x ∂(μBox3 L), x ∉ twoBalls → σ x = 1)
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {B : Set R3} (hBm : MeasurableSet B) (hBpos : 0 < μBox3 L (B ∩ ball 0 (1 / 4)))
    {p : R3} (hp : p ∉ closedBox3 L) (hpD : p ∉ closure twoBalls) :
    (0 : R3) ∈ convexHull ℝ twoBalls ∧
      ¬ MonotonicityTestPasses (by linarith : (0 : ℝ) < L) hc_min
        (isMeasurableAnisoElliptic_testCond hBm hcm hα.le hαC) hEσ := by
  have hL : (0 : ℝ) < L := by linarith
  have hC : 1 ≤ C_max := by linarith
  have ha : (-2 : ℝ) • e0 ∈ twoBalls := Or.inl (mem_ball_self one_pos)
  have hb : (2 : ℝ) • e0 ∈ twoBalls := Or.inr (mem_ball_self one_pos)
  refine ⟨?_, ?_⟩
  · have hm := segment_subset_convexHull ha hb
      (midpoint_mem_segment (𝕜 := ℝ) ((-2 : ℝ) • e0) ((2 : ℝ) • e0))
    have h0 : midpoint ℝ ((-2 : ℝ) • e0) ((2 : ℝ) • e0) = 0 := by
      rw [midpoint_eq_smul_add]; simp
    rwa [h0] at hm
  · set O := connectedComponentIn (closure twoBalls)ᶜ p
    have hOo : IsOpen O := isClosed_closure.isOpen_compl.connectedComponentIn
    have hOc : IsPreconnected O := isPreconnected_connectedComponentIn
    have hOeq : (closure twoBalls)ᶜ ⊆ O :=
      isPreconnected_compl_closure_twoBalls.subset_connectedComponentIn hpD subset_rfl
    have hOout : (O \ closedBox3 L).Nonempty := ⟨p, mem_connectedComponentIn hpD, hp⟩
    have hfree : ∀ᵐ x ∂(μBox3 L), x ∈ O → σ x = 1 := by
      filter_upwards [hσoff] with x hx hxO
      exact hx fun hxD => connectedComponentIn_subset _ _ hxO (subset_closure hxD)
    have hball : closedBall (0 : R3) (3 * (1 / 4)) ⊆ O ∩ openBox3 L := by
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz
      refine ⟨hOeq ?_, fun j => ?_⟩
      · rw [closure_twoBalls]
        rintro (h | h) <;> rw [mem_closedBall] at h
        · have := norm_sub_norm_le ((-2 : ℝ) • e0) z
          rw [norm_two_smul_e0 _ (Or.inr rfl), ← dist_eq_norm, dist_comm] at this
          linarith
        · have := norm_sub_norm_le ((2 : ℝ) • e0) z
          rw [norm_two_smul_e0 _ (Or.inl rfl), ← dist_eq_norm, dist_comm] at this
          linarith
      · have h := abs_real_inner_le_norm (b3 j) z
        rw [b3.orthonormal.1 j, one_mul] at h
        constructor <;> [skip; skip] <;> linarith [abs_le.mp (h.trans hz)]
    exact monotonicity_test_fails_of_outer hL hc_min hcm hC hα hBm hσm hσb _ hEσ hOo hOc hOout
      hfree (by norm_num) hball hBpos

end MathlibExt.Analysis.Scattering.OuterSupportMonotonicity3D
