/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LensFirstGauge3D
public import MathlibExt.Analysis.Scattering.ShortBoundaryChords3D

/-!
# Wiring the first gauge into `boundary_gauge` (`BR-NL` piece `A1-W`, part W1)

From the hypotheses `PairHyp` of the end theorem (with `r₀ < R`, see below) the first gauge
`ψ₀ = E₂ ∘ E₁⁻¹` of `LensFirstGauge3D` fixes `S_R` and has `ψ₀^* g₂ = g₁` on `S_R`: the first and
third clauses of `GoodFirstGauge`. The route: the end theorem's travel data `SameLensRelation`
give the covector lens relation `SameLensCovector` of #1735 (`sameLensCovector_of_relation`);
smooth metrics of the closed ball are uniformly coercive with bounded derivative there
(`exists_coerciveOnBall`, `exists_derivBoundOnBall`); short chords exist by convexity (#1739);
so A1a-1 (`tangential_general`) gives `g₂ = g₁` on `T S_R`, and `pull_firstGauge_eq` finishes.

`r₀ < R` is needed: for `r₀ = R` there are no shell chords, the data are vacuous, and the
conclusion is false (`g₂ = 2 g₁`).
-/

set_option autoImplicit false

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensBoundaryGauge3D

open MathlibExt.Analysis.Scattering.LensFirstGauge3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The end theorem's travel data are the covector lens relation of #1735. -/
theorem sameLensCovector_of_relation {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (h : SameLensRelation g₁ g₂ Dg₁ Dg₂ r₀ R) : SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R := by
  intro γ γ' γ'' T hγ h0 h1
  obtain ⟨η, η', η'', hη, e0, c0, e1, c1⟩ := h γ γ' γ'' T hγ h0 h1
  exact ⟨η, η', η'', hη, e0, e1, fun w hw => c0 w hw, fun w hw => c1 w hw⟩

/-- A continuous field of forms, positive definite on the closed ball, is uniformly coercive
there. -/
theorem exists_coerciveOnBall {g : Form3D} {R : ℝ} (hg : Continuous g)
    (hm : IsMetricOnBall g R) : ∃ c₀, CoerciveOnBall g c₀ R := by
  rcases lt_or_ge R 0 with hR | hR
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    exact absurd ((norm_nonneg z).trans hz) (not_le.2 hR)
  set K : Set (𝔼 × 𝔼) := closedBall (0 : 𝔼) R ×ˢ sphere (0 : 𝔼) 1 with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKn : K.Nonempty := by
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : 𝔼))).2 zero_le_one
    exact ⟨(0, v), by simpa using hR, hv⟩
  have hf : ContinuousOn (fun q : 𝔼 × 𝔼 => g q.1 q.2 q.2) K := by
    have : Continuous (fun q : 𝔼 × 𝔼 => g q.1 q.2 q.2) :=
      ((hg.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    exact this.continuousOn
  obtain ⟨q₀, hq₀, hmin⟩ := hKc.exists_isMinOn hKn hf
  have hq₀1 : ‖q₀.2‖ = 1 := by simpa using hq₀.2
  have hq₀R : ‖q₀.1‖ ≤ R := by simpa using hq₀.1
  have hpos : 0 < g q₀.1 q₀.2 q₀.2 :=
    hm.2 _ hq₀R _ (by intro h; rw [h, norm_zero] at hq₀1; exact zero_ne_one hq₀1)
  refine ⟨g q₀.1 q₀.2 q₀.2, hpos, fun z hz v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hs : (z, ‖v‖⁻¹ • v) ∈ K := ⟨by simpa using hz, by simp [norm_smul, hn.ne']⟩
  have hle : g q₀.1 q₀.2 q₀.2 ≤ g z (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hs
  simp only [map_smul, smul_apply, smul_eq_mul] at hle
  have e : g z v v = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * g z v v)) := by field_simp
  rw [e]; nlinarith [sq_nonneg ‖v‖]

/-- The derivative field is homogeneous in the first slot. -/
theorem derivField_smul_left {g : Form3D} {Dg : DForm3D} (hD : IsDerivField g Dg) (z a b : 𝔼)
    (c : ℝ) : Dg z (c • a) b = c • Dg z a b := by
  have h := (hD z a b).const_smul c
  refine (hD z (c • a) b).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards with y
  simp [smul_eq_mul]

/-- The derivative field is homogeneous in the second slot. -/
theorem derivField_smul_right {g : Form3D} {Dg : DForm3D} (hD : IsDerivField g Dg) (z a b : 𝔼)
    (c : ℝ) : Dg z a (c • b) = c • Dg z a b := by
  have h := (hD z a b).const_smul c
  refine (hD z a (c • b)).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards with y
  simp [smul_eq_mul]

/-- The bound for `‖a‖, ‖b‖ ≤ 1`, through the scalar map `(z, a, b) ↦ g z a b`. -/
theorem exists_derivBound_unit {g : Form3D} {Dg : DForm3D} {R : ℝ} (hg : ContDiff ℝ 1 g)
    (hD : IsDerivField g Dg) : ∃ C, 0 ≤ C ∧ ∀ z : 𝔼, ‖z‖ ≤ R → ∀ a b d : 𝔼, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      |Dg z a b d| ≤ C * ‖d‖ := by
  set F : 𝔼 × 𝔼 × 𝔼 → ℝ := fun q => g q.1 q.2.1 q.2.2 with hF
  have hFc : ContDiff ℝ 1 F :=
    ((hg.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)).clm_apply
      (contDiff_snd.comp contDiff_snd)
  have hc : Continuous (fderiv ℝ F) := hFc.continuous_fderiv one_ne_zero
  set K : Set (𝔼 × 𝔼 × 𝔼) := closedBall 0 R ×ˢ closedBall 0 1 ×ˢ closedBall 0 1
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz a b d ha hb => ?_⟩
  have hFd : HasFDerivAt F (fderiv ℝ F (z, a, b)) (z, a, b) :=
    (hFc.differentiable one_ne_zero _).hasFDerivAt
  have hin : HasFDerivAt (fun y : 𝔼 => (y, a, b)) (ContinuousLinearMap.inl ℝ 𝔼 (𝔼 × 𝔼)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const _ z)
  have hcomp := hFd.comp z hin
  have heq : Dg z a b = (fderiv ℝ F (z, a, b)).comp (ContinuousLinearMap.inl ℝ 𝔼 (𝔼 × 𝔼)) :=
    (hD z a b).unique hcomp
  have hmem : (z, a, b) ∈ K := ⟨by simpa using hz, by simpa using ha, by simpa using hb⟩
  rw [heq, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ F (z, a, b) (ContinuousLinearMap.inl ℝ 𝔼 (𝔼 × 𝔼) d)‖
      ≤ ‖fderiv ℝ F (z, a, b)‖ * ‖ContinuousLinearMap.inl ℝ 𝔼 (𝔼 × 𝔼) d‖ :=
        (fderiv ℝ F (z, a, b)).le_opNorm _
    _ ≤ max C 0 * ‖d‖ := by
        have h1 : ‖ContinuousLinearMap.inl ℝ 𝔼 (𝔼 × 𝔼) d‖ = ‖d‖ := by simp
        rw [h1]
        exact mul_le_mul_of_nonneg_right ((hC _ hmem).trans (le_max_left _ _)) (norm_nonneg d)

/-- The true derivative field of a `C¹` field of forms is bounded on the closed ball. -/
theorem exists_derivBoundOnBall {g : Form3D} {Dg : DForm3D} {R : ℝ} (hg : ContDiff ℝ 1 g)
    (hD : IsDerivField g Dg) : ∃ M, DerivBoundOnBall Dg M R := by
  obtain ⟨C, hC0, hC⟩ := exists_derivBound_unit (R := R) hg hD
  refine ⟨C, fun z hz a b d => ?_⟩
  have hunit : ∀ v : 𝔼, ∃ v' : 𝔼, ‖v'‖ ≤ 1 ∧ v = ‖v‖ • v' := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨0, by simp, by simp⟩
    · refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.2 hv], ?_⟩
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  obtain ⟨a', ha', hae⟩ := hunit a
  obtain ⟨b', hb', hbe⟩ := hunit b
  have e : Dg z a b d = ‖a‖ * ‖b‖ * Dg z a' b' d := by
    conv_lhs => rw [hae, hbe]
    rw [derivField_smul_left hD, derivField_smul_right hD]
    simp only [smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul, abs_mul, abs_norm, abs_norm]
  have := hC z hz a' b' d ha' hb'
  calc ‖a‖ * ‖b‖ * |Dg z a' b' d| ≤ ‖a‖ * ‖b‖ * (C * ‖d‖) := by gcongr
    _ = C * ‖a‖ * ‖b‖ * ‖d‖ := by ring

theorem coerciveOnBall_mono {g : Form3D} {c c' R : ℝ} (h : CoerciveOnBall g c R) (hc' : 0 < c')
    (hle : c' ≤ c) : CoerciveOnBall g c' R :=
  ⟨hc', fun z hz v => le_trans (by gcongr) (h.2 z hz v)⟩

theorem derivBoundOnBall_mono {Dg : DForm3D} {M M' R : ℝ} (h : DerivBoundOnBall Dg M R)
    (hle : M ≤ M') : DerivBoundOnBall Dg M' R := fun z hz a b d =>
  (h z hz a b d).trans (by gcongr)

/-- **W1a: boundary determination of the tangential metric** from the end theorem's hypotheses
(`r₀ < R`): `g₂ = g₁` on `T S_R × T S_R`. -/
theorem tangential_of_pairHyp {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) (hrR : r₀ < R) :
    ∀ z : 𝔼, ‖z‖ = R → ∀ u w : 𝔼, inner ℝ u z = 0 → inner ℝ w z = 0 →
      g₂ z u w = g₁ z u w := by
  have hR : 0 < R := H.pos.trans hrR
  obtain ⟨c₁, hc₁⟩ := exists_coerciveOnBall H.smooth₁.continuous H.metric₁
  obtain ⟨c₂, hc₂⟩ := exists_coerciveOnBall H.smooth₂.continuous H.metric₂
  obtain ⟨M₁, hM₁⟩ := exists_derivBoundOnBall (R := R) (H.smooth₁.of_le (by simp)) H.deriv₁
  obtain ⟨M₂, hM₂⟩ := exists_derivBoundOnBall (R := R) (H.smooth₂.of_le (by simp)) H.deriv₂
  have hc : 0 < min c₁ c₂ := lt_min hc₁.1 hc₂.1
  have hsc : ShortChords g₁ Dg₁ r₀ R :=
    shortChords_of_convex hrR hR H.smooth₁ H.metric₁ H.deriv₁ H.convex₁
  intro z hz u w hu hw
  exact tangential_general hR H.smooth₁.continuous.continuousOn H.smooth₂.continuous.continuousOn
    (coerciveOnBall_mono hc₁ hc (min_le_left _ _)) (coerciveOnBall_mono hc₂ hc (min_le_right _ _))
    (derivBoundOnBall_mono hM₁ (le_max_left M₁ M₂))
    (derivBoundOnBall_mono hM₂ (le_max_right M₁ M₂)) hsc
    (sameLensCovector_of_relation H.lens) hz hu hw

/-- **W1: the first gauge from the end theorem's hypotheses**, with the first and third clauses
of `GoodFirstGauge`: it fixes `S_R` and `ψ₀^* g₂ = g₁` on `S_R`. -/
theorem exists_firstGauge_of_pairHyp {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) (hrR : r₀ < R) :
    ∃ D : GaugeData g₁ g₂ R, (∀ z : 𝔼, ‖z‖ = R → D.firstGauge.toFun z = z) ∧
      ∀ z : 𝔼, ‖z‖ = R → pull D.firstGauge.toFun g₂ z = g₁ z := by
  have hR : 0 < R := H.pos.trans hrR
  obtain ⟨D⟩ := exists_gaugeData_of_metric hR H.smooth₁ H.metric₁ H.smooth₂ H.metric₂
  exact ⟨D, fun z hz => D.firstGauge_fix hz,
    fun z hz => D.pull_firstGauge_eq (tangential_of_pairHyp H hrR) hz⟩

end MathlibExt.Analysis.Scattering.LensBoundaryGauge3D
