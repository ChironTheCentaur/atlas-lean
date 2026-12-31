/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D

/-!
# The first exit time of a flow through a sphere is `C²` near transversal exits

Let `X` be a globally Lipschitz `C²` field on `E3 × E3` (position, velocity), and let
`exitT hX R' p` be the first time `t ≥ 0` at which the position of `fwdFlow hX p t` reaches the
sphere `‖x‖ = R'`. If, at every launch `p` of a compact set `Kc`, the orbit reaches the sphere at
a time `T₀ p > 0`, stays strictly inside before, and crosses outward transversally
(`0 < ⟪x, (X (x, v)).1⟫`; for the geodesic spray this is `0 < ⟪x, v⟫`), then `exitT` is `C²` on an
open set containing `Kc`, equals `T₀` on `Kc`, and has bounded derivative on `Kc`.

No non-trapping hypothesis is used: the exit is a hypothesis on `Kc` only.

## Main results

* `contDiff_twoFlow`: the two-sided flow of a `C²` field is jointly `C²`.
* `exitT_local`: near one transversal first exit, `exitT` is `C²` (implicit function theorem on
  `(p, t) ↦ ‖x(p, t)‖² − R'²`, plus a margin argument for "first").
* `exists_contDiffOn_exitT`: the statement over a compact launch set.
* `chord_exitT_g₁`: the same for the cut-off `g₁` spray (`g₁ ∈ C³`), transversality `0 < ⟪x, v⟫`.

No novelty is claimed: standard ODE theory.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace
open MathlibExt.Analysis.ODE.FlowContDiffDependence
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D
open MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

-- `E3 →L E3 →L E3 →L ℝ` (the derivative of a metric) needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D

section Flow2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {K K' : ℝ≥0}
variable (hX : LipschitzWith K X) (hY : LipschitzWith K' fun p => -X p)

lemma twoFlow_of_nonneg (q : E) {s : ℝ} (hs : 0 ≤ s) : twoFlow hX hY q s = fwdFlow hX q s := by
  simp [twoFlow, hs]

theorem contDiffOn_twoFlow [FiniteDimensional ℝ E] (hX2 : ContDiff ℝ 2 X) (r T : ℝ) :
    ContDiffOn ℝ 2 (fun z : E × ℝ => twoFlow hX hY z.1 z.2) (ball (0 : E) r ×ˢ Ioo (-T) T) := by
  have hK : (0 : ℝ) ≤ K := K.2
  have hK' : (0 : ℝ) ≤ K' := K'.2
  have hc : Continuous fun s => twoFlow hX hY 0 s :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_twoFlow hX hY 0 s).continuousAt
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (hc.norm.continuousOn)
  set e := Real.exp ((K + K' : ℝ) * T)
  set B := A + r * e
  have hSC : ∀ x ∈ closedBall (0 : E) B, closedBall x 1 ⊆ closedBall (0 : E) (B + 1) :=
    fun x hx => closedBall_subset_closedBall' (by rw [mem_closedBall] at hx; linarith)
  refine contDiffOn_two_flow_joint isOpen_univ hX2.contDiffOn (isCompact_closedBall _ _)
    (subset_univ _) one_pos hSC isOpen_ball (fun q _ => twoFlow_zero hX hY q)
    (fun q _ s _ => hasDerivAt_twoFlow hX hY q s) ?_
  intro q hq s hs
  rw [mem_ball_zero_iff] at hq
  have hsT : |s| ≤ T := abs_le.2 ⟨hs.1.le, hs.2.le⟩
  have hes : Real.exp ((K + K' : ℝ) * |s|) ≤ e := Real.exp_le_exp.2 (by nlinarith)
  have hAs : ‖twoFlow hX hY 0 s‖ ≤ A := by simpa using hA s (Ioo_subset_Icc_self hs)
  have := norm_twoFlow_le hX hY q s
  have : ‖q‖ * Real.exp ((K + K' : ℝ) * |s|) ≤ r * e :=
    mul_le_mul hq.le hes (Real.exp_pos _).le ((norm_nonneg _).trans hq.le)
  rw [mem_closedBall_zero_iff]
  linarith

/-- **The two-sided flow of a `C²` field is jointly `C²`.** -/
theorem contDiff_twoFlow [FiniteDimensional ℝ E] (hX2 : ContDiff ℝ 2 X) :
    ContDiff ℝ 2 (fun z : E × ℝ => twoFlow hX hY z.1 z.2) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  have hw : w ∈ ball (0 : E) (‖w.1‖ + 1) ×ˢ Ioo (-(|w.2| + 1)) (|w.2| + 1) :=
    ⟨by rw [mem_ball_zero_iff]; linarith,
      by constructor <;> linarith [neg_abs_le w.2, le_abs_self w.2]⟩
  exact (contDiffOn_twoFlow hX hY hX2 _ _).contDiffAt
    ((isOpen_ball.prod isOpen_Ioo).mem_nhds hw)

end Flow2

section Exit

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {X : E3 × E3 → E3 × E3} {K : ℝ≥0}

/-- The first time `t ≥ 0` at which the position of the orbit from `p` reaches `‖x‖ = R'`. -/
noncomputable def exitT (hX : LipschitzWith K X) (R' : ℝ) (p : E3 × E3) : ℝ :=
  sInf {t | 0 ≤ t ∧ R' ≤ ‖(fwdFlow hX p t).1‖}

variable (hX : LipschitzWith K X)

lemma hasDerivAt_normSq_twoFlow {K' : ℝ≥0} (hY : LipschitzWith K' fun p => -X p)
    (p : E3 × E3) (t : ℝ) :
    HasDerivAt (fun t => ‖(twoFlow hX hY p t).1‖ ^ 2)
      (2 * ⟪(twoFlow hX hY p t).1, (X (twoFlow hX hY p t)).1⟫) t := by
  have h := (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_twoFlow hX hY p t)
  exact h.norm_sq

/-- An invertible partial derivative in `ℝ`. -/
lemma isInvertible_of_apply_one_ne {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L 1) h), ?_⟩
  refine ContinuousLinearMap.ext_ring ?_
  simp [ContinuousLinearEquiv.unitsEquivAut_apply]

/-- **Local `C²` regularity of the first exit time** at one transversal first exit. -/
theorem exitT_local (hX2 : ContDiff ℝ 2 X) {R' : ℝ} (hR' : 0 < R') {p₀ : E3 × E3} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hex : ‖(fwdFlow hX p₀ t₀).1‖ = R')
    (htr : 0 < ⟪(fwdFlow hX p₀ t₀).1, (X (fwdFlow hX p₀ t₀)).1⟫)
    (hin : ∀ t ∈ Ico 0 t₀, ‖(fwdFlow hX p₀ t).1‖ < R') :
    exitT hX R' p₀ = t₀ ∧ ∃ W : Set (E3 × E3), IsOpen W ∧ p₀ ∈ W ∧
      ∀ p ∈ W, ContDiffAt ℝ 2 (exitT hX R') p := by
  have hY := lipschitzWith_neg hX
  set φ := fun z : (E3 × E3) × ℝ => twoFlow hX hY z.1 z.2
  have hφ : ContDiff ℝ 2 φ := contDiff_twoFlow hX hY hX2
  have hφc : Continuous φ := hφ.continuous
  set G := fun z : (E3 × E3) × ℝ => ‖(φ z).1‖ ^ 2 - R' ^ 2
  have hG : ContDiff ℝ 2 G :=
    ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp hφ)).sub contDiff_const
  set u : (E3 × E3) × ℝ := (p₀, t₀)
  have hφu : φ u = fwdFlow hX p₀ t₀ := twoFlow_of_nonneg hX hY p₀ ht₀.le
  have hGu : G u = 0 := by simp only [G, hφu, hex, sub_self]
  -- the partial derivative in `t`
  set D : (E3 × E3) × ℝ → ℝ := fun z => 2 * ⟪(φ z).1, (X (φ z)).1⟫
  have hDc : Continuous D :=
    continuous_const.mul ((continuous_fst.comp hφc).inner
      (continuous_fst.comp (hX.continuous.comp hφc)))
  have hDu : 0 < D u := by simp only [D, hφu]; linarith
  have hderG : ∀ p t, HasDerivAt (fun t => G (p, t)) (D (p, t)) t := fun p t =>
    (hasDerivAt_normSq_twoFlow hX hY p t).sub_const _
  have hinv : (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ (E3 × E3) ℝ).IsInvertible := by
    refine isInvertible_of_apply_one_ne ?_
    have h1 := ((hG.differentiable (by norm_num) u).hasFDerivAt).comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ p₀).prodMk (hasDerivAt_id t₀))
    have h2 := (hderG p₀ t₀).unique h1
    have : (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ (E3 × E3) ℝ) 1 = D u := by
      rw [h2]; rfl
    rw [this]; exact hDu.ne'
  have cdf : ContDiffAt ℝ 2 G u := hG.contDiffAt
  have pn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  set ψ := cdf.implicitFunction pn hinv
  have hψ0 : ψ p₀ = t₀ := cdf.implicitFunction_apply_self pn hinv
  have hψc : ContDiffAt ℝ 2 ψ p₀ := cdf.contDiffAt_implicitFunction pn hinv
  have hψev : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 2 ψ p := hψc.eventually (by norm_num)
  have hψeq : ∀ᶠ p in 𝓝 p₀, G (p, ψ p) = 0 := by
    have := cdf.eventually_apply_implicitFunction pn hinv
    rw [hGu] at this; exact this
  have hψt : Tendsto ψ (𝓝 p₀) (𝓝 t₀) := by
    have := hψc.continuousAt.tendsto; rwa [hψ0] at this
  -- (a) the partial derivative stays positive on a box
  have hpos : ∀ᶠ z in 𝓝 u, 0 < D z := continuousAt_const.eventually_lt hDc.continuousAt hDu
  rw [nhds_prod_eq] at hpos
  obtain ⟨Pa, hPa, Pb, hPb, hPab⟩ := eventually_prod_iff.1 hpos
  obtain ⟨ε₁, hε₁, hε₁b⟩ := Metric.eventually_nhds_iff.1 hPb
  set ε := min (ε₁ / 2) (t₀ / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεt : ε < t₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hbox : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), 0 < D (p, t) := by
    filter_upwards [hPa] with p hp t ht
    refine hPab hp (hε₁b ?_)
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (ε₁ / 2) (t₀ / 2)
    constructor <;> linarith [ht.1, ht.2]
  -- (b) a margin before `t₀ - ε`
  have hmargin : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc 0 (t₀ - ε), ‖(φ (p, t)).1‖ < R' := by
    refine (isCompact_Icc).eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : ContinuousAt (fun z : (E3 × E3) × ℝ => ‖(φ z).1‖) (p₀, t) :=
      (continuous_norm.comp (continuous_fst.comp hφc)).continuousAt
    have hlt : ‖(φ (p₀, t)).1‖ < R' := by
      rw [show φ (p₀, t) = fwdFlow hX p₀ t from twoFlow_of_nonneg hX hY p₀ ht.1]
      exact hin t ⟨ht.1, by linarith [ht.2]⟩
    exact hc.eventually_lt continuousAt_const hlt
  -- (c) the implicit time is in the box
  have hψbox : ∀ᶠ p in 𝓝 p₀, ψ p ∈ Ioo (t₀ - ε) (t₀ + ε) :=
    hψt (Ioo_mem_nhds (by linarith) (by linarith))
  -- (d) so it is the first exit
  have hfirst : ∀ᶠ p in 𝓝 p₀, exitT hX R' p = ψ p := by
    filter_upwards [hbox, hmargin, hψbox, hψeq] with p hpb hpm hpψ hpG
    have hψpos : 0 ≤ ψ p := by linarith [hpψ.1]
    have hR2 : ‖(φ (p, ψ p)).1‖ = R' := by
      have h : ‖(φ (p, ψ p)).1‖ ^ 2 = R' ^ 2 := by simp only [G] at hpG; linarith
      exact (sq_eq_sq₀ (norm_nonneg _) hR'.le).1 h
    have hmono : StrictMonoOn (fun t => ‖(φ (p, t)).1‖ ^ 2) (Icc (t₀ - ε) (t₀ + ε)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
      · exact fun t _ => (hasDerivAt_normSq_twoFlow hX hY p t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hasDerivAt_normSq_twoFlow hX hY p t).deriv]
        exact hpb t (Ioo_subset_Icc_self ht)
    have hleast : IsLeast {t | 0 ≤ t ∧ R' ≤ ‖(fwdFlow hX p t).1‖} (ψ p) := by
      refine ⟨⟨hψpos, ?_⟩, ?_⟩
      · rw [← twoFlow_of_nonneg hX hY p hψpos]; exact hR2.ge
      · rintro t ⟨ht0, htR⟩
        by_contra hlt
        push Not at hlt
        rw [← twoFlow_of_nonneg hX hY p ht0] at htR
        by_cases hte : t ≤ t₀ - ε
        · exact absurd (hpm t ⟨ht0, hte⟩) (not_lt.2 htR)
        · push Not at hte
          have hlt2 := hmono ⟨hte.le, by linarith [hpψ.2]⟩
            ⟨hpψ.1.le, hpψ.2.le⟩ hlt
          simp only at hlt2
          have hsq : ‖(φ (p, t)).1‖ ^ 2 < R' ^ 2 := by rw [← hR2]; exact hlt2
          have : ‖(φ (p, t)).1‖ < R' := by nlinarith [norm_nonneg (φ (p, t)).1]
          exact absurd this (not_lt.2 htR)
    exact hleast.csInf_eq
  refine ⟨?_, ?_⟩
  · rw [hfirst.self_of_nhds, hψ0]
  · obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 (hfirst.and hψev)
    refine ⟨W, hWo, hpW, fun p hp => ?_⟩
    have heq : exitT hX R' =ᶠ[𝓝 p] ψ :=
      Filter.eventually_of_mem (hWo.mem_nhds hp) fun q hq => (hW q hq).1
    exact (hW p hp).2.congr_of_eventuallyEq heq

/-- **The first exit time is `C²` near a compact set of transversal first exits**, equals the
given exit time there, and has bounded derivative there. -/
theorem exists_contDiffOn_exitT (hX2 : ContDiff ℝ 2 X) {R' : ℝ} (hR' : 0 < R')
    {Kc : Set (E3 × E3)} (hK : IsCompact Kc) {T₀ : E3 × E3 → ℝ}
    (ht₀ : ∀ p ∈ Kc, 0 < T₀ p) (hex : ∀ p ∈ Kc, ‖(fwdFlow hX p (T₀ p)).1‖ = R')
    (htr : ∀ p ∈ Kc, 0 < ⟪(fwdFlow hX p (T₀ p)).1, (X (fwdFlow hX p (T₀ p))).1⟫)
    (hin : ∀ p ∈ Kc, ∀ t ∈ Ico 0 (T₀ p), ‖(fwdFlow hX p t).1‖ < R') :
    ∃ U : Set (E3 × E3), IsOpen U ∧ Kc ⊆ U ∧ ContDiffOn ℝ 2 (exitT hX R') U ∧
      (∀ p ∈ Kc, exitT hX R' p = T₀ p) ∧
      ∃ B, ∀ p ∈ Kc, ‖fderiv ℝ (exitT hX R') p‖ ≤ B := by
  have hloc : ∀ p ∈ Kc, exitT hX R' p = T₀ p ∧ ∃ W : Set (E3 × E3), IsOpen W ∧ p ∈ W ∧
      ∀ q ∈ W, ContDiffAt ℝ 2 (exitT hX R') q := fun p hp =>
    exitT_local hX hX2 hR' (ht₀ p hp) (hex p hp) (htr p hp) (hin p hp)
  choose hEq W hWo hpW hWc using hloc
  set U := ⋃ p, ⋃ hp : p ∈ Kc, W p hp
  have hUo : IsOpen U := isOpen_iUnion fun p => isOpen_iUnion fun hp => hWo p hp
  have hKU : Kc ⊆ U := fun p hp => mem_iUnion₂.2 ⟨p, hp, hpW p hp⟩
  have hTc : ContDiffOn ℝ 2 (exitT hX R') U := fun q hq => by
    obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 hq
    exact (hWc p hp q hq).contDiffWithinAt
  refine ⟨U, hUo, hKU, hTc, hEq, ?_⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((hTc.continuousOn_fderiv_of_isOpen hUo (by norm_num)).mono hKU)
  exact ⟨B, hB⟩

/-- **The `g₁` chord exit** through `‖x‖ = R'`: the same for the cut-off geodesic spray of a `C³`
coercive metric, where outward transversality reads `0 < ⟪x, v⟫`. -/
theorem chord_exitT_g₁ {Rc V : ℝ} {g₁ : Form3D} (hg₃ : ContDiff ℝ (2 + 1) g₁)
    (hco : PointwiseCoercive g₁) (hX : LipschitzWith K (geoField (cutAccel Rc V g₁)))
    {R' : ℝ} (hR' : 0 < R') {Kc : Set (E3 × E3)} (hK : IsCompact Kc) {T₀ : E3 × E3 → ℝ}
    (ht₀ : ∀ p ∈ Kc, 0 < T₀ p) (hex : ∀ p ∈ Kc, ‖(fwdFlow hX p (T₀ p)).1‖ = R')
    (htr : ∀ p ∈ Kc, 0 < ⟪(fwdFlow hX p (T₀ p)).1, (fwdFlow hX p (T₀ p)).2⟫)
    (hin : ∀ p ∈ Kc, ∀ t ∈ Ico 0 (T₀ p), ‖(fwdFlow hX p t).1‖ < R') :
    ∃ U : Set (E3 × E3), IsOpen U ∧ Kc ⊆ U ∧ ContDiffOn ℝ 2 (exitT hX R') U ∧
      (∀ p ∈ Kc, exitT hX R' p = T₀ p) ∧
      ∃ B, ∀ p ∈ Kc, ‖fderiv ℝ (exitT hX R') p‖ ≤ B :=
  exists_contDiffOn_exitT hX (contDiff_geoField_cutAccel_of hg₃ hco) hR' hK ht₀ hex htr hin

end Exit

end MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D
