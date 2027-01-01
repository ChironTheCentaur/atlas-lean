/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordLaunchChart3D
public import MathlibExt.Analysis.Scattering.ChordKernelReg3D

/-!
# One direction of the hybrid form (`BR-13c-V2`)

At a chart point `x` of the ball and a chart direction `w`, the integrand of the hybrid form is
`⟪F x, normL h x w (transform)⟫`. When the global launch of `w` lies on a chord whose window
`[-τ, τ]` stays in the chart and holds the support of the field, this is
`∑ᵢ ∑ⱼ Fᵢ(x) |w|_g⁻¹ (∫_0^τ cutAmp⁺ᵢⱼ Fⱼ(exp_x(u L)) du + ∫_0^τ cutAmp⁻ᵢⱼ Fⱼ(exp_x(-u L)) du)`,
`L = w / |w|_g`. Where the launch weight vanishes both sides vanish, with no chord.

## Main results

* `inner_chord_sheets`: the paired transform of a chord, by entries and sheets.
* `inner_normL_eq`: the identity above, for a direction on a chord.
* `inner_normL_eq_of_capWeight`: the same where the launch weight is `0`.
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

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordDirection3D


variable {G : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3} {r_in R T : ℝ}

lemma continuous_projPL (hG : Continuous G) : Continuous fun q : E3 × E3 => projPL G q.1 q.2 := by
  unfold projPL
  have h1 : Continuous fun q : E3 × E3 => G q.1 q.2 q.2 :=
    ((hG.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have h2 : Continuous fun q : E3 × E3 => ((G q.1).flip q.2).smulRight q.2 := by
    have : Continuous fun q : E3 × E3 => (G q.1).flip q.2 := by
      have hf : Continuous fun q : E3 × E3 => (G q.1).flip :=
        (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).continuous.comp (hG.comp continuous_fst)
      exact hf.clm_apply continuous_snd
    exact (ContinuousLinearMap.smulRightL ℝ E3 E3).continuous₂.comp₂ this continuous_snd
  exact (h1.smul continuous_const).sub (h2.const_smul (2 : ℝ))

/-- The integrand of the window form as a family of linear maps applied to the field. -/
noncomputable def chordM (G : Form3D) (DΦ₂ : Weight) (γ γ' : ℝ → E3) (T t₀ u : ℝ) :
    E3 →L[ℝ] E3 × E3 :=
  (DΦ₂ (γ (t₀ + u), γ' (t₀ + u)) (T - t₀ - u)).comp
    ((ContinuousLinearMap.inr ℝ E3 E3).comp (projPL G (γ (t₀ + u)) (γ' (t₀ + u))))

lemma chordM_apply (DΦ₂ : Weight) (t₀ u : ℝ) (f : E3) :
    chordM G DΦ₂ γ γ' T t₀ u f =
      DΦ₂ (γ (t₀ + u), γ' (t₀ + u)) (T - t₀ - u) (0, projP G (γ (t₀ + u)) (γ' (t₀ + u)) f) := by
  simp [chordM, projPL_apply]

lemma continuousOn_chordM (hG : Continuous G) {DΦ₂ : Weight}
    (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r_in R T) {t₀ τ : ℝ}
    (hw₁ : -T ≤ t₀ - τ) (hw₂ : t₀ + τ ≤ T) :
    ContinuousOn (chordM G DΦ₂ γ γ' T t₀) (Icc (-τ) τ) := by
  have hmaps : MapsTo (fun u => t₀ + u) (Icc (-τ) τ) (Icc (-T) T) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hc : ContinuousOn γ (Icc (-T) T) := fun t ht => (hγ.hasDeriv_γ t ht).continuousWithinAt
  have hc' : ContinuousOn γ' (Icc (-T) T) := fun t ht =>
    (hγ.hasDeriv_γ' t ht).continuousWithinAt
  have hadd : ContinuousOn (fun u : ℝ => t₀ + u) (Icc (-τ) τ) :=
    continuousOn_const.add continuousOn_id
  have h1 : ContinuousOn (fun u => γ (t₀ + u)) (Icc (-τ) τ) := hc.comp hadd hmaps
  have h2 : ContinuousOn (fun u => γ' (t₀ + u)) (Icc (-τ) τ) := hc'.comp hadd hmaps
  have hq : ContinuousOn (fun u => ((γ (t₀ + u), γ' (t₀ + u)), T - t₀ - u)) (Icc (-τ) τ) :=
    (h1.prodMk h2).prodMk ((continuousOn_const.sub continuousOn_const).sub continuousOn_id)
  have hD' : ContinuousOn (fun u => DΦ₂ (γ (t₀ + u), γ' (t₀ + u)) (T - t₀ - u)) (Icc (-τ) τ) :=
    hD.comp hq fun u hu => ⟨mem_univ _, show (0 : ℝ) ≤ T - t₀ - u by linarith [hu.2]⟩
  have hP := (continuous_projPL hG).comp_continuousOn (h1.prodMk h2)
  have hI : ContinuousOn (fun u => (ContinuousLinearMap.inr ℝ E3 E3).comp
      (projPL G (γ (t₀ + u)) (γ' (t₀ + u)))) (Icc (-τ) τ) :=
    ((ContinuousLinearMap.compL ℝ E3 E3 (E3 × E3)) (ContinuousLinearMap.inr ℝ E3 E3)).continuous
      |>.comp_continuousOn hP
  have := hD'.clm_comp hI
  unfold chordM
  exact this

/-- **The paired transform of a chord, entry by entry and sheet by sheet.** -/
theorem inner_chord_sheets (Λ : (E3 × E3) →L[ℝ] E3) (a : E3) (hG : Continuous G) {DΦ₂ : Weight}
    (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r_in R T) {w : E3 → E3} {t₀ τ m : ℝ}
    (hτ : 0 ≤ τ) (hw₁ : -T ≤ t₀ - τ) (hw₂ : t₀ + τ ≤ T)
    (hNR : ∀ t ∈ Icc (-T) T, τ ≤ |t - t₀| → w (γ t) = 0)
    (hf : AEStronglyMeasurable (fun u => w (γ (t₀ + u))) (volume.restrict (Icc (-τ) τ)))
    (hfb : ∀ y, ‖w y‖ ≤ m) :
    inner ℝ a (Λ (chordTransform G DΦ₂ w γ γ' T)) =
      ∑ i : Fin 3, ∑ j : Fin 3, a i *
        ((∫ u in Ioo 0 τ, Λ (chordM G DΦ₂ γ γ' T t₀ u (EuclideanSpace.single j 1)) i *
            w (γ (t₀ + u)) j) +
          ∫ u in Ioo 0 τ, Λ (chordM G DΦ₂ γ γ' T t₀ (-u) (EuclideanSpace.single j 1)) i *
            w (γ (t₀ + -u)) j) := by
  rw [chordTransform_eq_window DΦ₂ w hγ hw₁ hw₂ hNR]
  simp_rw [← chordM_apply]
  exact inner_transform_sheets Λ a hτ (continuousOn_chordM hG hD hγ hw₁ hw₂) hf
    (fun u => hfb _)


lemma slope_smul_pos (x₁ x w : E3) (hw : ‖w‖ = 1) (h : ℝ) {c : ℝ} (hc : 0 < c) :
    slope x₁ 1 h x (c • w) = inner ℝ (x + (1 : ℝ) • x₁) w / √h := by
  simp only [MathlibExt.Analysis.Scattering.ThinCapDefs3D.slope, inner_smul_right, norm_smul, hw,
    mul_one, Real.norm_eq_abs, abs_of_pos hc]
  field_simp

lemma slope_smul_neg (x₁ x w : E3) (hw : ‖w‖ = 1) (h : ℝ) {c : ℝ} (hc : c < 0) :
    slope x₁ 1 h x (c • w) = -(inner ℝ (x + (1 : ℝ) • x₁) w / √h) := by
  simp only [MathlibExt.Analysis.Scattering.ThinCapDefs3D.slope, inner_smul_right, norm_smul, hw,
    mul_one, Real.norm_eq_abs, abs_of_neg hc]
  rw [neg_mul, div_neg, mul_div_mul_left _ _ hc.ne]

lemma gaussCut_neg {χ : ℝ → ℝ} (hχ : ∀ l, χ (-l) = χ l) (l : ℝ) :
    gaussCut χ (-l) = gaussCut χ l := by
  simp [gaussCut, hχ]


/-- **One direction of the hybrid form.** For a chart point `x` of the ball and a chart direction
`w` whose global launch lies on the chord `γ`, with a window `[-τ, τ]` of the chord inside the
chart that holds the support of the field, the paired normalized transform is a sum over entries
of a forward and a backward line integral of the cut amplitudes along `u ↦ exp_x(± u L)`. -/
theorem inner_normL_eq (hA5 : A5GeodesicStatement) {G g : Form3D} (hG : SmoothMetric G)
    (hGc : Continuous G) (hg : SmoothMetric g) {r ρ : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} (hc : CapChart G r p e g ρ)
    {Cf Sf Pf : Set (E3 × E3)} {δf Tf : ℝ} {φ : E3 × E3 → ℝ → E3 × E3}
    (hF : IsGeodesicFamily g univ Cf Sf δf Tf φ Pf) {ψ : E3 × E3 → E3} {exitT : E3 → E3 → ℝ}
    {DΦ₂ : Weight} (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    {c₀ C M r_in R : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hgb : CollarMetricBounds G (metricDeriv G) r_in R c₀ C M)
    {χ : ℝ → ℝ} (hχ : ∀ l, χ (-l) = χ l) {x₁ x : E3} {ρ₁ ρ₂ h : ℝ} (hx : x ∈ ball x₁ ρ₁)
    (hxt : x ∈ e.target) (w : Dir) (hP : ∀ v ∈ ball (0 : E3) ρ₂, (x, v) ∈ Pf)
    (hψ : ∀ v ∈ ball (0 : E3) ρ₂, ψ (x, expMap g φ (x, v)) = v) {τ : ℝ} (hτ : 0 < τ)
    (hτL : τ * (√(g x w w))⁻¹ < ρ₂)
    (hkt : ∀ u ∈ Icc (-τ) τ, expMap g φ (x, u • launch g x w) ∈ e.target)
    {γ γ' γ'' : ℝ → E3} {T t₀ : ℝ}
    (hγ : IsUnitShellGeodesic3D G (metricDeriv G) γ γ' γ'' r_in R T) (e₁ : ‖γ (-T)‖ = R)
    (e₁' : ‖γ T‖ = R) (ht₀ : t₀ ∈ Icc (-T) T) (h0 : γ t₀ = e.symm x)
    (h0' : γ' t₀ = chartLaunch e g x w) (hex : exitT (e.symm x) (chartLaunch e g x w) = T - t₀)
    (hw₁ : -T ≤ t₀ - τ) (hw₂ : t₀ + τ ≤ T) {F : E3 → E3} (hFm : Measurable F) {m : ℝ}
    (hFb : ∀ y, ‖F y‖ ≤ m) (hF0 : ∀ y ∉ ball x₁ ρ₁, F y = 0)
    (hNR : ∀ t ∈ Icc (-T) T, τ ≤ |t - t₀| → pullField e F (γ t) = 0) :
    inner ℝ (F x) (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁ ρ₁ h x w
        (vecChordTransform G (metricDeriv G) DΦ₂ r_in R (pullField e F) (e.symm x)
          (chartLaunch e g x w))) =
      ∑ i : Fin 3, ∑ j : Fin 3, F x i * (√(g x w w))⁻¹ *
        ((∫ u in Ioo 0 τ, cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h true i j
              (x, expMap g φ (x, u • launch g x w)) * F (expMap g φ (x, u • launch g x w)) j) +
          ∫ u in Ioo 0 τ, cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h false i j
              (x, expMap g φ (x, (-u) • launch g x w)) *
            F (expMap g φ (x, (-u) • launch g x w)) j) := by
  set L := launch g x w with hLdef
  have hw1 : ‖(w : E3)‖ = 1 := by simp
  have hw0 : (w : E3) ≠ 0 := fun h0 => by simp [h0] at hw1
  have hgw : 0 < √(g x w w) := sqrt_pos_of_coercive (hg.coercive x) hw0
  have hgw' : 0 < g x w w := Real.sqrt_pos.1 hgw
  have hLn : ‖L‖ = (√(g x w w))⁻¹ := by
    rw [hLdef, launch, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), hw1,
      mul_one]
  have hL1 : g x L L = 1 := by
    have h2 := Real.mul_self_sqrt hgw'.le
    simp only [hLdef, launch, map_smul, _root_.smul_apply, smul_eq_mul]
    field_simp
    linarith
  have hLw : ∀ c : ℝ, c • L = (c * (√(g x w w))⁻¹) • (w : E3) := fun c => by
    rw [hLdef, launch, smul_smul]
  obtain ⟨k', hk, hflow, hagree, -⟩ := chordTransform_eq_chart hA5 hG hg hc hF DΦ₂ hP hτ
    (by rwa [hLn]) hL1 hkt hγ h0 h0' hw₁ hw₂ hNR
  have hv : vecChordTransform G (metricDeriv G) DΦ₂ r_in R (pullField e F) (e.symm x)
      (chartLaunch e g x w) = chordTransform G DΦ₂ (pullField e F) γ γ' T := by
    rw [← h0, ← h0']
    exact vecChordTransform_eq hG DΦ₂ _ hc₀ hC hM hconv hgb hγ e₁ e₁' ht₀
  have hΛ : normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁ ρ₁ h x w =
      metricWeight g χ x₁ 1 h x w • ((projPL G (e.symm x) (chartLaunch e g x w)).comp
        ((ContinuousLinearMap.snd ℝ E3 E3).comp
          (DΦ₂ (e.symm x, chartLaunch e g x w) (T - t₀)).inverse)) := by
    simp only [normL, indicator_of_mem (ball_subset_closedBall hx)]
    rw [show (chartChordMaps e g φ ψ exitT).exitT = exitT from rfl, hex]
  have hkc : ContinuousOn (fun u => expMap g φ (x, u • L)) (Icc (-τ) τ) := fun u hu =>
    (hk.hasDeriv_γ u hu).continuousWithinAt
  have hfe : ∀ u ∈ Icc (-τ) τ, pullField e F (γ (t₀ + u)) = F (expMap g φ (x, u • L)) :=
    fun u hu => by
      rw [(hagree u hu).1]
      simp only [pullField, e.map_target (hkt u hu), ite_true, e.right_inv (hkt u hu)]
  have hf : AEStronglyMeasurable (fun u => pullField e F (γ (t₀ + u)))
      (volume.restrict (Icc (-τ) τ)) := by
    have h1 : AEStronglyMeasurable (fun u => F (expMap g φ (x, u • L)))
        (volume.restrict (Icc (-τ) τ)) :=
      (hFm.comp_aemeasurable (hkc.aemeasurable measurableSet_Icc)).aestronglyMeasurable
    exact h1.congr ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun u hu => (hfe u hu).symm))
  have hfb : ∀ y, ‖pullField e F y‖ ≤ m := fun y => by
    unfold pullField
    split_ifs
    · exact hFb _
    · simpa using (norm_nonneg _).trans (hFb y)
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt (mul_nonneg hτ.le (inv_nonneg.2 hgw.le)) hτL
  have hψx : ψ (x, x) = 0 := by
    have := hψ 0 (mem_ball_self hρ₂)
    rwa [expMap_zero hF (hP 0 (mem_ball_self hρ₂))] at this
  have hex' : exitT (e.symm x) (fderiv ℝ e.symm x L) = T - t₀ := hex
  -- the entry `(i, j)` of the normalized weight at the time `v` of the window
  have key : ∀ (i j : Fin 3), ∀ v ∈ Icc (-τ) τ,
      normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁ ρ₁ h x w
          (chordM G DΦ₂ γ γ' T t₀ v (EuclideanSpace.single j 1)) i =
        metricWeight g χ x₁ 1 h x w * ampEntry G (e.symm x) (fderiv ℝ e.symm x L)
          (e.symm (expMap g φ (x, v • L))) (fderiv ℝ e.symm (expMap g φ (x, v • L)) (k' v))
          (normAmp DΦ₂ (e.symm x, fderiv ℝ e.symm x L) (T - t₀)
            (e.symm (expMap g φ (x, v • L)), fderiv ℝ e.symm (expMap g φ (x, v • L)) (k' v))
            (T - t₀ - v)) i j := fun i j v hv => by
    rw [chordM_apply, (hagree v hv).1, (hagree v hv).2, hΛ, entry_eq_ampEntry]
    simp [PiLp.single_apply, chartLaunch, hLdef]
  -- the point of the window is in the ball of `ψ`, and is not `x`
  have hmem : ∀ v : ℝ, |v| < τ → v • L ∈ ball (0 : E3) ρ₂ := fun v hv => by
    rw [mem_ball_zero_iff, norm_smul, hLn, Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hv.le (inv_nonneg.2 hgw.le)) hτL
  have hne : ∀ v : ℝ, v ≠ 0 → |v| < τ → e.symm x ≠ e.symm (expMap g φ (x, v • L)) :=
    fun v hv0 hv hxy => by
      have hv' : v ∈ Icc (-τ) τ := ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩
      have h1 : x = expMap g φ (x, v • L) :=
        e.symm.injOn (by simpa using hxt) (by simpa using hkt v hv') hxy
      have h2 := hψ _ (hmem v hv)
      rw [← h1, hψx, eq_comm, smul_eq_zero] at h2
      rcases h2 with h2 | h2
      · exact hv0 h2
      · rw [h2, norm_zero] at hLn
        exact (inv_pos.2 hgw).ne hLn
  rw [hv, inner_chord_sheets _ (F x) hGc hD hγ hτ.le hw₁ hw₂ hNR hf hfb]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_add ((√(g x w w))⁻¹), ← integral_const_mul, ← integral_const_mul]
  congr 1
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu' : u ∈ Icc (-τ) τ := ⟨by linarith [hu.1], hu.2.le⟩
    have hua : |u| < τ := by rw [abs_of_pos hu.1]; exact hu.2
    rw [hfe u hu']
    by_cases hyb : expMap g φ (x, u • L) ∈ ball x₁ ρ₁
    · have hψy := hψ _ (hmem u hua)
      have hxy : x ≠ expMap g φ (x, u • L) := fun h' => hne u hu.1.ne' hua (by rw [← h'])
      simp only [cutAmp, hx, hyb, ne_eq, hxy, not_false_eq_true, and_self, ite_true]
      rw [key i j u hu', chartAmp_fwd hu.1 hL1 hxt (hkt u hu') hψy
        (congrArg Prod.snd (hflow u hu')) (hne u hu.1.ne' hua) hex', hψy, hLw u,
        slope_smul_pos _ _ _ hw1 _ (mul_pos hu.1 (inv_pos.2 hgw))]
      simp only [metricWeight, capWeight]
      rw [div_eq_mul_inv]
      ring
    · rw [hF0 _ hyb]
      simp
  · refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu' : -u ∈ Icc (-τ) τ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hua : |-u| < τ := by rw [abs_neg, abs_of_pos hu.1]; exact hu.2
    rw [hfe (-u) hu']
    by_cases hyb : expMap g φ (x, (-u) • L) ∈ ball x₁ ρ₁
    · have hψy := hψ _ (hmem (-u) hua)
      have hxy : x ≠ expMap g φ (x, (-u) • L) := fun h' =>
        hne (-u) (neg_ne_zero.2 hu.1.ne') hua (by rw [← h'])
      simp only [cutAmp, hx, hyb, ne_eq, hxy, not_false_eq_true, and_self, ite_true]
      rw [key i j (-u) hu', chartAmp_bwd hu.1 hL1 hxt (hkt (-u) hu') hψy
        (congrArg Prod.snd (hflow (-u) hu')) (hne (-u) (neg_ne_zero.2 hu.1.ne') hua) hex', hψy,
        hLw (-u), slope_smul_neg _ _ _ hw1 _ (mul_neg_of_neg_of_pos (neg_neg_of_pos hu.1)
          (inv_pos.2 hgw)), gaussCut_neg hχ, sub_neg_eq_add]
      simp only [metricWeight, capWeight]
      rw [div_eq_mul_inv]
      ring
    · rw [hF0 _ hyb]
      simp

/-- **Directions the cut does not see.** Where the launch weight vanishes, both sides of
`inner_normL_eq` vanish: no chord is needed. -/
theorem inner_normL_eq_of_capWeight {G g : Form3D} (hg : SmoothMetric g)
    {e : OpenPartialHomeomorph E3 E3} {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3}
    {exitT : E3 → E3 → ℝ} {DΦ₂ : Weight} {r_in R : ℝ} {χ : ℝ → ℝ} (hχ : ∀ l, χ (-l) = χ l)
    {x₁ x : E3} {ρ₁ ρ₂ h : ℝ} (w : Dir)
    (hψ : ∀ v ∈ ball (0 : E3) ρ₂, ψ (x, expMap g φ (x, v)) = v) {τ : ℝ}
    (hτL : τ * (√(g x w w))⁻¹ < ρ₂) (hcw : capWeight χ x₁ 1 h x w = 0) (F : E3 → E3) :
    inner ℝ (F x) (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁ ρ₁ h x w
        (vecChordTransform G (metricDeriv G) DΦ₂ r_in R (pullField e F) (e.symm x)
          (chartLaunch e g x w))) =
      ∑ i : Fin 3, ∑ j : Fin 3, F x i * (√(g x w w))⁻¹ *
        ((∫ u in Ioo 0 τ, cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h true i j
              (x, expMap g φ (x, u • launch g x w)) * F (expMap g φ (x, u • launch g x w)) j) +
          ∫ u in Ioo 0 τ, cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h false i j
              (x, expMap g φ (x, (-u) • launch g x w)) *
            F (expMap g φ (x, (-u) • launch g x w)) j) := by
  have hw1 : ‖(w : E3)‖ = 1 := by simp
  have hw0 : (w : E3) ≠ 0 := fun h0 => by simp [h0] at hw1
  have hgw : 0 < √(g x w w) := sqrt_pos_of_coercive (hg.coercive x) hw0
  have hmem : ∀ v : ℝ, |v| < τ → v • launch g x w ∈ ball (0 : E3) ρ₂ := fun v hv => by
    rw [mem_ball_zero_iff, launch, smul_smul, norm_smul, hw1, mul_one, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_of_pos hgw]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hv.le (inv_nonneg.2 hgw.le)) hτL
  have hLw : ∀ c : ℝ, c • launch g x w = (c * (√(g x w w))⁻¹) • (w : E3) := fun c => by
    rw [launch, smul_smul]
  have hcut : ∀ (b : Bool) (i j : Fin 3) (v : ℝ), v ≠ 0 → |v| < τ →
      cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j (x, expMap g φ (x, v • launch g x w)) = 0 :=
    fun b i j v hv0 hv => by
      unfold cutAmp
      split_ifs
      · rw [hψ _ (hmem v hv), hLw v]
        rcases hv0.lt_or_gt with hvn | hvp
        · rw [slope_smul_neg _ _ _ hw1 _ (mul_neg_of_neg_of_pos hvn (inv_pos.2 hgw)),
            gaussCut_neg hχ]
          simp only [capWeight] at hcw
          rw [hcw, zero_mul]
        · rw [slope_smul_pos _ _ _ hw1 _ (mul_pos hvp (inv_pos.2 hgw))]
          simp only [capWeight] at hcw
          rw [hcw, zero_mul]
      · rfl
  have hL : normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ x₁ ρ₁ h x w = 0 := by
    unfold normL
    by_cases hxb : x ∈ closedBall x₁ ρ₁
    · rw [indicator_of_mem hxb, metricWeight, hcw, zero_div]
      exact zero_smul ℝ (_ : (E3 × E3) →L[ℝ] E3)
    · rw [indicator_of_notMem hxb]
  rw [hL, _root_.zero_apply, inner_zero_right]
  symm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h1 : ∫ u in Ioo 0 τ, cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h true i j
      (x, expMap g φ (x, u • launch g x w)) * F (expMap g φ (x, u • launch g x w)) j = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ)) fun u hu => by
      simp only [hcut true i j u hu.1.ne' (by rw [abs_of_pos hu.1]; exact hu.2), zero_mul]]
    simp
  have h2 : ∫ u in Ioo 0 τ, cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h false i j
      (x, expMap g φ (x, (-u) • launch g x w)) * F (expMap g φ (x, (-u) • launch g x w)) j =
      0 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ)) fun u hu => by
      simp only [hcut false i j (-u) (neg_ne_zero.2 hu.1.ne')
        (by rw [abs_neg, abs_of_pos hu.1]; exact hu.2), zero_mul]]
    simp
  rw [h1, h2, add_zero, mul_zero]

end MathlibExt.Analysis.Scattering.ChordDirection3D
