/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapTransfer3D

/-!
# The vector thin-cap transfer with local data (`V5`, local form)

`v5_local`: `V5` (`VecThinCapTransfer3D.v5`) with the data hypothesis narrowed to the chords whose
points with `‖·‖ < r_c` lie in a set `B` that contains the preimage of the chart cap. Its proof is
`v5`'s: the data enter only along the global chord that `A7`'s `chord_transfer_cases` returns
through a cone launch, and every time at which that chord is below `r_c` is a time at which the
chart chord is in the cap (`chord_transfer_cases`'s converse matching), so the chord is in `B`
there.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D
open MathlibExt.Analysis.Scattering.ThinCapTransferCover3D

open MathlibExt.Analysis.Scattering.VecThinCapTransfer3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecLocalTransfer3D

/-- `PerCapVanishing` with the data only on the chords whose points with `‖·‖ < r_c` lie in `B`. -/
def LocalPerCapVanishing (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight)
    (r₀ R' r_c δ : ℝ) (B U : Set E3) : Prop :=
  ∀ (f : E3 → ℝ) (w : E3 → E3), ContDiff ℝ 1 f → (∀ z, r_c ≤ ‖z‖ → f z = 0) →
    (∀ x ∈ outerShell3D r₀ R', ∀ u, g x (w x) u = fderiv ℝ f x u) →
    (∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R' T →
      ‖γ (-T)‖ = R' → ‖γ T‖ = R' → (∀ t ∈ Icc (-T) T, r_c - δ ≤ ‖γ t‖) →
      (∀ t ∈ Icc (-T) T, ‖γ t‖ < r_c → γ t ∈ B) → chordTransform g DΦ₂ w γ γ' T = 0) →
    ∀ z ∈ U, ‖z‖ ≤ r_c → w z = 0

/-- With `B` the whole space, the local conclusion is `PerCapVanishing`. -/
theorem LocalPerCapVanishing.univ_iff {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {DΦ₂ : Weight} {r₀ R' r_c δ : ℝ} {U : Set E3} :
    LocalPerCapVanishing g Dg DΦ₂ r₀ R' r_c δ univ U ↔ PerCapVanishing g Dg DΦ₂ r₀ R' r_c δ U := by
  constructor
  · intro h f w hf hf0 hw hd
    exact h f w hf hf0 hw fun γ γ' γ'' T hγ h1 h2 h3 _ => hd γ γ' γ'' T hγ h1 h2 h3
  · intro h f w hf hf0 hw hd
    exact h f w hf hf0 hw fun γ γ' γ'' T hγ h1 h2 h3 => hd γ γ' γ'' T hγ h1 h2 h3
      fun _ _ _ => mem_univ _

/-- **The transform vanishes at a cone launch** from a cap point `x` with `|e⁻¹ x| < r_c`, for the
pull-back of `F = 1_cap · (w ∘ e⁻¹)`: along the chord that `vecChordTransform` chose, the field is
`w` (where `|·| < r_c` the chord is the pull-back of the chart chord in the cap, and elsewhere both
fields vanish), and the data of `LocalPerCapVanishing` apply to `w`: where `|·| < r_c` the chosen
chord is in the pull-back of the cap, hence in `B`. -/
theorem vecChordTransform_pullField_eq_zero_local (h5g : A5GeodesicStatement) {G : Form3D}
    {DΦ₂ : Weight} {r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ η K : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {g : Form3D} {B : Set E3}
    (hS : CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg) (hδr : δ ≤ r_c - r₀)
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η,
      y ∈ e.target ∧ r_c - δ / 2 ≤ ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R' K)
    {f : E3 → ℝ} {w : E3 → E3} (hf : ContDiff ℝ 1 f) (hf0 : ∀ z, r_c ≤ ‖z‖ → f z = 0)
    (hw : ∀ x ∈ outerShell3D r₀ R', ∀ u, G x (w x) u = fderiv ℝ f x u)
    (hdata : ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ),
      IsUnitShellGeodesic3D G (metricDeriv G) γ γ' γ'' r₀ R' T →
      ‖γ (-T)‖ = R' → ‖γ T‖ = R' → (∀ t ∈ Icc (-T) T, r_c - δ ≤ ‖γ t‖) →
      (∀ t ∈ Icc (-T) T, ‖γ t‖ < r_c → γ t ∈ B) → chordTransform G DΦ₂ w γ γ' T = 0)
    (hcapB : ∀ y ∈ lensCap (e p) 1 ρ η, e.symm y ∈ B)
    {x : E3} (hx : x ∈ lensCap (e p) 1 ρ η) (hxr : ‖e.symm x‖ < r_c) (v : Dir)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) x (launch g x ↑v)) :
    vecChordTransform G (metricDeriv G) DΦ₂ (r_c - δ) R'
      (pullField e ((lensCap (e p) 1 ρ η).indicator fun y => w (e.symm y))) (e.symm x)
      (chartLaunch e g x v) = 0 := by
  set F := (lensCap (e p) 1 ρ η).indicator fun y => w (e.symm y) with hF
  have hρ := hS.good.ρ_pos
  have hcg := hS.good.c₀_pos
  have hCg := hS.good.C_pos
  have hMg := hS.good.M_nonneg
  have hconvg : 3 / (2 * cg) * Mg * ((1 + 1) * (2 * ρ)) < 1 := by
    have := hS.good.convex; ring_nf; ring_nf at this; linarith
  have hr₀ := hS.r₀_pos
  have hr₁ : r₀ ≤ r_c - δ := by linarith
  have hR' : 0 < R' := by linarith [hS.r₀_lt, hS.lt_R']
  have hg1 := collarMetricBounds_mono hS.bounds hr₁
  -- the chart chord of the launch
  have hxρ : ‖x‖ ≤ ρ := hx.1
  have hunit : g x (launch g x ↑v) (launch g x ↑v) = 1 :=
    launch_unit hcg (hS.good.lower x) (norm_eq_of_mem_sphere v)
  obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, hγ0, hγ'0, hγa, hγb⟩ :=
    exists_shell_chord_of_cone (r₀ := ρ / 2) (by linarith : (0 : ℝ) < 2 * ρ) hcg hCg hMg
      hS.good.K_nonneg zero_le_one hS.good.norm_x₁ (by linarith) (by linarith) hconvg
      hS.good.bounds hS.good.lipschitz (by linarith) hunit hcone
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
  -- `A7`: the global chord, and where it is below `r_c`
  obtain ⟨hnone, -⟩ | ⟨ξ, ξ', ξ'', a', b', ts, -, hξ, hξa, hξb, hmatch, hback, -⟩ :=
    chord_transfer_cases (E := ℝ) (f := 0) h5g hS.smooth hS.good hS.chart (by linarith)
      (by linarith) hS.lt_R'.le le_rfl hS.c₀_pos hS.C_pos hS.M_nonneg hg1 hS.convex hK0 hK
      hS.c₀_pos hS.C_pos hS.M_nonneg hg1 hS.convex hK0 hK hη
      (fun y hy => ⟨(hcapW y hy).1, by linarith [(hcapW y hy).2.1], (hcapW y hy).2.2⟩)
      (fun _ _ _ => rfl) γ γ' γ'' a b 0 (ha.trans hb) hγ hγa hγb h0
      (by rw [hγ0, hγ'0]; exact hcone)
  · exact (hnone 0 h0 ⟨by rw [hγ0]; exact hx, by rw [hγ0]; exact hxr⟩).elim
  rw [vecChordTransform]
  split_ifs with hI
  · obtain ⟨γc, γc', γc'', T, t₀, hγc, ht₀, hc0, hc0', hca, hcb, hIeq⟩ := hI.choose_spec
    rw [hIeq]
    obtain ⟨hm0, hm1, hm2⟩ := hmatch 0 h0 (by rw [hγ0]; exact hx) (by rw [hγ0]; exact hxr)
    -- the chosen chord is `ξ`, shifted
    have hcoin := chord_eq_of_match hR' hS.c₀_pos hS.C_pos hS.M_nonneg hK0 hg1 hS.convex hK hξ
      hξa hξb (ofUnit hγc) hm0 ht₀ (by rw [hm1, hγ0, hc0])
      (by rw [hm2, hγ0, hγ'0, hc0', chartLaunch]) (by rw [hc0]; linarith [hS.lt_R'])
    have hpt : ∀ t ∈ Icc (-T) T, pullField e F (γc t) = w (γc t) := by
      intro t ht
      have hsh : γc t ∈ outerShell3D r₀ R' :=
        ⟨hr₁.trans (hγc.in_shell t ht).1, (hγc.in_shell t ht).2⟩
      by_cases hr : ‖γc t‖ < r_c
      · obtain ⟨hu, hm⟩ := hcoin t ht
        have hξu : ‖ξ (t - t₀ + (0 - ts))‖ < r_c := by rw [hm]; exact hr
        obtain ⟨-, hcap, -, hξe, -⟩ := hback _ hu hξu
        have hy := (hcapW _ hcap).1
        rw [← hm, hξe]
        simp only [pullField, e.map_target hy, ↓reduceIte, e.right_inv hy, hF,
          indicator_of_mem hcap]
      · have hw0 : w (γc t) = 0 :=
          grad_eq_zero_of_le_norm hS.c₀_pos hS.bounds (by linarith) hf hf0 hw hsh (not_lt.1 hr)
        rw [hw0]
        simp only [pullField]
        split_ifs with hs
        · by_cases hc : e (γc t) ∈ lensCap (e p) 1 ρ η
          · rw [hF, indicator_of_mem hc, e.left_inv hs, hw0]
          · rw [hF, indicator_of_notMem hc]
        · rfl
    have hcongr : chordTransform G DΦ₂ (pullField e F) γc γc' T =
        chordTransform G DΦ₂ w γc γc' T := by
      have hT := hγc.hτ
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by linarith)] at hs
      simp only [hpt (s - T) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    rw [hcongr]
    refine hdata γc γc' γc'' T (isUnitShellGeodesic3D_mono hγc hr₁) hca hcb
      (fun t ht => (hγc.in_shell t ht).1) fun t ht hr => ?_
    obtain ⟨hu, hm⟩ := hcoin t ht
    have hξu : ‖ξ (t - t₀ + (0 - ts))‖ < r_c := by rw [hm]; exact hr
    obtain ⟨-, hcap, -, hξe, -⟩ := hback _ hu hξu
    rw [← hm, hξe]
    exact hcapB _ hcap
  · rfl

/-- **`V5` with local data.** The hybrid estimate on a chart cap whose preimage lies in `B` (and in
the gap of `V5`) gives the per-cap conclusion from the transform on the chords whose points with
`‖·‖ < r_c` lie in `B`. The proof is `v5`'s, with `vecChordTransform_pullField_eq_zero_local`. -/
theorem v5_local (h5g : A5GeodesicStatement) {G : Form3D} {DΦ₂ : Weight}
    {r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ η : ℝ} {p : E3} {e : OpenPartialHomeomorph E3 E3}
    {g : Form3D} {B : Set E3} (hS : CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg)
    (hδ : 0 < δ) (hδr : δ ≤ r_c - r₀) (hη0 : 0 < η) (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r_c - δ / 2 ≤ ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (hcapB : ∀ y ∈ lensCap (e p) 1 ρ η, e.symm y ∈ B)
    (hKw : ∀ T₀, ∃ K, 0 ≤ K ∧ WeightBoundedOnChords G (metricDeriv G) DΦ₂ r₀ R' T₀ K)
    (hco : HybridCoercivity G (metricDeriv G) DΦ₂ (r_c - δ) R' e g (e p) ρ η) :
    LocalPerCapVanishing G (metricDeriv G) DΦ₂ r₀ R' r_c δ B
      (e.source ∩ e ⁻¹' {x | 0 < capDepth (e p) 1 ρ η x}) := by
  intro f w hf hf0 hw hdata z hz hzr
  have hρ := hS.good.ρ_pos
  have hc₀ := hS.c₀_pos
  have hC := hS.C_pos
  have hM := hS.M_nonneg
  have hr₀ := hS.r₀_pos
  have hr₁ : r₀ ≤ r_c - δ := by linarith
  have hrc : 0 < r_c := by linarith [hS.r₀_lt]
  have hrR : r_c ≤ R' := hS.lt_R'.le
  have hg1 := collarMetricBounds_mono hS.bounds hr₁
  obtain ⟨K, hK0, hK⟩ := exists_derivLipschitz_metricDeriv_of_contDiff_three hS.smooth.smooth R'
  have hconv0 : 3 / (2 * c₀) * M * ((1 + 0) * R') < 1 := by
    rw [add_zero, one_mul]; exact hS.convex
  obtain ⟨Kw, hKw0, hKwb⟩ := hKw ((1 + 0) * R' / √(convexConst c₀ C M ((1 + 0) * R')))
  have hKw1 := weightBoundedOnChords_mono hKwb hr₁
  have hwc := continuousOn_grad hc₀ hS.bounds hf hw
  have hwz : ∀ x ∈ outerShell3D r₀ R', r_c ≤ ‖x‖ → w x = 0 := fun x hx hx' =>
    grad_eq_zero_of_le_norm hc₀ hS.bounds hrc hf hf0 hw hx hx'
  -- the cap's preimage is in the shell
  have hcsh : ∀ y ∈ lensCap (e p) 1 ρ η, e.symm y ∈ outerShell3D r₀ R' := fun y hy =>
    ⟨by linarith [(hcapW y hy).2.1], (hcapW y hy).2.2.le⟩
  set F : E3 → E3 := (lensCap (e p) 1 ρ η).indicator fun y => w (e.symm y) with hF
  have hsc : IsCompact (outerShell3D r₀ R') :=
    (isCompact_closedBall (0 : E3) R').of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
  obtain ⟨m, hm⟩ := hsc.exists_bound_of_continuousOn hwc
  have hFb : ∀ x, ‖F x‖ ≤ max m 0 := fun x => by
    by_cases hx : x ∈ lensCap (e p) 1 ρ η
    · rw [hF, indicator_of_mem hx]; exact (hm _ (hcsh x hx)).trans (le_max_left _ _)
    · rw [hF, indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
  have hwe : ContinuousOn (fun y => w (e.symm y)) (lensCap (e p) 1 ρ η) :=
    hwc.comp (e.continuousOn_symm.mono fun y hy => (hcapW y hy).1) fun y hy => hcsh y hy
  have hFm : Measurable F := by
    classical
    rw [hF, ← piecewise_eq_indicator]
    exact hwe.measurable_piecewise continuousOn_const measurableSet_lensCap
  have hF0 : ∀ x ∉ lensCap (e p) 1 ρ η, F x = 0 := fun x hx => indicator_of_notMem hx _
  have hpb : ∀ y, ‖pullField e F y‖ ≤ max m 0 := fun y => by
    simp only [pullField]
    split_ifs
    · exact hFb _
    · rw [norm_zero]; exact le_max_right _ _
  have hN := fun z v => norm_vecChordTransform_le (x₀ := p) (z := z) (v := v) hc₀ hC hM le_rfl
    hS.norm_p hrR hconv0 hg1 hKw1 hKw0 hpb
  have hvan : ∀ x ∈ lensCap (e p) 1 ρ η, F x ≠ 0 → ∀ v : Dir,
      InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) x (launch g x ↑v) →
        vecChordTransform G (metricDeriv G) DΦ₂ (r_c - δ) R' (pullField e F) (e.symm x)
          (chartLaunch e g x v) = 0 := by
    intro x hx hFx v hcone
    have hxr : ‖e.symm x‖ < r_c := by
      by_contra hc
      rw [hF, indicator_of_mem hx, hwz _ (hcsh x hx) (not_lt.1 hc)] at hFx
      exact hFx rfl
    exact vecChordTransform_pullField_eq_zero_local h5g hS hδr hη hcapW hδ hK0 hK hf hf0 hw hdata
      hcapB hx hxr v hcone
  have hκg : 0 < convexConst cg Cg Mg ((1 + 1) * (2 * ρ)) := by
    have hconvg : 3 / (2 * cg) * Mg * ((1 + 1) * (2 * ρ)) < 1 := by
      have := hS.good.convex; ring_nf; ring_nf at this; linarith
    exact div_pos (by linarith) hS.good.C_pos
  have hae := hybridInjectivity_of_coercivity hκg hco hFm hFb hF0 hN hvan
  -- from `F = 0` a.e. to `w = 0`
  rcases hzr.lt_or_eq with hzr | hzr
  swap
  · exact hwz z ⟨by linarith [hS.r₀_lt], hzr.le.trans hrR⟩ hzr.ge
  have hη' : η ≤ (1 + 1) * ρ := by linarith
  set V : Set E3 := {y | 0 < capDepth (e p) 1 ρ η y} ∩ (e.target ∩ e.symm ⁻¹' ball 0 r_c)
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const contDiff_capDepth.continuous).inter
      (e.isOpen_inter_preimage_symm isOpen_ball)
  have hVcap : ∀ y ∈ V, y ∈ lensCap (e p) 1 ρ η := fun y hy => by
    refine (mem_lensCap_iff hη').2 ⟨?_, hy.1⟩
    have h1 := hS.chart.inside _ (e.map_target hy.2.1) (mem_ball_zero_iff.1 hy.2.2).le
    rwa [e.right_inv hy.2.1] at h1
  have hNo : IsOpen (V ∩ (fun y => w (e.symm y)) ⁻¹' {0}ᶜ) :=
    (hwe.mono hVcap).isOpen_inter_preimage hVo isOpen_compl_singleton
  have hN0 : volume (V ∩ (fun y => w (e.symm y)) ⁻¹' {0}ᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with y hy hyN
    have h1 := hy hyN.1.1
    rw [hF, indicator_of_mem (hVcap y hyN.1)] at h1
    exact hyN.2 h1
  have hE := (hNo.measure_eq_zero_iff volume).1 hN0
  by_contra hw0
  have hmem : e z ∈ V ∩ (fun y => w (e.symm y)) ⁻¹' {0}ᶜ := by
    refine ⟨⟨hz.2, e.map_source hz.1, ?_⟩, ?_⟩
    · rw [mem_preimage, e.left_inv hz.1, mem_ball_zero_iff]; exact hzr
    · simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, e.left_inv hz.1]; exact hw0
  rw [hE] at hmem
  exact hmem

end MathlibExt.Analysis.Scattering.VecLocalTransfer3D
