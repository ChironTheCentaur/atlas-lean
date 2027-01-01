/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
public import MathlibExt.Analysis.Scattering.VecChordTransfer3D

/-!
# The curved vector thin-cap transfer (`BR-13c-1`, piece `V5`)

`v5 : V5Statement`: the hybrid estimate on a chart cap gives the per-cap conclusion on the global
preimage of the positive-depth part of the cap.

The field is `F = 1_cap · (w ∘ e⁻¹)`, a field on the chart, so that `pullField e F = w` on the
preimage of the cap. Its hybrid form is bounded as in #1600 (`abs_hybridCapForm_le`), because the
global transform of `pullField e F` vanishes at every chart launch in the cone from a point where
`F ≠ 0` (`vecChordTransform_pullField_eq_zero`):

* the chart chord of the launch exists (`exists_shell_chord_of_cone` for `g`);
* `A7`'s `chord_transfer_cases` gives the global `G`-chord `ξ` through the launch, and every time
  where `|ξ| < r_c` is a time where the chart chord is in the cap;
* the chord that `vecChordTransform` chose is `ξ` up to a time shift (`chord_eq_of_match`: two
  unit chords of the shell with ends on `S_{R'}` that agree at one point are the same chord);
* so along the chosen chord `pullField e F = w`, and the data of `PerCapVanishing` apply.

#1600's Carleman reduction then runs unchanged on the hybrid form
(`hybridInjectivity_of_coercivity`), and the continuity of `w ∘ e⁻¹` turns `F = 0` a.e. into
`w = 0` on the preimage.

Only `F ≠ 0` launches need the transform to vanish: at a cap point with `|e⁻¹ x| ≥ r_c` the field
`F` is already `0`, and there the chart chord need not meet `{|e⁻¹ ·| < r_c}` at all.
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

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecThinCapTransfer3D

/-! ## One chord through a launch -/

/-- A curve with `|ζ|²/2` above a parabola of positive curvature and `|ζ| ≤ R` on `[α, β]` has
`|ζ| < R` inside. -/
theorem norm_lt_of_mem_Ioo {ζ ζ' : ℝ → E3} {α β κ R s : ℝ} (hκ : 0 < κ)
    (hQ : ∀ s ∈ Icc α β, ∀ t ∈ Icc α β, ‖ζ s‖ ^ 2 / 2 + inner ℝ (ζ s) (ζ' s) * (t - s) +
      κ / 2 * (t - s) ^ 2 ≤ ‖ζ t‖ ^ 2 / 2)
    (hle : ∀ t ∈ Icc α β, ‖ζ t‖ ≤ R) (hs : s ∈ Ioo α β) : ‖ζ s‖ < R := by
  have hsI : s ∈ Icc α β := Ioo_subset_Icc_self hs
  have hα : α ∈ Icc α β := left_mem_Icc.2 (hs.1.trans hs.2).le
  have hβ : β ∈ Icc α β := right_mem_Icc.2 (hs.1.trans hs.2).le
  have a1 : 0 < s - α := by linarith [hs.1]
  have a2 : 0 < β - s := by linarith [hs.2]
  have k1 := mul_le_mul_of_nonneg_left (hQ s hsI α hα) a2.le
  have k2 := mul_le_mul_of_nonneg_left (hQ s hsI β hβ) a1.le
  have hR : 0 ≤ R := (norm_nonneg _).trans (hle α hα)
  have e1 : ‖ζ α‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hle α hα) 2
  have e2 : ‖ζ β‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hle β hβ) 2
  have hsq : ‖ζ s‖ ^ 2 < R ^ 2 := by
    nlinarith [mul_pos (mul_pos (mul_pos a1 a2) (add_pos a1 a2)) hκ, mul_le_mul_of_nonneg_left e1
      a2.le, mul_le_mul_of_nonneg_left e2 a1.le]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 hsq

/-- **Two chords that agree at one point are one chord.** If a `G`-chord `ξ` on `[a, b]` with both
ends on `S_R` and a `G`-geodesic `ζ` of the shell on `[a', b']` have the same position and velocity
at times `u₀` and `t₀`, at a point inside `S_R`, then `ζ` is `ξ` shifted by `u₀ - t₀` on all of
`[a', b']`: `ζ` cannot run past an end of `ξ`, since there `|ξ| = R` and `|ζ|² / 2` is strictly
convex. -/
theorem chord_eq_of_match {G : Form3D} {r₀ R c₀ C M K : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK : DerivLipschitz (metricDeriv G) R K)
    {ξ ξ' ξ'' ζ ζ' ζ'' : ℝ → E3} {a b a' b' u₀ t₀ : ℝ}
    (hξ : ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a b) (hξa : ‖ξ a‖ = R)
    (hξb : ‖ξ b‖ = R) (hζ : ShellGeodesicOn G (metricDeriv G) ζ ζ' ζ'' r₀ R a' b')
    (hu₀ : u₀ ∈ Icc a b) (ht₀ : t₀ ∈ Icc a' b') (h0 : ξ u₀ = ζ t₀) (h0' : ξ' u₀ = ζ' t₀)
    (hlt : ‖ζ t₀‖ < R) :
    ∀ t ∈ Icc a' b', t - t₀ + u₀ ∈ Icc a b ∧ ξ (t - t₀ + u₀) = ζ t := by
  have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hξs := hξ.shift u₀ (a' := a - u₀) (b' := b - u₀) (by ring) (by ring)
  have hζs := hζ.shift t₀ (a' := a' - t₀) (b' := b' - t₀) (by ring) (by ring)
  have hQ := shell_normSq_above hc₀ hC hM hR.le hconv hg hζs
  have hua : a < u₀ := lt_of_le_of_ne hu₀.1 fun h => by rw [h, h0] at hξa; linarith
  have hub : u₀ < b := lt_of_le_of_ne hu₀.2 fun h => by rw [← h, h0] at hξb; linarith
  set L := max (a - u₀) (a' - t₀)
  set U := min (b - u₀) (b' - t₀)
  have hL0 : L ≤ 0 := max_le (by linarith) (by linarith [ht₀.1])
  have hU0 : 0 ≤ U := le_min (by linarith) (by linarith [ht₀.2])
  have huniq : ∀ u ∈ Icc L U, ξ (u + u₀) = ζ (u + t₀) := fun u hu =>
    (ShellGeodesicOn.unique hR hc₀ hM hK0 hg hK (hξs.mono (le_max_left _ _) (min_le_left _ _))
      (hζs.mono (le_max_right _ _) (min_le_right _ _)) ⟨hL0, hU0⟩
      (by simp only [zero_add]; exact h0) (by simp only [zero_add]; exact h0') hu).1
  have hle : ∀ t ∈ Icc (a' - t₀) (b' - t₀), ‖ζ (t + t₀)‖ ≤ R := fun t ht => by
    simpa using (hζs.in_shell t ht).2
  have hdom1 : a' - t₀ ≤ a - u₀ → a - u₀ = a' - t₀ := fun h => by
    by_contra hne
    have hlt' : a' - t₀ < a - u₀ := lt_of_le_of_ne h (Ne.symm hne)
    have h1 : ‖ζ (a - u₀ + t₀)‖ < R :=
      norm_lt_of_mem_Ioo (ζ := fun t => ζ (t + t₀)) hκ hQ hle ⟨hlt', by linarith [ht₀.2]⟩
    rw [← huniq _ ⟨max_le le_rfl h, le_min (by linarith) (by linarith [ht₀.2])⟩, sub_add_cancel,
      hξa] at h1
    linarith
  have hdom2 : b - u₀ ≤ b' - t₀ → b - u₀ = b' - t₀ := fun h => by
    by_contra hne
    have hlt' : b - u₀ < b' - t₀ := lt_of_le_of_ne h hne
    have h1 : ‖ζ (b - u₀ + t₀)‖ < R :=
      norm_lt_of_mem_Ioo (ζ := fun t => ζ (t + t₀)) hκ hQ hle ⟨by linarith [ht₀.1], hlt'⟩
    rw [← huniq _ ⟨max_le (by linarith) (by linarith [ht₀.1]), le_min le_rfl h⟩, sub_add_cancel,
      hξb] at h1
    linarith
  have hA : a - u₀ ≤ a' - t₀ := by
    rcases le_total (a - u₀) (a' - t₀) with h | h
    · exact h
    · exact (hdom1 h).le
  have hB : b' - t₀ ≤ b - u₀ := by
    rcases le_total (b - u₀) (b' - t₀) with h | h
    · exact (hdom2 h).ge
    · exact h
  intro t ht
  have htL : t - t₀ ∈ Icc L U :=
    ⟨max_le (by linarith [ht.1]) (by linarith [ht.1]), le_min (by linarith [ht.2])
      (by linarith [ht.2])⟩
  refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  have := huniq _ htL
  rwa [sub_add_cancel] at this


/-! ## The transform of the pulled-back field at a cone launch -/

/-- **The transform vanishes at a cone launch** from a cap point `x` with `|e⁻¹ x| < r_c`, for the
pull-back of `F = 1_cap · (w ∘ e⁻¹)`: along the chord that `vecChordTransform` chose, the field is
`w` (where `|·| < r_c` the chord is the pull-back of the chart chord in the cap, and elsewhere both
fields vanish), and the data of `PerCapVanishing` apply to `w`. -/
theorem vecChordTransform_pullField_eq_zero (h5g : A5GeodesicStatement) {G : Form3D}
    {DΦ₂ : Weight} {r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ η K : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {g : Form3D}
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
      chordTransform G DΦ₂ w γ γ' T = 0)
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
    exact hdata γc γc' γc'' T (isUnitShellGeodesic3D_mono hγc hr₁) hca hcb
      fun t ht => (hγc.in_shell t ht).1
  · rfl

/-! ## The Carleman step for the hybrid form -/

/-- **The lower face costs `O(1)`** for the hybrid form (#1600's `abs_vecCapForm_le`): the
transform is bounded by `N`, and it vanishes at the cone launches from the points where
`F ≠ 0`. -/
theorem abs_hybridCapForm_le {G g : Form3D} {DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {DΦ₂ : Weight}
    {r₀ R' ρ η κ N : ℝ} {e : OpenPartialHomeomorph E3 E3} {x₁ : E3} (hκ : 0 < κ)
    {L : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3} {S B h m : ℝ} {F : E3 → E3} (hh : 0 < h)
    (hL : ∀ h x w, ‖L h x w‖ ≤ B)
    (hLs : ∀ x ∈ lensCap x₁ 1 ρ η, ∀ w, L h x w ≠ 0 →
      inner ℝ (x + (1 : ℝ) • x₁) (launch g x ↑w) ^ 2 ≤ S ^ 2 * h)
    (hm : ∀ x, ‖F x‖ ≤ m) (hF0 : ∀ x ∉ lensCap x₁ 1 ρ η, F x = 0)
    (hN : ∀ z v, ‖vecChordTransform G DG DΦ₂ r₀ R' (pullField e F) z v‖ ≤ N)
    (hvan : ∀ x ∈ lensCap x₁ 1 ρ η, F x ≠ 0 → ∀ w : Dir,
      InCapCone x₁ 1 ρ η κ x (launch g x ↑w) →
        vecChordTransform G DG DΦ₂ r₀ R' (pullField e F) (e.symm x) (chartLaunch e g x w) = 0) :
    |hybridCapForm G DG DΦ₂ r₀ R' e g x₁ ρ η L h F| ≤
      ∫ x, (closedBall (0 : E3) ρ).indicator (fun _ =>
        Real.exp (S ^ 2 / κ) * (m * (B * N)) * ((volume : Measure E3).toSphere.real univ)) x := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hL 0 0 ⟨EuclideanSpace.single 0 1, by simp⟩)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 0)
  rw [hybridCapForm, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) (ae_of_all _ fun x => ?_)
  by_cases hz : x ∈ lensCap x₁ 1 ρ η
  swap
  · simp only [hF0 x hz, inner_zero_left, integral_zero, mul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  rw [indicator_of_mem (show x ∈ closedBall (0 : E3) ρ by simpa using hz.1)]
  by_cases hFx : F x = 0
  · simp only [hFx, inner_zero_left, integral_zero, mul_zero, norm_zero]
    positivity
  rcases lt_or_ge (S ^ 2 * h) (2 * κ * capDepth x₁ 1 ρ η x) with h1 | h1
  · have h2 : ∀ w : Dir, inner ℝ (F x) (L h x w (vecChordTransform G DG DΦ₂ r₀ R'
        (pullField e F) (e.symm x) (chartLaunch e g x w))) = 0 := fun w => by
      by_cases hw : L h x w = 0
      · rw [hw, zero_apply, inner_zero_right]
      · rw [hvan x hz hFx w (lt_of_le_of_lt (hLs x hz w hw) h1), map_zero, inner_zero_right]
    simp only [h2, integral_zero, mul_zero, norm_zero]
    positivity
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : 2 * capDepth x₁ 1 ρ η x / h ≤ S ^ 2 / κ := by
      rw [div_le_div_iff₀ hh hκ]; linarith
    have h3 : ‖∫ w : Dir, inner ℝ (F x) (L h x w (vecChordTransform G DG DΦ₂ r₀ R'
        (pullField e F) (e.symm x) (chartLaunch e g x w))) ∂(volume : Measure E3).toSphere‖ ≤
        m * (B * N) * (volume : Measure E3).toSphere.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hm x) ?_ (norm_nonneg _) hm0)
      exact ((L h x w).le_opNorm _).trans (mul_le_mul (hL h x w) (hN _ _) (norm_nonneg _) hB)
    calc _ ≤ Real.exp (S ^ 2 / κ) * (m * (B * N) * (volume : Measure E3).toSphere.real univ) :=
          mul_le_mul (Real.exp_le_exp.2 h2) h3 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring


/-- **Carleman reduction for the hybrid form** (#1600's `vecLensCapInjectivity_of_coercivity`).
Under `HybridCoercivity`, a bounded measurable field `F` on the chart that vanishes off the cap,
whose pulled-back transform is bounded and vanishes at the cone launches from the points where
`F ≠ 0`, vanishes almost everywhere above the lower face `D = 0`. -/
theorem hybridInjectivity_of_coercivity {G g : Form3D} {DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {DΦ₂ : Weight} {r₀ R' ρ η κ N : ℝ} {e : OpenPartialHomeomorph E3 E3} {x₁ : E3} (hκ : 0 < κ)
    (hco : HybridCoercivity G DG DΦ₂ r₀ R' e g x₁ ρ η) {F : E3 → E3} (hFm : Measurable F)
    {m : ℝ} (hFb : ∀ x, ‖F x‖ ≤ m) (hF0 : ∀ x ∉ lensCap x₁ 1 ρ η, F x = 0)
    (hN : ∀ z v, ‖vecChordTransform G DG DΦ₂ r₀ R' (pullField e F) z v‖ ≤ N)
    (hvan : ∀ x ∈ lensCap x₁ 1 ρ η, F x ≠ 0 → ∀ w : Dir,
      InCapCone x₁ 1 ρ η κ x (launch g x ↑w) →
        vecChordTransform G DG DΦ₂ r₀ R' (pullField e F) (e.symm x) (chartLaunch e g x w) = 0) :
    ∀ᵐ z, 0 < capDepth x₁ 1 ρ η z → F z = 0 := by
  obtain ⟨S, B, h₀, c, k, L, hh₀, hc, hL, hLs, hco⟩ := hco
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hFb 0)
  have hbd := fun h (hh : h ∈ Ioo 0 h₀) =>
    abs_hybridCapForm_le hκ hh.1 hL (hLs h hh) hFb hF0 hN hvan
  set Q := ∫ x, (closedBall (0 : E3) ρ).indicator (fun _ =>
        Real.exp (S ^ 2 / κ) * (m * (B * N)) * ((volume : Measure E3).toSphere.real univ)) x
  set U : Set E3 := {z | 0 < capDepth x₁ 1 ρ η z}
  have hUo : IsOpen U := isOpen_lt continuous_const contDiff_capDepth.continuous
  have hcomp : ∀ a : Fin 3, ∀ᵐ z, z ∈ U → F z a = 0 := by
    intro a
    set Fa : E3 → ℝ := fun z => F z a
    have hFam : Measurable Fa := (EuclideanSpace.proj a).continuous.measurable.comp hFm
    have hFab : ∀ z, |Fa z| ≤ m := fun z => by
      have := PiLp.norm_apply_le (F z) a
      rw [Real.norm_eq_abs] at this
      exact this.trans (hFb z)
    have hFi : Integrable Fa := by
      refine ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
        (integrableOn_const (C := m) (isCompact_closedBall (0 : E3) ρ).measure_lt_top.ne)).mono'
        hFam.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ lensCap x₁ 1 ρ η
      · rw [indicator_of_mem (show z ∈ closedBall (0 : E3) ρ by simpa using hz.1),
          Real.norm_eq_abs]
        exact hFab z
      · simp only [Fa, hF0 z hz, PiLp.zero_apply, norm_zero]
        exact indicator_nonneg (fun _ _ => hm0) _
    have htest : ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∫ z, ψ z • Fa z = 0 := by
      intro ψ hψ hψs hψU
      obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ ∀ z ∈ tsupport ψ, δ ≤ capDepth x₁ 1 ρ η z := by
        rcases (tsupport ψ).eq_empty_or_nonempty with h | h
        · exact ⟨1, one_pos, by simp [h]⟩
        · obtain ⟨z, hz, hz'⟩ := hψs.isCompact.exists_isMinOn h
            contDiff_capDepth.continuous.continuousOn
          exact ⟨_, hψU hz, fun y hy => hz' hy⟩
      have h1 := nonpos_of_forall_le_exp (X := (∫ z, ψ z • Fa z) ^ 2) (Q := Q)
        (A₁ := (∫ z, ψ z ^ 2) + 2 * (∫ z, ‖fderiv ℝ ψ z‖ ^ 2))
        (A₂ := 2 * (∫ z, (ψ z * ‖z + (1 : ℝ) • x₁‖) ^ 2)) k hc hδ hh₀ fun h hh => by
          set e : E3 → ℝ := fun z => Real.exp (-capDepth x₁ 1 ρ η z / h) * ψ z with he
          have hes : ContDiff ℝ ∞ e := (contDiff_capDepth.neg.div_const h).exp.mul hψ
          set φ : E3 → E3 := fun z => e z • EuclideanSpace.single a (1 : ℝ) with hφ
          have hφs : ContDiff ℝ ∞ φ := hes.smul contDiff_const
          have hφc : HasCompactSupport φ := hψs.mul_left.smul_right
          have h2 := hco h hh F hFm ⟨m, hFb⟩ hF0 φ hφs hφc
          have hpair : ∀ z, Real.exp (capDepth x₁ 1 ρ η z / h) * inner ℝ (F z) (φ z) =
              ψ z • Fa z := fun z => by
            have hs : inner ℝ (F z) (φ z) = F z a * e z := by
              simp only [hφ, inner_smul_right, EuclideanSpace.inner_single_right, one_mul]
              simp [mul_comm]
            have : Real.exp (capDepth x₁ 1 ρ η z / h) * Real.exp (-capDepth x₁ 1 ρ η z / h) =
                1 := by
              rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
            rw [hs, smul_eq_mul, he]
            linear_combination (F z a * ψ z) * this
          have hG1 : ∀ z, ‖φ z‖ ^ 2 = e z ^ 2 := fun z => by
            simp [hφ, norm_smul]
          have hG2 : ∀ z, ‖fderiv ℝ φ z‖ ^ 2 = ‖fderiv ℝ e z‖ ^ 2 := fun z => by
            rw [norm_fderiv_smul_single (hes.differentiable (by simp))]
          simp only [hpair, hG1, hG2] at h2
          have hN := sobolev_damped_le hψ hψs hh.1 hδ'
          refine h2.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbd h hh))
            ?_).trans (mul_le_mul_of_nonneg_right hN ?_))
          · exact add_nonneg (integral_nonneg fun _ => by positivity)
              (integral_nonneg fun _ => by positivity)
          · exact (abs_nonneg _).trans (hbd h hh)
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
    exact hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := Fa) (μ := volume)
      (hFi.locallyIntegrable.locallyIntegrableOn U) htest
  filter_upwards [ae_all_iff.2 hcomp] with z hz hzU
  ext a
  simpa using hz a hzU



/-! ## `V5` -/

/-- **`V5`: the transfer.** The hybrid estimate on a chart cap whose global preimage lies at least
`δ / 2` above `S_{r_c - δ}`, with the weight bounded along chords, gives the per-cap conclusion on
the preimage of the positive-depth part of the cap. -/
theorem v5 : V5Statement := by
  intro h5g G DΦ₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ η p e g hS hδ hδr hη0 hη hcapW hKw hco
    f w hf hf0 hw hdata z hz hzr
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
    exact vecChordTransform_pullField_eq_zero h5g hS hδr hη hcapW hδ hK0 hK hf hf0 hw hdata hx
      hxr v hcone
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

end MathlibExt.Analysis.Scattering.VecThinCapTransfer3D
