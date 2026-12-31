/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapGlue3D
public import MathlibExt.Analysis.Scattering.VecThinCapHybrid3D

/-!
# The assembly of the curved vector thin-cap line (`BR-13c-1`)

`curvedVectorRigidity_of_pieces`: from the statements of the pieces, conformal rigidity of the
outer shell for a curved background `g₁` (lens data on `S_R`, chords exiting through `S_{R'}`,
`R < R'`), with no hypothesis on injectivity. The rigidity is nonlinear: the same data force
`f = 0`, with no smallness of `f`. Only the peeling inside the proof is linear.

The route, at every level `r_c ∈ (r₀, R]` and every `p ∈ S_{r_c}`:

1. `A5`: a chart `e` at `p` to a metric `g` that is Euclidean to first order at `e p`;
2. `A2`: the chart family `φ` and the inverse `ψ` of its exponential map;
3. `V1c`: exit times of the small-slope launches near `p` and bounds of the chart amplitudes;
4. `V2`: the hybrid form is the two-sheet kernel form with those amplitudes;
5. `V4` (with `A1`, `A4` and the bound of `normL`): the hybrid estimate on thin chart caps;
6. `V5`: the per-cap vanishing on the preimage of the cap, a neighbourhood of `p`.

Then `v6` (proved) gives `CollarGradInjectivityExit`, and `V7` rigidity. The thin cap is chosen
so that its preimage lies within `δ / 2` of `S_{r_c}` and inside `S_{R'}` (`V5`'s gap), by the
continuity of `e⁻¹` at `e p`; the weight bound along chords that `V5` asks comes from the flow's
continuity on a compact set.

The pieces enter as hypotheses, so this file is the check that their statements compose. Each
is proved on its own branch (`V1c`, `V4`, `V5`, `V7`, the bound of `normL`, `A1` to `A5`) or
being built (`V2`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecThinCapGlue3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecThinCapAssembly3D

/-- The bound of the normalized launch weight (`V4`'s first hypothesis for `L χ = normL … χ …`):
on a closed chart ball inside the target, with a smooth chart, smooth metrics, a weight that is
continuous and invertible for `τ ≥ 0` and an exit time that is continuous and nonnegative, the
weight is bounded for every slope cut. -/
def NormLBoundStatement : Prop :=
  ∀ (G : Form3D) (DΦ₂ : Weight) (c : ChordMaps) (e : OpenPartialHomeomorph E3 E3) (g : Form3D)
    (x₁ : E3) (ρ₁ : ℝ), closedBall x₁ ρ₁ ⊆ e.target → ContDiffOn ℝ ∞ e.symm e.target →
    SmoothMetric g → SmoothMetric G →
    ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0) →
    (∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) → Continuous (fun q : E3 × E3 => c.exitT q.1 q.2) →
    (∀ z v, 0 ≤ c.exitT z v) →
    ∀ (χ : ℝ → ℝ) (S : ℝ), SlopeCut χ S → ∃ B, ∀ h x w, ‖normL G DΦ₂ c e g χ x₁ ρ₁ h x w‖ ≤ B

/-- **Conformal rigidity of the outer shell on a curved background** (nonlinear: no smallness of
`f`). A `C⁴` metric `g₁` with the collar bounds and the convexity condition up to `R' > R`, and a
conformal change `g₂ = e^{2f} g₁` by a factor vanishing outside `B_R`, with the same lens data on
`S_R` and a chord flow whose weight is `C²` and invertible for `τ ≥ 0`: then `f = 0` on the shell.

Only `C¹` is asked of `f` here, but the `C²` weight is the derivative of the flow of `g₂`, so in
effect the hypothesis asks for a smooth `f` (for a `C⁴` factor these facts are derived, as in
`#1648`). -/
def CurvedVectorRigidityStatement : Prop :=
  ∀ (f : E3 → ℝ) (g₁ g₂ : Form3D) (Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R R' c₀ C M c₀' C' M' : ℝ), SmoothMetric g₁ → ContDiff ℝ 4 g₁ → 0 < r₀ → r₀ < R →
    R < R' → 0 < c₀ → 0 < C → 0 ≤ M → CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M →
    3 / (2 * c₀) * M * R' < 1 → CollarMetricBounds g₂ Dg₂ r₀ R' c₀' C' M' →
    g₂ = conformalChange f g₁ → ContDiff ℝ 1 f → (∀ z, R ≤ ‖z‖ → f z = 0) →
    ∀ Fl : ConformalChordFlow g₁ g₂ (metricDeriv g₁) Dg₂ r₀ R',
      ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => Fl.DΦ₂ q.1 q.2) (univ ×ˢ Ici 0) →
      (∀ q τ, 0 ≤ τ → IsUnit (Fl.DΦ₂ q τ)) →
      SameShellLensData g₁ g₂ (metricDeriv g₁) Dg₂ r₀ R → ∀ z ∈ outerShell3D r₀ R, f z = 0

/-- Where `normL` is not zero, the metric weight is not zero. -/
lemma metricWeight_ne_zero_of_normL {G : Form3D} {DΦ₂ : Weight} {c : ChordMaps}
    {e : OpenPartialHomeomorph E3 E3} {g : Form3D} {χ : ℝ → ℝ} {x₁ : E3} {ρ₁ h : ℝ} {x : E3}
    {w : Dir} (hL : normL G DΦ₂ c e g χ x₁ ρ₁ h x w ≠ 0) : metricWeight g χ x₁ 1 h x w ≠ 0 := by
  intro h0
  apply hL
  classical
  rw [normL, Set.indicator_apply]
  split_ifs
  · rw [h0]
    exact zero_smul ℝ (A := (E3 × E3) →L[ℝ] E3) _
  · rfl

/-- The weight of a chord flow is bounded along the chords of the shell up to any time. -/
lemma exists_weightBoundedOnChords {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R' : ℝ} (Fl : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R') (T₀ : ℝ) :
    ∃ K, 0 ≤ K ∧ WeightBoundedOnChords g₁ Dg₁ Fl.DΦ₂ r₀ R' T₀ K := by
  set Ks : Set ((E3 × E3) × ℝ) :=
    (closedBall (0 : E3) R' ×ˢ closedBall (0 : E3) Fl.V) ×ˢ Icc 0 (2 * T₀)
  have hK : IsCompact Ks :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc
  have hsub : Ks ⊆ univ ×ˢ Ici 0 := fun q hq => ⟨mem_univ _, hq.2.1⟩
  obtain ⟨K, hKb⟩ := hK.exists_bound_of_continuousOn (Fl.cont_D.mono hsub)
  refine ⟨max K 0, le_max_right _ _, fun γ γ' γ'' T hγ hT s hs => ?_⟩
  have ht : s - T ∈ Icc (-T) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsh := hγ.in_shell _ ht
  refine (hKb ((γ (s - T), γ' (s - T)), 2 * T - s) ⟨⟨?_, ?_⟩, ?_, ?_⟩).trans (le_max_left _ _)
  · exact shell_subset_ball hsh
  · exact mem_closedBall_zero_iff.2 (Fl.speed _ hsh _ (hγ.unit _ ht))
  · linarith [hs.2]
  · linarith [hs.1]

/-- The centre of a chart cap at `x₁ ∈ S_ρ` has positive depth. -/
lemma capDepth_center_pos {x₁ : E3} {ρ η : ℝ} (hx : ‖x₁‖ = ρ) (hη : 0 < η) (hηρ : η < 4 * ρ) :
    0 < capDepth x₁ 1 ρ η x₁ := by
  have h2 : ‖x₁ + (1 : ℝ) • x₁‖ = 2 * ρ := by
    rw [one_smul, ← two_smul ℝ x₁, norm_smul, hx]; norm_num
  simp only [capDepth, h2]
  nlinarith

/-- **The assembly.** -/
theorem curvedVectorRigidity_of_pieces (h1 : V1cStatement) (h2 : V2Statement)
    (h4 : V4Statement) (h5 : V5Statement) (h7 : V7Statement) (hA2 : A2Statement)
    (hA4 : A4Statement) (hA5c : A5ChartStatement) (hA5g : A5GeodesicStatement)
    (hNL : NormLBoundStatement) : CurvedVectorRigidityStatement := by
  intro f g₁ g₂ Dg₂ r₀ R R' c₀ C M c₀' C' M' hsm h4g hr₀ hrR hRR' hc₀ hC hM hb1 hconv hb2 hg₂
    hf hf0 Fl hD hU hlens
  refine h7 f g₁ g₂ (metricDeriv g₁) Dg₂ r₀ R R' c₀ C M c₀' C' M' hr₀ hrR hRR' hc₀ hb1 hb2 hconv
    hg₂ hf hf0 Fl hlens ?_
  refine v6 g₁ (metricDeriv g₁) Fl.DΦ₂ r₀ R R' hr₀ hrR hRR'.le ?_
  intro r_c hr p hp
  -- the chart and the setting
  obtain ⟨e, g, ρ, cg, Cg, Mg, Kg, hch, hgood⟩ :=
    hA5c g₁ r₀ R' r_c c₀ C M p hsm hr₀ hr.1 (hr.2.trans hRR'.le) hp hc₀ hC hM hb1 hconv
  have hS : CapSetting g₁ r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg :=
    ⟨hsm, h4g, hr₀, hr.1, hr.2.trans_lt hRR', hc₀, hC, hM, hb1, hconv, hp, hch, hgood⟩
  obtain ⟨φ, ψ, ρ₂, CJ₂, hA2d⟩ :=
    (a2Statement_iff.1 hA2) g (e p) hgood.toSmoothMetric hgood.deriv_eq_zero
  have hψ : SmallInvExp (e p) ψ := by
    obtain ⟨-, -, -, -, -, -, -, -, hψ, -⟩ := hA2d
    exact hψ
  set δ := r_c - r₀ with hδdef
  have hδ : 0 < δ := sub_pos.2 hr.1
  -- amplitudes and exit times (`V1c`), kernel form (`V2`)
  obtain ⟨σ, ρJ, CJ, exitT, hσ, hρJ, hρJ2, hCJ, hsub, hLC, hexc, hex0, hAB⟩ :=
    h1 g₁ g₂ Dg₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg p e g hS Fl hD hU φ ψ ρ₂ CJ₂ hA2d δ hδ le_rfl
  have hDc := hD.continuousOn
  obtain ⟨J, ρ₁, CJ', hρ₁, hρ₁J, hCJ', hJ, hKF⟩ :=
    h2 hA5g g₁ Fl.DΦ₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg σ ρJ δ ρ₂ CJ₂ p e g φ ψ exitT hS hA2d hσ
      hρJ hρJ2 hsub hδ le_rfl hLC hDc hU hexc.continuousOn
  set c := chartChordMaps e g φ ψ exitT
  have hcb : closedBall (e p) ρ₁ ⊆ e.target := (closedBall_subset_ball hρ₁J).trans hsub
  -- the hybrid estimate (`V4`)
  obtain ⟨η₀, hη₀, hcoer⟩ :=
    h4 a1 hA4 g₁ Fl.DΦ₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ ρJ CJ p e g
      (fun χ => normL g₁ Fl.DΦ₂ c e g χ (e p) ρ₁) ψ J ρ₁ CJ' (chartAmp g₁ Fl.DΦ₂ c e) hS hδ
      le_rfl
      (fun χ S hχ => hNL g₁ Fl.DΦ₂ c e g (e p) ρ₁ hcb hch.smooth_symm hgood.toSmoothMetric hsm
        hDc hU hexc hex0 χ S hχ)
      (fun χ h x w hne => metricWeight_ne_zero_of_normL hne) hρ₁ hCJ' hψ hJ hρJ hCJ hAB
      (fun χ S hχ η hη hηρ hcap => hKF χ S η hχ hη hηρ hcap)
  -- a thin cap whose preimage is in the gap
  have hρ : 0 < ρ := hgood.ρ_pos
  have hx₁ : e p ∈ e.target := e.map_source hch.mem
  have hcont : ContinuousAt e.symm (e p) :=
    hch.smooth_symm.continuousOn.continuousAt (e.open_target.mem_nhds hx₁)
  have hgp : 0 < min (δ / 2) (R' - r_c) := lt_min (by linarith) (by linarith [hr.2])
  obtain ⟨ε₁, hε₁, hε₁s⟩ := Metric.continuousAt_iff.1 hcont _ hgp
  obtain ⟨ε₂, hε₂, hε₂s⟩ := Metric.isOpen_iff.1 e.open_target _ hx₁
  set ε := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  set η := min (min (η₀ / 2) (ρ / 2)) (ε ^ 2 / (4 * ρ)) with hηdef
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hηη₀ : η < η₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hηρ : η ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η ≤ ε ^ 2 / (4 * ρ) := min_le_right _ _
  have hgap : ∀ y ∈ lensCap (e p) 1 ρ η,
      y ∈ e.target ∧ r_c - δ / 2 ≤ ‖e.symm y‖ ∧ ‖e.symm y‖ < R' := by
    intro y hy
    have hl := lensCap_subset_ball (d := 1) one_pos hgood.norm_x₁ (by linarith) hy
    have h4η : 4 * ρ * η ≤ ε ^ 2 := by
      have := mul_le_mul_of_nonneg_left hηε (by linarith : (0 : ℝ) ≤ 4 * ρ)
      rwa [mul_div_cancel₀ _ (by positivity : (4 * ρ) ≠ 0)] at this
    have hsq : ‖y - e p‖ ^ 2 < ε ^ 2 := by nlinarith
    have hd : dist y (e p) < ε := by
      rw [dist_eq_norm]
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 hsq
    have hyt : y ∈ e.target := hε₂s (hd.trans_le (min_le_right _ _))
    have hsy := hε₁s (hd.trans_le (min_le_left _ _))
    rw [e.left_inv hch.mem, dist_eq_norm] at hsy
    have hn1 := norm_sub_norm_le p (e.symm y)
    have hn2 := norm_le_norm_add_norm_sub' (e.symm y) p
    rw [norm_sub_rev] at hn1
    have hm1 : ‖e.symm y - p‖ < δ / 2 := hsy.trans_le (min_le_left _ _)
    have hm2 : ‖e.symm y - p‖ < R' - r_c := hsy.trans_le (min_le_right _ _)
    refine ⟨hyt, by linarith, ?_⟩
    linarith
  -- the per-cap conclusion (`V5`)
  have hpcv := h5 hA5g g₁ Fl.DΦ₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ η p e g hS hδ le_rfl hη hηρ
    hgap (fun T₀ => exists_weightBoundedOnChords Fl T₀) (hcoer η ⟨hη, hηη₀⟩)
  refine ⟨δ, e.source ∩ e ⁻¹' {x | 0 < capDepth (e p) 1 ρ η x}, hδ, le_rfl, ?_,
    ⟨hch.mem, ?_⟩, hpcv⟩
  · refine e.isOpen_inter_preimage (isOpen_lt continuous_const ?_)
    unfold capDepth
    fun_prop
  · exact capDepth_center_pos hgood.norm_x₁ hη (by linarith)

end MathlibExt.Analysis.Scattering.VecThinCapAssembly3D
