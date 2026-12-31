/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D

/-!
# Local injectivity of the curved X-ray transform at a point of the outer sphere (`BR-13`)

Uhlmann and Vasy prove that the geodesic X-ray transform is injective near a strictly convex
boundary point `p`: a function whose integrals vanish over the short geodesics near `p` vanishes
near `p` (Invent. Math. 205 (2016), Theorem 1). This file proves a theorem of that shape for the
shell `r₀ ≤ |x| ≤ R` of `ℝ³` and a point `p` of the outer sphere `|x| = R`, from the thin-cap
pieces of `ThinCapDefs3D`. It is a formalization of a known theorem, not new mathematics. We know
of no other formal proof of local X-ray injectivity (search of 2026-12-31: web searches for Lean,
Isabelle and Coq formalizations of the geodesic X-ray or ray transform found only a Euclidean
Radon-transform problem in the Lean evaluation set; Mathlib was not searched by code). Apart from
the shell injectivity of `ThinCapShellInjectivity3D` (#1618, #1624), on which this file builds,
the earlier X-ray results of this repository are for radial (Herglotz) metrics.

## Main results

* `LocalShellXRayVanishes G r₀ R p ε f`: the integrals of `f` vanish over the shell chords
  (geodesics of the shell with both ends on `|x| = R`) that lie in the closed ball `B̄(p, ε)`.
* `norm_lt_of_mem_Ioo`: a shell chord is in `|x| < R` strictly between its ends.
* `local_chord_transfer`: `chord_transfer` of `ThinCapTransferCover3D` with these data only, for
  a cap whose pull-back lies in `B(p, ε)`.
* `local_injective_of_pieces`: the local theorem from the chart (`A5`) and the coercivity (`A6`).
* `local_injective`: the local theorem, with no hypothesis besides those on the metric and `f`.

## Scope

* Only the chords in `B̄(p, ε)` are used, for any `ε > 0`. The radius `δ` of the conclusion
  depends on `ε`, on the metric and on `p`. The proof chooses it before looking at `f`, but the
  statement gives it after `f`.
* The hypotheses on the metric are those of `a7_proved`: a `C³` metric on `ℝ³`, the collar bounds
  `CollarMetricBounds` on the whole shell and the convexity condition `3/(2c₀) M R < 1`. Uhlmann
  and Vasy need convexity only at `p`, and smoothness only near `p`, so their theorem has weaker
  hypotheses than this one.
* `f` is continuous on the shell. Uhlmann and Vasy allow `L²` functions and Sobolev data.
* The data are Uhlmann and Vasy's `O_p`-local geodesics with `O_p = B̄(p, ε)`: the geodesics of the
  shell with both ends on `|x| = R` that lie in `B̄(p, ε)`.
* No stability is claimed.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120, doi:10.1007/s00222-015-0631-7.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D
open MathlibExt.Analysis.Scattering.ThinCapChart3D
open MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
open MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D

/-- **Local data.** The integrals of `f` vanish over every shell chord (a geodesic of the shell
`r₀ ≤ |x| ≤ R` with both ends on `|x| = R`) that lies in the closed ball `B̄(p, ε)`. Only short
chords near `p` are used. -/
def LocalShellXRayVanishes (G : Form3D) (r₀ R : ℝ) (p : E3) (ε : ℝ) (f : E3 → ℝ) : Prop :=
  ∀ (ξ ξ' ξ'' : ℝ → E3) (a b : ℝ), a < b → ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a b →
    ‖ξ a‖ = R → ‖ξ b‖ = R → (∀ u ∈ Icc a b, ξ u ∈ closedBall p ε) →
    ∫ t in a..b, f (ξ t) = 0

/-- The full data give the local data. -/
theorem LocalShellXRayVanishes.of_shell {G : Form3D} {r₀ R ε : ℝ} {p : E3} {f : E3 → ℝ}
    (h : ShellXRayVanishes G (metricDeriv G) r₀ R f) : LocalShellXRayVanishes G r₀ R p ε f :=
  fun ξ ξ' ξ'' a b hab hξ ha hb _ => h ξ ξ' ξ'' a b hab hξ ha hb

/-- Strictly inside its time interval, a shell chord with both ends on `|x| = R` is in `|x| < R`,
by the parabola bound of `shell_normSq_above`. -/
theorem norm_lt_of_mem_Ioo {G : Form3D} {r₀ R c₀ C M a b u : ℝ} {ξ ξ' ξ'' : ℝ → E3}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hR : 0 ≤ R) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hξ : ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a b) (ha : ‖ξ a‖ = R)
    (hb : ‖ξ b‖ = R) (hu : u ∈ Ioo a b) : ‖ξ u‖ < R := by
  have hQ := shell_normSq_above hc₀ hC hM hR hconv hg hξ
  have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have huI : u ∈ Icc a b := Ioo_subset_Icc_self hu
  have h1 := hQ u huI a (left_mem_Icc.2 (hu.1.trans hu.2).le)
  have h2 := hQ u huI b (right_mem_Icc.2 (hu.1.trans hu.2).le)
  rw [ha] at h1; rw [hb] at h2
  have hua : 0 < u - a := by linarith [hu.1]
  have hbu : 0 < b - u := by linarith [hu.2]
  have hsq : ‖ξ u‖ ^ 2 < R ^ 2 := by
    nlinarith [mul_pos hua hbu, mul_pos (mul_pos hua hbu) hκ, mul_pos (mul_pos hua hbu)
      (mul_pos hua hκ), mul_pos (mul_pos hua hbu) (mul_pos hbu hκ)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 hsq

/-- **Chord transfer with local data**, at the outer sphere `r = R`. A `g`-chord launched in the
cap cone sees `capF` with zero integral when the pull-back of the cap lies in `B(p, ε)` and `f` has
zero integral over the shell chords in `B̄(p, ε)`: the `G`-chord that `chord_transfer_cases_back`
gives runs, inside `|x| < R`, through the pull-back of the cap only. -/
theorem local_chord_transfer (h5g : A5GeodesicStatement) {G g : Form3D}
    {r₀ R R' c₀ C M K c₀' C' M' K' ρ η cg Cg Mg Kg ε : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {f : E3 → ℝ}
    (hG : SmoothMetric G) (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G R p e g ρ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hRR' : R ≤ R')
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R K)
    (hc₀' : 0 < c₀') (hC' : 0 < C') (hM' : 0 ≤ M')
    (hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (hconv' : 3 / (2 * c₀') * M' * R' < 1) (hK0' : 0 ≤ K')
    (hK' : DerivLipschitz (metricDeriv G) R' K')
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (hcapB : ∀ y ∈ lensCap (e p) 1 ρ η, e.symm y ∈ ball p ε)
    (hI : LocalShellXRayVanishes G r₀ R p ε f)
    (γ γ' γ'' : ℝ → E3) (a b s : ℝ) (hab : a < b)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b)
    (hγa : ‖γ a‖ = 2 * ρ) (hγb : ‖γ b‖ = 2 * ρ) (hs : s ∈ Icc a b)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s)) :
    ∫ t in a..b, capF e R f (e p) ρ η (γ t) = 0 := by
  have hf0 : ∀ z ∈ outerShell3D r₀ R, R < ‖z‖ → f z = 0 := fun z hz h =>
    absurd hz.2 (not_le.2 h)
  rcases chord_transfer_cases_back h5g hG hgm hch hr₀ hr₀R le_rfl hRR' hc₀ hC hM hg hconv hK0 hK
    hc₀' hC' hM' hg' hconv' hK0' hK' hη hcapW hf0 γ γ' γ'' a b s hab hγ hγa hγb hs hcone with
    h | ⟨ξ, ξ', ξ'', a', b', ts, hab', hξ, hξa, hξb, hmatch, hback, hint⟩
  · exact h
  · rw [hint]
    refine hI ξ ξ' ξ'' a' b' hab' hξ hξa hξb ?_
    have hin : ∀ u ∈ Ioo a' b', ξ u ∈ closedBall p ε := by
      intro u hu
      have hlt := norm_lt_of_mem_Ioo hc₀ hC hM (hr₀.trans hr₀R).le hconv hg hξ hξa hξb hu
      obtain ⟨hts, hcap, hr⟩ := hback u (Ioo_subset_Icc_self hu) hlt
      obtain ⟨-, heq, -⟩ := hmatch (u + ts) (Ioc_subset_Icc_self hts) hcap hr
      rw [show u + ts - ts = u by ring] at heq
      rw [heq]
      exact ball_subset_closedBall (hcapB _ hcap)
    have hc : ContinuousOn ξ (Icc a' b') := fun t ht => (hξ.hasDeriv_γ t ht).continuousWithinAt
    intro u hu
    rw [← closure_Ioo hab'.ne] at hu hc
    have hsub : ξ '' Ioo a' b' ⊆ closedBall p ε := by
      rintro _ ⟨v, hv, rfl⟩; exact hin v hv
    exact closure_minimal hsub isClosed_closedBall (hc.image_closure (mem_image_of_mem ξ hu))

/-- **Local injectivity from the pieces.** Given the chart (`A5`), the geodesic transfer (`A5`) and
the coercivity on thin caps (`A6`): let `G` be a `C³` metric with the collar bounds and convex
spheres on the shell `r₀ ≤ |x| ≤ R`, `p` a point of `|x| = R` and `ε > 0`. A function continuous on
the shell whose integrals vanish over the shell chords in `B̄(p, ε)` vanishes on the shell near
`p`. -/
theorem local_injective_of_pieces (h5 : A5ChartStatement) (h5g : A5GeodesicStatement)
    (h6 : A6Statement) {G : Form3D} {r₀ R c₀ C M ε : ℝ} {p : E3} (hG : SmoothMetric G)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hp : ‖p‖ = R) (hε : 0 < ε) {f : E3 → ℝ} (hfc : ContinuousOn f (outerShell3D r₀ R))
    (hI : LocalShellXRayVanishes G r₀ R p ε f) :
    ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0 := by
  classical
  obtain ⟨R', c₀', C', M', hRR', hc₀', hC', hM', hg', hconv'⟩ :=
    exists_collar_extend hG hr₀ hr₀R hc₀ hC hM hg hconv
  obtain ⟨K, hK0, hK⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R
  obtain ⟨K', hK0', hK'⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R'
  have hf0 : ∀ z ∈ outerShell3D r₀ R, R < ‖z‖ → f z = 0 := fun z hz h =>
    absurd hz.2 (not_le.2 h)
  obtain ⟨e, g, ρ, cg, Cg, Mg, Kg, hch, hgm⟩ :=
    h5 G r₀ R R c₀ C M p hG hr₀ hr₀R le_rfl hp hc₀ hC hM hg hconv
  obtain ⟨η₀, hη₀, hcoer⟩ := h6 g ρ (e p) cg Cg Mg Kg 1 hgm one_pos le_rfl
  have hρ := hgm.ρ_pos
  have hx₁ : ‖e p‖ = ρ := hgm.norm_x₁
  -- a small cap whose pull-back lies in the extended shell and in `B(p, ε)`
  set W : Set E3 := e.target ∩ e.symm ⁻¹' ({z | r₀ < ‖z‖ ∧ ‖z‖ < R'} ∩ ball p ε) with hWdef
  have hWo : IsOpen W := e.isOpen_inter_preimage_symm
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter isOpen_ball)
  have hxW : e p ∈ W := ⟨e.map_source hch.mem, by
    simp only [mem_preimage, e.left_inv hch.mem]
    exact ⟨⟨by rw [hp]; exact hr₀R, by rw [hp]; exact hRR'⟩, mem_ball_self hε⟩⟩
  obtain ⟨ε', hε', hεW⟩ := Metric.isOpen_iff.1 hWo _ hxW
  set η := min (min (η₀ / 2) (ρ / 2)) (ε' ^ 2 / (4 * ρ)) with hηdef
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hηη₀ : η < η₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hηρ : η ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : 4 * ρ * η ≤ ε' ^ 2 := by
    have h1 : η ≤ ε' ^ 2 / (4 * ρ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hcapW' : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ W := by
    intro y hy
    have h1 := lensCap_subset_ball one_pos hx₁ (by linarith) hy
    have h2 : ‖y - e p‖ < ε' := by
      have : ‖y - e p‖ ^ 2 < ε' ^ 2 := by linarith
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε'.le two_ne_zero).1 this
    exact hεW (show y ∈ ball (e p) ε' by rwa [mem_ball, dist_eq_norm])
  have hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R' :=
    fun y hy => ⟨(hcapW' y hy).1, (hcapW' y hy).2.1.1, (hcapW' y hy).2.1.2⟩
  have hcapB : ∀ y ∈ lensCap (e p) 1 ρ η, e.symm y ∈ ball p ε := fun y hy => (hcapW' y hy).2.2
  -- the pulled-back function and its properties
  set V : Set E3 := e.target ∩ e.symm ⁻¹' ball 0 R with hVdef
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm isOpen_ball
  set S := lensCap (e p) 1 ρ η ∩ V with hSdef
  set F := capF e R f (e p) ρ η with hFdef
  have hFeq : F = S.indicator (fun y => f (e.symm y)) := by
    funext y
    simp only [hFdef, capF]
    by_cases hy : y ∈ lensCap (e p) 1 ρ η
    · rw [indicator_of_mem hy]
      by_cases hr' : ‖e.symm y‖ < R
      · have hyS : y ∈ S := ⟨hy, (hcapW y hy).1, mem_ball_zero_iff.2 hr'⟩
        simp only [hr', ↓reduceIte, indicator_of_mem hyS]
      · have hyS : y ∉ S := fun (h : y ∈ S) => hr' (mem_ball_zero_iff.1 h.2.2)
        simp only [hr', ↓reduceIte, indicator_of_notMem hyS]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun (h : y ∈ S) => hy h.1]
  have hsh : ∀ y ∈ S, e.symm y ∈ outerShell3D r₀ R := fun y hy =>
    ⟨(hcapW y hy.1).2.1.le, (mem_ball_zero_iff.1 hy.2.2).le⟩
  have hFc : ContinuousOn (fun y => f (e.symm y)) S :=
    hfc.comp (e.continuousOn_symm.mono fun y hy => hy.2.1) hsh
  have hSm : MeasurableSet S := measurableSet_lensCap.inter hVo.measurableSet
  have hshc : IsCompact (outerShell3D r₀ R) := (isCompact_closedBall (0 : E3) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
  obtain ⟨m, hm⟩ := hshc.exists_bound_of_continuousOn hfc
  have hCF : CapFn (e p) 1 ρ η F := by
    refine ⟨?_, ⟨max m 0, fun y => ?_⟩, fun y hy => ?_⟩
    · rw [hFeq, ← piecewise_eq_indicator]
      exact hFc.measurable_piecewise continuousOn_const hSm
    · rw [hFeq]
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy, ← Real.norm_eq_abs]
        exact (hm _ (hsh y hy)).trans (le_max_left _ _)
      · rw [indicator_of_notMem hy, abs_zero]; exact le_max_right _ _
    · simp only [hFdef, capF, indicator_of_notMem hy]
  have hae := a7_measurable g ρ (e p) cg Cg Mg Kg 1 η hgm one_pos le_rfl hη0 hηρ
    (hcoer η ⟨hη0, hηη₀⟩) F hCF fun γ γ' γ'' a b s hab hγ hγa hγb hs _ hcone =>
      local_chord_transfer h5g hG hgm hch hr₀ hr₀R hRR'.le hc₀ hC hM hg hconv hK0 hK
        hc₀' hC' hM' hg' hconv' hK0' hK' hηρ hcapW hcapB hI γ γ' γ'' a b s hab hγ hγa hγb
        hs hcone
  -- from almost everywhere to everywhere on an open set
  set O : Set E3 := {y | 0 < capDepth (e p) 1 ρ η y} ∩ ball 0 ρ ∩ V with hOdef
  have hOo : IsOpen O :=
    ((isOpen_lt continuous_const contDiff_capDepth.continuous).inter isOpen_ball).inter hVo
  have hOS : O ⊆ S := fun y hy => by
    refine ⟨⟨(mem_ball_zero_iff.1 hy.1.2).le, ?_⟩, hy.2⟩
    have h1 : 0 < capDepth (e p) 1 ρ η y := hy.1.1
    simp only [capDepth] at h1
    have h0 : 0 ≤ (1 + 1) * ρ - η := by linarith
    nlinarith [norm_nonneg (y + (1 : ℝ) • e p)]
  have hOF : EqOn F 0 O := by
    have h1 : F =ᵐ[volume.restrict O] 0 := by
      rw [EventuallyEq, ae_restrict_iff' hOo.measurableSet]
      filter_upwards [hae] with y hy hyO using hy hyO.1.1
    refine Measure.eqOn_open_of_ae_eq h1 hOo ?_ continuousOn_const
    rw [hFeq]
    exact (hFc.mono hOS).congr fun y hy => indicator_of_mem (hOS hy) _
  have hfO : ∀ y ∈ O, f (e.symm y) = 0 := fun y hy => by
    have := hOF hy
    rw [hFeq, indicator_of_mem (hOS hy)] at this
    exact this
  -- a ball around `p` that the chart maps into `O` below radius `R`
  have hdep0 : 0 < capDepth (e p) 1 ρ η (e p) := by
    simp only [capDepth, one_smul]
    rw [← two_smul ℝ (e p), norm_smul, hx₁, Real.norm_two]
    nlinarith
  have hev : ∀ᶠ z in 𝓝 p, z ∈ e.source ∧ 0 < capDepth (e p) 1 ρ η (e z) :=
    (e.open_source.eventually_mem hch.mem).and
      ((contDiff_capDepth.continuous.continuousAt.comp (e.continuousAt hch.mem)).eventually
        (lt_mem_nhds hdep0))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hin : ∀ z ∈ e.source, ‖z‖ < R → ‖e z‖ < ρ := by
    intro z hz hzr
    have hopen : IsOpen (e '' (e.source ∩ ball 0 R)) := e.isOpen_image_source_inter isOpen_ball
    have hsub : e '' (e.source ∩ ball 0 R) ⊆ closedBall 0 ρ := by
      rintro _ ⟨w, hw, rfl⟩
      exact mem_closedBall_zero_iff.2 (hch.inside w hw.1 (mem_ball_zero_iff.1 hw.2).le)
    have := interior_maximal hsub hopen ⟨z, ⟨hz, mem_ball_zero_iff.2 hzr⟩, rfl⟩
    rw [interior_closedBall _ hρ.ne'] at this
    exact mem_ball_zero_iff.1 this
  have key : ∀ z ∈ ball p δ, ‖z‖ < R → f z = 0 := by
    intro z hz hzr
    obtain ⟨hzs, hzd⟩ := hδs z hz
    have := hfO (e z) ⟨⟨hzd, mem_ball_zero_iff.2 (hin z hzs hzr)⟩, e.map_source hzs, by
      simp only [mem_preimage, e.left_inv hzs, mem_ball_zero_iff]; exact hzr⟩
    rwa [e.left_inv hzs] at this
  refine ⟨δ, hδ, fun z hz => ?_⟩
  rcases lt_trichotomy ‖z‖ R with h | h | h
  · exact key z hz.1 h
  · -- on the sphere `S_R`: approach `z` radially from inside
    have hpath : Tendsto (fun ε : ℝ => (1 - ε) • z) (𝓝[>] 0) (𝓝 z) :=
      ((show Continuous fun ε : ℝ => (1 - ε) • z by fun_prop).tendsto' 0 z (by simp)).mono_left
        nhdsWithin_le_nhds
    have hin2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 - ε) • z ∈ ball p δ ∧
        (1 - ε) • z ∈ outerShell3D r₀ R ∧ ‖(1 - ε) • z‖ < R := by
      filter_upwards [hpath.eventually (isOpen_ball.mem_nhds hz.1),
        hpath.norm.eventually (lt_mem_nhds (show r₀ < ‖z‖ by rw [h]; exact hr₀R)),
        Ioo_mem_nhdsGT one_pos] with ε h1 h2 h3
      have h4 : ‖(1 - ε) • z‖ < R := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [h3.2]), h]
        nlinarith [h3.1]
      exact ⟨h1, ⟨h2.le, h4.le⟩, h4⟩
    have h1 : Tendsto (fun ε : ℝ => f ((1 - ε) • z)) (𝓝[>] 0) (𝓝 (f z)) :=
      (hfc z hz.2).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hpath, hin2.mono fun ε h => h.2.1⟩)
    exact tendsto_nhds_unique h1
      (tendsto_const_nhds.congr' (hin2.mono fun ε h => (key _ h.1 h.2.2).symm))
  · exact hf0 z hz.2 h

/-- **Local injectivity of the curved X-ray transform at a point of the outer sphere.** Let `G` be a
`C³` metric on `ℝ³` with the collar bounds and the convexity condition `3/(2c₀) M R < 1` on the
shell `r₀ ≤ |x| ≤ R`, `p` a point with `|p| = R` and `ε > 0`. If a function continuous on the shell
has zero integral over every shell chord in `B̄(p, ε)`, it vanishes on the shell near `p`. -/
theorem local_injective {G : Form3D} {r₀ R c₀ C M ε : ℝ} {p : E3} (hG : SmoothMetric G)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hp : ‖p‖ = R) (hε : 0 < ε) {f : E3 → ℝ} (hfc : ContinuousOn f (outerShell3D r₀ R))
    (hI : LocalShellXRayVanishes G r₀ R p ε f) :
    ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0 :=
  local_injective_of_pieces a5_chart a5_geodesic a6_proved hG hr₀ hr₀R hc₀ hC hM hg hconv hp hε
    hfc hI

end MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D
