/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttA6
public import MathlibExt.Analysis.Scattering.ThinCapAttA7
public import MathlibExt.Analysis.Scattering.ThinCapChart3D

/-!
# Injectivity of the X-ray transform with matrix weights on the shell (`BR-13n`, piece `WA7`)

`ThinCapTransferCover3D.a7` with values in `ℝᴺ` and a matrix weight `W` of the shell. At each
point of each sphere `S_r`, the chart of `A5` pulls the weight back to a ball weight of the chart
metric, `W_e(y, u) = W(e⁻¹ y, De⁻¹(y) u)` (`chartWeight`), and each chord of the chart metric
launched in the cap cone is, where it meets the cap, a shifted chord of the shell with matching
velocities, so the pulled-back weighted integrand has the same integral (`wchord_transfer`).
`WA6` and `WA7Measurable` then give `f = 0` near the point, and the layer-peeling loop gives
`f = 0` on the shell.

## Main results

* `wa7 : WA7Statement`.
* `isBallWeight_chartWeight`: a weight of an open set pulls back through a smooth chart to a ball
  weight on any closed ball inside the chart's image of that set.
* `wchord_transfer`: the weighted chord transfer.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix weights*,
  Amer. J. Math. 141 (2019), 1707-1750.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
-/
@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff Interval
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
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttKernel3D

noncomputable section
open MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
open MathlibExt.Analysis.Scattering.ThinCapAttA6
open MathlibExt.Analysis.Scattering.ThinCapAttA7
open MathlibExt.Analysis.Scattering.ThinCapChart3D
open MathlibExt.Analysis.Scattering.MetricDerivLipschitz3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapAttA7Shell

section ChartWeight

variable {N : ℕ} {e : OpenPartialHomeomorph E3 E3} {W : MWeight N}

/-- The weight pulled back through a chart: `W_e(y, u) = W(e⁻¹ y, De⁻¹(y) u)`. -/
def chartWeight (e : OpenPartialHomeomorph E3 E3) (W : MWeight N) : MWeight N :=
  fun y u => W (e.symm y) (fderiv ℝ e.symm y u)

/-- The derivative of a smooth chart's inverse is injective. -/
lemma fderiv_symm_apply_ne_zero (hs : ContDiffOn ℝ ∞ e e.source)
    (hss : ContDiffOn ℝ ∞ e.symm e.target) {y : E3} (hy : y ∈ e.target) {u : E3} (hu : u ≠ 0) :
    fderiv ℝ e.symm y u ≠ 0 := by
  intro h0
  have h1 : HasFDerivAt e.symm (fderiv ℝ e.symm y) y :=
    ((hss.differentiableOn (by simp)).differentiableAt
      (e.open_target.mem_nhds hy)).hasFDerivAt
  have h2 : HasFDerivAt e (fderiv ℝ e (e.symm y)) (e.symm y) :=
    ((hs.differentiableOn (by simp)).differentiableAt
      (e.open_source.mem_nhds (e.map_target hy))).hasFDerivAt
  have h4 : HasFDerivAt (e ∘ e.symm) (ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq ((e.eventually_right_inverse hy).mono fun _ h => h)
  have := congrArg (fun L : E3 →L[ℝ] E3 => L u) ((h2.comp y h1).unique h4)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, h0, map_zero,
    ContinuousLinearMap.coe_id', id_eq] at this
  exact hu this.symm

/-- **The pulled-back weight is a ball weight.** If `W` is `C²` and invertible on `V × {v ≠ 0}`
for an open `V`, then `chartWeight e W` is a ball weight on every closed ball that the chart's
target holds with its pull-back in `V`. -/
theorem isBallWeight_chartWeight (hs : ContDiffOn ℝ ∞ e e.source)
    (hss : ContDiffOn ℝ ∞ e.symm e.target) {V : Set E3} (hVo : IsOpen V)
    (hWc : ContDiffOn ℝ 2 (fun q : E3 × E3 => W q.1 q.2) (V ×ˢ {v | v ≠ 0}))
    (hWu : ∀ x ∈ V, ∀ v : E3, v ≠ 0 → IsUnit (W x v)) {y₀ : E3} {ρW : ℝ}
    (hball : closedBall y₀ ρW ⊆ e.target ∩ e.symm ⁻¹' V) :
    IsBallWeight (chartWeight e W) y₀ ρW := by
  set T := e.target ∩ e.symm ⁻¹' V with hT
  have hTo : IsOpen T := e.isOpen_inter_preimage_symm hVo
  have hmaps : ∀ q ∈ T ×ˢ {v : E3 | v ≠ 0},
      (e.symm q.1, fderiv ℝ e.symm q.1 q.2) ∈ V ×ˢ {v : E3 | v ≠ 0} := fun q hq =>
    ⟨hq.1.2, fderiv_symm_apply_ne_zero hs hss hq.1.1 hq.2⟩
  refine ⟨⟨T ×ˢ {v | v ≠ 0}, hTo.prod isOpen_ne, fun x hx v hv => ⟨hball hx, hv⟩, ?_,
    fun q hq => hWu _ (hmaps q hq).1 _ (hmaps q hq).2⟩⟩
  have hD : ContDiffOn ℝ 2 (fun y => fderiv ℝ e.symm y) e.target :=
    hss.fderiv_of_isOpen e.open_target (by norm_cast)
  have hsub : MapsTo Prod.fst (T ×ˢ {v : E3 | v ≠ 0}) e.target := fun q hq => hq.1.1
  have hin : ContDiffOn ℝ 2 (fun q : E3 × E3 => (e.symm q.1, fderiv ℝ e.symm q.1 q.2))
      (T ×ˢ {v | v ≠ 0}) :=
    ((hss.of_le (by norm_cast)).comp contDiff_fst.contDiffOn hsub).prodMk
      ((hD.comp contDiff_fst.contDiffOn hsub).clm_apply contDiff_snd.contDiffOn)
  exact hWc.comp hin hmaps

end ChartWeight

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Shift and cut-off.** If the times `t ∈ [a, b]` with `P t` are exactly the shifts `u + ts` of
the times `u ∈ [a', b']` with `Q u` (and these land in `(a, b]`), then the integral over `[a, b]`
of `Φ (t - ts)` cut to `P` is the integral over `[a', b']` of `Φ` cut to `Q`, and of any `Ψ`
equal to it almost everywhere. -/
private theorem integral_shift_cut {a b a' b' ts : ℝ} (hab : a ≤ b) (ha'b' : a' ≤ b')
    {P Q : ℝ → Prop}
    [DecidablePred P] [DecidablePred Q] (Φ Ψ : ℝ → E)
    (hfwd : ∀ t ∈ Icc a b, P t → t - ts ∈ Icc a' b' ∧ Q (t - ts))
    (hbwd : ∀ u ∈ Icc a' b', Q u → u + ts ∈ Ioc a b ∧ P (u + ts))
    (hΨ : ∀ᵐ u, u ∈ Ioc a' b' → Ψ u = if Q u then Φ u else 0) :
    ∫ t in a..b, (if P t then Φ (t - ts) else 0) = ∫ u in a'..b', Ψ u := by
  set Hc : ℝ → E := fun u => if Q u then Φ u else 0 with hHc
  set Kf : ℝ → E := (Icc a' b').indicator Hc with hKf
  have hpt : ∀ t ∈ Icc a b, (if P t then Φ (t - ts) else 0) = Kf (t - ts) := by
    intro t ht
    by_cases hP : P t
    · obtain ⟨hm, hq⟩ := hfwd t ht hP
      simp only [hP, ↓reduceIte, hKf, indicator_of_mem hm, hHc, hq]
    · simp only [hP, ↓reduceIte]
      by_cases hm : t - ts ∈ Icc a' b'
      · rw [hKf, indicator_of_mem hm]
        by_cases hq : Q (t - ts)
        · exfalso
          have := (hbwd _ hm hq).2
          rw [show t - ts + ts = t by ring] at this
          exact hP this
        · simp only [hHc, hq, ↓reduceIte]
      · rw [hKf, indicator_of_notMem hm]
  have step1 : ∫ t in a..b, (if P t then Φ (t - ts) else 0) = ∫ t in a..b, Kf (t - ts) :=
    intervalIntegral.integral_congr fun t ht => hpt t (by rwa [uIcc_of_le hab] at ht)
  rw [step1, intervalIntegral.integral_comp_sub_right (fun u => Kf u) ts,
    intervalIntegral.integral_of_le (by linarith)]
  have hKout : ∀ u ∉ Ioc (a - ts) (b - ts), Kf u = 0 := by
    intro u hu
    by_cases hm : u ∈ Icc a' b'
    · rw [hKf, indicator_of_mem hm]
      by_cases hq : Q u
      · exfalso
        have h1 := (hbwd u hm hq).1
        exact hu ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · simp only [hHc, hq, ↓reduceIte]
    · rw [hKf, indicator_of_notMem hm]
  have hBig1 : ∫ u in Ioc (a - ts) (b - ts), Kf u =
      ∫ u in Ioc (a - ts) (b - ts) ∪ Icc a' b', Kf u :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.union measurableSet_Icc)
      subset_union_left fun u hu => hKout u hu.2).symm
  have hBig2 : ∫ u in Ioc (a - ts) (b - ts) ∪ Icc a' b', Kf u = ∫ u in Icc a' b', Kf u :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.union measurableSet_Icc)
      subset_union_right fun u hu => by rw [hKf, indicator_of_notMem hu.2]
  have hKH : ∫ u in Icc a' b', Kf u = ∫ u in a'..b', Hc u := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := Hc) fun u hu => by
      rw [hKf, indicator_of_mem hu], integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ha'b']
  rw [hBig1, hBig2, hKH]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hΨ] with u hu hmem
  rw [uIoc_of_le ha'b'] at hmem
  exact (hu hmem).symm

/-- **The weighted integral of `capF` along a chord matched to a `G`-chord.** If the cap times of
`γ` with `|e⁻¹ γ| < r` are exactly the shifts of the times where `|ξ| < r`, with
`ξ (t - ts) = e⁻¹ (γ t)` and `ξ' (t - ts) = De⁻¹ (γ t) (γ' t)`, then
`∫ W_e(γ, γ') capF(γ) = ∫ W(ξ, ξ') f(ξ)` for `f` vanishing past `|z| = r` (the level set
`{|ξ| = r}` is null by the convexity of `|ξ|²`). -/
private theorem wcapF_integral_eq {N : ℕ} {W : MWeight N} {G : Form3D}
    {r₀ R r c₀ C M ρ η a b a' b' ts : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {f : E3 → Vec N} {γ γ' ξ ξ' ξ'' : ℝ → E3}
    (hab : a ≤ b) (hab' : a' ≤ b') (hκR : 0 < convexConst c₀ C M R)
    (hξ : ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a' b')
    (hQξ : ∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', ‖ξ s‖ ^ 2 / 2 + inner ℝ (ξ s) (ξ' s) * (t - s) +
      convexConst c₀ C M R / 2 * (t - s) ^ 2 ≤ ‖ξ t‖ ^ 2 / 2)
    (hf0 : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f z = 0)
    (hmatch : ∀ t ∈ Icc a b, γ t ∈ lensCap (e p) 1 ρ η → ‖e.symm (γ t)‖ < r →
      t - ts ∈ Icc a' b' ∧ ξ (t - ts) = e.symm (γ t) ∧
        ξ' (t - ts) = fderiv ℝ e.symm (γ t) (γ' t))
    (hback : ∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Ioc a b ∧
      (γ (u + ts) ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ (u + ts))‖ < r)) :
    ∫ t in a..b, chartWeight e W (γ t) (γ' t) (capF e r f (e p) ρ η (γ t)) =
      ∫ u in a'..b', W (ξ u) (ξ' u) (f (ξ u)) := by
  classical
  have hcongr : ∫ t in a..b, chartWeight e W (γ t) (γ' t) (capF e r f (e p) ρ η (γ t)) =
      ∫ t in a..b, (if γ t ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ t)‖ < r then
        W (ξ (t - ts)) (ξ' (t - ts)) (f (ξ (t - ts))) else 0) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp only [capF]
    by_cases hc : γ t ∈ lensCap (e p) 1 ρ η
    · rw [indicator_of_mem hc]
      by_cases hr : ‖e.symm (γ t)‖ < r
      · obtain ⟨-, h1, h2⟩ := hmatch t ht hc hr
        simp only [hc, hr, and_self, ↓reduceIte, h1, h2, chartWeight]
      · simp only [hc, hr, and_false, ↓reduceIte, map_zero]
    · rw [indicator_of_notMem hc]
      simp only [hc, false_and, ↓reduceIte, map_zero]
  rw [hcongr]
  have hξc : ContinuousOn ξ (Icc a' b') := fun u hu => (hξ.hasDeriv_γ u hu).continuousWithinAt
  have hnull := volume_level_eq_zero (ψ := fun u => ‖ξ u‖ ^ 2 / 2)
    (ψ' := fun u => inner ℝ (ξ u) (ξ' u)) hκR ((hξc.norm.pow 2).div_const 2) hQξ (r ^ 2 / 2)
  refine integral_shift_cut hab hab' (Q := fun u => ‖ξ u‖ < r)
    (fun u => W (ξ u) (ξ' u) (f (ξ u))) (fun u => W (ξ u) (ξ' u) (f (ξ u)))
    (fun t ht hP => ?_) hback ?_
  · obtain ⟨h0, h1, -⟩ := hmatch t ht hP.1 hP.2
    exact ⟨h0, by rw [h1]; exact hP.2⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with u hu hmem
    have hmem' : u ∈ Icc a' b' := Ioc_subset_Icc_self hmem
    split_ifs with hξr
    · rfl
    · have hne : ‖ξ u‖ ≠ r := fun h => hu ⟨hmem', by simp only [h]⟩
      rw [hf0 _ (hξ.in_shell u hmem') (lt_of_le_of_ne (not_lt.1 hξr) hne.symm), map_zero]

/-- **A window around the ball times.** If a continuous curve with `|γ|²/2` above a parabola
starts and ends outside the closed ball `B_ρ` and meets it, then there is a window `[j₁, j₂]` with
ends outside `B_ρ`, containing every time in `B_ρ`, on which the curve stays in any open set `W`
that holds the curve's points in `B_ρ`. -/
private theorem exists_chord_window {γ γ' : ℝ → E3} {a b ρ κ t₀ : ℝ} {W : Set E3} (hρ : 0 < ρ)
    (hγc : ContinuousOn γ (Icc a b)) (hκ : 0 < κ)
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖γ s‖ ^ 2 / 2 + inner ℝ (γ s) (γ' s) * (t - s) +
      κ / 2 * (t - s) ^ 2 ≤ ‖γ t‖ ^ 2 / 2)
    (hγa : ρ < ‖γ a‖) (hγb : ρ < ‖γ b‖) (hWo : IsOpen W)
    (hW : ∀ t ∈ Icc a b, ‖γ t‖ ≤ ρ → γ t ∈ W) (ht₀ : t₀ ∈ Icc a b) (ht₀ρ : ‖γ t₀‖ ≤ ρ) :
    ∃ j₁ j₂, a ≤ j₁ ∧ j₁ < j₂ ∧ j₂ ≤ b ∧ t₀ ∈ Icc j₁ j₂ ∧ ρ < ‖γ j₁‖ ∧ ρ < ‖γ j₂‖ ∧
      (∀ t ∈ Icc j₁ j₂, γ t ∈ W) ∧ (∀ t ∈ Icc a b, ‖γ t‖ ≤ ρ → t ∈ Icc j₁ j₂) := by
  set T := {t ∈ Icc a b | ‖γ t‖ ≤ ρ} with hTdef
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hγc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun t ht => ht.1
  have ht₀T : t₀ ∈ T := ⟨ht₀, ht₀ρ⟩
  have hTne : T.Nonempty := ⟨t₀, ht₀T⟩
  set t₁ := sInf T
  set t₂ := sSup T
  have ht₁ := hTc.sInf_mem hTne
  have ht₂ := hTc.sSup_mem hTne
  have hTsub : ∀ t ∈ T, t₁ ≤ t ∧ t ≤ t₂ := fun t ht =>
    ⟨csInf_le hTc.bddBelow ht, le_csSup hTc.bddAbove ht⟩
  have hTint : ∀ t, t₁ ≤ t → t ≤ t₂ → t ∈ T := fun t h1 h2 => by
    have hm := le_max_of_above_parabola hκ hQ ht₁.1 ht₂.1 h1 h2
    refine ⟨⟨ht₁.1.1.trans h1, h2.trans ht₂.1.2⟩, ?_⟩
    have e1 : ‖γ t₁‖ ^ 2 / 2 ≤ ρ ^ 2 / 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) ht₁.2 2; linarith
    have e2 : ‖γ t₂‖ ^ 2 / 2 ≤ ρ ^ 2 / 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) ht₂.2 2; linarith
    have : ‖γ t‖ ^ 2 ≤ ρ ^ 2 := by have := max_le e1 e2; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 this
  have hat₁ : a < t₁ := by
    refine lt_of_le_of_ne ht₁.1.1 fun h => ?_
    have h2 : ‖γ t₁‖ ≤ ρ := ht₁.2
    rw [← h] at h2; linarith
  have ht₂b : t₂ < b := by
    refine lt_of_le_of_ne ht₂.1.2 fun h => ?_
    have h2 : ‖γ t₂‖ ≤ ρ := ht₂.2
    rw [h] at h2; linarith
  have hwin : ∀ t ∈ T, ∃ τ > 0, ∀ u ∈ Icc a b, dist u t < τ → γ u ∈ W := fun t ht => by
    have hmem : W ∈ 𝓝 (γ t) := hWo.mem_nhds (hW t ht.1 ht.2)
    obtain ⟨τ, hτ, hτW⟩ := Metric.mem_nhdsWithin_iff.1 ((hγc t ht.1).preimage_mem_nhdsWithin hmem)
    exact ⟨τ, hτ, fun u hu hd => hτW ⟨hd, hu⟩⟩
  obtain ⟨τ₁, hτ₁, hW₁⟩ := hwin t₁ ht₁
  obtain ⟨τ₂, hτ₂, hW₂⟩ := hwin t₂ ht₂
  set j₁ := max a (t₁ - τ₁ / 2)
  set j₂ := min b (t₂ + τ₂ / 2)
  have hj₁ : j₁ < t₁ := max_lt hat₁ (by linarith)
  have hj₂ : t₂ < j₂ := lt_min ht₂b (by linarith)
  have haj₁ : a ≤ j₁ := le_max_left _ _
  have hj₂b : j₂ ≤ b := min_le_left _ _
  have ht₁₂ : t₁ ≤ t₂ := (hTsub t₀ ht₀T).1.trans (hTsub t₀ ht₀T).2
  have hJab : ∀ t ∈ Icc j₁ j₂, t ∈ Icc a b := fun t ht => ⟨haj₁.trans ht.1, ht.2.trans hj₂b⟩
  refine ⟨j₁, j₂, haj₁, by linarith, hj₂b,
    ⟨hj₁.le.trans (hTsub t₀ ht₀T).1, (hTsub t₀ ht₀T).2.trans hj₂.le⟩, ?_, ?_, ?_,
    fun t ht hρt => ⟨hj₁.le.trans (hTsub t ⟨ht, hρt⟩).1, (hTsub t ⟨ht, hρt⟩).2.trans hj₂.le⟩⟩
  · by_contra h
    linarith [(hTsub j₁ ⟨hJab j₁ (left_mem_Icc.2 (by linarith)), not_lt.1 h⟩).1]
  · by_contra h
    linarith [(hTsub j₂ ⟨hJab j₂ (right_mem_Icc.2 (by linarith)), not_lt.1 h⟩).2]
  · intro t ht
    rcases lt_or_ge t t₁ with h1 | h1
    · refine hW₁ t (hJab t ht) ?_
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : t₁ - τ₁ / 2 ≤ t := (le_max_right _ _).trans ht.1
      linarith
    rcases le_or_gt t t₂ with h2 | h2
    · have := hTint t h1 h2; exact hW t this.1 this.2
    · refine hW₂ t (hJab t ht) ?_
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : t ≤ t₂ + τ₂ / 2 := ht.2.trans (min_le_right _ _)
      linarith

/-- **The two chords see `|·| < r` at the same times.** If `ζ` on `[j₁, j₂]` (minimal at `ts`,
ends outside `B_r`) and `ξ` on `[a', b']` (ends on `S_R`, `R ≥ r`) have `|·|²/2` above parabolas
and agree after the shift by `ts` on the overlap, then `|ζ t| < r` puts `t - ts` in `[a', b']` and
`|ξ u| < r` puts `u + ts` in `[j₁, j₂]`. -/
private theorem chord_overlap_times {ζ ζ' ξ ξ' : ℝ → E3} {j₁ j₂ a' b' ts κ κ' r R : ℝ}
    (hκ' : 0 < κ') (hκR : 0 < κ)
    (hQζ : ∀ s ∈ Icc j₁ j₂, ∀ t ∈ Icc j₁ j₂, ‖ζ s‖ ^ 2 / 2 + inner ℝ (ζ s) (ζ' s) * (t - s) +
      κ' / 2 * (t - s) ^ 2 ≤ ‖ζ t‖ ^ 2 / 2)
    (hQξ : ∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', ‖ξ s‖ ^ 2 / 2 + inner ℝ (ξ s) (ξ' s) * (t - s) +
      κ / 2 * (t - s) ^ 2 ≤ ‖ξ t‖ ^ 2 / 2)
    (hts : ts ∈ Icc j₁ j₂) (htsI : ts ∈ Ioo j₁ j₂) (hts0 : inner ℝ (ζ ts) (ζ' ts) = 0)
    (hξin0 : (0 : ℝ) ∈ Icc a' b') (hξd0 : inner ℝ (ξ 0) (ξ' 0) = 0) (ha' : a' < 0) (hb' : 0 < b')
    (huniq : ∀ u ∈ Icc (max a' (j₁ - ts)) (min b' (j₂ - ts)), ξ u = ζ (u + ts))
    (hξa : ‖ξ a'‖ = R) (hξb : ‖ξ b'‖ = R) (hrR : r ≤ R) (hj₁r : r < ‖ζ j₁‖)
    (hj₂r : r < ‖ζ j₂‖) :
    (∀ t ∈ Icc j₁ j₂, ‖ζ t‖ < r → t - ts ∈ Icc a' b') ∧
      (∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Icc j₁ j₂) := by
  set L := max a' (j₁ - ts)
  set U := min b' (j₂ - ts)
  have hL0 : L ≤ 0 := max_le ha'.le (by linarith [htsI.1])
  have hU0 : 0 ≤ U := le_min hb'.le (by linarith [htsI.2])
  have hsqlt : ∀ {x y : ℝ}, 0 ≤ y → x ^ 2 / 2 ≤ y ^ 2 / 2 → x ≤ y := fun {x y} hy h => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  -- (i) where `|ζ| < r` on `J`, the time is in `ξ`'s interval
  have hi : ∀ t ∈ Icc j₁ j₂, ‖ζ t‖ < r → t - ts ∈ Icc a' b' := by
    intro t ht hζt
    refine ⟨?_, ?_⟩
    · by_contra hcon
      rw [not_le] at hcon
      have haU : a' ∈ Icc L U := ⟨max_le le_rfl (by linarith [ht.1]), ha'.le.trans hU0⟩
      have h1 := huniq a' haU
      have hmon := le_of_above_parabola_left hκ' hQζ hts hts0
        (show a' + ts ∈ Icc j₁ j₂ from ⟨by linarith [ht.1], by linarith [htsI.2]⟩) ht
        (by linarith) (by linarith)
      rw [← h1, hξa] at hmon
      have := hsqlt (norm_nonneg _) hmon
      linarith
    · by_contra hcon
      rw [not_le] at hcon
      have hbU : b' ∈ Icc L U := ⟨hL0.trans hb'.le, le_min le_rfl (by linarith [ht.2])⟩
      have h1 := huniq b' hbU
      have hmon := le_of_above_parabola hκ' hQζ hts hts0
        (show b' + ts ∈ Icc j₁ j₂ from ⟨by linarith [htsI.1], by linarith [ht.2]⟩) ht
        (by linarith) (by linarith)
      rw [← h1, hξb] at hmon
      have := hsqlt (norm_nonneg _) hmon
      linarith
  -- (ii) where `|ξ| < r`, the time is in `J`
  have hii : ∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Icc j₁ j₂ := by
    intro u hu hξu
    refine ⟨?_, ?_⟩
    · by_contra hcon
      rw [not_le] at hcon
      set v := j₁ - ts
      have hvU : v ∈ Icc L U := ⟨max_le (by linarith [hu.1]) le_rfl,
        (by linarith [htsI.1] : v ≤ 0).trans hU0⟩
      have hva : v ∈ Icc a' b' := ⟨by linarith [hu.1], by linarith [htsI.1]⟩
      have h1 := huniq v hvU
      have hmon := le_of_above_parabola_left hκR hQξ hξin0 hξd0 hva hu
        (by linarith [htsI.1]) (by linarith)
      rw [h1, show v + ts = j₁ by ring] at hmon
      have := hsqlt (norm_nonneg _) hmon
      linarith
    · by_contra hcon
      rw [not_le] at hcon
      set v := j₂ - ts
      have hvU : v ∈ Icc L U := ⟨hL0.trans (by linarith [htsI.2]),
        le_min (by linarith [hu.2]) le_rfl⟩
      have hvb : v ∈ Icc a' b' := ⟨by linarith [htsI.2], by linarith [hu.2]⟩
      have h1 := huniq v hvU
      have hmon := le_of_above_parabola hκR hQξ hξin0 hξd0 hvb hu (by linarith [htsI.2])
        (by linarith)
      rw [h1, show v + ts = j₂ by ring] at hmon
      have := hsqlt (norm_nonneg _) hmon
      linarith
  exact ⟨hi, hii⟩

/-- **Weighted chord transfer.** A `g`-chord `γ` of the chart metric launched in the cap cone sees
the pulled-back function `capF`, weighted by the pulled-back weight `chartWeight e W`, with zero
integral, when `f` has zero weighted `G`-X-ray over the shell chords and vanishes past `|z| = r`:
either `γ` never meets the cap where `|e⁻¹ γ| < r`, or it is there a shifted `G`-chord `ξ` of the
shell with both ends on `S_R` and matching velocities, and `∫ W_e(γ, γ') capF(γ) = ∫ W(ξ, ξ') f(ξ)`.
-/
theorem wchord_transfer (h5g : A5GeodesicStatement) {N : ℕ} {W : MWeight N} {G g : Form3D}
    {r₀ R R' r c₀ C M K c₀' C' M' K' ρ η cg Cg Mg Kg : ℝ} {p : E3}
    {e : OpenPartialHomeomorph E3 E3} {f : E3 → Vec N}
    (hG : SmoothMetric G) (hgm : GoodMetric g ρ (e p) cg Cg Mg Kg) (hch : CapChart G r p e g ρ)
    (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r ≤ R) (hRR' : R ≤ R')
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hK0 : 0 ≤ K) (hK : DerivLipschitz (metricDeriv G) R K)
    (hc₀' : 0 < c₀') (hC' : 0 < C') (hM' : 0 ≤ M')
    (hg' : CollarMetricBounds G (metricDeriv G) r₀ R' c₀' C' M')
    (hconv' : 3 / (2 * c₀') * M' * R' < 1) (hK0' : 0 ≤ K')
    (hK' : DerivLipschitz (metricDeriv G) R' K')
    (hη : η ≤ ρ / 2)
    (hcapW : ∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R')
    (hf0 : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f z = 0)
    (hI : WShellXRayVanishes G (metricDeriv G) r₀ R W f)
    (γ γ' γ'' : ℝ → E3) (a b s : ℝ) (hab : a < b)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b)
    (hγa : ‖γ a‖ = 2 * ρ) (hγb : ‖γ b‖ = 2 * ρ) (hs : s ∈ Icc a b)
    (hcone : InCapCone (e p) 1 ρ η (convexConst cg Cg Mg ((1 + 1) * (2 * ρ))) (γ s) (γ' s)) :
    ∫ t in a..b, chartWeight e W (γ t) (γ' t) (capF e r f (e p) ρ η (γ t)) = 0 := by
  have hρ := hgm.ρ_pos
  have hcg := hgm.c₀_pos
  have hCg := hgm.C_pos
  have hMg := hgm.M_nonneg
  have hgb := hgm.bounds
  have hconvg : 3 / (2 * cg) * Mg * ((1 + 1) * (2 * ρ)) < 1 := by
    have := hgm.convex; ring_nf; ring_nf at this; linarith
  set Ω : Set E3 := e.target ∩ e.symm ⁻¹' {z | r₀ < ‖z‖ ∧ ‖z‖ < R'} with hWdef
  have hWo : IsOpen Ω := e.isOpen_inter_preimage_symm
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hcapW' : lensCap (e p) 1 ρ η ⊆ Ω := fun y hy =>
    ⟨(hcapW y hy).1, (hcapW y hy).2.1, (hcapW y hy).2.2⟩
  -- the depth is positive along the whole chord
  have hdep : ∀ t ∈ Icc a b, 0 < capDepth (e p) 1 ρ η (γ t) :=
    depth_pos_of_cone hcg hCg hMg zero_le_one hgm.norm_x₁ (by linarith) hconvg hgb hγ hs hcone
  have hcapof : ∀ t ∈ Icc a b, ‖γ t‖ ≤ ρ → γ t ∈ lensCap (e p) 1 ρ η := fun t ht hρt => by
    refine ⟨hρt, ?_⟩
    have := hdep t ht
    simp only [capDepth] at this
    have h0 : 0 ≤ (1 + 1) * ρ - η := by linarith
    nlinarith [norm_nonneg (γ t + (1 : ℝ) • e p)]
  -- the integrand vanishes unless the chord is in the cap and `|e⁻¹ γ| < r`
  set B := {t ∈ Icc a b | γ t ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ t)‖ < r}
  rcases B.eq_empty_or_nonempty with hB | hB
  · refine intervalIntegral.integral_congr_ae ?_ |>.trans intervalIntegral.integral_zero
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hab.le] at ht
    simp only [capF]
    by_cases hc : γ t ∈ lensCap (e p) 1 ρ η
    · rw [indicator_of_mem hc]
      split_ifs with hr
      · exact absurd (show t ∈ B from ⟨Ioc_subset_Icc_self ht, hc, hr⟩) (hB ▸ notMem_empty t)
      · exact map_zero _
    · rw [indicator_of_notMem hc]
      exact map_zero _
  obtain ⟨t₀, ht₀⟩ := hB
  have hγc : ContinuousOn γ (Icc a b) := fun t ht => (hγ.hasDeriv_γ t ht).continuousWithinAt
  have hκg : 0 < convexConst cg Cg Mg (2 * ρ) := by
    have : 3 / (2 * cg) * Mg * (2 * ρ) < 1 := by
      have h1 : 3 / (2 * cg) * Mg * (2 * ρ) ≤ 3 / (2 * cg) * Mg * ((1 + 1) * (2 * ρ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact div_pos (by linarith) hCg
  have hconvg2 : 3 / (2 * cg) * Mg * (2 * ρ) < 1 := by
    have h1 : 3 / (2 * cg) * Mg * (2 * ρ) ≤ 3 / (2 * cg) * Mg * ((1 + 1) * (2 * ρ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hQγ := shell_normSq_above hcg hCg hMg (by linarith) hconvg2 hgb hγ
  obtain ⟨j₁, j₂, haj₁, hj₁₂, hj₂b, ht₀J, hj₁ρ, hj₂ρ, hJW, hJin⟩ :=
    exists_chord_window hρ hγc hκg hQγ (by rw [hγa]; linarith) (by rw [hγb]; linarith) hWo
      (fun t ht hρt => hcapW' (hcapof t ht hρt)) ht₀.1 ht₀.2.1.1
  have hJab : ∀ t ∈ Icc j₁ j₂, t ∈ Icc a b := fun t ht => ⟨haj₁.trans ht.1, ht.2.trans hj₂b⟩
  -- the pulled-back curve is a `G`-geodesic of the extended shell on `J`
  have hj₁₂ : j₁ < j₂ := by linarith
  have hJg : GeodesicOn g (metricDeriv g) γ γ' γ'' j₁ j₂ :=
    shell_toGeodesicOn (hγ.mono haj₁ hj₂b)
  obtain ⟨ζ'', hζG⟩ := h5g G g r ρ p e hG hgm.toSmoothMetric hch γ γ' γ'' j₁ j₂ hj₁₂ hJg
    fun t ht => (hJW t ht).1
  set ζ : ℝ → E3 := fun t => e.symm (γ t) with hζdef
  set ζ' : ℝ → E3 := fun t => fderiv ℝ e.symm (γ t) (γ' t) with hζ'def
  have hζ : ShellGeodesicOn G (metricDeriv G) ζ ζ' ζ'' r₀ R' j₁ j₂ :=
    geodesicOn_toShell hζG fun t ht => ⟨(hJW t ht).2.1.le, (hJW t ht).2.2.le⟩
  have hζsrc : ∀ t ∈ Icc j₁ j₂, ζ t ∈ e.source := fun t ht => e.map_target (hJW t ht).1
  have hζe : ∀ t ∈ Icc j₁ j₂, e (ζ t) = γ t := fun t ht => e.right_inv (hJW t ht).1
  -- `|ζ| ≤ r` forces `|γ| ≤ ρ`
  have hζin : ∀ t ∈ Icc j₁ j₂, ‖ζ t‖ ≤ r → ‖γ t‖ ≤ ρ := fun t ht h => by
    rw [← hζe t ht]; exact hch.inside _ (hζsrc t ht) h
  have hj₁r : r < ‖ζ j₁‖ := by
    by_contra hcon
    have h1 := hζin j₁ (left_mem_Icc.2 hj₁₂.le) (not_lt.1 hcon)
    linarith
  have hj₂r : r < ‖ζ j₂‖ := by
    by_contra hcon
    have h1 := hζin j₂ (right_mem_Icc.2 hj₁₂.le) (not_lt.1 hcon)
    linarith
  -- the minimum of `|ζ|` on `J`
  have hζc : ContinuousOn ζ (Icc j₁ j₂) := fun t ht => (hζ.hasDeriv_γ t ht).continuousWithinAt
  obtain ⟨ts, hts, htsmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hj₁₂.le)
    hζc.norm
  have htsr : ‖ζ ts‖ < r := (htsmin ht₀J).trans_lt ht₀.2.2
  have htsI : ts ∈ Ioo j₁ j₂ := by
    refine ⟨lt_of_le_of_ne hts.1 fun h => ?_, lt_of_le_of_ne hts.2 fun h => ?_⟩
    · rw [h] at hj₁r; linarith
    · rw [← h] at hj₂r; linarith
  have hts0 : inner ℝ (ζ ts) (ζ' ts) = 0 :=
    shell_inner_eq_zero_of_min hζ htsI fun u hu => htsmin hu
  have htsr₀ : r₀ < ‖ζ ts‖ := (hJW ts hts).2.1
  -- the `G`-chord through `ζ ts` with velocity `ζ' ts`
  have hR : 0 < R := hr₀.trans_le (hr₀r.le.trans hrR)
  set x₀ : E3 := R • EuclideanSpace.single 0 1
  have hx₀ : ‖x₀‖ = R := by simp [x₀, norm_smul, abs_of_pos hR]
  have hκ : 0 < convexConst c₀ C M ((1 + 0) * R) := by
    rw [add_zero, one_mul]; exact div_pos (by linarith) hC
  obtain ⟨ξ, ξ', ξ'', a', b', ha', hb', hξ, hξ0, hξ'0, hξa, hξb⟩ :=
    exists_shell_chord_of_cone (η := R - r₀) hR hc₀ hC hM hK0 le_rfl hx₀ le_rfl le_rfl
      (by rwa [add_zero, one_mul]) hg hK (htsr.trans_le hrR) (hζG.unit ts hts) (by
        change inner ℝ (ζ ts + (0 : ℝ) • x₀) (ζ' ts) ^ 2 < 2 * convexConst c₀ C M ((1 + 0) * R) *
          capDepth x₀ 0 R (R - r₀) (ζ ts)
        rw [zero_smul, add_zero, hts0]
        simp only [capDepth, zero_smul, add_zero, one_mul]
        have : r₀ ^ 2 < ‖ζ ts‖ ^ 2 := pow_lt_pow_left₀ htsr₀ hr₀.le two_ne_zero
        have e1 : (R - (R - r₀)) = r₀ := by ring
        have hκR : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
        rw [e1]
        nlinarith)
  -- `ξ = ζ (· + ts)` on the overlap of the two intervals
  set L := max a' (j₁ - ts)
  set U := min b' (j₂ - ts)
  have hL0 : L ≤ 0 := max_le ha'.le (by linarith [htsI.1])
  have hU0 : 0 ≤ U := le_min hb'.le (by linarith [htsI.2])
  have hξL : ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R' L U :=
    shell_mono_radius (hξ.mono (le_max_left _ _) (min_le_left _ _)) hRR'
  have hζL : ShellGeodesicOn G (metricDeriv G) (fun u => ζ (u + ts)) (fun u => ζ' (u + ts))
      (fun u => ζ'' (u + ts)) r₀ R' L U :=
    (hζ.shift ts (a' := j₁ - ts) (b' := j₂ - ts) (by ring) (by ring)).mono (le_max_right _ _)
      (min_le_right _ _)
  have hR' : 0 < R' := hR.trans_le hRR'
  have huniq2 : ∀ u ∈ Icc L U, ξ u = ζ (u + ts) ∧ ξ' u = ζ' (u + ts) := fun u hu =>
    ShellGeodesicOn.unique hR' hc₀' hM' hK0' hg' hK' hξL hζL ⟨hL0, hU0⟩
      (by rw [hξ0, zero_add]) (by rw [hξ'0, zero_add]) hu
  have huniq : ∀ u ∈ Icc L U, ξ u = ζ (u + ts) := fun u hu => (huniq2 u hu).1
  -- convexity of `|ζ|²` on `J` and of `|ξ|²` on `[a', b']`
  have hκ' : 0 < convexConst c₀' C' M' R' := div_pos (by linarith) hC'
  have hκR : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hQζ := shell_normSq_above hc₀' hC' hM' hR'.le hconv' hg' hζ
  have hQξ := shell_normSq_above hc₀ hC hM hR.le hconv hg hξ
  have hξin0 : (0 : ℝ) ∈ Icc a' b' := ⟨ha'.le, hb'.le⟩
  have hξd0 : inner ℝ (ξ 0) (ξ' 0) = 0 := by rw [hξ0, hξ'0]; exact hts0
  obtain ⟨hi, hii⟩ := chord_overlap_times hκ' hκR hQζ hQξ hts htsI (by rw [hζdef]; exact hts0)
    hξin0 hξd0 ha' hb' huniq hξa hξb hrR hj₁r hj₂r
  -- the integrand, written along `ξ`
  have hmatch : ∀ t ∈ Icc a b, γ t ∈ lensCap (e p) 1 ρ η → ‖e.symm (γ t)‖ < r →
      t - ts ∈ Icc a' b' ∧ ξ (t - ts) = e.symm (γ t) ∧
        ξ' (t - ts) = fderiv ℝ e.symm (γ t) (γ' t) := by
    intro t ht hc hr
    have htJ : t ∈ Icc j₁ j₂ := hJin t ht hc.1
    have hmem := hi t htJ hr
    have htU : t - ts ∈ Icc L U := ⟨max_le hmem.1 (by linarith [htJ.1]),
      le_min hmem.2 (by linarith [htJ.2])⟩
    have he := huniq2 (t - ts) htU
    rw [show t - ts + ts = t by ring] at he
    exact ⟨hmem, he.1, he.2⟩
  have hback : ∀ u ∈ Icc a' b', ‖ξ u‖ < r → u + ts ∈ Ioc a b ∧
      (γ (u + ts) ∈ lensCap (e p) 1 ρ η ∧ ‖e.symm (γ (u + ts))‖ < r) := by
    intro u hmem hξr
    have htJ := hii u hmem hξr
    have htU : u ∈ Icc L U := ⟨max_le hmem.1 (by linarith [htJ.1]),
      le_min hmem.2 (by linarith [htJ.2])⟩
    have hζr : ‖ζ (u + ts)‖ < r := by rw [← huniq u htU]; exact hξr
    have h1 := hζin _ htJ hζr.le
    have hab' := hJab _ htJ
    refine ⟨⟨lt_of_le_of_ne hab'.1 fun h => ?_, hab'.2⟩, hcapof _ hab' h1, hζr⟩
    rw [← h, hγa] at h1
    linarith
  rw [wcapF_integral_eq hab.le (by linarith) hκR hξ hQξ hf0 hmatch hback]
  exact hI ξ ξ' ξ'' a' b' (by linarith) hξ hξa hξb

end Transfer

/-! ## `WA7`: the cover -/

/-- **`WA7`.** The X-ray transform with a matrix weight of the shell `r₀ ≤ |z| ≤ R` is injective
on continuous `ℝᴺ`-valued functions, for a `C³` metric `G` with the collar bounds and convex
spheres. -/
theorem wa7 : WA7Statement := by
  classical
  intro N G r₀ R c₀ C M W hG hr₀ hr₀R hc₀ hC hM hg hconv hW f hfc hI
  obtain ⟨V, hVo, hshV, hWc, hWu⟩ := hW.exists_open
  obtain ⟨R', c₀', C', M', hRR', hc₀', hC', hM', hg', hconv'⟩ :=
    exists_collar_extend hG hr₀ hr₀R hc₀ hC hM hg hconv
  obtain ⟨K, hK0, hK⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R
  obtain ⟨K', hK0', hK'⟩ := exists_derivLipschitz_metricDeriv (hG.smooth.of_le (by norm_num)) R'
  refine outer_shell_vanishing_of_continuousOn_3D hr₀ hr₀R hfc fun r hr => ?_
  intro hf0 x₀ hx₀
  have hx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.1 hx₀
  obtain ⟨e, g, ρ, cg, Cg, Mg, Kg, hch, hgm⟩ :=
    a5_chart G r₀ R r c₀ C M x₀ hG hr₀ hr.1 hr.2 hx hc₀ hC hM hg hconv
  have hρ := hgm.ρ_pos
  have hx₁ : ‖e x₀‖ = ρ := hgm.norm_x₁
  have hx₀sh : x₀ ∈ outerShell3D r₀ R := ⟨by rw [hx]; exact hr.1.le, by rw [hx]; exact hr.2⟩
  -- a ball around `e x₀` whose pull-back lies in the extended shell and in the weight's set
  set Ω : Set E3 := e.target ∩ e.symm ⁻¹' ({z | r₀ < ‖z‖ ∧ ‖z‖ < R'} ∩ V) with hΩdef
  have hΩo : IsOpen Ω := e.isOpen_inter_preimage_symm
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter hVo)
  have hxΩ : e x₀ ∈ Ω := ⟨e.map_source hch.mem, by
    simp only [mem_preimage, e.left_inv hch.mem]
    exact ⟨⟨by rw [hx]; exact hr.1, by rw [hx]; exact hr.2.trans_lt hRR'⟩, hshV hx₀sh⟩⟩
  obtain ⟨ε₀, hε₀, hεΩ₀⟩ := Metric.isOpen_iff.1 hΩo _ hxΩ
  set ε := ε₀ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεΩ : ball (e x₀) ε ⊆ Ω := (ball_subset_ball (by linarith)).trans hεΩ₀
  have hcl : closedBall (e x₀) ε ⊆ e.target ∩ e.symm ⁻¹' V := fun y hy => by
    have h := hεΩ₀ (closedBall_subset_ball (by linarith) hy)
    exact ⟨h.1, h.2.2⟩
  have hWb : IsBallWeight (chartWeight e W) (e x₀) ε :=
    isBallWeight_chartWeight hch.smooth hch.smooth_symm hVo hWc hWu hcl
  obtain ⟨η₀, hη₀, hcoer⟩ :=
    wa6 N g ρ (e x₀) cg Cg Mg Kg 1 (chartWeight e W) ε hgm hε hWb one_pos le_rfl
  set η := min (min (η₀ / 2) (ρ / 2)) (ε ^ 2 / (4 * ρ)) with hηdef
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hηη₀ : η < η₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hηρ : η ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : 4 * ρ * η ≤ ε ^ 2 := by
    have h1 : η ≤ ε ^ 2 / (4 * ρ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hcapB : lensCap (e x₀) 1 ρ η ⊆ ball (e x₀) ε := fun y hy => by
    have h1 := lensCap_subset_ball one_pos hx₁ (by linarith) hy
    have h2 : ‖y - e x₀‖ < ε := by
      have : ‖y - e x₀‖ ^ 2 < ε ^ 2 := by linarith
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 this
    rwa [mem_ball, dist_eq_norm]
  have hcapW : ∀ y ∈ lensCap (e x₀) 1 ρ η, y ∈ e.target ∧ r₀ < ‖e.symm y‖ ∧ ‖e.symm y‖ < R' := by
    intro y hy
    have := hεΩ (hcapB hy)
    exact ⟨this.1, this.2.1.1, this.2.1.2⟩
  -- the pulled-back function and its properties
  set Vr : Set E3 := e.target ∩ e.symm ⁻¹' ball 0 r with hVrdef
  have hVro : IsOpen Vr := e.isOpen_inter_preimage_symm isOpen_ball
  set S := lensCap (e x₀) 1 ρ η ∩ Vr with hSdef
  set F := capF e r f (e x₀) ρ η with hFdef
  have hFeq : F = S.indicator (fun y => f (e.symm y)) := by
    funext y
    simp only [hFdef, capF]
    by_cases hy : y ∈ lensCap (e x₀) 1 ρ η
    · rw [indicator_of_mem hy]
      by_cases hr' : ‖e.symm y‖ < r
      · have hyS : y ∈ S := ⟨hy, (hcapW y hy).1, mem_ball_zero_iff.2 hr'⟩
        simp only [hr', ↓reduceIte, indicator_of_mem hyS]
      · have hyS : y ∉ S := fun (h : y ∈ S) => hr' (mem_ball_zero_iff.1 h.2.2)
        simp only [hr', ↓reduceIte, indicator_of_notMem hyS]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun (h : y ∈ S) => hy h.1]
  have hsh : ∀ y ∈ S, e.symm y ∈ outerShell3D r₀ R := fun y hy =>
    ⟨(hcapW y hy.1).2.1.le, (mem_ball_zero_iff.1 hy.2.2).le.trans hr.2⟩
  have hFc : ContinuousOn (fun y => f (e.symm y)) S :=
    hfc.comp (e.continuousOn_symm.mono fun y hy => hy.2.1) hsh
  have hSm : MeasurableSet S := measurableSet_lensCap.inter hVro.measurableSet
  have hshc : IsCompact (outerShell3D r₀ R) := (isCompact_closedBall (0 : E3) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
  obtain ⟨m, hm⟩ := hshc.exists_bound_of_continuousOn hfc
  have hCF : VCapFn (e x₀) 1 ρ η F := by
    refine ⟨?_, ⟨max m 0, fun y => ?_⟩, fun y hy => ?_⟩
    · rw [hFeq, ← piecewise_eq_indicator]
      exact hFc.measurable_piecewise continuousOn_const hSm
    · rw [hFeq]
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        exact (hm _ (hsh y hy)).trans (le_max_left _ _)
      · rw [indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
    · simp only [hFdef, capF, indicator_of_notMem hy]
  have hae := wa7_measurable N g ρ (e x₀) cg Cg Mg Kg 1 η (chartWeight e W) ε hgm hε hWb one_pos
    le_rfl hη0 hηρ hcapB (hcoer η ⟨hη0, hηη₀⟩) F hCF fun γ γ' γ'' a b s hab hγ hγa hγb hs _ hcone =>
      wchord_transfer a5_geodesic hG hgm hch hr₀ hr.1 hr.2 hRR'.le hc₀ hC hM hg hconv hK0 hK hc₀'
        hC' hM' hg' hconv' hK0' hK' hηρ hcapW hf0 hI γ γ' γ'' a b s hab hγ hγa hγb hs hcone
  -- from almost everywhere to everywhere on an open set
  set O : Set E3 := {y | 0 < capDepth (e x₀) 1 ρ η y} ∩ ball 0 ρ ∩ Vr with hOdef
  have hOo : IsOpen O :=
    ((isOpen_lt continuous_const contDiff_capDepth.continuous).inter isOpen_ball).inter hVro
  have hOS : O ⊆ S := fun y hy => by
    refine ⟨⟨(mem_ball_zero_iff.1 hy.1.2).le, ?_⟩, hy.2⟩
    have h1 : 0 < capDepth (e x₀) 1 ρ η y := hy.1.1
    simp only [capDepth] at h1
    have h0 : 0 ≤ (1 + 1) * ρ - η := by linarith
    nlinarith [norm_nonneg (y + (1 : ℝ) • e x₀)]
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
  -- a ball around `x₀` that the chart maps into `O` below radius `r`
  have hdep0 : 0 < capDepth (e x₀) 1 ρ η (e x₀) := by
    simp only [capDepth, one_smul]
    rw [← two_smul ℝ (e x₀), norm_smul, hx₁, Real.norm_two]
    nlinarith
  have hev : ∀ᶠ z in 𝓝 x₀, z ∈ e.source ∧ 0 < capDepth (e x₀) 1 ρ η (e z) :=
    (e.open_source.eventually_mem hch.mem).and
      ((contDiff_capDepth.continuous.continuousAt.comp (e.continuousAt hch.mem)).eventually
        (lt_mem_nhds hdep0))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hin : ∀ z ∈ e.source, ‖z‖ < r → ‖e z‖ < ρ := by
    intro z hz hzr
    have hopen : IsOpen (e '' (e.source ∩ ball 0 r)) := e.isOpen_image_source_inter isOpen_ball
    have hsub : e '' (e.source ∩ ball 0 r) ⊆ closedBall 0 ρ := by
      rintro _ ⟨w, hw, rfl⟩
      exact mem_closedBall_zero_iff.2 (hch.inside w hw.1 (mem_ball_zero_iff.1 hw.2).le)
    have := interior_maximal hsub hopen ⟨z, ⟨hz, mem_ball_zero_iff.2 hzr⟩, rfl⟩
    rw [interior_closedBall _ hρ.ne'] at this
    exact mem_ball_zero_iff.1 this
  have key : ∀ z ∈ ball x₀ δ, ‖z‖ < r → f z = 0 := by
    intro z hz hzr
    obtain ⟨hzs, hzd⟩ := hδs z hz
    have := hfO (e z) ⟨⟨hzd, mem_ball_zero_iff.2 (hin z hzs hzr)⟩, e.map_source hzs, by
      simp only [mem_preimage, e.left_inv hzs, mem_ball_zero_iff]; exact hzr⟩
    rwa [e.left_inv hzs] at this
  refine ⟨δ, hδ, fun z hz => ?_⟩
  rcases lt_trichotomy ‖z‖ r with h | h | h
  · exact key z hz.1 h
  · -- on the sphere `S_r`: approach `z` radially from inside
    have hpath : Tendsto (fun ε : ℝ => (1 - ε) • z) (𝓝[>] 0) (𝓝 z) :=
      ((show Continuous fun ε : ℝ => (1 - ε) • z by fun_prop).tendsto' 0 z (by simp)).mono_left
        nhdsWithin_le_nhds
    have hrpos : 0 < r := hr₀.trans hr.1
    have hin2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 - ε) • z ∈ ball x₀ δ ∧
        (1 - ε) • z ∈ outerShell3D r₀ R ∧ ‖(1 - ε) • z‖ < r := by
      filter_upwards [hpath.eventually (isOpen_ball.mem_nhds hz.1),
        hpath.norm.eventually (lt_mem_nhds (show r₀ < ‖z‖ by rw [h]; exact hr.1)),
        Ioo_mem_nhdsGT one_pos] with ε h1 h2 h3
      have h4 : ‖(1 - ε) • z‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [h3.2]), h]
        nlinarith [h3.1]
      exact ⟨h1, ⟨h2.le, h4.le.trans hr.2⟩, h4⟩
    have h1 : Tendsto (fun ε : ℝ => f ((1 - ε) • z)) (𝓝[>] 0) (𝓝 (f z)) :=
      (hfc z hz.2).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hpath, hin2.mono fun ε h => h.2.1⟩)
    exact tendsto_nhds_unique h1
      (tendsto_const_nhds.congr' (hin2.mono fun ε h => (key _ h.1 h.2.2).symm))
  · exact hf0 z hz.2 h

end MathlibExt.Analysis.Scattering.ThinCapAttA7Shell
