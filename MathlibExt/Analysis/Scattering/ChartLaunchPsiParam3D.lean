/-
Copyright (c) 2027 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.ChartLaunchPsi3D

/-!
# The launch map `ψ = exp⁻¹` of a metric FAMILY, with constants uniform over a compact set of
parameters (tensor rigidity, 1b, part 2)

`ChartLaunchPsi3D.exists_chartLaunchPsi` builds `ψ = exp⁻¹` for ONE `C⁴` metric, with constants
`ρψ, M₂, M₃` obtained by compactness over the base ball. The kernel box of the tensor line lives in
each chart's OWN cap coordinates (`l2div/RULING_C2_BOXCOORD.md`, option (b')), so the metric is
`pullMetric O r d η G`, which depends on the chart parameters nonlinearly. The constants must be
uniform over the charts of the class (review of #1798, point U1, case (b)).

This file does it for a metric family `G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ` over a
finite-dimensional parameter space `Λ`, jointly `C⁴` and coercive on `UΛ × E3` with `UΛ` open,
and a compact set `Kc ⊆ UΛ` of parameters. One geodesic family per parameter, ONE `ε`, ONE `ε₁`,
and ONE `ρψ, M₂, M₃` for every parameter in `Kc`.

## Method

* `exists_lipschitz_param`: the cut-off sprays `launchField (slice G l) R` are Lipschitz with ONE
  constant for `l` in a compact set (joint `C¹` bound on a compact support). So
  `ChartLaunchPsi3D.launchFamily_of_lipschitz` gives a geodesic family for each `l` on the SAME
  launch set `launchP ρ ε`.
* `contDiffOn_paramExp`: the joint map `(l, x, w) ↦ exp^{(l)}_x w` is `C³`, by the general `Cⁿ`
  ODE theorem `ODE.contDiffOn_solutions` applied to the augmented field `(l, p) ↦ (0, X_l(p))`
  with the augmented flow `(t, (l, p)) ↦ (l, φ_l(p)(t))`: no new flow and no uniqueness argument.

No novelty is claimed: standard ODE theory, the inverse function theorem and compactness.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D
open MathlibExt.Analysis.Scattering.ChartLaunchPsi3D

namespace MathlibExt.Analysis.Scattering.ChartLaunchPsiParam3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {UΛ : Set Λ}

/-- The metric of the family at the parameter `l`. -/
def slice (G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (l : Λ) : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  fun x => G (l, x)

/-! ## Slices of a function of the parameter and the point -/

section Slice

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

lemma hasFDerivAt_slice {Φ : Λ × X → F} {l : Λ} {p : X} (h : DifferentiableAt ℝ Φ (l, p)) :
    HasFDerivAt (fun p' => Φ (l, p')) ((fderiv ℝ Φ (l, p)).comp
      (ContinuousLinearMap.inr ℝ Λ X)) p :=
  HasFDerivAt.comp (𝕜 := ℝ) (f := fun p' : X => (l, p')) p h.hasFDerivAt
    (hasFDerivAt_prodMk_right l p)

lemma hasFDerivAt_slice_left {Φ : Λ × X → F} {l : Λ} {p : X} (h : DifferentiableAt ℝ Φ (l, p)) :
    HasFDerivAt (fun l' => Φ (l', p)) ((fderiv ℝ Φ (l, p)).comp
      (ContinuousLinearMap.inl ℝ Λ X)) l :=
  HasFDerivAt.comp (𝕜 := ℝ) (f := fun l' : Λ => (l', p)) l h.hasFDerivAt
    (hasFDerivAt_prodMk_left l p)

lemma norm_comp_inr_le (L : Λ × X →L[ℝ] F) :
    ‖L.comp (ContinuousLinearMap.inr ℝ Λ X)‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have h := L.le_opNorm ((0 : Λ), v)
  have hn : ‖((0 : Λ), v)‖ = ‖v‖ := by rw [Prod.norm_def]; simp
  rw [hn] at h
  simpa using h

/-- **The iterated derivatives of a slice are bounded by those of the joint map**:
`‖D^k(p ↦ Φ(l, p))(p)‖ ≤ ‖D^kΦ(l, p)‖` where `Φ` is `C^k` near `(l, p)`. -/
lemma norm_iteratedFDeriv_slice_le {Φ : Λ × X → F} {l : Λ} {p : X} {k : ℕ}
    (h : ContDiffAt ℝ k Φ (l, p)) :
    ‖iteratedFDeriv ℝ k (fun p' => Φ (l, p')) p‖ ≤ ‖iteratedFDeriv ℝ k Φ (l, p)‖ := by
  obtain ⟨u, hu, hΦu⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVu, hVo, hqV⟩ := _root_.mem_nhds_iff.1 hu
  set a : Λ × X := (l, 0)
  set Φa : Λ × X → F := fun q => Φ (a + q)
  set s' : Set (Λ × X) := (fun q => a + q) ⁻¹' V
  have hs' : IsOpen s' := hVo.preimage (continuous_const.add continuous_id)
  have hΦa : ContDiffOn ℝ k Φa s' := by
    refine (hΦu.mono hVu).comp ((contDiff_const.add contDiff_id).contDiffOn) fun q hq => hq
  set i := ContinuousLinearMap.inr ℝ Λ X
  have hpre : IsOpen (i ⁻¹' s') := hs'.preimage i.continuous
  have hip : i p ∈ s' := by
    show a + ((0 : Λ), p) ∈ V
    simpa [a] using hqV
  have e1 := i.iteratedFDerivWithin_comp_right hΦa hs'.uniqueDiffOn hpre.uniqueDiffOn hip
    (i := k) le_rfl
  have hslice : (fun p' => Φ (l, p')) = Φa ∘ i := by
    funext p'; simp [Φa, a, i]
  rw [hslice, ← iteratedFDerivWithin_of_isOpen k hpre hip, e1,
    iteratedFDerivWithin_of_isOpen k hs' hip]
  have e2 : iteratedFDeriv ℝ k Φa (i p) = iteratedFDeriv ℝ k Φ (a + i p) :=
    iteratedFDeriv_comp_add_left k a (i p)
  have e3 : a + i p = (l, p) := by simp [a, i]
  rw [e2, e3]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hi1 : ‖i‖ ≤ 1 := by
    have := norm_comp_inr_le (ContinuousLinearMap.id ℝ (Λ × X))
    simpa [i] using this.trans ContinuousLinearMap.norm_id_le
  have hprod : ∏ _j : Fin k, ‖i‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hi1
  calc ‖iteratedFDeriv ℝ k Φ (l, p)‖ * ∏ _j : Fin k, ‖i‖
      ≤ ‖iteratedFDeriv ℝ k Φ (l, p)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := mul_one _

end Slice

/-! ## Joint smoothness of the spray -/

section Spray

variable (hU : IsOpen UΛ)
include hU

omit [NormedSpace ℝ Λ] in
lemma mem_nhds_prod {l : Λ} (hl : l ∈ UΛ) (x : E3) : UΛ ×ˢ (univ : Set E3) ∈ 𝓝 (l, x) :=
  (hU.prod isOpen_univ).mem_nhds ⟨hl, trivial⟩

lemma contDiff_slice {n : WithTop ℕ∞} (hG : ContDiffOn ℝ n G (UΛ ×ˢ univ)) {l : Λ}
    (hl : l ∈ UΛ) : ContDiff ℝ n (slice G l) :=
  contDiff_iff_contDiffAt.2 fun x =>
    (hG.contDiffAt (mem_nhds_prod hU hl x)).comp x (contDiffAt_const.prodMk contDiffAt_id)

set_option maxSynthPendingDepth 2 in
/-- **The spray of the family is jointly `Cⁿ`** in `(l, x, v)` when `G` is jointly `C^{n+1}`. -/
theorem contDiffAt_christoffel_param {n : ℕ∞}
    (hG : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) G (UΛ ×ˢ univ))
    (hco : ∀ l ∈ UΛ, ∀ x, IsCoercive (G (l, x))) {q : Λ × (E3 × E3)} (hq : q.1 ∈ UΛ) :
    ContDiffAt ℝ n (fun q : Λ × (E3 × E3) =>
      christoffel (slice G q.1) (metricDeriv (slice G q.1)) q.2.1 q.2.2) q := by
  have hGat : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) G (q.1, q.2.1) :=
    hG.contDiffAt (mem_nhds_prod hU hq q.2.1)
  have hπ : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) (fun q : Λ × (E3 × E3) => (q.1, q.2.1)) q :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  have hgA : ContDiffAt ℝ n (fun q : Λ × (E3 × E3) => G (q.1, q.2.1)) q :=
    (hGat.comp q hπ).of_le le_self_add
  have hD : ContDiffAt ℝ n (fun q : Λ × (E3 × E3) => fderiv ℝ (slice G q.1) q.2.1) q := by
    have hf : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1)
        (Function.uncurry fun (q : Λ × (E3 × E3)) (y : E3) => G (q.1, y)) (q, q.2.1) := by
      have h2 : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1)
          (fun z : (Λ × (E3 × E3)) × E3 => (z.1.1, z.2)) (q, q.2.1) :=
        contDiffAt_fst.fst.prodMk contDiffAt_snd
      exact hGat.comp (q, q.2.1) h2
    exact ContDiffAt.fderiv (f := fun (q : Λ × (E3 × E3)) (y : E3) => G (q.1, y))
      (g := fun q => q.2.1) hf contDiffAt_snd.fst le_rfl
  have key : ContDiffAt ℝ n (fun q : Λ × (E3 × E3) =>
      -(ContinuousLinearMap.inverse (G (q.1, q.2.1))) (koszulLin (slice G q.1) q.2.1 q.2.2)) q := by
    have hinv0 := contDiffAt_map_inverse (𝕜 := ℝ) (n := n) (coerciveEquiv (hco _ hq q.2.1))
    rw [coe_coerciveEquiv] at hinv0
    have hinv : ContDiffAt ℝ n
        (fun q : Λ × (E3 × E3) => ContinuousLinearMap.inverse (G (q.1, q.2.1))) q := by
      have h := hinv0.comp q hgA
      exact h
    have hv : ContDiffAt ℝ n (fun q : Λ × (E3 × E3) => q.2.2) q := contDiffAt_snd.snd
    have hap1 : ContDiffAt ℝ n
        (fun q : Λ × (E3 × E3) => ContinuousLinearMap.apply ℝ ℝ q.2.2) q :=
      (ContinuousLinearMap.apply ℝ ℝ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp q hv
    have hap2 : ContDiffAt ℝ n
        (fun q : Λ × (E3 × E3) => ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) q.2.2) q := by
      have h0 : ContDiff ℝ n (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) :
          E3 → (E3 →L[ℝ] E3 →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ)) :=
        ContinuousLinearMap.contDiff _
      exact h0.contDiffAt.comp q hv
    have hK : ContDiffAt ℝ n (fun q : Λ × (E3 × E3) => koszulLin (slice G q.1) q.2.1 q.2.2) q :=
      ((hD.clm_apply hv).clm_apply hv).sub ((hap1.clm_comp (hap2.clm_comp hD)).const_smul (1 / 2 : ℝ))
    exact (hinv.clm_apply hK).neg
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [(hU.preimage continuous_fst).mem_nhds hq] with q' hq'
  exact christoffel_metricDeriv_eq (g := slice G q'.1) (hco _ hq' q'.2.1) q'.2.2

/-- The augmented geodesic field `(l, p) ↦ (0, X_l(p))`. -/
noncomputable def paramField (G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (q : Λ × (E3 × E3)) :
    Λ × (E3 × E3) :=
  (0, geodesicField (slice G q.1) (metricDeriv (slice G q.1)) q.2)

theorem contDiffOn_paramField {n : ℕ∞} (hG : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) G (UΛ ×ˢ univ))
    (hco : ∀ l ∈ UΛ, ∀ x, IsCoercive (G (l, x))) :
    ContDiffOn ℝ n (paramField G) (UΛ ×ˢ univ) := fun _ hq =>
  (contDiffAt_const.prodMk (contDiffAt_snd.snd.prodMk
    (contDiffAt_christoffel_param hU hG hco hq.1))).contDiffWithinAt

/-- **One Lipschitz constant for the cut-off sprays of all parameters in a compact set.** -/
theorem exists_lipschitz_param (hG : ContDiffOn ℝ 3 G (UΛ ×ˢ univ))
    (hco : ∀ l ∈ UΛ, ∀ x, IsCoercive (G (l, x))) {Kc : Set Λ} (hK : IsCompact Kc)
    (hKU : Kc ⊆ UΛ) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ l ∈ Kc, LipschitzWith K (launchField (slice G l) R) := by
  set f : Λ × (E3 × E3) → E3 := fun q =>
    cutBump R 1 q.2 • christoffel (slice G q.1) (metricDeriv (slice G q.1)) q.2.1 q.2.2
  have hG' : ContDiffOn ℝ (((2 : ℕ∞) : WithTop ℕ∞) + 1) G (UΛ ×ˢ univ) := hG
  have hfat : ∀ q : Λ × (E3 × E3), q.1 ∈ UΛ → ContDiffAt ℝ 1 f q := fun q hq =>
    ((cutBump R 1).contDiff.contDiffAt.comp q contDiffAt_snd).smul
      ((contDiffAt_christoffel_param hU hG' hco hq).of_le (by norm_num))
  have hO : IsOpen (UΛ ×ˢ (univ : Set (E3 × E3))) := hU.prod isOpen_univ
  have hfO : ContDiffOn ℝ 1 f (UΛ ×ˢ univ) := fun q hq => (hfat q hq.1).contDiffWithinAt
  have hT : IsCompact (tsupport (cutBump R 1 : E3 × E3 → ℝ)) :=
    (cutBump R 1).hasCompactSupport
  have hKT : IsCompact (Kc ×ˢ tsupport (cutBump R 1 : E3 × E3 → ℝ)) := hK.prod hT
  have hcont : ContinuousOn (fderiv ℝ f) (Kc ×ˢ tsupport (cutBump R 1 : E3 × E3 → ℝ)) :=
    (hfO.continuousOn_fderiv_of_isOpen hO le_rfl).mono fun _ hq => ⟨hKU hq.1, trivial⟩
  obtain ⟨B, hB⟩ := hKT.exists_bound_of_continuousOn hcont
  let K : ℝ≥0 := ⟨max 1 (max B 0), by positivity⟩
  refine ⟨K, fun l hl => ?_⟩
  have hdiff : ∀ p, DifferentiableAt ℝ f (l, p) := fun p =>
    (hfat (l, p) (hKU hl)).differentiableAt one_ne_zero
  have hbd' : ∀ p, ‖fderiv ℝ (fun p' => f (l, p')) p‖ ≤ max B 0 := by
    intro p
    by_cases hp : p ∈ tsupport (cutBump R 1 : E3 × E3 → ℝ)
    · rw [(hasFDerivAt_slice (hdiff p)).fderiv]
      exact (norm_comp_inr_le _).trans ((hB _ ⟨hl, hp⟩).trans (le_max_left _ _))
    · have h0 : (fun p' => f (l, p')) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hp] with p' hp'
        simp [f, image_eq_zero_of_notMem_tsupport hp']
      rw [h0.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right _ _
  have hbd : ∀ p, ‖fderiv ℝ (fun p' => f (l, p')) p‖₊ ≤ ⟨max B 0, le_max_right _ _⟩ :=
    fun p => NNReal.coe_le_coe.1 (by rw [coe_nnNorm]; exact hbd' p)
  have hL : LipschitzWith ⟨max B 0, le_max_right _ _⟩ (fun p' => f (l, p')) :=
    lipschitzWith_of_nnNorm_fderiv_le (fun p => (hasFDerivAt_slice (hdiff p)).differentiableAt) hbd
  have hL1 : LipschitzWith K (fun p' => f (l, p')) :=
    hL.weaken (NNReal.coe_le_coe.1 (le_max_right _ _))
  have h2 : LipschitzWith K (fun p : E3 × E3 => p.2) :=
    LipschitzWith.prod_snd.weaken (NNReal.coe_le_coe.1 (le_max_left _ _))
  have h3 := h2.prodMk hL1
  rw [max_self] at h3
  exact h3

end Spray

end MathlibExt.Analysis.Scattering.ChartLaunchPsiParam3D
