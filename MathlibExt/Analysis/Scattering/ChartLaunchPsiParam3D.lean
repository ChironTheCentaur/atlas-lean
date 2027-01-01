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
* `ParamSetting.exists_small`: one injectivity radius `ε₁` for all parameters near `Kc`.
* `ParamSetting.hasFDerivAt_paramPair_zero`, `ParamSetting.eventually_paramPsi`: the joint inverse
  function theorem for `(l, x, w) ↦ (l, x, exp^{(l)}_x w)` at the zero section (derivative
  `(a, (b, c)) ↦ (a, (b, b + c))`), so `(l, x, y) ↦ ψ_l(x, y)` is jointly `C³` near the diagonal.
* `ParamSetting.exists_uniform`: compactness over `Kc × {‖x‖ ≤ ρ}` gives ONE `ρψ, M₂, M₃`;
  `norm_iteratedFDeriv_slice_le` passes the joint bounds to each `ψ_l`.
* `exists_paramLaunchPsi`: the package, every conclusion of `exists_chartLaunchPsi` for every
  `l ∈ Kc` with common constants.

## Not in this file

* That the chart metric `pullMetric O r d η G` is jointly `C⁴` in `(O, r, d, η, w)` and coercive
  on an open parameter set containing the class's compact parameter set (next step).
* The `LaunchPsiFacts` instance (on #1793's stack).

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
    change a + ((0 : Λ), p) ∈ V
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
      ((hD.clm_apply hv).clm_apply hv).sub
        ((hap1.clm_comp (hap2.clm_comp hD)).const_smul (1 / 2 : ℝ))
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

/-! ## One geodesic family per parameter, on one launch set -/

section Family

variable [FiniteDimensional ℝ Λ]

/-- The standing data of the parametric construction: `G` jointly `C⁴` and coercive on `UΛ × E3`,
a compact `Kc` whose closed `δ`-thickening lies in `UΛ`, and for every parameter in the open
`δ`-thickening a geodesic family of `slice G l` on the common launch set `launchP ρ ε`. -/
structure ParamSetting (G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (UΛ Kc : Set Λ) (δ ρ ε : ℝ)
    (φ : Λ → E3 × E3 → ℝ → E3 × E3) : Prop where
  hU : IsOpen UΛ
  hG : ContDiffOn ℝ 4 G (UΛ ×ˢ univ)
  hco : ∀ l ∈ UΛ, ∀ x, IsCoercive (G (l, x))
  hK : IsCompact Kc
  hδ : 0 < δ
  hsub : cthickening δ Kc ⊆ UΛ
  hρ : 0 ≤ ρ
  hε : 0 < ε
  fam : ∀ l ∈ thickening δ Kc, ∃ C S : Set (E3 × E3),
    IsGeodesicFamily (slice G l) univ C S (1 / 2) 2 (φ l) (launchP ρ ε)

/-- **The setting exists**: one Lipschitz constant on the compact `cthickening δ Kc`, hence one
`ε`. -/
theorem exists_paramSetting (hU : IsOpen UΛ) (hG : ContDiffOn ℝ 4 G (UΛ ×ˢ univ))
    (hco : ∀ l ∈ UΛ, ∀ x, IsCoercive (G (l, x))) {Kc : Set Λ} (hK : IsCompact Kc)
    (hKU : Kc ⊆ UΛ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ δ ε φ, ParamSetting G UΛ Kc δ ρ ε φ := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK1 : IsCompact (cthickening δ Kc) := hK.cthickening
  obtain ⟨K, hX⟩ := exists_lipschitz_param hU (hG.of_le (by norm_num)) hco hK1 hsub (ρ + 3)
  classical
  let φ : Λ → E3 × E3 → ℝ → E3 × E3 := fun l =>
    if h : l ∈ cthickening δ Kc then twoFlow (hX l h) (hX l h).neg else fun p _ => p
  refine ⟨δ, 1 / (2 * Real.exp (((K : ℝ) + K) * 2)), φ, hU, hG, hco, hK, hδ, hsub, hρ,
    by positivity, fun l hl => ?_⟩
  have hl1 : l ∈ cthickening δ Kc := thickening_subset_cthickening δ Kc hl
  have hφ : φ l = twoFlow (hX l hl1) (hX l hl1).neg := by simp only [φ, hl1, dite_true]
  rw [hφ]
  exact ⟨_, _, launchFamily_of_lipschitz (contDiff_slice hU (hG.of_le (by norm_num)) (hsub hl1))
    (fun x => hco l (hsub hl1) x) ρ (hX l hl1)⟩

/-- The joint exponential map `(l, x, w) ↦ exp^{(l)}_x w`. -/
noncomputable def paramExp (G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : Λ → E3 × E3 → ℝ → E3 × E3)
    (q : Λ × (E3 × E3)) : E3 :=
  expMap (slice G q.1) (φ q.1) q.2

/-- Its quadratic part. -/
noncomputable def paramExpG (G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : Λ → E3 × E3 → ℝ → E3 × E3)
    (q : Λ × (E3 × E3)) : E3 :=
  expG (slice G q.1) (φ q.1) q.2

/-- The joint pair map `(l, x, w) ↦ (l, x, exp^{(l)}_x w)`. -/
noncomputable def paramPair (G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : Λ → E3 × E3 → ℝ → E3 × E3)
    (q : Λ × (E3 × E3)) : Λ × (E3 × E3) :=
  (q.1, expPair (slice G q.1) (φ q.1) q.2)

/-- **The joint launch map** `(l, x, y) ↦ ψ_l(x, y)`: at each parameter, the launch map of
`ChartLaunchPsi3D` of the slice metric. -/
noncomputable def paramPsi (G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : Λ → E3 × E3 → ℝ → E3 × E3)
    (ε₁ : ℝ) (q : Λ × (E3 × E3)) : E3 :=
  launchPsi (slice G q.1) (φ q.1) ε₁ q.2

namespace ParamSetting

variable {Kc : Set Λ} {δ ρ ε : ℝ} {φ : Λ → E3 × E3 → ℝ → E3 × E3}
  (hs : ParamSetting G UΛ Kc δ ρ ε φ)
include hs

omit [FiniteDimensional ℝ Λ] in
lemma mem_U {l : Λ} (hl : l ∈ thickening δ Kc) : l ∈ UΛ :=
  hs.hsub (thickening_subset_cthickening δ Kc hl)

/-- **The joint exponential map is `C³`**: the general `Cⁿ` ODE theorem for the augmented field
`(l, p) ↦ (0, X_l(p))` and the augmented flow `(t, (l, p)) ↦ (l, φ_l(p)(t))`. -/
theorem contDiffOn_paramExp :
    ContDiffOn ℝ 3 (paramExp G φ) (thickening δ Kc ×ˢ launchP ρ ε) := by
  set U₀ := thickening δ Kc ×ˢ launchP ρ ε
  set θ : ℝ × (Λ × (E3 × E3)) → Λ × (E3 × E3) := fun z => (z.2.1, φ z.2.1 z.2.2 z.1)
  have hG' : ContDiffOn ℝ (((3 : ℕ∞) : WithTop ℕ∞) + 1) G (UΛ ×ˢ univ) := hs.hG
  have hθ : ContDiffOn ℝ 3 θ (Ioo (-2 : ℝ) 2 ×ˢ U₀) := by
    refine ODE.contDiffOn_solutions (U := UΛ ×ˢ univ) (t₀ := 0) (n := 3) (by norm_num)
      (hs.hU.prod isOpen_univ) (isOpen_thickening.prod (isOpen_launchP ρ ε)) isOpen_Ioo
      ordConnected_Ioo
      (contDiffOn_paramField hs.hU hG' hs.hco) (fun z hz => ⟨hs.mem_U hz.2.1, trivial⟩)
      (fun q hq => ?_) (fun q hq t ht => ?_) ⟨by norm_num, by norm_num⟩
    · obtain ⟨C, S, hF⟩ := hs.fam q.1 hq.1
      simp only [θ, hF.init q.2 hq.2]
    · obtain ⟨C, S, hF⟩ := hs.fam q.1 hq.1
      have h := (hasDerivAt_const t q.1).prodMk (hF.deriv q.2 hq.2 t ht)
      exact h.hasDerivWithinAt
  have h1 : ContDiffOn ℝ 3 (fun q : Λ × (E3 × E3) => (θ (1, q)).2.1) U₀ := by
    have hm : ContDiffOn ℝ 3 (fun q : Λ × (E3 × E3) => ((1 : ℝ), q)) U₀ :=
      contDiffOn_const.prodMk contDiffOn_id
    exact (contDiff_snd.fst).comp_contDiffOn
      (hθ.comp hm fun q hq => ⟨⟨by norm_num, by norm_num⟩, hq⟩)
  refine h1.congr fun q hq => ?_
  obtain ⟨C, S, hF⟩ := hs.fam q.1 hq.1
  exact (hF.flow_one hq.2).symm

theorem contDiffOn_paramExpG :
    ContDiffOn ℝ 3 (paramExpG G φ) (thickening δ Kc ×ˢ launchP ρ ε) := by
  have h := hs.contDiffOn_paramExp.sub
    ((contDiff_snd.fst.add contDiff_snd.snd).contDiffOn (s := thickening δ Kc ×ˢ launchP ρ ε))
  refine h.congr fun q _ => ?_
  simp [paramExp, paramExpG, expMap]

theorem contDiffOn_paramPair :
    ContDiffOn ℝ 3 (paramPair G φ) (thickening δ Kc ×ˢ launchP ρ ε) :=
  contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk hs.contDiffOn_paramExp)

omit [FiniteDimensional ℝ Λ] in
lemma subset_half : cthickening (δ / 2) Kc ⊆ thickening δ Kc :=
  cthickening_subset_thickening' hs.hδ (by linarith [hs.hδ]) Kc

/-- **One injectivity radius `ε₁` for every parameter in `cthickening (δ/2) Kc`**: the velocity
derivative of the quadratic part is at most `1/2` on `‖x‖ ≤ ρ + 1`, `‖w‖ ≤ ε₁`. -/
theorem exists_small :
    ∃ ε₁, 0 < ε₁ ∧ ε₁ ≤ ε / 2 ∧ ∀ l ∈ cthickening (δ / 2) Kc, ∀ x w : E3, ‖x‖ ≤ ρ + 1 →
      ‖w‖ ≤ ε₁ → ‖fderiv ℝ (expG (slice G l) (φ l)) (x, w)‖ ≤ 1 / 2 := by
  set Kq : Set (Λ × (E3 × E3)) :=
    cthickening (δ / 2) Kc ×ˢ (closedBall (0 : E3) (ρ + 1) ×ˢ closedBall (0 : E3) (ε / 2))
  have hKq : IsCompact Kq := hs.hK.cthickening.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hKO : Kq ⊆ thickening δ Kc ×ˢ launchP ρ ε := fun q hq => by
    refine ⟨hs.subset_half hq.1, ?_, ?_⟩
    · have := hq.2.1; rw [mem_closedBall, dist_zero_right] at this; linarith
    · have := hq.2.2; rw [mem_closedBall, dist_zero_right] at this; linarith [hs.hε]
  set F : Λ × (E3 × E3) → (E3 × E3 →L[ℝ] E3) := fun q =>
    (fderiv ℝ (paramExpG G φ) q).comp (ContinuousLinearMap.inr ℝ Λ (E3 × E3))
  have hcont : ContinuousOn F Kq :=
    (((hs.contDiffOn_paramExpG.continuousOn_fderiv_of_isOpen
      (isOpen_thickening.prod (isOpen_launchP ρ ε)) (by norm_num)).mono
      hKO).clm_comp continuousOn_const)
  have hdiff : ∀ q ∈ thickening δ Kc ×ˢ launchP ρ ε, DifferentiableAt ℝ (paramExpG G φ) q :=
    fun q hq => (hs.contDiffOn_paramExpG.contDiffAt
      ((isOpen_thickening.prod (isOpen_launchP ρ ε)).mem_nhds hq)).differentiableAt
      (by norm_num)
  have hF : ∀ q ∈ thickening δ Kc ×ˢ launchP ρ ε,
      fderiv ℝ (expG (slice G q.1) (φ q.1)) q.2 = F q := fun q hq =>
    (hasFDerivAt_slice (Φ := paramExpG G φ) (l := q.1) (p := q.2) (hdiff q hq)).fderiv
  have hu := hKq.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨d, hd, hdd⟩ := hu (1 / 2) (by norm_num)
  refine ⟨min (d / 2) (ε / 2), lt_min (by positivity) (by linarith [hs.hε]), min_le_right _ _,
    fun l hl x w hx hw => ?_⟩
  have hx0 : (l, (x, (0 : E3))) ∈ Kq := ⟨hl, by simpa using hx, by
    rw [mem_closedBall, dist_zero_right, norm_zero]; linarith [hs.hε]⟩
  have hxw : (l, (x, w)) ∈ Kq := ⟨hl, by simpa using hx, by
    rw [mem_closedBall, dist_zero_right]; exact hw.trans (min_le_right _ _)⟩
  have hdist : dist (l, (x, w)) (l, (x, (0 : E3))) < d := by
    rw [Prod.dist_eq, Prod.dist_eq]; simp only [dist_self, dist_zero_right]
    rw [max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _)]
    exact lt_of_le_of_lt (hw.trans (min_le_left _ _)) (by linarith)
  have h := hdd _ hxw _ hx0 hdist
  obtain ⟨C, S, hFam⟩ := hs.fam l (hs.subset_half hl)
  have h0 : F (l, (x, 0)) = 0 := by
    rw [← hF _ (hKO hx0)]
    exact (hFam.hasFDerivAt_expG_zero ⟨by linarith, by simpa using hs.hε⟩).fderiv
  rw [h0, dist_zero_right] at h
  rw [hF _ (hKO hxw)]
  exact h.le

end ParamSetting

end Family

/-! ## The joint inverse function theorem and the uniform constants -/

/-- The derivative of the joint pair map on the zero section: `(a, (b, c)) ↦ (a, (b, b + c))`. -/
noncomputable def paramShearEquiv : (Λ × (E3 × E3)) ≃L[ℝ] (Λ × (E3 × E3)) :=
  (ContinuousLinearEquiv.refl ℝ Λ).prodCongr shearEquiv

lemma paramShearEquiv_apply (q : Λ × (E3 × E3)) :
    paramShearEquiv q = (q.1, shearEquiv q.2) := rfl

namespace ParamSetting

variable [FiniteDimensional ℝ Λ] {Kc : Set Λ} {δ ρ ε : ℝ} {φ : Λ → E3 × E3 → ℝ → E3 × E3}
  (hs : ParamSetting G UΛ Kc δ ρ ε φ)
include hs

omit [FiniteDimensional ℝ Λ] in
/-- At each parameter of `cthickening (δ/2) Kc`, the single-metric setting of `ChartLaunchPsi3D`
holds with the COMMON `ε` and `ε₁`. -/
theorem psiSetting {ε₁ : ℝ} (h1 : 0 < ε₁) (h2 : ε₁ ≤ ε / 2)
    (hsm : ∀ l ∈ cthickening (δ / 2) Kc, ∀ x w : E3, ‖x‖ ≤ ρ + 1 → ‖w‖ ≤ ε₁ →
      ‖fderiv ℝ (expG (slice G l) (φ l)) (x, w)‖ ≤ 1 / 2)
    {l : Λ} (hl : l ∈ cthickening (δ / 2) Kc) :
    ∃ C S, PsiSetting (slice G l) C S (φ l) ρ ε ε₁ := by
  obtain ⟨C, S, hF⟩ := hs.fam l (hs.subset_half hl)
  exact ⟨C, S, hs.hρ, hs.hε, h1, h2, hF,
    contDiff_slice hs.hU hs.hG (hs.mem_U (hs.subset_half hl)), hsm l hl⟩

/-- **`D(paramPair)` on the zero section is the parametric shear**: the parameter derivative
vanishes because `exp^{(l)}_x 0 = x` for every nearby `l`. -/
theorem hasFDerivAt_paramPair_zero {l₀ : Λ} {x₀ : E3} (hl : l₀ ∈ thickening δ Kc)
    (hx : ‖x₀‖ < ρ + 2) :
    HasFDerivAt (paramPair G φ) (↑(paramShearEquiv (Λ := Λ)) : Λ × (E3 × E3) →L[ℝ] Λ × (E3 × E3))
      (l₀, (x₀, 0)) := by
  have hP : (x₀, (0 : E3)) ∈ launchP ρ ε := ⟨hx, by simpa using hs.hε⟩
  have hq : (l₀, (x₀, (0 : E3))) ∈ thickening δ Kc ×ˢ launchP ρ ε := ⟨hl, hP⟩
  have hd : DifferentiableAt ℝ (paramPair G φ) (l₀, (x₀, 0)) :=
    (hs.contDiffOn_paramPair.contDiffAt
      ((isOpen_thickening.prod (isOpen_launchP ρ ε)).mem_nhds hq)).differentiableAt (by norm_num)
  suffices h : fderiv ℝ (paramPair G φ) (l₀, (x₀, 0)) =
      (↑(paramShearEquiv (Λ := Λ)) : Λ × (E3 × E3) →L[ℝ] Λ × (E3 × E3)) by
    rw [← h]; exact hd.hasFDerivAt
  obtain ⟨C, S, hF⟩ := hs.fam l₀ hl
  have hL : (fderiv ℝ (paramPair G φ) (l₀, (x₀, 0))).comp (ContinuousLinearMap.inl ℝ Λ (E3 × E3))
      = (ContinuousLinearMap.id ℝ Λ).prod 0 := by
    have h1 := hasFDerivAt_slice_left (Φ := paramPair G φ) (l := l₀) (p := (x₀, 0)) hd
    have hev : (fun l' => paramPair G φ (l', (x₀, 0))) =ᶠ[𝓝 l₀] fun l' => (l', (x₀, x₀)) := by
      filter_upwards [isOpen_thickening.mem_nhds hl] with l' hl'
      obtain ⟨C', S', hF'⟩ := hs.fam l' hl'
      simp only [paramPair, hF'.expPair_zero hP]
    have h2 : HasFDerivAt (fun l' : Λ => (l', (x₀, x₀)))
        ((ContinuousLinearMap.id ℝ Λ).prod (0 : Λ →L[ℝ] E3 × E3)) l₀ :=
      (hasFDerivAt_id l₀).prodMk (hasFDerivAt_const _ l₀)
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have hR : (fderiv ℝ (paramPair G φ) (l₀, (x₀, 0))).comp (ContinuousLinearMap.inr ℝ Λ (E3 × E3))
      = (0 : E3 × E3 →L[ℝ] Λ).prod (shearEquiv : E3 × E3 →L[ℝ] E3 × E3) := by
    have h1 := hasFDerivAt_slice (Φ := paramPair G φ) (l := l₀) (p := (x₀, 0)) hd
    have h2 : HasFDerivAt (fun p : E3 × E3 => (l₀, expPair (slice G l₀) (φ l₀) p))
        ((0 : E3 × E3 →L[ℝ] Λ).prod (shearEquiv : E3 × E3 →L[ℝ] E3 × E3)) (x₀, 0) :=
      (hasFDerivAt_const l₀ _).prodMk (hF.hasFDerivAt_expPair_zero hP)
    exact h1.unique h2
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨a, p⟩ := v
  have hLa := congrArg (fun L : Λ →L[ℝ] Λ × (E3 × E3) => L a) hL
  have hRp := congrArg (fun L : E3 × E3 →L[ℝ] Λ × (E3 × E3) => L p) hR
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply] at hLa hRp
  have hsum : ((a, p) : Λ × (E3 × E3)) = (a, 0) + (0, p) := by simp
  rw [hsum, map_add, hLa, hRp]
  simp [paramShearEquiv_apply]

/-- **Near each diagonal point `(l₀, x₀, x₀)`** with `l₀ ∈ thickening (δ/2) Kc` and
`‖x₀‖ < ρ + 1`, the joint launch map is `C³` and gives a small launch velocity (joint inverse
function theorem for `paramPair` at `(l₀, x₀, 0)`, glued to `paramPsi` by `psi_exp` at each nearby
parameter). -/
theorem eventually_paramPsi {ε₁ : ℝ} (h1 : 0 < ε₁) (h2 : ε₁ ≤ ε / 2)
    (hsm : ∀ l ∈ cthickening (δ / 2) Kc, ∀ x w : E3, ‖x‖ ≤ ρ + 1 → ‖w‖ ≤ ε₁ →
      ‖fderiv ℝ (expG (slice G l) (φ l)) (x, w)‖ ≤ 1 / 2)
    {l₀ : Λ} {x₀ : E3} (hl : l₀ ∈ thickening (δ / 2) Kc) (hx : ‖x₀‖ < ρ + 1) :
    ∀ᶠ y in 𝓝 (l₀, (x₀, x₀)), ContDiffAt ℝ 3 (paramPsi G φ ε₁) y ∧
      ∃ w : E3, ‖w‖ < ε₁ ∧ expMap (slice G y.1) (φ y.1) (y.2.1, w) = y.2.2 := by
  have hl1 : l₀ ∈ thickening δ Kc :=
    hs.subset_half (thickening_subset_cthickening _ _ hl)
  have hP : (x₀, (0 : E3)) ∈ launchP ρ ε := ⟨by linarith, by simpa using hs.hε⟩
  have hq : (l₀, (x₀, (0 : E3))) ∈ thickening δ Kc ×ˢ launchP ρ ε := ⟨hl1, hP⟩
  have hc : ContDiffAt ℝ 3 (paramPair G φ) (l₀, (x₀, 0)) :=
    hs.contDiffOn_paramPair.contDiffAt
      ((isOpen_thickening.prod (isOpen_launchP ρ ε)).mem_nhds hq)
  have hd := hs.hasFDerivAt_paramPair_zero hl1 (x₀ := x₀) (by linarith)
  set e := hc.toOpenPartialHomeomorph (paramPair G φ) hd (by norm_num)
  have he : (e : Λ × (E3 × E3) → Λ × (E3 × E3)) = paramPair G φ := rfl
  have hsrc : (l₀, (x₀, (0 : E3))) ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd _
  obtain ⟨C, S, hF⟩ := hs.fam l₀ hl1
  have hval : paramPair G φ (l₀, (x₀, 0)) = (l₀, (x₀, x₀)) := by
    simp only [paramPair, hF.expPair_zero hP]
  have htgt : (l₀, (x₀, x₀)) ∈ e.target := by
    rw [← hval]; exact hc.image_mem_toOpenPartialHomeomorph_target hd _
  have hsymm : ContDiffAt ℝ 3 e.symm (l₀, (x₀, x₀)) := by
    have h := hc.to_localInverse hd (by norm_num)
    rw [hval] at h
    exact h
  have hsz : e.symm (l₀, (x₀, x₀)) = (l₀, (x₀, 0)) := by
    rw [← hval, ← he]; exact e.left_inv hsrc
  have hcont : ContinuousAt e.symm (l₀, (x₀, x₀)) := hsymm.continuousAt
  have hnear : ∀ᶠ y in 𝓝 (l₀, (x₀, x₀)), (e.symm y).1 ∈ thickening (δ / 2) Kc ∧
      ‖(e.symm y).2.1‖ < ρ + 1 ∧ ‖(e.symm y).2.2‖ < ε₁ := by
    have a0 : ∀ᶠ y in 𝓝 (l₀, (x₀, x₀)), (e.symm y).1 ∈ thickening (δ / 2) Kc :=
      hcont.fst.preimage_mem_nhds (isOpen_thickening.mem_nhds (by rw [hsz]; exact hl))
    have a1 := (hcont.snd.fst.norm).eventually
      (gt_mem_nhds (show ‖(e.symm (l₀, (x₀, x₀))).2.1‖ < ρ + 1 by rw [hsz]; exact hx))
    have a2 := (hcont.snd.snd.norm).eventually
      (gt_mem_nhds (show ‖(e.symm (l₀, (x₀, x₀))).2.2‖ < ε₁ by rw [hsz]; simpa using h1))
    exact a0.and (a1.and a2)
  have heq : ∀ᶠ y in 𝓝 (l₀, (x₀, x₀)), paramPsi G φ ε₁ y = (e.symm y).2.2 ∧
      ∃ w : E3, ‖w‖ < ε₁ ∧ expMap (slice G y.1) (φ y.1) (y.2.1, w) = y.2.2 := by
    filter_upwards [e.open_target.mem_nhds htgt, hnear] with y hy hn
    have hr : paramPair G φ (e.symm y) = y := by rw [← he]; exact e.right_inv hy
    have hfst : (e.symm y).1 = y.1 := by
      have := congrArg Prod.fst hr; simpa [paramPair] using this
    have hfst2 : (e.symm y).2.1 = y.2.1 := by
      have := congrArg (fun z => z.2.1) hr; simpa [paramPair, expPair] using this
    have e2 : e.symm y = (y.1, (y.2.1, (e.symm y).2.2)) := by
      ext <;> simp [hfst, hfst2]
    have hsnd : expMap (slice G y.1) (φ y.1) (y.2.1, (e.symm y).2.2) = y.2.2 := by
      have := congrArg (fun z => z.2.2) hr
      rw [e2] at this; simpa [paramPair, expPair] using this
    refine ⟨?_, ⟨_, hn.2.2, hsnd⟩⟩
    have hy1 : y.1 ∈ cthickening (δ / 2) Kc := by
      rw [← hfst]; exact thickening_subset_cthickening _ _ hn.1
    obtain ⟨C', S', hpsi⟩ := hs.psiSetting h1 h2 hsm hy1
    have hx1 : ‖y.2.1‖ ≤ ρ + 1 := by rw [← hfst2]; exact hn.2.1.le
    have := hpsi.psi_exp hx1 hn.2.2
    rw [hsnd] at this
    exact this
  filter_upwards [heq.eventually_nhds, hsymm.eventually (by simp), heq] with y h1 h2 h3
  refine ⟨?_, h3.2⟩
  have hE : paramPsi G φ ε₁ =ᶠ[𝓝 y] fun z => (e.symm z).2.2 := h1.mono fun z hz => hz.1
  exact (contDiffAt_snd.snd.comp y h2).congr_of_eventuallyEq hE

/-- **Uniform `C³` radius and bounds over `Kc × {‖x‖ ≤ ρ}`** (compactness of the parametric
diagonal), for the launch map of EVERY parameter in `Kc`. -/
theorem exists_uniform {ε₁ : ℝ} (h1 : 0 < ε₁) (h2 : ε₁ ≤ ε / 2)
    (hsm : ∀ l ∈ cthickening (δ / 2) Kc, ∀ x w : E3, ‖x‖ ≤ ρ + 1 → ‖w‖ ≤ ε₁ →
      ‖fderiv ℝ (expG (slice G l) (φ l)) (x, w)‖ ≤ 1 / 2) :
    ∃ ρψ M₂ M₃ : ℝ, 0 < ρψ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ ∀ l ∈ Kc, ∀ x y : E3, ‖x‖ ≤ ρ →
      ‖y - x‖ ≤ ρψ →
      ContDiffAt ℝ 3 (launchPsi (slice G l) (φ l) ε₁) (x, y) ∧
      ‖iteratedFDeriv ℝ 2 (launchPsi (slice G l) (φ l) ε₁) (x, y)‖ ≤ M₂ ∧
      ‖iteratedFDeriv ℝ 3 (launchPsi (slice G l) (φ l) ε₁) (x, y)‖ ≤ M₃ ∧
      ∃ w : E3, ‖w‖ < ε₁ ∧ expMap (slice G l) (φ l) (x, w) = y := by
  set Q : Set (Λ × (E3 × E3)) := {q | ∀ᶠ q' in 𝓝 q, ContDiffAt ℝ 3 (paramPsi G φ ε₁) q' ∧
    ∃ w : E3, ‖w‖ < ε₁ ∧ expMap (slice G q'.1) (φ q'.1) (q'.2.1, w) = q'.2.2}
  have hQ : IsOpen Q := isOpen_setOfPred_eventually_nhds
  set D : Set (Λ × (E3 × E3)) :=
    (fun z : Λ × E3 => (z.1, (z.2, z.2))) '' (Kc ×ˢ closedBall (0 : E3) ρ)
  have hD : IsCompact D := (hs.hK.prod (isCompact_closedBall 0 ρ)).image
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
  have hDQ : D ⊆ Q := by
    rintro _ ⟨⟨l, x⟩, ⟨hl, hx⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hx
    exact hs.eventually_paramPsi h1 h2 hsm (self_subset_thickening (half_pos hs.hδ) Kc hl)
      (by linarith)
  obtain ⟨δ3, hδ3, hsub⟩ := hD.exists_cthickening_subset_open hQ hDQ
  have hKc : IsCompact (cthickening δ3 D) := hD.cthickening
  have hpt : ∀ p ∈ cthickening δ3 D, ContDiffAt ℝ 3 (paramPsi G φ ε₁) p :=
    fun p hp => (hsub hp).self_of_nhds.1
  obtain ⟨C2, hC2⟩ := hKc.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 2 (paramPsi G φ ε₁))
    (fun p hp => ((hpt p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt)
  obtain ⟨C3, hC3⟩ := hKc.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 3 (paramPsi G φ ε₁))
    (fun p hp => ((hpt p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt)
  refine ⟨δ3, max C2 0, max C3 0, hδ3, le_max_right _ _, le_max_right _ _,
    fun l hl x y hx hy => ?_⟩
  have hmem : (l, (x, y)) ∈ cthickening δ3 D := by
    refine mem_cthickening_of_dist_le (l, (x, y)) (l, (x, x)) δ3 D
      ⟨(l, x), ⟨hl, by simpa using hx⟩, rfl⟩ ?_
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, dist_eq_norm,
      max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _)]
    exact hy
  have hc3 := hpt _ hmem
  have hsl : ContDiffAt ℝ 3 (launchPsi (slice G l) (φ l) ε₁) (x, y) :=
    hc3.comp (x, y) (contDiffAt_const.prodMk contDiffAt_id)
  have b2 := norm_iteratedFDeriv_slice_le (k := 2) (Φ := paramPsi G φ ε₁) (l := l) (p := (x, y))
    (hc3.of_le (by norm_num))
  have b3 := norm_iteratedFDeriv_slice_le (k := 3) (Φ := paramPsi G φ ε₁) (l := l) (p := (x, y))
    (hc3.of_le (by norm_num))
  exact ⟨hsl, b2.trans ((hC2 _ hmem).trans (le_max_left _ _)),
    b3.trans ((hC3 _ hmem).trans (le_max_left _ _)), (hsub hmem).self_of_nhds.2⟩

end ParamSetting

/-! ## The package -/

/-- **The launch maps of a metric family, with constants uniform over a compact set of
parameters.** Let `G : Λ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ` be jointly `C⁴` and coercive at every point
of `UΛ × E3` (`UΛ ⊆ Λ` open, `Λ` finite-dimensional), let `Kc ⊆ UΛ` be compact and `ρ ≥ 0`. Then
there are geodesic families `φ l` and ONE set of constants `ε, ε₁, ρψ, M₂, M₃` such that for every
`l ∈ Kc`, with `g = slice G l` and `ψ = launchPsi g (φ l) ε₁`:

1. `φ l` is a geodesic family of `g` on `launchP ρ ε`;
2. (diagonal identities, `‖x‖ < ρ + 1`) `ψ(x, x) = 0`, `Dψ(x, x)(0, v) = v`, `Dψ(x, x)(k, k) = 0`,
   `D²ψ(x, x)((k, k), (0, v)) = 0`;
3. (uniform `C³`, `‖x‖ ≤ ρ`, `‖y - x‖ ≤ ρψ`) `ψ` is `C³` at `(x, y)`, `‖D²ψ(x, y)‖ ≤ M₂`,
   `‖D³ψ(x, y)‖ ≤ M₃`, `‖ψ(x, y)‖ < ε₁` and `exp_x ψ(x, y) = y`;
4. (it is `exp⁻¹`) `(φ l (x, w) 1).1 = exp_x w` and `ψ(x, exp_x w) = w` for `‖x‖ ≤ ρ + 1`,
   `‖w‖ < ε₁`. -/
theorem exists_paramLaunchPsi [FiniteDimensional ℝ Λ] (hU : IsOpen UΛ)
    (hG : ContDiffOn ℝ 4 G (UΛ ×ˢ univ)) (hco : ∀ l ∈ UΛ, ∀ x, IsCoercive (G (l, x)))
    {Kc : Set Λ} (hK : IsCompact Kc) (hKU : Kc ⊆ UΛ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ (φ : Λ → E3 × E3 → ℝ → E3 × E3) (ε ε₁ ρψ M₂ M₃ : ℝ),
      0 < ε₁ ∧ ε₁ ≤ ε / 2 ∧ 0 < ρψ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ ∀ l ∈ Kc,
      (∃ C S, IsGeodesicFamily (slice G l) univ C S (1 / 2) 2 (φ l) (launchP ρ ε)) ∧
      (∀ x : E3, ‖x‖ < ρ + 1 → launchPsi (slice G l) (φ l) ε₁ (x, x) = 0 ∧
        (∀ v : E3, fderiv ℝ (launchPsi (slice G l) (φ l) ε₁) (x, x) ((0 : E3), v) = v) ∧
        (∀ k : E3, fderiv ℝ (launchPsi (slice G l) (φ l) ε₁) (x, x) (k, k) = 0) ∧
        (∀ k v : E3, fderiv ℝ (fderiv ℝ (launchPsi (slice G l) (φ l) ε₁)) (x, x) (k, k)
          ((0 : E3), v) = 0)) ∧
      (∀ x y : E3, ‖x‖ ≤ ρ → ‖y - x‖ ≤ ρψ →
        ContDiffAt ℝ 3 (launchPsi (slice G l) (φ l) ε₁) (x, y) ∧
        ‖iteratedFDeriv ℝ 2 (launchPsi (slice G l) (φ l) ε₁) (x, y)‖ ≤ M₂ ∧
        ‖iteratedFDeriv ℝ 3 (launchPsi (slice G l) (φ l) ε₁) (x, y)‖ ≤ M₃ ∧
        ‖launchPsi (slice G l) (φ l) ε₁ (x, y)‖ < ε₁ ∧
        expMap (slice G l) (φ l) (x, launchPsi (slice G l) (φ l) ε₁ (x, y)) = y) ∧
      (∀ x w : E3, ‖x‖ ≤ ρ + 1 → ‖w‖ < ε₁ →
        (φ l (x, w) 1).1 = expMap (slice G l) (φ l) (x, w) ∧
        launchPsi (slice G l) (φ l) ε₁ (x, expMap (slice G l) (φ l) (x, w)) = w) := by
  obtain ⟨δ, ε, φ, hs⟩ := exists_paramSetting hU hG hco hK hKU hρ
  obtain ⟨ε₁, h1, h2, hsm⟩ := hs.exists_small
  obtain ⟨ρψ, M₂, M₃, hρψ, hM₂, hM₃, hU'⟩ := hs.exists_uniform h1 h2 hsm
  refine ⟨φ, ε, ε₁, ρψ, M₂, M₃, h1, h2, hρψ, hM₂, hM₃, fun l hl => ?_⟩
  have hl2 : l ∈ cthickening (δ / 2) Kc := self_subset_cthickening Kc hl
  obtain ⟨C, S, hpsi⟩ := hs.psiSetting h1 h2 hsm hl2
  refine ⟨⟨C, S, hpsi.fam⟩, fun x hx => ⟨hpsi.psi_diag hx.le, hpsi.fderiv_psi_diag_snd hx,
    hpsi.fderiv_psi_diag_diag hx, hpsi.fderiv2_psi_diag hx⟩, fun x y hx hy => ?_,
    fun x w hx hw => ⟨hpsi.fam.flow_one (hpsi.mem_P hx hw.le), hpsi.psi_exp hx hw⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := hU' l hl x y hx hy
  have := launchPsi_spec (g := slice G l) (φ := φ l) (p := (x, y)) a4
  exact ⟨a1, a2, a3, this.1, this.2⟩

end MathlibExt.Analysis.Scattering.ChartLaunchPsiParam3D
