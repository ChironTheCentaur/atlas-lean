/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# From a tangent convexity margin to a quantitative one (nonlinear rigidity, wiring, RULING 16)

`FoliationConvex` (the end theorem's hypothesis, RULING 7) bounds `‖v‖² + ⟪z, a⟫` from below only
for TANGENT unit vectors (`⟪z, v⟫ = 0`). The collar localisation (`L-B5`) needs the quantitative
form for every unit vector,
`κ' - B |⟪z, v⟫| ≤ ‖v‖² + ⟪z, a⟫`  (`a` the geodesic acceleration of `(z, v)`),
on a shell `[ρ₁, R]`. This file derives it by compactness.

* `quantMargin_of_tangentMargin`: a metric `G`, smooth with true derivative field `DG` on an open
  set `U` containing the closed shell `[ρ₀, R]` and positive definite there, with a tangent margin
  `κ` on every sphere of `[τ, R]` (`ρ₀ < τ`), has the quantitative margin with `κ' = κ / 2` on
  `[ρ₁, R]` for some `ρ₁ ∈ [ρ₀, τ)`. This is the per-pair continuity step for the CARRIED metric
  below `τ` as well (there `G = g₁` on `[τ, R]` gives the tangent margin).
* `quantMargin_of_foliationConvex`: the known metric `g₁` with `FoliationConvex` has the
  quantitative margin on `[ρ, R]` for every `ρ ∈ [r₀, R]`, `ρ > 0`.

The conclusion is written out; it is `CollarLensLocalisation3D.CollarMargin G DG ρ₁ R κ' B`
verbatim (that file is not on a branch yet).

Proof: by contradiction with `B = n`. The unit vectors and accelerations stay in a compact set
(coercivity and the bound on `DG` on the compact shell), a subsequence converges, the limit is a
unit vector with its geodesic acceleration at a point of `[τ, R]`, tangent (since
`n |⟪z, v⟫|` stays bounded), with `‖v‖² + ⟪z, a⟫ ≤ κ / 2 < κ`.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FoliationMargin3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Shortcut instances: synthesis of the norm on `E →L E →L E →L ℝ` times out without them. -/
local instance instNACGBilin : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance instNSBilin : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

theorem isCompact_shell (ρ R : ℝ) : IsCompact (shell ρ R : Set E) := by
  refine (isCompact_closedBall (0 : E) R).of_isClosed_subset ?_ fun z hz => by simpa using hz.2
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

omit [FiniteDimensional ℝ E] in
/-- The derivative field is the derivative of the form. -/
theorem derivField_eq {G : E → E →L[ℝ] E →L[ℝ] ℝ} {DG : E → E → E → E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hDG : ∀ x ∈ U, ∀ a b : E, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    {x : E} (hx : x ∈ U) (a b d : E) : DG x a b d = fderiv ℝ G x d a b := by
  have hd : DifferentiableAt ℝ G x :=
    (hG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)
  have h2 : HasFDerivAt (fun y => G y a b) (L.comp (fderiv ℝ G x)) x :=
    (L.hasFDerivAt (x := G x)).comp x hd.hasFDerivAt
  rw [(hDG x hx a b).unique h2]
  rfl

omit [FiniteDimensional ℝ E] in
theorem koszulForm_eq {G : E → E →L[ℝ] E →L[ℝ] ℝ} {DG : E → E → E → E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hDG : ∀ x ∈ U, ∀ a b : E, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    {x : E} (hx : x ∈ U) (v w : E) :
    koszulForm DG x v w = fderiv ℝ G x v v w - (1 / 2) * fderiv ℝ G x w v v := by
  simp only [koszulForm, derivField_eq hU hG hDG hx]

omit [FiniteDimensional ℝ E] in
theorem norm_fderiv_apply_le (L : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (d a b : E) :
    |L d a b| ≤ ‖L‖ * ‖d‖ * ‖a‖ * ‖b‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖L d a b‖ ≤ ‖L d‖ * ‖a‖ * ‖b‖ := (L d).le_opNorm₂ a b
    _ ≤ ‖L‖ * ‖d‖ * ‖a‖ * ‖b‖ := by
      gcongr
      exact L.le_opNorm d

/-- **Quantitative margin from a tangent margin, by compactness.** -/
theorem quantMargin_of_tangentMargin {G : E → E →L[ℝ] E →L[ℝ] ℝ} {DG : E → E → E → E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hDG : ∀ x ∈ U, ∀ a b : E, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    {ρ₀ τ R κ : ℝ} (hρ₀ : ρ₀ < τ) (hsub : shell ρ₀ R ⊆ U)
    (hpos : ∀ z ∈ shell ρ₀ R, ∀ v : E, v ≠ 0 → 0 < G z v v) (hκ : 0 < κ)
    (hmar : ∀ z v a : E, τ ≤ ‖z‖ → ‖z‖ ≤ R → inner ℝ z v = 0 → G z v v = 1 →
      (∀ w, G z a w + koszulForm DG z v w = 0) → κ ≤ ‖v‖ ^ 2 + inner ℝ z a) :
    ∃ ρ₁, ρ₀ ≤ ρ₁ ∧ ρ₁ < τ ∧ ∃ κ' > 0, ∃ B ≥ 0,
      ∀ z v a : E, ρ₁ ≤ ‖z‖ → ‖z‖ ≤ R → G z v v = 1 → (∀ w, G z a w + koszulForm DG z v w = 0) →
        κ' - B * |inner ℝ z v| ≤ ‖v‖ ^ 2 + inner ℝ z a := by
  set K : Set E := shell ρ₀ R with hKdef
  have hK : IsCompact K := isCompact_shell ρ₀ R
  have hGc : ContinuousOn G U := hG.continuousOn
  have hDc : ContinuousOn (fun x => fderiv ℝ G x) U :=
    hG.continuousOn_fderiv_of_isOpen hU (by simp)
  -- coercivity on the shell
  obtain ⟨c, hc, hcoer⟩ : ∃ c > 0, ∀ z ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ G z v v := by
    have hS : IsCompact (K ×ˢ Metric.sphere (0 : E) 1) := hK.prod (isCompact_sphere 0 1)
    have hcont : ContinuousOn (fun p : E × E => G p.1 p.2 p.2) (K ×ˢ Metric.sphere (0 : E) 1) :=
      (((hGc.mono hsub).comp continuous_fst.continuousOn
        (fun (p : E × E) (hp : p ∈ K ×ˢ Metric.sphere (0 : E) 1) => hp.1)).clm_apply
        continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
    rcases (K ×ˢ Metric.sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun z hz v => ?_⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exfalso
        have : (z, ‖v‖⁻¹ • v) ∈ K ×ˢ Metric.sphere (0 : E) 1 :=
          ⟨hz, by simp [norm_smul, norm_ne_zero_iff.2 hv]⟩
        rw [he] at this; exact this
    obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne hcont
    have hp0 : p.2 ≠ 0 := by
      intro h; have := hp.2; rw [h] at this; simp at this
    refine ⟨G p.1 p.2 p.2, hpos p.1 hp.1 p.2 hp0, fun z hz v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have hmem : (z, ‖v‖⁻¹ • v) ∈ K ×ˢ Metric.sphere (0 : E) 1 :=
        ⟨hz, by simp [norm_smul, hnv]⟩
      have h1 := hmin hmem
      simp only at h1
      have hvv : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
      have : G z v v = ‖v‖ ^ 2 * G z (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
        conv_lhs => rw [hvv]
        simp only [map_smul, smul_apply, smul_eq_mul]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _) |>.trans_eq' (by ring)
  -- bound on the derivative of the form on the shell
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (hDc.mono hsub)
  set M := max M₁ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ z ∈ K, ‖fderiv ℝ G z‖ ≤ M := fun z hz => (hM₁ z hz).trans (le_max_left _ _)
  -- a priori bounds for unit vectors and their accelerations
  set C₁ := 1 / c + 1 with hC₁
  set C₂ := 3 * M / (2 * c ^ 2) with hC₂
  have hvb : ∀ z ∈ K, ∀ v : E, G z v v = 1 → ‖v‖ ^ 2 ≤ 1 / c := fun z hz v hv => by
    have := hcoer z hz v; rw [hv] at this
    rw [le_div_iff₀ hc]; linarith
  have hvb' : ∀ z ∈ K, ∀ v : E, G z v v = 1 → ‖v‖ ≤ C₁ := fun z hz v hv => by
    have := hvb z hz v hv; nlinarith [norm_nonneg v]
  have hab : ∀ z ∈ K, ∀ v a : E, G z v v = 1 → (∀ w, G z a w + koszulForm DG z v w = 0) →
      ‖a‖ ≤ C₂ := fun z hz v a hv hgeo => by
    have hzU := hsub hz
    have h0 := hgeo a
    rw [koszulForm_eq hU hG hDG hzU] at h0
    have h1 := norm_fderiv_apply_le (fderiv ℝ G z) v v a
    have h2 := norm_fderiv_apply_le (fderiv ℝ G z) a v v
    have hMz := hM z hz
    have hv2 := hvb z hz v hv
    have hc2 := hcoer z hz a
    have hK' : c * ‖a‖ ^ 2 ≤ (3 / 2) * M * ‖v‖ ^ 2 * ‖a‖ := by
      have e1 : |fderiv ℝ G z v v a| ≤ M * ‖v‖ ^ 2 * ‖a‖ := by
        refine h1.trans ?_
        have := mul_le_mul_of_nonneg_right hMz
          (by positivity : (0 : ℝ) ≤ ‖v‖ * ‖v‖ * ‖a‖)
        nlinarith [norm_nonneg v, norm_nonneg a]
      have e2 : |fderiv ℝ G z a v v| ≤ M * ‖v‖ ^ 2 * ‖a‖ := by
        refine h2.trans ?_
        have := mul_le_mul_of_nonneg_right hMz
          (by positivity : (0 : ℝ) ≤ ‖a‖ * ‖v‖ * ‖v‖)
        nlinarith [norm_nonneg v, norm_nonneg a]
      have := abs_le.1 e1; have := abs_le.1 e2
      nlinarith
    rcases (norm_nonneg a).eq_or_lt with ha | ha
    · rw [← ha]; positivity
    · have : c * ‖a‖ ≤ (3 / 2) * M * ‖v‖ ^ 2 := by
        have := hK'; nlinarith
      have h3 : (3 / 2) * M * ‖v‖ ^ 2 ≤ (3 / 2) * M * (1 / c) :=
        mul_le_mul_of_nonneg_left hv2 (by positivity)
      rw [hC₂, le_div_iff₀ (by positivity)]
      have : c * ‖a‖ ≤ (3 / 2) * M * (1 / c) := by linarith
      have e : (3 / 2) * M * (1 / c) * c = (3 / 2) * M := by field_simp
      nlinarith
  set MF := 1 / c + |R| * C₂ with hMF
  have hFb : ∀ z ∈ K, ∀ v a : E, G z v v = 1 → (∀ w, G z a w + koszulForm DG z v w = 0) →
      -MF ≤ ‖v‖ ^ 2 + inner ℝ z a := fun z hz v a hv hgeo => by
    have h1 := abs_real_inner_le_norm z a
    have h2 : ‖z‖ ≤ |R| := hz.2.trans (le_abs_self R)
    have h3 := hab z hz v a hv hgeo
    have h4 : ‖z‖ * ‖a‖ ≤ |R| * C₂ := mul_le_mul h2 h3 (norm_nonneg _) (abs_nonneg _)
    have := (abs_le.1 h1).1
    nlinarith [sq_nonneg ‖v‖, one_div_pos.2 hc]
  -- the contradiction argument
  by_contra hne
  push Not at hne
  set ρs : ℕ → ℝ := fun n => max ρ₀ (τ - 1 / ((n : ℝ) + 1)) with hρs
  have hρs1 : ∀ n, ρs n < τ := fun n => max_lt hρ₀ (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)
  have hex := fun n : ℕ => hne (ρs n) (le_max_left _ _) (hρs1 n) (κ / 2) (by linarith)
    (n : ℝ) (Nat.cast_nonneg n)
  choose z v a hz1 hz2 hvv hgeo hlt using hex
  have hzK : ∀ n, z n ∈ K := fun n => ⟨(le_max_left _ _).trans (hz1 n), hz2 n⟩
  set Kb : Set (E × E × E) := K ×ˢ (Metric.closedBall 0 C₁ ×ˢ Metric.closedBall 0 C₂)
  have hKb : IsCompact Kb := hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hmem : ∀ n, (z n, v n, a n) ∈ Kb := fun n =>
    ⟨hzK n, by simpa using hvb' _ (hzK n) _ (hvv n),
      by simpa using hab _ (hzK n) _ _ (hvv n) (hgeo n)⟩
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hKb.tendsto_subseq hmem
  have hz₀ : Tendsto (fun n => z (φ n)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hv₀ : Tendsto (fun n => v (φ n)) atTop (𝓝 p.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto p).comp hlim
  have ha₀ : Tendsto (fun n => a (φ n)) atTop (𝓝 p.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto p).comp hlim
  have hpU : p.1 ∈ U := hsub hp.1
  have hOpen : IsOpen {q : E × E × E | q.1 ∈ U} := hU.preimage continuous_fst
  have hpO : {q : E × E × E | q.1 ∈ U} ∈ 𝓝 p := hOpen.mem_nhds hpU
  have hG1 : ContinuousOn (fun q : E × E × E => G q.1) {q | q.1 ∈ U} :=
    hGc.comp continuous_fst.continuousOn fun q hq => hq
  have hD1 : ContinuousOn (fun q : E × E × E => fderiv ℝ G q.1) {q | q.1 ∈ U} :=
    hDc.comp continuous_fst.continuousOn fun q hq => hq
  -- the limit is a unit vector
  have hunit : G p.1 p.2.1 p.2.1 = 1 := by
    have hc : ContinuousAt (fun q : E × E × E => G q.1 q.2.1 q.2.1) p :=
      ((hG1.clm_apply (continuous_fst.comp continuous_snd).continuousOn).clm_apply
        (continuous_fst.comp continuous_snd).continuousOn).continuousAt hpO
    have ht := hc.tendsto.comp hlim
    have : (fun n => G (z (φ n)) (v (φ n)) (v (φ n))) = fun _ => (1 : ℝ) :=
      funext fun n => hvv (φ n)
    exact tendsto_nhds_unique ht (by
      change Tendsto (fun n => G (z (φ n)) (v (φ n)) (v (φ n))) atTop _
      rw [this]; exact tendsto_const_nhds)
  -- with its geodesic acceleration
  have hgeo₀ : ∀ w, G p.1 p.2.2 w + koszulForm DG p.1 p.2.1 w = 0 := fun w => by
    rw [koszulForm_eq hU hG hDG hpU]
    have hc : ContinuousAt (fun q : E × E × E => G q.1 q.2.2 w +
        (fderiv ℝ G q.1 q.2.1 q.2.1 w - (1 / 2) * fderiv ℝ G q.1 w q.2.1 q.2.1)) p := by
      have e1 : ContinuousOn (fun q : E × E × E => G q.1 q.2.2 w) {q | q.1 ∈ U} :=
        (hG1.clm_apply (continuous_snd.comp continuous_snd).continuousOn).clm_apply
          continuousOn_const
      have e2 : ContinuousOn (fun q : E × E × E => fderiv ℝ G q.1 q.2.1 q.2.1 w)
          {q | q.1 ∈ U} :=
        ((hD1.clm_apply (continuous_fst.comp continuous_snd).continuousOn).clm_apply
          (continuous_fst.comp continuous_snd).continuousOn).clm_apply continuousOn_const
      have e3 : ContinuousOn (fun q : E × E × E => fderiv ℝ G q.1 w q.2.1 q.2.1)
          {q | q.1 ∈ U} :=
        ((hD1.clm_apply continuousOn_const).clm_apply
          (continuous_fst.comp continuous_snd).continuousOn).clm_apply
          (continuous_fst.comp continuous_snd).continuousOn
      exact (e1.add (e2.sub (continuousOn_const.mul e3))).continuousAt hpO
    have ht := hc.tendsto.comp hlim
    have h0 : ∀ n, G (z (φ n)) (a (φ n)) w + (fderiv ℝ G (z (φ n)) (v (φ n)) (v (φ n)) w -
        (1 / 2) * fderiv ℝ G (z (φ n)) w (v (φ n)) (v (φ n))) = 0 := fun n => by
      rw [← koszulForm_eq hU hG hDG (hsub (hzK (φ n)))]; exact hgeo (φ n) w
    refine tendsto_nhds_unique ht ?_
    change Tendsto (fun n => G (z (φ n)) (a (φ n)) w + (fderiv ℝ G (z (φ n)) (v (φ n))
      (v (φ n)) w - (1 / 2) * fderiv ℝ G (z (φ n)) w (v (φ n)) (v (φ n)))) atTop _
    simp only [h0]; exact tendsto_const_nhds
  -- on a sphere of `[τ, R]`
  have hτz : τ ≤ ‖p.1‖ := by
    have h1 : Tendsto (fun n : ℕ => τ - 1 / ((n : ℝ) + 1)) atTop (𝓝 τ) := by
      have := (tendsto_const_nhds (x := τ)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    refine le_of_tendsto_of_tendsto' h1 ((continuous_norm.tendsto _).comp hz₀) fun n => ?_
    have hn : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
    have : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have := (le_max_right _ _).trans (hz1 (φ n))
    simp only [Function.comp_apply]
    linarith
  -- the margin values
  have hFc : Tendsto (fun n => ‖v (φ n)‖ ^ 2 + inner ℝ (z (φ n)) (a (φ n))) atTop
      (𝓝 (‖p.2.1‖ ^ 2 + inner ℝ p.1 p.2.2)) :=
    ((continuous_norm.tendsto _).comp hv₀).pow 2 |>.add (hz₀.inner ha₀)
  have hF₀ : ‖p.2.1‖ ^ 2 + inner ℝ p.1 p.2.2 ≤ κ / 2 := by
    refine le_of_tendsto' hFc fun n => ?_
    have := hlt (φ n)
    have : 0 ≤ ((φ n : ℕ) : ℝ) * |inner ℝ (z (φ n)) (v (φ n))| := by positivity
    linarith
  -- and tangent
  set Kc := κ / 2 + MF with hKc
  have hKc0 : 0 ≤ Kc := by
    have := hFb _ (hzK 0) _ _ (hvv 0) (hgeo 0); have := hlt 0; simp at this; linarith
  have hbnd : ∀ n, ((φ n : ℕ) : ℝ) * |inner ℝ (z (φ n)) (v (φ n))| ≤ Kc := fun n => by
    have h1 := hlt (φ n)
    have h2 := hFb _ (hzK (φ n)) _ _ (hvv (φ n)) (hgeo (φ n))
    linarith
  have hin : Tendsto (fun n => |inner ℝ (z (φ n)) (v (φ n))|) atTop
      (𝓝 |inner ℝ p.1 p.2.1|) := (hz₀.inner hv₀).abs
  have htan : inner ℝ p.1 p.2.1 = 0 := by
    by_contra hne0
    have hpos0 : 0 < |inner ℝ p.1 p.2.1| := abs_pos.2 hne0
    obtain ⟨N, hN⟩ := exists_nat_gt (Kc / |inner ℝ p.1 p.2.1|)
    have hN1 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have hle : |inner ℝ p.1 p.2.1| ≤ Kc / N := by
      refine le_of_tendsto hin ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hφn : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ.id_le n)
      rw [le_div_iff₀ hN1]
      have := hbnd n
      nlinarith [abs_nonneg (inner ℝ (z (φ n)) (v (φ n)))]
    rw [div_lt_iff₀ hpos0] at hN
    rw [le_div_iff₀ hN1] at hle
    linarith
  have := hmar p.1 p.2.1 p.2.2 hτz hp.1.2 htan hunit hgeo₀
  linarith

end General

/-- **The known metric:** `FoliationConvex` gives the quantitative margin on every shell `[ρ, R]`
with `r₀ ≤ ρ`, `0 < ρ`. -/
theorem quantMargin_of_foliationConvex {g : Form3D} {Dg : DForm3D} {r₀ R ρ : ℝ}
    (hg : ContDiff ℝ ∞ g) (hmet : IsMetricOnBall g R) (hD : IsDerivField g Dg)
    (hfol : FoliationConvex g Dg r₀ R) (hρ : r₀ ≤ ρ) (hρ0 : 0 < ρ) :
    ∃ κ' > 0, ∃ B ≥ 0,
      ∀ z v a : 𝔼, ρ ≤ ‖z‖ → ‖z‖ ≤ R → g z v v = 1 → (∀ w, g z a w + koszulForm Dg z v w = 0) →
        κ' - B * |inner ℝ z v| ≤ ‖v‖ ^ 2 + inner ℝ z a := by
  obtain ⟨κ, hκ, hfol⟩ := hfol
  obtain ⟨ρ₁, -, hρ₁, κ', hκ', B, hB, h⟩ := quantMargin_of_tangentMargin (U := univ) isOpen_univ
    hg.contDiffOn (fun x _ a b => hD x a b) (ρ₀ := ρ / 2) (τ := ρ) (by linarith)
    (subset_univ _) (fun z hz v hv => hmet.2 z hz.2 v hv) hκ
    (fun z v a hz hzR h0 h1 h2 => hfol ‖z‖ ⟨hρ.trans hz, hzR⟩ (hρ0.trans_le hz) z v a rfl h0 h1 h2)
  exact ⟨κ', hκ', B, hB, fun z v a hz => h z v a (hρ₁.le.trans hz)⟩

end MathlibExt.Analysis.Scattering.FoliationMargin3D
