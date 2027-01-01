/-
Copyright (c) 2027 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D
public import MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D

/-!
# The launch map `ψ = exp⁻¹` of a `C⁴` metric, in coordinate components (tensor rigidity, 1b)

The kernel factor product of the tensor rigidity line (`LaunchPsiFacts3D.LaunchPsiFacts`, #1793)
takes as hypotheses facts about the chart's launch map `ψ : E3 × E3 → E3`: `ψ(z, z) = 0`,
`∂_yψ(z, z) = id`, `Dψ(z, z)(k, k) = 0`, `D²ψ(z, z)((k, k), (0, v)) = 0`, `ψ` is `C³` near the
diagonal, and `‖D²ψ‖ ≤ M₂`, `‖D³ψ‖ ≤ M₃` there. The reviewer's condition is that `ψ` is `exp⁻¹` of
the chart metric IN COORDINATE COMPONENTS: `ψ(x, y)` is the coordinate vector `w` with
`exp_x w = y`. This file builds that `ψ` for any `C⁴` metric `g` on `E3` that is coercive at every
point, over any closed ball `‖x‖ ≤ ρ` of base points, and proves all of the facts.

## Main results

* `launchField g R`: the geodesic spray cut off by a bump equal to `1` on `‖x‖ ≤ R`, `‖v‖ ≤ 1`;
  globally Lipschitz (`exists_lipschitz_launchField`), so its two-sided flow exists for all time.
* `exists_launchFamily`: for `ρ > 0`, the flow is an `IsGeodesicFamily` (the structure of
  `GeodesicExpMapKernelSplit3D`) on `P = {‖x‖ < ρ + 2, ‖w‖ < ε}`, so `expMap g φ` is the
  exponential map there (time-one position of a geodesic of `g`).
* `contDiffOn_expMap_three`: for `g` `C⁴`, `expMap g φ` is `C³` on `P`, by the general `Cⁿ` ODE
  theorem `ODE.contDiffOn_solutions` (#1723, through `contDiffOn_geodesic_flow_of_le`).
* `launchPsi`: the small inverse, `ψ(x, y) :=` the `w` with `‖w‖ < ε₁` and `exp_x w = y` (`0` if
  there is none). It is well defined because `w ↦ exp_x w` is injective on `‖w‖ ≤ ε₁` for every
  `‖x‖ ≤ ρ + 1` (`expMap_injOn`: the quadratic part `expG` is `1/2`-Lipschitz in `w` there).
* `exists_chartLaunchPsi`: the package. There are `ε₁ > 0`, `ρψ > 0`, `M₂ ≥ 0`, `M₃ ≥ 0` with
  - for every `x` with `‖x‖ < ρ + 1`: `ψ(x, x) = 0`, `Dψ(x, x)(0, v) = v`, `Dψ(x, x)(k, k) = 0`,
    `D²ψ(x, x)((k, k), (0, v)) = 0`;
  - for every `x` with `‖x‖ ≤ ρ` and `‖y - x‖ ≤ ρψ`: `ψ` is `C³` at `(x, y)`,
    `‖D²ψ(x, y)‖ ≤ M₂`, `‖D³ψ(x, y)‖ ≤ M₃`, and `ψ(x, y)` is a launch velocity of a geodesic of
    `g` from `x` that is at `y` at time `1` (`expMap g φ (x, ψ(x, y)) = y`, `‖ψ(x, y)‖ < ε₁`), and
    the only one with `‖w‖ < ε₁`.

The diagonal identities hold on an OPEN set of base points (`‖x‖ < ρ + 1`), which is what makes
`hG0` and `hG1` (derivatives along the diagonal) provable: `ψ(x, exp_x w) = w` on an open set, so
`Dψ(x, x) ∘ shear = snd`, and `x ↦ Dψ(x, x)(0, v) = v` is locally constant.

## Not in this file

* The constants are existential (compactness over `‖x‖ ≤ ρ` for ONE metric). Uniformity over the
  charts of a class (rotation `O`, level `r`, height `η`) is a separate step.
* The `LaunchPsiFacts` instance itself (it lives on #1793's stack); `BoxHyp`'s fields are the
  conclusions here verbatim, at `z = boxMapA a t c Z` once `‖z‖ ≤ ρ` and `t ‖Δ‖`-small.

No novelty is claimed: standard ODE theory and the inverse function theorem.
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

namespace MathlibExt.Analysis.Scattering.ChartLaunchPsi3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}

/-! ## Pointwise positivity gives coercivity -/

/-- A bilinear form on `E3` that is positive on every nonzero vector is coercive (the unit sphere
is compact). -/
theorem isCoercive_of_pos {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hB : ∀ a, a ≠ 0 → 0 < B a a) :
    IsCoercive B := by
  have hS : IsCompact (sphere (0 : E3) 1) := isCompact_sphere _ _
  have hne : (sphere (0 : E3) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  have hc : ContinuousOn (fun a : E3 => B a a) (sphere (0 : E3) 1) :=
    (B.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
  obtain ⟨a₀, ha₀, hmin⟩ := hS.exists_isMinOn hne hc
  have ha₀ne : a₀ ≠ 0 := by
    rintro rfl; simp at ha₀
  refine ⟨B a₀ a₀, hB a₀ ha₀ne, fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hmem : ‖u‖⁻¹ • u ∈ sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h : B a₀ a₀ ≤ B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) := hmin hmem
    have e1 : B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = ‖u‖⁻¹ * (‖u‖⁻¹ * B u u) := by simp [map_smul]
    rw [e1] at h
    have e : B u u = ‖u‖ * ‖u‖ * (‖u‖⁻¹ * (‖u‖⁻¹ * B u u)) := by
      field_simp
    rw [e]
    calc B a₀ a₀ * ‖u‖ * ‖u‖ = ‖u‖ * ‖u‖ * B a₀ a₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-! ## The cut-off spray and its flow -/

/-- The spray cut off by a bump equal to `1` on `‖x‖ ≤ R`, `‖v‖ ≤ 1`. -/
noncomputable def launchField (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (R : ℝ) (p : E3 × E3) : E3 × E3 :=
  (p.2, cutBump R 1 p • christoffel g (metricDeriv g) p.1 p.2)

theorem exists_lipschitz_launchField (hg : ContDiff ℝ 3 g) (hco : ∀ x, IsCoercive (g x))
    (R : ℝ) : ∃ K, LipschitzWith K (launchField g R) := by
  have hΓ : ContDiff ℝ 2 (fun p : E3 × E3 => christoffel g (metricDeriv g) p.1 p.2) := by
    have := contDiffOn_christoffel isOpen_univ hg.contDiffOn (fun x _ => hco x)
    rwa [univ_prod_univ, contDiffOn_univ] at this
  have hcd : ContDiff ℝ 1
      (fun p : E3 × E3 => cutBump R 1 p • christoffel g (metricDeriv g) p.1 p.2) :=
    (cutBump R 1).contDiff.smul (hΓ.of_le (by norm_num))
  have hcs : HasCompactSupport
      (fun p : E3 × E3 => cutBump R 1 p • christoffel g (metricDeriv g) p.1 p.2) :=
    (cutBump R 1).hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hcd one_ne_zero
  exact ⟨max 1 C, LipschitzWith.prod_snd.prodMk hC⟩

lemma launchField_eq {R : ℝ} {p : E3 × E3} (h1 : ‖p.1‖ ≤ R) (h2 : ‖p.2‖ ≤ 1) :
    launchField g R p = geodesicField g (metricDeriv g) p := by
  have hb := cutBump_eq_one (R := R) (V := 1) h1 h2
  rw [Prod.mk.eta] at hb
  rw [launchField, geodesicField, hb, one_smul]

lemma launchField_rest (hco : ∀ x, IsCoercive (g x)) (R : ℝ) (x : E3) :
    launchField g R (x, 0) = 0 := by
  simp [launchField, christoffel_zero (hco x)]

/-- The launch-data set `{‖x‖ < ρ + 2, ‖w‖ < ε}`. -/
def launchP (ρ ε : ℝ) : Set (E3 × E3) := {q | ‖q.1‖ < ρ + 2 ∧ ‖q.2‖ < ε}

lemma isOpen_launchP (ρ ε : ℝ) : IsOpen (launchP ρ ε) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- **A Lipschitz constant `K` of the cut-off spray gives a geodesic family on `‖w‖ < ε`,
`ε = 1 / (2 exp (4K))`.** The flow is the two-sided flow of `launchField g (ρ + 3)`; on
`(-2, 2)` it stays in `‖x‖ ≤ ρ + 5/2`, `‖v‖ ≤ 1/2`, where the bump is `1`. -/
theorem launchFamily_of_lipschitz (hg : ContDiff ℝ 3 g) (hco : ∀ x, IsCoercive (g x)) (ρ : ℝ)
    {K : ℝ≥0} (hX : LipschitzWith K (launchField g (ρ + 3))) :
    IsGeodesicFamily g univ (closedBall (0 : E3) (ρ + 3) ×ˢ closedBall (0 : E3) 1)
      {p | ‖p.1‖ ≤ ρ + 5 / 2 ∧ ‖p.2‖ ≤ 1 / 2} (1 / 2) 2 (twoFlow hX hX.neg)
      (launchP ρ (1 / (2 * Real.exp (((K : ℝ) + K) * 2)))) := by
  have hY : LipschitzWith K fun p => -launchField g (ρ + 3) p := hX.neg
  set L := Real.exp (((K : ℝ) + K) * 2)
  have hL : 0 < L := Real.exp_pos _
  set ε := 1 / (2 * L)
  have hε : 0 < ε := by positivity
  set S : Set (E3 × E3) := {p | ‖p.1‖ ≤ ρ + 5 / 2 ∧ ‖p.2‖ ≤ 1 / 2}
  set C : Set (E3 × E3) := closedBall (0 : E3) (ρ + 3) ×ˢ closedBall (0 : E3) 1
  have hmem : ∀ q ∈ launchP ρ ε, ∀ s ∈ Ioo (-2 : ℝ) 2, twoFlow hX hY q s ∈ S := by
    intro q hq s hs
    have hz : launchField g (ρ + 3) (q.1, 0) = 0 := launchField_rest hco _ q.1
    have h := dist_twoFlow_rest_le hX hY hz q s
    have hs' : |s| ≤ 2 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    have hKK : (0 : ℝ) ≤ K := K.2
    have he : Real.exp (((K : ℝ) + K) * |s|) ≤ L :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs' (by positivity))
    have hq0 : dist q (q.1, (0 : E3)) = ‖q.2‖ := by
      rw [Prod.dist_eq]; simp
    have hq2 : ‖q.2‖ * L < 1 / 2 := by
      have := mul_lt_mul_of_pos_right hq.2 hL
      calc ‖q.2‖ * L < ε * L := this
        _ = 1 / 2 := by simp only [ε]; field_simp
    have hd : dist (twoFlow hX hY q s) (q.1, 0) < 1 / 2 := by
      rw [hq0] at h
      calc _ ≤ ‖q.2‖ * Real.exp (((K : ℝ) + K) * |s|) := h
        _ ≤ ‖q.2‖ * L := mul_le_mul_of_nonneg_left he (norm_nonneg _)
        _ < 1 / 2 := hq2
    rw [Prod.dist_eq] at hd
    have hd1 : dist (twoFlow hX hY q s).1 q.1 < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) hd
    have hd2 : dist (twoFlow hX hY q s).2 0 < 1 / 2 := lt_of_le_of_lt (le_max_right _ _) hd
    refine ⟨?_, ?_⟩
    · have := norm_le_norm_add_norm_sub' (twoFlow hX hY q s).1 q.1
      rw [← dist_eq_norm] at this
      linarith [hq.1]
    · rw [dist_zero_right] at hd2; exact hd2.le
  exact
  { isOpen_W := isOpen_univ
    contDiffOn_g := hg.contDiffOn
    coercive := fun x _ => hco x
    isCompact_C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    C_subset := by rw [univ_prod_univ]; exact subset_univ _
    δ_pos := by norm_num
    ball_subset := fun z hz p hp => by
      rw [mem_closedBall, Prod.dist_eq] at hp
      have h1 : dist p.1 z.1 ≤ 1 / 2 := (le_max_left _ _).trans hp
      have h2 : dist p.2 z.2 ≤ 1 / 2 := (le_max_right _ _).trans hp
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right]
        have := norm_le_norm_add_norm_sub' p.1 z.1
        rw [← dist_eq_norm] at this
        linarith [hz.1]
      · rw [mem_closedBall, dist_zero_right]
        have := norm_le_norm_add_norm_sub' p.2 z.2
        rw [← dist_eq_norm] at this
        linarith [hz.2]
    isOpen_P := isOpen_launchP ρ ε
    init := fun q _ => twoFlow_zero hX hY q
    deriv := fun q hq s hs => by
      have h := hasDerivAt_twoFlow hX hY q s
      have hS := hmem q hq s hs
      rwa [launchField_eq (by linarith [hS.1]) (by linarith [hS.2])] at h
    mem := hmem
    one_lt := by norm_num }

/-- **The geodesics launched from `‖x‖ < ρ + 2` with small speed form a geodesic family** (any
Lipschitz constant of the cut-off spray gives one). -/
theorem exists_launchFamily (hg : ContDiff ℝ 3 g) (hco : ∀ x, IsCoercive (g x)) (ρ : ℝ) :
    ∃ (C S : Set (E3 × E3)) (φ : E3 × E3 → ℝ → E3 × E3) (ε : ℝ),
      0 < ε ∧ IsGeodesicFamily g univ C S (1 / 2) 2 φ (launchP ρ ε) := by
  obtain ⟨K, hX⟩ := exists_lipschitz_launchField hg hco (ρ + 3)
  exact ⟨_, _, _, _, by positivity, launchFamily_of_lipschitz hg hco ρ hX⟩

/-! ## The exponential map is `C³` -/

section Smooth

variable {W : Set E3} {C S : Set (E3 × E3)} {δ : ℝ} {φ : E3 × E3 → ℝ → E3 × E3}
  {P : Set (E3 × E3)}

/-- **`expMap` of a `C⁴` metric is `C³`** on the launch set of a geodesic family (on `(-2, 2)`),
by the general `Cⁿ` ODE theorem. -/
theorem contDiffOn_expMap_three (hF : IsGeodesicFamily g W C S δ 2 φ P)
    (hg4 : ContDiffOn ℝ 4 g W) : ContDiffOn ℝ 3 (expMap g φ) P := by
  have hg' : ContDiffOn ℝ (((3 : ℕ∞) : WithTop ℕ∞) + 1) g W := hg4
  have hflow := contDiffOn_geodesic_flow_of_le (n := 3) (by norm_num) hF.isOpen_W hg' hF.coercive
    hF.isOpen_P isOpen_Ioo ordConnected_Ioo hF.zero_mem hF.init hF.deriv
    (fun q hq s hs => (hF.C_subset (hF.mem_C hq hs)).1)
  have hm : ContDiffOn ℝ 3 (fun p : E3 × E3 => (p, (1 : ℝ))) P :=
    contDiffOn_id.prodMk contDiffOn_const
  have h1 : ContDiffOn ℝ 3 (fun p : E3 × E3 => (φ p 1).1) P := by
    have h2 := ContDiffOn.comp (g := fun z : (E3 × E3) × ℝ => φ z.1 z.2) hflow hm
      (fun p hp => ⟨hp, hF.Icc_subset ⟨zero_le_one, le_rfl⟩⟩)
    exact contDiff_fst.comp_contDiffOn h2
  exact h1.congr fun p hp => (hF.flow_one hp).symm

theorem contDiffOn_expG_three (hF : IsGeodesicFamily g W C S δ 2 φ P)
    (hg4 : ContDiffOn ℝ 4 g W) : ContDiffOn ℝ 3 (expG g φ) P := by
  have h := (contDiffOn_expMap_three hF hg4).sub
    ((contDiff_fst.add contDiff_snd).contDiffOn (s := P))
  refine h.congr fun p _ => ?_
  simp [expMap]

theorem contDiffOn_expPair_three (hF : IsGeodesicFamily g W C S δ 2 φ P)
    (hg4 : ContDiffOn ℝ 4 g W) : ContDiffOn ℝ 3 (expPair g φ) P :=
  contDiff_fst.contDiffOn.prodMk (contDiffOn_expMap_three hF hg4)

end Smooth

/-! ## Injectivity of `w ↦ exp_x w` on small velocities, uniformly in `x` -/

section Inj

variable {W : Set E3} {C S : Set (E3 × E3)} {δ : ℝ} {φ : E3 × E3 → ℝ → E3 × E3}

/-- **The quadratic part has a small derivative near the zero section**, uniformly over the
compact base ball `‖x‖ ≤ ρ + 1`. -/
theorem exists_fderiv_expG_small {ρ ε : ℝ} (hε : 0 < ε)
    (hF : IsGeodesicFamily g W C S δ 2 φ (launchP ρ ε)) (hg4 : ContDiffOn ℝ 4 g W) :
    ∃ ε₁, 0 < ε₁ ∧ ε₁ ≤ ε / 2 ∧ ∀ x w : E3, ‖x‖ ≤ ρ + 1 → ‖w‖ ≤ ε₁ →
      ‖fderiv ℝ (expG g φ) (x, w)‖ ≤ 1 / 2 := by
  set Kc : Set (E3 × E3) := closedBall (0 : E3) (ρ + 1) ×ˢ closedBall (0 : E3) (ε / 2)
  have hKc : IsCompact Kc := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKP : Kc ⊆ launchP ρ ε := fun p hp => by
    have h1 := hp.1; have h2 := hp.2
    rw [mem_closedBall, dist_zero_right] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (fun p => fderiv ℝ (expG g φ) p) Kc :=
    ((contDiffOn_expG_three hF hg4).continuousOn_fderiv_of_isOpen (isOpen_launchP ρ ε)
      (by norm_num)).mono hKP
  have hu := hKc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨d, hd, hdd⟩ := hu (1 / 2) (by norm_num)
  refine ⟨min (d / 2) (ε / 2), lt_min (by positivity) (by positivity), min_le_right _ _,
    fun x w hx hw => ?_⟩
  have hx0 : (x, (0 : E3)) ∈ Kc := ⟨by simpa using hx, by
    rw [mem_closedBall, dist_zero_right, norm_zero]; linarith⟩
  have hxw : (x, w) ∈ Kc := ⟨by simpa using hx, by
    rw [mem_closedBall, dist_zero_right]; exact hw.trans (min_le_right _ _)⟩
  have hdist : dist (x, w) (x, (0 : E3)) < d := by
    rw [Prod.dist_eq]; simp only [dist_self, dist_zero_right]
    rw [max_eq_right (norm_nonneg _)]
    exact lt_of_le_of_lt (hw.trans (min_le_left _ _)) (by linarith)
  have h := hdd _ hxw _ hx0 hdist
  have h0 : fderiv ℝ (expG g φ) (x, 0) = 0 :=
    (hF.hasFDerivAt_expG_zero ⟨by linarith, by simpa using hε⟩).fderiv
  rw [h0, dist_zero_right] at h
  exact h.le

/-- **`w ↦ exp_x w` is injective on `‖w‖ ≤ ε₁`** for every `‖x‖ ≤ ρ + 1`. -/
theorem expMap_inj {ρ ε ε₁ : ℝ} (hε : 0 < ε) (hε₁ : ε₁ ≤ ε / 2)
    (hF : IsGeodesicFamily g W C S δ 2 φ (launchP ρ ε)) (hg4 : ContDiffOn ℝ 4 g W)
    (hsmall : ∀ x w : E3, ‖x‖ ≤ ρ + 1 → ‖w‖ ≤ ε₁ → ‖fderiv ℝ (expG g φ) (x, w)‖ ≤ 1 / 2)
    {x w w' : E3} (hx : ‖x‖ ≤ ρ + 1) (hw : ‖w‖ ≤ ε₁) (hw' : ‖w'‖ ≤ ε₁)
    (he : expMap g φ (x, w) = expMap g φ (x, w')) : w = w' := by
  set s : Set (E3 × E3) := {x} ×ˢ closedBall (0 : E3) ε₁
  have hs : Convex ℝ s := (convex_singleton x).prod (convex_closedBall _ _)
  have hsP : s ⊆ launchP ρ ε := fun p hp => by
    have h1 : p.1 = x := hp.1
    have h2 := hp.2; rw [mem_closedBall, dist_zero_right] at h2
    exact ⟨by rw [h1]; linarith, by linarith⟩
  have hdiff : ∀ p ∈ s, DifferentiableAt ℝ (expG g φ) p := fun p hp =>
    ((contDiffOn_expG_three hF hg4).contDiffAt ((isOpen_launchP ρ ε).mem_nhds (hsP hp))
      ).differentiableAt (by norm_num)
  have hbd : ∀ p ∈ s, ‖fderiv ℝ (expG g φ) p‖ ≤ 1 / 2 := fun p hp => by
    have h1 : p.1 = x := hp.1
    have h2 := hp.2; rw [mem_closedBall, dist_zero_right] at h2
    have := hsmall p.1 p.2 (h1 ▸ hx) h2
    simpa using this
  have hxs : (x, w) ∈ s := ⟨rfl, by simpa using hw⟩
  have hxs' : (x, w') ∈ s := ⟨rfl, by simpa using hw'⟩
  have hmv := hs.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hxs hxs'
  have hn : ‖(x, w') - (x, w)‖ = ‖w' - w‖ := by
    rw [Prod.norm_def]; simp
  rw [hn] at hmv
  have hE : w' - w = -(expG g φ (x, w') - expG g φ (x, w)) := by
    simp only [expMap] at he
    have : x + w + expG g φ (x, w) = x + w' + expG g φ (x, w') := he
    have h' : x + w + expG g φ (x, w) - (x + w' + expG g φ (x, w')) = 0 := sub_eq_zero.2 this
    rw [neg_sub, ← sub_eq_zero]
    have e : w' - w - (expG g φ (x, w) - expG g φ (x, w')) =
        -(x + w + expG g φ (x, w) - (x + w' + expG g φ (x, w'))) := by abel
    rw [e, h', neg_zero]
  have h2 : ‖w' - w‖ ≤ 1 / 2 * ‖w' - w‖ := by
    calc ‖w' - w‖ = ‖expG g φ (x, w') - expG g φ (x, w)‖ := by rw [hE, norm_neg]
      _ ≤ 1 / 2 * ‖w' - w‖ := hmv
  have : ‖w' - w‖ = 0 := by linarith [norm_nonneg (w' - w)]
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this.symm

end Inj

/-! ## The launch map -/

/-- **The launch map**: `ψ(x, y)` is a velocity `w` with `‖w‖ < ε₁` and `exp_x w = y`, if there is
one, and `0` otherwise. Under `expMap_inj` such a `w` is unique. -/
noncomputable def launchPsi (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3)
    (ε₁ : ℝ) (p : E3 × E3) : E3 :=
  haveI := Classical.propDecidable
  if h : ∃ w : E3, ‖w‖ < ε₁ ∧ expMap g φ (p.1, w) = p.2 then h.choose else 0

lemma launchPsi_spec {φ : E3 × E3 → ℝ → E3 × E3} {ε₁ : ℝ} {p : E3 × E3}
    (h : ∃ w : E3, ‖w‖ < ε₁ ∧ expMap g φ (p.1, w) = p.2) :
    ‖launchPsi g φ ε₁ p‖ < ε₁ ∧ expMap g φ (p.1, launchPsi g φ ε₁ p) = p.2 := by
  unfold launchPsi
  simp only [h, dite_true]
  exact h.choose_spec

/-! ## The launch map near the diagonal -/

/-- The standing hypotheses of the launch map: a geodesic family of the `C⁴` metric `g` on
`launchP ρ ε`, and `ε₁ ≤ ε / 2` below which the quadratic part of `exp` is `1/2`-Lipschitz in
the velocity over `‖x‖ ≤ ρ + 1`. -/
structure PsiSetting (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (C S : Set (E3 × E3))
    (φ : E3 × E3 → ℝ → E3 × E3) (ρ ε ε₁ : ℝ) : Prop where
  hρ : 0 ≤ ρ
  hε : 0 < ε
  hε₁ : 0 < ε₁
  hε₁ε : ε₁ ≤ ε / 2
  fam : IsGeodesicFamily g univ C S (1 / 2) 2 φ (launchP ρ ε)
  g4 : ContDiff ℝ 4 g
  small : ∀ x w : E3, ‖x‖ ≤ ρ + 1 → ‖w‖ ≤ ε₁ → ‖fderiv ℝ (expG g φ) (x, w)‖ ≤ 1 / 2

/-- **The setting exists** for every `C⁴` metric that is coercive at every point. -/
theorem exists_psiSetting (hg : ContDiff ℝ 4 g) (hco : ∀ x, IsCoercive (g x)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : ∃ C S φ ε ε₁, PsiSetting g C S φ ρ ε ε₁ := by
  obtain ⟨C, S, φ, ε, hε, hF⟩ := exists_launchFamily (hg.of_le (by norm_num)) hco ρ
  obtain ⟨ε₁, h1, h2, h3⟩ := exists_fderiv_expG_small hε hF hg.contDiffOn
  exact ⟨C, S, φ, ε, ε₁, hρ, hε, h1, h2, hF, hg, h3⟩

namespace PsiSetting

variable {C S : Set (E3 × E3)} {φ : E3 × E3 → ℝ → E3 × E3} {ρ ε ε₁ : ℝ}
  (hs : PsiSetting g C S φ ρ ε ε₁)
include hs

lemma mem_P {x w : E3} (hx : ‖x‖ ≤ ρ + 1) (hw : ‖w‖ ≤ ε₁) : (x, w) ∈ launchP ρ ε :=
  ⟨by linarith, by linarith [hs.hε₁ε, hs.hε]⟩

lemma expMap_zero {x : E3} (hx : ‖x‖ ≤ ρ + 1) : expMap g φ (x, 0) = x := by
  have := hs.fam.expPair_zero (z₀ := x) (hs.mem_P hx (by simpa using hs.hε₁.le))
  simpa [expPair] using congrArg Prod.snd this

/-- **`ψ` inverts `exp_x` on small velocities**: `ψ(x, exp_x w) = w` for `‖x‖ ≤ ρ + 1`,
`‖w‖ < ε₁`. -/
theorem psi_exp {x w : E3} (hx : ‖x‖ ≤ ρ + 1) (hw : ‖w‖ < ε₁) :
    launchPsi g φ ε₁ (x, expMap g φ (x, w)) = w := by
  have h : ∃ w' : E3, ‖w'‖ < ε₁ ∧
      expMap g φ ((x, expMap g φ (x, w)).1, w') = (x, expMap g φ (x, w)).2 := ⟨w, hw, rfl⟩
  obtain ⟨h1, h2⟩ := launchPsi_spec h
  exact expMap_inj hs.hε hs.hε₁ε hs.fam hs.g4.contDiffOn hs.small hx h1.le hw.le h2

/-- `ψ(x, x) = 0`. -/
theorem psi_diag {x : E3} (hx : ‖x‖ ≤ ρ + 1) : launchPsi g φ ε₁ (x, x) = 0 := by
  have := hs.psi_exp hx (w := 0) (by simpa using hs.hε₁)
  rwa [hs.expMap_zero hx] at this

/-- **Near each diagonal point `(x₀, x₀)` with `‖x₀‖ < ρ + 1`**, `ψ` is `C³` and `ψ(y)` is a
small launch velocity reaching `y.2` from `y.1` (inverse function theorem for
`(x, w) ↦ (x, exp_x w)` at `(x₀, 0)`, glued to `ψ` by `psi_exp`). -/
theorem eventually_psi {x₀ : E3} (hx : ‖x₀‖ < ρ + 1) :
    ∀ᶠ y in 𝓝 (x₀, x₀), ContDiffAt ℝ 3 (launchPsi g φ ε₁) y ∧
      ∃ w : E3, ‖w‖ < ε₁ ∧ expMap g φ (y.1, w) = y.2 := by
  have hP : (x₀, (0 : E3)) ∈ launchP ρ ε := hs.mem_P hx.le (by simpa using hs.hε₁.le)
  have hc : ContDiffAt ℝ 3 (expPair g φ) (x₀, 0) :=
    (contDiffOn_expPair_three hs.fam hs.g4.contDiffOn).contDiffAt
      ((isOpen_launchP ρ ε).mem_nhds hP)
  have hd := hs.fam.hasFDerivAt_expPair_zero hP
  set e := hc.toOpenPartialHomeomorph (expPair g φ) hd (by norm_num)
  have he : (e : E3 × E3 → E3 × E3) = expPair g φ := rfl
  have hsrc : (x₀, (0 : E3)) ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd _
  have hval : expPair g φ (x₀, 0) = (x₀, x₀) := hs.fam.expPair_zero hP
  have htgt : (x₀, x₀) ∈ e.target := by
    rw [← hval]; exact hc.image_mem_toOpenPartialHomeomorph_target hd _
  have hsymm : ContDiffAt ℝ 3 e.symm (x₀, x₀) := by
    have h := hc.to_localInverse hd (by norm_num)
    rw [hval] at h
    exact h
  have hsz : e.symm (x₀, x₀) = (x₀, 0) := by
    rw [← hval, ← he]; exact e.left_inv hsrc
  have hcont : ContinuousAt e.symm (x₀, x₀) := hsymm.continuousAt
  have hnear : ∀ᶠ y in 𝓝 (x₀, x₀), ‖(e.symm y).1‖ < ρ + 1 ∧ ‖(e.symm y).2‖ < ε₁ := by
    have a1 := (hcont.fst.norm).eventually
      (gt_mem_nhds (show ‖(e.symm (x₀, x₀)).1‖ < ρ + 1 by rw [hsz]; exact hx))
    have a2 := (hcont.snd.norm).eventually
      (gt_mem_nhds (show ‖(e.symm (x₀, x₀)).2‖ < ε₁ by rw [hsz]; simpa using hs.hε₁))
    exact a1.and a2
  have heq : ∀ᶠ y in 𝓝 (x₀, x₀), launchPsi g φ ε₁ y = (e.symm y).2 ∧
      ∃ w : E3, ‖w‖ < ε₁ ∧ expMap g φ (y.1, w) = y.2 := by
    filter_upwards [e.open_target.mem_nhds htgt, hnear] with y hy hn
    have hr : expPair g φ (e.symm y) = y := by rw [← he]; exact e.right_inv hy
    have hfst : (e.symm y).1 = y.1 := by
      have := congrArg Prod.fst hr; simpa [expPair] using this
    have e2 : e.symm y = (y.1, (e.symm y).2) := by ext <;> simp [hfst]
    have hsnd : expMap g φ (y.1, (e.symm y).2) = y.2 := by
      have := congrArg Prod.snd hr
      rw [e2] at this; simpa [expPair] using this
    refine ⟨?_, ⟨_, hn.2, hsnd⟩⟩
    have hy1 : ‖y.1‖ ≤ ρ + 1 := by rw [← hfst]; exact hn.1.le
    have := hs.psi_exp hy1 hn.2
    rw [hsnd] at this
    exact this
  filter_upwards [heq.eventually_nhds, hsymm.eventually (by simp), heq] with y h1 h2 h3
  refine ⟨?_, h3.2⟩
  have hE : launchPsi g φ ε₁ =ᶠ[𝓝 y] fun z => (e.symm z).2 := h1.mono fun z hz => hz.1
  exact (contDiffAt_snd.comp y h2).congr_of_eventuallyEq hE

theorem contDiffAt_psi_diag {x : E3} (hx : ‖x‖ < ρ + 1) :
    ContDiffAt ℝ 3 (launchPsi g φ ε₁) (x, x) :=
  (hs.eventually_psi hx).self_of_nhds.1

/-- **The derivative on the diagonal** is the inverse of the shear:
`Dψ(x, x)(a, a + b) = b` for `‖x‖ < ρ + 1` (coordinate components: `d exp_x` at `0` is `id`). -/
theorem fderiv_psi_diag {x : E3} (hx : ‖x‖ < ρ + 1) (a b : E3) :
    fderiv ℝ (launchPsi g φ ε₁) (x, x) (a, a + b) = b := by
  have hP : (x, (0 : E3)) ∈ launchP ρ ε := hs.mem_P hx.le (by simpa using hs.hε₁.le)
  have hN : (launchPsi g φ ε₁ ∘ expPair g φ) =ᶠ[𝓝 (x, (0 : E3))] fun p => p.2 := by
    have hopen : IsOpen {p : E3 × E3 | ‖p.1‖ < ρ + 1 ∧ ‖p.2‖ < ε₁} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hx, by simpa using hs.hε₁⟩] with p hp
    obtain ⟨p1, p2⟩ := p
    exact hs.psi_exp hp.1.le hp.2
  have hψd : DifferentiableAt ℝ (launchPsi g φ ε₁) (x, x) :=
    (hs.contDiffAt_psi_diag hx).differentiableAt (by norm_num)
  have hE := hs.fam.hasFDerivAt_expPair_zero hP
  have hval := hs.fam.expPair_zero hP
  have h1 : HasFDerivAt (launchPsi g φ ε₁) (fderiv ℝ (launchPsi g φ ε₁) (x, x))
      (expPair g φ (x, 0)) := by rw [hval]; exact hψd.hasFDerivAt
  have hcomp := h1.comp (x, (0 : E3)) hE
  have hsnd : HasFDerivAt (launchPsi g φ ε₁ ∘ expPair g φ) (ContinuousLinearMap.snd ℝ E3 E3)
      (x, 0) := (hasFDerivAt_snd).congr_of_eventuallyEq hN
  have hu := hcomp.unique hsnd
  have := congrArg (fun L : E3 × E3 →L[ℝ] E3 => L (a, b)) hu
  simpa [shearEquiv_apply] using this

/-- **`∂_yψ(x, x) = id`** in coordinate components. -/
theorem fderiv_psi_diag_snd {x : E3} (hx : ‖x‖ < ρ + 1) (v : E3) :
    fderiv ℝ (launchPsi g φ ε₁) (x, x) ((0 : E3), v) = v := by
  simpa using hs.fderiv_psi_diag hx 0 v

/-- **`hG0`**: `Dψ(x, x)(k, k) = 0`. -/
theorem fderiv_psi_diag_diag {x : E3} (hx : ‖x‖ < ρ + 1) (k : E3) :
    fderiv ℝ (launchPsi g φ ε₁) (x, x) (k, k) = 0 := by
  simpa using hs.fderiv_psi_diag hx k 0

/-- **`hG1`**: `D²ψ(x, x)((k, k), (0, v)) = 0`, by differentiating `x ↦ Dψ(x, x)(0, v) = v`
along the diagonal. -/
theorem fderiv2_psi_diag {x : E3} (hx : ‖x‖ < ρ + 1) (k v : E3) :
    fderiv ℝ (fderiv ℝ (launchPsi g φ ε₁)) (x, x) (k, k) ((0 : E3), v) = 0 := by
  have hev : (fun y : E3 => fderiv ℝ (launchPsi g φ ε₁) (y, y) ((0 : E3), v)) =ᶠ[𝓝 x]
      fun _ => v := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact hs.fderiv_psi_diag_snd hy v
  have hc3 := hs.contDiffAt_psi_diag hx
  have hD : DifferentiableAt ℝ (fderiv ℝ (launchPsi g φ ε₁)) (x, x) :=
    (hc3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hdiag : HasFDerivAt (fun y : E3 => (y, y))
      ((ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
  have h1 := hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E3), v) (x, x))
  have h2 := HasFDerivAt.comp (𝕜 := ℝ) (f := fun y : E3 => (y, y)) x h1 hdiag
  have h3 : HasFDerivAt (fun y : E3 => fderiv ℝ (launchPsi g φ ε₁) (y, y) ((0 : E3), v))
      (0 : E3 →L[ℝ] E3) x :=
    (hasFDerivAt_const (𝕜 := ℝ) v x).congr_of_eventuallyEq hev
  have hu := h2.unique h3
  have := congrArg (fun L : E3 →L[ℝ] E3 => L k) hu
  simpa using this

/-- **Uniform `C³` radius and bounds over `‖x‖ ≤ ρ`** (compactness of the diagonal). -/
theorem exists_uniform :
    ∃ ρψ M₂ M₃ : ℝ, 0 < ρψ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ ∀ x y : E3, ‖x‖ ≤ ρ → ‖y - x‖ ≤ ρψ →
      ContDiffAt ℝ 3 (launchPsi g φ ε₁) (x, y) ∧
      ‖iteratedFDeriv ℝ 2 (launchPsi g φ ε₁) (x, y)‖ ≤ M₂ ∧
      ‖iteratedFDeriv ℝ 3 (launchPsi g φ ε₁) (x, y)‖ ≤ M₃ ∧
      ∃ w : E3, ‖w‖ < ε₁ ∧ expMap g φ (x, w) = y := by
  set Q : Set (E3 × E3) := {p | ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 3 (launchPsi g φ ε₁) q ∧
    ∃ w : E3, ‖w‖ < ε₁ ∧ expMap g φ (q.1, w) = q.2}
  have hQ : IsOpen Q := isOpen_setOfPred_eventually_nhds
  set D : Set (E3 × E3) := (fun x : E3 => (x, x)) '' closedBall 0 ρ
  have hD : IsCompact D := (isCompact_closedBall 0 ρ).image (continuous_id.prodMk continuous_id)
  have hDQ : D ⊆ Q := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hx
    exact hs.eventually_psi (by linarith)
  obtain ⟨δ, hδ, hsub⟩ := hD.exists_cthickening_subset_open hQ hDQ
  have hKc : IsCompact (cthickening δ D) := hD.cthickening
  have hpt : ∀ p ∈ cthickening δ D, ContDiffAt ℝ 3 (launchPsi g φ ε₁) p :=
    fun p hp => (hsub hp).self_of_nhds.1
  obtain ⟨C2, hC2⟩ := hKc.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 2 (launchPsi g φ ε₁))
    (fun p hp => ((hpt p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt)
  obtain ⟨C3, hC3⟩ := hKc.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 3 (launchPsi g φ ε₁))
    (fun p hp => ((hpt p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt)
  refine ⟨δ, max C2 0, max C3 0, hδ, le_max_right _ _, le_max_right _ _, fun x y hx hy => ?_⟩
  have hmem : (x, y) ∈ cthickening δ D := by
    refine mem_cthickening_of_dist_le (x, y) (x, x) δ D ⟨x, by simpa using hx, rfl⟩ ?_
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
    exact hy
  exact ⟨hpt _ hmem, (hC2 _ hmem).trans (le_max_left _ _), (hC3 _ hmem).trans (le_max_left _ _),
    (hsub hmem).self_of_nhds.2⟩

end PsiSetting

/-! ## The package -/

/-- **The launch map of a `C⁴` metric, in coordinate components, with every fact the kernel factor
product asks of it.** For `g` `C⁴` and coercive at every point and `ρ ≥ 0`, there are a geodesic
family `φ` of `g` on `launchP ρ ε` and constants `0 < ε₁ ≤ ε/2`, `ρψ > 0`, `M₂, M₃ ≥ 0` such that
`ψ := launchPsi g φ ε₁` satisfies:

1. (diagonal identities, `‖x‖ < ρ + 1`) `ψ(x, x) = 0`, `Dψ(x, x)(0, v) = v`,
   `Dψ(x, x)(k, k) = 0`, `D²ψ(x, x)((k, k), (0, v)) = 0`;
2. (uniform `C³`, `‖x‖ ≤ ρ`, `‖y - x‖ ≤ ρψ`) `ψ` is `C³` at `(x, y)`, `‖D²ψ(x, y)‖ ≤ M₂`,
   `‖D³ψ(x, y)‖ ≤ M₃`, and `‖ψ(x, y)‖ < ε₁`, `exp_x ψ(x, y) = y`;
3. (it is `exp⁻¹`) `exp_x w` is the time-one position of the geodesic `φ (x, w)` of `g`, and
   `ψ(x, exp_x w) = w` whenever `‖x‖ ≤ ρ + 1`, `‖w‖ < ε₁`. -/
theorem exists_chartLaunchPsi (hg : ContDiff ℝ 4 g) (hco : ∀ x, IsCoercive (g x)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ∃ (C S : Set (E3 × E3)) (φ : E3 × E3 → ℝ → E3 × E3) (ε ε₁ ρψ M₂ M₃ : ℝ),
      IsGeodesicFamily g univ C S (1 / 2) 2 φ (launchP ρ ε) ∧ 0 < ε₁ ∧ ε₁ ≤ ε / 2 ∧
      0 < ρψ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      (∀ x : E3, ‖x‖ < ρ + 1 → launchPsi g φ ε₁ (x, x) = 0 ∧
        (∀ v : E3, fderiv ℝ (launchPsi g φ ε₁) (x, x) ((0 : E3), v) = v) ∧
        (∀ k : E3, fderiv ℝ (launchPsi g φ ε₁) (x, x) (k, k) = 0) ∧
        (∀ k v : E3, fderiv ℝ (fderiv ℝ (launchPsi g φ ε₁)) (x, x) (k, k) ((0 : E3), v) = 0)) ∧
      (∀ x y : E3, ‖x‖ ≤ ρ → ‖y - x‖ ≤ ρψ →
        ContDiffAt ℝ 3 (launchPsi g φ ε₁) (x, y) ∧
        ‖iteratedFDeriv ℝ 2 (launchPsi g φ ε₁) (x, y)‖ ≤ M₂ ∧
        ‖iteratedFDeriv ℝ 3 (launchPsi g φ ε₁) (x, y)‖ ≤ M₃ ∧
        ‖launchPsi g φ ε₁ (x, y)‖ < ε₁ ∧ expMap g φ (x, launchPsi g φ ε₁ (x, y)) = y) ∧
      (∀ x w : E3, ‖x‖ ≤ ρ + 1 → ‖w‖ < ε₁ →
        (φ (x, w) 1).1 = expMap g φ (x, w) ∧ launchPsi g φ ε₁ (x, expMap g φ (x, w)) = w) := by
  obtain ⟨C, S, φ, ε, ε₁, hs⟩ := exists_psiSetting hg hco hρ
  obtain ⟨ρψ, M₂, M₃, hρψ, hM₂, hM₃, hU⟩ := hs.exists_uniform
  refine ⟨C, S, φ, ε, ε₁, ρψ, M₂, M₃, hs.fam, hs.hε₁, hs.hε₁ε, hρψ, hM₂, hM₃,
    fun x hx => ⟨hs.psi_diag hx.le, hs.fderiv_psi_diag_snd hx, hs.fderiv_psi_diag_diag hx,
      hs.fderiv2_psi_diag hx⟩, fun x y hx hy => ?_,
    fun x w hx hw => ⟨hs.fam.flow_one (hs.mem_P hx hw.le), hs.psi_exp hx hw⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := hU x y hx hy
  have := launchPsi_spec (g := g) (φ := φ) (p := (x, y)) h4
  exact ⟨h1, h2, h3, this.1, this.2⟩

end MathlibExt.Analysis.Scattering.ChartLaunchPsi3D
