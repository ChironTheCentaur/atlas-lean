/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.ScatKornGlobal3D
public import MathlibExt.Analysis.Scattering.PotentialsKilled3D

/-!
# `C¹` potentials are limits of test potentials (rung 3e-density, part (i))

`potSpace F r` is the `L²_F` closure of the classes of `dsF w` for test fields `w` (`C^∞`, compact
support in the region). This file shows that the class of `dsF v` is in `potSpace F r` for every
`C¹` field `v` with compact support in the region (`dsF_mem_potSpace`). This is the shared smoothing
step of the density argument: the cutoffs at `x → 0` and at `Σ₂` (parts (ii) and (iii)) produce
such fields, and rungs 4f and 5c reuse it.

Main results:
* `memLp_dsF`: for such `v`, `dsF v ∈ L²(μ_r)`.
* `norm_dsF_sub_le`: the pointwise bound
  `‖dsF w − dsF v‖ ≤ 3 (V ‖Dw − Dv‖ + (Φ + 3G) ‖w − v‖)` at a point of the region.
* `moll`, `dist_moll_le`, `dist_fderiv_moll_le`: mollification by a normed bump, and its
  uniform closeness to `v` and `Dv`.
* `dsF_mem_potSpace` (headline): the class of `dsF v` lies in `potSpace F r`.
* `dsF_killed`: so the extended transform of 3e (`potSpace_killed`) kills it.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016))
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff ENNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatKorn3D
open MathlibExt.Analysis.Scattering.ScatKornGlobal3D (exists_Γs_bound integrable_dsF
  continuous_frameD continuousOn_lowerM continuousOn_frob)

namespace MathlibExt.Analysis.Scattering.PotentialsDensity3D

variable (ch : ScatChart)

/-! ### Square integrability -/

/-- A function continuous on the (open) region and vanishing off a compact subset of it is
continuous. -/
theorem continuous_of_continuousOn {E : Type*} [NormedAddCommGroup E] {K : Set E3}
    (hK : IsCompact K) (hKr : K ⊆ ch.region) {g : E3 → E} (hg : ContinuousOn g ch.region)
    (h0 : ∀ z ∉ K, g z = 0) : Continuous g :=
  continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ ch.region
    · exact hg.continuousAt (ch.isOpen_region.mem_nhds hz)
    · have h : ∀ᶠ y in 𝓝 z, g y = 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKr h)] with y hy
        exact h0 y hy
      exact (continuousAt_const (y := (0 : E))).congr (h.mono fun y hy => hy.symm)

theorem continuousOn_dsF (F : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) :
    ContinuousOn (ch.dsF F v) ch.region := by
  have hT : ∀ i j, ContinuousOn (fun z => symD (ch.frameD v z) i j + lowerM ch F v z i j)
      ch.region := fun i j =>
    (((continuous_frameD ch hv i j).add (continuous_frameD ch hv j i)).div_const
      2).continuousOn.add (continuousOn_lowerM ch F hv.continuous i j)
  have hS : ContinuousOn (fun z => toSym6 fun i j => symD (ch.frameD v z) i j +
      lowerM ch F v z i j) ch.region := by
    simp only [toSym6]
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    exact continuousOn_const.mul (hT _ _)
  exact hS.congr fun z hz => dsF_eq ch F hv hz

theorem continuous_dsF (F : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (hvr : tsupport v ⊆ ch.region) : Continuous (ch.dsF F v) :=
  continuous_of_continuousOn ch hvc hvr (continuousOn_dsF ch F hv) fun _ hz =>
    ch.dsF_eq_zero_of_notMem F hz

/-- **`dsF v` is square integrable for `μ_r`.** -/
theorem memLp_dsF (F r : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (hvr : tsupport v ⊆ ch.region) : MemLp (ch.dsF F v) 2 (ch.measureF r) := by
  have hc := continuous_dsF ch F hv hvc hvr
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable, ScatChart.measureF,
    integrable_withDensity_iff_integrable_smul (ch.measurable_dens r)]
  refine (integrable_dsF ch F r hv hvc hvr).congr (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ch.region
  · simp only [ScatChart.dens, indicator_of_mem hz, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (ch.weight_pos r hz).le]
  · have hz' : z ∉ tsupport v := fun h => hz (hvr h)
    simp [ch.dsF_eq_zero_of_notMem F hz']

/-- The `μ_r`-measure of a compact subset of the region is finite. -/
theorem measureF_lt_top (r : ℝ) {K : Set E3} (hK : IsCompact K) (hKr : K ⊆ ch.region) :
    ch.measureF r K < ⊤ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((ch.contDiffOn_weight r).continuousOn.mono hKr)
  rw [ScatChart.measureF, withDensity_apply _ hK.measurableSet]
  calc ∫⁻ z in K, (ch.dens r z : ℝ≥0∞) ≤ ∫⁻ _z in K, ENNReal.ofReal C :=
        setLIntegral_mono measurable_const fun z hz => by
          have h1 := hC z hz
          rw [Real.norm_eq_abs, abs_of_pos (ch.weight_pos r (hKr hz))] at h1
          simp only [ScatChart.dens, indicator_of_mem (hKr hz)]
          exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal h1)
    _ = ENNReal.ofReal C * volume K := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- An `L²(μ_r)` bound for a function bounded by `C` and vanishing off `K`. -/
theorem eLpNorm_le_of_bound (r : ℝ) {K : Set E3} {g : E3 → Sym6}
    (hg : AEStronglyMeasurable g (ch.measureF r)) (h0 : ∀ z ∉ K, g z = 0) {C : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) :
    eLpNorm g 2 (ch.measureF r) ≤ ch.measureF r K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C := by
  rw [← eLpNorm_restrict_eq_of_support_subset hg fun z hz => by
    by_contra h; exact hz (h0 z h)]
  have := eLpNorm_le_of_ae_bound (μ := (ch.measureF r).restrict K) (p := 2)
    hg.restrict (Eventually.of_forall hC)
  rwa [Measure.restrict_apply_univ] at this

/-! ### The pointwise estimate -/

theorem toSym6_sub (A B : Fin 3 → Fin 3 → ℂ) :
    toSym6 A - toSym6 B = toSym6 fun i j => A i j - B i j := by
  ext k; simp [toSym6, mul_sub]

theorem lowerM_sub (F : ℝ) (w v : E3 → Vec3C) (z : E3) (i j : Fin 3) :
    lowerM ch F w z i j - lowerM ch F v z i j = lowerM ch F (fun y => w y - v y) z i j := by
  simp only [lowerM, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem norm_frameD_sub_le {w v : E3 → Vec3C} (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 1 v)
    (z : E3) (i j : Fin 3) :
    ‖ch.frameD w z i j - ch.frameD v z i j‖ ≤ ‖fderiv ℝ w z - fderiv ℝ v z‖ * ‖ch.frame z i‖ := by
  set pj := ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ)
  have hd : ∀ u : E3 → Vec3C, ContDiff ℝ 1 u →
      fderiv ℝ (fun y => u y j) z = pj.comp (fderiv ℝ u z) := fun u hu =>
    (pj.hasFDerivAt.comp z ((hu.differentiable one_ne_zero) z).hasFDerivAt).fderiv
  have e : ch.frameD w z i j - ch.frameD v z i j =
      ((fderiv ℝ w z - fderiv ℝ v z) (ch.frame z i)) j := by
    simp only [ScatChart.frameD, hd w hw, hd v hv, ContinuousLinearMap.comp_apply,
      sub_apply, PiLp.sub_apply]
    rfl
  rw [e]
  exact (PiLp.norm_apply_le _ j).trans (ContinuousLinearMap.le_opNorm _ _)

/-- **The pointwise estimate.** At a point of the region,
`‖dsF w − dsF v‖ ≤ 3 (V ‖Dw − Dv‖ + (Φ + 3G) ‖w − v‖)`, where `V` bounds the frame, `Φ` the
frame derivatives of `F/x` and `G` the symmetrized connection coefficients there. -/
theorem norm_dsF_sub_le (F : ℝ) {w v : E3 → Vec3C} (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 1 v)
    {z : E3} (hz : z ∈ ch.region) {V Φ G : ℝ} (hV : ∀ i, ‖ch.frame z i‖ ≤ V)
    (hφ : ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ k i j, |ch.Γs z k i j| ≤ G) :
    ‖ch.dsF F w z - ch.dsF F v z‖ ≤
      3 * (V * ‖fderiv ℝ w z - fderiv ℝ v z‖ + (Φ + 3 * G) * ‖w z - v z‖) := by
  rw [dsF_eq ch F hw hz, dsF_eq ch F hv hz, toSym6_sub]
  set X : Fin 3 → Fin 3 → ℂ := fun i j => symD (ch.frameD w z) i j + lowerM ch F w z i j -
    (symD (ch.frameD v z) i j + lowerM ch F v z i j)
  set M := V * ‖fderiv ℝ w z - fderiv ℝ v z‖ + (Φ + 3 * G) * ‖w z - v z‖
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  have hD := fun i j => norm_frameD_sub_le ch hw hv z i j
  have hX : ∀ i j, ‖X i j‖ ≤ M := fun i j => by
    have e : X i j = ((ch.frameD w z i j - ch.frameD v z i j) +
        (ch.frameD w z j i - ch.frameD v z j i)) / 2 +
        lowerM ch F (fun y => w y - v y) z i j := by
      simp only [X, symD, ← lowerM_sub]; ring
    rw [e]
    have hL := norm_lowerM_le ch F (fun y => w y - v y) z hφ hG i j
    have h1 := (hD i j).trans (mul_le_mul_of_nonneg_left (hV i) (norm_nonneg _))
    have h2 := (hD j i).trans (mul_le_mul_of_nonneg_left (hV j) (norm_nonneg _))
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    have h3 := norm_add_le (ch.frameD w z i j - ch.frameD v z i j)
      (ch.frameD w z j i - ch.frameD v z j i)
    simp only [M]
    nlinarith [norm_nonneg (fderiv ℝ w z - fderiv ℝ v z)]
  have hsym : ∀ i j, X i j = X j i := fun i j => by
    simp only [X, symD, lowerM_symm ch F w z i j, lowerM_symm ch F v z i j]; ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hX 0 0)
  have hsq : ‖toSym6 X‖ ^ 2 ≤ (3 * M) ^ 2 := by
    rw [norm_toSym6_sq hsym]
    calc frob X ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, M ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hX i j) 2
      _ = (3 * M) ^ 2 := by simp; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-! ### Mollification -/

/-- The mollification `φ̃ ⋆ v` of `v` by the normed bump `φ̃`. -/
def moll (φ : ContDiffBump (0 : E3)) (v : E3 → Vec3C) : E3 → Vec3C :=
  convolution (φ.normed volume) v (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem contDiff_moll (φ : ContDiffBump (0 : E3)) {v : E3 → Vec3C} (hv : Continuous v) :
    ContDiff ℝ ∞ (moll φ v) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hv.locallyIntegrable

theorem tsupport_moll_subset (φ : ContDiffBump (0 : E3)) (v : E3 → Vec3C) :
    tsupport (moll φ v) ⊆ cthickening φ.rOut (tsupport v) := by
  refine closure_minimal ?_ isClosed_cthickening
  refine (support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
  rw [φ.support_normed_eq, ball_add_zero]
  exact (thickening_subset_of_subset _ (subset_tsupport v)).trans
    (thickening_subset_cthickening _ _)

theorem dist_moll_le (φ : ContDiffBump (0 : E3)) {v : E3 → Vec3C} (hv : Continuous v) (z : E3)
    {ε : ℝ} (h : ∀ y ∈ ball z φ.rOut, dist (v y) (v z) ≤ ε) : dist (moll φ v z) (v z) ≤ ε :=
  φ.dist_normed_convolution_le hv.aestronglyMeasurable h

theorem fderiv_moll (φ : ContDiffBump (0 : E3)) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (z : E3) :
    fderiv ℝ (moll φ v) z =
      convolution (φ.normed volume) (fderiv ℝ v) (ContinuousLinearMap.lsmul ℝ ℝ) volume z := by
  rw [show moll φ v = convolution (φ.normed volume) v (ContinuousLinearMap.lsmul ℝ ℝ) volume
    from rfl, (hvc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.integrable_normed.locallyIntegrable hv z).fderiv]
  simp only [convolution_def]
  congr 1

theorem dist_fderiv_moll_le (φ : ContDiffBump (0 : E3)) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (z : E3) {ε : ℝ}
    (h : ∀ y ∈ ball z φ.rOut, dist (fderiv ℝ v y) (fderiv ℝ v z) ≤ ε) :
    dist (fderiv ℝ (moll φ v) z) (fderiv ℝ v z) ≤ ε := by
  rw [fderiv_moll φ hv hvc z]
  exact φ.dist_normed_convolution_le (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable h

/-! ### The density theorem -/

/-- A bump of outer radius `ρ` (inner radius `ρ/2`). -/
def bumpOf {ρ : ℝ} (hρ : 0 < ρ) : ContDiffBump (0 : E3) :=
  ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩

/-- A bound on a function continuous on the region over a compact subset of it, for each of
finitely many indices. -/
theorem exists_bound_fin {K : Set E3} (hK : IsCompact K) (hKr : K ⊆ ch.region) {n : ℕ}
    {f : Fin n → E3 → ℝ} (hf : ∀ i, ContinuousOn (f i) ch.region) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ i, |f i z| ≤ C := by
  have h := fun i => hK.exists_bound_of_continuousOn ((hf i).mono hKr)
  choose C hC using h
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun z hz i => ?_⟩
  have := hC i z hz
  rw [Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)))

/-- **Smooth test fields approximate a `C¹` field.** For `v` `C¹` with compact support in the
region there is a compact `K' ⊆ region` such that for every `ε > 0` a mollification `w` of `v`
is a test field with `tsupport w ⊆ K'`, `‖dsF w − dsF v‖ ≤ ε` and `‖w − v‖ ≤ ε` everywhere.
The second bound is exported for 5b-density, which needs `w → v` and `dsF w → dsF v` together. -/
theorem exists_test_approx (F : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hvr : tsupport v ⊆ ch.region) :
    ∃ K, IsCompact K ∧ K ⊆ ch.region ∧ tsupport v ⊆ K ∧ ∀ ε, 0 < ε → ∃ w : E3 → Vec3C,
      ch.IsTestField w ∧ tsupport w ⊆ K ∧ (∀ z, ‖ch.dsF F w z - ch.dsF F v z‖ ≤ ε) ∧
        ∀ z, ‖w z - v z‖ ≤ ε := by
  obtain ⟨δ0, hδ0, hsub⟩ := hvc.exists_cthickening_subset_open ch.isOpen_region hvr
  set K := cthickening δ0 (tsupport v) with hKdef
  have hK : IsCompact K := hvc.cthickening
  refine ⟨K, hK, hsub, self_subset_cthickening _, fun ε hε => ?_⟩
  -- the constants on `K`
  obtain ⟨V, hV0, hV⟩ := exists_bound_fin ch hK hsub (f := fun i z => ‖ch.frame z i‖)
    fun i => (ch.contDiff_frame i).continuous.norm.continuousOn
  have hd : ContinuousOn (fun z => fderiv ℝ (fun y => F / ch.x y) z) ch.region :=
    (ch.contDiffOn_div_x F).continuousOn_fderiv_of_isOpen ch.isOpen_region (by norm_num)
  obtain ⟨Φ, hΦ0, hΦ⟩ := exists_bound_fin ch hK hsub
    (f := fun i z => fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i))
    fun i => hd.clm_apply (ch.contDiff_frame i).continuous.continuousOn
  obtain ⟨G, hG⟩ := exists_Γs_bound ch hK
  set G' := |G|
  have hG' : ∀ z ∈ K, ∀ k i j, |ch.Γs z k i j| ≤ G' := fun z hz k i j =>
    (hG z hz k i j).trans (le_abs_self _)
  set A := 3 * (V + (Φ + 3 * G')) + 1 with hA
  have hA0 : 0 < A := by positivity
  set η := ε / A with hη
  have hη0 : 0 < η := div_pos hε hA0
  -- uniform continuity of `v` and `Dv`
  obtain ⟨δ1, hδ1, h1⟩ := Metric.uniformContinuous_iff.1
    (hvc.uniformContinuous_of_continuous hv.continuous) η hη0
  obtain ⟨δ2, hδ2, h2⟩ := Metric.uniformContinuous_iff.1
    ((hvc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous (hv.continuous_fderiv one_ne_zero))
      η hη0
  set ρ := min δ0 (min δ1 δ2) with hρdef
  have hρ : 0 < ρ := lt_min hδ0 (lt_min hδ1 hδ2)
  set φ := bumpOf hρ
  set w := moll φ v
  have hws : ContDiff ℝ ∞ w := contDiff_moll φ hv.continuous
  have hw1 : ContDiff ℝ 1 w := hws.of_le (by exact_mod_cast le_top)
  have hwK : tsupport w ⊆ K := (tsupport_moll_subset φ v).trans
    (cthickening_mono (min_le_left _ _) _)
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport _) hwK
  have hηε : η ≤ ε := by
    rw [hη, div_le_iff₀ hA0]; nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (add_nonneg hV0 (add_nonneg hΦ0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (abs_nonneg G)))))
      hε.le]
  refine ⟨w, ⟨hws, hwc, hwK.trans hsub⟩, hwK, fun z => ?_, fun z => ?_⟩
  rotate_left
  · by_cases hz : z ∈ K
    · have e0 := dist_moll_le φ hv.continuous z fun y hy =>
        (h1 (lt_of_lt_of_le (mem_ball.1 hy) ((min_le_right _ _).trans (min_le_left _ _)))).le
      rw [dist_eq_norm] at e0
      exact e0.trans hηε
    · have h0w : z ∉ tsupport w := fun h => hz (hwK h)
      have h0v : z ∉ tsupport v := fun h => hz (self_subset_cthickening _ h)
      rw [image_eq_zero_of_notMem_tsupport h0w, image_eq_zero_of_notMem_tsupport h0v, sub_zero,
        norm_zero]
      exact hε.le
  by_cases hz : z ∈ K
  · have hball0 : ∀ y ∈ ball z φ.rOut, dist (v y) (v z) ≤ η := fun y hy =>
      (h1 (lt_of_lt_of_le (mem_ball.1 hy) ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hball1 : ∀ y ∈ ball z φ.rOut, dist (fderiv ℝ v y) (fderiv ℝ v z) ≤ η := fun y hy =>
      (h2 (lt_of_lt_of_le (mem_ball.1 hy) ((min_le_right _ _).trans (min_le_right _ _)))).le
    have e0 := dist_moll_le φ hv.continuous z hball0
    have e1 := dist_fderiv_moll_le φ hv hvc z hball1
    rw [dist_eq_norm] at e0 e1
    have hb := norm_dsF_sub_le ch F hw1 hv (hsub hz) (fun i => (le_abs_self _).trans (hV z hz i))
      (hΦ z hz) (hG' z hz)
    have hG0 : 0 ≤ G' := abs_nonneg _
    calc ‖ch.dsF F w z - ch.dsF F v z‖ ≤ 3 * (V * ‖fderiv ℝ w z - fderiv ℝ v z‖ +
          (Φ + 3 * G') * ‖w z - v z‖) := hb
      _ ≤ 3 * (V * η + (Φ + 3 * G') * η) := by gcongr
      _ ≤ A * η := by rw [hA]; nlinarith
      _ = ε := by rw [hη]; field_simp
  · have h0w : z ∉ tsupport w := fun h => hz (hwK h)
    have h0v : z ∉ tsupport v := fun h => hz (self_subset_cthickening _ h)
    rw [ch.dsF_eq_zero_of_notMem F h0w, ch.dsF_eq_zero_of_notMem F h0v, sub_zero, norm_zero]
    exact hε.le

/-- **`C¹` potentials are in `potSpace` (3e-density, part (i)).** For `v` `C¹` with compact
support in the region, the `L²_F` class of `dsF v` lies in `potSpace F r`. -/
theorem dsF_mem_potSpace (F r : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hvr : tsupport v ⊆ ch.region) :
    (memLp_dsF ch F r hv hvc hvr).toLp (ch.dsF F v) ∈ ch.potSpace F r := by
  obtain ⟨K, hK, hKr, hvK, happrox⟩ := exists_test_approx ch F hv hvc hvr
  have hμ := measureF_lt_top ch r hK hKr
  set m := ch.measureF r K ^ (2 : ℝ≥0∞).toReal⁻¹ with hmdef
  have hm : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ.ne
  rw [ScatChart.potSpace, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff]
  intro ε hε
  set c := m.toReal + 1 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨w, ⟨hws, hwc, hwr⟩, hwK, hb, -⟩ := happrox (ε / (2 * c)) (by positivity)
  have hw1 : ContDiff ℝ 1 w := hws.of_le (by exact_mod_cast le_top)
  have hmw := memLp_dsF ch F r hw1 hwc hwr
  refine ⟨hmw.toLp _, Submodule.subset_span ⟨w, ⟨hws, hwc, hwr⟩, hmw.coeFn_toLp⟩, ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  have hg : AEStronglyMeasurable (ch.dsF F v - ch.dsF F w) (ch.measureF r) :=
    ((continuous_dsF ch F hv hvc hvr).sub
      (continuous_dsF ch F hw1 hwc hwr)).aestronglyMeasurable
  have h0 : ∀ z ∉ K, (ch.dsF F v - ch.dsF F w) z = 0 := fun z hz => by
    have h0w : z ∉ tsupport w := fun h => hz (hwK h)
    have h0v : z ∉ tsupport v := fun h => hz (hvK h)
    simp [ch.dsF_eq_zero_of_notMem F h0w, ch.dsF_eq_zero_of_notMem F h0v]
  have hC : ∀ z, ‖(ch.dsF F v - ch.dsF F w) z‖ ≤ ε / (2 * c) := fun z => by
    rw [Pi.sub_apply, norm_sub_rev]; exact hb z
  have hle := eLpNorm_le_of_bound ch r hg h0 hC
  have hfin : m * ENNReal.ofReal (ε / (2 * c)) ≠ ⊤ :=
    ENNReal.mul_ne_top hm ENNReal.ofReal_ne_top
  calc (eLpNorm (ch.dsF F v - ch.dsF F w) 2 (ch.measureF r)).toReal
      ≤ (m * ENNReal.ofReal (ε / (2 * c))).toReal := ENNReal.toReal_mono hfin hle
    _ = m.toReal * (ε / (2 * c)) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    _ ≤ c * (ε / (2 * c)) := by gcongr; rw [hc]; linarith
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **The extended transform kills `C¹` potentials.** Under the hypotheses of
`PotentialsKilled3D.potSpace_killed`, `I` vanishes on the class of `dsF v` for every `C¹` field
`v` with compact support in the region. -/
theorem dsF_killed {fam : CurveFamily ch}
    (hg : fam.IsGeodesic) (F r : ℝ)
    (hesc : ∀ K : Set E3, IsCompact K → K ⊆ ch.region → ∀ z lam θ,
      ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ K)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (I : ch.L2F r →L[ℂ] Y)
    (hI : ∀ v, ch.IsTestField v → ∀ f : ch.L2F r,
      (f : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F v →
      (∀ z lam θ, fam.BF F (ch.dsF F v) z lam θ = 0) → I f = 0)
    {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (hvr : tsupport v ⊆ ch.region) :
    I ((memLp_dsF ch F r hv hvc hvr).toLp (ch.dsF F v)) = 0 :=
  PotentialsKilled3D.potSpace_killed fam hg F r hesc I hI (dsF_mem_potSpace ch F r hv hvc hvr)

end MathlibExt.Analysis.Scattering.PotentialsDensity3D
