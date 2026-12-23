/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalizedPotentials3D
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Monotonicity-based inclusion detection on the 3D cube

Shape reconstruction from the weak `H¹(Q_L)` Dirichlet-to-Neumann (DtN) form, by the monotonicity
method of Tamburrino and Rubinacci (2002) and Harrach and Ullrich (2013), for an isotropic
conductivity `σ` that is only bounded and measurable ("rough contrast").

The data is the quadratic DtN form `g ↦ ⟨Λ_σ g, g⟩` on `C²` boundary data. For a measurable test
set `B` and a contrast level `α > 0`, the **monotonicity test** asks whether
`⟨Λ_{1 + α χ_B} g, g⟩ ≤ ⟨Λ_σ g, g⟩` for all such `g` (`MonotonicityTestPasses`). It uses only the
data and the known background `1`.

## Main results

* `monotonicity_test_passes_of_subset`: if `σ ≥ 1` a.e. and `σ ≥ 1 + α` a.e. on `B`, the test
  passes. In particular every `B` inside an inclusion of contrast `≥ α` passes.
* `monotonicity_test_fails_of_halfspace`: if `σ = 1` a.e. on the half-space `{⟪ξ, x⟫ > a}` and
  `B` has positive measure in `{⟪ξ, x⟫ > b}` for some `b > a`, the test fails for every `α > 0`.
  The proof combines the two-sided monotonicity inequality with localized potentials
  (`LocalizedPotentials3D`): their energy in `B` tends to `∞` and in `{⟪ξ, x⟫ ≤ a}` to `0`.
* `monotonicity_test_null_outside_halfspace`: a passing `B` is a.e. inside every closed half-space
  outside which `σ = 1` a.e.
* `monotonicity_shape_convex_3D_H1`: for a nonempty convex inclusion `D` (`σ = 1` a.e. off `D`,
  `σ ≥ 1` a.e., `σ ≥ 1 + c` a.e. on `D`) and `0 < α ≤ c`, every measurable `B ⊆ D` passes and every
  passing `B` lies a.e. in `closure D`. So the test recovers a convex inclusion exactly, up to
  null sets and its boundary.
* `monotonicity_ball_witness`: for the ball inclusion `B(0, L/8)` with contrast `c > 0`, all
  hypotheses hold, the test passes for the inclusion itself and fails for a ball outside it.

## Attribution and scope

The test and the "passes inside" direction are those of Harrach and Ullrich (2013, Theorem 4.1
and its proof). Their converse holds for test sets outside the *outer support* of the contrast,
proved with localized potentials built from unique continuation. Here the localized potentials are
explicit exponential harmonic functions, so the converse is proved for test sets that leave a
contrast-free half-space: the test detects the **convex hull** of the inclusion. For convex
inclusions this is exact recovery. Non-convex inclusions (outer support) are not covered. The
conductivity is isotropic, bounded and measurable, with no smoothness or piecewise structure,
and `σ ≥ 1` (the definite case); the indefinite case is not covered.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D

/-! ## Section 1: The monotonicity test -/

/-- Test conductivity `1 + α χ_B`. -/
noncomputable def testCond (α : ℝ) (B : Set R3) : R3 → ℝ := fun x => 1 + α * indWeight B x

theorem isMeasurableAnisoElliptic_testCond {L c_min C_max α : ℝ} {B : Set R3}
    (hB : MeasurableSet B) (hc : c_min ≤ 1) (hα : 0 ≤ α) (hC : 1 + α ≤ C_max) :
    IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (testCond α B)) := by
  refine isMeasurableAnisoElliptic_isoMat3
    ((measurable_const.add (measurable_const.mul (measurable_indWeight hB))).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have h0 := indWeight_nonneg B x
  have h1 := indWeight_le_one B x
  unfold testCond
  constructor <;> nlinarith

/-- **The monotonicity test** `Λ_{1 + α χ_B} ≤ Λ_σ`, as quadratic forms on `C²` boundary data. -/
def MonotonicityTestPasses {L c_min C_max α : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {B : Set R3} {σ : R3 → ℝ}
    (hEB : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (testCond α B)))
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ)) : Prop :=
  ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
    weakAnisoDtNPairingMeas hL hc_min hEB (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL g (hg.of_le (by norm_num))) ≤
      weakAnisoDtNPairingMeas hL hc_min hEσ (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL g (hg.of_le (by norm_num)))

/-- **The test passes inside the inclusion.** If `σ ≥ 1` a.e. and `σ ≥ 1 + α` a.e. on `B`, then
`⟨Λ_{1 + α χ_B} g, g⟩ ≤ ⟨Λ_σ g, g⟩` for every `g ∈ H¹(Q_L)`. -/
theorem monotonicity_test_passes_of_subset {L c_min C_max α : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {B : Set R3} {σ : R3 → ℝ}
    (hEB : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (testCond α B)))
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    (hσ1 : ∀ᵐ x ∂(μBox3 L), 1 ≤ σ x) (hσB : ∀ᵐ x ∂(μBox3 L), x ∈ B → 1 + α ≤ σ x) :
    (∀ g : H1Box3 L, weakAnisoDtNPairingMeas hL hc_min hEB g g ≤
      weakAnisoDtNPairingMeas hL hc_min hEσ g g) ∧ MonotonicityTestPasses hL hc_min hEB hEσ := by
  have hall : ∀ g : H1Box3 L, weakAnisoDtNPairingMeas hL hc_min hEB g g ≤
      weakAnisoDtNPairingMeas hL hc_min hEσ g g := by
    refine weakAnisoDtNPairingMeas_mono hL hc_min hEB hEσ ?_
    filter_upwards [hσ1, hσB] with x h1 hB v
    rw [show isoMat3 (testCond α B) x = testCond α B x • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      from rfl, show isoMat3 σ x = σ x • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
      dotProduct_smul_one_mulVec', dotProduct_smul_one_mulVec']
    have hnn : 0 ≤ ∑ i : Fin 3, v i * v i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hnn
    unfold testCond indWeight
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, mul_one]; exact hB hx
    · simp only [Set.indicator_of_notMem hx, mul_zero, add_zero]; exact h1
  exact ⟨hall, fun g _ => hall _⟩

/-! ## Section 2: The test fails outside a contrast-free half-space -/

lemma isoMat3_sub_one (σ : R3 → ℝ) :
    (fun x => isoMat3 σ x - isoMat3 (fun _ => (1 : ℝ)) x) = isoMat3 (fun x => σ x - 1) := by
  funext x
  simp only [isoMat3, sub_smul]

/-- **The test fails outside a contrast-free half-space.** Let `ξ ≠ 0`, `a < b`, `σ = 1` a.e. on
`{⟪ξ, x⟫ > a}`, and let `B` be measurable with positive measure in `{⟪ξ, x⟫ > b}`. Then for every
`α > 0` the monotonicity test fails. -/
theorem monotonicity_test_fails_of_halfspace {L c_min C_max α a b : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hc : c_min ≤ 1) (hC : 1 ≤ C_max) (hα : 0 < α)
    {B : Set R3} {σ : R3 → ℝ} (hBm : MeasurableSet B)
    (hσm : AEStronglyMeasurable σ (μBox3 L)) (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEB : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (testCond α B)))
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {ξ : R3} (hξ : ξ ≠ 0) (hab : a < b)
    (hfree : ∀ᵐ x ∂(μBox3 L), a < ⟪ξ, x⟫ → σ x = 1)
    (hBpos : 0 < μBox3 L (B ∩ {x | b < ⟪ξ, x⟫})) :
    ¬ MonotonicityTestPasses hL hc_min hEB hEσ := by
  intro htest
  set N : Set R3 := {x | ⟪ξ, x⟫ ≤ a} with hN
  obtain ⟨g, hg, hΔ, hM, hNlim⟩ :=
    localized_potentials_halfspace_3D_H1 hL hξ hab hBm hBpos (subset_refl N)
  have hE1 : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 fun _ => 1) :=
    isMeasurableAnisoElliptic_one hc hC
  have hTm : AEStronglyMeasurable (testCond α B) (μBox3 L) :=
    (measurable_const.add (measurable_const.mul (measurable_indWeight hBm))).aestronglyMeasurable
  have hTb : ∀ᵐ x ∂(μBox3 L), c_min ≤ testCond α B x ∧ testCond α B x ≤ C_max := by
    have h := hEB.2
    filter_upwards [h] with x hx
    have hd := hx.2 (Pi.single 0 1)
    rw [show isoMat3 (testCond α B) x = testCond α B x • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      from rfl, dotProduct_smul_one_mulVec'] at hd
    simp only [Fin.isValue, Fin.sum_univ_three, Pi.single_eq_same, one_pow, ne_eq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, OfNat.ofNat_ne_zero, zero_pow, add_zero, Fin.reduceEq,
      mul_one, mul_zero] at hd
    exact ⟨hd.1, hd.2⟩
  set K : ℝ := (C_max - 1) * (1 + α) / α with hK
  -- For every `n`: `E_B(n) ≤ K E_N(n)`.
  have hineq : ∀ n, regionEnergy L B (embH1 L hL (g n) ((hg n).of_le (by norm_num))) ≤
      K * regionEnergy L N (embH1 L hL (g n) ((hg n).of_le (by norm_num))) := by
    intro n
    set u := embH1 L hL (g n) ((hg n).of_le (by norm_num)) with hu
    have hlift : weakAnisoDirichletLiftMeas hL hc_min hE1 u = u :=
      weakAnisoDirichletLiftMeas_one_of_harmonic hL hc_min hc hC hE1 (hg n) (hΔ n)
    -- lower bound for the test conductivity
    have hlow := weakAnisoDtNPairingMeas_iso_sub_ge hL hc_min aestronglyMeasurable_const hTm
      (Eventually.of_forall fun _ => ⟨hc, hC⟩) hTb hE1 hEB u
    rw [hlift] at hlow
    have hw : ∀ x, ((1 : ℝ) - 1 ^ 2 / testCond α B x) = α / (1 + α) * indWeight B x := by
      intro x
      unfold testCond indWeight
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx, mul_one]
        have : (1 : ℝ) + α ≠ 0 := by linarith
        field_simp; ring
      · simp [Set.indicator_of_notMem hx]
    simp_rw [hw] at hlow
    have hEBu : ∫ x, α / (1 + α) * indWeight B x * gradDot u u x ∂(μBox3 L) =
        α / (1 + α) * regionEnergy L B u := by
      rw [regionEnergy_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    rw [hEBu] at hlow
    -- upper bound for `σ`
    have hup := weakAnisoDtNPairingMeas_sub_le_bilin hL hc_min hE1 hEσ u
    rw [hlift, isoMat3_sub_one, h1AnisoBilin_isoMat3] at hup
    have hσ1m : AEStronglyMeasurable (fun x => σ x - 1) (μBox3 L) :=
      hσm.sub aestronglyMeasurable_const
    have hσ1K : ∀ᵐ x ∂(μBox3 L), |σ x - 1| ≤ C_max + 1 := hσb.mono fun x hx =>
      abs_le.mpr ⟨by linarith [hx.1, hc_min], by linarith [hx.2]⟩
    have hbound : ∫ x, (σ x - 1) * gradDot u u x ∂(μBox3 L) ≤
        (C_max - 1) * regionEnergy L N u := by
      rw [regionEnergy_eq, ← integral_const_mul]
      refine integral_mono_ae (integrable_weight_gradDot hL hσ1m hσ1K u u)
        ((integrable_weight_gradDot hL (measurable_indWeight
          (measurableSet_le (contDiff_inner_left ξ).continuous.measurable
            measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [abs_of_nonneg (indWeight_nonneg N x)]; exact indWeight_le_one N x) u u).const_mul
          (C_max - 1)) ?_
      filter_upwards [hσb, hfree] with x hb hf
      have hg0 := gradDot_self_nonneg u x
      by_cases hx : a < ⟪ξ, x⟫
      · have hxN : indWeight N x = 0 := by
          simp [indWeight, hN, not_le.mpr hx]
        rw [hf hx, hxN]; simp
      · have hxN : indWeight N x = 1 := by
          simp [indWeight, hN, not_lt.mp hx]
        rw [hxN, one_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [hb.2]) hg0
    have htest_n := htest (g n) (hg n)
    have hEB0 := regionEnergy_nonneg L B u
    have hαpos : 0 < α / (1 + α) := div_pos hα (by linarith)
    have hchain : α / (1 + α) * regionEnergy L B u ≤ (C_max - 1) * regionEnergy L N u := by
      linarith
    rw [hK]
    have hkey : regionEnergy L B u ≤ (C_max - 1) * regionEnergy L N u / (α / (1 + α)) := by
      rw [le_div_iff₀ hαpos]; linarith
    calc regionEnergy L B u ≤ (C_max - 1) * regionEnergy L N u / (α / (1 + α)) := hkey
      _ = (C_max - 1) * (1 + α) / α * regionEnergy L N u := by
        field_simp
  -- contradiction with the localized potentials
  have hKN : Tendsto (fun n => K * regionEnergy L N
      (embH1 L hL (g n) ((hg n).of_le (by norm_num)))) atTop (𝓝 0) := by
    simpa using hNlim.const_mul K
  have h1 := hKN.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have h2 := hM.eventually (eventually_gt_atTop 1)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  linarith [hineq n]

/-- A passing test set is a.e. inside every closed half-space outside which `σ = 1` a.e. -/
theorem monotonicity_test_null_outside_halfspace {L c_min C_max α a : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hc : c_min ≤ 1) (hC : 1 ≤ C_max) (hα : 0 < α)
    {B : Set R3} {σ : R3 → ℝ} (hBm : MeasurableSet B)
    (hσm : AEStronglyMeasurable σ (μBox3 L)) (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEB : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (testCond α B)))
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {ξ : R3} (hξ : ξ ≠ 0) (hfree : ∀ᵐ x ∂(μBox3 L), a < ⟪ξ, x⟫ → σ x = 1)
    (htest : MonotonicityTestPasses hL hc_min hEB hEσ) :
    μBox3 L (B ∩ {x | a < ⟪ξ, x⟫}) = 0 := by
  have hcover : B ∩ {x | a < ⟪ξ, x⟫} = ⋃ k : ℕ, B ∩ {x | a + 1 / ((k : ℝ) + 1) < ⟪ξ, x⟫} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hxB, hx⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨k, hxB, by linarith⟩
    · rintro ⟨k, hxB, hx⟩
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨hxB, by linarith⟩
  rw [hcover, measure_iUnion_null_iff]
  intro k
  by_contra hne
  have hpos : 0 < μBox3 L (B ∩ {x | a + 1 / ((k : ℝ) + 1) < ⟪ξ, x⟫}) := pos_iff_ne_zero.mpr hne
  have hab : a < a + 1 / ((k : ℝ) + 1) := by
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  exact monotonicity_test_fails_of_halfspace hL hc_min hc hC hα hBm hσm hσb hEB hEσ hξ hab
    hfree hpos htest

/-! ## Section 3: Exact recovery of convex inclusions -/

/-- **Monotonicity shape reconstruction for convex inclusions (3D, rough contrast).** Let `D` be
a nonempty convex set and `σ` a measurable isotropic conductivity with values in
`[c_min, C_max]`, `σ ≥ 1` a.e., `σ ≥ 1 + c` a.e. on `D` and `σ = 1` a.e. off `D`. Let
`0 < α ≤ c`. Then for every measurable test set `B` (with `1 + α ≤ C_max`):
1. if `B ⊆ D` the monotonicity test passes;
2. if the monotonicity test passes, `B ⊆ closure D` up to a null set. -/
theorem monotonicity_shape_convex_3D_H1 {L c_min C_max α c : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hcm : c_min ≤ 1) (hα : 0 < α) (hαc : α ≤ c) (hαC : 1 + α ≤ C_max)
    {D : Set R3} (hDc : Convex ℝ D) (hDne : D.Nonempty)
    {σ : R3 → ℝ} (hσm : AEStronglyMeasurable σ (μBox3 L))
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hσ1 : ∀ᵐ x ∂(μBox3 L), 1 ≤ σ x) (hσD : ∀ᵐ x ∂(μBox3 L), x ∈ D → 1 + c ≤ σ x)
    (hσoff : ∀ᵐ x ∂(μBox3 L), x ∉ D → σ x = 1)
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {B : Set R3} (hBm : MeasurableSet B) :
    (B ⊆ D → MonotonicityTestPasses hL hc_min
        (isMeasurableAnisoElliptic_testCond hBm hcm hα.le hαC) hEσ) ∧
      (MonotonicityTestPasses hL hc_min
        (isMeasurableAnisoElliptic_testCond hBm hcm hα.le hαC) hEσ →
        μBox3 L (B \ closure D) = 0) := by
  have hC : 1 ≤ C_max := by linarith
  refine ⟨fun hBD => ?_, fun htest => ?_⟩
  · refine (monotonicity_test_passes_of_subset hL hc_min _ hEσ hσ1 ?_).2
    filter_upwards [hσD] with x hx hxB
    linarith [hx (hBD hxB)]
  · -- separate each point outside `closure D` by an open half-space free of contrast
    have hsep : ∀ y : ↥(closure D)ᶜ, ∃ ξ : R3, ∃ u : ℝ, ξ ≠ 0 ∧ (∀ z ∈ closure D, ⟪ξ, z⟫ < u) ∧
        u < ⟪ξ, (y : R3)⟫ := by
      intro y
      obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hDc.closure isClosed_closure
        y.2
      refine ⟨(InnerProductSpace.toDual ℝ R3).symm f, u, ?_, ?_, ?_⟩
      · intro h0
        obtain ⟨z, hz⟩ := hDne
        have h1 := hf z (subset_closure hz)
        have hfz : f = 0 := by
          have := congrArg (InnerProductSpace.toDual ℝ R3) h0
          simpa using this
        have h2 := hu
        simp [hfz] at h1 h2
        linarith
      · intro z hz; rw [InnerProductSpace.toDual_symm_apply]; exact hf z hz
      · rw [InnerProductSpace.toDual_symm_apply]; exact hu
    choose ξ u hξ hD hy using hsep
    set U : ↥(closure D)ᶜ → Set R3 := fun y => {x | u y < ⟪ξ y, x⟫} with hU
    have hUo : ∀ y, IsOpen (U y) := fun y =>
      isOpen_lt continuous_const (contDiff_inner_left (ξ y)).continuous
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
    have hnull : ∀ y, μBox3 L (B ∩ U y) = 0 := by
      intro y
      refine monotonicity_test_null_outside_halfspace hL hc_min hcm hC hα hBm hσm hσb _ hEσ
        (hξ y) ?_ htest
      filter_upwards [hσoff] with x hx hux
      refine hx fun hxD => ?_
      have := hD y x (subset_closure hxD)
      exact absurd hux (not_lt.mpr this.le)
    have hsub : B \ closure D ⊆ ⋃ y ∈ T, B ∩ U y := by
      intro x ⟨hxB, hxD⟩
      have hx : x ∈ ⋃ y, U y := Set.mem_iUnion.mpr ⟨⟨x, hxD⟩, hy ⟨x, hxD⟩⟩
      rw [← hTU] at hx
      obtain ⟨y, hyT, hxy⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨y, hyT, hxB, hxy⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hTc).mpr fun y _ => hnull y)

/-! ## Section 4: A concrete witness -/

lemma inner_single_zero_le_norm (x : R3) : ⟪EuclideanSpace.single 0 1, x⟫ ≤ ‖x‖ := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0)

/-- **Witness.** For `L > 0` and `c > 0`, the ball inclusion `D = B(0, L/8)` with
`σ = 1 + c χ_D` satisfies every hypothesis of `monotonicity_shape_convex_3D_H1` with
`c_min = 1`, `C_max = 1 + c`, `α = c`. The test passes for `B = D` and fails for the ball
`B(y, L/16)`, `y = (L/4) e₀`, which lies inside `Q_L` and outside `closure D`. -/
theorem monotonicity_ball_witness {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    ∃ hEσ : IsMeasurableAnisoElliptic L 1 (1 + c)
        (isoMat3 (testCond c (Metric.ball (0 : R3) (L / 8)))),
      MonotonicityTestPasses hL one_pos
        (isMeasurableAnisoElliptic_testCond
          (measurableSet_ball (x := (0 : R3)) (ε := L / 8)) le_rfl hc.le le_rfl) hEσ ∧
      ¬ MonotonicityTestPasses hL one_pos
        (isMeasurableAnisoElliptic_testCond
          (measurableSet_ball (x := EuclideanSpace.single (0 : Fin 3) (L / 4)) (ε := L / 16))
          le_rfl hc.le le_rfl) hEσ := by
  set D : Set R3 := Metric.ball (0 : R3) (L / 8) with hD
  set y : R3 := EuclideanSpace.single (0 : Fin 3) (L / 4) with hy
  set B' : Set R3 := Metric.ball y (L / 16) with hB'
  have hDm : MeasurableSet D := measurableSet_ball
  have hEσ : IsMeasurableAnisoElliptic L 1 (1 + c) (isoMat3 (testCond c D)) :=
    isMeasurableAnisoElliptic_testCond hDm le_rfl hc.le le_rfl
  have hσm : AEStronglyMeasurable (testCond c D) (μBox3 L) :=
    (measurable_const.add (measurable_const.mul (measurable_indWeight hDm))).aestronglyMeasurable
  have hσb : ∀ x, 1 ≤ testCond c D x ∧ testCond c D x ≤ 1 + c := fun x => by
    have h0 := indWeight_nonneg D x
    have h1 := indWeight_le_one D x
    unfold testCond; constructor <;> nlinarith
  refine ⟨hEσ, ?_, ?_⟩
  · refine (monotonicity_test_passes_of_subset hL one_pos _ hEσ
      (Eventually.of_forall fun x => (hσb x).1) (Eventually.of_forall fun x hx => ?_)).2
    rw [testCond, indWeight, Set.indicator_of_mem (show x ∈ D from hx), mul_one]
  · have hξ : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3) ≠ 0 := by
      intro h
      have := congrArg (fun v : R3 => v 0) h
      simp at this
    refine monotonicity_test_fails_of_halfspace (a := L / 8) (b := 3 * L / 16) hL one_pos
      le_rfl (by linarith) hc measurableSet_ball hσm (Eventually.of_forall hσb) _ hEσ hξ
      (by linarith) (Eventually.of_forall fun x hx => ?_) ?_
    · have hxD : x ∉ D := by
        rw [hD, Metric.mem_ball, dist_zero_right, not_lt]
        linarith [inner_single_zero_le_norm x]
      simp [testCond, indWeight, hxD]
    · have hy0 : y 0 = L / 4 := by simp [hy]
      have hyn : ‖y‖ = L / 4 := by
        rw [hy, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hsub : B' ⊆ B' ∩ {x | 3 * L / 16 < ⟪EuclideanSpace.single 0 1, x⟫} ∩
          boxSetND b3 L := by
        intro x hx
        have hxy : ‖x - y‖ < L / 16 := by rwa [hB', Metric.mem_ball, dist_eq_norm] at hx
        have h0 : |x 0 - L / 4| < L / 16 := by
          have := PiLp.norm_apply_le (x - y) 0
          rw [Real.norm_eq_abs] at this
          have hsub0 : (x - y) 0 = x 0 - L / 4 := by simp [hy0]
          rw [hsub0] at this
          linarith
        refine ⟨⟨hx, ?_⟩, ?_⟩
        · rw [Set.mem_ofPred_eq, EuclideanSpace.inner_single_left, map_one, one_mul]
          linarith [(abs_lt.mp h0).1]
        · refine closedBall_subset_boxSetND (R := 5 * L / 16) (by linarith) b3 ?_
          rw [Metric.mem_closedBall, dist_zero_right]
          have := norm_le_norm_add_norm_sub' x y
          linarith [norm_sub_rev x y]
      have hmeas : MeasurableSet (B' ∩ {x | 3 * L / 16 < ⟪EuclideanSpace.single 0 1, x⟫}) :=
        measurableSet_ball.inter
          (measurableSet_lt measurable_const (contDiff_inner_left _).continuous.measurable)
      rw [Measure.restrict_apply hmeas]
      exact lt_of_lt_of_le (Metric.measure_ball_pos volume y (by linarith))
        (measure_mono hsub)

end MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D
