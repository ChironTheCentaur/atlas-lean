/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OuterSupportMonotonicity3D

/-!
# Two-sided monotonicity test for inclusions of mixed contrast (3D, weak `H¹` DtN)

The conductivity `σ` may lie above `1` on one part of the inclusion and below `1` on another.
For a measurable test set `C` the *two-sided test* asks for a constant `α` with
`|Λ_σ(g) - Λ_1(g)| ≤ α ∫_C |∇u_g|²` for all `C²` boundary data `g`, where `u_g` is the
background (`σ₀ = 1`) lift of `g`.

* `twoSidedTest_passes_of_subset`: the test passes (with `α = max (C_max - 1) (1/c_min - 1)`)
  whenever `σ = 1` a.e. off `C`.
* `twoSidedTest_fails_of_pos`, `twoSidedTest_fails_of_neg`: it fails, for every `α`, as soon as
  there is an open preconnected region `O` reaching outside the closed cube, avoiding `C`, on
  which `σ - 1` has one sign a.e., and in which `σ - 1` is bounded away from `0` (with that sign)
  on a set of positive measure.
* `twoSidedTest_null_of_signed`: hence a passing test set `C` leaves no contrast in any such
  one-signed region: `μ(O ∩ {σ ≠ 1}) = 0`.

## Scope

The opposite-sign part of the inclusion is handled as in the literature: the region `O` is
chosen to avoid it, so that on `O` the integrand of the monotonicity inequality has one sign, and
only the energy off `O` has to be small (localized potentials). Garde and Staboulis (2017,
Def. 2.5) assume that every neighbourhood of a boundary point of the outer support contains a ball
meeting the boundary on which only one sign occurs; deriving `out(D) ⊆ C` from that assumption is
not done here.

## Attribution

Monotonicity for indefinite inclusions: Harrach, Seo and Ullrich; Garde and Staboulis (2017,
arXiv 1705.07372, Thm 2.7). The two-sided `T_C`-form of the test and all proofs are our own.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.IndefiniteOuterSupport3D

open MeasureTheory Filter Topology Real Matrix Set Metric
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D
open MathlibExt.Analysis.Scattering.OuterSupportMonotonicity3D

/-- **The two-sided monotonicity test** for the set `C` with constant `α`:
`|Λ_σ(g) - Λ_1(g)| ≤ α ∫_C |∇u_g|²` for every `C²` datum `g` (`u_g` = background lift). -/
def TwoSidedTestPasses {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {σ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 fun _ => 1))
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ)) (C : Set R3) (α : ℝ) : Prop :=
  ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
    |weakAnisoDtNPairingMeas hL hc_min hEσ (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL g (hg.of_le (by norm_num))) -
      weakAnisoDtNPairingMeas hL hc_min hE₁ (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL g (hg.of_le (by norm_num)))| ≤
    α * regionEnergy L C (weakAnisoDirichletLiftMeas hL hc_min hE₁
      (embH1 L hL g (hg.of_le (by norm_num))))

/-! ## 1. Energies of indicator combinations -/

lemma integrable_ind_gradDot {L : ℝ} (hL : 0 < L) {S : Set R3} (hS : MeasurableSet S)
    (u : H1Box3 L) : Integrable (fun x => indWeight S x * gradDot u u x) (μBox3 L) :=
  integrable_weight_gradDot hL (measurable_indWeight hS).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [abs_of_nonneg (indWeight_nonneg S x)]; exact indWeight_le_one S x) u u

/-- `∫ (a χ_M - b χ_N) |∇u|² = a E_M(u) - b E_N(u)`. -/
lemma integral_ind_comb {L : ℝ} (hL : 0 < L) {M N : Set R3} (hM : MeasurableSet M)
    (hN : MeasurableSet N) (a b : ℝ) (u : H1Box3 L) :
    ∫ x, (a * indWeight M x - b * indWeight N x) * gradDot u u x ∂(μBox3 L) =
      a * regionEnergy L M u - b * regionEnergy L N u := by
  rw [regionEnergy_eq, regionEnergy_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_ind_gradDot hL hM u).const_mul a)
      ((integrable_ind_gradDot hL hN u).const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

lemma integrable_ind_comb {L : ℝ} (hL : 0 < L) {M N : Set R3} (hM : MeasurableSet M)
    (hN : MeasurableSet N) (a b : ℝ) (u : H1Box3 L) :
    Integrable (fun x => (a * indWeight M x - b * indWeight N x) * gradDot u u x) (μBox3 L) := by
  have h := ((integrable_ind_gradDot hL hM u).const_mul a).sub
    ((integrable_ind_gradDot hL hN u).const_mul b)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]; ring

/-- Upper inequality: `Λ_σ - Λ_1 ≤ ∫ (σ - 1) |∇u|²`. -/
lemma dtn_sub_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {σ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 fun _ => 1))
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ)) (w : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc_min hEσ w w - weakAnisoDtNPairingMeas hL hc_min hE₁ w w ≤
      ∫ x, (σ x - 1) * gradDot (weakAnisoDirichletLiftMeas hL hc_min hE₁ w)
        (weakAnisoDirichletLiftMeas hL hc_min hE₁ w) x ∂(μBox3 L) := by
  have h := weakAnisoDtNPairingMeas_sub_le_bilin hL hc_min hE₁ hEσ w
  rwa [isoMat3_sub_one, h1AnisoBilin_isoMat3] at h

/-- Lower inequality: `∫ (1 - 1/σ) |∇u|² ≤ Λ_σ - Λ_1`. -/
lemma dtn_sub_ge {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) (hc : c_min ≤ 1)
    (hC : 1 ≤ C_max) {σ : R3 → ℝ} (hσm : AEStronglyMeasurable σ (μBox3 L))
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 fun _ => 1))
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ)) (w : H1Box3 L) :
    ∫ x, (1 - 1 / σ x) * gradDot (weakAnisoDirichletLiftMeas hL hc_min hE₁ w)
        (weakAnisoDirichletLiftMeas hL hc_min hE₁ w) x ∂(μBox3 L) ≤
      weakAnisoDtNPairingMeas hL hc_min hEσ w w - weakAnisoDtNPairingMeas hL hc_min hE₁ w w := by
  have h := weakAnisoDtNPairingMeas_iso_sub_ge hL hc_min aestronglyMeasurable_const hσm
    (Eventually.of_forall fun _ => ⟨hc, hC⟩) hσb hE₁ hEσ w
  simpa only [one_pow] using h

/-! ## 2. The test passes when the contrast lies in `C` -/

/-- **The two-sided test passes on a set containing the contrast**, with
`α = max (C_max - 1) (1/c_min - 1)`. -/
theorem twoSidedTest_passes_of_subset {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hc : c_min ≤ 1) (hC : 1 ≤ C_max) {σ : R3 → ℝ} (hσm : AEStronglyMeasurable σ (μBox3 L))
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {C : Set R3} (hCm : MeasurableSet C) (hoff : ∀ᵐ x ∂(μBox3 L), x ∉ C → σ x = 1) :
    TwoSidedTestPasses hL hc_min (isMeasurableAnisoElliptic_one hc hC) hEσ C
      (max (C_max - 1) (1 / c_min - 1)) := by
  intro g hg
  set hE₁ := isMeasurableAnisoElliptic_one (L := L) hc hC
  set w := embH1 L hL g (hg.of_le (by norm_num))
  set u := weakAnisoDirichletLiftMeas hL hc_min hE₁ w
  set α := max (C_max - 1) (1 / c_min - 1)
  have hα1 : C_max - 1 ≤ α := le_max_left _ _
  have hα2 : 1 / c_min - 1 ≤ α := le_max_right _ _
  have hEC := integral_ind_comb hL hCm hCm α 0 u
  simp only [zero_mul, sub_zero] at hEC
  have hint0 := integrable_ind_comb hL hCm hCm α 0 u
  simp only [zero_mul, sub_zero] at hint0
  have hσ1m : AEStronglyMeasurable (fun x => σ x - 1) (μBox3 L) :=
    hσm.sub aestronglyMeasurable_const
  have hinvm : AEStronglyMeasurable (fun x => 1 - 1 / σ x) (μBox3 L) :=
    (aemeasurable_const.sub (aemeasurable_const.div hσm.aemeasurable)).aestronglyMeasurable
  rw [abs_le]
  constructor
  · -- lower side
    have hlow := dtn_sub_ge hL hc_min hc hC hσm hσb hE₁ hEσ w
    have hmono : ∫ x, (-α * indWeight C x) * gradDot u u x ∂(μBox3 L) ≤
        ∫ x, (1 - 1 / σ x) * gradDot u u x ∂(μBox3 L) := by
      refine integral_mono_ae (hint0.neg.congr (Eventually.of_forall fun x => by
          simp only [Pi.neg_apply]; ring))
        (integrable_weight_gradDot (K := 1 / c_min + 1) hL hinvm (hσb.mono fun x hx => ?_) u u) ?_
      · have hσp : 0 < σ x := hc_min.trans_le hx.1
        have h1 : 1 / σ x ≤ 1 / c_min := one_div_le_one_div_of_le hc_min hx.1
        have h2 : 0 < 1 / σ x := by positivity
        rw [abs_le]; constructor <;> linarith
      · filter_upwards [hσb, hoff] with x hb hf
        have hg0 := gradDot_self_nonneg u x
        refine mul_le_mul_of_nonneg_right ?_ hg0
        by_cases hx : x ∈ C
        · have h1 : 1 / σ x ≤ 1 / c_min := one_div_le_one_div_of_le hc_min hb.1
          simp only [indWeight, Set.indicator_of_mem hx]
          linarith
        · simp only [indWeight, Set.indicator_of_notMem hx, hf hx]; norm_num
    have hneg : ∫ x, (-α * indWeight C x) * gradDot u u x ∂(μBox3 L) =
        -(α * regionEnergy L C u) := by
      rw [← hEC, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    linarith
  · -- upper side
    have hup := dtn_sub_le hL hc_min hE₁ hEσ w
    have hmono : ∫ x, (σ x - 1) * gradDot u u x ∂(μBox3 L) ≤
        ∫ x, (α * indWeight C x) * gradDot u u x ∂(μBox3 L) := by
      refine integral_mono_ae
        (integrable_weight_gradDot (K := C_max + 1) hL hσ1m (hσb.mono fun x hx =>
          abs_le.mpr ⟨by linarith [hx.1, hc_min], by linarith [hx.2]⟩) u u) hint0 ?_
      filter_upwards [hσb, hoff] with x hb hf
      refine mul_le_mul_of_nonneg_right ?_ (gradDot_self_nonneg u x)
      by_cases hx : x ∈ C
      · simp only [indWeight, Set.indicator_of_mem hx]; linarith [hb.2]
      · simp only [indWeight, Set.indicator_of_notMem hx, hf hx]; norm_num
    linarith

/-! ## 3. The test fails on a one-signed outer region -/

/-- Monotonicity of the region energy in the set. -/
lemma regionEnergy_mono_set {L : ℝ} (hL : 0 < L) {S T : Set R3} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : S ⊆ T) (u : H1Box3 L) :
    regionEnergy L S u ≤ regionEnergy L T u := by
  rw [regionEnergy_eq, regionEnergy_eq]
  refine integral_mono_ae (integrable_ind_gradDot hL hS u) (integrable_ind_gradDot hL hT u)
    (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right ?_ (gradDot_self_nonneg u x))
  by_cases hx : x ∈ S
  · simp [indWeight, Set.indicator_of_mem hx, Set.indicator_of_mem (hST hx)]
  · simp only [indWeight, Set.indicator_of_notMem hx]; exact indWeight_nonneg T x

/-- Common final step: an energy inequality `a E_M ≤ K E_N` (`a > 0`) contradicts localized
potentials with energy `→ ∞` in `M` and `→ 0` in `N`. -/
lemma false_of_localized {L a K : ℝ} (ha : 0 < a) {M N : Set R3} (u : ℕ → H1Box3 L)
    (hM : Tendsto (fun n => regionEnergy L M (u n)) atTop atTop)
    (hN : Tendsto (fun n => regionEnergy L N (u n)) atTop (𝓝 0))
    (hineq : ∀ n, a * regionEnergy L M (u n) ≤ K * regionEnergy L N (u n)) : False := by
  have hKN : Tendsto (fun n => K * regionEnergy L N (u n)) atTop (𝓝 0) := by
    simpa using hN.const_mul K
  have h1 := hKN.eventually (gt_mem_nhds (show (0 : ℝ) < a by linarith))
  have h2 := hM.eventually (eventually_gt_atTop 1)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  nlinarith [hineq n]

/-- **The test fails on a region where `σ ≥ 1`.** `O` open, preconnected, reaching outside the
closed cube and avoiding `C`; `σ ≥ 1` a.e. on `O`; `{σ ≥ 1 + δ}` has positive measure in a ball
`B(x₀, r)` with `B̄(x₀, 3r) ⊆ O ∩ Q_L°`. Then the two-sided test fails for every `α`. -/
theorem twoSidedTest_fails_of_pos {L c_min C_max α δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hc : c_min ≤ 1) (hC : 1 ≤ C_max) (hδ : 0 < δ) {σ : R3 → ℝ} (hσm : Measurable σ)
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {C : Set R3} (hCm : MeasurableSet C)
    {O : Set R3} (hO : IsOpen O) (hOc : IsPreconnected O) (hOout : (O \ closedBox3 L).Nonempty)
    (hCO : ∀ x ∈ C, x ∉ O) (hsign : ∀ᵐ x ∂(μBox3 L), x ∈ O → 1 ≤ σ x)
    {x₀ : R3} {r : ℝ} (hr : 0 < r) (hball : closedBall x₀ (3 * r) ⊆ O ∩ openBox3 L)
    (hpos : 0 < μBox3 L ({x | 1 + δ ≤ σ x} ∩ ball x₀ r)) :
    ¬ TwoSidedTestPasses hL hc_min (isMeasurableAnisoElliptic_one hc hC) hEσ C α := by
  intro htest
  set hE₁ := isMeasurableAnisoElliptic_one (L := L) hc hC
  set M : Set R3 := {x | 1 + δ ≤ σ x}
  have hMm : MeasurableSet M := measurableSet_le measurable_const hσm
  set N : Set R3 := Oᶜ
  have hNm : MeasurableSet N := hO.measurableSet.compl
  obtain ⟨g, hg, hMlim, hNlim⟩ := localized_potentials_outer_3D_H1 hL hc_min hc hC hO hOc hOout
    hr hball hMm hpos hNm (fun x hx => hx)
  set K : ℝ := 1 / c_min - 1
  have hK0 : 0 ≤ K := by
    have : 1 ≤ 1 / c_min := by rw [le_div_iff₀ hc_min]; linarith
    linarith
  set a : ℝ := δ / (1 + δ)
  have ha : 0 < a := div_pos hδ (by linarith)
  refine false_of_localized ha _ hMlim hNlim (K := K + max α 0) fun n => ?_
  set w := embH1 L hL (g n) ((hg n).of_le (by norm_num))
  set u := weakAnisoDirichletLiftMeas hL hc_min hE₁ w
  have hlow := dtn_sub_ge hL hc_min hc hC hσm.aestronglyMeasurable hσb hE₁ hEσ w
  have hinvm : AEStronglyMeasurable (fun x => 1 - 1 / σ x) (μBox3 L) :=
    (measurable_const.sub (measurable_const.div hσm)).aestronglyMeasurable
  have hmono : ∫ x, (a * indWeight M x - K * indWeight N x) * gradDot u u x ∂(μBox3 L) ≤
      ∫ x, (1 - 1 / σ x) * gradDot u u x ∂(μBox3 L) := by
    refine integral_mono_ae (integrable_ind_comb hL hMm hNm a K u)
      (integrable_weight_gradDot (K := 1 / c_min + 1) hL hinvm (hσb.mono fun x hx => ?_) u u) ?_
    · have h1 : 1 / σ x ≤ 1 / c_min := one_div_le_one_div_of_le hc_min hx.1
      have h2 : 0 < 1 / σ x := by have := hc_min.trans_le hx.1; positivity
      rw [abs_le]; constructor <;> linarith
    · filter_upwards [hσb, hsign] with x hb hs
      refine mul_le_mul_of_nonneg_right ?_ (gradDot_self_nonneg u x)
      have hσp : 0 < σ x := hc_min.trans_le hb.1
      have hNle : 0 ≤ K * indWeight N x := mul_nonneg hK0 (indWeight_nonneg N x)
      by_cases hxM : x ∈ M
      · have hxM' : 1 + δ ≤ σ x := hxM
        have : a ≤ 1 - 1 / σ x := by
          rw [show a = 1 - 1 / (1 + δ) by
            simp only [a]; field_simp; ring]
          have := one_div_le_one_div_of_le (by linarith) hxM'
          linarith
        have hMi : indWeight M x = 1 := by simp [indWeight, hxM]
        rw [hMi]
        linarith
      · have hMi : indWeight M x = 0 := by simp [indWeight, hxM]
        rw [hMi]
        by_cases hxO : x ∈ O
        · have h1 := hs hxO
          have : 0 ≤ 1 - 1 / σ x := by
            rw [sub_nonneg, div_le_one hσp]; exact h1
          linarith
        · have hNi : indWeight N x = 1 := by simp [indWeight, N, hxO]
          rw [hNi]
          have h1 : 1 / σ x ≤ 1 / c_min := one_div_le_one_div_of_le hc_min hb.1
          simp only [K]; linarith
  rw [integral_ind_comb hL hMm hNm] at hmono
  have htn := htest (g n) (hg n)
  have hCN : regionEnergy L C u ≤ regionEnergy L N u :=
    regionEnergy_mono_set hL hCm hNm (fun x hx => hCO x hx) u
  have hup := (abs_le.mp htn).2
  have hEC0 := regionEnergy_nonneg L C u
  have h1 : α * regionEnergy L C u ≤ max α 0 * regionEnergy L C u :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hEC0
  have h2 : max α 0 * regionEnergy L C u ≤ max α 0 * regionEnergy L N u :=
    mul_le_mul_of_nonneg_left hCN (le_max_right _ _)
  linarith

/-- **The test fails on a region where `σ ≤ 1`.** As `twoSidedTest_fails_of_pos`, with `σ ≤ 1`
a.e. on `O` and `{σ ≤ 1 - δ}` of positive measure in the ball. -/
theorem twoSidedTest_fails_of_neg {L c_min C_max α δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hc : c_min ≤ 1) (hC : 1 ≤ C_max) (hδ : 0 < δ) {σ : R3 → ℝ} (hσm : Measurable σ)
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {C : Set R3} (hCm : MeasurableSet C)
    {O : Set R3} (hO : IsOpen O) (hOc : IsPreconnected O) (hOout : (O \ closedBox3 L).Nonempty)
    (hCO : ∀ x ∈ C, x ∉ O) (hsign : ∀ᵐ x ∂(μBox3 L), x ∈ O → σ x ≤ 1)
    {x₀ : R3} {r : ℝ} (hr : 0 < r) (hball : closedBall x₀ (3 * r) ⊆ O ∩ openBox3 L)
    (hpos : 0 < μBox3 L ({x | σ x ≤ 1 - δ} ∩ ball x₀ r)) :
    ¬ TwoSidedTestPasses hL hc_min (isMeasurableAnisoElliptic_one hc hC) hEσ C α := by
  intro htest
  set hE₁ := isMeasurableAnisoElliptic_one (L := L) hc hC
  set M : Set R3 := {x | σ x ≤ 1 - δ}
  have hMm : MeasurableSet M := measurableSet_le hσm measurable_const
  set N : Set R3 := Oᶜ
  have hNm : MeasurableSet N := hO.measurableSet.compl
  obtain ⟨g, hg, hMlim, hNlim⟩ := localized_potentials_outer_3D_H1 hL hc_min hc hC hO hOc hOout
    hr hball hMm hpos hNm (fun x hx => hx)
  set K : ℝ := C_max - 1
  have hK0 : 0 ≤ K := by simp only [K]; linarith
  refine false_of_localized hδ _ hMlim hNlim (K := K + max α 0) fun n => ?_
  set w := embH1 L hL (g n) ((hg n).of_le (by norm_num))
  set u := weakAnisoDirichletLiftMeas hL hc_min hE₁ w
  have hup := dtn_sub_le hL hc_min hE₁ hEσ w
  have hσ1m : AEStronglyMeasurable (fun x => σ x - 1) (μBox3 L) :=
    (hσm.sub measurable_const).aestronglyMeasurable
  have hmono : ∫ x, (σ x - 1) * gradDot u u x ∂(μBox3 L) ≤
      ∫ x, ((-δ) * indWeight M x - (-K) * indWeight N x) * gradDot u u x ∂(μBox3 L) := by
    refine integral_mono_ae
      (integrable_weight_gradDot (K := C_max + 1) hL hσ1m (hσb.mono fun x hx =>
        abs_le.mpr ⟨by linarith [hx.1, hc_min], by linarith [hx.2]⟩) u u)
      (integrable_ind_comb hL hMm hNm (-δ) (-K) u) ?_
    filter_upwards [hσb, hsign] with x hb hs
    refine mul_le_mul_of_nonneg_right ?_ (gradDot_self_nonneg u x)
    have hNle : 0 ≤ K * indWeight N x := mul_nonneg hK0 (indWeight_nonneg N x)
    by_cases hxM : x ∈ M
    · have hxM' : σ x ≤ 1 - δ := hxM
      have hMi : indWeight M x = 1 := by simp [indWeight, hxM]
      rw [hMi]
      linarith
    · have hMi : indWeight M x = 0 := by simp [indWeight, hxM]
      rw [hMi]
      by_cases hxO : x ∈ O
      · have h1 := hs hxO
        linarith
      · have hNi : indWeight N x = 1 := by simp [indWeight, N, hxO]
        rw [hNi]
        simp only [K]; linarith [hb.2]
  rw [integral_ind_comb hL hMm hNm] at hmono
  have htn := htest (g n) (hg n)
  have hCN : regionEnergy L C u ≤ regionEnergy L N u :=
    regionEnergy_mono_set hL hCm hNm (fun x hx => hCO x hx) u
  have hlow := (abs_le.mp htn).1
  have hEC0 := regionEnergy_nonneg L C u
  have h1 : -(max α 0 * regionEnergy L C u) ≤ -(α * regionEnergy L C u) :=
    neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) hEC0)
  have h2 : max α 0 * regionEnergy L C u ≤ max α 0 * regionEnergy L N u :=
    mul_le_mul_of_nonneg_left hCN (le_max_right _ _)
  linarith

/-! ## 4. A passing set leaves no contrast in a one-signed outer region -/

/-- A set that is null in every ball `B(x₀, r)` with `B̄(x₀, 3r) ⊆ O ∩ Q_L°` is null in `O`. -/
lemma null_inter_of_local {L : ℝ} (hL : 0 < L) {M O : Set R3} (hO : IsOpen O)
    (hloc : ∀ (x₀ : R3) (r : ℝ), 0 < r → closedBall x₀ (3 * r) ⊆ O ∩ openBox3 L →
      μBox3 L (M ∩ ball x₀ r) = 0) :
    μBox3 L (M ∩ O) = 0 := by
  set S : Set R3 := O ∩ openBox3 L with hS
  have hSo : IsOpen S := hO.inter (isOpen_openBox3 L)
  obtain ⟨Dn, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense R3
  set I : Set (R3 × ℚ) := {p | p.1 ∈ Dn ∧ 0 < (p.2 : ℝ) ∧ closedBall p.1 (3 * p.2) ⊆ S}
  have hIc : I.Countable := by
    refine (hDc.prod (Set.countable_univ (α := ℚ))).mono ?_
    intro p hp
    exact ⟨hp.1, Set.mem_univ _⟩
  have hcover : M ∩ S ⊆ ⋃ p ∈ I, M ∩ ball p.1 (p.2 : ℝ) := by
    rintro y ⟨hyM, hyS⟩
    obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.mp hSo y hyS
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 5 by positivity)
    obtain ⟨d, hdD, hdy⟩ := hDd.exists_dist_lt y hq0
    refine mem_biUnion (x := (d, q)) ⟨hdD, hq0, fun z hz => hεS ?_⟩ ⟨hyM, ?_⟩
    · rw [mem_ball]
      have := dist_triangle z d y
      have hz' : dist z d ≤ 3 * (q : ℝ) := mem_closedBall.mp hz
      have := dist_comm d y
      linarith
    · exact mem_ball.mpr hdy
  have hnull : μBox3 L (⋃ p ∈ I, M ∩ ball p.1 (p.2 : ℝ)) = 0 :=
    (measure_biUnion_null_iff hIc).mpr fun p hp => hloc p.1 p.2 hp.2.1 hp.2.2
  have hbd : μBox3 L (openBox3 L)ᶜ = 0 := by
    have h := ae_μBox3_mem_openBox3 hL
    rwa [ae_iff] at h
  refine measure_mono_null (fun x hx => ?_)
    (measure_union_null (measure_mono_null hcover hnull) hbd)
  by_cases hxo : x ∈ openBox3 L
  · exact Or.inl ⟨hx.1, hx.2, hxo⟩
  · exact Or.inr hxo

/-- **A passing two-sided test leaves no contrast in a one-signed outer region.** If the test
passes for `C` (any `α`), then for every open preconnected `O` reaching outside the closed cube,
avoiding `C`, on which `σ ≥ 1` a.e. or `σ ≤ 1` a.e., the contrast `{σ ≠ 1}` is null in `O`. -/
theorem twoSidedTest_null_of_signed {L c_min C_max α : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hc : c_min ≤ 1) (hC : 1 ≤ C_max) {σ : R3 → ℝ} (hσm : Measurable σ)
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {C : Set R3} (hCm : MeasurableSet C)
    (htest : TwoSidedTestPasses hL hc_min (isMeasurableAnisoElliptic_one hc hC) hEσ C α)
    {O : Set R3} (hO : IsOpen O) (hOc : IsPreconnected O) (hOout : (O \ closedBox3 L).Nonempty)
    (hCO : ∀ x ∈ C, x ∉ O)
    (hsign : (∀ᵐ x ∂(μBox3 L), x ∈ O → 1 ≤ σ x) ∨ (∀ᵐ x ∂(μBox3 L), x ∈ O → σ x ≤ 1)) :
    μBox3 L ({x | σ x ≠ 1} ∩ O) = 0 := by
  rcases hsign with hs | hs
  · have hlt : μBox3 L ({x | σ x < 1} ∩ O) = 0 :=
      measure_mono_null (fun x hx => show ¬(x ∈ O → 1 ≤ σ x) from
        fun h => (not_le.mpr hx.1) (h hx.2)) (ae_iff.mp hs)
    have hgt : ∀ k : ℕ, μBox3 L ({x | 1 + 1 / ((k : ℝ) + 1) ≤ σ x} ∩ O) = 0 := fun k =>
      null_inter_of_local hL hO fun x₀ r hr hball => by
        by_contra hne
        exact twoSidedTest_fails_of_pos hL hc_min hc hC (by positivity) hσm hσb hEσ hCm hO hOc
          hOout hCO hs hr hball (pos_iff_ne_zero.mpr hne) htest
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hlt (measure_iUnion_null hgt))
    rcases lt_or_gt_of_ne hx.1 with h | h
    · exact Or.inl ⟨h, hx.2⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact Or.inr (mem_iUnion.mpr ⟨k, by
        refine ⟨?_, hx.2⟩
        change 1 + 1 / ((k : ℝ) + 1) ≤ σ x
        linarith⟩)
  · have hgt : μBox3 L ({x | 1 < σ x} ∩ O) = 0 :=
      measure_mono_null (fun x hx => show ¬(x ∈ O → σ x ≤ 1) from
        fun h => (not_le.mpr hx.1) (h hx.2)) (ae_iff.mp hs)
    have hlt : ∀ k : ℕ, μBox3 L ({x | σ x ≤ 1 - 1 / ((k : ℝ) + 1)} ∩ O) = 0 := fun k =>
      null_inter_of_local hL hO fun x₀ r hr hball => by
        by_contra hne
        exact twoSidedTest_fails_of_neg hL hc_min hc hC (by positivity) hσm hσb hEσ hCm hO hOc
          hOout hCO hs hr hball (pos_iff_ne_zero.mpr hne) htest
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hgt (measure_iUnion_null hlt))
    rcases lt_or_gt_of_ne hx.1 with h | h
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact Or.inr (mem_iUnion.mpr ⟨k, by
        refine ⟨?_, hx.2⟩
        change σ x ≤ 1 - 1 / ((k : ℝ) + 1)
        linarith⟩)
    · exact Or.inl ⟨h, hx.2⟩

end MathlibExt.Analysis.Scattering.IndefiniteOuterSupport3D
