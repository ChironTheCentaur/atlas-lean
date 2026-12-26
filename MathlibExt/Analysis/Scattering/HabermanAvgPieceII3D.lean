/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1Full3D
public import MathlibExt.Analysis.Scattering.HabermanAvgQavgRot3D
public import MathlibExt.Analysis.Scattering.HabermanAvgTauBox3D

/-!
# Unbounded magnetic stability: pieces `II` and `IV` of Haberman's Lemma aq, averaged

Haberman, arXiv 1512.01580, Lemma aq, pieces `II`, `IV` (`magnetic-paper.tex` l.753-776).

First step (this part): the **support shift**. Multiplying by an amplitude cut `β` with Fourier
support in `‖η‖ ≤ r` moves Fourier supports by at most `r`, so against `w = 𝓕⁻ W` with `W`
supported on `S` one may cut `𝓕 f` to any set `T ⊇ S + closedBall 0 r`:
`tri (𝓕⁻ G) β w = tri (𝓕⁻ (T.indicator G)) β w` (`tri_fourierInv_indicator_eq`).
This is Haberman's identity `Q_μ(a_{≤μ} q_λ) = Q_μ(a_{≤μ} Q_{≪μ} q_λ)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D

open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `𝓕(conj β · 𝓕⁻ W)(ξ) = ∫ W(ζ) conj(𝓕 β (ζ - ξ))` (Fubini; `β`, `W` integrable). -/
theorem fourier_conj_mul_fourierInv {β W : R3 → ℂ} (hβ : Integrable β) (hW : Integrable W)
    (ξ : R3) :
    𝓕 (fun x => conj (β x) * 𝓕⁻ W x) ξ = ∫ ζ, W ζ * conj (𝓕 β (ζ - ξ)) := by
  set G : R3 → R3 → ℂ := fun x ζ => phase (inner ℝ x (ζ - ξ)) * (conj (β x) * W ζ)
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    have h0 : Integrable (fun q : R3 × R3 => conj (β q.1) * W q.2) (volume.prod volume) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hβ).mul_prod hW
    refine h0.bdd_mul (c := 1) ?_ ?_
    · exact (continuous_phase.comp (by fun_prop :
        Continuous fun q : R3 × R3 => inner ℝ q.1 (q.2 - ξ))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun q => (norm_phase _).le
  have h1 : ∀ x, phase (-inner ℝ x ξ) * (conj (β x) * 𝓕⁻ W x) = ∫ ζ, G x ζ := by
    intro x
    rw [fourierInv_eq_phase, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [G]
    rw [inner_sub_right, sub_eq_add_neg, phase_add, real_inner_comm ζ x]
    ring
  have h2 : ∀ ζ, ∫ x, G x ζ = W ζ * conj (𝓕 β (ζ - ξ)) := by
    intro ζ
    rw [fourier_eq_phase, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [G, map_mul, conj_phase, neg_neg]
    ring
  rw [fourier_eq_phase]
  calc ∫ x, phase (-inner ℝ x ξ) * (conj (β x) * 𝓕⁻ W x) = ∫ x, ∫ ζ, G x ζ :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ ζ, ∫ x, G x ζ := integral_integral_swap hG
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall h2)

/-- The product vanishes on the Fourier side off `T ⊇ S + closedBall 0 r`. -/
theorem fourier_conj_mul_fourierInv_eq_zero {β W : R3 → ℂ} (hβ : Integrable β)
    (hW : Integrable W) {r : ℝ} (hβr : ∀ η, r < ‖η‖ → 𝓕 β η = 0) {S T : Set R3}
    (hWS : ∀ ζ, ζ ∉ S → W ζ = 0) (hT : ∀ ζ ∈ S, ∀ ξ, ‖ζ - ξ‖ ≤ r → ξ ∈ T) {ξ : R3}
    (hξ : ξ ∉ T) :
    𝓕 (fun x => conj (β x) * 𝓕⁻ W x) ξ = 0 := by
  rw [fourier_conj_mul_fourierInv hβ hW]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ S
  · have : r < ‖ζ - ξ‖ := lt_of_not_ge fun h => hξ (hT ζ hζ ξ h)
    simp [hβr _ this]
  · simp [hWS ζ hζ]

/-- **Support shift**: if `𝓕 (conj β · w)` vanishes off `T`, the `q`-side may be cut to `T`. -/
theorem tri_fourierInv_indicator_eq {G β w : R3 → ℂ} (hG : Integrable G)
    (hh : Integrable fun x => conj (β x) * w x) {T : Set R3} (hTm : MeasurableSet T)
    (hT : ∀ ξ, ξ ∉ T → 𝓕 (fun x => conj (β x) * w x) ξ = 0) :
    tri (𝓕⁻ G) β w = tri (𝓕⁻ (T.indicator G)) β w := by
  have key : ∀ H : R3 → ℂ, Integrable H →
      tri (𝓕⁻ H) β w = conj (∫ ξ, 𝓕 (fun x => conj (β x) * w x) ξ * conj (H ξ)) := by
    intro H hH
    rw [← integral_mul_conj_fourierInv hh hH, ← integral_conj, tri]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [key G hG, key _ (hG.indicator hTm)]
  congr 2
  funext ξ
  by_cases hξ : ξ ∈ T
  · simp [hξ]
  · simp [hT ξ hξ]

/-! ### The shift for an amplitude cut `b_{≤c}` against a modulation cut of `v` -/

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

/-- The low-modulation set `{ξ : m(2πξ) ≤ ν}`. -/
def lowSet (τ : ℝ) (F : HabFrame) (ν : ℝ) : Set R3 := {ξ | habMod τ F (freq ξ) ≤ ν}

theorem measurableSet_lowSet (τ : ℝ) (F : HabFrame) (ν : ℝ) : MeasurableSet (lowSet τ F ν) :=
  (isClosed_le (HabermanAveragedBourgain3D.continuous_habMod τ F) continuous_const).measurableSet

theorem habMod_freq_le_of_dist {τ : ℝ} {F : HabFrame} {ζ ξ : R3} {m r : ℝ}
    (hζ : habMod τ F (freq ζ) ≤ m) (h : ‖ζ - ξ‖ ≤ r) :
    habMod τ F (freq ξ) ≤ m + 2 * Real.pi * r := by
  have h1 := abs_habMod_sub_le τ F (freq ξ) (freq ζ)
  have h2 : ‖freq ξ - freq ζ‖ = 2 * Real.pi * ‖ζ - ξ‖ := by
    rw [freq, freq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos,
      norm_sub_rev]
  have h3 : 2 * Real.pi * ‖ζ - ξ‖ ≤ 2 * Real.pi * r :=
    mul_le_mul_of_nonneg_left h Real.two_pi_pos.le
  have := (abs_le.1 h1).2
  linarith

/-- `𝓕 (b_{≤c})` vanishes for `‖η‖ > 2c`. -/
theorem fourier_lpLow_eq_zero {c : ℝ} (hc : 0 < c) {b : R3 → ℂ} (hb : Integrable b) {η : R3}
    (hη : 2 * c < ‖η‖) : 𝓕 (lpLow c b) η = 0 := by
  rw [fourier_lpLow hc hb]
  have : 2 ≤ ‖c⁻¹ • η‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), ← div_eq_inv_mul,
      le_div_iff₀ hc]
    linarith
  simp [bumpF_eq_zero this]

/-- **Shift for `II`**: against `w = vCut S v` with `S` of modulation `≤ m`, the amplitude
`b_{≤c}` lets one cut the `q`-side to modulation `≤ m + 4πc`. -/
theorem tri_lpLow_vCut_shift {τ : ℝ} {F : HabFrame} {G b : R3 → ℂ} (hG : Integrable G)
    (hb : Integrable b) {c : ℝ} (hc : 0 < c) {S : Set R3} (hS : MeasurableSet S) {m : ℝ}
    (hSm : ∀ ζ ∈ S, habMod τ F (freq ζ) ≤ m) (v : 𝓢(R3, ℂ)) :
    tri (𝓕⁻ G) (lpLow c b) (vCut S v) =
      tri (𝓕⁻ ((lowSet τ F (m + 4 * Real.pi * c)).indicator G)) (lpLow c b) (vCut S v) := by
  have hβ : Integrable (lpLow c b) := integrable_lpLow hc hb
  have hW : Integrable (S.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) := (𝓕 v).integrable.indicator hS
  have hh : Integrable fun x => conj (lpLow c b x) * vCut S v x :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hβ).mul_of_top_left
      (memLp_top_vCut hS v)
  refine tri_fourierInv_indicator_eq hG hh (measurableSet_lowSet τ F _) fun ξ hξ => ?_
  refine fourier_conj_mul_fourierInv_eq_zero hβ hW (r := 2 * c)
    (fun η hη => fourier_lpLow_eq_zero hc hb hη) (S := S) (fun ζ hζ => by simp [hζ])
    (fun ζ hζ ξ h => ?_) hξ
  have := habMod_freq_le_of_dist (hSm ζ hζ) h
  simp only [lowSet, mem_ofPred_eq]
  linarith

/-- `𝓕 (b_{(c₁, c₂]})` vanishes for `‖η‖ > 2 max c₁ c₂`. -/
theorem fourier_bBand_eq_zero {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) {b : R3 → ℂ}
    (hb : Integrable b) {η : R3} (hη : 2 * max c1 c2 < ‖η‖) : 𝓕 (bBand c1 c2 b) η = 0 := by
  have e : 𝓕 (bBand c1 c2 b) η = 𝓕 (lpLow c2 b) η - 𝓕 (lpLow c1 b) η := by
    rw [bBand, show (lpLow c2 b - lpLow c1 b) = fun x => lpLow c2 b x - lpLow c1 b x from rfl,
      fourier_eq_phase, fourier_eq_phase, fourier_eq_phase, ← integral_sub]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only; ring
    · exact (integrable_lpLow h2 hb).bdd_mul (c := 1)
        (continuous_phase.comp (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => (norm_phase _).le)
    · exact (integrable_lpLow h1 hb).bdd_mul (c := 1)
        (continuous_phase.comp (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => (norm_phase _).le)
  rw [e, fourier_lpLow_eq_zero h2 hb (lt_of_le_of_lt (by linarith [le_max_right c1 c2]) hη),
    fourier_lpLow_eq_zero h1 hb (lt_of_le_of_lt (by linarith [le_max_left c1 c2]) hη), sub_zero]

/-- **Shift for `IV`**: the amplitude `b_{(c₁, c₂]}` lets one cut the `q`-side to modulation
`≤ m + 4π max c₁ c₂`. -/
theorem tri_bBand_vCut_shift {τ : ℝ} {F : HabFrame} {G b : R3 → ℂ} (hG : Integrable G)
    (hb : Integrable b) {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) {S : Set R3}
    (hS : MeasurableSet S) {m : ℝ} (hSm : ∀ ζ ∈ S, habMod τ F (freq ζ) ≤ m) (v : 𝓢(R3, ℂ)) :
    tri (𝓕⁻ G) (bBand c1 c2 b) (vCut S v) =
      tri (𝓕⁻ ((lowSet τ F (m + 4 * Real.pi * max c1 c2)).indicator G)) (bBand c1 c2 b)
        (vCut S v) := by
  have hβ : Integrable (bBand c1 c2 b) := (integrable_lpLow h2 hb).sub (integrable_lpLow h1 hb)
  have hW : Integrable (S.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) := (𝓕 v).integrable.indicator hS
  have hh : Integrable fun x => conj (bBand c1 c2 b x) * vCut S v x :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hβ).mul_of_top_left
      (memLp_top_vCut hS v)
  refine tri_fourierInv_indicator_eq hG hh (measurableSet_lowSet τ F _) fun ξ hξ => ?_
  refine fourier_conj_mul_fourierInv_eq_zero hβ hW (r := 2 * max c1 c2)
    (fun η hη => fourier_bBand_eq_zero h1 h2 hb hη) (S := S) (fun ζ hζ => by simp [hζ])
    (fun ζ hζ ξ h => ?_) hξ
  have := habMod_freq_le_of_dist (hSm ζ hζ) h
  simp only [lowSet, mem_ofPred_eq]
  linarith

/-! ### Per frame and averaged sizes of the cut `q`-side -/

/-- `L²·L∞·L²` bound for `tri`. -/
theorem tri_le_two_top_two {f β w : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (hβ : AEStronglyMeasurable β volume) (hw : AEStronglyMeasurable w volume) :
    ‖tri f β w‖ₑ ≤ eLpNorm f 2 volume * eLpNorm β ⊤ volume * eLpNorm w 2 volume := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hb : ∀ᵐ x ∂volume, ‖β x‖ₑ ≤ eLpNorm β ⊤ volume := by
    rw [eLpNorm_exponent_top]
    all_goals first | exact ae_le_eLpNormEssSup (f := β) | exact hβ
  calc ∫⁻ x, ‖f x * β x * conj (w x)‖ₑ ≤ ∫⁻ x, eLpNorm β ⊤ volume * (‖f x‖ₑ * ‖w x‖ₑ) := by
        refine lintegral_mono_ae (hb.mono fun x hx => ?_)
        rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj]
        calc ‖f x‖ₑ * ‖β x‖ₑ * ‖w x‖ₑ = ‖β x‖ₑ * (‖f x‖ₑ * ‖w x‖ₑ) := by ring
          _ ≤ _ := mul_le_mul_left hx _
    _ = eLpNorm β ⊤ volume * ∫⁻ x, ‖f x‖ₑ * ‖w x‖ₑ :=
        lintegral_const_mul'' _ (hf.eNorm.mul hw.eNorm)
    _ ≤ eLpNorm β ⊤ volume * (eLpNorm f 2 volume * eLpNorm w 2 volume) := by
        gcongr
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (p := 2) (q := 2)
          Real.HolderConjugate.two_two hf.eNorm hw.eNorm
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
        · convert h using 3 <;> norm_num
        · exact hw
        · exact hf
    _ = _ := by ring

/-- **Rotation-averaged size of the cut `q`-side** (Haberman's (qavg) at `p = 2`, `λ ≪ τ`):
`∫_U ‖𝓕⁻(1_{m_U ≤ ν} G)‖₂² ≤ 32 (ν/λ)² ‖G‖₂²` for `G` on `λ/2 ≤ |2πξ| ≤ τ/4`. -/
theorem lintegral_rot_cut_sq_le (F : HabFrame) {τ ν lam : ℝ} (hτ : 0 < τ) (hν0 : 0 ≤ ν)
    (hντ : ν ≤ τ) (hlam : 0 < lam) {G : R3 → ℂ} (hG1 : Integrable G) (hG2 : MemLp G 2)
    (hGm : Measurable G) (hsupp : ∀ ξ, G ξ ≠ 0 → lam / 2 ≤ ‖freq ξ‖ ∧ ‖freq ξ‖ ≤ τ / 4) :
    ∫⁻ U, eLpNorm (𝓕⁻ ((lowSet τ (F.map (rotU U)) ν).indicator G)) 2 volume ^ 2 ∂rotRho ≤
      ENNReal.ofReal (32 * (ν / lam) ^ 2) * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
  refine le_trans (le_of_eq ?_) (lintegral_rot_lowMod_le F hτ hν0 hντ hlam hGm hsupp)
  refine lintegral_congr fun U => ?_
  have hm := measurableSet_lowSet τ (F.map (rotU U)) ν
  rw [eLpNorm_fourierInv_two_sq (hG1.indicator hm) (hG2.indicator hm.nullMeasurableSet)]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ lowSet τ (F.map (rotU U)) ν
  · have hξ' : ξ ∈ {ξ | habMod τ (F.map (rotU U)) (freq ξ) ≤ ν} := hξ
    simp [indicator_of_mem hξ, indicator_of_mem hξ']
  · have hξ' : ξ ∉ {ξ | habMod τ (F.map (rotU U)) (freq ξ) ≤ ν} := hξ
    simp [indicator_of_notMem hξ, indicator_of_notMem hξ']

/-! ### `L²` size of the ladder pieces from `L¹` and `L³` -/

open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D

/-- Young in `L¹`: `‖mcut m N A‖₁ ≤ ‖𝓕⁻ m‖₁ ‖A‖₁`. -/
theorem eLpNorm_mcut_one_le {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ}
    (hA : Integrable A) (hAm : Measurable A) :
    eLpNorm (mcut m N A) 1 volume ≤ eLpNorm (𝓕⁻ (m : R3 → ℂ)) 1 volume * eLpNorm A 1 volume := by
  have hk : Continuous (𝓕⁻ (m : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ m : 𝓢(R3, ℂ)).continuous
  have e : mcut m N A = fun x => ∫ t, kerDil N (𝓕⁻ (m : R3 → ℂ)) t * A (x - t) := by
    funext x; rw [mcut, fourierInv_mul_fourier_eq_conv hN m.integrable hA]
  have hkd : Continuous (kerDil N (𝓕⁻ (m : R3 → ℂ))) :=
    continuous_const.mul (hk.comp (continuous_const_smul _))
  rw [e]
  refine (eLpNorm_convolution_le le_rfl ENNReal.one_ne_top hkd.measurable hAm).trans ?_
  have h1 := eLpNorm_kerDil (p := 1) one_pos hN hk
  rw [ENNReal.ofReal_one, show (3 : ℝ) - 3 / 1 = 0 by norm_num, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul] at h1
  rw [h1]

/-- `‖f‖₂ ≤ ‖f‖₁^{1/4} ‖f‖₃^{3/4}` (Cauchy–Schwarz on `|f|^{1/2} |f|^{3/2}`). -/
theorem eLpNorm_two_le_one_three {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume ≤ eLpNorm f 1 volume ^ (1 / 4 : ℝ) * eLpNorm f 3 volume ^ (3 / 4 : ℝ) := by
  have hm : AEMeasurable (fun x => ‖f x‖ₑ) volume := hf.eNorm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (p := 2) (q := 2) Real.HolderConjugate.two_two
    (hm.pow_const (1 / 2 : ℝ)) (hm.pow_const (3 / 2 : ℝ))
  have e1 : ∀ x, ‖f x‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ (1 / 2 : ℝ) * ‖f x‖ₑ ^ (3 / 2 : ℝ) := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have e2 : ∀ x, (‖f x‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ‖f x‖ₑ ^ (1 : ℝ) := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ x, (‖f x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = ‖f x‖ₑ ^ (3 : ℝ) := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, e2, e3] at h
  set I1 := ∫⁻ x, ‖f x‖ₑ ^ (1 : ℝ)
  set I3 := ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ)
  have hI2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≤ I1 ^ (1 / 2 : ℝ) * I3 ^ (1 / 2 : ℝ) := by
    simp only [e1]; exact h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_one]
  calc (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (I1 ^ (1 / 2 : ℝ) * I3 ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
    _ = (I1 ^ (1 / 1 : ℝ)) ^ (1 / 4 : ℝ) * (I3 ^ (1 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D (slobNorm)

/-- On the unit ball, `‖g‖₁ ≤ |B₁|^{2/3} ‖g‖₃`. -/
theorem eLpNorm_one_le_three_ball {ρ : ℝ} (hρ : ρ ≤ 1) {g : R3 → ℂ}
    (hg : AEStronglyMeasurable g volume) (hs : Function.support g ⊆ Metric.closedBall 0 ρ) :
    eLpNorm g 1 volume ≤
      eLpNorm g 3 volume * volume (Metric.closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) := by
  set B := Metric.closedBall (0 : R3) ρ
  have h1 := eLpNorm_restrict_eq_of_support_subset (p := 1) hg hs
  have h3 := eLpNorm_restrict_eq_of_support_subset (p := 3) hg hs
  rw [← h1, ← h3]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 3)
    hg.restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  have e : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal = 2 / 3 := by norm_num
  rw [e]
  gcongr
  exact Metric.closedBall_subset_closedBall hρ

/-- `cQ` bounds `‖𝓕⁻ (qm k)‖₁` for every `k`. -/
def cQ : ℝ≥0∞ :=
  eLpNorm (𝓕⁻ (lpBump : R3 → ℂ)) 1 volume + eLpNorm (𝓕⁻ (dBump : R3 → ℂ)) 1 volume

theorem eLpNorm_qm_le (k : ℕ) : eLpNorm (𝓕⁻ (qm k : R3 → ℂ)) 1 volume ≤ cQ := by
  unfold qm cQ; split_ifs
  · exact le_self_add
  · exact le_add_self

/-- **`L²` size of a `q` ladder piece**: `‖q_λ‖₂ ≤ ‖q_λ‖₁^{1/4} ‖q_λ‖₃^{3/4}` with
`‖q_λ‖₁ ≤ cQ |B₁|^{2/3} ‖g‖₃`. -/
theorem eLpNorm_qLad_two_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (k : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g : R3 → ℂ} (hg : Integrable g) (hgm : Measurable g)
    (hs : Function.support g ⊆ Metric.closedBall 0 ρ) :
    eLpNorm (qLad k g) 2 volume ≤
      (cQ * (slobNorm t g * volume (Metric.closedBall (0 : R3) 1) ^ (2 / 3 : ℝ))) ^
          (1 / 4 : ℝ) *
        ((kLow + wD t) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) * slobNorm t g) ^
          (3 / 4 : ℝ) := by
  have hq : AEStronglyMeasurable (qLad k g) volume := (integrable_qLad k hg).aestronglyMeasurable
  refine (eLpNorm_two_le_one_three hq).trans ?_
  gcongr
  · rw [qLad_eq_mcut]
    refine (eLpNorm_mcut_one_le (by positivity) (qm k) hg hgm).trans ?_
    gcongr
    · exact eLpNorm_qm_le k
    · refine (eLpNorm_one_le_three_ball hρ hg.aestronglyMeasurable hs).trans ?_
      gcongr
      exact le_self_add
  · exact eLpNorm_qLad_le ht0 ht1 k hg

/-- `cQD` bounds `‖𝓕⁻ (mDer eᵢ (qm k))‖₁` for every `k` and `i`. -/
def cQD : ℝ≥0∞ := ∑ i : Fin 3, (eLpNorm (𝓕⁻ (mDer (habE i) lpBump : R3 → ℂ)) 1 volume +
  eLpNorm (𝓕⁻ (mDer (habE i) dBump : R3 → ℂ)) 1 volume)

theorem eLpNorm_mDer_qm_le (k : ℕ) (i : Fin 3) :
    eLpNorm (𝓕⁻ (mDer (habE i) (qm k) : R3 → ℂ)) 1 volume ≤ cQD := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 3 =>
    eLpNorm (𝓕⁻ (mDer (habE i) lpBump : R3 → ℂ)) 1 volume +
      eLpNorm (𝓕⁻ (mDer (habE i) dBump : R3 → ℂ)) 1 volume) (fun _ _ => zero_le)
    (Finset.mem_univ i))
  unfold qm; split_ifs
  · exact le_self_add
  · exact le_add_self

/-- **`L²` size of a derivative ladder piece**, `‖·‖₁ ≤ 2^k cQD |B₁|^{2/3} ‖g‖₃`. -/
theorem eLpNorm_qLadD_two_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (k : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g : R3 → ℂ} (hg : Integrable g) (hgm : Measurable g)
    (hs : Function.support g ⊆ Metric.closedBall 0 ρ) (i : Fin 3) :
    eLpNorm (mcutD (qm k) ((2 : ℝ) ^ k) g i) 2 volume ≤
      (ENNReal.ofReal ((2 : ℝ) ^ k) *
          (cQD * (slobNorm t g * volume (Metric.closedBall (0 : R3) 1) ^ (2 / 3 : ℝ)))) ^
          (1 / 4 : ℝ) *
        (cD t * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) * slobNorm t g) ^ (3 / 4 : ℝ) := by
  have hc : (0 : ℝ) < 2 ^ k := by positivity
  have hq : AEStronglyMeasurable (mcutD (qm k) ((2 : ℝ) ^ k) g i) volume :=
    (integrable_fourierInv_dMul_piece _ hc (qm k) hg).aestronglyMeasurable
  refine (eLpNorm_two_le_one_three hq).trans ?_
  gcongr
  · rw [mcutD_eq hc, eLpNorm_const_smul]
    have e2 : ‖(((2 : ℝ) ^ k : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (2 ^ k) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [e2]
    gcongr
    refine (eLpNorm_mcut_one_le hc _ hg hgm).trans ?_
    gcongr
    · exact eLpNorm_mDer_qm_le k i
    · refine (eLpNorm_one_le_three_ball hρ hg.aestronglyMeasurable hs).trans ?_
      gcongr
      exact le_self_add
  · exact eLpNorm_qLadD_le ht0 ht1 k hg i

/-! ### One `(k, j)` term of `II`, on any frame -/

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/-- Fourier side of the ladder piece `qLad k g0`. -/
def qG0 (k : ℕ) (g0 : R3 → ℂ) : R3 → ℂ := fun ξ => qm k (((2 : ℝ) ^ k)⁻¹ • ξ) * 𝓕 g0 ξ

/-- Fourier side of the derivative ladder piece `mcutD (qm k) 2^k (g i) i`. -/
def qGi (k : ℕ) (g : Fin 3 → R3 → ℂ) (i : Fin 3) : R3 → ℂ :=
  dMul (habE i) (fun ξ => qm k (((2 : ℝ) ^ k)⁻¹ • ξ) * 𝓕 (g i) ξ)

/-- The `L²` size of the low-modulation cut of a Fourier side `G`. -/
def cutL2 (τ : ℝ) (F : HabFrame) (ν : ℝ) (G : R3 → ℂ) : ℝ≥0∞ :=
  eLpNorm (𝓕⁻ ((lowSet τ F ν).indicator G)) 2 volume

/-- The `L²` factor of `vCut (modSet τ F J j) v`: `(2/(τμ_j))^{1/2}` on a shell, `τ^{-1/2}` at the
bottom. -/
def shellR (τ : ℝ) (J j : ℕ) : ℝ≥0∞ :=
  if j < J then ENNReal.ofReal ((2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ))
  else ENNReal.ofReal τ⁻¹ ^ (1 / 2 : ℝ)

theorem eLpNorm_vCut_modSet_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (J j : ℕ) (v : 𝓢(R3, ℂ)) :
    eLpNorm (vCut (modSet τ F J j) v) 2 volume ≤
      shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  unfold shellR
  split_ifs with hj
  · exact eLpNorm_vCut_shell_le hτ F hj v
  · exact eLpNorm_vCut_two_le hτ F (measurableSet_modSet τ F J j) v

theorem habMod_le_of_mem_modSet {τ : ℝ} {F : HabFrame} {J j : ℕ} (hjJ : j ≤ J) {ζ : R3}
    (h : ζ ∈ modSet τ F J j) : habMod τ F (freq ζ) ≤ habLev τ j := by
  unfold modSet at h
  split_ifs at h with hj
  · exact h.2
  · have : j = J := le_antisymm hjJ (not_lt.1 hj)
    subst this
    exact h

theorem integrable_qG0 (k : ℕ) {g0 : R3 → ℂ} (hg0 : Integrable g0) : Integrable (qG0 k g0) :=
  integrable_piece (by positivity) (qm k) hg0

theorem integrable_qGi (k : ℕ) {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i)) (i : Fin 3) :
    Integrable (qGi k g i) :=
  integrable_dMul _ (moment_piece (by positivity) (qm k) (hg i))
    (integrable_piece (by positivity) (qm k) (hg i)).aestronglyMeasurable

/-- One shifted pairing: `‖tri (𝓕⁻ G) b_{≤μ_j} w‖ ≤ cutL2 · ‖b_{≤μ_j}‖∞ · ‖w‖₂`. -/
theorem tri_II_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {J j : ℕ} (hjJ : j ≤ J) {G b : R3 → ℂ}
    (hG : Integrable G) (hb : Integrable b) (v : 𝓢(R3, ℂ)) :
    ‖tri (𝓕⁻ G) (lpLow (habLev τ j) b) (vCut (modSet τ F J j) v)‖ₑ ≤
      cutL2 τ F (habLev τ j + 4 * Real.pi * habLev τ j) G *
        eLpNorm (lpLow (habLev τ j) b) ⊤ volume *
        (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have hN : 0 < habLev τ j := by unfold habLev; positivity
  have hS := measurableSet_modSet τ F J j
  rw [tri_lpLow_vCut_shift hG hb hN hS (fun ζ hζ => habMod_le_of_mem_modSet hjJ hζ) v]
  have hGi := hG.indicator (measurableSet_lowSet τ F (habLev τ j + 4 * Real.pi * habLev τ j))
  refine (tri_le_two_top_two
    (HabermanAvgInterp3D.continuous_fourierInv_of_integrable hGi).aestronglyMeasurable
    (integrable_lpLow hN hb).aestronglyMeasurable
    (memLp_top_vCut hS v).aestronglyMeasurable).trans ?_
  exact mul_le_mul' le_rfl (eLpNorm_vCut_modSet_le hτ F J j v)

/-- **One `(k, j)` term of `II` on any frame**: `‖·‖ ≤ (Σ cutL2) · ‖b_{≤μ_j}‖∞ · R_j · X^{1/2}`,
with the `q`-side cut to modulation `≤ (1 + 4π) μ_j`. -/
theorem aqKJ_II_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {J j : ℕ} (hjJ : j ≤ J) (k : ℕ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i))
    {b : R3 → ℂ} (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    {db : Fin 3 → R3 → ℂ} (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqKJ τ F J g0 g (lpLow (habLev τ j) b) (fun i => lpLow (habLev τ j) (db i)) v k j‖ₑ ≤
      (cutL2 τ F (habLev τ j + 4 * Real.pi * habLev τ j) (qG0 k g0) +
          ∑ i, cutL2 τ F (habLev τ j + 4 * Real.pi * habLev τ j) (qGi k g i)) *
        eLpNorm (lpLow (habLev τ j) b) ⊤ volume *
        (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have hN : 0 < habLev τ j := by unfold habLev; positivity
  rw [aqKJ_low_eq hN F J hg hb hbd hb' hdb v k j]
  have e0 : qLad k g0 = 𝓕⁻ (qG0 k g0) := by rw [qLad_eq_mcut]; rfl
  have ei : ∀ i, mcutD (qm k) ((2 : ℝ) ^ k) (g i) i = 𝓕⁻ (qGi k g i) := fun i => rfl
  rw [e0]
  simp only [ei]
  set ν := habLev τ j + 4 * Real.pi * habLev τ j
  have h0 := tri_II_le hτ F hjJ (integrable_qG0 k hg0) hb v
  have hi := fun i => tri_II_le hτ F hjJ (integrable_qGi k hg i) hb v
  calc ‖tri (𝓕⁻ (qG0 k g0)) (lpLow (habLev τ j) b) (vCut (modSet τ F J j) v) +
        ∑ i, tri (𝓕⁻ (qGi k g i)) (lpLow (habLev τ j) b) (vCut (modSet τ F J j) v)‖ₑ
      ≤ ‖tri (𝓕⁻ (qG0 k g0)) (lpLow (habLev τ j) b) (vCut (modSet τ F J j) v)‖ₑ +
        ∑ i, ‖tri (𝓕⁻ (qGi k g i)) (lpLow (habLev τ j) b) (vCut (modSet τ F J j) v)‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
    _ ≤ cutL2 τ F ν (qG0 k g0) * eLpNorm (lpLow (habLev τ j) b) ⊤ volume *
          (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) +
        ∑ i, cutL2 τ F ν (qGi k g i) * eLpNorm (lpLow (habLev τ j) b) ⊤ volume *
          (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) :=
        add_le_add h0 (Finset.sum_le_sum fun i _ => hi i)
    _ = _ := by
        simp only [mul_assoc, ← Finset.sum_mul, add_mul]

/-! ### Rotation average of `cutL2` -/

theorem cutL2_sq_eq {τ ν : ℝ} (F : HabFrame) {G : R3 → ℂ} (hG1 : Integrable G) (hG2 : MemLp G 2) :
    cutL2 τ F ν G ^ 2 = ∫⁻ ξ, (lowSet τ F ν).indicator (fun ξ => ‖G ξ‖ₑ ^ 2) ξ := by
  have hm := measurableSet_lowSet τ F ν
  rw [cutL2, eLpNorm_fourierInv_two_sq (hG1.indicator hm) (hG2.indicator hm.nullMeasurableSet)]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ lowSet τ F ν
  · simp [indicator_of_mem hξ]
  · simp [indicator_of_notMem hξ]

theorem cutL2_eq_rpow {τ ν : ℝ} (F : HabFrame) {G : R3 → ℂ} (hG1 : Integrable G)
    (hG2 : MemLp G 2) :
    cutL2 τ F ν G = (∫⁻ ξ, (lowSet τ F ν).indicator (fun ξ => ‖G ξ‖ₑ ^ 2) ξ) ^ (1 / 2 : ℝ) := by
  rw [← cutL2_sq_eq F hG1 hG2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem lowSet_map_indicator (τ ν : ℝ) (F : HabFrame) (U : Rot) (h : R3 → ℝ≥0∞) (ξ : R3) :
    (lowSet τ (F.map (rotU U)) ν).indicator h ξ =
      {x : R3 | habMod τ F x ≤ ν}.indicator 1 ((rotU U).symm (freq ξ)) * h ξ := by
  by_cases hx : habMod τ F ((rotU U).symm (freq ξ)) ≤ ν
  · rw [indicator_of_mem (by simpa [lowSet, habMod_map] using hx), indicator_of_mem (by exact hx),
      Pi.one_apply, one_mul]
  · rw [indicator_of_notMem (by simpa [lowSet, habMod_map] using hx),
      indicator_of_notMem (by exact hx), zero_mul]

theorem measurable_cutL2_rot (F : HabFrame) {τ ν : ℝ} {G : R3 → ℂ} (hG1 : Integrable G)
    (hG2 : MemLp G 2) (hGm : Measurable G) :
    Measurable fun U : Rot => cutL2 τ (F.map (rotU U)) ν G := by
  set S : Set R3 := {x : R3 | habMod τ F x ≤ ν}
  have hS : MeasurableSet S :=
    measurableSet_le (HabermanAvgInterp3D.continuous_habMod τ F).measurable measurable_const
  have hh : Measurable fun ξ => ‖G ξ‖ₑ ^ 2 := hGm.eNorm.pow_const 2
  have hfm : Measurable (Function.uncurry fun (U : Rot) (ξ : R3) =>
      S.indicator 1 ((rotU U).symm (freq ξ)) * ‖G ξ‖ₑ ^ 2) := by
    have hc : Continuous fun p : Rot × R3 => (rotU p.1).symm (freq p.2) :=
      continuous_rotU_inv_apply.comp (continuous_fst.prodMk
        (continuous_snd.const_smul (2 * Real.pi)))
    exact ((measurable_one.indicator hS).comp hc.measurable).mul (hh.comp measurable_snd)
  have e : (fun U : Rot => cutL2 τ (F.map (rotU U)) ν G) = fun U =>
      (∫⁻ ξ, S.indicator 1 ((rotU U).symm (freq ξ)) * ‖G ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    funext U
    rw [cutL2_eq_rpow _ hG1 hG2]
    congr 1
    exact lintegral_congr fun ξ => lowSet_map_indicator τ ν F U _ ξ
  rw [e]
  exact (hfm.lintegral_prod_right').pow_const _

/-- **Averaged `cutL2`** (`λ ≪ τ`): `∫_U cutL2 ≤ (32 (ν/λ)²)^{1/2} ‖G‖₂`. -/
theorem lintegral_rot_cutL2_le (F : HabFrame) {τ ν lam : ℝ} (hτ : 0 < τ) (hν0 : 0 ≤ ν)
    (hντ : ν ≤ τ) (hlam : 0 < lam) {G : R3 → ℂ} (hG1 : Integrable G) (hG2 : MemLp G 2)
    (hGm : Measurable G) (hsupp : ∀ ξ, G ξ ≠ 0 → lam / 2 ≤ ‖freq ξ‖ ∧ ‖freq ξ‖ ≤ τ / 4) :
    ∫⁻ U, cutL2 τ (F.map (rotU U)) ν G ∂rotRho ≤
      ENNReal.ofReal (32 * (ν / lam) ^ 2) ^ (1 / 2 : ℝ) * eLpNorm G 2 volume := by
  have hm := measurable_cutL2_rot F (ν := ν) (τ := τ) hG1 hG2 hGm
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq rotRho (p := 2) (q := 2)
    Real.HolderConjugate.two_two hm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hCS
  refine hCS.trans ?_
  have hsq : ∫⁻ U, cutL2 τ (F.map (rotU U)) ν G ^ (2 : ℝ) ∂rotRho ≤
      ENNReal.ofReal (32 * (ν / lam) ^ 2) * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
    refine le_trans (le_of_eq ?_) (lintegral_rot_cut_sq_le F hτ hν0 hντ hlam hG1 hG2 hGm hsupp)
    refine lintegral_congr fun U => ?_
    rw [cutL2, ENNReal.rpow_two]
  calc (∫⁻ U, cutL2 τ (F.map (rotU U)) ν G ^ (2 : ℝ) ∂rotRho) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (32 * (ν / lam) ^ 2) * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← eLpNorm_two_pow hG1.1,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-! ### Regularity and support of the Fourier sides -/

theorem qm_eq (k : ℕ) (ξ : R3) : qm k ξ = if k = 0 then bumpF ξ else dBumpF ξ := by
  unfold qm; split_ifs <;> rfl

theorem continuous_qmF (k : ℕ) : Continuous fun ξ : R3 => qm k (((2 : ℝ) ^ k)⁻¹ • ξ) :=
  (qm k).continuous.comp (continuous_const_smul _)

theorem hasCompactSupport_qmF (k : ℕ) :
    HasCompactSupport fun ξ : R3 => qm k (((2 : ℝ) ^ k)⁻¹ • ξ) := by
  have h : HasCompactSupport (qm k : R3 → ℂ) := by
    have e : (qm k : R3 → ℂ) = if k = 0 then bumpF else dBumpF := by
      funext ξ; rw [qm_eq]; split_ifs <;> rfl
    rw [e]; split_ifs
    · exact hasCompactSupport_bumpF
    · exact hasCompactSupport_dBumpF
  exact h.comp_smul (inv_ne_zero (by positivity))

theorem continuous_fourier_of_integrable {g : R3 → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hg

theorem continuous_qG0 (k : ℕ) {g0 : R3 → ℂ} (hg0 : Integrable g0) : Continuous (qG0 k g0) :=
  (continuous_qmF k).mul (continuous_fourier_of_integrable hg0)

theorem continuous_qGi (k : ℕ) {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i)) (i : Fin 3) :
    Continuous (qGi k g i) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))).mul
    ((continuous_qmF k).mul (continuous_fourier_of_integrable (hg i)))

theorem hasCompactSupport_qG0 (k : ℕ) (g0 : R3 → ℂ) : HasCompactSupport (qG0 k g0) :=
  (hasCompactSupport_qmF k).mul_right

theorem hasCompactSupport_qGi (k : ℕ) (g : Fin 3 → R3 → ℂ) (i : Fin 3) :
    HasCompactSupport (qGi k g i) :=
  ((hasCompactSupport_qmF k).mul_right).mul_left

theorem memLp_two_qG0 (k : ℕ) {g0 : R3 → ℂ} (hg0 : Integrable g0) : MemLp (qG0 k g0) 2 :=
  (continuous_qG0 k hg0).memLp_of_hasCompactSupport (hasCompactSupport_qG0 k g0)

theorem memLp_two_qGi (k : ℕ) {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i)) (i : Fin 3) :
    MemLp (qGi k g i) 2 :=
  (continuous_qGi k hg i).memLp_of_hasCompactSupport (hasCompactSupport_qGi k g i)

/-- For `k ≥ 1` the Fourier side lives on `π 2^k < |2πξ| < 4π 2^k`. -/
theorem freq_bounds_of_qmF_ne_zero {k : ℕ} (hk : 1 ≤ k) {ξ : R3}
    (h : qm k (((2 : ℝ) ^ k)⁻¹ • ξ) ≠ 0) :
    (2 * Real.pi * 2 ^ k) / 2 ≤ ‖freq ξ‖ ∧ ‖freq ξ‖ ≤ 4 * Real.pi * 2 ^ k := by
  simp only [qm_eq, show k ≠ 0 by omega, ↓reduceIte] at h
  have hc : (0 : ℝ) < 2 ^ k := by positivity
  have hn : ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ = ‖ξ‖ / 2 ^ k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_eq_div]
  have h1 : 1 / 2 < ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ := lt_of_not_ge fun h' => h (dBumpF_eq_zero_small h')
  have h2 : ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ < 2 := lt_of_not_ge fun h' => h (dBumpF_eq_zero h')
  rw [hn, lt_div_iff₀ hc] at h1
  rw [hn, div_lt_iff₀ hc] at h2
  have hf : ‖freq ξ‖ = 2 * Real.pi * ‖ξ‖ := by
    rw [freq, norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  rw [hf]
  constructor <;> nlinarith [Real.pi_pos]

/-! ### The averaged `(k, j)` factor of `II` (`k ≥ 1`, `4π 2^k ≤ τ/4`) -/

/-- The `q`-side factor of one `(k, j)` term. -/
def qFac (τ : ℝ) (F : HabFrame) (ν : ℝ) (k : ℕ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  cutL2 τ F ν (qG0 k g0) + ∑ i, cutL2 τ F ν (qGi k g i)

theorem eLpNorm_qG0_eq (k : ℕ) {g0 : R3 → ℂ} (hg0 : Integrable g0) :
    eLpNorm (qG0 k g0) 2 volume = eLpNorm (qLad k g0) 2 volume := by
  rw [← eLpNorm_fourierInv_two_eq (integrable_qG0 k hg0) (memLp_two_qG0 k hg0), qLad_eq_mcut]
  rfl

theorem eLpNorm_qGi_eq (k : ℕ) {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i)) (i : Fin 3) :
    eLpNorm (qGi k g i) 2 volume = eLpNorm (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) 2 volume := by
  rw [← eLpNorm_fourierInv_two_eq (integrable_qGi k hg i) (memLp_two_qGi k hg i)]
  rfl

theorem lintegral_rot_qFac_le (F : HabFrame) {τ ν : ℝ} (hτ : 0 < τ) (hν0 : 0 ≤ ν) (hντ : ν ≤ τ)
    {k : ℕ} (hk : 1 ≤ k) (hkτ : 4 * Real.pi * 2 ^ k ≤ τ / 4) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    ∫⁻ U, qFac τ (F.map (rotU U)) ν k g0 g ∂rotRho ≤
      ENNReal.ofReal (32 * (ν / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
        (eLpNorm (qLad k g0) 2 volume +
          ∑ i, eLpNorm (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) 2 volume) := by
  have hlam : 0 < 2 * Real.pi * (2 : ℝ) ^ k := by positivity
  have hs : ∀ {G : R3 → ℂ}, (∀ ξ, G ξ ≠ 0 → qm k (((2 : ℝ) ^ k)⁻¹ • ξ) ≠ 0) →
      ∀ ξ, G ξ ≠ 0 → (2 * Real.pi * 2 ^ k) / 2 ≤ ‖freq ξ‖ ∧ ‖freq ξ‖ ≤ τ / 4 := by
    intro G hG ξ hξ
    obtain ⟨h1, h2⟩ := freq_bounds_of_qmF_ne_zero hk (hG ξ hξ)
    exact ⟨h1, h2.trans hkτ⟩
  have hs0 : ∀ ξ, qG0 k g0 ξ ≠ 0 → qm k (((2 : ℝ) ^ k)⁻¹ • ξ) ≠ 0 :=
    fun ξ h h' => h (by simp [qG0, h'])
  have hsi : ∀ i ξ, qGi k g i ξ ≠ 0 → qm k (((2 : ℝ) ^ k)⁻¹ • ξ) ≠ 0 :=
    fun i ξ h h' => h (by simp [qGi, dMul, h'])
  have m0 := measurable_cutL2_rot F (τ := τ) (ν := ν) (integrable_qG0 k hg0) (memLp_two_qG0 k hg0)
    (continuous_qG0 k hg0).measurable
  have mi := fun i => measurable_cutL2_rot F (τ := τ) (ν := ν) (integrable_qGi k hg i)
    (memLp_two_qGi k hg i) (continuous_qGi k hg i).measurable
  unfold qFac
  rw [lintegral_add_left m0, lintegral_finsetSum _ fun i _ => mi i, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · rw [← eLpNorm_qG0_eq k hg0]
    exact lintegral_rot_cutL2_le F hτ hν0 hντ hlam (integrable_qG0 k hg0) (memLp_two_qG0 k hg0)
      (continuous_qG0 k hg0).measurable (hs hs0)
  · rw [← eLpNorm_qGi_eq k hg i]
    exact lintegral_rot_cutL2_le F hτ hν0 hντ hlam (integrable_qGi k hg i) (memLp_two_qGi k hg i)
      (continuous_qGi k hg i).measurable (hs (hsi i))

/-! ### Piece `II` on any frame, with a frame-dependent constant -/

/-- The modulation of the `q`-side cut of the `(k, j)` term of `II`. -/
def nuII (τ : ℝ) (j : ℕ) : ℝ := habLev τ j + 4 * Real.pi * habLev τ j

/-- The constant of `II` on the frame `F`: `‖II‖ ≤ YII · X^{1/2}` for every `v`. -/
def YII (τ : ℝ) (F : HabFrame) (K J : ℕ) (ε : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (b : R3 → ℂ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
    if isI ε τ k j then 0 else
      qFac τ F (nuII τ j) k g0 g * (kLow * eLpNorm b ⊤ volume) * shellR τ J j

theorem eLpNorm_lpLow_top_le {N : ℝ} (hN : 0 < N) {b : R3 → ℂ} (hb : Integrable b) :
    eLpNorm (lpLow N b) ⊤ volume ≤ kLow * eLpNorm b ⊤ volume := by
  rw [eLpNorm_exponent_top]
  all_goals first
    | exact eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall (enorm_lpLow_le hN hb))
    | exact (continuous_lpLow hN hb).aestronglyMeasurable

/-- **Piece `II` on any frame**: `‖aqII‖ ≤ YII · X^{1/2}`. -/
theorem aqII_le_frame {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (K J : ℕ) (ε : ℝ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ}
    (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    {db : Fin 3 → R3 → ℂ} (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqII τ F K J ε g0 g b db v‖ₑ ≤ YII τ F K J ε g0 g b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  unfold aqII YII
  rw [Finset.sum_mul]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  split_ifs with h
  · simp
  · have hN : 0 < habLev τ j := by unfold habLev; positivity
    refine (aqKJ_II_le hτ F hjJ k hg0 hg hb hbd hb' hdb v).trans ?_
    have hE := eLpNorm_lpLow_top_le hN hb
    calc qFac τ F (nuII τ j) k g0 g * eLpNorm (lpLow (habLev τ j) b) ⊤ volume *
          (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))
        ≤ qFac τ F (nuII τ j) k g0 g * (kLow * eLpNorm b ⊤ volume) *
          (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by ring

/-! ### The rotation average of piece `II` -/

/-- The `q`-side data of the `k`-th ladder step. -/
def qSum (k : ℕ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  eLpNorm (qLad k g0) 2 volume + ∑ i, eLpNorm (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) 2 volume

/-- The `q`-side of `YII` over the ladder steps `k ∈ s`, without the amplitude. -/
def YqS (τ : ℝ) (F : HabFrame) (s : Finset ℕ) (J : ℕ) (ε : ℝ) (g0 : R3 → ℂ)
    (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1),
    if isI ε τ k j then 0 else qFac τ F (nuII τ j) k g0 g * shellR τ J j

/-- The `q`-side of `YII`, without the amplitude. -/
def Yq (τ : ℝ) (F : HabFrame) (K J : ℕ) (ε : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  YqS τ F (Finset.range (K + 1)) J ε g0 g

theorem YII_eq (τ : ℝ) (F : HabFrame) (K J : ℕ) (ε : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (b : R3 → ℂ) : YII τ F K J ε g0 g b = Yq τ F K J ε g0 g * (kLow * eLpNorm b ⊤ volume) := by
  unfold YII Yq YqS
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · ring

theorem measurable_qFac_rot (F : HabFrame) (τ ν : ℝ) (k : ℕ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun U : Rot => qFac τ (F.map (rotU U)) ν k g0 g :=
  (measurable_cutL2_rot F (integrable_qG0 k hg0) (memLp_two_qG0 k hg0)
      (continuous_qG0 k hg0).measurable).add
    (Finset.measurable_sum _ fun i _ => measurable_cutL2_rot F (integrable_qGi k hg i)
      (memLp_two_qGi k hg i) (continuous_qGi k hg i).measurable)

theorem cutA_eq {ε lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ) :
    cutA ε lam τ = τ * (lam / τ) ^ (2 - 2 * ε) := by
  unfold cutA
  rw [Real.div_rpow hlam hτ.le, show (-1 + 2 * ε) = 1 - (2 - 2 * ε) by ring, Real.rpow_sub hτ,
    Real.rpow_one]
  ring

/-- A term of `II` that is not of type `I` has its `q`-cut modulation below `τ`. -/
theorem nuII_le_of_not_isI {ε τ : ℝ} (hε : ε ≤ 1 / 2) (hτ : 0 < τ) {k j : ℕ}
    (hkτ : 4 * Real.pi * 2 ^ k ≤ τ / 4) (h : ¬ isI ε τ k j) : nuII τ j ≤ τ := by
  unfold isI at h
  replace h := not_le.mp h
  have hpi := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hl0 : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hq : (2 : ℝ) ^ k / τ ≤ 1 / (16 * Real.pi) := by
    rw [div_le_div_iff₀ hτ (by positivity)]; nlinarith
  have hq1 : (2 : ℝ) ^ k / τ ≤ 1 := hq.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have hA : cutA ε ((2 : ℝ) ^ k) τ ≤ τ / (16 * Real.pi) := by
    rw [cutA_eq hl0 hτ]
    have : ((2 : ℝ) ^ k / τ) ^ (2 - 2 * ε) ≤ ((2 : ℝ) ^ k / τ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hq1 (by linarith)
    rw [Real.rpow_one] at this
    calc τ * ((2 : ℝ) ^ k / τ) ^ (2 - 2 * ε) ≤ τ * (1 / (16 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (this.trans hq) hτ.le
      _ = τ / (16 * Real.pi) := by ring
  have hμ := h.le.trans hA
  unfold nuII
  calc habLev τ j + 4 * Real.pi * habLev τ j = (1 + 4 * Real.pi) * habLev τ j := by ring
    _ ≤ (1 + 4 * Real.pi) * (τ / (16 * Real.pi)) := by gcongr
    _ ≤ τ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [mul_pos hτ hpi]

/-- Under `A(1) ≤ μ_J`, no `k = 0` term of `II` survives. -/
theorem isI_zero {ε τ : ℝ} {J j : ℕ} (hjJ : j ≤ J) (hJlow : cutA ε 1 τ ≤ habLev τ J)
    (hτ : 0 < τ) : isI ε τ 0 j := by
  unfold isI
  rw [pow_zero]
  refine hJlow.trans ?_
  unfold habLev
  gcongr
  exact one_le_two

theorem nuII_nonneg {τ : ℝ} (hτ : 0 < τ) (j : ℕ) : 0 ≤ nuII τ j := by
  unfold nuII habLev; have := Real.pi_pos; positivity

/-- **The rotation average of the `q`-side of `II`** (steps with `4π 2^k ≤ τ/4`, `A(1) ≤ μ_J`). -/
theorem lintegral_rot_YqS_le (F : HabFrame) {τ ε : ℝ} (hτ : 0 < τ) (hε : ε ≤ 1 / 2)
    {s : Finset ℕ} {J : ℕ} (hs : ∀ k ∈ s, 4 * Real.pi * 2 ^ k ≤ τ / 4)
    (hJlow : cutA ε 1 τ ≤ habLev τ J) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    ∫⁻ U, YqS τ (F.map (rotU U)) s J ε g0 g ∂rotRho ≤
      ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1),
        if isI ε τ k j then 0 else
          ENNReal.ofReal (32 * (nuII τ j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
            qSum k g0 g * shellR τ J j := by
  have hm : ∀ k j, Measurable fun U : Rot => (if isI ε τ k j then 0 else
      qFac τ (F.map (rotU U)) (nuII τ j) k g0 g * shellR τ J j) := by
    intro k j
    by_cases h : isI ε τ k j
    · simp only [h, ↓reduceIte]; exact measurable_const
    · simp only [h, ↓reduceIte]; exact (measurable_qFac_rot F τ _ k hg0 hg).mul_const _
  unfold YqS
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun j _ => hm k j]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [lintegral_finsetSum _ fun j _ => hm k j]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  by_cases h : isI ε τ k j
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact absurd (h0 ▸ isI_zero hjJ hJlow hτ) h
      · exact h0
    have hkτ : 4 * Real.pi * 2 ^ k ≤ τ / 4 := hs k hk
    rw [lintegral_mul_const _ (measurable_qFac_rot F τ _ k hg0 hg)]
    exact mul_le_mul_left (lintegral_rot_qFac_le F hτ (nuII_nonneg hτ j)
      (nuII_le_of_not_isI hε hτ hkτ h) hk1 hkτ hg0 hg) _

/-! ### The explicit rate of the averaged `II` (real arithmetic) -/

section RateII

open Real

theorem core_shell {t ε x y : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hε : ε ≤ 1 / 8) (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hy0 : 0 < y) (hy : y < x ^ (2 - 2 * ε)) :
    y ^ (1 / 2 : ℝ) * x ^ (-(3 * t / 4)) ≤ x ^ (1 / 64 : ℝ) * y ^ (1 / 16 : ℝ) := by
  have h1 : y ^ (1 / 2 : ℝ) = y ^ (7 / 16 : ℝ) * y ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hy0]; norm_num
  have h2 : y ^ (7 / 16 : ℝ) ≤ x ^ ((2 - 2 * ε) * (7 / 16)) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow hy0.le hy.le (by norm_num)
  have h3 : x ^ ((2 - 2 * ε) * (7 / 16)) ≤ x ^ (1 / 64 + 3 * t / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by nlinarith)
  have h4 : x ^ (1 / 64 + 3 * t / 4) * x ^ (-(3 * t / 4)) = x ^ (1 / 64 : ℝ) := by
    rw [← Real.rpow_add hx0]; ring_nf
  rw [h1]
  calc y ^ (7 / 16 : ℝ) * y ^ (1 / 16 : ℝ) * x ^ (-(3 * t / 4))
      = y ^ (7 / 16 : ℝ) * x ^ (-(3 * t / 4)) * y ^ (1 / 16 : ℝ) := by ring
    _ ≤ x ^ (1 / 64 + 3 * t / 4) * x ^ (-(3 * t / 4)) * y ^ (1 / 16 : ℝ) := by
        gcongr; exact h2.trans h3
    _ = _ := by rw [h4]

theorem sqrt32_sq {z : ℝ} (hz : 0 ≤ z) : (32 * z ^ 2) ^ (1 / 2 : ℝ) = 32 ^ (1 / 2 : ℝ) * z := by
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.sqrt_eq_rpow (z ^ 2), Real.sqrt_sq hz]

theorem sqrt32_mul_sqrt2 : (32 : ℝ) ^ (1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ) = 8 := by
  rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow,
    show (32 : ℝ) * 2 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The shell term, in the variables `x = λ/τ`, `y = μ/τ`. -/
theorem shell_term_eq {t τ lam mu : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hmu : 0 < mu) :
    (32 * ((mu + 4 * π * mu) / (2 * π * lam)) ^ 2) ^ (1 / 2 : ℝ) * lam ^ (1 - 3 * t / 4) *
        (2 / (τ * mu)) ^ (1 / 2 : ℝ) =
      (4 * (1 + 4 * π) / π) * ((mu / τ) ^ (1 / 2 : ℝ) * (lam / τ) ^ (-(3 * t / 4))) *
        τ ^ (-(3 * t / 4)) := by
  have hpi := Real.pi_pos
  rw [sqrt32_sq (by positivity), Real.div_rpow (by norm_num) (by positivity),
    Real.mul_rpow hτ.le hmu.le, Real.div_rpow hmu.le hτ.le, Real.div_rpow hlam.le hτ.le,
    show (1 - 3 * t / 4) = 1 + (-(3 * t / 4)) by ring, Real.rpow_add hlam, Real.rpow_one]
  have e1 : mu ^ (1 / 2 : ℝ) * mu ^ (1 / 2 : ℝ) = mu := by
    rw [← Real.rpow_add hmu]; norm_num
  have e3 : (32 : ℝ) ^ (1 / 2 : ℝ) = 8 / 2 ^ (1 / 2 : ℝ) := by
    rw [eq_div_iff (by positivity), sqrt32_mul_sqrt2]
  have hm2 : mu ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have ht2 : τ ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hl : lam ^ (-(3 * t / 4)) ≠ 0 := by positivity
  have htt : τ ^ (-(3 * t / 4)) ≠ 0 := by positivity
  have hs : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  rw [e3]
  generalize mu ^ (1 / 2 : ℝ) = m at e1 hm2 ⊢
  subst e1
  generalize (2 : ℝ) ^ (1 / 2 : ℝ) = s at hs ⊢
  generalize τ ^ (1 / 2 : ℝ) = r at ht2 ⊢
  generalize lam ^ (-(3 * t / 4)) = l at hl ⊢
  generalize τ ^ (-(3 * t / 4)) = u at htt ⊢
  field_simp
  ring

theorem shell_term_le {t ε τ lam mu : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hε : ε ≤ 1 / 8)
    (hτ : 0 < τ) (hlam : 0 < lam) (hlamτ : lam ≤ τ) (hmu : 0 < mu)
    (hA : mu < τ * (lam / τ) ^ (2 - 2 * ε)) :
    (32 * ((mu + 4 * π * mu) / (2 * π * lam)) ^ 2) ^ (1 / 2 : ℝ) * lam ^ (1 - 3 * t / 4) *
        (2 / (τ * mu)) ^ (1 / 2 : ℝ) ≤
      (4 * (1 + 4 * π) / π) * τ ^ (-(3 * t / 4)) *
        ((lam / τ) ^ (1 / 64 : ℝ) * (mu / τ) ^ (1 / 16 : ℝ)) := by
  rw [shell_term_eq hτ hlam hmu]
  have hy : mu / τ < (lam / τ) ^ (2 - 2 * ε) := by
    rw [div_lt_iff₀ hτ, mul_comm]; exact hA
  have hc := core_shell ht0 ht1 hε (div_pos hlam hτ) ((div_le_one hτ).2 hlamτ)
    (div_pos hmu hτ) hy
  have hpi := Real.pi_pos
  calc 4 * (1 + 4 * π) / π * ((mu / τ) ^ (1 / 2 : ℝ) * (lam / τ) ^ (-(3 * t / 4))) *
        τ ^ (-(3 * t / 4))
      ≤ 4 * (1 + 4 * π) / π * ((lam / τ) ^ (1 / 64 : ℝ) * (mu / τ) ^ (1 / 16 : ℝ)) *
        τ ^ (-(3 * t / 4)) := by gcongr
    _ = _ := by ring

theorem bottom_term_le {t τ lam mu : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hmu0 : 0 ≤ mu)
    (hmu1 : mu ≤ 1) :
    (32 * ((mu + 4 * π * mu) / (2 * π * lam)) ^ 2) ^ (1 / 2 : ℝ) * lam ^ (1 - 3 * t / 4) *
        τ⁻¹ ^ (1 / 2 : ℝ) ≤
      (32 ^ (1 / 2 : ℝ) * (1 + 4 * π) / (2 * π)) * τ⁻¹ ^ (1 / 2 : ℝ) * lam ^ (-(3 * t / 4)) := by
  have hpi := Real.pi_pos
  rw [sqrt32_sq (by positivity), show (1 - 3 * t / 4) = 1 + (-(3 * t / 4)) by ring,
    Real.rpow_add hlam, Real.rpow_one]
  have e : (mu + 4 * π * mu) / (2 * π * lam) * lam = (1 + 4 * π) / (2 * π) * mu := by
    field_simp
  have h1 : (1 + 4 * π) / (2 * π) * mu ≤ (1 + 4 * π) / (2 * π) := by
    have : 0 ≤ (1 + 4 * π) / (2 * π) := by positivity
    nlinarith
  calc (32 : ℝ) ^ (1 / 2 : ℝ) * ((mu + 4 * π * mu) / (2 * π * lam)) *
        (lam * lam ^ (-(3 * t / 4))) * τ⁻¹ ^ (1 / 2 : ℝ)
      = (32 : ℝ) ^ (1 / 2 : ℝ) * ((mu + 4 * π * mu) / (2 * π * lam) * lam) *
        τ⁻¹ ^ (1 / 2 : ℝ) * lam ^ (-(3 * t / 4)) := by ring
    _ ≤ (32 : ℝ) ^ (1 / 2 : ℝ) * ((1 + 4 * π) / (2 * π)) *
        τ⁻¹ ^ (1 / 2 : ℝ) * lam ^ (-(3 * t / 4)) := by rw [e]; gcongr
    _ = _ := by ring

theorem pow_rpow_swap {b : ℝ} (hb : 0 ≤ b) (k : ℕ) (y : ℝ) : (b ^ k) ^ y = (b ^ y) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb, mul_comm, Real.rpow_mul hb, Real.rpow_natCast]

theorem geom_range_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq h1.ne n, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 n]) (by linarith)


/-- The real factor of the averaged `(k, j)` term of `II`, without the `q` data. -/
def tR (τ : ℝ) (J : ℕ) (t : ℝ) (k j : ℕ) : ℝ :=
  (32 * (nuII τ j / (2 * π * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) *
    (if j < J then (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ) else τ⁻¹ ^ (1 / 2 : ℝ))

/-- The rate of the averaged `II`: `≍ τ^{-3t/4} + τ^{-1/2}`. -/
def rateII (t τ : ℝ) : ℝ :=
  4 * (1 + 4 * π) / π * τ ^ (-(3 * t / 4)) *
      (1 / (1 - (1 / 2 : ℝ) ^ (1 / 64 : ℝ)) * (1 / (1 - (1 / 2 : ℝ) ^ (1 / 16 : ℝ)))) +
    32 ^ (1 / 2 : ℝ) * (1 + 4 * π) / (2 * π) * τ⁻¹ ^ (1 / 2 : ℝ) *
      (1 / (1 - (2 : ℝ) ^ (-(3 * t / 4))))

theorem tR_le {t ε τ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hε : ε ≤ 1 / 8) (hτ : 0 < τ) {K J : ℕ}
    (hKτ : (2 : ℝ) ^ K ≤ τ) (hJ : habLev τ J ≤ 1) {k j : ℕ} (hkK : k ≤ K) (hjJ : j ≤ J) :
    (if isI ε τ k j then 0 else tR τ J t k j) ≤
      4 * (1 + 4 * π) / π * τ ^ (-(3 * t / 4)) *
          (((1 / 2 : ℝ) ^ (1 / 64 : ℝ)) ^ (K - k) * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ j) +
        (if j = J then 32 ^ (1 / 2 : ℝ) * (1 + 4 * π) / (2 * π) * τ⁻¹ ^ (1 / 2 : ℝ) *
          ((2 : ℝ) ^ (-(3 * t / 4))) ^ k else 0) := by
  have hpi := Real.pi_pos
  have hA0 : 0 ≤ 4 * (1 + 4 * π) / π * τ ^ (-(3 * t / 4)) *
      (((1 / 2 : ℝ) ^ (1 / 64 : ℝ)) ^ (K - k) * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ j) := by
    positivity
  have hB0 : 0 ≤ (if j = J then 32 ^ (1 / 2 : ℝ) * (1 + 4 * π) / (2 * π) *
      τ⁻¹ ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(3 * t / 4))) ^ k else 0) := by
    split_ifs <;> positivity
  by_cases hI : isI ε τ k j
  · simp only [hI, ↓reduceIte]; exact add_nonneg hA0 hB0
  simp only [hI, ↓reduceIte]
  have hlam : (0 : ℝ) < 2 ^ k := by positivity
  have hlamK : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hkK
  have hmu : 0 < habLev τ j := by unfold habLev; positivity
  unfold tR nuII
  by_cases hj : j < J
  · simp only [hj, ↓reduceIte, show j ≠ J from hj.ne, add_zero]
    have hA : habLev τ j < τ * ((2 : ℝ) ^ k / τ) ^ (2 - 2 * ε) := by
      unfold isI at hI; rw [cutA_eq hlam.le hτ] at hI; exact not_le.mp hI
    refine (shell_term_le ht0 ht1 hε hτ hlam (hlamK.trans hKτ) hmu hA).trans ?_
    gcongr
    · have hx : (2 : ℝ) ^ k / τ ≤ (1 / 2 : ℝ) ^ (K - k) := by
        have e : (2 : ℝ) ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_cancel' hkK]
        calc (2 : ℝ) ^ k / τ ≤ 2 ^ k / 2 ^ K :=
              div_le_div_of_nonneg_left hlam.le (by positivity) hKτ
          _ = (1 / 2 : ℝ) ^ (K - k) := by
              rw [e, one_div_pow]; field_simp
      calc ((2 : ℝ) ^ k / τ) ^ (1 / 64 : ℝ) ≤ ((1 / 2 : ℝ) ^ (K - k)) ^ (1 / 64 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hx (by norm_num)
        _ = _ := pow_rpow_swap (by norm_num) _ _
    · have hy : habLev τ j / τ ≤ (1 / 2 : ℝ) ^ j := by
        unfold habLev
        rw [div_div, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j]
      calc (habLev τ j / τ) ^ (1 / 16 : ℝ) ≤ ((1 / 2 : ℝ) ^ j) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hy (by norm_num)
        _ = _ := pow_rpow_swap (by norm_num) _ _
  · have hjJ' : j = J := le_antisymm hjJ (not_lt.mp hj)
    subst hjJ'
    simp only [lt_irrefl, ↓reduceIte]
    refine (bottom_term_le (t := t) hτ hlam hmu.le hJ).trans (le_add_of_nonneg_of_le hA0 ?_)
    rw [pow_rpow_swap (by norm_num)]

theorem sum_tR_le {t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hε : ε ≤ 1 / 8) (hτ : 0 < τ)
    {K J : ℕ} (hKτ : (2 : ℝ) ^ K ≤ τ) (hJ : habLev τ J ≤ 1) :
    ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
      (if isI ε τ k j then 0 else tR τ J t k j) ≤ rateII t τ := by
  have hpi := Real.pi_pos
  set A := 4 * (1 + 4 * π) / π * τ ^ (-(3 * t / 4)) with hA
  set B := 32 ^ (1 / 2 : ℝ) * (1 + 4 * π) / (2 * π) * τ⁻¹ ^ (1 / 2 : ℝ) with hB
  set r1 := (1 / 2 : ℝ) ^ (1 / 64 : ℝ)
  set r2 := (1 / 2 : ℝ) ^ (1 / 16 : ℝ)
  set r3 := (2 : ℝ) ^ (-(3 * t / 4))
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hr1 : r1 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hr2 : r2 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hr3 : r3 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr10 : 0 ≤ r1 := by positivity
  have hr20 : 0 ≤ r2 := by positivity
  have hr30 : 0 ≤ r3 := by positivity
  have hS : ∀ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
      (if isI ε τ k j then 0 else tR τ J t k j) ≤
        A * r1 ^ (K - k) * (1 / (1 - r2)) + B * r3 ^ k := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    calc _ ≤ ∑ j ∈ Finset.range (J + 1), (A * (r1 ^ (K - k) * r2 ^ j) +
          (if j = J then B * r3 ^ k else 0)) :=
          Finset.sum_le_sum fun j hj =>
            tR_le ht0.le ht1 hε hτ hKτ hJ hkK (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      _ = A * r1 ^ (K - k) * ∑ j ∈ Finset.range (J + 1), r2 ^ j + B * r3 ^ k := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left (Finset.self_mem_range_succ J), Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := by gcongr; exact geom_range_le hr20 hr2 _
  calc _ ≤ ∑ k ∈ Finset.range (K + 1), (A * r1 ^ (K - k) * (1 / (1 - r2)) + B * r3 ^ k) :=
        Finset.sum_le_sum hS
    _ = A * (1 / (1 - r2)) * ∑ k ∈ Finset.range (K + 1), r1 ^ (K + 1 - 1 - k) +
          B * ∑ k ∈ Finset.range (K + 1), r3 ^ k := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel]; ring
    _ = A * (1 / (1 - r2)) * ∑ k ∈ Finset.range (K + 1), r1 ^ k +
          B * ∑ k ∈ Finset.range (K + 1), r3 ^ k := by
        rw [Finset.sum_range_reflect (fun k => r1 ^ k)]
    _ ≤ A * (1 / (1 - r2)) * (1 / (1 - r1)) + B * (1 / (1 - r3)) := by
        have : 0 ≤ 1 / (1 - r2) := by rw [one_div_nonneg]; linarith
        gcongr
        · exact geom_range_le hr10 hr1 _
        · exact geom_range_le hr30 hr3 _
    _ = rateII t τ := by unfold rateII; ring

end RateII

/-! ### Piece `II`, averaged, with its explicit rate -/

/-- The `q` data constant of `II` (independent of `k`). -/
def Dq (t : ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  (cQ * (slobNorm t g0 * volume (Metric.closedBall (0 : R3) 1) ^ (2 / 3 : ℝ))) ^ (1 / 4 : ℝ) *
      ((kLow + wD t) * slobNorm t g0) ^ (3 / 4 : ℝ) +
    ∑ i, (cQD * (slobNorm t (g i) * volume (Metric.closedBall (0 : R3) 1) ^ (2 / 3 : ℝ))) ^
        (1 / 4 : ℝ) * (cD t * slobNorm t (g i)) ^ (3 / 4 : ℝ)

theorem rpow_three_quarter_le {t lam : ℝ} (_ht : 0 ≤ t) (hlam : 1 ≤ lam) :
    (lam ^ (1 - t)) ^ (3 / 4 : ℝ) ≤ lam ^ (1 - 3 * t / 4) := by
  rw [← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hlam (by nlinarith)

theorem rpow_quarter_mul_eq {t lam : ℝ} (hlam : 0 < lam) :
    lam ^ (1 / 4 : ℝ) * (lam ^ (1 - t)) ^ (3 / 4 : ℝ) = lam ^ (1 - 3 * t / 4) := by
  rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]; ring_nf

theorem qSum_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (k : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hs : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    qSum k g0 g ≤ Dq t g0 g * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - 3 * t / 4)) := by
  have hl : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hl0 : (0 : ℝ) < 2 ^ k := by positivity
  have hx : (0 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (1 - t) := by positivity
  have h34 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have h14 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  unfold qSum Dq
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · refine (eLpNorm_qLad_two_le ht0 ht1 k hρ hg0 hg0m hs0).trans ?_
    rw [show (kLow + wD t) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) * slobNorm t g0 =
        (kLow + wD t) * slobNorm t g0 * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) by ring,
      ENNReal.mul_rpow_of_nonneg _ _ h34, ENNReal.ofReal_rpow_of_nonneg hx h34, mul_assoc]
    gcongr
    exact rpow_three_quarter_le ht0.le hl
  · refine (eLpNorm_qLadD_two_le ht0 ht1 k hρ (hg i) (hgm i) (hs i) i).trans ?_
    rw [show cD t * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) * slobNorm t (g i) =
        cD t * slobNorm t (g i) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t)) by ring,
      ENNReal.mul_rpow_of_nonneg _ _ h34, ENNReal.ofReal_rpow_of_nonneg hx h34,
      ENNReal.mul_rpow_of_nonneg _ _ h14, ENNReal.ofReal_rpow_of_nonneg hl0.le h14,
      ← rpow_quarter_mul_eq (t := t) hl0, ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    ring

/-- The real sum bounding the rotation average of the `q`-side of `II`. -/
theorem sumII_le {t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε : ε ≤ 1 / 8) (hτ : 0 < τ) {K J : ℕ} (hKτ : (2 : ℝ) ^ K ≤ τ)
    {s : Finset ℕ} (hsK : s ⊆ Finset.range (K + 1))
    (hJ : habLev τ J ≤ 1) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hs : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    (∑ k ∈ s, ∑ j ∈ Finset.range (J + 1),
        if isI ε τ k j then 0 else
          ENNReal.ofReal (32 * (nuII τ j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
            qSum k g0 g * shellR τ J j) ≤
      Dq t g0 g * ENNReal.ofReal (rateII t τ) := by
  have hnn : ∀ k j, 0 ≤ (if isI ε τ k j then 0 else tR τ J t k j) := by
    intro k j; split_ifs
    · exact le_rfl
    · unfold tR nuII habLev; split_ifs <;> positivity
  calc _ ≤ ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1),
        Dq t g0 g * ENNReal.ofReal (if isI ε τ k j then 0 else tR τ J t k j) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
        by_cases h : isI ε τ k j
        · simp [h]
        · simp only [h, ↓reduceIte]
          have hsR : shellR τ J j = ENNReal.ofReal
              (if j < J then (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ) else τ⁻¹ ^ (1 / 2 : ℝ)) := by
            unfold shellR; split_ifs
            · rfl
            · exact ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
          rw [hsR, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          calc ENNReal.ofReal ((32 * (nuII τ j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ)) *
                qSum k g0 g * ENNReal.ofReal (if j < J then (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ)
                  else τ⁻¹ ^ (1 / 2 : ℝ))
              ≤ ENNReal.ofReal ((32 * (nuII τ j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ)) *
                (Dq t g0 g * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - 3 * t / 4))) *
                ENNReal.ofReal (if j < J then (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ)
                  else τ⁻¹ ^ (1 / 2 : ℝ)) := by
                gcongr; exact qSum_le ht0 ht1 k hρ hg0 hg0m hs0 hg hgm hs
            _ = _ := by
                unfold tR
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
                ring
    _ = Dq t g0 g * ENNReal.ofReal (∑ k ∈ s, ∑ j ∈ Finset.range (J + 1),
          (if isI ε τ k j then 0 else tR τ J t k j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun j _ => hnn k j,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hnn k j, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsK fun k _ _ =>
          Finset.sum_nonneg fun j _ => hnn k j) ?_
        exact sum_tR_le ht0 ht1 hε hτ hKτ hJ

/-- **Piece `II`, rotation-averaged, with its rate** (`4π 2^K ≤ τ/4`, `A(1) ≤ μ_J ≤ 1`):
`∫_U Yq ≤ Dq · rateII`, and `rateII t τ ≍ τ^{-3t/4} + τ^{-1/2}`. -/
theorem lintegral_rot_YqS_rate (F : HabFrame) {t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε : ε ≤ 1 / 8) (hτ : 0 < τ) {K J : ℕ} (hK : 4 * Real.pi * 2 ^ K ≤ τ / 4)
    {s : Finset ℕ} (hsK : s ⊆ Finset.range (K + 1))
    (hJ : habLev τ J ≤ 1) (hJlow : cutA ε 1 τ ≤ habLev τ J) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hs : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ U, YqS τ (F.map (rotU U)) s J ε g0 g ∂rotRho ≤
      Dq t g0 g * ENNReal.ofReal (rateII t τ) := by
  have hpi := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hKτ : (2 : ℝ) ^ K ≤ τ := by
    have : (0 : ℝ) ≤ 2 ^ K := by positivity
    nlinarith
  have hsτ : ∀ k ∈ s, 4 * Real.pi * 2 ^ k ≤ τ / 4 := fun k hk => le_trans (by
    have hkK := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hsK hk))
    gcongr
    norm_num) hK
  exact (lintegral_rot_YqS_le F hτ (by linarith) hsτ hJlow hg0 hg).trans
    (sumII_le ht0 ht1 hε hτ hKτ hsK hJ hρ hg0 hg0m hs0 hg hgm hs)

/-- **Piece `II`, rotation-averaged, all of the ladder** (`4π 2^K ≤ τ/4`). -/
theorem lintegral_rot_Yq_rate (F : HabFrame) {t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε : ε ≤ 1 / 8) (hτ : 0 < τ) {K J : ℕ} (hK : 4 * Real.pi * 2 ^ K ≤ τ / 4)
    (hJ : habLev τ J ≤ 1) (hJlow : cutA ε 1 τ ≤ habLev τ J) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hs : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ U, Yq τ (F.map (rotU U)) K J ε g0 g ∂rotRho ≤
      Dq t g0 g * ENNReal.ofReal (rateII t τ) :=
  lintegral_rot_YqS_rate F ht0 ht1 hε hτ hK subset_rfl hJ hJlow hρ hg0 hg0m hs0 hg hgm hs

/-! ### The `(τ, U)` average of `cutL2` (`λ ≍ τ`) -/

theorem measurable_cutL2_tau_rot (F : HabFrame) {ν : ℝ} {G : R3 → ℂ} (hG1 : Integrable G)
    (hG2 : MemLp G 2) (hGm : Measurable G) :
    Measurable fun q : ℝ × Rot => cutL2 q.1 (F.map (rotU q.2)) ν G := by
  have hh : Measurable fun ξ => ‖G ξ‖ₑ ^ 2 := hGm.eNorm.pow_const 2
  have hfm : Measurable (Function.uncurry fun (q : ℝ × Rot) (ξ : R3) =>
      HabermanAvgInterp3D.indTU F ν q.1 q.2 ξ * ‖G ξ‖ₑ ^ 2) :=
    (HabermanAvgInterp3D.measurable_indTU_TUX F ν).mul (hh.comp measurable_snd)
  have e : (fun q : ℝ × Rot => cutL2 q.1 (F.map (rotU q.2)) ν G) = fun q =>
      (∫⁻ ξ, HabermanAvgInterp3D.indTU F ν q.1 q.2 ξ * ‖G ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    funext q
    rw [cutL2_eq_rpow _ hG1 hG2]
    congr 1
    exact lintegral_congr fun ξ => lowSet_map_indicator q.1 ν F q.2 _ ξ
  rw [e]
  exact (hfm.lintegral_prod_right').pow_const _

/-- **Averaged `cutL2` over `τ ∈ [T, 2T]` and rotations** (`λ ≍ τ`):
`∫_τ ∫_U cutL2 ≤ T · (boxC a (2ν/λ)²)^{1/2} ‖G‖₂` for `G` on `λ/2 ≤ |2πξ|`, `T ≤ a|2πξ|`. -/
theorem lintegral_tau_rot_cutL2_le (F : HabFrame) {T ν a lam : ℝ} (hT : 0 < T) (ha : 1 ≤ a)
    (hν0 : 0 ≤ ν) (hlam : 0 < lam) {G : R3 → ℂ} (hG1 : Integrable G) (hG2 : MemLp G 2)
    (hGm : Measurable G) (hsupp : ∀ ξ, G ξ ≠ 0 → lam / 2 ≤ ‖freq ξ‖ ∧ T ≤ a * ‖freq ξ‖) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, cutL2 τ (F.map (rotU U)) ν G ∂rotRho ≤
      ENNReal.ofReal T * (ENNReal.ofReal (HabermanAvgInterp3D.boxC a * (2 * ν / lam) ^ 2) ^
        (1 / 2 : ℝ) * eLpNorm G 2 volume) := by
  set μ := (volume.restrict (Icc T (2 * T))).prod rotRho
  have hf := measurable_cutL2_tau_rot F (ν := ν) hG1 hG2 hGm
  rw [← lintegral_prod _ hf.aemeasurable]
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    Real.HolderConjugate.two_two hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hCS
  refine hCS.trans ?_
  have hμ : μ univ = ENNReal.ofReal T := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := rotRho), mul_one,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    congr 1; ring
  have hsq : ∫⁻ q, cutL2 q.1 (F.map (rotU q.2)) ν G ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (T * (HabermanAvgInterp3D.boxC a * (2 * ν / lam) ^ 2)) *
        ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
    rw [lintegral_prod _ (hf.pow_const _).aemeasurable]
    refine le_trans (le_of_eq ?_)
      (HabermanAvgInterp3D.lintegral_tau_rot_lowMod_le F hT ha hν0 hlam hGm hsupp)
    refine lintegral_congr fun τ => lintegral_congr fun U => ?_
    rw [ENNReal.rpow_two, cutL2_sq_eq _ hG1 hG2]
    rfl
  have hT0 : ENNReal.ofReal T ≠ 0 := by simpa using hT
  have hTt : ENNReal.ofReal T ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hμ]
  calc (∫⁻ q, cutL2 q.1 (F.map (rotU q.2)) ν G ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal T ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (T * (HabermanAvgInterp3D.boxC a * (2 * ν / lam) ^ 2)) *
          ∫⁻ ξ, ‖G ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal T ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by
        have hG : (∫⁻ ξ, ‖G ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) = eLpNorm G 2 volume := by
          rw [← eLpNorm_two_pow hG1.1, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        have hTT : ENNReal.ofReal T ^ (1 / 2 : ℝ) * ENNReal.ofReal T ^ (1 / 2 : ℝ) =
            ENNReal.ofReal T := by
          rw [← ENNReal.rpow_add _ _ hT0 hTt]; norm_num
        rw [ENNReal.ofReal_mul hT.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hG]
        calc ENNReal.ofReal T ^ (1 / 2 : ℝ) *
              ENNReal.ofReal (HabermanAvgInterp3D.boxC a * (2 * ν / lam) ^ 2) ^ (1 / 2 : ℝ) *
              eLpNorm G 2 volume * ENNReal.ofReal T ^ (1 / 2 : ℝ)
            = (ENNReal.ofReal T ^ (1 / 2 : ℝ) * ENNReal.ofReal T ^ (1 / 2 : ℝ)) *
              (ENNReal.ofReal (HabermanAvgInterp3D.boxC a * (2 * ν / lam) ^ 2) ^ (1 / 2 : ℝ) *
                eLpNorm G 2 volume) := by ring
          _ = _ := by rw [hTT]

theorem cutL2_mono {τ ν ν' : ℝ} (F : HabFrame) (h : ν ≤ ν') {G : R3 → ℂ} (hG1 : Integrable G)
    (hG2 : MemLp G 2) : cutL2 τ F ν G ≤ cutL2 τ F ν' G := by
  rw [cutL2_eq_rpow _ hG1 hG2, cutL2_eq_rpow _ hG1 hG2]
  have hsub : lowSet τ F ν ⊆ lowSet τ F ν' :=
    fun ξ (hξ : ξ ∈ lowSet τ F ν) => show ξ ∈ lowSet τ F ν' from le_trans hξ h
  refine ENNReal.rpow_le_rpow (lintegral_mono fun ξ => ?_) (by norm_num)
  exact indicator_le_indicator_of_subset hsub (fun ξ => zero_le) ξ

theorem measurable_qFac_tau_rot (F : HabFrame) (ν : ℝ) (k : ℕ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => qFac q.1 (F.map (rotU q.2)) ν k g0 g := by
  have h0 := measurable_cutL2_tau_rot F (ν := ν) (integrable_qG0 k hg0) (memLp_two_qG0 k hg0)
    (continuous_qG0 k hg0).measurable
  have hi := fun i => measurable_cutL2_tau_rot F (ν := ν) (integrable_qGi k hg i)
    (memLp_two_qGi k hg i) (continuous_qGi k hg i).measurable
  unfold qFac
  exact h0.add (Finset.measurable_sum _ fun i _ => hi i)

/-- **The `(τ, U)` average of the `q`-side factor of one `(k, j)` term** (`λ ≍ τ`; `k ≥ 1`,
`T/16 < π 2^k`). -/
theorem lintegral_tau_rot_qFac_le (F : HabFrame) {T ν : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) {k : ℕ}
    (hk : 1 ≤ k) (hkT : T ≤ 16 * (Real.pi * 2 ^ k)) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, qFac τ (F.map (rotU U)) ν k g0 g ∂rotRho ≤
      ENNReal.ofReal T * (ENNReal.ofReal (HabermanAvgInterp3D.boxC 16 *
        (2 * ν / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) * qSum k g0 g) := by
  have hlam : 0 < 2 * Real.pi * (2 : ℝ) ^ k := by positivity
  have hs : ∀ {G : R3 → ℂ}, (∀ ξ, G ξ ≠ 0 → qm k (((2 : ℝ) ^ k)⁻¹ • ξ) ≠ 0) →
      ∀ ξ, G ξ ≠ 0 → (2 * Real.pi * 2 ^ k) / 2 ≤ ‖freq ξ‖ ∧ T ≤ 16 * ‖freq ξ‖ := by
    intro G hG ξ hξ
    obtain ⟨h1, _⟩ := freq_bounds_of_qmF_ne_zero hk (hG ξ hξ)
    refine ⟨h1, hkT.trans ?_⟩
    have : Real.pi * 2 ^ k = (2 * Real.pi * 2 ^ k) / 2 := by ring
    rw [this]; linarith
  have hs0 : ∀ ξ, qG0 k g0 ξ ≠ 0 → qm k (((2 : ℝ) ^ k)⁻¹ • ξ) ≠ 0 :=
    fun ξ h h' => h (by simp [qG0, h'])
  have hsi : ∀ i ξ, qGi k g i ξ ≠ 0 → qm k (((2 : ℝ) ^ k)⁻¹ • ξ) ≠ 0 :=
    fun i ξ h h' => h (by simp [qGi, dMul, h'])
  have m0 := measurable_cutL2_tau_rot F (ν := ν) (integrable_qG0 k hg0) (memLp_two_qG0 k hg0)
    (continuous_qG0 k hg0).measurable
  have mi := fun i => measurable_cutL2_tau_rot F (ν := ν) (integrable_qGi k hg i)
    (memLp_two_qGi k hg i) (continuous_qGi k hg i).measurable
  have m0U : ∀ τ, Measurable fun U : Rot => cutL2 τ (F.map (rotU U)) ν (qG0 k g0) := fun τ =>
    measurable_cutL2_rot F (integrable_qG0 k hg0) (memLp_two_qG0 k hg0)
      (continuous_qG0 k hg0).measurable
  have miU : ∀ i τ, Measurable fun U : Rot => cutL2 τ (F.map (rotU U)) ν (qGi k g i) :=
    fun i τ => measurable_cutL2_rot F (integrable_qGi k hg i) (memLp_two_qGi k hg i)
      (continuous_qGi k hg i).measurable
  have hinner : ∀ τ, ∫⁻ U, qFac τ (F.map (rotU U)) ν k g0 g ∂rotRho =
      ∫⁻ U, cutL2 τ (F.map (rotU U)) ν (qG0 k g0) ∂rotRho +
        ∑ i, ∫⁻ U, cutL2 τ (F.map (rotU U)) ν (qGi k g i) ∂rotRho := by
    intro τ
    unfold qFac
    rw [lintegral_add_left (m0U τ), lintegral_finsetSum _ fun i _ => miU i τ]
  simp_rw [hinner]
  have mτ0 : Measurable fun τ : ℝ => ∫⁻ U, cutL2 τ (F.map (rotU U)) ν (qG0 k g0) ∂rotRho :=
    m0.lintegral_prod_right'
  have mτi : ∀ i, Measurable fun τ : ℝ =>
      ∫⁻ U, cutL2 τ (F.map (rotU U)) ν (qGi k g i) ∂rotRho := fun i => (mi i).lintegral_prod_right'
  rw [lintegral_add_left mτ0, lintegral_finsetSum _ fun i _ => mτi i]
  unfold qSum
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · rw [← eLpNorm_qG0_eq k hg0]
    exact lintegral_tau_rot_cutL2_le F hT (by norm_num) hν0 hlam (integrable_qG0 k hg0)
      (memLp_two_qG0 k hg0) (continuous_qG0 k hg0).measurable (hs hs0)
  · rw [← eLpNorm_qGi_eq k hg i]
    exact lintegral_tau_rot_cutL2_le F hT (by norm_num) hν0 hlam (integrable_qGi k hg i)
      (memLp_two_qGi k hg i) (continuous_qGi k hg i).measurable (hs (hsi i))

/-! ### The band `λ ≍ τ` of `II`: pointwise domination by a `τ`-uniform sum -/

/-- The ladder steps of the band at window `[T, 2T]`, up to `Km`. -/
def bandS (T : ℝ) (Km : ℕ) : Finset ℕ :=
  (Finset.range (Km + 1)).filter fun k => T / 4 < 4 * Real.pi * 2 ^ k

/-- The `q`-cut modulation of shell `j`, uniform over `τ ≤ 2T`. -/
def nuB (T : ℝ) (j : ℕ) : ℝ := nuII (2 * T) j

/-- The shell factor of shell `j`, uniform over `τ ≥ T`. -/
def sB (T : ℝ) (j : ℕ) : ℝ := (16 * 2 ^ j / T ^ 2) ^ (1 / 2 : ℝ)

/-- The `τ`-uniform dominating sum of the band. -/
def Yb (τ T : ℝ) (F : HabFrame) (Km Jm : ℕ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1),
    qFac τ F (nuB T j) k g0 g * ENNReal.ofReal (sB T j)

theorem qFac_mono {τ ν ν' : ℝ} (F : HabFrame) (h : ν ≤ ν') (k : ℕ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    qFac τ F ν k g0 g ≤ qFac τ F ν' k g0 g := by
  unfold qFac
  exact add_le_add (cutL2_mono F h (integrable_qG0 k hg0) (memLp_two_qG0 k hg0))
    (Finset.sum_le_sum fun i _ => cutL2_mono F h (integrable_qGi k hg i) (memLp_two_qGi k hg i))

theorem shellR_le_sB {τ T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) {J j : ℕ} (hjJ : j ≤ J)
    (hJ2 : habLev τ J ≤ 2) : shellR τ J j ≤ ENNReal.ofReal (sB T j) := by
  have hτ : 0 < τ := hT.trans_le hTτ
  have hμ : 0 < habLev τ j := by unfold habLev; positivity
  have e : 2 / (τ * habLev τ j) = 16 * 2 ^ j / τ ^ 2 := by
    unfold habLev; field_simp; ring
  have hmono : (16 * 2 ^ j / τ ^ 2) ^ (1 / 2 : ℝ) ≤ sB T j := by
    unfold sB
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    gcongr
  unfold shellR
  split_ifs with h
  · rw [e]; exact ENNReal.ofReal_le_ofReal hmono
  · have hjJ' : j = J := le_antisymm hjJ (not_lt.mp h)
    subst hjJ'
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hmono)
    rw [← e]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [inv_eq_one_div, div_le_div_iff₀ hτ (by positivity)]
    nlinarith

/-- **The band of `II` is dominated by `Yb`** for `τ ∈ [T, 2T]`, `K ≤ Km`, `J ≤ Jm`,
`habLev τ J ≤ 2`. -/
theorem YqS_band_le_Yb {τ T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) (hτT : τ ≤ 2 * T) (F : HabFrame)
    {K J Km Jm : ℕ} (hK : K ≤ Km) (hJ : J ≤ Jm) (hJ2 : habLev τ J ≤ 2) (ε : ℝ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    YqS τ F ((Finset.range (K + 1)).filter fun k => τ / 4 < 4 * Real.pi * 2 ^ k) J ε g0 g ≤
      Yb τ T F Km Jm g0 g := by
  have hτ : 0 < τ := hT.trans_le hTτ
  unfold YqS Yb
  have hsub : ((Finset.range (K + 1)).filter fun k => τ / 4 < 4 * Real.pi * 2 ^ k) ⊆
      bandS T Km := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [bandS, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by linarith [hk.2]⟩
  refine le_trans (Finset.sum_le_sum fun k _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le)
  refine le_trans (Finset.sum_le_sum fun j hj => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hJ))
      fun _ _ _ => zero_le)
  have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  split_ifs
  · exact zero_le
  · have hν : nuII τ j ≤ nuB T j := by
      unfold nuB nuII habLev
      have := Real.pi_pos
      have h1 : τ / (8 * 2 ^ j) ≤ 2 * T / (8 * 2 ^ j) := by gcongr
      nlinarith
    exact mul_le_mul' (qFac_mono F hν k hg0 hg) (shellR_le_sB hT hTτ hjJ hJ2)

/-! ### The band of `II`: its `(τ, U)` average and rate -/

section RateB

open Real

/-- The band term, `ν = (1+4π) (2T)/(8·2^j)`, `λ = 2^k`. -/
theorem band_term_eq {t T b : ℝ} (hT : 0 < T) (hb : 0 ≤ b) (k j : ℕ) :
    (b * (2 * ((2 * T) / (8 * 2 ^ j) + 4 * π * ((2 * T) / (8 * 2 ^ j))) /
        (2 * π * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) *
        (16 * 2 ^ j / T ^ 2) ^ (1 / 2 : ℝ) =
      b ^ (1 / 2 : ℝ) * (1 + 4 * π) / π * (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j *
        ((2 : ℝ) ^ k) ^ (-(3 * t / 4))) := by
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hz : 0 ≤ 2 * ((2 * T) / (8 * 2 ^ j) + 4 * π * ((2 * T) / (8 * 2 ^ j))) /
      (2 * π * 2 ^ k) := by positivity
  rw [Real.mul_rpow hb (by positivity), ← Real.sqrt_eq_rpow (_ ^ 2), Real.sqrt_sq hz,
    show (1 - 3 * t / 4) = 1 + (-(3 * t / 4)) by ring, Real.rpow_add hl, Real.rpow_one,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hj.le,
    ← Real.sqrt_eq_rpow (T ^ 2), Real.sqrt_sq hT.le,
    show (16 : ℝ) ^ (1 / 2 : ℝ) = 4 by
      rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← pow_rpow_swap (by norm_num), Real.rpow_neg hj.le]
  obtain ⟨s, hs_def⟩ : ∃ s, s = ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have e : (2 : ℝ) ^ j = s * s := by rw [hs_def, ← Real.rpow_add hj]; norm_num
  have hs : s ≠ 0 := by rw [hs_def]; positivity
  have hlk : ((2 : ℝ) ^ k) ^ (-(3 * t / 4)) ≠ 0 := by positivity
  generalize ((2 : ℝ) ^ k) ^ (-(3 * t / 4)) = u at hlk ⊢
  generalize b ^ (1 / 2 : ℝ) = c
  rw [← hs_def, e]
  have hl' : (2 : ℝ) ^ k ≠ 0 := hl.ne'
  generalize (2 : ℝ) ^ k = l at hl' ⊢
  field_simp
  ring

theorem band_decay_le {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) {k : ℕ}
    (hk : T / (16 * π) ≤ 2 ^ k) :
    ((2 : ℝ) ^ k) ^ (-(3 * t / 4)) ≤
      (T / (16 * π)) ^ (-(3 * t / 8)) * ((2 : ℝ) ^ (-(3 * t / 8))) ^ k := by
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  rw [show -(3 * t / 4) = -(3 * t / 8) + -(3 * t / 8) by ring, Real.rpow_add hl,
    ← pow_rpow_swap (by norm_num)]
  have hz : -(3 * t / 8) ≤ 0 := by linarith
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hk hz)
    (by positivity)

/-- The rate of the band of `II`: `≍ T^{-3t/8}`. -/
def rateB (t T : ℝ) : ℝ :=
  HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) * (1 + 4 * π) / π * (T / (16 * π)) ^ (-(3 * t / 8)) *
    ((1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * (1 / (1 - (2 : ℝ) ^ (-(3 * t / 8)))))

/-- The real factor of the band term `(k, j)`. -/
def tB (t T : ℝ) (k j : ℕ) : ℝ :=
  (HabermanAvgInterp3D.boxC 16 * (2 * nuB T j / (2 * π * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
    ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) * sB T j

theorem sum_tB_le {t T : ℝ} (ht : 0 < t) (hT : 0 < T) (Km Jm : ℕ) :
    ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), tB t T k j ≤ rateB t T := by
  have hpi := Real.pi_pos
  have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by unfold HabermanAvgInterp3D.boxC; norm_num
  set c0 := HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) * (1 + 4 * π) / π
  set L := (T / (16 * π)) ^ (-(3 * t / 8))
  set r2 := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  set r3 := (2 : ℝ) ^ (-(3 * t / 8))
  have hc0 : 0 ≤ c0 := by positivity
  have hL : 0 ≤ L := by positivity
  have hr2 : r2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr3 : r3 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr20 : 0 ≤ r2 := by positivity
  have hr30 : 0 ≤ r3 := by positivity
  have hterm : ∀ k ∈ bandS T Km, ∀ j, tB t T k j ≤ c0 * L * (r2 ^ j * r3 ^ k) := by
    intro k hk j
    have hk' : T / (16 * π) ≤ 2 ^ k := by
      simp only [bandS, Finset.mem_filter] at hk
      rw [div_le_iff₀ (by positivity)]; linarith [hk.2]
    unfold tB nuB nuII habLev
    rw [show (2 : ℝ) * T / (8 * 2 ^ j) = (2 * T) / (8 * 2 ^ j) by ring]
    unfold sB
    rw [band_term_eq hT hb k j]
    have hd := band_decay_le ht.le hT hk'
    calc HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) * (1 + 4 * π) / π *
          (r2 ^ j * ((2 : ℝ) ^ k) ^ (-(3 * t / 4)))
        ≤ c0 * (r2 ^ j * (L * r3 ^ k)) := by gcongr
      _ = c0 * L * (r2 ^ j * r3 ^ k) := by ring
  calc ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), tB t T k j
      ≤ ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), c0 * L * (r2 ^ j * r3 ^ k) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j _ => hterm k hk j
    _ = c0 * L * ((∑ j ∈ Finset.range (Jm + 1), r2 ^ j) * ∑ k ∈ bandS T Km, r3 ^ k) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ ≤ c0 * L * ((1 / (1 - r2)) * (1 / (1 - r3))) := by
        have h1 := geom_range_le hr20 hr2 (Jm + 1)
        have h2 : ∑ k ∈ bandS T Km, r3 ^ k ≤ 1 / (1 - r3) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity).trans (geom_range_le hr30 hr3 (Km + 1))
        have : 0 ≤ ∑ k ∈ bandS T Km, r3 ^ k := Finset.sum_nonneg fun _ _ => by positivity
        have : 0 ≤ 1 / (1 - r2) := by rw [one_div_nonneg]; linarith
        gcongr
    _ = rateB t T := by unfold rateB; ring


theorem tB_nonneg (t : ℝ) {T : ℝ} (hT : 0 < T) (k j : ℕ) : 0 ≤ tB t T k j := by
  have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by unfold HabermanAvgInterp3D.boxC; norm_num
  unfold tB sB
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hb (sq_nonneg _)) _)
    (by positivity)) (by positivity)

/-- **The band of `II`, `(τ, U)`-averaged over `τ ∈ [T, 2T]`**, with the rate
`rateB ≍ T^{-3t/8}`. -/
theorem lintegral_tau_rot_Yb_rate (F : HabFrame) {t T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hT : 16 * π ≤ T) (Km Jm : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hs : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Yb τ T (F.map (rotU U)) Km Jm g0 g ∂rotRho ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateB t T)) := by
  have hpi := Real.pi_pos
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hm : ∀ ν k, Measurable fun q : ℝ × Rot => qFac q.1 (F.map (rotU q.2)) ν k g0 g :=
    fun ν k => measurable_qFac_tau_rot F ν k hg0 hg
  have hmU : ∀ τ ν k, Measurable fun U : Rot => qFac τ (F.map (rotU U)) ν k g0 g :=
    fun τ ν k => (hm ν k).comp (f := fun U : Rot => ((τ, U) : ℝ × Rot)) measurable_prodMk_left
  have hmT : ∀ ν k, Measurable fun τ : ℝ => ∫⁻ U, qFac τ (F.map (rotU U)) ν k g0 g ∂rotRho :=
    fun ν k => (hm ν k).lintegral_prod_right' (ν := rotRho)
  have hinner : ∀ τ, ∫⁻ U, Yb τ T (F.map (rotU U)) Km Jm g0 g ∂rotRho =
      ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1),
        (∫⁻ U, qFac τ (F.map (rotU U)) (nuB T j) k g0 g ∂rotRho) * ENNReal.ofReal (sB T j) := by
    intro τ
    unfold Yb
    rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun j _ =>
      (hmU τ _ k).mul_const _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_finsetSum _ fun j _ => (hmU τ _ k).mul_const _]
    exact Finset.sum_congr rfl fun j _ => lintegral_mul_const _ (hmU τ _ k)
  simp_rw [hinner]
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun j _ =>
    (hmT _ k).mul_const _]
  have hterm : ∀ k ∈ bandS T Km, ∀ j, ∫⁻ τ in Icc T (2 * T),
      (∫⁻ U, qFac τ (F.map (rotU U)) (nuB T j) k g0 g ∂rotRho) * ENNReal.ofReal (sB T j) ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (tB t T k j)) := by
    intro k hk j
    simp only [bandS, Finset.mem_filter] at hk
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; have := hk.2; simp only [pow_zero, mul_one] at this; linarith
      · exact h
    have hkT : T ≤ 16 * (π * 2 ^ k) := by linarith [hk.2]
    rw [lintegral_mul_const _ (hmT _ k)]
    have hnu : 0 ≤ nuB T j := by unfold nuB nuII habLev; positivity
    calc (∫⁻ τ in Icc T (2 * T), ∫⁻ U, qFac τ (F.map (rotU U)) (nuB T j) k g0 g ∂rotRho) *
          ENNReal.ofReal (sB T j)
        ≤ ENNReal.ofReal T * (ENNReal.ofReal (HabermanAvgInterp3D.boxC 16 *
            (2 * nuB T j / (2 * π * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
            (Dq t g0 g * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - 3 * t / 4)))) *
            ENNReal.ofReal (sB T j) := by
          gcongr
          refine (lintegral_tau_rot_qFac_le F hT0 hnu hk1 hkT hg0 hg).trans ?_
          gcongr
          exact qSum_le ht0 ht1 k hρ hg0 hg0m hs0 hg hgm hs
      _ = ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (tB t T k j)) := by
          have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by
            unfold HabermanAvgInterp3D.boxC; norm_num
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          unfold tB
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
  calc _ ≤ ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1),
        ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (tB t T k j)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [lintegral_finsetSum _ fun j _ => (hmT _ k).mul_const _]
        exact Finset.sum_le_sum fun j _ => hterm k hk j
    _ = ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (∑ k ∈ bandS T Km,
          ∑ j ∈ Finset.range (Jm + 1), tB t T k j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
          tB_nonneg t hT0 k j, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => tB_nonneg t hT0 k j, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact sum_tB_le ht0 hT0 Km Jm

end RateB


/-! ### Piece `II` assembled: low part plus band, `(τ, U)`-averaged -/

section AssembleII

open Real

/-- `lintegral_rot_YqS_rate` for any set of low ladder steps (no top step needed). -/
theorem lintegral_rot_YqS_rate_of_low (F : HabFrame) {t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε : ε ≤ 1 / 8) (hτ : 0 < τ) {s : Finset ℕ} (hs : ∀ k ∈ s, 4 * π * 2 ^ k ≤ τ / 4) {J : ℕ}
    (hJ : habLev τ J ≤ 1) (hJlow : cutA ε 1 τ ≤ habLev τ J) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hsg : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ U, YqS τ (F.map (rotU U)) s J ε g0 g ∂rotRho ≤
      Dq t g0 g * ENNReal.ofReal (rateII t τ) := by
  rcases s.eq_empty_or_nonempty with h | hne
  · subst h; simp [YqS]
  · refine lintegral_rot_YqS_rate F ht0 ht1 hε hτ (hs _ (s.max'_mem hne)) ?_ hJ hJlow hρ
      hg0 hg0m hs0 hg hgm hsg
    intro k hk
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (s.le_max' k hk))

theorem rateII_nonneg {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) : 0 ≤ rateII t τ := by
  have hpi := Real.pi_pos
  have r1 : (1 / 2 : ℝ) ^ (1 / 64 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have r2 : (1 / 2 : ℝ) ^ (1 / 16 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h1 : 0 ≤ 1 / (1 - (1 / 2 : ℝ) ^ (1 / 64 : ℝ)) := by rw [one_div_nonneg]; linarith
  have h2 : 0 ≤ 1 / (1 - (1 / 2 : ℝ) ^ (1 / 16 : ℝ)) := by rw [one_div_nonneg]; linarith
  have h3 : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-(3 * t / 4))) := by
    rw [one_div_nonneg]
    have : (2 : ℝ) ^ (-(3 * t / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith)
    linarith
  unfold rateII
  have := Real.rpow_nonneg hτ (-(3 * t / 4))
  have := Real.rpow_nonneg (inv_nonneg.2 hτ) (1 / 2 : ℝ)
  positivity

theorem rateB_nonneg {t T : ℝ} (ht : 0 < t) (hT : 0 ≤ T) : 0 ≤ rateB t T := by
  have hpi := Real.pi_pos
  have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by unfold HabermanAvgInterp3D.boxC; norm_num
  have r2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have r3 : (2 : ℝ) ^ (-(3 * t / 8)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [one_div_nonneg]; linarith
  have h3 : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-(3 * t / 8))) := by rw [one_div_nonneg]; linarith
  have := Real.rpow_nonneg hb (1 / 2 : ℝ)
  have := Real.rpow_nonneg (div_nonneg hT (by positivity : (0 : ℝ) ≤ 16 * π)) (-(3 * t / 8))
  unfold rateB
  positivity

theorem rateII_anti {t T τ : ℝ} (ht : 0 ≤ t) (hT : 0 < T) (hTτ : T ≤ τ) :
    rateII t τ ≤ rateII t T := by
  have hpi := Real.pi_pos
  have r1 : (1 / 2 : ℝ) ^ (1 / 64 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have r2 : (1 / 2 : ℝ) ^ (1 / 16 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h1 : 0 ≤ 1 / (1 - (1 / 2 : ℝ) ^ (1 / 64 : ℝ)) := by rw [one_div_nonneg]; linarith
  have h2 : 0 ≤ 1 / (1 - (1 / 2 : ℝ) ^ (1 / 16 : ℝ)) := by rw [one_div_nonneg]; linarith
  have h3 : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-(3 * t / 4))) := by
    rw [one_div_nonneg]
    have : (2 : ℝ) ^ (-(3 * t / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith)
    linarith
  have ha : τ ^ (-(3 * t / 4)) ≤ T ^ (-(3 * t / 4)) :=
    Real.rpow_le_rpow_of_nonpos hT hTτ (by linarith)
  have hb : τ⁻¹ ^ (1 / 2 : ℝ) ≤ T⁻¹ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (inv_nonneg.2 (hT.trans_le hTτ).le) (inv_anti₀ hT hTτ) (by norm_num)
  unfold rateII
  gcongr

theorem measurable_Yb_tau_rot (F : HabFrame) (T : ℝ) (Km Jm : ℕ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => Yb q.1 T (F.map (rotU q.2)) Km Jm g0 g := by
  unfold Yb
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ =>
    (measurable_qFac_tau_rot F _ k hg0 hg).mul_const _

/-- **Piece `II`, `(τ, U)`-averaged over `τ ∈ [T, 2T]`, every ladder step**: the `τ`-dependent
cut-offs `K τ ≤ Km`, `J τ ≤ Jm` are arbitrary, with `habLev τ (J τ) ≤ 1` and
`cutA ε 1 τ ≤ habLev τ (J τ)`. Rate `rateII t T + rateB t T ≍ T^{-3t/8} + T^{-1/2}`. -/
theorem lintegral_tau_rot_Yq_rate (F : HabFrame) {t ε T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε : ε ≤ 1 / 8) (hT : 16 * π ≤ T) (K J : ℝ → ℕ) (Km Jm : ℕ)
    (hK : ∀ τ ∈ Icc T (2 * T), K τ ≤ Km) (hJm : ∀ τ ∈ Icc T (2 * T), J τ ≤ Jm)
    (hJ : ∀ τ ∈ Icc T (2 * T), habLev τ (J τ) ≤ 1)
    (hJlow : ∀ τ ∈ Icc T (2 * T), cutA ε 1 τ ≤ habLev τ (J τ)) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hsg : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Yq τ (F.map (rotU U)) (K τ) (J τ) ε g0 g ∂rotRho ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T + rateB t T)) := by
  have hpi := Real.pi_pos
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hbm : Measurable fun τ => ∫⁻ U, Yb τ T (F.map (rotU U)) Km Jm g0 g ∂rotRho :=
    (measurable_Yb_tau_rot F T Km Jm hg0 hg).lintegral_prod_right' (ν := rotRho)
  have hpt : ∀ τ ∈ Icc T (2 * T),
      ∫⁻ U, Yq τ (F.map (rotU U)) (K τ) (J τ) ε g0 g ∂rotRho ≤
        (∫⁻ U, YqS τ (F.map (rotU U)) ((Finset.range (K τ + 1)).filter
          fun k => ¬ τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g ∂rotRho) +
        ∫⁻ U, Yb τ T (F.map (rotU U)) Km Jm g0 g ∂rotRho := by
    intro τ hτ
    have hYbU : Measurable fun U : Rot => Yb τ T (F.map (rotU U)) Km Jm g0 g :=
      (measurable_Yb_tau_rot F T Km Jm hg0 hg).comp
        (f := fun U : Rot => ((τ, U) : ℝ × Rot)) measurable_prodMk_left
    have key : ∀ U : Rot, Yq τ (F.map (rotU U)) (K τ) (J τ) ε g0 g ≤
        YqS τ (F.map (rotU U)) ((Finset.range (K τ + 1)).filter
          fun k => ¬ τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g +
        Yb τ T (F.map (rotU U)) Km Jm g0 g := by
      intro U
      have hb := YqS_band_le_Yb hT0 hτ.1 hτ.2 (F.map (rotU U)) (hK τ hτ) (hJm τ hτ)
        ((hJ τ hτ).trans (by norm_num)) ε hg0 hg
      have heq : Yq τ (F.map (rotU U)) (K τ) (J τ) ε g0 g =
          YqS τ (F.map (rotU U)) ((Finset.range (K τ + 1)).filter
            fun k => ¬ τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g +
          YqS τ (F.map (rotU U)) ((Finset.range (K τ + 1)).filter
            fun k => τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g := by
        unfold Yq YqS
        refine Eq.trans ?_ (add_comm _ _)
        exact (Finset.sum_filter_add_sum_filter_not (Finset.range (K τ + 1))
          (fun k => τ / 4 < 4 * π * 2 ^ k) (fun k => ∑ j ∈ Finset.range (J τ + 1),
            if isI ε τ k j then (0 : ℝ≥0∞) else
              qFac τ (F.map (rotU U)) (nuII τ j) k g0 g * shellR τ (J τ) j)).symm
      rw [heq]
      exact add_le_add le_rfl hb
    exact (lintegral_mono key).trans (lintegral_add_right' _ hYbU.aemeasurable).le
  have hlow : ∀ τ ∈ Icc T (2 * T), (∫⁻ U, YqS τ (F.map (rotU U)) ((Finset.range (K τ + 1)).filter
      fun k => ¬ τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g ∂rotRho) ≤
      Dq t g0 g * ENNReal.ofReal (rateII t T) := by
    intro τ hτ
    have hτ0 : 0 < τ := hT0.trans_le hτ.1
    refine (lintegral_rot_YqS_rate_of_low F ht0 ht1 hε hτ0 (fun k hk => ?_) (hJ τ hτ)
      (hJlow τ hτ) hρ hg0 hg0m hs0 hg hgm hsg).trans ?_
    · exact not_lt.mp (Finset.mem_filter.1 hk).2
    · gcongr
      exact rateII_anti ht0.le hT0 hτ.1
  calc ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Yq τ (F.map (rotU U)) (K τ) (J τ) ε g0 g ∂rotRho
      ≤ ∫⁻ τ in Icc T (2 * T), (Dq t g0 g * ENNReal.ofReal (rateII t T) +
          ∫⁻ U, Yb τ T (F.map (rotU U)) Km Jm g0 g ∂rotRho) :=
        setLIntegral_mono' measurableSet_Icc fun τ hτ =>
          (hpt τ hτ).trans (add_le_add (hlow τ hτ) le_rfl)
    _ = ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T)) +
          ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Yb τ T (F.map (rotU U)) Km Jm g0 g ∂rotRho := by
        rw [lintegral_add_right' _ hbm.aemeasurable, setLIntegral_const, Real.volume_Icc,
          show 2 * T - T = T by ring, mul_comm]
    _ ≤ ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T)) +
          ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateB t T)) := by
        gcongr
        exact lintegral_tau_rot_Yb_rate F ht0 ht1 hT Km Jm hρ hg0 hg0m hs0 hg hgm hsg
    _ = _ := by
        rw [ENNReal.ofReal_add (rateII_nonneg ht0.le hT0.le) (rateB_nonneg ht0 hT0.le), mul_add,
          mul_add]

end AssembleII

end MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
