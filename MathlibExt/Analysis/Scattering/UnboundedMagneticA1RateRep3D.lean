/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D

/-!
# Row c4 on represented `q`-data: the A1 rate corollary without `HabA2Sq`

`habStep2Bound_rate_rep` is `habStep2Bound_rate` run on `habStep2Bound_block_rep`: the three
`q`-data of Step 0 and of the bilinear form (`stepZeroD0 … = Σ Aⱼ² + g₀` and the vector parts)
are replaced by any data `(d₀, d)` that pair with every test function as they do
(`StepZeroRep`), and the bounds `HabRepNorms` are on those data. The named input `HabA2Sq` (not
provable for `s < 1/2`) is gone; `HabA2Block` (A2's block export) stays a NAMED OPEN input.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D

open MeasureTheory Set Metric LineDeriv
open scoped ENNReal NNReal SchwartzMap ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D

theorem habD0r_le_rate {s t T Mc : ℝ} {CA CQ : ℝ≥0∞} (hCA : CA ≠ ⊤) (hCQ : CQ ≠ ⊤) (ht0 : 0 < t)
    (hT : 1 ≤ T) (hMc : 0 ≤ Mc) {P₁ P₂ : MagPot} {d0 : R3 → ℂ} {dg : Fin 3 → R3 → ℂ}
    (nAd : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≤ ENNReal.ofReal Mc)
    (nZ : slobNorm t d0 ≤ ENNReal.ofReal Mc)
    (ngd : ∀ j, slobNorm t (dg j) ≤ ENNReal.ofReal Mc) :
    habD0r s t CA CQ T P₁ P₂ d0 dg + 1 ≤
      ENNReal.ofReal (CA.toReal * ((6 : ℕ) * Mc) + CQ.toReal * ((4 : ℕ) * Mc) + 1) := by
  have hr := ofReal_rpow_neg_le_one (r := avgRate t) hT (avgRate_pos ht0).le
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_toReal_mul hCA,
    ofReal_toReal_mul hCQ, ofReal_nat_mul, ofReal_nat_mul]
  unfold habD0r
  gcongr ?_ + ?_ + 1
  · rw [← Finset.mul_sum]
    calc 2 * (CA * ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x))
        ≤ 2 * (CA * (3 * ENNReal.ofReal Mc)) := by gcongr; exact sum3_le nAd
      _ = CA * (((6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc) := by push_cast; ring
  · calc CQ * ENNReal.ofReal (T ^ (-avgRate t)) *
          (slobNorm t d0 + ∑ j, slobNorm t (dg j))
        ≤ CQ * 1 * (ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc) := by
          gcongr
          exact sum3_le ngd
      _ = CQ * (((4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc) := by push_cast; ring

theorem habDBr_le_rate {s t T Mc e₀ : ℝ} {CA CQ CZ : ℝ≥0∞} (hCA : CA ≠ ⊤) (hCQ : CQ ≠ ⊤)
    (hCZ : CZ ≠ ⊤) (he₀ : 0 ≤ e₀) (hT : 0 < T) (hMc : 0 ≤ Mc) {P : MagPot} {d0 : R3 → ℂ} {dg : Fin 3 → R3 → ℂ}
    (hsm : ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal e₀)
    (nZ : slobNorm t d0 ≤ ENNReal.ofReal Mc)
    (ncg : ∀ j, slobNorm t (dg j) ≤ ENNReal.ofReal Mc) :
    habDBr s t CA CQ CZ T P d0 dg ≤ ENNReal.ofReal (CA.toReal * ((2 : ℕ) * e₀) +
      CQ.toReal * (T ^ (-avgRate t) * ((4 : ℕ) * Mc)) + CZ.toReal * e₀) := by
  have hu : 0 ≤ T ^ (-avgRate t) := Real.rpow_nonneg hT.le _
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_toReal_mul hCA,
    ofReal_toReal_mul hCQ, ofReal_toReal_mul hCZ, ofReal_nat_mul, ENNReal.ofReal_mul hu,
    ofReal_nat_mul]
  unfold habDBr
  gcongr ?_ + ?_ + ?_
  · rw [← Finset.mul_sum]
    calc 2 * (CA * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))) ≤ 2 * (CA * ENNReal.ofReal e₀) := by
          gcongr
      _ = CA * (((2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal e₀) := by push_cast; ring
  · calc CQ * ENNReal.ofReal (T ^ (-avgRate t)) * (slobNorm t d0 +
          ∑ j, slobNorm t (dg j))
        ≤ CQ * ENNReal.ofReal (T ^ (-avgRate t)) * (ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc) := by
          gcongr
          exact sum3_le ncg
      _ = CQ * (ENNReal.ofReal (T ^ (-avgRate t)) * (((4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc)) := by
          push_cast; ring
  · gcongr

/-- The `W^{t,3}` bounds of the represented `q`-data (`StepZeroRep`) of the difference pair and of
the two conjugate pairs, all by `Mc`. They replace `HabA2Sq`. -/
def HabRepNorms (t Mc : ℝ) (d0d : R3 → ℂ) (dgd : Fin 3 → R3 → ℂ) (d0c₁ : R3 → ℂ)
    (dgc₁ : Fin 3 → R3 → ℂ) (d0c₂ : R3 → ℂ) (dgc₂ : Fin 3 → R3 → ℂ) : Prop :=
  slobNorm t d0d ≤ ENNReal.ofReal Mc ∧ (∀ j, slobNorm t (dgd j) ≤ ENNReal.ofReal Mc) ∧
  slobNorm t d0c₁ ≤ ENNReal.ofReal Mc ∧ (∀ j, slobNorm t (dgc₁ j) ≤ ENNReal.ofReal Mc) ∧
  slobNorm t d0c₂ ≤ ENNReal.ofReal Mc ∧ (∀ j, slobNorm t (dgc₂ j) ≤ ENNReal.ofReal Mc)

set_option maxHeartbeats 1000000 in
-- one declaration threads about forty bounds through the block theorem
set_option linter.unusedVariables false in
/-- **Row c4 on represented `q`-data: the A1 rate corollary (input `HabA2Block` OPEN).** As
`habStep2Bound_rate`, with `HabA2Sq` replaced by any represented data `StepZeroRep` and their
bounds `HabRepNorms`. -/
theorem habStep2Bound_rate_rep {s : ℝ} (h2 : 1 / 3 < s) (hs1 : s ≤ 1) {R₀ : ℝ} (hR₀ : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {t : ℝ}, 0 < t → t < 1 → ∀ {Mc : ℝ}, 0 ≤ Mc →
    ∃ C₁ C₂ c₀ c₁ T₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ T₀ ∧
      ∀ {P₁ P₂ : MagPot} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
        (hAs₁ : ∀ j x, 1 / 2 < ‖x‖ → P₁.A j x = 0) (hAs₂ : ∀ j x, 1 / 2 < ‖x‖ → P₂.A j x = 0)
        (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
        (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
        {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
        (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
        (hψb : ∀ x, ‖ψ x‖ ≤ 1)
        (hAm₁ : ∀ j, Measurable (P₁.A j)) (hAm₂ : ∀ j, Measurable (P₂.A j))
        {rq Rq : ℝ} (hd₁ : HabAqData 1 P₁.g0 P₁.g) (hd₂ : HabAqData 1 P₂.g0 P₂.g)
        (hrR : rq < Rq) (hRq : Rq ≤ 2)
        (hv0₁ : ∀ x, rq < ‖x‖ → P₁.g0 x = 0) (hv₁ : ∀ j x, rq < ‖x‖ → P₁.g j x = 0)
        (hv0₂ : ∀ x, rq < ‖x‖ → P₂.g0 x = 0) (hv₂ : ∀ j x, rq < ‖x‖ → P₂.g j x = 0)
        (hN : HabRateNorms s t Mc P₁ P₂)
        {d0d : R3 → ℂ} {dgd : Fin 3 → R3 → ℂ} (hRd : StepZeroRep P₁ P₂ d0d dgd)
        {d0c₁ : R3 → ℂ} {dgc₁ : Fin 3 → R3 → ℂ} (hRc₁ : StepZeroRep (conjPot P₁) zeroPot d0c₁ dgc₁)
        {d0c₂ : R3 → ℂ} {dgc₂ : Fin 3 → R3 → ℂ}
        (hRc₂ : StepZeroRep (conjPot P₂.negA) zeroPot d0c₂ dgc₂)
        (hA2 : HabRepNorms t Mc d0d dgd d0c₁ dgc₁ d0c₂ dgc₂)
        (hsm₁ : ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal ε₀)
        (hsm₂ : ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ Real.exp (-(8 * T)) → MagDataErrLe P₁ P₂ δ →
      ∀ {ρ SA M K : ℝ} {mA : ℝ≥0∞}, 0 ≤ SA → 0 ≤ M → 0 ≤ K → mA ≠ ⊤ →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      ∃ η β : ℝ, HabStep2Bound (fun j => 𝓕 (potDiff P₁ P₂ j)) ρ η β ∧
        η ≤ C₁ * (1 + SA + M + K) ^ 2 * T ^ (-c₀) ∧ β ≤ 2 * mA.toReal + C₂ * T ^ (-c₁) := by
  set a := max ((1 - s) / 4 + 1 / 6) (7 / 24) with ha_def
  have ha14 : 1 / 4 < a := lt_max_of_lt_right (by norm_num)
  have ha3 : a < 1 / 3 := max_lt (by linarith) (by norm_num)
  have h1 : 1 - 2 * a < s := by
    have := le_max_left ((1 - s) / 4 + 1 / 6) (7 / 24); linarith
  obtain ⟨C, hC, CA', CZ, hCA', hCZ, hB⟩ :=
    habStep2Bound_block_rep ha14 ha3 h1 h2 hs1 hR₀ hθ hθs
  set a' := CA'.toReal with ha'
  set z := CZ.toReal with hz
  have ha'0 : 0 ≤ a' := ENNReal.toReal_nonneg
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  set e₀ := 1 / (16 * (C + 1) * (2 * a' + z + 1)) with he₀
  have he₀0 : 0 < e₀ := by positivity
  refine ⟨e₀, he₀0, fun {t} ht0 ht1 {Mc} hMc => ?_⟩
  obtain ⟨CA, CQ, CQ', CQj, C', Cq, hCA, hCQ, hCQ', hCQj, hC', hCq, cq, T₀b, hcq, hT₀b, hBt⟩ :=
    hB ht0 ht1
  set r := avgRate t with hr_def
  have hr : 0 < r := avgRate_pos ht0
  have hs0 : 0 < s := by linarith
  set c₀ := min r (min s (1 / 2)) with hc₀
  have hc₀0 : 0 < c₀ := lt_min hr (lt_min hs0 (by norm_num))
  have hc₀h : c₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hc₀r : c₀ ≤ r := min_le_left _ _
  have hc₀s : c₀ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  set c₁ := min (cq / 2) (r / 2) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by linarith) (by linarith)
  obtain ⟨Lg, hLg0, hLg⟩ := logb_cbrt_le hr
  set lam := 1 / (8 * (C + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  set q' := CQ'.toReal with hq'
  have hq'0 : 0 ≤ q' := ENNReal.toReal_nonneg
  set κ := 64 * (C + 1) * (q' * Mc + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set T₀ := max (max T₀b (κ ^ r⁻¹)) 1 with hT₀
  set e0b := 6 * CA.toReal * Mc + 4 * CQ.toReal * Mc + 1 with he0b
  set Bj := CQj.toReal * (10 * (6 * Mc)) with hBj
  set Bq := Cq.toReal * (2 * Mc) + 1 with hBq
  set BS := 2 * (1 + Bq) with hBS
  set KE := habKE s Mc with hKE
  have hKE0 : KE ≠ ⊤ := habKE_ne_top hs0.le hs1
  set B := e0b + Bj + BS + Mc + KE.toReal + 6 * Mc with hBdef
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨Ĉ, hĈ0, hĈ⟩ := habEta_le_rate hC hB0
  set σ := (sph Set.univ)⁻¹.toReal with hσ
  set c' := C'.toReal with hc'
  set C₂ := Cq.toReal * (4 * Mc) + σ * (c' * Lg * (4 * Mc + 8 * Mc * lam⁻¹)) with hC₂
  refine ⟨Ĉ, C₂, c₀, c₁, T₀, hĈ0, by positivity, hc₀0, hc₁0, le_max_right _ _, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hAs₁ hAs₂ hg0₁ hg₁ hg0₂ hg₂ ψ hψ1 hψ0 hψb hAm₁ hAm₂ rq Rq hd₁ hd₂ hrR hRq hv0₁ hv₁
    hv0₂ hv₂ hN d0d dgd hRd d0c₁ dgc₁ hRc₁ d0c₂ dgc₂ hRc₂ hA2 hsm₁ hsm₂ T hT δ hδ0 hδ hδE ρ SA M K mA hSA hM hK hmA hA2B
  obtain ⟨nAd, ngd, nA₁, nA₂, nA₂n, ncg₁, ncg₂, npd, nH, ndn₁, ndn₂, nL3⟩ := hN
  obtain ⟨nZ, nzg, nZ₁, nzg₁, nZ₂, nzg₂⟩ := hA2
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hTb : T₀b ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTκ : κ ^ r⁻¹ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hur : T ^ (-r) ≤ κ⁻¹ := rpow_neg_le_inv hκ0 hr hTκ
  have hur0 : 0 ≤ T ^ (-r) := Real.rpow_nonneg hT0.le _
  have fin : ∀ {x : ℝ≥0∞}, x ≤ ENNReal.ofReal Mc → x ≠ ⊤ :=
    fun h => (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hfj : ∑ j, slobNorm t (potDiff P₁ P₂ j) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => fin (npd j)
  -- the parameters of the block theorem at `T`
  set ηq := T ^ (-(cq / 2)) with hηq_def
  have hηq : 0 < ηq := Real.rpow_pos_of_pos hT0 _
  set Sq := Cq.toReal * (T ^ (-cq) * ((2 : ℕ) * Mc)) + ηq with hSq_def
  have hSq0 : 0 ≤ Sq := by positivity
  have hSqB : Sq ≤ Bq := by
    have h1 : T ^ (-cq) ≤ 1 := rpow_neg_le_one hT1 hcq.le
    have h2 : ηq ≤ 1 := rpow_neg_le_one hT1 (by linarith)
    have h3 : Cq.toReal * (T ^ (-cq) * ((2 : ℕ) * Mc)) ≤ Cq.toReal * (2 * Mc) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h1)
        ENNReal.toReal_nonneg
    exact add_le_add h3 h2
  set Xd := CA'.toReal * ((2 : ℕ) * e₀) + CQ'.toReal * (T ^ (-r) * ((4 : ℕ) * Mc)) +
    CZ.toReal * e₀ with hXd
  set ε := Xd + Xd + lam with hε_def
  have hε0 : 0 ≤ ε := by positivity
  have hCε : C * ε ≤ 1 / 2 := by
    have e : ε = 2 * ((2 * a' + z) * e₀) + 2 * (q' * T ^ (-r) * (4 * Mc)) + lam := by
      simp only [hε_def, hXd]; push_cast; ring
    rw [e]
    exact rate_small hC ha'0 hz0 hq'0 hMc hur
  set e0 := CA.toReal * ((6 : ℕ) * Mc) + CQ.toReal * ((4 : ℕ) * Mc) + 1 with he0_def
  have he00 : 0 ≤ e0 := by positivity
  set εj := CQj.toReal * (T ^ (-r) * ((10 : ℕ) * ((6 : ℕ) * Mc))) with hεj_def
  have hεj0 : 0 ≤ εj := by positivity
  set E := KE.toReal * (100 * T) ^ (-s) with hE_def
  have hE0 : 0 ≤ E := by positivity
  set G := ((6 : ℕ) : ℝ) * Mc with hG_def
  have hG0 : 0 ≤ G := by positivity
  set lg := (2 + Real.logb 2 T) ^ (1 / 3 : ℝ) with hlg
  set β := 2 * mA.toReal + Cq.toReal * ((4 : ℕ) * Mc) * T ^ (-(cq / 2)) +
    σ * (c' * ((Lg * T ^ (r / 2)) * T ^ (-r)) * ((4 : ℕ) * Mc + (8 : ℕ) * Mc * lam⁻¹))
    with hβ_def
  -- the inputs
  have hD0 := habD0r_le_rate hCA hCQ ht0 hT1 hMc nAd nZ nzg
  have hJ := habJ_le_rate (P₁ := P₁) (P₂ := P₂) hCQj hT0 npd
  have hDB : habDBr s t CA' CQ' CZ T P₁ d0c₁ dgc₁ + habDBr s t CA' CQ' CZ T P₂.negA d0c₂ dgc₂ + ENNReal.ofReal lam ≤
      ENNReal.ofReal ε := by
    rw [hε_def, ENNReal.ofReal_add (by positivity) hlam0.le,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · exact habDBr_le_rate hCA' hCQ' hCZ he₀0.le hT0 hMc hsm₁ nZ₁ nzg₁
    · exact habDBr_le_rate hCA' hCQ' hCZ he₀0.le hT0 hMc hsm₂ nZ₂ nzg₂
  have hSqh := habSq_le_rate (t := t) (cq := cq) hCq hT0 hMc hηq.le ndn₁ ndn₂
  have hEh : 2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
          ∑ j, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) *
            ENNReal.ofReal ((100 * T) ^ (-s)) *
            (MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
                (fun x => (P₁.A j x : ℂ)) ^ (1 / 3 : ℝ) +
              MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
                (fun x => (P₂.A j x : ℂ)) ^ (1 / 3 : ℝ))) ≤ ENNReal.ofReal E := by
    rw [hE_def, ofReal_toReal_mul hKE0]
    exact habE_le_rate nA₁ nA₂
  have hGh := habG_le_rate nL3
  have hβh : 2 * mA + 2 * (Cq * ENNReal.ofReal (T ^ (-cq)) *
          (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g)) / ENNReal.ofReal ηq +
        (sph Set.univ)⁻¹ * (C' * ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (T ^ (-avgRate t))) *
          ((slobNorm t d0d + ∑ j, slobNorm t (dgd j)) +
            ((slobNorm t d0c₁ + ∑ j, slobNorm t (dgc₁ j)) +
              (slobNorm t d0c₂ + ∑ j, slobNorm t (dgc₂ j))) / ENNReal.ofReal lam) ≤
        ENNReal.ofReal β := by
    rw [hβ_def, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hmA, ENNReal.ofReal_ofNat]
    gcongr
    · exact habBeta1_le_rate hCq hT0 hMc ndn₁ ndn₂
    · exact habBeta2_le_rate hC' hT0 hMc hlam0 hLg0 (hLg hT1) nZ nZ₁ nZ₂ nzg nzg₁ nzg₂
  have key := hBt hP₁ hP₂ hAs₁ hAs₂ hg0₁ hg₁ hg0₂ hg₂ hψ1 hψ0 hψb hAm₁ hAm₂ hd₁ hd₂ hrR hRq hv0₁ hv₁ hv0₂
    hv₂ (fun j => fin (nAd j)) hRd (fin nZ) (fun j => fin (nzg j)) (fun j => fin (nA₁ j))
    (fun j => fin (nA₂n j)) hRc₁ (fin nZ₁) (fun j => fin (nzg₁ j)) hRc₂ (fin nZ₂)
    (fun j => fin (nzg₂ j))
    hfj (fin nH) hTb hηq hlam0 hδ0 hSA hM hK he00 hεj0 hε0 hSq0 hE0 hG0 hδE hCε hA2B hD0 hJ hDB
    hSqh hEh hGh hβh
  refine ⟨_, β, key, ?_, ?_⟩ <;> clear key hβh hEh hDB hSqh hGh hJ hD0 hBt hA2B hδE
  · set Λ := 1 + SA + M + K with hΛ_def
    have hΛ : 1 ≤ Λ := by simp only [hΛ_def]; linarith
    have hMΛ : M ≤ Λ := by simp only [hΛ_def]; linarith
    have hKΛ : K ≤ Λ := by simp only [hΛ_def]; linarith
    have bB : e0b ≤ B ∧ Bj ≤ B ∧ BS ≤ B ∧ Mc ≤ B ∧ KE.toReal ≤ B ∧ 6 * Mc ≤ B :=
      le_sum6 (by positivity) (by positivity) (by positivity) hMc ENNReal.toReal_nonneg
        (by positivity)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bB
    have hu0 : 0 ≤ T ^ (-c₀) := Real.rpow_nonneg hT0.le _
    have he0B : e0 ≤ B := by
      have : e0 = e0b := by simp only [he0_def, he0b]; push_cast; ring
      rw [this]; exact b1
    have hεjB : εj ≤ B * T ^ (-c₀) := by
      have e : εj = Bj * T ^ (-r) := by simp only [hεj_def, hBj]; push_cast; ring
      rw [e]
      exact mul_le_mul b2 (rpow_neg_anti hT1 hc₀r) hur0 hB0
    have hSB : Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2) ≤ B * Λ :=
      (habS_le_rate hSA hM hK hSq0 hSqB).trans (mul_le_mul_of_nonneg_right b3 (by positivity))
    have hIB : (stepZeroHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal ≤ B * Λ ^ 2 := by
      have hΛ2 : 0 ≤ Λ ^ 2 := by positivity
      have hM2 : M ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hM hMΛ 2
      exact (habI_le_rate hM hMc nH).trans (mul_le_mul b4 hM2 (sq_nonneg M) hB0)
    have hEB : E ≤ B * T ^ (-c₀) := by
      have h1 : (100 * T) ^ (-s) ≤ T ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hT0 (by linarith) (by linarith)
      have h2 : T ^ (-s) ≤ T ^ (-c₀) := rpow_neg_anti hT1 hc₀s
      exact mul_le_mul b5 (h1.trans h2) (Real.rpow_nonneg (by positivity) _) hB0
    have hGB : G ≤ B := by
      have : G = 6 * Mc := by simp only [hG_def]; push_cast; ring
      rw [this]; exact b6
    exact hĈ hT1 hδ0 hδ he00 he0B hεj0 hεjB (Real.sqrt_nonneg _) hSB hM hMΛ hK hKΛ
      ENNReal.toReal_nonneg hIB hE0 hEB hG0 hGB hΛ hc₀0 hc₀h
  · have h1 : T ^ (-(cq / 2)) ≤ T ^ (-c₁) := rpow_neg_anti hT1 (min_le_left _ _)
    have h2 : Lg * T ^ (r / 2) * T ^ (-r) ≤ Lg * T ^ (-c₁) := by
      rw [mul_assoc, ← Real.rpow_add hT0, show r / 2 + -r = -(r / 2) by ring]
      exact mul_le_mul_of_nonneg_left (rpow_neg_anti hT1 (min_le_right _ _)) hLg0
    have hσ0 : 0 ≤ σ := ENNReal.toReal_nonneg
    have hc'0 : 0 ≤ c' := ENNReal.toReal_nonneg
    have hW : 0 ≤ ((4 : ℕ) : ℝ) * Mc + (8 : ℕ) * Mc * lam⁻¹ := by positivity
    have k1 : Cq.toReal * ((4 : ℕ) * Mc) * T ^ (-(cq / 2)) ≤ Cq.toReal * (4 * Mc) * T ^ (-c₁) := by
      push_cast; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have k2 : σ * (c' * ((Lg * T ^ (r / 2)) * T ^ (-r)) * ((4 : ℕ) * Mc + (8 : ℕ) * Mc * lam⁻¹)) ≤
        σ * (c' * Lg * (4 * Mc + 8 * Mc * lam⁻¹)) * T ^ (-c₁) := by
      calc _ ≤ σ * (c' * (Lg * T ^ (-c₁)) * ((4 : ℕ) * Mc + (8 : ℕ) * Mc * lam⁻¹)) := by
            gcongr
        _ = _ := by push_cast; ring
    have e : 2 * mA.toReal + C₂ * T ^ (-c₁) = 2 * mA.toReal + Cq.toReal * (4 * Mc) * T ^ (-c₁) +
        σ * (c' * Lg * (4 * Mc + 8 * Mc * lam⁻¹)) * T ^ (-c₁) := by simp only [hC₂]; ring
    rw [e, hβ_def]
    exact add_le_add (add_le_add le_rfl k1) k2

end MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D
