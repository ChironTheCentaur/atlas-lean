/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRepR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D

/-!
# Row c4 without `HabA2Sq` at any `A`-support radius `0 < R < 1` (`habStep2Bound_rate_a2R`)

`habStep2Bound_rate_a2` with `A₁, A₂ = 0` off the `R`-ball and `ψ = 1` on it, `R` fixed before the
constants. The `q`-data are traded for the `A²` representation at radius `R` (`stepZeroRep_a2R`,
`a2RepR`). Input `HabA2Block` (radius-free) stays OPEN. Used by the q step with `R = 4/5`.
The original (`R = 1/2`) is unchanged.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSqR3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRepR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The pair hypotheses of `stepZeroRep_a2R` from measurable, `R`-supported `A` in `L^{2r}`. -/
theorem a2Sq_inputsR {R : ℝ} {P₁ P₂ : MagPot} {r M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (hm₁ : ∀ j, Measurable (P₁.A j)) (hm₂ : ∀ j, Measurable (P₂.A j))
    (hs₁ : ∀ j x, R < ‖x‖ → P₁.A j x = 0) (hs₂ : ∀ j x, R < ‖x‖ → P₂.A j x = 0)
    (hi₁ : ∀ j, Integrable (fun x => (P₁.A j x : ℂ) ^ 2))
    (hi₂ : ∀ j, Integrable (fun x => (P₂.A j x : ℂ) ^ 2))
    (h₁ : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤ ENNReal.ofReal M)
    (h₂ : ∀ j, eLpNorm (fun x => (P₂.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤ ENNReal.ofReal M) :
    Measurable (a2Sq P₁ P₂) ∧ MemLp (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ∧
      (∀ x, x ∉ Metric.closedBall (0 : R3) R → a2Sq P₁ P₂ x = 0) ∧
      Integrable (a2Sq P₁ P₂) ∧
      eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (6 * M ^ 2) :=
  have hb := eLpNorm_a2Sq_le hr hM h₁ h₂
  ⟨measurable_a2Sq hm₁ hm₂, hb.trans_lt ENNReal.ofReal_lt_top, a2Sq_farR hs₁ hs₂,
    integrable_a2Sq' hi₁ hi₂, hb⟩

set_option maxHeartbeats 1000000 in
-- one declaration discharges the represented data of three pairs
set_option linter.unusedVariables false in
/-- **Row c4 without `HabA2Sq`, `A`-support radius `R` (input `HabA2Block` OPEN).** As `habStep2Bound_rate`, with the named
input `HabA2Sq` removed: for every `r ∈ (3/2, 3)` with `t < 2 − 3/r`, the hypotheses
`‖A₁ⱼ‖_{L^{2r}}, ‖A₂ⱼ‖_{L^{2r}} ≤ Mc` and measurable `g₀, gⱼ` suffice; the `q`-data are traded for
the `A²` representation inside the proof. -/
theorem habStep2Bound_rate_a2R {s : ℝ} (h2 : 1 / 3 < s) (hs1 : s ≤ 1) {R₀ : ℝ} (hR₀ : R₀ < 1)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {t : ℝ}, 0 < t → t < 1 →
    ∀ {r : ℝ}, 3 / 2 < r → r < 3 → t < 2 - 3 / r → ∀ {Mc : ℝ}, 0 ≤ Mc →
    ∃ C₁ C₂ c₀ c₁ T₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ T₀ ∧
      ∀ {P₁ P₂ : MagPot} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
        (hAs₁ : ∀ j x, R < ‖x‖ → P₁.A j x = 0) (hAs₂ : ∀ j x, R < ‖x‖ → P₂.A j x = 0)
        (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
        (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
        {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ R → ψ x = 1)
        (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
        (hψb : ∀ x, ‖ψ x‖ ≤ 1)
        (hAm₁ : ∀ j, Measurable (P₁.A j)) (hAm₂ : ∀ j, Measurable (P₂.A j))
        {rq Rq : ℝ} (hd₁ : HabAqData 1 P₁.g0 P₁.g) (hd₂ : HabAqData 1 P₂.g0 P₂.g)
        (hrR : rq < Rq) (hRq : Rq ≤ 2)
        (hv0₁ : ∀ x, rq < ‖x‖ → P₁.g0 x = 0) (hv₁ : ∀ j x, rq < ‖x‖ → P₁.g j x = 0)
        (hv0₂ : ∀ x, rq < ‖x‖ → P₂.g0 x = 0) (hv₂ : ∀ j x, rq < ‖x‖ → P₂.g j x = 0)
        (hN : HabRateNorms s t Mc P₁ P₂)
        (hGm₁ : Measurable P₁.g0) (hgm₁ : ∀ j, Measurable (P₁.g j))
        (hGm₂ : Measurable P₂.g0) (hgm₂ : ∀ j, Measurable (P₂.g j))
        (hAr₁ : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
          ENNReal.ofReal Mc)
        (hAr₂ : ∀ j, eLpNorm (fun x => (P₂.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
          ENNReal.ofReal Mc)
        (hsm₁ : ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal ε₀)
        (hsm₂ : ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ Real.exp (-(8 * T)) → MagDataErrLe P₁ P₂ δ →
      ∀ {ρ SA M K : ℝ} {mA : ℝ≥0∞}, 0 ≤ SA → 0 ≤ M → 0 ≤ K → mA ≠ ⊤ →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      ∃ η β : ℝ, HabStep2Bound (fun j => 𝓕 (potDiff P₁ P₂ j)) ρ η β ∧
        η ≤ C₁ * (1 + SA + M + K) ^ 2 * T ^ (-c₀) ∧ β ≤ 2 * mA.toReal + C₂ * T ^ (-c₁) := by
  obtain ⟨ε₀, hε₀, H⟩ := habStep2Bound_rate_repR h2 hs1 hR₀ hR1 hθ hθs
  refine ⟨ε₀, hε₀, fun {t} ht0 ht1 {r} hr hr3 htr {Mc} hMc => ?_⟩
  obtain ⟨C, hC, hrep⟩ := stepZeroRep_a2R hR0 hR1 hr hr3 ht0 htr
  set Mc' := C.toReal * (6 * Mc ^ 2) + 2 * Mc with hMc'
  have hX0 : 0 ≤ C.toReal * (6 * Mc ^ 2) := by positivity
  have hMc'0 : 0 ≤ Mc' := by positivity
  have hMM : Mc ≤ Mc' := by linarith
  obtain ⟨C₁, C₂, c₀, c₁, T₀, hC₁, hC₂, hc₀, hc₁, hT₀, HP⟩ := H ht0 ht1 hMc'0
  refine ⟨C₁, C₂, c₀, c₁, T₀, hC₁, hC₂, hc₀, hc₁, hT₀, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hAs₁ hAs₂ hg0₁ hg₁ hg0₂ hg₂ ψ hψ1 hψ0 hψb hAm₁ hAm₂ rq Rq hd₁ hd₂ hrR hRq
    hv0₁ hv₁ hv0₂ hv₂ hN hGm₁ hgm₁ hGm₂ hgm₂ hAr₁ hAr₂ hsm₁ hsm₂
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hN' := habRateNorms_mono hMM hN
  obtain ⟨_, ngd, _, _, _, ncg₁, ncg₂, _, _, ndn₁, ndn₂, _⟩ := hN
  have eM : ∀ {X Y : ℝ≥0∞}, X ≤ ENNReal.ofReal (6 * Mc ^ 2) → Y ≤ 2 * ENNReal.ofReal Mc →
      C * X + Y ≤ ENNReal.ofReal Mc' := fun {X Y} hX hY => by
    rw [hMc', ENNReal.ofReal_add hX0 (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hC, ENNReal.ofReal_mul (p := 2) (q := Mc) (by norm_num),
      ENNReal.ofReal_ofNat]
    exact add_le_add (mul_le_mul' le_rfl hX) hY
  have eM' : ∀ {X Y : ℝ≥0∞}, X ≤ ENNReal.ofReal (6 * Mc ^ 2) → Y ≤ 2 * ENNReal.ofReal Mc →
      Y + C * X ≤ ENNReal.ofReal Mc' := fun hX hY => by rw [add_comm]; exact eM hX hY
  have h2M : ∀ {Y : ℝ≥0∞}, Y ≤ ENNReal.ofReal Mc → Y ≤ 2 * ENNReal.ofReal Mc := fun h =>
    h.trans (by rw [two_mul]; exact le_self_add)
  have sg0₁ : slobNorm t P₁.g0 ≤ ENNReal.ofReal Mc := le_self_add.trans ndn₁
  have sg0₂ : slobNorm t P₂.g0 ≤ ENNReal.ofReal Mc := le_self_add.trans ndn₂
  -- the three pairs: `A` data
  have hAz : ∀ j, eLpNorm (fun x => (zeroPot.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
      ENNReal.ofReal Mc := fun j => by simp [zeroPot]
  have hAn : ∀ j, eLpNorm (fun x => (P₂.negA.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
      ENNReal.ofReal Mc := fun j => by
    have e : (fun x => (P₂.negA.A j x : ℂ)) = -(fun x => (P₂.A j x : ℂ)) :=
      funext fun x => by simp [MagPot.negA]
    rw [e, eLpNorm_neg]; exact hAr₂ j
  have hAsz : ∀ j x, R < ‖x‖ → zeroPot.A j x = 0 := fun _ _ _ => rfl
  have hAsn : ∀ j x, R < ‖x‖ → P₂.negA.A j x = 0 := fun j x hx => by
    simp [MagPot.negA, hAs₂ j x hx]
  have hAmz : ∀ j, Measurable (zeroPot.A j) := fun _ => measurable_const
  have hAmn : ∀ j, Measurable (P₂.negA.A j) := fun j => (hAm₂ j).neg
  have hIz : ∀ j, Integrable (fun x => (zeroPot.A j x : ℂ) ^ 2) := fun j => by simp [zeroPot]
  have hI₁ : ∀ j, Integrable (fun x => (P₁.A j x : ℂ) ^ 2) := fun j =>
    memLp_one_iff_integrable.1 (hP₁.memLp_A2 one_le_three_halves j)
  have hI₂ : ∀ j, Integrable (fun x => (P₂.A j x : ℂ) ^ 2) := fun j =>
    memLp_one_iff_integrable.1 (hP₂.memLp_A2 one_le_three_halves j)
  have hIn : ∀ j, Integrable (fun x => (P₂.negA.A j x : ℂ) ^ 2) := fun j => by
    simpa [MagPot.negA, neg_sq] using hI₂ j
  obtain ⟨fm, fr, f0, fi, fb⟩ := a2Sq_inputsR hr1 hMc hAm₁ hAm₂ hAs₁ hAs₂ hI₁ hI₂ hAr₁ hAr₂
  obtain ⟨fm₁, fr₁, f0₁, fi₁, fb₁⟩ :=
    a2Sq_inputsR (P₁ := conjPot P₁) (P₂ := zeroPot) hr1 hMc hAm₁ hAmz hAs₁ hAsz hI₁ hIz hAr₁ hAz
  obtain ⟨fm₂, fr₂, f0₂, fi₂, fb₂⟩ :=
    a2Sq_inputsR (P₁ := conjPot P₂.negA) (P₂ := zeroPot) hr1 hMc hAmn hAmz hAsn hAsz hIn hIz hAn hAz
  -- the three pairs: `g` data
  have ig0₁ : Integrable P₁.g0 := memLp_one_iff_integrable.1 (hP₁.memLp_g0 one_le_three_halves)
  have ig0₂ : Integrable P₂.g0 := memLp_one_iff_integrable.1 (hP₂.memLp_g0 one_le_three_halves)
  have ig₁ : ∀ j, Integrable (P₁.g j) := fun j =>
    memLp_one_iff_integrable.1 (hP₁.memLp_g (by norm_num) j)
  have ig₂ : ∀ j, Integrable (P₂.g j) := fun j =>
    memLp_one_iff_integrable.1 (hP₂.memLp_g (by norm_num) j)
  have mc : ∀ {h : R3 → ℂ}, Measurable h → Measurable fun x => conj (h x) - (0 : ℂ) := fun hh =>
    (Complex.continuous_conj.measurable.comp hh).sub measurable_const
  have ic : ∀ {h : R3 → ℂ}, Integrable h → Integrable fun x => conj (h x) - (0 : ℂ) := fun hh =>
    (integrable_conj hh).sub (integrable_zero _ _ _)
  have sc : ∀ (h : R3 → ℂ), slobNorm t (fun x => conj (h x) - (0 : ℂ)) = slobNorm t h := fun h => by
    simp only [sub_zero]; exact slobNorm_conj t h
  obtain ⟨Rd, bd0, bdj⟩ := hrep fm fr f0 fi (ig0₁.sub ig0₂) (fun j => (ig₁ j).sub (ig₂ j))
    (hGm₁.sub hGm₂) (fun j => (hgm₁ j).sub (hgm₂ j))
  obtain ⟨Rc₁, bc0₁, bcj₁⟩ := hrep (P₁ := conjPot P₁) (P₂ := zeroPot) fm₁ fr₁ f0₁ fi₁ (ic ig0₁)
    (fun j => ic (ig₁ j)) (mc hGm₁) (fun j => mc (hgm₁ j))
  obtain ⟨Rc₂, bc0₂, bcj₂⟩ := hrep (P₁ := conjPot P₂.negA) (P₂ := zeroPot) fm₂ fr₂ f0₂ fi₂ (ic ig0₂)
    (fun j => ic (ig₂ j)) (mc hGm₂) (fun j => mc (hgm₂ j))
  intro T
  refine HP hP₁ hP₂ hAs₁ hAs₂ hg0₁ hg₁ hg0₂ hg₂ hψ1 hψ0 hψb hAm₁ hAm₂ hd₁ hd₂ hrR hRq hv0₁ hv₁ hv0₂
    hv₂ hN'
    Rd Rc₁ Rc₂ ⟨?_, fun j => ?_, ?_, fun j => ?_, ?_, fun j => ?_⟩ hsm₁ hsm₂
  · exact bd0.trans (eM fb ((slobNorm_sub_le hGm₁ hGm₂ t).trans (by
      rw [two_mul]; exact add_le_add sg0₁ sg0₂)))
  · exact (bdj j).trans (eM' fb (h2M (ngd j)))
  · exact bc0₁.trans (eM fb₁ (h2M (by
      change slobNorm t (fun x => conj (P₁.g0 x) - (0 : ℂ)) ≤ _
      rw [sc]; exact sg0₁)))
  · exact (bcj₁ j).trans (eM' fb₁ (h2M (by
      change slobNorm t (fun x => conj (P₁.g j x) - (0 : ℂ)) ≤ _
      simp only [sub_zero]; exact ncg₁ j)))
  · exact bc0₂.trans (eM fb₂ (h2M (by
      change slobNorm t (fun x => conj (P₂.g0 x) - (0 : ℂ)) ≤ _
      rw [sc]; exact sg0₂)))
  · exact (bcj₂ j).trans (eM' fb₂ (h2M (by
      change slobNorm t (fun x => conj (P₂.g j x) - (0 : ℂ)) ≤ _
      simp only [sub_zero]; exact ncg₂ j)))

end MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSqR3D
