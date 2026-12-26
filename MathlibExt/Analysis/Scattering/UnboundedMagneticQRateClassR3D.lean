/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQRateSplit3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSqR3D

/-!
# The split q block at explicit thresholds, with the represented data discharged

Rate chain R6a of Haberman's Theorem A (ms9/QRATE_PLAN.md). `habStep6Bound_rate_classR` is
`UnboundedMagneticQRateSplit3D.habStep6Bound_rate_split` with the five represented Step 0 data
(the A-only pair, the q-only pair, the conjugated `q`-difference data and the two conjugated
single potentials) built inside the proof, as A1's `habStep2Bound_rate_a2R` does: from
`HabRateNorms s t Mc`, `L^{2p}` bounds of the `A`'s, `A`-support in `closedBall 0 R`, and
measurable `g`'s. The A-only datum is bounded by `Ca · ‖a2Sq P₁ P₂‖_p` (input `Xr`), the others
by `Ma = C (6 Mc²) + 8 Mc`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQRateClassR3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D
open MeasureTheory Metric
open scoped FourierTransform InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolder3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D
open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRem3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrame3D
open scoped SchwartzMap ENNReal LineDeriv FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D
open MeasureTheory Filter Metric
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockRepR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQChainR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseHolderR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseBall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseSize3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRemSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAmpConj3D
open MathlibExt.Analysis.Scattering.HabermanLocalization3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQChainSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRateReps3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSq3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateRepR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepDataR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1RateNoSqR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRateReps3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRateSplit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 2000000 in
-- one declaration discharges the represented data of five pairs
set_option linter.unusedVariables false in
/-- **R6a: the split q block with the represented data built from the class norms.** -/
theorem habStep6Bound_rate_classR {s : ℝ} (h2 : 1 / 3 < s) (hs1 : s ≤ 1) {R₀ : ℝ} (hR₀ : R₀ < 1)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {t : ℝ}, 0 < t → t < 1 →
    ∀ {p : ℝ}, 3 / 2 < p → p < 3 → t < 2 - 3 / p → ∀ {Mc : ℝ}, 0 ≤ Mc →
    ∃ kA kQ kJ kq kσ kl cq T₀ Ma Ca : ℝ, 0 ≤ kA ∧ 0 ≤ kQ ∧ 0 ≤ kJ ∧ 0 ≤ kq ∧ 0 ≤ kσ ∧ 0 ≤ kl ∧
      0 < cq ∧ 1 ≤ T₀ ∧ 0 ≤ Ma ∧ 0 ≤ Ca ∧
      ∀ {P₁ P₂ : MagPot} (hc₁ : HabQFacts P₁) (hc₂ : HabQFacts P₂)
        (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
        (hAs₁ : ∀ j x, R < ‖x‖ → P₁.A j x = 0) (hAs₂ : ∀ j x, R < ‖x‖ → P₂.A j x = 0)
        (hA3₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
        (hA3₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
        (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
        (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
        {ψ : R3 → ℂ} (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
        (hAm₁ : ∀ j, Measurable (P₁.A j)) (hAm₂ : ∀ j, Measurable (P₂.A j))
        {rq Rq : ℝ} (hd₁ : HabAqData 1 P₁.g0 P₁.g) (hd₂ : HabAqData 1 P₂.g0 P₂.g)
        (hrR : rq < Rq) (hRq : Rq ≤ 2)
        (hv0₁ : ∀ x, rq < ‖x‖ → P₁.g0 x = 0) (hv₁ : ∀ j x, rq < ‖x‖ → P₁.g j x = 0)
        (hv0₂ : ∀ x, rq < ‖x‖ → P₂.g0 x = 0) (hv₂ : ∀ j x, rq < ‖x‖ → P₂.g j x = 0)
        (hN : HabRateNorms s t Mc P₁ P₂)
        (hGm₁ : Measurable P₁.g0) (hgm₁ : ∀ j, Measurable (P₁.g j))
        (hGm₂ : Measurable P₂.g0) (hgm₂ : ∀ j, Measurable (P₂.g j))
        (hAr₁ : ∀ j, eLpNorm (fun x => (P₁.A j x : ℂ)) (ENNReal.ofReal (2 * p)) volume ≤
          ENNReal.ofReal Mc)
        (hAr₂ : ∀ j, eLpNorm (fun x => (P₂.A j x : ℂ)) (ENNReal.ofReal (2 * p)) volume ≤
          ENNReal.ofReal Mc)
        (hsm₁ : ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal ε₀)
        (hsm₂ : ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀)
        {XA Xr Xj XG XI : ℝ} (hXA : 0 ≤ XA) (hXr : 0 ≤ Xr) (hXj : 0 ≤ Xj) (hXG : 0 ≤ XG)
        (hXI : 0 ≤ XI)
        (nAd : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≤ ENNReal.ofReal XA)
        (nA2 : eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal Xr)
        (npd : ∀ j, slobNorm t (potDiff P₁ P₂ j) ≤ ENNReal.ofReal Xj)
        (nH : magHDat P₁ P₂ ≤ ENNReal.ofReal XI)
        (nL3 : 2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal XG),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {δ : ℝ}, 0 ≤ δ → MagDataErrLe P₁ P₂ δ →
      ∀ {ρ SA M K Sφ Lφ J1 Xm : ℝ} {mA mφ : ℝ≥0∞}, 0 ≤ SA → 0 ≤ M → 0 ≤ K → 0 < Xm → mA ≠ ⊤ →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      (∀ U x, ‖cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ (100 * T) U) x‖ ≤ Sφ) →
      (∀ U, ∫ z, ‖qGsA2 P₁ P₂ ψ (100 * T) U z‖ ≤ Lφ) →
      Measurable (qWphi P₁ P₂ ψ (100 * T)) →
      ∫⁻ U, qWphi P₁ P₂ ψ (100 * T) U ∂rotRho ≤ mφ → mφ ≤ ENNReal.ofReal Xm →
      (∀ U, ∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB ≤ J1) →
      ∃ η β : ℝ, HabStep6Bound (qHat (g0Diff P₁ P₂) (gDiff P₁ P₂)) ρ η β ∧
        η ≤ (qEtaH P₁ P₂ K Sφ Lφ (Real.sqrt Xm) ρ).toReal +
          qEtaRs C T δ (kA * XA + kQ * (T ^ (-avgRate t) * (Ca * Xr)) + T ^ (-1 : ℝ))
            (kQ * (T ^ (-avgRate t) * Ma) + T ^ (-(avgRate t / 2)))
            ((kq * (T ^ (-cq) * Ma) + T ^ (-(cq / 2))) * M) (kJ * (T ^ (-avgRate t) * Xj))
            (Real.sqrt (2 * SA + 2 * ((kq * (T ^ (-cq) * (2 * Ma)) + T ^ (-(cq / 2))) * M) ^ 2))
            M K J1 XG (magHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal ∧
        β ≤ 2 * mA.toReal + 2 * (kq * (4 * Ma) * T ^ (-(cq / 2))) +
          kσ * ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ) * T ^ (-avgRate t)) *
            (4 * (Ca * Xr) * T + 8 * Ma * kl + 4 * Ma * T ^ (avgRate t / 2)) + Real.sqrt Xm := by
  obtain ⟨C, hC0, ε₀, hε₀, H⟩ := habStep6Bound_rate_split h2 hs1 hR₀ hθ hθs
  refine ⟨C, hC0, ε₀, hε₀, fun {t} ht0 ht1 {p} hp hp3 htp {Mc} hMc => ?_⟩
  obtain ⟨Cc, hCc, hrep⟩ := stepZeroRep_a2R hR0 hR1 hp hp3 ht0 htp
  obtain ⟨Ca', hCa', haO⟩ := stepZeroRep_aOnly hR0 hR1 hp hp3 ht0 htp
  set Ma := Cc.toReal * (6 * Mc ^ 2) + 8 * Mc with hMa
  have hX0 : 0 ≤ Cc.toReal * (6 * Mc ^ 2) := by positivity
  have hMa0 : 0 ≤ Ma := by positivity
  obtain ⟨kA, kQ, kJ, kq, kσ, kl, cq, T₀, hkA, hkQ, hkJ, hkq, hkσ, hkl, hcq, hT₀, HP⟩ :=
    H ht0 ht1 hMa0
  refine ⟨kA, kQ, kJ, kq, kσ, kl, cq, T₀, Ma, Ca'.toReal, hkA, hkQ, hkJ, hkq, hkσ, hkl, hcq, hT₀,
    hMa0, ENNReal.toReal_nonneg, ?_⟩
  intro P₁ P₂ hc₁ hc₂ hP₁ hP₂ hAs₁ hAs₂ hA3₁ hA3₂ hg0₁ hg₁ hg0₂ hg₂ ψ hψ0 hAm₁ hAm₂ rq Rq hd₁ hd₂
    hrR hRq' hv0₁ hv₁ hv0₂ hv₂ hN hGm₁ hgm₁ hGm₂ hgm₂ hAr₁ hAr₂ hsm₁ hsm₂ XA Xr Xj XG XI hXA hXr
    hXj hXG hXI nAd nA2 npd nH nL3
  have hp1 : (1 : ℝ) ≤ p := by linarith
  obtain ⟨_, ngd, nA₁, _, nA₂n, ncg₁, ncg₂, _, _, ndn₁, ndn₂, _⟩ := hN
  have hk : ∀ {Y : ℝ≥0∞} (k : ℕ), k ≤ 8 → Y ≤ (k : ℝ≥0∞) * ENNReal.ofReal Mc →
      Y ≤ ENNReal.ofReal Ma := fun {Y} k hk8 hY => by
    refine hY.trans ?_
    rw [← ofReal_nat_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    rw [hMa]; nlinarith
  have h1M : ∀ {Y : ℝ≥0∞}, Y ≤ ENNReal.ofReal Mc → Y ≤ ENNReal.ofReal Ma := fun h =>
    hk 1 (by norm_num) (by rw [Nat.cast_one, one_mul]; exact h)
  have eM : ∀ {X Y : ℝ≥0∞}, X ≤ ENNReal.ofReal (6 * Mc ^ 2) → Y ≤ 2 * ENNReal.ofReal Mc →
      Cc * X + Y ≤ ENNReal.ofReal Ma := fun {X Y} hX hY => by
    rw [hMa, ENNReal.ofReal_add hX0 (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hCc]
    refine add_le_add (mul_le_mul' le_rfl hX) (hY.trans ?_)
    rw [show (8 : ℝ) * Mc = ((8 : ℕ) : ℝ) * Mc by norm_num, ofReal_nat_mul]
    gcongr; norm_num
  have eM' : ∀ {X Y : ℝ≥0∞}, X ≤ ENNReal.ofReal (6 * Mc ^ 2) → Y ≤ 2 * ENNReal.ofReal Mc →
      Y + Cc * X ≤ ENNReal.ofReal Ma := fun hX hY => by rw [add_comm]; exact eM hX hY
  have h2M : ∀ {Y : ℝ≥0∞}, Y ≤ ENNReal.ofReal Mc → Y ≤ 2 * ENNReal.ofReal Mc := fun h =>
    h.trans (by rw [two_mul]; exact le_self_add)
  have sg0₁ : slobNorm t P₁.g0 ≤ ENNReal.ofReal Mc := le_self_add.trans ndn₁
  have sg0₂ : slobNorm t P₂.g0 ≤ ENNReal.ofReal Mc := le_self_add.trans ndn₂
  -- the `A` data of the pairs
  have hAz : ∀ j, eLpNorm (fun x => (zeroPot.A j x : ℂ)) (ENNReal.ofReal (2 * p)) volume ≤
      ENNReal.ofReal Mc := fun j => by simp [zeroPot]
  have hAn : ∀ j, eLpNorm (fun x => (P₂.negA.A j x : ℂ)) (ENNReal.ofReal (2 * p)) volume ≤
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
  obtain ⟨fm, fr, f0, fi, _⟩ := a2Sq_inputsR hp1 hMc hAm₁ hAm₂ hAs₁ hAs₂ hI₁ hI₂ hAr₁ hAr₂
  obtain ⟨fm₁, fr₁, f0₁, fi₁, fb₁⟩ :=
    a2Sq_inputsR (P₁ := conjPot P₁) (P₂ := zeroPot) hp1 hMc hAm₁ hAmz hAs₁ hAsz hI₁ hIz hAr₁ hAz
  obtain ⟨fm₂, fr₂, f0₂, fi₂, fb₂⟩ :=
    a2Sq_inputsR (P₁ := conjPot P₂.negA) (P₂ := zeroPot) hp1 hMc hAmn hAmz hAsn hAsz hIn hIz hAn hAz
  -- the `g` data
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
  obtain ⟨Rc₁, bc0₁, bcj₁⟩ := hrep (P₁ := conjPot P₁) (P₂ := zeroPot) fm₁ fr₁ f0₁ fi₁ (ic ig0₁)
    (fun j => ic (ig₁ j)) (mc hGm₁) (fun j => mc (hgm₁ j))
  obtain ⟨Rc₂, bc0₂, bcj₂⟩ := hrep (P₁ := conjPot P₂.negA) (P₂ := zeroPot) fm₂ fr₂ f0₂ fi₂ (ic ig0₂)
    (fun j => ic (ig₂ j)) (mc hGm₂) (fun j => mc (hgm₂ j))
  -- the A-only pair
  obtain ⟨Ra, ba0, baj⟩ := haO fm fr f0 fi
  have hCaX : Ca' * eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Ca'.toReal * Xr) := by
    rw [ofReal_toReal_mul hCa']; gcongr
  -- the q-only pair and the conjugated q-difference data
  have hRq := stepZeroRep_qOnly (P₁ := P₁) (P₂ := P₂) (ig0₁.sub ig0₂) (fun j => (ig₁ j).sub (ig₂ j))
  have nq : slobNorm t (fun x => P₁.g0 x - P₂.g0 x) ≤ ENNReal.ofReal Ma :=
    hk 2 (by norm_num) ((slobNorm_sub_le hGm₁ hGm₂ t).trans (by
      rw [Nat.cast_ofNat, two_mul]; exact add_le_add sg0₁ sg0₂))
  have ndd : dataNorm t (qDiffC P₁ P₂).g0 (qDiffC P₁ P₂).g ≤ ENNReal.ofReal Ma := by
    unfold dataNorm qDiffC
    simp only [slobNorm_conj]
    refine hk 5 (by norm_num) ?_
    calc slobNorm t (fun x => P₁.g0 x - P₂.g0 x) + ∑ i, slobNorm t (fun x => P₁.g i x - P₂.g i x)
        ≤ 2 * ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc := by
          gcongr
          · exact (slobNorm_sub_le hGm₁ hGm₂ t).trans (by rw [two_mul]; exact add_le_add sg0₁ sg0₂)
          · exact sum3_le ngd
      _ = ((5 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc := by push_cast; ring
  intro T hT
  exact HP hc₁ hc₂ hP₁ hP₂ hA3₁ hA3₂ hg0₁ hg₁ hg0₂ hg₂ hψ0 hAm₁ hAm₂ hd₁ hd₂ hrR hRq' hv0₁ hv₁
    hv0₂ hv₂ hXA (by positivity) hXj hXG hXI nAd Ra (ba0.trans hCaX) (fun j => (baj j).trans hCaX)
    hRq nq (fun j => h1M (ngd j)) (habAqData_qDiffC hd₁ hd₂) ndd (fun j => h1M (nA₁ j))
    (fun j => h1M (nA₂n j)) Rc₁
    (bc0₁.trans (eM fb₁ (h2M (by
      change slobNorm t (fun x => conj (P₁.g0 x) - (0 : ℂ)) ≤ _
      rw [sc]; exact sg0₁))))
    (fun j => (bcj₁ j).trans (eM' fb₁ (h2M (by
      change slobNorm t (fun x => conj (P₁.g j x) - (0 : ℂ)) ≤ _
      simp only [sub_zero]; exact ncg₁ j)))) Rc₂
    (bc0₂.trans (eM fb₂ (h2M (by
      change slobNorm t (fun x => conj (P₂.g0 x) - (0 : ℂ)) ≤ _
      rw [sc]; exact sg0₂))))
    (fun j => (bcj₂ j).trans (eM' fb₂ (h2M (by
      change slobNorm t (fun x => conj (P₂.g j x) - (0 : ℂ)) ≤ _
      simp only [sub_zero]; exact ncg₂ j)))) hsm₁ hsm₂ npd nH (h1M ndn₁) (h1M ndn₂) nL3 hT

end MathlibExt.Analysis.Scattering.UnboundedMagneticQRateClassR3D
