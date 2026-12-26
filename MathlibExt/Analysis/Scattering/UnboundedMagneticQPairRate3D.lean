/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQRateClassR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseRate3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticCurlSmallLe3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPairSmall3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeRateR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQRateBound3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticC4BridgeNoSq3D

/-!
# The q half of Theorem A's inputs from the rate chain (R6b) — PARTIAL

Rate chain R6b of Haberman's Theorem A (ms9/R6B_PLAN.md): `QPairInput` for class pairs at
`T = (κ log 1/δ)^{γ₂}`, from the split q block (`habStep6Bound_rate_classR`) on the gauged pair
`((repPot P₁).clean, P₂′)`, the pair smallness (`habPairSmall`), the phase sizes
(`UnboundedMagneticQPhaseRate3D`), the curl rate (`gauged_L2_small`) and the exponent choice
(`qExponents_choice`). A2's export at radius `4/5` enters as the named input `HabA2RateInR`
(definition cut from the A2 freeze `a2/A2_RATE_R_FREEZE.lean`, sha16 8253c434fa2b47aa).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPairRate3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticCurlSmallLe3D
open MathlibExt.Analysis.Scattering.HabermanLemmaH1
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseRate3D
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
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRateClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQCurlSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPairSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRateBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4BridgeNoSq3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Rep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Norms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `RepFacts` with `A` supported in the `R`-ball (the `q` data keep radius `3/4`). -/
def RepFactsR (R : ℝ) (P : MagPot) : Prop :=
  (∀ j, Measurable (P.A j)) ∧ (∀ j x, R < ‖x‖ → P.A j x = 0) ∧
    (∀ x, 3 / 4 < ‖x‖ → P.g0 x = 0) ∧ ∀ j x, 3 / 4 < ‖x‖ → P.g j x = 0

/-- **A2's export at radius `R`**: `HabA2RateIn` with `HabMagClassR R` and `RepFactsR R`. The free
parameter `L ≥ 1` is the frame threshold (`Z0avg ≤ L` on good frames); the `q` step takes
`L = T^{εZ}`, the curl half `L = ρ`. -/
def HabA2RateInR (R s t ε₀ M : ℝ) (θ : 𝓢(R3, ℂ)) (ψ : R3 → ℂ) : Prop :=
  ∃ C cA T₀ : ℝ, ∃ n : ℕ, 0 ≤ C ∧ 0 < cA ∧ 1 ≤ T₀ ∧
    ∀ P₁ P₂ : MagPot, HabMagClassR R ε₀ s t M P₁ → HabMagClassR R ε₀ s t M P₂ → RepFactsR R P₁ →
      RepFactsR R P₂ → ∀ T : ℝ, T₀ ≤ T → ∀ ρ L : ℝ, 1 ≤ ρ → ρ ≤ T → 1 ≤ L →
        ∃ (SA M' K : ℝ) (mA : ℝ≥0∞), 0 ≤ SA ∧ 0 ≤ M' ∧ 0 ≤ K ∧
          SA + M' + K ≤ C * (1 + ρ) ^ n * (1 + L) ^ n ∧ mA ≠ ⊤ ∧
          mA.toReal ≤ C * (T ^ (-cA) + L ^ (-(2 : ℝ))) ∧
          HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M' K (9 / 10) mA

/-- Statement pin: A2's block is taken at radius `9/10` (at `1` it is empty). -/
theorem HabA2RateInR_radius (R s t ε₀ M : ℝ) (θ : 𝓢(R3, ℂ)) (ψ : R3 → ℂ) :
    HabA2RateInR R s t ε₀ M θ ψ ↔
  ∃ C cA T₀ : ℝ, ∃ n : ℕ, 0 ≤ C ∧ 0 < cA ∧ 1 ≤ T₀ ∧
    ∀ P₁ P₂ : MagPot, HabMagClassR R ε₀ s t M P₁ → HabMagClassR R ε₀ s t M P₂ → RepFactsR R P₁ →
      RepFactsR R P₂ → ∀ T : ℝ, T₀ ≤ T → ∀ ρ L : ℝ, 1 ≤ ρ → ρ ≤ T → 1 ≤ L →
        ∃ (SA M' K : ℝ) (mA : ℝ≥0∞), 0 ≤ SA ∧ 0 ≤ M' ∧ 0 ≤ K ∧
          SA + M' + K ≤ C * (1 + ρ) ^ n * (1 + L) ^ n ∧ mA ≠ ⊤ ∧
          mA.toReal ≤ C * (T ^ (-cA) + L ^ (-(2 : ℝ))) ∧
          HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M' K (9 / 10) mA := Iff.rfl

theorem ofReal_toReal_le_mul {C K : ℝ≥0∞} (hK : K ≠ ⊤) (hC : C ≤ K) {X : ℝ≥0∞} {y : ℝ}
    (hX : X ≤ ENNReal.ofReal y) : C * X ≤ ENNReal.ofReal (K.toReal * y) := by
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
  exact mul_le_mul' hC hX

/-- **The class at a lower `A`-level** `s' ≤ s`: `ε₀` grows by `K = K(s, s') ≥ 1`. -/
theorem habMagClass_lower_s {s s' : ℝ} (hs' : 0 < s') (hss : s' ≤ s) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ε₀ t M : ℝ} {P : MagPot}, 0 ≤ ε₀ →
      (∀ j, AEStronglyMeasurable (fun x => (P.A j x : ℂ)) volume) →
      HabMagClass ε₀ s t M P → HabMagClass (K * ε₀) s' t M P := by
  obtain ⟨Cs, hCs, hms⟩ := UnboundedMagneticStability3D.slobNorm_le_of_le hs' hss
  have hQt : 1 + Cs ≠ ⊤ := ENNReal.add_ne_top.2 ⟨by simp, hCs⟩
  refine ⟨(1 + Cs).toReal, ?_, fun {ε₀ t M P} hε hA h => ?_⟩
  · rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hQt le_self_add
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10⟩
  calc ∑ j, slobNorm s' (fun x => (P.A j x : ℂ))
      ≤ ∑ j, Cs * slobNorm s (fun x => (P.A j x : ℂ)) :=
        Finset.sum_le_sum fun j _ => hms _ (hA j)
    _ = Cs * ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) := by rw [Finset.mul_sum]
    _ ≤ _ := ofReal_toReal_le_mul hQt le_add_self h3

/-- **The class at a lower data level** `t' ≤ t`: `M` grows by `K = K(t, t') ≥ 1`. -/
theorem habMagClass_lower_t {t t' : ℝ} (ht' : 0 < t') (htt : t' ≤ t) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ε₀ s M : ℝ} {P : MagPot}, 0 ≤ M →
      AEStronglyMeasurable P.g0 volume → (∀ j, AEStronglyMeasurable (P.g j) volume) →
      HabMagClass ε₀ s t M P → HabMagClass ε₀ s t' (K * M) P := by
  obtain ⟨Ct, hCt, hmt⟩ := UnboundedMagneticStability3D.slobNorm_le_of_le ht' htt
  have hQt : 1 + Ct ≠ ⊤ := ENNReal.add_ne_top.2 ⟨by simp, hCt⟩
  refine ⟨(1 + Ct).toReal, ?_, fun {ε₀ s M P} hM hg0 hg h => ?_⟩
  · rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hQt le_self_add
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10⟩
  calc slobNorm t' P.g0 + ∑ j, slobNorm t' (P.g j)
      ≤ Ct * slobNorm t P.g0 + ∑ j, Ct * slobNorm t (P.g j) :=
        add_le_add (hmt _ hg0) (Finset.sum_le_sum fun j _ => hmt _ (hg j))
    _ = Ct * (slobNorm t P.g0 + ∑ j, slobNorm t (P.g j)) := by rw [mul_add, Finset.mul_sum]
    _ ≤ _ := ofReal_toReal_le_mul hQt le_add_self h8

/-- A2's radius-`R` input is monotone in the class level. -/
theorem habA2RateInR_mono {R s t ε ε' M : ℝ} {θ : 𝓢(R3, ℂ)} {ψ : R3 → ℂ}
    (h : HabA2RateInR R s t ε M θ ψ) (hε : ε' ≤ ε) : HabA2RateInR R s t ε' M θ ψ := by
  obtain ⟨C, cA, T₀, n, hC, hcA, hT₀, hA⟩ := h
  exact ⟨C, cA, T₀, n, hC, hcA, hT₀, fun P₁ P₂ h₁ h₂ =>
    hA P₁ P₂ (HabMagClassR.mono h₁ le_rfl hε) (HabMagClassR.mono h₂ le_rfl hε)⟩

/-- An exponent `x` with `T^x ≤ C` for every `T ≥ 1` is `≤ 0`. -/
theorem nonpos_of_rpow_le {x C : ℝ} (h : ∀ T : ℝ, 1 ≤ T → T ^ x ≤ C) : x ≤ 0 := by
  by_contra hx
  rw [not_le] at hx
  have hC1 : 1 ≤ C := by simpa using h 1 le_rfl
  set T := (C + 1) ^ (1 / x) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by linarith) (by positivity)
  have hTx : T ^ x = C + 1 := by
    rw [hT, ← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hx.ne', Real.rpow_one]
  have := h T hT1
  linarith

/-- `MagCoeff` is monotone in the radius. -/
theorem magCoeff_mono {P : MagPot} {R₀ R₁ : ℝ} (h : MagCoeff P R₀) (hR : R₀ ≤ R₁) :
    MagCoeff P R₁ :=
  ⟨h.A3, h.g3, h.g0, fun j x hx => h.A0 j x (hR.trans_lt hx),
    fun x hx => h.g00 x (hR.trans_lt hx), fun j x hx => h.gj0 j x (hR.trans_lt hx)⟩

/-- `h1Bound (100 T) + 1 ≤ c T²` for `T ≥ 1`. -/
theorem h1Bound_hundred_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ T : ℝ, 1 ≤ T → h1Bound (100 * T) + 1 ≤ c * T ^ 2 := by
  set q := kapK0 ^ 2 / kapK1 ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  set a := 24 * kapK1 ^ 2 / (4 * Real.pi) with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨a * (1 + 10000 * q) + 1, by positivity, fun T hT => ?_⟩
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have hx : (100 * T) ^ 2 * kapK0 ^ 2 / kapK1 ^ 2 = 10000 * T ^ 2 * q := by
    rw [hq]; ring
  have hlog : Real.log (1 + (100 * T) ^ 2 * kapK0 ^ 2 / kapK1 ^ 2) ≤ 10000 * T ^ 2 * q := by
    rw [hx]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 10000 * T ^ 2 * q by positivity)
    linarith
  have hh : h1Bound (100 * T) ≤ a * (1 + 10000 * T ^ 2 * q) := by
    unfold h1Bound
    rw [ha, div_mul_eq_mul_div]
    gcongr
  have : a * (1 + 10000 * T ^ 2 * q) ≤ a * ((1 + 10000 * q) * T ^ 2) := by
    gcongr; nlinarith
  nlinarith

/-- The decay rate of the averaged `q` step is below `1` for `t < 1`. -/
theorem avgRate_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : avgRate t < 1 := by
  obtain ⟨-, h2, -⟩ := avgA_bounds ht0
  have : avgRate t ≤ t - (2 - 6 * avgA t) / 3 := min_le_right _ _
  linarith

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPairRate3D
