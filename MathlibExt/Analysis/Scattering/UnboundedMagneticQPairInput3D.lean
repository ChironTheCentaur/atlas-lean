/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPairRate3D

/-!
# The q half of Theorem A's inputs (R6b) — PARTIAL

`qPairInput_of_rate` (statement frozen in `ms9/r6b/A3_CLOSE_STATEMENT.lean`): `QPairInput` for class
pairs at `T = (κ log 1/δ)^{γ₂}`, from A2's exports `HabA2RateIn` and `HabA2RateInR (4/5)` (named
inputs). The pair is represented (`repPot`) and gauged (`habGaugeP`); `gQone`, `gQtwo` name the two
potentials the `q` chain runs on, and `gaugedPair_facts` collects what the chain needs of them.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPairInput3D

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

open MathlibExt.Analysis.Scattering.UnboundedMagneticQPairRate3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The first potential of the `q` chain: the represented, cleaned `P₁`. -/
def gQone (P₁ : MagPot) : MagPot := (repPot P₁).clean

/-- The second potential of the `q` chain: the represented `P₂` in the gauge `S` of the pair. -/
def gQtwo (P₁ P₂ : MagPot) (S : Finset ℤ) : MagPot := habGaugeP (repPot P₁) (repPot P₂) S

theorem gQ_qHat {ε s t M : ℝ} {P₁ P₂ : MagPot} (h₁ : HabMagClass ε s t M P₁)
    (h₂ : HabMagClass ε s t M P₂) (S : Finset ℤ) :
    qHat (g0Diff (gQone P₁) (gQtwo P₁ P₂ S)) (gDiff (gQone P₁) (gQtwo P₁ P₂ S)) =
      qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) := by
  have a₁ := aeEqPot_repPot h₁
  have a₂ := aeEqPot_repPot h₂
  have e0 : 𝓕 (g0Diff (gQone P₁) (gQtwo P₁ P₂ S)) = 𝓕 (g0Diff P₁ P₂) := by
    refine fourier_congr_ae ?_
    filter_upwards [a₁.2.1, a₂.2.1] with x a b
    show (repPot P₁).g0 x - (repPot P₂).g0 x = P₁.g0 x - P₂.g0 x
    rw [a, b]
  have ej : ∀ j, 𝓕 (gDiff (gQone P₁) (gQtwo P₁ P₂ S) j) = 𝓕 (gDiff P₁ P₂ j) := fun j => by
    refine fourier_congr_ae ?_
    filter_upwards [a₁.2.2 j, a₂.2.2 j] with x a b
    show (repPot P₁).g j x - (repPot P₂).g j x = P₁.g j x - P₂.g j x
    rw [a, b]
  funext k
  simp only [qHat, e0, ej]

/-- The structural facts of one represented potential that the `q` chain needs. -/
def GQFacts (P : MagPot) : Prop :=
  RepFactsR (4 / 5) P ∧ MagCoeff P (4 / 5) ∧ HabAqData 1 P.g0 P.g ∧
    MemLp P.g0 3 μB ∧ (∀ j, MemLp (P.g j) 3 μB) ∧ Measurable P.g0 ∧ (∀ j, Measurable (P.g j)) ∧
    (∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 μB) ∧ (∀ j, Integrable (fun y => (P.A j y : ℂ)))

theorem gQFacts_of {ε ε' s t M : ℝ} {P Q : MagPot} (h : HabMagClass ε s t M P)
    (hR : HabMagClassR (4 / 5) ε' s t M Q) (hm : ∀ j, Measurable (Q.A j))
    (hs : ∀ j x, 4 / 5 < ‖x‖ → Q.A j x = 0) (hg0 : Q.g0 = (repPot P).g0)
    (hg : Q.g = (repPot P).g) : GQFacts Q := by
  obtain ⟨A, g0, g⟩ := Q
  simp only at hg0 hg
  subst hg0 hg
  simp only at hm hs
  obtain ⟨mc, -, f0, fg, -, fd, fv0, fv⟩ := rateFacts_rep h
  have hA3 : ∀ j, MemLp (fun x => (A j x : ℂ)) 3 volume := fun j => (hR.1 j).ofReal
  have hsupp : ∀ j, ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) (4 / 5) →
      (A j x : ℂ) = 0 := fun j => Filter.Eventually.of_forall fun x hx => by
    rw [hs j x (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx),
      Complex.ofReal_zero]
  refine ⟨⟨hm, hs, fv0, fv⟩, ⟨hA3, mc.g3, mc.g0, hs, fun x hx => mc.g00 x (by linarith),
    fun j x hx => mc.gj0 j x (by linarith)⟩, fd, f0, fg, repPot_g0_measurable P,
    repPot_g_measurable P, fun j => (hA3 j).restrict _, fun j => integrable_of_ball (hA3 j) (hsupp j)⟩

/-- **What the `q` chain needs of the gauged pair**, from the class of the pair. -/
theorem gaugedPair_facts {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {ε t M : ℝ} {P₁ P₂ : MagPot}, HabMagClass ε s t M P₁ →
      HabMagClass ε s t M P₂ → ∀ S : Finset ℤ,
      HabMagClassR (4 / 5) ε s t M (gQone P₁) ∧ HabMagClassR (4 / 5) (c * ε) s t M (gQtwo P₁ P₂ S) ∧
      (∀ j x, 4 / 5 < ‖x‖ → (gQone P₁).A j x = 0) ∧
      (∀ j x, 4 / 5 < ‖x‖ → (gQtwo P₁ P₂ S).A j x = 0) ∧
      ∑ j, slobNorm s (fun x => ((gQone P₁).A j x : ℂ)) ≤ ENNReal.ofReal ε ∧
      ∑ j, slobNorm s (fun x => ((gQtwo P₁ P₂ S).negA.A j x : ℂ)) ≤ ENNReal.ofReal (c * ε) ∧
      GQFacts (gQone P₁) ∧ GQFacts (gQtwo P₁ P₂ S) := by
  obtain ⟨c, hc, hcl⟩ := habGaugeP_classR hs0 hs1
  refine ⟨c, hc, fun {ε t M P₁ P₂} h₁ h₂ S => ?_⟩
  have r₁ := habMagClass_repPot h₁
  have r₂ := habMagClass_repPot h₂
  obtain ⟨h₂R, hm₂, hs₂, hn₂⟩ := hcl r₁ r₂ S
  obtain ⟨h₁R, hm₁, hs₁, -, hg0, hg⟩ := r₁.clean_facts
  exact ⟨h₁R, h₂R, hs₁, hs₂, h₁R.2.2.1, hn₂, gQFacts_of h₁ h₁R hm₁ hs₁ hg0 hg,
    gQFacts_of h₂ h₂R hm₂ hs₂ rfl rfl⟩

/-- The `η` row of `qExponents_choice` (with `N1 = 2`), without its prefactor `T^E`. -/
def qRowEta (a θ θ' u₁ u₂ r cq bq T L : ℝ) : ℝ :=
  T ^ bq * L ^ (-(2 * a / 3)) + T ^ (1 / 2 : ℝ) * L ^ (-(a / 2)) + T * L ^ (-a)
    + T ^ (1 / 2 : ℝ) * L ^ (-(a * θ)) + T ^ (1 - r) * L ^ (-(a * θ * u₁)) + L ^ (-(a * θ))
    + T ^ (1 / 2 : ℝ) * (L ^ (-(a * θ * u₂)) + T ^ (-r) * L ^ (-(a * θ')) + T ^ (-1 : ℝ))
    + T ^ (-(cq / 2)) + T ^ (-(r / 2))
    + T ^ (2 : ℝ) * Real.exp (-L + 4 * T)

/-- The `β` row of `qExponents_choice`. -/
def qRowBeta (a θ' r cq εZ c₁ T L : ℝ) : ℝ :=
  T * L ^ (-a) + (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (1 - r) * L ^ (-(a * θ'))
    + T ^ (-(cq / 2)) + (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (-(r / 2))
    + T ^ (-(2 * εZ)) + T ^ (-c₁)

theorem rpow_mul_rpow_neg {D L ϑ e : ℝ} (hD : 0 ≤ D) (hL : 0 < L) :
    (D * L ^ (-ϑ)) ^ e = D ^ e * L ^ (-(ϑ * e)) := by
  rw [Real.mul_rpow hD (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
  ring_nf

theorem ofReal_toReal_le {x : ℝ≥0∞} {y : ℝ} (h : x ≤ ENNReal.ofReal y) (hy : 0 ≤ y) :
    x.toReal ≤ y := by
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [← ENNReal.ofReal_le_ofReal_iff hy, ENNReal.ofReal_toReal hx]; exact h

/-- `∫ ‖g‖ ≤ M V` for the data of a class potential, `V = |B̄_{3/4}|^{2/3}`. -/
theorem integral_norm_data_le {ε s t M : ℝ} {P : MagPot} (h : HabMagClass ε s t M P) (hM : 0 ≤ M) :
    (∫ x, ‖P.g0 x‖) ≤ M * (volume (Metric.closedBall (0 : R3) (3 / 4)) ^ (2 / 3 : ℝ)).toReal ∧
      ∀ j, (∫ x, ‖P.g j x‖) ≤
        M * (volume (Metric.closedBall (0 : R3) (3 / 4)) ^ (2 / 3 : ℝ)).toReal := by
  have hV : volume (Metric.closedBall (0 : R3) (3 / 4)) ^ (2 / 3 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  have key : ∀ {f : R3 → ℂ}, MemLp f 3 volume →
      (∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) (3 / 4) → f x = 0) →
      slobNorm t f ≤ ENNReal.ofReal M →
      (∫ x, ‖f x‖) ≤ M * (volume (Metric.closedBall (0 : R3) (3 / 4)) ^ (2 / 3 : ℝ)).toReal :=
    fun {f} hf hs hsl => by
    rw [integral_norm_eq_lintegral_eNorm (integrable_of_ball hf hs).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm]
    have h1 := eLpNorm_one_le_of_ball hf hs
    have h3 : eLpNorm f 3 volume ≤ ENNReal.ofReal M :=
      (UnboundedMagneticAqPieceHH3D.eLpNorm_self_le_slobNorm t f).trans hsl
    have : eLpNorm f 1 volume ≤ ENNReal.ofReal (M *
        (volume (Metric.closedBall (0 : R3) (3 / 4)) ^ (2 / 3 : ℝ)).toReal) := by
      rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_toReal hV]
      exact h1.trans (mul_le_mul_left h3 _)
    exact ofReal_toReal_le this (by positivity)
    all_goals exact (integrable_of_ball hf hs).aestronglyMeasurable
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, -, -⟩ := h
  refine ⟨key h4 h6 ((le_self_add).trans h8), fun j => key (h5 j) (h7 j) ?_⟩
  exact (Finset.single_le_sum (f := fun l => slobNorm t (P.g l)) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans (le_add_self.trans h8)

/-- **The `q̂` bound on the ball of radius `ρ ≥ 1`** for a class pair: `‖q̂‖ ≤ Kc ρ`. -/
theorem norm_qHat_le_class {ε s t M : ℝ} (hM : 0 ≤ M) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {P₁ P₂ : MagPot}, HabMagClass ε s t M P₁ → HabMagClass ε s t M P₂ →
      ∀ {ρ : ℝ}, 1 ≤ ρ → ∀ k ∈ Metric.closedBall (0 : R3) ρ,
        ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ ≤ Kc * ρ := by
  set V := (volume (Metric.closedBall (0 : R3) (3 / 4)) ^ (2 / 3 : ℝ)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨2 * M * V + 2 * Real.pi * (3 * (2 * M * V)), by positivity,
    fun {P₁ P₂} h₁ h₂ {ρ} hρ k hk => ?_⟩
  obtain ⟨a0, aj⟩ := integral_norm_data_le h₁ hM
  obtain ⟨b0, bj⟩ := integral_norm_data_le h₂ hM
  have i0 : (∫ x, ‖g0Diff P₁ P₂ x‖) ≤ 2 * M * V := by
    calc (∫ x, ‖g0Diff P₁ P₂ x‖) ≤ ∫ x, (‖P₁.g0 x‖ + ‖P₂.g0 x‖) :=
          integral_mono ((integrable_g0 h₁).sub (integrable_g0 h₂)).norm
            ((integrable_g0 h₁).norm.add (integrable_g0 h₂).norm) fun x => norm_sub_le _ _
      _ = (∫ x, ‖P₁.g0 x‖) + ∫ x, ‖P₂.g0 x‖ :=
          integral_add (integrable_g0 h₁).norm (integrable_g0 h₂).norm
      _ ≤ 2 * M * V := by linarith
  have ij : ∀ j, (∫ x, ‖gDiff P₁ P₂ j x‖) ≤ 2 * M * V := fun j => by
    calc (∫ x, ‖gDiff P₁ P₂ j x‖) ≤ ∫ x, (‖P₁.g j x‖ + ‖P₂.g j x‖) :=
          integral_mono ((integrable_g h₁ j).sub (integrable_g h₂ j)).norm
            ((integrable_g h₁ j).norm.add (integrable_g h₂ j).norm) fun x => norm_sub_le _ _
      _ = (∫ x, ‖P₁.g j x‖) + ∫ x, ‖P₂.g j x‖ :=
          integral_add (integrable_g h₁ j).norm (integrable_g h₂ j).norm
      _ ≤ 2 * M * V := by linarith [aj j, bj j]
  have hs : ∑ j, (∫ x, ‖gDiff P₁ P₂ j x‖) ≤ 3 * (2 * M * V) := by
    calc ∑ j, (∫ x, ‖gDiff P₁ P₂ j x‖) ≤ ∑ _j : Fin 3, 2 * M * V := Finset.sum_le_sum fun j _ => ij j
      _ = 3 * (2 * M * V) := by simp
  refine (norm_qHat_le_of_mem_ball _ _ hk).trans ?_
  have hρ0 : 0 ≤ ρ := by linarith
  have : 2 * Real.pi * ρ * ∑ j, (∫ x, ‖gDiff P₁ P₂ j x‖) ≤ 2 * Real.pi * ρ * (3 * (2 * M * V)) := by
    gcongr
  have e1 : 2 * M * V ≤ 2 * M * V * ρ := by nlinarith [show 0 ≤ 2 * M * V by positivity]
  nlinarith [Real.pi_pos]

theorem potDiff_eq_ofReal (P₁ P₂ : MagPot) (j : Fin 3) :
    potDiff P₁ P₂ j = fun x => ((P₁.A j x - P₂.A j x : ℝ) : ℂ) := by
  funext x; simp [potDiff]

theorem mul_rpow_neg_le_one {D L ϑ : ℝ} (hD : 0 < D) (hϑ : 0 < ϑ) (hL : D ^ (1 / ϑ) ≤ L) :
    D * L ^ (-ϑ) ≤ 1 := by
  have hL0 : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hD _) hL
  have h1 : D ≤ L ^ ϑ := by
    calc D = (D ^ (1 / ϑ)) ^ ϑ := by
            rw [← Real.rpow_mul hD.le, one_div, inv_mul_cancel₀ hϑ.ne', Real.rpow_one]
      _ ≤ L ^ ϑ := Real.rpow_le_rpow (Real.rpow_nonneg hD.le _) hL hϑ.le
  rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hL0 _)]
  exact h1

theorem sum_toReal_le {f : Fin 3 → ℝ≥0∞} {y : ℝ} (h : ∑ j, f j ≤ ENNReal.ofReal y) (hy : 0 ≤ y) :
    ∑ j, (f j).toReal ≤ y := by
  have hne : ∀ j ∈ Finset.univ, f j ≠ ⊤ := fun j _ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ j)).trans h)
  rw [← ENNReal.toReal_sum hne]; exact ofReal_toReal_le h hy

theorem eLpNorm_gDiff_le_of_rateNorms {s t Mc : ℝ} {P₁ P₂ : MagPot}
    (hN : HabRateNorms s t Mc P₁ P₂) (h0₁ : AEStronglyMeasurable P₁.g0 volume)
    (h0₂ : AEStronglyMeasurable P₂.g0 volume) (hg₁ : ∀ j, AEStronglyMeasurable (P₁.g j) volume)
    (hg₂ : ∀ j, AEStronglyMeasurable (P₂.g j) volume) (hMc : 0 ≤ Mc) :
    eLpNorm (g0Diff P₁ P₂) 3 μB ≤ ENNReal.ofReal (2 * Mc) ∧
      ∀ j, eLpNorm (gDiff P₁ P₂ j) 3 μB ≤ ENNReal.ofReal (2 * Mc) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, d₁, d₂, -⟩ := hN
  have e2 : ENNReal.ofReal (2 * Mc) = ENNReal.ofReal Mc + ENNReal.ofReal Mc := by
    rw [← ENNReal.ofReal_add hMc hMc]; ring_nf
  have sl : ∀ f : R3 → ℂ, slobNorm t f ≤ ENNReal.ofReal Mc → eLpNorm f 3 volume ≤ ENNReal.ofReal Mc :=
    fun f h => (UnboundedMagneticAqPieceHH3D.eLpNorm_self_le_slobNorm t f).trans h
  have hd0 : ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, dataNorm t g0 g ≤ ENNReal.ofReal Mc →
      slobNorm t g0 ≤ ENNReal.ofReal Mc := fun h => le_self_add.trans h
  have hdj : ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, dataNorm t g0 g ≤ ENNReal.ofReal Mc →
      ∀ j, slobNorm t (g j) ≤ ENNReal.ofReal Mc := fun {g0 g} h j =>
    ((Finset.single_le_sum (f := fun l => slobNorm t (g l)) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans le_add_self).trans h
  refine ⟨?_, fun j => ?_⟩
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (eLpNorm_sub_le (f := P₁.g0) (g := P₂.g0) (by norm_num)).trans ?_
    rw [e2]; exact add_le_add (sl _ (hd0 d₁)) (sl _ (hd0 d₂))
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (eLpNorm_sub_le (f := P₁.g j) (g := P₂.g j) (by norm_num)).trans ?_
    rw [e2]; exact add_le_add (sl _ (hdj d₁ j)) (sl _ (hdj d₂ j))

theorem qRowBeta_nonneg {a θ' r cq εZ c₁ T L : ℝ} (hT : 1 ≤ T) (hL : 0 < L) :
    0 ≤ qRowBeta a θ' r cq εZ c₁ T L := by
  unfold qRowBeta
  have hu : 0 ≤ (1 + Real.log T) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (by linarith [Real.log_nonneg hT]) _
  have hT0 : 0 < T := by linarith
  have a2 : 0 ≤ (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (1 - r) * L ^ (-(a * θ')) :=
    mul_nonneg (mul_nonneg hu (Real.rpow_nonneg hT0.le _)) (Real.rpow_nonneg hL.le _)
  have a4 : 0 ≤ (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (-(r / 2)) :=
    mul_nonneg hu (Real.rpow_nonneg hT0.le _)
  have a1 : 0 ≤ T * L ^ (-a) := by positivity
  have a3 : 0 ≤ T ^ (-(cq / 2)) := by positivity
  have a5 : 0 ≤ T ^ (-(2 * εZ)) := by positivity
  have a6 : 0 ≤ T ^ (-c₁) := by positivity
  linarith

theorem rpow_neg_le_one {T x : ℝ} (hT : 1 ≤ T) (hx : 0 ≤ x) : T ^ (-x) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)

theorem le_mul_sum3 {p q A1 A2 A3 : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h1 : 0 ≤ A1) (h2 : 0 ≤ A2)
    (h3 : 0 ≤ A3) : p * A1 + q * A2 + A3 ≤ (p + q + 1) * (A1 + A2 + A3) := by
  nlinarith [mul_nonneg hp (add_nonneg h2 h3), mul_nonneg hq (add_nonneg h1 h3)]

theorem two_term_le {k m x y : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (hxy : x ≤ y) :
    k * (x * m) + y ≤ (k * m + 1) * y := by
  nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg hk hm)]

theorem sqrt_le_cS {SA w w0 M Q : ℝ} (hSA : 0 ≤ SA) (hw : 0 ≤ w) (hww : w ≤ w0) (hM : 0 ≤ M)
    (hSAQ : SA ≤ Q) (hMQ : M ≤ Q) (hQ : 1 ≤ Q) :
    Real.sqrt (2 * SA + 2 * (w * M) ^ 2) ≤ (2 + 2 * w0) * Q := by
  have hw0 : 0 ≤ w0 := hw.trans hww
  have h1 : w * M ≤ w0 * Q := mul_le_mul hww hMQ hM hw0
  have h2 : (w * M) ^ 2 ≤ (w0 * Q) ^ 2 := pow_le_pow_left₀ (mul_nonneg hw hM) h1 2
  have h3 : SA ≤ Q ^ 2 := hSAQ.trans (by nlinarith)
  rw [show (2 + 2 * w0) * Q = Real.sqrt (((2 + 2 * w0) * Q) ^ 2) by
    rw [Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w0 * Q), sq_nonneg Q, mul_nonneg hw0 (sq_nonneg Q)])

theorem two_row_le {c1 c2 X2 X3 a b : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (hX : X2 ≤ X3) (hX2 : 0 ≤ X2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : c1 * X3 * a + c2 * X2 * b ≤ (c1 + c2) * X3 * (a + b) := by
  have hX3 : 0 ≤ X3 := hX2.trans hX
  have e1 : c2 * X2 * b ≤ c2 * X3 * b := by gcongr
  nlinarith [mul_nonneg (mul_nonneg h1 hX3) hb, mul_nonneg (mul_nonneg h2 hX3) ha]

theorem le_add_const_mul {A B E r : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hr : 0 ≤ r) :
    A * E * r ≤ (A + B) * E * r := by
  have := mul_nonneg (mul_nonneg hB hE) hr
  nlinarith

set_option maxHeartbeats 8000000 in
-- one declaration threads the class facts, A2's input and the rate rows through the q block
set_option linter.unusedVariables false in
/-- **The per-pair rate bound of the `q` step**: on the gauged pair, the split `q` block with the
pair smallness, the phase sizes and A2's block give `η ≤ C T^{3n(bq+εZ)} · row_η` and
`β ≤ C · row_β` at `L = log(1/δ)`, every `T ≥ T₁`. -/
theorem qPair_rate_bound {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψc : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
    (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0) (hψb : ∀ x, ‖ψ x‖ ≤ 1) {Bd : ℝ}
    (hψd : ∀ i x, ‖pd i ψ x‖ ≤ Bd)
    {εA : ℝ} (hεA : 0 < εA)
    (hA2 : ∀ t M : ℝ, 0 < t → t < 1 → HabA2RateIn s t εA M θ ψ)
    (hA2R : ∀ t M : ℝ, 0 < t → t < 1 → HabA2RateInR (4 / 5) s t εA M θ ψ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t M : ℝ, 0 < t → t < 1 → 0 ≤ M →
    ∃ a θ₁ θ' u₁ u₂ r cq cA : ℝ, ∃ nA : ℕ, 0 < a ∧ 0 < θ₁ ∧ 0 < θ' ∧ 0 < u₁ ∧ 0 < u₂ ∧
      0 < r ∧ r < 1 ∧ 0 < cq ∧ 0 < cA ∧
      ∀ bq εZ : ℝ, 0 < bq → bq ≤ 1 → 0 < εZ → ∃ C T₁ : ℝ, 0 ≤ C ∧ 1 ≤ T₁ ∧
      ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
      ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-T₁) → MagDataErrLe P₁ P₂ δ → ∀ T : ℝ, T₁ ≤ T →
      ∃ η β : ℝ, HabStep6Bound (qHat (g0Diff P₁ P₂) (gDiff P₁ P₂)) (T ^ bq) η β ∧
        η ≤ C * T ^ (((3 * nA : ℕ) : ℝ) * (bq + εZ)) *
          qRowEta a θ₁ θ' u₁ u₂ r cq bq T (Real.log (1 / δ)) ∧
        β ≤ C * qRowBeta a θ' r cq εZ (min cA 1) T (Real.log (1 / δ)) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨s', hs'def⟩ : ∃ s', s' = (1 / 3 + s) / 2 := ⟨_, rfl⟩
  have hs'3 : 1 / 3 < s' := by rw [hs'def]; linarith
  have hs'1 : s' < 1 := by rw [hs'def]; linarith
  have hs's : s' ≤ s := by rw [hs'def]; linarith
  have hs'0 : 0 < s' := by linarith
  obtain ⟨εg, hεg, hG⟩ := gauged_L2_small_le hs hs1 hθ hθs hψ1 hψ0 hψb
  obtain ⟨Cq, hCq, εq, hεq, hQ⟩ := habStep6Bound_rate_classR hs'3 hs'1.le (R₀ := 4 / 5)
    (by norm_num) (R := 4 / 5) (by norm_num) (by norm_num) hθ hθs
  obtain ⟨Ks, hKs1, hKs⟩ := habMagClass_lower_s hs'0 hs's
  obtain ⟨cG, hcG, hGF⟩ := gaugedPair_facts hs0 hs1
  obtain ⟨cG', hcG', hGF'⟩ := gaugedPair_facts hs'0 hs'1
  obtain ⟨CΦ, hCΦ, hΦ⟩ := norm_cauchyPhase_qGsA2_le hs hs1
  obtain ⟨ch, hch, hh⟩ := h1Bound_hundred_le
  have hKs0 : 0 < Ks := by linarith
  set ε₀ := min εg (min (εA / (1 + cG)) (εq / (Ks * (1 + cG')))) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hεg (lt_min (by positivity) (by positivity))
  have hε₀g : ε₀ ≤ εg := min_le_left _ _
  have hε₀A' : (1 + cG) * ε₀ ≤ εA := by
    have h : ε₀ ≤ εA / (1 + cG) := le_trans (min_le_right εg _) (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hε₀A : ε₀ ≤ εA := by nlinarith
  have hε₀q : Ks * (1 + cG') * ε₀ ≤ εq := by
    have h : ε₀ ≤ εq / (Ks * (1 + cG')) := le_trans (min_le_right εg _) (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  refine ⟨ε₀, hε₀, fun t M ht ht1 hM => ?_⟩
  obtain ⟨t'', ht''def⟩ : ∃ t'', t'' = min t s / 2 := ⟨_, rfl⟩
  have hmts : 0 < min t s := lt_min ht hs0
  have ht''0 : 0 < t'' := by rw [ht''def]; positivity
  have ht''t : t'' ≤ t := by rw [ht''def]; linarith [min_le_left t s]
  have ht''s : t'' < s := by rw [ht''def]; linarith [min_le_right t s]
  have ht''s' : t'' ≤ s' := by rw [ht''def, hs'def]; linarith [min_le_right t s]
  have ht''1 : t'' < 1 := by linarith
  obtain ⟨Kt, hKt1, hKt⟩ := habMagClass_lower_t ht''0 ht''t
  obtain ⟨r, hr, hr3, htr, h2r, h2rs⟩ := exists_r hs'3 hs'1 ht''0 ht''s'
  obtain ⟨cb, Kb, hcb, hKb, hB⟩ := habGaugeP_rate_bundle hs'0 hs'1 ht''0 h2r h2rs
  set ML := Kt * M with hML
  have hML0 : 0 ≤ ML := by positivity
  set Mc := Kb * ((1 + cb) * (Ks * ε₀) + ML + ((1 + cb) * (Ks * ε₀) + ML) ^ 2) with hMcdef
  have hMc : 0 ≤ Mc := by positivity
  obtain ⟨kA, kQ, kJ, kq, kσ, kl, cq, Tq, Ma, Ca, hkA, hkQ, hkJ, hkq, hkσ, hkl, hcq, hTq, hMa,
    hCa, hRt⟩ := hQ ht''0 ht''1 hr hr3 htr hMc
  obtain ⟨Dp, θ₁, θ', u₁, u₂, hDp, hθ₁, hθ', hu₁, hu₂, hPS⟩ := habPairSmall (R := 4 / 5)
    (ε₀ := (1 + cG) * ε₀) (M := ML) (by norm_num) (by norm_num) hs hs1 ht''0 ht''s hr hr3 h2r
    (by linarith) (by positivity) hML0
  obtain ⟨Dg, ϑ, Tg, hDg, hϑ, hTg, hGs⟩ :=
    hG ε₀ hε₀g t M ht ht1 (habA2RateIn_mono (hA2 t M ht ht1) hε₀A)
  obtain ⟨CA, cA, TA, nA, hCA, hcA, hTA, hAR⟩ :=
    habA2RateInR_mono (hA2R t'' ML ht''0 ht''1) hε₀A'
  refine ⟨ϑ, θ₁, θ', u₁, u₂, avgRate t'', cq, cA, nA, hϑ, hθ₁, hθ', hu₁, hu₂, avgRate_pos ht''0,
    avgRate_lt_one ht''0 ht''1, hcq, hcA, fun bq εZ hbq hbq1 hεZ => ?_⟩
  have hDg1 : 0 < Dg + 1 := by linarith
  obtain ⟨Dg1, hDg1def⟩ : ∃ D, D = Dg + 1 := ⟨_, rfl⟩
  rw [← hDg1def] at hDg1
  obtain ⟨T₁, hT₁def⟩ : ∃ T₁ : ℝ, T₁ = max (max (max 1 Tq) (max TA Tg)) (Dg1 ^ (1 / ϑ)) :=
    ⟨_, rfl⟩
  have hT₁1 : 1 ≤ T₁ := by rw [hT₁def]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hT₁q : Tq ≤ T₁ := by rw [hT₁def]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hT₁A : TA ≤ T₁ := by rw [hT₁def]; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hT₁g : Tg ≤ T₁ := by rw [hT₁def]; exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hT₁D : Dg1 ^ (1 / ϑ) ≤ T₁ := by rw [hT₁def]; exact le_max_right _ _
  have hbB : 0 ≤ bB := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set SφC := CΦ * (ε₀ + cG * ε₀) with hSφC
  set XmC := qPhiC Bd * ch * 3 * Dg1 ^ 2 + 1 with hXmC
  have hXmC0 : 0 < XmC := by have := qPhiC_nonneg Bd; positivity
  set CQ := 1 + CA * 4 ^ nA + SφC with hCQ
  set DH := 3 * qLphiC * Dg1 + XmC with hDH
  have hDH0 : 0 ≤ DH := by have := qLphiC_nonneg; positivity
  set cH1 := 2 * Mc * (cPhi * DH) ^ (2 / 3 : ℝ) * (1 + 6 * Real.pi) +
    3 * (2 * Mc) * DH ^ (1 / 4 : ℝ) * bB with hcH1
  have hcH10 : 0 ≤ cH1 := by have := cPhi_nonneg; positivity
  set cS := 2 + 2 * (2 * kq * Ma + 1) with hcS
  set cx := kq * Ma + 1 with hcx
  set cr := kQ * Ma + 1 with hcr
  set cj := kJ * (Dp * Dg1 ^ (θ₁ * u₁)) with hcj
  set c0 := kA * (Dp * Dg1 ^ (θ₁ * u₂)) + kQ * (Ca * (Dp * Dg1 ^ θ')) + 1 with hc0
  set DR := Dp * Dg1 + Dp * Dg1 ^ θ₁ with hDR
  set cR1 := (16 + 19 * (Cq * (2 * Cq * cS))) ^ 2 + 4 * DR + 8 * Cq * DR * (2 * Cq * cS) +
    4 * Cq * cj * (2 * Cq * cS) ^ 2 + DR + Cq * c0 * (6 * (2 * Cq * cS) + (2 * Cq * cS) ^ 2) +
    2 * Cq * cx * (2 * Cq * cS) + Cq * cr * (2 * Cq * cS) ^ 2 with hcR1
  have hcR10 : 0 ≤ cR1 := by positivity
  set DB := Ca * (Dp * Dg1 ^ θ') + XmC with hDB
  set cB1 := 2 * CA + 8 * kq * Ma + 8 * kσ * DB + 2 * kσ * (8 * Ma * kl + 4 * Ma) +
    Real.sqrt DB with hcB1
  have hcB10 : 0 ≤ cB1 := by positivity
  refine ⟨(cH1 + cR1) * CQ ^ 3 + cB1, T₁, by positivity, hT₁1,
    fun P₁ P₂ h₁ h₂ δ hδ hδT hD T hT => ?_⟩
  set L := Real.log (1 / δ) with hLdef
  have hLT : T₁ ≤ L := le_log_one_div hδ hδT
  have hT1 : 1 ≤ T := hT₁1.trans hT
  have hL1 : 1 ≤ L := hT₁1.trans hLT
  have hL0 : 0 < L := by linarith
  have hδL : δ ≤ Real.exp (-L) := by
    rw [hLdef, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have r₁ := habMagClass_repPot h₁
  have r₂ := habMagClass_repPot h₂
  have hD' : MagDataErrLe (repPot P₁) (repPot P₂) δ :=
    UnboundedMagneticC4Rep3D.magDataErrLe_congr (aeEqPot_repPot h₁) (aeEqPot_repPot h₂) hD
  obtain ⟨S, hDS, hmS, hsS, hHS⟩ := hGs (repPot P₁) (repPot P₂) r₁ r₂ δ hδ
    (hδT.trans (Real.exp_le_exp.2 (by linarith))) hD'
  have aA : ∀ {P : MagPot}, HabMagClass ε₀ s t M P → ∀ j,
      AEStronglyMeasurable (fun x => (P.A j x : ℂ)) volume := fun hP j =>
    (integrable_of_ball (memLp_ofReal_A hP j) (ae_A_zero hP j)).aestronglyMeasurable
  have l₁ := hKt hM (integrable_g0 h₁).aestronglyMeasurable
    (fun j => (integrable_g h₁ j).aestronglyMeasurable) h₁
  have l₂ := hKt hM (integrable_g0 h₂).aestronglyMeasurable
    (fun j => (integrable_g h₂ j).aestronglyMeasurable) h₂
  have k₁ := hKs hε₀.le (aA h₁) l₁
  have k₂ := hKs hε₀.le (aA h₂) l₂
  have lr₁ := hKt hM (integrable_g0 r₁).aestronglyMeasurable
    (fun j => (integrable_g r₁ j).aestronglyMeasurable) r₁
  have lr₂ := hKt hM (integrable_g0 r₂).aestronglyMeasurable
    (fun j => (integrable_g r₂ j).aestronglyMeasurable) r₂
  have kr₁ := hKs hε₀.le (aA r₁) lr₁
  have kr₂ := hKs hε₀.le (aA r₂) lr₂
  obtain ⟨q₁R, q₂R, qs₁, qs₂, qn₁, qn₂, F₁, F₂⟩ := hGF l₁ l₂ S
  obtain ⟨q₁R', q₂R', -, -, qn₁', qn₂', -, -⟩ := hGF' k₁ k₂ S
  have mc₁ := magCoeff_mono (rateFacts_rep h₁).1 (show (3 / 4 : ℝ) ≤ 4 / 5 by norm_num)
  have mc₂ := magCoeff_mono (rateFacts_rep h₂).1 (show (3 / 4 : ℝ) ≤ 4 / 5 by norm_num)
  obtain ⟨-, -, hN, hAr₁, hAr₂⟩ := hB (by positivity) hML0 kr₁ kr₂ le_rfl mc₁ mc₂ S
  rw [min_eq_left ht''s'] at hN
  -- the size of the gauged difference
  have hH : ∀ j, eLpNorm (potDiff (gQone P₁) (gQtwo P₁ P₂ S) j) 2 volume ≤
      ENNReal.ofReal (Dg1 * L ^ (-ϑ)) := fun j => by
    rw [potDiff_eq_ofReal]
    exact (hHS j).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL0.le _)))
  set εL := Dg1 * L ^ (-ϑ) with hεL
  have hεL0 : 0 < εL := by positivity
  have hεL1 : εL ≤ 1 := mul_rpow_neg_le_one hDg1 hϑ (hT₁D.trans hLT)
  have hpw : ∀ e, εL ^ e = Dg1 ^ e * L ^ (-(ϑ * e)) := fun e => rpow_mul_rpow_neg hDg1.le hL0
  have hle1 : ε₀ ≤ (1 + cG) * ε₀ := by nlinarith
  have hle2 : cG * ε₀ ≤ (1 + cG) * ε₀ := by nlinarith
  obtain ⟨pXA, pXr, pXj, pXG, pXI, pJ⟩ := hPS (gQone P₁) (gQtwo P₁ P₂ S)
    (HabMagClassR.mono q₁R le_rfl hle1) (HabMagClassR.mono q₂R le_rfl hle2) F₁.1.1 F₂.1.1
    F₁.1.2.1 F₂.1.2.1 εL hεL0 hεL1 hH
  rw [← hs'def] at pXA
  -- A2's block at ρ = T^bq, L_Z = T^εZ
  have hρ1 : 1 ≤ T ^ bq := Real.one_le_rpow hT1 hbq.le
  have hρT : T ^ bq ≤ T := by
    calc T ^ bq ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hbq1
      _ = T := Real.rpow_one T
  have hLZ : 1 ≤ T ^ εZ := Real.one_le_rpow hT1 hεZ.le
  obtain ⟨SA, M', K, mA, hSA, hM', hK, hX, hmA, hmAle, hblock⟩ := hAR (gQone P₁) (gQtwo P₁ P₂ S)
    (HabMagClassR.mono q₁R le_rfl hle1) (HabMagClassR.mono q₂R le_rfl hle2) F₁.1 F₂.1 T
    (hT₁A.trans hT) (T ^ bq) (T ^ εZ) hρ1 hρT hLZ
  -- the phase sizes
  have hAi₁ := F₁.2.2.2.2.2.2.2.2
  have hAi₂ := F₂.2.2.2.2.2.2.2.2
  have hHne : ∀ j, eLpNorm (potDiff (gQone P₁) (gQtwo P₁ P₂ S) j) 2 volume ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hH j)
  have hS1ne : ∀ j, slobNorm s (fun y => ((gQone P₁).A j y : ℂ)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Finset.single_le_sum
      (f := fun l => slobNorm s (fun y => ((gQone P₁).A l y : ℂ))) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans qn₁)
  have hS2ne : ∀ j, slobNorm s (fun y => ((gQtwo P₁ P₂ S).A j y : ℂ)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Finset.single_le_sum
      (f := fun l => slobNorm s (fun y => ((gQtwo P₁ P₂ S).A l y : ℂ))) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans q₂R.2.2.1)
  set Sφ := CΦ * ∑ j, ((slobNorm s (fun y => ((gQone P₁).A j y : ℂ))).toReal +
    (slobNorm s (fun y => ((gQtwo P₁ P₂ S).A j y : ℂ))).toReal) with hSφdef
  have hSφ : ∀ U x, ‖cauchyPhase (rotFrameZ U) (qGsA2 (gQone P₁) (gQtwo P₁ P₂ S) ψ (100 * T) U) x‖
      ≤ Sφ := fun U x => hΦ ψ hψc.continuous.measurable hψb hψ0 U (100 * T) (by linarith) _ _
    hAi₁ hAi₂ F₁.1.1 F₂.1.1 hS1ne hS2ne x
  have hSφC' : Sφ ≤ SφC := by
    rw [hSφdef, hSφC, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (sum_toReal_le qn₁ hε₀.le)
      (sum_toReal_le q₂R.2.2.1 (by positivity))) hCΦ
  set Lφ := qLphiC * ∑ j, (eLpNorm (potDiff (gQone P₁) (gQtwo P₁ P₂ S) j) 2 volume).toReal
    with hLφdef
  have hLφ : ∀ U, ∫ z, ‖qGsA2 (gQone P₁) (gQtwo P₁ P₂ S) ψ (100 * T) U z‖ ≤ Lφ := fun U =>
    integral_norm_qGsA2_le hAi₁ hAi₂ hψc.continuous hψb hψ0 (by linarith) hHne U
  have hHj : ∀ j, (eLpNorm (potDiff (gQone P₁) (gQtwo P₁ P₂ S) j) 2 volume).toReal ≤ εL :=
    fun j => ofReal_toReal_le (hH j) hεL0.le
  have hLφb : Lφ ≤ DH * L ^ (-ϑ) := by
    have h3 : ∑ j, (eLpNorm (potDiff (gQone P₁) (gQtwo P₁ P₂ S) j) 2 volume).toReal ≤ 3 * εL := by
      calc _ ≤ ∑ _j : Fin 3, εL := Finset.sum_le_sum fun j _ => hHj j
        _ = 3 * εL := by simp
    have hq := qLphiC_nonneg
    calc Lφ ≤ qLphiC * (3 * εL) := mul_le_mul_of_nonneg_left h3 hq
      _ = (3 * qLphiC * Dg1) * L ^ (-ϑ) := by rw [hεL]; ring
      _ ≤ DH * L ^ (-ϑ) := mul_le_mul_of_nonneg_right (by rw [hDH]; linarith)
          (Real.rpow_nonneg hL0.le _)
  set Xm := XmC * T ^ (2 : ℝ) * L ^ (-(2 * ϑ)) with hXmdef
  have hXm0 : 0 < Xm := by positivity
  have hmφ := lintegral_qWphi_le hAi₁ hAi₂ hψc hψb hψd hψ0 (show (1 : ℝ) ≤ 100 * T by linarith)
    hHne
  have hmφX : ENNReal.ofReal (qPhiC Bd * (h1Bound (100 * T) + 1) *
      ∑ j, (eLpNorm (potDiff (gQone P₁) (gQtwo P₁ P₂ S) j) 2 volume).toReal ^ 2) ≤
      ENNReal.ofReal Xm := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ∑ j, (eLpNorm (potDiff (gQone P₁) (gQtwo P₁ P₂ S) j) 2 volume).toReal ^ 2 ≤
        3 * εL ^ 2 := by
      calc _ ≤ ∑ _j : Fin 3, εL ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ ENNReal.toReal_nonneg (hHj j) 2
        _ = 3 * εL ^ 2 := by simp
    have hε2 : εL ^ 2 = Dg1 ^ 2 * L ^ (-(2 * ϑ)) := by
      rw [hεL, mul_pow, ← Real.rpow_natCast (L ^ (-ϑ)), ← Real.rpow_mul hL0.le]
      congr 2; push_cast; ring
    have hq := qPhiC_nonneg Bd
    have hhT := hh T hT1
    have hT2 : T ^ (2 : ℝ) = T ^ 2 := Real.rpow_two T
    have hLp : 0 ≤ L ^ (-(2 * ϑ)) := Real.rpow_nonneg hL0.le _
    calc qPhiC Bd * (h1Bound (100 * T) + 1) *
          ∑ j, (eLpNorm (potDiff (gQone P₁) (gQtwo P₁ P₂ S) j) 2 volume).toReal ^ 2
        ≤ qPhiC Bd * (ch * T ^ 2) * (3 * εL ^ 2) := by
          gcongr
      _ = (qPhiC Bd * ch * 3 * Dg1 ^ 2) * T ^ (2 : ℝ) * L ^ (-(2 * ϑ)) := by
          rw [hε2, hT2]; ring
      _ ≤ Xm := by
          rw [hXmdef]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hXmC]; linarith)
            (by positivity)) hLp
  -- the split q block
  have hT0 : 0 < T := by linarith
  have hsm₁ : ∑ j, slobNorm s' (fun x => ((gQone P₁).A j x : ℂ)) ≤ ENNReal.ofReal εq :=
    qn₁'.trans (ENNReal.ofReal_le_ofReal
      (by linarith only [mul_nonneg (mul_nonneg hKs0.le hcG') hε₀.le, hε₀q]))
  have hsm₂ : ∑ j, slobNorm s' (fun x => ((gQtwo P₁ P₂ S).negA.A j x : ℂ)) ≤ ENNReal.ofReal εq :=
    qn₂'.trans (ENNReal.ofReal_le_ofReal
      (by linarith only [mul_nonneg hKs0.le hε₀.le, hε₀q]))
  obtain ⟨η, β, hHB, hη, hβ⟩ := hRt (habQFacts_of_classR q₁R') (habQFacts_of_classR q₂R')
    F₁.2.1 F₂.2.1 F₁.1.2.1 F₂.1.2.1 F₁.2.2.2.2.2.2.2.1 F₂.2.2.2.2.2.2.2.1
    F₁.2.2.2.1 F₁.2.2.2.2.1 F₂.2.2.2.1 F₂.2.2.2.2.1 hψ0 F₁.1.1 F₂.1.1 (rq := 3 / 4) (Rq := 9 / 10)
    F₁.2.2.1 F₂.2.2.1 (by norm_num) (by norm_num) F₁.1.2.2.1 F₁.1.2.2.2 F₂.1.2.2.1 F₂.1.2.2.2
    hN F₁.2.2.2.2.2.1 F₁.2.2.2.2.2.2.1 F₂.2.2.2.2.2.1 F₂.2.2.2.2.2.2.1 hAr₁ hAr₂ hsm₁ hsm₂
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    pXA pXr pXj pXI pXG (hT₁q.trans hT) hδ.le hDS hSA hM' hK hXm0 hmA
    hblock hSφ hLφ (measurable_qWphi hAi₁ hAi₂ hψc hψ0 (by positivity)) hmφ hmφX pJ
  -- the rows R5
  set ra := avgRate t'' with hra
  have hra0 : 0 < ra := avgRate_pos ht''0
  have hSφC0 : 0 ≤ SφC := by positivity
  set Q := 1 + SA + M' + K + SφC with hQdef
  have hSφ0 : 0 ≤ Sφ := by rw [hSφdef]; positivity
  have hLφ0 : 0 ≤ Lφ := by have := qLphiC_nonneg; rw [hLφdef]; positivity
  have hQ1 : 1 ≤ Q := by linarith only [hSA, hM', hK, hSφC0]
  have hKQ : K ≤ Q := by linarith only [hSA, hM', hK, hSφC0]
  have hMQ : M' ≤ Q := by linarith only [hSA, hM', hK, hSφC0]
  have hSAQ : SA ≤ Q := by linarith only [hSA, hM', hK, hSφC0]
  have hSφQ : Sφ ≤ Q := by linarith only [hSA, hM', hK, hSφC', hSφC0]
  obtain ⟨n0, nj⟩ := eLpNorm_gDiff_le_of_rateNorms hN F₁.2.2.2.2.2.1.aestronglyMeasurable
    F₂.2.2.2.2.2.1.aestronglyMeasurable (fun j => (F₁.2.2.2.2.2.2.1 j).aestronglyMeasurable)
    (fun j => (F₂.2.2.2.2.2.2.1 j).aestronglyMeasurable) hMc
  have hTL : 0 ≤ T ^ (2 : ℝ) * L ^ (-(2 * ϑ)) := by positivity
  have hXmb : Xm ≤ DH * T ^ (2 : ℝ) * L ^ (-(2 * ϑ)) := by
    rw [hXmdef, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by have := qLphiC_nonneg; positivity))
      hTL
  have eH := qEtaH_rate (P₁ := gQone P₁) (P₂ := gQtwo P₁ P₂ S) (Q := Q) (D := DH) (L := L) (a := ϑ)
    (Mc := 2 * Mc) hK hSφ0 hLφ0 hXm0.le hT1 hbq.le (by positivity) hDH0 hL0 hQ1 hKQ hSφQ hLφb
    hXmb n0 nj
  -- the inputs of the remainder row
  have tle : ∀ {x y : ℝ}, x ≤ y → T ^ x ≤ T ^ y := fun h => Real.rpow_le_rpow_of_exponent_le hT1 h
  have hε0b : kA * (Dp * εL ^ (θ₁ * u₂)) + kQ * (T ^ (-ra) * (Ca * (Dp * εL ^ θ'))) +
      T ^ (-1 : ℝ) ≤ c0 * (L ^ (-(ϑ * θ₁ * u₂)) + T ^ (-ra) * L ^ (-(ϑ * θ')) + T ^ (-1 : ℝ)) := by
    rw [hpw, hpw, show ϑ * (θ₁ * u₂) = ϑ * θ₁ * u₂ by ring, hc0]
    have e : kA * (Dp * (Dg1 ^ (θ₁ * u₂) * L ^ (-(ϑ * θ₁ * u₂)))) +
        kQ * (T ^ (-ra) * (Ca * (Dp * (Dg1 ^ θ' * L ^ (-(ϑ * θ')))))) + T ^ (-1 : ℝ) =
        (kA * (Dp * Dg1 ^ (θ₁ * u₂))) * L ^ (-(ϑ * θ₁ * u₂)) +
        (kQ * (Ca * (Dp * Dg1 ^ θ'))) * (T ^ (-ra) * L ^ (-(ϑ * θ'))) + T ^ (-1 : ℝ) := by ring
    rw [e]
    exact le_mul_sum3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity)
  have hεqb : kQ * (T ^ (-ra) * Ma) + T ^ (-(ra / 2)) ≤ cr * T ^ (-(ra / 2)) :=
    two_term_le hkQ hMa (tle (by linarith))
  have hXb : (kq * (T ^ (-cq) * Ma) + T ^ (-(cq / 2))) * M' ≤ cx * T ^ (-(cq / 2)) * Q := by
    rw [mul_assoc]
    calc (kq * (T ^ (-cq) * Ma) + T ^ (-(cq / 2))) * M' ≤ (cx * T ^ (-(cq / 2))) * M' :=
          mul_le_mul_of_nonneg_right (two_term_le hkq hMa (tle (by linarith))) hM'
      _ ≤ (cx * T ^ (-(cq / 2))) * Q := mul_le_mul_of_nonneg_left hMQ (by positivity)
      _ = cx * (T ^ (-(cq / 2)) * Q) := by ring
  have hεjb : kJ * (T ^ (-ra) * (Dp * εL ^ (θ₁ * u₁))) ≤
      cj * (T ^ (-ra) * L ^ (-(ϑ * θ₁ * u₁))) := by
    rw [hpw, show ϑ * (θ₁ * u₁) = ϑ * θ₁ * u₁ by ring, hcj]; apply le_of_eq; ring
  have hw : kq * (T ^ (-cq) * (2 * Ma)) + T ^ (-(cq / 2)) ≤ 2 * kq * Ma + 1 := by
    have a := rpow_neg_le_one hT1 hcq.le
    have b := rpow_neg_le_one hT1 (show 0 ≤ cq / 2 by positivity)
    have c : kq * (T ^ (-cq) * (2 * Ma)) ≤ kq * (1 * (2 * Ma)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (by positivity)) hkq
    linarith only [b, c]
  have hSb : Real.sqrt (2 * SA + 2 * ((kq * (T ^ (-cq) * (2 * Ma)) + T ^ (-(cq / 2))) * M') ^ 2)
      ≤ cS * Q := sqrt_le_cS hSA (by positivity) hw hM' hSAQ hMQ hQ1
  have hJb : Dp * εL ≤ DR * L ^ (-ϑ) := by
    rw [hεL, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [hDR]; exact le_add_of_nonneg_right (by positivity))
      (by positivity)
  have hGb : Dp * εL ^ θ₁ ≤ DR * L ^ (-(ϑ * θ₁)) := by
    rw [hpw, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [hDR]; exact le_add_of_nonneg_left (by positivity))
      (by positivity)
  have hIb : (magHDat (gQone P₁) (gQtwo P₁ P₂ S) * (ENNReal.ofReal M' * ENNReal.ofReal M')).toReal ≤
      DR * Q ^ 2 * L ^ (-(ϑ * θ₁)) := by
    have hm : magHDat (gQone P₁) (gQtwo P₁ P₂ S) * (ENNReal.ofReal M' * ENNReal.ofReal M') ≤
        ENNReal.ofReal (Dp * εL ^ θ₁ * (M' * M')) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hM']
      exact mul_le_mul_left pXI _
    refine (ofReal_toReal_le hm (by positivity)).trans ?_
    have hMM : M' * M' ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul hMQ hMQ hM' (by linarith only [hQ1])
    calc Dp * εL ^ θ₁ * (M' * M') ≤ (DR * L ^ (-(ϑ * θ₁))) * Q ^ 2 :=
          mul_le_mul hGb hMM (by positivity) (by positivity)
      _ = DR * Q ^ 2 * L ^ (-(ϑ * θ₁)) := by ring
  have eR := qEtaRs_rate (C := Cq) (T := T) (δ := δ) (L := L) (a := ϑ) (θ := θ₁) (θ' := θ')
    (u₁ := u₁) (u₂ := u₂) (r := ra) (cq := cq) (Q := Q) (D := DR) (cS := cS) (cj := cj)
    (c0 := c0) (cx := cx) (cr := cr) hCq hT1 hδ.le hδL (by positivity) (by positivity)
    (by positivity) (by positivity) (Real.sqrt_nonneg _) hM' hK (by positivity) (by positivity)
    hL0 hQ1 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hSb hMQ hKQ hJb hGb hεjb hIb hε0b hXb hεqb
  -- η
  set rowH := T ^ bq * L ^ (-(2 * ϑ / 3)) + T ^ (1 / 2 : ℝ) * L ^ (-(ϑ / 2)) with hrowH
  set rowR := T * L ^ (-ϑ) + T ^ (1 / 2 : ℝ) * L ^ (-(ϑ * θ₁)) + T ^ (1 - ra) * L ^ (-(ϑ * θ₁ * u₁)) +
    L ^ (-(ϑ * θ₁)) + T ^ (1 / 2 : ℝ) * (L ^ (-(ϑ * θ₁ * u₂)) + T ^ (-ra) * L ^ (-(ϑ * θ')) +
      T ^ (-1 : ℝ)) + T ^ (-(cq / 2)) + T ^ (-(ra / 2)) + T ^ (2 : ℝ) * Real.exp (-L + 4 * T)
    with hrowR
  have hηb : η ≤ cH1 * Q ^ 3 * rowH + cR1 * Q ^ 2 * rowR := hη.trans (add_le_add eH eR)
  have hrowH0 : 0 ≤ rowH := by positivity
  have hrowR0 : 0 ≤ rowR := by positivity
  have hQ0 : 0 ≤ Q := by linarith only [hQ1]
  have hQ23 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
  set E1 := T ^ ((bq + εZ) * (nA : ℝ)) with hE1
  have hE11 : 1 ≤ E1 := Real.one_le_rpow hT1 (by positivity)
  have hX4 : SA + M' + K ≤ CA * 4 ^ nA * E1 := by
    refine hX.trans ?_
    have h1 : (1 + T ^ bq) ^ nA ≤ (2 * T ^ bq) ^ nA :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hρ1]) nA
    have h2 : (1 + T ^ εZ) ^ nA ≤ (2 * T ^ εZ) ^ nA :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hLZ]) nA
    have e : (2 * T ^ bq) ^ nA * (2 * T ^ εZ) ^ nA = 4 ^ nA * E1 := by
      rw [← mul_pow, hE1, Real.rpow_mul hT0.le, Real.rpow_natCast, Real.rpow_add hT0]
      rw [show (2 * T ^ bq * (2 * T ^ εZ)) = 4 * (T ^ bq * T ^ εZ) by ring, mul_pow]
    calc CA * (1 + T ^ bq) ^ nA * (1 + T ^ εZ) ^ nA ≤ CA * (2 * T ^ bq) ^ nA * (2 * T ^ εZ) ^ nA := by
          gcongr
      _ = CA * 4 ^ nA * E1 := by rw [mul_assoc, e, ← mul_assoc]
  have hQE : Q ≤ CQ * E1 := by
    have a : 1 ≤ E1 := hE11
    have b : 0 ≤ CA * 4 ^ nA := by positivity
    have c : SφC ≤ SφC * E1 := le_mul_of_one_le_right hSφC0 a
    rw [hQdef, hCQ]
    nlinarith only [hX4, a, b, c]
  have hQ3 : Q ^ 3 ≤ CQ ^ 3 * T ^ (((3 * nA : ℕ) : ℝ) * (bq + εZ)) := by
    have e : E1 ^ 3 = T ^ (((3 * nA : ℕ) : ℝ) * (bq + εZ)) := by
      rw [hE1, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
    rw [← e, ← mul_pow]
    exact pow_le_pow_left₀ hQ0 hQE 3
  have hrow : qRowEta ϑ θ₁ θ' u₁ u₂ ra cq bq T L = rowH + rowR := by
    rw [hrowH, hrowR]; unfold qRowEta; ring
  have hE3 : 0 ≤ T ^ (((3 * nA : ℕ) : ℝ) * (bq + εZ)) := by positivity
  have hCQ0 : 0 ≤ CQ ^ 3 := by positivity
  -- β
  have hmA' : mA.toReal ≤ CA * (T ^ (-cA) + T ^ (-(2 * εZ))) := by
    have e : (T ^ εZ) ^ (-(2 : ℝ)) = T ^ (-(2 * εZ)) := by
      rw [← Real.rpow_mul hT0.le]; ring_nf
    rw [← e]; exact hmAle
  have hXrb : Ca * (Dp * εL ^ θ') ≤ DB * L ^ (-(ϑ * θ')) := by
    rw [hpw, show Ca * (Dp * (Dg1 ^ θ' * L ^ (-(ϑ * θ')))) = (Ca * (Dp * Dg1 ^ θ')) *
      L ^ (-(ϑ * θ')) by ring]
    exact mul_le_mul_of_nonneg_right (by rw [hDB]; exact le_add_of_nonneg_right hXmC0.le)
      (by positivity)
  have hXmB : Xm ≤ DB * T ^ (2 : ℝ) * L ^ (-(2 * ϑ)) := by
    rw [hXmdef, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hTL
  have eB := qBeta_rate (CA := CA) (cA := cA) (cq := cq) (εZ := εZ) (D := DB) (L := L) (a := ϑ) (θ' := θ')
    (kl := kl) hT1 hCA hkq hMa hkσ hra0.le (by positivity) (by positivity) hL0 hkl hmA' hXrb hXmB
  have hβb : β ≤ cB1 * qRowBeta ϑ θ' ra cq εZ cA T L := hβ.trans eB
  have hβm : qRowBeta ϑ θ' ra cq εZ cA T L ≤ qRowBeta ϑ θ' ra cq εZ (min cA 1) T L := by
    unfold qRowBeta
    exact add_le_add le_rfl (tle (neg_le_neg (min_le_left _ _)))
  refine ⟨η, β, ?_, ?_, ?_⟩
  · rw [← gQ_qHat h₁ h₂ S]; exact hHB
  · rw [hrow]
    calc η ≤ cH1 * Q ^ 3 * rowH + cR1 * Q ^ 2 * rowR := hηb
      _ ≤ (cH1 + cR1) * Q ^ 3 * (rowH + rowR) := by
          exact two_row_le hcH10 hcR10 hQ23 (pow_nonneg hQ0 2) hrowH0 hrowR0
      _ ≤ (cH1 + cR1) * (CQ ^ 3 * T ^ (((3 * nA : ℕ) : ℝ) * (bq + εZ))) * (rowH + rowR) := by
          gcongr
      _ ≤ ((cH1 + cR1) * CQ ^ 3 + cB1) * T ^ (((3 * nA : ℕ) : ℝ) * (bq + εZ)) *
            (rowH + rowR) := by
          rw [← mul_assoc ((cH1 + cR1)) (CQ ^ 3)]
          exact le_add_const_mul hcB10 hE3 (add_nonneg hrowH0 hrowR0)
  · calc β ≤ cB1 * qRowBeta ϑ θ' ra cq εZ (min cA 1) T L :=
          hβb.trans (mul_le_mul_of_nonneg_left hβm hcB10)
      _ ≤ ((cH1 + cR1) * CQ ^ 3 + cB1) * qRowBeta ϑ θ' ra cq εZ (min cA 1) T L :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (qRowBeta_nonneg hT1 hL0)

/-- `HabStep6Bound` is monotone in both bounds. -/
theorem habStep6Bound_mono {qh : R3 → ℂ} {ρ η β η' β' : ℝ} (h : HabStep6Bound qh ρ η β)
    (hη : η ≤ η') (hβ : β ≤ β') : HabStep6Bound qh ρ η' β' := by
  obtain ⟨Bad, hm, hb, hq⟩ := h
  exact ⟨Bad, hm, hb.trans (ENNReal.ofReal_le_ofReal hβ), fun r hr U hU => (hq r hr U hU).trans hη⟩

/-- The rate `cβ` of `qExponents_choice` is at most its `c₁`. -/
theorem cbeta_le_of_row {a θ' r cq εZ c₁ cβ C₀ γ₂ κ : ℝ} (hγ : 0 < γ₂) (hκ : 0 < κ)
    (h : ∀ T : ℝ, 1 ≤ T → qRowBeta a θ' r cq εZ c₁ T (T ^ (1 / γ₂) / κ) ≤ C₀ * T ^ (-cβ)) :
    cβ ≤ c₁ := by
  have := nonpos_of_rpow_le (x := cβ - c₁) (C := C₀) (fun T hT => by
    have hT0 : 0 < T := by linarith
    have hL : 0 < T ^ (1 / γ₂) / κ := by positivity
    have hu : 0 ≤ (1 + Real.log T) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by linarith [Real.log_nonneg hT]) _
    have hb := h T hT
    unfold qRowBeta at hb
    have hrest : 0 ≤ T * (T ^ (1 / γ₂) / κ) ^ (-a) +
        (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (1 - r) * (T ^ (1 / γ₂) / κ) ^ (-(a * θ')) +
        T ^ (-(cq / 2)) + (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (-(r / 2)) + T ^ (-(2 * εZ)) := by
      positivity
    have h1 : T ^ (-c₁) ≤ C₀ * T ^ (-cβ) := by linarith only [hb, hrest]
    have e : T ^ (cβ - c₁) = T ^ (-c₁) * T ^ cβ := by
      rw [← Real.rpow_add hT0]; ring_nf
    have e2 : C₀ * T ^ (-cβ) * T ^ cβ = C₀ := by
      rw [mul_assoc, ← Real.rpow_add hT0]; simp
    rw [e, ← e2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity))
  linarith

set_option maxHeartbeats 1000000 in
/-- **R6b: the q half of Theorem A** at `T = (κ log(1/δ))^γ₂` (statement frozen in
`ms9/r6b/A3_CLOSE_STATEMENT.lean`). -/
theorem qPairInput_of_rate {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψc : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
    (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0) (hψb : ∀ x, ‖ψ x‖ ≤ 1) {Bd : ℝ}
    (hψd : ∀ i x, ‖pd i ψ x‖ ≤ Bd)
    {εA : ℝ} (hεA : 0 < εA)
    (hA2 : ∀ t M : ℝ, 0 < t → t < 1 → HabA2RateIn s t εA M θ ψ)
    (hA2R : ∀ t M : ℝ, 0 < t → t < 1 → HabA2RateInR (4 / 5) s t εA M θ ψ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t M : ℝ, 0 < t → t < 1 → 0 ≤ M → ∀ κ : ℝ, 0 < κ →
      ∃ γ₂ bq c s₂ C3 Bq T₀ : ℝ, 0 < γ₂ ∧ γ₂ ≤ 1 ∧ 0 < bq ∧ 3 * bq < c ∧ 0 < s₂ ∧
        0 ≤ C3 ∧ 0 ≤ Bq ∧ 1 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-(T₀ / κ)) → MagDataErrLe P₁ P₂ δ →
          QPairInput bq c s₂ C3 Bq P₁ P₂ ((κ * Real.log (1 / δ)) ^ γ₂) := by
  obtain ⟨ε₀, hε₀, hR⟩ := qPair_rate_bound hs hs1 hθ hθs hψc hψ1 hψ0 hψb hψd hεA hA2 hA2R
  refine ⟨ε₀, hε₀, fun t M ht ht1 hM κ hκ => ?_⟩
  obtain ⟨a, θ₁, θ', u₁, u₂, r, cq, cA, nA, ha, hθ₁, hθ', hu₁, hu₂, hr, hr1, hcq, hcA, hB⟩ :=
    hR t M ht ht1 hM
  obtain ⟨γ₂, εZ, bq, cη, cβ, C₀, hγ, hγ1, hεZ, hbq, hcη, hcβ, hC₀, hbqc, hrow⟩ :=
    qExponents_choice a θ₁ θ' u₁ u₂ r cq (min cA 1) 2 κ (3 * nA) ha hθ₁ hθ' hu₁ hu₂ hr hr1 hcq
      (lt_min hcA one_pos) (by norm_num) hκ
  have hrE : ∀ T : ℝ, 1 ≤ T → T ^ (((3 * nA : ℕ) : ℝ) * (bq + εZ)) *
      qRowEta a θ₁ θ' u₁ u₂ r cq bq T (T ^ (1 / γ₂) / κ) ≤ C₀ * T ^ (-cη) := by
    intro T hT
    have h := (hrow T hT).1
    unfold qRowEta; exact h
  have hrB : ∀ T : ℝ, 1 ≤ T →
      qRowBeta a θ' r cq εZ (min cA 1) T (T ^ (1 / γ₂) / κ) ≤ C₀ * T ^ (-cβ) := by
    intro T hT
    have h := (hrow T hT).2
    unfold qRowBeta; exact h
  have hcβ1 : cβ ≤ min cA 1 := cbeta_le_of_row hγ hκ hrB
  have hc2 := min_le_right (2 * cη) (cβ - 2 * bq)
  have hbq1 : bq ≤ 1 := by
    have := min_le_right cA 1
    linarith only [hbqc, hc2, hcβ1, this]
  obtain ⟨C, T₁, hC, hT₁, hP⟩ := hB bq εZ hbq hbq1 hεZ
  obtain ⟨Kc, hKc, hK⟩ := norm_qHat_le_class (ε := ε₀) (s := s) (t := t) hM
  obtain ⟨Bm, hBm, hMom⟩ := qMoment_le (ε₀ := ε₀) (s := s) (M := M) (half_pos ht)
    (half_lt_self ht) (by linarith)
  set c := min (2 * cη) (cβ - 2 * bq) with hcdef
  set T₀ := max (max 1 (κ * T₁)) (T₁ ^ (1 / γ₂)) with hT₀
  have hT₀1 : 1 ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨γ₂, bq, c, t / 2, (C * C₀) ^ 2 + Kc ^ 2 * (C * C₀), Bm, T₀, hγ, hγ1.le, hbq, hbqc,
    half_pos ht, by positivity, hBm, hT₀1, ?_⟩
  intro P₁ P₂ h₁ h₂ δ hδ hδT hD
  -- `L = log(1/δ) ≥ T₀/κ`
  have hlog : T₀ / κ ≤ Real.log (1 / δ) := by
    have := Real.log_le_log hδ hδT
    rw [Real.log_exp] at this
    rw [one_div, Real.log_inv]; linarith
  have hκL : T₀ ≤ κ * Real.log (1 / δ) := by
    have := (div_le_iff₀ hκ).1 hlog; linarith
  have hL0 : 0 ≤ κ * Real.log (1 / δ) := by linarith
  set T := (κ * Real.log (1 / δ)) ^ γ₂ with hTdef
  have hT1 : 1 ≤ T := Real.one_le_rpow (hT₀1.trans hκL) hγ.le
  have hT0 : 0 < T := by linarith
  have hTT₁ : T₁ ≤ T := by
    have h1 : T₁ ^ (1 / γ₂) ≤ κ * Real.log (1 / δ) := (le_max_right _ _).trans hκL
    have h2 := Real.rpow_le_rpow (by positivity) h1 hγ.le
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hγ.ne', Real.rpow_one] at h2
  have hδ1 : δ ≤ Real.exp (-T₁) := by
    refine hδT.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [le_div_iff₀ hκ, mul_comm]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hLe : T ^ (1 / γ₂) / κ = Real.log (1 / δ) := by
    rw [hTdef, ← Real.rpow_mul hL0, mul_one_div_cancel hγ.ne', Real.rpow_one]
    field_simp
  obtain ⟨η, β, hHB, hη, hβ⟩ := hP P₁ P₂ h₁ h₂ δ hδ hδ1 hD T hTT₁
  have eE := hrE T hT1
  have eB := hrB T hT1
  rw [hLe] at eE eB
  have hη' : η ≤ C * C₀ * T ^ (-cη) := by
    calc η ≤ C * (T ^ (((3 * nA : ℕ) : ℝ) * (bq + εZ)) *
          qRowEta a θ₁ θ' u₁ u₂ r cq bq T (Real.log (1 / δ))) := by rw [← mul_assoc]; exact hη
      _ ≤ C * (C₀ * T ^ (-cη)) := mul_le_mul_of_nonneg_left eE hC
      _ = C * C₀ * T ^ (-cη) := by ring
  have hβ' : β ≤ C * C₀ * T ^ (-cβ) := by
    calc β ≤ C * qRowBeta a θ' r cq εZ (min cA 1) T (Real.log (1 / δ)) := hβ
      _ ≤ C * (C₀ * T ^ (-cβ)) := mul_le_mul_of_nonneg_left eB hC
      _ = C * C₀ * T ^ (-cβ) := by ring
  have hbqT : 1 ≤ T ^ bq := Real.one_le_rpow hT1 hbq.le
  refine ⟨measurable_qHat_diff h₁ h₂, hMom P₁ P₂ h₁ h₂, C * C₀ * T ^ (-cη), C * C₀ * T ^ (-cβ),
    Kc * T ^ bq, by positivity, fun k hk => hK h₁ h₂ hbqT k hk,
    habStep6Bound_mono hHB hη' hβ', ?_⟩
  have hc1 := min_le_left (2 * cη) (cβ - 2 * bq)
  have e1 : (T ^ (-cη)) ^ 2 ≤ T ^ (-c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith only [hc1])
  have e2 : (T ^ bq) ^ 2 * T ^ (-cβ) ≤ T ^ (-c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith only [hc2])
  calc (C * C₀ * T ^ (-cη)) ^ 2 + (Kc * T ^ bq) ^ 2 * (C * C₀ * T ^ (-cβ))
      = (C * C₀) ^ 2 * (T ^ (-cη)) ^ 2 + Kc ^ 2 * (C * C₀) * ((T ^ bq) ^ 2 * T ^ (-cβ)) := by
        ring
    _ ≤ (C * C₀) ^ 2 * T ^ (-c) + Kc ^ 2 * (C * C₀) * T ^ (-c) := by gcongr
    _ = ((C * C₀) ^ 2 + Kc ^ 2 * (C * C₀)) * T ^ (-c) := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPairInput3D
