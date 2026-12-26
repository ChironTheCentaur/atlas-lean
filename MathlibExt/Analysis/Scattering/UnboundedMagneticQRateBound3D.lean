/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQRateSplit3D

/-!
# Rate of the split q block (Theorem A, q rate chain, step R5)

The `η`, `β` of `habStep6Bound_rate_split` are bounded by `C T^{-cη}`, `C T^{-cβ}` from the rows
of `qExponents_choice` (`ms9/qexp`), given the pair bounds `X ≲ L^{-…}` (`L = log 1/δ`) and the
prefactor bounds `SA, M, K, Sφ ≲ T^{E₀}` with `3 E₀ ≤ E`.
-/

set_option autoImplicit false
-- the row lemmas keep sign hypotheses in their interface for the callers
set_option linter.unusedVariables false

@[expose] public noncomputable section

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

open MathlibExt.Analysis.Scattering.UnboundedMagneticQRateSplit3D

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQRateBound3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The real form of `qA`. -/
def qaR (L S : ℝ) : ℝ :=
  ((2 * Real.pi)⁻¹ * (L * ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * 1), ‖w‖⁻¹)) ^ (2 / 3 : ℝ) *
    S ^ (1 / 3 : ℝ)

/-- `|B|^{1/6}`. -/
def bB : ℝ := (μB univ).toReal ^ (1 / 6 : ℝ)

theorem exp_max_log_le {K : ℝ} (hK : 0 ≤ K) : Real.exp (max (Real.log K) 0) ≤ max K 1 := by
  rcases le_or_gt (Real.log K) 0 with h | h
  · rw [max_eq_right h, Real.exp_zero]; exact le_max_right _ _
  · rw [max_eq_left h.le]
    rcases hK.eq_or_lt with h0 | h0
    · subst h0; simp at h
    · rw [Real.exp_log h0]; exact le_max_left _ _

theorem qEtaH_toReal_le {P₁ P₂ : MagPot} {K S L lam ρ Mc : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hL : 0 ≤ L) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hMc : 0 ≤ Mc)
    (n0 : eLpNorm (g0Diff P₁ P₂) 3 μB ≤ ENNReal.ofReal Mc)
    (nj : ∀ j, eLpNorm (gDiff P₁ P₂ j) 3 μB ≤ ENNReal.ofReal Mc) :
    (qEtaH P₁ P₂ K S L lam ρ).toReal ≤
      max K 1 * (Mc * qaR L S + 3 * (Mc * (lam ^ (1 / 2 : ℝ) * bB) + 2 * Real.pi * ρ * (Mc * qaR L S))) := by
  have hI : 0 ≤ ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * 1), ‖w‖⁻¹ :=
    integral_nonneg fun _ => inv_nonneg.2 (norm_nonneg _)
  have hqa : 0 ≤ qaR L S := by unfold qaR; positivity
  have hb0 : 0 ≤ bB := by unfold bB; positivity
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have hq : qA L S = ENNReal.ofReal (qaR L S) := by
    unfold qA qaR
    have hx : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * (L * ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * 1), ‖w‖⁻¹) := by
      positivity
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx _), ← ENNReal.ofReal_rpow_of_nonneg hx (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hS (by norm_num)]
  have hb : μB univ ^ (1 / 6 : ℝ) = ENNReal.ofReal bB := by
    unfold bB
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hl : ENNReal.ofReal lam ^ (1 / 2 : ℝ) = ENNReal.ofReal (lam ^ (1 / 2 : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg hlam (by norm_num)
  have hexp : ENNReal.ofReal (Real.exp (max (Real.log K) 0)) ≤ ENNReal.ofReal (max K 1) :=
    ENNReal.ofReal_le_ofReal (exp_max_log_le hK)
  unfold qEtaH
  rw [hq, hb, hl]
  calc _ ≤ ENNReal.ofReal (max K 1) * (ENNReal.ofReal Mc * ENNReal.ofReal (qaR L S) +
        ∑ _j : Fin 3, (ENNReal.ofReal Mc * (ENNReal.ofReal (lam ^ (1 / 2 : ℝ)) * ENNReal.ofReal bB) +
          ENNReal.ofReal (2 * Real.pi * ρ) * (ENNReal.ofReal Mc * ENNReal.ofReal (qaR L S)))) := by
        gcongr with j
        · exact nj j
        · exact nj j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, nsmul_eq_mul]
        rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- The prefactor of the remainder rows: `S ≤ cS Q`. -/
theorem sqrtS_le {SA M Sq s₀ Q : ℝ} (hQ : 1 ≤ Q) (hSA0 : 0 ≤ SA) (hSA : SA ≤ Q) (hM0 : 0 ≤ M)
    (hM : M ≤ Q) (hSq0 : 0 ≤ Sq) (hSq : Sq ≤ s₀) :
    Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2) ≤ Real.sqrt (2 + 2 * s₀ ^ 2) * Q := by
  have hs₀ : 0 ≤ s₀ := hSq0.trans hSq
  have hQ0 : 0 ≤ Q := by linarith
  rw [← Real.sqrt_sq hQ0, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h1 : SA ≤ Q ^ 2 := hSA.trans (by nlinarith)
  have h2 : Sq * M ≤ s₀ * Q := mul_le_mul hSq hM hM0 hs₀
  have h3 : (Sq * M) ^ 2 ≤ (s₀ * Q) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

theorem rpow_neg_le_one' {T x : ℝ} (hT : 1 ≤ T) (hx : 0 ≤ x) : T ^ (-x) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)

theorem one_le_rpow' {T x : ℝ} (hT : 1 ≤ T) (hx : 0 ≤ x) : 1 ≤ T ^ x :=
  Real.one_le_rpow hT hx

/-- `(D L^{-x})^p = D^p L^{-(x p)}`. -/
theorem rpow_bound {X D L x p : ℝ} (hX : 0 ≤ X) (hD : 0 ≤ D) (hL : 0 < L) (hp : 0 ≤ p)
    (h : X ≤ D * L ^ (-x)) : X ^ p ≤ D ^ p * L ^ (-(x * p)) := by
  calc X ^ p ≤ (D * L ^ (-x)) ^ p := Real.rpow_le_rpow hX h hp
    _ = _ := by
      rw [Real.mul_rpow hD (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]; ring_nf

theorem le_cube {Q x : ℝ} (hQ : 1 ≤ Q) (hx : x ≤ Q) : x ≤ Q ^ 3 := by
  have h : 0 ≤ Q * (Q - 1) * (Q + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith

/-- The constant of the phase rows. -/
def cPhi : ℝ := (2 * Real.pi)⁻¹ * ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * 1), ‖w‖⁻¹

theorem cPhi_nonneg : 0 ≤ cPhi := by
  unfold cPhi
  have : 0 ≤ ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * 1), ‖w‖⁻¹ :=
    integral_nonneg fun _ => inv_nonneg.2 (norm_nonneg _)
  positivity

/-- **Rows 1a, 1b** (the phase part of `η`). -/
theorem qEtaH_rate {P₁ P₂ : MagPot} {K Sφ Lφ Xm T bq Mc D L a Q : ℝ} (hK : 0 ≤ K) (hSφ0 : 0 ≤ Sφ)
    (hLφ0 : 0 ≤ Lφ) (hXm : 0 ≤ Xm) (hT : 1 ≤ T) (hbq : 0 ≤ bq) (hMc : 0 ≤ Mc) (hD : 0 ≤ D)
    (hL : 0 < L) (hQ : 1 ≤ Q) (hKQ : K ≤ Q) (hSφ : Sφ ≤ Q) (hLφ : Lφ ≤ D * L ^ (-a))
    (hXmb : Xm ≤ D * T ^ (2 : ℝ) * L ^ (-(2 * a)))
    (n0 : eLpNorm (g0Diff P₁ P₂) 3 μB ≤ ENNReal.ofReal Mc)
    (nj : ∀ j, eLpNorm (gDiff P₁ P₂ j) 3 μB ≤ ENNReal.ofReal Mc) :
    (qEtaH P₁ P₂ K Sφ Lφ (Real.sqrt Xm) (T ^ bq)).toReal ≤
      (Mc * (cPhi * D) ^ (2 / 3 : ℝ) * (1 + 6 * Real.pi) + 3 * Mc * D ^ (1 / 4 : ℝ) * bB) *
        Q ^ 3 * (T ^ bq * L ^ (-(2 * a / 3)) + T ^ (1 / 2 : ℝ) * L ^ (-(a / 2))) := by
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hb0 : 0 ≤ bB := by unfold bB; positivity
  have hc0 := cPhi_nonneg
  have hTb : 1 ≤ T ^ bq := Real.one_le_rpow hT hbq
  refine (qEtaH_toReal_le hK hSφ0 hLφ0 (Real.sqrt_nonneg _) (Real.rpow_nonneg hT0.le _) hMc n0 nj).trans ?_
  -- the phase size
  have hqa : qaR Lφ Sφ ≤ (cPhi * D) ^ (2 / 3 : ℝ) * L ^ (-(2 * a / 3)) * Q := by
    unfold qaR
    have e : (2 * Real.pi)⁻¹ * (Lφ * ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * 1), ‖w‖⁻¹) = cPhi * Lφ := by
      unfold cPhi; ring
    rw [e]
    have h1 : (cPhi * Lφ) ^ (2 / 3 : ℝ) ≤ (cPhi * D) ^ (2 / 3 : ℝ) * L ^ (-(a * (2 / 3))) :=
      rpow_bound (by positivity) (by positivity) hL (by norm_num)
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLφ hc0)
    have h2 : Sφ ^ (1 / 3 : ℝ) ≤ Q := (Real.rpow_le_rpow hSφ0 hSφ (by norm_num)).trans
      (Real.rpow_le_self_of_one_le hQ (by norm_num))
    rw [show -(2 * a / 3) = -(a * (2 / 3)) by ring]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hqa0 : 0 ≤ qaR Lφ Sφ := by unfold qaR; positivity
  -- the root of the phase mass
  have hm : Real.sqrt Xm ^ (1 / 2 : ℝ) ≤ D ^ (1 / 4 : ℝ) * T ^ (1 / 2 : ℝ) * L ^ (-(a / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXm]
    calc Xm ^ (1 / 2 * (1 / 2) : ℝ) ≤ (D * T ^ (2 : ℝ) * L ^ (-(2 * a))) ^ (1 / 2 * (1 / 2) : ℝ) :=
          Real.rpow_le_rpow hXm hXmb (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hD (by positivity),
          ← Real.rpow_mul hT0.le, ← Real.rpow_mul hL.le]
        norm_num
        left; congr 1; ring
  have hm0 : 0 ≤ Real.sqrt Xm ^ (1 / 2 : ℝ) := by positivity
  have hKm : max K 1 ≤ Q := max_le hKQ hQ
  have hR1 : 0 ≤ T ^ bq * L ^ (-(2 * a / 3)) := by positivity
  have hR2 : 0 ≤ T ^ (1 / 2 : ℝ) * L ^ (-(a / 2)) := by positivity
  set A1 := (cPhi * D) ^ (2 / 3 : ℝ) with hA1
  have hA10 : 0 ≤ A1 := by positivity
  set R1 := T ^ bq * L ^ (-(2 * a / 3))
  set R2 := T ^ (1 / 2 : ℝ) * L ^ (-(a / 2))
  have k1 : qaR Lφ Sφ ≤ A1 * Q * R1 := by
    calc qaR Lφ Sφ ≤ A1 * L ^ (-(2 * a / 3)) * Q := hqa
      _ ≤ A1 * (T ^ bq * L ^ (-(2 * a / 3))) * Q := by
          gcongr; exact le_mul_of_one_le_left (by positivity) hTb
      _ = _ := by ring
  have k2 : T ^ bq * qaR Lφ Sφ ≤ A1 * Q * R1 := by
    calc T ^ bq * qaR Lφ Sφ ≤ T ^ bq * (A1 * L ^ (-(2 * a / 3)) * Q) :=
          mul_le_mul_of_nonneg_left hqa (by positivity)
      _ = _ := by ring
  have k3 : Real.sqrt Xm ^ (1 / 2 : ℝ) ≤ D ^ (1 / 4 : ℝ) * R2 := by
    calc _ ≤ _ := hm
      _ = _ := by ring
  have hQ3 : Q * Q ≤ Q ^ 3 := by nlinarith
  calc max K 1 * (Mc * qaR Lφ Sφ + 3 * (Mc * (Real.sqrt Xm ^ (1 / 2 : ℝ) * bB) +
        2 * Real.pi * T ^ bq * (Mc * qaR Lφ Sφ)))
      ≤ Q * (Mc * (A1 * Q * R1) + 3 * (Mc * (D ^ (1 / 4 : ℝ) * R2 * bB) +
        2 * Real.pi * (Mc * (A1 * Q * R1)))) := by
        have e : 2 * Real.pi * T ^ bq * (Mc * qaR Lφ Sφ) = 2 * Real.pi * (Mc * (T ^ bq * qaR Lφ Sφ)) := by
          ring
        rw [e]
        gcongr
    _ ≤ (Mc * A1 * (1 + 6 * Real.pi) + 3 * Mc * D ^ (1 / 4 : ℝ) * bB) * (Q * Q) * (R1 + R2) := by
        have hD4 : 0 ≤ D ^ (1 / 4 : ℝ) := by positivity
        have hπ := Real.pi_pos
        have t1 : 0 ≤ Mc * A1 * (1 + 6 * Real.pi) * (Q * Q) * R2 := by positivity
        have t2 : 0 ≤ 3 * Mc * D ^ (1 / 4 : ℝ) * bB * (Q * Q) * R1 := by positivity
        have t3 : 0 ≤ 3 * Mc * D ^ (1 / 4 : ℝ) * bB * (Q * (Q - 1)) * R2 :=
          mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hQ0 (by linarith))) hR2
        nlinarith [t1, t2, t3]
    _ ≤ _ := by
        gcongr

set_option maxHeartbeats 1000000 in
/-- **Rows 2–8** (the remainder part of `η`), each with prefactor `Q²`. -/
theorem qEtaRs_rate {C T δ ε0 εq X εj S M K J G I L a θ θ' u₁ u₂ r cq Q D cS cj c0 cx cr : ℝ}
    (hC : 0 ≤ C) (hT : 1 ≤ T) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.exp (-L)) (hε00 : 0 ≤ ε0)
    (hεq0 : 0 ≤ εq) (hX0 : 0 ≤ X) (hεj0 : 0 ≤ εj) (hS0 : 0 ≤ S) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K)
    (hJ0 : 0 ≤ J) (hG0 : 0 ≤ G) (hL : 0 < L) (hQ : 1 ≤ Q) (hD : 0 ≤ D) (hcS : 0 ≤ cS) (hcj : 0 ≤ cj)
    (hc0 : 0 ≤ c0) (hcx : 0 ≤ cx) (hcr : 0 ≤ cr)
    (hS : S ≤ cS * Q) (hM : M ≤ Q) (hK : K ≤ Q) (hJ : J ≤ D * L ^ (-a)) (hG : G ≤ D * L ^ (-(a * θ)))
    (hεj : εj ≤ cj * (T ^ (-r) * L ^ (-(a * θ * u₁)))) (hI : I ≤ D * Q ^ 2 * L ^ (-(a * θ)))
    (hε0 : ε0 ≤ c0 * (L ^ (-(a * θ * u₂)) + T ^ (-r) * L ^ (-(a * θ')) + T ^ (-1 : ℝ)))
    (hX : X ≤ cx * T ^ (-(cq / 2)) * Q) (hεq : εq ≤ cr * T ^ (-(r / 2))) :
    qEtaRs C T δ ε0 εq X εj S M K J G I ≤
      ((16 + 19 * (C * (2 * C * cS))) ^ 2 + 4 * D + 8 * C * D * (2 * C * cS) +
          4 * C * cj * (2 * C * cS) ^ 2 + D + C * c0 * (6 * (2 * C * cS) + (2 * C * cS) ^ 2) +
          2 * C * cx * (2 * C * cS) + C * cr * (2 * C * cS) ^ 2) * Q ^ 2 *
        (T * L ^ (-a) + T ^ (1 / 2 : ℝ) * L ^ (-(a * θ)) + T ^ (1 - r) * L ^ (-(a * θ * u₁)) +
          L ^ (-(a * θ)) + T ^ (1 / 2 : ℝ) * (L ^ (-(a * θ * u₂)) + T ^ (-r) * L ^ (-(a * θ')) +
            T ^ (-1 : ℝ)) + T ^ (-(cq / 2)) + T ^ (-(r / 2)) + T ^ (2 : ℝ) * Real.exp (-L + 4 * T)) := by
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  set cu := 2 * C * cS with hcu
  have hcu0 : 0 ≤ cu := by positivity
  have hu : 2 * (C * S) ≤ cu * Q := by
    have := mul_le_mul_of_nonneg_left hS hC
    calc 2 * (C * S) ≤ 2 * (C * (cS * Q)) := by linarith only [this]
      _ = cu * Q := by rw [hcu]; ring
  have hu0 : 0 ≤ 2 * (C * S) := by positivity
  have hsT : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
  have hsT1 : 1 ≤ Real.sqrt T := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hT
  -- the rows
  set W3 := T * L ^ (-a)
  set W4 := T ^ (1 / 2 : ℝ) * L ^ (-(a * θ))
  set W5 := T ^ (1 - r) * L ^ (-(a * θ * u₁))
  set W6 := L ^ (-(a * θ))
  set W7 := T ^ (1 / 2 : ℝ) * (L ^ (-(a * θ * u₂)) + T ^ (-r) * L ^ (-(a * θ')) + T ^ (-1 : ℝ))
  set W8 := T ^ (-(cq / 2))
  set W9 := T ^ (-(r / 2))
  set W10 := T ^ (2 : ℝ) * Real.exp (-L + 4 * T)
  have h3 : 0 ≤ W3 := by positivity
  have h4 : 0 ≤ W4 := by positivity
  have h5 : 0 ≤ W5 := by positivity
  have h6 : 0 ≤ W6 := by positivity
  have h7 : 0 ≤ W7 := by positivity
  have h8 : 0 ≤ W8 := by positivity
  have h9 : 0 ≤ W9 := by positivity
  have h10 : 0 ≤ W10 := by positivity
  set cd := 16 + 19 * (C * cu) with hcd
  have hcd0 : 0 ≤ cd := by positivity
  -- data row
  have kd : δ * (Real.exp (2 * T) * ((1 + 12 * T) * (M + C * (2 * (C * S))) +
      3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))))) ^ 2 ≤ cd ^ 2 * Q ^ 2 * W10 := by
    have hs2 : Real.sqrt (2 * T) ≤ 2 * T :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith only [hT]⟩
    have hin : (1 + 12 * T) * (M + C * (2 * (C * S))) + 3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S)))
        ≤ T * Q * cd := by
      have a1 : M + C * (2 * (C * S)) ≤ Q + C * (cu * Q) := by gcongr
      have a2 : C * Real.sqrt (2 * T) * (2 * (C * S)) ≤ C * (2 * T) * (cu * Q) := by gcongr
      have a3 : (1 + 12 * T) * (M + C * (2 * (C * S))) ≤ (13 * T) * (Q + C * (cu * Q)) := by
        gcongr; linarith
      have hTQ : Q ≤ T * Q := le_mul_of_one_le_left hQ0 hT
      have e1 : 13 * T * (Q + C * (cu * Q)) = 13 * (T * Q) + 13 * (C * cu) * (T * Q) := by ring
      have e2 : 3 * (Q + C * (2 * T) * (cu * Q)) = 3 * Q + 6 * (C * cu) * (T * Q) := by ring
      have e3 : T * Q * cd = 16 * (T * Q) + 19 * (C * cu) * (T * Q) := by rw [hcd]; ring
      have a4 : 3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))) ≤ 3 * (Q + C * (2 * T) * (cu * Q)) := by
        linarith only [a2, hM]
      rw [e3]
      linarith only [a3, a4, e1, e2, hTQ]
    have hin0 : 0 ≤ (1 + 12 * T) * (M + C * (2 * (C * S))) + 3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))) := by
      positivity
    have e2 : T ^ (2 : ℝ) = T ^ 2 := Real.rpow_two T
    have eE : Real.exp (-L + 4 * T) = Real.exp (-L) * Real.exp (2 * T) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
    calc _ ≤ Real.exp (-L) * (Real.exp (2 * T) * (T * Q * cd)) ^ 2 := by gcongr
      _ = _ := by simp only [W10]; rw [e2, eE]; ring
  -- J lead
  have kJ : 4 * T * (K * J) ≤ 4 * D * Q ^ 2 * W3 := by
    have : K * J ≤ Q * (D * L ^ (-a)) := mul_le_mul hK hJ hJ0 hQ0
    have hQ2 : Q ≤ Q ^ 2 := le_self_pow₀ hQ (by norm_num)
    calc 4 * T * (K * J) ≤ 4 * T * (Q * (D * L ^ (-a))) := by gcongr
      _ ≤ 4 * T * (Q ^ 2 * (D * L ^ (-a))) := by gcongr
      _ = _ := by simp only [W3]; ring
  -- J remainder
  have kG : 4 * T * (G * (2 * M * (C / Real.sqrt T * (2 * (C * S))))) ≤ 8 * C * D * cu * Q ^ 2 * W4 := by
    have e : 4 * T * (G * (2 * M * (C / Real.sqrt T * (2 * (C * S))))) =
        8 * C * (T / Real.sqrt T) * G * M * (2 * (C * S)) := by ring
    rw [e, Real.div_sqrt, hsT]
    calc 8 * C * T ^ (1 / 2 : ℝ) * G * M * (2 * (C * S))
        ≤ 8 * C * T ^ (1 / 2 : ℝ) * (D * L ^ (-(a * θ))) * Q * (cu * Q) := by gcongr
      _ = _ := by simp only [W4]; ring
  have kj : 4 * T * (C * εj * (2 * (C * S)) ^ 2) ≤ 4 * C * cj * cu ^ 2 * Q ^ 2 * W5 := by
    have eT : T * T ^ (-r) = T ^ (1 - r) := by
      rw [show (1 - r) = 1 + -r by ring, Real.rpow_add hT0, Real.rpow_one]
    calc 4 * T * (C * εj * (2 * (C * S)) ^ 2)
        ≤ 4 * T * (C * (cj * (T ^ (-r) * L ^ (-(a * θ * u₁)))) * (cu * Q) ^ 2) := by gcongr
      _ = 4 * C * cj * cu ^ 2 * Q ^ 2 * ((T * T ^ (-r)) * L ^ (-(a * θ * u₁))) := by ring
      _ = _ := by rw [eT]
  -- the magnetic row
  have kI : I ≤ D * Q ^ 2 * W6 := hI
  -- A-only Step 0 row
  have k0 : C * ε0 * (2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) + (2 * (C * S)) ^ 2) ≤
      C * c0 * (6 * cu + cu ^ 2) * Q ^ 2 * W7 := by
    have hsq : Real.sqrt ((1 + 8 * T) * M ^ 2) ≤ 3 * T ^ (1 / 2 : ℝ) * Q := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM0, ← hsT]
      have : Real.sqrt (1 + 8 * T) ≤ 3 * Real.sqrt T := by
        rw [show (3 : ℝ) * Real.sqrt T = Real.sqrt (9 * T) by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      exact mul_le_mul this hM hM0 (by positivity)
    have hT12 : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT (by norm_num)
    have hF : 2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) + (2 * (C * S)) ^ 2 ≤
        (6 * cu + cu ^ 2) * Q ^ 2 * T ^ (1 / 2 : ℝ) := by
      have b1 : 2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) ≤
          2 * (3 * T ^ (1 / 2 : ℝ) * Q) * (cu * Q) := by gcongr
      have b2 : (2 * (C * S)) ^ 2 ≤ (cu * Q) ^ 2 := by gcongr
      have b3 : 0 ≤ cu ^ 2 * Q ^ 2 * (T ^ (1 / 2 : ℝ) - 1) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith only [b1, b2, b3]
    calc _ ≤ C * (c0 * (L ^ (-(a * θ * u₂)) + T ^ (-r) * L ^ (-(a * θ')) + T ^ (-1 : ℝ))) *
          ((6 * cu + cu ^ 2) * Q ^ 2 * T ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by simp only [W7]; ring
  -- q cross and q ψψ rows
  have kx : C * X * (2 * (C * S)) + C * X * (2 * (C * S)) ≤ 2 * C * cx * cu * Q ^ 2 * W8 := by
    calc _ ≤ C * (cx * T ^ (-(cq / 2)) * Q) * (cu * Q) + C * (cx * T ^ (-(cq / 2)) * Q) * (cu * Q) := by
          gcongr
      _ = _ := by simp only [W8]; ring
  have kq : C * εq * (2 * (C * S)) ^ 2 ≤ C * cr * cu ^ 2 * Q ^ 2 * W9 := by
    calc _ ≤ C * (cr * T ^ (-(r / 2))) * (cu * Q) ^ 2 := by gcongr
      _ = _ := by simp only [W9]; ring
  set Wt := W3 + W4 + W5 + W6 + W7 + W8 + W9 + W10 with hWt
  have l3 : W3 ≤ Wt := by linarith only [h4, h5, h6, h7, h8, h9, h10]
  have l4 : W4 ≤ Wt := by linarith only [h3, h5, h6, h7, h8, h9, h10]
  have l5 : W5 ≤ Wt := by linarith only [h3, h4, h6, h7, h8, h9, h10]
  have l6 : W6 ≤ Wt := by linarith only [h3, h4, h5, h7, h8, h9, h10]
  have l7 : W7 ≤ Wt := by linarith only [h3, h4, h5, h6, h8, h9, h10]
  have l8 : W8 ≤ Wt := by linarith only [h3, h4, h5, h6, h7, h9, h10]
  have l9 : W9 ≤ Wt := by linarith only [h3, h4, h5, h6, h7, h8, h10]
  have l10 : W10 ≤ Wt := by linarith only [h3, h4, h5, h6, h7, h8, h9]
  unfold qEtaRs qEtaR
  have e4T : ∀ x y z : ℝ, 4 * T * (x + y + z) = 4 * T * x + 4 * T * y + 4 * T * z := fun _ _ _ => by ring
  rw [e4T]
  calc _ ≤ cd ^ 2 * Q ^ 2 * W10 + 4 * D * Q ^ 2 * W3 + 8 * C * D * cu * Q ^ 2 * W4 +
        4 * C * cj * cu ^ 2 * Q ^ 2 * W5 + D * Q ^ 2 * W6 + C * c0 * (6 * cu + cu ^ 2) * Q ^ 2 * W7 +
        2 * C * cx * cu * Q ^ 2 * W8 + C * cr * cu ^ 2 * Q ^ 2 * W9 := by
        linarith only [kd, kJ, kG, kj, kI, k0, kx, kq]
    _ ≤ cd ^ 2 * Q ^ 2 * Wt + 4 * D * Q ^ 2 * Wt + 8 * C * D * cu * Q ^ 2 * Wt +
        4 * C * cj * cu ^ 2 * Q ^ 2 * Wt + D * Q ^ 2 * Wt + C * c0 * (6 * cu + cu ^ 2) * Q ^ 2 * Wt +
        2 * C * cx * cu * Q ^ 2 * Wt + C * cr * cu ^ 2 * Q ^ 2 * Wt := by
        gcongr
    _ = _ := by rw [hcd]; ring

theorem logb_cbrt_le' {T : ℝ} (hT : 1 ≤ T) :
    (2 + Real.logb 2 T) ^ (1 / 3 : ℝ) ≤ 2 * (1 + Real.log T) ^ (1 / 3 : ℝ) := by
  have hl : 0 ≤ Real.log T := Real.log_nonneg hT
  have hl2 : 1 / 2 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    have e : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hb : Real.logb 2 T ≤ 2 * Real.log T := by
    rw [Real.logb, div_le_iff₀ (by linarith)]; nlinarith
  have hb0 : 0 ≤ Real.logb 2 T := Real.logb_nonneg (by norm_num) hT
  calc (2 + Real.logb 2 T) ^ (1 / 3 : ℝ) ≤ (2 * (1 + Real.log T)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    _ = 2 ^ (1 / 3 : ℝ) * (1 + Real.log T) ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ 2 * (1 + Real.log T) ^ (1 / 3 : ℝ) := by
        gcongr
        exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)

/-- **The bad-frame mass `β`** against the `β`-rows of `qExponents_choice`. -/
theorem qBeta_rate {mA CA cA εZ kq Mc cq kσ r Xr D L a θ' kl Xm T : ℝ} (hT : 1 ≤ T) (hCA : 0 ≤ CA)
    (hkq : 0 ≤ kq) (hMc : 0 ≤ Mc) (hkσ : 0 ≤ kσ) (hr : 0 ≤ r) (hXr0 : 0 ≤ Xr) (hD : 0 ≤ D)
    (hL : 0 < L) (hkl : 0 ≤ kl)
    (hmA : mA ≤ CA * (T ^ (-cA) + T ^ (-(2 * εZ)))) (hXr : Xr ≤ D * L ^ (-(a * θ')))
    (hXm : Xm ≤ D * T ^ (2 : ℝ) * L ^ (-(2 * a))) :
    2 * mA + 2 * (kq * (4 * Mc) * T ^ (-(cq / 2))) +
        kσ * ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ) * T ^ (-r)) *
          (4 * Xr * T + 8 * Mc * kl + 4 * Mc * T ^ (r / 2)) + Real.sqrt Xm ≤
      (2 * CA + 8 * kq * Mc + 8 * kσ * D + 2 * kσ * (8 * Mc * kl + 4 * Mc) + Real.sqrt D) *
        (T * L ^ (-a) + (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (1 - r) * L ^ (-(a * θ')) +
          T ^ (-(cq / 2)) + (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (-(r / 2)) +
          T ^ (-(2 * εZ)) + T ^ (-cA)) := by
  have hT0 : 0 < T := by linarith
  have hlg := logb_cbrt_le' hT
  set lg := (2 + Real.logb 2 T) ^ (1 / 3 : ℝ)
  set lN := (1 + Real.log T) ^ (1 / 3 : ℝ)
  have hlN : 0 ≤ lN := Real.rpow_nonneg (by linarith [Real.log_nonneg hT]) _
  have hlg0 : 0 ≤ lg := Real.rpow_nonneg (by linarith [Real.logb_nonneg (b := 2) (by norm_num) hT]) _
  set V1 := T * L ^ (-a)
  set V2 := lN * T ^ (1 - r) * L ^ (-(a * θ'))
  set V3 := T ^ (-(cq / 2))
  set V4 := lN * T ^ (-(r / 2))
  set V5 := T ^ (-(2 * εZ))
  set V6 := T ^ (-cA)
  have g1 : 0 ≤ V1 := by positivity
  have g2 : 0 ≤ V2 := by positivity
  have g3 : 0 ≤ V3 := by positivity
  have g4 : 0 ≤ V4 := by positivity
  have g5 : 0 ≤ V5 := by positivity
  have g6 : 0 ≤ V6 := by positivity
  have hrr : T ^ (-r) ≤ T ^ (-(r / 2)) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have eT : T ^ (-r) * T = T ^ (1 - r) := by
    rw [show (1 - r) = -r + 1 by ring, Real.rpow_add hT0, Real.rpow_one]
  have eT2 : T ^ (-r) * T ^ (r / 2) = T ^ (-(r / 2)) := by
    rw [← Real.rpow_add hT0]; ring_nf
  have k1 : kσ * (lg * T ^ (-r)) * (4 * Xr * T) ≤ 8 * kσ * D * V2 := by
    calc kσ * (lg * T ^ (-r)) * (4 * Xr * T) = 4 * kσ * lg * (T ^ (-r) * T) * Xr := by ring
      _ ≤ 4 * kσ * (2 * lN) * (T ^ (-r) * T) * (D * L ^ (-(a * θ'))) := by gcongr
      _ = _ := by rw [eT]; simp only [V2]; ring
  have k2 : kσ * (lg * T ^ (-r)) * (8 * Mc * kl + 4 * Mc * T ^ (r / 2)) ≤
      2 * kσ * (8 * Mc * kl + 4 * Mc) * V4 := by
    calc kσ * (lg * T ^ (-r)) * (8 * Mc * kl + 4 * Mc * T ^ (r / 2)) =
        kσ * lg * (8 * Mc * kl * T ^ (-r) + 4 * Mc * (T ^ (-r) * T ^ (r / 2))) := by ring
      _ ≤ kσ * (2 * lN) * (8 * Mc * kl * T ^ (-(r / 2)) + 4 * Mc * T ^ (-(r / 2))) := by
          rw [eT2]; gcongr
      _ = _ := by simp only [V4]; ring
  have k3 : Real.sqrt Xm ≤ Real.sqrt D * V1 := by
    calc Real.sqrt Xm ≤ Real.sqrt (D * T ^ (2 : ℝ) * L ^ (-(2 * a))) := Real.sqrt_le_sqrt hXm
      _ = _ := by
        have e : D * T ^ (2 : ℝ) * L ^ (-(2 * a)) = D * (T * L ^ (-a)) ^ 2 := by
          rw [mul_pow, Real.rpow_two, ← Real.rpow_natCast (L ^ (-a)), ← Real.rpow_mul hL.le]
          push_cast; ring_nf
        rw [e, Real.sqrt_mul hD, Real.sqrt_sq (by positivity)]
  have k4 : 2 * mA ≤ 2 * CA * (V6 + V5) := by
    have := hmA; simp only [V5, V6]; linarith only [this]
  have k5 : 2 * (kq * (4 * Mc) * T ^ (-(cq / 2))) = 8 * kq * Mc * V3 := by simp only [V3]; ring
  have hsD : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  have e : kσ * (lg * T ^ (-r)) * (4 * Xr * T + 8 * Mc * kl + 4 * Mc * T ^ (r / 2)) =
      kσ * (lg * T ^ (-r)) * (4 * Xr * T) +
        kσ * (lg * T ^ (-r)) * (8 * Mc * kl + 4 * Mc * T ^ (r / 2)) := by ring
  rw [e]
  have c1 : 0 ≤ 2 * CA := by positivity
  have c2 : 0 ≤ 8 * kq * Mc := by positivity
  have c3 : 0 ≤ 8 * kσ * D := by positivity
  have c4 : 0 ≤ 2 * kσ * (8 * Mc * kl + 4 * Mc) := by positivity
  nlinarith only [k1, k2, k3, k4, k5, g1, g2, g3, g4, g5, g6, c1, c2, c3, c4, hsD,
    mul_nonneg c1 g1, mul_nonneg c1 g2, mul_nonneg c1 g3, mul_nonneg c1 g4,
    mul_nonneg c2 g1, mul_nonneg c2 g2, mul_nonneg c2 g4, mul_nonneg c2 g5, mul_nonneg c2 g6,
    mul_nonneg c3 g1, mul_nonneg c3 g3, mul_nonneg c3 g4, mul_nonneg c3 g5, mul_nonneg c3 g6,
    mul_nonneg c4 g1, mul_nonneg c4 g2, mul_nonneg c4 g3, mul_nonneg c4 g5, mul_nonneg c4 g6,
    mul_nonneg hsD g2, mul_nonneg hsD g3, mul_nonneg hsD g4, mul_nonneg hsD g5, mul_nonneg hsD g6]

end MathlibExt.Analysis.Scattering.UnboundedMagneticQRateBound3D
