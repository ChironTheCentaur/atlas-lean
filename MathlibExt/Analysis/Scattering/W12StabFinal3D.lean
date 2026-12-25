/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabRate3D
public import MathlibExt.Analysis.Scattering.W12StabEnergyBound3D
public import MathlibExt.Analysis.Scattering.W12StabSmoothing3D
public import MathlibExt.Analysis.Scattering.W12RotationQuant3D

/-!
# Explicit stability for the 3D `W^{1,2}` Calderón problem: the final theorem (SB6c)

CAL-STAB-ROUGH-W12-3D, rung SB6c (plan `cal-stab-rough-w12/sb6/b/HANDOFF_SB6c.md`). The pieces:

* `norm_symK_zero_le`, `norm_limSym_le`: `|limSym(ξ)| ≤ symM R A₁ A₂ ρ` on `‖ξ‖ ≤ ρ` (rung 1);
* `lintegral_ball_limSym_le`: the low-frequency ball integral of the limit symbol, from SB2's
  rotation step, the explicit kernel rate and SB6b's averaged trace bound (rung 2);
* `lintegral_ball_habPotHat_eq`: the change of variables `ξ = −2π k` (rung 3);
* `epsLam_le`: `ε_λ ≤ epsU₁ + epsU₂` by Lemma U (rung 4);
* `lintegral_dA_translate_le`: the translation modulus of `Δa` from `ω₁, ω₂` (rung 5);
* `stability_w12` (headline, rung 6): for **any two** `W^{1,2}` conductivities,
  `e^{-K} ‖∇ log √γ₁ − ∇ log √γ₂‖₂² ≤ finalBound(…, D)`, with `finalBound` an explicit expression
  in the a priori data `c_j, C_j, R, ‖a_j‖₂², ω_j`, the free parameters, and the data error `D`
  of the only named input `FrameDataBound`, entering averaged over `τ ∈ [T, 2T]` and rotations.

Every constant in `finalBound` is a closed expression in the a priori bounds and the free
parameters (plus absolute integrals of the fixed mollifier/cut-off, as in SB3/SB6b).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabFinal3D

open Filter Set Metric Topology
open MathlibExt.Analysis.InnerProductSpace.HSCalculus
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12CalderonCapstone3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.Scattering.W12CompressionW12Inst3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.Scattering.W12FTKernel3D
open MathlibExt.Analysis.Scattering.W12FTWindow3D
open MathlibExt.Analysis.Scattering.W12FrameBound3D
open MathlibExt.Analysis.Scattering.W12FrameInstance3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open MathlibExt.Analysis.Scattering.W12MollifiedRate3D
open MathlibExt.Analysis.Scattering.W12MollifiedRates3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingIdentity3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12PointMassTrace3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D
open MathlibExt.Analysis.Scattering.W12SourceColumns3D
open MathlibExt.Analysis.Scattering.W12SourceFourier3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12SourceTailSplit3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12TailInverse3D
open MathlibExt.Analysis.Scattering.W12TraceAverage3D
open MathlibExt.Analysis.Scattering.W12TraceBound3D
open MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D
open MathlibExt.Analysis.Scattering.W12TraceDecayRates3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12TraceSplit3D
open MathlibExt.Analysis.Scattering.W12UniformConstants3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12WindowMajorant3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MeasureTheory Filter
open MeasureTheory Filter Set Metric Real Topology
open MeasureTheory Filter Set Metric Topology
open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.W12StabKernelRate3D
open MathlibExt.Analysis.Scattering.W12StabRank3D
open MathlibExt.Analysis.Scattering.W12StabGamma3D
open MathlibExt.Analysis.Scattering.W12StabFrameErr3D
open scoped NNReal
local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "L2" => Lp ℂ 2 (volume : Measure R3)
open MathlibExt.Analysis.Scattering.W12StabRate3D
open MathlibExt.Analysis.Scattering.W12StabEnergy3D
open MathlibExt.Analysis.Scattering.W12StabEnergyBound3D
open MathlibExt.Analysis.Scattering.W12StabSmoothing3D
open MathlibExt.Analysis.Scattering.W12RotationQuant3D
open MathlibExt.Analysis.Scattering.W12RotationLimit3D

/-! ## Rung 1: the size of the limit symbol -/

theorem norm_pairFT_le (s : R3 → ℂ) (ξ : R3) : ‖pairFT s ξ‖ ≤ ∫ x, ‖s x‖ := by
  unfold pairFT
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext x
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_symK_zero_le (V : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (ξ : R3) :
    ‖symK (fun _ => 0) V G ξ‖ ≤ (∫ x, ‖V x‖) + ‖ξ‖ * ∑ m, ∫ x, ‖G m x‖ := by
  have h0 : pairFT (fun _ => (0 : ℂ)) ξ = 0 := by simp [pairFT]
  rw [symK, h0, mul_zero, zero_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_I, one_mul, add_comm]
  refine add_le_add (norm_pairFT_le V ξ) ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul (PiLp.norm_apply_le ξ m) (norm_pairFT_le _ ξ) (norm_nonneg _) (norm_nonneg _)

/-- The bound `M` for the limit symbol on the ball of radius `ρ`. -/
def symM (R A₁ A₂ ρ : ℝ) : ℝ :=
  3 * A₁ + 3 * A₂ + ρ * (3 * (√(volB R) * √A₁) + 3 * (√(volB R) * √A₂))

section Sym

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {R : ℝ}

theorem sum_integral_norm_limG_le {h : R3 → ℝ} {a : R3 → R3} (hh : MemLp h 2 volume)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    ∑ m, ∫ x, ‖limG a m x‖ ≤ 3 * (√(volB R) * √(∫ y, ‖a y‖ ^ 2)) := by
  calc ∑ m, ∫ x, ‖limG a m x‖ ≤ ∑ _m : Fin 3, √(volB R) * √(∫ y, ‖a y‖ ^ 2) :=
        Finset.sum_le_sum fun m _ => integral_norm_limG_le hh hR hw ha m
    _ = _ := by simp

theorem norm_limSym_le (hh₁ : MemLp h₁ 2 volume) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hh₂ : MemLp h₂ 2 volume) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume) {ρ : ℝ} (hρ : 0 ≤ ρ) (ξ : R3)
    (hξ : ‖ξ‖ ≤ ρ) :
    ‖limSym a₁ a₂ ξ‖ ≤ symM R (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ρ := by
  have e₁ := norm_symK_zero_le (limW a₁) (limG a₁) ξ
  have e₂ := norm_symK_zero_le (limW a₂) (limG a₂) ξ
  have w₁ := integral_norm_limW_le ha₁
  have w₂ := integral_norm_limW_le ha₂
  have g₁ := sum_integral_norm_limG_le hh₁ hR₁ hw₁ ha₁
  have g₂ := sum_integral_norm_limG_le hh₂ hR₂ hw₂ ha₂
  have p₁ : 0 ≤ ∑ m, ∫ x, ‖limG a₁ m x‖ :=
    Finset.sum_nonneg fun m _ => integral_nonneg fun _ => norm_nonneg _
  have p₂ : 0 ≤ ∑ m, ∫ x, ‖limG a₂ m x‖ :=
    Finset.sum_nonneg fun m _ => integral_nonneg fun _ => norm_nonneg _
  have q₁ : ‖ξ‖ * ∑ m, ∫ x, ‖limG a₁ m x‖ ≤ ρ * (3 * (√(volB R) * √(∫ y, ‖a₁ y‖ ^ 2))) :=
    mul_le_mul hξ g₁ p₁ hρ
  have q₂ : ‖ξ‖ * ∑ m, ∫ x, ‖limG a₂ m x‖ ≤ ρ * (3 * (√(volB R) * √(∫ y, ‖a₂ y‖ ^ 2))) :=
    mul_le_mul hξ g₂ p₂ hρ
  rw [limSym]
  refine (norm_sub_le _ _).trans ?_
  unfold symM
  nlinarith

end Sym

/-! ## Rung 3: the change of variables `ξ = −2π k` -/

section Change

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {R : ℝ}

theorem habPotHat_sub_eq (hh₁ : MemLp h₁ 2 volume) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hh₂ : MemLp h₂ 2 volume) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume) (k : R3) :
    habPotHat a₁ k - habPotHat a₂ k = limSym a₁ a₂ (-(2 * π) • k) := by
  rw [limSym, symK_lim_eq_habPotHat (integrable_limW ha₁) (integrable_limG hh₁ hR₁ hw₁ ha₁),
    symK_lim_eq_habPotHat (integrable_limW ha₂) (integrable_limG hh₂ hR₂ hw₂ ha₂)]

theorem lintegral_ball_habPotHat_eq (hh₁ : MemLp h₁ 2 volume) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hh₂ : MemLp h₂ 2 volume) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume) (r : ℝ) :
    ∫⁻ k in closedBall (0 : R3) r, ‖habPotHat a₁ k - habPotHat a₂ k‖ₑ ^ 2 =
      ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
        ∫⁻ ξ in closedBall (0 : R3) (2 * π * r), ENNReal.ofReal (‖limSym a₁ a₂ ξ‖ ^ 2) := by
  have hc := continuous_limSym (hh₁ := hh₁) (hR₁ := hR₁) (hh₂ := hh₂) (hR₂ := hR₂)
    (hw₁ := hw₁) (ha₁ := ha₁) (hw₂ := hw₂) (ha₂ := ha₂)
  set f : R3 → ℝ≥0∞ := (closedBall (0 : R3) (2 * π * r)).indicator
    fun ξ => ENNReal.ofReal (‖limSym a₁ a₂ ξ‖ ^ 2) with hf
  have hfm : Measurable f :=
    (ENNReal.measurable_ofReal.comp ((hc.norm.pow 2).measurable)).indicator
      measurableSet_closedBall
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hne : (-(2 * π) : ℝ) ≠ 0 := by linarith
  have hL : ∫⁻ k in closedBall (0 : R3) r, ‖habPotHat a₁ k - habPotHat a₂ k‖ₑ ^ 2 =
      ∫⁻ k, f ((-(2 * π)) • k) := by
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun k => ?_
    have hmem : (-(2 * π)) • k ∈ closedBall (0 : R3) (2 * π * r) ↔ k ∈ closedBall (0 : R3) r := by
      simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos h2π]
      constructor
      · intro h; exact le_of_mul_le_mul_left h h2π
      · intro h; exact mul_le_mul_of_nonneg_left h h2π.le
    by_cases hk : k ∈ closedBall (0 : R3) r
    · rw [indicator_of_mem hk, hf, indicator_of_mem (hmem.2 hk),
        habPotHat_sub_eq hh₁ hR₁ hw₁ ha₁ hh₂ hR₂ hw₂ ha₂, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
    · rw [indicator_of_notMem hk, hf, indicator_of_notMem (fun h => hk (hmem.1 h))]
  rw [hL, ← lintegral_map hfm (measurable_const_smul _), Measure.map_addHaar_smul _ hne,
    lintegral_smul_measure, hf, lintegral_indicator measurableSet_closedBall, smul_eq_mul,
    finrank_euclideanSpace_fin]
  congr 2
  rw [neg_pow, show ((-1 : ℝ) ^ 3) = -1 by norm_num, neg_one_mul, inv_neg, abs_neg,
    abs_of_pos (by positivity)]

end Change

/-! ## Rung 2: the low-frequency ball bound for the limit symbol -/

section Ball

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ} {ω₁ ω₂ : ℝ → ℝ}

set_option maxHeartbeats 800000 in
-- one long instantiation of SB2 + SB6b
/-- **The ball bound (rung 2).** For `0 < ρ ≤ T`, the limit symbol's `L²` mass on `B_ρ` is
bounded by SB2's rotation step with the explicit kernel rate and SB6b's averaged trace bound. -/
theorem lintegral_ball_limSym_le
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (hη0c : HasCompactSupport η₀)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hone : ∀ x, ‖x‖ ≤ R + 1 → η₀ x = 1)
    (hη : Continuous (fun x => (η₀ x : ℂ))) (hηc : HasCompactSupport (fun x => (η₀ x : ℂ)))
    {T T₀ T' ρ₁ ρ₂ lam ρ : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlam : 0 < lam) (hρ : 0 < ρ) (hρT : ρ ≤ T)
    (Dd : ℝ → Rot → ℝ≥0∞) (hDm : Measurable (Function.uncurry Dd))
    (hD : ∀ (τ : ℝ) (hτ : τ ∈ Icc T (2 * T)) (U : Rot) (P : PieceData τ (F.map (rotU U).symm)),
      P.η = η₀ → HabRealise6 τ (F.map (rotU U).symm) P.Φ P.DΦ → Dd τ U ≠ ⊤ →
        FrameDataBound hh₁ hB₁ hh₂ hB₂ hT hτ P (norm_rot_e3 he3 U) (Dd τ U).toReal) :
    ∫⁻ ξ in closedBall (0 : R3) ρ, ENNReal.ofReal (‖limSym a₁ a₂ ξ‖ ^ 2) ≤
      ENNReal.ofReal (4 * π / 3 * ρ ^ 3) *
        (ENNReal.ofReal (symM R (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ρ) *
            (ENNReal.ofReal (stabRate B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T₀ T' ρ₁ ρ₂
              lam) + avgT T (fun τ => ∫⁻ U, Dd τ U ∂rotRho)) +
          ENNReal.ofReal (symM R (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ρ *
            (kerOmega B R (∫ y, ‖a₁ y‖ ^ 2) ω₁ ρ T + kerOmega B R (∫ y, ‖a₂ y‖ ^ 2) ω₂ ρ T))) := by
  have hT0 : 0 < T := by linarith
  have hη1 : ∀ x, ‖x‖ ≤ R + 1 → conj ((η₀ x : ℂ)) * (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  have hb := lintegral_closedBall_sq_le_of_link (K := kerQT h₁ h₂)
    (Φ := trNormQT hη hηc h₁ h₂)
    (continuous_limSym (hh₁ := hh₁) (hR₁ := hR₁) (hh₂ := hh₂) (hR₂ := hR₂)
      (hw₁ := hw₁) (ha₁ := ha₁) (hw₂ := hw₂) (ha₂ := ha₂)) hT0 hρ.le
    (fun ξ hξ => norm_limSym_le hh₁ hR₁ hw₁ ha₁ hh₂ hR₂ hw₂ ha₂ hρ.le ξ hξ)
    (fun τ F' e3' n _ _ m hm hmb s => link_QT (hη := hη) (hηc := hηc) (hh₁ := hh₁)
      (hB₁ := hB₁) (hR₁ := hR₁) (hh₂ := hh₂) (hB₂ := hB₂) (hR₂ := hR₂) (hη1 := hη1)
      T τ F' n hm hmb s)
    (norm_kerQT_sub_limSym_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂
      hω0₂ hω₂ hT hρ hρT) F he3 h13 h23
  refine hb.trans ?_
  gcongr
  exact avg_trNormQT_le_rot hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂
    hω₂ F he3 h13 h23 hη0 hη0c h01 hone hη hηc hT hT₀ hT' hρ₁ hρ₂ hlam Dd hDm hD

end Ball

/-! ## Rungs 4-5: the cut-off tail `ε_λ` and the translation modulus of `Δa` -/

section Gamma

variable {γ γ₁ γ₂ : R3 → ℝ} {dγ dγ₁ dγ₂ : R3 → R3} {c C c₁ C₁ c₂ C₂ R : ℝ}
  {ω ω₁ ω₂ : ℝ → ℝ}

theorem sq_norm_sub_le (u v : R3) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_sub_le u v
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u - v), sq_nonneg (‖u‖ - ‖v‖)]

theorem norm_unitE (k : Fin 3) : ‖unitE k‖ = 1 := by
  simp [unitE, EuclideanSpace.single, PiLp.norm_single]

/-- **Rung 5: the translation modulus of `Δa = a₁ − a₂`** from the moduli `ω₁, ω₂`. -/
theorem lintegral_dA_translate_le (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {s : ℝ} (k : Fin 3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) :
    ∫⁻ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ (x - t • unitE k) - dA γ₁ dγ₁ γ₂ dγ₂ x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (ω₁ s ^ 2 + ω₂ s ^ 2)) := by
  set z : R3 := t • unitE k with hzdef
  have hz : ‖z‖ = t := by rw [hzdef, norm_smul, norm_unitE, mul_one, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  set u₁ : R3 → R3 := fun x => habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x
  set u₂ : R3 → R3 := fun x => habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x
  have hm₁ : Measurable fun x => ENNReal.ofReal (‖u₁ x‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((((hγ₁.measurable_habA.comp
      (measurable_id.sub_const z)).sub hγ₁.measurable_habA).norm).pow_const 2)
  have hm₂ : Measurable fun x => ENNReal.ofReal (‖u₂ x‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((((hγ₂.measurable_habA.comp
      (measurable_id.sub_const z)).sub hγ₂.measurable_habA).norm).pow_const 2)
  have hs₁ : ω₁ t ^ 2 ≤ ω₁ s ^ 2 := pow_le_pow_left₀ (hω0₁ _) (hωm₁ ht.2) 2
  have hs₂ : ω₂ t ^ 2 ≤ ω₂ s ^ 2 := pow_le_pow_left₀ (hω0₂ _) (hωm₂ ht.2) 2
  calc ∫⁻ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ (x - z) - dA γ₁ dγ₁ γ₂ dγ₂ x‖ₑ ^ 2
      ≤ ∫⁻ x, (2 * ENNReal.ofReal (‖u₁ x‖ ^ 2) + 2 * ENNReal.ofReal (‖u₂ x‖ ^ 2)) := by
        refine lintegral_mono fun x => ?_
        have he : dA γ₁ dγ₁ γ₂ dγ₂ (x - z) - dA γ₁ dγ₁ γ₂ dγ₂ x = u₁ x - u₂ x := by
          simp only [dA, u₁, u₂]; abel
        rw [he, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine (ENNReal.ofReal_le_ofReal (sq_norm_sub_le (u₁ x) (u₂ x))).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
    _ = 2 * (∫⁻ x, ENNReal.ofReal (‖u₁ x‖ ^ 2)) + 2 * ∫⁻ x, ENNReal.ofReal (‖u₂ x‖ ^ 2) := by
        rw [lintegral_add_left (hm₁.const_mul 2), lintegral_const_mul 2 hm₁,
          lintegral_const_mul 2 hm₂]
    _ ≤ 2 * ENNReal.ofReal (ω₁ s ^ 2) + 2 * ENNReal.ofReal (ω₂ s ^ 2) := by
        gcongr
        · exact (hω₁ z).trans (ENNReal.ofReal_le_ofReal (hz ▸ hs₁))
        · exact (hω₂ z).trans (ENNReal.ofReal_le_ofReal (hz ▸ hs₂))
    _ = ENNReal.ofReal (2 * (ω₁ s ^ 2 + ω₂ s ^ 2)) := by
        rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]

/-- Lemma U for `‖a‖` with the modulus `ω`, at the scale `molEps T`. -/
theorem setLIntegral_normSq_le (hγ : HabConductivityW12 γ dγ c C R)
    (hωm : Monotone ω)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ dγ (x - z) - habA γ dγ x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2)) (hω0 : ∀ t, 0 ≤ ω t)
    (T : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ x in {x | lam ≤ ‖habA γ dγ x‖ ^ 2}, ENNReal.ofReal (‖habA γ dγ x‖ ^ 2) ≤
      2 * ENNReal.ofReal (ω (molEps T) ^ 2) + 2 * ENNReal.ofReal
        ((molEps T)⁻¹ ^ 3 * (∫ y, molKer 1 y ^ 2) * (∫ y, ‖habA γ dγ y‖ ^ 2) ^ 2 / lam) := by
  refine setLIntegral_sq_le_lemmaU T (g := fun x => ‖habA γ dγ x‖) hγ.memLp_habA_two.norm hlam
    fun z hz => ?_
  have hpt : ∀ x, (‖habA γ dγ (x - z)‖ - ‖habA γ dγ x‖) ^ 2 ≤
      ‖habA γ dγ (x - z) - habA γ dγ x‖ ^ 2 := fun x => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)).trans
    ((hω z).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hω0 _) (hωm hz) 2)))

/-- The explicit Lemma-U tail for one medium (`A = ‖a‖₂²`, level `λ`, scale `T`). -/
def epsU (A : ℝ) (ω : ℝ → ℝ) (lam T : ℝ) : ℝ :=
  2 * (2 * ω (molEps T) ^ 2 + 2 * ((molEps T)⁻¹ ^ 3 * (∫ y, molKer 1 y ^ 2) * A ^ 2 / (lam / 2)))

theorem epsU_nonneg (A : ℝ) {ω : ℝ → ℝ} (hω0 : ∀ t, 0 ≤ ω t) {lam : ℝ} (hlam : 0 < lam)
    (T : ℝ) : 0 ≤ epsU A ω lam T := by
  have := molEps_pos T
  have hK : 0 ≤ ∫ y, molKer 1 y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have := hω0 (molEps T)
  unfold epsU; positivity

/-- **Rung 4: `ε_λ = ∫_{|w| > λ} |w| ≤ epsU₁ + epsU₂`** (Lemma U at level `λ/2`, any scale `T`). -/
theorem epsLam_le (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    (T : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    epsLam lam (wSq γ₁ dγ₁ γ₂ dγ₂) ≤
      epsU (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) ω₁ lam T + epsU (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₂ lam T := by
  set w := wSq γ₁ dγ₁ γ₂ dγ₂ with hwdef
  set S₁ : Set R3 := {x | lam / 2 ≤ ‖habA γ₁ dγ₁ x‖ ^ 2}
  set S₂ : Set R3 := {x | lam / 2 ≤ ‖habA γ₂ dγ₂ x‖ ^ 2}
  set f₁ : R3 → ℝ≥0∞ := fun x => ENNReal.ofReal (‖habA γ₁ dγ₁ x‖ ^ 2)
  set f₂ : R3 → ℝ≥0∞ := fun x => ENNReal.ofReal (‖habA γ₂ dγ₂ x‖ ^ 2)
  have hf₁ : Measurable f₁ := ENNReal.measurable_ofReal.comp (hγ₁.measurable_habA.norm.pow_const 2)
  have hf₂ : Measurable f₂ := ENNReal.measurable_ofReal.comp (hγ₂.measurable_habA.norm.pow_const 2)
  have hS₁ : MeasurableSet S₁ :=
    measurableSet_le measurable_const (hγ₁.measurable_habA.norm.pow_const 2)
  have hS₂ : MeasurableSet S₂ :=
    measurableSet_le measurable_const (hγ₂.measurable_habA.norm.pow_const 2)
  have hwm : Measurable w := measurable_wSq hγ₁ hγ₂
  have hwi : Integrable w := integrable_wSq hγ₁ hγ₂
  have hE : ENNReal.ofReal (epsLam lam w) = ∫⁻ x, ENNReal.ofReal |wHigh lam w x| := by
    unfold epsLam
    exact ofReal_integral_eq_lintegral_ofReal (integrable_wHigh hwm hwi).abs
      (Eventually.of_forall fun x => abs_nonneg _)
  have hpt : ∀ x, ENNReal.ofReal |wHigh lam w x| ≤ 2 * S₁.indicator f₁ x + 2 * S₂.indicator f₂ x := by
    intro x
    have hu : 0 ≤ ‖habA γ₁ dγ₁ x‖ ^ 2 := by positivity
    have hv : 0 ≤ ‖habA γ₂ dγ₂ x‖ ^ 2 := by positivity
    have hwx : w x = ‖habA γ₁ dγ₁ x‖ ^ 2 - ‖habA γ₂ dγ₂ x‖ ^ 2 := rfl
    by_cases hx : lam < |w x|
    · have hwh : wHigh lam w x = w x := by simp [wHigh, indicator, hx]
      rw [hwh]
      have habs : |w x| ≤ ‖habA γ₁ dγ₁ x‖ ^ 2 + ‖habA γ₂ dγ₂ x‖ ^ 2 := by
        rw [hwx]; exact abs_le.2 ⟨by linarith, by linarith⟩
      rcases le_total (‖habA γ₂ dγ₂ x‖ ^ 2) (‖habA γ₁ dγ₁ x‖ ^ 2) with huv | huv
      · have hS : x ∈ S₁ := by show lam / 2 ≤ ‖habA γ₁ dγ₁ x‖ ^ 2; linarith
        rw [indicator_of_mem hS]
        calc ENNReal.ofReal |w x| ≤ ENNReal.ofReal (2 * ‖habA γ₁ dγ₁ x‖ ^ 2) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = 2 * f₁ x := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          _ ≤ _ := le_self_add
      · have hS : x ∈ S₂ := by show lam / 2 ≤ ‖habA γ₂ dγ₂ x‖ ^ 2; linarith
        rw [indicator_of_mem hS]
        calc ENNReal.ofReal |w x| ≤ ENNReal.ofReal (2 * ‖habA γ₂ dγ₂ x‖ ^ 2) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = 2 * f₂ x := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          _ ≤ _ := le_add_self
    · have h0 : wHigh lam w x = 0 := by simp [wHigh, indicator, hx]
      rw [h0, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  have U₁ := setLIntegral_normSq_le hγ₁ hωm₁ hω₁ hω0₁ T (half_pos hlam)
  have U₂ := setLIntegral_normSq_le hγ₂ hωm₂ hω₂ hω0₂ T (half_pos hlam)
  have hme := molEps_pos T
  have hK : 0 ≤ ∫ y, molKer 1 y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hA₁ : 0 ≤ ∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hA₂ : 0 ≤ ∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hω1 := hω0₁ (molEps T)
  have hω2 := hω0₂ (molEps T)
  have key : ENNReal.ofReal (epsLam lam w) ≤
      ENNReal.ofReal (epsU (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) ω₁ lam T +
        epsU (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₂ lam T) := by
    rw [hE]
    calc ∫⁻ x, ENNReal.ofReal |wHigh lam w x|
        ≤ ∫⁻ x, (2 * S₁.indicator f₁ x + 2 * S₂.indicator f₂ x) := lintegral_mono hpt
      _ = 2 * (∫⁻ x in S₁, f₁ x) + 2 * ∫⁻ x in S₂, f₂ x := by
          rw [lintegral_add_left ((hf₁.indicator hS₁).const_mul 2),
            lintegral_const_mul _ (hf₁.indicator hS₁), lintegral_const_mul _ (hf₂.indicator hS₂),
            lintegral_indicator hS₁, lintegral_indicator hS₂]
      _ ≤ 2 * (2 * ENNReal.ofReal (ω₁ (molEps T) ^ 2) + 2 * ENNReal.ofReal
            ((molEps T)⁻¹ ^ 3 * (∫ y, molKer 1 y ^ 2) * (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) ^ 2 /
              (lam / 2))) +
          2 * (2 * ENNReal.ofReal (ω₂ (molEps T) ^ 2) + 2 * ENNReal.ofReal
            ((molEps T)⁻¹ ^ 3 * (∫ y, molKer 1 y ^ 2) * (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ^ 2 /
              (lam / 2))) := by
          gcongr
      _ = _ := by
          unfold epsU
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1 <;>
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
  have h0 := add_nonneg (epsU_nonneg (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) hω0₁ hlam T)
    (epsU_nonneg (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) hω0₂ hlam T)
  exact (ENNReal.ofReal_le_ofReal_iff h0).1 key

end Gamma

/-! ## Rung 6: the final explicit stability theorem -/

/-- The low-frequency ball term after `ξ = −2πk`, at energy radius `ρ`. -/
def ballHab (B R A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T T₀ T' ρ₁ ρ₂ lamA ρ : ℝ) (Dav : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * π) ^ 3)⁻¹) *
    (ENNReal.ofReal (4 * π / 3 * (2 * π * ρ) ^ 3) *
      (ENNReal.ofReal (symM R A₁ A₂ (2 * π * ρ)) *
          (ENNReal.ofReal (stabRate B A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA) + Dav) +
        ENNReal.ofReal (symM R A₁ A₂ (2 * π * ρ) *
          (kerOmega B R A₁ ω₁ (2 * π * ρ) T + kerOmega B R A₂ ω₂ (2 * π * ρ) T))))

/-- **The explicit right-hand side of the final theorem.** Inputs: the a priori data
`c_j, C_j` (through `K = energyK`), `R`, `A_j = ‖∇ log √γ_j‖₂²`, the `L²` moduli `ω_j`; the free
parameters `T, T₀, T', ρ₁, ρ₂, λ_A` (SB6b), `ρ` (energy split radius), `λ` (level cut), `T₁`
(Lemma U scale); and the averaged data error `Dav = 𝔸_T 𝔼_U Dd`. Nothing else about the media
enters. -/
def finalBound (c₁ C₁ c₂ C₂ R A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ)
    (T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ) (Dav : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal ((Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂) ^ 2) *
      volume (closedBall (0 : R3) R)) ^ (1 / 2 : ℝ) *
      ((ballHab (energyK c₁ C₁ c₂ C₂) R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA ρ Dav) ^ (1 / 2 : ℝ) +
        (ENNReal.ofReal ((epsU A₁ ω₁ lam T₁ + epsU A₂ ω₂ lam T₁) ^ 2) *
          volume (closedBall (0 : R3) ρ)) ^ (1 / 2 : ℝ)) +
    3 * ((ENNReal.ofReal (2 * (Real.exp (energyK c₁ C₁ c₂ C₂) *
          (energyK c₁ C₁ c₂ C₂ + 1)) ^ 2) * (ENNReal.ofReal A₁ + ENNReal.ofReal A₂)) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (3 * (2 * (ω₁ (4 / (2 * π * ρ)) ^ 2 + ω₂ (4 / (2 * π * ρ)) ^ 2))) ^
        (1 / 2 : ℝ)) +
    ((ENNReal.ofReal ((2 * π * ρ) ^ 2))⁻¹ *
        (ENNReal.ofReal (2 * (Real.exp (energyK c₁ C₁ c₂ C₂) * (energyK c₁ C₁ c₂ C₂ + 1)) ^ 2) *
          (ENNReal.ofReal A₁ + ENNReal.ofReal A₂))) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (lam * (A₁ + A₂)) ^ (1 / 2 : ℝ) +
    ENNReal.ofReal (Real.exp (energyK c₁ C₁ c₂ C₂) * energyK c₁ C₁ c₂ C₂ *
      (epsU A₁ ω₁ lam T₁ + epsU A₂ ω₂ lam T₁))

section Final

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ} {ω₁ ω₂ : ℝ → ℝ}

theorem abs_habF_le_left (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R) (c₂ C₂ : ℝ) (x : R3) :
    |habF γ₁ x| ≤ energyK c₁ C₁ c₂ C₂ := by
  unfold energyK; exact (hγ₁.abs_habF_le x).trans (le_add_of_nonneg_right (habK_nonneg _ _))

theorem abs_habF_le_right (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R) (c₁ C₁ : ℝ) (x : R3) :
    |habF γ₂ x| ≤ energyK c₁ C₁ c₂ C₂ := by
  unfold energyK; exact (hγ₂.abs_habF_le x).trans (le_add_of_nonneg_left (habK_nonneg _ _))

theorem integral_abs_wSq_le (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R) :
    ∫ x, |wSq γ₁ dγ₁ γ₂ dγ₂ x| ≤ (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) + ∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2 := by
  have i₁ := hγ₁.memLp_habA_two.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have i₂ := hγ₂.memLp_habA_two.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  rw [← integral_add i₁ i₂]
  refine integral_mono (integrable_wSq hγ₁ hγ₂).abs (i₁.add i₂) fun x => ?_
  have hu : 0 ≤ ‖habA γ₁ dγ₁ x‖ ^ 2 := by positivity
  have hv : 0 ≤ ‖habA γ₂ dγ₂ x‖ ^ 2 := by positivity
  simp only [wSq, Pi.add_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1600000 in
-- the final assembly
/-- **SB6c headline: explicit stability for the 3D `W^{1,2}` Calderón problem, any two media.**
For `γ₁, γ₂ ∈ W^{1,2}` in Haberman's setting (`c_j ≤ γ_j ≤ C_j`, `γ_j = 1` off `B_R`), with
`a_j = ∇ log √γ_j` having `L²` translation moduli `ω_j` (monotone, `≥ 0`), free parameters
`T, T₀, T' ≥ 1`, `ρ₁, ρ₂, λ_A, ρ, λ > 0` with `2πρ ≤ T`, any `T₁`, and the data-error input
`FrameDataBound … (Dd τ U).toReal` (the only named input, asked for the standard cut-off and frame
and the piece data with `P.η = η₀`, `HabRealise6`; `Dd` jointly measurable in `(τ, U)`):
`e^{-K} ‖a₁ − a₂‖₂² ≤ finalBound(c, C, R, ‖a_j‖₂², ω_j; parameters; 𝔸_T 𝔼_U Dd)`. -/
theorem stability_w12 (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀) (hT' : 1 ≤ T')
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlamA : 0 < lamA) (hρ : 0 < ρ) (hρT : 2 * π * ρ ≤ T)
    (hlam : 0 < lam)
    (Dd : ℝ → Rot → ℝ≥0∞) (hDm : Measurable (Function.uncurry Dd))
    (hD : ∀ (τ : ℝ) (hτ : τ ∈ Icc T (2 * T)) (U : Rot)
      (P : PieceData τ (stdFrame3.map (rotU U).symm)), P.η = (fun x => cutBump R x) →
        HabRealise6 τ (stdFrame3.map (rotU U).symm) P.Φ P.DΦ → Dd τ U ≠ ⊤ →
        FrameDataBound (hγ₁.memLp_habF 2) (abs_habF_le_left hγ₁ c₂ C₂)
          (hγ₂.memLp_habF 2) (abs_habF_le_right hγ₂ c₁ C₁) hT hτ P (norm_rot_e3 norm_single_two U)
          (Dd τ U).toReal) :
    ENNReal.ofReal (Real.exp (-energyK c₁ C₁ c₂ C₂) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2) ≤
      finalBound c₁ C₁ c₂ C₂ R (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ω₁ ω₂
        T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ (avgT T (fun τ => ∫⁻ U, Dd τ U ∂rotRho)) := by
  set K := energyK c₁ C₁ c₂ C₂ with hK
  set A₁ := ∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2 with hA₁def
  set A₂ := ∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2 with hA₂def
  set s := 4 / (2 * π * ρ) with hs
  -- the cut-off and the frame of `calderon_w12`
  set η₀ : R3 → ℝ := fun x => cutBump R x
  have hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀ := (cutBump R).contDiff
  have hη0c : HasCompactSupport η₀ := (cutBump R).hasCompactSupport
  have h01 : ∀ x, |η₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg ((cutBump R).nonneg)]; exact (cutBump R).le_one
  have hone : ∀ x, ‖x‖ ≤ R + 1 → η₀ x = 1 := fun x hx =>
    (cutBump R).one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact hx.trans (by simp [cutBump]))
  have hη : Continuous (fun x => (η₀ x : ℂ)) :=
    Complex.continuous_ofReal.comp (cutBump R).continuous
  have hηc : HasCompactSupport (fun x => (η₀ x : ℂ)) :=
    hη0c.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  -- the energy step
  have hE := energy_bound hγ₁ hγ₂ hρ hlam.le (δ := 2 * (ω₁ s ^ 2 + ω₂ s ^ 2)) (by positivity)
    (fun k t ht => lintegral_dA_translate_le hγ₁ hγ₂ hωm₁ hω0₁ hω₁ hωm₂ hω0₂ hω₂ k t ht)
  refine hE.trans ?_
  -- the pieces
  have hg := lintegral_testG_sq_le hγ₁ hγ₂
  have hdg := lintegral_testDG_sq_le hγ₁ hγ₂
  rw [lintegral_enorm_sq_eq_vec hγ₁.memLp_habA_two,
    lintegral_enorm_sq_eq_vec hγ₂.memLp_habA_two] at hdg
  have hball : ∫⁻ k in closedBall (0 : R3) ρ,
      ‖habPotHat (habA γ₁ dγ₁) k - habPotHat (habA γ₂ dγ₂) k‖ₑ ^ 2 ≤
      ballHab K R A₁ A₂ ω₁ ω₂ T T₀ T' ρ₁ ρ₂ lamA ρ (avgT T (fun τ => ∫⁻ U, Dd τ U ∂rotRho)) := by
    rw [lintegral_ball_habPotHat_eq (hγ₁.memLp_habF 2) hγ₁.habF_out hγ₁.hasWeakGrad_habF
      hγ₁.memLp_habA_two (hγ₂.memLp_habF 2) hγ₂.habF_out hγ₂.hasWeakGrad_habF
      hγ₂.memLp_habA_two ρ]
    unfold ballHab
    gcongr
    exact lintegral_ball_limSym_le (hγ₁.memLp_habF 2) (abs_habF_le_left hγ₁ c₂ C₂) hγ₁.habF_out
      hγ₁.hasWeakGrad_habF hγ₁.memLp_habA_two hωm₁ hω0₁ hω₁
      (hγ₂.memLp_habF 2) (abs_habF_le_right hγ₂ c₁ C₁) hγ₂.habF_out
      hγ₂.hasWeakGrad_habF hγ₂.memLp_habA_two hωm₂ hω0₂ hω₂
      stdFrame3 norm_single_two inner_std_e1 inner_std_e2 hη0 hη0c h01 hone hη hηc
      hT hT₀ hT' hρ₁ hρ₂ hlamA (by positivity) hρT Dd hDm hD
  have heps := epsLam_le hγ₁ hγ₂ hωm₁ hω0₁ hω₁ hωm₂ hω0₂ hω₂ T₁ hlam
  have heps0 : 0 ≤ epsLam lam (wSq γ₁ dγ₁ γ₂ dγ₂) := integral_nonneg fun _ => abs_nonneg _
  have hw1 := integral_abs_wSq_le hγ₁ hγ₂
  have hK0 : 0 ≤ K := energyK_nonneg _ _ _ _
  unfold finalBound
  gcongr

end Final

end MathlibExt.Analysis.Scattering.W12StabFinal3D
