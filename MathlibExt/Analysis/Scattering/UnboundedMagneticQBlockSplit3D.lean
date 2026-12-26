/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQChainSplit3D

/-!
# The q block with the split Step 0 remainder (Theorem A, q step, ms9 step 3')

`UnboundedMagneticQBlockR3D.habStep6Bound_block_repR` bounds the whole Step 0 remainder by one
bilinear constant at frame threshold `1`; its `ε₀` term does not decay (ms9/Q_EXPONENTS.md). Here the
remainder is split: the A-only Step 0 level at threshold `λ₀`, the q-only level at threshold `λ_q`
(`ψψ` only), and the q cross terms through the q source bound of the conjugated difference
potential on two more bad-set families. Generated from `QBlockR3D` by ms9/gen/mkq_blocksplit.py.
-/

set_option autoImplicit false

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

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockSplit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The real part of the split q bound: `qEtaR` plus the q cross terms and the q `ψψ` term. -/
def qEtaRs (C T δ ε₀ εq X εj S M K J G I : ℝ) : ℝ :=
  qEtaR C T δ ε₀ εj S M K J G I +
    (C * X * (2 * (C * S)) + C * X * (2 * (C * S)) + C * εq * (2 * (C * S)) ^ 2)

theorem qBound_le_qEtaRs {C T τ δ ε₀ εq X εj S M K J G I J' G' I' : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hτ : τ ∈ Icc T (2 * T)) (hδ : 0 ≤ δ) (hε₀ : 0 ≤ ε₀) (hεj : 0 ≤ εj) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hJ' : 0 ≤ J') (hJJ : J' ≤ J) (hG' : 0 ≤ G') (hGG : G' ≤ G) (hII : I' ≤ I) :
    δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
          3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 +
        2 * τ * (K * J' + G' * (2 * M * (C / Real.sqrt τ * (2 * (C * S)))) +
          C * εj * (2 * (C * S)) ^ 2) +
        I' + C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) + (2 * (C * S)) ^ 2) +
        (C * X * (2 * (C * S)) + C * X * (2 * (C * S)) + C * εq * (2 * (C * S)) ^ 2) ≤
      qEtaRs C T δ ε₀ εq X εj S M K J G I :=
  add_le_add (qBound_le_qEtaR hC hT hτ hδ hε₀ hεj hS hM hK hJ' hJJ hG' hGG hII) le_rfl

theorem magIntCoeff_qDiffC {P₁ P₂ : MagPot} (h₁ : MagIntCoeff P₁) (h₂ : MagIntCoeff P₂) :
    MagIntCoeff (qDiffC P₁ P₂) where
  A := fun _ => by simp [qDiffC]
  A2 := fun _ => by simp [qDiffC]
  g0 := integrable_conj (h₁.g0.sub h₂.g0)
  g := fun j => integrable_conj ((h₁.g j).sub (h₂.g j))

theorem habQFrame_of_A2_split {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) {θ : 𝓢(R3, ℂ)} {ψ : R3 → ℂ} {N τ : ℝ} {U : Rot}
    {r SA M K Rb Sq Sqd : ℝ} (hSA : 0 ≤ SA) (hSq : 0 ≤ Sq) (hSqd : 0 ≤ Sqd) (hM : 0 ≤ M)
    (hA2 : HabA2Frame P₁ P₂ θ ψ N τ U r SA M K Rb)
    (hQ₁ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rb, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₁ a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ))
    (hQ₂ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rb, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₂.negA a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U).neg (1 / 2) w ^ (1 / 2 : ℝ))
    (hQd₁ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rb, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sqd * ampNorm τ b * habX τ (rotHabFrame U).neg (1 / 2) w ^ (1 / 2 : ℝ))
    (hQd₂ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rb, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sqd * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ)) :
    ∃ a₁ a₂ : 𝓢(R3, ℂ),
      HabMagSrcSmallLoc τ (rotHabFrame U) hP₁.magIntCoeff a₁ θ
        (ENNReal.ofReal (Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2) ^ 2)) ∧
      HabMagSrcSmallLoc τ (rotHabFrame U).neg (magCoeff_negA hP₂).magIntCoeff a₂ θ
        (ENNReal.ofReal (Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2) ^ 2)) ∧
      (eLpNorm a₁ 2 μB).toReal ≤ M ∧ (eLpNorm a₂ 2 μB).toReal ≤ M ∧
      (∀ j, (eLpNorm (fun x => pd j a₁ x) 2 μB).toReal ≤ M) ∧
      (∀ j, (eLpNorm (fun x => pd j a₂ x) 2 μB).toReal ≤ M) ∧
      (ampM a₁).toReal ≤ M ^ 2 ∧ (ampM a₂).toReal ≤ M ^ 2 ∧
      (eLpNorm (⇑a₁) 6 μB).toReal ≤ M ∧ (eLpNorm (⇑a₂) 6 μB).toReal ≤ M ∧
      ContDiff ℝ (⊤ : ℕ∞) (qGsA2 P₁ P₂ ψ N U) ∧
      (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ N U) x)‖ ≤ K) ∧
      (∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x =
        Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ N U) x) * jKer r U x) ∧
      (∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) (schwartzConj a₁) (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal (Sqd * M) * habX τ (rotHabFrame U).neg (1 / 2) w ^ (1 / 2 : ℝ)) ∧
      (∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) (schwartzConj a₂) (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal (Sqd * M) * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ)) := by
  obtain ⟨a₁, a₂, b₁, b₂, hA₁, hA₂, hb₁a, hb₂a, he₁, he₂, hn₁, hn₂, hL₁, hL₂, hD₁, hD₂, hm₁,
    hm₂, h6₁, h6₂, hgs, hgc, hK, hprod⟩ := hA2
  have hS2 : ENNReal.ofReal (Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2) ^ 2) =
      2 * ENNReal.ofReal SA + 2 * ENNReal.ofReal (Sq * M) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by positivity)]
    norm_num
  have hQ' : ∀ {F : HabFrame} {P : MagPot} {a : 𝓢(R3, ℂ)} {b : R3 → ℂ},
      ampNorm τ b ≤ ENNReal.ofReal M →
      (∀ w : 𝓢(R3, ℂ), ‖srcQ P a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal (Sq * M) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ) := by
    intro F P a b hn h w
    refine (h w).trans ?_
    rw [ENNReal.ofReal_mul hSq]
    gcongr
  have hQd' : ∀ {F : HabFrame} {a : 𝓢(R3, ℂ)} {b : R3 → ℂ},
      ampNorm τ b ≤ ENNReal.ofReal M →
      (∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sqd * ampNorm τ b * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal (Sqd * M) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ) := by
    intro F a b hn h w
    refine (h w).trans ?_
    rw [ENNReal.ofReal_mul hSqd]
    gcongr
  refine ⟨a₁, a₂, ?_, ?_, hL₁, hL₂, hD₁, hD₂, hm₁, hm₂, h6₁, h6₂, hgs, hK, hprod, ?_, ?_⟩
  · rw [hS2]
    exact habMagSrcSmallLoc_of_split _ hA₁ (hQ' hn₁ (hQ₁ a₁ b₁ hb₁a he₁))
  · rw [hS2]
    exact habMagSrcSmallLoc_of_split _ hA₂ (hQ' hn₂ (hQ₂ a₂ b₂ hb₂a he₂))
  · exact hQd' (b := fun y => conj (b₁ y)) (by rw [ampNorm_conj]; exact hn₁)
      (hQd₁ _ _ (habAqAmp_conj hb₁a) fun x hx => by rw [schwartzConj_apply, he₁ x hx])
  · exact hQd' (b := fun y => conj (b₂ y)) (by rw [ampNorm_conj]; exact hn₂)
      (hQd₂ _ _ (habAqAmp_conj hb₂a) fun x hx => by rw [schwartzConj_apply, he₂ x hx])

set_option linter.unusedVariables false in
/-- **The q block theorem with the split Step 0 remainder (A2's input OPEN).** As `habStep6Bound_block_repR`, but the Step 0 level is the A-only level at threshold `λ₀`, the q-only level at threshold `λ_q` bounds the q `ψψ` form, and the q cross terms go through two more source bad sets for the conjugated difference potential (level `Sqd`). Original doc: On every block `[T, 2T]`
with `T ≥ T₀`: with A2's block input `HabA2Block`, the good frames of A1's block plus the phase
family `qWphi` at level `λ_φ`, `HabStep6Bound q̂ ρ η β` for every `η ≥ qEtaH + qEtaR` and `β`
bounding the bad masses (A1's six terms plus `m_φ / λ_φ`). The constants are chosen before the
pair. (The binder names in the statement are documentation only.) -/
theorem habStep6Bound_block_split {s a : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1)
    {R₀ : ℝ} (hR₀ : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ CA' CZ : ℝ≥0∞, CA' ≠ ⊤ ∧ CZ ≠ ⊤ ∧ ∀ {t : ℝ}, 0 < t → t < 1 →
    ∃ CA CQ CQ' CQj C' Cq : ℝ≥0∞, CA ≠ ⊤ ∧ CQ ≠ ⊤ ∧ CQ' ≠ ⊤ ∧ CQj ≠ ⊤ ∧ C' ≠ ⊤ ∧ Cq ≠ ⊤ ∧
    ∃ cq T₀ : ℝ, 0 < cq ∧ 8 ≤ T₀ ∧
      ∀ {P₁ P₂ : MagPot} (hc₁ : HabQFacts P₁) (hc₂ : HabQFacts P₂)
        (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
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
        (hfA : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≠ ⊤)
        {d0d : R3 → ℂ} {dgd : Fin 3 → R3 → ℂ} (hRd : StepZeroRep (aOnly P₁) (aOnly P₂) d0d dgd)
        (hfd0 : slobNorm t d0d ≠ ⊤) (hfg : ∀ j, slobNorm t (dgd j) ≠ ⊤)
        {d0q : R3 → ℂ} {dgq : Fin 3 → R3 → ℂ} (hRdq : StepZeroRep (qOnly P₁) (qOnly P₂) d0q dgq)
        (hfdq : slobNorm t d0q ≠ ⊤) (hfgq : ∀ j, slobNorm t (dgq j) ≠ ⊤)
        (hfAq : ∀ j, slobNorm s (fun x => ((qOnly P₁).A j x : ℂ) - (qOnly P₂).A j x) ≠ ⊤)
        (hdd : HabAqData 1 (qDiffC P₁ P₂).g0 (qDiffC P₁ P₂).g)
        (hfA₁ : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≠ ⊤)
        (hfA₂ : ∀ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≠ ⊤)
        {d0c₁ : R3 → ℂ} {dgc₁ : Fin 3 → R3 → ℂ} (hRc₁ : StepZeroRep (conjPot P₁) zeroPot d0c₁ dgc₁)
        (hfc₁ : slobNorm t d0c₁ ≠ ⊤) (hfcg₁ : ∀ j, slobNorm t (dgc₁ j) ≠ ⊤)
        {d0c₂ : R3 → ℂ} {dgc₂ : Fin 3 → R3 → ℂ}
        (hRc₂ : StepZeroRep (conjPot P₂.negA) zeroPot d0c₂ dgc₂)
        (hfc₂ : slobNorm t d0c₂ ≠ ⊤) (hfcg₂ : ∀ j, slobNorm t (dgc₂ j) ≠ ⊤)
        (hfj : ∑ j, slobNorm t (potDiff P₁ P₂ j) ≠ ⊤) (hDq : magHDat P₁ P₂ ≠ ⊤),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {ρ δ ηq lam SA M K ε₀ εj ε Sq G β Sφ Lφ lamφ J1 η lam0 lamq εq ηd Sqd : ℝ}
        {mA mφ : ℝ≥0∞},
      0 < ηq → 0 < lam → 0 < lamφ → 0 ≤ δ → 0 ≤ SA → 0 ≤ M → 0 ≤ K → 0 ≤ ε₀ → 0 ≤ εj → 0 ≤ ε →
      0 ≤ Sq → 0 ≤ G → 0 ≤ η →
      0 < lam0 → 0 < lamq → 0 ≤ εq → 0 < ηd → 0 ≤ Sqd →
      MagDataErrLe P₁ P₂ δ → C * ε ≤ 1 / 2 →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      (∀ U x, ‖cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ (100 * T) U) x‖ ≤ Sφ) →
      (∀ U, ∫ z, ‖qGsA2 P₁ P₂ ψ (100 * T) U z‖ ≤ Lφ) →
      Measurable (qWphi P₁ P₂ ψ (100 * T)) →
      ∫⁻ U, qWphi P₁ P₂ ψ (100 * T) U ∂rotRho ≤ mφ →
      (∀ U, ∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB ≤ J1) →
      habD0r s t CA CQ T (aOnly P₁) (aOnly P₂) d0d dgd + ENNReal.ofReal lam0 ≤ ENNReal.ofReal ε₀ →
      habD0r s t CA CQ T (qOnly P₁) (qOnly P₂) d0q dgq + ENNReal.ofReal lamq ≤ ENNReal.ofReal εq →
      Cq * ENNReal.ofReal (T ^ (-cq)) * dataNorm t (qDiffC P₁ P₂).g0 (qDiffC P₁ P₂).g +
          ENNReal.ofReal ηd ≤ ENNReal.ofReal Sqd →
      CQj * ENNReal.ofReal (T ^ (-avgRate t)) *
          ((1 + 9 ^ (1 / 3 : ℝ)) * (2 * ∑ j, slobNorm t (potDiff P₁ P₂ j))) ≤
        ENNReal.ofReal εj →
      habDBr s t CA' CQ' CZ T P₁ d0c₁ dgc₁ + habDBr s t CA' CQ' CZ T P₂.negA d0c₂ dgc₂ + ENNReal.ofReal lam ≤
        ENNReal.ofReal ε →
      Cq * ENNReal.ofReal (T ^ (-cq)) * (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g) +
          ENNReal.ofReal ηq ≤ ENNReal.ofReal Sq →
      2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal G →
      2 * mA + 2 * (Cq * ENNReal.ofReal (T ^ (-cq)) *
          (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g)) / ENNReal.ofReal ηq +
        4 * (Cq * ENNReal.ofReal (T ^ (-cq)) * dataNorm t (qDiffC P₁ P₂).g0 (qDiffC P₁ P₂).g) /
          ENNReal.ofReal ηd +
        (sph univ)⁻¹ * (C' * ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (T ^ (-avgRate t))) *
          ((slobNorm t d0d + ∑ j, slobNorm t (dgd j)) / ENNReal.ofReal lam0 +
            ((slobNorm t d0c₁ + ∑ j, slobNorm t (dgc₁ j)) +
              (slobNorm t d0c₂ + ∑ j, slobNorm t (dgc₂ j))) / ENNReal.ofReal lam +
            (slobNorm t d0q + ∑ j, slobNorm t (dgq j)) / ENNReal.ofReal lamq) +
        mφ / ENNReal.ofReal lamφ ≤
        ENNReal.ofReal β →
      qEtaH P₁ P₂ K Sφ Lφ lamφ ρ + ENNReal.ofReal (qEtaRs C T δ ε₀ εq (Sqd * M) εj
          (Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2)) M K J1 G
          (magHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal) ≤ ENNReal.ofReal η →
      HabStep6Bound (qHat (g0Diff P₁ P₂) (gDiff P₁ P₂)) ρ η β := by
  have hR' : R₀ < 1 := hR₀
  obtain ⟨C, hC, hJ⟩ := exists_qHat_le_smallQ_unif_split hR' hθ hθs
  obtain ⟨CA', hCA', CZ, hCZ, hlemB'⟩ := habMagBilinSmall_of_lemmas_rep ha14 ha3 h1 h2 hs1
  refine ⟨C, hC, CA', CZ, hCA', hCZ, fun {t} ht0 ht1 => ?_⟩
  obtain ⟨CA, hCA, hlem0'⟩ := habStepZeroSmall_of_lemmas_rep ha14 ha3 h1 h2 hs1
  obtain ⟨CQ, hCQ, hlem0⟩ := hlem0' ht0 ht1
  obtain ⟨CQ', hCQ', hlemB⟩ := hlemB' ht0 ht1
  obtain ⟨CQj, hCQj, hlemJ⟩ := habStepZeroSmall_jPot ha14 ha3 h1 h2 hs1 ht0 ht1
  obtain ⟨C', hC'', hZav⟩ := lintegral_rot_zDer_le ht0 ht1
  obtain ⟨Cq, hCq, cq, hcq, Tq, _hTq, hQ⟩ := habSrcQ_good ht0 ht1.le
  have hR : R₀ < 1 := hR'
  obtain ⟨J0f, hJ0f⟩ := exists_cut_fun
  obtain ⟨Kf, hKf⟩ := exists_dyadic_fun
  refine ⟨CA, CQ, CQ', CQj, C', Cq, hCA, hCQ, hCQ', hCQj, hC'', hCq, cq, max Tq 8, hcq,
    le_max_right _ _, ?_⟩
  intro P₁ P₂ hc₁ hc₂ hP₁ hP₂ hA3₁ hA3₂ hg0₁ hg₁ hg0₂ hg₂ ψ hψ0 hAm₁ hAm₂ rq Rq hd₁ hd₂ hrR hRq
    hv0₁ hv₁ hv0₂ hv₂ hfA d0d dgd hRd hfd0 hfg d0q dgq hRdq hfdq hfgq hfAq hdd hfA₁ hfA₂ d0c₁ dgc₁ hRc₁ hfc₁ hfcg₁ d0c₂ dgc₂ hRc₂ hfc₂
    hfcg₂ hfj hDq T hT ρ δ ηq lam SA M K ε₀ εj ε Sq G β Sφ Lφ lamφ J1 η lam0 lamq εq ηd Sqd mA mφ hηq hlam hlamφ hδ hSA
    hM hK hε₀0 hεj0 hε0 hSq0 hG0 hηn hlam0 hlamq hεq0 hηd hSqd0 hdat hCε hA2 hSφ hLφ hWφm hmφ hJq hε₀
    hεq hSqd hεj hε hSq hG hβ hη
  have hT8 : 8 ≤ T := (le_max_right _ _).trans hT
  have hTq : Tq ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hc0 : 0 ≤ avgRate t := (avgRate_pos ht0).le
  obtain ⟨BadA, hBAm, hBAμ, hBA⟩ := hA2
  have hθR : ∀ x ∈ ball (0 : R3) Rq, θ x = 1 := fun x hx => hθ x (ball_subset_ball hRq hx)
  have hη0 : ENNReal.ofReal ηq ≠ 0 := (ENNReal.ofReal_pos.2 hηq).ne'
  obtain ⟨BadQ1, hB1m, hB1μ, hB1⟩ :=
    hQ stdHabFrame hP₁.magIntCoeff le_rfl hd₁ hrR hv0₁ hv₁ hθR hTq hη0
  obtain ⟨BadQ2, hB2m, hB2μ, hB2⟩ :=
    hQ stdHabFrame.neg (magCoeff_negA hP₂).magIntCoeff le_rfl hd₂ hrR hv0₂ hv₂ hθR hTq hη0
  have hηd0 : ENNReal.ofReal ηd ≠ 0 := (ENNReal.ofReal_pos.2 hηd).ne'
  have hIqd := magIntCoeff_qDiffC hP₁.magIntCoeff hP₂.magIntCoeff
  obtain ⟨BadD1, hD1m, hD1μ, hD1⟩ := hQ stdHabFrame.neg hIqd le_rfl hdd hrR
    (qDiffC_g0_eq_zero hv0₁ hv0₂) (qDiffC_g_eq_zero hv₁ hv₂) hθR hTq hηd0
  obtain ⟨BadD2, hD2m, hD2μ, hD2⟩ := hQ stdHabFrame hIqd le_rfl hdd hrR
    (qDiffC_g0_eq_zero hv0₁ hv0₂) (qDiffC_g_eq_zero hv₁ hv₂) hθR hTq hηd0
  -- the `(τ, U)` families
  set D₁ := dataNorm t P₁.g0 P₁.g
  set D₂ := dataNorm t P₂.g0 P₂.g
  set cT := Cq * ENNReal.ofReal (T ^ (-cq))
  set Dqd := dataNorm t (qDiffC P₁ P₂).g0 (qDiffC P₁ P₂).g
  let Z : Fin 5 → ℝ → Rot → ℝ≥0∞ := ![badZ BadA, badZ BadQ1, badZ BadQ2, badZ BadD1, badZ BadD2]
  let m : Fin 5 → ℝ≥0∞ := ![mA, cT * D₁ / ENNReal.ofReal ηq, cT * D₂ / ENNReal.ofReal ηq,
    cT * Dqd / ENNReal.ofReal ηd, cT * Dqd / ENNReal.ofReal ηd]
  have hZm : ∀ i, Measurable (Function.uncurry (Z i)) := by
    intro i; fin_cases i
    exacts [measurable_badZ hBAm, measurable_badZ hB1m, measurable_badZ hB2m, measurable_badZ hD1m,
      measurable_badZ hD2m]
  have hmZ : ∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i := by
    intro i; fin_cases i
    · exact lintegral_badZ_le hBAm hBAμ
    · exact lintegral_badZ_le hB1m (hB1μ.trans (le_of_eq (mul_div_assoc _ _ _)))
    · exact lintegral_badZ_le hB2m (hB2μ.trans (le_of_eq (mul_div_assoc _ _ _)))
    · exact lintegral_badZ_le hD1m (hD1μ.trans (le_of_eq (mul_div_assoc _ _ _)))
    · exact lintegral_badZ_le hD2m (hD2μ.trans (le_of_eq (mul_div_assoc _ _ _)))
  -- the per-`τ` frame-term families
  let gd : Fin 3 → R3 → ℂ := dgd
  let gc₁ : Fin 3 → R3 → ℂ := dgc₁
  let gc₂ : Fin 3 → R3 → ℂ := dgc₂
  let gq : Fin 3 → R3 → ℂ := dgq
  let w : Fin 5 → ℝ → Rot → ℝ≥0∞ := ![
    fun τ U => ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gd j)
      (rotHabFrame U),
    fun τ U => ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₁ j)
      (rotHabFrame U),
    fun τ U => ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₂ j)
      (rotHabFrame U).neg,
    fun _ U => qWphi P₁ P₂ ψ (100 * T) U,
    fun τ U => ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gq j)
      (rotHabFrame U)]
  let W : Fin 5 → ℝ → Rot → ℝ≥0∞ := fun k τ U => if 8 ≤ τ then w k τ U else 0
  set Wc := (sph univ)⁻¹ * (C' * ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
    ENNReal.ofReal (T ^ (-avgRate t)))
  set Dd := slobNorm t d0d + ∑ j, slobNorm t (gd j)
  set Dc₁ := slobNorm t d0c₁ + ∑ j, slobNorm t (gc₁ j)
  set Dc₂ := slobNorm t d0c₂ + ∑ j, slobNorm t (gc₂ j)
  set Dq := slobNorm t d0q + ∑ j, slobNorm t (gq j)
  let m' : Fin 5 → ℝ≥0∞ := ![Wc * Dd, Wc * Dc₁, Wc * Dc₂, mφ, Wc * Dq]
  let L' : Fin 5 → ℝ≥0∞ := ![ENNReal.ofReal lam0, ENNReal.ofReal lam, ENNReal.ofReal lam,
    ENNReal.ofReal lamφ, ENNReal.ofReal lamq]
  have hIP₁ := hP₁.magIntCoeff
  have hIP₂ := hP₂.magIntCoeff
  have hint0 : Integrable d0d := hRd.1
  have hgd : ∀ j, Integrable (gd j) := hRd.2.1
  have hgc₁ : ∀ j, Integrable (gc₁ j) := hRc₁.2.1
  have hgc₂ : ∀ j, Integrable (gc₂ j) := hRc₂.2.1
  have hgq : ∀ j, Integrable (gq j) := hRdq.2.1
  have hav : ∀ τ ∈ Icc T (2 * T), 8 ≤ τ ∧ 1 ≤ habLev τ (J0f τ) ∧ habLev τ (J0f τ) ≤ 2 ∧
      τ ≤ (2 : ℝ) ^ Kf τ ∧ (2 : ℝ) ^ Kf τ ≤ 2 * τ ∧
      ENNReal.ofReal (((J0f τ : ℝ) + 1) ^ (1 / 3 : ℝ)) * ENNReal.ofReal (τ ^ (-avgRate t)) ≤
        ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (T ^ (-avgRate t)) := by
    intro τ hτ
    have hτ8 : 8 ≤ τ := hT8.trans hτ.1
    obtain ⟨hJ1, hJ2⟩ := hJ0f τ hτ8
    obtain ⟨hK1, hK2⟩ := hKf τ (by linarith)
    refine ⟨hτ8, hJ1, hJ2, hK1, hK2, ?_⟩
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
    · exact Real.rpow_le_rpow (by positivity) (cut_le_log (by linarith) hτ.2 hJ1)
        (by norm_num)
    · exact Real.rpow_le_rpow_of_nonpos hT0 hτ.1 (by linarith)
  have hWm : ∀ k τ, Measurable (W k τ) := by
    intro k τ
    by_cases hτ : 8 ≤ τ
    · simp only [W, hτ, ite_true]
      have hτ0 : 0 < τ := by linarith
      fin_cases k
      · exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          (measurable_zDerS hτ0 _ _ (habE j) (hgd j)).comp measurable_frameDir_rot)
      · exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          (measurable_zDerS hτ0 _ _ (habE j) (hgc₁ j)).comp measurable_frameDir_rot)
      · exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          (measurable_zDerS hτ0 _ _ (habE j) (hgc₂ j)).comp measurable_frameDir_rot_neg)
      · exact hWφm
      · exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          (measurable_zDerS hτ0 _ _ (habE j) (hgq j)).comp measurable_frameDir_rot)
    · simp only [W, hτ, ite_false]
      exact measurable_const
  have hmW : ∀ k, ∀ τ ∈ Icc T (2 * T), ∫⁻ U, W k τ U ∂rotRho ≤ m' k := by
    intro k τ hτ
    obtain ⟨hτ8, hJ1, hJ2, hK1, hK2, hmon⟩ := hav τ hτ
    simp only [W, hτ8, ite_true]
    have key : ∀ X : ℝ≥0∞, (sph univ)⁻¹ * (C' * ENNReal.ofReal (((J0f τ : ℝ) + 1) ^ (1 / 3 : ℝ)) *
        ENNReal.ofReal (τ ^ (-avgRate t)) * X) ≤ Wc * X := fun X => by
      simp only [Wc]
      calc (sph univ)⁻¹ * (C' * ENNReal.ofReal (((J0f τ : ℝ) + 1) ^ (1 / 3 : ℝ)) *
            ENNReal.ofReal (τ ^ (-avgRate t)) * X) =
            (sph univ)⁻¹ * (C' * (ENNReal.ofReal (((J0f τ : ℝ) + 1) ^ (1 / 3 : ℝ)) *
              ENNReal.ofReal (τ ^ (-avgRate t)))) * X := by ring
        _ ≤ (sph univ)⁻¹ * (C' * (ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
              ENNReal.ofReal (T ^ (-avgRate t)))) * X := by gcongr
        _ = _ := by ring
    fin_cases k
    · exact (hZav hτ8 hJ1 hJ2 hK1 hK2 hint0 hgd hfd0 hfg).2.2.1.trans (key _)
    · exact (hZav hτ8 hJ1 hJ2 hK1 hK2 hRc₁.1 hgc₁ hfc₁ hfcg₁).2.2.1.trans (key _)
    · exact (hZav hτ8 hJ1 hJ2 hK1 hK2 hRc₂.1 hgc₂ hfc₂
        hfcg₂).2.2.2.trans (key _)
    · exact hmφ
    · exact (hZav hτ8 hJ1 hJ2 hK1 hK2 hRdq.1 hgq hfdq hfgq).2.2.1.trans (key _)
  have hβ' : ∑ i, m i / 2⁻¹ + ∑ k, m' k / L' k ≤ ENNReal.ofReal β := by
    refine le_trans (le_of_eq ?_) hβ
    simp only [m, m', L', Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv, inv_inv, inv_one,
      mul_one]
    ring
  have hpm : ∀ j, Measurable (potDiff P₁ P₂ j) := fun j =>
    (Complex.measurable_ofReal.comp (hAm₁ j)).sub (Complex.measurable_ofReal.comp (hAm₂ j))
  refine habStep6Bound_of_good2 hT0 Z hZm m (fun _ => 2⁻¹) (fun _ => by norm_num)
    (fun _ => by norm_num) hmZ W hWm m' L' ?_ ?_ hmW _ hβ' ?_
  · intro k; fin_cases k <;> simp [L', hlam, hlamφ, hlam0, hlamq]
  · intro k; fin_cases k <;> simp [L']
  intro τ hτ r hr U hZ hW
  obtain ⟨hτ8, hJ1, hJ2, hK1, hK2, -⟩ := hav τ hτ
  have hnA : (τ, U) ∉ BadA := notMem_of_badZ_le (Bad := BadA) (hZ 0)
  have hn1 : (τ, U) ∉ BadQ1 := notMem_of_badZ_le (Bad := BadQ1) (hZ 1)
  have hn2 : (τ, U) ∉ BadQ2 := notMem_of_badZ_le (Bad := BadQ2) (hZ 2)
  have hnd1 : (τ, U) ∉ BadD1 := notMem_of_badZ_le (Bad := BadD1) (hZ 3)
  have hnd2 : (τ, U) ∉ BadD2 := notMem_of_badZ_le (Bad := BadD2) (hZ 4)
  have hW1 : ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gd j)
      (rotHabFrame U) ≤ ENNReal.ofReal lam0 := by
    have h := hW 0; simp only [W, hτ8, ite_true] at h; exact h
  have hW2 : ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₁ j)
      (rotHabFrame U) ≤ ENNReal.ofReal lam := by
    have h := hW 1; simp only [W, hτ8, ite_true] at h; exact h
  have hW3 : ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₂ j)
      (rotHabFrame U).neg ≤ ENNReal.ofReal lam := by
    have h := hW 2; simp only [W, hτ8, ite_true] at h; exact h
  have hW4 : qWphi P₁ P₂ ψ (100 * T) U ≤ ENNReal.ofReal lamφ := by
    have h := hW 3; simp only [W, hτ8, ite_true] at h; exact h
  have hW5 : ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gq j)
      (rotHabFrame U) ≤ ENNReal.ofReal lamq := by
    have h := hW 4; simp only [W, hτ8, ite_true] at h; exact h
  have hτc : ENNReal.ofReal (τ ^ (-avgRate t)) ≤ ENNReal.ofReal (T ^ (-avgRate t)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hT0 hτ.1 (by linarith))
  have hτq : ENNReal.ofReal (τ ^ (-cq)) ≤ ENNReal.ofReal (T ^ (-cq)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hT0 hτ.1 (by linarith))
  -- Step 0
  have h0 := habStepZeroSmall_mono
    (hlem0 hτ8 hJ1 hJ2 hK1 hK2 (magIntCoeff_aOnly hIP₁) (magIntCoeff_aOnly hIP₂) hfA hRd hfd0 hfg
      (rotHabFrame U))
    (sq_le_ofReal_sq (le_trans (by
      rw [← add_assoc]
      exact add_le_add (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hτc) le_rfl)) hW1)
      hε₀))
  have h0q := habStepZeroSmall_mono
    (hlem0 hτ8 hJ1 hJ2 hK1 hK2 (magIntCoeff_qOnly hIP₁) (magIntCoeff_qOnly hIP₂) hfAq hRdq hfdq hfgq
      (rotHabFrame U))
    (sq_le_ofReal_sq (le_trans (by
      rw [← add_assoc]
      exact add_le_add (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hτc) le_rfl)) hW5)
      hεq))
  -- the `j` term
  have hSj : slobNorm t (jDot U (potDiff P₁ P₂)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (slobNorm_jDot_le U hpm t)
  have hj := habStepZeroSmall_mono (hlemJ hτ8 hJ1 hJ2 hK1 hK2 hP₁ hP₂ U hSj (rotHabFrame U))
    (sq_le_ofReal_sq (le_trans (mul_le_mul' (mul_le_mul' le_rfl hτc)
      (slobNorm_jDot_le U hpm t)) hεj))
  -- the bilinear terms
  have hb₁ := habMagBilinSmall_mono
    (hlemB hτ8 hJ1 hJ2 hK1 hK2 hIP₁ hfA₁ hRc₁ hfc₁ hfcg₁ (rotHabFrame U))
    (sq_le_ofReal_sq (le_trans (by
      calc _ = 2 * ∑ j, CA' * slobNorm s (fun x => (P₁.A j x : ℂ)) +
              CQ' * ENNReal.ofReal (τ ^ (-avgRate t)) *
                (slobNorm t d0c₁ + ∑ j, slobNorm t (dgc₁ j)) +
              CZ * ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) +
            ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j) (gc₁ j)
              (rotHabFrame U) := by ring
        _ ≤ habDBr s t CA' CQ' CZ T P₁ d0c₁ dgc₁ + ENNReal.ofReal lam :=
          add_le_add (add_le_add (add_le_add le_rfl
            (mul_le_mul' (mul_le_mul' le_rfl hτc) le_rfl)) le_rfl) hW2
        _ ≤ _ := add_le_add (le_self_add) le_rfl) hε))
  have hb₂ := habMagBilinSmall_mono
    (hlemB hτ8 hJ1 hJ2 hK1 hK2 (magCoeff_negA hP₂).magIntCoeff hfA₂ hRc₂ hfc₂ hfcg₂
      (rotHabFrame U).neg)
    (sq_le_ofReal_sq (le_trans (by
      calc _ = 2 * ∑ j, CA' * slobNorm s (fun x => (P₂.negA.A j x : ℂ)) +
              CQ' * ENNReal.ofReal (τ ^ (-avgRate t)) *
                (slobNorm t d0c₂ + ∑ j, slobNorm t (dgc₂ j)) +
              CZ * ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) +
            ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ (J0f τ) (Kf τ) (habE j)
              (gc₂ j) (rotHabFrame U).neg := by ring
        _ ≤ habDBr s t CA' CQ' CZ T P₂.negA d0c₂ dgc₂ + ENNReal.ofReal lam :=
          add_le_add (add_le_add (add_le_add le_rfl
            (mul_le_mul' (mul_le_mul' le_rfl hτc) le_rfl)) le_rfl) hW3
        _ ≤ _ := add_le_add (le_add_self) le_rfl) hε))
  -- the `q` parts
  have hQ₁ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rq, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₁ a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ) := by
    intro a b hb hab w
    have h := hB1 τ hτ U hn1 a b hb hab w
    rw [← rotHabFrame_eq_map] at h
    refine h.trans (mul_le_mul' (mul_le_mul' (le_trans ?_ hSq) le_rfl) le_rfl)
    exact add_le_add (mul_le_mul' (mul_le_mul' le_rfl hτq) le_self_add) le_rfl
  have hQ₂ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rq, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₂.negA a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U).neg (1 / 2) w ^ (1 / 2 : ℝ) := by
    intro a b hb hab w
    have h := hB2 τ hτ U hn2 a b hb hab w
    rw [← rotHabFrame_neg_eq_map] at h
    refine h.trans (mul_le_mul' (mul_le_mul' (le_trans ?_ hSq) le_rfl) le_rfl)
    exact add_le_add (mul_le_mul' (mul_le_mul' le_rfl hτq) le_add_self) le_rfl
  have hQd₁ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rq, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sqd * ampNorm τ b * habX τ (rotHabFrame U).neg (1 / 2) w ^ (1 / 2 : ℝ) := by
    intro a b hb hab w
    have h := hD1 τ hτ U hnd1 a b hb hab w
    rw [← rotHabFrame_neg_eq_map] at h
    refine h.trans (mul_le_mul' (mul_le_mul' (le_trans ?_ hSqd) le_rfl) le_rfl)
    exact add_le_add (mul_le_mul' (mul_le_mul' le_rfl hτq) le_rfl) le_rfl
  have hQd₂ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rq, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ (qDiffC P₁ P₂) a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sqd * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ) := by
    intro a b hb hab w
    have h := hD2 τ hτ U hnd2 a b hb hab w
    rw [← rotHabFrame_eq_map] at h
    refine h.trans (mul_le_mul' (mul_le_mul' (le_trans ?_ hSqd) le_rfl) le_rfl)
    exact add_le_add (mul_le_mul' (mul_le_mul' le_rfl hτq) le_rfl) le_rfl
  -- A2's frame
  have hfr := hBA τ hτ U hnA r hr
  obtain ⟨a₁, a₂, hs1', hs2', hm1, hm2, hd1, hd2, hM1, hM2, h61, h62, hgs', hK', hamp, hX₁, hX₂⟩ :=
    habQFrame_of_A2_split hP₁ hP₂ hSA hSq0 hSqd0 hM hfr hQ₁ hQ₂ hQd₁ hQd₂
  have hτ1 : 1 ≤ τ := by linarith [hτ.1]
  have hGG : (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal ≤ G :=
    ENNReal.toReal_le_of_le_ofReal hG0 ((eLpNorm_jDot_le U _).trans hG)
  have hJ0 : 0 ≤ ∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB := integral_nonneg fun _ => norm_nonneg _
  have hIq := norm_integral_magPart_le_magHDat hA3₁ hA3₂ hDq hM hd1 hd2 h61 h62
  have hq := hJ hc₁ hc₂ hP₁ hP₂ hg0₁ hg₁ hg0₂ hg₂ τ hτ1 U r δ ε₀ εq (Sqd * M) (Sqd * M) εj ε ε _ M hδ hε₀0 hεq0 (by positivity)
    (by positivity) hεj0 hε0 hε0
    (Real.sqrt_nonneg _) hM hdat hCε hCε h0 h0q hj hb₁ hb₂ a₁ a₂ hs1' hs2' hX₁ hX₂ hm1 hm2 hd1 hd2 hM1 hM2 h61 h62
    hK' hamp
  have hH := holder_phase_le (P₁ := P₁) (P₂ := P₂) hr.1.le hgs' (qGsA2_eq_zero hψ0 _ U) hK'
    (hSφ U) hamp
  have hI4 : 0 ≤ ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * 1), ‖w‖⁻¹ :=
    integral_nonneg fun _ => by positivity
  have hAle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((∫ z, ‖qGsA2 P₁ P₂ ψ (100 * T) U z‖) *
      ∫ w in closedBall (0 : ℂ) (2 * 1 + 2 * 1), ‖w‖⁻¹)) ^ (2 / 3 : ℝ) *
      ENNReal.ofReal Sφ ^ (1 / 3 : ℝ) ≤ qA Lφ Sφ := by
    unfold qA
    gcongr
    exact hLφ U
  have hgc : HasCompactSupport (qGsA2 P₁ P₂ ψ (100 * T) U) :=
    UnboundedMagneticQPhaseAvg3D.hasCompactSupport_of_radius (qGsA2_eq_zero hψ0 _ U)
  have hPd := eLpNorm_pd_phase_le hgs' hgc U hW4
  have hr2 : ENNReal.ofReal (2 * Real.pi * r) ≤ ENNReal.ofReal (2 * Real.pi * ρ) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr.2 (by positivity))
  have hHol := hH.trans (show _ ≤ qEtaH P₁ P₂ K Sφ Lφ lamφ ρ by
    unfold qEtaH
    gcongr with j
    all_goals first | exact hAle | exact hPd j | exact hr2)
  have hTT : 1 ≤ T := by linarith
  have hReal := qBound_le_qEtaRs (S := Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2)) (X := Sqd * M) (εq := εq) hC hTT hτ hδ hε₀0 hεj0 (Real.sqrt_nonneg _) hM hK hJ0 (hJq U)
    ENNReal.toReal_nonneg hGG hIq
  have hfin := hq.trans ((add_le_add hHol (ENNReal.ofReal_le_ofReal hReal)).trans hη)
  rw [← ofReal_norm] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff hηn).1 hfin

end MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockSplit3D
