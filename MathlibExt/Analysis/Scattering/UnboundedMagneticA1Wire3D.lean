/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D

/-!
# From good frames to `HabStep2Bound` (Theorem A, A1 wiring, layer 1)

For a block `τ ∈ [T, 2T]`, finitely many averaged quantities `Zᵢ` and thresholds `Lᵢ` (the good-
frame conditions), if on every good frame the four smallness conditions and the two localized source
bounds hold with sizes `≤ ε₀, εj, ε, S`, the amplitudes have norms `≤ M`, and the amplitude Step 0
integral and the smoothing error are `≤ I, E`, then `HabStep2Bound` holds with an explicit `η`,
uniform in `τ ∈ [T, 2T]`, and `β = Σ mᵢ / Lᵢ`. No named input: the good-frame conditions are
hypotheses here and are produced by the next layer.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D

open MeasureTheory Filter Metric Set
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D

/-- What one good frame supplies at `(τ, U, r)`: the four smallness conditions, two amplitudes with
their localized source bounds and norms, and the phase data of `norm_habJ_le_frame`. -/
def HabGoodFrame {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    (θ : 𝓢(R3, ℂ)) (τ : ℝ) (U : Rot) (r ε₀ εj ε S M K I E : ℝ) : Prop :=
  HabStepZeroSmall τ (rotHabFrame U) P₁ P₂ (ENNReal.ofReal (ε₀ ^ 2)) ∧
  HabStepZeroSmall τ (rotHabFrame U) (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (εj ^ 2)) ∧
  HabMagBilinSmall τ (rotHabFrame U) P₁ (ENNReal.ofReal (ε ^ 2)) ∧
  HabMagBilinSmall τ (rotHabFrame U).neg P₂.negA (ENNReal.ofReal (ε ^ 2)) ∧
  ∃ (a₁ a₂ : 𝓢(R3, ℂ)) (gs : R3 → ℂ),
    HabMagSrcSmallLoc τ (rotHabFrame U) hP₁.magIntCoeff a₁ θ (ENNReal.ofReal (S ^ 2)) ∧
    HabMagSrcSmallLoc τ (rotHabFrame U).neg (magCoeff_negA hP₂).magIntCoeff a₂ θ
      (ENNReal.ofReal (S ^ 2)) ∧
    (eLpNorm a₁ 2 μB).toReal ≤ M ∧ (eLpNorm a₂ 2 μB).toReal ≤ M ∧
    (∀ j, (eLpNorm (fun x => pd j a₁ x) 2 μB).toReal ≤ M) ∧
    (∀ j, (eLpNorm (fun x => pd j a₂ x) 2 μB).toReal ≤ M) ∧
    (ampM a₁).toReal ≤ M ^ 2 ∧ (ampM a₂).toReal ≤ M ^ 2 ∧
    (eLpNorm (⇑a₁) 6 μB).toReal ≤ M ∧ (eLpNorm (⇑a₂) 6 μB).toReal ≤ M ∧
    ContDiff ℝ (⊤ : ℕ∞) gs ∧ HasCompactSupport gs ∧
    (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x)‖ ≤ K) ∧
    (∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x =
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) ∧
    ‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ ≤ I ∧
    ∫ x, ‖jDot U (potDiff P₁ P₂) x - gs x‖ ≤ E

/-- The `η` of the block `[T, 2T]`. -/
def habEta (C T δ ε₀ εj S M K I E G : ℝ) : ℝ :=
  (δ * (Real.exp (2 * T) * ((1 + 12 * T) * (M + C * (2 * (C * S))) +
      3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))))) ^ 2 +
    (I + C * ε₀ * (2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) + (2 * (C * S)) ^ 2))) /
      (2 * T) +
  G * (2 * M * (C / Real.sqrt T * (2 * (C * S)))) + C * εj * (2 * (C * S)) ^ 2 + (K + 1) * E

/-- The bound of `exists_habJ_le_small` at `τ ∈ [T, 2T]` is at most `habEta` of the block. -/
theorem habJ_bound_le_habEta {C T τ δ ε₀ εj S M K I E G G' : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hτ : τ ∈ Icc T (2 * T)) (hδ : 0 ≤ δ) (hε₀ : 0 ≤ ε₀) (hS : 0 ≤ S)
    (hM : 0 ≤ M) (hK : 0 ≤ K + 1) (hI : 0 ≤ I) (hG' : 0 ≤ G') (hGG : G' ≤ G)
    {I' E' : ℝ} (hI' : I' ≤ I) (hEE : E' ≤ E) :
    (δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
            3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 +
        (I' + C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) +
            (2 * (C * S)) ^ 2))) / (2 * τ) +
      G' * (2 * M * (C / Real.sqrt τ * (2 * (C * S)))) +
      C * εj * (2 * (C * S)) ^ 2 + (K + 1) * E' ≤ habEta C T δ ε₀ εj S M K I E G := by
  obtain ⟨hτ1, hτ2⟩ := hτ
  have hτ0 : 0 < τ := by linarith
  have hT0 : 0 < T := by linarith
  have hsq1 : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.2 (by linarith)
  have hdiv : C / Real.sqrt τ ≤ C := div_le_self hC hsq1
  have hA : 0 ≤ 2 * (C * S) := by positivity
  have hsqτ : Real.sqrt τ ≤ Real.sqrt (2 * T) := Real.sqrt_le_sqrt (by linarith)
  have h1 : δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
        3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 ≤
      δ * (Real.exp (2 * T) * ((1 + 12 * T) * (M + C * (2 * (C * S))) +
        3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))))) ^ 2 := by
    gcongr δ * (Real.exp ?_ * (?_ * (M + ?_ * _) + 3 * (M + C * ?_ * _))) ^ 2
    linarith
  have h2 : I' + C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) +
        (2 * (C * S)) ^ 2) ≤ I + C * ε₀ * (2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) +
        (2 * (C * S)) ^ 2) := by
    gcongr ?_ + C * ε₀ * (2 * Real.sqrt (?_ * M ^ 2) * _ + _)
    linarith
  have hY : 0 ≤ δ * (Real.exp (2 * T) * ((1 + 12 * T) * (M + C * (2 * (C * S))) +
        3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))))) ^ 2 +
      (I + C * ε₀ * (2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) +
        (2 * (C * S)) ^ 2)) := by
    positivity
  have h3 : (δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
        3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 +
      (I' + C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) +
        (2 * (C * S)) ^ 2))) / (2 * τ) ≤
      (δ * (Real.exp (2 * T) * ((1 + 12 * T) * (M + C * (2 * (C * S))) +
        3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))))) ^ 2 +
      (I + C * ε₀ * (2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) +
        (2 * (C * S)) ^ 2))) / (2 * T) := by
    calc _ ≤ (δ * (Real.exp (2 * T) * ((1 + 12 * T) * (M + C * (2 * (C * S))) +
        3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))))) ^ 2 +
      (I + C * ε₀ * (2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) +
        (2 * (C * S)) ^ 2))) / (2 * τ) := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left hY (by positivity) (by linarith)
  have h4 : G' * (2 * M * (C / Real.sqrt τ * (2 * (C * S)))) ≤
      G * (2 * M * (C / Real.sqrt T * (2 * (C * S)))) := by
    have : 0 ≤ 2 * M * (C / Real.sqrt τ * (2 * (C * S))) := by positivity
    have hdT : C / Real.sqrt τ ≤ C / Real.sqrt T :=
      div_le_div_of_nonneg_left hC (Real.sqrt_pos.2 hT0) (Real.sqrt_le_sqrt hτ1)
    calc _ ≤ G' * (2 * M * (C / Real.sqrt T * (2 * (C * S)))) := by gcongr
      _ ≤ _ := by gcongr
  have h5 : (K + 1) * E' ≤ (K + 1) * E := mul_le_mul_of_nonneg_left hEE hK
  unfold habEta
  linarith

/-- **Layer 1 of the A1 wiring.** If on every good frame of the block `[T, 2T]` (all `Zᵢ ≤ Lᵢ`)
the frame data of `HabGoodFrame` hold with uniform sizes, then `HabStep2Bound` holds with
`η = habEta …` and `β ≥ Σ mᵢ / Lᵢ`. -/
theorem habStep2Bound_of_goodFrames {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {T : ℝ}, 1 ≤ T →
      ∀ (Z : ι → ℝ → Rot → ℝ≥0∞), (∀ i, Measurable (Function.uncurry (Z i))) →
      ∀ (m L : ι → ℝ≥0∞), (∀ i, L i ≠ 0) → (∀ i, L i ≠ ⊤) →
      (∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i) →
      ∀ {ρ β δ ε₀ εj ε S M K I E G : ℝ}, 0 ≤ δ → 0 ≤ ε₀ → 0 ≤ εj → 0 ≤ ε → 0 ≤ S → 0 ≤ M →
      0 ≤ K → 0 ≤ I → 0 ≤ G → MagDataErrLe P₁ P₂ δ → C * ε ≤ 1 / 2 →
      (∀ U, (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal ≤ G) →
      ∑ i, m i / L i ≤ ENNReal.ofReal β →
      (∀ τ ∈ Icc T (2 * T), ∀ r ∈ Ioc 0 ρ, ∀ U, (∀ i, Z i τ U ≤ L i) →
        HabGoodFrame hP₁ hP₂ θ τ U r ε₀ εj ε S M K I E) →
      HabStep2Bound (fun j => 𝓕 (potDiff P₁ P₂ j)) ρ (habEta C T δ ε₀ εj S M K I E G) β := by
  obtain ⟨C, hC, hJ⟩ := exists_habJ_le_small hP₁ hP₂ hR hg0₁ hg₁ hg0₂ hg₂ hθ hθs
  refine ⟨C, hC, fun {ι} _ {T} hT Z hZ m L hL0 hLt hm {ρ β δ ε₀ εj ε S M K I E G} hδ hε₀ hεj hε
    hS hM hK hI hG hdat hCε hjG hβ hgood => ?_⟩
  refine habStep2Bound_of_good (by linarith) Z hZ m L hL0 hLt hm _ hβ
    fun τ hτ r hr U hU => ?_
  obtain ⟨h0, hj, hb1, hb2, a₁, a₂, gs, hs1, hs2, hm1, hm2, hd1, hd2, hM1, hM2, h61, h62, hgs,
    hgc, hK', hamp, hIle, hEle⟩ := hgood τ hτ r hr U hU
  have hτ1 : 1 ≤ τ := hT.trans hτ.1
  refine (hJ τ hτ1 U r δ ε₀ εj ε ε S M hδ hε₀ hεj hε hε hS hM hdat hCε hCε h0 hj hb1 hb2 a₁ a₂
    hs1 hs2 hm1 hm2 hd1 hd2 hM1 hM2 h61 h62 hgs hgc hK' hamp).trans ?_
  exact habJ_bound_le_habEta hC hT hτ hδ hε₀ hS hM (by linarith) hI ENNReal.toReal_nonneg
    (hjG U) hIle hEle

end MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D
