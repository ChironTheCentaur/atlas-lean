/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticCurlSmallLe3D

/-!
# A3 close: Theorem A's named inputs from the two halves and A2's exports

Statement file ms9/r6b/A3_CLOSE_STATEMENT.lean (XuSX, frozen 12-26). `habThmAInputs_of_halves` proves
`HabThmAInputs` from

* the curl half `curlPairInput_of_rate_a2_le` (proved, `UnboundedMagneticCurlSmallLe3D`), used at the class level
  `ε₀ = min εA εq εc` with A2's curl input pushed down to that level (`habA2RateIn_mono`);
* the q half, taken as the hypothesis `hq` in exactly the shape of the frozen `qPairInput_of_rate` (statement (1) of
  the freeze file, XuSX's), with the radius-`4/5` A2 input abstracted as a predicate `AR s t εA M`, because its
  definition `HabA2RateInR` is not on this base yet;
* A2's exports `hA2`, for every `s`, at one level `εA`.

Both halves are taken at `κ = 1/8`, `T₀ = max T₀_curl T₀_q`. With `AR := HabA2RateInR (4/5)` and
`hq := qPairInput_of_rate` this is statement (2) of the freeze file, `habThmAInputs_of_a2`; then
`thmA_of_inputs` gives `UnboundedMagStabThmA` (`unboundedMagStabThmA_of_halves`). **Theorem A is proved only once
`qPairInput_of_rate` and A2's exports are theorems**; until then they are hypotheses here, not axioms.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA3Close3D

open MeasureTheory Metric Set
open scoped ENNReal FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCurlSmallLe3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The shape of the frozen q half `qPairInput_of_rate` (statement (1) of ms9/r6b/A3_CLOSE_STATEMENT.lean) at one
`s`, with A2's radius-`4/5` input written as a predicate `AR s t εA M`. -/
def QHalf (θ : 𝓢(R3, ℂ)) (ψ : R3 → ℂ) (AR : ℝ → ℝ → ℝ → ℝ → Prop) (s : ℝ) : Prop :=
  ∀ εA : ℝ, 0 < εA → (∀ t M : ℝ, 0 < t → t < 1 → HabA2RateIn s t εA M θ ψ) →
    (∀ t M : ℝ, 0 < t → t < 1 → AR s t εA M) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t M : ℝ, 0 < t → t < 1 → 0 ≤ M → ∀ κ : ℝ, 0 < κ →
      ∃ γ₂ bq c s₂ C3 Bq T₀ : ℝ, 0 < γ₂ ∧ γ₂ ≤ 1 ∧ 0 < bq ∧ 3 * bq < c ∧ 0 < s₂ ∧
        0 ≤ C3 ∧ 0 ≤ Bq ∧ 1 ≤ T₀ ∧
        ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-(T₀ / κ)) → MagDataErrLe P₁ P₂ δ →
          QPairInput bq c s₂ C3 Bq P₁ P₂ ((κ * Real.log (1 / δ)) ^ γ₂)

theorem exp_le_of_le_max {T T' : ℝ} (hT : T ≤ T') :
    Real.exp (-(T' / (1 / 8))) ≤ Real.exp (-(T / (1 / 8))) :=
  Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hT (by norm_num)))

/-- **A3 close**: `HabThmAInputs` from the q half (hypothesis), the proved curl half and A2's exports. -/
theorem habThmAInputs_of_halves
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
    (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0) (hψb : ∀ x, ‖ψ x‖ ≤ 1)
    (AR : ℝ → ℝ → ℝ → ℝ → Prop)
    (hq : ∀ s : ℝ, 1 / 3 < s → s < 1 → QHalf θ ψ AR s)
    (hA2 : ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ εA : ℝ, 0 < εA ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t εA M θ ψ ∧ AR s t εA M) :
    HabThmAInputs := by
  intro s hs hs1
  obtain ⟨εA, hεA, hA⟩ := hA2 s hs hs1
  obtain ⟨εq, hεq, hQ⟩ := hq s hs hs1 εA hεA (fun t M ht ht1 => (hA t M ht ht1).1)
    (fun t M ht ht1 => (hA t M ht ht1).2)
  obtain ⟨εc, hεc, hC⟩ := curlPairInput_of_rate_a2_le hs hs1 hθ hθs hψ1 hψ0 hψb
  set ε₀ := min εA (min εq εc) with hε₀
  have hε₀A : ε₀ ≤ εA := min_le_left _ _
  have hε₀q : ε₀ ≤ εq := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀c : ε₀ ≤ εc := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₀, lt_min hεA (lt_min hεq hεc), fun t M ht ht1 hM => ?_⟩
  obtain ⟨γ₁, N0, N1, c1, s₁, C1, C2, K, B, Tc, hγ₁, hγ₁1, hN0, hN1, hc1, hs₁, hC1, hC2, hK, hB,
    hTc, hCurl⟩ := hC ε₀ hε₀c t M ht ht1 (habA2RateIn_mono (hA t M ht ht1).1 hε₀A)
  obtain ⟨γ₂, bq, c, s₂, C3, Bq, Tq, hγ₂, hγ₂1, hbq, hbc, hs₂, hC3, hBq, hTq, hQP⟩ :=
    hQ t M ht ht1 (by linarith) (1 / 8) (by norm_num)
  refine ⟨1 / 8, γ₁, γ₂, N0, N1, c1, s₁, C1, C2, K, B, bq, c, s₂, C3, Bq, max Tc Tq,
    by norm_num, by norm_num, hγ₁, hγ₁1, hγ₂, hγ₂1, hN0, hN1, hc1, hs₁, hC1, hC2, hK, hB, hbq, hbc,
    hs₂, hC3, hBq, le_max_of_le_left hTc, ?_⟩
  intro P₁ P₂ h₁ h₂ δ hδ hδT hE
  exact ⟨hCurl P₁ P₂ h₁ h₂ δ hδ (hδT.trans (exp_le_of_le_max (le_max_left _ _))) hE,
    hQP P₁ P₂ (habMagClass_mono h₁ hε₀q le_rfl) (habMagClass_mono h₂ hε₀q le_rfl) δ hδ
      (hδT.trans (exp_le_of_le_max (le_max_right _ _))) hE⟩

/-- **Theorem A from the q half and A2's exports** (both hypotheses until they are proved). -/
theorem unboundedMagStabThmA_of_halves
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0)
    {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
    (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0) (hψb : ∀ x, ‖ψ x‖ ≤ 1)
    (AR : ℝ → ℝ → ℝ → ℝ → Prop)
    (hq : ∀ s : ℝ, 1 / 3 < s → s < 1 → QHalf θ ψ AR s)
    (hA2 : ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ εA : ℝ, 0 < εA ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t εA M θ ψ ∧ AR s t εA M) :
    UnboundedMagStabThmA :=
  thmA_of_inputs (habThmAInputs_of_halves hθ hθs hψ1 hψ0 hψb AR hq hA2)

end MathlibExt.Analysis.Scattering.UnboundedMagneticA3Close3D
