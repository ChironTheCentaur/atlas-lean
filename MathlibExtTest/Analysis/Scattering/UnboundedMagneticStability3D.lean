/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D`

Axiom guards for every proved result, and `rfl` twins freezing every definition the statement
`UnboundedMagStabThmA` and Step 0 depend on. Later rungs must prove exactly this statement.
-/

open MeasureTheory Metric
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.norm_stepZero_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_stepZero_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.integrable_magIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_magIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.isH10B_of_isTestIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isH10B_of_isTestIn

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.magDataErrLe_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magDataErrLe_refl

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.magIntegrand_sub_pot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magIntegrand_sub_pot

/-! ## Frozen statement (Theorem A) -/

example : UnboundedMagStabThmA =
    ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ t M : ℝ, 0 < t → t < 1 → 1 ≤ M → ∃ C δ₀ θ₁ θ₂ : ℝ,
      0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
      ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → MagDataErrLe P₁ P₂ δ →
        curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₁)) ∧
          qHm1Sq (fun x => P₁.g0 x - P₂.g0 x) (fun j x => P₁.g j x - P₂.g j x) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₂)) := rfl

/-! ## Frozen definitions -/

/-- `A` is real: the field has type `Fin 3 → R3 → ℝ`. -/
example (P : MagPot) : (P.A : Fin 3 → R3 → ℝ) = P.A := rfl
example (A : Fin 3 → R3 → ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) :
    (MagPot.mk A g0 g).A = A ∧ (MagPot.mk A g0 g).g0 = g0 ∧ (MagPot.mk A g0 g).g = g :=
  ⟨rfl, rfl, rfl⟩

example (P : MagPot) : P.negA = ⟨fun j x => -P.A j x, P.g0, P.g⟩ := rfl

example : μB = volume.restrict (ball (0 : R3) 1) := rfl

example (P : MagPot) (φ : R3 → ℂ) :
    qDist P φ = (∫ x, P.g0 x * φ x) - ∑ j, ∫ x, P.g j x * pd j φ x := rfl

example (s : ℝ) (f : R3 → ℂ) : slobNorm s f =
    eLpNorm f 3 volume +
      (∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ) := rfl

example (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) :
    IsH1B u G = (HasWeakGradIn 1 u G ∧ MemLp u 6 μB) := rfl

example (w : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : IsH10B w G =
    (MemLp w 2 volume ∧ MemLp w 6 volume ∧ (∀ j, MemLp (G j) 2 volume) ∧
      (∀ φ, IsTest φ → ∀ j, ∫ x, w x * pd j φ x = -∫ x, G j x * φ x) ∧
      ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → w x = 0) := rfl

example (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ)
    (x : R3) : magIntegrand P u G w Gw x =
    (∑ j, (G j x + Complex.I * (P.A j x : ℂ) * u x) *
        (Gw j x - Complex.I * (P.A j x : ℂ) * w x)) +
      P.g0 x * u x * w x - ∑ j, P.g j x * (G j x * w x + u x * Gw j x) := rfl

example (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) :
    magForm P u G w Gw = ∫ x, magIntegrand P u G w Gw x ∂μB := rfl

example (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) :
    IsMagSolB P u G = (IsH1B u G ∧ ∀ w Gw, IsH10B w Gw → magForm P u G w Gw = 0) := rfl

example (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : h1NormB u G =
    Real.sqrt ((eLpNorm u 2 μB).toReal ^ 2 + ∑ j, (eLpNorm (G j) 2 μB).toReal ^ 2) := rfl

example (u₁ : R3 → ℂ) (G₁ : Fin 3 → R3 → ℂ) (v₂ : R3 → ℂ) (G₂ : Fin 3 → R3 → ℂ) :
    SameTraceB u₁ G₁ v₂ G₂ = ∃ w Gw, IsH10B w Gw ∧ (∀ᵐ x ∂μB, w x = u₁ x - v₂ x) ∧
      ∀ j, ∀ᵐ x ∂μB, Gw j x = G₁ j x - G₂ j x := rfl

example (P₁ P₂ : MagPot) (δ : ℝ) : MagDataErrLe P₁ P₂ δ =
    ∀ u₁ G₁, IsMagSolB P₁ u₁ G₁ → ∃ v₂ G₂, IsMagSolB P₂ v₂ G₂ ∧ SameTraceB u₁ G₁ v₂ G₂ ∧
      ∀ w Gw, IsH1B w Gw →
        ‖magForm P₁ u₁ G₁ w Gw - magForm P₂ v₂ G₂ w Gw‖ ≤
          δ * h1NormB u₁ G₁ * h1NormB w Gw := rfl

example (ε₀ s t M : ℝ) (P : MagPot) : HabMagClass ε₀ s t M P =
    ((∀ j, MemLp (P.A j) 3 volume) ∧
    (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (1 / 2) → P.A j x = 0) ∧
    ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
    MemLp P.g0 3 volume ∧ (∀ j, MemLp (P.g j) 3 volume) ∧
    (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g0 x = 0) ∧
    (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g j x = 0) ∧
    slobNorm t P.g0 + ∑ j, slobNorm t (P.g j) ≤ ENNReal.ofReal M ∧
    (∀ φ, IsTest φ → Disjoint (tsupport φ) (closedBall (0 : R3) (1 / 2)) → qDist P φ = 0) ∧
    ∀ u Gu, IsH10B u Gu → IsMagSolB P u Gu → u =ᵐ[volume] 0) := rfl

/-- `‖curl H‖²_{Ḣ^{-1}}`: the `1/|k|²` weight is the `Ḣ^{-1}` part. -/
example (H : Fin 3 → R3 → ℝ) : curlHm1Sq H =
    ∫⁻ k, (‖(k 1 : ℂ) * 𝓕 (fun x => (H 2 x : ℂ)) k - (k 2 : ℂ) * 𝓕 (fun x => (H 1 x : ℂ)) k‖ₑ ^ 2 +
        ‖(k 2 : ℂ) * 𝓕 (fun x => (H 0 x : ℂ)) k - (k 0 : ℂ) * 𝓕 (fun x => (H 2 x : ℂ)) k‖ₑ ^ 2 +
        ‖(k 0 : ℂ) * 𝓕 (fun x => (H 1 x : ℂ)) k - (k 1 : ℂ) * 𝓕 (fun x => (H 0 x : ℂ)) k‖ₑ ^ 2) /
      ‖k‖ₑ ^ 2 := rfl

example (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : qHm1Sq g0 g =
    ∫⁻ k, ‖𝓕 g0 k + ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * 𝓕 (g j) k‖ₑ ^ 2 /
      ENNReal.ofReal (1 + 4 * Real.pi ^ 2 * ‖k‖ ^ 2) := rfl

example (P₁ P₂ : MagPot) (u₁ : R3 → ℂ) (G₁ : Fin 3 → R3 → ℂ) (u₂ : R3 → ℂ)
    (G₂ : Fin 3 → R3 → ℂ) (x : R3) : stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x =
    (∑ j, Complex.I * ((P₁.A j x : ℂ) - P₂.A j x) * (u₁ x * G₂ j x - u₂ x * G₁ j x)) +
      (∑ j, ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) * u₁ x * u₂ x) +
      (P₁.g0 x - P₂.g0 x) * u₁ x * u₂ x -
      ∑ j, (P₁.g j x - P₂.g j x) * (G₁ j x * u₂ x + u₁ x * G₂ j x) := rfl

/-! ## Frozen Step 0 signature -/

example : ∀ {P₁ P₂ : MagPot} {δ : ℝ},
    (∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB) → (∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB) →
    MemLp P₁.g0 3 μB → (∀ j, MemLp (P₁.g j) 3 μB) →
    MemLp P₂.g0 3 μB → (∀ j, MemLp (P₂.g j) 3 μB) →
    MagDataErrLe P₁ P₂ δ → ∀ {u₁ u₂ : R3 → ℂ} {G₁ G₂ : Fin 3 → R3 → ℂ},
    IsMagSolB P₁ u₁ G₁ → IsMagSolB P₂.negA u₂ G₂ →
    ‖∫ x, stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x ∂μB‖ ≤ δ * h1NormB u₁ G₁ * h1NormB u₂ G₂ :=
  @norm_stepZero_le
