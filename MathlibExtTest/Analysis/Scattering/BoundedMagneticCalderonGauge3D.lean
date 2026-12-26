/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D`

Axiom audits, the frozen gauge factor, the frozen gauge-pot structure, the frozen gauge step and
the frozen bridge from equal curls, so that rungs M5c and M6 see any drift.
-/

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.norm_exp_sub_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_sub_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.tendsto_eLpNorm_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_eLpNorm_of_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.IsGaugePot.isGlobalH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsGaugePot.isGlobalH1

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.memLp_top_eψ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_top_eψ

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.pd_eψ_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_eψ_mul

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.isGlobalH1_eψ_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isGlobalH1_eψ_mul

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.integral_mul_H1_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_H1_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.magForm_eq_zero_of_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magForm_eq_zero_of_H1

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.exists_radius_of_isTestIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_radius_of_isTestIn

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.isMagSol_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMagSol_gauge

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.exteriorMagDataSubset_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exteriorMagDataSubset_gauge

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D.exteriorMagDataSubset_common_of_curl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exteriorMagDataSubset_common_of_curl

/-- Frozen: the gauge factor `e^{-iψ}`. -/
example (ψ : R3 → ℂ) (x : R3) : eψ ψ x = Complex.exp (-Complex.I * ψ x) := rfl

/-- Frozen: the gauge-potential data (with `IsTest` unfolded in the gradient field). -/
example {R B : ℝ} {ψ : R3 → ℂ} {W : Fin 3 → R3 → ℂ} :
    IsGaugePot R B ψ W ↔ (StronglyMeasurable ψ ∧ (∀ x, ‖ψ x‖ ≤ B) ∧
      (∀ x, R < ‖x‖ → ψ x = 0) ∧ (∀ j, StronglyMeasurable (W j)) ∧
      (∀ j x, ‖W j x‖ ≤ B) ∧ (∀ j x, x ∉ closedBall (0 : R3) R → W j x = 0) ∧
      ∀ φ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ → ∀ k : Fin 3,
        ∫ x, ψ x * fderiv ℝ φ x (EuclideanSpace.single k 1) = -∫ x, W k x * φ x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Frozen: the gauge step for solutions, `(D + A₂) u = 0 ⇒ (D + A₁)(e^{-iψ} u) = 0`. -/
example {R R' B : ℝ} {ψ : R3 → ℂ} {W : Fin 3 → R3 → ℂ} (h : IsGaugePot R B ψ W)
    {A₁ A₂ : Fin 3 → R3 → ℂ} (hA₂ : ∀ j, MemLp (A₂ j) ⊤ volume)
    (hW : ∀ j x, W j x = A₁ j x - A₂ j x) {q : R3 → ℂ} (hq : MemLp q ⊤ volume) {u : R3 → ℂ}
    (hu : IsMagSol R' A₂ q u) :
    IsMagSol R' A₁ q (fun x ↦ Complex.exp (-Complex.I * ψ x) * u x) :=
  isMagSol_gauge h hA₂ hW hq hu

/-- Frozen headline: equal curls move the data inclusion onto the common potential `A₁`. -/
example {R R' a : ℝ} (hR : 0 ≤ R) {A₁ A₂ : Fin 3 → R3 → ℂ}
    (hm₁ : ∀ j, StronglyMeasurable (A₁ j)) (hm₂ : ∀ j, StronglyMeasurable (A₂ j))
    (hb₁ : ∀ j x, ‖A₁ j x‖ ≤ a) (hb₂ : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hs₁ : ∀ j x, x ∉ closedBall (0 : R3) R → A₁ j x = 0)
    (hs₂ : ∀ j x, x ∉ closedBall (0 : R3) R → A₂ j x = 0)
    (hcurl : CurlEqDistr A₁ A₂) {q₁ q₂ : R3 → ℂ} (hq₂ : MemLp q₂ ⊤ volume)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) :
    ExteriorMagDataSubset R R' A₁ q₁ A₁ q₂ :=
  exteriorMagDataSubset_common_of_curl hR hm₁ hm₂ hb₁ hb₂ hs₁ hs₂ hcurl hq₂ hdata
