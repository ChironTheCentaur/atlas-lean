/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D`

Axiom audits of the delivered results, frozen (`rfl`) copies of the definitions, and the frozen
statements of `m3/INTERFACE_PHASE.md`, so that the CGO assembly sees any drift.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Convolution
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract (IsCRZeta)
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.contDiff_mollR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_mollR

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.mollR_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mollR_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.hasCompactSupport_mollR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_mollR

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.norm_mollR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mollR_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.exists_norm_pd_mollR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_norm_pd_mollR_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.tendsto_eLpNorm_mollR_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_eLpNorm_mollR_sub

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.memLp_two_of_isBddMagPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_of_isBddMagPot

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.integral_dbar_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_dbar_div

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.contDiff_cauchyPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cauchyPhase

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.pd_cauchyPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_cauchyPhase

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.dbar_cauchyPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dbar_cauchyPhase

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.exists_norm_cauchyPhase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_norm_cauchyPhase_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.isUnitCR_kuUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnitCR_kuUnit

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.kuPhase_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuPhase_spec

/-! ### Frozen definitions -/

example (ε : ℝ) (f : R3 → ℂ) :
    mollR ε f = f ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] mollK ε := rfl
example (ε : ℝ) (x : R3) : mollK ε x = ((bumpR ε).normed volume x : ℂ) := rfl
example {ε : ℝ} (h : 0 < ε) : (bumpR ε).rIn = ε / 2 ∧ (bumpR ε).rOut = ε :=
  ⟨bumpR_rIn h, bumpR_rOut h⟩
example (ζ0 : Fin 3 → ℂ) : IsUnitCR ζ0 =
    (∑ j, (ζ0 j).re ^ 2 = 1 ∧ ∑ j, (ζ0 j).im ^ 2 = 1 ∧ ∑ j, (ζ0 j).re * (ζ0 j).im = 0) := rfl
example (ζ0 : Fin 3 → ℂ) (w : ℂ) :
    planeMap ζ0 w = w.re • reVec ζ0 + w.im • imVec ζ0 := planeMap_apply ζ0 w
example (ζ0 : Fin 3 → ℂ) (j : Fin 3) : reVec ζ0 j = (ζ0 j).re ∧ imVec ζ0 j = (ζ0 j).im :=
  ⟨rfl, rfl⟩
example (ζ0 : Fin 3 → ℂ) (g : R3 → ℂ) (x : R3) :
    cauchyPhase ζ0 g x = (2 * Real.pi)⁻¹ * ∫ w : ℂ, g (x - planeMap ζ0 w) / w := rfl
example (ζ : Fin 3 → ℂ) (s : ℝ) : kuUnit ζ s = fun j => ζ j / s := rfl
example (ζ : Fin 3 → ℂ) (s ε : ℝ) (A : Fin 3 → R3 → ℂ) : kuPhase ζ s ε A =
    cauchyPhase (kuUnit ζ s) fun x => -Complex.I * ∑ j, kuUnit ζ s j * mollR ε (A j) x := rfl

/-! ### Frozen statements (INTERFACE_PHASE.md) -/

example : ∀ (ε : ℝ) {f : R3 → ℂ}, LocallyIntegrable f volume →
    ContDiff ℝ (⊤ : ℕ∞) (mollR ε f) := @contDiff_mollR
example : ∀ {ε R : ℝ}, 0 < ε → ∀ {f : R3 → ℂ},
    (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0) → ∀ {x : R3}, R + ε < ‖x‖ →
    mollR ε f x = 0 := @mollR_eq_zero
example : ∀ {ε R : ℝ}, 0 < ε → ∀ {f : R3 → ℂ},
    (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0) → HasCompactSupport (mollR ε f) :=
  @hasCompactSupport_mollR
example : ∀ (ε : ℝ) {f : R3 → ℂ} {a : ℝ}, LocallyIntegrable f volume →
    (∀ x, ‖f x‖ ≤ a) → ∀ x : R3, ‖mollR ε f x‖ ≤ a := @norm_mollR_le
example : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ (f : R3 → ℂ) (a : ℝ), LocallyIntegrable f volume →
      (∀ x, ‖f x‖ ≤ a) → ∀ (x : R3) (j k : Fin 3),
        ‖pd j (mollR ε f) x‖ ≤ C * ε⁻¹ * a ∧ ‖pd j (pd k (mollR ε f)) x‖ ≤ C * ε⁻¹ ^ 2 * a :=
  exists_norm_pd_mollR_le
example : ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ → ∀ {f : R3 → ℂ}, MemLp f p volume →
    Tendsto (fun ε => eLpNorm (mollR ε f - f) p volume) (𝓝[>] 0) (𝓝 0) :=
  @tendsto_eLpNorm_mollR_sub
example : ∀ {R : ℝ} {f : R3 → ℂ}, IsBddMagPot R f → MemLp f 2 volume :=
  @memLp_two_of_isBddMagPot
example : ∀ {ζ0 : Fin 3 → ℂ}, IsUnitCR ζ0 → ∀ {g : R3 → ℂ}, ContDiff ℝ (⊤ : ℕ∞) g →
    HasCompactSupport g → ContDiff ℝ (⊤ : ℕ∞) (cauchyPhase ζ0 g) := @contDiff_cauchyPhase
example : ∀ {ζ0 : Fin 3 → ℂ}, IsUnitCR ζ0 → ∀ {g : R3 → ℂ}, ContDiff ℝ (⊤ : ℕ∞) g →
    HasCompactSupport g → ∀ j : Fin 3, pd j (cauchyPhase ζ0 g) = cauchyPhase ζ0 (pd j g) :=
  @pd_cauchyPhase
example : ∀ {ζ0 : Fin 3 → ℂ}, IsUnitCR ζ0 → ∀ {g : R3 → ℂ}, ContDiff ℝ (⊤ : ℕ∞) g →
    HasCompactSupport g → ∀ x : R3, ∑ j, ζ0 j * pd j (cauchyPhase ζ0 g) x = g x :=
  @dbar_cauchyPhase
example : ∀ ρ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ0 : Fin 3 → ℂ, IsUnitCR ζ0 → ∀ (g : R3 → ℂ) (M : ℝ),
      Continuous g → (∀ x, ρ < ‖x‖ → g x = 0) → (∀ x, ‖g x‖ ≤ M) →
      ∀ x, ‖cauchyPhase ζ0 g x‖ ≤ C * M := exists_norm_cauchyPhase_le
example : ∀ {ζ : Fin 3 → ℂ} {s : ℝ}, IsCRZeta ζ s → IsUnitCR (kuUnit ζ s) := @isUnitCR_kuUnit
example : ∀ R : ℝ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : Fin 3 → ℂ) (s ε a : ℝ) (A : Fin 3 → R3 → ℂ),
      IsCRZeta ζ s → 0 < ε → ε ≤ 1 → (∀ j, LocallyIntegrable (A j) volume) →
      (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → A j x = 0) → (∀ j x, ‖A j x‖ ≤ a) →
      ContDiff ℝ (⊤ : ℕ∞) (kuPhase ζ s ε A) ∧
      (∀ x, ∑ j, ζ j * pd j (kuPhase ζ s ε A) x + Complex.I * ∑ j, ζ j * mollR ε (A j) x = 0) ∧
      (∀ x, ‖kuPhase ζ s ε A x‖ ≤ C * a) ∧
      (∀ x j, ‖pd j (kuPhase ζ s ε A) x‖ ≤ C * ε⁻¹ * a) ∧
      (∀ x j k, ‖pd j (pd k (kuPhase ζ s ε A)) x‖ ≤ C * ε⁻¹ ^ 2 * a) := kuPhase_spec

/-- The Cauchy–Pompeiu formula with its constant: `∫ (∂₁h + i∂₂h)/w = -2π h(0)`. -/
example : ∀ {h : ℂ → ℂ}, ContDiff ℝ 1 h → HasCompactSupport h →
    ∫ w : ℂ, w⁻¹ * (fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) =
      -(2 * Real.pi) * h 0 := @integral_dbar_div
