/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Statement freeze and axiom audit for UnboundedMagneticTauChoice3D. -/

variable {ι : Type*} [Fintype ι]
/-- `rotRho_exists_gt_le`, as stated. -/
example (Z : ι → Rot → ℝ≥0∞) (hZ : ∀ i, Measurable (Z i)) (L : ι → ℝ≥0∞)
    (hL0 : ∀ i, L i ≠ 0) (hLt : ∀ i, L i ≠ ⊤) :
    rotRho {U | ∃ i, L i < Z i U} ≤ ∑ i, (∫⁻ U, Z i U ∂rotRho) / L i := by
  apply rotRho_exists_gt_le <;> assumption

/-- `exists_tau_good`, as stated. -/
example {T : ℝ} (hT : 0 < T) (Z : ι → ℝ → Rot → ℝ≥0∞)
    (hZ : ∀ i, Measurable (Function.uncurry (Z i))) (m L : ι → ℝ≥0∞) (hL0 : ∀ i, L i ≠ 0)
    (hLt : ∀ i, L i ≠ ⊤)
    (hm : ∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i) :
    ∃ τ ∈ Icc T (2 * T), rotRho {U | ∃ i, L i < Z i τ U} ≤ ∑ i, m i / L i := by
  apply exists_tau_good <;> assumption

/-- `habStep2Bound_of_good`, as stated. -/
example {T : ℝ} (hT : 0 < T) (Z : ι → ℝ → Rot → ℝ≥0∞)
    (hZ : ∀ i, Measurable (Function.uncurry (Z i))) (m L : ι → ℝ≥0∞) (hL0 : ∀ i, L i ≠ 0)
    (hLt : ∀ i, L i ≠ ⊤)
    (hm : ∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i)
    (Hh : Fin 3 → R3 → ℂ) {ρ η β : ℝ} (hβ : ∑ i, m i / L i ≤ ENNReal.ofReal β)
    (hJ : ∀ τ ∈ Icc T (2 * T), ∀ r ∈ Ioc 0 ρ, ∀ U, (∀ i, Z i τ U ≤ L i) → ‖habJ Hh r U‖ ≤ η) :
    HabStep2Bound Hh ρ η β := by
  exact habStep2Bound_of_good hT Z hZ m L hL0 hLt hm Hh hβ hJ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D.rotRho_exists_gt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotRho_exists_gt_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D.exists_tau_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tau_good

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D.habStep2Bound_of_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habStep2Bound_of_good

