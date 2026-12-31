/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D

/-!
# Tests for `OuterShellLocalToGlobalLayerPeeling3D` (`NC-14`, `BR-3`)

Smoke tests, structural negative controls (each drops a load-bearing hypothesis and the headline
no longer applies), and axiom guards.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D

/-! ## Smoke tests -/

example : ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) z = 0 :=
  outer_shell_half_one_example_3D

/-- The indicator of `S_{1/2}` meets the oracle at every `r ∈ (1/2, 1]` and is not zero. -/
example :
    (∀ r ∈ Ioc (1 / 2 : ℝ) 1, IsLocalVanishingStep (innerSphereIndicator (1 / 2)) (1 / 2) 1 r) ∧
      ¬ ∀ z ∈ outerShell3D (1 / 2) 1, innerSphereIndicator (1 / 2) z = 0 :=
  oracle_at_inner_radius_needed_3D (by norm_num) (by norm_num)

/-- Continuous variant: the zero function on `outerShell3D (1/2) 1`, steps on `(1/2, 1]`. -/
example : ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) z = 0 :=
  outer_shell_vanishing_of_continuousOn_3D (by norm_num) (by norm_num) continuousOn_const
    fun _ _ _ x₀ _ => ⟨1, one_pos, fun _ _ => rfl⟩

/-! ## Structural negative controls -/

/-- Control 6: the continuous variant without continuity does not apply. -/
example {h : EuclideanSpace ℝ (Fin 3) → ℝ} {r₀ R : ℝ} (_h0 : 0 < r₀) (_hrR : r₀ < R)
    (_hloc : ∀ r ∈ Ioc r₀ R, IsLocalVanishingStep h r₀ R r) : True := by
  fail_if_success
    have := outer_shell_vanishing_of_continuousOn_3D (h := h) _h0 _hrR (by assumption) _hloc
  trivial

/-- Control 1: the oracle only on `(r₀, R]` (dropping `r₀`) does not feed the headline. -/
example {h : EuclideanSpace ℝ (Fin 3) → ℝ} {r₀ R : ℝ} (_hrR : r₀ ≤ R)
    (_hloc : ∀ r ∈ Ioc r₀ R, IsLocalVanishingStep h r₀ R r) : True := by
  fail_if_success
    have := outer_shell_vanishing_of_local_oracle_3D (h := h) _hrR _hloc
  trivial

/-- Control 2: the collar step needs vanishing outside `S_r`. -/
example {h : EuclideanSpace ℝ (Fin 3) → ℝ} {r₀ R r : ℝ}
    (_hloc : IsLocalVanishingStep h r₀ R r) : True := by
  fail_if_success
    have := collar_vanishing_of_local_oracle_3D (h := h) _hloc
      (fun z _ _ => (rfl : h z = h z))
  trivial

/-- Control 3: the collar step needs the oracle at `r` itself, not at a nearby radius. -/
example {h : EuclideanSpace ℝ (Fin 3) → ℝ} {r₀ R r : ℝ}
    (_hloc : IsLocalVanishingStep h r₀ R (r + 1))
    (_hout : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) : True := by
  fail_if_success
    have := collar_vanishing_of_local_oracle_3D (r := r) _hloc _hout
  trivial

/-- Control 4: the headline needs the oracle at EVERY radius of `[r₀, R]`, not only at `R`. -/
example {h : EuclideanSpace ℝ (Fin 3) → ℝ} {r₀ R : ℝ} (_hrR : r₀ ≤ R)
    (_hloc : IsLocalVanishingStep h r₀ R R) : True := by
  fail_if_success
    have := outer_shell_vanishing_of_local_oracle_3D (h := h) _hrR (fun _ _ => _hloc)
  trivial

/-- Control 5 (semantic): without the oracle at `r₀` the conclusion is false
(`oracle_at_inner_radius_needed_3D`), so the headline with `Ioc` in place of `Icc` is refuted. -/
example : ¬ ∀ (h : EuclideanSpace ℝ (Fin 3) → ℝ),
    (∀ r ∈ Ioc (1 / 2 : ℝ) 1, IsLocalVanishingStep h (1 / 2) 1 r) →
      ∀ z ∈ outerShell3D (1 / 2) 1, h z = 0 := fun H =>
  (oracle_at_inner_radius_needed_3D (by norm_num) (by norm_num)).2
    (H _ (oracle_at_inner_radius_needed_3D (by norm_num) (by norm_num)).1)

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D.dist_radialProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_radialProj

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D.radialProj_mem_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialProj_mem_sphere

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D.collar_vanishing_of_local_oracle_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collar_vanishing_of_local_oracle_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D.outer_shell_vanishing_of_local_oracle_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_vanishing_of_local_oracle_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D.oracle_at_inner_radius_needed_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oracle_at_inner_radius_needed_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D.outer_shell_half_one_example_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_half_one_example_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D.isLocalVanishingStep_inner_of_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isLocalVanishingStep_inner_of_continuousOn
/--
info: 'MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D.outer_shell_vanishing_of_continuousOn_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_vanishing_of_continuousOn_3D
