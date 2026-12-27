/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D

/-! Tests: Helgason's support theorem for the planar Radon transform. -/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.IntegralGeometry.HelgasonSupport2D

open MathlibExt.Analysis.RadonTransformWanted.Analysis.RadonTransform
open MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D
open scoped ContDiff

/-- A function whose Radon transform vanishes on every line missing the square `[-1, 1]²`
(the unit ball of the sup norm) vanishes outside it. -/
example {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (h : ∀ p θ : ℝ, (∀ t : ℝ, line p θ t ∉ Metric.closedBall (0 : ℝ × ℝ) 1) → radon f (p, θ) = 0)
    (x : ℝ × ℝ) (hx : x ∉ Metric.closedBall (0 : ℝ × ℝ) 1) : f x = 0 :=
  helgason_support hf hfc (isCompact_closedBall 0 1) (convex_closedBall 0 1) h x hx

/-- The disc version, centred at `(1, 2)` with radius `3`. -/
example {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (h : ∀ p θ : ℝ, 3 < |p - (1 * Real.cos θ + 2 * Real.sin θ)| → radon f (p, θ) = 0)
    (x : ℝ × ℝ) (hx : 3 ^ 2 < nsq (x - (1, 2))) : f x = 0 :=
  helgason_disc hf hfc (1, 2) (by norm_num) h x hx


/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.helgason_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helgason_support

/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.helgason_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helgason_disc

/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.helgason_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helgason_origin

/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.radial_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_support

/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.radon_dz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radon_dz

/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.eq_zero_of_dz_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_dz_eq_zero

/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.eq_zero_of_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_fourier

/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.radon_mode_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radon_mode_eq_zero

/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.mode_rotL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_rotL

/--
info: 'MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.exists_disc_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_disc_of_notMem


end MathlibExtTest.Analysis.IntegralGeometry.HelgasonSupport2D
