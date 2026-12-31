/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound

set_option autoImplicit false

open Set Real InnerProductGeometry MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound

/-! Test twin of `HerglotzRadialLengthLowerBound`: the statements re-applied in `ℝ³`, and their
axioms. -/

example {n : ℝ → ℝ} {R : ℝ} {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ} (hR : 0 < R)
    (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t)
    (hc : ContinuousOn γ' (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) (hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R)
    (h0 : ‖γ 0‖ = R) (h1 : ‖γ 1‖ = R)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hmin : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t₀‖ ≤ ‖γ t‖) :
    delayTime n R (rho n ‖γ t₀‖) + rho n ‖γ t₀‖ * angle (γ 0) (γ 1) ≤
      ∫ t in (0 : ℝ)..1, n ‖γ t‖ * ‖γ' t‖ :=
  radialLen_ge hR hn hm hd hc hne hle h0 h1 ht₀ hmin

example {u u' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Icc 0 1) t)
    (hc : ContinuousOn u' (Icc 0 1)) :
    angle (u 0) (u 1) ≤ ∫ t in (0 : ℝ)..1, ‖u' t‖ :=
  angle_le_integral_norm_deriv zero_le_one hu hd hc

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound.radialLen_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialLen_ge

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound.angle_le_integral_norm_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms angle_le_integral_norm_deriv

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound.norm_sq_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_polar
