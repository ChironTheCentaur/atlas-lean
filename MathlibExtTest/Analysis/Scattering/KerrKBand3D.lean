/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrKBand3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrKBand3D`

Axiom guards for the band design (rung R3 of `kerr-k`), and the design at the band edge `r = 4k`,
where `s = 0` and all four waves are collinear.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.lemmaR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lemmaR

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.norm_cf_diff_le_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cf_diff_le_band

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.freqK_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freqK_band

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.zRa_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zRa_sq

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.zRc_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zRc_sq

/-- At the band edge `r = 4k` the second coordinate vanishes. -/
example (k : ℝ) : sR (4 * k) k = 0 := by
  unfold sR
  rw [show k ^ 2 - (4 * k) ^ 2 / 16 = 0 by ring, Real.sqrt_zero]

/-- The band reaches `|ξ| = 4k` exactly (`≤`, not `<`). -/
example {k : ℝ} (hk : 0 ≤ k) (ξ : R3) (hξ : MathlibExt.Analysis.Scattering.QuadGradForward3D.eNorm ξ = 4 * k) :
    ∃ ζa pa pb pc p0 : Fin 3 → ℂ, symK pa pb pc p0 = 2 ∧
      C4LeV (planeWave ζa pa) ((1 + 2 * k) ^ 4) := by
  obtain ⟨ζa, _, _, _, pa, pb, pc, p0, -, -, -, -, -, -, -, -, -, ca, -, -, -, hS, -⟩ :=
    lemmaR hk ξ hξ.le
  exact ⟨ζa, pa, pb, pc, p0, hS, ca⟩
