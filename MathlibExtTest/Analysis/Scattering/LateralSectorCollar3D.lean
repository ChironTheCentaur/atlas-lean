/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LateralSectorCollar3D

/-! Axiom guards for `LateralSectorCollar3D` and `LateralOuterPoincare3D`, and interface checks:
the conclusion is 5d's `LateralSectorCollar K` itself, with no hypothesis. -/

namespace MathlibExtTest.Analysis.Scattering.LateralSectorCollar3D

open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D
open MathlibExt.Analysis.Scattering.LateralSectorCollar3D

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.lateralSectorCollar' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lateralSectorCollar

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.stepS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepS

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.psi_frame_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psi_frame_le

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.psiBound_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psiBound_small

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.contDiff_psi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_psi

/--
info: 'MathlibExt.Analysis.Scattering.LateralOuterPoincare3D.outer_poincare_class' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.LateralOuterPoincare3D.outer_poincare_class

/-- The conclusion is 5d's named hypothesis, unchanged, for every chart class. -/
example (K : ChartClass) : LateralSectorCollar K := lateralSectorCollar K

/-- The absorption algebra at concrete numbers: `V = P = Z = 1`, `B = a = 0`, `k = 1`. -/
example : (1 : ENNReal) + 1 ≤ 12 * 1 :=
  absorb_alg (V := 1) (P := 1) (B := 0) (Z := 1) (a := 0) (k := 1) ENNReal.one_ne_top
    (by norm_num) (by simp) (by simp) le_rfl (by simp)

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.exists_strip_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_strip_point

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.norm_Ψ_lt_of_mem_U' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_Ψ_lt_of_mem_U

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.levQ_frame_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms levQ_frame_le

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.psiLev_hasFDerivAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psiLev_hasFDerivAt

/-- Lateral-cut control (RULING_LATERAL §1): for a chart with `(1 + l₂) η < d r`, the old
support `{x < δ₀} ∩ Ω₂` is not inside `U_lat`, so `admSet c c.ch.region` admits fields on the strip
that `admSet c c.Ulat` kills (`admSet_Ulat_zero_of_level`). -/
example {K : ChartClass} (c : ChartAt K) (hsm : (1 + K.l₂) * c.η < c.d * c.rr) {δ₀ : ℝ}
    (hδ : 0 < δ₀) : ¬ ({z | c.ch.x z < δ₀} ∩ c.ch.region ⊆ c.Ulat) := fun h => by
  obtain ⟨z, hz, hx, hU⟩ := exists_strip_point c hsm hδ
  exact hU (h ⟨hx, hz⟩)

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.exists_strip_field' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_strip_field

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.exists_strip_point_lt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_strip_point_lt

/-- Lateral-cut control, field form: for a chart with `(1 + l₂) η < d r`, some `L²` field is
admissible for the old set and not for `U_lat`, so the two sets differ by positive mass. -/
example {K : ChartClass} (c : ChartAt K) (hsm : (1 + K.l₂) * c.η < c.d * c.rr) {δ₀ : ℝ}
    (hδ : 0 < δ₀) : ¬ admSet c c.ch.region δ₀ ⊆ admSet c c.Ulat δ₀ := fun h => by
  obtain ⟨u, hu, hnu⟩ := exists_strip_field c hsm hδ
  exact hnu (h hu)

end MathlibExtTest.Analysis.Scattering.LateralSectorCollar3D
