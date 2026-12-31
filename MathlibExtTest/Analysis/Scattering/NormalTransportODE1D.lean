/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalTransportODE1D

/-!
# Tests for `NormalTransportODE1D` (the `v_N` transport estimate, W6b)
-/

namespace MathlibExtTest.Analysis.Scattering.NormalTransportODE1D

open MathlibExt.Analysis.Scattering.NormalTransportODE1D Set

/-- Non-vacuity: the scaled bump is admissible, so the estimate's hypothesis class is nonempty. -/
example : Adm 1 (vScale (1 / 4)) := vScale_adm (by norm_num) (by norm_num)

/-- The estimate at `F = 1`, `r = 0`, `b = 0` on `(0, 1/4)` (`4|r|c = 0 ≤ 1`, `β + Bc = 0`). -/
example (v : ℝ → ℂ) (h : Adm (1 / 4) v) :
    √(nrm 0 v) + √(nrm 0 (T v)) ≤ (3 / 1 + 2) * √(nrm 0 (opA 1 (fun _ => 0) v)) :=
  transport_estimate (β := 0) (B := 0) one_pos (by simp) le_rfl (by norm_num)
    continuousOn_const (fun _ _ => by simp) h

/-- The estimate applies to the scaled bump. -/
example : √(nrm 0 (vScale (1 / 16))) + √(nrm 0 (T (vScale (1 / 16)))) ≤
    (3 / 1 + 2) * √(nrm 0 (opA 1 (fun _ => 0) (vScale (1 / 16)))) :=
  transport_estimate (β := 0) (B := 0) (c := 1 / 4) one_pos (by simp) le_rfl (by norm_num)
    continuousOn_const (fun _ _ => by simp) (vScale_adm (by norm_num) (by norm_num))

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportODE1D.energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_identity

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportODE1D.r_term_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms r_term_ge

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportODE1D.transport_estimate_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transport_estimate_sq

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportODE1D.transport_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transport_estimate

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportODE1D.estimate_fails_F_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms estimate_fails_F_zero

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportODE1D.kernel_reaches_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_reaches_c

/--
info: 'MathlibExt.Analysis.Scattering.NormalTransportODE1D.estimate_fails_without_vanishing_at_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms estimate_fails_without_vanishing_at_c

end MathlibExtTest.Analysis.Scattering.NormalTransportODE1D
