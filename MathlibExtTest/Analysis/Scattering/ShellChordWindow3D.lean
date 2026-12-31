/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellChordWindow3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellChordWindow3D`
-/

namespace MathlibExtTest.ShellChordWindow3D

open Set MathlibExt.Analysis.Scattering.ShellChordWindow3D

/-- The window is `1` at the middle of `[a″, b″] = [-1, 1]` inside `(a′, b′) = (-2, 2)`. -/
example : windowFn (-2) (-1) 1 2 0 = 1 :=
  windowFn_eq_one (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩

/-- The window vanishes at `t = 3`, beyond `b′ = 2`. -/
example : windowFn (-2) (-1) 1 2 3 = 0 :=
  windowFn_eq_zero (by norm_num) (by norm_num) (by simp; norm_num)

/-- The exit lemma on the straight line `φ t = t`, `hi = 1`: no curvature input is needed
(`|φ′| = 1 > δ = 1/2`). -/
example : ∃ T, 0 < T ∧ (fun t : ℝ => t) T = 1 ∧
    (∀ t, 0 ≤ t → t < T → (fun t : ℝ => t) t < 1) ∧ 0 < (fun _ : ℝ => (1 : ℝ)) T :=
  exit_fwd (φ'' := fun _ => 0) (lo := -1) (δ := 1 / 2) (m := 1) (by norm_num) one_pos
    (fun t => hasDerivAt_id t) (fun t => hasDerivAt_const t 1) (by norm_num)
    (fun t ht _ => by linarith) (fun t _ _ hd => by norm_num at hd)

/-- Control (the trapped curve): a constant `φ` never reaches `hi`, and it violates the
curvature input `m ≤ φ″` for every `m > 0` (`φ′ = 0`, `φ″ = 0`). -/
example : ¬ ∀ _t : ℝ, (0 : ℝ) ≤ 0 → (0 : ℝ) ≤ 1 → |(0 : ℝ)| ≤ 1 / 2 → (1 : ℝ) ≤ 0 := by
  intro h; have := h 0 le_rfl zero_le_one (by norm_num); norm_num at this

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindow3D.integral_window_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_window_eq

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindow3D.exit_fwd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exit_fwd

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindow3D.exit_of_sphereForm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exit_of_sphereForm

/-- info: 'MathlibExt.Analysis.Scattering.ShellChordWindow3D.measurable_windowFn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measurable_windowFn

end MathlibExtTest.ShellChordWindow3D
