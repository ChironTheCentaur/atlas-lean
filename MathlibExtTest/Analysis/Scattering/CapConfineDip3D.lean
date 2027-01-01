module

import MathlibExt.Analysis.Scattering.CapConfineDip3D

/-!
# Tests for `CapConfineDip3D`: axiom guards, a non-vacuity instance, and a control

* `dip_instance`: the parabola `X t = 1 − t + t²/2` (`x = 1`, `u = −1`, `m = 1`, `X_max = 1`,
  `δ = 2`) meets every hypothesis of `dip_lower`, which gives `X ≥ 1/2` on `[0, 1]`.
* `steep_exits`: dropping the shallow condition (S) is fatal. The steeper parabola
  `1 − 2t + t²/2` has `X″ = 1` everywhere, so the bend holds, but `u² = 4 ≥ 2 m x = 2`, and it
  reaches `X(1) = −1/2`.
-/

open Set MathlibExt.Analysis.Scattering.CapConfineDip3D

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.dip_lower' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dip_lower

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.energy_mono' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms energy_mono

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineDip3D.hasDerivAt_minSq' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_minSq

namespace MathlibExtTest.CapConfineDip3D

theorem hasDerivAt_par (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + a * t + b * t ^ 2) (a + 2 * b * t) t := by
  have := (((hasDerivAt_id' t).const_mul a).const_add 1).add ((hasDerivAt_pow 2 t).const_mul b)
  exact this.congr_deriv (by push_cast; ring)

theorem hasDerivAt_lin (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => a + 2 * b * t) (2 * b) t := by
  have := ((hasDerivAt_id' t).const_mul (2 * b)).const_add a
  exact this.congr_deriv (by ring)

/-- **Non-vacuity.** Every hypothesis of `dip_lower` holds for `X t = 1 − t + t²/2` on `[0, 1]`. -/
theorem dip_instance : ∀ s ∈ Icc (0 : ℝ) 1, (1 : ℝ) - (-1) ^ 2 / (2 * 1) ≤
    1 + (-1) * s + (1 / 2) * s ^ 2 :=
  dip_lower (X := fun t => 1 + (-1) * t + (1 / 2) * t ^ 2)
    (X' := fun t => -1 + 2 * (1 / 2) * t) (X'' := fun _ => 2 * (1 / 2))
    (T := 1) (x := 1) (u := -1) (m := 1) (δ := 2) (Xmax := 1) one_pos two_pos
    (fun s _ => hasDerivAt_par _ _ s) (fun s _ => hasDerivAt_lin _ _ s)
    (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => by nlinarith [hs.1, hs.2]) (by norm_num) (fun _ _ _ _ _ => by norm_num)

/-- **Control: (S) is needed.** `X t = 1 − 2t + t²/2` has `X″ = 1 = m` everywhere, so the bend
hypothesis of `dip_lower` holds, and `X ≤ 1` on `[0, 1]`; but `u² = 4 ≥ 2 m x = 2`, and `X` does not
stay positive on `[0, 1]`. -/
theorem steep_exits : (-2 : ℝ) ^ 2 ≥ 2 * 1 * 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, 1 + (-2) * s + (1 / 2) * s ^ 2 ≤ 1) ∧
    ¬ ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + (-2) * s + (1 / 2) * s ^ 2 := by
  refine ⟨by norm_num, fun s hs => by nlinarith [hs.1, hs.2], fun h => ?_⟩
  have := h 1 ⟨zero_le_one, le_rfl⟩
  norm_num at this

end MathlibExtTest.CapConfineDip3D
