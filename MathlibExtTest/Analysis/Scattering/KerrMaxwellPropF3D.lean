/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellPropF3D

/-!
# Tests for the Kerr–Maxwell forward problem (rung R1)

Axiom guards for the headline results of `KerrMaxwellForward3D`, `KerrMaxwellForward3DLink` and
`KerrMaxwellPropF3D`, and a statement twin of `exists_isSmallSolK` written from HANDOFF_R1
target 7.
-/

open Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_fixedPoint_PhiK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fixedPoint_PhiK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.not_gap_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_gap_nine

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.half_le_abs_sqn_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_le_abs_sqn_sub

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.Lsym_mul_Linv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Lsym_mul_Linv

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.hasSum_curlG_curlG_wfunK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_curlG_curlG_wfunK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.kerr_eq_of_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerr_eq_of_fixed

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.wfunK_eq_zero_of_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wfunK_eq_zero_of_face

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.pecCoeff_wfunK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pecCoeff_wfunK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.w2PNormLe_wfunK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2PNormLe_wfunK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_isSmallSolK_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolK_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_wienerRepW2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_wienerRepW2

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_dataSizeK_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_dataSizeK_le

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_isSmallSolK_C4_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolK_C4_radius

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_isSmallSolK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolK

/-- Statement twin of target 7, written from HANDOFF_R1: for every `q ∈ 𝒦(a, M)` and every `v`
with `IsMaxData k v` and `C⁴` size `≤ ρ₁` there is `u` with `IsSmallSolK q k r₀ v u`. -/
example : ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M k : ℝ, 0 < k → (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
    ∀ r₀ : ℝ, 0 < r₀ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF,
      IsMaxData k v → C4LeV v ρ₁ → ∃ u, IsSmallSolK q k r₀ v u :=
  fun _ ha ha2 M _ hk hk2 _ hr₀ => exists_isSmallSolK ha ha2 M hk hk2 hr₀

/-- The resonant plant: at `k² = 9` the gap fails (`n = (3, 0, 0)`). -/
example : ¬ ∀ n : Z3, 1 / 2 ≤ |sqn n - 9| := not_gap_nine

/-- The contraction's constants, as stated in HANDOFF_R1 target 5. -/
example (d : KFwdData) {cχ m Λ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m) (hq : ‖d.qt‖ ≤ Λ)
    (hsmall : ck d.k * Λ * cχ * m ^ 2 ≤ 1 / 64) :
    ∃ a : VC, ‖a‖ ≤ 16 * ck d.k * Λ * m ^ 3 ∧ PhiK d a = a :=
  exists_fixedPoint_PhiK d hχ hV hq hsmall

/-- `c_k = 8 + 3/k²`. -/
example (k : ℝ) : ck k = 8 + 3 / k ^ 2 := rfl
