/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPolar
public import Mathlib

/-!
# Tests for `Scaling.LawPolar`

Necessity controls (each backs a FALSE plant of the gate):
* the polarization sum for `J = 1`, `g = 1` is `2 = 2^1 · 1!`, not `1!`;
* the sign average of the constant map `Fin 2 → Fin 2` (not bijective) is `0`, not `2^2`;
* `‖1‖_1 = 1` under a Dirac mass with signed sums `±1`, so the bound `R^J / J!` (`= 1`) is attained
  and `R^J / (2 J!)` is false.

Axiom audit of all twelve theorems.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawPolar

open MeasureTheory StatMech.Ising.Scaling.Law.Polar

/-- Control: the polarization sum for `J = 1`, `g = 1` is `2`. -/
example : ∑ ε : Fin 1 → Bool, (∏ ℓ, (sgn (ε ℓ) : ℤ)) * (∑ ℓ, sgn (ε ℓ) * (1 : ℤ)) ^ 1 = 2 := by
  decide

/-- Control: the sign average of a non-bijective map vanishes. -/
example : ∑ ε : Fin 2 → Bool, (∏ ℓ, (sgn (ε ℓ) : ℤ)) * ∏ i : Fin 2, sgn (ε ((fun _ => 0) i)) =
    0 := by
  decide

/-- Control: `‖1‖_1 = 1` under a Dirac mass. -/
example : eLpNorm (fun _ : Unit => (1 : ℂ)) 1 (Measure.dirac ()) = 1 := by
  simp

/--
info: 'StatMech.Ising.Scaling.Law.Polar.sign_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sign_average

/--
info: 'StatMech.Ising.Scaling.Law.Polar.polarization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms polarization

/--
info: 'StatMech.Ising.Scaling.Law.Polar.eLpNorm_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_pow_eq

/--
info: 'StatMech.Ising.Scaling.Law.Polar.eLpNorm_prod_le_of_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_prod_le_of_signs

/--
info: 'StatMech.Ising.Scaling.Law.Polar.lintegral_abs_rpow_le_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lintegral_abs_rpow_le_of_bound

/--
info: 'StatMech.Ising.Scaling.Law.Polar.eLpNorm_coord_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_coord_le

/--
info: 'StatMech.Ising.Scaling.Law.Polar.eLpNorm_coordC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_coordC_le

/--
info: 'StatMech.Ising.Scaling.Law.Polar.pow_div_factorial_le_polarConst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pow_div_factorial_le_polarConst

/--
info: 'StatMech.Ising.Scaling.Law.Polar.eLpNorm_prod_le_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_prod_le_law

/--
info: 'StatMech.Ising.Scaling.Law.Polar.chainProd_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chainProd_eq_prod

/--
info: 'StatMech.Ising.Scaling.Law.Polar.polar_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms polar_law

/--
info: 'StatMech.Ising.Scaling.Law.Polar.polar_law_trunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms polar_law_trunc

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawPolar
