/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepAnalytic

/-! Tests for the `SepAnalytic` A-chain and headline: the agreed statement of `analyticOnNhd_S`
verbatim, the shapes of `hcutDecayUnif` / `rawDiffMixed` / `mixedDiffFact_S`, a value of the
vertex form, and the `#print axioms` audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepAnalytic

open StatMech.Ising.Scaling StatMech.Ising.Scaling.SepAnalytic

/-- The statement agreed with the consumer (12-24 07:32Z), verbatim. -/
example [MomentScales 3] (k : ℕ) :
    AnalyticOnNhd ℝ (SepDensity.S (by norm_num : 2 < 3) k) (SepDensity.sepSet 3 k) :=
  analyticOnNhd_S k

/-- The density is the one of the order-zero theorem (same `S`, continuous on `𝒞_k`). -/
example [MomentScales 3]
    (k : ℕ) : ContinuousOn (SepDensity.S (by norm_num : 2 < 3) k) (SepDensity.sepSet 3 k) :=
  (analyticOnNhd_S k).continuousOn

/-- `MixedDiffFact` for `S`, in the pinned shape. -/
example [MomentScales 3]
    (k : ℕ) : MixedDiffFact (SepDensity.S (by norm_num : 2 < 3) k) (SepDensity.sepSet 3 k) :=
  mixedDiffFact_S k

/-- The vertex form at order two. -/
example (f : ℝ → ℝ) (a b x : ℝ) :
    ∑ ε : Fin 2 → Bool, vSign ε * f (x + vSum ε ![a, b]) = mdiff f ![a, b] x :=
  (mdiff_eq_sum f _ _).symm

example (f : ℝ → ℝ) (a b x : ℝ) :
    mdiff f ![a, b] x = f (x + b + a) - f (x + b) - (f (x + a) - f x) := by
  simp [mdiff_succ, Fin.init]

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.analyticOnNhd_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepAnalytic.analyticOnNhd_S

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.mixedDiffFact_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepAnalytic.mixedDiffFact_S

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.rawDiffMixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepAnalytic.rawDiffMixed

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.hcutDecayUnif' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepAnalytic.hcutDecayUnif

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.integral_Hcut_mul_zw_mul_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.SepAnalytic.integral_Hcut_mul_zw_mul_prod

/--
info: 'StatMech.Ising.Scaling.SepAnalytic.mdiff_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepAnalytic.mdiff_eq_sum

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepAnalytic
