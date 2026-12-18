/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinSpec
public import MathlibExtTest.RingTheory.MvPolynomial.PackedBernsteinJaswalC033
public import MathlibExtTest.RingTheory.MvPolynomial.PackedBernsteinJaswalC018

/-!
# Soundness of the packed Bernstein engine on real charts

Charts C033 and C018 (see `PackedBernsteinJaswalC033`, `PackedBernsteinJaswalC018`) each meet the
layout condition, and their root data meet the invariant, so each accepted tree is a theorem about
the rounded root nets: on the closed unit cube, the Bernstein expansion of the decoded `x0` is
`≥ 0` wherever that of the decoded `y0` is. Binding `x0` and `y0` to the chart's polynomials is
separate work.
-/

@[expose] public section

set_option Elab.async false

namespace PackedBernstein.JaswalC033

theorem cfg_good : cfg.Good := by decide

theorem x0_ok : cfg.okB x0 = true := by decide +kernel

theorem y0_ok : cfg.okB y0 = true := by decide +kernel

/-- The accepted tree of chart C033, as a statement about the decoded root nets. -/
theorem chart_sound (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (hz0 : 0 ≤ MvPolynomial.eval z
      (MvPolynomial.bernsteinExpansion cfg.deg fun k => (cfg.decode y0 k : ℝ))) :
    0 ≤ MvPolynomial.eval z
      (MvPolynomial.bernsteinExpansion cfg.deg fun k => (cfg.decode x0 k : ℝ)) :=
  check_sound_of_good cfg_good tree (Cfg.okB_spec x0_ok) (Cfg.okB_spec y0_ok) _ _
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) check_tree z hz hz0

/--
info: 'PackedBernstein.JaswalC033.chart_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chart_sound

end PackedBernstein.JaswalC033

namespace PackedBernstein.JaswalC018

theorem cfg_good : cfg.Good := by decide

theorem x0_ok : cfg.okB x0 = true := by decide +kernel

theorem y0_ok : cfg.okB y0 = true := by decide +kernel

/-- The accepted tree of chart C018, as a statement about the decoded root nets. -/
theorem chart_sound (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (hz0 : 0 ≤ MvPolynomial.eval z
      (MvPolynomial.bernsteinExpansion cfg.deg fun k => (cfg.decode y0 k : ℝ))) :
    0 ≤ MvPolynomial.eval z
      (MvPolynomial.bernsteinExpansion cfg.deg fun k => (cfg.decode x0 k : ℝ)) :=
  check_sound_of_good cfg_good tree (Cfg.okB_spec x0_ok) (Cfg.okB_spec y0_ok) _ _
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) check_tree z hz hz0

/--
info: 'PackedBernstein.JaswalC018.chart_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chart_sound

end PackedBernstein.JaswalC018

/--
info: 'PackedBernstein.check_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PackedBernstein.check_sound

/--
info: 'PackedBernstein.check_sound_of_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PackedBernstein.check_sound_of_good
