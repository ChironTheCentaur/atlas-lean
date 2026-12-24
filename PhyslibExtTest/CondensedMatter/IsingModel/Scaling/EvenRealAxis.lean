/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenRealAxis
public import Mathlib

/-!
# Tests for `Scaling.EvenRealAxis`

* `kerChar_append` at a concrete pair of indices and offsets: the kernel phase of
  `(1,0) ⊕ (0,1)` at `((1,0),(0,1))` is `e^{iπ/2} · e^{iπ/2} = -1`.
* The contraction rule `hasSum_fourPairing` is applicable with `H = ℂ`, one nonzero coefficient
  in each family, constant insertions and the indicator weight of `[0,1]²` (all hypotheses met).
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.EvenRealAxis

open Complex MeasureTheory Set
open StatMech.Ising.Scaling.EvenRealAxis StatMech.Ising.Scaling.RealAxisPairing
open scoped Real

example : kerChar (Fin.append ![1, 0] ![0, 1]) (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) = -1 := by
  rw [kerChar_append]
  simp only [offsetChar, idxEquiv, finTwoArrowEquiv]
  simp
  rw [← Complex.exp_add]
  have : (π * I / 2 + π * I / 2 : ℂ) = π * I := by ring
  rw [this, Complex.exp_pi_mul_I]

/-- The indicator weight of `[0,1]²`. -/
noncomputable def ρbox : ℝ × ℝ → ℝ := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator 1

theorem integrable_ρbox : Integrable ρbox := by
  refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2 ?_
  refine integrableOn_const ?_ |>.mono_set subset_rfl
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

example : HasSum (fourTerm (ContinuousLinearMap.mul ℂ ℂ) ρbox (fun _ => 1) (fun _ => 1)
    (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1))
    (∫ P, fourValue (ContinuousLinearMap.mul ℂ ℂ) ρbox (fun _ => 1) (fun _ => 1)
      (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1) P ∂(volume.prod volume)) := by
  have hs : ∀ {d : ℕ}, Summable fun i : Fin d → ℤ => ‖(Pi.single 0 (1 : ℂ) : (Fin d → ℤ) → ℂ) i‖ :=
    fun {d} => (hasSum_ite_eq (0 : Fin d → ℤ) (1 : ℝ)).summable.congr fun i => by
      by_cases h : i = 0 <;> simp [h]
  have hs4 : Summable fun n : Fin 4 → ℤ =>
      ‖(Pi.single 0 (1 : ℂ →L[ℂ] ℂ) : (Fin 4 → ℤ) → ℂ →L[ℂ] ℂ) n‖ :=
    (hasSum_ite_eq (0 : Fin 4 → ℤ) (1 : ℝ)).summable.congr fun i => by
      by_cases h : i = 0 <;> simp [h]
  exact hasSum_fourPairing (Kd := 1) integrable_ρbox aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ => by simp) (fun _ => by simp) hs hs hs4

/--
info: 'StatMech.Ising.Scaling.EvenRealAxis.hasSum_fourPairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_fourPairing

/--
info: 'StatMech.Ising.Scaling.EvenRealAxis.kernelResum_of_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kernelResum_of_torus

/--
info: 'StatMech.Ising.Scaling.EvenRealAxis.blockFn_eq_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blockFn_eq_average

/--
info: 'StatMech.Ising.Scaling.EvenRealAxis.eq_two_of_evenSlabAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_two_of_evenSlabAverage

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.EvenRealAxis
