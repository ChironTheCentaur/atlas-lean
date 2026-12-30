/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOS

/-! Tests for `ContinuumOS` (rung M1): the OS space of the critical `ℤ³` Ising continuum limit,
a two-point instance of the Gram identity, a necessity control (a kernel that is not positive
semidefinite), and the axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOS

open StatMech StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.LatticeReflection MeasureTheory Filter

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- The OS space of the mirror `x₀ = 0` of `ℝ³` is a complex Hilbert space. -/
example [MomentScales 3] : CompleteSpace (isingOS 3 (.coord 0)) := inferInstance

/-- One-field monomials: `⟪[Φ(g)], [Φ(g)]⟫ = M₂(g ∘ Θ, g)`. -/
example [MomentScales 3] (g : (Fin 3 → ℝ) → ℝ) (hg : Continuous g) (hs : ∀ z, g z ≠ 0 → 0 ≤ z 0) :
    let a : PosMono (ChartMirror.real (.coord (0 : Fin 3))) :=
      ⟨1, fun _ => 1, fun _ => g, fun _ => le_rfl, fun _ => hg, fun _ => hs⟩
    @inner ℂ _ _ (isingVec _ a) (isingVec _ a) =
      isingMoment (d := 3) (by norm_num) (1 + 1)
        (Fin.append (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1))
        (Fin.append (fun _ : Fin 1 => g ∘ (coordReal 0).τ) (fun _ : Fin 1 => g)) :=
  inner_isingVec _ _ _

/-- Necessity control: the kernel `K = -1` on one point is symmetric but not positive
semidefinite, so `IsPSDKernel` really carries positivity. -/
example : ¬ IsPSDKernel (fun (_ _ : Unit) => (-1 : ℝ)) := by
  rintro ⟨-, h⟩
  have := h 1 (fun _ => ()) (fun _ => 1)
  norm_num at this

/-- Necessity control: a non-symmetric kernel is excluded. -/
example : ¬ IsPSDKernel (fun (a b : Bool) => if a = true ∧ b = false then (1 : ℝ) else 0) := by
  rintro ⟨h, -⟩
  have := h true false
  simp at this

/--
info: 'StatMech.Ising.Scaling.Transfer.isPSDKernel_osKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isPSDKernel_osKernel

/--
info: 'StatMech.Ising.Scaling.Transfer.isPSDKernel_isingKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isPSDKernel_isingKernel

/--
info: 'StatMech.Ising.Scaling.Transfer.inner_isingVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_isingVec

/--
info: 'StatMech.Ising.Scaling.Transfer.IsMomentLimit.reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsMomentLimit.reindex

/--
info: 'StatMech.Ising.Scaling.Transfer.KernelSpace.inner_kvec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms KernelSpace.inner_kvec

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOS
