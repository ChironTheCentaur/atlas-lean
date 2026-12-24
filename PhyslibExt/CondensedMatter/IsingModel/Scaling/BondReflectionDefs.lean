/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeReflectionCritical

/-!
# Axial bond-plane reflections and the bond-plane reflection-positivity statement

The reflection of `ℤ^d` in the bond plane `x_i = a + 1/2`, `x ↦ x` with `x_i ↦ 2a + 1 - x_i`, and
the statement `CriticalBondRP d` that the critical free state is reflection positive in every
such plane, for bounded continuous functions of the spins in the open half `{x_i > a}`.

This is the input that Z. Qiu (arXiv:2612.26587, Section `sec:raw`) calls "axial bond reflection
positivity": the one-step transfer operator `T[A] = [τ_{e_i} A]` is positive only through it.
The statement is agreed between the thread proving it (`criticalBondRP`) and the thread using it
(`Scaling/TransferStepLattice.lean`); this file only states it.
-/

@[expose] public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace StatMech.Ising.Scaling.LatticeReflection

open StatMech.Lattice StatMech.ConfigSpace

variable {d : ℕ}

/-- Reflection of the sites in the bond plane `x_i = a + 1/2`. -/
def bondθ (i : Fin d) (a : ℤ) (x : Site d) : Site d := Function.update x i (2 * a + 1 - x i)

/-- The action `ω ↦ ω ∘ bondθ i a` on configurations. -/
def bondActAt (i : Fin d) (a : ℤ) (ω : ConfigSpace (Site d)) : ConfigSpace (Site d) :=
  ω ∘ bondθ i a

/-- **Axial bond-plane reflection positivity of the critical free state**: for every axis `i`,
every bond plane `x_i = a + 1/2` and every bounded continuous real function `F` of the spins in
`{x_i > a}`, `0 ≤ 𝔼[F(Θ ω) F(ω)]`. -/
def CriticalBondRP (d : ℕ) : Prop :=
  ∀ (i : Fin d) (a : ℤ) (F : ConfigSpace (Site d) →ᵇ ℝ),
    DependsOn {x | a < x i} F → 0 ≤ ∫ ω, F (bondActAt i a ω) * F ω ∂(critFree d)

end StatMech.Ising.Scaling.LatticeReflection
