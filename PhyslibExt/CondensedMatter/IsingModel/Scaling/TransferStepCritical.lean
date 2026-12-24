/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStepLattice
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BondReflection

/-!
# Unconditional axial transfer steps of the critical free state

`criticalBondRP` (axial bond-plane reflection positivity, `BondReflection.lean`) discharges the
hypothesis of `TransferStepLattice.axialStep`: for every axis `i` and height `h`, the step `τ_{e_i}`
above the site plane `x_i = h` is a positive self-adjoint contraction of the reflection space, and
Qiu's `eq:mesh` (arXiv:2612.26587, Section `sec:raw`) holds with no hypotheses beyond `d ≥ 3`.
-/

@[expose] public section

open MeasureTheory UniformSpace

namespace StatMech.Ising.Scaling.TransferStepLattice

open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.TransferStep

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {d : ℕ}

/-- **The axial transfer step at `β_c`**, unconditional. -/
noncomputable def axialStepCrit (hd : 2 < d) (i : Fin d) (h : ℤ) :
    StepData (axialR hd i h) (axialV i h) :=
  axialStep hd (criticalBondRP hd) i h

/-- **Qiu `eq:mesh`, axial case, unconditional**: `(A, T^m B) = ⟪τ_{ℓ e_i} a, τ_{(m-ℓ) e_i} c⟫`
for `A = [τ_{-ℓ e_i} Θ_h a]`, `B = [τ_{-ℓ e_i} c]`. -/
theorem axialStepCrit_mesh (hd : 2 < d) (i : Fin d) (h : ℤ) (a c : Lp ℂ 2 (critFree d))
    (ℓ m : ℕ) (ha : (⇑(axialStepCrit hd i h).U')^[ℓ] (axialR hd i h a) ∈ axialV i h)
    (hc : (⇑(axialStepCrit hd i h).U')^[ℓ] c ∈ axialV i h) :
    haveI : Fact (2 < d) := ⟨hd⟩
    ⟪((OSVec.mk (R := axialR hd i h) _ ha) :
          Completion (OSVec (axialR hd i h) (axialV i h))),
        ((axialStepCrit hd i h).S ^ m) ((OSVec.mk (R := axialR hd i h) _ hc) :
          Completion (OSVec (axialR hd i h) (axialV i h)))⟫ =
      ⟪stepL2 hd ((ℓ : ℤ) • Pi.single i 1) a,
        stepL2 hd (((m : ℤ) - ℓ) • Pi.single i 1) c⟫ :=
  axialStep_mesh hd (criticalBondRP hd) i h a c ℓ m ha hc

end StatMech.Ising.Scaling.TransferStepLattice
