/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutSlice
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStepCritical

/-! Tests for `CutSlice` (Qiu `sec:raw` piece 3e-3c): the difference decay across an axial cut
with the unconditional step at `β_c`, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutSlice

open StatMech.Ising.Scaling.CutSlice StatMech.Ising.Scaling.SmearedCorrelation
open StatMech.Ising.Scaling.TransferStepLattice StatMech.Ising.Scaling.LatticeReflection
open StatMech.Lattice MeasureTheory Finset

variable {d k : ℕ}

/-- The axial instance: `axialStepCrit` is a step of the required shape (`U = τ_{e_i}`). -/
example (hd : 2 < d) [Fact (2 < d)] (i : Fin d) (h : ℤ) (Y : Fin k → Site d)
    (φ : Fin k → Site d →₀ ℂ) (U : Finset (Fin k)) (ℓ q : ℕ) (hℓ : 1 ≤ ℓ)
    (hup : ∀ a ∈ U, ∀ z ∈ (φ a).support,
      0 ≤ (coordRefl i).ℓ (Y a + z - (ℓ : ℤ) • Pi.single i 1 - Pi.single i h))
    (hlo : ∀ a ∈ Uᶜ, ∀ z ∈ (φ a).support,
      0 ≤ (coordRefl i).ℓ ((coordRefl i).θ (Y a + z - Pi.single i h) - (ℓ : ℤ) • Pi.single i 1)) :
    ‖∑ j ∈ range (q + 1), ((-1 : ℂ) ^ (q - j) * (q.choose j : ℂ)) *
        ∫ ω, (∏ a, smAt (Y a + if a ∈ U then (j : ℤ) • Pi.single i 1 else 0) (φ a)) ω
          ∂(critFree d)‖ ≤
      ‖(∏ a ∈ Uᶜ, star (smAt (Y a) (φ a))).toLp 2 (critFree d) ℂ‖ *
        ‖(∏ a ∈ U, smAt (Y a) (φ a)).toLp 2 (critFree d) ℂ‖ * ((q : ℝ) / (2 * ℓ)) ^ q :=
  cut_diff (coordRefl i) hd (Pi.single i h) (Pi.single i 1) (axialStepCrit hd i h)
    (fun _ => rfl) (fun _ => rfl) Y φ U ℓ q hℓ hup hlo

/--
info: 'StatMech.Ising.Scaling.CutSlice.cut_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutSlice.cut_slice

/--
info: 'StatMech.Ising.Scaling.CutSlice.cut_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutSlice.cut_diff

/--
info: 'StatMech.Ising.Scaling.CutSlice.norm_toLp_prod_star_smAt_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.CutSlice.norm_toLp_prod_star_smAt_sq_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CutSlice
