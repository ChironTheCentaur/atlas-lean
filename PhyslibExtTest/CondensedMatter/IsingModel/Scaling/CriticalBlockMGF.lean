/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalBlockMGF
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalBlockMGF`

* Newman's bound on a finite graph and the critical box bound in `d = 3`.
* Axiom audit of every headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CriticalBlockMGF

open StatMech.Ising StatMech.Ising.Scaling

/-- Newman's sub-Gaussian bound on the complete graph on four vertices. -/
example {β : ℝ} (hβ : 0 ≤ β) (A : Finset (Fin 4)) (t : ℝ) :
    isingExpectation (⊤ : SimpleGraph (Fin 4)) β 0 (fun s => Real.exp (t * setMagnetization A s))
      ≤ Real.exp (t ^ 2 *
        isingExpectation (⊤ : SimpleGraph (Fin 4)) β 0 (fun s => setMagnetization A s ^ 2) / 2) :=
  setMagnetization_mgf_le _ hβ A t

/-- The critical 3D box bound: `⟨exp (s M_{B_R}/σ_R)⟩ ≤ exp (500 s²)`. -/
example {R : ℕ} (hR : 2 ≤ R) (s : ℝ) :
    ∫ ω, Real.exp (s * latticeMagnetization (symBox 3 R) ω / Real.sqrt (blockScale 3 R))
        ∂(freeState 3 (betaC 3) 0 :
          MeasureTheory.Measure (StatMech.ConfigSpace (StatMech.Lattice.Site 3))) ≤
      Real.exp (500 * s ^ 2) := by
  have h := critical_boxMagnetization_mgf_le (d := 3) (by norm_num) hR s
  convert h using 2; ring

/-! ## Axiom audit -/

/--
info: 'StatMech.Ising.Scaling.setMagnetization_mgf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms setMagnetization_mgf_le

/--
info: 'StatMech.Ising.Scaling.freeState_mgf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms freeState_mgf_le

/--
info: 'StatMech.Ising.Scaling.critical_boxMagnetization_mgf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms critical_boxMagnetization_mgf_le

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CriticalBlockMGF
