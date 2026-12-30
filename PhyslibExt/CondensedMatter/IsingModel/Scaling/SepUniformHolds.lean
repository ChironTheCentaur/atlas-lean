/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepUniformBound
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.GaussianMomentBound

/-!
# `SepUniformBound` for the 3D Ising limit density, unconditionally

`SepUniformBound.lean` with its named input `GaussianMomentBound 3` discharged by
`gaussianMomentBound` (`GaussianMomentBound.lean`, Newman's Gaussian upper bound).

* `sepUniformBound_holds`: every family of separated densities satisfies `SepUniformBound`.
* `sepUniformBound_S_holds`: the canonical density `SepDensity.S` does.
* `evenQBounded_S_holds`: `EvenQBounded` for the real density, given only the perp-disjointness
  of the centre tests (#1219's `hperp`, to become `c.f_perp`).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.SepUniform

open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.SepDensity
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction

/-- **`SepUniformBound` for the 3D Ising limit density** (no hypotheses beyond `IsSepDensity`). -/
theorem sepUniformBound_holds [MomentScales 3] (S' : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ)
    (hS : ∀ n, IsSepDensity hd3 n (S' n)) : SepUniformBound S' :=
  sepUniformBound_of_isSepDensity (gaussianMomentBound 3) S' hS

/-- The canonical density satisfies `SepUniformBound`, unconditionally. -/
theorem sepUniformBound_S_holds [MomentScales 3] : SepUniformBound (fun n => S hd3 n) :=
  sepUniformBound_S (gaussianMomentBound 3)

/-- **`EvenQBounded` for the real 3D Ising density**, given perp-disjoint centre tests. -/
theorem evenQBounded_S_holds [MomentScales 3] {i j : Fin 3} (hij : i ≠ j)
    (hperp : ∀ m (c : TwoConfig 3 m i j),
      Disjoint ((AngularInduction.coordFrame hij).perp '' tsupport c.fm)
        ((AngularInduction.coordFrame hij).perp '' tsupport c.fp)) :
    EvenQBounded hij (fun n => S hd3 n) :=
  evenQBounded_S (gaussianMomentBound 3) hij hperp

end StatMech.Ising.Scaling.SepUniform
