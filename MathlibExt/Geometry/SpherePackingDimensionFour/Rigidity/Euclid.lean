/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Rigidity/Euclid.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Euclidean space against coordinates

The inner product and the norm of Mathlib's `EuclideanSpace ℝ ι` in terms of the dot product of
coordinate vectors. The statements of this folder are written for coordinate vectors `Fin 4 → ℝ`;
these lemmas pass between the two forms.
-/

open Matrix Finset
open scoped RealInnerProductSpace

namespace D4Packing.Rigidity

lemma inner_eq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma norm_sq_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

lemma norm_one_iff {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ = 1 ↔ x.ofLp ⬝ᵥ x.ofLp = 1 := by
  rw [← norm_sq_eq]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have h2 : ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    rw [h2, h, Real.sqrt_one]

end D4Packing.Rigidity
