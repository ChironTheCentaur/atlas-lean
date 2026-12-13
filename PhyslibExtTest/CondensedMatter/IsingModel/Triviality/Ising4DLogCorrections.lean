/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DLogCorrections

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DLogCorrections`

* The potential bound is sharp for the exact solution `f(t) = 1 / (1 - t)` of `f' = f²` on
  `[0, 1)`: with `c = a = 1`, `K = 0` the bridge returns `f(0) ≤ 1`, which is equality.
* The lower bridge applied to the same `f` with `C = 1` returns `1 ≤ f(0)`, also equality.
* The inversion lemma at `x = 1`, `c = δ = K = 1`, `a = 0`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Ising4DLogCorrections

open _root_.StatMech.Ising.Triviality Filter Topology Set

private lemma hasDerivAt_inv_one_sub (t : ℝ) (ht : t < 1) :
    HasDerivAt (fun s : ℝ => 1 / (1 - s)) ((1 / (1 - t)) ^ 2) t := by
  have hne : (1 : ℝ) - t ≠ 0 := by linarith
  have h := ((hasDerivAt_id t).const_sub 1).inv hne
  simp only [one_div]
  refine h.congr_deriv ?_
  rw [inv_pow]
  simp

private lemma one_le_inv_one_sub (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : 1 ≤ 1 / (1 - t) := by
  rw [le_div_iff₀ (by linarith [ht.2])]
  linarith [ht.1]

/-- `K = 0` upper bridge on the exact solution of `f' = f²`: equality `f(0) = 1`. -/
example : (fun s : ℝ => 1 / (1 - s)) 0 ≤ 1 / (1 * (1 - 0)) :=
  i4l_le_of_diffIneq_const (f' := fun t => (1 / (1 - t)) ^ 2) (by norm_num) one_pos zero_le_one
    one_le_inv_one_sub (fun t ht => hasDerivAt_inv_one_sub t ht.2) (fun t _ => by simp)

/-- Lower bridge on the same solution: `1 / (1 · (1 - 0)) ≤ f(0)`. -/
example : 1 / (1 * (1 - 0)) ≤ (fun s : ℝ => 1 / (1 - s)) 0 := by
  refine i4l_ge_of_upperDiffIneq (f' := fun t => (1 / (1 - t)) ^ 2) (by norm_num)
    one_le_inv_one_sub (fun t ht => hasDerivAt_inv_one_sub t ht.2) (fun t _ => by simp) ?_
  have h : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (Set.mem_Iio.mp hs)
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp h

/-- Inversion at a trivial point. -/
example : (1 : ℝ) ≤ 2 / (1 * 1) * (0 + 1 * Real.log (2 * 1 / (1 * 1))) :=
  i4l_le_of_phi_ge one_pos one_pos one_pos le_rfl (by simp [i4lPhi])

end PhyslibExtTest.CondensedMatter.IsingModel.Ising4DLogCorrections
