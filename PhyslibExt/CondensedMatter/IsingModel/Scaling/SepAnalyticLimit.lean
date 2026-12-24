/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepAnalyticMixed
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensityZero

/-!
# Factorial mixed differences of the limit density (rung A3 of the separated-density analyticity)

The lattice bounds `rawDiffMixed` pass to the separated density `S = lim F_{n_m}(⌊n_m x⌋)`:
`|Δ_{h_1} ⋯ Δ_{h_m} S(x)| ≤ A (B (m+1))^m ∏_l ‖h_l‖` near every pairwise distinct `x₀`, i.e.
`MixedDiffFact (SepDensity.S _ k) (sepSet 3 k)` (`mixedDiffFact_S`).

* `mdiff_eq_sum`: the mixed difference as the signed sum over the `2^m` vertices
  `x + Σ_{ε_l} h_l` of the parallelepiped;
* `floor_sum_sub`: `0 ≤ ⌊y + Σ z_l⌋ - ⌊y⌋ - Σ ⌊z_l⌋ ≤ m` (the rounding mismatch of the vertices);
* `mixedDiffFact_S`: the limit, with the rounding error controlled by the first-order bound.
-/

@[expose] public section

open MeasureTheory Finset Metric Filter Topology

namespace StatMech.Ising.Scaling.SepAnalytic

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.RawDiffOrder StatMech.Ising.Scaling.Transfer

/-! ## The vertex form of the mixed difference -/

/-- The sign `∏_l (±1)` of a vertex `ε` of the parallelepiped. -/
def vSign {m : ℕ} (ε : Fin m → Bool) : ℝ := ∏ l, if ε l then (1 : ℝ) else -1

/-- The vertex `Σ_{l : ε_l} h_l`. -/
def vSum {E : Type*} [AddCommGroup E] {m : ℕ} (ε : Fin m → Bool) (h : Fin m → E) : E :=
  ∑ l, if ε l then h l else 0

theorem abs_vSign {m : ℕ} (ε : Fin m → Bool) : |vSign ε| = 1 := by
  rw [vSign, Finset.abs_prod]
  exact Finset.prod_eq_one fun l _ => by split_ifs <;> simp

/-- **The vertex form** `Δ_{h_1} ⋯ Δ_{h_m} f(x) = Σ_ε (±1) f(x + Σ_{ε_l} h_l)`. -/
theorem mdiff_eq_sum {E : Type*} [AddCommGroup E] (f : E → ℝ) :
    ∀ {m : ℕ} (h : Fin m → E) (x : E),
      mdiff f h x = ∑ ε : Fin m → Bool, vSign ε * f (x + vSum ε h)
  | 0, h, x => by simp [vSign, vSum]
  | m + 1, h, x => by
    rw [mdiff_succ, mdiff_eq_sum f (Fin.init h), mdiff_eq_sum f (Fin.init h),
      ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.snocEquiv_apply, vSign, vSum, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, ite_true, Bool.false_eq_true, ite_false, add_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun ε _ => ?_
      simp only [Fin.init, mul_one]
      congr 2
      abel
    · refine Finset.sum_congr rfl fun ε _ => ?_
      simp only [Fin.init]
      ring

/-- Pointwise convergence passes to mixed differences whose vertices lie in the set. -/
theorem tendsto_mdiff {E : Type*} [AddCommGroup E] {ι : Type*} {l : Filter ι}
    {g : ι → E → ℝ} {f : E → ℝ} {K : Set E}
    (hg : ∀ y ∈ K, Tendsto (fun j => g j y) l (𝓝 (f y))) {m : ℕ} (h : Fin m → E) (x : E)
    (hK : ∀ ε : Fin m → Bool, x + vSum ε h ∈ K) :
    Tendsto (fun j => mdiff (g j) h x) l (𝓝 (mdiff f h x)) := by
  simp_rw [mdiff_eq_sum]
  exact tendsto_finsetSum _ fun ε _ => (hg _ (hK ε)).const_mul _

/-! ## The rounding mismatch -/

/-- `0 ≤ ⌊y + Σ_l z_l⌋ - ⌊y⌋ - Σ_l ⌊z_l⌋ ≤ m`. -/
theorem floor_sum_sub (y : ℝ) :
    ∀ {m : ℕ} (z : Fin m → ℝ),
      0 ≤ ⌊y + ∑ l, z l⌋ - ⌊y⌋ - ∑ l, ⌊z l⌋ ∧ ⌊y + ∑ l, z l⌋ - ⌊y⌋ - ∑ l, ⌊z l⌋ ≤ m
  | 0, z => by simp
  | m + 1, z => by
    obtain ⟨h1, h2⟩ := floor_sum_sub y (fun l => z (Fin.castSucc l))
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← add_assoc]
    set u := y + ∑ l : Fin m, z (Fin.castSucc l)
    have a1 := Int.le_floor_add u (z (Fin.last m))
    have a2 := Int.le_floor_add_floor u (z (Fin.last m))
    push_cast
    constructor <;> linarith

end StatMech.Ising.Scaling.SepAnalytic
