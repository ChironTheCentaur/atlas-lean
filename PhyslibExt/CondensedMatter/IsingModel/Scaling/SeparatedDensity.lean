/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit

/-!
# The separated density of the 3D Ising limit moments (statement)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`reflection.tex`, Section `sec:regularity`: every mixed moment of the limit field, tested on
pairwise separated supports, is given by a density `S` on the set `𝒞_k` of pairwise distinct
configurations, and `S` is regular there with bounds uniform on compact subsets of `𝒞_k`.

This file only **states** the input, in the form agreed with the consumer
(`SepBlockIdentity`, thread "Prove block identity for 3D Ising limit"):

* `fdiff f h m x = Σ_{j ≤ m} (-1)^{m-j} C(m,j) f(x + j h)`, the `m`-th forward difference;
* `sepSet d k`, the pairwise distinct configurations `𝒞_k ⊆ (ℝ^d)^k`;
* `SepProdTest δ t`: continuous one-label tests whose supports, for different labels, are at sup
  distance at least `δ`;
* `SeparatedDensity hd r k`: some `S`, continuous on `𝒞_k`, represents
  `isingMoment hd k A t = ∫ S(x) ∏ t_i(x_i) dx` on every separated product test (`δ > 0`), and on
  every compact `K ⊆ 𝒞_k` has `|Δ_h^m S(x)| ≤ C ‖h‖^m` for `m ≤ r`, `x ∈ K`, `‖h‖ ≤ ρ`
  (sup norms).

The finite-difference form of the regularity (rather than `C^r`) is what passes to the limit from
the lattice bounds of Qiu's `sec:raw` (`eq:rawdiff`), and it is what the consumer uses: an order-3
bound in the planar offsets makes the offset Fourier coefficients absolutely summable on `ℤ^2`.
Nothing here uses rotation invariance.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepDensity

open MeasureTheory Finset
open StatMech.Ising.Scaling.Transfer StatMech.Lattice

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The `m`-th forward difference `Δ_h^m f(x) = Σ_{j ≤ m} (-1)^{m-j} C(m,j) f(x + j h)`. -/
noncomputable def fdiff (f : E → ℝ) (h : E) (m : ℕ) (x : E) : ℝ :=
  ∑ j ∈ range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (x + (j : ℝ) • h)

variable {d k : ℕ}

/-- The pairwise distinct configurations `𝒞_k ⊆ (ℝ^d)^k`. -/
def sepSet (d k : ℕ) : Set (Fin k → Fin d → ℝ) :=
  {x | Pairwise fun i i' => x i ≠ x i'}

/-- Separated product tests: continuous one-label tests, and for `i ≠ i'` every point of the
support of `t i` is at sup distance at least `δ` from every point of the support of `t i'`. -/
def SepProdTest (δ : ℝ) (t : Fin k → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ i, Continuous (t i)) ∧
    ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y'

/-- **The separated density** (Qiu `sec:regularity`, finite-difference form, order `r`):
some `S : (ℝ^d)^k → ℝ`
* (continuity) is continuous on `𝒞_k`;
* (representation) gives `M_k^A(t) = ∫ S(x) ∏_i t_i(x_i) dx` for every separated product test
  (`δ > 0`) and box radii `A_i ≥ 1` with `t_i` supported in `[-A_i, A_i]^d`;
* (regularity) on every compact `K ⊆ 𝒞_k` has, for some `ρ > 0` and `C`,
  `|Δ_h^m S(x)| ≤ C ‖h‖^m` for all `m ≤ r`, `x ∈ K` and `‖h‖ ≤ ρ` (sup norm on `(ℝ^d)^k`).
On `𝒞_k`, `S` is unique (density uniqueness), so its symmetries follow from those of
`isingMoment`. -/
def SeparatedDensity [MomentScales d] (hd : 2 < d) (r k : ℕ) : Prop :=
  ∃ S : (Fin k → Fin d → ℝ) → ℝ,
    ContinuousOn S (sepSet d k) ∧
    (∀ δ : ℝ, 0 < δ → ∀ A : Fin k → ℕ, (∀ i, 1 ≤ A i) →
      ∀ t : Fin k → (Fin d → ℝ) → ℝ, SepProdTest δ t → (∀ i, SupportedIn (A i : ℝ) (t i)) →
        isingMoment hd k A t = ∫ x, S x * ∏ i, t i (x i)) ∧
    ∀ K : Set (Fin k → Fin d → ℝ), K ⊆ sepSet d k → IsCompact K →
      ∃ ρ > 0, ∃ C : ℝ, ∀ m ≤ r, ∀ x ∈ K, ∀ h : Fin k → Fin d → ℝ, ‖h‖ ≤ ρ →
        |fdiff S h m x| ≤ C * ‖h‖ ^ m

/-! ## Elementary facts -/

@[simp] theorem fdiff_zero (f : E → ℝ) (h x : E) : fdiff f h 0 x = f x := by
  simp [fdiff]

theorem fdiff_one (f : E → ℝ) (h x : E) : fdiff f h 1 x = f (x + h) - f x := by
  simp [fdiff, sum_range_succ]
  ring

theorem sepSet_isOpen : IsOpen (sepSet d k) := by
  have : sepSet d k = ⋂ i : Fin k, ⋂ i' : Fin k, {x | i = i' ∨ x i ≠ x i'} := by
    ext x
    simp only [sepSet, Set.mem_ofPred_eq, Set.mem_iInter, Pairwise]
    constructor
    · intro h i i'
      by_cases hii : i = i'
      · exact Or.inl hii
      · exact Or.inr (h hii)
    · intro h i i' hii
      exact (h i i').resolve_left hii
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun i' => ?_
  by_cases hii : i = i'
  · simp [hii]
  · simp only [hii, false_or]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply i')

end StatMech.Ising.Scaling.SepDensity
