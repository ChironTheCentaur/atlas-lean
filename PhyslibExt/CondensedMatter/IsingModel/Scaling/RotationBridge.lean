/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotationGenerate

/-!
# From `MomentRotInvSep` to rotation invariance with separate boxes

`MomentRotInvSep M k` (`RotationGenerate`) asks for one common box `N` and pairwise disjoint
closed supports. The weakened `LatticeDefect.MomentRotInv` (#1172) instead takes separate boxes
`A`, `A'` for the tests and the rotated tests, and `δ`-separated supports. This file passes
between them for any `IsMomentLimit`:

* `disjoint_tsupport_of_sep`: `δ`-separated supports have disjoint closures.
* `momentRotInv_of_sep`: `MomentRotInvSep M k` gives the separate-box, `δ`-separated form
  (box independence moves `A` and `A'` to the common box `∑ A + ∑ A' + 1`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open Matrix Filter Topology
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-- `δ`-separated supports have disjoint closed supports. -/
theorem disjoint_tsupport_of_sep {k : ℕ} {t : Fin k → (Fin d → ℝ) → ℝ}
    (hsep : ∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y') :
    Pairwise (fun i j => Disjoint (tsupport (t i)) (tsupport (t j))) := by
  obtain ⟨δ, hδ, hsep⟩ := hsep
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (δ / 2) (by linarith)
  obtain ⟨y', hy', hxy'⟩ := Metric.mem_closure_iff.1 hx' (δ / 2) (by linarith)
  have h1 := hsep i j hij y y' hy hy'
  have h2 := dist_triangle_left y y' x
  linarith

/-- **The bridge**: for a moment limit, `MomentRotInvSep M k` gives invariance under every
orthogonal `O` with separate boxes `A`, `A'` and `δ`-separated supports, in the form of the
weakened `LatticeDefect.MomentRotInv`. -/
theorem momentRotInv_of_sep {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (hS : MomentRotInvSep M k) :
    ∀ O : Matrix (Fin d) (Fin d) ℝ, O.transpose * O = 1 → ∀ A A' : Fin k → ℕ, (∀ i, 1 ≤ A i) →
      (∀ i, 1 ≤ A' i) → ∀ t : Fin k → (Fin d → ℝ) → ℝ, (∀ i, Continuous (t i)) →
      (∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y') →
      (∀ i, SupportedIn (A i : ℝ) (t i)) →
      (∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) →
      M k A' (fun i z => t i (O.transpose.mulVec z)) = M k A t := by
  intro O hO A A' h1 h1' t hc hsep hs hs'
  set N : ℕ := ∑ i, A i + ∑ i, A' i + 1 with hN
  have hA : ∀ i, A i ≤ N := fun i => by
    have := Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hA' : ∀ i, A' i ≤ N := fun i => by
    have := Finset.single_le_sum (f := A') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hN1 : 1 ≤ N := by omega
  have hcO : ∀ i, Continuous fun z => t i (O.transpose.mulVec z) :=
    fun i => (hc i).comp (continuous_mulVec' _)
  rw [hM.box_indep hφ hA h1 hc hs, hM.box_indep hφ hA' h1' hcO hs']
  exact hS O hO N t hN1 hc (fun i => SupportedIn.mono (by exact_mod_cast hA i) (hs i))
    (fun i => SupportedIn.mono (by exact_mod_cast hA' i) (hs' i))
    (disjoint_tsupport_of_sep hsep)

end StatMech.Ising.Scaling.AngularInduction
