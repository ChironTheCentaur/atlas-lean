/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepOuterRep
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OffsetDerivsMove

/-!
# A smooth product offset cutoff shared with the strip vectors

The strip vectors (`OffsetDerivsMove`) take a product cutoff `χ A = c₁ 0 A.1 * c₂ 0 A.2` with
`Cutoff1 c₁`, `Cutoff1 c₂` (support `[-1, 1]`, `C²`); `outerKernelRegular_of_block` needs `χ` of
class `C⁸` with support in `[-c, c]²`, `c < 2`. The product of two copies of one smooth bump meets
both:

* `bump1`: the bump on `ℝ`, `1` on `[-1/2, 1/2]`, supported in `(-1, 1)`;
* `bumpDerivs`, `cutoff1_bumpDerivs`: its derivative sequence is a `Cutoff1`;
* `pχ A = bump1 A.1 * bump1 A.2` (`= bumpDerivs 0 A.1 * bumpDerivs 0 A.2`, `pχ_eq_cutoff`):
  `C^n` for every `n`, `pχ A ≠ 0 → |A.1|, |A.2| < 1`, in the box `[-1, 1]²`, and `pχ = 1` on the
  support of the concrete profile `cρ` (`pχ_one_of_cρ`).

With `cχ = 1` the gap conditions of `LawSepOuter` need only `h + K δ ≤ 5h/2` (`δ ≤ 3h/4` for
`K = 2`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open Set
open StatMech.Ising.Scaling.OffsetDerivsMove

/-- The smooth bump on `ℝ`: `1` on `[-1/2, 1/2]`, supported in `(-1, 1)`. -/
noncomputable def bump1 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem bump1_one {x : ℝ} (hx : |x| ≤ 1 / 2) : bump1 x = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx

theorem bump1_supp {x : ℝ} (hx : bump1 x ≠ 0) : |x| < 1 := by
  have h := ContDiffBump.support_eq (f := bump1) ▸ (Function.mem_support.2 hx)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h; exact h

theorem contDiff_bump1 (n : ℕ∞) : ContDiff ℝ n bump1 := ContDiffBump.contDiff _

/-- The derivative sequence of the bump. -/
noncomputable def bumpDerivs (i : ℕ) : ℝ → ℝ := iteratedDeriv i bump1

theorem bumpDerivs_zero : bumpDerivs 0 = bump1 := iteratedDeriv_zero

/-- **The bump is a `Cutoff1`** (the cutoff of the strip vectors). -/
theorem cutoff1_bumpDerivs : Cutoff1 bumpDerivs where
  deriv i _ x := by
    have hd : ContDiff ℝ (i + 1 : ℕ) bump1 := contDiff_bump1 _
    have h := (hd.differentiable_iteratedDeriv i
      (by exact_mod_cast Nat.lt_succ_self i)).differentiableAt (x := x)
    rw [bumpDerivs, bumpDerivs, iteratedDeriv_succ]
    exact h.hasDerivAt
  cont2 := (contDiff_bump1 2).continuous_iteratedDeriv 2 le_rfl
  supp x hx := by
    rw [bumpDerivs_zero]
    by_contra h
    exact absurd (bump1_supp h) (not_lt.2 hx.le)

/-- **The product offset cutoff** `pχ A = bump1 A.1 * bump1 A.2`. -/
noncomputable def pχ (A : ℝ × ℝ) : ℝ := bump1 A.1 * bump1 A.2

theorem pχ_eq_cutoff : pχ = fun A => bumpDerivs 0 A.1 * bumpDerivs 0 A.2 := by
  rw [bumpDerivs_zero]; rfl

theorem contDiff_pχ (n : ℕ∞) : ContDiff ℝ n pχ :=
  ((contDiff_bump1 n).comp contDiff_fst).mul ((contDiff_bump1 n).comp contDiff_snd)

theorem continuous_pχ : Continuous pχ := (contDiff_pχ 0).continuous

theorem pχ_supp {A : ℝ × ℝ} (h : pχ A ≠ 0) : |A.1| < 1 ∧ |A.2| < 1 :=
  ⟨bump1_supp (left_ne_zero_of_mul h), bump1_supp (right_ne_zero_of_mul h)⟩

theorem pχ_box {A : ℝ × ℝ} (h : pχ A ≠ 0) : A ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := pχ_supp h
  exact ⟨abs_le.1 h1.le, abs_le.1 h2.le⟩

theorem pχ_box32 {A : ℝ × ℝ} (h : pχ A ≠ 0) : |A.1| ≤ 3 / 2 ∧ |A.2| ≤ 3 / 2 := by
  obtain ⟨h1, h2⟩ := pχ_supp h
  exact ⟨by linarith, by linarith⟩

theorem pχ_one {A : ℝ × ℝ} (h1 : |A.1| ≤ 1 / 2) (h2 : |A.2| ≤ 1 / 2) : pχ A = 1 := by
  rw [pχ, bump1_one h1, bump1_one h2, one_mul]

/-- `pχ = 1` on the support of the concrete profile `cρ` (`hχ1`). -/
theorem pχ_one_of_cρ {p : ℝ × ℝ} (h : cρ p ≠ 0) : pχ p = 1 := by
  obtain ⟨h1, h2⟩ := cρ_supp h
  exact pχ_one h1.le h2.le

/-- The gap margin with `cχ = 1`, `K = 2`: `δ ≤ 3h/4`. -/
theorem gap_pχ {h δ : ℝ} (hδ : δ ≤ 3 / 4 * h) : h * 1 + 2 * δ ≤ 5 / 2 * h := by linarith

end StatMech.Ising.Scaling.Law.SepBlock
