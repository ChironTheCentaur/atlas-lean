/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MixedDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Rung D1: mixed-difference bounds bound the iterated derivatives of a smooth function

For a `C^∞` function `g : E → ℝ` and a point `x`, if
`|Δ_{h_1} ⋯ Δ_{h_m} g (x)| ≤ K ∏ ‖h_l‖` for all steps with `‖h_l‖ ≤ δ`, then
`‖D^m g (x)‖ ≤ K` (`norm_iteratedFDeriv_le_of_mdiff`).

Proof by induction on `m`, generalizing `g`: the bound for `g` at order `m + 1` is the bound for
`Δ_v g` at order `m` with constant `K ‖v‖` (`mdiff_snoc_eq`), so the induction hypothesis makes
`D^m g` Lipschitz at `x` with constant `K`, and `HasFDerivAt.le_of_lip'` bounds its derivative,
whose norm is that of `D^{m+1} g (x)` (`norm_fderiv_iteratedFDeriv`). No polarization is needed
because the differences are mixed.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepAnalytic

open Finset Metric Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Rung D1.** Mixed-difference bounds at `x` bound the iterated derivative at `x`. -/
theorem norm_iteratedFDeriv_le_of_mdiff :
    ∀ (m : ℕ) {g : E → ℝ} (_ : ContDiff ℝ ∞ g) {x : E} {K δ : ℝ} (_ : 0 ≤ K)
      (_ : 0 < δ),
      (∀ h : Fin m → E, (∀ l, ‖h l‖ ≤ δ) → |mdiff g h x| ≤ K * ∏ l, ‖h l‖) →
      ‖iteratedFDeriv ℝ m g x‖ ≤ K
  | 0, g, _, x, K, δ, _, _, hb => by
    simpa [norm_iteratedFDeriv_zero] using hb (fun _ => 0) (fun l => l.elim0)
  | m + 1, g, hg, x, K, δ, hK, hδ, hb => by
    -- the Lipschitz bound for `D^m g` at `x`
    have hlip : ∀ v : E, ‖v‖ ≤ δ →
        ‖iteratedFDeriv ℝ m g (x + v) - iteratedFDeriv ℝ m g x‖ ≤ K * ‖v‖ := by
      intro v hv
      have hgv : ContDiff ℝ ∞ (fun y => g (y + v) - g y) :=
        (hg.comp (contDiff_id.add contDiff_const)).sub hg
      have key := norm_iteratedFDeriv_le_of_mdiff m hgv (K := K * ‖v‖)
        (mul_nonneg hK (norm_nonneg v)) hδ (by
        intro h hh
        rw [← mdiff_snoc_eq]
        have hs : ∀ l, ‖(Fin.snoc h v : Fin (m + 1) → E) l‖ ≤ δ := by
          intro l
          refine Fin.lastCases ?_ (fun i => ?_) l
          · simpa using hv
          · simpa using hh i
        refine (hb _ hs).trans (le_of_eq ?_)
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring)
      have hm : ((m : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      have h1 : ContDiff ℝ m (fun y => g (y + v)) :=
        (hg.comp (contDiff_id.add contDiff_const)).of_le hm
      rw [show (fun y => g (y + v) - g y) = (fun y => g (y + v)) - g from rfl,
        iteratedFDeriv_sub_apply h1.contDiffAt (hg.of_le hm).contDiffAt,
        iteratedFDeriv_comp_add_right] at key
      exact key
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) x :=
      (hg.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top m)) x
    rw [← norm_fderiv_iteratedFDeriv]
    refine hdiff.hasFDerivAt.le_of_lip' hK ?_
    filter_upwards [ball_mem_nhds x hδ] with y hy
    have := hlip (y - x) (by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le)
    simpa using this

end StatMech.Ising.Scaling.SepAnalytic
