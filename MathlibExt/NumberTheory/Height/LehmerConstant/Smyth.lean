/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.LehmerConstant

import MathlibExt.NumberTheory.Height.LehmerConstant.SmythBridge
import MathlibExt.NumberTheory.Height.LehmerConstant.SmythMeasure
import Mathlib.Tactic

@[expose] public section

/-!
# Smyth's theorem for nonreciprocal polynomials

A nonreciprocal integer polynomial with nonzero constant term has Mahler measure at least
`θ₀ = M(X ^ 3 - X - 1) = 1.3247…`, the plastic number (Smyth 1971).

The proof has three parts.
* Reductions (`SmythMeasure`): if `|lc f| ≥ 2` or `|f(0)| ≥ 2` then `M(f) ≥ 2 > θ₀`, and
  `M(X ^ 3 - X - 1) = θ₀`.
* The bridge (`SmythBridge.data_of_poly`): for `|lc f| = |f(0)| = 1`, the Blaschke-type
  functions built from the roots of `f` give Smyth's coefficient data with `t = 1 / M(f)`.
* The coefficient inequalities (`SmythCore.Data.main`): such data force `t ^ 2 + t ^ 3 ≤ 1`,
  that is `M(f) ≥ θ₀`.
-/

namespace MathlibExt.NumberTheory.LehmerConstant

open Polynomial

/-- **Smyth's theorem for nonreciprocal polynomials.** Let $f \in \mathbb{Z}[X]$ be an integer
polynomial that is not reciprocal and whose constant term $f(0)$ is nonzero. Then the Mahler
measure of $f$ is at least the Mahler measure of Smyth's polynomial $X^3 - X - 1$.

Source: Smyth (1971), as quoted in the catalogue: a nonreciprocal
integer polynomial with nonzero constant term has Mahler measure at
least that of `X^3 - X - 1` (the plastic number `1.324717...`). -/
theorem smyth1971Nonreciprocal (f : Polynomial ℤ)
    (hf : ¬ IsReciprocal f) (hf0 : Polynomial.eval 0 f ≠ 0) :
    intMahlerMeasure smythPolynomial ≤ intMahlerMeasure f := by
  obtain ⟨θ, ⟨h1, h2⟩, hθ⟩ := SmythMeasure.exists_root
  rw [SmythMeasure.intMahlerMeasure_smythPolynomial h1 h2 hθ]
  have hfne : f ≠ 0 := by rintro rfl; simp at hf0
  have hM1 := one_le_intMahlerMeasure hfne
  by_cases hlc : |f.leadingCoeff| = 1
  · by_cases h0 : |f.eval 0| = 1
    · obtain ⟨c, d, a, D⟩ := SmythBridge.data_of_poly f hlc h0 hf
      exact SmythMeasure.le_of_inv_bound h1 hθ hM1 (by simpa [one_div] using D.main)
    · have h2' : (2 : ℝ) ≤ |((f.eval 0 : ℤ) : ℝ)| := by
        have : 2 ≤ |f.eval 0| := by have := Int.one_le_abs hf0; omega
        exact_mod_cast this
      linarith [SmythMeasure.abs_eval_zero_le f]
  · have hl0 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hfne
    have h2' : (2 : ℝ) ≤ ‖f.leadingCoeff‖ := by
      have : 2 ≤ |f.leadingCoeff| := by have := Int.one_le_abs hl0; omega
      rw [Int.norm_eq_abs]; exact_mod_cast this
    have hl : ‖f.leadingCoeff‖ ≤ intMahlerMeasure f :=
      Polynomial.leadingCoeff_le_mapMahlerMeasure _ _ Complex.isometry_intCast
    linarith

end MathlibExt.NumberTheory.LehmerConstant
