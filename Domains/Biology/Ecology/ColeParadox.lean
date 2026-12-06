/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cole's paradox: an annual with `b + 1` offspring matches an immortal perennial with `b`

Cole (1954) compares two life histories under discrete annual breeding, maturity at age one,
and no mortality at any age. A semelparous annual leaving `B` offspring has growth factor
`λ = B` (`r = ln B`), while an immortal iteroparous perennial leaving `b` offspring every year
satisfies the discrete Euler–Lotka equation `∑_{x ≥ 1} b λ^{-x} = 1`.

## Main statements

* `perennial_hasSum_iff`: for `b > 0` and `λ > 0`, `∑_{x ≥ 1} b λ^{-x} = 1` iff `λ = b + 1`.
* `log_annual_eq_log_perennial_iff`: for `B, b, λ > 0` solving the perennial Euler–Lotka equation,
  `ln B = ln λ` iff `B = b + 1`.

## References

* L. C. Cole, "The population consequences of life history phenomena", Q. Rev. Biol. 29 (1954)
  103–137, pp. 117–119, eqs. (21), (23), (24).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.ColeParadoxWanted

/-- **Growth factor of the immortal perennial** (Cole 1954, eq. (23)). For `b > 0` offspring
per year and `λ > 0`, the discrete Euler–Lotka equation `∑_{x ≥ 1} b λ^{-x} = 1` holds (as a
convergent series) if and only if `λ = b + 1`.

Source: Cole (1954), p. 118, eq. (23). -/
public theorem perennial_hasSum_iff {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) :
    HasSum (fun x : ℕ => b * lam⁻¹ ^ (x + 1)) 1 ↔ lam = b + 1 := by
  have hrew : ∀ x : ℕ, b * lam⁻¹ ^ (x + 1) = (b * lam⁻¹) * lam⁻¹ ^ x := fun x => by
    rw [pow_succ]
    ring
  constructor
  · intro h
    have hlam_inv_nonneg : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam.le
    have hsum_mul : Summable (fun x : ℕ => (b * lam⁻¹) * lam⁻¹ ^ x) :=
      h.summable.congr hrew
    have hblam_ne : b * lam⁻¹ ≠ 0 := mul_ne_zero hb.ne' (inv_ne_zero hlam.ne')
    have hsum_geom : Summable (fun x : ℕ => lam⁻¹ ^ x) :=
      (summable_mul_left_iff hblam_ne).mp hsum_mul
    have hlt : lam⁻¹ < 1 := by
      have hnorm : ‖lam⁻¹‖ < 1 := summable_geometric_iff_norm_lt_one.mp hsum_geom
      rwa [Real.norm_of_nonneg hlam_inv_nonneg] at hnorm
    have hgeom : HasSum (fun x : ℕ => b * lam⁻¹ ^ (x + 1)) ((b * lam⁻¹) * (1 - lam⁻¹)⁻¹) :=
      ((hasSum_geometric_of_lt_one hlam_inv_nonneg hlt).mul_left (b * lam⁻¹)).congr_fun hrew
    have heq : (b * lam⁻¹) * (1 - lam⁻¹)⁻¹ = 1 := hgeom.unique h
    have hsub : 1 - lam⁻¹ ≠ 0 := by linarith
    have h1 : b * lam⁻¹ = 1 - lam⁻¹ := by
      have := congrArg (· * (1 - lam⁻¹)) heq
      rwa [mul_assoc, inv_mul_cancel₀ hsub, mul_one, one_mul] at this
    have h2 : b = lam - 1 := by
      have := congrArg (· * lam) h1
      simp only [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hlam.ne', mul_one] at this
      exact this
    linarith
  · rintro rfl
    have hlam_inv_nonneg : 0 ≤ (b + 1)⁻¹ := inv_nonneg.mpr (by linarith)
    have hlt : (b + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgeom : HasSum (fun x : ℕ => b * (b + 1)⁻¹ ^ (x + 1))
        ((b * (b + 1)⁻¹) * (1 - (b + 1)⁻¹)⁻¹) :=
      ((hasSum_geometric_of_lt_one hlam_inv_nonneg hlt).mul_left (b * (b + 1)⁻¹)).congr_fun hrew
    have h1 : (b + 1 : ℝ) ≠ 0 := by linarith
    have hsub : (1 : ℝ) - (b + 1)⁻¹ = b * (b + 1)⁻¹ := by
      calc (1 : ℝ) - (b + 1)⁻¹
          = (b + 1) * (b + 1)⁻¹ - (b + 1)⁻¹ := by rw [mul_inv_cancel₀ h1]
        _ = b * (b + 1)⁻¹ := by ring
    have hval : (b * (b + 1)⁻¹) * (1 - (b + 1)⁻¹)⁻¹ = 1 := by
      rw [hsub, mul_inv_cancel₀ (mul_ne_zero hb.ne' (inv_ne_zero h1))]
    rwa [hval] at hgeom

/-- **Cole's paradox** (Cole 1954, pp. 117–118). Let the annual have growth factor `B > 0` and
the immortal perennial with `b > 0` offspring per year have growth factor `λ > 0` solving
`∑_{x ≥ 1} b λ^{-x} = 1`. Then the two intrinsic rates agree, `ln B = ln λ`, if and only if
`B = b + 1`.

Source: Cole (1954), pp. 117–118, eqs. (21), (23). -/
public theorem log_annual_eq_log_perennial_iff {B b lam : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hlam : 0 < lam) (hper : HasSum (fun x : ℕ => b * lam⁻¹ ^ (x + 1)) 1) :
    Real.log B = Real.log lam ↔ B = b + 1 := by
  have hlam_eq : lam = b + 1 := (perennial_hasSum_iff hb hlam).mp hper
  rw [Real.log_injOn_pos.eq_iff hB hlam, hlam_eq]

end WantedExt.Biology.Ecology.ColeParadoxWanted
