/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialPositivity

/-!
# Reducing `RadialGegenbauerPositivity` to one Gegenbauer-positive block

`Bootstrap3DRadialPositivity` names the Prop `RadialGegenbauerPositivity ℓ`: at every
non-resonant unitary point, **every** formal spin-`ℓ` Casimir solution with `levelSum 0 > 0` is
Gegenbauer positive. This module discharges the quantifier over formal solutions and leaves only
the existence of **one** Gegenbauer-positive solution, which is what the Hogervorst–Rychkov
argument (radial quantization, 2013 §4) supplies.

* `casTerm_pivot`, `casEqn_succ_pred`: the top-level part of the Casimir equation at
  `(n + 1, m - 1)` is `2 (C(Δ, ℓ) - C(Δ + n, j)) a n m` with `j = -m` (`m ≤ 0`) or
  `j = m - 1` (`m ≥ 1`), plus one more level-`n` term and terms of levels `n - 2, n - 4, n - 6`.
  So marching in `m` from the bottom of level `n` divides only by the Casimir gaps that
  `casimirResonant` excludes.
* `CasimirFormalBlock.eq_zero_of_nonresonant` (**uniqueness**): off resonances a formal solution
  with `a 0 (-ℓ) = 0` vanishes identically. Hence (`a_eq_mul_of_nonresonant`) any two formal
  solutions are proportional, with ratio read off from `a 0 (-ℓ)`.
* `GegenbauerPositiveBlockExists ℓ` (named Prop): at every non-resonant unitary point there is a
  Gegenbauer-positive formal solution with `levelSum 0 > 0`.
  `radialGegenbauerPositivity_of_exists`: it implies `RadialGegenbauerPositivity ℓ`;
  `radialGegenbauerPositivity_iff_exists`: the two are equivalent wherever some formal solution
  with `levelSum 0 > 0` exists.
* `RadialGramData` / `HRRadialGram ℓ`: the Hogervorst–Rychkov form of the remaining input. At
  level `n`, spin `j` the Legendre coefficient is `B_{n,j} = vᵀ G⁻¹ v` with `G` the positive
  definite Gram matrix of the level-`n` spin-`j` descendants and `v` their overlaps with the
  external pair. `RadialGramData.gegenbauerPositive`: such data make the block Gegenbauer
  positive; `hrRadialGram_iff`: `HRRadialGram ℓ` is equivalent to
  `GegenbauerPositiveBlockExists ℓ` (one direction with `1 × 1` Gram matrices), so it is the same
  input written the way the Hilbert-space argument produces it, not a weaker one.
* `bootstrap3d_ising_lambda7_hr_gap_and_nu_bound`: the `Λ = 7` bound of
  `Bootstrap3DRadialPositivity` from `HRRadialGram` in place of `RadialGegenbauerPositivity`.

## What is and is not proved

Proved: uniqueness of formal solutions off resonances and the reduction above, with no
hypothesis. Not proved: the existence of the Gegenbauer-positive block (equivalently of the
radial Gram data), i.e. that the true conformal block is a formal solution whose Legendre
coefficients are Gram norms. Note on the recursion route: written in the Legendre basis, the
cleared Casimir equation is the recursion
`2 (C(Δ + n, j) - C(Δ, ℓ)) B_{n,j} = (level n - 2) - (level n - 4) + (level n - 6)` whose three
transfer matrices have fixed signs (`-`, `+`, `-` as operators), so the right side is not
sign-definite and positivity does not follow from the recursion by induction (outside Lean,
exact-rational check in the P39-B scripts). The `casimirResonant` exclusion is exactly where
uniqueness can fail.
-/

@[expose] public section

open Set Filter Topology BigOperators Matrix

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Linearity and the top-level pivot of the Casimir equation -/

section Pivot

/-- `casTerm` is linear in the coefficient array. -/
theorem casTerm_sub_mul (Δ : ℝ) (ℓ : ℕ) (s p q c : ℝ) (a b : ℤ → ℤ → ℝ) (n m : ℤ) :
    casTerm Δ ℓ s p q (fun n m => a n m - c * b n m) n m =
      casTerm Δ ℓ s p q a n m - c * casTerm Δ ℓ s p q b n m := by
  unfold casTerm
  ring

/-- `casEqn` is linear in the coefficient array. -/
theorem casEqn_sub_mul (Δ : ℝ) (ℓ : ℕ) (c : ℝ) (a b : ℤ → ℤ → ℝ) (N m : ℤ) :
    casEqn Δ ℓ (fun n m => a n m - c * b n m) N m = casEqn Δ ℓ a N m - c * casEqn Δ ℓ b N m := by
  unfold casEqn
  simp only [casTerm_sub_mul]
  ring

/-- A `casTerm` of a vanishing coefficient vanishes. -/
theorem casTerm_eq_zero {Δ : ℝ} {ℓ : ℕ} {s p q : ℝ} {a : ℤ → ℤ → ℝ} {n m : ℤ}
    (h : a n m = 0) : casTerm Δ ℓ s p q a n m = 0 := by
  unfold casTerm
  rw [h, mul_zero]

/-- The pivot: the `(2, 4, 2)` term at `(n, m)` is `2 (C - (Δ + n)(Δ + n - 3) - m(m - 1)) a n m`. -/
theorem casTerm_pivot (Δ : ℝ) (ℓ : ℕ) (a : ℤ → ℤ → ℝ) (n m : ℤ) :
    casTerm Δ ℓ 2 4 2 a n m =
      2 * (casimir3d Δ ℓ - (Δ + n) * (Δ + n - 3) - (m : ℝ) * (m - 1)) * a n m := by
  unfold casTerm
  ring

/-- The Casimir equation at `(n + 1, m - 1)`: the pivot term at `(n, m)`, one more level-`n` term
at `(n, m - 2)`, and terms of levels `n - 2`, `n - 4`, `n - 6`. -/
theorem casEqn_succ_pred (Δ : ℝ) (ℓ : ℕ) (a : ℤ → ℤ → ℝ) (n m : ℤ) :
    casEqn Δ ℓ a (n + 1) (m - 1) =
      casTerm Δ ℓ 2 4 2 a n m + casTerm Δ ℓ (-2) 2 4 a n (m - 2) +
      casTerm Δ ℓ (-2) 4 (-2) a (n - 2) (m + 2) + casTerm Δ ℓ 2 (-2) 4 a (n - 2) (m - 4) +
      casTerm Δ ℓ 2 2 (-4) a (n - 4) (m + 2) + casTerm Δ ℓ (-2) (-4) 2 a (n - 4) (m - 4) +
      casTerm Δ ℓ (-2) (-2) (-4) a (n - 6) m + casTerm Δ ℓ 2 (-4) (-2) a (n - 6) (m - 2) := by
  have e1 : n + 1 - 1 = n := by ring
  have e2 : m - 1 + 1 = m := by ring
  have e3 : m - 1 - 1 = m - 2 := by ring
  have e4 : n + 1 - 3 = n - 2 := by ring
  have e5 : m - 1 + 3 = m + 2 := by ring
  have e6 : m - 1 - 3 = m - 4 := by ring
  have e7 : n + 1 - 5 = n - 4 := by ring
  have e8 : n + 1 - 7 = n - 6 := by ring
  unfold casEqn
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

/-- The pivot factor is a Casimir gap: if `m(m - 1) = j(j + 1)`, then
`C - (Δ + k)(Δ + k - 3) - m(m - 1) = C(Δ, ℓ) - C(Δ + k, j)`. -/
theorem pivot_eq_gap (Δ : ℝ) (ℓ k j : ℕ) (m : ℤ) (hj : (m : ℝ) * (m - 1) = (j : ℝ) * (j + 1)) :
    casimir3d Δ ℓ - (Δ + ((k : ℤ) : ℝ)) * (Δ + ((k : ℤ) : ℝ) - 3) - (m : ℝ) * (m - 1) =
      casimir3d Δ ℓ - casimir3d (Δ + k) j := by
  rw [hj]
  simp only [casimir3d, Int.cast_natCast]
  ring

/-- Off resonances the Casimir gap of a level-`k` degree-`j` term is nonzero (`j ≤ ℓ + k`; at
level `0` only `j < ℓ` is needed). -/
theorem gap_ne_zero {Δ : ℝ} {ℓ : ℕ} (hres : ¬ casimirResonant Δ ℓ) {k j : ℕ} (hj : j ≤ ℓ + k)
    (hk : k = 0 → j < ℓ) : casimir3d Δ ℓ - casimir3d (Δ + k) j ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hjl : (j : ℝ) + 1 ≤ ℓ := by exact_mod_cast hk rfl
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [casimir3d, Nat.cast_zero, add_zero]
    nlinarith
  · intro h
    exact hres ⟨k, j, hk1, hj, by linarith⟩

end Pivot

/-! ## B. Uniqueness of formal solutions off resonances -/

section Uniqueness

variable {Δ : ℝ} {ℓ : ℕ}

/-- `F - c G` as a formal block. -/
def CasimirFormalBlock.subMul (F G : CasimirFormalBlock Δ ℓ) (c : ℝ) : CasimirFormalBlock Δ ℓ where
  a := fun n m => F.a n m - c * G.a n m
  support := by
    intro n m h
    by_cases hF : F.a n m = 0
    · have hG : G.a n m ≠ 0 := by
        intro hG
        apply h
        rw [hF, hG, mul_zero, sub_zero]
      exact G.support n m hG
    · exact F.support n m hF
  eqn := by
    intro N m
    rw [casEqn_sub_mul, F.eqn, G.eqn, mul_zero, sub_zero]

/-- One step of the march: if level `k` vanishes below `m` and all lower levels vanish, then
`a k m = 0`, unless `k = 0` and `m = -ℓ` (the free normalisation). -/
theorem CasimirFormalBlock.march_step (hres : ¬ casimirResonant Δ ℓ) (G : CasimirFormalBlock Δ ℓ)
    (k : ℕ) (m : ℤ) (hlow : ∀ n' : ℤ, n' < k → ∀ m', G.a n' m' = 0)
    (hprev : G.a k (m - 2) = 0) (hm : -((ℓ : ℤ) + k) ≤ m) (hfree : ¬ (k = 0 ∧ m = -(ℓ : ℤ))) :
    G.a k m = 0 := by
  rcases le_or_gt m ((ℓ : ℤ) + k) with hmax | hmax
  swap
  · exact G.a_eq_zero (by omega)
  have heq := G.eqn ((k : ℤ) + 1) (m - 1)
  rw [casEqn_succ_pred, casTerm_eq_zero hprev,
    casTerm_eq_zero (hlow ((k : ℤ) - 2) (by omega) (m + 2)),
    casTerm_eq_zero (hlow ((k : ℤ) - 2) (by omega) (m - 4)),
    casTerm_eq_zero (hlow ((k : ℤ) - 4) (by omega) (m + 2)),
    casTerm_eq_zero (hlow ((k : ℤ) - 4) (by omega) (m - 4)),
    casTerm_eq_zero (hlow ((k : ℤ) - 6) (by omega) m),
    casTerm_eq_zero (hlow ((k : ℤ) - 6) (by omega) (m - 2)), casTerm_pivot] at heq
  simp only [add_zero] at heq
  -- the Casimir degree `j` attached to `m`
  obtain ⟨j, hj, hjle, hjk⟩ : ∃ j : ℕ, (m : ℝ) * (m - 1) = (j : ℝ) * (j + 1) ∧ j ≤ ℓ + k ∧
      (k = 0 → j < ℓ) := by
    rcases le_or_gt m 0 with hm0 | hm0
    · refine ⟨(-m).toNat, ?_, by omega, fun hk0 => by omega⟩
      have hc : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
        have : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hc]
      ring
    · refine ⟨(m - 1).toNat, ?_, by omega, fun hk0 => by omega⟩
      have hc : (((m - 1).toNat : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have : (((m - 1).toNat : ℕ) : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hc]
      ring
  rw [pivot_eq_gap Δ ℓ k j m hj] at heq
  have hgap := gap_ne_zero hres hjle hjk
  rcases mul_eq_zero.mp heq with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hgap)
  · exact h

/-- **Uniqueness.** Off resonances a formal solution with `a 0 (-ℓ) = 0` vanishes. -/
theorem CasimirFormalBlock.eq_zero_of_nonresonant (hres : ¬ casimirResonant Δ ℓ)
    (G : CasimirFormalBlock Δ ℓ) (h0 : G.a 0 (-(ℓ : ℤ)) = 0) (n m : ℤ) : G.a n m = 0 := by
  have key : ∀ k : ℕ, ∀ m, G.a k m = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hlow : ∀ n' : ℤ, n' < k → ∀ m', G.a n' m' = 0 := by
        intro n' hn' m'
        rcases lt_or_ge n' 0 with h | h
        · exact G.a_eq_zero (by omega)
        · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h
          exact ih i (by omega) m'
      have hm : ∀ t : ℕ, G.a k ((t : ℤ) - ((ℓ : ℤ) + k)) = 0 := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t iht =>
          by_cases hfree : k = 0 ∧ (t : ℤ) - ((ℓ : ℤ) + k) = -(ℓ : ℤ)
          · obtain ⟨rfl, h⟩ := hfree
            rw [h]
            exact_mod_cast h0
          refine G.march_step hres k _ hlow ?_ (by omega) hfree
          rcases lt_or_ge t 2 with ht | ht
          · exact G.a_eq_zero (by omega)
          · have := iht (t - 2) (by omega)
            have e : ((t - 2 : ℕ) : ℤ) - ((ℓ : ℤ) + k) = (t : ℤ) - ((ℓ : ℤ) + k) - 2 := by
              omega
            rwa [e] at this
      intro m
      rcases lt_or_ge m (-((ℓ : ℤ) + k)) with h | h
      · exact G.a_eq_zero (by omega)
      · have := hm (m + ((ℓ : ℤ) + k)).toNat
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this
  rcases lt_or_ge n 0 with h | h
  · exact G.a_eq_zero (by omega)
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact key k m

/-- Off resonances any two formal solutions are proportional:
`F = (F.a 0 (-ℓ) / G.a 0 (-ℓ)) G` whenever `G.a 0 (-ℓ) ≠ 0`. -/
theorem CasimirFormalBlock.a_eq_mul_of_nonresonant (hres : ¬ casimirResonant Δ ℓ)
    (F G : CasimirFormalBlock Δ ℓ) (hG : G.a 0 (-(ℓ : ℤ)) ≠ 0) (n m : ℤ) :
    F.a n m = (F.a 0 (-(ℓ : ℤ)) / G.a 0 (-(ℓ : ℤ))) * G.a n m := by
  have h := (F.subMul G (F.a 0 (-(ℓ : ℤ)) / G.a 0 (-(ℓ : ℤ)))).eq_zero_of_nonresonant hres
    (by
      change F.a 0 (-(ℓ : ℤ)) - F.a 0 (-(ℓ : ℤ)) / G.a 0 (-(ℓ : ℤ)) * G.a 0 (-(ℓ : ℤ)) = 0
      field_simp
      ring) n m
  change F.a n m - _ * G.a n m = 0 at h
  linarith

/-- Off resonances a formal solution with `levelSum 0 ≠ 0` has `a 0 (-ℓ) ≠ 0`. -/
theorem CasimirFormalBlock.a_zero_ne_zero (hres : ¬ casimirResonant Δ ℓ)
    (F : CasimirFormalBlock Δ ℓ) (h : F.levelSum 0 ≠ 0) : F.a 0 (-(ℓ : ℤ)) ≠ 0 := by
  intro h0
  apply h
  unfold CasimirFormalBlock.levelSum
  exact Finset.sum_eq_zero fun k _ => F.eq_zero_of_nonresonant hres h0 _ _

/-- Off resonances the level sums of two formal solutions are proportional with the same
ratio. -/
theorem CasimirFormalBlock.levelSum_eq_mul_of_nonresonant (hres : ¬ casimirResonant Δ ℓ)
    (F G : CasimirFormalBlock Δ ℓ) (hG : G.a 0 (-(ℓ : ℤ)) ≠ 0) (n : ℕ) :
    F.levelSum n = (F.a 0 (-(ℓ : ℤ)) / G.a 0 (-(ℓ : ℤ))) * G.levelSum n := by
  unfold CasimirFormalBlock.levelSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => F.a_eq_mul_of_nonresonant hres G hG _ _

end Uniqueness

/-! ## C. The reduction: one Gegenbauer-positive block suffices -/

section Reduction

/-- **Named Prop (existence form of Hogervorst–Rychkov).** At every non-resonant unitary point
there is a Gegenbauer-positive formal spin-`ℓ` solution with `levelSum 0 > 0` (the true block,
whose Legendre coefficients are squared norms in radial quantization). Not proved here. -/
def GegenbauerPositiveBlockExists (ℓ : ℕ) : Prop :=
  ∀ Δ : ℝ, ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) →
    ¬ casimirResonant Δ ℓ → ∃ F : CasimirFormalBlock Δ ℓ, 0 < F.levelSum 0 ∧ F.GegenbauerPositive

/-- Gegenbauer positivity is preserved by a positive multiple: if `F = c G` with `c ≥ 0`. -/
theorem CasimirFormalBlock.gegenbauerPositive_of_eq_mul {Δ : ℝ} {ℓ : ℕ}
    (F G : CasimirFormalBlock Δ ℓ) (c : ℝ) (hc : 0 ≤ c) (hFG : ∀ n m, F.a n m = c * G.a n m)
    (hG : G.GegenbauerPositive) : F.GegenbauerPositive := by
  intro n
  obtain ⟨B, hB, ha⟩ := hG n
  refine ⟨fun j => c * B j, fun j => mul_nonneg hc (hB j), fun m => ?_⟩
  rw [hFG, ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The reduction.** One Gegenbauer-positive block at each non-resonant unitary point gives
`RadialGegenbauerPositivity ℓ` (every formal solution with `levelSum 0 > 0`), by uniqueness. -/
theorem radialGegenbauerPositivity_of_exists {ℓ : ℕ} (h : GegenbauerPositiveBlockExists ℓ) :
    RadialGegenbauerPositivity ℓ := by
  intro Δ hunit hres F' h0'
  obtain ⟨F, hF0, hFP⟩ := h Δ hunit hres
  have hne := F.a_zero_ne_zero hres hF0.ne'
  have hsum := F'.levelSum_eq_mul_of_nonresonant hres F hne 0
  set c := F'.a 0 (-(ℓ : ℤ)) / F.a 0 (-(ℓ : ℤ)) with hc
  have hcpos : 0 < c := by
    by_contra hcn
    push Not at hcn
    have : c * F.levelSum 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcn hF0.le
    linarith
  exact F'.gegenbauerPositive_of_eq_mul F c hcpos.le
    (F'.a_eq_mul_of_nonresonant hres F hne) hFP

/-- Where some formal solution with `levelSum 0 > 0` exists at every non-resonant unitary point,
the named Prop of `Bootstrap3DRadialPositivity` and the existence form are equivalent. -/
theorem radialGegenbauerPositivity_iff_exists {ℓ : ℕ}
    (hex : ∀ Δ : ℝ, ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) →
      ¬ casimirResonant Δ ℓ → ∃ F : CasimirFormalBlock Δ ℓ, 0 < F.levelSum 0) :
    RadialGegenbauerPositivity ℓ ↔ GegenbauerPositiveBlockExists ℓ := by
  refine ⟨fun hRP Δ hunit hres => ?_, radialGegenbauerPositivity_of_exists⟩
  obtain ⟨F, hF⟩ := hex Δ hunit hres
  exact ⟨F, hF, hRP Δ hunit hres F hF⟩

end Reduction

/-! ## D. The radial-quantization Gram form of the remaining input -/

section Gram

/-- `vᵀ G⁻¹ v ≥ 0` for a positive definite real Gram matrix `G`. -/
theorem dotProduct_inv_mulVec_nonneg {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) (hG : G.PosDef)
    (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ (G⁻¹ *ᵥ v) := by
  have h := hG.inv.posSemidef.dotProduct_mulVec_nonneg v
  simpa using h

/-- **Radial-quantization Gram data** for a formal block (Hogervorst–Rychkov 2013 §4): at level
`n` and Gegenbauer degree `j`, `dim n j` descendant states with positive definite Gram matrix
`gram n j` (unitarity) and overlaps `overlap n j` with the external pair, such that the level-`n`
row of the block is `∑_j (vᵀ G⁻¹ v) · legCoeff j` (completeness in radial quantization). -/
structure RadialGramData (Δ : ℝ) (ℓ : ℕ) where
  /-- The formal block. -/
  block : CasimirFormalBlock Δ ℓ
  /-- Normalisation `levelSum 0 > 0`. -/
  levelSum_pos : 0 < block.levelSum 0
  /-- Number of level-`n`, degree-`j` descendant states. -/
  dim : ℕ → ℕ → ℕ
  /-- Their Gram matrix. -/
  gram : ∀ n j, Matrix (Fin (dim n j)) (Fin (dim n j)) ℝ
  /-- Unitarity: the Gram matrix is positive definite. -/
  gram_posDef : ∀ n j, (gram n j).PosDef
  /-- Overlaps with the external pair. -/
  overlap : ∀ n j, Fin (dim n j) → ℝ
  /-- Completeness: Legendre coefficient `B_{n,j} = vᵀ G⁻¹ v`. -/
  row : ∀ (n : ℕ) (m : ℤ), block.a n m =
    ∑ j ∈ Finset.range (ℓ + n + 1), (overlap n j ⬝ᵥ ((gram n j)⁻¹ *ᵥ overlap n j)) * legCoeff j m

/-- Gram data make the block Gegenbauer positive. -/
theorem RadialGramData.gegenbauerPositive {Δ : ℝ} {ℓ : ℕ} (D : RadialGramData Δ ℓ) :
    D.block.GegenbauerPositive := fun n =>
  ⟨fun j => D.overlap n j ⬝ᵥ ((D.gram n j)⁻¹ *ᵥ D.overlap n j),
    fun j => dotProduct_inv_mulVec_nonneg _ (D.gram_posDef n j) _, D.row n⟩

/-- **Named Prop (Gram form of Hogervorst–Rychkov).** Radial-quantization Gram data exist at
every non-resonant unitary point. Not proved here. -/
def HRRadialGram (ℓ : ℕ) : Prop :=
  ∀ Δ : ℝ, ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) →
    ¬ casimirResonant Δ ℓ → Nonempty (RadialGramData Δ ℓ)

/-- A Gegenbauer-positive block has `1 × 1` Gram data (`G = 1`, `v = √B`). -/
theorem CasimirFormalBlock.nonempty_radialGramData {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (h0 : 0 < F.levelSum 0) (hF : F.GegenbauerPositive) : Nonempty (RadialGramData Δ ℓ) := by
  choose B hB ha using hF
  refine ⟨⟨F, h0, fun _ _ => 1, fun _ _ => 1, fun _ _ => PosDef.one,
    fun n j _ => Real.sqrt (B n j), fun n m => ?_⟩⟩
  rw [ha n m]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [dotProduct, Real.mul_self_sqrt (hB n j)]

/-- The Gram form and the existence form of the remaining input are equivalent. -/
theorem hrRadialGram_iff (ℓ : ℕ) : HRRadialGram ℓ ↔ GegenbauerPositiveBlockExists ℓ := by
  constructor
  · intro h Δ hunit hres
    obtain ⟨D⟩ := h Δ hunit hres
    exact ⟨D.block, D.levelSum_pos, D.gegenbauerPositive⟩
  · intro h Δ hunit hres
    obtain ⟨F, h0, hF⟩ := h Δ hunit hres
    exact F.nonempty_radialGramData h0 hF

/-- `HRRadialGram ℓ` gives `RadialGegenbauerPositivity ℓ`. -/
theorem radialGegenbauerPositivity_of_hrRadialGram {ℓ : ℕ} (h : HRRadialGram ℓ) :
    RadialGegenbauerPositivity ℓ :=
  radialGegenbauerPositivity_of_exists ((hrRadialGram_iff ℓ).mp h)

/-- **Headline (`Δ_ε < 1.46`, `ν < 0.6494`) from the Gram form:** as
`bootstrap3d_ising_lambda7_rp_gap_and_nu_bound`, with `HRRadialGram ℓ` (one block's Gram data
per point) in place of `RadialGegenbauerPositivity ℓ` (a statement about every formal
solution). -/
theorem bootstrap3d_ising_lambda7_hr_gap_and_nu_bound
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ) (hG : ∀ ℓ : ℕ, HRRadialGram ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_rp_gap_and_nu_bound hP
    (fun ℓ => radialGegenbauerPositivity_of_hrRadialGram (hG ℓ)) S

end Gram

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
