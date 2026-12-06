/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AsymmetricESS
public import Domains.Biology.Dynamics.ReplicatorStability
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Bishop–Cannings theorem and Haigh's condition for matrix-game ESSs

Proves the Bishop–Cannings support-exclusion theorem, Haigh's negative-definiteness condition on
the support subspace, and Taylor–Jonker's converse for regular Nash equilibria.

## Main results

* `not_isESS_of_support_subset`: no mixed strategy `q ≠ p` with support contained in the support
  of an ESS `p` can itself be an ESS (Bishop and Cannings 1976, 1978).
* `haigh_condition`: if `p` is an ESS, then `x ⬝ᵥ (A *ᵥ x) < 0` for every nonzero `x` summing to
  `0` with support inside the support of `p` (Haigh 1975; Taylor and Jonker 1978).
* `isESS_of_regular`: a regular Nash equilibrium satisfying Haigh's condition is an ESS
  (Taylor and Jonker 1978).

Sources: D. T. Bishop and C. Cannings, Adv. Appl. Probab. 8 (1976) 616–621; J. Theor. Biol. 70
(1978) 85–124; J. Haigh, Adv. Appl. Probab. 7 (1975) 8–11; P. D. Taylor and L. B. Jonker, Math.
Biosci. 40 (1978) 145–156.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.BishopCanningsWanted

open Matrix
open MathlibExt.Biology.Dynamics.Replicator (IsESS IsNash)
open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed)

private lemma mulVec_le_of_isNash {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : IsNash A p) (j : ι) : (A *ᵥ p) j ≤ p ⬝ᵥ (A *ᵥ p) := by
  classical
  have hj : (∀ i, 0 ≤ (Pi.single j (1 : ℝ) : ι → ℝ) i) ∧
      ∑ i, (Pi.single j (1 : ℝ) : ι → ℝ) i = 1 :=
    ⟨fun i => by by_cases h : i = j <;> simp [h], by simp⟩
  simpa [single_dotProduct] using hp.2 (Pi.single j 1) hj

private lemma mulVec_eq_of_isNash_of_pos {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : IsNash A p) {i : ι} (hi : 0 < p i) : (A *ᵥ p) i = p ⬝ᵥ (A *ᵥ p) := by
  have hle : ∀ j, (A *ᵥ p) j ≤ p ⬝ᵥ (A *ᵥ p) := mulVec_le_of_isNash hp
  have hsum : ∑ j, p j * ((A *ᵥ p) j - p ⬝ᵥ (A *ᵥ p)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.1.2, one_mul]
    exact sub_self _
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hp.1.1 j) (sub_nonpos.mpr (hle j))).mp hsum i
    (Finset.mem_univ i)
  rcases mul_eq_zero.mp h0 with hp0 | hsub0
  · exact absurd hp0 hi.ne'
  · exact sub_eq_zero.mp hsub0

/-- **No nested ESS supports.** Let `A` be a real square matrix indexed by a finite type and `p` an
ESS. If `q` is a mixed strategy (`IsMixed q`) with `q ≠ p` whose support is contained in the
support of `p` (`qᵢ > 0 → pᵢ > 0` for every `i`), then `q` is not an ESS.

Sources: Bishop and Cannings (1976); Bishop and Cannings (1978), Theorem 3. -/
public theorem not_isESS_of_support_subset {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (p q : ι → ℝ) (hp : IsESS A p) (hq : IsMixed q) (hne : q ≠ p)
    (hsupp : ∀ i, 0 < q i → 0 < p i) :
    ¬ IsESS A q := by
  have hqAp : q ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (A *ᵥ p) := by
    have hterm : ∀ i, q i * (A *ᵥ p) i = q i * (p ⬝ᵥ (A *ᵥ p)) := by
      intro i
      rcases eq_or_lt_of_le (hq.1 i) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · rw [mulVec_eq_of_isNash_of_pos hp.isNash (hsupp i hpos)]
    change ∑ i, q i * (A *ᵥ p) i = p ⬝ᵥ (A *ᵥ p)
    simp_rw [hterm]
    rw [← Finset.sum_mul, hq.2, one_mul]
  have hstrict : q ⬝ᵥ (A *ᵥ q) < p ⬝ᵥ (A *ᵥ q) := by
    rcases hp.2 q hq hne with hlt | ⟨_, hlt⟩
    · exact absurd hqAp hlt.ne
    · exact hlt
  intro hq_ess
  have hnash := hq_ess.isNash.2 p hp.1
  linarith

/-- **Haigh's condition.** Let `A` be a real square matrix indexed by a finite type and `p` an ESS.
Then `xᵀ A x < 0` for every `x ≠ 0` with `∑ xᵢ = 0` whose support is contained in the support of
`p` (`xᵢ ≠ 0 → pᵢ > 0` for every `i`).

Sources: Haigh (1975); Taylor and Jonker (1978). -/
public theorem haigh_condition {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (p : ι → ℝ)
    (hp : IsESS A p) (x : ι → ℝ) (hx : x ≠ 0) (hsum : ∑ i, x i = 0)
    (hsupp : ∀ i, x i ≠ 0 → 0 < p i) :
    x ⬝ᵥ (A *ᵥ x) < 0 := by
  classical
  let S : Finset ι := Finset.univ.filter fun i => x i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hx
    ext i
    by_contra hxi
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  let δ : ℝ := S.inf' hS_ne p
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun i hi =>
    hsupp i (Finset.mem_filter.mp hi).2
  let M : ℝ := ∑ i, |x i|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  have h1M_pos : 0 < 1 + M := by linarith
  let ε : ℝ := δ / (1 + M)
  have hε_pos : 0 < ε := div_pos hδ_pos h1M_pos
  let q : ι → ℝ := p + ε • x
  have hq_mix : IsMixed q := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hxi : x i = 0
      · simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxi, mul_zero, add_zero]
        exact hp.1.1 i
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        have hδle : δ ≤ p i := Finset.inf'_le p hiS
        have habs_le : |x i| ≤ M :=
          Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
            (Finset.mem_univ i)
        have hεx_le : ε * |x i| ≤ δ := by
          dsimp only [ε]
          rw [div_mul_eq_mul_div, div_le_iff₀ h1M_pos]
          nlinarith
        have hneg : -|x i| ≤ x i := neg_abs_le (x i)
        change 0 ≤ p i + ε * x i
        nlinarith
    · simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp.1.2, hsum, mul_zero, add_zero]
  have hq_ne : q ≠ p := by
    intro hqp
    apply hx
    ext i
    have hi : p i + ε * x i = p i := congr_fun hqp i
    have hmul : ε * x i = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hε_pos.ne'
  have hxAp : x ⬝ᵥ (A *ᵥ p) = 0 := by
    have hterm : ∀ i, x i * (A *ᵥ p) i = x i * (p ⬝ᵥ (A *ᵥ p)) := by
      intro i
      by_cases hxi : x i = 0
      · rw [hxi, zero_mul, zero_mul]
      · rw [mulVec_eq_of_isNash_of_pos hp.isNash (hsupp i hxi)]
    change ∑ i, x i * (A *ᵥ p) i = 0
    simp_rw [hterm]
    rw [← Finset.sum_mul, hsum, zero_mul]
  have hqAp : q ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (A *ᵥ p) := by
    dsimp only [q]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hxAp, mul_zero, add_zero]
  have hstrict : q ⬝ᵥ (A *ᵥ q) < p ⬝ᵥ (A *ᵥ q) := by
    rcases hp.2 q hq_mix hq_ne with hlt | ⟨_, hlt⟩
    · exact absurd hqAp hlt.ne
    · exact hlt
  have hexpand : q ⬝ᵥ (A *ᵥ q) - p ⬝ᵥ (A *ᵥ q) = ε ^ 2 * (x ⬝ᵥ (A *ᵥ x)) := by
    have hsub : q - p = ε • x := by
      ext i
      simp [q]
    rw [← sub_dotProduct, hsub, smul_dotProduct, smul_eq_mul]
    dsimp only [q]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hxAp, zero_add]
    ring
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  nlinarith

/-- **Regular ESS.** Let `A` be a real square matrix indexed by a finite type and `p` a mixed
strategy (`IsMixed p`) such that (1) every pure strategy in the support earns
`(A p)ᵢ = pᵀ A p`; (2) every pure strategy outside the support earns `(A p)ⱼ < pᵀ A p`; and
(3) `xᵀ A x < 0` for every `x ≠ 0` with `∑ xᵢ = 0` and support in the support of `p`. Then `p` is
an ESS.

Source: Taylor and Jonker (1978). -/
public theorem isESS_of_regular {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (p : ι → ℝ)
    (hp : IsMixed p) (heq : ∀ i, 0 < p i → (A *ᵥ p) i = p ⬝ᵥ (A *ᵥ p))
    (hlt : ∀ j, p j = 0 → (A *ᵥ p) j < p ⬝ᵥ (A *ᵥ p))
    (hneg : ∀ x : ι → ℝ, x ≠ 0 → ∑ i, x i = 0 → (∀ i, x i ≠ 0 → 0 < p i) →
      x ⬝ᵥ (A *ᵥ x) < 0) :
    IsESS A p := by
  refine ⟨hp, fun q hq hne => ?_⟩
  have hdiff : p ⬝ᵥ (A *ᵥ p) - q ⬝ᵥ (A *ᵥ p) =
      ∑ i, q i * (p ⬝ᵥ (A *ᵥ p) - (A *ᵥ p) i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
    rfl
  have hterm_nonneg : ∀ i ∈ Finset.univ, 0 ≤ q i * (p ⬝ᵥ (A *ᵥ p) - (A *ᵥ p) i) := by
    intro i _
    rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
    · exact mul_nonneg (hq.1 i) (sub_nonneg.mpr (hlt i h0.symm).le)
    · rw [heq i hpos, sub_self, mul_zero]
  by_cases hout : ∃ j, p j = 0 ∧ 0 < q j
  · obtain ⟨j, hpj, hqj⟩ := hout
    have hpos : 0 < ∑ i, q i * (p ⬝ᵥ (A *ᵥ p) - (A *ᵥ p) i) :=
      Finset.sum_pos' hterm_nonneg ⟨j, Finset.mem_univ j,
        mul_pos hqj (sub_pos.mpr (hlt j hpj))⟩
    exact Or.inl (by linarith)
  · push Not at hout
    have hq0_of_p0 : ∀ j, p j = 0 → q j = 0 := fun j hpj =>
      le_antisymm (hout j hpj) (hq.1 j)
    have hqAp : q ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (A *ᵥ p) := by
      have hzero : ∑ i, q i * (p ⬝ᵥ (A *ᵥ p) - (A *ᵥ p) i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
        · rw [hq0_of_p0 i h0.symm, zero_mul]
        · rw [heq i hpos, sub_self, mul_zero]
      linarith
    let x : ι → ℝ := q - p
    have hx_ne : x ≠ 0 := sub_ne_zero.mpr hne
    have hx_sum : ∑ i, x i = 0 := by
      simp only [x, Pi.sub_apply, Finset.sum_sub_distrib, hq.2, hp.2, sub_self]
    have hx_supp : ∀ i, x i ≠ 0 → 0 < p i := by
      intro i hxi
      rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
      · exfalso
        apply hxi
        change q i - p i = 0
        rw [hq0_of_p0 i h0.symm, ← h0, sub_self]
      · exact hpos
    have hxAx : x ⬝ᵥ (A *ᵥ x) < 0 := hneg x hx_ne hx_sum hx_supp
    have hq_eq : q = p + x := by
      ext i
      simp [x]
    have hxAp : x ⬝ᵥ (A *ᵥ p) = 0 := by
      dsimp only [x]
      rw [sub_dotProduct, hqAp, sub_self]
    have hqq : q ⬝ᵥ (A *ᵥ q) - p ⬝ᵥ (A *ᵥ q) = x ⬝ᵥ (A *ᵥ x) := by
      rw [← sub_dotProduct]
      change x ⬝ᵥ (A *ᵥ q) = x ⬝ᵥ (A *ᵥ x)
      rw [hq_eq, Matrix.mulVec_add, dotProduct_add, hxAp, zero_add]
    exact Or.inr ⟨hqAp, by linarith⟩

end WantedExt.Biology.Ecology.BishopCanningsWanted
