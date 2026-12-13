/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.BoundedUniversalHashing
public import CSLibExt.Security.QuantitativeInformationFlow
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Real.Sqrt
import CSLibExt.Crypto.RandomnessExtraction.LeftoverHash
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leftover hash lemma

Proves the multi-source leftover hash lemma (Boneh and Shoup, *A Graduate Course in Applied
Cryptography*, version 0.6, Theorem 8.11): for a `(1 + α) / |T|`-bounded universal hash function
`H : K → S → T` and `m` mutually independent sources with guessing probability at most `γ`, the
statistical distance between `(k, H(k, s₁), …, H(k, sₘ))` and the uniform distribution on
`K × Tᵐ` is at most `(m / 2) * √(|T| * γ + α)`.

The single-source case bounds the `L¹` distance via Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`)
and the second-moment collision expansion; the `m`-source case follows by induction on `m` using
two applications of the data-processing inequality (`Cslib.Probability.PMF.dist_bind_le`).
-/

@[expose] public section

namespace Cslib.Crypto.LeftoverHash

open Cslib.Crypto.BoundedUniversalHashing
open Cslib.Security.QuantitativeInformationFlow
open scoped Cslib.Probability.PMF ENNReal

section Helpers

private lemma pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h1 : (∑ a : α, p a) = 1 := by simpa using p.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_sum fun a _ => p.apply_ne_top a, ENNReal.toReal_one] at h2

private lemma hashJoint1_apply_toReal {K S T : Type*} [Fintype K] [Nonempty K] [Fintype S]
    [DecidableEq T] (H : K → S → T) (μ : PMF S) (k : K) (t : T) :
    (((Cslib.Probability.PMF.uniformOfFintype K).bind fun k' =>
        μ.map fun s => (k', H k' s)) (k, t)).toReal =
      (Fintype.card K : ℝ)⁻¹ * ∑ s : S, if H k s = t then (μ s).toReal else 0 := by
  classical
  have hbind :
      ((Cslib.Probability.PMF.uniformOfFintype K).bind fun k' =>
          μ.map fun s => (k', H k' s)) (k, t) =
        (Fintype.card K : ℝ≥0∞)⁻¹ * ∑ s : S, if H k s = t then μ s else 0 := by
    rw [PMF.bind_apply, tsum_eq_single k]
    · rw [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [eq_comm]
    · intro k' hk'
      have h0 : (μ.map fun s => (k', H k' s)) (k, t) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun s _ => by
          have : (k, t) ≠ (k', H k' s) := fun h => hk' (congrArg Prod.fst h).symm
          simp [this]
      rw [h0, mul_zero]
  rw [hbind, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun s _ => by
      split_ifs <;> [exact μ.apply_ne_top s; exact ENNReal.zero_ne_top]]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

private lemma collisionProbability_self {K S T : Type*} [Fintype K] [Nonempty K]
    (H : K → S → T) (s : S) : collisionProbability H s s = 1 := by
  unfold collisionProbability
  have hcard : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hcard]

private lemma sum_hashJoint1_sq {K S T : Type*} [Fintype K] [Nonempty K] [Fintype S] [Fintype T]
    (H : K → S → T) (μ : PMF S) :
    ∑ x : K × T,
        (((Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
            μ.map fun s => (k, H k s)) x).toReal ^ 2 =
      (Fintype.card K : ℝ)⁻¹ * ∑ s₁ : S, ∑ s₂ : S,
        (μ s₁).toReal * (μ s₂).toReal * collisionProbability H s₁ s₂ := by
  classical
  rw [Fintype.sum_prod_type]
  have hinner : ∀ k : K,
      ∑ t : T, (((Cslib.Probability.PMF.uniformOfFintype K).bind fun k' =>
          μ.map fun s => (k', H k' s)) (k, t)).toReal ^ 2 =
        ((Fintype.card K : ℝ)⁻¹) ^ 2 *
          ∑ s₁ : S, ∑ s₂ : S, if H k s₁ = H k s₂ then (μ s₁).toReal * (μ s₂).toReal else 0 := by
    intro k
    have h1 : ∀ t : T,
        (((Cslib.Probability.PMF.uniformOfFintype K).bind fun k' =>
            μ.map fun s => (k', H k' s)) (k, t)).toReal ^ 2 =
          ((Fintype.card K : ℝ)⁻¹) ^ 2 *
            ∑ s₁ : S, (if H k s₁ = t then (μ s₁).toReal else 0) *
              ∑ s₂ : S, if H k s₂ = t then (μ s₂).toReal else 0 := by
      intro t
      rw [hashJoint1_apply_toReal, mul_pow,
        sq (∑ s : S, if H k s = t then (μ s).toReal else 0), Finset.sum_mul]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_eq_single (H k s₁)]
    · simp only [ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      by_cases heq : H k s₁ = H k s₂
      · simp [heq]
      · simp [heq, Ne.symm heq]
    · intro t _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ s₁ : S, ∑ k : K, ∑ s₂ : S,
          if H k s₁ = H k s₂ then (μ s₁).toReal * (μ s₂).toReal else 0) =
        ∑ s₁ : S, ∑ s₂ : S,
          (μ s₁).toReal * (μ s₂).toReal *
            ((Finset.univ.filter fun k : K => H k s₁ = H k s₂).card : ℝ) := by
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  have hK : ((Fintype.card K : ℝ)⁻¹) ^ 2 = (Fintype.card K : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ :=
    sq _
  rw [hK, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  unfold collisionProbability
  simp only [div_eq_mul_inv]
  ring

private lemma leftoverHash_one {K S T : Type*} [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]
    [Fintype T] [Nonempty T] (H : K → S → T) (α γ : ℝ)
    (hH : IsBoundedUniversal H ((1 + α) / Fintype.card T)) (μ : PMF S)
    (hγ : vulnerability μ ≤ γ) :
    dist ((Cslib.Probability.PMF.uniformOfFintype K).bind fun k => μ.map fun s => (k, H k s))
      (Cslib.Probability.PMF.uniformOfFintype (K × T)) ≤
      1 / 2 * Real.sqrt (Fintype.card T * γ + α) := by
  classical
  let P : PMF (K × T) :=
    (Cslib.Probability.PMF.uniformOfFintype K).bind fun k => μ.map fun s => (k, H k s)
  let U : PMF (K × T) := Cslib.Probability.PMF.uniformOfFintype (K × T)
  have hK_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hKT_pos : (0 : ℝ) < (Fintype.card K : ℝ) * (Fintype.card T : ℝ) :=
    mul_pos hK_pos hT_pos
  have hU_apply : ∀ x : K × T, (U x).toReal = ((Fintype.card K : ℝ) * (Fintype.card T : ℝ))⁻¹ := by
    intro x
    simp [U, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod]
  have hcoll_le : ∀ s₁ s₂ : S,
      collisionProbability H s₁ s₂ ≤
        (if s₁ = s₂ then (1 : ℝ) else 0) + (1 + α) / Fintype.card T := by
    intro s₁ s₂
    by_cases h : s₁ = s₂
    · subst h
      rw [collisionProbability_self]
      simp [hH.2.1]
    · simp only [h, ite_false, zero_add]
      exact hH.2.2 s₁ s₂ h
  have hsum_coll :
      ∑ s₁ : S, ∑ s₂ : S, (μ s₁).toReal * (μ s₂).toReal * collisionProbability H s₁ s₂ ≤
        γ + (1 + α) / Fintype.card T := by
    have hstep1 :
        ∑ s₁ : S, ∑ s₂ : S, (μ s₁).toReal * (μ s₂).toReal * collisionProbability H s₁ s₂ ≤
          ∑ s₁ : S, ∑ s₂ : S,
            (μ s₁).toReal * (μ s₂).toReal *
              ((if s₁ = s₂ then (1 : ℝ) else 0) + (1 + α) / Fintype.card T) := by
      refine Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => ?_
      exact mul_le_mul_of_nonneg_left (hcoll_le s₁ s₂)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hsplit :
        (∑ s₁ : S, ∑ s₂ : S,
            (μ s₁).toReal * (μ s₂).toReal *
              ((if s₁ = s₂ then (1 : ℝ) else 0) + (1 + α) / Fintype.card T)) =
          (∑ s₁ : S, (μ s₁).toReal ^ 2) + (1 + α) / Fintype.card T := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_eq_single s₁]
        · simp [sq]
        · intro s₂ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp_rw [← Finset.sum_mul, ← Finset.mul_sum, pmf_sum_toReal, mul_one]
        rw [pmf_sum_toReal, one_mul]
    have hsq : ∑ s₁ : S, (μ s₁).toReal ^ 2 ≤ γ :=
      (sum_toReal_sq_le_vulnerability μ).trans hγ
    linarith
  have hL2 :
      ∑ x : K × T, ((P x).toReal - (U x).toReal) ^ 2 ≤
        (Fintype.card T * γ + α) / ((Fintype.card K : ℝ) * (Fintype.card T : ℝ)) := by
    have hexpand :
        ∑ x : K × T, ((P x).toReal - (U x).toReal) ^ 2 =
          (∑ x : K × T, (P x).toReal ^ 2) -
            ((Fintype.card K : ℝ) * (Fintype.card T : ℝ))⁻¹ := by
      have hterm : ∀ x : K × T, ((P x).toReal - (U x).toReal) ^ 2 =
          (P x).toReal ^ 2 -
            2 * ((Fintype.card K : ℝ) * (Fintype.card T : ℝ))⁻¹ * (P x).toReal +
            (((Fintype.card K : ℝ) * (Fintype.card T : ℝ))⁻¹) ^ 2 := by
        intro x; rw [hU_apply x]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        pmf_sum_toReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
        Nat.cast_mul]
      have hne : ((Fintype.card K : ℝ) * (Fintype.card T : ℝ)) ≠ 0 := hKT_pos.ne'
      field_simp [hne]
      ring
    rw [hexpand, sum_hashJoint1_sq]
    have hmul : (Fintype.card K : ℝ)⁻¹ *
          ∑ s₁ : S, ∑ s₂ : S, (μ s₁).toReal * (μ s₂).toReal * collisionProbability H s₁ s₂ ≤
        (Fintype.card K : ℝ)⁻¹ * (γ + (1 + α) / Fintype.card T) :=
      mul_le_mul_of_nonneg_left hsum_coll (inv_nonneg.mpr hK_pos.le)
    have hEq : (Fintype.card K : ℝ)⁻¹ * (γ + (1 + α) / Fintype.card T) -
          ((Fintype.card K : ℝ) * (Fintype.card T : ℝ))⁻¹ =
        (Fintype.card T * γ + α) / ((Fintype.card K : ℝ) * (Fintype.card T : ℝ)) := by
      field_simp [hK_pos.ne', hT_pos.ne']
      ring
    linarith
  have hCS :
      (∑ x : K × T, |(P x).toReal - (U x).toReal|) ^ 2 ≤
        (Fintype.card T : ℝ) * γ + α := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (K × T)))
      (f := fun x => |(P x).toReal - (U x).toReal|)
    simp only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, sq_abs] at h1
    have h2 : ((Fintype.card K : ℝ) * (Fintype.card T : ℝ)) *
          ∑ x : K × T, ((P x).toReal - (U x).toReal) ^ 2 ≤
        ((Fintype.card K : ℝ) * (Fintype.card T : ℝ)) *
          ((Fintype.card T * γ + α) / ((Fintype.card K : ℝ) * (Fintype.card T : ℝ))) :=
      mul_le_mul_of_nonneg_left hL2 hKT_pos.le
    rw [mul_div_cancel₀ _ hKT_pos.ne'] at h2
    exact h1.trans h2
  have hL1 : ∑ x : K × T, |(P x).toReal - (U x).toReal| ≤
      Real.sqrt ((Fintype.card T : ℝ) * γ + α) :=
    Real.le_sqrt_of_sq_le hCS
  change dist P U ≤ 1 / 2 * Real.sqrt (Fintype.card T * γ + α)
  rw [Cslib.Probability.PMF.dist_eq]
  linarith

private lemma fin_snoc_eq_iff {α : Type*} {m : ℕ} (s : Fin (m + 1) → α) (s' : Fin m → α) (x : α) :
    s = Fin.snoc s' x ↔ s' = Fin.init s ∧ x = s (Fin.last m) := by
  constructor
  · rintro rfl
    refine ⟨?_, by simp⟩
    funext i
    simp [Fin.init]
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp [Fin.init]

end Helpers

/-- **Leftover hash lemma.** Let $H$ be a keyed hash function over finite sets $(K, S, T)$ that
is a $(1 + \alpha)/N$-UHF, where $N = |T|$. Let $k, s_1, \dots, s_m$ be mutually independent
random variables, where $k$ is uniformly distributed over $K$ and each $s_i$ has law $\mu_i$ with
guessing probability at most $\gamma$. Then the statistical distance between
$(k, H(k, s_1), \dots, H(k, s_m))$ and the uniform distribution on $K \times T^m$ is at most
$\frac{m}{2}\sqrt{N\gamma + \alpha}$.

The joint law of $(s_1, \dots, s_m)$ is a law $\nu$ on $S^m$ whose masses are the products of
those of $\mu_1, \dots, \mu_m$, and $k$ is drawn independently of it.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
Theorem 8.11. -/
public theorem leftoverHash {K S T : Type*} [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]
    [Fintype T] [Nonempty T] (H : K → S → T) (α γ : ℝ)
    (hH : IsBoundedUniversal H ((1 + α) / Fintype.card T)) {m : ℕ} (μ : Fin m → PMF S)
    (hγ : ∀ i, vulnerability (μ i) ≤ γ) (ν : PMF (Fin m → S))
    (hν : ∀ s, ν s = ∏ i, μ i (s i)) :
    dist ((Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
        ν.map fun s => (k, fun i => H k (s i)))
      (Cslib.Probability.PMF.uniformOfFintype (K × (Fin m → T))) ≤
      (m : ℝ) / 2 * Real.sqrt (Fintype.card T * γ + α) := by
  classical
  induction m with
  | zero =>
    let e : K ≃ K × (Fin 0 → T) :=
      { toFun := fun k => (k, Fin.elim0)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨k, f⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i) }
    have hν0 : ν = PMF.pure Fin.elim0 := by
      ext s
      have hs : s = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hs
      simp [hν]
    have hL : ((Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
          ν.map fun s => (k, fun i => H k (s i))) =
        Cslib.Probability.PMF.uniformOfFintype (K × (Fin 0 → T)) := by
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, hν0]
      simp only [PMF.map, PMF.pure_bind, Function.comp_def]
      congr 1
      funext k
      congr 1
      exact Prod.ext rfl (funext fun i => Fin.elim0 i)
    rw [hL, dist_self]
    simp
  | succ m ih =>
    let μ' : Fin m → PMF S := fun i => μ i.castSucc
    let ν' : PMF (Fin m → S) := ν.map Fin.init
    have hν' : ∀ s' : Fin m → S, ν' s' = ∏ i : Fin m, μ' i (s' i) := by
      intro s'
      rw [PMF.map_apply, tsum_fintype]
      let f : S → (Fin (m + 1) → S) := fun x => Fin.snoc s' x
      trans ∑ x : S, ν (f x)
      · trans ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) → S => s' = Fin.init s), ν s
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs <;> rfl
        · symm
          refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro x _
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            funext i; simp [f, Fin.init]
          · intro x₁ _ x₂ _ heq
            simpa [f] using congrFun heq (Fin.last m)
          · intro s hs
            have hs' : s' = Fin.init s := (Finset.mem_filter.mp hs).2
            exact ⟨s (Fin.last m), Finset.mem_univ _,
              ((fin_snoc_eq_iff s s' (s (Fin.last m))).mpr ⟨hs', rfl⟩).symm⟩
      · have hterm : ∀ x : S, ν (f x) = (∏ i : Fin m, μ' i (s' i)) * μ (Fin.last m) x := by
          intro x
          rw [hν, Fin.prod_univ_castSucc]
          simp [f, μ']
        simp_rw [hterm, ← Finset.mul_sum]
        have h1 : (∑ x : S, μ (Fin.last m) x) = 1 := by simpa using (μ (Fin.last m)).tsum_coe
        rw [h1, mul_one]
    have hν_eq : ν = ν'.bind fun s' => (μ (Fin.last m)).map fun x => Fin.snoc s' x := by
      ext s
      rw [PMF.bind_apply, tsum_eq_single (Fin.init s)]
      · have hmap : ((μ (Fin.last m)).map fun x => Fin.snoc (Fin.init s) x) s =
            μ (Fin.last m) (s (Fin.last m)) := by
          rw [PMF.map_apply, tsum_eq_single (s (Fin.last m))]
          · have hsnoc : s = Fin.snoc (Fin.init s) (s (Fin.last m)) :=
              (fin_snoc_eq_iff s (Fin.init s) (s (Fin.last m))).mpr ⟨rfl, rfl⟩
            split_ifs
            rfl
          · intro x hx
            have hne : s ≠ Fin.snoc (Fin.init s) x := fun h =>
              hx ((fin_snoc_eq_iff s (Fin.init s) x).mp h).2
            simp [hne]
        rw [hmap, hν', hν, Fin.prod_univ_castSucc]
        rfl
      · intro s' hs'
        have h0 : ((μ (Fin.last m)).map fun x => Fin.snoc s' x) s = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : s ≠ Fin.snoc s' x := fun h =>
            hs' ((fin_snoc_eq_iff s s' x).mp h).1
          simp [hne]
        rw [h0, mul_zero]
    let kernel₁ : K × (Fin m → T) → PMF (K × (Fin (m + 1) → T)) :=
      fun ky => (μ (Fin.last m)).map fun x => (ky.1, Fin.snoc ky.2 (H ky.1 x))
    let kernel₂ : K × T → PMF (K × (Fin (m + 1) → T)) :=
      fun kt => (Cslib.Probability.PMF.uniformOfFintype (Fin m → T)).map
        fun y' => (kt.1, Fin.snoc y' kt.2)
    let P_m : PMF (K × (Fin m → T)) :=
      (Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
        ν'.map fun s' => (k, fun i => H k (s' i))
    let U_m : PMF (K × (Fin m → T)) := Cslib.Probability.PMF.uniformOfFintype (K × (Fin m → T))
    let P_1 : PMF (K × T) :=
      (Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
        (μ (Fin.last m)).map fun x => (k, H k x)
    let U_1 : PMF (K × T) := Cslib.Probability.PMF.uniformOfFintype (K × T)
    have hP_eq :
        ((Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
            ν.map fun s => (k, fun i => H k (s i))) = P_m.bind kernel₁ := by
      dsimp only [P_m, kernel₁]
      conv_lhs => rw [hν_eq]
      rw [PMF.bind_bind]
      congr 1; funext k
      rw [PMF.map_bind]
      conv_rhs => rw [PMF.bind_map]
      congr 1; funext s'
      rw [PMF.map_comp]
      congr 1; funext x
      dsimp only [Function.comp_def]
      exact Prod.ext rfl (funext fun i => Fin.lastCases (by simp) (fun j => by simp) i)
    have hmid_eq : U_m.bind kernel₁ = P_1.bind kernel₂ := by
      dsimp only [U_m, P_1, kernel₁, kernel₂]
      rw [← Cslib.Probability.PMF.uniformOfFintype_prod K (Fin m → T), PMF.bind_bind,
        PMF.bind_bind]
      congr 1; funext k
      rw [PMF.bind_map, PMF.bind_map]
      simp only [PMF.map]
      exact PMF.bind_comm _ _ _
    have hU_eq : U_1.bind kernel₂ =
        Cslib.Probability.PMF.uniformOfFintype (K × (Fin (m + 1) → T)) := by
      ext ⟨k, y⟩
      dsimp only [U_1, kernel₂]
      rw [PMF.bind_apply, tsum_eq_single (k, y (Fin.last m))]
      · rw [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply,
          tsum_eq_single (Fin.init y)]
        · have hsnoc : (k, y) = (k, Fin.snoc (Fin.init y) (y (Fin.last m))) :=
            Prod.ext rfl ((fin_snoc_eq_iff y (Fin.init y) (y (Fin.last m))).mpr ⟨rfl, rfl⟩)
          simp only [hsnoc, ite_true, Cslib.Probability.PMF.uniformOfFintype_apply]
          simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, pow_succ,
            ENNReal.mul_inv, mul_assoc, mul_comm]
        · intro y' hy'
          have hne : (k, y) ≠ (k, Fin.snoc y' (y (Fin.last m))) := fun h =>
            hy' ((fin_snoc_eq_iff y y' (y (Fin.last m))).mp (congrArg Prod.snd h)).1
          simp [hne]
      · intro kt hkt
        have h0 : ((Cslib.Probability.PMF.uniformOfFintype (Fin m → T)).map
            fun y' => (kt.1, Fin.snoc y' kt.2)) (k, y) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hne : (k, y) ≠ (kt.1, Fin.snoc y' kt.2) := by
            intro h
            have h1 : k = kt.1 := congrArg Prod.fst h
            have h2 : y (Fin.last m) = kt.2 :=
              ((fin_snoc_eq_iff y y' kt.2).mp (congrArg Prod.snd h)).2.symm
            exact hkt (Prod.ext h1.symm h2.symm)
          simp [hne]
        rw [h0, mul_zero]
    have h1 : dist (P_m.bind kernel₁) (U_m.bind kernel₁) ≤
        (m : ℝ) / 2 * Real.sqrt (Fintype.card T * γ + α) :=
      (Cslib.Probability.PMF.dist_bind_le P_m U_m kernel₁).trans
        (ih μ' (fun i => hγ i.castSucc) ν' hν')
    have h2 : dist (U_m.bind kernel₁) (U_1.bind kernel₂) ≤
        1 / 2 * Real.sqrt (Fintype.card T * γ + α) := by
      rw [hmid_eq]
      exact (Cslib.Probability.PMF.dist_bind_le P_1 U_1 kernel₂).trans
        (leftoverHash_one H α γ hH (μ (Fin.last m)) (hγ (Fin.last m)))
    rw [hP_eq, ← hU_eq]
    have htri := dist_triangle (P_m.bind kernel₁) (U_m.bind kernel₁) (U_1.bind kernel₂)
    push_cast
    linarith

end Cslib.Crypto.LeftoverHash

end
