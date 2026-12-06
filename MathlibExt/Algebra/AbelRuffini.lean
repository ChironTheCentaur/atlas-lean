/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AbelRuffini
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Abel–Ruffini theorem

We prove the full equivalence for polynomials over `ℚ` of degree `n ≥ 1`: every complex root of
every rational polynomial of degree `n` is expressible by radicals over `ℚ` (`solvableByRad ℚ ℂ`)
if and only if `n ≤ 4`.

* For `n ≤ 4`, we give direct algebraic derivations via the linear, quadratic, Cardano (cubic),
  and Ferrari (quartic) formulas inside the intermediate field `solvableByRad ℚ ℂ`.
* For `n ≥ 5`, we take `q = X ^ 5 - 4 * X + 2 ∈ ℚ[X]`, which is irreducible by Eisenstein's
  criterion at `2`, has at least two real roots by the intermediate value theorem, and has fewer
  than five real roots by Vieta's formulas (`∑ r_i = ∑_{i<j} r_i r_j = 0` forces `∑ r_i^2 = 0`).
  Thus `Gal(q) ≃ S₅` is not solvable, so no root of `X ^ (n - 5) * q` coming from `q` lies in
  `solvableByRad ℚ ℂ`.
-/

namespace MathlibExt.Algebra.AbelRuffini

open Polynomial

private lemma exists_root_complex (f : ℂ[X]) (hf : f.degree ≠ 0) :
    ∃ z : ℂ, f.eval z = 0 :=
  IsAlgClosed.exists_root f hf

private lemma exists_sqrt_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  have hdeg : (X ^ 2 - C z : ℂ[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by decide : 0 < 2) z]
    decide
  obtain ⟨w, hw⟩ := exists_root_complex (X ^ 2 - C z) hdeg
  refine ⟨w, ?_⟩
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hw
  exact sub_eq_zero.mp hw

private lemma degree_ne_zero_of_natDegree_pos {f : ℂ[X]} (h : 0 < f.natDegree) :
    f.degree ≠ 0 := by
  intro h0
  have : f.natDegree = 0 := by rw [natDegree, h0]; rfl
  omega

private lemma mem_solvableByRad_of_quadratic {a b c x : ℂ} (ha : a ≠ 0)
    (haS : a ∈ solvableByRad ℚ ℂ) (hbS : b ∈ solvableByRad ℚ ℂ) (hcS : c ∈ solvableByRad ℚ ℂ)
    (hx : a * x ^ 2 + b * x + c = 0) : x ∈ solvableByRad ℚ ℂ := by
  let S := solvableByRad ℚ ℂ
  have hsq : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by linear_combination 4 * a * hx
  have hdisc : (2 * a * x + b) ^ 2 ∈ S := by
    rw [hsq]
    exact sub_mem (pow_mem hbS 2) (mul_mem (mul_mem (natCast_mem S 4) haS) hcS)
  have hlin : 2 * a * x + b ∈ S := solvableByRad.rad_mem (n := 2) (by decide) hdisc
  have hx_eq : x = ((2 * a * x + b) - b) / (2 * a) := by
    field_simp [ha]
    ring
  rw [hx_eq]
  exact div_mem (sub_mem hlin hbS) (mul_mem (natCast_mem S 2) haS)

private lemma mem_solvableByRad_of_cubic {b c d x : ℂ}
    (hbS : b ∈ solvableByRad ℚ ℂ) (hcS : c ∈ solvableByRad ℚ ℂ) (hdS : d ∈ solvableByRad ℚ ℂ)
    (hx : x ^ 3 + b * x ^ 2 + c * x + d = 0) : x ∈ solvableByRad ℚ ℂ := by
  let S := solvableByRad ℚ ℂ
  have h3S : (3 : ℂ) ∈ S := natCast_mem S 3
  have h27S : (27 : ℂ) ∈ S := natCast_mem S 27
  let y : ℂ := x + b / 3
  let p : ℂ := c - b ^ 2 / 3
  let q : ℂ := 2 * b ^ 3 / 27 - b * c / 3 + d
  have hpS : p ∈ S := sub_mem hcS (div_mem (pow_mem hbS 2) h3S)
  have hqS : q ∈ S :=
    add_mem (sub_mem (div_mem (mul_mem (natCast_mem S 2) (pow_mem hbS 3)) h27S)
      (div_mem (mul_mem hbS hcS) h3S)) hdS
  have hy : y ^ 3 + p * y + q = 0 := by
    dsimp only [y, p, q]
    linear_combination hx
  have hyS : y ∈ S := by
    by_cases hp : p = 0
    · have hcube : y ^ 3 = -q := by linear_combination hy - hp * y
      have hmem : y ^ 3 ∈ S := by rw [hcube]; exact neg_mem hqS
      exact solvableByRad.rad_mem (n := 3) (by decide) hmem
    · let f : ℂ[X] := X ^ 2 - C y * X - C (p / 3)
      have hf_deg : f.degree ≠ 0 :=
        degree_ne_zero_of_natDegree_pos (by
          have hnd : f.natDegree = 2 := by dsimp only [f]; compute_degree!
          omega)
      obtain ⟨u, hu⟩ := exists_root_complex f hf_deg
      simp only [f, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hu
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0] at hu
        norm_num at hu
        exact hp hu
      have hyu : y = u - p / (3 * u) := by
        field_simp [hu0]
        linear_combination -3 * hu
      have hu3_eq : 1 * (u ^ 3) ^ 2 + q * u ^ 3 + (-(p ^ 3 / 27)) = 0 := by
        have h := hy
        rw [hyu] at h
        field_simp [hu0] at h
        linear_combination h / 27
      have hu3S : u ^ 3 ∈ S :=
        mem_solvableByRad_of_quadratic one_ne_zero (one_mem S) hqS
          (neg_mem (div_mem (pow_mem hpS 3) h27S)) hu3_eq
      have huS : u ∈ S := solvableByRad.rad_mem (n := 3) (by decide) hu3S
      rw [hyu]
      exact sub_mem huS (div_mem hpS (mul_mem h3S huS))
  have hx_eq : x = y - b / 3 := by dsimp only [y]; ring
  rw [hx_eq]
  exact sub_mem hyS (div_mem hbS h3S)

private lemma mem_solvableByRad_of_quartic {b c d e x : ℂ}
    (hbS : b ∈ solvableByRad ℚ ℂ) (hcS : c ∈ solvableByRad ℚ ℂ)
    (hdS : d ∈ solvableByRad ℚ ℂ) (heS : e ∈ solvableByRad ℚ ℂ)
    (hx : x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e = 0) : x ∈ solvableByRad ℚ ℂ := by
  let S := solvableByRad ℚ ℂ
  let y : ℂ := x + b / 4
  let p : ℂ := c - 3 * b ^ 2 / 8
  let q : ℂ := b ^ 3 / 8 - b * c / 2 + d
  let r : ℂ := -3 * b ^ 4 / 256 + b ^ 2 * c / 16 - b * d / 4 + e
  have hpS : p ∈ S :=
    sub_mem hcS (div_mem (mul_mem (natCast_mem S 3) (pow_mem hbS 2)) (natCast_mem S 8))
  have hqS : q ∈ S :=
    add_mem (sub_mem (div_mem (pow_mem hbS 3) (natCast_mem S 8))
      (div_mem (mul_mem hbS hcS) (natCast_mem S 2))) hdS
  have hrS : r ∈ S :=
    add_mem (sub_mem (add_mem
      (div_mem (mul_mem (neg_mem (natCast_mem S 3)) (pow_mem hbS 4)) (natCast_mem S 256))
      (div_mem (mul_mem (pow_mem hbS 2) hcS) (natCast_mem S 16)))
      (div_mem (mul_mem hbS hdS) (natCast_mem S 4))) heS
  have hy : y ^ 4 + p * y ^ 2 + q * y + r = 0 := by
    dsimp only [y, p, q, r]
    linear_combination hx
  have hyS : y ∈ S := by
    by_cases hq : q = 0
    · have hbiquad : 1 * (y ^ 2) ^ 2 + p * y ^ 2 + r = 0 := by
        linear_combination hy - hq * y
      have hy2S : y ^ 2 ∈ S :=
        mem_solvableByRad_of_quadratic one_ne_zero (one_mem S) hpS hrS hbiquad
      exact solvableByRad.rad_mem (n := 2) (by decide) hy2S
    · let f : ℂ[X] := X ^ 3 + C p * X ^ 2 + C (p ^ 2 / 4 - r) * X - C (q ^ 2 / 8)
      have hf_deg : f.degree ≠ 0 :=
        degree_ne_zero_of_natDegree_pos (by
          have hnd : f.natDegree = 3 := by dsimp only [f]; compute_degree!
          omega)
      obtain ⟨m, hm⟩ := exists_root_complex f hf_deg
      simp only [f, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hm
      have hm_eq : m ^ 3 + p * m ^ 2 + (p ^ 2 / 4 - r) * m + (-(q ^ 2 / 8)) = 0 := by
        linear_combination hm
      have hmS : m ∈ S :=
        mem_solvableByRad_of_cubic hpS
          (sub_mem (div_mem (pow_mem hpS 2) (natCast_mem S 4)) hrS)
          (neg_mem (div_mem (pow_mem hqS 2) (natCast_mem S 8))) hm_eq
      have hm0 : m ≠ 0 := by
        intro h0
        rw [h0] at hm
        norm_num at hm
        exact hq hm
      obtain ⟨s, hs⟩ := exists_sqrt_complex (2 * m)
      have hsS : s ∈ S :=
        solvableByRad.rad_mem (n := 2) (by decide)
          (by rw [hs]; exact mul_mem (natCast_mem S 2) hmS)
      have hs0 : s ≠ 0 := by
        intro h0
        rw [h0] at hs
        norm_num at hs
        exact hm0 hs
      have hdiff : (y ^ 2 + p / 2 + m) ^ 2 - (s * y - q / (2 * s)) ^ 2 = 0 := by
        field_simp [hs0]
        linear_combination 4 * s ^ 2 * hy + (-4 * s ^ 2 * y ^ 2) * hs +
          (4 * (p ^ 2 / 4 + p * m + m ^ 2 - r)) * hs + 8 * hm
      have hprod :
          (y ^ 2 + p / 2 + m - (s * y - q / (2 * s))) *
            (y ^ 2 + p / 2 + m + (s * y - q / (2 * s))) = 0 := by
        linear_combination hdiff
      have hq2sS : q / (2 * s) ∈ S := div_mem hqS (mul_mem (natCast_mem S 2) hsS)
      have hp2mS : p / 2 + m ∈ S := add_mem (div_mem hpS (natCast_mem S 2)) hmS
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact mem_solvableByRad_of_quadratic one_ne_zero (one_mem S) (neg_mem hsS)
          (add_mem hp2mS hq2sS) (by linear_combination h1)
      · exact mem_solvableByRad_of_quadratic one_ne_zero (one_mem S) hsS
          (sub_mem hp2mS hq2sS) (by linear_combination h2)
  have hx_eq : x = y - b / 4 := by dsimp only [y]; ring
  rw [hx_eq]
  exact sub_mem hyS (div_mem hbS (natCast_mem S 4))

private lemma mem_solvableByRad_of_natDegree_le_four {p : ℚ[X]} {n : ℕ}
    (hn1 : 1 ≤ n) (hn4 : n ≤ 4) (hp : p.natDegree = n) {x : ℂ} (hx : aeval x p = 0) :
    x ∈ solvableByRad ℚ ℂ := by
  let S := solvableByRad ℚ ℂ
  let c : ℕ → ℂ := fun i => algebraMap ℚ ℂ (p.coeff i)
  have hcS : ∀ i, c i ∈ S := fun i => S.algebraMap_mem (p.coeff i)
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hp; omega
  have hcn_ne : c n ≠ 0 := by
    dsimp only [c]
    rw [_root_.map_ne_zero, ← hp]
    exact leadingCoeff_ne_zero.mpr hp_ne
  have hsum : ∑ i ∈ Finset.range (n + 1), c i * x ^ i = 0 := by
    have h := congrArg (aeval x) (p.as_sum_range_C_mul_X_pow)
    rw [hp, hx, map_sum] at h
    simpa [c, map_mul, map_pow] using h.symm
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at hsum
    have hx_eq : x = -c 0 / c 1 := by
      field_simp [hcn_ne]
      linear_combination hsum
    rw [hx_eq]
    exact div_mem (neg_mem (hcS 0)) (hcS 1)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at hsum
    exact mem_solvableByRad_of_quadratic hcn_ne (hcS 2) (hcS 1) (hcS 0)
      (by linear_combination hsum)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at hsum
    have hmonic : x ^ 3 + (c 2 / c 3) * x ^ 2 + (c 1 / c 3) * x + (c 0 / c 3) = 0 := by
      field_simp [hcn_ne]
      linear_combination hsum
    exact mem_solvableByRad_of_cubic (div_mem (hcS 2) (hcS 3)) (div_mem (hcS 1) (hcS 3))
      (div_mem (hcS 0) (hcS 3)) hmonic
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at hsum
    have hmonic :
        x ^ 4 + (c 3 / c 4) * x ^ 3 + (c 2 / c 4) * x ^ 2 + (c 1 / c 4) * x + (c 0 / c 4) = 0 := by
      field_simp [hcn_ne]
      linear_combination hsum
    exact mem_solvableByRad_of_quartic (div_mem (hcS 3) (hcS 4)) (div_mem (hcS 2) (hcS 4))
      (div_mem (hcS 1) (hcS 4)) (div_mem (hcS 0) (hcS 4)) hmonic

private noncomputable def unsolvableQuinticZ : ℤ[X] := X ^ 5 - 4 * X + 2

private noncomputable def unsolvableQuintic : ℚ[X] := X ^ 5 - 4 * X + 2

private lemma unsolvableQuinticZ_natDegree : unsolvableQuinticZ.natDegree = 5 := by
  dsimp only [unsolvableQuinticZ]; compute_degree!

private lemma unsolvableQuinticZ_monic : unsolvableQuinticZ.Monic := by
  rw [Monic, leadingCoeff, unsolvableQuinticZ_natDegree]
  dsimp only [unsolvableQuinticZ]
  simp [coeff_X_pow, coeff_X]

private lemma unsolvableQuintic_natDegree : unsolvableQuintic.natDegree = 5 := by
  dsimp only [unsolvableQuintic]; compute_degree!

private lemma unsolvableQuintic_map_eq :
    unsolvableQuinticZ.map (algebraMap ℤ ℚ) = unsolvableQuintic := by
  simp [unsolvableQuinticZ, unsolvableQuintic]

private lemma unsolvableQuintic_irreducible : Irreducible unsolvableQuintic := by
  have hirrZ : Irreducible unsolvableQuinticZ := by
    let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
    have hP : P.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
    have hdeg : unsolvableQuinticZ.degree = 5 := by
      rw [degree_eq_natDegree unsolvableQuinticZ_monic.ne_zero, unsolvableQuinticZ_natDegree]
      rfl
    refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ unsolvableQuinticZ_monic.isPrimitive
    · rw [unsolvableQuinticZ_monic.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro k hk
      rw [hdeg] at hk
      have hk5 : k < 5 := by exact_mod_cast hk
      rw [Ideal.mem_span_singleton]
      dsimp only [unsolvableQuinticZ]
      interval_cases k <;> simp [coeff_X_pow, coeff_X]
    · rw [hdeg]; decide
    · rw [show P ^ 2 = Ideal.span {(4 : ℤ)} by
        dsimp only [P]; rw [Ideal.span_singleton_pow]; norm_num,
        Ideal.mem_span_singleton]
      dsimp only [unsolvableQuinticZ]
      simp [coeff_X_pow, coeff_X]
  rw [← unsolvableQuintic_map_eq]
  exact (unsolvableQuinticZ_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hirrZ

private lemma unsolvableQuintic_card_complex_roots :
    Fintype.card (unsolvableQuintic.rootSet ℂ) = 5 := by
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
    natDegree_map, unsolvableQuintic_natDegree]
  exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr unsolvableQuintic_irreducible.separable)

private lemma unsolvableQuintic_two_le_card_real_roots :
    2 ≤ Fintype.card (unsolvableQuintic.rootSet ℝ) := by
  let f : ℝ → ℝ := fun t => aeval t unsolvableQuintic
  have hf_eq : ∀ t : ℝ, f t = t ^ 5 - 4 * t + 2 := fun t => by
    simp [f, unsolvableQuintic, map_ofNat]
  have hf_cont : Continuous f := by
    have : f = fun t : ℝ => t ^ 5 - 4 * t + 2 := funext hf_eq
    rw [this]; fun_prop
  have hm2 : f (-2) ≤ 0 := by rw [hf_eq]; norm_num
  have h0 : 0 ≤ f 0 := by rw [hf_eq]; norm_num
  have h1 : f 1 ≤ 0 := by rw [hf_eq]; norm_num
  obtain ⟨r₁, hr₁_mem, hr₁_zero⟩ :=
    intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 0) hf_cont.continuousOn ⟨hm2, h0⟩
  obtain ⟨r₂, hr₂_mem, hr₂_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn ⟨h1, h0⟩
  have hne : r₁ ≠ r₂ := by
    intro heq
    have hr1_eq0 : r₁ = 0 := le_antisymm hr₁_mem.2 (heq ▸ hr₂_mem.1)
    rw [hr1_eq0, hf_eq] at hr₁_zero
    norm_num at hr₁_zero
  have hq_ne : unsolvableQuintic ≠ 0 := unsolvableQuintic_irreducible.ne_zero
  have hr₁_root : r₁ ∈ unsolvableQuintic.rootSet ℝ :=
    (mem_rootSet_of_ne hq_ne).mpr hr₁_zero
  have hr₂_root : r₂ ∈ unsolvableQuintic.rootSet ℝ :=
    (mem_rootSet_of_ne hq_ne).mpr hr₂_zero
  exact Fintype.one_lt_card_iff.mpr
    ⟨⟨r₁, hr₁_root⟩, ⟨r₂, hr₂_root⟩, fun h => hne (congrArg Subtype.val h)⟩

private lemma unsolvableQuintic_card_real_roots_le_four :
    Fintype.card (unsolvableQuintic.rootSet ℝ) ≤ 4 := by
  by_contra hgt
  push Not at hgt
  let qR : ℝ[X] := unsolvableQuintic.map (algebraMap ℚ ℝ)
  have hqR_eq : qR = X ^ 5 - 4 * X + 2 := by
    simp [qR, unsolvableQuintic]
  have hqR_deg : qR.natDegree = 5 := by rw [hqR_eq]; compute_degree!
  have hqR_monic : qR.Monic := by
    rw [Monic, leadingCoeff, hqR_deg, hqR_eq]
    simp [coeff_X_pow, coeff_X]
  have hcard_le : Fintype.card (unsolvableQuintic.rootSet ℝ) ≤ qR.roots.card := by
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    exact Multiset.toFinset_card_le qR.roots
  have hroots_le : qR.roots.card ≤ 5 := by
    rw [← hqR_deg]
    exact card_roots' qR
  have hroots_card : qR.roots.card = 5 := by omega
  have hsplits : qR.Splits := by
    rw [splits_iff_card_roots, hqR_deg, hroots_card]
  have hprod : qR = (qR.roots.map fun a => X - C a).prod :=
    hsplits.eq_prod_roots_of_monic hqR_monic
  have ⟨r₁, r₂, r₃, r₄, r₅, hroots_eq⟩ :
      ∃ r₁ r₂ r₃ r₄ r₅ : ℝ, qR.roots = {r₁, r₂, r₃, r₄, r₅} := by
    obtain ⟨l, hl⟩ := Quotient.exists_rep qR.roots
    have hlen : l.length = 5 := by simpa [← hl] using hroots_card
    match l, hlen, hl with
    | [r₁, r₂, r₃, r₄, r₅], _, hl => exact ⟨r₁, r₂, r₃, r₄, r₅, hl.symm⟩
  rw [hroots_eq] at hprod
  have hfactor :
      (X ^ 5 - 4 * X + 2 : ℝ[X]) =
        (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) * (X - C r₅) := by
    rw [← hqR_eq, hprod]
    simp [mul_assoc]
  have hexpand :
      (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) * (X - C r₅) =
        X ^ 5 - C (r₁ + r₂ + r₃ + r₄ + r₅) * X ^ 4 +
        C (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₁ * r₅ + r₂ * r₃ + r₂ * r₄ + r₂ * r₅ +
          r₃ * r₄ + r₃ * r₅ + r₄ * r₅) * X ^ 3 -
        C (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₂ * r₅ + r₁ * r₃ * r₄ + r₁ * r₃ * r₅ +
          r₁ * r₄ * r₅ + r₂ * r₃ * r₄ + r₂ * r₃ * r₅ + r₂ * r₄ * r₅ + r₃ * r₄ * r₅) * X ^ 2 +
        C (r₁ * r₂ * r₃ * r₄ + r₁ * r₂ * r₃ * r₅ + r₁ * r₂ * r₄ * r₅ +
          r₁ * r₃ * r₄ * r₅ + r₂ * r₃ * r₄ * r₅) * X -
        C (r₁ * r₂ * r₃ * r₄ * r₅) := by
    simp only [map_add, map_mul]
    ring
  rw [hexpand, show (4 : ℝ[X]) = C 4 from rfl, show (2 : ℝ[X]) = C 2 from rfl] at hfactor
  have h4 := congrArg (fun P => P.coeff 4) hfactor
  have h3 := congrArg (fun P => P.coeff 3) hfactor
  have h0 := congrArg (fun P => P.coeff 0) hfactor
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h4 h3 h0
  norm_num at h4 h3 h0
  have hsum_sq : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 + r₅ ^ 2 = 0 := by
    linear_combination (r₁ + r₂ + r₃ + r₄ + r₅) * h4 + 2 * h3
  have hr1 : r₁ = 0 := by
    nlinarith [sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃, sq_nonneg r₄, sq_nonneg r₅]
  rw [hr1] at h0
  norm_num at h0

private lemma exists_not_mem_solvableByRad_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ∃ p : ℚ[X], p.natDegree = n ∧ ∃ x : ℂ, aeval x p = 0 ∧ x ∉ solvableByRad ℚ ℂ := by
  have : Fact (unsolvableQuintic.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  have hbij : Function.Bijective (Gal.galActionHom unsolvableQuintic ℂ) := by
    refine Gal.galActionHom_bijective_of_prime_degree' unsolvableQuintic_irreducible ?_ ?_ ?_
    · rw [unsolvableQuintic_natDegree]; decide
    · rw [unsolvableQuintic_card_complex_roots]
      have := unsolvableQuintic_card_real_roots_le_four
      omega
    · rw [unsolvableQuintic_card_complex_roots]
      have := unsolvableQuintic_two_le_card_real_roots
      omega
  have hqC_deg : (unsolvableQuintic.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
    rw [degree_map, degree_eq_natDegree unsolvableQuintic_irreducible.ne_zero,
      unsolvableQuintic_natDegree]
    decide
  obtain ⟨x, hx⟩ := exists_root_complex (unsolvableQuintic.map (algebraMap ℚ ℂ)) hqC_deg
  have hx_aeval : aeval x unsolvableQuintic = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hx
  refine ⟨X ^ (n - 5) * unsolvableQuintic, ?_, x, ?_, ?_⟩
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) unsolvableQuintic_irreducible.ne_zero,
      natDegree_X_pow, unsolvableQuintic_natDegree]
    omega
  · rw [map_mul, hx_aeval, mul_zero]
  · intro hxS
    have hsolv : Group.IsSolvable unsolvableQuintic.Gal :=
      isSolvable_gal_of_irreducible hxS unsolvableQuintic_irreducible hx_aeval
    have hperm : Group.IsSolvable (Equiv.Perm (unsolvableQuintic.rootSet ℂ)) :=
      Group.isSolvable_of_surjective hbij.2
    have hcard : (5 : Cardinal) ≤ Cardinal.mk (unsolvableQuintic.rootSet ℂ) := by
      rw [Cardinal.mk_fintype, unsolvableQuintic_card_complex_roots]
      norm_num
    exact Equiv.Perm.not_isSolvable (unsolvableQuintic.rootSet ℂ) hcard hperm

@[expose] public section

/-- **Abel–Ruffini theorem.** Every complex root of every rational polynomial of degree `n ≥ 1`
is expressible by radicals over `ℚ` if and only if `n ≤ 4`. -/
public theorem abel_ruffini (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : ℚ[X], p.natDegree = n → ∀ x : ℂ, aeval x p = 0 →
        x ∈ solvableByRad ℚ ℂ) ↔ n ≤ 4 := by
  constructor
  · intro hall
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hp_deg, x, hx_root, hx_not⟩ := exists_not_mem_solvableByRad_of_five_le hgt
    exact hx_not (hall p hp_deg x hx_root)
  · intro hn4 p hp x hx
    exact mem_solvableByRad_of_natDegree_le_four hn hn4 hp hx

end

end MathlibExt.Algebra.AbelRuffini
