/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.Partition.DistinctOddPartsTriangularParity
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDistinctsPentagonalRecurrence
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
public import MathlibExt.Combinatorics.Enumerative.Partition.PentagonalRecurrenceParity
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.PentagonalNumber
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# Linear relations for overpartitions into odd parts

Proves all 15 remaining statements from Deepthi G. and S. Chandankumar, *Linear Relations for
Overpartitions into Odd Parts*, INTEGERS 26 (2026), Article A60 (arXiv:2403.05866v1), together
with the three restricted partition counts `distinctEvenPartsCount`, `partsNotTwoModFourCount`,
and `distinctPartsBipartitionCount`.

Every theorem follows from formal power series identities in `ℤ⟦X⟧` among the Euler products
`f_k = qEulerProduct k`, the square theta series `squareThetaSeries`, Ramanujan's triangular
series `ψ(q) = ∑ q^{k(k+1)/2}` and `ψ(-q) = ∑ (-1)^{⌈k/2⌉} q^{k(k+1)/2}`, and the generating
series of the partition and overpartition counts.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Partitions whose even parts are distinct.** For a natural number $n$, $\mathrm{ped}(n)$ is
the number of partitions of $n$ in which every even part occurs exactly once; the odd parts are
unrestricted.

Its generating function is $\sum_{n \ge 0} \mathrm{ped}(n) q^n = (q^4; q^4)_\infty / (q; q)_\infty$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Section 1 (definition of `ped(n)` before Theorem 1). -/
public def distinctEvenPartsCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset n.Partition).filter
    fun p => ∀ i ∈ p.parts, Even i → p.parts.count i = 1).card

/-- **Partitions with no part congruent to 2 modulo 4.** For a natural number $n$, $P_2(n)$ is
the number of partitions of $n$ none of whose parts is congruent to $2$ modulo $4$.

Its generating function is $\sum_{n \ge 0} P_2(n) q^n = (q^2; q^4)_\infty / (q; q)_\infty$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Section 3 (definition of `P_2(n)` before Theorem 11). -/
public def partsNotTwoModFourCount (n : ℕ) : ℕ :=
  (Nat.Partition.restricted n fun i => i % 4 ≠ 2).card

/-- **Bipartitions into distinct parts.** Let $\operatorname{pd}(m)$ be the number of partitions
of $m$ into distinct parts. For a natural number $n$, $q(n)$ is the number of ordered pairs of
partitions into distinct parts whose sizes add up to $n$, that is,
$q(n) = \sum_{k=0}^{n} \operatorname{pd}(k) \operatorname{pd}(n-k)$.

Its generating function is $\sum_{n \ge 0} q(n) x^n = (-x; x)_\infty^2$, where
$(a; x)_\infty = \prod_{i \ge 0} (1 - a x^i)$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Section 3 (definition of `q(n)` before Theorem 12). -/
public def distinctPartsBipartitionCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.Partition.distincts k).card * (Nat.Partition.distincts (n - k)).card

/-- **Values at zero of the restricted partition counts.** The number $\operatorname{ped}(0)$ of
partitions of $0$ in which no even part is repeated, the number $\operatorname{pod}(0)$ of
partitions of $0$ in which no odd part is repeated, the number $P_2(0)$ of partitions of $0$ with
no part congruent to $2$ modulo $4$, and the number $q(0)$ of ordered pairs of partitions into
distinct parts with sizes adding up to $0$ are all equal to $1$, as only the empty partition (or
the pair of empty partitions) is counted.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Sections 1 and 3 (definitions of `ped`, `pod`,
`P_2`, `q`). -/
public theorem distinctEvenParts_distinctOddParts_partsNotTwoModFour_bipartition_zero :
    distinctEvenPartsCount 0 = 1 ∧ distinctOddPartsCount 0 = 1 ∧
      partsNotTwoModFourCount 0 = 1 ∧ distinctPartsBipartitionCount 0 = 1 := by
  decide

namespace overpartitionsOddPartsClosed

open Finset PowerSeries QPochhammer UpperHalfPlane
open scoped PowerSeries.WithPiTopology

/-! ### Indexed series and Euler products -/

private noncomputable def indexedSeries (d : ℕ → ℕ) (w : ℕ → ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ k ∈ range (n + 1), if d k = n then w k else 0

private lemma coeff_indexedSeries_at {d : ℕ → ℕ} (hinj : Function.Injective d)
    (hle : ∀ k, k ≤ d k) (w : ℕ → ℤ) (k : ℕ) :
    coeff (d k) (indexedSeries d w) = w k := by
  rw [indexedSeries, coeff_mk, sum_eq_single_of_mem k (mem_range_succ_iff.mpr (hle k))]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h => hj (hinj h))

private lemma coeff_indexedSeries_off {d : ℕ → ℕ} (w : ℕ → ℤ) {n : ℕ}
    (hn : n ∉ Set.range d) : coeff n (indexedSeries d w) = 0 := by
  rw [indexedSeries, coeff_mk]
  exact sum_eq_zero fun k _ => ite_eq_right (fun h => hn ⟨k, h⟩)

private lemma coeff_indexedSeries_mul {d : ℕ → ℕ} (hinj : Function.Injective d)
    (hle : ∀ k, k ≤ d k) (w : ℕ → ℤ) (G : ℤ⟦X⟧) (n : ℕ) :
    coeff n (indexedSeries d w * G) =
      ∑ k ∈ (range (n + 1)).filter (fun k => d k ≤ n), w k * coeff (n - d k) G := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  refine sum_of_injOn d hinj.injOn (fun k hk => mem_range_succ_iff.mpr (mem_filter.mp hk).2)
    (fun i hi hm => ?_) (fun k _ => ?_)
  · have h : i ∉ Set.range d := by
      rintro ⟨k, rfl⟩
      have hkn := mem_range_succ_iff.mp hi
      exact hm ⟨k, mem_filter.mpr ⟨mem_range_succ_iff.mpr ((hle k).trans hkn), hkn⟩, rfl⟩
    rw [coeff_indexedSeries_off w h, zero_mul]
  · rw [coeff_indexedSeries_at hinj hle]

private def triangle (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma twice_triangle (k : ℕ) : 2 * triangle k = k * (k + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)

private lemma triangle_injective : Function.Injective triangle := by
  refine (show StrictMono triangle from ?_).injective
  intro a b hab
  nlinarith [twice_triangle a, twice_triangle b]

private lemma le_triangle (k : ℕ) : k ≤ triangle k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · nlinarith [twice_triangle k]

private lemma triangle_parity (k : ℕ) : triangle k % 2 = ((k + 1) / 2) % 2 := by
  have h2 := twice_triangle k
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q := ⟨k / 4, by omega⟩
    have : triangle (4 * q) = 2 * (q * (4 * q + 1)) := by nlinarith
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q + 1 := ⟨k / 4, by omega⟩
    have : triangle (4 * q + 1) = (4 * q + 1) * (2 * q + 1) := by nlinarith
    have hmul : (4 * q + 1) * (2 * q + 1) = 8 * q ^ 2 + 6 * q + 1 := by ring
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q + 2 := ⟨k / 4, by omega⟩
    have : triangle (4 * q + 2) = (2 * q + 1) * (4 * q + 3) := by nlinarith
    have hmul : (2 * q + 1) * (4 * q + 3) = 8 * q ^ 2 + 10 * q + 3 := by ring
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q + 3 := ⟨k / 4, by omega⟩
    have : triangle (4 * q + 3) = (4 * q + 3) * (2 * q + 2) := by nlinarith
    have hmul : (4 * q + 3) * (2 * q + 2) = 2 * ((4 * q + 3) * (q + 1)) := by ring
    omega

private lemma neg_one_pow_triangle (k : ℕ) :
    (-1 : ℤ) ^ triangle k = (-1 : ℤ) ^ ((k + 1) / 2) := by
  have h := triangle_parity k
  by_cases he : triangle k % 2 = 0
  · rw [(Nat.even_iff.mpr he).neg_one_pow, (Nat.even_iff.mpr (h ▸ he)).neg_one_pow]
  · have ho1 : Odd (triangle k) := Nat.odd_iff.mpr (by omega)
    have ho2 : Odd ((k + 1) / 2) := Nat.odd_iff.mpr (by omega)
    rw [ho1.neg_one_pow, ho2.neg_one_pow]

private noncomputable def psiSeries : ℤ⟦X⟧ :=
  indexedSeries triangle fun _ => 1

private noncomputable def psiNegSeries : ℤ⟦X⟧ :=
  indexedSeries triangle fun k => (-1 : ℤ) ^ ((k + 1) / 2)

private lemma coeff_psiSeries_eq_ite (n : ℕ) :
    coeff n psiSeries =
      if n ∈ (range (n + 1)).image (fun m => m * (m + 1) / 2) then 1 else 0 := by
  by_cases h : n ∈ (range (n + 1)).image (fun m => m * (m + 1) / 2)
  · rw [ite_eq_left h]
    obtain ⟨m, _, rfl⟩ := mem_image.mp h
    exact coeff_indexedSeries_at triangle_injective le_triangle _ m
  · rw [ite_eq_right h]
    refine coeff_indexedSeries_off _ ?_
    rintro ⟨m, rfl⟩
    exact h (mem_image.mpr ⟨m, mem_range_succ_iff.mpr (le_triangle m), rfl⟩)

private lemma coeff_expand_psiSeries_eq_ite (n : ℕ) :
    coeff n (psiSeries.expand 2 two_ne_zero) =
      if n ∈ (range (n + 1)).image (fun k => k * (k + 1)) then 1 else 0 := by
  rw [coeff_expand]
  split_ifs with hd hmem hmem
  · obtain ⟨k, _, hk⟩ := mem_image.mp hmem
    have htri : n / 2 = triangle k := by
      have := twice_triangle k
      omega
    rw [htri]
    exact coeff_indexedSeries_at triangle_injective le_triangle _ k
  · refine coeff_indexedSeries_off _ ?_
    rintro ⟨k, hk⟩
    have hn : n = k * (k + 1) := by
      have := twice_triangle k
      omega
    apply hmem
    refine mem_image.mpr ⟨k, mem_range_succ_iff.mpr ?_, hn.symm⟩
    have := le_triangle k
    omega
  · obtain ⟨k, _, hk⟩ := mem_image.mp hmem
    exfalso
    have he := Nat.even_mul_succ_self k
    rw [hk] at he
    exact hd (even_iff_two_dvd.mp he)
  · rfl

private lemma rescale_psiSeries : rescale (-1 : ℤ) psiSeries = psiNegSeries := by
  ext n
  rw [coeff_rescale]
  by_cases h : n ∈ Set.range triangle
  · obtain ⟨k, rfl⟩ := h
    rw [psiSeries, psiNegSeries, coeff_indexedSeries_at triangle_injective le_triangle,
      coeff_indexedSeries_at triangle_injective le_triangle, mul_one, neg_one_pow_triangle]
  · rw [psiSeries, psiNegSeries, coeff_indexedSeries_off _ h, coeff_indexedSeries_off _ h, mul_zero]

private lemma continuous_expand (k : ℕ) (hk : k ≠ 0) :
    Continuous (expand k hk : ℤ⟦X⟧ → ℤ⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro G
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  by_cases hd : k ∣ n
  · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto G
  · simp [coeff_expand, hd]

private lemma continuous_rescale (c : ℤ) : Continuous (rescale c : ℤ⟦X⟧ → ℤ⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro G
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simp only [coeff_rescale]
  exact ((WithPiTopology.continuous_coeff ℤ n).const_mul _).tendsto G

private lemma hasProd_euler_expand (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1))) (expand k hk (pentagonalSeries ℤ)) := by
  refine ((WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand k hk)
    (continuous_expand k hk)).congr_fun fun i => ?_
  simp [pow_mul]

private lemma hasProd_eulerSeries (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1))) (qEulerProduct k) :=
  (hasProd_euler_expand k hk).multipliable.hasProd

private lemma eulerSeries_eq_expand (k : ℕ) (hk : k ≠ 0) :
    qEulerProduct k = expand k hk (pentagonalSeries ℤ) :=
  (hasProd_euler_expand k hk).tprod_eq

private lemma expand_eulerSeries (m k : ℕ) (hm : m ≠ 0) (hk : k ≠ 0) :
    (qEulerProduct k).expand m hm = qEulerProduct (m * k) := by
  rw [eulerSeries_eq_expand k hk, ← expand_mul,
    ← eulerSeries_eq_expand (m * k) (mul_ne_zero hm hk)]

private lemma qEulerProduct_ne_zero {k : ℕ} (hk : 1 ≤ k) : qEulerProduct k ≠ 0 := by
  intro h
  have hc := congrArg constantCoeff h
  rw [constantCoeff_qEulerProduct hk, map_zero] at hc
  exact one_ne_zero hc

private lemma rescale_even_expand (F : ℤ⟦X⟧) :
    rescale (-1 : ℤ) (expand 2 two_ne_zero F) = expand 2 two_ne_zero F := by
  ext n
  rw [coeff_rescale, coeff_expand]
  split_ifs with hd
  · rw [(even_iff_two_dvd.mpr hd).neg_one_pow, one_mul]
  · simp

private lemma rescale_euler_two : rescale (-1 : ℤ) (qEulerProduct 2) = qEulerProduct 2 := by
  rw [eulerSeries_eq_expand 2 two_ne_zero]
  exact rescale_even_expand _

private lemma tendsto_order_X_pow_lin (a b : ℕ) (ha : a ≠ 0) :
    Filter.Tendsto (fun k : ℕ => ((X : ℤ⟦X⟧) ^ (a * k + b)).order) Filter.atTop (nhds ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n + 1, fun k hk => ?_⟩
  rw [order_X_pow]
  norm_cast
  nlinarith [Nat.one_le_iff_ne_zero.mpr ha]

private lemma multipliable_one_add_X_pow_lin (a b : ℕ) (ha : a ≠ 0) :
    Multipliable (fun k : ℕ => (1 : ℤ⟦X⟧) + X ^ (a * k + b)) :=
  WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ
    (tendsto_order_X_pow_lin a b ha)

private lemma multipliable_one_sub_X_pow_lin (a b : ℕ) (ha : a ≠ 0) :
    Multipliable (fun k : ℕ => (1 : ℤ⟦X⟧) - X ^ (a * k + b)) := by
  simp_rw [sub_eq_add_neg]
  refine WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ ?_
  simpa only [order_neg] using tendsto_order_X_pow_lin a b ha

/-! ### Ramanujan's triangular series `ψ * f₁ = f₂²` and `ψ(-q) * f₂ = f₁ f₄` -/

local notation "𝕢" => Function.Periodic.qParam 1

private def Represents (F : ℤ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ => (F.coeff n : ℂ) * 𝕢 τ ^ n) (f (𝕢 τ))

private lemma Represents.mul {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) : Represents (F * G) (fun q => f q * g q) := by
  intro τ
  let ι := Int.castRingHom ℂ
  simpa [← map_mul, coeff_map, ι] using
    ModularCurve.hasSum_qParam_mul 1 one_pos (map ι F) (map ι G)
      (fun z => f (𝕢 z)) (fun z => g (𝕢 z))
      (by simpa [coeff_map, ι, Represents] using hf)
      (by simpa [coeff_map, ι, Represents] using hg) τ

private lemma norm_pow_lt {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma represents_euler (k : ℕ) (hk : k ≠ 0) :
    Represents (qEulerProduct k) (fun q => eulerFunction (q ^ k)) := by
  rw [eulerSeries_eq_expand k hk]
  intro τ
  have hq : ‖𝕢 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  apply ((mul_right_injective₀ hk : Function.Injective (k * · : ℕ → ℕ)).hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries (norm_pow_lt hq hk)).congr_fun fun n => ?_
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    congr 1
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private lemma Represents.eq_of_eval {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g)
    (heq : ∀ q : ℂ, ‖q‖ < 1 → f q = g q) : F = G := by
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Function.Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  let c (m : ℕ) : ℂ := (F.coeff m : ℂ) - G.coeff m
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han fun τ => by
    have he := heq _ (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa [c, smul_eq_mul, sub_mul, he] using (hf τ).sub (hg τ)
  rw [hzero] at hh
  have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  apply PowerSeries.ext
  intro n
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp (congrFun hz n)
  simpa [c, sub_eq_zero] using hc

private def thetaIndex (k : ℕ) : ℤ :=
  if k % 2 = 0 then -((k / 2 : ℕ) : ℤ) else (k / 2 : ℕ) + 1

private lemma thetaIndex_bijective : Function.Bijective thetaIndex := by
  constructor
  · intro a b hab
    unfold thetaIndex at hab
    split at hab <;> split at hab <;> omega
  · intro z
    by_cases hz : z ≤ 0
    · refine ⟨2 * (-z).toNat, ?_⟩
      simp [thetaIndex]; omega
    · refine ⟨2 * (z - 1).toNat + 1, ?_⟩
      simp [thetaIndex]; omega

private lemma thetaTerm_eq_pow (x : ℂ) (k : ℕ) :
    ramanujanThetaTerm x (x ^ 3) (thetaIndex k) = x ^ triangle k := by
  let z := thetaIndex k
  have ha : 0 ≤ z * (z + 1) := by
    rcases le_or_gt 0 z with hz | hz
    · exact mul_nonneg hz (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos hz.le (by omega)
  have hb : 0 ≤ z * (z - 1) := by
    rcases le_or_gt z 0 with hz | hz
    · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
    · exact mul_nonneg hz.le (by omega)
  have hcalc : (k : ℤ) = -2 * z ∨ (k : ℤ) = 2 * z - 1 := by
    dsimp [z, thetaIndex]
    split <;> omega
  change x ^ (z * (z + 1) / 2).toNat * (x ^ 3) ^ (z * (z - 1) / 2).toNat = _
  rw [← pow_mul, ← pow_add]
  congr 1
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg ha (by decide : (0 : ℤ) ≤ 2)),
    Int.toNat_of_nonneg (Int.ediv_nonneg hb (by decide : (0 : ℤ) ≤ 2))]
  have htri : 2 * (triangle k : ℤ) = (k : ℤ) * (k + 1) := by exact_mod_cast twice_triangle k
  rcases hcalc with hx | hx <;> rw [hx] at htri <;>
    nlinarith only [htri, Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self z),
      Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self z)]

private lemma represents_psi :
    Represents psiSeries (fun q => ramanujanThetaRaw q (q ^ 3)) := by
  intro τ
  have hq : ‖𝕢 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  let e := Equiv.ofBijective thetaIndex thetaIndex_bijective
  have hs : Summable (fun k : ℕ => (𝕢 τ) ^ triangle k) := by
    apply Summable.of_norm
    refine (summable_geometric_of_lt_one (norm_nonneg _) hq).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => ?_
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (le_triangle k)
  have hraw : ramanujanThetaRaw (𝕢 τ) ((𝕢 τ) ^ 3) = ∑' k : ℕ, (𝕢 τ) ^ triangle k := by
    rw [ramanujanThetaRaw, ← e.tsum_eq (ramanujanThetaTerm (𝕢 τ) ((𝕢 τ) ^ 3))]
    exact tsum_congr (thetaTerm_eq_pow (𝕢 τ))
  dsimp only
  rw [hraw]
  apply (triangle_injective.hasSum_iff ?_).mp
  · refine hs.hasSum.congr_fun fun k => ?_
    dsimp only [Function.comp_apply]
    rw [psiSeries, coeff_indexedSeries_at triangle_injective le_triangle]
    simp
  · intro n hn
    simp [psiSeries, coeff_indexedSeries_off _ hn]

private lemma diagonal_eq_euler {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInfRaw q q = eulerFunction q := by
  rw [eulerFunction_eq_tprod hq]
  simp only [qPochhammerInfRaw, pow_succ' q]

private lemma diagonal_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInfRaw q q ≠ 0 := by
  rw [diagonal_eq_euler hq, eulerFunction_eq_tprod hq]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro k hk
    have he : q ^ (k + 1) = 1 := by linear_combination -hk
    simpa [he] using norm_pow_lt hq (Nat.succ_ne_zero k)
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖q‖

private lemma psi_mul_f1 : psiSeries * qEulerProduct 1 = qEulerProduct 2 ^ 2 := by
  have h1 := represents_euler 1 one_ne_zero
  have h2 := represents_euler 2 two_ne_zero
  rw [sq]
  refine (represents_psi.mul h1).eq_of_eval (h2.mul h2) fun q hq => ?_
  have hψ := (ramanujan_psi_f_chi_eq_qPochhammer q hq).1
  rw [eq_div_iff (diagonal_ne_zero hq), diagonal_eq_euler hq,
    diagonal_eq_euler (norm_pow_lt hq two_ne_zero)] at hψ
  simpa [sq] using hψ

private lemma expand_psi_mul_f2 :
    psiSeries.expand 2 two_ne_zero * qEulerProduct 2 = qEulerProduct 4 ^ 2 := by
  have h := congrArg (expand 2 two_ne_zero) psi_mul_f1
  rw [map_mul, map_pow, expand_eulerSeries 2 1 two_ne_zero one_ne_zero,
    expand_eulerSeries 2 2 two_ne_zero two_ne_zero] at h
  exact h

/-! ### Partition and overpartition generating series identities -/

private noncomputable def Pser : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)

private noncomputable def PDser : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ((Nat.Partition.distincts n).card : ℤ)

private noncomputable def Qser : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (distinctPartsBipartitionCount n : ℤ)

private noncomputable def PDOser : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ((Nat.Partition.oddDistincts n).card : ℤ)

private noncomputable def Oser : ℤ⟦X⟧ :=
  Nat.Partition.genFun (fun _ _ => (2 : ℤ))

private noncomputable def POser : ℤ⟦X⟧ :=
  Nat.Partition.genFun (fun i _ => if Odd i then (2 : ℤ) else 0)

private noncomputable def PEDser : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (distinctEvenPartsCount n : ℤ)

private noncomputable def PODser : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (distinctOddPartsCount n : ℤ)

private noncomputable def P2ser : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (partsNotTwoModFourCount n : ℤ)

private lemma coeff_Oser (n : ℕ) : coeff n Oser = (Nat.card (Nat.Overpartition n) : ℤ) :=
  (overpartition_card_eq_coeff_genFun n).symm

private lemma coeff_POser (n : ℕ) : coeff n POser = (overpartitionOddPartsCount n : ℤ) := by
  classical
  let eligible (p : n.Partition) := ∀ a ∈ p.parts, Odd a
  let e : {O : Nat.Overpartition n // eligible O.toPartition} ≃
      Σ p : n.Partition, {s : ↥p.parts.toFinset.powerset // eligible p} :=
    { toFun := fun ⟨O, h⟩ => ⟨O.toPartition, ⟨⟨O.overlines,
        Finset.mem_powerset.mpr O.overlines_subset⟩, h⟩⟩
      invFun := fun ⟨p, s, h⟩ => ⟨⟨p, s, Finset.mem_powerset.mp s.property⟩, h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [overpartitionOddPartsCount, Nat.card_congr e, Nat.card_sigma, Nat.cast_sum, POser,
    Nat.Partition.coeff_genFun]
  refine sum_congr rfl fun p _ => ?_
  simp only [Finsupp.prod, Multiset.toFinsupp_support]
  by_cases h : eligible p
  · rw [prod_congr rfl (g := fun _ => (2 : ℤ))
        (fun a ha => ite_eq_left (h a (Multiset.mem_toFinset.mp ha)))]
    simp [h, Nat.card_eq_fintype_card]
  · obtain ⟨a, ha, ho⟩ : ∃ a ∈ p.parts, ¬ Odd a := by simpa [eligible] using h
    rw [prod_eq_zero (Multiset.mem_toFinset.mpr ha) (ite_eq_right ho)]
    simp [h, Nat.card_eq_fintype_card]

private lemma P_mul_f1 : Pser * qEulerProduct 1 = 1 := by
  rw [qEulerProduct_one]
  exact mk_partitionFunction_mul_pentagonalSeries

private lemma PD_mul_f1 : PDser * qEulerProduct 1 = qEulerProduct 2 := by
  have hd : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (i + 1)) PDser := by
    simpa [PDser, Nat.Partition.countRestricted_two, sum_range_succ] using
      Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide)
  refine ((hd.mul (hasProd_eulerSeries 1 one_ne_zero)).congr_fun fun i => ?_).unique
    (hasProd_eulerSeries 2 two_ne_zero)
  simp only [one_mul, pow_mul]
  ring

private lemma Qser_eq : Qser = PDser * PDser := by
  ext n
  rw [Qser, coeff_mk, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    distinctPartsBipartitionCount, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [PDser]

private lemma O_mul_f1_sq : Oser * qEulerProduct 1 ^ 2 = qEulerProduct 2 := by
  rw [qEulerProduct_one, eulerSeries_eq_expand 2 two_ne_zero]
  exact overpartition_genFun_mul_pentagonalSeries_sq

private lemma geom_one_sub (i : ℕ) (hi : i ≠ 0) :
    ((1 : ℤ⟦X⟧) + ∑' j : ℕ, X ^ (i * (j + 1))) * (1 - X ^ i) = 1 := by
  let y := (X : ℤ⟦X⟧) ^ i
  have hy : constantCoeff y = 0 := by simp [y, hi]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy
  simpa [y, pow_mul, ← hs.sum_add_tsum_nat_add 1] using
    WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy

private lemma over_factor_mul_sub (i : ℕ) (hi : i ≠ 0) :
    ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (2 : ℤ⟦X⟧) * X ^ (i * (j + 1))) * (1 - X ^ i) = 1 + X ^ i := by
  let y := (X : ℤ⟦X⟧) ^ i
  have hy : constantCoeff y = 0 := by simp [y, hi]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy
  have hgeom := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy
  have h : (1 : ℤ⟦X⟧) + ∑' j : ℕ, (2 : ℤ⟦X⟧) * X ^ (i * (j + 1)) =
      1 + (2 * y) * ∑' j : ℕ, y ^ j := by
    rw [← hs.tsum_mul_left]
    congr 1
    refine tsum_congr fun j => ?_
    simp [y, pow_mul, pow_succ', mul_assoc]
  change ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (2 : ℤ⟦X⟧) * X ^ (i * (j + 1))) * (1 - y) = 1 + y
  rw [h]
  linear_combination 2 * y * hgeom

private lemma hasProd_PDO : HasProd (fun k : ℕ => (1 : ℤ⟦X⟧) + X ^ (2 * k + 1)) PDOser := by
  have hgen : Nat.Partition.genFun (fun i c => if ¬ Even i ∧ c < 2 then (1 : ℤ) else 0) =
      PDOser := by
    ext n
    simp only [PDOser, coeff_mk, Nat.Partition.coeff_genFun, Finsupp.prod]
    simp_rw [prod_boole]
    rw [sum_boole]
    congr 2
    ext p
    simp only [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.distincts,
      Nat.Partition.restricted, mem_inter, mem_filter, mem_univ, true_and,
      Multiset.nodup_iff_count_le_one, Multiset.toFinsupp_support, Multiset.toFinsupp_apply,
      Multiset.mem_toFinset]
    constructor
    · intro h
      refine ⟨fun i hi => (h i hi).1, fun a => ?_⟩
      by_cases ha : a ∈ p.parts
      · have := (h a ha).2; omega
      · simp [Multiset.count_eq_zero.mpr ha]
    · rintro ⟨h1, h2⟩ i hi
      exact ⟨h1 i hi, by have := h2 i; omega⟩
  have hall : HasProd (fun i : ℕ => if ¬ Even (i + 1) then (1 : ℤ⟦X⟧) + X ^ (i + 1) else 1)
      PDOser := by
    have h := Nat.Partition.hasProd_genFun (fun i c => if ¬ Even i ∧ c < 2 then (1 : ℤ) else 0)
    rw [hgen] at h
    refine h.congr_fun fun i => ?_
    rw [tsum_eq_single 0]
    · by_cases hi : Even (i + 1) <;> simp [hi, PowerSeries.smul_eq_C_mul]
    · intro j hj
      have hlt : ¬ j + 1 < 2 := by omega
      simp [hlt, PowerSeries.smul_eq_C_mul]
  have hm := multipliable_one_add_X_pow_lin 2 1 two_ne_zero
  have hsplit := HasProd.even_mul_odd
    (f := fun i : ℕ => if ¬ Even (i + 1) then (1 : ℤ⟦X⟧) + X ^ (i + 1) else 1)
    (hm.hasProd.congr_fun fun k => by
      have ho : ¬ Even (2 * k + 1) := by simp [parity_simps]
      simp [ho])
    (hasProd_one.congr_fun fun k => by
      have he : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      simp [he])
  rw [mul_one] at hsplit
  rw [← hsplit.unique hall]
  exact hm.hasProd

private lemma odd_split_f1 :
    (∏' k : ℕ, ((1 : ℤ⟦X⟧) - X ^ (2 * k + 1))) * qEulerProduct 2 = qEulerProduct 1 := by
  have hO := (multipliable_one_sub_X_pow_lin 2 1 two_ne_zero).hasProd
  have hs := HasProd.even_mul_odd (f := fun m : ℕ => (1 : ℤ⟦X⟧) - X ^ (1 * (m + 1)))
    (hO.congr_fun fun k => by ring_nf)
    ((hasProd_eulerSeries 2 two_ne_zero).congr_fun fun k => by ring_nf)
  exact hs.unique (hasProd_eulerSeries 1 one_ne_zero)

private lemma two_mod_four_split_f2 :
    (∏' k : ℕ, ((1 : ℤ⟦X⟧) - X ^ (4 * k + 2))) * qEulerProduct 4 = qEulerProduct 2 := by
  have hO₂ := (multipliable_one_sub_X_pow_lin 4 2 (by norm_num)).hasProd
  have hs := HasProd.even_mul_odd (f := fun m : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (m + 1)))
    (hO₂.congr_fun fun k => by ring_nf)
    ((hasProd_eulerSeries 4 (by norm_num)).congr_fun fun k => by ring_nf)
  exact hs.unique (hasProd_eulerSeries 2 two_ne_zero)

private lemma PDO_mul_f1_f4 :
    PDOser * (qEulerProduct 1 * qEulerProduct 4) = qEulerProduct 2 ^ 2 := by
  have hO := (multipliable_one_sub_X_pow_lin 2 1 two_ne_zero).hasProd
  have hO₂ := (multipliable_one_sub_X_pow_lin 4 2 (by norm_num)).hasProd
  have h3 : PDOser * (∏' k : ℕ, ((1 : ℤ⟦X⟧) - X ^ (2 * k + 1))) =
      ∏' k : ℕ, ((1 : ℤ⟦X⟧) - X ^ (4 * k + 2)) :=
    (hasProd_PDO.mul hO).unique (hO₂.congr_fun fun k => by ring)
  calc
    PDOser * (qEulerProduct 1 * qEulerProduct 4)
        = (PDOser * (∏' k : ℕ, ((1 : ℤ⟦X⟧) - X ^ (2 * k + 1)))) *
            qEulerProduct 2 * qEulerProduct 4 := by rw [← odd_split_f1]; ring
    _ = qEulerProduct 2 * ((∏' k : ℕ, ((1 : ℤ⟦X⟧) - X ^ (4 * k + 2))) * qEulerProduct 4) := by
          rw [h3]; ring
    _ = qEulerProduct 2 ^ 2 := by rw [two_mod_four_split_f2]; ring

private lemma rescale_f1_eq : rescale (-1 : ℤ) (qEulerProduct 1) = PDOser * qEulerProduct 2 := by
  have hr : HasProd (fun m : ℕ => (1 : ℤ⟦X⟧) - (-X) ^ (m + 1))
      (rescale (-1 : ℤ) (qEulerProduct 1)) := by
    refine ((hasProd_eulerSeries 1 one_ne_zero).map _
      (continuous_rescale (-1))).congr_fun fun m => ?_
    simp [one_mul, map_sub, map_one, map_pow, rescale_X]
  have hs := HasProd.even_mul_odd (f := fun m : ℕ => (1 : ℤ⟦X⟧) - (-X) ^ (m + 1))
    (hasProd_PDO.congr_fun fun k => by
      rw [show (-X : ℤ⟦X⟧) ^ (2 * k + 1) = -(X ^ (2 * k + 1)) by
        rw [neg_pow, (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_pow, neg_one_mul],
        sub_neg_eq_add])
    ((hasProd_eulerSeries 2 two_ne_zero).congr_fun fun k => by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, neg_pow,
        (even_two_mul (k + 1)).neg_one_pow, one_mul])
  exact hr.unique hs

private lemma psiNeg_mul_f2 :
    psiNegSeries * qEulerProduct 2 = qEulerProduct 1 * qEulerProduct 4 := by
  have h := congrArg (rescale (-1 : ℤ)) psi_mul_f1
  rw [map_mul, map_pow, rescale_psiSeries, rescale_euler_two, rescale_f1_eq] at h
  have hne : qEulerProduct 2 ^ 2 ≠ 0 := pow_ne_zero 2 (qEulerProduct_ne_zero (by decide))
  refine mul_right_cancel₀ hne ?_
  calc
    (psiNegSeries * qEulerProduct 2) * qEulerProduct 2 ^ 2
        = (psiNegSeries * (PDOser * qEulerProduct 2)) * (qEulerProduct 1 * qEulerProduct 4) := by
          rw [← PDO_mul_f1_f4]; ring
    _ = (qEulerProduct 1 * qEulerProduct 4) * qEulerProduct 2 ^ 2 := by rw [h]; ring

private lemma PO_mul_f1 : POser * qEulerProduct 1 = PDOser * qEulerProduct 2 := by
  have hPO : HasProd (fun i : ℕ => if Odd (i + 1) then
      (1 : ℤ⟦X⟧) + ∑' j : ℕ, (2 : ℤ⟦X⟧) * X ^ ((i + 1) * (j + 1)) else 1) POser := by
    refine (Nat.Partition.hasProd_genFun
      (fun i _ => if Odd i then (2 : ℤ) else 0)).congr_fun fun i => ?_
    by_cases ho : Odd (i + 1) <;> simp [ho, PowerSeries.smul_eq_C_mul]
  have hmul : HasProd (fun i : ℕ => if Odd (i + 1) then (1 : ℤ⟦X⟧) + X ^ (i + 1) else
      (1 : ℤ⟦X⟧) - X ^ (i + 1)) (POser * qEulerProduct 1) := by
    refine (hPO.mul (hasProd_eulerSeries 1 one_ne_zero)).congr_fun fun i => ?_
    by_cases ho : Odd (i + 1)
    · simp only [ho, ite_true, one_mul]
      exact (over_factor_mul_sub (i + 1) (Nat.succ_ne_zero i)).symm
    · simp [ho]
  have hs := HasProd.even_mul_odd (f := fun i : ℕ => if Odd (i + 1) then (1 : ℤ⟦X⟧) + X ^ (i + 1)
      else (1 : ℤ⟦X⟧) - X ^ (i + 1))
    (hasProd_PDO.congr_fun fun k => by
      have : Odd (2 * k + 1) := ⟨k, rfl⟩
      simp [this])
    ((hasProd_eulerSeries 2 two_ne_zero).congr_fun fun k => by
      have : ¬ Odd (2 * k + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨k + 1, by ring⟩
      simp only [this, ite_false, show 2 * (k + 1) = 2 * k + 1 + 1 by omega])
  exact hmul.unique hs

private lemma PO_mul_f1_sq_f4 : POser * (qEulerProduct 1 ^ 2 * qEulerProduct 4) =
    qEulerProduct 2 ^ 3 := by
  calc
    POser * (qEulerProduct 1 ^ 2 * qEulerProduct 4)
        = (POser * qEulerProduct 1) * (qEulerProduct 1 * qEulerProduct 4) := by ring
    _ = (PDOser * qEulerProduct 2) * (qEulerProduct 1 * qEulerProduct 4) := by rw [PO_mul_f1]
    _ = qEulerProduct 2 * (PDOser * (qEulerProduct 1 * qEulerProduct 4)) := by ring
    _ = qEulerProduct 2 ^ 3 := by rw [PDO_mul_f1_f4]; ring

private lemma PED_mul_f1 : PEDser * qEulerProduct 1 = qEulerProduct 4 := by
  have hgen : Nat.Partition.genFun (fun i c => if Odd i ∨ c < 2 then (1 : ℤ) else 0) = PEDser := by
    ext n
    simp only [PEDser, coeff_mk, Nat.Partition.coeff_genFun, Finsupp.prod]
    simp_rw [prod_boole]
    rw [sum_boole, distinctEvenPartsCount]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, Multiset.toFinsupp_support,
      Multiset.toFinsupp_apply, Multiset.mem_toFinset]
    constructor
    · intro h i hi he
      have hc := (h i hi).resolve_left (Nat.not_odd_iff_even.mpr he)
      have := Multiset.one_le_count_iff_mem.mpr hi
      omega
    · intro h i hi
      by_cases ho : Odd i
      · exact Or.inl ho
      · exact Or.inr (by rw [h i hi (Nat.not_odd_iff_even.mp ho)]; decide)
  have hPED : HasProd (fun i : ℕ => if Odd (i + 1) then
      (1 : ℤ⟦X⟧) + ∑' j : ℕ, X ^ ((i + 1) * (j + 1)) else (1 : ℤ⟦X⟧) + X ^ (i + 1)) PEDser := by
    have h := Nat.Partition.hasProd_genFun (fun i c => if Odd i ∨ c < 2 then (1 : ℤ) else 0)
    rw [hgen] at h
    refine h.congr_fun fun i => ?_
    by_cases ho : Odd (i + 1)
    · simp [ho, PowerSeries.smul_eq_C_mul]
    · simp only [ho, false_or, ite_false]
      rw [tsum_eq_single 0]
      · simp [PowerSeries.smul_eq_C_mul]
      · intro j hj
        have hlt : ¬ j + 1 < 2 := by omega
        simp [hlt, PowerSeries.smul_eq_C_mul]
  have hmul : HasProd (fun i : ℕ => if Odd (i + 1) then (1 : ℤ⟦X⟧) else
      (1 : ℤ⟦X⟧) - X ^ (2 * (i + 1))) (PEDser * qEulerProduct 1) := by
    refine (hPED.mul (hasProd_eulerSeries 1 one_ne_zero)).congr_fun fun i => ?_
    by_cases ho : Odd (i + 1)
    · simp only [ho, ite_true, one_mul]
      exact (geom_one_sub (i + 1) (Nat.succ_ne_zero i)).symm
    · simp only [ho, ite_false, one_mul]
      rw [show 2 * (i + 1) = (i + 1) * 2 by ring, pow_mul]
      ring
  have hs := HasProd.even_mul_odd (f := fun i : ℕ => if Odd (i + 1) then (1 : ℤ⟦X⟧) else
      (1 : ℤ⟦X⟧) - X ^ (2 * (i + 1)))
    (hasProd_one.congr_fun fun k => by
      have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
      simp [ho])
    ((hasProd_eulerSeries 4 (by norm_num)).congr_fun fun k => by
      have : ¬ Odd (2 * k + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨k + 1, by ring⟩
      simp only [this, ite_false, show 4 * (k + 1) = 2 * (2 * k + 1 + 1) by omega])
  rw [one_mul] at hs
  exact hmul.unique hs

private lemma POD_mul_f2 : PODser * qEulerProduct 2 = PDOser := by
  have hgen : Nat.Partition.genFun (fun i c => if Even i ∨ c < 2 then (1 : ℤ) else 0) = PODser := by
    ext n
    simp only [PODser, coeff_mk, Nat.Partition.coeff_genFun, Finsupp.prod]
    simp_rw [prod_boole]
    rw [sum_boole, distinctOddPartsCount]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, Multiset.toFinsupp_support,
      Multiset.toFinsupp_apply, Multiset.mem_toFinset]
    constructor
    · intro h i hi ho
      have hc := (h i hi).resolve_left (Nat.not_even_iff_odd.mpr ho)
      have := Multiset.one_le_count_iff_mem.mpr hi
      omega
    · intro h i hi
      by_cases he : Even i
      · exact Or.inl he
      · exact Or.inr (by rw [h i hi (Nat.not_even_iff_odd.mp he)]; decide)
  have hPOD : HasProd (fun i : ℕ => if Even (i + 1) then
      (1 : ℤ⟦X⟧) + ∑' j : ℕ, X ^ ((i + 1) * (j + 1))
      else (1 : ℤ⟦X⟧) + X ^ (i + 1)) PODser := by
    have h := Nat.Partition.hasProd_genFun (fun i c => if Even i ∨ c < 2 then (1 : ℤ) else 0)
    rw [hgen] at h
    refine h.congr_fun fun i => ?_
    by_cases he : Even (i + 1)
    · simp [he, PowerSeries.smul_eq_C_mul]
    · simp only [he, false_or, ite_false]
      rw [tsum_eq_single 0]
      · simp [PowerSeries.smul_eq_C_mul]
      · intro j hj
        have hlt : ¬ j + 1 < 2 := by omega
        simp [hlt, PowerSeries.smul_eq_C_mul]
  have hf2 : HasProd (fun i : ℕ => if Even (i + 1) then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1)
      (qEulerProduct 2) := by
    have hs := HasProd.even_mul_odd (f := fun i : ℕ => if Even (i + 1) then
        (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1)
      (hasProd_one.congr_fun fun k => by
        have : ¬ Even (2 * k + 1) := by simp [parity_simps]
        simp [this])
      ((hasProd_eulerSeries 2 two_ne_zero).congr_fun fun k => by
        have : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
        simp only [this, ite_true, show 2 * (k + 1) = 2 * k + 1 + 1 by omega])
    rwa [one_mul] at hs
  have hmul : HasProd (fun i : ℕ => if Even (i + 1) then (1 : ℤ⟦X⟧) else
      (1 : ℤ⟦X⟧) + X ^ (i + 1)) (PODser * qEulerProduct 2) := by
    refine (hPOD.mul hf2).congr_fun fun i => ?_
    by_cases he : Even (i + 1)
    · simp only [he, ite_true]
      exact (geom_one_sub (i + 1) (Nat.succ_ne_zero i)).symm
    · simp [he]
  have hs := HasProd.even_mul_odd (f := fun i : ℕ => if Even (i + 1) then (1 : ℤ⟦X⟧) else
      (1 : ℤ⟦X⟧) + X ^ (i + 1))
    (hasProd_PDO.congr_fun fun k => by
      have : ¬ Even (2 * k + 1) := by simp [parity_simps]
      simp [this])
    (hasProd_one.congr_fun fun k => by
      have : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      simp [this])
  rw [mul_one] at hs
  exact hmul.unique hs

private lemma POD_mul_f1_f4 : PODser * (qEulerProduct 1 * qEulerProduct 4) = qEulerProduct 2 := by
  have hne := qEulerProduct_ne_zero (k := 2) (by decide)
  refine mul_left_cancel₀ hne ?_
  calc
    qEulerProduct 2 * (PODser * (qEulerProduct 1 * qEulerProduct 4))
        = (PODser * qEulerProduct 2) * (qEulerProduct 1 * qEulerProduct 4) := by ring
    _ = PDOser * (qEulerProduct 1 * qEulerProduct 4) := by rw [POD_mul_f2]
    _ = qEulerProduct 2 * qEulerProduct 2 := by rw [PDO_mul_f1_f4, sq]

private lemma P2_mul_f1 : P2ser * qEulerProduct 1 = ∏' k : ℕ, ((1 : ℤ⟦X⟧) - X ^ (4 * k + 2)) := by
  have hgen : Nat.Partition.genFun (fun i _ => if i % 4 ≠ 2 then (1 : ℤ) else 0) = P2ser := by
    ext n
    simp only [P2ser, coeff_mk, Nat.Partition.coeff_genFun, Finsupp.prod]
    simp_rw [prod_boole]
    rw [sum_boole, partsNotTwoModFourCount, Nat.Partition.restricted]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, Multiset.toFinsupp_support, Multiset.mem_toFinset]
  have hP2 : HasProd (fun i : ℕ => if (i + 1) % 4 ≠ 2 then
      (1 : ℤ⟦X⟧) + ∑' j : ℕ, X ^ ((i + 1) * (j + 1)) else 1) P2ser := by
    have h := Nat.Partition.hasProd_genFun (fun i _ => if i % 4 ≠ 2 then (1 : ℤ) else 0)
    rw [hgen] at h
    refine h.congr_fun fun i => ?_
    by_cases hm : (i + 1) % 4 ≠ 2 <;> simp [hm, PowerSeries.smul_eq_C_mul]
  have hmul : HasProd (fun i : ℕ => if (i + 1) % 4 ≠ 2 then (1 : ℤ⟦X⟧) else
      (1 : ℤ⟦X⟧) - X ^ (i + 1)) (P2ser * qEulerProduct 1) := by
    refine (hP2.mul (hasProd_eulerSeries 1 one_ne_zero)).congr_fun fun i => ?_
    by_cases hm : (i + 1) % 4 ≠ 2
    · rw [ite_eq_left hm, ite_eq_left hm, one_mul]
      exact (geom_one_sub (i + 1) (Nat.succ_ne_zero i)).symm
    · rw [ite_eq_right hm, ite_eq_right hm, one_mul, one_mul]
  have hO₂ := (multipliable_one_sub_X_pow_lin 4 2 (by norm_num)).hasProd
  have heven : HasProd (fun k : ℕ => if (2 * k + 1) % 4 ≠ 2 then (1 : ℤ⟦X⟧) else
      (1 : ℤ⟦X⟧) - X ^ (2 * k + 1)) 1 :=
    hasProd_one.congr_fun fun k => by
      have : (2 * k + 1) % 4 ≠ 2 := by omega
      simp [this]
  have hodd : HasProd (fun k : ℕ => if (2 * k + 1 + 1) % 4 ≠ 2 then (1 : ℤ⟦X⟧) else
      (1 : ℤ⟦X⟧) - X ^ (2 * k + 1 + 1)) (∏' k : ℕ, ((1 : ℤ⟦X⟧) - X ^ (4 * k + 2))) := by
    have hs := HasProd.even_mul_odd (f := fun k : ℕ => if (2 * k + 1 + 1) % 4 ≠ 2 then
        (1 : ℤ⟦X⟧) else (1 : ℤ⟦X⟧) - X ^ (2 * k + 1 + 1))
      (hO₂.congr_fun fun j => by
        have hmod : ¬ (2 * (2 * j) + 1 + 1) % 4 ≠ 2 := by omega
        simp only [hmod, ite_false, show 4 * j + 2 = 2 * (2 * j) + 1 + 1 by omega])
      (hasProd_one.congr_fun fun j => by
        have hmod : (2 * (2 * j + 1) + 1 + 1) % 4 ≠ 2 := by omega
        simp [hmod])
    rwa [mul_one] at hs
  have hs := HasProd.even_mul_odd (f := fun i : ℕ => if (i + 1) % 4 ≠ 2 then (1 : ℤ⟦X⟧) else
      (1 : ℤ⟦X⟧) - X ^ (i + 1)) heven hodd
  rw [one_mul] at hs
  exact hmul.unique hs

private lemma partsNotTwoModFour_eq_distinctOddParts (n : ℕ) :
    partsNotTwoModFourCount n = distinctOddPartsCount n := by
  have hser : P2ser = PODser := by
    have hne : qEulerProduct 1 * qEulerProduct 4 ≠ 0 :=
      mul_ne_zero (qEulerProduct_ne_zero le_rfl) (qEulerProduct_ne_zero (by decide))
    refine mul_right_cancel₀ hne ?_
    calc
      P2ser * (qEulerProduct 1 * qEulerProduct 4)
          = (P2ser * qEulerProduct 1) * qEulerProduct 4 := by ring
      _ = qEulerProduct 2 := by rw [P2_mul_f1, two_mod_four_split_f2]
      _ = PODser * (qEulerProduct 1 * qEulerProduct 4) := POD_mul_f1_f4.symm
  have hc := congrArg (coeff n) hser
  simp only [P2ser, PODser, coeff_mk] at hc
  exact Nat.cast_injective (R := ℤ) hc

/-! ### Square theta series identities -/

private noncomputable abbrev phiNegSq : ℤ⟦X⟧ :=
  expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)

private lemma phiNeg_mul_O : rescale (-1 : ℤ) squareThetaSeries * Oser = 1 := by
  have h := congrArg (rescale (-1 : ℤ)) overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
  simpa [Oser, map_mul, map_one, rescale_rescale] using h

private lemma phiNegSq_mul_f4 : phiNegSq * qEulerProduct 4 = qEulerProduct 2 ^ 2 := by
  have h1 : rescale (-1 : ℤ) squareThetaSeries * qEulerProduct 2 = qEulerProduct 1 ^ 2 := by
    calc
      rescale (-1 : ℤ) squareThetaSeries * qEulerProduct 2
          = (rescale (-1 : ℤ) squareThetaSeries * Oser) * qEulerProduct 1 ^ 2 := by
            rw [← O_mul_f1_sq]; ring
      _ = qEulerProduct 1 ^ 2 := by rw [phiNeg_mul_O, one_mul]
  have h2 := congrArg (expand 2 two_ne_zero) h1
  rw [map_mul, map_pow, expand_eulerSeries 2 2 two_ne_zero two_ne_zero,
    expand_eulerSeries 2 1 two_ne_zero one_ne_zero] at h2
  exact h2

private lemma PO_eq_phi_mul_expand_O : POser = squareThetaSeries * expand 2 two_ne_zero Oser := by
  have hresO : rescale (-1 : ℤ) Oser * qEulerProduct 2 ^ 5 =
      qEulerProduct 1 ^ 2 * qEulerProduct 4 ^ 2 := by
    have h := congrArg (rescale (-1 : ℤ)) O_mul_f1_sq
    rw [map_mul, map_pow, rescale_euler_two, rescale_f1_eq] at h
    have hne : qEulerProduct 2 ≠ 0 := qEulerProduct_ne_zero (by decide)
    refine mul_right_cancel₀ hne ?_
    calc
      (rescale (-1 : ℤ) Oser * qEulerProduct 2 ^ 5) * qEulerProduct 2
          = (rescale (-1 : ℤ) Oser * (PDOser * qEulerProduct 2) ^ 2) *
              (qEulerProduct 1 * qEulerProduct 4) ^ 2 := by
            have hp := congrArg (· ^ 2) PDO_mul_f1_f4
            linear_combination
              -(rescale (-1 : ℤ) Oser * qEulerProduct 2 ^ 2) * hp
      _ = qEulerProduct 2 * (qEulerProduct 1 * qEulerProduct 4) ^ 2 := by rw [h]
      _ = (qEulerProduct 1 ^ 2 * qEulerProduct 4 ^ 2) * qEulerProduct 2 := by ring
  have hexpO : expand 2 two_ne_zero Oser * qEulerProduct 2 ^ 2 = qEulerProduct 4 := by
    have h := congrArg (expand 2 two_ne_zero) O_mul_f1_sq
    rw [map_mul, map_pow, expand_eulerSeries 2 1 two_ne_zero one_ne_zero,
      expand_eulerSeries 2 2 two_ne_zero two_ne_zero] at h
    exact h
  have hprod : POser * rescale (-1 : ℤ) Oser = expand 2 two_ne_zero Oser := by
    have hne : (qEulerProduct 1 ^ 2 * qEulerProduct 4) * qEulerProduct 2 ^ 5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (qEulerProduct_ne_zero le_rfl))
        (qEulerProduct_ne_zero (by decide))) (pow_ne_zero 5 (qEulerProduct_ne_zero (by decide)))
    refine mul_right_cancel₀ hne ?_
    calc
      (POser * rescale (-1 : ℤ) Oser) * ((qEulerProduct 1 ^ 2 * qEulerProduct 4) *
            qEulerProduct 2 ^ 5)
          = (POser * (qEulerProduct 1 ^ 2 * qEulerProduct 4)) *
              (rescale (-1 : ℤ) Oser * qEulerProduct 2 ^ 5) := by ring
      _ = qEulerProduct 2 ^ 3 * (qEulerProduct 1 ^ 2 * qEulerProduct 4 ^ 2) := by
            rw [PO_mul_f1_sq_f4, hresO]
      _ = (expand 2 two_ne_zero Oser * qEulerProduct 2 ^ 2) *
            (qEulerProduct 1 ^ 2 * qEulerProduct 4 * qEulerProduct 2 ^ 3) := by
            rw [hexpO]; ring
      _ = expand 2 two_ne_zero Oser * ((qEulerProduct 1 ^ 2 * qEulerProduct 4) *
            qEulerProduct 2 ^ 5) := by ring
  calc
    POser = POser * (squareThetaSeries * rescale (-1 : ℤ) Oser) := by
      dsimp only [Oser]
      rw [overpartitionOdd_square_recurrence.theta_mul_rescale_genFun, mul_one]
    _ = squareThetaSeries * (POser * rescale (-1 : ℤ) Oser) := by ring
    _ = squareThetaSeries * expand 2 two_ne_zero Oser := by rw [hprod]

/-! ### Coefficient extraction helpers -/

private lemma natAbs_le_pentagonal_neg (k : ℤ) : k.natAbs ≤ pentagonal (-k) := by
  have h2 := two_mul_natCast_pentagonal_neg k
  zify
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [abs_of_neg hk]; nlinarith
  · subst hk; simp
  · rw [abs_of_pos hk]; nlinarith

private lemma toNat_pentagonal_neg (k : ℤ) :
    (k * (3 * k + 1) / 2).toNat = pentagonal (-k) := by
  have h : (pentagonal (-k) : ℤ) = k * (3 * k + 1) / 2 := by
    rw [natCast_pentagonal]; congr 1; ring
  rw [← h, Int.toNat_natCast]

private lemma toNat_two_pentagonal_neg (k : ℤ) :
    (k * (3 * k + 1)).toNat = 2 * pentagonal (-k) := by
  have h := two_mul_natCast_pentagonal_neg k
  have hnn : 0 ≤ k * (3 * k + 1) := by rw [← h]; positivity
  zify
  rw [Int.toNat_of_nonneg hnn, h]

private lemma coeff_f1_mul (G : ℤ⟦X⟧) (n : ℕ) :
    coeff n (qEulerProduct 1 * G) =
      ∑ k ∈ (Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs * coeff (n - (k * (3 * k + 1) / 2).toNat) G := by
  rw [qEulerProduct_one, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  let S := (Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ))
  have hinj : Set.InjOn (fun k : ℤ => (k * (3 * k + 1) / 2).toNat) S := by
    intro a _ b _ hab
    simp only [toNat_pentagonal_neg] at hab
    exact neg_injective (pentagonal_injective hab)
  refine sum_of_injOn (fun k : ℤ => (k * (3 * k + 1) / 2).toNat) hinj ?_ ?_ ?_
  · intro k hk
    have hle : k * (3 * k + 1) / 2 ≤ (n : ℤ) := (mem_filter.mp (mem_coe.mp hk)).2
    dsimp only
    rw [mem_coe, mem_range, toNat_pentagonal_neg]
    have h : (pentagonal (-k) : ℤ) = k * (3 * k + 1) / 2 := by
      rw [natCast_pentagonal]; congr 1; ring
    omega
  · intro i hi hmiss
    suffices i ∉ Set.range pentagonal by
      rw [coeff_pentagonalSeries_eq_zero ℤ this, zero_mul]
    rintro ⟨j, rfl⟩
    have hjle : pentagonal j ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    apply hmiss
    refine ⟨-j, ?_, by dsimp only; rw [toNat_pentagonal_neg, neg_neg]⟩
    have h1 := natAbs_le_pentagonal_neg (-j)
    rw [neg_neg] at h1
    have h1' : ((-j).natAbs : ℤ) ≤ pentagonal j := by exact_mod_cast h1
    rw [Int.natCast_natAbs, abs_le] at h1'
    have hcast : (-j) * (3 * (-j) + 1) / 2 = (pentagonal j : ℤ) := by
      rw [natCast_pentagonal]; congr 1; ring
    rw [mem_coe, mem_filter, mem_Icc, hcast]
    exact ⟨⟨by omega, by omega⟩, by exact_mod_cast hjle⟩
  · intro k _
    rw [toNat_pentagonal_neg, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg,
      Int.coe_negOnePow]

private lemma coeff_f2_mul (G : ℤ⟦X⟧) (n : ℕ) :
    coeff n (qEulerProduct 2 * G) =
      ∑ k ∈ (Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs * coeff (n - (k * (3 * k + 1)).toNat) G := by
  rw [eulerSeries_eq_expand 2 two_ne_zero, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  let S := (Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ))
  have hinj : Set.InjOn (fun k : ℤ => (k * (3 * k + 1)).toNat) S := by
    intro a _ b _ hab
    simp only [toNat_two_pentagonal_neg] at hab
    exact neg_injective (pentagonal_injective (by omega))
  refine sum_of_injOn (fun k : ℤ => (k * (3 * k + 1)).toNat) hinj ?_ ?_ ?_
  · intro k hk
    have hle : k * (3 * k + 1) ≤ (n : ℤ) := (mem_filter.mp (mem_coe.mp hk)).2
    dsimp only
    rw [mem_coe, mem_range, toNat_two_pentagonal_neg]
    have := two_mul_natCast_pentagonal_neg k
    omega
  · intro i hi hmiss
    rw [coeff_expand]
    split_ifs with hd
    · suffices i / 2 ∉ Set.range pentagonal by
        rw [coeff_pentagonalSeries_eq_zero ℤ this, zero_mul]
      rintro ⟨j, hj⟩
      have hi_eq : i = 2 * pentagonal j := by omega
      have hile : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      apply hmiss
      refine ⟨-j, ?_, by dsimp only; rw [toNat_two_pentagonal_neg, neg_neg, ← hi_eq]⟩
      have h1 := natAbs_le_pentagonal_neg (-j)
      have h2 := two_mul_natCast_pentagonal_neg (-j)
      rw [neg_neg] at h1 h2
      have h1' : ((-j).natAbs : ℤ) ≤ pentagonal j := by exact_mod_cast h1
      rw [Int.natCast_natAbs, abs_le] at h1'
      rw [mem_coe, mem_filter, mem_Icc, ← h2]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp
  · intro k _
    rw [toNat_two_pentagonal_neg, coeff_expand_mul, coeff_pentagonalSeries_pentagonal,
      Int.negOnePow_neg, Int.coe_negOnePow]

private lemma coeff_phiNegSq_mul (G : ℤ⟦X⟧) (n : ℕ) :
    coeff n (phiNegSq * G) =
      ∑ k ∈ (Icc (-(n : ℤ)) n).filter (fun k : ℤ => 2 * k ^ 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs * coeff (n - (2 * k ^ 2).toNat) G := by
  have h1 : coeff n (phiNegSq * G) = coeff n G +
      2 * ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => 2 * k ^ 2 ≤ n),
        (-1 : ℤ) ^ k * coeff (n - 2 * k ^ 2) G := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    let S := (Icc 1 n).filter (fun k : ℕ => 2 * k ^ 2 ≤ n)
    let degrees := S.image (fun k : ℕ => 2 * k ^ 2)
    have hsub : insert 0 degrees ⊆ range (n + 1) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)
    have hzero : 0 ∉ degrees := by
      intro h
      obtain ⟨k, hk, he⟩ := mem_image.mp h
      have := (mem_Icc.mp (mem_filter.mp hk).1).1
      simp_all
    have hinj : Set.InjOn (fun k : ℕ => 2 * k ^ 2) S := by
      intro a _ b _ hab
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.eq_of_mul_eq_mul_left (by decide) hab)
    rw [← sum_subset hsub fun i hi hiS => by
      have hi₀ : i ≠ 0 := fun h => hiS (h ▸ mem_insert_self ..)
      rw [phiNegSq, coeff_expand]
      split_ifs with hd
      · obtain ⟨j, rfl⟩ := hd
        have hj : j ≠ 0 := by omega
        rw [Nat.mul_div_cancel_left _ (by decide), coeff_rescale, coeff_squareThetaSeries,
          ite_eq_right hj]
        have hs : j ∉ (Icc 1 j).image (fun m => m ^ 2) := by
          intro hm
          obtain ⟨m, hmI, rfl⟩ := mem_image.mp hm
          have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
          have hmn : m ≤ n := by
            have := Nat.le_self_pow (by decide : 2 ≠ 0) m
            have := mem_range.mp hi
            omega
          exact hiS (mem_insert_of_mem (mem_image.mpr ⟨m,
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmn⟩, by have := mem_range.mp hi; omega⟩, rfl⟩))
        rw [ite_eq_right hs, mul_zero, zero_mul]
      · simp]
    have h0 : coeff 0 phiNegSq = 1 := by
      simpa [phiNegSq, coeff_expand, coeff_rescale] using coeff_squareThetaSeries_small.1
    rw [sum_insert hzero, h0, one_mul, Nat.sub_zero, sum_image hinj, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
    have hkm : k ^ 2 ∈ (Icc 1 (k ^ 2)).image (fun m => m ^ 2) :=
      mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1, Nat.le_self_pow (by decide) k⟩, rfl⟩
    rw [phiNegSq, coeff_expand_mul, coeff_rescale, coeff_squareThetaSeries,
      ite_eq_right (pow_ne_zero 2 (by omega)), ite_eq_left hkm]
    have hsign : (-1 : ℤ) ^ (k ^ 2) = (-1 : ℤ) ^ k := by
      by_cases he : Even k
      · rw [he.neg_one_pow, (he.pow_of_ne_zero (by decide : 2 ≠ 0)).neg_one_pow]
      · have ho := Nat.not_even_iff_odd.mp he
        rw [ho.neg_one_pow, (ho.pow (n := 2)).neg_one_pow]
    rw [hsign]
    ring
  rw [h1]
  let S := (Icc (-(n : ℤ)) n).filter (fun k : ℤ => 2 * k ^ 2 ≤ (n : ℤ))
  let Spos := (Icc 1 n).filter (fun k : ℕ => 2 * k ^ 2 ≤ n)
  let A : Finset ℤ := Spos.image (fun k : ℕ => (k : ℤ))
  let B : Finset ℤ := Spos.image (fun k : ℕ => -(k : ℤ))
  have hS : S = insert 0 (A ∪ B) := by
    ext k
    simp only [S, Spos, A, B, mem_insert, mem_union, mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hsq⟩
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · right; right
        refine ⟨k.natAbs, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have : (2 * (k.natAbs ^ 2 : ℕ) : ℤ) = 2 * k ^ 2 := by push_cast; rw [sq_abs]
        omega
      · left; rfl
      · right; left
        refine ⟨k.natAbs, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have : (2 * (k.natAbs ^ 2 : ℕ) : ℤ) = 2 * k ^ 2 := by push_cast; rw [sq_abs]
        omega
    · rintro (rfl | ⟨m, ⟨⟨hm1, hmn⟩, hsq⟩, rfl⟩ | ⟨m, ⟨⟨hm1, hmn⟩, hsq⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by exact_mod_cast hsq⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [neg_sq]
        exact_mod_cast hsq
  have h0AB : (0 : ℤ) ∉ A ∪ B := by
    simp only [A, B, Spos, mem_union, mem_image, mem_filter, mem_Icc]
    rintro (⟨m, ⟨⟨hm1, _⟩, _⟩, hm0⟩ | ⟨m, ⟨⟨hm1, _⟩, _⟩, hm0⟩) <;> omega
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    simp only [A, B, Spos, mem_image, mem_filter, mem_Icc]
    rintro _ ⟨m, ⟨⟨hm1, _⟩, _⟩, rfl⟩ ⟨r, ⟨⟨hr1, _⟩, _⟩, heq⟩
    omega
  change coeff n G + 2 * ∑ k ∈ Spos, _ = ∑ k ∈ S, _
  rw [hS, sum_insert h0AB, sum_union hAB,
    sum_image (fun _ _ _ _ h => Nat.cast_injective h),
    sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_injective h))]
  have hsumA : ∑ k ∈ Spos, (-1 : ℤ) ^ ((k : ℤ).natAbs) *
        coeff (n - (2 * (k : ℤ) ^ 2).toNat) G =
      ∑ k ∈ Spos, (-1 : ℤ) ^ k * coeff (n - 2 * k ^ 2) G := by
    refine sum_congr rfl fun k _ => ?_
    have hto : (2 * (k : ℤ) ^ 2).toNat = 2 * k ^ 2 := by
      exact_mod_cast Int.toNat_natCast (2 * k ^ 2)
    rw [Int.natAbs_natCast, hto]
  have hsumB : ∑ k ∈ Spos, (-1 : ℤ) ^ ((-(k : ℤ)).natAbs) *
        coeff (n - (2 * (-(k : ℤ)) ^ 2).toNat) G =
      ∑ k ∈ Spos, (-1 : ℤ) ^ k * coeff (n - 2 * k ^ 2) G := by
    refine sum_congr rfl fun k _ => ?_
    rw [neg_sq, Int.natAbs_neg, Int.natAbs_natCast]
    have hto : (2 * (k : ℤ) ^ 2).toNat = 2 * k ^ 2 := by
      exact_mod_cast Int.toNat_natCast (2 * k ^ 2)
    rw [hto]
  rw [hsumA, hsumB]
  simp [two_mul]

private def rcoeff (n : ℕ) : ℤ :=
  ∑ m ∈ Icc (-(n : ℤ)) n,
    if m * (3 * m + 1) / 2 = n then (-1 : ℤ) ^ ((m + 1) / 2).natAbs else 0

private lemma rcoeff_pentagonal_neg (k : ℤ) :
    rcoeff (pentagonal (-k)) = (-1 : ℤ) ^ ((k + 1) / 2).natAbs := by
  have hk : k ∈ Icc (-(pentagonal (-k) : ℤ)) (pentagonal (-k)) := by
    have := natAbs_le_pentagonal_neg k
    rw [mem_Icc]
    omega
  have heq : ∀ m : ℤ, m * (3 * m + 1) / 2 = (pentagonal (-k) : ℤ) ↔ m = k := by
    intro m
    have hm : (pentagonal (-m) : ℤ) = m * (3 * m + 1) / 2 := by
      rw [natCast_pentagonal]; congr 1; ring
    rw [← hm, Nat.cast_inj, pentagonal_inj, neg_inj]
  unfold rcoeff
  rw [sum_eq_single_of_mem k hk fun m _ hmk => ite_eq_right (by rw [heq]; exact hmk),
    ite_eq_left ((heq k).mpr rfl)]

private lemma rcoeff_eq_zero {n : ℕ} (hn : n ∉ Set.range pentagonal) : rcoeff n = 0 := by
  refine sum_eq_zero fun m _ => ite_eq_right ?_
  intro h
  have hm : (pentagonal (-m) : ℤ) = m * (3 * m + 1) / 2 := by
    rw [natCast_pentagonal]; congr 1; ring
  exact hn ⟨-m, by exact_mod_cast hm.trans h⟩

private noncomputable def Rser : ℤ⟦X⟧ := PowerSeries.mk rcoeff

private lemma Rser_eq_f2_mul_PDO : Rser = qEulerProduct 2 * PDOser := by
  ext n
  rw [Rser, coeff_mk, coeff_f2_mul]
  simpa [PDOser, rcoeff] using (oddDistincts_pentagonal_recurrence n).symm

end overpartitionsOddPartsClosed

open overpartitionsOddPartsClosed PowerSeries Finset

/-! ### Main theorems -/

/-- **Pentagonal recurrence for overpartitions into odd parts.** Let $\mathrm{po}(j)$ be the
number of overpartitions of $j$ into odd parts. For every natural number $n$, the sum
$\sum_k (-1)^k \, \mathrm{po}(n - k(3k+1)/2)$ over the integers $k$ with $k(3k+1)/2 \le n$
equals $(-1)^{\lceil m/2 \rceil}$ if $n = m(3m+1)/2$ for some integer $m$, and $0$ otherwise.

Such an $m$ is unique, since the numbers $m(3m+1)/2$ with $m$ an integer are distinct.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 3 (`integers-2026-A60-thm-3`). -/
public theorem overpartitionOdd_pentagonal_recurrence (n : ℕ) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs
          * (overpartitionOddPartsCount (n - (k * (3 * k + 1) / 2).toNat) : ℤ)
      = ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          if m * (3 * m + 1) / 2 = n then (-1 : ℤ) ^ ((m + 1) / 2).natAbs else 0 := by
  have h : qEulerProduct 1 * POser = Rser := by
    rw [mul_comm, PO_mul_f1, mul_comm, Rser_eq_f2_mul_PDO]
  have hc := congrArg (coeff n) h
  rw [coeff_f1_mul, Rser, coeff_mk] at hc
  simpa only [coeff_POser, rcoeff] using hc

/-- **Triangular recurrence for overpartitions into odd parts.** Write $\mathrm{po}(m)$ for the
number of overpartitions of $m$ into odd parts. For every natural number $n$, the sum
$\sum_{k \ge 0,\ k(k+1)/2 \le n} (-1)^{\lceil k/2 \rceil} \, \mathrm{po}(n - k(k+1)/2)$ equals
$1$ if $n = m(m+1)/2$ for some natural number $m$, and equals $0$ otherwise.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 4 (`integers-2026-A60-thm-4`). -/
public theorem overpartitionOdd_triangular_recurrence (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        (-1 : ℤ) ^ ((k + 1) / 2) * (overpartitionOddPartsCount (n - k * (k + 1) / 2) : ℤ)
      = if n ∈ (Finset.range (n + 1)).image (fun m => m * (m + 1) / 2) then 1 else 0 := by
  have h : psiNegSeries * POser = psiSeries := by
    have hne : qEulerProduct 1 ^ 2 * qEulerProduct 2 * qEulerProduct 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (qEulerProduct_ne_zero le_rfl))
        (qEulerProduct_ne_zero (by decide))) (qEulerProduct_ne_zero (by decide))
    refine mul_right_cancel₀ hne ?_
    calc
      (psiNegSeries * POser) * (qEulerProduct 1 ^ 2 * qEulerProduct 2 * qEulerProduct 4)
          = (psiNegSeries * qEulerProduct 2) *
              (POser * (qEulerProduct 1 ^ 2 * qEulerProduct 4)) := by ring
      _ = (qEulerProduct 1 * qEulerProduct 4) * qEulerProduct 2 ^ 3 := by
            rw [psiNeg_mul_f2, PO_mul_f1_sq_f4]
      _ = (psiSeries * qEulerProduct 1) *
            (qEulerProduct 1 * qEulerProduct 2 * qEulerProduct 4) := by rw [psi_mul_f1]; ring
      _ = psiSeries * (qEulerProduct 1 ^ 2 * qEulerProduct 2 * qEulerProduct 4) := by ring
  have hc := congrArg (coeff n) h
  rw [psiNegSeries, coeff_indexedSeries_mul triangle_injective le_triangle,
    coeff_psiSeries_eq_ite] at hc
  simp only [triangle, coeff_POser] at hc
  convert hc
  exact Finset.filter_congr_decidable _ _ _

/-- **Overpartitions into odd parts from partitions and pentagonal numbers.** Let
$\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $p(m)$ the number
of partitions of $m$. For every natural number $n$,
$\mathrm{po}(n) = \sum_k (-1)^{\lceil k/2 \rceil} p(n - k(3k+1)/2)$, the sum running over
the integers $k$ with $k(3k+1)/2 \le n$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 7 (`integers-2026-A60-thm-7`). -/
public theorem overpartitionOdd_eq_sum_partition_pentagonal (n : ℕ) :
    (overpartitionOddPartsCount n : ℤ)
      = ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
          (-1 : ℤ) ^ ((k + 1) / 2).natAbs
            * (Fintype.card (Nat.Partition (n - (k * (3 * k + 1) / 2).toNat)) : ℤ) := by
  have h : POser = Rser * Pser := by
    calc
      POser = POser * (Pser * qEulerProduct 1) := by rw [P_mul_f1, mul_one]
      _ = (POser * qEulerProduct 1) * Pser := by ring
      _ = Rser * Pser := by rw [PO_mul_f1, mul_comm PDOser, ← Rser_eq_f2_mul_PDO]
  have hc := congrArg (coeff n) h
  rw [coeff_POser, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  rw [hc]
  symm
  let S := (Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ))
  have hinj : Set.InjOn (fun k : ℤ => (k * (3 * k + 1) / 2).toNat) S := by
    intro a _ b _ hab
    simp only [toNat_pentagonal_neg] at hab
    exact neg_injective (pentagonal_injective hab)
  refine sum_of_injOn (fun k : ℤ => (k * (3 * k + 1) / 2).toNat) hinj ?_ ?_ ?_
  · intro k hk
    have hle : k * (3 * k + 1) / 2 ≤ (n : ℤ) := (mem_filter.mp (mem_coe.mp hk)).2
    dsimp only
    rw [mem_coe, mem_range, toNat_pentagonal_neg]
    have hcast : (pentagonal (-k) : ℤ) = k * (3 * k + 1) / 2 := by
      rw [natCast_pentagonal]; congr 1; ring
    omega
  · intro i hi hmiss
    suffices i ∉ Set.range pentagonal by
      rw [Rser, coeff_mk, rcoeff_eq_zero this, zero_mul]
    rintro ⟨j, rfl⟩
    have hjle : pentagonal j ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    apply hmiss
    refine ⟨-j, ?_, by dsimp only; rw [toNat_pentagonal_neg, neg_neg]⟩
    have h1 := natAbs_le_pentagonal_neg (-j)
    rw [neg_neg] at h1
    have h1' : ((-j).natAbs : ℤ) ≤ pentagonal j := by exact_mod_cast h1
    rw [Int.natCast_natAbs, abs_le] at h1'
    have hcast : (-j) * (3 * (-j) + 1) / 2 = (pentagonal j : ℤ) := by
      rw [natCast_pentagonal]; congr 1; ring
    rw [mem_coe, mem_filter, mem_Icc, hcast]
    exact ⟨⟨by omega, by omega⟩, by exact_mod_cast hjle⟩
  · intro k _
    rw [toNat_pentagonal_neg, Rser, coeff_mk, rcoeff_pentagonal_neg, Pser, coeff_mk]

/-- **Merca's triangular recurrence for partitions with distinct even parts.** Let
$\operatorname{ped}(m)$ be the number of partitions of $m$ in which no even part is repeated. For
every $n \ge 0$, the sum $\sum_{j \ge 0} (-1)^{\lceil j/2 \rceil} \operatorname{ped}(n - j(j+1)/2)$
over the $j$ with $j(j+1)/2 \le n$ equals $1$ if $n = k(k+1)$ for some integer $k \ge 0$, and $0$
otherwise.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 1, quoting M. Merca (via da Silva and Sakai)
(`integers-2026-A60-thm-1`). -/
public theorem distinctEvenParts_triangular_recurrence (n : ℕ) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ ((j + 1) / 2) * (distinctEvenPartsCount (n - j * (j + 1) / 2) : ℤ)
      = if n ∈ (Finset.range (n + 1)).image (fun k => k * (k + 1)) then 1 else 0 := by
  have h : psiNegSeries * PEDser = psiSeries.expand 2 two_ne_zero := by
    have hne : qEulerProduct 1 * qEulerProduct 2 ≠ 0 :=
      mul_ne_zero (qEulerProduct_ne_zero le_rfl) (qEulerProduct_ne_zero (by decide))
    refine mul_right_cancel₀ hne ?_
    calc
      (psiNegSeries * PEDser) * (qEulerProduct 1 * qEulerProduct 2)
          = (psiNegSeries * qEulerProduct 2) * (PEDser * qEulerProduct 1) := by ring
      _ = (qEulerProduct 1 * qEulerProduct 4) * qEulerProduct 4 := by
            rw [psiNeg_mul_f2, PED_mul_f1]
      _ = (psiSeries.expand 2 two_ne_zero * qEulerProduct 2) * qEulerProduct 1 := by
            rw [expand_psi_mul_f2]; ring
      _ = psiSeries.expand 2 two_ne_zero * (qEulerProduct 1 * qEulerProduct 2) := by ring
  have hc := congrArg (coeff n) h
  rw [psiNegSeries, coeff_indexedSeries_mul triangle_injective le_triangle,
    coeff_expand_psiSeries_eq_ite] at hc
  simp only [triangle, PEDser, coeff_mk] at hc
  convert hc
  exact Finset.filter_congr_decidable _ _ _

/-- **Merca's square recurrence for partitions with distinct even parts.** Let
$\operatorname{ped}(m)$ be the number of partitions of $m$ in which no even part is repeated. For
every $n \ge 0$, the sum $\sum_j (-1)^j \operatorname{ped}(n - 2j^2)$ over the integers $j$ with
$2j^2 \le n$ equals $1$ if $n = k(k+1)/2$ for some integer $k \ge 0$, and $0$ otherwise.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 2, quoting M. Merca (via da Silva and Sakai)
(`integers-2026-A60-thm-2`). -/
public theorem distinctEvenParts_square_recurrence (n : ℕ) :
    ∑ j ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun j : ℤ => 2 * j ^ 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ j.natAbs * (distinctEvenPartsCount (n - (2 * j ^ 2).toNat) : ℤ)
      = if n ∈ (Finset.range (n + 1)).image (fun k => k * (k + 1) / 2) then 1 else 0 := by
  have h : phiNegSq * PEDser = psiSeries := by
    have hne : qEulerProduct 1 * qEulerProduct 4 ≠ 0 :=
      mul_ne_zero (qEulerProduct_ne_zero le_rfl) (qEulerProduct_ne_zero (by decide))
    refine mul_right_cancel₀ hne ?_
    calc
      (phiNegSq * PEDser) * (qEulerProduct 1 * qEulerProduct 4)
          = (phiNegSq * qEulerProduct 4) * (PEDser * qEulerProduct 1) := by ring
      _ = qEulerProduct 2 ^ 2 * qEulerProduct 4 := by rw [phiNegSq_mul_f4, PED_mul_f1]
      _ = (psiSeries * qEulerProduct 1) * qEulerProduct 4 := by rw [psi_mul_f1]
      _ = psiSeries * (qEulerProduct 1 * qEulerProduct 4) := by ring
  have hc := congrArg (coeff n) h
  rw [coeff_phiNegSq_mul, coeff_psiSeries_eq_ite] at hc
  simpa only [PEDser, coeff_mk] using hc

/-- **Overpartitions into odd parts from partitions with distinct odd parts.** Let
$\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $\mathrm{pod}(m)$
the number of partitions of $m$ whose odd parts are distinct. For every natural number $n$,
$\mathrm{po}(n) = \sum_k \mathrm{pod}(n - k(k+1)/2)$, the sum running over the natural
numbers $k$ with $k(k+1)/2 \le n$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 6 (`integers-2026-A60-thm-6`). -/
public theorem overpartitionOdd_eq_sum_distinctOddParts_triangular (n : ℕ) :
    overpartitionOddPartsCount n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        distinctOddPartsCount (n - k * (k + 1) / 2) := by
  have h : POser = psiSeries * PODser := by
    have hne : qEulerProduct 1 ^ 2 * qEulerProduct 4 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (qEulerProduct_ne_zero le_rfl))
        (qEulerProduct_ne_zero (by decide))
    refine mul_right_cancel₀ hne ?_
    calc
      POser * (qEulerProduct 1 ^ 2 * qEulerProduct 4) = qEulerProduct 2 ^ 3 := PO_mul_f1_sq_f4
      _ = qEulerProduct 2 ^ 2 * qEulerProduct 2 := by ring
      _ = (psiSeries * qEulerProduct 1) * (PODser * (qEulerProduct 1 * qEulerProduct 4)) := by
            rw [psi_mul_f1, POD_mul_f1_f4]
      _ = (psiSeries * PODser) * (qEulerProduct 1 ^ 2 * qEulerProduct 4) := by ring
  have hc := congrArg (coeff n) h
  rw [coeff_POser, psiSeries, coeff_indexedSeries_mul triangle_injective le_triangle] at hc
  simp only [one_mul, triangle, PODser, coeff_mk] at hc
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum]
  convert hc
  exact Finset.filter_congr_decidable _ _ _

/-- **Overpartitions into odd parts from overpartitions and squares.** Let $\mathrm{po}(m)$
be the number of overpartitions of $m$ into odd parts and $\overline{p}(m)$ the number of
overpartitions of $m$. For every natural number $n$,
$\mathrm{po}(n) = \sum_k (-1)^k \, \overline{p}(n - 2k^2)$, the sum running over the
integers $k$ with $2k^2 \le n$.

With the partition function $p$ in place of $\overline{p}$ the identity fails at $n = 1$:
$\mathrm{po}(1) = 2$ but $p(1) = 1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 8 (`integers-2026-A60-thm-8`). -/
public theorem overpartitionOdd_eq_sum_overpartition_square (n : ℕ) :
    (overpartitionOddPartsCount n : ℤ) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => 2 * k ^ 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs * (Nat.card (Nat.Overpartition (n - (2 * k ^ 2).toNat)) : ℤ) := by
  have h : POser = phiNegSq * Oser := by
    have hne : qEulerProduct 1 ^ 2 * qEulerProduct 4 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (qEulerProduct_ne_zero le_rfl))
        (qEulerProduct_ne_zero (by decide))
    refine mul_right_cancel₀ hne ?_
    calc
      POser * (qEulerProduct 1 ^ 2 * qEulerProduct 4) = qEulerProduct 2 ^ 3 := PO_mul_f1_sq_f4
      _ = qEulerProduct 2 ^ 2 * qEulerProduct 2 := by ring
      _ = (phiNegSq * qEulerProduct 4) * (Oser * qEulerProduct 1 ^ 2) := by
            rw [phiNegSq_mul_f4, O_mul_f1_sq]
      _ = (phiNegSq * Oser) * (qEulerProduct 1 ^ 2 * qEulerProduct 4) := by ring
  have hc := congrArg (coeff n) h
  rw [coeff_POser, coeff_phiNegSq_mul] at hc
  simpa only [coeff_Oser] using hc

/-- **Overpartitions of odd numbers into odd parts.** Let $\mathrm{po}(m)$ be the number of
overpartitions of $m$ into odd parts and $\overline{p}(m)$ the number of overpartitions of $m$.
For every natural number $n$,
$\mathrm{po}(2n+1) = 2 \sum_k \overline{p}(n - 2k(k+1))$, the sum running over the natural
numbers $k$ with $2k(k+1) \le n$.

With the partition function $p$ in place of $\overline{p}$ the identity fails at $n = 1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 9 (`integers-2026-A60-thm-9`). -/
public theorem overpartitionOdd_odd_eq_two_mul_sum_overpartition (n : ℕ) :
    overpartitionOddPartsCount (2 * n + 1) =
      2 * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 2 * k * (k + 1) ≤ n),
        Nat.card (Nat.Overpartition (n - 2 * k * (k + 1))) := by
  have hc := congrArg (coeff (2 * n + 1)) PO_eq_phi_mul_expand_O
  rw [coeff_POser, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  dsimp only at hc
  apply Nat.cast_injective (R := ℤ)
  rw [hc, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, mul_sum]
  symm
  let S := (range (n + 1)).filter (fun k => 2 * k * (k + 1) ≤ n)
  have hinj : Set.InjOn (fun k : ℕ => (2 * k + 1) ^ 2) S := by
    intro a _ b _ hab
    have := Nat.pow_left_injective (by decide : 2 ≠ 0) hab
    omega
  refine sum_of_injOn (fun k : ℕ => (2 * k + 1) ^ 2) hinj ?_ ?_ ?_
  · intro k hk
    have hle := (mem_filter.mp (mem_coe.mp hk)).2
    dsimp only
    rw [mem_coe, mem_range]
    have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
    omega
  · intro i hi hmiss
    rw [coeff_expand]
    split_ifs with hd
    · rw [coeff_squareThetaSeries]
      have hi0 : i ≠ 0 := by omega
      rw [ite_eq_right hi0]
      suffices hnsq : i ∉ (Icc 1 i).image (fun m => m ^ 2) by
        rw [ite_eq_right hnsq, zero_mul]
      intro hm
      obtain ⟨m, hmI, rfl⟩ := mem_image.mp hm
      have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
      have hodd : Odd m := by
        by_contra h
        have he := Nat.not_odd_iff_even.mp h
        obtain ⟨r, rfl⟩ := he
        have : (r + r) ^ 2 = 4 * r ^ 2 := by ring
        have := mem_range.mp hi
        omega
      obtain ⟨k, rfl⟩ := hodd
      have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
      have hle : 2 * k * (k + 1) ≤ n := by have := mem_range.mp hi; omega
      have hkn : k ≤ n := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact Nat.zero_le n
        · nlinarith
      exact hmiss ⟨k, mem_coe.mpr (mem_filter.mpr ⟨mem_range_succ_iff.mpr hkn, hle⟩), rfl⟩
    · simp
  · intro k hk
    have hle := (mem_filter.mp hk).2
    have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
    have hsub : 2 * n + 1 - (2 * k + 1) ^ 2 = 2 * (n - 2 * k * (k + 1)) := by omega
    have hmem : (2 * k + 1) ^ 2 ∈ (Icc 1 ((2 * k + 1) ^ 2)).image (fun m => m ^ 2) :=
      mem_image.mpr ⟨2 * k + 1, mem_Icc.mpr ⟨by omega, Nat.le_self_pow (by decide) _⟩, rfl⟩
    rw [hsub, coeff_expand_mul, coeff_Oser, coeff_squareThetaSeries,
      ite_eq_right (by omega), ite_eq_left hmem]

/-- **Overpartitions of even numbers into odd parts.** Let $\mathrm{po}(m)$ be the number of
overpartitions of $m$ into odd parts and $\overline{p}(m)$ the number of overpartitions of $m$.
For every natural number $n$,
$\mathrm{po}(2n) = \overline{p}(n) + 2 \sum_k \overline{p}(n - 2k^2)$, the sum running over
the integers $k \ge 1$ with $2k^2 \le n$.

The sum cannot start at $k = 0$: at $n = 0$ that would give
$\overline{p}(0) + 2 \, \overline{p}(0) = 3$, whereas $\mathrm{po}(0) = 1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 10 (`integers-2026-A60-thm-10`). -/
public theorem overpartitionOdd_even_eq_sum_overpartition (n : ℕ) :
    overpartitionOddPartsCount (2 * n) =
      Nat.card (Nat.Overpartition n) +
        2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 * k ^ 2 ≤ n),
          Nat.card (Nat.Overpartition (n - 2 * k ^ 2)) := by
  have hc := congrArg (coeff (2 * n)) PO_eq_phi_mul_expand_O
  rw [coeff_POser, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  dsimp only at hc
  apply Nat.cast_injective (R := ℤ)
  rw [hc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  let S := (Icc 1 n).filter (fun k => 2 * k ^ 2 ≤ n)
  let degrees := S.image (fun k : ℕ => (2 * k) ^ 2)
  have hsub : insert 0 degrees ⊆ range (2 * n + 1) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      have hle := (mem_filter.mp hk).2
      rw [mem_range]
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
  have hzero : 0 ∉ degrees := by
    intro h
    obtain ⟨k, hk, he⟩ := mem_image.mp h
    have := (mem_Icc.mp (mem_filter.mp hk).1).1
    simp_all
  have hinj : Set.InjOn (fun k : ℕ => (2 * k) ^ 2) S := by
    intro a _ b _ hab
    have := Nat.pow_left_injective (by decide : 2 ≠ 0) hab
    omega
  rw [← sum_subset hsub fun i hi hiS => by
    have hi0 : i ≠ 0 := fun h => hiS (h ▸ mem_insert_self ..)
    rw [coeff_expand]
    split_ifs with hd
    · rw [coeff_squareThetaSeries, ite_eq_right hi0]
      suffices hnsq : i ∉ (Icc 1 i).image (fun m => m ^ 2) by
        rw [ite_eq_right hnsq, zero_mul]
      intro hm
      obtain ⟨m, hmI, rfl⟩ := mem_image.mp hm
      have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
      have heven : Even m := by
        by_contra h
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp h
        have : (2 * r + 1) ^ 2 = 4 * r ^ 2 + 4 * r + 1 := by ring
        have := mem_range.mp hi
        omega
      obtain ⟨k, rfl⟩ := heven
      have hsq : (k + k) ^ 2 = 4 * k ^ 2 := by ring
      have hle : 2 * k ^ 2 ≤ n := by have := mem_range.mp hi; omega
      have hkn : k ≤ n := by
        have := Nat.le_self_pow (by decide : 2 ≠ 0) k
        omega
      exact hiS (mem_insert_of_mem (mem_image.mpr ⟨k,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hkn⟩, hle⟩, by ring⟩))
    · simp]
  rw [sum_insert hzero, coeff_squareThetaSeries_small.1, one_mul, Nat.sub_zero,
    coeff_expand_mul, coeff_Oser, sum_image hinj, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
  have hle := (mem_filter.mp hk).2
  have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
  have hsub' : 2 * n - (2 * k) ^ 2 = 2 * (n - 2 * k ^ 2) := by omega
  have hmem : (2 * k) ^ 2 ∈ (Icc 1 ((2 * k) ^ 2)).image (fun m => m ^ 2) :=
    mem_image.mpr ⟨2 * k, mem_Icc.mpr ⟨by omega, Nat.le_self_pow (by decide) _⟩, rfl⟩
  rw [hsub', coeff_expand_mul, coeff_Oser, coeff_squareThetaSeries,
    ite_eq_right (pow_ne_zero 2 (by omega)), ite_eq_left hmem]

/-- **Overpartitions into odd parts from partitions with no part congruent to 2 modulo 4.**
Let $\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $P_2(m)$ the
number of partitions of $m$ with no part congruent to $2$ modulo $4$. For every natural
number $n$, $\mathrm{po}(n) = \sum_k P_2(n - k(k+1)/2)$, the sum running over the natural
numbers $k$ with $k(k+1)/2 \le n$.

The case $n = 0$ is included: there both sides equal $1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 11 (`integers-2026-A60-thm-11`). -/
public theorem overpartitionOdd_eq_sum_partsNotTwoModFour_triangular (n : ℕ) :
    overpartitionOddPartsCount n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        partsNotTwoModFourCount (n - k * (k + 1) / 2) := by
  simp_rw [partsNotTwoModFour_eq_distinctOddParts]
  exact overpartitionOdd_eq_sum_distinctOddParts_triangular n

/-- **Parity of a triangular sum of partitions with no part congruent to 2 modulo 4.** Write
$P_2(m)$ for the number of partitions of $m$ with no part congruent to $2$ modulo $4$. For every
positive integer $n$, the sum $\sum_{k \ge 0,\ k(k+1)/2 \le n} P_2(n - k(k+1)/2)$ is even.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Corollary 3 (`integers-2026-A60-cor-3`). -/
public theorem partsNotTwoModFour_triangular_sum_even (n : ℕ) (hn : 0 < n) :
    Even (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
      partsNotTwoModFourCount (n - k * (k + 1) / 2)) := by
  simp_rw [partsNotTwoModFour_eq_distinctOddParts]
  exact distinctOddParts_triangular_sum_even n hn

/-- **Bipartitions into distinct parts from the partition function.** Let $q(n)$ be the number of
ordered pairs of partitions into distinct parts whose sizes add up to $n$, and let $p(m)$ be the
number of partitions of $m$. For every $n \ge 0$, $q(n) = \sum_{k \ge 0} p(n - k(k+1)/2)$, where
the sum runs over the $k$ with $k(k+1)/2 \le n$.

The source states this for $n > 0$; it also holds at $n = 0$, where both sides equal $1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 12 (`integers-2026-A60-thm-12`). -/
public theorem distinctPartsBipartition_eq_sum_partition_triangular (n : ℕ) :
    distinctPartsBipartitionCount n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        Fintype.card (Nat.Partition (n - k * (k + 1) / 2)) := by
  have h : Qser = psiSeries * Pser := by
    have hne : qEulerProduct 1 ^ 2 ≠ 0 := pow_ne_zero 2 (qEulerProduct_ne_zero le_rfl)
    refine mul_right_cancel₀ hne ?_
    calc
      Qser * qEulerProduct 1 ^ 2 = (PDser * qEulerProduct 1) ^ 2 := by rw [Qser_eq]; ring
      _ = qEulerProduct 2 ^ 2 := by rw [PD_mul_f1]
      _ = (psiSeries * qEulerProduct 1) * (Pser * qEulerProduct 1) := by
            rw [psi_mul_f1, P_mul_f1, mul_one]
      _ = (psiSeries * Pser) * qEulerProduct 1 ^ 2 := by ring
  have hc := congrArg (coeff n) h
  rw [Qser, coeff_mk, psiSeries, coeff_indexedSeries_mul triangle_injective le_triangle] at hc
  simp only [one_mul, triangle, Pser, coeff_mk] at hc
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum]
  convert hc
  exact Finset.filter_congr_decidable _ _ _

/-- **Overpartitions into odd parts and partitions into distinct odd parts.** Let
$\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $\mathrm{pdo}(m)$
the number of partitions of $m$ into distinct odd parts. For every natural number $n$, the
sum $\sum_k (-1)^k \, \mathrm{po}(n - k(3k+1)/2)$ over the integers $k$ with
$k(3k+1)/2 \le n$ equals the sum $\sum_k (-1)^k \, \mathrm{pdo}(n - k(3k+1))$ over the
integers $k$ with $k(3k+1) \le n$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 13 (`integers-2026-A60-thm-13`). -/
public theorem overpartitionOdd_pentagonal_sum_eq_oddDistincts (n : ℕ) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) / 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs
          * (overpartitionOddPartsCount (n - (k * (3 * k + 1) / 2).toNat) : ℤ)
      = ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ)),
          (-1 : ℤ) ^ k.natAbs
            * ((Nat.Partition.oddDistincts (n - (k * (3 * k + 1)).toNat)).card : ℤ) := by
  exact (overpartitionOdd_pentagonal_recurrence n).trans (oddDistincts_pentagonal_recurrence n).symm

/-- **Pentagonal recurrence for partitions into distinct parts.** Let $\operatorname{pd}(m)$ be the
number of partitions of $m$ into distinct parts. For every $n \ge 0$, the sum
$\sum_k (-1)^k \operatorname{pd}(n - k(3k+1))$ over the integers $k$ with $k(3k+1) \le n$ equals
$1$ if $n = m(m+1)/2$ for some integer $m \ge 0$, and $0$ otherwise.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Corollary 5 (`integers-2026-A60-cor-5`). -/
public theorem distincts_pentagonal_recurrence (n : ℕ) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs
          * ((Nat.Partition.distincts (n - (k * (3 * k + 1)).toNat)).card : ℤ)
      = if n ∈ (Finset.range (n + 1)).image (fun m => m * (m + 1) / 2) then 1 else 0 := by
  have h : qEulerProduct 2 * PDser = psiSeries := by
    refine mul_right_cancel₀ (qEulerProduct_ne_zero (k := 1) le_rfl) ?_
    calc
      (qEulerProduct 2 * PDser) * qEulerProduct 1
          = qEulerProduct 2 * (PDser * qEulerProduct 1) := by ring
      _ = qEulerProduct 2 ^ 2 := by rw [PD_mul_f1]; ring
      _ = psiSeries * qEulerProduct 1 := psi_mul_f1.symm
  have hc := congrArg (coeff n) h
  rw [coeff_f2_mul, coeff_psiSeries_eq_ite] at hc
  simpa only [PDser, coeff_mk] using hc

/-- **Overpartitions into odd parts and partitions into distinct parts.** Write $\mathrm{po}(m)$
for the number of overpartitions of $m$ into odd parts and $\mathrm{pd}(m)$ for the number of
partitions of $m$ into distinct parts. For every natural number $n$,
$\sum_{k \ge 0,\ k(k+1)/2 \le n} (-1)^{\lceil k/2 \rceil} \, \mathrm{po}(n - k(k+1)/2) =
\sum_{k \in \mathbb{Z},\ k(3k+1) \le n} (-1)^k \, \mathrm{pd}(n - k(3k+1))$.

The sum on the left runs over $k \ge 0$ only. Taken over all integers $k$ it would double, since
$k$ and $-1 - k$ give the same term, and the identity would fail at $n = 0$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 14 (`integers-2026-A60-thm-14`). -/
public theorem overpartitionOdd_triangular_sum_eq_distincts (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        (-1 : ℤ) ^ ((k + 1) / 2) * (overpartitionOddPartsCount (n - k * (k + 1) / 2) : ℤ)
      = ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ)),
          (-1 : ℤ) ^ k.natAbs
            * ((Nat.Partition.distincts (n - (k * (3 * k + 1)).toNat)).card : ℤ) :=
  (overpartitionOdd_triangular_recurrence n).trans (distincts_pentagonal_recurrence n).symm

end

end MetaMathlibExt
