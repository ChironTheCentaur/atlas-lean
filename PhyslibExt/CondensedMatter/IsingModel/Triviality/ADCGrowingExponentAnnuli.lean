/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBlockGlueUncond
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBufferTwoCrossings

/-!
# Growing-exponent wide annuli (P35-C11a)

#122 (`ADCWideAnnulusChain`) and #125 (`ADCBoxMixingProductReduction`) build the 4D block-spin
Wick limit on geometric blocks with a **fixed** exponent `m`: block `j` has shell
`[4^{m^{2j}}, 4^{m^{2j+1}})` and mixing radii `ρin = 4^{m^{2j+1}}`, `ρout = ρin^m`.

At fixed `m` the buffer `[ρin, ρin^m)` spans `log₂ ρin, …, m log₂ ρin`, a harmonic sum
`Σ 1/k ≈ log m = O(1)` of dyadic scales. Two independent 4D clusters avoid each other on such a
buffer with probability bounded below (heuristic, marginal intersection in `d = 4`), so #127's
`InfVol4SingleCurrentBufferSwitch` and #130's `InfVol4BufferTwoDisjointCrossings` are not
expected to tend to `0` at fixed `m` (planner audit, Wave 20; not proved here).

This file lets the exponent grow with `R`:

  `m(R) = max 4 (⌊log₂ ⌊log₄ L(R)⌋⌋)`,   `T(R) = ivGeoIndexTrim (m R) (L R)`.

## Proved

* `tendsto_ivGeoJ_grow`: the number of geometric blocks `J(R) = ⌊log_{m²} ⌊log₄ L⌋⌋ → ∞`.
  With `K = ⌊log₄ L⌋` and `m = ⌊log₂ K⌋` (eventually `≥ 4`), `(m²)^c ≤ 2^m ≤ K` as soon as
  `m^{2c} ≤ 2^m`, which holds eventually (`eventually_pow_le_two_pow`). So
  `J ≈ log K / (2 log log K)`, the planner's estimate.
* `tendsto_card_ivGeoIndexTrim_grow` (`#T → ∞`), `tendsto_ivGeoJ_half_grow` (`min T → ∞`),
  `ivGeoOut_pow_le_grow` (`ρout^{m(R)²} ≤ L`, from #125's `ivGeoOut_pow_le`).
* `tendsto_ivGrowM`, `ivGeoHi_pow_four_pow_le`, `tendsto_log_four_ivGrowM`: the exponent grows,
  and every buffer `[ρin, ρin^{m(R)})` contains the `⌊log₄ m(R)⌋ + 1 → ∞` radii
  `ρin^{4^i} ≤ ρout`, consecutive ones in ratio exactly `(·)^4` (the `m = 4` buffer).
* `infVol4BlockGlue_geoGrow`: #128's unconditional block glue for an `R`-dependent exponent
  `m(R) ≥ 4` (the infrared constant does not depend on `m`), and
  `infVol4BlockGlue_growingAnnuli` with `γ → 0` on `T(R)`.
* `ivGeo_sumLocal_grow`: the shells are sum-local for an `R`-dependent exponent.

## Headlines

* `adc_4d_infinite_volume_block_wick_of_growingExponent_singleCurrent`: on `T(R)` with exponent
  `m(R)`, the wide moment ratio on good points (`η → 0`), the bad-source weight (`η' → 0`),
  single-current box mixing (`ε → 0`) and the source buffer weight (`η'' → 0`) give the 4D
  block-spin Wick limit and `m₂ → ∞`. No glue hypothesis.
* `adc_4d_infinite_volume_block_wick_of_growingExponent_twoCrossings`: the same with #130's
  `InfVol4BufferTwoDisjointCrossings` (`ε → 0`) in place of single-current box mixing.

## Scope

The four remaining named Props are restated on the growing-exponent blocks; none is proved
here. The fixed-`m` audit is a heuristic about the size of `ε`; nothing in this file depends on
it. `#T → ∞` is slow: `#T ≥ 1` needs `⌊log₄ L⌋ ≥ 2^{30}`.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. The growing exponent and the block count -/

section Count

/-- **The growing exponent:** `m(L) = max 4 ⌊log₂ ⌊log₄ L⌋⌋`. -/
noncomputable def ivGrowM (L : ℕ) : ℕ := max 4 (Nat.log 2 (Nat.log 4 L))

lemma four_le_ivGrowM (L : ℕ) : 4 ≤ ivGrowM L := le_max_left _ _

/-- Polynomial below exponential: eventually `k^c ≤ 2^k`. -/
theorem eventually_pow_le_two_pow (c : ℕ) : ∀ᶠ k : ℕ in atTop, k ^ c ≤ 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt c (r := (2 : ℝ)) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_lt_one h2] at hk
  exact_mod_cast hk.le

/-- `⌊log₂ ⌊log₄ L⌋⌋ → ∞` as `L → ∞`. -/
theorem tendsto_log_two_log_four {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => Nat.log 2 (Nat.log 4 (L R))) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [tendsto_atTop.1 hL (4 ^ 2 ^ c)] with R hR
  exact Nat.le_log_of_pow_le (by norm_num) (Nat.le_log_of_pow_le (by norm_num) hR)

/-- **The exponent grows:** `m(L R) → ∞`. -/
theorem tendsto_ivGrowM {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivGrowM (L R)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_log_two_log_four hL)

/-- **`J → ∞` for the growing exponent:** `⌊log_{m(L)²} ⌊log₄ L⌋⌋ → ∞`. -/
theorem tendsto_ivGeoJ_grow {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivGeoJ (ivGrowM (L R)) (L R)) atTop atTop := by
  have hk := tendsto_log_two_log_four hL
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [hk.eventually (eventually_pow_le_two_pow (2 * c)), hk.eventually_ge_atTop 4,
    hL.eventually_ge_atTop 4] with R hpow h4 hL4
  set K := Nat.log 4 (L R) with hK
  set k := Nat.log 2 K with hkK
  have hK0 : K ≠ 0 := by
    have : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by simpa using hL4)
    omega
  have hm : ivGrowM (L R) = k := max_eq_right h4
  have hm2 : 1 < ivGrowM (L R) ^ 2 := by rw [hm]; nlinarith
  unfold ivGeoJ
  refine Nat.le_log_of_pow_le hm2 ?_
  calc (ivGrowM (L R) ^ 2) ^ c = k ^ (2 * c) := by rw [hm, ← pow_mul]
    _ ≤ 2 ^ k := hpow
    _ ≤ K := Nat.pow_log_le_self 2 hK0

/-- **Enough blocks:** `#T(R) → ∞` on the trimmed growing-exponent index set. -/
theorem tendsto_card_ivGeoIndexTrim_grow {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => (ivGeoIndexTrim (ivGrowM (L R)) (L R)).card) atTop atTop := by
  refine tendsto_atTop_mono (fun R => ?_)
    ((tendsto_sub_atTop_nat 1).comp (tendsto_half_atTop (tendsto_ivGeoJ_grow hL)))
  simp only [Function.comp, ivGeoIndexTrim, Nat.card_Ico]
  omega

/-- **Smallest block index → ∞** on the growing-exponent index set. -/
theorem tendsto_ivGeoJ_half_grow {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivGeoJ (ivGrowM (L R)) (L R) / 2) atTop atTop :=
  tendsto_half_atTop (tendsto_ivGeoJ_grow hL)

/-- Every index of `T(R)` is at least `⌊J/2⌋`. -/
lemma ivGeoIndexTrim_ge {m L j : ℕ} (hj : j ∈ ivGeoIndexTrim m L) : ivGeoJ m L / 2 ≤ j :=
  ivGeoIndex_ge (ivGeoIndexTrim_subset _ _ hj)

/-- **The outer radius stays below `L^{1/m(R)²}`:** `ρout^{m(R)²} ≤ L` on `T(R)`. -/
theorem ivGeoOut_pow_le_grow {L j : ℕ} (hL : 4 ≤ L) (hj : j ∈ ivGeoIndexTrim (ivGrowM L) L) :
    ivGeoOut (ivGrowM L) j ^ (ivGrowM L ^ 2) ≤ L :=
  ivGeoOut_pow_le (le_trans (by norm_num) (four_le_ivGrowM L)) hL hj

/-- `ρin ≤ ρout` for every exponent `m ≥ 1`. -/
lemma ivGeoHi_le_out {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : ivGeoHi m j ≤ ivGeoOut m j := by
  rw [← ivGeoHi_pow]
  exact Nat.le_self_pow (by omega) _

/-- **Sub-scales of the buffer:** for `4^i ≤ m`, `ρin^{4^i} ≤ ρout = ρin^m`. The radii
`ρin^{4^i}`, `i ≤ ⌊log₄ m⌋`, are consecutive `m = 4` buffers inside `[ρin, ρout]`. -/
theorem ivGeoHi_pow_four_pow_le {m i : ℕ} (hi : 4 ^ i ≤ m) (j : ℕ) :
    ivGeoHi m j ^ 4 ^ i ≤ ivGeoOut m j := by
  rw [← ivGeoHi_pow]
  have h1 : 1 ≤ ivGeoHi m j := Nat.one_le_pow _ _ (by norm_num)
  exact Nat.pow_le_pow_right h1 hi

/-- Consecutive sub-scale radii are in ratio `(·)^4`. -/
lemma ivGeoHi_pow_four_pow_succ (m j i : ℕ) :
    (ivGeoHi m j ^ 4 ^ i) ^ 4 = ivGeoHi m j ^ 4 ^ (i + 1) := by
  rw [← pow_mul, pow_succ]

/-- **The number of sub-scales grows:** `⌊log₄ m(L R)⌋ → ∞`. -/
theorem tendsto_log_four_ivGrowM {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => Nat.log 4 (ivGrowM (L R))) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [tendsto_atTop.1 (tendsto_ivGrowM hL) (4 ^ c)] with R hR
  exact Nat.le_log_of_pow_le (by norm_num) hR

/-- Every sub-scale index `i ≤ ⌊log₄ m⌋` fits: `4^i ≤ m`. -/
lemma four_pow_le_of_le_log {m i : ℕ} (hm : m ≠ 0) (hi : i ≤ Nat.log 4 m) : 4 ^ i ≤ m :=
  (Nat.pow_le_pow_right (by norm_num) hi).trans (Nat.pow_log_le_self 4 hm)

end Count

/-! ## B. Block glue and sum-locality for an `R`-dependent exponent -/

section Grow

open Classical in
/-- **Unconditional block glue for an `R`-dependent exponent (#128 lifted).** For `m R ≥ 4`,
any `L`, any blocks `b` and index sets `T` with indices `≥ t R`, `InfVol4BlockGlue` holds for the
wide shell family on `[4^{m(R)^{2j}}, 4^{m(R)^{2j+1}})` with `γ R = K · 2^{-t R}`; `K` is the
absolute constant of `infVol4BlockGlue_geo`, independent of `m`. No hypothesis. -/
theorem infVol4BlockGlue_geoGrow (mR : ℕ → ℕ) (hm : ∀ R, 4 ≤ mR R) (L : ℕ → ℕ)
    (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ) (t : ℕ → ℕ) (ht : ∀ R, ∀ j ∈ T R, t R ≤ j) :
    ∃ K : ℝ, 0 ≤ K ∧ InfVol4BlockGlue L T b
      (ivWideShellEv b (fun R j => ivGeoLo (mR R) j) fun R j => ivGeoHi (mR R) j)
      (fun R => K * (1 / 2) ^ t R) := by
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_box_pointwise_ir
  refine ⟨2 * glueConst * C ^ 2, by unfold glueConst; positivity, ?_⟩
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set Z : {v // v ∈ boxFinset 4 n} → ℝ := fun u => wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1)
  have hZ0 : ∀ u, 0 ≤ Z u := fun u => wInt_nonneg (reRootedWeight_nonneg G
    betaC_four_pos.le hJ _ _ _ _ _ _ u) fun _ => zero_le_one
  have hsumZ : ∑ u, Z u ≤ ivCard n X₁ X₂ X₃ X₄ :=
    sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ ∅ _ ∅ X₁ X₃
  have hK0 : 0 ≤ glueConst * C ^ 2 := by unfold glueConst; positivity
  have hT : ∑ j ∈ T R, glueConst * C ^ 2 * ((1 / 2) ^ t R * (1 / 2) ^ j) ≤
      2 * glueConst * C ^ 2 * (1 / 2) ^ t R := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h2 := sum_half_pow_le (T R)
    have hp : (0 : ℝ) ≤ (1 / 2) ^ t R := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 hp)]
  calc ∑ u : {v // v ∈ boxFinset 4 n}, ∑ j ∈ T R, wInt (ivRW n X₁ X₂ X₃ X₄ u)
        (fun q => if ivWideShellEv b (fun R j => ivGeoLo (mR R) j)
            (fun R j => ivGeoHi (mR R) j) R n X₁ X₃ u j q ∧
            ¬ blockHit (fun k q => ivHit n X₁ X₃ u k q) (b R) j q
          then 1 else 0)
      ≤ ∑ u : {v // v ∈ boxFinset 4 n}, ∑ j ∈ T R,
          glueConst * C ^ 2 * ((1 / 2) ^ t R * (1 / 2) ^ j) * Z u :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j hj =>
          wInt_geoShell_notHit_le (hm R) hC.le hIR n X₁ X₂ X₃ X₄ u b R j (t R) (ht R j hj)
    _ = (∑ j ∈ T R, glueConst * C ^ 2 * ((1 / 2) ^ t R * (1 / 2) ^ j)) * ∑ u, Z u := by
        rw [Finset.sum_mul_sum, Finset.sum_comm]
    _ ≤ (2 * glueConst * C ^ 2 * (1 / 2) ^ t R) * ivCard n X₁ X₂ X₃ X₄ :=
        mul_le_mul hT hsumZ (Finset.sum_nonneg fun u _ => hZ0 u)
          (by unfold glueConst; positivity)

/-- **The geometric shells are sum-local** for an `R`-dependent exponent `m R ≥ 1`, at
`ρin = 4^{m(R)^{2j+1}}`, `ρout = 4^{m(R)^{2j+2}}`. -/
theorem ivGeo_sumLocal_grow (mR : ℕ → ℕ) (hm : ∀ R, 1 ≤ mR R) (T : ℕ → Finset ℕ)
    (b : ℕ → ℕ → Finset ℕ) :
    IvEvSumLocal T (ivWideShellEv b (fun R j => ivGeoLo (mR R) j) fun R j => ivGeoHi (mR R) j)
      (fun R j => ivGeoHi (mR R) j) fun R j => ivGeoOut (mR R) j := by
  refine ivWideShellEv_sumLocal (fun R j _ => le_rfl) fun R j _ j' _ hjj' => ?_
  unfold ivGeoOut ivGeoLo
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (hm R) (by omega))

/-- **Block glue on the growing-exponent trimmed blocks, unconditional,** with `γ → 0`. -/
theorem infVol4BlockGlue_growingAnnuli :
    ∃ γ : ℕ → ℝ, (∀ R, 0 ≤ γ R) ∧ Tendsto γ atTop (nhds 0) ∧
      InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
        (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
        (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
        (ivWideShellEv
          (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
          (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
          fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) γ := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  obtain ⟨K, hK, h⟩ := infVol4BlockGlue_geoGrow (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R)))
    (fun R => four_le_ivGrowM _) (fun R => Nat.sqrt (Nat.sqrt R))
    (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
    (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
    (fun R => ivGeoJ (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)) / 2)
    fun R j hj => ivGeoIndexTrim_ge hj
  exact ⟨_, fun R => mul_nonneg hK (by positivity),
    tendsto_glue_error (tendsto_ivGeoJ_half_grow hL), h⟩

end Grow

/-! ## C. Headlines -/

section Headline

/-- **Headline (P35-C11a, single-current form):** at `L R = ⌊R^{1/4}⌋`, exponent
`m(R) = max 4 ⌊log₂ ⌊log₄ L⌋⌋` and trimmed blocks `T(R) = ivGeoIndexTrim (m R) (L R)`: the wide
moment ratio on good points at a constant `0 < c₀ ≤ 1` (`η → 0`), the bad-source weight
(`η' → 0`), single-current box mixing (`ε → 0`) and the source buffer weight (`η'' → 0`) give the
4D block-spin Wick limit and `m₂ → ∞`. The block glue is discharged (#128 lifted). -/
theorem adc_4d_infinite_volume_block_wick_of_growingExponent_singleCurrent
    {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε η'' : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  obtain ⟨γ, hγ, hγt, hglue⟩ := infVol4BlockGlue_growingAnnuli
  exact adc_4d_infinite_volume_block_wick_of_sumLocalBlockEv
    (fun R j _ => ivGeoBlock_subset _ _ _)
    (fun R => ivGeoBlock_disjoint (le_trans (by norm_num) (four_le_ivGrowM _)) _ _)
    (tendsto_card_ivGeoIndexTrim_grow hL)
    (ivGeo_sumLocal_grow _ (fun R => le_trans (by norm_num) (four_le_ivGrowM _)) _ _) hc₀ hc₁
    (fun R => mul_nonneg hc₀.le (add_nonneg (hη R) (hη' R)))
    (fun R => add_nonneg (mul_nonneg (by norm_num) (hε R)) (hη'' R)) hγ
    (by simpa using (hηt.add hη't).const_mul c₀) (by simpa using (hεt.const_mul 4).add hη''t)
    hγt (evHitDeficit_of_wideMomentRatio hc₀.le (wideMomentRatio_of_on_of_bad hon hbad))
    (sumBoxMixing_of_singleCurrent hε hsingle hbuf) hglue

/-- **Headline (P35-C11a):** as
`adc_4d_infinite_volume_block_wick_of_growingExponent_singleCurrent`, with #130's two disjoint
buffer crossings (`ε → 0` on the growing buffers `[ρin, ρin^{m(R)})`) in place of single-current
box mixing. -/
theorem adc_4d_infinite_volume_block_wick_of_growingExponent_twoCrossings
    {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε η'' : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hcross : InfVol4BufferTwoDisjointCrossings
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_growingExponent_singleCurrent hc₀ hc₁ hη hη' hε hη''
    hηt hη't hεt hη''t hon hbad
    (singleCurrentBoxMixing_of_twoCrossings
      (fun R j => ivGeoHi_le_out (le_trans (by norm_num) (four_le_ivGrowM _)) j) hcross) hbuf

end Headline

end Triviality
end Ising
end StatMech
