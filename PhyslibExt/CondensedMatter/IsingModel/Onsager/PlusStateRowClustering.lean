/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge
public import PhyslibExt.CondensedMatter.IsingModel.PlusStateErgodic

/-!

# Clustering of the plus state along a lattice axis

`YangLatticeMagnetizationBridge` identifies `Ising.magnetization 2 β` with Yang's closed form under
three named `Prop`s. This file proves one of them, `PlusStateRowClustering β`, for every `β ≥ 0`:

`⟨σ_{0,0} σ_{N,0}⟩⁺_β → m*(β)²` as `N → ∞`.

It is proved in every dimension `d ≥ 1`, along the first coordinate axis, at zero field.

## i. Overview

Write `A_x = {σ_x = +}` and `p = μ⁺(A_0)`. Since `σ_x = 2·1_{A_x} - 1`,

`⟨σ_0 σ_x⟩⁺ = 4 μ⁺(A_0 ∩ A_x) - 2 μ⁺(A_0) - 2 μ⁺(A_x) + 1`, and `m* = 2p - 1`.

The plus state is translation invariant (`iptp_plusState_isTranslationInvariant`), so
`μ⁺(A_x) = p`, and it suffices to show `μ⁺(A_0 ∩ A_{N e₁}) → p²`.

* **Lower bound (FKG).** `p² ≤ μ⁺(A_0 ∩ A_x)` for every `x` (`ipe_plusState_fkg_multiOpen`).
* **Upper bound (plus-box domination).** For `x` outside the box `Λ_{N₀}`, comparing with the plus
  measure on `Λ_{N₀}` gives `μ⁺_{Λ_m}(A_0 ∩ A_x) ≤ μ⁺_{Λ_{N₀}}(A_0) · μ⁺_{Λ_m}(A_x)` for `m ≥ N₀`
  (`icb_box_cross_cap`); passing to the subsequential limit `m → ∞` that defines the plus state,
  `μ⁺(A_0 ∩ A_x) ≤ μ⁺_{Λ_{N₀}}(A_0) · p`. Choosing `N₀` along that subsequence so that
  `μ⁺_{Λ_{N₀}}(A_0) ≤ p + δ` gives `μ⁺(A_0 ∩ A_{N e₁}) ≤ (p + δ) p` for every `N > N₀`.

No hypothesis is assumed beyond `β ≥ 0`: in particular no named `Prop` is introduced here.

## ii. Key results

- `StatMech.Onsager.plusState_axisTwoPoint_tendsto` : `⟨σ_0 σ_{N e₁}⟩⁺_β → m*(β)²` on `ℤ^d`, `d ≥ 1`
- `StatMech.Onsager.plusStateRowClustering` : `PlusStateRowClustering β` for every `β ≥ 0`
- `StatMech.Onsager.ising2D_magnetization_eq_yang_of_szego` : the bridge with the clustering
  hypothesis discharged (two named `Prop`s remain: strong Szegő and the McCoy–Wu identity)

## iii. Table of contents

- A. Spins as indicators
- B. Translation invariance of one-site events
- C. The FKG lower bound and the plus-box upper bound
- D. Clustering along an axis
- E. Discharging `PlusStateRowClustering`

## iv. References

- C. M. Fortuin, P. W. Kasteleyn and J. Ginibre, *Correlation inequalities on some partially ordered
  sets*, Comm. Math. Phys. 22 (1971) 89–103
- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter (1988; 2nd ed. 2011), Chapter 14
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems: A Concrete Mathematical
  Introduction*, Cambridge University Press (2017), Chapter 3
-/

@[expose] public section

namespace StatMech.Onsager

open MeasureTheory Filter Topology Set
open StatMech.ConfigSpace StatMech.Lattice StatMech.FK StatMech.Percolation
open StatMech.Ising hiding origin

variable {d : ℕ}

/-! ## A. Spins as indicators -/

/-- The one-site event `A_x = {σ_x = +}`. -/
abbrev plusAt (x : Site d) : Set (ConfigSpace (Site d)) := fmu_multiOpen ({x} : Finset (Site d))

lemma measurableSet_plusAt (x : Site d) : MeasurableSet (plusAt x) :=
  fmu_multiOpen_measurable _

/-- `σ_x σ_y = 4·1_{A_x ∩ A_y} - 2·1_{A_x} - 2·1_{A_y} + 1`, pointwise. -/
lemma spin_mul_spin_eq (x y : Site d) (ω : ConfigSpace (Site d)) :
    Ising.spin ω x * Ising.spin ω y =
      4 * (plusAt x ∩ plusAt y).indicator (fun _ => (1 : ℝ)) ω
        - 2 * (plusAt x).indicator (fun _ => (1 : ℝ)) ω
        - 2 * (plusAt y).indicator (fun _ => (1 : ℝ)) ω + 1 := by
  rcases Bool.eq_false_or_eq_true (ω x) with hx | hx <;>
  rcases Bool.eq_false_or_eq_true (ω y) with hy | hy <;>
  simp [Ising.spin, plusAt, fmu_multiOpen, Set.indicator, hx, hy] <;> norm_num

/-- `σ_x = 2·1_{A_x} - 1`, pointwise. -/
lemma spin_eq_indicator (x : Site d) (ω : ConfigSpace (Site d)) :
    Ising.spin ω x = 2 * (plusAt x).indicator (fun _ => (1 : ℝ)) ω - 1 := by
  rcases Bool.eq_false_or_eq_true (ω x) with hx | hx <;>
  simp [Ising.spin, plusAt, fmu_multiOpen, Set.indicator, hx]
  norm_num

section Integrals

variable (μ : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure μ]

lemma integral_spin_eq (x : Site d) :
    ∫ ω, Ising.spin ω x ∂μ = 2 * μ.real (plusAt x) - 1 := by
  have hI : Integrable ((plusAt x).indicator (fun _ : ConfigSpace (Site d) => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_plusAt x)
  simp_rw [spin_eq_indicator x]
  rw [integral_sub (hI.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_const (1 : ℝ) (measurableSet_plusAt x)]
  simp

lemma integral_spin_mul_spin_eq (x y : Site d) :
    ∫ ω, Ising.spin ω x * Ising.spin ω y ∂μ =
      4 * μ.real (plusAt x ∩ plusAt y) - 2 * μ.real (plusAt x) - 2 * μ.real (plusAt y) + 1 := by
  have hmx := measurableSet_plusAt x
  have hmy := measurableSet_plusAt y
  have hIx : Integrable ((plusAt x).indicator (fun _ : ConfigSpace (Site d) => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hmx
  have hIy : Integrable ((plusAt y).indicator (fun _ : ConfigSpace (Site d) => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hmy
  have hIxy : Integrable
      ((plusAt x ∩ plusAt y).indicator (fun _ : ConfigSpace (Site d) => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hmx.inter hmy)
  simp_rw [spin_mul_spin_eq x y]
  rw [integral_add ?_ (integrable_const 1), integral_sub ?_ (hIy.const_mul 2),
    integral_sub (hIxy.const_mul 4) (hIx.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_indicator_const (1 : ℝ) (hmx.inter hmy), integral_indicator_const (1 : ℝ) hmx,
    integral_indicator_const (1 : ℝ) hmy]
  · simp
  · exact (hIxy.const_mul 4).sub (hIx.const_mul 2)
  · exact ((hIxy.const_mul 4).sub (hIx.const_mul 2)).sub (hIy.const_mul 2)

end Integrals

/-! ## B. Translation invariance of one-site events -/

/-- The site `N e₁ = (N, 0, …, 0)` of `ℤ^d`. -/
noncomputable abbrev axisSite (hd : 1 ≤ d) (N : ℕ) : Site d := icb_shiftVec ⟨0, hd⟩ (N : ℤ)

/-- The translate of `A_0` by `N e₁` is `A_{N e₁}`. -/
lemma shift_preimage_plusAt_origin (hd : 1 ≤ d) (N : ℕ) :
    (shift (Multiplicative.ofAdd (- axisSite hd N)) : ConfigSpace (Site d) → ConfigSpace (Site d))
        ⁻¹' plusAt (origin d) = plusAt (axisSite hd N) := by
  classical
  rw [plusAt, fmu_shift_multiOpen, Finset.image_singleton, icb_inv_smul]
  congr 2
  funext i
  simp [origin]

/-- `μ⁺(A_{N e₁}) = μ⁺(A_0)`. -/
lemma plusState_real_plusAt_axis (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    (plusState d β 0 : Measure (ConfigSpace (Site d))).real (plusAt (axisSite hd N))
      = (plusState d β 0 : Measure (ConfigSpace (Site d))).real (plusAt (origin d)) := by
  rw [← shift_preimage_plusAt_origin hd N]
  exact fmc_real_preimage_shift (iptp_plusState_isTranslationInvariant hβ le_rfl) _
    (measurableSet_plusAt _)

/-- For `N₀ < N`, the site `N e₁` lies outside the box `Λ_{N₀}`. -/
lemma axisSite_notMem_box (hd : 1 ≤ d) {N₀ N : ℕ} (hN : N₀ < N) :
    axisSite hd N ∉ box d N₀ := by
  have hR : (N₀ : ℤ) + |origin d ⟨0, hd⟩| < (N : ℤ) := by
    simpa [origin] using hN
  have h := icb_shifted_notMem_box (d := d) ⟨0, hd⟩ (N := N₀) (R := (N : ℤ))
    (x := origin d) hR
  rwa [icb_inv_smul, show origin d + icb_shiftVec ⟨0, hd⟩ (N : ℤ) = axisSite hd N by
    funext i; simp [origin]] at h

/-! ## C. The FKG lower bound and the plus-box upper bound -/

/-- FKG: `μ⁺(A_0) μ⁺(A_{N e₁}) ≤ μ⁺(A_0 ∩ A_{N e₁})`. -/
lemma plusState_fkg_axis (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    (plusState d β 0 : Measure (ConfigSpace (Site d))).real (plusAt (origin d)) ^ 2
      ≤ (plusState d β 0 : Measure (ConfigSpace (Site d))).real
          (plusAt (origin d) ∩ plusAt (axisSite hd N)) := by
  have h := ipe_plusState_fkg_multiOpen (d := d) hβ 0 {origin d} {axisSite hd N}
  rw [plusState_real_plusAt_axis hd hβ N] at h
  rw [sq]; exact h

/-- Plus-box domination: for every `δ > 0` there is `N₀` with
`μ⁺(A_0 ∩ A_{N e₁}) ≤ (μ⁺(A_0) + δ) μ⁺(A_0)` for all `N > N₀`. -/
lemma plusState_upper_axis (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N, N₀ < N →
      (plusState d β 0 : Measure (ConfigSpace (Site d))).real
          (plusAt (origin d) ∩ plusAt (axisSite hd N))
        ≤ ((plusState d β 0 : Measure (ConfigSpace (Site d))).real (plusAt (origin d)) + δ)
          * (plusState d β 0 : Measure (ConfigSpace (Site d))).real (plusAt (origin d)) := by
  classical
  set μ := (plusState d β 0 : Measure (ConfigSpace (Site d))) with hμ
  set p := μ.real (plusAt (origin d)) with hp
  obtain ⟨φ, hφ, hconv⟩ := plusState_isInfiniteVolumeState d β 0
  have hc0 : Tendsto (fun k => (plusMeasure d (φ k) β 0 : Measure (ConfigSpace (Site d))).real
      (plusAt (origin d))) atTop (𝓝 p) :=
    hconv.tendsto_real_of_isClopen (ipe_multiOpen_isClopen _)
  obtain ⟨K, hK⟩ :=
    (hc0.eventually (eventually_le_nhds (by linarith : p < p + δ))).exists_forall_of_atTop
  refine ⟨φ K, fun N hN => ?_⟩
  set S : Finset (Site d) := {axisSite hd N} with hS
  have hSout : ∀ x ∈ S, x ∉ box d (φ K) := by
    intro x hx
    rw [hS, Finset.mem_singleton] at hx
    subst hx
    exact axisSite_notMem_box hd hN
  have hcCap : Tendsto (fun k => (plusMeasure d (φ k) β 0 : Measure (ConfigSpace (Site d))).real
      (plusAt (origin d) ∩ fmu_multiOpen S)) atTop
      (𝓝 (μ.real (plusAt (origin d) ∩ fmu_multiOpen S))) :=
    hconv.tendsto_real_of_isClopen ((ipe_multiOpen_isClopen _).inter (ipe_multiOpen_isClopen S))
  have hcS : Tendsto (fun k => (plusMeasure d (φ k) β 0 : Measure (ConfigSpace (Site d))).real
      (fmu_multiOpen S)) atTop (𝓝 (μ.real (fmu_multiOpen S))) :=
    hconv.tendsto_real_of_isClopen (ipe_multiOpen_isClopen S)
  have hbound : ∀ᶠ k in atTop,
      (plusMeasure d (φ k) β 0 : Measure (ConfigSpace (Site d))).real
          (plusAt (origin d) ∩ fmu_multiOpen S)
        ≤ (plusMeasure d (φ K) β 0 : Measure (ConfigSpace (Site d))).real (plusAt (origin d))
          * (plusMeasure d (φ k) β 0 : Measure (ConfigSpace (Site d))).real (fmu_multiOpen S) := by
    filter_upwards [eventually_ge_atTop K] with k hk
    exact icb_box_cross_cap (hφ.monotone hk) β 0 hβ le_rfl (measurableSet_plusAt _)
      (fmu_multiOpen_isIncreasing _) S hSout
  have hlim := le_of_tendsto_of_tendsto hcCap (tendsto_const_nhds.mul hcS) hbound
  have hSeq : fmu_multiOpen S = plusAt (axisSite hd N) := rfl
  rw [hSeq, plusState_real_plusAt_axis hd hβ N] at hlim
  have hp0 : 0 ≤ p := measureReal_nonneg
  calc μ.real (plusAt (origin d) ∩ plusAt (axisSite hd N))
      ≤ (plusMeasure d (φ K) β 0 : Measure (ConfigSpace (Site d))).real (plusAt (origin d)) * p :=
        hlim
    _ ≤ (p + δ) * p := mul_le_mul_of_nonneg_right (hK K le_rfl) hp0

/-! ## D. Clustering along an axis -/

/-- `μ⁺(A_0 ∩ A_{N e₁}) → μ⁺(A_0)²`. -/
lemma plusState_cap_axis_tendsto (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun N : ℕ => (plusState d β 0 : Measure (ConfigSpace (Site d))).real
        (plusAt (origin d) ∩ plusAt (axisSite hd N))) atTop
      (𝓝 ((plusState d β 0 : Measure (ConfigSpace (Site d))).real (plusAt (origin d)) ^ 2)) := by
  set μ := (plusState d β 0 : Measure (ConfigSpace (Site d))) with hμ
  set p := μ.real (plusAt (origin d)) with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun N =>
    lt_of_lt_of_le ha (plusState_fkg_axis hd hβ N), fun a ha => ?_⟩
  obtain ⟨N₀, hN₀⟩ := plusState_upper_axis hd hβ (δ := (a - p ^ 2) / 2) (by linarith)
  filter_upwards [eventually_gt_atTop N₀] with N hN
  have h := hN₀ N hN
  have : ((a - p ^ 2) / 2) * p ≤ (a - p ^ 2) / 2 :=
    mul_le_of_le_one_right (by linarith) hp1
  nlinarith

/-- **Clustering of the plus state along a lattice axis.** On `ℤ^d`, `d ≥ 1`, for every `β ≥ 0`,
`⟨σ_0 σ_{N e₁}⟩⁺_β → m*(β)²` as `N → ∞`. -/
theorem plusState_axisTwoPoint_tendsto (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun N : ℕ => ∫ ω, Ising.spin ω (origin d) * Ising.spin ω (axisSite hd N)
        ∂(plusState d β 0 : Measure (ConfigSpace (Site d)))) atTop
      (𝓝 (Ising.magnetization d β ^ 2)) := by
  set μ := (plusState d β 0 : Measure (ConfigSpace (Site d))) with hμ
  have : IsProbabilityMeasure μ := (plusState d β 0).2
  set p := μ.real (plusAt (origin d)) with hp
  have hm : Ising.magnetization d β = 2 * p - 1 := integral_spin_eq μ (origin d)
  have heq : (fun N : ℕ => ∫ ω, Ising.spin ω (origin d) * Ising.spin ω (axisSite hd N) ∂μ)
      = fun N => 4 * μ.real (plusAt (origin d) ∩ plusAt (axisSite hd N)) - 4 * p + 1 := by
    funext N
    rw [integral_spin_mul_spin_eq μ, plusState_real_plusAt_axis hd hβ N]
    ring
  rw [heq, hm]
  have h := ((plusState_cap_axis_tendsto hd hβ).const_mul 4).sub_const (4 * p) |>.add_const 1
  convert h using 2
  ring

/-! ## E. Discharging `PlusStateRowClustering` -/

lemma rowSite_eq_axisSite (N : ℕ) : rowSite N = axisSite (d := 2) (by norm_num) N := by
  funext i
  simp only [rowSite, axisSite, icb_shiftVec]
  congr 1

/-- **`PlusStateRowClustering β` holds for every `β ≥ 0`.** This discharges the clustering
hypothesis of `YangLatticeMagnetizationBridge`. -/
theorem plusStateRowClustering {β : ℝ} (hβ : 0 ≤ β) : PlusStateRowClustering β := by
  have h := plusState_axisTwoPoint_tendsto (d := 2) (by norm_num) hβ
  unfold PlusStateRowClustering plusRowTwoPoint
  simp_rw [rowSite_eq_axisSite]
  exact h

/-- **The bridge with clustering discharged.** Under the strong Szegő theorem and the McCoy–Wu
Toeplitz identity (the two named `Prop`s that remain), `Ising.magnetization 2 β` equals Yang's
closed form for every `β > β_c`. -/
theorem ising2D_magnetization_eq_yang_of_szego {β : ℝ} (hβ : ons_betaC < β)
    (hS : StrongSzegoTheorem) (hT : McCoyWuToeplitzIdentity β) :
    Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang hβ hS hT (plusStateRowClustering (by linarith [ons_betaC_pos]))

/-- The two hypotheses that remain after clustering is discharged. -/
def YangLatticeHypotheses' : Prop :=
  StrongSzegoTheorem ∧ ∀ β, ons_betaC < β → McCoyWuToeplitzIdentity β

/-- `YangLatticeHypotheses` reduces to strong Szegő plus the McCoy–Wu identity. -/
theorem yangLatticeHypotheses_of (H : YangLatticeHypotheses') : YangLatticeHypotheses :=
  ⟨H.1, fun β hβ => ⟨H.2 β hβ, plusStateRowClustering (by linarith [ons_betaC_pos])⟩⟩

end StatMech.Onsager
