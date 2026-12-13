/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog

/-!
# Simon–Lebowitz and Blow-Up for the Infinite-Volume Ising Susceptibility

`Ising4DLogCorrections` states its susceptibility results under named hypotheses on the
infinite-volume free-boundary susceptibility `χ(β) = ∑_x ⟨σ_0σ_x⟩_β`. This file proves two of
them for every `d ≥ 2`, and reduces a third to differentiability alone.

* **Blow-up** (`isingSuscBlowUp_of_two_le`): `χ(β) → ∞` as `β ↑ β_c(d)`. At `β_c` the box sums
  of `⟨σ_0σ_x⟩_{β_c}` over `Λ_R` are at least `(R + 1) / (2d tanh β_c)`
  (`critical_ising_ball_susceptibility_ge`, from the sharpness theorem). Each
  `⟨σ_0σ_x⟩_β` is lower semicontinuous from the left (it dominates the continuous box correlations),
  so every finite box sum, and hence `χ`, is large for `β` close to `β_c`.
* **Integrated Simon–Lebowitz** (`isingSusc_sub_le_simonLebowitz`): for `0 ≤ s ≤ t < β_c(d)`,
  `χ(t) - χ(s) ≤ 2d (t - s) χ(t)²`. On a box, the exact Lebowitz differential inequality
  (`hasDerivAt_vertexSusceptibility_le_lebowitz`) with `⟨σ_vσ_x⟩_{Λ} ≤ ⟨σ_0σ_{x-v}⟩` and degree
  `≤ 2d` gives `χ_Λ' ≤ 2d χ²`; the mean value theorem and the box limit give the claim.
* **Simon–Lebowitz** (`isingSimonLebowitz_of_nonneg`): `IsingSimonLebowitz d β₀` for every
  `β₀ ≥ 0`. Where `χ` is differentiable the right difference quotients converge to `χ'`; where it
  is not, `deriv χ = 0`.
* **Mean-field bound `γ ≥ 1`, no hypotheses** (`isingSusc_ge_meanfield`): for `0 ≤ β < β_c(d)`,
  `1 / (2d (β_c - β)) ≤ χ(β)`. A partition of `[s, t]` turns the integrated inequality into
  `1/χ(s) - 1/χ(t) ≤ 2d (t - s)` (`isingSusc_inv_sub_le`) without using differentiability, and
  blow-up sends `1/χ(t) → 0`.
* **Regularity** (`isingSuscRegular_iff_differentiable`): `χ ≥ 1` on `[β₀, β_c(d))` is proved
  (`isingSusc_summable_subcritical`), so `IsingSuscRegular d β₀` is equivalent to the new named
  hypothesis `IsingSuscDifferentiable d β₀`: `χ` is differentiable on the window.

## Corollaries in `d = 4`

`ising4dSusc_two_sided_log_of_differentiable` and
`ising4dSusc_log_ratio_tendsto_one_of_differentiable` restate the P12/P24 log window with only
`IsingSuscDifferentiable 4 β₀` and `IsingAizenmanGraham 4 β₀ c` left as hypotheses. The lower
half `1 / (8 (β_c(4) - β)) ≤ χ(β)` is unconditional (`ising4dSusc_ge_meanfield`).

Not proved here: differentiability of `χ` in `β` below `β_c`. The natural route needs continuity
in `β` of the infinite-volume four-point functions (uniform convergence of the box derivatives),
which this repository does not yet have.
-/

@[expose] public section

open Filter Topology

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness

section SuscRegularity

/-! ### A. Basic facts -/

lemma isr_betaC_eq_tilde {d : ℕ} (hd : 2 ≤ d) : Ising.betaC d = tildeBetaCIsing d := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd, isingFK_betaC_eq_tildeBetaCIsing hd]

lemma isr_betaC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Ising.betaC d := by
  rw [isr_betaC_eq_tilde hd]
  exact tildeBetaCIsing_pos hd

/-- The infinite-volume two-point function is nondecreasing in `β ≥ 0`. -/
lemma isr_freePhys_mono {d : ℕ} {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (x : Site d) :
    freePhysTwoPoint d β x ≤ freePhysTwoPoint d γ x := by
  unfold freePhysTwoPoint
  split_ifs
  · exact le_rfl
  · exact freeTwoPoint_mono_beta hβ hβγ _ _

/-- `χ` is nondecreasing on `[0, β_c(d))`. -/
lemma isr_susc_mono {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ)
    (hγ : γ < Ising.betaC d) : isingSusc d β ≤ isingSusc d γ := by
  obtain ⟨hsβ, -, -⟩ := isingSusc_summable_subcritical hd hβ (hβγ.trans_lt hγ)
  obtain ⟨hsγ, -, -⟩ := isingSusc_summable_subcritical hd (hβ.trans hβγ) hγ
  exact Summable.tsum_le_tsum (fun x => isr_freePhys_mono hβ hβγ x) hsβ hsγ

lemma isr_one_le_susc {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC d) :
    1 ≤ isingSusc d β := by
  exact (isingSusc_summable_subcritical hd hβ hlt).2.1

/-! ### B. Blow-up at `β_c` -/

/-- Left lower semicontinuity of `⟨σ_0σ_x⟩_β` at any `β₁ > 0`. -/
lemma isr_freePhys_eventually_gt {d : ℕ} {β₁ : ℝ} (hβ₁ : 0 < β₁) (x : Site d) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ β in 𝓝[<] β₁, freePhysTwoPoint d β₁ x - ε < freePhysTwoPoint d β x := by
  by_cases hx : x = Percolation.origin d
  · refine Eventually.of_forall fun β => ?_
    simp only [freePhysTwoPoint, hx, ↓reduceIte]
    linarith
  · simp only [freePhysTwoPoint, hx, ↓reduceIte]
    set o := Percolation.origin d
    have hlim : Tendsto (fun n => freeBoxTwoPoint d n β₁ o x) atTop
        (𝓝 (freeTwoPoint d β₁ o x)) := by
      simpa [freeBoxTwoPoint, freeTwoPoint] using
        integral_freeMeasure_spinProd_tendsto_freeState d β₁ hβ₁.le
          ({o, x} : Finset (Site d))
    obtain ⟨R, hR⟩ := Lattice.finite_subset_box (↑({o, x} : Finset (Site d)) : Set (Site d))
      (Finset.finite_toSet _)
    obtain ⟨n, hnR, hn⟩ := ((eventually_ge_atTop R).and
      ((tendsto_order.1 hlim).1 (freeTwoPoint d β₁ o x - ε / 2) (by linarith))).exists
    have hsub : ({o, x} : Finset (Site d)) ⊆ Ising.boxFinset d n := fun z hz =>
      Ising.mem_boxFinset.mpr (box_mono d hnR (hR hz))
    have hcont := (continuous_freeBoxTwoPoint n o x hsub).continuousAt (x := β₁)
    have hev : ∀ᶠ β in 𝓝 β₁, freeTwoPoint d β₁ o x - ε < freeBoxTwoPoint d n β o x :=
      (tendsto_order.1 hcont).1 _ (by linarith)
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds,
      (lt_mem_nhds hβ₁).filter_mono nhdsWithin_le_nhds] with β hβ hβpos
    exact hβ.trans_le (freeBoxTwoPoint_le_freeTwoPoint β hβpos.le n o x hsub)

/-- **Blow-up of the susceptibility (`d ≥ 2`):** `χ(β) → ∞` as `β ↑ β_c(d)`. This is
`IsingSuscBlowUp d`. -/
theorem isingSuscBlowUp_of_two_le {d : ℕ} (hd : 2 ≤ d) : IsingSuscBlowUp d := by
  classical
  have hβc := isr_betaC_pos hd
  unfold IsingSuscBlowUp
  rw [tendsto_atTop]
  intro M
  have hτ : 0 < Real.tanh (Ising.betaC d) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβc) (Real.cosh_pos _)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hden : 0 < (2 * d : ℝ) * Real.tanh (Ising.betaC d) := by positivity
  obtain ⟨R, hR⟩ := exists_nat_gt ((M + 1) * ((2 * d : ℝ) * Real.tanh (Ising.betaC d)))
  have hball := critical_ising_ball_susceptibility_ge hd R
  set B := Ising.boxFinset d R
  have hbig : M + 1 < ∑ z ∈ B, freePhysTwoPoint d (Ising.betaC d) z := by
    have h1 : M + 1 < ((R : ℝ) + 1) / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) := by
      rw [lt_div_iff₀ hden]
      linarith
    linarith [hball.1, hball.2]
  have hε : (0 : ℝ) < 1 / ((B.card : ℝ) + 1) := by positivity
  have hev : ∀ᶠ β in 𝓝[<] Ising.betaC d, ∀ x ∈ B,
      freePhysTwoPoint d (Ising.betaC d) x - 1 / ((B.card : ℝ) + 1) <
        freePhysTwoPoint d β x :=
    (Filter.eventually_all_finset B).2 fun x _ => isr_freePhys_eventually_gt hβc x hε
  filter_upwards [hev, Ioo_mem_nhdsLT hβc] with β hβ hβI
  have hsum := Finset.sum_le_sum fun x hx => (hβ x hx).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (B.card : ℝ) * (1 / ((B.card : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hχ := (isingSusc_summable_subcritical hd hβI.1.le hβI.2).2.2 B
  linarith

/-! ### C. Box susceptibilities and the Lebowitz inequality -/

/-- The origin as a vertex of the box `Λ_n`. -/
def isrOrigin (d n : ℕ) : {v // v ∈ Ising.boxFinset d n} :=
  ⟨Percolation.origin d, Ising.mem_boxFinset.mpr (origin_mem_box' n)⟩

/-- Free-boundary box susceptibility at the origin, `χ_{Λ_n}(β) = ∑_{x ∈ Λ_n} ⟨σ_0σ_x⟩_{Λ_n}`. -/
noncomputable def isrBoxSusc (d n : ℕ) (β : ℝ) : ℝ :=
  ∑ x : {v // v ∈ Ising.boxFinset d n},
    isingExpectation (graphS d (Ising.boxFinset d n)) β 0
      (fun s => spin s (isrOrigin d n) * spin s x)

lemma isr_expect_eq_freeCorr {d : ℕ} (β : ℝ) (S : Finset (Site d)) (a b : {v // v ∈ S}) :
    isingExpectation (graphS d S) β 0 (fun s => spin s a * spin s b) = freeCorr d β S a b := by
  classical
  by_cases hab : a = b
  · subst hab
    rw [freeCorr_self]
    unfold isingExpectation
    simp_rw [spin_sq, mul_one]
    exact isingProb_sum_eq_one _ _ _
  · rw [freeCorr, ite_eq_right hab, spinProd_pair a b hab]

private def isrBoxEquiv (d n : ℕ) : sctBox d n ≃ {x // x ∈ Ising.boxFinset d n} where
  toFun x := ⟨x.1, Ising.mem_boxFinset.mpr x.2⟩
  invFun x := ⟨x.1, Ising.mem_boxFinset.mp x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma isr_freeBoxTwoPoint_eq_freeCorr {d : ℕ}
    (beta : ℝ) (n : ℕ) (x y : Site d)
    (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    freeBoxTwoPoint d n beta x y =
      freeCorr d beta (Ising.boxFinset d n)
        ⟨x, Ising.mem_boxFinset.mpr hx⟩
        ⟨y, Ising.mem_boxFinset.mpr hy⟩ := by
  let a : sctBox d n := ⟨x, hx⟩
  let b : sctBox d n := ⟨y, hy⟩
  let _ : Fintype {z // z ∈ Ising.boxFinset d n} :=
    Finset.Subtype.fintype (Ising.boxFinset d n)
  have hsub : (↑({x, y} : Finset (Site d)) : Set (Site d)) ⊆ box d n := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [freeBoxTwoPoint, integral_freeMeasure_spinProd d n beta 0 ({x, y} : Finset (Site d)) hsub]
  have hsupp : boxSpinSupport d n ({x, y} : Finset (Site d)) = ({a, b} : Finset (sctBox d n)) := by
    ext z
    simp only [boxSpinSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hz | hz)
      · exact Or.inl (Subtype.ext hz)
      · exact Or.inr (Subtype.ext hz)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hrel := Ising.isingExpectation_spinProd_relabel
    (sctBoxGraph d n) (graphS d (Ising.boxFinset d n))
    (isrBoxEquiv d n) (fun _ _ => Iff.rfl) beta 0 ({a, b} : Finset (sctBox d n))
  have hmap : ({a, b} : Finset (sctBox d n)).map (isrBoxEquiv d n).toEmbedding =
      ({⟨x, Ising.mem_boxFinset.mpr hx⟩,
        ⟨y, Ising.mem_boxFinset.mpr hy⟩} : Finset {z // z ∈ Ising.boxFinset d n}) := by
    ext z
    simp [a, b, isrBoxEquiv]
  rw [hsupp, hrel, hmap, freeCorr, ite_eq_right]
  intro h
  exact hxy (congrArg Subtype.val h)

/-- Box correlations as `freeCorr`. -/
lemma isr_freeBoxPhys_eq_freeCorr {d n : ℕ} (β : ℝ) {x : Site d}
    (hx : x ∈ Ising.boxFinset d n) :
    freeBoxPhysTwoPoint d n β x = freeCorr d β (Ising.boxFinset d n) (isrOrigin d n) ⟨x, hx⟩ := by
  by_cases hx0 : x = Percolation.origin d
  · subst hx0
    rw [freeBoxPhysTwoPoint, ite_eq_left rfl]
    exact (freeCorr_self _ _ _ _).symm
  · rw [freeBoxPhysTwoPoint, ite_eq_right hx0]
    exact isr_freeBoxTwoPoint_eq_freeCorr β n _ x (origin_mem_box' n)
      (Ising.mem_boxFinset.mp hx) (Ne.symm hx0)

/-- `∑_{x ∈ Λ} ⟨σ_0σ_{x - v}⟩ ≤ χ`. -/
lemma isr_sum_sub_le_susc {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) (S : Finset (Site d)) (v : Site d) :
    ∑ x ∈ S, freePhysTwoPoint d β (x - v) ≤ isingSusc d β := by
  classical
  have h := (isingSusc_summable_subcritical hd hβ hlt).2.2 (S.image (fun x => x - v))
  rwa [Finset.sum_image (fun x _ y _ hxy => sub_left_injective hxy)] at h

/-- Every row sum of box correlations is at most `χ`. -/
lemma isr_row_le {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC d)
    (S : Finset (Site d)) (v : {w // w ∈ S}) :
    ∑ x : {w // w ∈ S}, isingExpectation (graphS d S) β 0 (fun s => spin s v * spin s x) ≤
      isingSusc d β := by
  calc ∑ x : {w // w ∈ S}, isingExpectation (graphS d S) β 0 (fun s => spin s v * spin s x)
      ≤ ∑ x : {w // w ∈ S}, freePhysTwoPoint d β (x.1 - v.1) :=
        Finset.sum_le_sum fun x _ => by
          rw [isr_expect_eq_freeCorr]
          exact freeCorr_le_freePhysTwoPoint_sub hβ S v x
    _ = ∑ x ∈ S, freePhysTwoPoint d β (x - v.1) :=
        Finset.sum_coe_sort S (fun x => freePhysTwoPoint d β (x - v.1))
    _ ≤ isingSusc d β := isr_sum_sub_le_susc hd hβ hlt S v.1

/-- Degree bound in the induced box graph. -/
lemma isr_graphS_card_neighborFinset_le {d : ℕ} (S : Finset (Site d)) (u : {v // v ∈ S}) :
    (((graphS d S).neighborFinset u).card : ℝ) ≤ 2 * d := by
  classical
  have hinj : Set.InjOn (fun w : {v // v ∈ S} => w.1)
      ↑((graphS d S).neighborFinset u) := fun a _ b _ h => Subtype.ext h
  have hsub : Finset.image (fun w : {v // v ∈ S} => w.1) ((graphS d S).neighborFinset u) ⊆
      (hypercubicLattice d).neighborFinset u.1 := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    simpa [graphS] using hw
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,
    SimpleGraph.card_neighborFinset_eq_degree (hypercubicLattice d), degree_eq d u.1] at h1
  exact_mod_cast h1

/-- Abstract form of the final Lebowitz bound. -/
lemma isr_lebowitz_sum_le {V : Type*} [Fintype V] (N : V → Finset V) (a r : V → ℝ)
    {χ k : ℝ} (ha : ∀ u, 0 ≤ a u) (hr : ∀ v, r v ≤ χ) (hN : ∀ u, ((N u).card : ℝ) ≤ k)
    (hsum : ∑ u, a u ≤ χ) (hχ : 0 ≤ χ) (hk : 0 ≤ k) :
    ∑ u, ∑ v ∈ N u, a u * r v ≤ k * χ ^ 2 := by
  calc ∑ u, ∑ v ∈ N u, a u * r v ≤ ∑ u, k * (a u * χ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        calc ∑ v ∈ N u, a u * r v ≤ ∑ v ∈ N u, a u * χ :=
              Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hr v) (ha u)
          _ = (N u).card * (a u * χ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ k * (a u * χ) := mul_le_mul_of_nonneg_right (hN u) (mul_nonneg (ha u) hχ)
    _ = k * χ * ∑ u, a u := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ k * χ * χ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hk hχ)
    _ = k * χ ^ 2 := by ring

/-- **Box Simon–Lebowitz:** `χ_{Λ_n}'(β) ≤ 2d χ(β)²` for `0 ≤ β < β_c(d)`. -/
lemma isr_boxSusc_hasDerivAt_le {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) (n : ℕ) :
    ∃ D, HasDerivAt (isrBoxSusc d n) D β ∧ D ≤ (2 * d : ℝ) * isingSusc d β ^ 2 := by
  classical
  obtain ⟨D, hD, hDle⟩ :=
    hasDerivAt_vertexSusceptibility_le_lebowitz (graphS d (Ising.boxFinset d n)) hβ
      (isrOrigin d n)
  refine ⟨D, hD, hDle.trans ?_⟩
  refine isr_lebowitz_sum_le _ _ _ (fun u => ?_) (fun v => isr_row_le hd hβ hlt _ v)
    (fun u => isr_graphS_card_neighborFinset_le _ u) (isr_row_le hd hβ hlt _ _)
    (zero_le_one.trans (isr_one_le_susc hd hβ hlt)) (by positivity)
  rw [isr_expect_eq_freeCorr]
  exact freeCorr_nonneg d hβ _ _ _

lemma isr_boxSusc_le_susc {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) (n : ℕ) : isrBoxSusc d n β ≤ isingSusc d β :=
  isr_row_le hd hβ hlt _ _

/-- Box partial sums of the box correlations are at most the box susceptibility. -/
lemma isr_sum_freeBoxPhys_le {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Site d))
    (hB : B ⊆ Ising.boxFinset d n) :
    ∑ x ∈ B, freeBoxPhysTwoPoint d n β x ≤ isrBoxSusc d n β := by
  classical
  have heq : isrBoxSusc d n β = ∑ x ∈ Ising.boxFinset d n, freeBoxPhysTwoPoint d n β x := by
    unfold isrBoxSusc
    rw [← Finset.sum_coe_sort (Ising.boxFinset d n)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [isr_expect_eq_freeCorr, isr_freeBoxPhys_eq_freeCorr β x.2]
  rw [heq]
  refine Finset.sum_le_sum_of_subset_of_nonneg hB fun x hx _ => ?_
  rw [isr_freeBoxPhys_eq_freeCorr β hx]
  exact freeCorr_nonneg d hβ _ _ _

/-- Mean value theorem on a box: `χ_Λ(t) - χ_Λ(s) ≤ 2d (t - s) χ(t)²`. -/
lemma isr_boxSusc_sub_le {d : ℕ} (hd : 2 ≤ d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t < Ising.betaC d) (n : ℕ) :
    isrBoxSusc d n t - isrBoxSusc d n s ≤ (2 * d : ℝ) * (t - s) * isingSusc d t ^ 2 := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hderiv : ∀ ξ ∈ Set.Icc s t,
      HasDerivAt (isrBoxSusc d n) (deriv (isrBoxSusc d n) ξ) ξ ∧
        deriv (isrBoxSusc d n) ξ ≤ (2 * d : ℝ) * isingSusc d t ^ 2 := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hs.trans hξ.1
    obtain ⟨D, hD, hDle⟩ := isr_boxSusc_hasDerivAt_le hd hξ0 (hξ.2.trans_lt ht) n
    rw [hD.deriv]
    refine ⟨hD, hDle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    exact pow_le_pow_left₀ (zero_le_one.trans (isr_one_le_susc hd hξ0 (hξ.2.trans_lt ht)))
      (isr_susc_mono hd hξ0 hξ.2 ht) 2
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (isrBoxSusc d n)
    (deriv (isrBoxSusc d n)) hlt
    (fun ξ hξ => (hderiv ξ hξ).1.continuousAt.continuousWithinAt)
    (fun ξ hξ => (hderiv ξ (Set.Ioo_subset_Icc_self hξ)).1)
  have hb := (hderiv c (Set.Ioo_subset_Icc_self hc)).2
  rw [hceq, div_le_iff₀ (sub_pos.mpr hlt)] at hb
  exact hb.trans (le_of_eq (by ring))

/-! ### D. Simon–Lebowitz in infinite volume -/

/-- **Integrated Simon–Lebowitz inequality (`d ≥ 2`):** for `0 ≤ s ≤ t < β_c(d)`,
`χ(t) - χ(s) ≤ 2d (t - s) χ(t)²`. -/
theorem isingSusc_sub_le_simonLebowitz {d : ℕ} (hd : 2 ≤ d) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t < Ising.betaC d) :
    isingSusc d t - isingSusc d s ≤ (2 * d : ℝ) * (t - s) * isingSusc d t ^ 2 := by
  classical
  have ht0 : 0 ≤ t := hs.trans hst
  set K := (2 * d : ℝ) * (t - s) * isingSusc d t ^ 2
  have hB : ∀ B : Finset (Site d),
      ∑ x ∈ B, freePhysTwoPoint d t x ≤ K + isingSusc d s := by
    intro B
    obtain ⟨R, hR⟩ := Lattice.finite_subset_box (↑B : Set (Site d)) B.finite_toSet
    have hlim : Tendsto (fun n => ∑ x ∈ B, freeBoxPhysTwoPoint d n t x) atTop
        (𝓝 (∑ x ∈ B, freePhysTwoPoint d t x)) :=
      tendsto_finsetSum B fun x _ => i4b_tendsto_freeBoxPhys ht0 x
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop R] with n hn
    have hBn : B ⊆ Ising.boxFinset d n := fun x hx =>
      Ising.mem_boxFinset.mpr (box_mono d hn (hR hx))
    have h1 := isr_sum_freeBoxPhys_le ht0 B hBn
    have h2 := isr_boxSusc_sub_le hd hs hst ht n
    have h3 := isr_boxSusc_le_susc hd hs (hst.trans_lt ht) n
    linarith
  have hχt : isingSusc d t ≤ K + isingSusc d s :=
    Real.tsum_le_of_sum_le (fun x => i4b_freePhys_nonneg ht0 x) hB
  linarith

/-- **Simon–Lebowitz (`d ≥ 2`, any `β₀ ≥ 0`):** `IsingSimonLebowitz d β₀`. -/
theorem isingSimonLebowitz_of_nonneg {d : ℕ} (hd : 2 ≤ d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) :
    IsingSimonLebowitz d β₀ := by
  intro t ht
  have ht0 : 0 ≤ t := hβ₀.trans ht.1
  by_cases hdiff : DifferentiableAt ℝ (isingSusc d) t
  swap
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    positivity
  have hD := hdiff.hasDerivAt
  have hslope := hD.tendsto_slope_zero_right
  have hshift : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝 t) :=
    ((continuous_const.add continuous_id).tendsto' 0 t (by simp)).mono_left nhdsWithin_le_nhds
  have hcont : Tendsto (fun h : ℝ => (2 * d : ℝ) * isingSusc d (t + h) ^ 2) (𝓝[>] 0)
      (𝓝 ((2 * d : ℝ) * isingSusc d t ^ 2)) :=
    ((hD.continuousAt.tendsto.comp hshift).pow 2).const_mul _
  refine le_of_tendsto_of_tendsto hslope hcont ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
  have h1 := isingSusc_sub_le_simonLebowitz hd ht0 (by linarith [hh.1] : t ≤ t + h)
    (by linarith [hh.2])
  rw [smul_eq_mul, inv_mul_le_iff₀ hh.1]
  exact h1.trans (le_of_eq (by ring))

/-! ### E. Mean-field bound `γ ≥ 1` without hypotheses -/

/-- One step of the partition argument. -/
lemma isr_inv_step {x y c U : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hyU : y ≤ U) (hc : 0 ≤ c)
    (h : y - x ≤ c * y ^ 2) : x⁻¹ - y⁻¹ ≤ c * (1 + c * U ^ 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hU0 : 0 ≤ U := hy0.le.trans hyU
  have hcU : 0 ≤ c * U ^ 2 := by positivity
  have hyx : y ≤ x * (1 + c * U ^ 2) := by
    have : c * y ^ 2 ≤ c * U ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le hyU 2) hc
    nlinarith
  have hy2 : y ^ 2 ≤ (1 + c * U ^ 2) * (x * y) := by nlinarith
  have hkey : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp
  rw [hkey, div_le_iff₀ (mul_pos hx0 hy0)]
  calc y - x ≤ c * y ^ 2 := h
    _ ≤ c * ((1 + c * U ^ 2) * (x * y)) := mul_le_mul_of_nonneg_left hy2 hc
    _ = c * (1 + c * U ^ 2) * (x * y) := by ring

/-- **Integrated inverse inequality (`d ≥ 2`):** for `0 ≤ s ≤ t < β_c(d)`,
`1/χ(s) - 1/χ(t) ≤ 2d (t - s)`. No differentiability is used. -/
theorem isingSusc_inv_sub_le {d : ℕ} (hd : 2 ≤ d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t < Ising.betaC d) :
    (isingSusc d s)⁻¹ - (isingSusc d t)⁻¹ ≤ (2 * d : ℝ) * (t - s) := by
  set c := (2 * d : ℝ)
  set U := isingSusc d t
  have hc : 0 ≤ c := by positivity
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  -- for every `N ≥ 1`, partition `[s, t]` into `N` equal pieces
  have hN : ∀ N : ℕ, 0 < N →
      (isingSusc d s)⁻¹ - U⁻¹ ≤ c * (t - s) + c * (t - s) * (c * (t - s) * U ^ 2) / N := by
    intro N hN0
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
    set Δ := (t - s) / N
    have hΔ : 0 ≤ Δ := div_nonneg hts hNpos.le
    let p : ℕ → ℝ := fun i => s + i * Δ
    have hp0 : p 0 = s := by simp [p]
    have hpN : p N = t := by
      simp only [p, Δ]
      field_simp
      ring
    have hpmem : ∀ i ≤ N, s ≤ p i ∧ p i ≤ t := by
      intro i hi
      refine ⟨by simp only [p]; nlinarith [hΔ], ?_⟩
      have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
      have : (i : ℝ) * Δ ≤ N * Δ := mul_le_mul_of_nonneg_right hi' hΔ
      have hNΔ : (N : ℝ) * Δ = t - s := by simp only [Δ]; field_simp
      simp only [p]
      linarith
    have hstep : ∀ i ∈ Finset.range N,
        (isingSusc d (p i))⁻¹ - (isingSusc d (p (i + 1)))⁻¹ ≤ c * Δ * (1 + c * Δ * U ^ 2) := by
      intro i hi
      have hi1 : i + 1 ≤ N := Finset.mem_range.mp hi
      have ha := hpmem i (by omega)
      have hb := hpmem (i + 1) hi1
      have hpi0 : 0 ≤ p i := hs.trans ha.1
      have hpp : p (i + 1) = p i + Δ := by simp only [p]; push_cast; ring
      have hab : p i ≤ p (i + 1) := by rw [hpp]; linarith
      have hbt : p (i + 1) < Ising.betaC d := hb.2.trans_lt ht
      have hSL := isingSusc_sub_le_simonLebowitz hd hpi0 hab hbt
      have hdiff : p (i + 1) - p i = Δ := by rw [hpp]; ring
      rw [hdiff] at hSL
      exact isr_inv_step (isr_one_le_susc hd hpi0 (hab.trans_lt hbt))
        (isr_susc_mono hd hpi0 hab hbt) (isr_susc_mono hd (hpi0.trans hab) hb.2 ht)
        (mul_nonneg hc hΔ) (hSL.trans (le_of_eq (by ring)))
    have htel := Finset.sum_range_sub' (fun i => (isingSusc d (p i))⁻¹) N
    have hsum := Finset.sum_le_sum hstep
    rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hp0, hpN] at hsum
    have hcalc : (N : ℝ) * (c * Δ * (1 + c * Δ * U ^ 2)) =
        c * (t - s) + c * (t - s) * (c * (t - s) * U ^ 2) / N := by
      simp only [Δ]
      field_simp
    linarith
  have hlim : Tendsto (fun N : ℕ => c * (t - s) + c * (t - s) * (c * (t - s) * U ^ 2) / N)
      atTop (𝓝 (c * (t - s) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hN)

/-- **Mean-field lower bound `γ ≥ 1`, unconditional (`d ≥ 2`):** for `0 ≤ β < β_c(d)`,
`1 / (2d (β_c(d) - β)) ≤ χ(β)`. -/
theorem isingSusc_ge_meanfield {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hlt : β < Ising.betaC d) :
    1 / ((2 * d : ℝ) * (Ising.betaC d - β)) ≤ isingSusc d β := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hχ := isr_one_le_susc hd hβ hlt
  have hχ0 : 0 < isingSusc d β := lt_of_lt_of_le one_pos hχ
  have hinv0 : Tendsto (fun t => (isingSusc d t)⁻¹) (𝓝[<] Ising.betaC d) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (isingSuscBlowUp_of_two_le hd)
  have hlim : Tendsto (fun t => (2 * d : ℝ) * (t - β) + (isingSusc d t)⁻¹)
      (𝓝[<] Ising.betaC d) (𝓝 ((2 * d : ℝ) * (Ising.betaC d - β) + 0)) := by
    refine Tendsto.add ?_ hinv0
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto _).mono_left
      nhdsWithin_le_nhds
  rw [add_zero] at hlim
  have hle : (isingSusc d β)⁻¹ ≤ (2 * d : ℝ) * (Ising.betaC d - β) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with t htI
    have h := isingSusc_inv_sub_le hd hβ htI.1.le htI.2
    linarith
  have hpos : 0 < (2 * d : ℝ) * (Ising.betaC d - β) := by
    have := sub_pos.mpr hlt
    positivity
  rw [div_le_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hle hχ0.le
  rw [mul_inv_cancel₀ hχ0.ne'] at this
  linarith

/-! ### F. Regularity reduces to differentiability -/

/-- Differentiability of `χ` on `[β₀, β_c(d))`: the part of `IsingSuscRegular` not proved here. -/
def IsingSuscDifferentiable (d : ℕ) (β₀ : ℝ) : Prop :=
  ∀ t ∈ Set.Ico β₀ (Ising.betaC d), DifferentiableAt ℝ (isingSusc d) t

/-- **`IsingSuscRegular` is exactly differentiability** (`d ≥ 2`, `β₀ ≥ 0`): the `χ ≥ 1` half
holds unconditionally. -/
theorem isingSuscRegular_iff_differentiable {d : ℕ} (hd : 2 ≤ d) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) :
    IsingSuscRegular d β₀ ↔ IsingSuscDifferentiable d β₀ := by
  constructor
  · intro h t ht
    exact (h t ht).2.differentiableAt
  · intro h t ht
    exact ⟨isr_one_le_susc hd (hβ₀.trans ht.1) ht.2, (h t ht).hasDerivAt⟩

/-! ### G. The 4D log window under differentiability and Aizenman–Graham only -/

/-- **4D mean-field lower bound, unconditional:** `1 / (8 (β_c(4) - β)) ≤ χ(β)` for
`0 ≤ β < β_c(4)`. -/
theorem ising4dSusc_ge_meanfield {β : ℝ} (hβ : 0 ≤ β) (hlt : β < Ising.betaC 4) :
    1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β := by
  have h := isingSusc_ge_meanfield (d := 4) (by norm_num) hβ hlt
  norm_num at h ⊢
  exact h

/-- **4D two-sided log window from differentiability and Aizenman–Graham.** With
`δ = β_c(4) - β`, `A₀ = (27 / 8) β₀⁻² (log(1 + 4β_c(4)) + log(3 · 33⁴))` and
`K₀ = (27 / 2) β₀⁻²`, `1 / (8 δ) ≤ χ(β) ≤ (2 / (c δ)) (1 + A₀ + K₀ log (2 K₀ / (c δ)))`. -/
theorem ising4dSusc_two_sided_log_of_differentiable {beta0 β c : ℝ}
    (hbeta0 : 0 < beta0) (hc : 0 < c)
    (hdiff : IsingSuscDifferentiable 4 beta0) (hAG : IsingAizenmanGraham 4 beta0 c)
    (hβ : β ∈ Set.Ico beta0 (Ising.betaC 4)) :
    1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β ∧
      isingSusc 4 β ≤ 2 / (c * (Ising.betaC 4 - β)) *
        (1 + (27 / 8) / beta0 ^ 2 *
            (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) +
          (27 / 2) / beta0 ^ 2 *
            Real.log (2 * ((27 / 2) / beta0 ^ 2) / (c * (Ising.betaC 4 - β)))) :=
  ising4dSusc_two_sided_log_of_aizenmanGraham hbeta0 hc
    ((isingSuscRegular_iff_differentiable (by norm_num) hbeta0.le).2 hdiff)
    (isingSimonLebowitz_of_nonneg (by norm_num) hbeta0.le)
    (isingSuscBlowUp_of_two_le (by norm_num)) hAG hβ

/-- **4D exponent `1` up to logarithms from differentiability and Aizenman–Graham:**
`log χ(β) / log (1 / (β_c(4) - β)) → 1` as `β ↑ β_c(4)`. -/
theorem ising4dSusc_log_ratio_tendsto_one_of_differentiable {beta0 c : ℝ}
    (hbeta0 : 0 < beta0) (hlt : beta0 < Ising.betaC 4) (hc : 0 < c)
    (hdiff : IsingSuscDifferentiable 4 beta0) (hAG : IsingAizenmanGraham 4 beta0 c) :
    Tendsto (fun β => Real.log (isingSusc 4 β) / Real.log (1 / (Ising.betaC 4 - β)))
      (𝓝[<] Ising.betaC 4) (𝓝 1) :=
  ising4dSusc_log_ratio_tendsto_one_of_aizenmanGraham hbeta0 hlt hc
    ((isingSuscRegular_iff_differentiable (by norm_num) hbeta0.le).2 hdiff)
    (isingSimonLebowitz_of_nonneg (by norm_num) hbeta0.le)
    (isingSuscBlowUp_of_two_le (by norm_num)) hAG

end SuscRegularity

end Triviality
end Ising
end StatMech
