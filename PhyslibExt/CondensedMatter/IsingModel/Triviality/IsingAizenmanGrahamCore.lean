/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingAizenmanGrahamIneq

/-!
# Aizenman–Graham Inequality: from Finite Boxes to Infinite Volume

`IsingAizenmanGrahamIneq` reduces the 4D log window to the integrated named hypothesis
`IsingAGIntegrated d β₀ c`: `c (t - s) χ(s)² ≤ (1 + B(t)) (χ(t) - χ(s))` for
`β₀ ≤ s ≤ t < β_c(d)`. This file moves that hypothesis to finite volume.

* **Box Gaussian term** (`agcBoxGauss d n β`): on the free box `Λ_n`,
  `∑_u ∑_{v ~ u} ⟨σ_0σ_u⟩_{Λ_n} ∑_x ⟨σ_vσ_x⟩_{Λ_n}`. It is exactly the right side of the exact
  Lebowitz inequality on the box, so `χ_{Λ_n}' ≤ agcBoxGauss` (`agc_deriv_le_boxGauss`).
* **Finite-volume named hypothesis** (`BoxAizenmanGraham d β₀ C`): on every box and for
  `β ∈ [β₀, β_c(d))`, `agcBoxGauss ≤ (1 + C B(β)) χ_{Λ_n}'`, a reversed Lebowitz inequality.
  This is the finite-volume form of Aizenman–Graham (1983). `B` is the infinite-volume bubble,
  which dominates every box bubble, so this is the weakest box form that suffices here.
* **Box to infinite volume** (`isingAGIntegrated_of_box`, `d ≥ 2`, `β₀ ≥ 0`, `C ≥ 0`):
  `BoxAizenmanGraham d β₀ C → IsingAGIntegrated d β₀ (2d / max 1 C)`. On the box, `χ_{Λ_n}` is
  differentiable, so the mean value theorem integrates the inequality over `[s, t]`
  (`agc_box_integrated`). Translated boxes give `agcBoxGauss ≥ 2d χ_{Λ_m} ∑_{Λ_R} ⟨σ_0σ_x⟩_{Λ_n}`
  when `Λ_R` is deep inside `Λ_n` (`agc_boxGauss_ge`), and `n → ∞`, then `R → ∞`, give
  `2d (t - s) χ(s)² ≤ (1 + C B(t)) (χ(t) - χ(s))`. No differentiability of the infinite-volume
  `χ` is used.
* **4D log window from the box hypothesis** (`ising4dSusc_two_sided_log_of_box`,
  `ising4dSusc_log_ratio_tendsto_one_of_box`).
* **Spec finding** (`agc_box_two_d_form_false`): the box form with `2d χ_{Λ_n}²` in place of the
  box Gaussian term is false on every box with a boundary effect; on `Λ_0 = {0}`,
  `χ_{Λ_0} ≡ 1` and `χ_{Λ_0}' = 0`, so `2d χ_{Λ_0}² ≤ M χ_{Λ_0}'` fails for every `M`. The
  Gaussian term counts only the neighbours inside the box (`agc_boxGauss_zero`: it is `0` on `Λ_0`).

Not proved here: `BoxAizenmanGraham` itself, the random-current core of Aizenman–Graham. Its
two sides are random-current sums over the same double current: with sources `{0, u, v, x}` and
`∅`, `χ_{Λ}'` counts the pattern `{0, u} | {v, x}` and `agcBoxGauss - χ_{Λ}'` counts the pattern
where all four sources are connected.

## References

- M. Aizenman and R. Graham, *On the renormalized coupling constant and the susceptibility in
  φ⁴₄ field theory and the Ising model in four dimensions*, Nucl. Phys. B 225 (1983), 261–288.
-/

@[expose] public section

open Filter Topology Set

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness

section AizenmanGrahamCore

/-! ### A. The box Gaussian term -/

/-- The box Gaussian term `∑_u ∑_{v ~ u} ⟨σ_0σ_u⟩_{Λ_n} ∑_x ⟨σ_vσ_x⟩_{Λ_n}` on the free box. -/
noncomputable def agcBoxGauss (d n : ℕ) (β : ℝ) : ℝ :=
  ∑ u : {v // v ∈ Ising.boxFinset d n},
    ∑ v ∈ (graphS d (Ising.boxFinset d n)).neighborFinset u,
      freeCorr d β (Ising.boxFinset d n) (isrOrigin d n) u *
        ∑ x : {v // v ∈ Ising.boxFinset d n}, freeCorr d β (Ising.boxFinset d n) v x

lemma agc_boxGauss_nonneg {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ agcBoxGauss d n β :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (freeCorr_nonneg d hβ _ _ _)
      (Finset.sum_nonneg fun _ _ => freeCorr_nonneg d hβ _ _ _)

/-- The box Gaussian term is nondecreasing in `β ≥ 0`. -/
lemma agc_boxGauss_mono {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    agcBoxGauss d n s ≤ agcBoxGauss d n t := by
  have ht : 0 ≤ t := hs.trans hst
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  exact mul_le_mul (freeCorr_mono_beta hs hst _ _ _)
    (Finset.sum_le_sum fun x _ => freeCorr_mono_beta hs hst _ _ _)
    (Finset.sum_nonneg fun _ _ => freeCorr_nonneg d hs _ _ _) (freeCorr_nonneg d ht _ _ _)

/-- **Lebowitz on the box:** `χ_{Λ_n}' ≤ agcBoxGauss`. -/
lemma agc_deriv_le_boxGauss {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    ∃ D, HasDerivAt (isrBoxSusc d n) D β ∧ D ≤ agcBoxGauss d n β := by
  classical
  obtain ⟨D, hD, hDle⟩ :=
    hasDerivAt_vertexSusceptibility_le_lebowitz (graphS d (Ising.boxFinset d n)) hβ
      (isrOrigin d n)
  refine ⟨D, hD, hDle.trans (le_of_eq ?_)⟩
  unfold agcBoxGauss
  simp_rw [isr_expect_eq_freeCorr]

/-! ### B. The finite-volume hypothesis and its integrated form -/

/-- **Finite-volume Aizenman–Graham inequality** (named hypothesis): on every box `Λ_n` and for
`β ∈ [β₀, β_c(d))`, `agcBoxGauss d n β ≤ (1 + C B(β)) χ_{Λ_n}'(β)`. -/
def BoxAizenmanGraham (d : ℕ) (β₀ C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ β ∈ Ico β₀ (Ising.betaC d),
    ∃ D, HasDerivAt (isrBoxSusc d n) D β ∧ agcBoxGauss d n β ≤ (1 + C * isingBubble d β) * D

/-- **Integration on the box.** Under `BoxAizenmanGraham d β₀ C`, for `β₀ ≤ s ≤ t < β_c(d)`,
`(t - s) agcBoxGauss(s) ≤ (1 + C B(t)) (χ_{Λ_n}(t) - χ_{Λ_n}(s))`. -/
theorem agc_box_integrated {d : ℕ} (hd : 2 ≤ d) {β₀ C : ℝ} (hβ₀ : 0 ≤ β₀) (hC : 0 ≤ C)
    (h : BoxAizenmanGraham d β₀ C) {s t : ℝ} (hs : β₀ ≤ s) (hst : s ≤ t)
    (ht : t < Ising.betaC d) (n : ℕ) :
    (t - s) * agcBoxGauss d n s ≤
      (1 + C * isingBubble d t) * (isrBoxSusc d n t - isrBoxSusc d n s) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hs0 : 0 ≤ s := hβ₀.trans hs
  have hK : 0 < 1 + C * isingBubble d t := by
    have := isingBubble_nonneg d t
    positivity
  have hderiv : ∀ ξ ∈ Icc s t,
      HasDerivAt (isrBoxSusc d n) (deriv (isrBoxSusc d n) ξ) ξ ∧
        agcBoxGauss d n s ≤ (1 + C * isingBubble d t) * deriv (isrBoxSusc d n) ξ := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hs0.trans hξ.1
    obtain ⟨D, hD, hle⟩ := h n ξ ⟨hs.trans hξ.1, hξ.2.trans_lt ht⟩
    rw [hD.deriv]
    refine ⟨hD, ?_⟩
    have hG := agc_boxGauss_mono (d := d) hs0 hξ.1 n
    have hG0 := agc_boxGauss_nonneg (d := d) hξ0 n
    have hB := (iag_bubble_sub_le hd hξ0 hξ.2 ht).1
    have hBξ := isingBubble_nonneg d ξ
    have hKξ : 0 < 1 + C * isingBubble d ξ := by positivity
    have hD0 : 0 ≤ D := by
      by_contra hneg
      push Not at hneg
      have : (1 + C * isingBubble d ξ) * D < 0 := mul_neg_of_pos_of_neg hKξ hneg
      linarith
    have hCB : C * isingBubble d ξ * D ≤ C * isingBubble d t * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) hD0
    nlinarith
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (isrBoxSusc d n)
    (deriv (isrBoxSusc d n)) hlt
    (fun ξ hξ => (hderiv ξ hξ).1.continuousAt.continuousWithinAt)
    (fun ξ hξ => (hderiv ξ (Set.Ioo_subset_Icc_self hξ)).1)
  have hb := (hderiv c (Set.Ioo_subset_Icc_self hc)).2
  have hts : 0 < t - s := sub_pos.mpr hlt
  rw [hceq, mul_div_assoc', le_div_iff₀ hts] at hb
  linarith

/-! ### C. Lower bound on the box Gaussian term by translated boxes -/

/-- Neighbours of a site of `Λ_R` lie in `Λ_{R + 1}`. -/
lemma agc_mem_box_succ_of_adj {d R : ℕ} {u w : Site d} (hu : u ∈ box d R)
    (hadj : (hypercubicLattice d).Adj u w) : w ∈ box d (R + 1) := by
  intro i
  have hsum : (u i - w i).natAbs ≤ ∑ j, (u j - w j).natAbs :=
    Finset.single_le_sum (f := fun j => (u j - w j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  rw [(hypercubicLattice_adj d u w).mp hadj] at hsum
  have h1 : (u i + (w i - u i)).natAbs ≤ (u i).natAbs + (w i - u i).natAbs :=
    Int.natAbs_add_le _ _
  have h2 : (w i - u i).natAbs = (u i - w i).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [add_sub_cancel] at h1
  have h3 := hu i
  change (w i).natAbs ≤ R + 1
  omega

/-- A translate `Λ_m + v` with `v ∈ Λ_k` lies in `Λ_n` when `m + k ≤ n`. -/
lemma agc_add_mem_box {d m k n : ℕ} (hmkn : m + k ≤ n) {y v : Site d} (hy : y ∈ box d m)
    (hv : v ∈ box d k) : y + v ∈ box d n := by
  intro i
  have h1 : (y i + v i).natAbs ≤ (y i).natAbs + (v i).natAbs := Int.natAbs_add_le _ _
  have h2 := hy i
  have h3 := hv i
  change (y i + v i).natAbs ≤ n
  omega

/-- On a box, a site of `Λ_R` with `R + 1 ≤ n` has all its `2d` lattice neighbours. -/
lemma agc_card_neighborFinset {d n R : ℕ} (hRn : R + 1 ≤ n)
    (u : {v // v ∈ Ising.boxFinset d n}) (hu : u.1 ∈ box d R) :
    ((graphS d (Ising.boxFinset d n)).neighborFinset u).card = 2 * d := by
  classical
  have hinj : Set.InjOn (fun w : {v // v ∈ Ising.boxFinset d n} => w.1)
      ↑((graphS d (Ising.boxFinset d n)).neighborFinset u) := fun a _ b _ h => Subtype.ext h
  have himg : Finset.image (fun w : {v // v ∈ Ising.boxFinset d n} => w.1)
      ((graphS d (Ising.boxFinset d n)).neighborFinset u) =
      (hypercubicLattice d).neighborFinset u.1 := by
    ext y
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [graphS] using hw
    · intro hy
      have hyn : y ∈ Ising.boxFinset d n :=
        Ising.mem_boxFinset.mpr (box_mono d hRn (agc_mem_box_succ_of_adj hu hy))
      exact ⟨⟨y, hyn⟩, by simpa [graphS] using hy, rfl⟩
  have h1 := Finset.card_image_of_injOn hinj
  rw [himg, SimpleGraph.card_neighborFinset_eq_degree (hypercubicLattice d), degree_eq d u.1]
    at h1
  exact h1.symm

/-- **Row sums dominate translated box susceptibilities.** If `Λ_m + v ⊆ Λ_n`, then
`χ_{Λ_m} ≤ ∑_x ⟨σ_vσ_x⟩_{Λ_n}`. -/
lemma agc_boxSusc_le_row {d n m : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (v : {x // x ∈ Ising.boxFinset d n}) (hsub : ∀ y ∈ box d m, y + v.1 ∈ box d n) :
    isrBoxSusc d m β ≤
      ∑ x : {w // w ∈ Ising.boxFinset d n}, freeCorr d β (Ising.boxFinset d n) v x := by
  classical
  have hS'T : (Ising.boxFinset d m).image (fun x => x + v.1) ⊆ Ising.boxFinset d n := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact Ising.mem_boxFinset.mpr (hsub y (Ising.mem_boxFinset.mp hy))
  let emb : {y // y ∈ Ising.boxFinset d m} ↪ {w // w ∈ Ising.boxFinset d n} :=
    ⟨fun y => ⟨y.1 + v.1, hS'T (Finset.mem_image_of_mem _ y.2)⟩, fun a b hab =>
      Subtype.ext (add_right_cancel (congrArg Subtype.val hab))⟩
  have hov : (isrOrigin d m).1 + v.1 = v.1 := by
    change Percolation.origin d + v.1 = v.1
    funext i
    simp [Percolation.origin]
  have hterm : ∀ y : {y // y ∈ Ising.boxFinset d m},
      freeCorr d β (Ising.boxFinset d m) (isrOrigin d m) y ≤
        freeCorr d β (Ising.boxFinset d n) v (emb y) := by
    intro y
    have h1 := freeCorr_translate β (Ising.boxFinset d m) v.1 (isrOrigin d m) y
    have h2 := freeCorr_mono_subset hβ hS'T
      ⟨(isrOrigin d m).1 + v.1, Finset.mem_image_of_mem _ (isrOrigin d m).2⟩
      ⟨y.1 + v.1, Finset.mem_image_of_mem _ y.2⟩
    rw [h1] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    exact Subtype.ext hov
  unfold isrBoxSusc
  simp_rw [isr_expect_eq_freeCorr]
  calc ∑ y : {y // y ∈ Ising.boxFinset d m}, freeCorr d β (Ising.boxFinset d m) (isrOrigin d m) y
      ≤ ∑ y : {y // y ∈ Ising.boxFinset d m}, freeCorr d β (Ising.boxFinset d n) v (emb y) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = ∑ x ∈ Finset.univ.map emb, freeCorr d β (Ising.boxFinset d n) v x :=
        (Finset.sum_map _ _ _).symm
    _ ≤ ∑ x : {w // w ∈ Ising.boxFinset d n}, freeCorr d β (Ising.boxFinset d n) v x :=
        Finset.sum_le_univ_sum_of_nonneg fun x => freeCorr_nonneg d hβ _ _ _

/-- **Gaussian term from translated boxes.** If `R + 1 ≤ n` and `m + R + 1 ≤ n`, then
`2d χ_{Λ_m} ∑_{x ∈ Λ_R} ⟨σ_0σ_x⟩_{Λ_n} ≤ agcBoxGauss d n β`. -/
lemma agc_boxGauss_ge {d n m R : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hRn : R + 1 ≤ n)
    (hm : m + (R + 1) ≤ n) :
    (2 * d : ℝ) * isrBoxSusc d m β *
        ∑ x ∈ Ising.boxFinset d R, freeBoxPhysTwoPoint d n β x ≤ agcBoxGauss d n β := by
  classical
  set T := Ising.boxFinset d n
  set F : Finset {w // w ∈ T} := Finset.univ.filter (fun u => u.1 ∈ Ising.boxFinset d R)
  have hRT : ∀ x ∈ Ising.boxFinset d R, x ∈ T := fun x hx =>
    Ising.mem_boxFinset.mpr (box_mono d (by omega) (Ising.mem_boxFinset.mp hx))
  have hbij : ∑ x ∈ Ising.boxFinset d R, freeBoxPhysTwoPoint d n β x =
      ∑ u ∈ F, freeCorr d β T (isrOrigin d n) u := by
    refine Finset.sum_bij' (fun x hx => (⟨x, hRT x hx⟩ : {w // w ∈ T})) (fun u _ => u.1)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun x hx => isr_freeBoxPhys_eq_freeCorr β (hRT x hx))
  have hχm0 : 0 ≤ isrBoxSusc d m β := by
    unfold isrBoxSusc
    exact Finset.sum_nonneg fun _ _ => by
      rw [isr_expect_eq_freeCorr]; exact freeCorr_nonneg d hβ _ _ _
  have hrow : ∀ u ∈ F, freeCorr d β T (isrOrigin d n) u * ((2 * d : ℝ) * isrBoxSusc d m β) ≤
      ∑ v ∈ (graphS d T).neighborFinset u,
        freeCorr d β T (isrOrigin d n) u * ∑ x : {w // w ∈ T}, freeCorr d β T v x := by
    intro u hu
    have huR : u.1 ∈ box d R := Ising.mem_boxFinset.mp (Finset.mem_filter.mp hu).2
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (freeCorr_nonneg d hβ _ _ _)
    calc (2 * d : ℝ) * isrBoxSusc d m β
        = ∑ _v ∈ (graphS d T).neighborFinset u, isrBoxSusc d m β := by
          rw [Finset.sum_const, nsmul_eq_mul, agc_card_neighborFinset hRn u huR]
          push_cast; ring
      _ ≤ ∑ v ∈ (graphS d T).neighborFinset u, ∑ x : {w // w ∈ T}, freeCorr d β T v x := by
          refine Finset.sum_le_sum fun v hv => agc_boxSusc_le_row hβ v fun y hy => ?_
          have hadj : (hypercubicLattice d).Adj u.1 v.1 := by
            have := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
            simpa [graphS] using this
          exact agc_add_mem_box hm hy (agc_mem_box_succ_of_adj huR hadj)
  calc (2 * d : ℝ) * isrBoxSusc d m β *
        ∑ x ∈ Ising.boxFinset d R, freeBoxPhysTwoPoint d n β x
      = ∑ u ∈ F, freeCorr d β T (isrOrigin d n) u * ((2 * d : ℝ) * isrBoxSusc d m β) := by
        rw [hbij, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ u ∈ F, ∑ v ∈ (graphS d T).neighborFinset u,
          freeCorr d β T (isrOrigin d n) u * ∑ x : {w // w ∈ T}, freeCorr d β T v x :=
        Finset.sum_le_sum hrow
    _ ≤ agcBoxGauss d n β := by
        unfold agcBoxGauss
        refine Finset.sum_le_univ_sum_of_nonneg fun u => Finset.sum_nonneg fun v _ => ?_
        exact mul_nonneg (freeCorr_nonneg d hβ _ _ _)
          (Finset.sum_nonneg fun _ _ => freeCorr_nonneg d hβ _ _ _)

/-! ### D. Passage to infinite volume -/

/-- Partial sums over the boxes `Λ_R` converge to the full sum. -/
lemma agc_tendsto_boxSum {d : ℕ} {f : Site d → ℝ} (hf : Summable f) :
    Tendsto (fun R => ∑ x ∈ Ising.boxFinset d R, f x) atTop (𝓝 (∑' x, f x)) := by
  refine hf.hasSum.comp (tendsto_atTop_finset_of_monotone ?_ ?_)
  · intro a b hab x hx
    exact Ising.mem_boxFinset.mpr (box_mono d hab (Ising.mem_boxFinset.mp hx))
  · intro x
    obtain ⟨R, hR⟩ := Lattice.finite_subset_box ({x} : Set (Site d)) (Set.finite_singleton x)
    exact ⟨R, Ising.mem_boxFinset.mpr (hR (Set.mem_singleton x))⟩

/-- **Box to infinite volume, `2d` form.** Under `BoxAizenmanGraham d β₀ C`, for
`β₀ ≤ s ≤ t < β_c(d)`, `2d (t - s) χ(s)² ≤ (1 + C B(t)) (χ(t) - χ(s))`. -/
theorem agc_integrated_of_box {d : ℕ} (hd : 2 ≤ d) {β₀ C : ℝ} (hβ₀ : 0 ≤ β₀) (hC : 0 ≤ C)
    (h : BoxAizenmanGraham d β₀ C) {s t : ℝ} (hs : β₀ ≤ s) (hst : s ≤ t)
    (ht : t < Ising.betaC d) :
    (2 * d : ℝ) * (t - s) * isingSusc d s ^ 2 ≤
      (1 + C * isingBubble d t) * (isingSusc d t - isingSusc d s) := by
  have hs0 : 0 ≤ s := hβ₀.trans hs
  have ht0 : 0 ≤ t := hs0.trans hst
  set K := 1 + C * isingBubble d t
  have hK : 0 ≤ K := by
    have := isingBubble_nonneg d t
    positivity
  set P : ℕ → ℝ := fun R => ∑ x ∈ Ising.boxFinset d R, freePhysTwoPoint d s x
  -- for each `R`: `2d (t - s) P_R² + K P_R ≤ K χ(t)`
  have hR : ∀ R : ℕ, (2 * d : ℝ) * (t - s) * P R ^ 2 + K * P R ≤ K * isingSusc d t := by
    intro R
    set A : ℕ → ℝ := fun n => ∑ x ∈ Ising.boxFinset d R, freeBoxPhysTwoPoint d n s x
    have hA : Tendsto A atTop (𝓝 (P R)) :=
      tendsto_finsetSum _ fun x _ => i4b_tendsto_freeBoxPhys hs0 x
    have hA' : Tendsto (fun n => A (n - (R + 1))) atTop (𝓝 (P R)) :=
      hA.comp (tendsto_sub_atTop_nat (R + 1))
    have hlim : Tendsto (fun n => (2 * d : ℝ) * (t - s) * (A (n - (R + 1)) * A n) + K * A n)
        atTop (𝓝 ((2 * d : ℝ) * (t - s) * (P R * P R) + K * P R)) :=
      ((hA'.mul hA).const_mul _).add (hA.const_mul K)
    rw [sq]
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (2 * (R + 1))] with n hn
    have hm : R ≤ n - (R + 1) := by omega
    have hAm : A (n - (R + 1)) ≤ isrBoxSusc d (n - (R + 1)) s :=
      isr_sum_freeBoxPhys_le hs0 _ fun x hx =>
        Ising.mem_boxFinset.mpr (box_mono d hm (Ising.mem_boxFinset.mp hx))
    have hAn : A n ≤ isrBoxSusc d n s :=
      isr_sum_freeBoxPhys_le hs0 _ fun x hx =>
        Ising.mem_boxFinset.mpr (box_mono d (by omega) (Ising.mem_boxFinset.mp hx))
    have hA0 : 0 ≤ A n := Finset.sum_nonneg fun x hx => by
      have hxn : x ∈ Ising.boxFinset d n :=
        Ising.mem_boxFinset.mpr (box_mono d (by omega) (Ising.mem_boxFinset.mp hx))
      rw [isr_freeBoxPhys_eq_freeCorr s hxn]
      exact freeCorr_nonneg d hs0 _ _ _
    have hG := agc_boxGauss_ge (d := d) (n := n) (m := n - (R + 1)) (R := R) hs0
      (by omega) (by omega)
    have hI := agc_box_integrated hd hβ₀ hC h hs hst ht n
    have hχt := isr_boxSusc_le_susc hd ht0 ht n
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have h1 : (2 * d : ℝ) * (t - s) * (A (n - (R + 1)) * A n) ≤ (t - s) * agcBoxGauss d n s := by
      have h2 : (2 * d : ℝ) * A (n - (R + 1)) * A n ≤
          (2 * d : ℝ) * isrBoxSusc d (n - (R + 1)) s * A n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAm (by positivity)) hA0
      have h3 := mul_le_mul_of_nonneg_left (h2.trans hG) hts
      linarith
    have h4 : K * (isrBoxSusc d n t - isrBoxSusc d n s) ≤ K * (isingSusc d t - A n) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  -- `R → ∞`
  have hsum := (isingSusc_summable_subcritical hd hs0 (lt_of_le_of_lt hst ht)).1
  have hP : Tendsto P atTop (𝓝 (isingSusc d s)) := agc_tendsto_boxSum hsum
  have hlim : Tendsto (fun R => (2 * d : ℝ) * (t - s) * P R ^ 2 + K * P R) atTop
      (𝓝 ((2 * d : ℝ) * (t - s) * isingSusc d s ^ 2 + K * isingSusc d s)) :=
    ((hP.pow 2).const_mul _).add (hP.const_mul K)
  have := le_of_tendsto' hlim hR
  linarith

/-- **Box hypothesis ⇒ integrated Aizenman–Graham** (`d ≥ 2`, `β₀ ≥ 0`, `C ≥ 0`):
`BoxAizenmanGraham d β₀ C → IsingAGIntegrated d β₀ (2d / max 1 C)`. -/
theorem isingAGIntegrated_of_box {d : ℕ} (hd : 2 ≤ d) {β₀ C : ℝ} (hβ₀ : 0 ≤ β₀) (hC : 0 ≤ C)
    (h : BoxAizenmanGraham d β₀ C) :
    IsingAGIntegrated d β₀ ((2 * d : ℝ) / max 1 C) := by
  intro s t hs hst ht
  have hs0 : 0 ≤ s := hβ₀.trans hs
  have hmax : 0 < max 1 C := lt_of_lt_of_le one_pos (le_max_left 1 C)
  have hmain := agc_integrated_of_box hd hβ₀ hC h hs hst ht
  have hmono := isr_susc_mono hd hs0 hst ht
  have hB := isingBubble_nonneg d t
  have hK : 1 + C * isingBubble d t ≤ max 1 C * (1 + isingBubble d t) := by
    have h1 : (1 : ℝ) ≤ max 1 C := le_max_left 1 C
    have h2 : C ≤ max 1 C := le_max_right 1 C
    nlinarith
  have hK' : (1 + C * isingBubble d t) * (isingSusc d t - isingSusc d s) ≤
      max 1 C * (1 + isingBubble d t) * (isingSusc d t - isingSusc d s) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hmax]
  nlinarith

/-! ### E. The 4D log window from the box hypothesis -/

/-- **4D two-sided log window from `BoxAizenmanGraham 4 β₀ C` alone.** With `c = 8 / max 1 C`,
`1 / (8 δ) ≤ χ(β) ≤ (2 / (c δ)) (1 + A₀ + K₀ log (2 K₀ / (c δ)))`, `δ = β_c(4) - β`. -/
theorem ising4dSusc_two_sided_log_of_box {beta0 β C : ℝ} (hbeta0 : 0 < beta0) (hC : 0 ≤ C)
    (h : BoxAizenmanGraham 4 beta0 C) (hβ : β ∈ Ico beta0 (Ising.betaC 4)) :
    1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β ∧
      isingSusc 4 β ≤ 2 / ((8 / max 1 C) * (Ising.betaC 4 - β)) *
        (1 + (27 / 8) / beta0 ^ 2 *
            (Real.log (1 + 4 * Ising.betaC 4) + Real.log (3 * 33 ^ 4)) +
          (27 / 2) / beta0 ^ 2 *
            Real.log (2 * ((27 / 2) / beta0 ^ 2) / ((8 / max 1 C) * (Ising.betaC 4 - β)))) := by
  have hint := isingAGIntegrated_of_box (by norm_num) hbeta0.le hC h
  have hc : (0 : ℝ) < 8 / max 1 C :=
    div_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))
  norm_num at hint
  exact ising4dSusc_two_sided_log_of_integrated hbeta0 hc hint hβ

/-- **4D exponent `1` up to logarithms from `BoxAizenmanGraham 4 β₀ C` alone:**
`log χ(β) / log (1 / (β_c(4) - β)) → 1` as `β ↑ β_c(4)`. -/
theorem ising4dSusc_log_ratio_tendsto_one_of_box {beta0 C : ℝ} (hbeta0 : 0 < beta0)
    (hlt : beta0 < Ising.betaC 4) (hC : 0 ≤ C) (h : BoxAizenmanGraham 4 beta0 C) :
    Tendsto (fun β => Real.log (isingSusc 4 β) / Real.log (1 / (Ising.betaC 4 - β)))
      (𝓝[<] Ising.betaC 4) (𝓝 1) := by
  have hint := isingAGIntegrated_of_box (by norm_num) hbeta0.le hC h
  have hc : (0 : ℝ) < 8 / max 1 C :=
    div_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))
  norm_num at hint
  exact ising4dSusc_log_ratio_tendsto_one_of_integrated hbeta0 hlt hc hint

/-! ### F. Spec finding: the `2d χ_Λ²` box form is false -/

/-- The one-site box `Λ_0` has a single vertex. -/
lemma agc_box_zero_subsingleton (d : ℕ) : Subsingleton {v // v ∈ Ising.boxFinset d 0} := by
  refine ⟨fun a b => Subtype.ext (funext fun i => ?_)⟩
  have ha := Ising.mem_boxFinset.mp a.2 i
  have hb := Ising.mem_boxFinset.mp b.2 i
  omega

/-- `χ_{Λ_0} ≡ 1`. -/
lemma agc_boxSusc_zero (d : ℕ) (β : ℝ) : isrBoxSusc d 0 β = 1 := by
  have := agc_box_zero_subsingleton d
  unfold isrBoxSusc
  rw [Fintype.sum_subsingleton _ (isrOrigin d 0), isr_expect_eq_freeCorr, freeCorr_self]

/-- The box Gaussian term vanishes on `Λ_0` (no neighbours inside the box). -/
lemma agc_boxGauss_zero (d : ℕ) (β : ℝ) : agcBoxGauss d 0 β = 0 := by
  have := agc_box_zero_subsingleton d
  unfold agcBoxGauss
  refine Finset.sum_eq_zero fun u _ => ?_
  have : (graphS d (Ising.boxFinset d 0)).neighborFinset u = ∅ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
    intro huv
    exact huv.ne (Subsingleton.elim u v)
  rw [this, Finset.sum_empty]

/-- **The `2d χ_Λ²` box form is false** (`d ≥ 1`): on `Λ_0`, `χ_{Λ_0} ≡ 1` and `χ_{Λ_0}' = 0`, so
`2d χ_{Λ_0}(β)² ≤ M χ_{Λ_0}'(β)` fails for every `M` and `β`. -/
theorem agc_box_two_d_form_false {d : ℕ} (hd : 1 ≤ d) (M β : ℝ) :
    ¬ ((2 * d : ℝ) * isrBoxSusc d 0 β ^ 2 ≤ M * deriv (isrBoxSusc d 0) β) := by
  have hfun : isrBoxSusc d 0 = fun _ => 1 := funext (agc_boxSusc_zero d)
  rw [hfun, deriv_const]
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  intro h
  simp only [one_pow, mul_one, mul_zero] at h
  linarith

end AizenmanGrahamCore

end Triviality
end Ising
end StatMech
