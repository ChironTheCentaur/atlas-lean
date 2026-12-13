/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.CriticalBlockScaling

/-!
# Unconditional `d = 3` Critical Ball / Annulus Infrared Bounds and `η` Scaling Interfaces

This module specialises the dimension-uniform critical infrared and Duminil-Copin–Tassion bounds
of `CriticalBlockScaling` to the three-dimensional nearest-neighbour Ising model at the exact
critical point `β = β_c(3)`, and turns them into statements about the anomalous dimension `η`.

Throughout, `G(x) = freePhysTwoPoint 3 (Ising.betaC 3) x` is the infinite-volume free-boundary
critical two-point function (with `G(0) = 1`), `B_R = boxFinset 3 R = [-R, R]³`, and
`boxShell 3 r` is the `ℓ∞`-shell of radius `r`.

## Main results (all unconditional)

* `freePhysTwoPoint_nonneg`: `0 ≤ G_β(x)` for every `β ≥ 0` and every dimension.
* `ising3d_critical_ball_le`: `∑_{B_R} G ≤ C (2 R + 1)²` (infrared ball bound).
* `ising3d_critical_annulus_le`, `ising3d_critical_shell_le`: the same bound on every annulus
  `B_R \ B_r` and every shell.
* `ising3d_critical_ball_ge`, `ising3d_critical_shell_ge`, `ising3d_critical_annulus_ge`:
  the matching linear lower bounds `(R + 1) / (6 tanh β_c)`, `1 / (6 tanh β_c)` and
  `(R - r) / (6 tanh β_c)`.
* `ising3d_critical_dyadic_annulus_two_sided`: on the dyadic annulus `B_{2R} \ B_R`,
  `R / (6 tanh β_c) ≤ ∑ G ≤ C (4 R + 1)²`.

## `η` scaling interfaces

* `BallLowerPowerLaw d β η` / `BallUpperPowerLaw d β η`: integrated power laws
  `c R^{2 - η} ≤ ∑_{B_R} G` / `∑_{B_R} G ≤ C R^{2 - η}` for `R ≥ 1`.
* `ShellLowerPowerLaw d β η`: pointwise power law `c r^{-(d - 2 + η)} ≤ G(x)` on every shell
  `r ≥ 1`.
* `ising3d_eta_nonneg_of_ballLowerPowerLaw`, `ising3d_eta_nonneg_of_shellLowerPowerLaw`:
  any such lower power law at `β_c(3)` forces `η ≥ 0`.
* `ising3d_eta_le_one_of_ballUpperPowerLaw`: any integrated upper power law forces `η ≤ 1`.
* `ising3d_eta_mem_Icc_of_ball_two_sided`: a two-sided integrated power law forces
  `0 ≤ η ≤ 1`.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## A. Generic positivity and finite-volume domination -/

/-- Finite-box critical correlations are dominated by the infinite-volume two-point function. -/
theorem corrOriginInner_le_freePhysTwoPoint {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (R : ℕ)
    {z : Site d} (hz : z ∈ boxFinset d R) :
    corrOriginInner d β (boxFinset d R) z ≤ freePhysTwoPoint d β z := by
  unfold corrOriginInner
  rw [dite_eq_left (origin_mem_boxFinset d R), dite_eq_left hz]
  have hle := freeCorr_le_freePhysTwoPoint_sub hβ (boxFinset d R)
    ⟨Percolation.origin d, origin_mem_boxFinset d R⟩ ⟨z, hz⟩
  have hsub : z - Percolation.origin d = z := by
    funext i; change z i - 0 = z i; ring
  simpa [hsub] using hle

/-- The infinite-volume free two-point function is nonnegative for every `β ≥ 0`. -/
theorem freePhysTwoPoint_nonneg {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (z : Site d) :
    0 ≤ freePhysTwoPoint d β z := by
  obtain ⟨R0, hR0⟩ := Lattice.finite_subset_box ({z} : Set (Site d)) (Set.finite_singleton z)
  have hz : z ∈ boxFinset d R0 := mem_boxFinset.mpr (hR0 rfl)
  exact (corrOriginInner_nonneg d hβ _ _).trans (corrOriginInner_le_freePhysTwoPoint hβ R0 hz)

/-- The critical inverse temperature in `d = 3` is positive. -/
theorem betaC_three_pos : 0 < Ising.betaC 3 := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by norm_num : 2 ≤ 3),
    isingFK_betaC_eq_tildeBetaCIsing (by norm_num : 2 ≤ 3)]
  exact tildeBetaCIsing_pos (by norm_num : 2 ≤ 3)

/-- `tanh β_c(3) > 0`. -/
theorem tanh_betaC_three_pos : 0 < Real.tanh (Ising.betaC 3) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr betaC_three_pos) (Real.cosh_pos _)

/-! ## B. Annuli and shells -/

/-- The `ℓ∞`-annulus `B_R \ B_r` in `ℤ^d`. -/
noncomputable def boxAnnulus (d r R : ℕ) : Finset (Site d) :=
  boxFinset d R \ boxFinset d r

lemma boxAnnulus_subset_boxFinset (d r R : ℕ) : boxAnnulus d r R ⊆ boxFinset d R :=
  Finset.sdiff_subset

/-- For `r < s ≤ R`, the shell of radius `s` lies in the annulus `B_R \ B_r`. -/
lemma boxShell_subset_boxAnnulus {d r s R : ℕ} (hrs : r < s) (hsR : s ≤ R) :
    boxShell d s ⊆ boxAnnulus d r R := by
  intro x hx
  have hs0 : s ≠ 0 := by omega
  unfold boxShell at hx
  rw [ite_eq_right hs0, Finset.mem_sdiff] at hx
  rw [boxAnnulus, Finset.mem_sdiff]
  exact ⟨boxFinset_mono hsR hx.1, fun hxr => hx.2 (boxFinset_mono (by omega) hxr)⟩

/-- The shells of radii `s ∈ (r, R]` jointly lie in the annulus `B_R \ B_r`, so sums of a
nonnegative function over them are bounded by its annulus sum. -/
lemma sum_shells_le_sum_annulus {d : ℕ} (f : Site d → ℝ) (hf : ∀ x, 0 ≤ f x) (r R : ℕ) :
    ∑ s ∈ Finset.Ioc r R, ∑ x ∈ boxShell d s, f x ≤ ∑ x ∈ boxAnnulus d r R, f x := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ioc r R) : Set ℕ) (boxShell d) :=
    fun s₁ _ s₂ _ hne => boxShell_disjoint hne
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hf x
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hrs, hsR⟩ := Finset.mem_Ioc.mp hs
  exact boxShell_subset_boxAnnulus hrs hsR hxs

/-- Shell cardinality in `d = 3`: `|boxShell 3 s| ≥ 24 s²` for `s ≥ 1`. -/
lemma boxShell_three_card_ge {s : ℕ} (hs : 1 ≤ s) :
    24 * (s : ℝ) ^ 2 ≤ ((boxShell 3 s).card : ℝ) := by
  have hs0 : s ≠ 0 := by omega
  have hcard : (boxShell 3 s).card = (2 * s + 1) ^ 3 - (2 * (s - 1) + 1) ^ 3 := by
    unfold boxShell
    rw [ite_eq_right hs0, Finset.card_sdiff_of_subset (boxFinset_mono (by omega)),
      boxFinset_card, boxFinset_card]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hsub : t + 1 - 1 = t := by omega
  rw [hsub] at hcard
  have hle : (2 * t + 1) ^ 3 + 24 * (t + 1) ^ 2 ≤ (2 * (t + 1) + 1) ^ 3 := by
    ring_nf; nlinarith [sq_nonneg t]
  have hnat : 24 * (t + 1) ^ 2 ≤ (boxShell 3 (t + 1)).card := by
    rw [hcard]; omega
  exact_mod_cast hnat

/-! ## C. Unconditional `d = 3` critical infrared upper bounds -/

/-- **Critical `d = 3` ball infrared bound:** `∑_{B_R} G_{β_c(3)} ≤ C (2 R + 1)²`. -/
theorem ising3d_critical_ball_le :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ,
      ∑ z ∈ boxFinset 3 R, freePhysTwoPoint 3 (Ising.betaC 3) z ≤
        C * ((2 * R + 1 : ℝ) ^ 2) := by
  obtain ⟨C, hC, hball⟩ := critical_ising_ball_susceptibility_le_dim_ge_three (le_refl 3)
  exact ⟨C / Ising.betaC 3, div_pos hC betaC_three_pos, hball⟩

/-- **Critical `d = 3` annulus infrared bound:** `∑_{B_R \ B_r} G_{β_c(3)} ≤ C (2 R + 1)²`. -/
theorem ising3d_critical_annulus_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ,
      ∑ z ∈ boxAnnulus 3 r R, freePhysTwoPoint 3 (Ising.betaC 3) z ≤
        C * ((2 * R + 1 : ℝ) ^ 2) := by
  obtain ⟨C, hC, hball⟩ := ising3d_critical_ball_le
  refine ⟨C, hC, fun r R => le_trans ?_ (hball R)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (boxAnnulus_subset_boxFinset 3 r R)
    fun z _ _ => freePhysTwoPoint_nonneg betaC_three_pos.le z

/-- **Critical `d = 3` shell infrared bound:**
`∑_{boxShell 3 r} G_{β_c(3)} ≤ C (2 r + 1)²`. -/
theorem ising3d_critical_shell_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
      ∑ z ∈ boxShell 3 r, freePhysTwoPoint 3 (Ising.betaC 3) z ≤
        C * ((2 * r + 1 : ℝ) ^ 2) := by
  obtain ⟨C, hC, hball⟩ := ising3d_critical_ball_le
  refine ⟨C, hC, fun r => le_trans ?_ (hball r)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (boxShell_subset_boxFinset 3 r)
    fun z _ _ => freePhysTwoPoint_nonneg betaC_three_pos.le z

/-! ## D. Unconditional `d = 3` critical lower bounds -/

/-- **Critical `d = 3` shell lower bound:** `1 / (6 tanh β_c(3)) ≤ ∑_{boxShell 3 r} G`. -/
theorem ising3d_critical_shell_ge (r : ℕ) :
    1 / (6 * Real.tanh (Ising.betaC 3)) ≤
      ∑ z ∈ boxShell 3 r, freePhysTwoPoint 3 (Ising.betaC 3) z := by
  have h := critical_ising_shell_sum_ge (by norm_num : 2 ≤ 3) r
  have h6 : ((2 * (3 : ℕ) : ℕ) : ℝ) = 6 := by norm_num
  push_cast at h
  rw [show (2 : ℝ) * 3 = 6 by norm_num] at h
  refine h.trans (Finset.sum_le_sum fun x hx => ?_)
  exact corrOriginInner_le_freePhysTwoPoint betaC_three_pos.le r
    (boxShell_subset_boxFinset 3 r hx)

/-- **Critical `d = 3` ball lower bound:** `(R + 1) / (6 tanh β_c(3)) ≤ ∑_{B_R} G`. -/
theorem ising3d_critical_ball_ge (R : ℕ) :
    ((R : ℝ) + 1) / (6 * Real.tanh (Ising.betaC 3)) ≤
      ∑ z ∈ boxFinset 3 R, freePhysTwoPoint 3 (Ising.betaC 3) z := by
  have h := critical_ising_ball_susceptibility_ge (by norm_num : 2 ≤ 3) R
  push_cast at h
  rw [show (2 : ℝ) * 3 = 6 by norm_num] at h
  exact h.1.trans h.2

/-- **Critical `d = 3` annulus lower bound:** `(R - r) / (6 tanh β_c(3)) ≤ ∑_{B_R \ B_r} G`. -/
theorem ising3d_critical_annulus_ge (r R : ℕ) :
    ((R - r : ℕ) : ℝ) / (6 * Real.tanh (Ising.betaC 3)) ≤
      ∑ z ∈ boxAnnulus 3 r R, freePhysTwoPoint 3 (Ising.betaC 3) z := by
  calc ((R - r : ℕ) : ℝ) / (6 * Real.tanh (Ising.betaC 3))
      = ∑ _s ∈ Finset.Ioc r R, 1 / (6 * Real.tanh (Ising.betaC 3)) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
    _ ≤ ∑ s ∈ Finset.Ioc r R, ∑ z ∈ boxShell 3 s, freePhysTwoPoint 3 (Ising.betaC 3) z :=
        Finset.sum_le_sum fun s _ => ising3d_critical_shell_ge s
    _ ≤ _ := sum_shells_le_sum_annulus _
        (fun z => freePhysTwoPoint_nonneg betaC_three_pos.le z) r R

/-- **Two-sided critical `d = 3` dyadic-annulus scaling:** there is `C > 0` with
`R / (6 tanh β_c(3)) ≤ ∑_{B_{2R} \ B_R} G ≤ C (4 R + 1)²` for every `R`. -/
theorem ising3d_critical_dyadic_annulus_two_sided :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ,
      (R : ℝ) / (6 * Real.tanh (Ising.betaC 3)) ≤
          ∑ z ∈ boxAnnulus 3 R (2 * R), freePhysTwoPoint 3 (Ising.betaC 3) z ∧
        ∑ z ∈ boxAnnulus 3 R (2 * R), freePhysTwoPoint 3 (Ising.betaC 3) z ≤
          C * ((4 * R + 1 : ℝ) ^ 2) := by
  obtain ⟨C, hC, hann⟩ := ising3d_critical_annulus_le
  refine ⟨C, hC, fun R => ⟨?_, ?_⟩⟩
  · have h := ising3d_critical_annulus_ge R (2 * R)
    have hR : ((2 * R - R : ℕ) : ℝ) = R := by
      rw [show 2 * R - R = R by omega]
    rwa [hR] at h
  · have h := hann R (2 * R)
    push_cast at h
    calc _ ≤ C * (2 * (2 * (R : ℝ)) + 1) ^ 2 := h
      _ = C * ((4 * R + 1 : ℝ) ^ 2) := by ring

/-! ## E. `η` scaling interfaces -/

/-- Integrated lower power law with anomalous dimension `η`:
`c R^{2 - η} ≤ ∑_{B_R} G_β` for every `R ≥ 1`. -/
def BallLowerPowerLaw (d : ℕ) (β η : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    c * (R : ℝ) ^ (2 - η) ≤ ∑ z ∈ boxFinset d R, freePhysTwoPoint d β z

/-- Integrated upper power law with anomalous dimension `η`:
`∑_{B_R} G_β ≤ C R^{2 - η}` for every `R ≥ 1`. -/
def BallUpperPowerLaw (d : ℕ) (β η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
    ∑ z ∈ boxFinset d R, freePhysTwoPoint d β z ≤ C * (R : ℝ) ^ (2 - η)

/-- Pointwise shell lower power law `G_β(x) ≥ c r^{-(d - 2 + η)}` on every shell of radius
`r ≥ 1` (the `ℓ∞` form of `G(x) ≳ |x|^{-(d - 2 + η)}`). -/
def ShellLowerPowerLaw (d : ℕ) (β η : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ x ∈ boxShell d r,
    c * (r : ℝ) ^ (-((d : ℝ) - 2 + η)) ≤ freePhysTwoPoint d β x

/-- If `R^{a}` is bounded on `R ≥ 1` then `a ≤ 0`. -/
lemma nonpos_of_rpow_bounded {a K : ℝ} (h : ∀ R : ℕ, 1 ≤ R → (R : ℝ) ^ a ≤ K) :
    a ≤ 0 := by
  by_contra ha
  push Not at ha
  have htend : Tendsto (fun R : ℕ => (R : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨R, hR⟩ := ((htend.eventually_gt_atTop K).and (eventually_ge_atTop 1)).exists
  exact absurd (h R hR.2) (not_le.mpr hR.1)

/-- Core estimate: a lower bound `c R^{2 - η} ≤ ∑_{B_{2R}} G` at `β_c(3)` forces
`η ≥ 0`. -/
lemma ising3d_eta_nonneg_of_doubled_lower {η c : ℝ} (hc : 0 < c)
    (h : ∀ R : ℕ, 1 ≤ R →
      c * (R : ℝ) ^ (2 - η) ≤
        ∑ z ∈ boxFinset 3 (2 * R), freePhysTwoPoint 3 (Ising.betaC 3) z) :
    0 ≤ η := by
  obtain ⟨C, hC, hball⟩ := ising3d_critical_ball_le
  have hbd : ∀ R : ℕ, 1 ≤ R → (R : ℝ) ^ (-η) ≤ 25 * C / c := by
    intro R hR
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hsplit : (R : ℝ) ^ (2 - η) = (R : ℝ) ^ 2 * (R : ℝ) ^ (-η) := by
      rw [sub_eq_add_neg, Real.rpow_add hRpos, Real.rpow_two]
    have hup := hball (2 * R)
    push_cast at hup
    have h25 : C * (2 * (2 * (R : ℝ)) + 1) ^ 2 ≤ 25 * C * (R : ℝ) ^ 2 := by
      have : (2 * (2 * (R : ℝ)) + 1) ^ 2 ≤ 25 * (R : ℝ) ^ 2 := by nlinarith
      nlinarith
    have key : c * ((R : ℝ) ^ 2 * (R : ℝ) ^ (-η)) ≤ 25 * C * (R : ℝ) ^ 2 := by
      rw [← hsplit]; exact (h R hR).trans (hup.trans h25)
    have hR2 : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hc]
    nlinarith
  have := nonpos_of_rpow_bounded hbd
  linarith

/-- **`η ≥ 0` from an integrated lower power law (`d = 3`, unconditional):** if
`c R^{2 - η} ≤ ∑_{B_R} G_{β_c(3)}` for all `R ≥ 1`, then `η ≥ 0`. -/
theorem ising3d_eta_nonneg_of_ballLowerPowerLaw {η : ℝ}
    (h : BallLowerPowerLaw 3 (Ising.betaC 3) η) : 0 ≤ η := by
  obtain ⟨c, hc, hlow⟩ := h
  refine ising3d_eta_nonneg_of_doubled_lower hc fun R hR => (hlow R hR).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (boxFinset_mono (by omega))
    fun z _ _ => freePhysTwoPoint_nonneg betaC_three_pos.le z

/-- Raising the exponent of a shell lower power law keeps it valid (`r ≥ 1`). -/
lemma ShellLowerPowerLaw.mono {d : ℕ} {β η η' : ℝ} (h : ShellLowerPowerLaw d β η)
    (hη : η ≤ η') : ShellLowerPowerLaw d β η' := by
  obtain ⟨c, hc, hlow⟩ := h
  refine ⟨c, hc, fun r hr x hx => le_trans ?_ (hlow r hr x hx)⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hc.le

/-- **`η ≥ 0` from a pointwise shell lower power law (`d = 3`, unconditional):** if
`G_{β_c(3)}(x) ≥ c r^{-(1 + η)}` on every shell of radius `r ≥ 1`, then `η ≥ 0`. -/
theorem ising3d_eta_nonneg_of_shellLowerPowerLaw {η : ℝ}
    (h : ShellLowerPowerLaw 3 (Ising.betaC 3) η) : 0 ≤ η := by
  by_contra hneg
  push Not at hneg
  set η' := max η (-1 / 2) with hη'
  have hη'neg : η' < 0 := max_lt hneg (by norm_num)
  have hη'ge : -1 / 2 ≤ η' := le_max_right _ _
  obtain ⟨c, hc, hlow⟩ := h.mono (le_max_left η (-1 / 2))
  have hexp : -((3 : ℕ) : ℝ) + 2 - η' ≤ 0 := by push_cast; linarith
  set e : ℝ := -(((3 : ℕ) : ℝ) - 2 + η') with he
  have he_nonpos : e ≤ 0 := by rw [he]; push_cast; linarith
  -- lower bound on `B_{2R}` from the shells `s ∈ (R, 2R]`
  have hdoubled : ∀ R : ℕ, 1 ≤ R →
      (24 * c * 2 ^ e) * (R : ℝ) ^ (2 - η') ≤
        ∑ z ∈ boxFinset 3 (2 * R), freePhysTwoPoint 3 (Ising.betaC 3) z := by
    intro R hR
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
    have hshell : ∀ s ∈ Finset.Ioc R (2 * R),
        24 * c * 2 ^ e * (R : ℝ) ^ 2 * (R : ℝ) ^ e ≤
          ∑ z ∈ boxShell 3 s, freePhysTwoPoint 3 (Ising.betaC 3) z := by
      intro s hs
      obtain ⟨hRs, hs2R⟩ := Finset.mem_Ioc.mp hs
      have hs1 : 1 ≤ s := by omega
      have hspos : (0 : ℝ) < s := by exact_mod_cast hs1
      have hRs' : (R : ℝ) ≤ s := by exact_mod_cast hRs.le
      have hs2R' : (s : ℝ) ≤ 2 * R := by exact_mod_cast hs2R
      have hpt : ∀ z ∈ boxShell 3 s,
          c * (s : ℝ) ^ e ≤ freePhysTwoPoint 3 (Ising.betaC 3) z :=
        fun z hz => hlow s hs1 z hz
      have hsum : ((boxShell 3 s).card : ℝ) * (c * (s : ℝ) ^ e) ≤
          ∑ z ∈ boxShell 3 s, freePhysTwoPoint 3 (Ising.betaC 3) z := by
        have := Finset.card_nsmul_le_sum (boxShell 3 s) _ _ hpt
        rwa [nsmul_eq_mul] at this
      have hcard := boxShell_three_card_ge hs1
      have hsE : (2 : ℝ) ^ e * (R : ℝ) ^ e ≤ (s : ℝ) ^ e := by
        rw [← Real.mul_rpow (by norm_num) hRpos.le]
        exact Real.rpow_le_rpow_of_nonpos hspos hs2R' he_nonpos
      have hRs2 : (R : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
      have hpos1 : 0 ≤ c * (s : ℝ) ^ e := by positivity
      calc 24 * c * 2 ^ e * (R : ℝ) ^ 2 * (R : ℝ) ^ e
          = 24 * (R : ℝ) ^ 2 * (c * ((2 : ℝ) ^ e * (R : ℝ) ^ e)) := by ring
        _ ≤ 24 * (s : ℝ) ^ 2 * (c * (s : ℝ) ^ e) := by
            apply mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left hsE hc.le)
              (by positivity) (by positivity)
        _ ≤ ((boxShell 3 s).card : ℝ) * (c * (s : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_right hcard hpos1
        _ ≤ _ := hsum
    have hsplit : (R : ℝ) ^ (2 - η') = (R : ℝ) * ((R : ℝ) ^ 2 * (R : ℝ) ^ e) := by
      have h1 : (2 : ℝ) - η' = 1 + (2 + e) := by rw [he]; push_cast; ring
      rw [h1, Real.rpow_add hRpos, Real.rpow_add hRpos, Real.rpow_one, Real.rpow_two]
    calc (24 * c * 2 ^ e) * (R : ℝ) ^ (2 - η')
        = ∑ _s ∈ Finset.Ioc R (2 * R), 24 * c * 2 ^ e * (R : ℝ) ^ 2 * (R : ℝ) ^ e := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, hsplit,
            show 2 * R - R = R by omega]
          ring
      _ ≤ ∑ s ∈ Finset.Ioc R (2 * R),
            ∑ z ∈ boxShell 3 s, freePhysTwoPoint 3 (Ising.betaC 3) z :=
          Finset.sum_le_sum hshell
      _ ≤ ∑ z ∈ boxAnnulus 3 R (2 * R), freePhysTwoPoint 3 (Ising.betaC 3) z :=
          sum_shells_le_sum_annulus _
            (fun z => freePhysTwoPoint_nonneg betaC_three_pos.le z) R (2 * R)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (boxAnnulus_subset_boxFinset 3 R (2 * R))
            fun z _ _ => freePhysTwoPoint_nonneg betaC_three_pos.le z
  have hcpos : 0 < 24 * c * (2 : ℝ) ^ e := by positivity
  have := ising3d_eta_nonneg_of_doubled_lower hcpos hdoubled
  linarith

/-- **`η ≤ 1` from an integrated upper power law (`d = 3`, unconditional):** if
`∑_{B_R} G_{β_c(3)} ≤ C R^{2 - η}` for all `R ≥ 1`, then `η ≤ 1`. -/
theorem ising3d_eta_le_one_of_ballUpperPowerLaw {η : ℝ}
    (h : BallUpperPowerLaw 3 (Ising.betaC 3) η) : η ≤ 1 := by
  obtain ⟨C, hC, hup⟩ := h
  have ht := tanh_betaC_three_pos
  have hbd : ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) ^ (η - 1) ≤ 6 * Real.tanh (Ising.betaC 3) * C := by
    intro R hR
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
    have hlow := (ising3d_critical_ball_ge R).trans (hup R hR)
    have hsplit : (R : ℝ) ^ (2 - η) = (R : ℝ) * (R : ℝ) ^ (1 - η) := by
      rw [show (2 : ℝ) - η = 1 + (1 - η) by ring, Real.rpow_add hRpos, Real.rpow_one]
    have hinv : (R : ℝ) ^ (η - 1) * (R : ℝ) ^ (1 - η) = 1 := by
      rw [← Real.rpow_add hRpos]; simp
    have hpos : 0 < (R : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos hRpos _
    have h6 : 0 < 6 * Real.tanh (Ising.betaC 3) := by positivity
    rw [div_le_iff₀ h6, hsplit] at hlow
    -- `R ≤ R + 1 ≤ C R R^{1-η} · 6 tanh`, so `1 ≤ 6 tanh · C · R^{1-η}`.
    have h1 : 1 ≤ 6 * Real.tanh (Ising.betaC 3) * C * (R : ℝ) ^ (1 - η) := by
      have : (R : ℝ) * 1 ≤
          (R : ℝ) * (6 * Real.tanh (Ising.betaC 3) * C * (R : ℝ) ^ (1 - η)) := by
        nlinarith
      exact le_of_mul_le_mul_left this hRpos
    calc (R : ℝ) ^ (η - 1)
        ≤ (R : ℝ) ^ (η - 1) * (6 * Real.tanh (Ising.betaC 3) * C * (R : ℝ) ^ (1 - η)) := by
          have : 0 ≤ (R : ℝ) ^ (η - 1) := (Real.rpow_pos_of_pos hRpos _).le
          nlinarith
      _ = 6 * Real.tanh (Ising.betaC 3) * C *
            ((R : ℝ) ^ (η - 1) * (R : ℝ) ^ (1 - η)) := by ring
      _ = 6 * Real.tanh (Ising.betaC 3) * C := by rw [hinv, mul_one]
  have := nonpos_of_rpow_bounded hbd
  linarith

/-- **Two-sided integrated scaling pins `η ∈ [0, 1]` (`d = 3`, unconditional):** if the critical
ball susceptibility satisfies `∑_{B_R} G_{β_c(3)} ≍ R^{2 - η}`, then `0 ≤ η ≤ 1`. -/
theorem ising3d_eta_mem_Icc_of_ball_two_sided {η : ℝ}
    (hlow : BallLowerPowerLaw 3 (Ising.betaC 3) η)
    (hup : BallUpperPowerLaw 3 (Ising.betaC 3) η) : η ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ising3d_eta_nonneg_of_ballLowerPowerLaw hlow, ising3d_eta_le_one_of_ballUpperPowerLaw hup⟩

end Triviality
end Ising
end StatMech
