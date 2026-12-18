/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.ThirtyThreeOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Proposition 3.8 of Jaswal (2026): the check `ThirtyThreeCheck`, proved

`thirtyThreeCheck : ThirtyThreeCheck` (the row `reduction.thirtyThree` of the BB1-R2 check
definitions) for the certificate `X = radialOfInt q mats` of the deposit file
`certificates/n33/row_R1.300.json`:

* semidefiniteness of `M₀` and `A₁, …, A₁₀` from the `LDLᵀ` certificates of `ThirtyThreeOne`;
* `c < 37.09697` by computation;
* the pair test `𝒦 ≤ 0` from the three kernel-checked pieces of `ThirtyThreePair` (the last one
  uses the separation `h² + k² - 1 - 2hkt ≥ 0` and `t ≤ 119/169`);
* the eight one-point tests from `ThirtyThreeOne`, with `K₁(2h) = max(0, P(h))` and the bracket
  `1.057623 < r_w < 1.057624`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction.ThirtyThree

open Real PackedBernstein D4Packing.PackingBounds

/-- The certificate of Proposition 3.8. -/
noncomputable def X : RadialData := radialOfInt q mats

theorem q_pos : 0 < q := by norm_num [q]

theorem mats_length : mats.length ≤ 11 := by decide +kernel

theorem mats_head : 1 ≤ (mats.getD 0 []).length := by decide +kernel

theorem psd : X.PSD := by
  refine ⟨?_, fun n h1 h2 => ?_⟩
  · rw [X, M0_radialOfInt q mats (by decide +kernel)]
    exact (psd_of_ldl q_pos _ ldl0).submatrix _
  · have hp : X.p = 10 := by decide +kernel
    rw [hp] at h2
    interval_cases n
    · exact psd_of_ldl q_pos _ ldl1
    · exact psd_of_ldl q_pos _ ldl2
    · exact psd_of_ldl q_pos _ ldl3
    · exact psd_of_ldl q_pos _ ldl4
    · exact psd_of_ldl q_pos _ ldl5
    · exact psd_of_ldl q_pos _ ldl6
    · exact psd_of_ldl q_pos _ ldl7
    · exact psd_of_ldl q_pos _ ldl8
    · exact psd_of_ldl q_pos _ ldl9
    · exact psd_of_ldl q_pos _ ldl10

theorem c_lt : X.c < 37.09697 := by
  simp only [X, radialOfInt]
  norm_num [mats, q]

/-! ### The pair test -/

theorem axH_mem {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 1.3) : h ∈ Set.Icc axH.lo axH.hi := by
  simp only [Axis.lo, Axis.hi, axH]
  norm_num
  exact ⟨h1, by linarith⟩

theorem ev_sepTerms (h k t : ℝ) :
    Terms.ev sepTerms ![h, k, t] = h ^ 2 + k ^ 2 - 1 - 2 * h * k * t := by
  simp [Terms.ev, sepTerms, Term.ev, Term.fac, IPoly.ev, Fin.prod_univ_three]
  ring

/-- The separation bound: on `[1, 1.3]²`, `(h² + k² - 1) / (2hk) ≤ 119/169`. -/
theorem sep_le {h k : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 1.3) (k1 : 1 ≤ k) (k2 : k ≤ 1.3) :
    h ^ 2 + k ^ 2 - 1 ≤ 119 / 169 * (2 * h * k) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 k2), mul_nonneg (sub_nonneg.2 h1)
    (sub_nonneg.2 k1), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 k1)]

theorem pair {h k t : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 1.3) (k1 : 1 ≤ k) (k2 : k ≤ 1.3) (t1 : -1 ≤ t)
    (t2 : t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k)) :
    X.K (h ^ 2 - 1) (k ^ 2 - 1) t ≤ 0 := by
  have hh : 0 < h := by linarith
  have hk : 0 < k := by linarith
  have hH := axH_mem h1 h2
  have hK := axH_mem k1 k2
  have hhk : 0 < 2 * h * k := by positivity
  have t2' : 2 * h * k * t ≤ h ^ 2 + k ^ 2 - 1 := by
    rw [le_div_iff₀ hhk] at t2; linarith
  have key : 0 ≤ Terms.ev (kTerms mats) ![h, k, t] := by
    rcases le_or_gt t (-607 / 1000) with ht | ht
    · refine Terms.sound_box accepts0 ![h, k, t] hH hK ?_ (by simp [Terms.ev])
      simp only [Axis.lo, Axis.hi, axT0]; norm_num; exact ⟨t1, by linarith⟩
    rcases le_or_gt t (1 / 2) with ht' | ht'
    · refine Terms.sound_box accepts1 ![h, k, t] hH hK ?_ (by simp [Terms.ev])
      simp only [Axis.lo, Axis.hi, axT1]; norm_num; exact ⟨by linarith, by linarith⟩
    · refine Terms.sound_box accepts2 ![h, k, t] hH hK ?_ ?_
      · have := sep_le h1 h2 k1 k2
        have : t ≤ 119 / 169 := by
          by_contra hc; have hc := not_le.1 hc; nlinarith
        simp only [Axis.lo, Axis.hi, axT2]; norm_num; exact ⟨by linarith, by linarith⟩
      · rw [ev_sepTerms]; linarith
  rw [ev_kTerms q_pos mats_length mats_head hh hk] at key
  have hq : (0 : ℝ) < q := by exact_mod_cast q_pos
  have h4 : 0 < h ^ 4 * k ^ 4 := by positivity
  change (radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t ≤ 0
  by_contra hc
  have hc := not_le.1 hc
  have := mul_pos (mul_pos (by positivity : (0 : ℝ) < 27720 * q) hc) h4
  linarith

/-! ### The one-point tests -/

theorem K1_two_mul {h : ℝ} (h2 : h ≤ 1.32) :
    K1 (2 * h) = max 0 (IPoly.ev k1P h / k1D) := by
  have e : max (2.64 - 2 * h) 0 = 2.64 - 2 * h := max_eq_left (by linarith)
  simp only [K1, G, e]
  congr 1
  simp only [k1P, k1D, IPoly.ev]
  push_cast
  ring

theorem rw_lt : r_w < 132203 / 125000 := by
  rw [r_w, Real.sqrt_lt' (by norm_num)]; norm_num

theorem lt_rw : 1057623 / 1000000 < r_w := by
  rw [r_w, Real.lt_sqrt (by norm_num)]; norm_num

theorem S0_pos : (0 : ℤ) < S0 := by norm_num [S0]

theorem S1_pos : (0 : ℤ) < S1 := by norm_num [S1]

/-- `B_μ` against an inner and an outer bound, from the four tests of one set: `RP`, `R0` are the
right-hand sides with `K₁` replaced by `P` and by `0`. -/
theorem onept_of {S Smu : ℤ} (hS : 0 < S) {RP R0 : List ℤ} {a : Axis} {h μ r : ℝ}
    (hP : oneOK (onePoly q mats S Smu RP) a = true) (h0 : oneOK (onePoly q mats S Smu R0) a = true)
    (hh : h ∈ Set.Icc a.lo a.hi) (h1 : 1 ≤ h) (h2 : h ≤ 1.32) (hμ : (Smu : ℝ) / S = μ)
    (hRP : IPoly.ev RP h / S = r - IPoly.ev k1P h / k1D) (hR0 : IPoly.ev R0 h / S = r) :
    K1 (2 * h) + 2 * μ * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1 ≤ r := by
  have hpos : 0 < h := by linarith
  have AP := one_point_of q_pos mats_length mats_head hS hpos (oneOK_spec hP hh)
  have A0 := one_point_of q_pos mats_length mats_head hS hpos (oneOK_spec h0 hh)
  rw [hμ, hRP] at AP
  rw [hμ, hR0] at A0
  rw [K1_two_mul h2]
  rcases le_total 0 (IPoly.ev k1P h / k1D) with hc | hc
  · rw [max_eq_right hc]; simp only [X]; linarith
  · rw [max_eq_left hc]; simp only [X]; linarith

theorem ax_in {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ r_w) :
    h ∈ Set.Icc (Axis.lo ([125000, 7203], 125000, 28)) (Axis.hi ([125000, 7203], 125000, 28)) := by
  have := rw_lt
  simp only [Axis.lo, Axis.hi]; norm_num; exact ⟨h1, by linarith⟩

theorem ax_out {h : ℝ} (h1 : r_w < h) (h2 : h ≤ 1.286365) :
    h ∈ Set.Icc (Axis.lo ([1057623, 228742], 1000000, 28))
      (Axis.hi ([1057623, 228742], 1000000, 28)) := by
  have := lt_rw
  simp only [Axis.lo, Axis.hi]; norm_num; exact ⟨by linarith, by linarith⟩

theorem onept : ∀ p ∈ ([(1, -0.387246, 0, -0.423031),
    (41 / 40, -0.456650, 0.75, -0.443919)] : List (ℝ × ℝ × ℝ × ℝ)),
    ∀ h, 1 ≤ h → h ≤ 1.286365 →
      (h ≤ r_w → K1 (2 * h) + 2 * p.1 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1
          ≤ p.2.1 - p.2.2.1 * (h - 1)) ∧
      (r_w < h → K1 (2 * h) + 2 * p.1 * X.bv (h ^ 2 - 1) + X.K (h ^ 2 - 1) (h ^ 2 - 1) 1
          ≤ p.2.2.2) := by
  intro p hp h h1 h2
  have h3 : h ≤ 1.32 := by linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨fun hw => onept_of S0_pos oneinP0 onein00 (ax_in h1 hw) h1 h3 ?_ ?_ ?_,
      fun hw => onept_of S0_pos oneoutP0 oneout00 (ax_out hw h2) h1 h3 ?_ ?_ ?_⟩ <;>
    · simp only [S0, Smu0, rcinP0, rcin00, rcoutP0, rcout00, k1P, k1D, IPoly.ev]
      push_cast
      ring
  · refine ⟨fun hw => onept_of S1_pos oneinP1 onein01 (ax_in h1 hw) h1 h3 ?_ ?_ ?_,
      fun hw => onept_of S1_pos oneoutP1 oneout01 (ax_out hw h2) h1 h3 ?_ ?_ ?_⟩ <;>
    · simp only [S1, Smu1, rcinP1, rcin01, rcoutP1, rcout01, k1P, k1D, IPoly.ev]
      push_cast
      ring

/-- **Proposition 3.8's check.** -/
theorem thirtyThreeCheck : ThirtyThreeCheck :=
  ⟨X, psd, c_lt, fun _ _ _ h1 h2 k1 k2 t1 t2 => pair h1 h2 k1 k2 t1 t2, onept⟩

end D4Packing.Reduction.ThirtyThree
