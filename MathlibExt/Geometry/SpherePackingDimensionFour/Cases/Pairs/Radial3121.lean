/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.FromCertificates
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Radial3121Data
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Proposition E.4 for the pair (31,21): the certificate, proved

`radCert3121 : RadCert3121` (the field `a.cases.radial` of Jaswal's `CertificateChecks`) for the
certificate `D.cert` of the deposit file `certificates/pairs/31-21/radial.json`:

* `k_max = 12`; semidefiniteness of `M₀` and `M_1, …, M_12` from the `LDLᵀ` certificates;
* the one-point rows from the kernel tests `okZ_i`, `okP_i`, with `K₁(2h) = max(0, P(2h − 2))`
  for `2h ≤ 2.64`;
* the pair rows from the kernel tests `acceptsN`, with `x ≤ (h² + h'² − 1)/(2hh') ≤ 7/10` on the
  class intervals;
* the right side of Proposition E.4 below `23.9999`, by computation.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Radial3121

open Real Finset PackedBernstein D4Packing.PackingBounds D4Packing.Radial D4Packing.CasePairs.RadInt
open D4Packing.Reduction
open scoped Matrix

theorem q_pos : 0 < D.q := by norm_num [D]

theorem kmax_le : D.kmax ≤ 12 := by norm_num [D]

theorem hOf_eq (r : Fin 2) (ξ : ℝ) :
    (radC 21 10).hOf r ξ = ((lo6.getD r 0 : ℝ) + w6.getD r 0 * ξ) / 1000000 := by
  fin_cases r <;> simp [RadClasses.hOf, radC, f2, lo6, w6] <;> ring

theorem hOf_mem (r : Fin 2) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (radC 21 10).hOf r ξ ∧ (radC 21 10).hOf r ξ ≤ 1.286365 := by
  obtain ⟨h0, h1⟩ := hξ
  rw [hOf_eq]
  fin_cases r <;> simp [lo6, w6] <;> constructor <;> nlinarith

/-- `K₁(2h)` is `max(0, Pp_r(ξ) / Dp_r)` on the class intervals. -/
theorem K1_eq (r : Fin 2) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    K1 (2 * (radC 21 10).hOf r ξ) =
      max 0 (IPoly.ev (if r = 0 then Pp0 else Pp1) ξ / (if r = 0 then Dp0 else Dp1 : ℕ)) := by
  have hm := hOf_mem r hξ
  have e : max (2.64 - 2 * (radC 21 10).hOf r ξ) 0 = 2.64 - 2 * (radC 21 10).hOf r ξ :=
    max_eq_left (by linarith)
  simp only [K1, G, e]
  congr 1
  rw [hOf_eq]
  fin_cases r <;> simp [Pp0, Pp1, Dp0, Dp1, IPoly.ev, lo6, w6] <;> ring

theorem psd : D.cert.psd := by
  refine ⟨(psd_of_ldl q_pos _ ldl0).submatrix idx0, fun k hk => ?_⟩
  have hk' := Finset.mem_Icc.1 hk
  obtain ⟨h1, h2⟩ := hk'
  change 1 ≤ k at h1
  change k ≤ 12 at h2
  interval_cases k
  · exact (psd_of_ldl q_pos _ ldl1).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl2).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl3).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl4).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl5).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl6).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl7).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl8).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl9).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl10).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl11).submatrix idx1
  · exact (psd_of_ldl q_pos _ ldl12).submatrix idx1

theorem row0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, rowD (radC 21 10) D.cert K1 0 0 ξ ≤ 0 := by
  intro ξ hξ
  have hK := K1_eq 0 hξ
  simp only [↓reduceIte] at hK
  refine rowD_nonpos D q_pos 0 (by norm_num [Dp0]) okZ0 okP0 ?_ hK
  simp only [Axis.lo, Axis.hi]; norm_num; exact hξ

theorem row1 : ∀ i : Fin (radC 21 10).n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
    φ3121 i ≤ (radC 21 10).hOf 1 ξ → rowD (radC 21 10) D.cert K1 1 (i.val + 1) ξ ≤ 0 := by
  intro i ξ hξ hφ
  have hK := K1_eq 1 hξ
  simp only [one_ne_zero, ↓reduceIte] at hK
  have hp : (0 : ℕ) < Dp1 := by norm_num [Dp1]
  rw [hOf_eq] at hφ
  obtain ⟨h0, h1⟩ := hξ
  change Fin 10 at i
  fin_cases i <;> simp [φ3121, lo6, w6] at hφ
  · refine rowD_nonpos D q_pos 1 hp okZ1 okP1 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowD_nonpos D q_pos 2 hp okZ2 okP2 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowD_nonpos D q_pos 3 hp okZ3 okP3 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowD_nonpos D q_pos 4 hp okZ4 okP4 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowD_nonpos D q_pos 5 hp okZ5 okP5 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowD_nonpos D q_pos 6 hp okZ6 okP6 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowD_nonpos D q_pos 7 hp okZ7 okP7 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowD_nonpos D q_pos 8 hp okZ8 okP8 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowD_nonpos D q_pos 9 hp okZ9 okP9 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowD_nonpos D q_pos 10 hp okZ10 okP10 ?_ hK
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith

/-- On the class intervals, `(h² + h'² − 1)/(2hh') ≤ 7/10`. -/
theorem kappa_le {h h' : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 1.286365) (k1 : 1 ≤ h') (k2 : h' ≤ 1.286365) :
    h ^ 2 + h' ^ 2 - 1 ≤ 7 / 10 * (2 * h * h') := by
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 k2), mul_nonneg (sub_nonneg.2 h1)
    (sub_nonneg.2 k1), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 k1), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 k1),
    mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 h1)]

theorem pair : ∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 →
    -1 ≤ x → x ≤ kappaH ((radC 21 10).hOf r ξ) ((radC 21 10).hOf l ξ') →
      rowP D.cert r l ξ ξ' x ≤ 0 := by
  intro r l ξ ξ' x hξ hξ' hx1 hx2
  obtain ⟨a1, a2⟩ := hOf_mem r hξ
  obtain ⟨b1, b2⟩ := hOf_mem l hξ'
  have hpos : 0 < 2 * (radC 21 10).hOf r ξ * (radC 21 10).hOf l ξ' := by
    have := mul_pos (by linarith : (0 : ℝ) < (radC 21 10).hOf r ξ)
      (by linarith : (0 : ℝ) < (radC 21 10).hOf l ξ')
    linarith
  have hx2' : 2 * (radC 21 10).hOf r ξ * (radC 21 10).hOf l ξ' * x ≤
      (radC 21 10).hOf r ξ ^ 2 + (radC 21 10).hOf l ξ' ^ 2 - 1 := by
    unfold kappaH at hx2; rw [le_div_iff₀ hpos] at hx2; linarith
  have hG : 0 ≤ Terms.ev (sepT lo6 w6 r l) ![ξ, ξ', x] := by
    rw [ev_sepT, ← hOf_eq, ← hOf_eq]
    linarith
  have hx7 : x ≤ 7 / 10 := by
    have := kappa_le a1 a2 b1 b2
    by_contra hc
    have hc := not_le.1 hc
    nlinarith
  have hS : ξ ∈ Set.Icc axS.lo axS.hi := by
    simp only [Axis.lo, Axis.hi, axS]; norm_num; exact hξ
  have hS' : ξ' ∈ Set.Icc axS.lo axS.hi := by
    simp only [Axis.lo, Axis.hi, axS]; norm_num; exact hξ'
  have hX : x ∈ Set.Icc axX.lo axX.hi := by
    simp only [Axis.lo, Axis.hi, axX]; norm_num; exact ⟨hx1, hx7⟩
  fin_cases r <;> fin_cases l
  · exact rowP_nonpos (r := 0) (l := 0) D kmax_le q_pos accepts0 hS hS' hX hG
  · exact rowP_nonpos (r := 0) (l := 1) D kmax_le q_pos accepts1 hS hS' hX hG
  · exact rowP_nonpos (r := 1) (l := 0) D kmax_le q_pos accepts2 hS hS' hX hG
  · exact rowP_nonpos (r := 1) (l := 1) D kmax_le q_pos accepts3 hS hS' hX hG

theorem eV_M0 : eV 2 ⬝ᵥ (D.cert.M0 *ᵥ eV 2) = D.cert.M0 none none := by
  simp [dotProduct, Matrix.mulVec, eV]

theorem sum_rank (f : ℕ → ℝ) :
    ∑ a : (radC 21 10).Pt, f (rank a) = 21 * f 0 + ∑ i : Fin 10, f (i.val + 1) := by
  change ∑ a : Fin 21 ⊕ Fin 10, f (rank (C := radC 21 10) a) = _
  simp [Fintype.sum_sum_type, rank]

theorem bound : eV 2 ⬝ᵥ (D.cert.M0 *ᵥ eV 2) + ∑ a : (radC 21 10).Pt, D.cert.bstar (rank a)
      + 2 * ((((radC 21 10).n0.choose 2 : ℕ) : ℝ) * D.cert.eps00 +
          (((radC 21 10).n0 : ℝ) * (radC 21 10).n1) * D.cert.eps01
        + (((radC 21 10).n1.choose 2 : ℕ) : ℝ) * D.cert.eps11) < 23.9999 := by
  rw [eV_M0, sum_rank]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [RadData.cert, radC, idx0, Matrix.submatrix_apply, Matrix.of_apply, D, gm, Nat.choose]
  norm_num

/-- **Proposition E.4's certificate for `(31,21)`.** -/
theorem radCert3121 : RadCert3121 :=
  ⟨D.cert, rfl, psd, row0, row1, pair, bound⟩

end D4Packing.CasePairs.Radial3121
