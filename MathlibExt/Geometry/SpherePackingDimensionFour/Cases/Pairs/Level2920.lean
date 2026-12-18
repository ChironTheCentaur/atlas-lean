/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.FromCertificates
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Level2920Pair0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Level2920Pair1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Level2920Pair2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Level2920Pair3
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Proposition E.5 for the pair (29,20): the certificate, proved

`levelCert2920 : LevelCert2920` (the field `a.cases.level` of Jaswal's `CertificateChecks`) for the
certificate `D.cert` (`m = 2`) of the deposit file `certificates/pairs/29-20/level.json`, with
`Ω_r = Om_r / q` from the file's `transfer`:

* semidefiniteness of `M₀` and `M_1, …, M_11` from the `LDLᵀ` certificates;
* the one-point rows `R°_r` from the kernel tests `okL_i`;
* the pair rows `R°_rl` from the kernel tests `acceptsN`, with
  `x ≤ (h² + h'² − 1)/(2hh') ≤ 7/10` on the class intervals;
* the left side of (E.3) below `24`, by computation.

The integer polynomials `Gp_r`, `Lp_r` and the integer `Tn` of the tests are identified with
`q Den Γ(2h)`, `Den (Γ(2h̲_r) − Γ(2h))` and `Den T_Γ` by `ring`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Level2920

open Real Finset PackedBernstein D4Packing.PackingBounds D4Packing.Radial D4Packing.CasePairs.RadInt
open D4Packing.Reduction
open scoped Matrix

theorem q_pos : 0 < D.q := by norm_num [D]

theorem kmax_le : D.kmax ≤ 12 := by norm_num [D]

theorem DEN_pos : 0 < DEN := by norm_num [DEN]

/-- `Ω_r = Om_r / q`. -/
noncomputable def Ωl (r : Fin 2) (ξ : ℝ) : ℝ := IPoly.ev (if r = 0 then Om0 else Om1) ξ / D.q

theorem hOm0 (s : ℝ) : IPoly.ev Om0 s = D.q * Ωl 0 s := by
  have : (D.q : ℝ) ≠ 0 := by exact_mod_cast q_pos.ne'
  simp only [Ωl, ↓reduceIte]; field_simp

theorem hOm1 (s : ℝ) : IPoly.ev Om1 s = D.q * Ωl 1 s := by
  have : (D.q : ℝ) ≠ 0 := by exact_mod_cast q_pos.ne'
  simp only [Ωl, one_ne_zero, ↓reduceIte]; field_simp

theorem hGp0 (s : ℝ) : IPoly.ev Gp0 s = D.q * DEN * Γ2920 (2 * (radC 20 9).hOf 0 s) := by
  simp only [Gp0, IPoly.ev_cons, IPoly.ev_nil, Γ2920, P, RadClasses.hOf, radC, f2, D, DEN,
    ↓reduceIte]
  push_cast; ring

theorem hGp1 (s : ℝ) : IPoly.ev Gp1 s = D.q * DEN * Γ2920 (2 * (radC 20 9).hOf 1 s) := by
  simp only [Gp1, IPoly.ev_cons, IPoly.ev_nil, Γ2920, P, RadClasses.hOf, radC, f2, D, DEN,
    one_ne_zero, ↓reduceIte]
  push_cast; ring

theorem hLp0 (s : ℝ) : IPoly.ev Lp0 s = DEN * LG (radC 20 9) Γ2920 0 s := by
  simp only [Lp0, IPoly.ev_cons, IPoly.ev_nil, LG, Γ2920, P, RadClasses.hOf, radC, f2, DEN,
    ↓reduceIte]
  push_cast; ring

theorem hLp1 (s : ℝ) : IPoly.ev Lp1 s = DEN * LG (radC 20 9) Γ2920 1 s := by
  simp only [Lp1, IPoly.ev_cons, IPoly.ev_nil, LG, Γ2920, P, RadClasses.hOf, radC, f2, DEN,
    one_ne_zero, ↓reduceIte]
  push_cast; ring

theorem hT : (Tn : ℝ) = DEN * TG (radC 20 9) Γ2920 := by
  simp only [Tn, TG, Fin.sum_univ_two, RadClasses.n, Γ2920, P, radC, f2, DEN, one_ne_zero,
    ↓reduceIte]
  push_cast; ring

theorem hOf_eq (r : Fin 2) (ξ : ℝ) :
    (radC 20 9).hOf r ξ = ((lo6.getD r 0 : ℝ) + w6.getD r 0 * ξ) / 1000000 := by
  fin_cases r <;> simp [RadClasses.hOf, radC, f2, lo6, w6] <;> ring

theorem hOf_mem (r : Fin 2) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (radC 20 9).hOf r ξ ∧ (radC 20 9).hOf r ξ ≤ 1.286365 := by
  obtain ⟨h0, h1⟩ := hξ
  rw [hOf_eq]
  fin_cases r <;> simp [lo6, w6] <;> constructor <;> nlinarith

theorem psd : D.cert.psd := by
  refine ⟨(psd_of_ldl q_pos _ ldl0).submatrix idx0, fun k hk => ?_⟩
  have hk' := Finset.mem_Icc.1 hk
  obtain ⟨h1, h2⟩ := hk'
  change 1 ≤ k at h1
  change k ≤ 11 at h2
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

theorem row0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, rowDo (radC 20 9) D.cert Γ2920 Ωl 0 0 ξ ≤ 0 := by
  intro ξ hξ
  refine rowDo_nonpos D q_pos 0 DEN_pos okL0 ?_ (hGp0 ξ) (hLp0 ξ) (hOm0 ξ) hT
  simp only [Axis.lo, Axis.hi]; norm_num; exact hξ

theorem row1 : ∀ i : Fin (radC 20 9).n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
    φ2920 i ≤ (radC 20 9).hOf 1 ξ → rowDo (radC 20 9) D.cert Γ2920 Ωl 1 (i.val + 1) ξ ≤ 0 := by
  intro i ξ hξ hφ
  rw [hOf_eq] at hφ
  obtain ⟨h0, h1⟩ := hξ
  change Fin 9 at i
  fin_cases i <;> simp [φ2920, lo6, w6] at hφ
  · refine rowDo_nonpos D q_pos 1 DEN_pos okL1 ?_ (hGp1 ξ) (hLp1 ξ) (hOm1 ξ) hT
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowDo_nonpos D q_pos 2 DEN_pos okL2 ?_ (hGp1 ξ) (hLp1 ξ) (hOm1 ξ) hT
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowDo_nonpos D q_pos 3 DEN_pos okL3 ?_ (hGp1 ξ) (hLp1 ξ) (hOm1 ξ) hT
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowDo_nonpos D q_pos 4 DEN_pos okL4 ?_ (hGp1 ξ) (hLp1 ξ) (hOm1 ξ) hT
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowDo_nonpos D q_pos 5 DEN_pos okL5 ?_ (hGp1 ξ) (hLp1 ξ) (hOm1 ξ) hT
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowDo_nonpos D q_pos 6 DEN_pos okL6 ?_ (hGp1 ξ) (hLp1 ξ) (hOm1 ξ) hT
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowDo_nonpos D q_pos 7 DEN_pos okL7 ?_ (hGp1 ξ) (hLp1 ξ) (hOm1 ξ) hT
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowDo_nonpos D q_pos 8 DEN_pos okL8 ?_ (hGp1 ξ) (hLp1 ξ) (hOm1 ξ) hT
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith
  · refine rowDo_nonpos D q_pos 9 DEN_pos okL9 ?_ (hGp1 ξ) (hLp1 ξ) (hOm1 ξ) hT
    simp only [Axis.lo, Axis.hi]; norm_num; constructor <;> linarith

/-- On the class intervals, `(h² + h'² − 1)/(2hh') ≤ 7/10`. -/
theorem kappa_le {h h' : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 1.286365) (k1 : 1 ≤ h')
    (k2 : h' ≤ 1.286365) : h ^ 2 + h' ^ 2 - 1 ≤ 7 / 10 * (2 * h * h') := by
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 k2), mul_nonneg (sub_nonneg.2 h1)
    (sub_nonneg.2 k1), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 k1), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 k1),
    mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 h1)]

theorem pair : ∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 →
    -1 ≤ x → x ≤ kappaH ((radC 20 9).hOf r ξ) ((radC 20 9).hOf l ξ') →
      rowPo (radC 20 9) D.cert Γ2920 Ωl r l ξ ξ' x ≤ 0 := by
  intro r l ξ ξ' x hξ hξ' hx1 hx2
  obtain ⟨a1, a2⟩ := hOf_mem r hξ
  obtain ⟨b1, b2⟩ := hOf_mem l hξ'
  have hpos : 0 < 2 * (radC 20 9).hOf r ξ * (radC 20 9).hOf l ξ' := by
    have := mul_pos (by linarith : (0 : ℝ) < (radC 20 9).hOf r ξ)
      (by linarith : (0 : ℝ) < (radC 20 9).hOf l ξ')
    linarith
  have hx2' : 2 * (radC 20 9).hOf r ξ * (radC 20 9).hOf l ξ' * x ≤
      (radC 20 9).hOf r ξ ^ 2 + (radC 20 9).hOf l ξ' ^ 2 - 1 := by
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
  · exact rowPo_nonpos (r := 0) (l := 0) D kmax_le q_pos DEN_pos hOm0 hOm0 hLp0 hLp0
      accepts0 hS hS' hX hG
  · exact rowPo_nonpos (r := 0) (l := 1) D kmax_le q_pos DEN_pos hOm0 hOm1 hLp0 hLp1
      accepts1 hS hS' hX hG
  · exact rowPo_nonpos (r := 1) (l := 0) D kmax_le q_pos DEN_pos hOm1 hOm0 hLp1 hLp0
      accepts2 hS hS' hX hG
  · exact rowPo_nonpos (r := 1) (l := 1) D kmax_le q_pos DEN_pos hOm1 hOm1 hLp1 hLp1
      accepts3 hS hS' hX hG

theorem eV_M0 : eV 2 ⬝ᵥ (D.cert.M0 *ᵥ eV 2) = D.cert.M0 none none := by
  simp [dotProduct, Matrix.mulVec, eV]

theorem bound : eV 2 ⬝ᵥ (D.cert.M0 *ᵥ eV 2) + ((radC 20 9).n0 : ℝ) * D.cert.bstar 0
      + ∑ i ∈ Icc 1 (radC 20 9).n1, D.cert.bstar i
      + 2 * ((((radC 20 9).n0.choose 2 : ℕ) : ℝ) * D.cert.eps00 +
          (((radC 20 9).n0 : ℝ) * (radC 20 9).n1) * D.cert.eps01
        + (((radC 20 9).n1.choose 2 : ℕ) : ℝ) * D.cert.eps11) < 24 := by
  rw [eV_M0, show (radC 20 9).n1 = 9 from rfl, show (radC 20 9).n0 = 20 from rfl,
    ← sum_range_succ_eq_Icc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp [RadData.cert, idx0, Matrix.submatrix_apply, Matrix.of_apply, D, gm, Nat.choose]
  norm_num

/-- **Proposition E.5's certificate for `(29,20)`.** -/
theorem levelCert2920 : LevelCert2920 :=
  ⟨2, D.cert, Ωl, psd, row0, row1, pair, bound⟩

end D4Packing.CasePairs.Level2920
