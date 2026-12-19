/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.RadialTerms
public import MathlibExt.Analysis.Numerical.LDLChecker
public import MathlibExt.Analysis.Numerical.SOSCertificate
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp

/-!
# Radial certificates from integer data: one-variable tests and semidefiniteness

Tools for the checks of a radial certificate `radialOfInt q mats` that are not pair tests.

* `oneOK Q a`: an integer polynomial `Q` is nonnegative on an axis's interval, because the
  Bernstein coefficients of its pullback to `[0, 1]` are (`oneOK_spec`).
* `diag T`: the one-variable polynomial `h ↦ T(h, h, 1)` of a sum of products (`ev_diag`), and
  `linT mats`: `h ↦ q · bᵗ v(h² - 1) · h⁸` (`ev_linT`). `onePoly` combines them into the integer
  polynomial of a one-point test, and `one_point_of` reads such a test back as an inequality on
  `2 μ bᵗ v(a) + 𝒦(a, a, 1)`.
* `psd_of_ldl` and `psd_M0_of_ldl`: semidefiniteness of `A_n` and of `M₀` from exact rational
  `LDLᵀ` certificates (`SOSCertificate.LDL.checkLDL`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction

open Real Finset PackedBernstein

/-! ### One-variable tests -/

/-- The kernel's test that `0 ≤ Q` on the interval of the axis `a`: the pullback of `Q` to
`[0, 1]` has nonnegative Bernstein coefficients. -/
def oneOK (Q : List ℤ) (a : Axis) : Bool :=
  a.ok && decide (Q.length ≤ a.2.2 + 1) &&
    decide ((IPoly.hom a.1 a.2.1 (IPoly.pad a.2.2 Q)).length ≤ a.2.2 + 1) &&
    (IPoly.bvec a.2.2 (IPoly.hom a.1 a.2.1 (IPoly.pad a.2.2 Q))).all fun v => decide (0 ≤ v)

theorem oneOK_spec {Q : List ℤ} {a : Axis} (h : oneOK Q a = true) {x : ℝ}
    (hx : x ∈ Set.Icc a.lo a.hi) : 0 ≤ IPoly.ev Q x := by
  simp only [oneOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hl⟩, hl'⟩, hb⟩ := h
  obtain ⟨hd, hs⟩ := Axis.ok_spec ha
  obtain ⟨s, hs01, rfl⟩ := hs x hx
  have := IPoly.ev_nonneg_of_bvec hl' hb hs01
  rw [IPoly.ev_hom_pad a.1 hd.ne' hl] at this
  exact nonneg_of_mul_nonneg_right this (by positivity)

theorem IPoly.ev_one (p : List ℤ) : IPoly.ev p 1 = (p.sum : ℝ) := by
  induction p with
  | nil => simp [IPoly.ev]
  | cons a p ih => simp [IPoly.ev, ih]

theorem IPoly.ev_foldr_add {α : Type*} (f : α → List ℤ) (L : List α) (s : ℝ) :
    IPoly.ev (L.foldr (fun i acc => IPoly.add (f i) acc) []) s =
      (L.map fun i => IPoly.ev (f i) s).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.foldr_cons, IPoly.ev_add, ih, List.map_cons, List.sum_cons]

/-- `h ↦ T(h, h, 1)` as an integer polynomial. -/
def diag (T : List Term) : List ℤ :=
  T.foldr (fun t acc => IPoly.add (IPoly.smul (t.1 * t.2.2.2.sum) (IPoly.mul t.2.1 t.2.2.1)) acc) []

theorem ev_diag (T : List Term) (h : ℝ) : IPoly.ev (diag T) h = Terms.ev T ![h, h, 1] := by
  rw [diag, IPoly.ev_foldr_add, Terms.ev]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [IPoly.ev_smul, IPoly.ev_mul, Term.ev, Term.fac, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, IPoly.ev_one]
  push_cast; ring

/-- `h ↦ q · bᵗ v(h² - 1) · h⁸` as an integer polynomial. -/
def linT (mats : List (List (List ℤ))) : List ℤ :=
  (List.range ((mats.getD 0 []).length - 1)).foldr
    (fun i acc => IPoly.add (IPoly.smul (((mats.getD 0 []).getD 0 []).getD (i + 1) 0)
      (hList 4 i)) acc) []

theorem ev_linT {q : ℕ} (hq : 0 < q) (mats : List (List (List ℤ))) {h : ℝ} (hh : 0 < h) :
    IPoly.ev (linT mats) h = q * (radialOfInt q mats).bv (h ^ 2 - 1) * h ^ 8 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [linT, IPoly.ev_foldr_add, IPoly.sum_map_range, ← Fin.sum_univ_eq_sum_range]
  simp only [RadialData.bv, radialOfInt, vvec, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [IPoly.ev_smul, ev_hList]
  have : 1 + (h ^ 2 - 1) = h ^ 2 := by ring
  rw [this]
  field_simp

/-- The integer polynomial of a one-point test: `27720 q · RC · h⁸ - 2 · 27720 · Sμ · linT +
S · diag (kTerms mats)`, which is `27720 q S h⁸ (RC / S - 2 (Sμ / S) bᵗ v(a) - 𝒦(a, a, 1))` at
`a = h² - 1`. -/
def onePoly (q : ℕ) (mats : List (List (List ℤ))) (S Smu : ℤ) (RC : List ℤ) : List ℤ :=
  IPoly.add (IPoly.smul (27720 * q) (IPoly.mul RC [0, 0, 0, 0, 0, 0, 0, 0, 1]))
    (IPoly.add (IPoly.smul (-2 * 27720 * Smu) (linT mats)) (IPoly.smul S (diag (kTerms mats))))

/-- **A one-point test, read back.** -/
theorem one_point_of {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) {S Smu : ℤ} (hS : 0 < S) {RC : List ℤ} {h : ℝ}
    (hh : 0 < h) (hQ : 0 ≤ IPoly.ev (onePoly q mats S Smu RC) h) :
    2 * ((Smu : ℝ) / S) * (radialOfInt q mats).bv (h ^ 2 - 1) +
      (radialOfInt q mats).K (h ^ 2 - 1) (h ^ 2 - 1) 1 ≤ IPoly.ev RC h / S := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hk := ev_kTerms hq hp hl hh hh 1
  rw [onePoly, IPoly.ev_add, IPoly.ev_add, IPoly.ev_smul, IPoly.ev_smul, IPoly.ev_smul,
    IPoly.ev_mul, ev_linT hq mats hh, ev_diag, hk] at hQ
  set B := (radialOfInt q mats).bv (h ^ 2 - 1)
  set K := (radialOfInt q mats).K (h ^ 2 - 1) (h ^ 2 - 1) 1
  set R := IPoly.ev RC h
  have hQ' : 0 ≤ 27720 * (q : ℝ) * R * h ^ 8 - 2 * 27720 * (Smu : ℝ) * q * B * h ^ 8 -
      S * 27720 * q * K * h ^ 8 := by
    convert hQ using 1
    simp only [IPoly.ev]
    push_cast
    ring
  have h8 : 0 < 27720 * (q : ℝ) * S * h ^ 8 := by positivity
  rw [← sub_nonneg]
  have e : R / S - (2 * ((Smu : ℝ) / S) * B + K) =
      (27720 * (q : ℝ) * R * h ^ 8 - 2 * 27720 * (Smu : ℝ) * q * B * h ^ 8 -
        S * 27720 * q * K * h ^ 8) / (27720 * (q : ℝ) * S * h ^ 8) := by
    field_simp
    ring
  rw [e]
  exact div_nonneg hQ' h8.le

/-! ### Semidefiniteness from `LDLᵀ` certificates -/

theorem psd_of_ldl {m q : ℕ} (hq : 0 < q) (Z : Matrix (Fin m) (Fin m) ℤ)
    {L : Matrix (Fin m) (Fin m) ℚ} {d : Fin m → ℚ}
    (h : SOSCertificate.LDL.checkLDL (Z.map (Int.cast : ℤ → ℚ)) L d = true) :
    (Matrix.of fun i j => (Z i j : ℝ) / q).PosSemidef := by
  have := (SOSCertificate.posSemidef_map_ratCast (SOSCertificate.LDL.checkLDL_sound h)).smul
    (a := (q : ℝ)⁻¹) (by positivity)
  convert this using 1
  ext i j
  simp [div_eq_inv_mul]

/-- `M₀ = [[c, bᵗ], [b, A₀]]` of integer data, as a submatrix of its integer block matrix. -/
theorem M0_radialOfInt (q : ℕ) (mats : List (List (List ℤ)))
    (hsym : ∀ i : Fin ((mats.getD 0 []).length - 1),
      ((mats.getD 0 []).getD (i + 1) []).getD 0 0 = ((mats.getD 0 []).getD 0 []).getD (i + 1) 0) :
    M0 (radialOfInt q mats).c (radialOfInt q mats).b ((radialOfInt q mats).A 0) =
      (Matrix.of fun i j : Fin ((mats.getD 0 []).length - 1 + 1) =>
        ((((mats.getD 0 []).getD i []).getD j 0 : ℤ) : ℝ) / q).submatrix
        (Sum.elim (fun _ => 0) Fin.succ) (Sum.elim (fun _ => 0) Fin.succ) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · exact congrArg (fun z : ℤ => (z : ℝ) / q) (hsym i).symm
  · rfl

end D4Packing.Reduction
