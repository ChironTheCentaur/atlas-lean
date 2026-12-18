/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.PolyCheck

/-!
# Reference file polynomials for the allowed weights

For each family `k ∈ {1, 3, 4}` a list `refS1`, `refS3`, `refS4` of file polynomials, built with
the checked operations of `PolyCheck`, whose values are exactly the allowed weights:
`refS3.map pevP3 = allowed3` and so on. Then `weightOK1`, `weightOK3`, `weightOK4` reduce
`WeightOK` of a weight `w` to `normS w = normS (scaleS c (refS k)[i])` with `c ≥ 0`, which
`decide +kernel` checks.

`unpackS nv l` reads a file polynomial from a flat list of naturals (zigzag numerator,
denominator, base-8 exponent code per term); the weight tables use it.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files

open MvPolynomial SA Matrix

/-! ### Packed file polynomials -/

/-- The integer with zigzag code `z` (`0, -1, 1, -2, …` ↦ `0, 1, 2, 3, …`). -/
def unzigQ (z : ℕ) : ℤ := if z % 2 = 0 then ((z / 2 : ℕ) : ℤ) else -(((z + 1) / 2 : ℕ) : ℤ)

/-- The exponent list with base-8 code `code`, `nv` digits, most significant first. -/
def expDigits (nv code : ℕ) : List ℕ := (List.range nv).map fun i => code / 8 ^ (nv - 1 - i) % 8

/-- The file polynomial packed as `[z₁, d₁, e₁, z₂, d₂, e₂, …]`: term `unzigQ zᵢ / dᵢ` times the
monomial of exponent code `eᵢ`. -/
def unpackS (nv : ℕ) : List ℕ → SPoly
  | z :: d :: e :: r => ((unzigQ z : ℚ) / d, expDigits nv e) :: unpackS nv r
  | _ => []

/-! ### Reference polynomials -/

/-- The exponent list `k·eᵢ` in `nv` variables. -/
def unitE (nv i k : ℕ) : List ℕ := (List.range nv).map fun j => if j = i then k else 0

/-- The edge factor `(xᵢ + 1)(a − xᵢ) = a + (a − 1) xᵢ − xᵢ²`, `a = 1003/2000`. -/
def edgeS (nv i : ℕ) : SPoly :=
  [(1003 / 2000, List.replicate nv 0), (1003 / 2000 - 1, unitE nv i 1), (-1, unitE nv i 2)]

/-- `det [[1,a,b],[a,1,c],[b,c,1]] = 1 − a² − b² − c² + 2abc` in the variables `i, j, k`. -/
def tri3S (nv i j k : ℕ) : SPoly :=
  [(1, List.replicate nv 0), (-1, unitE nv i 2), (-1, unitE nv j 2), (-1, unitE nv k 2),
    (2, List.zipWith (· + ·) (unitE nv i 1) (List.zipWith (· + ·) (unitE nv j 1) (unitE nv k 1)))]

/-- The determinant of `T4P` (expanded). -/
def det4S : SPoly :=
  [(1, [2, 0, 0, 0, 0, 2]), (-1, [2, 0, 0, 0, 0, 0]), (2, [1, 1, 0, 1, 0, 0]),
    (-2, [1, 1, 0, 0, 1, 1]), (-2, [1, 0, 1, 1, 0, 1]), (2, [1, 0, 1, 0, 1, 0]),
    (1, [0, 2, 0, 0, 2, 0]), (-1, [0, 2, 0, 0, 0, 0]), (-2, [0, 1, 1, 1, 1, 0]),
    (2, [0, 1, 1, 0, 0, 1]), (1, [0, 0, 2, 2, 0, 0]), (-1, [0, 0, 2, 0, 0, 0]),
    (-1, [0, 0, 0, 2, 0, 0]), (2, [0, 0, 0, 1, 1, 1]), (-1, [0, 0, 0, 0, 2, 0]),
    (-1, [0, 0, 0, 0, 0, 2]), (1, [0, 0, 0, 0, 0, 0])]

/-- The edge factors in three variables. -/
def edges3 : List SPoly := [edgeS 3 0, edgeS 3 1, edgeS 3 2]

/-- The edge factors in six variables. -/
def edges6 : List SPoly := [edgeS 6 0, edgeS 6 1, edgeS 6 2, edgeS 6 3, edgeS 6 4, edgeS 6 5]

/-- The four `3 × 3` principal minors of `T4P`. -/
def minors4S : List SPoly := [tri3S 6 0 1 3, tri3S 6 0 2 4, tri3S 6 1 2 5, tri3S 6 3 4 5]

/-- The references of family 1. -/
def refS1 : List SPoly := [oneS 1]

/-- The references of family 3, in the order of `allowed3`. -/
def refS3 : List SPoly :=
  [oneS 3, tri3S 3 0 1 2] ++ (List.range 3).map fun c => esymmS 3 edges3 (c + 1)

/-- The references of family 4, in the order of `allowed4`. -/
def refS4 : List SPoly :=
  [oneS 6, det4S] ++ (List.range 6).map (fun c => esymmS 6 edges6 (c + 1)) ++
    (List.range 4).map (fun c => esymmS 6 minors4S (c + 1))

/-! ### Their values -/

/-- The variables of family 3. -/
noncomputable abbrev xs3 : List (MvPolynomial (Fin 3) ℚ) := [X 0, X 1, X 2]
/-- The variables of family 4. -/
noncomputable abbrev xs4 : List (MvPolynomial (Fin 6) ℚ) := [X 0, X 1, X 2, X 3, X 4, X 5]

lemma ofRat_eq {σ : Type} (q : ℚ) : (ofRat q : MvPolynomial σ ℚ) = C q := rfl

lemma pev_edges3 : edges3.map (pev · xs3) = [edgeF 0, edgeF 1, edgeF 2] := by
  simp only [edges3, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [edgeS, edgeF, unitE, pev_eq_sum, monoP, spow_eq, ofRat_eq, List.range_succ] <;> ring

lemma pev_edges6 : edges6.map (pev · xs4) =
    [edgeF 0, edgeF 1, edgeF 2, edgeF 3, edgeF 4, edgeF 5] := by
  simp only [edges6, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [edgeS, edgeF, unitE, pev_eq_sum, monoP, spow_eq, ofRat_eq, List.range_succ] <;> ring

lemma pev_minors4 : minors4S.map (pev · xs4) = minors4 := by
  simp only [minors4S, minors4, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [tri3S, tri3, unitE, pev_eq_sum, monoP, spow_eq, ofRat_eq, List.range_succ,
      Matrix.det_fin_three, map_ofNat] <;> ring

lemma pev_tri3S : pev (tri3S 3 0 1 2) xs3 = T3P.det := by
  simp only [T3P]
  simp [tri3S, tri3, unitE, pev_eq_sum, monoP, spow_eq, ofRat_eq, List.range_succ,
    Matrix.det_fin_three, map_ofNat]
  ring

lemma pev_det4S : pev det4S xs4 = T4P.det := by
  simp [det4S, T4P, pev_eq_sum, monoP, spow_eq, ofRat_eq, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove, map_ofNat]
  ring

lemma WF_edges3 : ∀ p ∈ edges3, WF xs3.length p := by simp only [WF]; decide
lemma WF_edges6 : ∀ p ∈ edges6, WF xs4.length p := by simp only [WF]; decide
lemma WF_minors4 : ∀ p ∈ minors4S, WF xs4.length p := by simp only [WF]; decide

lemma pev_oneS1 : pev (oneS 1) [(X 0 : MvPolynomial (Fin 1) ℚ)] = 1 := pev_oneS _
lemma pev_oneS3 : pev (oneS 3) xs3 = 1 := pev_oneS _
lemma pev_oneS6 : pev (oneS 6) xs4 = 1 := pev_oneS _
lemma pev_esymm3 (k : ℕ) :
    pev (esymmS 3 edges3 k) xs3 = Multiset.esymm
      (↑([edgeF 0, edgeF 1, edgeF 2] : List (MvPolynomial (Fin 3) ℚ))) k := by
  rw [← pev_edges3]; exact pev_esymmS xs3 _ _ WF_edges3
lemma pev_esymmEdges6 (k : ℕ) : pev (esymmS 6 edges6 k) xs4 =
    Multiset.esymm (↑([edgeF 0, edgeF 1, edgeF 2, edgeF 3, edgeF 4, edgeF 5] :
      List (MvPolynomial (Fin 6) ℚ))) k := by
  rw [← pev_edges6]; exact pev_esymmS xs4 _ _ WF_edges6
lemma pev_esymmMinors (k : ℕ) :
    pev (esymmS 6 minors4S k) xs4 = Multiset.esymm (↑minors4) k := by
  rw [← pev_minors4]; exact pev_esymmS xs4 _ _ WF_minors4

theorem map_refS1 : refS1.map (pev · [(X 0 : MvPolynomial (Fin 1) ℚ)]) = allowed1 := by
  simp only [refS1, allowed1, List.map_cons, List.map_nil, pev_oneS1]

theorem map_refS3 : refS3.map (pev · xs3) = allowed3 := by
  simp only [refS3, allowed3, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, pev_oneS3, pev_tri3S, pev_esymm3]

theorem map_refS4 : refS4.map (pev · xs4) = allowed4 := by
  simp only [refS4, allowed4, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, pev_oneS6, pev_det4S, pev_esymmEdges6, pev_esymmMinors]

/-! ### The weight checks -/

/-- `WeightOK` of a family-1 weight from one normal-form identity. -/
theorem weightOK1 {w : SPoly} (i : ℕ) (hi : i < refS1.length) (c : ℚ) (hc : 0 ≤ c)
    (hn : normS w = normS (scaleS c refS1[i])) : WeightOK allowed1 (pevP1 w) := by
  have hm : pev refS1[i] [(X 0 : MvPolynomial (Fin 1) ℚ)] ∈ allowed1 := by
    rw [← map_refS1]; exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
  exact weightOK_of_normS hc rfl hm hn

/-- `WeightOK` of a family-3 weight from one normal-form identity. -/
theorem weightOK3 {w : SPoly} (i : ℕ) (hi : i < refS3.length) (c : ℚ) (hc : 0 ≤ c)
    (hn : normS w = normS (scaleS c refS3[i])) : WeightOK allowed3 (pevP3 w) := by
  have hm : pev refS3[i] xs3 ∈ allowed3 := by
    rw [← map_refS3]; exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
  exact weightOK_of_normS hc rfl hm hn

/-- `WeightOK` of a family-4 weight from one normal-form identity. -/
theorem weightOK4 {w : SPoly} (i : ℕ) (hi : i < refS4.length) (c : ℚ) (hc : 0 ≤ c)
    (hn : normS w = normS (scaleS c refS4[i])) : WeightOK allowed4 (pevP4 w) := by
  have hm : pev refS4[i] xs4 ∈ allowed4 := by
    rw [← map_refS4]; exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
  exact weightOK_of_normS hc rfl hm hn

end MathlibExt.Geometry.JaswalSlices
