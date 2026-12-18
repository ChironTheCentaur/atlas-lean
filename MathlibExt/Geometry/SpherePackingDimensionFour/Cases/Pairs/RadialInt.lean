/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Level
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.RadialChecks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Radial certificates of Section E.5 from integer data

The certificates of Propositions E.4 and E.5 of Jaswal's deposit
(`certificates/pairs/31-21/radial.json`, `certificates/pairs/29-20/level.json`) are integer matrices
`M₀` (order `1 + 2m`) and `M_1, …, M_kmax` (order `2m + 2`), integer coefficient lists of the
functions `f_rl`, the numbers `β*_i` and `ε_τ`, all over one scale `q`, with `m = 2`.
`RadInt.cert D` is the `RadCert 2` they stand for.

For the kernel tests of the rows:

* `pairT D r l`: `-360360 q · R_rl(ξ, ξ', x)` as a sum of products of one-variable integer
  polynomials in `(ξ, ξ', x)` (`ev_pairT`; `360360 = lcm(1, …, 13)`, so `kmax ≤ 12`);
* `sepT lo w r l`: `10¹² (h² + h'² − 1 − 2hh'x)` with `10⁶ h = lo_r + w_r ξ` (`ev_sepT`), the side
  condition under which the pair row is tested;
* `oneE D n0 n1 r`: `q (R_r(ξ) + β*_i)` with `K₁` replaced by `0`, an integer polynomial in `ξ`
  (`ev_oneE`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.RadInt

open Real Finset Matrix PackedBernstein D4Packing.Radial D4Packing.PackingBounds

/-- The data of a radial certificate with `m = 2`, all over the scale `q`. -/
structure RadData where
  /-- the scale -/
  q : ℕ
  /-- the number of matrices `M_k` -/
  kmax : ℕ
  /-- `q M₀`, of order `5` -/
  M0 : List (List ℤ)
  /-- `q M_1, …, q M_kmax`, of order `6` -/
  Ms : List (List (List ℤ))
  /-- `q f_rl` at index `2r + l`, as power coefficient lists in `ξ` -/
  fee : List (List ℤ)
  /-- `q β*_i` -/
  beta : List ℤ
  /-- `q ε_00`, `q ε_01`, `q ε_11` -/
  eps : List ℤ

/-- Entry `(i, j)` of a list matrix. -/
def gm (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

/-- The index of `β ∈ ℝ^{1+2m}` in the deposit's order: `0`, then block `r` at `1 + 2r + j`. -/
def idx0 : I0 2 → Fin 5
  | none => 0
  | some (r, j) => ⟨1 + 2 * r.val + j.val, by omega⟩

/-- The index of `α̃ ∈ ℝ^{2m+2}` in the deposit's order: block `r` at `3r + j`. -/
def idx1 : I1 2 → Fin 6
  | (r, j) => ⟨3 * r.val + j.val, by omega⟩

/-- The index of `ε_rl` in `eps`. -/
def epsIdx (r l : ℕ) : ℕ := if r = 0 ∧ l = 0 then 0 else if r = 1 ∧ l = 1 then 2 else 1

/-- The radial certificate of the integer data. -/
noncomputable def RadData.cert (D : RadData) : RadCert 2 where
  kmax := D.kmax
  M0 := (Matrix.of fun i j : Fin 5 => (gm D.M0 i j : ℝ) / D.q).submatrix idx0 idx0
  M := fun k => (Matrix.of fun i j : Fin 6 => (gm (D.Ms.getD (k - 1) []) i j : ℝ) / D.q).submatrix
    idx1 idx1
  f := fun r l ξ => IPoly.ev (D.fee.getD (2 * r.val + l.val) []) ξ / D.q
  bstar := fun i => (D.beta.getD i 0 : ℝ) / D.q
  eps00 := (D.eps.getD 0 0 : ℝ) / D.q
  eps01 := (D.eps.getD 1 0 : ℝ) / D.q
  eps11 := (D.eps.getD 2 0 : ℝ) / D.q

/-! ### Polynomials -/

/-- `(X − r)^k` as an integer coefficient list. -/
def shp (r k : ℕ) : List ℤ := IPoly.pow [-(r : ℤ), 1] k

theorem ev_shp (r k : ℕ) (s : ℝ) : IPoly.ev (shp r k) s = (s - r) ^ k := by
  simp only [shp, IPoly.ev_pow, IPoly.ev_cons, IPoly.ev_nil]
  push_cast; ring_nf

/-- The Chebyshev polynomial `U_n` as an integer coefficient list (as `Reduction.Ulist`). -/
theorem ev_Ulist (t : ℝ) : ∀ n, IPoly.ev (D4Packing.Reduction.Ulist n) t = D4Packing.TwoClass.Uk n t
  | 0 => by simp [D4Packing.Reduction.Ulist, D4Packing.TwoClass.Uk]
  | 1 => by simp [D4Packing.Reduction.Ulist, D4Packing.TwoClass.Uk]; ring
  | n + 2 => by
    rw [D4Packing.Reduction.Ulist, D4Packing.TwoClass.Uk, IPoly.ev_add, IPoly.ev_mul, IPoly.ev_smul,
      ev_Ulist t (n + 1), ev_Ulist t n]
    simp; ring

theorem cast_lcm_div {k : ℕ} (hk : k ≤ 11) :
    (((360360 / (k + 2) : ℕ) : ℤ) : ℝ) = 360360 / (k + 2) := by
  have hd : (k + 2) ∣ 360360 := by interval_cases k <;> norm_num
  have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Int.cast_natCast, Nat.cast_div hd hne]
  push_cast; ring

/-! ### The pair row -/

/-- The terms of `-360360 q · (Z_{k+1}(x) α̃ᵗ M_{k+1} α̃')`. -/
def blockT (D : RadData) (r l k : ℕ) : List Term :=
  (List.range 3).flatMap fun a => (List.range 3).map fun b =>
    (-(gm (D.Ms.getD k []) (3 * r + a) (3 * l + b)) * ((360360 / (k + 2) : ℕ) : ℤ), shp r a,
      shp l b, D4Packing.Reduction.Ulist (k + 1))

/-- The terms of `-360360 q · βᵗ M₀ β'`. -/
def m0T (D : RadData) (r l : ℕ) : List Term :=
  (List.range 2).flatMap fun a => (List.range 2).map fun b =>
    (-360360 * gm D.M0 (1 + 2 * r + a) (1 + 2 * l + b), shp r (a + 1), shp l (b + 1), [1])

/-- The terms of `-360360 q · R_rl(ξ, ξ', x)`. -/
def pairT (D : RadData) (r l : ℕ) : List Term :=
  (List.range D.kmax).flatMap (blockT D r l) ++ m0T D r l ++
    [(360360, D.fee.getD (2 * r + l) [], [1], [1]), (360360, [1], D.fee.getD (2 * l + r) [], [1]),
      (360360 * D.eps.getD (epsIdx r l) 0, [1], [1], [1])]

theorem Terms.ev_append (T T' : List Term) (z : Fin 3 → ℝ) :
    Terms.ev (T ++ T') z = Terms.ev T z + Terms.ev T' z := by
  simp [Terms.ev, List.map_append, List.sum_append]

theorem Terms.ev_cons (t : Term) (T : List Term) (z : Fin 3 → ℝ) :
    Terms.ev (t :: T) z = t.ev z + Terms.ev T z := by
  simp [Terms.ev]

theorem Terms.ev_nil (z : Fin 3 → ℝ) : Terms.ev [] z = 0 := by simp [Terms.ev]

theorem Term.ev_mk (c : ℤ) (u v w : List ℤ) (z : Fin 3 → ℝ) :
    Term.ev (c, u, v, w) z = c * (IPoly.ev u (z 0) * IPoly.ev v (z 1) * IPoly.ev w (z 2)) := by
  simp [Term.ev, Term.fac, Fin.prod_univ_three]

theorem range_two : List.range 2 = [0, 1] := rfl

theorem range_three : List.range 3 = [0, 1, 2] := rfl

variable (D : RadData)

/-- One block of the pair row, for `r, l ∈ {0, 1}`. -/
theorem ev_blockT {r l : Fin 2} {k : ℕ} (hk : k ≤ 11) (hq : 0 < D.q) (ξ ξ' x : ℝ) :
    Terms.ev (blockT D r l k) ![ξ, ξ', x] = -(360360 * D.q) *
      (Zk (k + 1) x * (alphaV 2 r ξ ⬝ᵥ ((D.cert.M (k + 1)) *ᵥ alphaV 2 l ξ'))) := by
  have hqR : (D.q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : ((k : ℝ) + 1 + 1) = k + 2 := by ring
  simp only [blockT, range_three, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, Terms.ev_cons, Terms.ev_nil, Term.ev_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ev_shp, ev_Ulist, Int.cast_mul, Int.cast_neg, cast_lcm_div hk]
  simp only [RadData.cert, Zk, alphaV, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.of_apply, idx1, Nat.add_sub_cancel]
  fin_cases r <;> fin_cases l <;> simp [Fin.sum_univ_three, e] <;> field_simp <;> ring

/-- The `M₀` part of the pair row. -/
theorem ev_m0T {r l : Fin 2} (hq : 0 < D.q) (ξ ξ' x : ℝ) :
    Terms.ev (m0T D r l) ![ξ, ξ', x] = -(360360 * D.q) *
      (betaV 2 r ξ ⬝ᵥ (D.cert.M0 *ᵥ betaV 2 l ξ')) := by
  have hqR : (D.q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [m0T, range_two, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, Terms.ev_cons,
    Terms.ev_nil, Term.ev_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ev_shp, IPoly.ev_cons, IPoly.ev_nil, Int.cast_mul,
    Int.cast_neg]
  simp only [RadData.cert, betaV, dotProduct, mulVec, Fintype.sum_option,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.submatrix_apply, Matrix.of_apply, idx0]
  fin_cases r <;> fin_cases l <;> simp <;> field_simp <;> ring

/-- The `f` and `ε` part of the pair row. -/
theorem ev_tailT {r l : Fin 2} (hq : 0 < D.q) (ξ ξ' x : ℝ) :
    Terms.ev [(360360, D.fee.getD (2 * r.val + l.val) [], [1], [1]),
      (360360, [1], D.fee.getD (2 * l.val + r.val) [], [1]),
      (360360 * D.eps.getD (epsIdx r.val l.val) 0, [1], [1], [1])] ![ξ, ξ', x] =
      -(360360 * D.q) * (-D.cert.f r l ξ - D.cert.f l r ξ' - D.cert.eps r l) := by
  have hqR : (D.q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [Terms.ev_cons, Terms.ev_nil, Term.ev_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, IPoly.ev_cons, IPoly.ev_nil,
    Int.cast_mul]
  simp only [RadData.cert, RadCert.eps, epsIdx]
  fin_cases r <;> fin_cases l <;> simp <;> field_simp <;> ring

/-- The pair row, for `r, l ∈ {0, 1}`. -/
theorem ev_pairT {r l : Fin 2} (hkmax : D.kmax ≤ 12) (hq : 0 < D.q) (ξ ξ' x : ℝ) :
    Terms.ev (pairT D r l) ![ξ, ξ', x] = -(360360 * D.q) * rowP D.cert r l ξ ξ' x := by
  have hsum : Terms.ev ((List.range D.kmax).flatMap (blockT D r l)) ![ξ, ξ', x] =
      -(360360 * D.q) * ∑ k ∈ Icc 1 D.cert.kmax,
        Zk k x * (alphaV 2 r ξ ⬝ᵥ ((D.cert.M k) *ᵥ alphaV 2 l ξ')) := by
    rw [D4Packing.Reduction.Terms.ev_flatMap, IPoly.sum_map_range, mul_sum]
    rw [show D.cert.kmax = D.kmax from rfl, ← sum_range_succ_eq_Icc]
    refine sum_congr rfl fun k hk => ?_
    exact ev_blockT D (by have := mem_range.1 hk; omega) hq ξ ξ' x
  rw [pairT, Terms.ev_append, Terms.ev_append, hsum, ev_m0T D hq, ev_tailT D hq, rowP]
  ring

/-! ### The separation side condition -/

/-- `10⁶ h = lo + w ξ` as an integer list. -/
def hP (lo w : List ℤ) (r : ℕ) : List ℤ := [lo.getD r 0, w.getD r 0]

/-- `10¹² (h² + h'² − 1 − 2hh'x)` with `10⁶ h = lo_r + w_r ξ`, `10⁶ h' = lo_l + w_l ξ'`. -/
def sepT (lo w : List ℤ) (r l : ℕ) : List Term :=
  [(1, IPoly.mul (hP lo w r) (hP lo w r), [1], [1]),
    (1, [1], IPoly.mul (hP lo w l) (hP lo w l), [1]),
    (-1000000000000, [1], [1], [1]), (-2, hP lo w r, hP lo w l, [0, 1])]

theorem ev_sepT (lo w : List ℤ) (r l : ℕ) (ξ ξ' x : ℝ) :
    Terms.ev (sepT lo w r l) ![ξ, ξ', x] = 1000000000000 *
      (((lo.getD r 0 + w.getD r 0 * ξ) / 1000000) ^ 2 +
        ((lo.getD l 0 + w.getD l 0 * ξ') / 1000000) ^ 2 - 1 -
        2 * ((lo.getD r 0 + w.getD r 0 * ξ) / 1000000) *
          ((lo.getD l 0 + w.getD l 0 * ξ') / 1000000) * x) := by
  simp only [sepT, hP, Terms.ev_cons, Terms.ev_nil, Term.ev_mk, IPoly.ev_mul, IPoly.ev_cons,
    IPoly.ev_nil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring

/-! ### The one-point row -/

/-- `q · (R_r(ξ) + β*_i)` with `K₁` replaced by `0`, for classes of `n0` and `n1` points. -/
def oneE (n0 n1 r : ℕ) : List ℤ :=
  IPoly.add (IPoly.add (IPoly.add (IPoly.add (IPoly.smul (2 * gm D.M0 0 (1 + 2 * r)) (shp r 1))
      (IPoly.smul (2 * gm D.M0 0 (2 + 2 * r)) (shp r 2)))
      (((List.range 2).flatMap fun a => (List.range 2).map fun b => (a, b)).foldr
        (fun p acc => IPoly.add (IPoly.smul (gm D.M0 (1 + 2 * r + p.1) (1 + 2 * r + p.2))
          (IPoly.mul (shp r (p.1 + 1)) (shp r (p.2 + 1)))) acc) []))
    ((List.range D.kmax).foldr (fun k acc => IPoly.add
          (((List.range 3).flatMap fun a => (List.range 3).map fun b => (a, b)).foldr
            (fun p acc' => IPoly.add (IPoly.smul (gm (D.Ms.getD k []) (3 * r + p.1) (3 * r + p.2))
              (IPoly.mul (shp r p.1) (shp r p.2))) acc') []) acc) []))
    (IPoly.add (IPoly.smul (2 * ((n0 : ℤ) - if r = 0 then 1 else 0)) (D.fee.getD (2 * r) []))
      (IPoly.smul (2 * ((n1 : ℤ) - if r = 1 then 1 else 0)) (D.fee.getD (2 * r + 1) [])))

theorem ev_foldr_add {α : Type*} (f : α → List ℤ) (L : List α) (s : ℝ) :
    IPoly.ev (L.foldr (fun i acc => IPoly.add (f i) acc) []) s =
      (L.map fun i => IPoly.ev (f i) s).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.foldr_cons, IPoly.ev_add, ih, List.map_cons, List.sum_cons]

/-- The `M_k` part of a one-point row. -/
theorem ev_oneK {r : Fin 2} (hq : 0 < D.q) (ξ : ℝ) :
    IPoly.ev ((List.range D.kmax).foldr (fun k acc => IPoly.add
          (((List.range 3).flatMap fun a => (List.range 3).map fun b => (a, b)).foldr
            (fun p acc' => IPoly.add (IPoly.smul (gm (D.Ms.getD k []) (3 * r + p.1) (3 * r + p.2))
              (IPoly.mul (shp r p.1) (shp r p.2))) acc') []) acc) []) ξ =
      D.q * ∑ k ∈ Icc 1 D.cert.kmax, alphaV 2 r ξ ⬝ᵥ ((D.cert.M k) *ᵥ alphaV 2 r ξ) := by
  have hqR : (D.q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [ev_foldr_add, IPoly.sum_map_range, mul_sum]
  rw [show D.cert.kmax = D.kmax from rfl, ← sum_range_succ_eq_Icc]
  refine sum_congr rfl fun k _ => ?_
  rw [ev_foldr_add]
  simp only [range_three, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, List.sum_cons, List.sum_nil,
    IPoly.ev_smul, IPoly.ev_mul, ev_shp]
  simp only [RadData.cert, alphaV, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.of_apply, idx1, Nat.add_sub_cancel]
  fin_cases r <;> simp [Fin.sum_univ_three] <;> field_simp <;> ring

/-- The `M₀` part of a one-point row. -/
theorem ev_oneM0 {r : Fin 2} (hq : 0 < D.q) (ξ : ℝ) :
    IPoly.ev (IPoly.add (IPoly.add (IPoly.smul (2 * gm D.M0 0 (1 + 2 * r)) (shp r 1))
      (IPoly.smul (2 * gm D.M0 0 (2 + 2 * r)) (shp r 2)))
      (((List.range 2).flatMap fun a => (List.range 2).map fun b => (a, b)).foldr
        (fun p acc => IPoly.add (IPoly.smul (gm D.M0 (1 + 2 * r + p.1) (1 + 2 * r + p.2))
          (IPoly.mul (shp r (p.1 + 1)) (shp r (p.2 + 1)))) acc) [])) ξ =
      D.q * (2 * (eV 2 ⬝ᵥ (D.cert.M0 *ᵥ betaV 2 r ξ)) +
        betaV 2 r ξ ⬝ᵥ (D.cert.M0 *ᵥ betaV 2 r ξ)) := by
  have hqR : (D.q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [IPoly.ev_add, IPoly.ev_add, ev_foldr_add]
  simp only [range_two, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, List.sum_cons, List.sum_nil,
    IPoly.ev_smul, IPoly.ev_mul, ev_shp]
  simp only [RadData.cert, betaV, eV, dotProduct, mulVec, Fintype.sum_option,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.submatrix_apply, Matrix.of_apply, idx0]
  fin_cases r <;> simp <;> field_simp <;> ring

theorem ev_oneE {C : RadClasses} {r : Fin 2} (hq : 0 < D.q) (i : ℕ) (ξ : ℝ) :
    IPoly.ev (oneE D C.n0 C.n1 r) ξ =
      D.q * (rowD C D.cert (fun _ => 0) r i ξ + D.cert.bstar i) := by
  have hqR : (D.q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [oneE, IPoly.ev_add, IPoly.ev_add, ev_oneM0 D hq, ev_oneK D hq, IPoly.ev_add,
    IPoly.ev_smul, IPoly.ev_smul]
  simp only [rowD, RadData.cert, RadClasses.n, Fin.sum_univ_two]
  fin_cases r <;> simp <;> field_simp

/-! ### The tests, read back -/

/-- The one-point test with `K₁` replaced by `0`: `q β*_i − q (R_r + β*_i)`. -/
def q0 (n0 n1 r i : ℕ) : List ℤ := IPoly.add [D.beta.getD i 0] (IPoly.smul (-1) (oneE D n0 n1 r))

/-- The one-point test with `K₁` replaced by `Pp / Dp`. -/
def qP (n0 n1 r i : ℕ) (Pp : List ℤ) (Dp : ℕ) : List ℤ :=
  IPoly.add (IPoly.smul Dp (q0 D n0 n1 r i)) (IPoly.smul (-(D.q : ℤ)) Pp)

/-- **A one-point row from its two tests.** If `K(2h) = max(0, Pp(ξ)/Dp)` at the point, the tests
with `K` replaced by `0` and by `Pp/Dp` give `R_r(ξ) ≤ 0`. -/
theorem rowD_nonpos {C : RadClasses} {r : Fin 2} (hq : 0 < D.q) (i : ℕ) {Pp : List ℤ} {Dp : ℕ}
    (hDp : 0 < Dp) {a : Axis} {K : ℝ → ℝ} {ξ : ℝ}
    (h0 : D4Packing.Reduction.oneOK (q0 D C.n0 C.n1 r i) a = true)
    (hP : D4Packing.Reduction.oneOK (qP D C.n0 C.n1 r i Pp Dp) a = true)
    (hξ : ξ ∈ Set.Icc a.lo a.hi) (hK : K (2 * C.hOf r ξ) = max 0 (IPoly.ev Pp ξ / Dp)) :
    rowD C D.cert K r i ξ ≤ 0 := by
  have hqR : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hDR : (0 : ℝ) < Dp := by exact_mod_cast hDp
  have A0 := D4Packing.Reduction.oneOK_spec h0 hξ
  have AP := D4Packing.Reduction.oneOK_spec hP hξ
  have hE := ev_oneE D (C := C) (r := r) hq i ξ
  have hb : D.cert.bstar i = (D.beta.getD i 0 : ℝ) / D.q := rfl
  simp only [qP, q0, IPoly.ev_add, IPoly.ev_smul, IPoly.ev_cons, IPoly.ev_nil, hE, hb] at A0 AP
  have hsplit : rowD C D.cert K r i ξ = K (2 * C.hOf r ξ) + rowD C D.cert (fun _ => 0) r i ξ := by
    simp only [rowD]; ring
  set R0 := rowD C D.cert (fun _ => 0) r i ξ
  set P := IPoly.ev Pp ξ
  push_cast at A0 AP
  simp only [mul_zero, add_zero] at A0 AP
  have e0 : (D.beta.getD i 0 : ℝ) + -1 * (D.q * (R0 + (D.beta.getD i 0 : ℝ) / D.q)) =
      -(D.q * R0) := by field_simp; ring
  rw [e0] at A0 AP
  have hR0 : R0 ≤ 0 := by nlinarith
  have e1 : (Dp : ℝ) * -(D.q * R0) + -(D.q : ℝ) * P = -((D.q * Dp) * (R0 + P / Dp)) := by
    field_simp; ring
  rw [e1] at AP
  have hqD : (0 : ℝ) < D.q * Dp := mul_pos hqR hDR
  have hRP : R0 + P / Dp ≤ 0 := by nlinarith
  rw [hsplit, hK]
  rcases le_total 0 (P / Dp) with hc | hc
  · rw [max_eq_right hc]; linarith
  · rw [max_eq_left hc]; linarith

/-- **A pair row from its kernel test.** On the box of the test, wherever the separation side
condition holds, `R_rl ≤ 0`. -/
theorem rowP_nonpos {r l : Fin 2} (hkmax : D.kmax ≤ 12) (hq : 0 < D.q) {c : Cfg} {t : Tree}
    {x0 y0 kp kg FP FG : ℕ} {a b e : Axis} {lo w : List ℤ}
    (hA : Terms.accepts c t x0 y0 kp kg FP FG a b e (pairT D r l) (sepT lo w r l) = true)
    {ξ ξ' x : ℝ} (h0 : ξ ∈ Set.Icc a.lo a.hi) (h1 : ξ' ∈ Set.Icc b.lo b.hi)
    (h2 : x ∈ Set.Icc e.lo e.hi) (hG : 0 ≤ Terms.ev (sepT lo w r l) ![ξ, ξ', x]) :
    rowP D.cert r l ξ ξ' x ≤ 0 := by
  have key := Terms.sound_box hA ![ξ, ξ', x] h0 h1 h2 hG
  rw [ev_pairT D hkmax hq] at key
  have hq0 : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < 360360 * D.q := by positivity
  nlinarith

end D4Packing.CasePairs.RadInt
