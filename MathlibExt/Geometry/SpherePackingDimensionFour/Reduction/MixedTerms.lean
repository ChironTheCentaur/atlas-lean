/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.NearTerms
public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinFast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The mixed certificates of Jaswal (2026): the tests of Proposition 3.7 from integer data

A certificate of Proposition 3.7 (`certificates/mixed/*.json` of Jaswal's deposit) is a list
`[q, M, H, β, U, P, [f₁, f₂, q₁, q₂]]` of integers, each over the scale `q`: the radial matrices
`M` and the polynomial `H` of a near certificate, the three-point matrices `U = [J₀, J₁, …, J_d]`,
the function `S` (`P`: coefficients of `V₀, …, V_s`, then of the ramps `(t - t')₊`,
`t' = 1/2, R/2, 0.553, 0.60, 0.66`), and `F(u) = (f₁u + f₂u²)/q`, `Q(u) = (q₁u + q₂u²)/q`.

This file turns each test of `MixedTests` into the sign of a sum of products of one-variable
integer polynomials on a box, the form the packed Bernstein engine decides:

* the data: `tripleOfInt`, `Sfun`, `Ffun` (`JstarOf`, `Jstar0Of`, `JbOf`);
* `TL j = 7ʲ T_j((8t + 1)/7)` and `vlist`, the vectors `V^(m)` times `sig = 7^d · 2Rd` on a cosine
  piece where each ramp is `0` or linear (`ev_vlist`);
* `cdiag`: `C(t, t, 1)` (`Hk_diag`: `H_m(t, t, 1) = (1 - t²)^m`); `rrow`: `J_{*0}V^(0)`; `sP`: `S`;
  `tauL`, `FL`: `δ_h`, `F(δ_h)`, `Q(δ_h)`;
* `hT m`: `m! H_m(x, y, z)` as a sum of products (`Hco`, `ev_hT`), and `cT`: `C(x, y, z)`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction

open Real Finset PackedBernstein D4Packing.PackingBounds

/-! ### Sums of products: products and permutations -/

/-- The product of two sums of products. -/
def Terms.mulT (A B : List Term) : List Term :=
  A.flatMap fun a => B.map fun b =>
    (a.1 * b.1, IPoly.mul a.2.1 b.2.1, IPoly.mul a.2.2.1 b.2.2.1, IPoly.mul a.2.2.2 b.2.2.2)

theorem Terms.ev_mulT (A B : List Term) (x y z : ℝ) :
    Terms.ev (Terms.mulT A B) ![x, y, z] = Terms.ev A ![x, y, z] * Terms.ev B ![x, y, z] := by
  rw [Terms.mulT, Terms.ev_flatMap, Terms.ev, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  rw [Terms.ev, Terms.ev, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
  obtain ⟨c, u, v, w⟩ := a
  obtain ⟨c', u', v', w'⟩ := b
  simp only [Function.comp, ev_term, IPoly.ev_mul]
  push_cast
  ring

/-- The terms at `(x, z, y)`, as terms in `(x, y, z)`. -/
def Terms.permYZ (T : List Term) : List Term := T.map fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1)

/-- The terms at `(y, z, x)`, as terms in `(x, y, z)`. -/
def Terms.permCyc (T : List Term) : List Term := T.map fun t => (t.1, t.2.2.2, t.2.1, t.2.2.1)

theorem Terms.ev_permYZ (T : List Term) (x y z : ℝ) :
    Terms.ev (Terms.permYZ T) ![x, y, z] = Terms.ev T ![x, z, y] := by
  rw [Terms.permYZ, Terms.ev, Terms.ev, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  obtain ⟨c, u, v, w⟩ := t
  simp only [Function.comp, ev_term]
  ring

theorem Terms.ev_permCyc (T : List Term) (x y z : ℝ) :
    Terms.ev (Terms.permCyc T) ![x, y, z] = Terms.ev T ![y, z, x] := by
  rw [Terms.permCyc, Terms.ev, Terms.ev, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  obtain ⟨c, u, v, w⟩ := t
  simp only [Function.comp, ev_term]
  ring

/-- `T(x, y, z)` with each factor multiplied by a polynomial. -/
def Terms.mulF (u v w : List ℤ) (T : List Term) : List Term :=
  T.map fun t => (t.1, IPoly.mul u t.2.1, IPoly.mul v t.2.2.1, IPoly.mul w t.2.2.2)

theorem Terms.ev_mulF (u v w : List ℤ) (T : List Term) (x y z : ℝ) :
    Terms.ev (Terms.mulF u v w T) ![x, y, z] =
      IPoly.ev u x * IPoly.ev v y * IPoly.ev w z * Terms.ev T ![x, y, z] := by
  rw [Terms.mulF, Terms.ev, Terms.ev, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  obtain ⟨c, u', v', w'⟩ := t
  simp only [Function.comp, ev_term, IPoly.ev_mul]
  ring

theorem Terms.ev_cons (t : Term) (T : List Term) (p : Fin 3 → ℝ) :
    Terms.ev (t :: T) p = t.ev p + Terms.ev T p := by
  simp [Terms.ev]

theorem Terms.ev_nil (p : Fin 3 → ℝ) : Terms.ev [] p = 0 := by simp [Terms.ev]

theorem getD_append_lt {α : Type*} {l l' : List α} {n : ℕ} {e : α} (h : n < l.length) :
    (l ++ l').getD n e = l.getD n e := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_map_range {α : Type*} {n j : ℕ} (f : ℕ → α) (e : α) (h : j < n) :
    ((List.range n).map f).getD j e = f j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range h]

theorem getD_append_ge {α : Type*} {l l' : List α} {n : ℕ} {e : α} (h : l.length ≤ n) :
    (l ++ l').getD n e = l'.getD (n - l.length) e := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-! ### Chebyshev polynomials of the first kind on the cosine axis -/

/-- `7ʲ T_j((8t + 1)/7)` as an integer coefficient list. -/
def TL : ℕ → List ℤ
  | 0 => [1]
  | 1 => [1, 8]
  | j + 2 => IPoly.add (IPoly.mul [2, 16] (TL (j + 1))) (IPoly.smul (-49) (TL j))

theorem ev_TL (t : ℝ) : ∀ j, IPoly.ev (TL j) t = 7 ^ j * Vj j t
  | 0 => by simp [TL, Vj, Tk]
  | 1 => by simp [TL, Vj, Tk]; ring
  | j + 2 => by
    rw [TL, IPoly.ev_add, IPoly.ev_mul, IPoly.ev_smul, ev_TL t (j + 1), ev_TL t j, Vj, Vj, Vj,
      Tk]
    simp only [IPoly.ev_cons, IPoly.ev_nil]
    push_cast
    ring

/-! ### The vectors `V^(m)` on a cosine piece -/

/-- The scale `7^d · 2Rd` of the vectors `V^(m)`. -/
def sig (d : ℕ) (Rd : ℤ) : ℤ := 7 ^ d * 2 * Rd

/-- `sig · V^(m)(t)`, entry by entry, on a piece where the ramp `25(t - 1/2)₊` is linear if `a1`
and `0` otherwise, and likewise `25(t - R/2)₊` with `a2`; `R = Rn / Rd`. -/
def vlist (d : ℕ) (Rn Rd : ℤ) (m : ℕ) (a1 a2 : Bool) : List (List ℤ) :=
  (List.range (d + 1 - m)).map (fun j => IPoly.smul (7 ^ (d - j) * 2 * Rd) (TL j)) ++
    (if m = 0 then [if a1 then IPoly.smul (7 ^ d * 25 * Rd) [-1, 2] else [],
      if a2 then IPoly.smul (7 ^ d * 25) [-Rn, 2 * Rd] else []] else [])

theorem length_vlist (d : ℕ) (Rn Rd : ℤ) (m : ℕ) (a1 a2 : Bool) :
    (vlist d Rn Rd m a1 a2).length = sizeB d m := by
  unfold vlist sizeB
  split_ifs with h <;> simp [h]

/-- The ramp `(t - c)₊` on a piece: linear if `a`, else `0`. -/
def RampOK (a : Bool) (c t : ℝ) : Prop := (a = true → c ≤ t) ∧ (a = false → t ≤ c)

theorem RampOK.max_eq {a : Bool} {c t : ℝ} (h : RampOK a c t) :
    max (t - c) 0 = if a then t - c else 0 := by
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact max_eq_right (by linarith [h.2 rfl])
  · simp only [↓reduceIte]; exact max_eq_left (by linarith [h.1 rfl])

theorem ev_vlist {d : ℕ} {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) (m : ℕ)
    {a1 a2 : Bool} {t : ℝ} (h1 : RampOK a1 (1 / 2) t) (h2 : RampOK a2 (R / 2) t)
    (j : Fin (sizeB d m)) :
    IPoly.ev ((vlist d Rn Rd m a1 a2).getD j []) t = sig d Rd * VB d R m t j := by
  have hRd' : (Rd : ℝ) ≠ 0 := by exact_mod_cast hRd.ne'
  have hj := j.2
  unfold VB
  by_cases hjm : (j : ℕ) < d + 1 - m
  · have hjd : (j : ℕ) ≤ d := by omega
    rw [vlist, getD_append_lt (by simpa using hjm), getD_map_range _ _ hjm, IPoly.ev_smul, ev_TL,
      sig]
    simp only [hjd, ↓reduceIte]
    have e : (7 : ℝ) ^ d = 7 ^ (d - j) * 7 ^ (j : ℕ) := by rw [← pow_add, Nat.sub_add_cancel hjd]
    push_cast
    rw [e]
    ring
  · have hm : m = 0 := by
      by_contra hm
      simp only [sizeB, hm, ↓reduceIte] at hj
      omega
    subst hm
    simp only [sizeB, ↓reduceIte] at hj
    rw [vlist, getD_append_ge (by simpa using hjm)]
    simp only [↓reduceIte, Nat.sub_zero, List.length_map, List.length_range]
    have hj' : (j : ℕ) = d + 1 ∨ (j : ℕ) = d + 2 := by omega
    rcases hj' with hj' | hj'
    · simp only [hj', ↓reduceIte, Nat.sub_self, List.getD_cons_zero, h1.max_eq,
        show ¬ (d + 1 ≤ d) by omega]
      cases a1
      · simp
      · simp [IPoly.ev_smul, sig]; ring
    · simp only [hj', show ¬ (d + 2 ≤ d) by omega, show d + 2 ≠ d + 1 by omega, ↓reduceIte,
        show d + 2 - (d + 1) = 1 by omega, List.getD_cons_succ, List.getD_cons_zero, h2.max_eq]
      rw [hR]
      cases a2 <;> simp [IPoly.ev_smul, sig]
      field_simp
      ring

/-! ### The three-point data of a certificate -/

/-- The integer entry `(i, j)` of `J_m` (for `m = 0`, of all of `J₀`). -/
def entU (U : List (List (List ℤ))) (m i j : ℕ) : ℤ := ((U.getD m []).getD i []).getD j 0

/-- The integer entry `(i, j)` of `J̄_m`: for `m = 0` the block `J̄₀` of `J₀`. -/
def entJ (U : List (List (List ℤ))) (m i j : ℕ) : ℤ :=
  if m = 0 then entU U 0 (i + 2) (j + 2) else entU U m i j

/-- `J_*`, the first two coordinates of `J₀`, over the scale `q`. -/
noncomputable def JstarOf (q : ℕ) (U : List (List (List ℤ))) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => (entU U 0 a b : ℝ) / q

/-- `J_{*0}`, over the scale `q`. -/
noncomputable def Jstar0Of (q d : ℕ) (U : List (List (List ℤ))) :
    Matrix (Fin 2) (Fin (sizeB d 0)) ℝ :=
  Matrix.of fun a j => (entU U 0 a (j + 2) : ℝ) / q

/-- `J̄_m`, over the scale `q`. -/
noncomputable def JbOf (q d : ℕ) (U : List (List (List ℤ))) :
    (m : ℕ) → Matrix (Fin (sizeB d m)) (Fin (sizeB d m)) ℝ :=
  fun m => Matrix.of fun i j => (entJ U m i j : ℝ) / q

/-- The three-point data of a certificate: `tripleB` of the integer matrices `U`. -/
noncomputable def tripleOfInt (q d : ℕ) (R : ℝ) (U : List (List (List ℤ))) : TripleData :=
  tripleB d R (JstarOf q U) (Jstar0Of q d U) (JbOf q d U)

theorem tripleOfInt_C (q d : ℕ) (R : ℝ) (U : List (List (List ℤ))) (x y z : ℝ) :
    (tripleOfInt q d R U).C x y z = ∑ m ∈ range (d + 1),
      Hk m x y z * bil (JbOf q d U m) (VB d R m x) (VB d R m y) := rfl

/-- A bilinear form of an integer matrix over `q`, against scaled vectors. -/
theorem sum_bil {n q : ℕ} (hq : 0 < q) (f : ℕ → ℕ → ℤ) (E F : ℕ → ℝ) (u v : Fin n → ℝ) (s : ℝ)
    (hE : ∀ i : Fin n, E i = s * u i) (hF : ∀ j : Fin n, F j = s * v j) :
    ∑ i ∈ range n, ∑ j ∈ range n, (f i j : ℝ) * E i * F j =
      s ^ 2 * q * bil (Matrix.of fun i j : Fin n => (f i j : ℝ) / q) u v := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [bil, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, (f i j : ℝ) * E i * F j), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => (f i j : ℝ) * E i * F j), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hE, hF, Matrix.of_apply]
  field_simp

/-- `Σⱼ entJ U m i j · e_j`. -/
def wv (U : List (List (List ℤ))) (m : ℕ) (e : List (List ℤ)) (i : ℕ) : List ℤ :=
  (List.range e.length).foldr
    (fun j acc => IPoly.add (IPoly.smul (entJ U m i j) (e.getD j [])) acc) []

theorem ev_wv (U : List (List (List ℤ))) (m : ℕ) (e : List (List ℤ)) (i : ℕ) (t : ℝ) :
    IPoly.ev (wv U m e i) t =
      ∑ j ∈ range e.length, (entJ U m i j : ℝ) * IPoly.ev (e.getD j []) t := by
  rw [wv, IPoly.ev_foldr_add, IPoly.sum_map_range]
  exact sum_congr rfl fun j _ => IPoly.ev_smul _ _ _

/-- `eᵗ J̄_m f`, one variable. -/
def bilP (U : List (List (List ℤ))) (m : ℕ) (e f : List (List ℤ)) : List ℤ :=
  (List.range e.length).foldr (fun i acc => IPoly.add (IPoly.mul (e.getD i []) (wv U m f i)) acc) []

theorem ev_bilP_vlist {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) {d : ℕ} {Rn Rd : ℤ}
    (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) (m : ℕ) {a1 a2 : Bool} {t : ℝ}
    (h1 : RampOK a1 (1 / 2) t) (h2 : RampOK a2 (R / 2) t) :
    IPoly.ev (bilP U m (vlist d Rn Rd m a1 a2) (vlist d Rn Rd m a1 a2)) t =
      (sig d Rd : ℝ) ^ 2 * q * bil (JbOf q d U m) (VB d R m t) (VB d R m t) := by
  rw [bilP, IPoly.ev_foldr_add, IPoly.sum_map_range, length_vlist, JbOf,
    ← sum_bil hq (entJ U m) (fun i => IPoly.ev ((vlist d Rn Rd m a1 a2).getD i []) t)
      (fun i => IPoly.ev ((vlist d Rn Rd m a1 a2).getD i []) t) _ _ _
      (ev_vlist hRd hR m h1 h2) (ev_vlist hRd hR m h1 h2)]
  refine sum_congr rfl fun i _ => ?_
  rw [IPoly.ev_mul, ev_wv, length_vlist, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-! ### `C(t, t, 1)` -/

theorem Hk_diag (t : ℝ) : ∀ m, Hk m t t 1 = (1 - t ^ 2) ^ m
  | 0 => by simp [Hk]
  | 1 => by simp [Hk]; ring
  | m + 2 => by
    rw [Hk, Hk_diag t (m + 1), Hk_diag t m]
    field_simp
    ring

/-- `sig² q C(t, t, 1)` on a cosine piece, as an integer polynomial. -/
def cdiag (U : List (List (List ℤ))) (d : ℕ) (Rn Rd : ℤ) (a1 a2 : Bool) : List ℤ :=
  (List.range (d + 1)).foldr (fun m acc => IPoly.add (IPoly.mul (IPoly.pow [1, 0, -1] m)
    (bilP U m (vlist d Rn Rd m a1 a2) (vlist d Rn Rd m a1 a2))) acc) []

theorem ev_cdiag {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) {d : ℕ} {Rn Rd : ℤ}
    (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) {a1 a2 : Bool} {t : ℝ}
    (h1 : RampOK a1 (1 / 2) t) (h2 : RampOK a2 (R / 2) t) :
    IPoly.ev (cdiag U d Rn Rd a1 a2) t =
      (sig d Rd : ℝ) ^ 2 * q * (tripleOfInt q d R U).C t t 1 := by
  rw [cdiag, IPoly.ev_foldr_add, IPoly.sum_map_range, tripleOfInt_C, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [IPoly.ev_mul, IPoly.ev_pow, ev_bilP_vlist hq U hRd hR m h1 h2, Hk_diag]
  simp only [IPoly.ev_cons, IPoly.ev_nil]
  push_cast
  ring

/-! ### The function `S` -/

/-- The cuts `1/2, R/2, 0.553, 0.60, 0.66` of the ramps of `S`, in the deposit's order. -/
noncomputable def cutR (R : ℝ) (c : ℕ) : ℝ := [1 / 2, R / 2, 553 / 1000, 6 / 10, 66 / 100].getD c 0

/-- `S(t) = (Σⱼ Pⱼ V_j(t) + Σ_c P_c (t - t'_c)₊) / q`: the first `P.length - 5` entries are the
coefficients of `V_j`, the last five those of the ramps. -/
noncomputable def Sfun (q : ℕ) (P : List ℤ) (R t : ℝ) : ℝ :=
  ((∑ j ∈ range (P.length - 5), (P.getD j 0 : ℝ) * Vj j t) +
    ∑ c ∈ range 5, (P.getD (P.length - 5 + c) 0 : ℝ) * max (t - cutR R c) 0) / q

/-- The scale `7^(nc-1) · 2000 Rd` of `S`. -/
def sigS (nc : ℕ) (Rd : ℤ) : ℤ := 7 ^ (nc - 1) * 2000 * Rd

/-- `sigS · (t - t'_c)` as an integer polynomial. -/
def rampL (Rn Rd : ℤ) (nc c : ℕ) : List ℤ :=
  [IPoly.smul (7 ^ (nc - 1) * 1000 * Rd) [-1, 2], IPoly.smul (7 ^ (nc - 1) * 1000) [-Rn, 2 * Rd],
    IPoly.smul (7 ^ (nc - 1) * 2 * Rd) [-553, 1000], IPoly.smul (7 ^ (nc - 1) * 200 * Rd) [-6, 10],
    IPoly.smul (7 ^ (nc - 1) * 20 * Rd) [-66, 100]].getD c []

theorem ev_rampL {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) (nc : ℕ) {c : ℕ}
    (hc : c < 5) (t : ℝ) : IPoly.ev (rampL Rn Rd nc c) t = sigS nc Rd * (t - cutR R c) := by
  have hRd' : (Rd : ℝ) ≠ 0 := by exact_mod_cast hRd.ne'
  interval_cases c <;> simp [rampL, cutR, IPoly.ev_smul, sigS, hR] <;> field_simp <;> ring

/-- The ramps of `S` on a piece: linear where `fl` says so, else `0`. -/
def SOK (fl : List Bool) (R t : ℝ) : Prop := ∀ c < 5, RampOK (fl.getD c false) (cutR R c) t

/-- `sigS · q · S(t)` on a cosine piece, as an integer polynomial. -/
def sP (P : List ℤ) (Rn Rd : ℤ) (fl : List Bool) : List ℤ :=
  (List.range (P.length - 5)).foldr (fun j acc => IPoly.add
    (IPoly.smul (P.getD j 0 * 7 ^ (P.length - 5 - 1 - j) * 2000 * Rd) (TL j)) acc)
    ((List.range 5).foldr (fun c acc => IPoly.add (if fl.getD c false then
      IPoly.smul (P.getD (P.length - 5 + c) 0) (rampL Rn Rd (P.length - 5) c) else []) acc) [])

theorem IPoly.ev_foldr_add' {α : Type*} (f : α → List ℤ) (L : List α) (b : List ℤ) (s : ℝ) :
    IPoly.ev (L.foldr (fun i acc => IPoly.add (f i) acc) b) s =
      (L.map fun i => IPoly.ev (f i) s).sum + IPoly.ev b s := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.foldr_cons, IPoly.ev_add, ih, List.map_cons, List.sum_cons]; ring

theorem ev_sP {q : ℕ} (hq : 0 < q) (P : List ℤ) {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ}
    (hR : R = Rn / Rd) {fl : List Bool} {t : ℝ} (h : SOK fl R t) :
    IPoly.ev (sP P Rn Rd fl) t = sigS (P.length - 5) Rd * q * Sfun q P R t := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [sP, IPoly.ev_foldr_add', IPoly.ev_foldr_add, IPoly.sum_map_range, IPoly.sum_map_range, Sfun,
    show ∀ X : ℝ, ((sigS (P.length - 5) Rd : ℤ) : ℝ) * q * (X / q) = sigS (P.length - 5) Rd * X
      from fun X => by field_simp, mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [IPoly.ev_smul, ev_TL, sigS]
    have e : (7 : ℝ) ^ (P.length - 5 - 1) = 7 ^ (P.length - 5 - 1 - j) * 7 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    push_cast
    rw [e]
    ring
  · refine sum_congr rfl fun c hc => ?_
    have hc' := mem_range.1 hc
    rw [(h c hc').max_eq]
    split_ifs
    · rw [IPoly.ev_smul, ev_rampL hRd hR _ hc']; ring
    · simp

/-! ### `δ_h`, `g`, `F` and `Q` -/

/-- `64 Rd² - (33 Rd - 25 Rn)²`: `1 - g(R) = Gn / (64 Rd²)`. -/
def Gn (Rn Rd : ℤ) : ℤ := 64 * Rd ^ 2 - (33 * Rd - 25 * Rn) ^ 2

/-- `Gn · δ_h = Rd² (64 - (33 - 25h)²)`. -/
def tauL (Rd : ℤ) : List ℤ := IPoly.smul (Rd ^ 2) [-1025, 1650, -625]

/-- `64 g(h) = (33 - 25h)²`. -/
def gL : List ℤ := [1089, -1650, 625]

theorem ev_gL {h : ℝ} (h2 : h ≤ 1.32) : IPoly.ev gL h = 64 * g h := by
  rw [g_eq' h2]; simp [gL]; ring

theorem ev_tauL {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) (hG : 0 < Gn Rn Rd)
    (hR2 : R ≤ 1.32) {h : ℝ} (h2 : h ≤ 1.32) : IPoly.ev (tauL Rd) h = Gn Rn Rd * tauf R h := by
  have hRd' : (Rd : ℝ) ≠ 0 := by exact_mod_cast hRd.ne'
  have hD : 1 - ((33 - 25 * R) / 8) ^ 2 = (Gn Rn Rd : ℝ) / (64 * Rd ^ 2) := by
    rw [hR, Gn]; push_cast; field_simp; ring
  have hGr : (Gn Rn Rd : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  rw [tauf, g_eq' h2, g_eq' hR2, hD]
  simp only [tauL, IPoly.ev_smul, IPoly.ev_cons, IPoly.ev_nil]
  field_simp
  push_cast
  ring

/-- `F(u) = (a u + b u²) / q`. -/
noncomputable def Ffun (q : ℕ) (a b : ℤ) (u : ℝ) : ℝ := (a * u + b * u ^ 2) / q

/-- `q Gn² F(δ_h)` as an integer polynomial in `h`. -/
def FL (a b G Rd : ℤ) : List ℤ :=
  IPoly.add (IPoly.smul (a * G) (tauL Rd)) (IPoly.smul b (IPoly.mul (tauL Rd) (tauL Rd)))

theorem ev_FL {q : ℕ} (hq : 0 < q) (a b : ℤ) {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ}
    (hR : R = Rn / Rd) (hG : 0 < Gn Rn Rd) (hR2 : R ≤ 1.32) {h : ℝ} (h2 : h ≤ 1.32) :
    IPoly.ev (FL a b (Gn Rn Rd) Rd) h = q * (Gn Rn Rd : ℝ) ^ 2 * Ffun q a b (tauf R h) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [FL, IPoly.ev_add, IPoly.ev_smul, IPoly.ev_smul, IPoly.ev_mul, ev_tauL hRd hR hG hR2 h2, Ffun]
  push_cast
  field_simp

/-! ### `J_{*0} V^(0)` -/

/-- `Σⱼ U₀[a][j + 2] e_j`: `q sig (J_{*0} V^(0))_a`. -/
def rrow (U : List (List (List ℤ))) (e : List (List ℤ)) (a : ℕ) : List ℤ :=
  (List.range e.length).foldr
    (fun j acc => IPoly.add (IPoly.smul (entU U 0 a (j + 2)) (e.getD j [])) acc) []

theorem ev_inner {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) {d : ℕ} {Rn Rd : ℤ}
    (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) {a1 a2 : Bool} {t : ℝ}
    (h1 : RampOK a1 (1 / 2) t) (h2 : RampOK a2 (R / 2) t) (u v : ℝ) :
    (sig d Rd : ℝ) * q * bil (Jstar0Of q d U) (![1, u] + ![1, v]) (VB d R 0 t) =
      2 * IPoly.ev (rrow U (vlist d Rn Rd 0 a1 a2) 0) t +
        (u + v) * IPoly.ev (rrow U (vlist d Rn Rd 0 a1 a2) 1) t := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [rrow, IPoly.ev_foldr_add, IPoly.sum_map_range, length_vlist, IPoly.ev_smul, bil,
    Fin.sum_univ_two, Jstar0Of, Matrix.of_apply, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (entU U 0 0 (j + 2) : ℝ) *
      IPoly.ev ((vlist d Rn Rd 0 a1 a2).getD j []) t),
    ← Fin.sum_univ_eq_sum_range (fun j => (entU U 0 1 (j + 2) : ℝ) *
      IPoly.ev ((vlist d Rn Rd 0 a1 a2).getD j []) t)]
  simp only [ev_vlist hRd hR 0 h1 h2, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-! ### `H_m(x, y, z)` as a sum of products -/

/-- The coefficients of `m! H_m = Σⱼ Hcoⱼ s^(m-2j) wʲ`, `s = z - xy`, `w = (1 - x²)(1 - y²)`. -/
def Hco : ℕ → List ℤ
  | 0 => [1]
  | 1 => [1]
  | m + 2 => IPoly.add (IPoly.smul (2 * m + 3) (Hco (m + 1)))
      (0 :: IPoly.smul (-((m : ℤ) + 1) ^ 2) (Hco m))

/-- `Σⱼ Aⱼ s^(m-2j) wʲ`. -/
noncomputable def ev2 : List ℤ → ℝ → ℝ → ℕ → ℝ
  | [], _, _, _ => 0
  | a :: L, s, w, m => a * s ^ m + w * ev2 L s w (m - 2)

theorem ev2_add (s w : ℝ) : ∀ (A B : List ℤ) (m : ℕ),
    ev2 (IPoly.add A B) s w m = ev2 A s w m + ev2 B s w m
  | [], B, m => by simp [IPoly.add, ev2]
  | a :: A, [], m => by simp [IPoly.add, ev2]
  | a :: A, b :: B, m => by
    simp only [IPoly.add, ev2, ev2_add s w A B]; push_cast; ring

theorem ev2_smul (s w : ℝ) (c : ℤ) : ∀ (A : List ℤ) (m : ℕ),
    ev2 (IPoly.smul c A) s w m = c * ev2 A s w m
  | [], m => by simp [IPoly.smul, ev2]
  | a :: A, m => by
    have := ev2_smul s w c A (m - 2)
    simp only [IPoly.smul, List.map_cons, ev2] at this ⊢
    rw [this]; push_cast; ring

theorem ev2_succ (s w : ℝ) : ∀ (A : List ℤ) (m : ℕ), A.length ≤ m / 2 + 1 →
    s * ev2 A s w m = ev2 A s w (m + 1)
  | [], m, _ => by simp [ev2]
  | [a], m, _ => by simp [ev2]; ring
  | a :: b :: A, m, h => by
    have hm : 2 ≤ m := by simp at h; omega
    have ih := ev2_succ s w (b :: A) (m - 2) (by simp at h ⊢; omega)
    rw [show ev2 (a :: b :: A) s w (m + 1) = a * s ^ (m + 1) + w * ev2 (b :: A) s w (m + 1 - 2)
        from rfl, show m + 1 - 2 = m - 2 + 1 by omega, ← ih,
      show ev2 (a :: b :: A) s w m = a * s ^ m + w * ev2 (b :: A) s w (m - 2) from rfl]
    ring

theorem length_Hco : ∀ m, (Hco m).length = m / 2 + 1
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [Hco, IPoly.length_add, IPoly.smul, List.length_map, List.length_cons, IPoly.smul,
      List.length_map, length_Hco (m + 1), length_Hco m]
    omega

theorem Hk_Hco (x y z : ℝ) : ∀ m, (m.factorial : ℝ) * Hk m x y z =
    ev2 (Hco m) (z - x * y) ((1 - x ^ 2) * (1 - y ^ 2)) m
  | 0 => by simp [Hk, Hco, ev2]
  | 1 => by simp [Hk, Hco, ev2]
  | m + 2 => by
    have e1 := Hk_Hco x y z (m + 1)
    have e0 := Hk_Hco x y z m
    rw [Hco, ev2_add, ev2_smul, ev2, ev2_smul, Nat.add_sub_cancel,
      ← ev2_succ _ _ _ _ (by rw [length_Hco]), ← e1, ← e0, Hk, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem ev2_eq_sum (s w : ℝ) : ∀ (A : List ℤ) (m : ℕ),
    ev2 A s w m = ∑ j ∈ range A.length, (A.getD j 0 : ℝ) * s ^ (m - 2 * j) * w ^ j
  | [], m => by simp [ev2]
  | a :: A, m => by
    rw [ev2, ev2_eq_sum s w A (m - 2), List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.mul_zero, Nat.sub_zero, pow_zero,
      mul_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show m - 2 * (j + 1) = m - 2 - 2 * j by omega]
    ring

/-- `m! H_m(x, y, z)` as a sum of products: `s^i = (z - xy)^i` expanded binomially. -/
def hT (m : ℕ) : List Term :=
  (List.range (Hco m).length).flatMap fun j => (List.range (m - 2 * j + 1)).map fun r =>
    ((Hco m).getD j 0 * ((m - 2 * j).choose r : ℤ) * (-1) ^ r,
      IPoly.mul (IPoly.pow [0, 1] r) (IPoly.pow [1, 0, -1] j),
      IPoly.mul (IPoly.pow [0, 1] r) (IPoly.pow [1, 0, -1] j), IPoly.pow [0, 1] (m - 2 * j - r))

theorem ev_hT (m : ℕ) (x y z : ℝ) :
    Terms.ev (hT m) ![x, y, z] = (m.factorial : ℝ) * Hk m x y z := by
  rw [Hk_Hco, ev2_eq_sum, hT, Terms.ev_flatMap, IPoly.sum_map_range]
  refine sum_congr rfl fun j _ => ?_
  rw [Terms.ev, List.map_map, IPoly.sum_map_range, show z - x * y = -(x * y) + z by ring, add_pow,
    mul_sum, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  simp only [Function.comp, ev_term, IPoly.ev_mul, IPoly.ev_pow, IPoly.ev_cons, IPoly.ev_nil]
  rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
  push_cast
  ring

/-! ### `C(x, y, z)` as a sum of products -/

/-- The terms `e_i(x) (J̄_m f)_i(y)`. -/
def bilT (U : List (List (List ℤ))) (m : ℕ) (e f : List (List ℤ)) : List Term :=
  (List.range e.length).map fun i => (1, e.getD i [], wv U m f i, [1])

/-- `sig² q d! C(x, y, z)` for `x` on a piece with ramp flags `fx`, `y` with `fy`. -/
def cT (U : List (List (List ℤ))) (d : ℕ) (Rn Rd : ℤ) (fx fy : List Bool) : List Term :=
  (List.range (d + 1)).flatMap fun m => Terms.smul ((d.factorial / m.factorial : ℕ) : ℤ)
    (Terms.mulT (hT m) (bilT U m (vlist d Rn Rd m (fx.getD 0 false) (fx.getD 1 false))
      (vlist d Rn Rd m (fy.getD 0 false) (fy.getD 1 false))))

theorem ev_cT {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) (d : ℕ) {Rn Rd : ℤ}
    (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) {fx fy : List Bool} {x y : ℝ}
    (hx : SOK fx R x) (hy : SOK fy R y) (z : ℝ) :
    Terms.ev (cT U d Rn Rd fx fy) ![x, y, z] =
      (sig d Rd : ℝ) ^ 2 * q * d.factorial * (tripleOfInt q d R U).C x y z := by
  rw [cT, Terms.ev_flatMap, IPoly.sum_map_range, tripleOfInt_C, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have hb := sum_bil hq (entJ U m)
    (fun i => IPoly.ev ((vlist d Rn Rd m (fx.getD 0 false) (fx.getD 1 false)).getD i []) x)
    (fun i => IPoly.ev ((vlist d Rn Rd m (fy.getD 0 false) (fy.getD 1 false)).getD i []) y) _ _ _
    (ev_vlist hRd hR m (hx 0 (by norm_num)) (hx 1 (by norm_num)))
    (ev_vlist hRd hR m (hy 0 (by norm_num)) (hy 1 (by norm_num)))
  have hf : ((d.factorial / m.factorial : ℕ) : ℝ) * m.factorial = d.factorial := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hmd)]
  have e : ∀ i ∈ range (sizeB d m), (Function.comp (fun t => Term.ev t ![x, y, z]) fun i =>
      ((1 : ℤ), (vlist d Rn Rd m (fx.getD 0 false) (fx.getD 1 false)).getD i [],
        wv U m (vlist d Rn Rd m (fy.getD 0 false) (fy.getD 1 false)) i, ([1] : List ℤ))) i =
      ∑ j ∈ range (sizeB d m), (entJ U m i j : ℝ) *
        IPoly.ev ((vlist d Rn Rd m (fx.getD 0 false) (fx.getD 1 false)).getD i []) x *
        IPoly.ev ((vlist d Rn Rd m (fy.getD 0 false) (fy.getD 1 false)).getD j []) y := by
    intro i _
    rw [Function.comp_apply, ev_term, ev_wv, length_vlist, mul_sum]
    simp only [IPoly.ev_cons, IPoly.ev_nil, Int.cast_one, one_mul, mul_zero, add_zero, mul_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Terms.ev_smul, Terms.ev_mulT, ev_hT, bilT, Terms.ev, List.map_map, IPoly.sum_map_range,
    length_vlist, Finset.sum_congr rfl e, hb, JbOf, Int.cast_natCast, ← hf]
  ring

/-! ### The triple test -/

/-- `Θ₃ (S(x) + S(y) + S(z) - C(x, y, z) - C(x, z, y) - C(y, z, x))`, `Θ₃ = q sig² sigS d!`, for
`x, y, z` on pieces with ramp flags `fx`, `fy`, `fz`. -/
def mixTriple (U : List (List (List ℤ))) (P : List ℤ) (d : ℕ) (Rn Rd : ℤ) (fx fy fz : List Bool) :
    List Term :=
  [(sig d Rd ^ 2 * (d.factorial : ℤ), sP P Rn Rd fx, [1], [1]),
    (sig d Rd ^ 2 * (d.factorial : ℤ), [1], sP P Rn Rd fy, [1]),
    (sig d Rd ^ 2 * (d.factorial : ℤ), [1], [1], sP P Rn Rd fz)] ++
  Terms.smul (-sigS (P.length - 5) Rd) (cT U d Rn Rd fx fy ++ Terms.permYZ (cT U d Rn Rd fx fz) ++
    Terms.permCyc (cT U d Rn Rd fy fz))

theorem ev_mixTriple {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) (P : List ℤ) (d : ℕ)
    {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) {fx fy fz : List Bool} {x y z : ℝ}
    (hx : SOK fx R x) (hy : SOK fy R y) (hz : SOK fz R z) :
    Terms.ev (mixTriple U P d Rn Rd fx fy fz) ![x, y, z] =
      (q * (sig d Rd : ℝ) ^ 2 * sigS (P.length - 5) Rd * d.factorial) *
        (Sfun q P R x + Sfun q P R y + Sfun q P R z - ((tripleOfInt q d R U).C x y z +
          (tripleOfInt q d R U).C x z y + (tripleOfInt q d R U).C y z x)) := by
  rw [mixTriple, Terms.ev_append, Terms.ev_smul, Terms.ev_append, Terms.ev_append,
    Terms.ev_permYZ, Terms.ev_permCyc, ev_cT hq U d hRd hR hx hy, ev_cT hq U d hRd hR hx hz,
    ev_cT hq U d hRd hR hy hz]
  simp only [Terms.ev_cons, Terms.ev_nil, ev_term, ev_sP hq P hRd hR hx, ev_sP hq P hRd hR hy,
    ev_sP hq P hRd hR hz, IPoly.ev_cons, IPoly.ev_nil]
  push_cast
  ring

/-- The Gram determinant `1 + 2xyz - x² - y² - z²` as a sum of products. -/
def gramT : List Term :=
  [(1, [1], [1], [1]), (-1, [0, 0, 1], [1], [1]), (-1, [1], [0, 0, 1], [1]),
    (-1, [1], [1], [0, 0, 1]), (2, [0, 1], [0, 1], [0, 1])]

theorem ev_gramT (x y z : ℝ) :
    Terms.ev gramT ![x, y, z] = 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 := by
  simp [Terms.ev, gramT, Term.ev, Term.fac, IPoly.ev, Fin.prod_univ_three]
  ring

/-! ### The pair test -/

/-- `q Gn² F(δ_h)`, `q Gn² F(δ_k)`, `δ_h · q Gn² Q(δ_k)`, `δ_k · q Gn² Q(δ_h)`, times `Gn`. -/
def fqT (fq : List ℤ) (G Rd : ℤ) : List Term :=
  [(G, FL (fq.getD 0 0) (fq.getD 1 0) G Rd, [1], [1]),
   (G, [1], FL (fq.getD 0 0) (fq.getD 1 0) G Rd, [1]),
    (1, tauL Rd, FL (fq.getD 2 0) (fq.getD 3 0) G Rd, [1]),
    (1, FL (fq.getD 2 0) (fq.getD 3 0) G Rd, tauL Rd, [1])]

theorem ev_fqT {q : ℕ} (hq : 0 < q) (fq : List ℤ) {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ}
    (hR : R = Rn / Rd) (hG : 0 < Gn Rn Rd) (hR2 : R ≤ 1.32) {h k : ℝ} (h2 : h ≤ 1.32)
    (k2 : k ≤ 1.32) (t : ℝ) :
    Terms.ev (fqT fq (Gn Rn Rd) Rd) ![h, k, t] = q * (Gn Rn Rd : ℝ) ^ 3 *
      (Ffun q (fq.getD 0 0) (fq.getD 1 0) (tauf R h) +
        Ffun q (fq.getD 0 0) (fq.getD 1 0) (tauf R k) +
        tauf R h * Ffun q (fq.getD 2 0) (fq.getD 3 0) (tauf R k) +
        tauf R k * Ffun q (fq.getD 2 0) (fq.getD 3 0) (tauf R h)) := by
  simp only [fqT, Terms.ev_cons, Terms.ev_nil, ev_term, ev_FL hq _ _ hRd hR hG hR2 h2,
    ev_FL hq _ _ hRd hR hG hR2 k2, ev_tauL hRd hR hG hR2 h2, ev_tauL hRd hR hG hR2 k2,
    IPoly.ev_cons, IPoly.ev_nil]
  push_cast
  ring

/-- `Θa Δ(h, k, t)` in case (a), `Θa = 2 q sig² sigS Gn³`, `Δ = mixedExtra` with `μ = 1`,
`W = N`, on a cosine piece with ramp flags `fl`. -/
def deltaA (U : List (List (List ℤ))) (P fq : List ℤ) (d N : ℕ) (Rn Rd : ℤ) (fl : List Bool) :
    List Term :=
  [(2 * sigS (P.length - 5) Rd * Gn Rn Rd ^ 3, [1], [1],
      cdiag U d Rn Rd (fl.getD 0 false) (fl.getD 1 false)),
    (2 * sig d Rd * sigS (P.length - 5) Rd * Gn Rn Rd ^ 2, [1], [1],
      IPoly.smul (2 * Gn Rn Rd) (rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 0)),
    (2 * sig d Rd * sigS (P.length - 5) Rd * Gn Rn Rd ^ 2, tauL Rd, [1],
      rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 1),
    (2 * sig d Rd * sigS (P.length - 5) Rd * Gn Rn Rd ^ 2, [1], tauL Rd,
      rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 1),
    (2 * sig d Rd * sig d Rd * Gn Rn Rd ^ 3 * ((N : ℤ) - 2), [1], [1], sP P Rn Rd fl)] ++
  Terms.smul (sig d Rd * sig d Rd * sigS (P.length - 5) Rd) (fqT fq (Gn Rn Rd) Rd)

/-- The scale `Θa = 2 q sig² sigS Gn³` of `deltaA`. -/
def thetaA (q d : ℕ) (P : List ℤ) (Rn Rd : ℤ) : ℤ :=
  2 * q * sig d Rd * sig d Rd * sigS (P.length - 5) Rd * Gn Rn Rd ^ 3

theorem ev_deltaA {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) (P fq : List ℤ) (d N : ℕ)
    {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) (hG : 0 < Gn Rn Rd) (hR2 : R ≤ 1.32)
    {fl : List Bool} {h k t : ℝ} (h2 : h ≤ 1.32) (k2 : k ≤ 1.32) (ht : SOK fl R t) :
    Terms.ev (deltaA U P fq d N Rn Rd fl) ![h, k, t] = thetaA q d P Rn Rd *
      mixedExtra (tripleOfInt q d R U) (Sfun q P R) (Ffun q (fq.getD 0 0) (fq.getD 1 0))
        (Ffun q (fq.getD 2 0) (fq.getD 3 0)) (fun _ => 1) (tauf R) (xif R) N h k t := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs : (sig d Rd : ℝ) ≠ 0 := by
    have : 0 < sig d Rd := by unfold sig; positivity
    exact_mod_cast this.ne'
  have hin := ev_inner hq U (d := d) hRd hR (ht 0 (by norm_num)) (ht 1 (by norm_num))
    (tauf R h) (tauf R k)
  have hb : bil (Jstar0Of q d U) (xif R h + xif R k) (VB d R 0 t) =
      (2 * IPoly.ev (rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 0) t +
        (tauf R h + tauf R k) *
          IPoly.ev (rrow U (vlist d Rn Rd 0 (fl.getD 0 false) (fl.getD 1 false)) 1) t) /
        (sig d Rd * q) := by
    rw [← hin, xif, xif]
    field_simp
  rw [deltaA, Terms.ev_append, Terms.ev_smul, ev_fqT hq fq hRd hR hG hR2 h2 k2]
  simp only [Terms.ev_cons, Terms.ev_nil, ev_term, ev_tauL hRd hR hG hR2 h2,
    ev_tauL hRd hR hG hR2 k2, ev_cdiag hq U hRd hR (ht 0 (by norm_num)) (ht 1 (by norm_num)),
    ev_sP hq P hRd hR ht, IPoly.ev_smul, IPoly.ev_cons, IPoly.ev_nil]
  simp only [mixedExtra, thetaA]
  erw [hb]
  push_cast
  field_simp
  ring

/-- The pair test's terms: `Θ · kTermsG ++ (-27720 q) h⁴ k⁴ D` for the terms `D` of `Θ Δ`. -/
def mixPair (q : ℕ) (mats : List (List (List ℤ))) (Θ : ℤ) (D : List Term) : List Term :=
  Terms.smul Θ (kTermsG mats) ++ D.map fun t =>
    (-27720 * (q : ℤ) * t.1, IPoly.mul t.2.1 [0, 0, 0, 0, 1],
      IPoly.mul t.2.2.1 [0, 0, 0, 0, 1], t.2.2.2)

theorem ev_mixPair {q : ℕ} (hq : 0 < q) {mats : List (List (List ℤ))} (hp : mats.length ≤ 11)
    (hl : 1 ≤ (mats.getD 0 []).length) (Θ : ℤ) (D : List Term) {h k t X : ℝ} (hh : 0 < h)
    (hk : 0 < k) (hD : Terms.ev D ![h, k, t] = Θ * X) :
    Terms.ev (mixPair q mats Θ D) ![h, k, t] =
      -(27720 * q * Θ) * (h ^ 4 * k ^ 4) *
        ((radialOfInt q mats).K (h ^ 2 - 1) (k ^ 2 - 1) t + X) := by
  have e : Terms.ev (D.map fun t =>
      (-27720 * (q : ℤ) * t.1, IPoly.mul t.2.1 [0, 0, 0, 0, 1], IPoly.mul t.2.2.1 [0, 0, 0, 0, 1],
        t.2.2.2)) ![h, k, t] = -(27720 * q) * (h ^ 4 * k ^ 4) * Terms.ev D ![h, k, t] := by
    rw [Terms.ev, Terms.ev, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
    obtain ⟨c, a, b, w⟩ := u
    simp only [Function.comp, ev_term, IPoly.ev_mul, IPoly.ev_cons, IPoly.ev_nil]
    push_cast
    ring
  rw [mixPair, Terms.ev_append, Terms.ev_smul, ev_kTermsG, ev_kTerms hq hp hl hh hk, e, hD]
  ring

/-! ### Large charts: the binding and the tree in separate declarations -/

/-- `Terms.acceptsD` without the tree check: the layout, the factor sizes and the root bounds. -/
def Terms.bindsD (c : Cfg) (x y kp kg FP FG : ℕ) (a b e : Axis) (P G : List Term) : Bool :=
  decide c.Good && a.ok && b.ok && e.ok && Terms.short a b e P && Terms.short a b e G &&
    Terms.fits c (Terms.homT a b e P) && Terms.fits c (Terms.homT a b e G) && c.okB x &&
    c.okB y && bindLoD c x kp FP (Terms.conv c (Terms.homT a b e P)) &&
    bindUp c y kg FG (Terms.conv c (Terms.homT a b e G))

theorem Terms.acceptsD_of_bindsD {c : Cfg} {t : Tree} {x y kp kg FP FG : ℕ} {a b e : Axis}
    {P G : List Term} (h1 : Terms.bindsD c x y kp kg FP FG a b e P G = true)
    (h2 : check c t x y = true) : Terms.acceptsD c t x y kp kg FP FG a b e P G = true := by
  rw [Terms.bindsD] at h1
  rw [Terms.acceptsD, h1, h2]
  rfl

/-- A tree whose leaves `.M k 0` are holes (a leaf `.M _ 0` never passes `check`), filled by the
`k`-th tree of `S`. -/
def fillT (S : List Tree) : Tree → Tree
  | .M k 0 => S.getD k .P
  | .node a l r => .node a (fillT S l) (fillT S r)
  | t => t

/-- `check` up to the holes, where the data must be the `k`-th pair of `H`. -/
def checkCut (c : Cfg) (H : List (ℕ × ℕ)) : Tree → ℕ → ℕ → Bool
  | .M k 0, x, y => decide (H[k]? = some (x, y))
  | .node a l r, x, y =>
      checkCut c H l (halve c a 0 false x) (halve c a 0 true y) &&
      checkCut c H r (halve c a 1 false x) (halve c a 1 true y)
  | t, x, y => check c t x y

theorem check_fill {c : Cfg} {H : List (ℕ × ℕ)} {S : List Tree} (hl : S.length = H.length)
    (hS : ∀ k < S.length, check c (S.getD k .P) (H.getD k (0, 0)).1 (H.getD k (0, 0)).2 = true) :
    ∀ (t : Tree) (x y : ℕ), checkCut c H t x y = true → check c (fillT S t) x y = true
  | .P, x, y, h => h
  | .G, x, y, h => h
  | .M k (den + 1), x, y, h => h
  | .M k 0, x, y, h => by
    have e : H[k]? = some (x, y) := of_decide_eq_true h
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 e
    have := hS k (by omega)
    have e' : H.getD k (0, 0) = (x, y) := by rw [List.getD_eq_getElem?_getD, e]; rfl
    rw [e'] at this
    exact this
  | .node a l r, x, y, h => by
    simp only [checkCut, Bool.and_eq_true] at h
    simp only [fillT, check, Bool.and_eq_true]
    exact ⟨check_fill hl hS l _ _ h.1, check_fill hl hS r _ _ h.2⟩

end D4Packing.Reduction
