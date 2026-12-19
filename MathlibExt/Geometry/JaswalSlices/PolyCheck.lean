/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.Weights

/-!
# A checked normal form for Jaswal's file polynomials

Jaswal's files write a polynomial as a list of monomials `(c, e₁, …, e_m)` (`SPoly`), read by
`pev`. This file gives a small polynomial arithmetic on that form with its correctness in
`MvPolynomial σ ℚ`, so that an identity between file polynomials can be checked by kernel
evaluation of the normal forms:

* `addS`, `mulS`, `prodS`, `sumS`, `esymmS` (elementary symmetric functions by `combos`) with
  `pev_addS`, `pev_mulS`, `pev_prodS`, `pev_sumS`, `pev_esymmS` (exponent lists of the length of
  the variables, `WF`);
* `normS` (merge equal exponents, drop zero coefficients) with `pev_normS : pev (normS p) = pev p`
  for every `p`, whatever the order it produces;
* `weightOK_of_normS`: a weight `w` whose normal form is that of `c · E`, `c ≥ 0`, with `pev E` an
  allowed polynomial, passes `WeightOK`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files

open MvPolynomial SA

/-! ### Operations -/

/-- Sum of file polynomials. -/
def addS (p q : SPoly) : SPoly := p ++ q

/-- Product of file polynomials (exponents added componentwise). -/
def mulS (p q : SPoly) : SPoly :=
  p.flatMap fun a => q.map fun b => (a.1 * b.1, List.zipWith (· + ·) a.2 b.2)

/-- The constant `1` in `nv` variables. -/
def oneS (nv : ℕ) : SPoly := [(1, List.replicate nv 0)]

/-- Product of a list of file polynomials in `nv` variables. -/
def prodS (nv : ℕ) : List SPoly → SPoly
  | [] => oneS nv
  | p :: ps => mulS p (prodS nv ps)

/-- Sum of a list of file polynomials. -/
def sumS : List SPoly → SPoly
  | [] => []
  | p :: ps => addS p (sumS ps)

/-- The sublists of length `k`, in a fixed order. -/
def combos {α : Type*} : List α → ℕ → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: l, k + 1 => (combos l k).map (a :: ·) ++ combos l (k + 1)

/-- The `k`-th elementary symmetric function of file polynomials in `nv` variables. -/
def esymmS (nv : ℕ) (ls : List SPoly) (k : ℕ) : SPoly := sumS ((combos ls k).map (prodS nv))

/-- The order key of an exponent list (base 16; any key gives a correct `normS`, an injective
one a canonical one). -/
def expKey (e : List ℕ) : ℕ := e.foldl (fun a d => a * 16 + d) 0

/-- Merge two polynomials (increasing in `expKey`), adding the terms of equal exponents; out of
fuel it appends. -/
def mergeS : ℕ → SPoly → SPoly → SPoly
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, x :: a, [] => x :: a
  | n + 1, x :: a, y :: b =>
    if x.2 = y.2 then (x.1 + y.1, x.2) :: mergeS n a b
    else if expKey x.2 < expKey y.2 then x :: mergeS n a (y :: b) else y :: mergeS n (x :: a) b

/-- One pass of merge sort: merge neighbouring runs. -/
def mergePairs : List SPoly → List SPoly
  | a :: b :: r => mergeS (a.length + b.length) a b :: mergePairs r
  | l => l

/-- Merge sort passes on a list of runs; out of fuel it concatenates the runs. -/
def sortRuns : ℕ → List SPoly → SPoly
  | _, [] => []
  | _, [a] => a
  | 0, l => sumS l
  | n + 1, l => sortRuns n (mergePairs l)

/-- The normal form: sorted by `expKey` (bottom-up merge sort, `O(n log n)`), equal exponents
merged, zero coefficients dropped. -/
def normS (p : SPoly) : SPoly :=
  (sortRuns 64 (p.map fun m => [m])).filter fun m => m.1 ≠ 0

/-- Every exponent list has length `nv`. -/
def WF (nv : ℕ) (p : SPoly) : Prop := ∀ m ∈ p, m.2.length = nv

/-! ### Evaluation as a sum -/

variable {σ : Type}

/-- The monomial of exponents `e` at the variables `xs`. -/
noncomputable def monoP (xs : List (MvPolynomial σ ℚ)) (e : List ℕ) : MvPolynomial σ ℚ :=
  (xs.zip e).foldl (fun m xe => m * spow xe.1 xe.2) (ofRat 1)

lemma spow_eq (x : MvPolynomial σ ℚ) : ∀ n, spow x n = x ^ n
  | 0 => by simp [spow, ofRat]
  | n + 1 => by rw [spow, spow_eq x n, pow_succ]

lemma foldl_mono_mul (a : MvPolynomial σ ℚ) : ∀ (l : List (MvPolynomial σ ℚ × ℕ)),
    l.foldl (fun m xe => m * spow xe.1 xe.2) a =
      a * l.foldl (fun m xe => m * spow xe.1 xe.2) 1
  | [] => by simp
  | b :: l => by
    simp only [List.foldl_cons]
    rw [foldl_mono_mul (a * _) l, foldl_mono_mul (1 * _) l]
    ring

lemma monoP_nil (e : List ℕ) : monoP ([] : List (MvPolynomial σ ℚ)) e = 1 := by
  simp [monoP, ofRat]

lemma monoP_cons (x : MvPolynomial σ ℚ) (xs : List (MvPolynomial σ ℚ)) (a : ℕ) (e : List ℕ) :
    monoP (x :: xs) (a :: e) = x ^ a * monoP xs e := by
  simp only [monoP, List.zip_cons_cons, List.foldl_cons]
  rw [foldl_mono_mul, foldl_mono_mul (ofRat 1)]
  simp [ofRat, spow_eq]

lemma monoP_zipWith : ∀ (xs : List (MvPolynomial σ ℚ)) (e f : List ℕ),
    e.length = xs.length → f.length = xs.length →
      monoP xs (List.zipWith (· + ·) e f) = monoP xs e * monoP xs f
  | [], _, _, _, _ => by simp [monoP_nil]
  | x :: xs, a :: e, b :: f, he, hf => by
    simp only [List.length_cons, add_left_inj] at he hf
    rw [List.zipWith_cons_cons, monoP_cons, monoP_cons, monoP_cons,
      monoP_zipWith xs e f he hf, pow_add]
    ring
  | _ :: _, [], _, he, _ => by simp at he
  | _ :: _, _ :: _, [], _, hf => by simp at hf

lemma foldl_pev_add (xs : List (MvPolynomial σ ℚ)) : ∀ (p : SPoly) (a : MvPolynomial σ ℚ),
    p.foldl (fun acc ce =>
        acc + ofRat ce.1 * (xs.zip ce.2).foldl (fun m xe => m * spow xe.1 xe.2) (ofRat 1)) a =
      a + (p.map fun ce => C ce.1 * monoP xs ce.2).sum
  | [], a => by simp
  | ce :: p, a => by
    rw [List.foldl_cons, foldl_pev_add xs p, List.map_cons, List.sum_cons]
    simp only [monoP, ofRat]
    ring

lemma pev_eq_sum (p : SPoly) (xs : List (MvPolynomial σ ℚ)) :
    pev p xs = (p.map fun ce => C ce.1 * monoP xs ce.2).sum := by
  unfold pev
  rw [foldl_pev_add]
  simp [ofRat]

/-! ### Correctness of the operations -/

lemma pev_addS (p q : SPoly) (xs : List (MvPolynomial σ ℚ)) :
    pev (addS p q) xs = pev p xs + pev q xs := by
  simp [pev_eq_sum, addS]

lemma pev_mulS (p q : SPoly) (xs : List (MvPolynomial σ ℚ)) (hp : WF xs.length p)
    (hq : WF xs.length q) : pev (mulS p q) xs = pev p xs * pev q xs := by
  induction p with
  | nil => simp [mulS, pev_eq_sum]
  | cons a p ih =>
    have hp' : WF xs.length p := fun m hm => hp m (List.mem_cons_of_mem _ hm)
    have e : mulS (a :: p) q =
        addS (q.map fun b => (a.1 * b.1, List.zipWith (· + ·) a.2 b.2)) (mulS p q) := by
      simp [mulS, addS]
    rw [e, pev_addS, ih hp', pev_eq_sum (a :: p), List.map_cons, List.sum_cons, add_mul,
      ← pev_eq_sum p]
    congr 1
    rw [pev_eq_sum, pev_eq_sum q, ← List.sum_map_mul_left, List.map_map]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    simp only [Function.comp_apply, map_mul]
    rw [monoP_zipWith xs a.2 b.2 (hp a (by simp)) (hq b hb)]
    ring

lemma WF_mulS {nv : ℕ} {p q : SPoly} (hp : WF nv p) (hq : WF nv q) : WF nv (mulS p q) := by
  intro m hm
  simp only [mulS, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := hm
  simp [List.length_zipWith, hp a ha, hq b hb]

lemma WF_addS {nv : ℕ} {p q : SPoly} (hp : WF nv p) (hq : WF nv q) : WF nv (addS p q) := by
  intro m hm
  rcases List.mem_append.1 hm with h | h
  exacts [hp m h, hq m h]

lemma WF_oneS (nv : ℕ) : WF nv (oneS nv) := by
  intro m hm
  simp only [oneS, List.mem_singleton] at hm
  subst hm; simp

lemma pev_oneS (xs : List (MvPolynomial σ ℚ)) : pev (oneS xs.length) xs = 1 := by
  rw [pev_eq_sum]
  simp only [oneS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one,
    one_mul]
  induction xs with
  | nil => simp [monoP_nil]
  | cons x xs ih => rw [List.length_cons, List.replicate_succ, monoP_cons, ih, pow_zero, one_mul]

lemma WF_prodS (nv : ℕ) : ∀ (ls : List SPoly), (∀ p ∈ ls, WF nv p) → WF nv (prodS nv ls)
  | [], _ => WF_oneS nv
  | p :: ps, h => WF_mulS (h p (by simp)) (WF_prodS nv ps fun q hq => h q (by simp [hq]))

lemma pev_prodS (xs : List (MvPolynomial σ ℚ)) : ∀ (ls : List SPoly),
    (∀ p ∈ ls, WF xs.length p) → pev (prodS xs.length ls) xs = (ls.map (pev · xs)).prod
  | [], _ => by simp [prodS, pev_oneS]
  | p :: ps, h => by
    rw [prodS, pev_mulS _ _ _ (h p (by simp)) (WF_prodS _ ps fun q hq => h q (by simp [hq])),
      pev_prodS xs ps fun q hq => h q (by simp [hq])]
    simp

lemma pev_sumS (xs : List (MvPolynomial σ ℚ)) : ∀ (ls : List SPoly),
    pev (sumS ls) xs = (ls.map (pev · xs)).sum
  | [] => by simp [sumS, pev_eq_sum]
  | p :: ps => by rw [sumS, pev_addS, pev_sumS xs ps]; simp

lemma combos_map {α β : Type*} (f : α → β) : ∀ (l : List α) (k : ℕ),
    combos (l.map f) k = (combos l k).map (List.map f)
  | _, 0 => by simp [combos]
  | [], _ + 1 => by simp [combos]
  | a :: l, k + 1 => by
    simp only [List.map_cons, combos, List.map_append, List.map_map, combos_map f l]
    rfl

lemma mem_combos_sub {α : Type*} : ∀ (l : List α) (k : ℕ), ∀ t ∈ combos l k, ∀ x ∈ t, x ∈ l
  | _, 0, t, ht, x, hx => by simp [combos] at ht; simp [ht] at hx
  | [], _ + 1, t, ht, _, _ => by simp [combos] at ht
  | a :: l, k + 1, t, ht, x, hx => by
    simp only [combos, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ht
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (mem_combos_sub l k t' ht' x hx)
    · exact List.mem_cons_of_mem _ (mem_combos_sub l (k + 1) t ht x hx)

lemma esymm_coe_combos {R : Type*} [CommSemiring R] : ∀ (l : List R) (k : ℕ),
    Multiset.esymm (l : Multiset R) k = ((combos l k).map List.prod).sum
  | l, 0 => by simp [combos]
  | [], k + 1 => by simp [combos, Multiset.esymm, Multiset.powersetCard_zero_right]
  | a :: l, k + 1 => by
    have h := esymm_coe_combos l k
    have h1 := esymm_coe_combos l (k + 1)
    simp only [Multiset.esymm] at h h1 ⊢
    rw [← Multiset.cons_coe, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, h1]
    simp only [combos, List.map_append, List.sum_append, List.map_map]
    rw [add_comm]
    congr 1
    have : (Multiset.prod ∘ Multiset.cons a) = fun s : Multiset R => a * s.prod := by
      funext s; simp
    rw [this, Multiset.sum_map_mul_left, h]
    simp [Function.comp_def, List.sum_map_mul_left]

lemma pev_esymmS (xs : List (MvPolynomial σ ℚ)) (ls : List SPoly) (k : ℕ)
    (h : ∀ p ∈ ls, WF xs.length p) :
    pev (esymmS xs.length ls k) xs =
      Multiset.esymm ((ls.map (pev · xs) : List _) : Multiset _) k := by
  rw [esymmS, pev_sumS, esymm_coe_combos, combos_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply]
  exact pev_prodS xs t fun p hp => h p (mem_combos_sub ls k t ht p hp)

/-! ### The normal form -/

lemma pev_mergeS (xs : List (MvPolynomial σ ℚ)) : ∀ (n : ℕ) (a b : SPoly),
    pev (mergeS n a b) xs = pev a xs + pev b xs
  | 0, a, b => by rw [mergeS, ← addS, pev_addS]
  | _ + 1, [], b => by simp [mergeS, pev_eq_sum]
  | _ + 1, x :: a, [] => by simp [mergeS, pev_eq_sum]
  | n + 1, x :: a, y :: b => by
    unfold mergeS
    split_ifs with h1 h2
    · have h := pev_mergeS xs n a b
      simp only [pev_eq_sum, List.map_cons, List.sum_cons, map_add] at h ⊢
      rw [h, h1]; ring
    · have h := pev_mergeS xs n a (y :: b)
      simp only [pev_eq_sum, List.map_cons, List.sum_cons] at h ⊢
      rw [h]; ring
    · have h := pev_mergeS xs n (x :: a) b
      simp only [pev_eq_sum, List.map_cons, List.sum_cons] at h ⊢
      rw [h]; ring

lemma pev_mergePairs (xs : List (MvPolynomial σ ℚ)) : ∀ l : List SPoly,
    ((mergePairs l).map (pev · xs)).sum = (l.map (pev · xs)).sum
  | a :: b :: r => by
    rw [mergePairs, List.map_cons, List.sum_cons, pev_mergeS, pev_mergePairs xs r]
    simp [add_assoc]
  | [] => rfl
  | [_] => rfl

lemma pev_sortRuns (xs : List (MvPolynomial σ ℚ)) : ∀ (n : ℕ) (l : List SPoly),
    pev (sortRuns n l) xs = (l.map (pev · xs)).sum
  | _, [] => by simp [sortRuns, pev_eq_sum]
  | _, [a] => by simp [sortRuns]
  | 0, a :: b :: r => by rw [sortRuns, pev_sumS] <;> simp
  | n + 1, a :: b :: r => by
    rw [sortRuns, pev_sortRuns xs n, pev_mergePairs] <;> simp

lemma pev_map_singleton (xs : List (MvPolynomial σ ℚ)) (p : SPoly) :
    ((p.map fun m => [m]).map (pev · xs)).sum = pev p xs := by
  rw [pev_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp [pev_eq_sum]

lemma pev_filter_ne_zero (xs : List (MvPolynomial σ ℚ)) : ∀ p : SPoly,
    pev (p.filter fun m => m.1 ≠ 0) xs = pev p xs
  | [] => rfl
  | m :: p => by
    have ih := pev_filter_ne_zero xs p
    rw [pev_eq_sum, pev_eq_sum] at ih ⊢
    rw [List.filter_cons]
    split_ifs with h
    · rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    · simp only [decide_eq_true_eq, not_not] at h
      rw [ih, List.map_cons, List.sum_cons, h, map_zero, zero_mul, zero_add]

theorem pev_normS (p : SPoly) (xs : List (MvPolynomial σ ℚ)) : pev (normS p) xs = pev p xs := by
  rw [normS, pev_filter_ne_zero, pev_sortRuns, pev_map_singleton]

/-- A weight whose normal form is that of `c · E`, `c ≥ 0`, with `pev E` allowed, passes
`WeightOK`. -/
theorem weightOK_of_normS {allowed : List (MvPolynomial σ ℚ)} {xs : List (MvPolynomial σ ℚ)}
    {w E : SPoly} {g : MvPolynomial σ ℚ} {c : ℚ} (hc : 0 ≤ c) (hE : pev E xs = g)
    (hg : g ∈ allowed) (hn : normS w = normS (scaleS c E)) : WeightOK allowed (pev w xs) :=
  Or.inr ⟨c, hc, g, hg, by rw [← pev_normS w, hn, pev_normS, pev_scaleS, hE]⟩

end MathlibExt.Geometry.JaswalSlices
