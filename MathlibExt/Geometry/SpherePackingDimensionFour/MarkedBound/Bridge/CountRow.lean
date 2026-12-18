/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Zero
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Bounds
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CutCharts

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: a count on a pair row

A count (L) of Lemma C.3 with a constant coefficient `c₀ ≥ 0`,
`c₀ (J̄ − Σ_{i of class s} J(x_{i*}, u_i))`, whose pole `*` is alone in its class `p`, adds `c₀ J̄`
to the constant `C` of the identity (4.3) and `−c₀ N J(x, a)` to the pair rows of type `(s, p)`,
`N` the number of ordered pairs of that type. `markedData_count` adds it to any certificate that
meets `IsCertificateF`, `RowIdentity` and `DomainsContain` (for example the three parts of
`markedData_of0`), and asks the bounds of the new rows.

* `countRow`, `addCount`: the pair row with the count, and the list of rows with it.
* `sum_pairTuples_pole`: the pairs of type `(s, p)` are the `(i, *)` with `i` of class `s`.
* `pairMean_countRow`: the mean of the new row.
* `markedData_count`: `MarkedData` for `Υ + count`, `C + c₀ J̄` and the new rows.
* `rowsBounded_bound`: `RowsBounded` from `PairBound` and `TripleBound` of every row.
* `rowsBounded_count`: `RowsBounded` for the rows of a certificate given by data with a count
  `k [q < x]` on the pair rows of type `(s, p)`, from `PairBound` of the row up to the cosine `q`
  with bound `L` and on the whole cap with bound `L + k`.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit Charts
open scoped Classical

variable {C ι : Type} [Fintype ι]

/-- The pair row `ρ` with `k J(x, a)` subtracted. -/
noncomputable def countRow (k : ℝ) (J : ℝ → ℝ → ℝ) (ρ : PairRow C) : PairRow C :=
  ⟨ρ.r, ρ.s, fun y a b => ρ.R y a b - k * J y a, ρ.D, ρ.L⟩

/-- The rows `P` with `k J(x, a)` subtracted from the rows of type `(s, p)`. -/
noncomputable def addCount (P : List (PairRow C)) (s p : C) (k : ℝ) (J : ℝ → ℝ → ℝ) :
    List (PairRow C) :=
  P.map fun ρ => if ρ.r = s ∧ ρ.s = p then countRow k J ρ else ρ

theorem lsum_sub_mul {α : Type} (P : List α) (f g : α → ℝ) (K : ℝ) :
    (P.map fun a => f a - g a * K).sum = (P.map f).sum - (P.map g).sum * K := by
  induction P with
  | nil => simp
  | cons a P ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The ordered pairs of type `(s, p)`, when the pole is alone in its class `p ≠ s`, are the
pairs `(i, *)` with `i` of class `s`. -/
theorem sum_pairTuples_pole (S : System C ι) (pole : ι) (s : C) (hne : S.cls pole ≠ s)
    (huniq : ∀ j, S.cls j = S.cls pole → j = pole) (f : ι → ι → ℝ) :
    ∑ p ∈ S.pairTuples s (S.cls pole), f p.1 p.2 =
      ∑ i ∈ univ.filter (fun i => S.cls i = s), f i pole := by
  have e : S.pairTuples s (S.cls pole) =
      (univ.filter fun i => S.cls i = s).image fun i => (i, pole) := by
    ext ⟨i, j⟩
    simp only [System.pairTuples, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hi, hj⟩
      exact ⟨i, hi, rfl, (huniq j hj).symm⟩
    · rintro ⟨i', hi', rfl, rfl⟩
      refine ⟨fun h => hne ?_, hi', rfl⟩
      rw [← h]; exact hi'
  rw [e, sum_image fun a _ b _ h => (Prod.mk.inj h).1]

/-- The mean of a row with a count: the mean of the row less `c₀ Σ J`. -/
theorem pairMean_countRow (S : System C ι) (ρ : PairRow C) (c0 : ℝ) (J : ℝ → ℝ → ℝ)
    (x : ι → E4) (u : ι → ℝ) :
    S.pairMean (countRow (c0 * ((S.pairTuples ρ.r ρ.s).card : ℝ)) J ρ) x u =
      S.pairMean ρ x u - c0 * ∑ p ∈ S.pairTuples ρ.r ρ.s, J (inner ℝ (x p.1) (x p.2)) (u p.1) := by
  unfold System.pairMean countRow
  simp only
  rw [sum_sub_distrib, ← mul_sum, sub_div]
  congr 1
  by_cases h : ((S.pairTuples ρ.r ρ.s).card : ℝ) = 0
  · have h' : S.pairTuples ρ.r ρ.s = ∅ := by
      rw [← card_eq_zero]; exact_mod_cast h
    simp [h']
  · field_simp

/-- **A count on a pair row.** A certificate meeting `IsCertificateF`, `RowIdentity` and
`DomainsContain`, plus a count (L) with Lemma C.4 (b) and constant coefficient `c₀ ≥ 0` whose pole
is alone in its class `p`, gives `MarkedData` for `Υ + count`, constant `C + c₀ m` and the rows of
type `(s, p)` (exactly one in `P`) less `c₀ N [q < x]`, once these rows are bounded and
`C + c₀ m + Σ L < 0`. -/
theorem markedData_count [Fintype C] (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ)
    (P : List (PairRow C)) (T : List (TripleRow C))
    (hC : IsCertificateF S Υ) (hI : RowIdentity S Υ c P T) (hD : DomainsContain S P T)
    (pole : ι) (s : C) (α0 : ℝ) (hP : PoleCountOK S pole s α0) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (q : ℝ) (m : ℕ) (hct : D4Packing.Radial.CountTest q m α0)
    (huniq : ∀ j, S.cls j = S.cls pole → j = pole)
    (hone : (P.map fun ρ => if ρ.r = s ∧ ρ.s = S.cls pole then (1 : ℝ) else 0).sum = 1)
    (hR : RowsBounded
      (addCount P s (S.cls pole) (c0 * ((S.pairTuples s (S.cls pole)).card : ℝ)) (Jb q)) T)
    (hN : c + c0 * m + (P.map fun ρ => ρ.L).sum + (T.map fun ρ => ρ.L).sum < 0) :
    MarkedData S (fun x u => Υ x u + S.Count pole s m (Jb q) (fun _ => c0) x u) (c + c0 * m)
      (addCount P s (S.cls pole) (c0 * ((S.pairTuples s (S.cls pole)).card : ℝ)) (Jb q)) T := by
  set p := S.cls pole
  set k := c0 * ((S.pairTuples s p).card : ℝ)
  have hL : ((addCount P s p k (Jb q)).map fun ρ => ρ.L) = P.map fun ρ => ρ.L := by
    unfold addCount
    rw [List.map_map]
    refine List.map_congr_left fun ρ _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  have hrs : ∀ ρ' ∈ addCount P s p k (Jb q), ∃ ρ ∈ P, ρ'.r = ρ.r ∧ ρ'.s = ρ.s ∧ ρ'.D = ρ.D := by
    intro ρ' hρ'
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hρ'
    refine ⟨ρ, hρ, ?_⟩
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ⟨?_, hI.2.1, ?_⟩, ⟨?_, hD.2⟩, hR, ?_⟩
  · obtain ⟨ts, hts, hΥ⟩ := hC
    refine ⟨ts ++ [S.Count pole s m (Jb q) (fun _ => c0)], ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hts t ht
      · rw [List.mem_singleton.1 ht]
        exact IsTermF.countB pole s α0 hP (fun _ => c0) (Or.inl ⟨c0, hc0, fun _ => rfl⟩) q m hct
    · intro x u
      rw [List.map_append, List.sum_append, ← hΥ]
      simp
  · intro ρ' hρ'
    obtain ⟨ρ, hρ, hr, hs, _⟩ := hrs ρ' hρ'
    rw [hr, hs]; exact hI.1 ρ hρ
  · intro x u hx hu
    have hJ : ∑ p' ∈ S.pairTuples s p, Jb q (inner ℝ (x p'.1) (x p'.2)) (u p'.1) =
        ∑ i ∈ univ.filter (fun i => S.cls i = s), Jb q (inner ℝ (x i) (x pole)) (u i) :=
      sum_pairTuples_pole S pole s hP.ne huniq fun i j => Jb q (inner ℝ (x i) (x j)) (u i)
    set sJ := ∑ i ∈ univ.filter (fun i => S.cls i = s), Jb q (inner ℝ (x i) (x pole)) (u i)
    have hmap : ((addCount P s p k (Jb q)).map fun ρ => S.pairMean ρ x u) =
        P.map fun ρ => S.pairMean ρ x u -
          (if ρ.r = s ∧ ρ.s = p then (1 : ℝ) else 0) * (c0 * sJ) := by
      unfold addCount
      rw [List.map_map]
      refine List.map_congr_left fun ρ _ => ?_
      simp only [Function.comp_apply]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        have e := pairMean_countRow S ρ c0 (Jb q) x u
        rw [h1, h2, hJ] at e
        rw [e]; ring
      · ring
    show Υ x u + _ = _
    rw [hI.2.2 x u hx hu, hmap, lsum_sub_mul, hone]
    simp only [System.Count, sJ]
    ring
  · intro ρ' hρ'
    obtain ⟨ρ, hρ, hr, hs, hd⟩ := hrs ρ' hρ'
    rw [hr, hs, hd]; exact hD.1 ρ hρ
  · unfold BoundNegative
    rw [hL]; linarith


/-- **`RowsBounded` from the bounds of the rows on their domains** (`PairBound`, `TripleBound`). -/
theorem rowsBounded_bound (S : System C ι) (fd : FormData C) (M : MoveData C)
    (b w : C → C → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ)
    (hP : ∀ p ∈ M.ps, Charts.PairBound (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2) (w p.2 p.1)
      (Lp p) (rowP S fd M p))
    (hT : ∀ t ∈ M.ts, Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1)
      (b t.1 t.2.2) (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1)
      (w t.2.1 t.2.2) (w t.2.2 t.2.1) (Lt t) (rowT S fd M t)) :
    RowsBounded (pairRows S fd M (pairD S.h (capA b w)) Lp)
      (tripleRows S fd M (tripleD S.h (capA b w)) Lt) := by
  constructor
  · intro ρ hρ d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab, hy0, hy1⟩ := hd
    exact hP p hp _ _ _ ha0 ha1 hb0 hb1 hab hy0 hy1
  · intro ρ hρ d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ⟨hd0, hd1⟩, hs, ⟨hX0, hX1⟩, ⟨hY0, hY1⟩, ⟨hZ0, hZ1⟩, hg⟩ := hd
    exact hT t ht _ _ _ _ _ _ ha0 ha1 hb0 hb1 hd0 hd1 hs hX0 hX1 hY0 hY1 hZ0 hZ1 hg

/-- **`RowsBounded` with a count** `k [q < x]` on the pair rows of type `(s, p)`: the row of that
type bounded by `L` up to the cosine `q` (caps `q`, slopes `0`) and by `L + k` on its whole
domain; every other row bounded on its domain. -/
theorem rowsBounded_count (S : System C ι) (fd : FormData C) (M : MoveData C)
    (b w : C → C → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ)
    (s p : C) (k q : ℝ)
    (hP : ∀ p' ∈ M.ps, p' ≠ (s, p) → Charts.PairBound (S.h p'.1) (S.h p'.2) (b p'.1 p'.2)
      (w p'.1 p'.2) (w p'.2 p'.1) (Lp p') (rowP S fd M p'))
    (hPq : Charts.PairBound (S.h s) (S.h p) q 0 0 (Lp (s, p)) (rowP S fd M (s, p)))
    (hPk : Charts.PairBound (S.h s) (S.h p) (b s p) (w s p) (w p s) (Lp (s, p) + k)
      (rowP S fd M (s, p)))
    (hT : ∀ t ∈ M.ts, Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1)
      (b t.1 t.2.2) (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1)
      (w t.2.1 t.2.2) (w t.2.2 t.2.1) (Lt t) (rowT S fd M t)) :
    RowsBounded (addCount (pairRows S fd M (pairD S.h (capA b w)) Lp) s p k (Jb q))
      (tripleRows S fd M (tripleD S.h (capA b w)) Lt) := by
  have H := rowsBounded_bound S fd M b w (Function.update Lp (s, p) (Lp (s, p) + k)) Lt
    (fun p' hp' => by
      by_cases e : p' = (s, p)
      · subst e; simpa using hPk
      · simpa [Function.update_of_ne e] using hP p' hp' e) hT
  refine ⟨?_, H.2⟩
  intro ρ hρ d hd
  obtain ⟨ρ0, hρ0, rfl⟩ := List.mem_map.mp hρ
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hρ0
  by_cases hm : p'.1 = s ∧ p'.2 = p
  · have e : p' = (s, p) := Prod.ext hm.1 hm.2
    subst e
    simp only [and_self, ↓reduceIte, countRow] at hd ⊢
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab, hy0, hy1⟩ := hd
    unfold Jb
    split_ifs with hq
    · have := hPk _ _ _ ha0 ha1 hb0 hb1 hab hy0 hy1
      simp only [rowP] at this
      linarith
    · have := hPq _ _ _ ha0 ha1 hb0 hb1 hab hy0 (by linarith)
      simp only [rowP] at this
      linarith
  · simp only [hm, ↓reduceIte] at hd ⊢
    have hne : p' ≠ (s, p) := fun e => hm (by rw [e]; exact ⟨rfl, rfl⟩)
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab, hy0, hy1⟩ := hd
    exact hP p' hp' hne _ _ _ ha0 ha1 hb0 hb1 hab hy0 hy1

end D4Packing.MarkedBridge
