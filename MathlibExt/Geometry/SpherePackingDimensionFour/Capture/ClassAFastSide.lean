/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastEng

/-!
# Side conditions of a fast class A row

The fields of `CheckAC` other than `testE`, as boolean checks on the encoded row `RowEnc`:

* `psdN`: exact symmetric elimination over `ℚ` (a negative pivot fails; a zero pivot needs a zero
  row); it passes only on positive semidefinite matrices, and `psdN_sound` gives the
  decomposition `A = M·diag(d)·Mᵀ`, `d ≥ 0`, that `CheckAC.zs_ldl` asks for. The kernel runs the
  elimination itself, so no witness is stored.
* `sideOK`: the signs of the multipliers and weights (even codes), the allowed forms (a `cap`
  form needs adjacent labels, the `sigma` form a row with `σ_max ≠ 0`) and the `Z̃` indices.
-/

@[expose] public section

open Finset Matrix

namespace SpherePackingDimensionFour.Capture

namespace FastEng

/-! ### Exact symmetric elimination -/

/-- The Schur complement of the pivot `p = r₀[0]`, rows `rs` (first entries dropped). -/
def schurL (p : ℚ) (r0 : List ℚ) (rs : List (List ℚ)) : List (List ℚ) :=
  rs.map fun r => List.zipWith (fun a b => a - r.headD 0 * b / p) r.tail r0.tail

/-- Symmetric elimination with diagonal pivots, `n` steps. -/
def psdN : ℕ → List (List ℚ) → Bool
  | 0, _ => true
  | _, [] => true
  | n + 1, r0 :: rs =>
    let p := r0.headD 0
    if p < 0 then false
    else if p = 0 then r0.all (· = 0) && psdN n (rs.map List.tail)
    else psdN n (schurL p r0 rs)

/-- The entry `(i, j)` of a list of rows. -/
def ent (L : List (List ℚ)) (i j : ℕ) : ℚ := (L.getD i []).getD j 0

lemma ent_cons_succ (r : List ℚ) (rs : List (List ℚ)) (i j : ℕ) :
    ent (r :: rs) (i + 1) j = ent rs i j := by
  simp [ent]

lemma ent_cons_zero (r : List ℚ) (rs : List (List ℚ)) (j : ℕ) :
    ent (r :: rs) 0 j = r.getD j 0 := by
  simp [ent]

lemma getD_tail (r : List ℚ) (j : ℕ) : r.tail.getD j 0 = r.getD (j + 1) 0 := by
  cases r <;> simp

lemma ent_tail (rs : List (List ℚ)) (i j : ℕ) :
    ent (rs.map List.tail) i j = ent rs i (j + 1) := by
  simp only [ent, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : rs[i]? <;> simp [← List.getD_eq_getElem?_getD]

lemma getD_zipWith (f : ℚ → ℚ → ℚ) (a b : List ℚ) (j : ℕ) (ha : j < a.length)
    (hb : j < b.length) : (List.zipWith f a b).getD j 0 = f (a.getD j 0) (b.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb, Option.getD_some]

lemma ent_schur (p : ℚ) (r0 : List ℚ) (rs : List (List ℚ)) (n : ℕ) (h0 : r0.length = n + 1)
    (hr : ∀ r ∈ rs, r.length = n + 1) (i j : ℕ) (hi : i < rs.length) (hj : j < n) :
    ent (schurL p r0 rs) i j = ent rs i (j + 1) - ent rs i 0 * r0.getD (j + 1) 0 / p := by
  have hri := hr _ (List.getElem_mem hi)
  simp only [ent, schurL, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  rw [← List.getD_eq_getElem?_getD, getD_zipWith _ _ _ _ (by simp; omega) (by simp; omega),
    getD_tail, getD_tail, List.headD_eq_head?_getD, ← List.getD_eq_getElem?_getD,
    ← List.getD_eq_getElem?_getD]
  cases rs[i] <;> simp_all

/-- **Soundness of the elimination**: a symmetric matrix that passes `psdN` is `M·diag(d)·Mᵀ` with
`d ≥ 0`. -/
theorem psdN_sound : ∀ (n : ℕ) (L : List (List ℚ)) (A : Matrix (Fin n) (Fin n) ℚ),
    L.length = n → (∀ r ∈ L, r.length = n) → (∀ i j : Fin n, ent L i j = A i j) →
    (∀ i j, A i j = A j i) → psdN n L = true →
    ∃ (M : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ), (∀ k, 0 ≤ d k) ∧
      ∀ i j, A i j = ∑ k, M i k * d k * M j k
  | 0, _, _, _, _, _, _, _ => ⟨0, 0, fun _ => le_rfl, fun i => Fin.elim0 i⟩
  | n + 1, [], _, hl, _, _, _, _ => by simp at hl
  | n + 1, r0 :: rs, A, hl, hr, hA, hs, hp => by
    have hl' : rs.length = n := by simpa using hl
    have h0 : r0.length = n + 1 := hr r0 (by simp)
    have hrs : ∀ r ∈ rs, r.length = n + 1 := fun r h => hr r (by simp [h])
    have e00 : r0.headD 0 = A 0 0 := by
      rw [← hA 0 0, Fin.val_zero, ent_cons_zero, List.headD_eq_head?_getD]; cases r0 <;> rfl
    have er0 : ∀ j : Fin n, r0.getD (j + 1) 0 = A 0 j.succ := fun j => by
      rw [← hA 0 j.succ, Fin.val_zero, ent_cons_zero]; rfl
    have ers : ∀ i j : Fin (n + 1), ∀ (i' : Fin n), i = i'.succ →
        ent rs i' j = A i j := fun i j i' h => by
      rw [← hA i j, h, Fin.val_succ, ent_cons_succ]
    simp only [psdN] at hp
    rw [e00] at hp
    by_cases hneg : A 0 0 < 0
    · simp [hneg] at hp
    rw [ite_eq_right hneg] at hp
    by_cases hz : A 0 0 = 0
    · rw [ite_eq_left hz, Bool.and_eq_true, List.all_eq_true] at hp
      obtain ⟨hzr, hp⟩ := hp
      have z0 : ∀ j : Fin (n + 1), A 0 j = 0 := fun j => by
        have hj : (j : ℕ) < r0.length := by omega
        have := hzr _ (List.getElem_mem hj)
        rw [← hA 0 j, Fin.val_zero, ent_cons_zero, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hj]
        simpa using this
      obtain ⟨M', d', hd', hM'⟩ := psdN_sound n (rs.map List.tail) (fun i j => A i.succ j.succ)
        (by simp [hl']) (fun r h => by
          obtain ⟨r', hr', rfl⟩ := List.mem_map.1 h; simp [hrs r' hr'])
        (fun i j => by rw [ent_tail]; exact ers _ j.succ i rfl) (fun i j => hs _ _) hp
      refine ⟨fun i k => Fin.cases 0 (fun k' => Fin.cases 0 (fun i' => M' i' k') i) k,
        Fin.cases 0 d', fun k => Fin.cases le_rfl (fun k' => hd' k') k, fun i j => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, mul_zero, Fin.cases_succ, zero_add]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [z0]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cases_zero, mul_zero, sum_const_zero]
          rw [hs]; exact z0 _
        · simp [hM']
    · rw [ite_eq_right hz] at hp
      have hpos : 0 < A 0 0 := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hz)
      set p := A 0 0 with hpd
      obtain ⟨M', d', hd', hM'⟩ := psdN_sound n (schurL p r0 rs)
        (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / p)
        (by simp [schurL, hl']) (fun r h => by
          simp only [schurL, List.mem_map] at h
          obtain ⟨r', hr', rfl⟩ := h; simp [hrs r' hr', h0])
        (fun i j => by
          have e1 := ers i.succ j.succ i rfl
          have e2 := ers i.succ 0 i rfl
          simp only [Fin.val_succ, Fin.val_zero] at e1 e2
          rw [ent_schur p r0 rs n h0 hrs i j (by omega) j.2, er0, e1, e2])
        (fun i j => by rw [hs i.succ j.succ, hs i.succ 0, hs 0 j.succ, hs 0 i.succ]; ring) hp
      refine ⟨fun i k => Fin.cases (A i 0 / p) (fun k' => Fin.cases 0 (fun i' => M' i' k') i) k,
        Fin.cases p d', fun k => Fin.cases hpos.le (fun k' => hd' k') k, fun i j => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cases_zero, mul_zero, zero_mul, sum_const_zero, add_zero]
          field_simp
          rw [hpd]; ring
        · simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, sum_const_zero,
            add_zero]
          rw [hs 0 j'.succ]; field_simp
          rw [hpd]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, sum_const_zero, add_zero]
          rw [hs i'.succ 0]; field_simp
          rw [hpd]
        · simp only [Fin.cases_succ]
          rw [← hM' i' j', hs 0 j'.succ]
          field_simp
          ring

/-- The `Z̃` with index `k`, as a list of rows. -/
def ztQ (E : RowEnc) (k : ℕ) : List (List ℚ) :=
  (List.range 24).map fun i => (List.range 24).map fun j =>
    mkQ (((E.zt.getD k []).getD i []).getD j 0) E.dZ

lemma ent_ztQ (E : RowEnc) (k : ℕ) (i j : Fin 24) : ent (ztQ E k) i j = E.zf k i j := by
  simp only [ent, ztQ, RowEnc.zf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some, Option.getD_some]

/-- `CheckAC.zs_ldl` for one `Z̃` with symmetric codes that passes the elimination. -/
theorem zf_ldl (E : RowEnc) (k : ℕ)
    (hsym : ∀ i < 24, ∀ j < 24, ((E.zt.getD k []).getD i []).getD j 0 =
      ((E.zt.getD k []).getD j []).getD i 0)
    (h : psdN 24 (ztQ E k) = true) :
    ∃ (M : Matrix (Fin 24) (Fin 24) ℚ) (d : Fin 24 → ℚ), (∀ k, 0 ≤ d k) ∧
      ∀ i j, E.zf k i j = ∑ l, M i l * d l * M j l :=
  psdN_sound 24 (ztQ E k) (E.zf k) (by simp [ztQ]) (fun r hr => by
      simp only [ztQ, List.mem_map] at hr
      obtain ⟨_, _, rfl⟩ := hr; simp)
    (ent_ztQ E k) (fun i j => by simp only [RowEnc.zf, hsym i i.2 j j.2]) h

/-! ### Signs and forms -/

/-- A `cap` form with code `n` joins adjacent labels. -/
def capB (n : ℕ) : Bool := decide (∑ k, ckI (fin24 (n / 24)) k * ckI (fin24 n) k = 2)

/-- The form with code `n` is allowed (`sig`: the row has `σ_max ≠ 0`). -/
def nameB (sig : Bool) (n : ℕ) : Bool :=
  if n / 576 = 0 then capB n else if 11 ≤ n / 576 then sig else true

/-- The side checks of a row: nonnegative multipliers and weights (even codes), allowed forms,
`Z̃` indices in range. -/
def sideOK (sig : Bool) (E : RowEnc) : Bool :=
  E.pg.all (fun g => nameB sig g.1 && g.2.all fun x => x.2 % 2 == 0 && nameB sig x.1) &&
  E.zs.all (fun z => nameB sig z.1 && decide (z.2.2 < E.zt.length)) &&
  E.cs.all (fun w => w.2.2 % 2 == 0)

lemma nameOf_cap (n : ℕ) (i j : Fin 24) (h : nameOf n = .cap i j) :
    n / 576 = 0 ∧ i = fin24 (n / 24) ∧ j = fin24 n := by
  unfold nameOf at h
  split at h <;> simp_all

lemma nameOf_sigma (n : ℕ) (h : nameOf n = .sigma) : 11 ≤ n / 576 := by
  by_contra hn
  obtain ⟨m, hm, hmn⟩ : ∃ m, m < 11 ∧ n / 576 = m := ⟨_, by omega, rfl⟩
  unfold nameOf at h
  rw [hmn] at h
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  all_goals first | (simp at h; done) | omega

theorem nameOK_of_B (P : RowP) (hP : P ∈ Set.range cellP ∪ {ladder1, ladder2, ladder3})
    (sig : Bool) (hsig : sig = true → P.sigma_max ≠ 0) (n : ℕ) (h : nameB sig n = true) :
    NameOK P (nameOf n) := by
  refine nameOK_of_cap P hP _ (fun i j hc => ?_) (fun hs => hsig ?_)
  · obtain ⟨h0, rfl, rfl⟩ := nameOf_cap n i j hc
    simpa [nameB, h0, capB] using h
  · have h11 := nameOf_sigma n hs
    have h0 : n / 576 ≠ 0 := by omega
    simpa [nameB, h0, h11] using h

lemma mkQ_nonneg (n d : ℕ) (h : n % 2 = 0) : 0 ≤ mkQ n d := by
  unfold mkQ zzI
  rw [ite_eq_left h]
  positivity

/-- The side fields of `CheckAC` from the boolean checks. -/
theorem side_of_fast (P : RowPQ) (E : RowEnc) (sig : Bool)
    (hP : P.toReal ∈ Set.range cellP ∪ {ladder1, ladder2, ladder3})
    (hsig : sig = true → P.toReal.sigma_max ≠ 0) (hside : sideOK sig E = true)
    (hsym : ∀ z ∈ E.zs, ∀ i < 24, ∀ j < 24,
      ((E.zt.getD z.2.2 []).getD i []).getD j 0 = ((E.zt.getD z.2.2 []).getD j []).getD i 0)
    (hpsd : ∀ k < E.zt.length, psdN 24 (ztQ E k) = true) :
    (∀ x ∈ E.dec.toD.prods, 0 ≤ x.2.2) ∧
    (∀ x ∈ E.dec.toD.prods, NameOK P.toReal x.1 ∧ NameOK P.toReal x.2.1) ∧
    (∀ z ∈ E.dec.toD.zs, ∃ (M : Matrix (Fin 24) (Fin 24) ℚ) (d : Fin 24 → ℚ), (∀ k, 0 ≤ d k) ∧
      ∀ i j, z.2.2 i j = ∑ k, M i k * d k * M j k) ∧
    (∀ z ∈ E.dec.toD.zs, NameOK P.toReal z.1) ∧
    (∀ w ∈ E.dec.toD.cs, 0 ≤ w.2.2) := by
  simp only [sideOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hside
  obtain ⟨⟨hpg, hzs⟩, hcs⟩ := hside
  have nm := nameOK_of_B P.toReal hP sig hsig
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun z hz => ?_, fun z hz => ?_, fun w hw => ?_⟩
  · simp only [RowEnc.dec, RowDataG.toD, List.flatMap_map, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨g, hg, _, ⟨y, hy, rfl⟩, rfl⟩ := hx
    exact mkQ_nonneg _ _ ((hpg g hg).2 y hy).1
  · simp only [RowEnc.dec, RowDataG.toD, List.flatMap_map, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨g, hg, _, ⟨y, hy, rfl⟩, rfl⟩ := hx
    exact ⟨nm _ (hpg g hg).1, nm _ ((hpg g hg).2 y hy).2⟩
  · simp only [RowEnc.dec, RowDataG.toD, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact zf_ldl E y.2.2 (hsym y hy) (hpsd _ (hzs y hy).2)
  · simp only [RowEnc.dec, RowDataG.toD, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact nm _ (hzs y hy).1
  · simp only [RowEnc.dec, RowDataG.toD, List.mem_map] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact mkQ_nonneg _ _ (hcs y hy)

/-- A `24 × 24` table with symmetric codes. -/
def symTabB (t : List (List ℕ)) : Bool :=
  t.length == 24 && (List.range 24).all fun i => (t.getD i []).length == 24 &&
    (List.range 24).all fun j => (t.getD i []).getD j 0 == (t.getD j []).getD i 0

/-- The `Z̃` terms are well formed: permutation and table indices in range, every table `24 × 24`
with symmetric codes. -/
def zsB (E : RowEnc) : Bool :=
  E.zs.all (fun z => decide (z.2.1 < g0Tab.length) && decide (z.2.2 < E.zt.length)) &&
    E.zt.all symTabB

lemma zsB_spec (E : RowEnc) (h : zsB E = true) :
    (∀ z ∈ E.zs, z.2.1 < g0Tab.length) ∧
    (∀ z ∈ E.zs, (E.zt.getD z.2.2 []).length = 24 ∧
      ∀ i < 24, ((E.zt.getD z.2.2 []).getD i []).length = 24) ∧
    (∀ z ∈ E.zs, ∀ i < 24, ∀ j < 24,
      ((E.zt.getD z.2.2 []).getD i []).getD j 0 = ((E.zt.getD z.2.2 []).getD j []).getD i 0) := by
  simp only [zsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hz, ht⟩ := h
  have hm : ∀ z ∈ E.zs, symTabB (E.zt.getD z.2.2 []) = true := fun z hz' => by
    have hl := (hz z hz').2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact ht _ (List.getElem_mem hl)
  simp only [symTabB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at hm
  exact ⟨fun z hz' => (hz z hz').1, fun z hz' => ⟨(hm z hz').1, fun i hi => ((hm z hz').2 i hi).1⟩,
    fun z hz' i hi j hj => ((hm z hz').2 i hi).2 j hj⟩

end FastEng

end SpherePackingDimensionFour.Capture
