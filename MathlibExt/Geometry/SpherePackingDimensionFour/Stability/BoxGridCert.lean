/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.BoxData
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.TriGridCert

/-!
# A kernel-checkable certificate format for the grid test of a box (`BoxGridCheck`)

`BoxGridCheck` (Jaswal, item (c) of Section D.5 and Section D.6) quantifies over twelve cells
`j_i` of the defects, with nondecreasing bins `⌊j_i/8⌋` whose sum lies in a band, and over
cells `X_i, Y_i` of the cross inner products with `Y_i` compatible with `(j_i − 16000, X_i)`. This
file reduces it to a Boolean check `BoxCert.check` of moderate size, proved sound once
(`BoxCert.check_sound`):

* the end values `cellVal` of the residuals are integer functions; lower bounds over ranges of
  cells come from trees of minima that are *computed* (`nodeMin`, `qry`), not stored, so their
  validity is a theorem and the kernel evaluates each end value once;
* the cells of `p = ε − 1` are covered by blocks `[p₀, p₁]` with a target `t`, and the cells of
  `x` of a block by leaves `[x₀, x₁]` with an integer enclosure `[y₀, y₁]` of the compatible
  cells `y` (the two exclusion tests of `Compat` at corner bounds, as in `TriGridCert`), so that
  `lowB(X) + lowB(Y) ≥ t` for every compatible pair;
* one record `(a_j, t_j)` per cell `j` of `ε`: `a_j` is at most the lower value of `r_𝖠` on the
  cell, and `t_j` at most the target of a block that contains `j − 16000`;
* the ranges `[lo_i, hi_i]` are produced by a list of narrowing steps, so `Narrow` holds by
  construction;
* each rank `i` has a table `G_i` of values per bin, checked against the records cell by cell, and
  a dynamic program over the bins and their sum (`dpRows`) bounds the least total from below.

The data (blocks, records, tables, steps) are produced by a program from the deposit's files;
nothing about them is trusted.
-/

@[expose] public section

namespace D4Packing.Bridge.BoxCert
open D4Packing.Bridge D4Packing.Bridge.TriCert Polynomial Finset

/-! ### Computed trees of minima -/

/-- The least value of `g` on the `2^d` cells from `lo`, by halving. -/
def nodeMin (g : ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, lo => g lo
  | d + 1, lo => min (nodeMin g d lo) (nodeMin g d (lo + 2 ^ d))

theorem nodeMin_le (g : ℤ → ℤ) :
    ∀ (d : ℕ) (lo i : ℤ), lo ≤ i → i < lo + 2 ^ d → nodeMin g d lo ≤ g i
  | 0, lo, i, h1, h2 => by
    have : i = lo := by simp at h2; omega
    subst this; exact le_rfl
  | d + 1, lo, i, h1, h2 => by
    have hp : (2 : ℤ) ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    unfold nodeMin
    rcases lt_or_ge i (lo + 2 ^ d) with h | h
    · exact (min_le_left _ _).trans (nodeMin_le g d lo i h1 h)
    · exact (min_le_right _ _).trans (nodeMin_le g d _ i h (by omega))

/-- A lower bound of `g` on `[a, b]` within the `2^d` cells from `lo`, read off the computed
tree. -/
def qry (g : ℤ → ℤ) (a b : ℤ) : ℕ → ℤ → ℤ
  | 0, lo => if a ≤ lo ∧ lo ≤ b then g lo else big
  | d + 1, lo =>
    if b < lo ∨ lo + 2 ^ (d + 1) ≤ a then big
    else if a ≤ lo ∧ lo + 2 ^ (d + 1) ≤ b + 1 then nodeMin g (d + 1) lo
    else min (qry g a b d lo) (qry g a b d (lo + 2 ^ d))

theorem qry_le (g : ℤ → ℤ) (a b : ℤ) :
    ∀ (d : ℕ) (lo i : ℤ), a ≤ i → i ≤ b → lo ≤ i → i < lo + 2 ^ d → qry g a b d lo ≤ g i
  | 0, lo, i, ha, hb, h1, h2 => by
    have : i = lo := by simp at h2; omega
    subst this
    simp [qry, ha, hb]
  | d + 1, lo, i, ha, hb, h1, h2 => by
    have hp : (2 : ℤ) ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    unfold qry
    split_ifs with h0 hc
    · exfalso; omega
    · exact nodeMin_le g (d + 1) lo i h1 h2
    · rcases lt_or_ge i (lo + 2 ^ d) with h | h
      · exact (min_le_left _ _).trans (qry_le g a b d lo i ha hb h1 h)
      · exact (min_le_right _ _).trans (qry_le g a b d _ i ha hb h (by omega))

/-! ### The lower values of `r_𝖡` on the cells of `x` -/

/-- The end value at the grid point `X` of the piece of `r_𝖡` that `btLow` uses on the cells next
to `X` (both pieces at the two break points `∓4000`). -/
def endB (c1 c2 c3 : ℤ → ℤ) (X : ℤ) : ℤ :=
  if X < -4000 then c1 X
  else if X = -4000 then min (c1 X) (c2 X)
  else if X < 4000 then c2 X
  else if X = 4000 then min (c2 X) (c3 X)
  else c3 X

theorem btLow_ge {m : BoxMult} {M1 M2 M3 : ℚ} {c1 c2 c3 : ℤ → ℤ}
    (h1 : ∀ i, cellVal (polyB m (-1 / 2)) M1 16000 i = c1 i)
    (h2 : ∀ i, cellVal (polyB m 0) M2 16000 i = c2 i)
    (h3 : ∀ i, cellVal (polyB m (1 / 2)) M3 16000 i = c3 i) (X : ℤ) :
    min (endB c1 c2 c3 X) (endB c1 c2 c3 (X + 1)) ≤ btLow m M1 M2 M3 X := by
  unfold btLow cellLow endB
  split_ifs <;> simp only [h1, h2, h3] <;> omega

/-- `qry` on the end values bounds `btLow` from below on a range of cells. -/
theorem qry_le_btLow {m : BoxMult} {M1 M2 M3 : ℚ} {c1 c2 c3 : ℤ → ℤ}
    (h1 : ∀ i, cellVal (polyB m (-1 / 2)) M1 16000 i = c1 i)
    (h2 : ∀ i, cellVal (polyB m 0) M2 16000 i = c2 i)
    (h3 : ∀ i, cellVal (polyB m (1 / 2)) M3 16000 i = c3 i) {a b lo X : ℤ} {d : ℕ}
    (ha : a ≤ X) (hb : X ≤ b) (hlo : lo ≤ X) (hhi : X + 1 < lo + 2 ^ d) :
    qry (endB c1 c2 c3) a (b + 1) d lo ≤ btLow m M1 M2 M3 X :=
  (le_min (qry_le _ _ _ d lo X ha (by omega) hlo (by omega))
    (qry_le _ _ _ d lo (X + 1) (by omega) (by omega) (by omega) hhi)).trans (btLow_ge h1 h2 h3 X)

/-! ### The blocks of cells of `p` and their leaves -/

/-- A block of cells `p ∈ [p₀, p₁]` with its target `t` and a cover of the cells of `x` by
leaves. -/
structure PBlock where
  p0 : ℤ
  p1 : ℤ
  t : ℤ
  leaves : List Leaf

/-- The test of one leaf of the block `[p₀, p₁]`: the enclosure `[y₀, y₁]` of the compatible cells
is right, and `lowB(X) + lowB(Y) ≥ t` on it, read off the tree of `g` of depth `d` from `xlo`. -/
def leafOK (xlo : ℤ) (g : ℤ → ℤ) (d : ℕ) (p0 p1 t : ℤ) (l : Leaf) : Bool :=
  (decide (l.y0 ≤ xlo) ||
      exclLo 16000 (min4 p0 (p1 + 1) (l.x0 + 1) (l.x1 + 1)) (radHi 16000 p1 l.x0 l.x1) (l.y0 - 1))
    && (decide (8140 ≤ l.y1) ||
      exclHi 16000 (max4 p0 (p1 + 1) l.x0 l.x1) (radHi 16000 p1 l.x0 l.x1) (l.y1 + 1))
    && (decide (l.y1 < l.y0) ||
      decide (t ≤ qry g l.x0 (l.x1 + 1) d xlo + qry g l.y0 (l.y1 + 1) d xlo))

/-- The test of one block: it lies in `[−16000, −1]` and its leaves cover `[xlo, 8140]`. -/
def blockOK (xlo : ℤ) (g : ℤ → ℤ) (d : ℕ) (b : PBlock) : Bool :=
  decide (-16000 ≤ b.p0) && decide (b.p1 + 1 ≤ 0)
    && covers Leaf.x0 Leaf.x1 (leafOK xlo g d b.p0 b.p1 b.t) xlo 8140 b.leaves

/-- The property a block certifies: on its cells of `p`, every compatible pair of cells of the
cross inner products has lower values of `r_𝖡` summing to at least `t`. -/
def PairLow (m : BoxMult) (M1 M2 M3 : ℚ) (xlo pp t : ℤ) : Prop :=
  ∀ X Y : ℤ, xlo ≤ X → X < 8141 → xlo ≤ Y → Y < 8141 → Compat 16000 pp X Y →
    t ≤ btLow m M1 M2 M3 X + btLow m M1 M2 M3 Y

theorem block_sound {m : BoxMult} {M1 M2 M3 : ℚ} {c1 c2 c3 : ℤ → ℤ}
    (h1 : ∀ i, cellVal (polyB m (-1 / 2)) M1 16000 i = c1 i)
    (h2 : ∀ i, cellVal (polyB m 0) M2 16000 i = c2 i)
    (h3 : ∀ i, cellVal (polyB m (1 / 2)) M3 16000 i = c3 i) {xlo : ℤ} {d : ℕ}
    (hxlo : -16000 ≤ xlo) (hd : 8141 < xlo + 2 ^ d) {b : PBlock}
    (hb : blockOK xlo (endB c1 c2 c3) d b = true) {pp : ℤ} (hp0 : b.p0 ≤ pp)
    (hp1 : pp ≤ b.p1) : PairLow m M1 M2 M3 xlo pp b.t := by
  intro X Y hX0 hX1 hY0 hY1 hc
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hb0, hb1⟩, hcov⟩ := hb
  obtain ⟨l, -, hl0, hl1, hXl0, hXl1, hl⟩ := covers_sound _ _ _ _ _ _ hcov X hX0 (by omega)
  simp only [leafOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨hlow, hhigh⟩, hval⟩ := hl
  have hR := radT_le (D := 16000) hb0 hp0 hp1 hb1 hXl0 hXl1 (by omega) (by omega)
  have hQlo : min4 b.p0 (b.p1 + 1) (l.x0 + 1) (l.x1 + 1) ≤ qMin pp X := by
    unfold qMin
    exact le_min (min4_le hp0 (by omega) (by omega) (by omega))
      (min4_le (by omega) (by omega) (by omega) (by omega))
  have hQhi : qMax pp X ≤ max4 b.p0 (b.p1 + 1) l.x0 l.x1 := by
    unfold qMax
    exact max_le (le_max4 hp0 (by omega) hXl0 hXl1) (le_max4 (by omega) (by omega) hXl0 hXl1)
  have hYlo : l.y0 ≤ Y := by
    rcases hlow with h | h
    · omega
    · have := compat_ge (by norm_num) hQlo hR h hc; omega
  have hYhi : Y ≤ l.y1 := by
    rcases hhigh with h | h
    · omega
    · have := compat_le (by norm_num) hQhi hR h hc; omega
  rcases hval with h | h
  · omega
  · exact h.trans (add_le_add (qry_le_btLow h1 h2 h3 hXl0 hXl1 hX0 (by omega))
      (qry_le_btLow h1 h2 h3 hYlo hYhi hY0 (by omega)))

/-- The target of the first block that contains the cell `pp`. -/
def findT : List PBlock → ℤ → Option ℤ
  | [], _ => none
  | b :: bs, pp => if b.p0 ≤ pp ∧ pp ≤ b.p1 then some b.t else findT bs pp

theorem findT_sound {m : BoxMult} {M1 M2 M3 : ℚ} {xlo : ℤ} {bs : List PBlock}
    (hbs : ∀ b ∈ bs, ∀ pp, b.p0 ≤ pp → pp ≤ b.p1 → PairLow m M1 M2 M3 xlo pp b.t) :
    ∀ {pp t : ℤ}, findT bs pp = some t → PairLow m M1 M2 M3 xlo pp t := by
  induction bs with
  | nil => intro pp t h; simp [findT] at h
  | cons b bs ih =>
    intro pp t h
    unfold findT at h
    split_ifs at h with hc
    · cases h; exact hbs b (by simp) pp hc.1 hc.2
    · exact ih (fun b' hb' => hbs b' (by simp [hb'])) h

/-! ### The records of the cells of `ε` -/

/-- The records `(a_j, t_j)` of the cells `j, j + 1, …`: `a_j` is at most both end values of
`r_𝖠` on the cell `j − 16000` of `p`, and `t_j` is at most the target of a block containing it. -/
def recsOK (cvA : ℤ → ℤ) (bs : List PBlock) : ℤ → List (ℤ × ℤ) → Bool
  | _, [] => true
  | j, r :: rs =>
    decide (r.1 ≤ cvA (j - 16000)) && decide (r.1 ≤ cvA (j - 16000 + 1))
      && (match findT bs (j - 16000) with
          | some t => decide (r.2 ≤ t)
          | none => false)
      && recsOK cvA bs (j + 1) rs

theorem recsOK_sound {cvA : ℤ → ℤ} {bs : List PBlock} :
    ∀ (rs : List (ℤ × ℤ)) (j : ℤ), recsOK cvA bs j rs = true → ∀ k : ℕ, (hk : k < rs.length) →
      rs[k].1 ≤ min (cvA (j + k - 16000)) (cvA (j + k - 16000 + 1)) ∧
      ∃ t, findT bs (j + k - 16000) = some t ∧ rs[k].2 ≤ t
  | [], _, _, k, hk => by simp at hk
  | r :: rs, j, h, k, hk => by
    simp only [recsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha0, ha1⟩, hf⟩, hr⟩ := h
    rcases k with _ | k
    · simp only [List.getElem_cons_zero, Nat.cast_zero, add_zero]
      refine ⟨le_min ha0 ha1, ?_⟩
      revert hf
      cases findT bs (j - 16000) with
      | none => simp
      | some t => intro hf; exact ⟨t, rfl, by simpa using hf⟩
    · have := recsOK_sound rs (j + 1) hr k (by simpa using hk)
      simp only [List.getElem_cons_succ]
      have e : j + 1 + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e] at this
      exact this

/-! ### The costs of a rank on its cells -/

/-- The integer form of `ordFloor`: `⌊o (j + [o < 0])/16000 · 10⁹⌋` for `o = on/10⁹`. -/
def ordI (on j : ℤ) : ℤ := on * (j + if on < 0 then 1 else 0) / 16000

theorem ordFloor_eq (on j : ℤ) : ordFloor ((on : ℚ) / 10 ^ 9) j = ordI on j := by
  unfold ordFloor ordI
  have hneg : ((on : ℚ) / 10 ^ 9 < 0) ↔ on < 0 := by
    rw [div_neg_iff]; constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · norm_num at h
      · exact_mod_cast h
    · intro h; right; exact ⟨by exact_mod_cast h, by norm_num⟩
  have e : (on : ℚ) / 10 ^ 9 * (((j + (if (on : ℚ) / 10 ^ 9 < 0 then 1 else 0) : ℤ) : ℚ) / 16000)
      * 10 ^ 9 = ((on * (j + if on < 0 then 1 else 0) : ℤ) : ℚ) / ((16000 : ℕ) : ℚ) := by
    by_cases h : on < 0
    · simp only [hneg.mpr h, h, ↓reduceIte]; push_cast; field_simp
    · simp only [show ¬((on : ℚ) / 10 ^ 9 < 0) from fun h' => h (hneg.mp h'), h, ↓reduceIte]
      push_cast; field_simp
  rw [e, Rat.floor_intCast_div_natCast]
  rfl

theorem getD_of_drop {G gs : List ℤ} {n : ℕ} {g : ℤ} (h : G.drop n = g :: gs) :
    G.getD n 0 = g := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]
  rfl

/-- The walk of one rank over the cells `j, …, j + n − 1`: the value `g` of the current bin
`⌊j/8⌋` is at most `a_j + c t_j + ordI(on, j)` for the record of each cell. -/
def rankWalk (c on : ℤ) : ℤ → ℕ → List (ℤ × ℤ) → List ℤ → Bool
  | _, 0, _, _ => true
  | j, n + 1, r :: rs, g :: gs =>
    decide (g ≤ r.1 + c * r.2 + ordI on j)
      && rankWalk c on (j + 1) n rs (if (j + 1) % 8 = 0 then gs else g :: gs)
  | _, _ + 1, _, _ => false

theorem rankWalk_sound (c on : ℤ) (G : List ℤ) :
    ∀ (n : ℕ) (j : ℤ) (rs : List (ℤ × ℤ)), 0 ≤ j →
      rankWalk c on j n rs (G.drop (j / 8).toNat) = true →
      ∀ k : ℕ, k < n → ∃ hk : k < rs.length,
        G.getD ((j + k) / 8).toNat 0 ≤ rs[k].1 + c * rs[k].2 + ordI on (j + k)
  | 0, _, _, _, _, k, hk => by omega
  | n + 1, j, rs, hj, h, k, hk => by
    rcases rs with _ | ⟨r, rs⟩
    · rcases hG : G.drop (j / 8).toNat with _ | ⟨g, gs⟩ <;> simp [rankWalk] at h
    rcases hG : G.drop (j / 8).toNat with _ | ⟨g, gs⟩
    · simp [hG, rankWalk] at h
    rw [hG] at h
    simp only [rankWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, hr⟩ := h
    have hnext : (if (j + 1) % 8 = 0 then gs else g :: gs) = G.drop ((j + 1) / 8).toNat := by
      split_ifs with h8
      · have e : ((j + 1) / 8).toNat = (j / 8).toNat + 1 := by omega
        rw [e, ← List.drop_drop, hG]; rfl
      · have e : ((j + 1) / 8).toNat = (j / 8).toNat := by omega
        rw [e, hG]
    rw [hnext] at hr
    rcases k with _ | k
    · refine ⟨by simp, ?_⟩
      simp only [Nat.cast_zero, add_zero, List.getElem_cons_zero]
      rw [getD_of_drop hG]; exact h0
    · obtain ⟨hk', hv⟩ := rankWalk_sound c on G n (j + 1) rs (by omega) hr k (by omega)
      refine ⟨by simpa using hk', ?_⟩
      simp only [List.getElem_cons_succ]
      have e : j + ((k + 1 : ℕ) : ℤ) = j + 1 + k := by push_cast; ring
      rw [e]; exact hv

/-! ### The narrowing of the ranges, step by step -/

/-- A step of the narrowing of item (c) (the four rules of `Narrow`). -/
inductive NStep
  | oLo (i j : Fin 12)
  | oHi (i j : Fin 12)
  | sLo (i : Fin 12)
  | sHi (i : Fin 12)

/-- A list of twelve rationals read as a function on `Fin 12`. -/
def ofL (l : List ℚ) (i : Fin 12) : ℚ := l.getD i 0

/-- One step of the narrowing on the ranges stored as lists. -/
def NStep.apply (s0 s1 : ℚ) : NStep → List ℚ × List ℚ → List ℚ × List ℚ
  | oLo i j, (lo, hi) => (lo.set i (max (ofL lo i) (ofL lo j)), hi)
  | oHi i j, (lo, hi) => (lo, hi.set i (min (ofL hi i) (ofL hi j)))
  | sLo i, (lo, hi) =>
    (lo.set i (max (ofL lo i) ((s0 - ∑ j, if i < j then ofL hi j else 0) / ((i : ℚ) + 1))), hi)
  | sHi i, (lo, hi) =>
    (lo, hi.set i (min (ofL hi i) ((s1 - ∑ j, if j < i then ofL lo j else 0) / (12 - (i : ℚ)))))

/-- The side condition of a step (`j ≤ i` for the lower ends, `i ≤ j` for the upper ends). -/
def NStep.ok : NStep → Bool
  | oLo i j => decide (j ≤ i)
  | oHi i j => decide (i ≤ j)
  | _ => true

/-- The ranges at the start of the narrowing, as lists. -/
def narrowInit (l u : ℚ) : List ℚ × List ℚ :=
  ((List.range 12).map fun i => if i = 10 then max l 0 else 0,
    (List.range 12).map fun i => if i = 10 then min u (13 / 100) else 13 / 100)

/-- The ranges after the steps. -/
def narrowRun (s0 s1 l u : ℚ) (steps : List NStep) : List ℚ × List ℚ :=
  steps.foldl (fun st s => s.apply s0 s1 st) (narrowInit l u)

theorem ofL_set {l : List ℚ} (hl : l.length = 12) (i : Fin 12) (v : ℚ) :
    ofL (l.set i v) = Function.update (ofL l) i v := by
  funext k
  unfold ofL
  by_cases h : k = i
  · subst h; simp [List.getD_eq_getElem?_getD, hl]
  · rw [Function.update_of_ne h]
    have : (k : ℕ) ≠ i := fun h' => h (Fin.ext h')
    simp [List.getD_eq_getElem?_getD, Ne.symm this]

theorem NStep.apply_length (s0 s1 : ℚ) (s : NStep) (st : List ℚ × List ℚ) :
    (s.apply s0 s1 st).1.length = st.1.length ∧ (s.apply s0 s1 st).2.length = st.2.length := by
  obtain ⟨lo, hi⟩ := st
  cases s <;> simp [NStep.apply]

theorem NStep.apply_narrow {s0 s1 l u : ℚ} (s : NStep) (hs : s.ok = true)
    {st : List ℚ × List ℚ} (h1 : st.1.length = 12) (h2 : st.2.length = 12)
    (h : Narrow s0 s1 l u (ofL st.1) (ofL st.2)) :
    Narrow s0 s1 l u (ofL (s.apply s0 s1 st).1) (ofL (s.apply s0 s1 st).2) := by
  obtain ⟨lo, hi⟩ := st
  cases s with
  | oLo i j =>
    simp only [NStep.ok, decide_eq_true_eq] at hs
    simp only [NStep.apply, ofL_set h1]
    exact Narrow.ordLo i j hs h
  | oHi i j =>
    simp only [NStep.ok, decide_eq_true_eq] at hs
    simp only [NStep.apply, ofL_set h2]
    exact Narrow.ordHi i j hs h
  | sLo i => simp only [NStep.apply, ofL_set h1]; exact Narrow.sumLo i h
  | sHi i => simp only [NStep.apply, ofL_set h2]; exact Narrow.sumHi i h

theorem narrow_foldl {s0 s1 l u : ℚ} :
    ∀ (steps : List NStep) (st : List ℚ × List ℚ), steps.all NStep.ok = true →
      st.1.length = 12 → st.2.length = 12 → Narrow s0 s1 l u (ofL st.1) (ofL st.2) →
      Narrow s0 s1 l u (ofL (steps.foldl (fun st s => s.apply s0 s1 st) st).1)
        (ofL (steps.foldl (fun st s => s.apply s0 s1 st) st).2)
  | [], _, _, _, _, h => h
  | s :: ss, st, hok, h1, h2, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have hl := NStep.apply_length s0 s1 s st
    exact narrow_foldl ss _ hok.2 (hl.1.trans h1) (hl.2.trans h2)
      (NStep.apply_narrow s hok.1 h1 h2 h)

theorem narrowRun_narrow {s0 s1 l u : ℚ} {steps : List NStep} (hok : steps.all NStep.ok = true) :
    Narrow s0 s1 l u (ofL (narrowRun s0 s1 l u steps).1) (ofL (narrowRun s0 s1 l u steps).2) := by
  refine narrow_foldl steps _ hok (by simp [narrowInit]) (by simp [narrowInit]) ?_
  have e1 : ofL (narrowInit l u).1 = fun i => if i = 10 then max l 0 else 0 := by
    funext i; fin_cases i <;> simp [ofL, narrowInit]
  have e2 : ofL (narrowInit l u).2 = fun i => if i = 10 then min u (13 / 100) else 13 / 100 := by
    funext i; fin_cases i <;> simp [ofL, narrowInit]
  rw [e1, e2]
  exact Narrow.base

/-! ### The dynamic program over the bins -/

/-- The pointwise minimum of two rows, the longer row continuing alone. -/
def zipMin : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => min a b :: zipMin as bs
  | [], bs => bs
  | as, [] => as

theorem zipMin_length : ∀ a b : List ℤ, (zipMin a b).length = max a.length b.length
  | a :: as, b :: bs => by simp [zipMin, zipMin_length as bs, Nat.succ_max_succ]
  | [], bs => by simp [zipMin]
  | _ :: _, [] => by simp [zipMin]

theorem zipMin_le_left : ∀ (a b : List ℤ) (s : ℕ), s < a.length →
    (zipMin a b).getD s big ≤ a.getD s big
  | x :: as, y :: bs, 0, _ => by simp [zipMin]
  | x :: as, y :: bs, s + 1, h => by
    simpa [zipMin] using zipMin_le_left as bs s (by simpa using h)
  | [], _, _, h => by simp at h
  | _ :: _, [], _, _ => by simp [zipMin]

theorem zipMin_le_right : ∀ (a b : List ℤ) (s : ℕ), s < b.length →
    (zipMin a b).getD s big ≤ b.getD s big
  | x :: as, y :: bs, 0, _ => by simp [zipMin]
  | x :: as, y :: bs, s + 1, h => by
    simpa [zipMin] using zipMin_le_right as bs s (by simpa using h)
  | [], _, _, _ => by simp [zipMin]
  | _ :: _, [], _, h => by simp at h

/-- The rows `b, b + 1, …` of one rank: row `b` at the partial sum `s` is the least of
`g_{b'} + next_{b'}(s + b')` over `b' ≥ b`. -/
def dpGo : ℕ → List ℤ → List (List ℤ) → List (List ℤ)
  | b, g :: gs, n :: ns =>
    match dpGo (b + 1) gs ns with
    | [] => [(n.drop b).map (g + ·)]
    | r :: rs => zipMin ((n.drop b).map (g + ·)) r :: r :: rs
  | _, _, _ => []

/-- The row of the sums `s ≤ U` after the last rank: `0` when `L ≤ s`. -/
def initRow (L : ℤ) (U : ℕ) : List ℤ :=
  (List.range (U + 1)).map fun s : ℕ => if L ≤ (s : ℤ) then 0 else big

/-- The rows of the ranks `gss` (one table of values per bin for each rank), `nb` bins. -/
def dpRows (L : ℤ) (U nb : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => List.replicate nb (initRow L U)
  | g :: gs => dpGo 0 g (dpRows L U nb gs)

/-- The value of the dynamic program: row `0` at the sum `0`. -/
def dpVal (L : ℤ) (U nb : ℕ) (gss : List (List ℤ)) : ℤ :=
  ((dpRows L U nb gss).getD 0 []).getD 0 big

theorem dpGo_length : ∀ (b : ℕ) (gs : List ℤ) (ns : List (List ℤ)), gs.length = ns.length →
    (dpGo b gs ns).length = gs.length
  | b, g :: gs, n :: ns, h => by
    have := dpGo_length (b + 1) gs ns (by simpa using h)
    unfold dpGo
    split <;> simp_all
  | _, [], _, _ => by simp [dpGo]
  | _, _ :: _, [], h => by simp at h

theorem dpGo_spec : ∀ (b : ℕ) (gs : List ℤ) (ns : List (List ℤ)), gs.length = ns.length →
    ∀ k k' : ℕ, k ≤ k' → k' < gs.length →
      (ns.getD k' []).length - (b + k') ≤ ((dpGo b gs ns).getD k []).length ∧
      ∀ s : ℕ, s + (b + k') < (ns.getD k' []).length →
        ((dpGo b gs ns).getD k []).getD s big
          ≤ gs.getD k' 0 + (ns.getD k' []).getD (s + (b + k')) big
  | b, g :: gs, n :: ns, hl, k, k', hkk, hk' => by
    have hl' : gs.length = ns.length := by simpa using hl
    have ih := dpGo_spec (b + 1) gs ns hl'
    have hC : ∀ s : ℕ, s + b < n.length →
        ((n.drop b).map (g + ·)).getD s big = g + n.getD (s + b) big := by
      intro s hs
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm b s,
        List.getElem?_eq_getElem hs]
    have hClen : ((n.drop b).map (g + ·)).length = n.length - b := by simp
    -- the head row
    rcases k with _ | k
    · rcases k' with _ | k'
      · -- k = k' = 0: the row is at most C
        unfold dpGo
        split
        · simp only [List.getD_cons_zero, add_zero]
          refine ⟨by simp, fun s hs => ?_⟩
          rw [hC s hs]
        · simp only [List.getD_cons_zero, add_zero]
          refine ⟨by rw [zipMin_length]; simp, fun s hs => ?_⟩
          refine (zipMin_le_left _ _ s (by simp; omega)).trans ?_
          rw [hC s hs]
      · -- k = 0 < k': the row is at most the next row
        obtain ⟨hlen, hval⟩ := ih 0 k' (Nat.zero_le _) (by simpa using hk')
        unfold dpGo
        split
        · rename_i hrest
          have : (dpGo (b + 1) gs ns).length = gs.length := dpGo_length _ _ _ hl'
          rw [hrest] at this; simp at hk' this; omega
        · rename_i r rs hrest
          rw [hrest] at hlen hval
          simp only [List.getD_cons_zero] at hlen hval ⊢
          refine ⟨?_, fun s hs => ?_⟩
          · rw [zipMin_length]
            simp only [List.getD_cons_succ] at hlen ⊢
            have : b + 1 + k' = b + (k' + 1) := by ring
            rw [this] at hlen; exact le_max_of_le_right hlen
          · simp only [List.getD_cons_succ] at hs ⊢
            have e : b + 1 + k' = b + (k' + 1) := by ring
            rw [← e] at hs ⊢
            refine (zipMin_le_right _ _ s (by omega)).trans (hval s hs)
    · -- k > 0: a row of the rest
      rcases k' with _ | k'
      · omega
      obtain ⟨hlen, hval⟩ := ih k k' (by omega) (by simpa using hk')
      have e : b + 1 + k' = b + (k' + 1) := by ring
      rw [e] at hlen hval
      unfold dpGo
      split
      · rename_i hrest
        have : (dpGo (b + 1) gs ns).length = gs.length := dpGo_length _ _ _ hl'
        rw [hrest] at this; simp at hk' this; omega
      · rename_i r rs hrest
        rw [hrest] at hlen hval
        simpa only [List.getD_cons_succ] using ⟨hlen, hval⟩
  | _, [], _, _, _, _, _, hk' => by simp at hk'
  | _, _ :: _, [], hl, _, _, _, _ => by simp at hl

theorem length_mul_le_sum {x : ℕ} : ∀ xs : List ℕ, (∀ y ∈ xs, x ≤ y) → xs.length * x ≤ xs.sum
  | [], _ => by simp
  | y :: ys, h => by
    have := length_mul_le_sum ys (fun z hz => h z (by simp [hz]))
    have hy := h y (by simp)
    simp only [List.length_cons, List.sum_cons]
    nlinarith

theorem dpRows_spec (L : ℤ) (U nb : ℕ) : ∀ gss : List (List ℤ), (∀ g ∈ gss, g.length = nb) →
    (dpRows L U nb gss).length = nb ∧
    (∀ b, b < nb → U + 1 - gss.length * b ≤ ((dpRows L U nb gss).getD b []).length) ∧
    ∀ xs : List ℕ, xs.length = gss.length → xs.Pairwise (· ≤ ·) → ∀ b s : ℕ, b < nb →
      (∀ x ∈ xs, b ≤ x ∧ x < nb) → s + xs.sum ≤ U → L ≤ ((s + xs.sum : ℕ) : ℤ) →
      ((dpRows L U nb gss).getD b []).getD s big
        ≤ (List.zipWith (fun g x => g.getD x 0) gss xs).sum
  | [], _ => by
    refine ⟨by simp [dpRows], fun b hb => ?_, fun xs hxs _ b s hb _ hs hL => ?_⟩
    · simp [dpRows, hb, initRow]
    · have hxs' : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hxs)
      subst hxs'
      simp only [List.sum_nil, add_zero] at hs hL
      have e : (initRow L U).getD s big = if L ≤ (s : ℤ) then 0 else big := by
        rw [initRow, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by omega)]
        rfl
      have e2 : ((dpRows L U nb []).getD b []) = initRow L U := by
        simp [dpRows, List.getD_eq_getElem?_getD, hb]
      rw [e2, e]; simp [hL]
  | g :: gs, hg => by
    have hg0 : g.length = nb := hg g (by simp)
    obtain ⟨hlen, hrow, hval⟩ := dpRows_spec L U nb gs (fun g' h' => hg g' (by simp [h']))
    have hgl : g.length = (dpRows L U nb gs).length := by rw [hg0, hlen]
    refine ⟨?_, fun b hb => ?_, fun xs hxs hsort b s hb hxb hs hL => ?_⟩
    · simp only [dpRows]; rw [dpGo_length 0 g _ hgl, hg0]
    · obtain ⟨h1, -⟩ := dpGo_spec 0 g (dpRows L U nb gs) hgl b b le_rfl (by omega)
      have := hrow b hb
      simp only [dpRows, List.length_cons, zero_add] at h1 ⊢
      calc U + 1 - (gs.length + 1) * b ≤ U + 1 - gs.length * b - b := by
            rw [add_mul, one_mul, Nat.sub_sub]
        _ ≤ ((dpRows L U nb gs).getD b []).length - b := Nat.sub_le_sub_right this b
        _ ≤ _ := h1
    · rcases xs with _ | ⟨x, xs⟩
      · simp at hxs
      simp only [List.length_cons, add_left_inj] at hxs
      rw [List.pairwise_cons] at hsort
      have hx := hxb x (by simp)
      have hxs_ge : xs.length * x ≤ xs.sum := length_mul_le_sum xs hsort.1
      simp only [List.sum_cons] at hs hL
      have hrx := hrow x hx.2
      rw [← hxs] at hrx
      obtain ⟨-, h2⟩ := dpGo_spec 0 g (dpRows L U nb gs) hgl b x hx.1 (by omega)
      have hstep := h2 s (by
        have : xs.length * x + (s + x) ≤ U := by omega
        omega)
      have ih := hval xs hxs hsort.2 x (s + x) hx.2
        (fun y hy => ⟨hsort.1 y hy, (hxb y (by simp [hy])).2⟩) (by omega)
        (by push_cast at hL ⊢; linarith)
      simp only [dpRows, zero_add] at hstep ⊢
      simp only [List.zipWith_cons_cons, List.sum_cons]
      linarith

/-- The dynamic program is sound: for nondecreasing bins `x_i < nb` whose sum lies in `[L, U]`,
the sum of the values of the bins is at least `dpVal`. -/
theorem dpVal_le {L : ℤ} {U nb : ℕ} {gss : List (List ℤ)} (hg : ∀ g ∈ gss, g.length = nb)
    {xs : List ℕ} (hxs : xs.length = gss.length) (hsort : xs.Pairwise (· ≤ ·))
    (hnb : ∀ x ∈ xs, x < nb) (h0 : 0 < nb) (hU : xs.sum ≤ U) (hL : L ≤ (xs.sum : ℤ)) :
    dpVal L U nb gss ≤ (List.zipWith (fun g x => g.getD x 0) gss xs).sum := by
  have := (dpRows_spec L U nb gss hg).2.2 xs hxs hsort 0 0 h0
    (fun x hx => ⟨Nat.zero_le _, hnb x hx⟩) (by simpa using hU) (by simpa using hL)
  exact this

/-! ### The whole certificate -/

/-- The cap test of `BoxGridCheck` at the upper end `hi₁₀` of the range of `ε₁₀`. -/
def capOK (cap hi10 : ℚ) : Bool :=
  decide (87 / 100 ≤ cap ∨ (0 ≤ cap - 318 / 625 * (1 - hi10) ∧
    (1 - (318 / 625) ^ 2) * hi10 * (2 - hi10) ≤ (cap - 318 / 625 * (1 - hi10)) ^ 2))

/-- The test of rank `i` with the range `[lo, hi]`, the coefficient `c = 2(11 − i)` of the cross
terms and the order multiplier `on/10⁹`, against its table `G` of values per bin. -/
def rankOK (lo hi : ℚ) (c on : ℤ) (recs : List (ℤ × ℤ)) (G : List ℤ) (nb : ℕ) : Bool :=
  decide (min 2079 ⌊hi * 16000⌋ / 8 < nb) &&
    (decide (min 2079 ⌊hi * 16000⌋ < max 0 ⌊lo * 16000⌋) ||
      rankWalk c on (max 0 ⌊lo * 16000⌋)
        (min 2079 ⌊hi * 16000⌋ - max 0 ⌊lo * 16000⌋ + 1).toNat
        (recs.drop (max 0 ⌊lo * 16000⌋).toNat) (G.drop ((max 0 ⌊lo * 16000⌋) / 8).toNat))

/-- The part of the certificate of a box about the blocks: the tree of `r_𝖡` from
`xlo = −⌈16000 κ̄⌉` of depth `dB` reaches past the last cell, and every block passes. -/
def checkBlocks (cap : ℚ) (c1 c2 c3 : ℤ → ℤ) (dB : ℕ) (bs : List PBlock) : Bool :=
  decide (-16000 ≤ -⌈cap * 16000⌉) && decide (8141 < -⌈cap * 16000⌉ + 2 ^ dB)
    && bs.all (blockOK (-⌈cap * 16000⌉) (endB c1 c2 c3) dB)

/-- The part of the certificate of a box about the records of the cells `0 ≤ j < 2080`. -/
def checkRecs (cvA : ℤ → ℤ) (bs : List PBlock) (recs : List (ℤ × ℤ)) : Bool :=
  decide (recs.length = 2080) && recsOK cvA bs 0 recs

/-- The rest of the certificate of a box: the narrowing, the cap, the tables of the twelve ranks
over `nb` bins against the records, and the dynamic program against `need`. -/
def checkRanks (s0 s1 l u cap : ℚ) (on : Fin 12 → ℤ) (recs : List (ℤ × ℤ)) (steps : List NStep)
    (Gs : List (List ℤ)) (nb : ℕ) (need : ℤ) : Bool :=
  steps.all NStep.ok && capOK cap (ofL (narrowRun s0 s1 l u steps).2 10)
    && decide (Gs.length = 12) && Gs.all (fun g => decide (g.length = nb)) && decide (0 < nb)
    && (List.finRange 12).all (fun i =>
      rankOK (ofL (narrowRun s0 s1 l u steps).1 i) (ofL (narrowRun s0 s1 l u steps).2 i)
        (2 * (11 - (i : ℤ))) (on i) recs (Gs.getD i []) nb)
    && decide (need ≤ dpVal (⌊s0 * 2000⌋ - 12) ⌊s1 * 2000⌋.toNat nb Gs)

/-- The certificate of a box. `c1, c2, c3` are the end values of the three pieces of `r_𝖡`, `cvA`
those of `r_𝖠`, `on` the order multipliers (times `10⁹`), `dB` the depth of the tree of `r_𝖡`
from `xlo = −⌈16000 κ̄⌉`, `bs` the blocks, `recs` the records of the cells `0 ≤ j < 2080`,
`steps` the narrowing, `Gs` the tables of the twelve ranks over `nb` bins, `need` the bound. The
three parts are separate so that the kernel can check them one declaration at a time. -/
def check (s0 s1 l u cap : ℚ) (cvA c1 c2 c3 : ℤ → ℤ) (on : Fin 12 → ℤ) (dB : ℕ)
    (bs : List PBlock) (recs : List (ℤ × ℤ)) (steps : List NStep) (Gs : List (List ℤ)) (nb : ℕ)
    (need : ℤ) : Bool :=
  checkBlocks cap c1 c2 c3 dB bs && checkRecs cvA bs recs
    && checkRanks s0 s1 l u cap on recs steps Gs nb need

theorem sum_twelve (Gs : List (List ℤ)) (hG : Gs.length = 12) (x : Fin 12 → ℕ) :
    (List.zipWith (fun g x => g.getD x 0) Gs (List.ofFn x)).sum
      = ∑ i : Fin 12, (Gs.getD i []).getD (x i) 0 := by
  rcases Gs with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _ | ⟨g7, _ |
    ⟨g8, _ | ⟨g9, _ | ⟨g10, _ | ⟨g11, _ | ⟨g12, Gs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hG
  simp [List.ofFn_succ, Fin.sum_univ_succ]

/-- The certificate is sound: if `check` passes and `T ≤ C₀ + need/10⁹`, the grid test of the
box holds. -/
theorem check_sound {m : BoxMult} {s0 s1 l u e cap T : ℚ} {MA M1 M2 M3 : ℚ}
    (hA : ChebBound (polyA m) MA) (hB1 : ChebBound (polyB m (-1 / 2)) M1)
    (hB2 : ChebBound (polyB m 0) M2) (hB3 : ChebBound (polyB m (1 / 2)) M3)
    {cvA c1 c2 c3 : ℤ → ℤ} (hcvA : ∀ i, cellVal (polyA m) MA 16000 i = cvA i)
    (h1 : ∀ i, cellVal (polyB m (-1 / 2)) M1 16000 i = c1 i)
    (h2 : ∀ i, cellVal (polyB m 0) M2 16000 i = c2 i)
    (h3 : ∀ i, cellVal (polyB m (1 / 2)) M3 16000 i = c3 i)
    {on : Fin 12 → ℤ} (hon : ∀ i, ordO m.ord i = (on i : ℚ) / 10 ^ 9) {dB : ℕ}
    {bs : List PBlock} {recs : List (ℤ × ℤ)} {steps : List NStep} {Gs : List (List ℤ)} {nb : ℕ}
    {need : ℤ}
    (hchk : check s0 s1 l u cap cvA c1 c2 c3 on dB bs recs steps Gs nb need = true)
    (hT : T ≤ -12 * ∑ k ∈ Finset.Icc 1 m.K, m.z k + m.wE * e + m.wlo * s0 - m.whi * s1
      + (need : ℚ) / 10 ^ 9) :
    BoxGridCheck m s0 s1 l u e cap T := by
  simp only [check, checkBlocks, checkRecs, checkRanks, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨hx0, hdB⟩, hbs⟩, hrl, hrecs⟩, ⟨⟨⟨⟨⟨⟨hsteps, hcap⟩, hGl⟩, hGn⟩, hnb⟩, hranks⟩,
    hneed⟩⟩ := hchk
  set xlo := -⌈cap * 16000⌉ with hxlo
  refine ⟨MA, M1, M2, M3, hA, hB1, hB2, hB3, ofL (narrowRun s0 s1 l u steps).1,
    ofL (narrowRun s0 s1 l u steps).2,
    narrowRun_narrow (List.all_eq_true.mpr hsteps), by simpa [capOK] using hcap, ?_⟩
  intro j X Y hj hmono hS0 hS1 hXY
  -- every block certifies its pairs
  have hblk : ∀ b ∈ bs, ∀ pp, b.p0 ≤ pp → pp ≤ b.p1 → PairLow m M1 M2 M3 xlo pp b.t :=
    fun b hb pp hp0 hp1 => block_sound h1 h2 h3 hx0 hdB (hbs b hb) hp0 hp1
  -- the cost of each rank is at least the value of its bin
  have hcost : ∀ i : Fin 12, (Gs.getD i []).getD (j i / 8).toNat 0 ≤
      cellLow (polyA m) MA 16000 (j i - 16000)
        + 2 * (11 - (i : ℤ)) * (btLow m M1 M2 M3 (X i) + btLow m M1 M2 M3 (Y i))
        + ordFloor (ordO m.ord i) (j i) := by
    intro i
    obtain ⟨hj0, hj1, hjl, hjh⟩ := hj i
    have hr := hranks i (List.mem_finRange i)
    simp only [rankOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    obtain ⟨-, hr | hr⟩ := hr
    · exfalso
      omega
    set jl := max 0 ⌊ofL (narrowRun s0 s1 l u steps).1 i * 16000⌋
    set jh := min 2079 ⌊ofL (narrowRun s0 s1 l u steps).2 i * 16000⌋
    have hjl' : jl ≤ j i := max_le hj0 hjl
    have hjh' : j i ≤ jh := le_min (by omega) hjh
    obtain ⟨hk, hv⟩ := rankWalk_sound _ _ (Gs.getD i []) _ jl _ (le_max_left _ _) hr
      (j i - jl).toNat (by omega)
    have ek : jl + ((j i - jl).toNat : ℤ) = j i := by omega
    rw [ek] at hv
    simp only [List.getElem_drop] at hv
    have hidx : jl.toNat + (j i - jl).toNat = (j i).toNat := by omega
    have hjr : (j i).toNat < recs.length := by omega
    obtain ⟨ha, t, ht, htt⟩ := recsOK_sound recs 0 hrecs (j i).toNat hjr
    simp only [hidx] at hv
    have ej : (0 : ℤ) + ((j i).toNat : ℤ) = j i := by omega
    rw [ej] at ha ht
    have hpair := findT_sound hblk ht (X i) (Y i) (hXY i).1 (hXY i).2.1 (hXY i).2.2.1
      (hXY i).2.2.2.1 (hXY i).2.2.2.2
    have hA' : recs[(j i).toNat].1 ≤ cellLow (polyA m) MA 16000 (j i - 16000) := by
      unfold cellLow; rw [hcvA, hcvA]; exact ha
    have hc : (0 : ℤ) ≤ 2 * (11 - (i : ℤ)) := by have := i.isLt; omega
    have hct := mul_le_mul_of_nonneg_left (htt.trans hpair) hc
    rw [hon i, ordFloor_eq]
    linarith
  -- the bins and the dynamic program
  set x : Fin 12 → ℕ := fun i => (j i / 8).toNat with hx
  have hxsum : ((List.ofFn x).sum : ℤ) = ∑ i, j i / 8 := by
    rw [List.sum_ofFn]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hj i).1; simp only [x]; omega
  have hdp := dpVal_le (L := ⌊s0 * 2000⌋ - 12) (U := ⌊s1 * 2000⌋.toNat)
    (fun g hg => hGn g hg) (xs := List.ofFn x) (by simp [hGl])
    (List.pairwise_ofFn.mpr fun a b hab => by
      have := hmono a b hab.le; simp only [x]; omega)
    (fun y hy => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      have := hranks i (List.mem_finRange i)
      simp only [rankOK, Bool.and_eq_true, decide_eq_true_eq] at this
      have hh := (hj i).2.2.2
      have hh' := (hj i).2.1
      simp only [x]; omega)
    hnb (by omega) (by omega)
  rw [sum_twelve Gs hGl x] at hdp
  have htot : need ≤ ∑ i : Fin 12, (cellLow (polyA m) MA 16000 (j i - 16000)
      + 2 * (11 - (i : ℤ)) * (btLow m M1 M2 M3 (X i) + btLow m M1 M2 M3 (Y i))
      + ordFloor (ordO m.ord i) (j i)) :=
    hneed.trans (hdp.trans (Finset.sum_le_sum fun i _ => hcost i))
  have htotQ : (need : ℚ) ≤ ((∑ i : Fin 12, (cellLow (polyA m) MA 16000 (j i - 16000)
      + 2 * (11 - (i : ℤ)) * (btLow m M1 M2 M3 (X i) + btLow m M1 M2 M3 (Y i))
      + ordFloor (ordO m.ord i) (j i)) : ℤ) : ℚ) := by exact_mod_cast htot
  push_cast at htotQ
  have h10 : (0 : ℚ) < 10 ^ 9 := by norm_num
  have := div_le_div_of_nonneg_right htotQ h10.le
  linarith

/-! ### Evaluation of the residuals over `ℚ` -/

theorem zonP_eval_q (K : ℕ) (z : ℕ → ℚ) (r : ℚ) : (zonP K z).eval r
    = ∑ k ∈ Finset.range K, z (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) * Uq (k + 1) r := by
  unfold zonP
  rw [eval_finsetSum]
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, eval_mul, eval_C,
      U_eval_eq r (n + 1)]

theorem hP_eval_q (r : ℚ) :
    hP.eval r = 4096 / 81 * ((r + 1) * (r + 1 / 2) * r * (r - 1 / 2)) ^ 2 := by
  simp [hP]

theorem polyA_eval_q (m : BoxMult) (r : ℚ) : (polyA m).eval r =
    4096 / 81 * ((r + 1) * (r + 1 / 2) * r * (r - 1 / 2)) ^ 2
      - ∑ k ∈ Finset.range m.K, m.z (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) * Uq (k + 1) r
      + (m.whi - m.wlo) * (1 + r) := by
  simp [polyA, zonP_eval_q, hP_eval_q]

theorem polyB_eval_q (m : BoxMult) (r0 r : ℚ) : (polyB m r0).eval r =
    4096 / 81 * ((r + 1) * (r + 1 / 2) * r * (r - 1 / 2)) ^ 2
      - ∑ k ∈ Finset.range m.K, m.z (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) * Uq (k + 1) r
      - m.wE / 4 * (r - r0) ^ 2 := by
  simp [polyB, zonP_eval_q, hP_eval_q]

theorem sum_Icc_one (K : ℕ) (z : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 K, z k = ∑ k ∈ Finset.range K, z (k + 1) := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-! ### Closed forms of `Uq` up to degree 17 and of `Tq` up to degree 15 -/

theorem Uq_13 (r : ℚ) : Uq 13 r = 2 * r * Uq 12 r - Uq 11 r := rfl
theorem Uq_14 (r : ℚ) : Uq 14 r = 2 * r * Uq 13 r - Uq 12 r := rfl
theorem Uq_15 (r : ℚ) : Uq 15 r = 2 * r * Uq 14 r - Uq 13 r := rfl
theorem Uq_16 (r : ℚ) : Uq 16 r = 2 * r * Uq 15 r - Uq 14 r := rfl
theorem Uq_17 (r : ℚ) : Uq 17 r = 2 * r * Uq 16 r - Uq 15 r := rfl

theorem Tq_13 (r : ℚ) : Tq 13 r = 2 * r * Tq 12 r - Tq 11 r := rfl
theorem Tq_14 (r : ℚ) : Tq 14 r = 2 * r * Tq 13 r - Tq 12 r := rfl
theorem Tq_15 (r : ℚ) : Tq 15 r = 2 * r * Tq 14 r - Tq 13 r := rfl

theorem Uq_eq_13 (r : ℚ) : Uq 13 r = 14 * r - 448 * r ^ 3 + 4032 * r ^ 5 - 15360 * r ^ 7
    + 28160 * r ^ 9 - 24576 * r ^ 11 + 8192 * r ^ 13 := by
  rw [Uq_13, Uq_eq_12, Uq_eq_11]; ring

theorem Uq_eq_14 (r : ℚ) : Uq 14 r = -1 + 112 * r ^ 2 - 2016 * r ^ 4 + 13440 * r ^ 6
    - 42240 * r ^ 8 + 67584 * r ^ 10 - 53248 * r ^ 12 + 16384 * r ^ 14 := by
  rw [Uq_14, Uq_eq_13, Uq_eq_12]; ring

theorem Uq_eq_15 (r : ℚ) : Uq 15 r = -16 * r + 672 * r ^ 3 - 8064 * r ^ 5 + 42240 * r ^ 7
    - 112640 * r ^ 9 + 159744 * r ^ 11 - 114688 * r ^ 13 + 32768 * r ^ 15 := by
  rw [Uq_15, Uq_eq_14, Uq_eq_13]; ring

theorem Uq_eq_16 (r : ℚ) : Uq 16 r = 1 - 144 * r ^ 2 + 3360 * r ^ 4 - 29568 * r ^ 6
    + 126720 * r ^ 8 - 292864 * r ^ 10 + 372736 * r ^ 12 - 245760 * r ^ 14 + 65536 * r ^ 16 := by
  rw [Uq_16, Uq_eq_15, Uq_eq_14]; ring

theorem Uq_eq_17 (r : ℚ) : Uq 17 r = 18 * r - 960 * r ^ 3 + 14784 * r ^ 5 - 101376 * r ^ 7
    + 366080 * r ^ 9 - 745472 * r ^ 11 + 860160 * r ^ 13 - 524288 * r ^ 15 + 131072 * r ^ 17 := by
  rw [Uq_17, Uq_eq_16, Uq_eq_15]; ring

theorem Tq_eq_13 (r : ℚ) : Tq 13 r = 13 * r - 364 * r ^ 3 + 2912 * r ^ 5 - 9984 * r ^ 7
    + 16640 * r ^ 9 - 13312 * r ^ 11 + 4096 * r ^ 13 := by
  rw [Tq_13, Tq_eq_12, Tq_eq_11]; ring

theorem Tq_eq_14 (r : ℚ) : Tq 14 r = -1 + 98 * r ^ 2 - 1568 * r ^ 4 + 9408 * r ^ 6 - 26880 * r ^ 8
    + 39424 * r ^ 10 - 28672 * r ^ 12 + 8192 * r ^ 14 := by
  rw [Tq_14, Tq_eq_13, Tq_eq_12]; ring

theorem Tq_eq_15 (r : ℚ) : Tq 15 r = -15 * r + 560 * r ^ 3 - 6048 * r ^ 5 + 28800 * r ^ 7
    - 70400 * r ^ 9 + 92160 * r ^ 11 - 61440 * r ^ 13 + 16384 * r ^ 15 := by
  rw [Tq_15, Tq_eq_14, Tq_eq_13]; ring


/-! ### End values in natural-number arithmetic

The kernel evaluates `ℕ` arithmetic on literals natively; an integer polynomial `F(i)` is evaluated
at `x = i + s ≥ 0` as the difference of two polynomials with natural coefficients in `x`. -/

/-- Horner's rule over `ℕ`: `Σ_k c_k x^k`. -/
def hornN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, x => c + x * hornN cs x

/-- Horner's rule over `ℤ`. -/
def hornZ : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, x => c + x * hornZ cs x

theorem hornN_cast : ∀ (cs : List ℕ) (x : ℕ),
    ((hornN cs x : ℕ) : ℤ) = hornZ (cs.map fun c : ℕ => (c : ℤ)) (x : ℤ)
  | [], _ => by simp [hornN, hornZ]
  | c :: cs, x => by simp [hornN, hornZ, hornN_cast cs x]

/-- The end values `F(i)/den` read in natural-number arithmetic where `i + s ≥ 0`. -/
def cvNat (P Nn : List ℕ) (s : ℤ) (den : ℕ) (F : ℤ → ℤ) (i : ℤ) : ℤ :=
  if 0 ≤ i + s then (((hornN P (i + s).toNat : ℕ) : ℤ) - ((hornN Nn (i + s).toNat : ℕ) : ℤ)) / den
  else F i / den

theorem cvNat_eq {P Nn : List ℕ} {s : ℤ} {den : ℕ} {F : ℤ → ℤ}
    (hF : ∀ i : ℤ, hornZ (P.map fun c : ℕ => (c : ℤ)) (i + s)
      - hornZ (Nn.map fun c : ℕ => (c : ℤ)) (i + s) = F i) (i : ℤ) :
    cvNat P Nn s den F i = F i / den := by
  unfold cvNat
  split_ifs with h
  · rw [hornN_cast, hornN_cast, Int.toNat_of_nonneg h, hF]
  · rfl

/-! ### The data shared by all boxes -/

/-- The narrowing of the deposit's `rank_ranges`: three rounds of (prefix maxima of `lo`, suffix
minima of `hi`, the two sum rules rank by rank), then the prefix maxima and suffix minima. -/
def stdSteps : List NStep :=
    [.oLo 1 0, .oLo 2 1, .oLo 3 2, .oLo 4 3, .oLo 5 4, .oLo 6 5, .oLo 7 6, .oLo 8 7, .oLo 9 8,
    .oLo 10 9, .oLo 11 10, .oHi 10 11, .oHi 9 10, .oHi 8 9, .oHi 7 8, .oHi 6 7, .oHi 5 6, .oHi 4 5,
    .oHi 3 4, .oHi 2 3, .oHi 1 2, .oHi 0 1, .sLo 0, .sHi 0, .sLo 1, .sHi 1, .sLo 2, .sHi 2, .sLo 3,
    .sHi 3, .sLo 4, .sHi 4, .sLo 5, .sHi 5, .sLo 6, .sHi 6, .sLo 7, .sHi 7, .sLo 8, .sHi 8, .sLo 9,
    .sHi 9, .sLo 10, .sHi 10, .sLo 11, .sHi 11, .oLo 1 0, .oLo 2 1, .oLo 3 2, .oLo 4 3, .oLo 5 4,
    .oLo 6 5, .oLo 7 6, .oLo 8 7, .oLo 9 8, .oLo 10 9, .oLo 11 10, .oHi 10 11, .oHi 9 10, .oHi 8 9,
    .oHi 7 8, .oHi 6 7, .oHi 5 6, .oHi 4 5, .oHi 3 4, .oHi 2 3, .oHi 1 2, .oHi 0 1, .sLo 0, .sHi 0,
    .sLo 1, .sHi 1, .sLo 2, .sHi 2, .sLo 3, .sHi 3, .sLo 4, .sHi 4, .sLo 5, .sHi 5, .sLo 6, .sHi 6,
    .sLo 7, .sHi 7, .sLo 8, .sHi 8, .sLo 9, .sHi 9, .sLo 10, .sHi 10, .sLo 11, .sHi 11, .oLo 1 0,
    .oLo 2 1, .oLo 3 2, .oLo 4 3, .oLo 5 4, .oLo 6 5, .oLo 7 6, .oLo 8 7, .oLo 9 8, .oLo 10 9,
    .oLo 11 10, .oHi 10 11, .oHi 9 10, .oHi 8 9, .oHi 7 8, .oHi 6 7, .oHi 5 6, .oHi 4 5, .oHi 3 4,
    .oHi 2 3, .oHi 1 2, .oHi 0 1, .sLo 0, .sHi 0, .sLo 1, .sHi 1, .sLo 2, .sHi 2, .sLo 3, .sHi 3,
    .sLo 4, .sHi 4, .sLo 5, .sHi 5, .sLo 6, .sHi 6, .sLo 7, .sHi 7, .sLo 8, .sHi 8, .sLo 9, .sHi 9,
    .sLo 10, .sHi 10, .sLo 11, .sHi 11, .oLo 1 0, .oLo 2 1, .oLo 3 2, .oLo 4 3, .oLo 5 4, .oLo 6 5,
    .oLo 7 6, .oLo 8 7, .oLo 9 8, .oLo 10 9, .oLo 11 10, .oHi 10 11, .oHi 9 10, .oHi 8 9, .oHi 7 8,
    .oHi 6 7, .oHi 5 6, .oHi 4 5, .oHi 3 4, .oHi 2 3, .oHi 1 2, .oHi 0 1]

/-- The records of the cells `0 ≤ j < 2080` read off the end values of `r_𝖠` and the blocks. -/
def mkRecs (cvA : ℤ → ℤ) (bs : List PBlock) : List (ℤ × ℤ) :=
  (List.range 2080).map fun j : ℕ =>
    (min (cvA ((j : ℤ) - 16000)) (cvA ((j : ℤ) - 16000 + 1)), (findT bs ((j : ℤ) - 16000)).getD 0)

end D4Packing.Bridge.BoxCert
