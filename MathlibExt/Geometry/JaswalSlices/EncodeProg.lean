/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.EncodeCert
public import Init.Internal.Order.While

/-!
# An encoder for Jaswal's program file, and the decoder reading it back

`RawProg` holds the program file as its fields; `RawProg.render` writes its text.
`decodeProg_render`: under `RawProg.WF`, Jaswal's decoder `decodeProg` reads `P.toProg` back
from `P.render`. `mkProg` builds a `RawProg` from packed natural numbers (`rpolyC`), for which
`RawProg.WF` reduces to a short boolean check (`mkProg_wf`).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files

/-! ### Segments of the lines of a file -/

/-- The lines `xs` stand in `L` from index `i` on. -/
def Seg (L : Array String) (i : Nat) (xs : List String) : Prop :=
  ∀ j (h : j < xs.length), L.getD (i + j) "" = xs[j]

theorem seg_append {L : Array String} {i : Nat} {xs ys : List String} :
    Seg L i (xs ++ ys) ↔ Seg L i xs ∧ Seg L (i + xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [h j (by simp; omega), List.getElem_append_left hj]
    · rw [Nat.add_assoc, h (xs.length + j) (by simp; omega), List.getElem_append_right (by omega)]
      simp
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < xs.length
    · rw [h1 j hj', List.getElem_append_left hj']
    · have := h2 (j - xs.length) (by simp at hj; omega)
      rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
      rw [this, List.getElem_append_right (by omega)]

theorem seg_cons {L : Array String} {i : Nat} {x : String} {xs : List String} :
    Seg L i (x :: xs) ↔ L.getD i "" = x ∧ Seg L (i + 1) xs := by
  rw [show x :: xs = [x] ++ xs from rfl, seg_append]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1 0 (by simp), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun j hj => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simpa using h1, h2⟩

theorem seg_flatten {L : Array String} {i : Nat} {ls : List (List String)} (h : Seg L i ls.flatten)
    (k : Nat) (hk : k < ls.length) : Seg L (i + (ls.take k).flatten.length) ls[k] := by
  have e : ls.flatten = (ls.take k).flatten ++ (ls[k] ++ (ls.drop (k + 1)).flatten) := by
    have e2 : ls = ls.take k ++ ls[k] :: ls.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
    conv => lhs; rw [e2]
    simp only [List.flatten_append, List.flatten_cons]
  rw [e, seg_append, seg_append] at h
  exact h.2.1

theorem seg_toArray (xs : List String) : Seg xs.toArray 0 xs := by
  intro j hj
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, Nat.zero_add,
    List.getElem?_eq_getElem hj]
  rfl

/-! ### Polynomials -/

/-- A polynomial of a file, its coefficients as written. -/
abbrev RPoly := List (RTok × List Nat)

/-- The polynomial that the file states. -/
def RPoly.val (p : RPoly) : SPoly := p.map fun m => (m.1.val, m.2)

/-- The line of a monomial. -/
def monoLine (m : RTok × List Nat) : String := lineS (m.1.str :: m.2.map toString)

/-- The lines of a polynomial: `POLY t` and its `t` monomials. -/
def polyLines (p : RPoly) : List String := lineS ["POLY", toString p.length] :: p.map monoLine

theorem toks_lit {s : String} (h : ' ' ∉ s.toList ∧ '\n' ∉ s.toList) : TokOK s := h

theorem toks_monoLine (m : RTok × List Nat) : toks (monoLine m) = m.1.str :: m.2.map toString := by
  refine toks_lineS (by simp) fun t ht => ?_
  simp only [List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨n, -, rfl⟩
  · exact tokOK_rtok _
  · exact tokOK_nat n

theorem toks_polyHead (p : RPoly) :
    toks (lineS ["POLY", toString p.length]) = ["POLY", toString p.length] := by
  refine toks_lineS (by simp) fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact toks_lit (by decide)
  · exact tokOK_nat _

theorem mapM_toNat?_toString (es : List Nat) : (es.map toString).mapM String.toNat? = some es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.map_cons, List.mapM_cons, String.toNat?_toString, ih]; rfl

theorem skipPoly_spec {L : Array String} {i : Nat} {p : RPoly} (h : Seg L i (polyLines p)) :
    skipPoly L i = some (i + 1 + p.length) := by
  have h0 := (seg_cons.1 h).1
  unfold skipPoly
  rw [h0, toks_polyHead]
  simp

theorem polyAt_spec {L : Array String} {i nv : Nat} {p : RPoly} (h : Seg L i (polyLines p))
    (hp : ∀ m ∈ p, m.2.length = nv) : polyAt L i nv = some (p.val, i + 1 + p.length) := by
  have h0 := (seg_cons.1 h).1
  have h1 := (seg_cons.1 h).2
  unfold polyAt
  rw [h0, toks_polyHead]
  simp only [String.toNat?_toString, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [forIn_range_eq' p.length _ (fun k => ((p.take k).map fun m => (m.1.val, m.2)).reverse) []
    rfl ?step]
  · simp [RPoly.val]
  · intro k hk
    have hl := h1 k (by simpa using hk)
    simp only [List.getElem_map] at hl
    rw [hl, toks_monoLine]
    simp only [List.length_map, hp _ (List.getElem_mem hk)]
    rw [guard_some trivial]
    simp only [ratTok_str, mapM_toNat?_toString, Option.bind_some, Option.some.injEq,
      ForInStep.yield.injEq]
    simp only [List.map_take]
    rw [rev_take_succ _ k (by simpa using hk)]
    simp


/-! ### The program file -/

/-- A multiplier of the program file as written. -/
structure RawMult where
  /-- Its name. -/
  name : String
  /-- Its family. -/
  fam : Nat
  /-- Its parts: weight and vector. -/
  parts : List (RPoly × List RPoly)

/-- The program file as written. -/
structure RawProg where
  /-- The irreducible representations `(λ₁, λ₂)` and the lines of their blocks. -/
  irreps : List ((Nat × Nat) × List (List Nat))
  /-- The zonal polynomials: the fields of their headers and the polynomials. -/
  zonal : List (List Nat × RPoly)
  /-- The multipliers. -/
  mults : List RawMult

/-- The lines of an irreducible representation. -/
def irrepLines (e : (Nat × Nat) × List (List Nat)) : List String :=
  lineS ["IRREP", toString e.1.1, toString e.1.2, toString e.2.length] ::
    e.2.map fun row => lineS (row.map toString)

/-- The lines of a zonal polynomial. -/
def zonalLines (z : List Nat × RPoly) : List String :=
  lineS ("ZONAL" :: z.1.map toString) :: polyLines z.2

/-- The lines of a part of a multiplier. -/
def partLines (wv : RPoly × List RPoly) : List String :=
  "WEIGHT" :: (polyLines wv.1 ++ lineS ["VECTOR", toString wv.2.length] ::
    (wv.2.map polyLines).flatten)

/-- The header line of a multiplier. -/
def multHead (m : RawMult) : String :=
  lineS ("MULT" :: (toks m.name ++ ["FAMILY", toString m.fam, "RANK", toString m.parts.length]))

/-- The lines of a multiplier. -/
def multLines (m : RawMult) : List String := multHead m :: (m.parts.map partLines).flatten

/-- The first line of the program file. -/
def progHead : String := "PROGRAMME n 4 t 2 N 24 a 1003/2000 d1 14 delta 16"

/-- The lines of the program file. -/
def RawProg.lines (P : RawProg) : List String :=
  progHead :: lineS ["IRREPS", toString P.irreps.length] ::
    ((P.irreps.map irrepLines).flatten ++ (P.zonal.map zonalLines).flatten ++
      lineS ["MULTIPLIERS", toString P.mults.length] :: (P.mults.map multLines).flatten ++ ["END"])

/-- The text of the program file. -/
def RawProg.render (P : RawProg) : String := joinLines P.lines

/-- The multiplier that the file states. -/
def RawMult.val (m : RawMult) : Mult :=
  ⟨m.name, m.fam, m.parts.map fun wv => (wv.1.val, wv.2.map RPoly.val)⟩

/-- The program that the file states. -/
def RawProg.toProg (P : RawProg) : Prog :=
  ⟨P.irreps.map fun e => (e.1, e.2.length), P.zonal.length, P.mults.map RawMult.val⟩

/-- The conditions under which the decoder reads back `P.toProg` from `P.render`. -/
structure RawProg.WF (P : RawProg) : Prop where
  rows : ∀ e ∈ P.irreps, ∀ row ∈ e.2, row ≠ []
  names : ∀ m ∈ P.mults, '\n' ∉ m.name.toList
  vars : ∀ m ∈ P.mults, ∀ wv ∈ m.parts, (∀ q ∈ wv.1, q.2.length = nvars m.fam) ∧
    ∀ v ∈ wv.2, ∀ q ∈ v, q.2.length = nvars m.fam


theorem headOK_nat (n : Nat) : HeadOK (toString n) := by
  refine ⟨String.toString_nat_ne_nil n, fun h => ?_⟩
  have := String.mem_toString_nat (List.mem_of_head? h)
  simp at this

theorem headOK_rtok (t : RTok) : HeadOK t.str := by
  obtain ⟨z, _ | k⟩ := t
  · exact headOK_int z
  · obtain ⟨h1, h2⟩ := headOK_int z
    have key : ∀ (a : List Char) (rest : List (List Char)) (sep : List Char), a ≠ [] →
        (sep.intercalate (a :: rest)).head? = a.head? ∧ sep.intercalate (a :: rest) ≠ [] := by
      intro a rest sep ha
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil ha
      cases rest <;> simp
    have := key (toString z).toList [(toString (k + 1)).toList] ['/'] h1
    have e : (RTok.str (z, some k)).toList =
        ['/'].intercalate [(toString z).toList, (toString (k + 1)).toList] := by
      simp only [RTok.str, String.toList_intercalate, List.map_cons, List.map_nil]
      rfl
    refine ⟨?_, ?_⟩ <;> rw [e]
    · exact this.2
    · rw [this.1]; exact h2

theorem lineOK_kw {k : String} {ts : List String} (hk : HeadOK k ∧ TokOK k)
    (h : ∀ t ∈ ts, TokOK t) : LineOK (lineS (k :: ts)) :=
  lineOK_lineS hk.1 fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hk.2
    · exact h u hu

theorem polyLines_ok (p : RPoly) : ∀ l ∈ polyLines p, LineOK l := by
  intro l hl
  simp only [polyLines, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨m, -, rfl⟩
  · refine lineOK_kw ⟨headOK_lit (by decide), toks_lit (by decide)⟩ ?_
    simpa using tokOK_nat _
  · refine lineOK_lineS (headOK_rtok _) fun u hu => ?_
    simp only [List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | ⟨n, -, rfl⟩
    · exact tokOK_rtok _
    · exact tokOK_nat n

theorem RawProg.lines_ok (P : RawProg) (hP : P.WF) : ∀ l ∈ P.lines, LineOK l := by
  intro l hl
  simp only [RawProg.lines, List.mem_cons, List.mem_append, List.mem_flatten, List.mem_map,
    List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | ((⟨ls, ⟨e, he, rfl⟩, hl⟩ | ⟨ls, ⟨z, -, rfl⟩, hl⟩) |
    rfl | ⟨ls, ⟨m, hm, rfl⟩, hl⟩) | rfl
  · exact lineOK_lit (by decide)
  · exact lineOK_kw ⟨headOK_lit (by decide), toks_lit (by decide)⟩ (by simpa using tokOK_nat _)
  · simp only [irrepLines, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨row, hrow, rfl⟩
    · refine lineOK_kw ⟨headOK_lit (by decide), toks_lit (by decide)⟩ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl | rfl) <;> exact tokOK_nat _
    · obtain ⟨n, ns, hn⟩ := List.exists_cons_of_ne_nil (hP.rows e he row hrow)
      rw [hn, List.map_cons]
      refine lineOK_lineS (headOK_nat n) fun u hu => ?_
      simp only [List.mem_cons, List.mem_map] at hu
      rcases hu with rfl | ⟨n, -, rfl⟩ <;> exact tokOK_nat _
  · simp only [zonalLines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · refine lineOK_kw ⟨headOK_lit (by decide), toks_lit (by decide)⟩ ?_
      intro t ht
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 ht
      exact tokOK_nat n
    · exact polyLines_ok _ l hl
  · exact lineOK_kw ⟨headOK_lit (by decide), toks_lit (by decide)⟩ (by simpa using tokOK_nat _)
  · simp only [multLines, List.mem_cons, List.mem_flatten, List.mem_map] at hl
    rcases hl with rfl | ⟨ls, ⟨wv, -, rfl⟩, hl⟩
    · refine lineOK_kw ⟨headOK_lit (by decide), toks_lit (by decide)⟩ ?_
      intro t ht
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ht | rfl | rfl | rfl | rfl
      · exact tokOK_toks (hP.names m hm) ht
      · exact toks_lit (by decide)
      · exact tokOK_nat _
      · exact toks_lit (by decide)
      · exact tokOK_nat _
    · simp only [partLines, List.mem_cons, List.mem_append, List.mem_flatten, List.mem_map] at hl
      rcases hl with rfl | hl | rfl | ⟨ls, ⟨v, -, rfl⟩, hl⟩
      · exact lineOK_lit (by decide)
      · exact polyLines_ok _ l hl
      · exact lineOK_kw ⟨headOK_lit (by decide), toks_lit (by decide)⟩ (by simpa using tokOK_nat _)
      · exact polyLines_ok _ l hl
  · exact lineOK_lit (by decide)


theorem flatLen_succ {α : Type} (l : List α) (f : α → List String) (k : Nat) (hk : k < l.length) :
    ((l.take (k + 1)).map f).flatten.length =
      ((l.take k).map f).flatten.length + (f l[k]).length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]

theorem seg_congr {L : Array String} {i j : Nat} {xs : List String} (h : i = j) (hs : Seg L j xs) :
    Seg L i xs := h ▸ hs

theorem getD_congr {L : Array String} {i j : Nat} {x : String} (h : i = j) (hs : L.getD j "" = x) :
    L.getD i "" = x := h ▸ hs

theorem RawProg.seg (P : RawProg) :
    let I := (P.irreps.map irrepLines).flatten
    let Z := (P.zonal.map zonalLines).flatten
    let M := (P.mults.map multLines).flatten
    let L := P.lines.toArray
    L.getD 0 "" = progHead ∧ L.getD 1 "" = lineS ["IRREPS", toString P.irreps.length] ∧
    Seg L 2 I ∧ Seg L (2 + I.length) Z ∧
    L.getD (2 + I.length + Z.length) "" = lineS ["MULTIPLIERS", toString P.mults.length] ∧
    Seg L (3 + I.length + Z.length) M ∧ L.getD (3 + I.length + Z.length + M.length) "" = "END" ∧
    L.size = 3 + I.length + Z.length + M.length + 1 := by
  intro I Z M L
  have e : P.lines = [progHead, lineS ["IRREPS", toString P.irreps.length]] ++ I ++ Z ++
      [lineS ["MULTIPLIERS", toString P.mults.length]] ++ M ++ ["END"] := by
    simp [RawProg.lines, I, Z, M]
  have h : Seg L 0 ([progHead, lineS ["IRREPS", toString P.irreps.length]] ++ I ++ Z ++
      [lineS ["MULTIPLIERS", toString P.mults.length]] ++ M ++ ["END"]) := by
    rw [← e]; exact seg_toArray _
  simp only [seg_append] at h
  obtain ⟨⟨⟨⟨⟨h01, hI⟩, hZ⟩, hMu⟩, hM⟩, hE⟩ := h
  have g : ∀ {i : Nat} {x : String}, Seg L i [x] → L.getD i "" = x := fun h => by
    simpa using h 0 (by simp)
  have h0 := h01 0 (by simp)
  have h1 := h01 1 (by simp)
  simp only [List.length_cons, List.length_nil, List.length_append] at hI hZ hMu hM hE
  refine ⟨h0, h1, seg_congr (by omega) hI, seg_congr (by omega) hZ,
    getD_congr (by omega) (g hMu), seg_congr (by omega) hM, getD_congr (by omega) (g hE), ?_⟩
  simp [L, e]
  omega

theorem toks_zonalHead (hdr : List Nat) :
    toks (lineS ("ZONAL" :: hdr.map toString)) = "ZONAL" :: hdr.map toString :=
  toks_lineS (by simp) fun t ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact toks_lit (by decide)
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 ht; exact tokOK_nat n

theorem multHead_toArray (nm : List String) (f r : String) :
    let a := ("MULT" :: (nm ++ ["FAMILY", f, "RANK", r])).toArray
    a.size = nm.length + 5 ∧ a.getD 0 "" = "MULT" ∧ a.getD (a.size - 4) "" = "FAMILY" ∧
    a.getD (a.size - 3) "" = f ∧ a.getD (a.size - 2) "" = "RANK" ∧ a.getD (a.size - 1) "" = r ∧
    (a.extract 1 (a.size - 4)).toList = nm := by
  intro a
  have hs : a.size = nm.length + 5 := by simp [a]
  have g : ∀ j, j < 4 → a.getD (nm.length + 1 + j) "" = ["FAMILY", f, "RANK", r][j]?.getD "" := by
    intro j _
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      show nm.length + 1 + j = ("MULT" :: nm).length + j by simp, ← List.cons_append,
      List.getElem?_append_right (by omega)]
    simp
  refine ⟨hs, by simp [a, Array.getD_eq_getD_getElem?], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, show nm.length + 5 - 4 = nm.length + 1 + 0 by omega, g 0 (by omega)]; rfl
  · rw [hs, show nm.length + 5 - 3 = nm.length + 1 + 1 by omega, g 1 (by omega)]; rfl
  · rw [hs, show nm.length + 5 - 2 = nm.length + 1 + 2 by omega, g 2 (by omega)]; rfl
  · rw [hs, show nm.length + 5 - 1 = nm.length + 1 + 3 by omega, g 3 (by omega)]; rfl
  · rw [hs, Array.toList_extract]
    simp [a, List.extract]

theorem zonal_len_le (zs : List (List Nat × RPoly)) :
    zs.length ≤ ((zs.map zonalLines).flatten).length := by
  induction zs with
  | nil => simp
  | cons z zs ih => simp only [List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons, zonalLines]; omega

theorem partLines_length (wv : RPoly × List RPoly) :
    (partLines wv).length = wv.1.length + 3 + ((wv.2.map polyLines).flatten).length := by
  simp only [partLines, polyLines, List.length_cons, List.length_append, List.length_map]
  omega

/-- The `while` loop of `decodeProg` over the zonal polynomials. -/
theorem zonal_loop (L : Array String)
    (f : Unit → Nat × Nat × Nat → Option (ForInStep (Nat × Nat × Nat)))
    (hf : ∀ s, f () s = if s.2.2 > 0 ∧ (toks (L.getD s.1 "")).headD "" = "ZONAL" then
      (skipPoly L (s.1 + 1)).bind (fun x => some (.yield (x, s.2.1 + 1, s.2.2 - 1)))
      else some (.done (s.1, s.2.1, s.2.2))) :
    ∀ (zs : List (List Nat × RPoly)) (i nz fuel : Nat), Seg L i (zs.map zonalLines).flatten →
      (toks (L.getD (i + (zs.map zonalLines).flatten.length) "")).headD "" ≠ "ZONAL" →
      zs.length ≤ fuel →
      forIn Lean.Loop.mk (i, nz, fuel) f =
        some (i + (zs.map zonalLines).flatten.length, nz + zs.length, fuel - zs.length) := by
  intro zs
  induction zs with
  | nil =>
    intro i nz fuel _ hz _
    show Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail, hf]
    simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero] at hz ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hz h.2))]
    rfl
  | cons z zs ih =>
    intro i nz fuel hs hz hf'
    simp only [List.map_cons, List.flatten_cons] at hs hz ⊢
    rw [seg_append] at hs
    obtain ⟨h1, h2⟩ := hs
    have hh := (seg_cons.1 h1).1
    have hp := (seg_cons.1 h1).2
    show Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail, hf]
    simp only [List.length_cons] at hf'
    rw [ite_eq_left_of_eq_true _ _
      (eq_true ⟨by simp only; omega, by simp only [hh, toks_zonalHead]; rfl⟩)]
    simp only [skipPoly_spec hp, Option.bind_some, Option.bind_eq_bind]
    have hlen : i + 1 + 1 + z.2.length = i + (zonalLines z).length := by
      simp [zonalLines, polyLines]; omega
    rw [hlen]
    have := ih (i + (zonalLines z).length) (nz + 1) (fuel - 1) h2
      (by rw [List.length_append, ← Nat.add_assoc] at hz; exact hz) (by omega)
    change Lean.Loop.forIn _ _ _ = _ at this
    show (Lean.Loop.forIn _ _ _) = _
    rw [this, List.length_append]
    simp only [List.length_cons, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩

theorem decodeProg_render (P : RawProg) (hP : P.WF) : decodeProg P.render = some P.toProg := by
  unfold decodeProg RawProg.render
  rw [fileLines_joinLines _ (P.lines_ok hP)]
  obtain ⟨h0, h1, hI, hZ, hMu, hM, hE, hsz⟩ := P.seg
  have kw : ∀ s : String, ' ' ∉ s.toList ∧ '\n' ∉ s.toList → TokOK s := fun _ h => h
  have t1 : toks (P.lines.toArray.getD 1 "") = ["IRREPS", toString P.irreps.length] := by
    rw [h1]; exact toks_lineS (by simp) (by simpa using ⟨kw _ (by decide), tokOK_nat _⟩)
  simp only [h0, t1, String.toNat?_toString]
  rw [guard_some (show progHead = "PROGRAMME n 4 t 2 N 24 a 1003/2000 d1 14 delta 16" from rfl)]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  -- the irreducible representations
  rw [forIn_range_eq' P.irreps.length _ (fun k =>
    (2 + ((P.irreps.take k).map irrepLines).flatten.length,
      ((P.irreps.take k).map fun e => (e.1, e.2.length)).reverse)) _ (by simp) ?irr]
  rotate_left
  · intro k hk
    have hs := seg_flatten hI k (by simpa using hk)
    simp only [List.getElem_map, irrepLines] at hs
    have hh := (seg_cons.1 hs).1
    rw [← List.map_take] at hh
    simp only [hh]
    rw [toks_lineS (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl | rfl | rfl)
      · exact toks_lit (by decide)
      all_goals exact tokOK_nat _)]
    simp only [String.toNat?_toString, Option.bind_some, Option.some.injEq,
      ForInStep.yield.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [flatLen_succ _ _ _ hk]; simp [irrepLines]; omega
    · simp only [List.map_take]
      rw [rev_take_succ _ k (by simpa using hk)]
      simp
  simp only [List.take_length, Option.bind_some]
  -- the zonal polynomials
  have hZend : (toks (P.lines.toArray.getD (2 + ((P.irreps.map irrepLines).flatten).length +
      ((P.zonal.map zonalLines).flatten).length) "")).headD "" ≠ "ZONAL" := by
    rw [hMu, toks_lineS (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl)
      · exact toks_lit (by decide)
      · exact tokOK_nat _)]
    simp only [List.headD_cons]
    decide
  rw [zonal_loop _ _ (fun s => rfl) P.zonal _ 0 _ hZ hZend (by
    rw [hsz]
    have := zonal_len_le P.zonal
    omega)]
  have tM : toks (P.lines.toArray.getD (2 + ((P.irreps.map irrepLines).flatten).length +
      ((P.zonal.map zonalLines).flatten).length) "") =
        ["MULTIPLIERS", toString P.mults.length] := by
    rw [hMu]
    exact toks_lineS (by simp) (by simpa using ⟨kw _ (by decide), tokOK_nat _⟩)
  simp only [Option.bind_some, tM, String.toNat?_toString]
  -- the multipliers
  rw [forIn_range_eq' P.mults.length _ (fun k =>
    (3 + ((P.irreps.map irrepLines).flatten).length + ((P.zonal.map zonalLines).flatten).length +
      ((P.mults.take k).map multLines).flatten.length,
      ((P.mults.take k).map RawMult.val).reverse)) _ (by simp; omega) ?mul]
  rotate_left
  · intro k hk
    have hm : P.mults[k] ∈ P.mults := List.getElem_mem hk
    have hnt := hP.names _ hm
    have hv := hP.vars _ hm
    have hs := seg_flatten hM k (by simpa using hk)
    simp only [List.getElem_map, ← List.map_take] at hs
    rw [multLines, seg_cons] at hs
    obtain ⟨hh, hparts⟩ := hs
    rw [flatLen_succ _ _ _ hk]
    generalize hpdef : (3 + ((P.irreps.map irrepLines).flatten).length +
      ((P.zonal.map zonalLines).flatten).length +
        ((P.mults.take k).map multLines).flatten.length) = p at hh hparts ⊢
    have th : toks (P.lines.toArray.getD p "") = "MULT" :: (toks P.mults[k].name ++
        ["FAMILY", toString P.mults[k].fam, "RANK", toString P.mults[k].parts.length]) := by
      rw [hh, multHead]
      refine toks_lineS (by simp) fun t ht => ?_
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | ht | rfl | rfl | rfl | rfl
      · exact toks_lit (by decide)
      · exact tokOK_toks hnt ht
      · exact toks_lit (by decide)
      · exact tokOK_nat _
      · exact toks_lit (by decide)
      · exact tokOK_nat _
    have hmh := multHead_toArray (toks P.mults[k].name) (toString P.mults[k].fam)
      (toString P.mults[k].parts.length)
    simp only at hmh
    obtain ⟨hsz', h0', hF, hf, hR, hr, hx⟩ := hmh
    have hn1 : 1 ≤ (toks P.mults[k].name).length := List.length_pos_iff.2 (toks_ne_nil _)
    simp only [th, hf, hr, hx, String.toNat?_toString, intercalate_toks]
    rw [guard_some ⟨by rw [hsz']; omega, h0', hF, hR⟩]
    simp only [Option.bind_some]
    rw [forIn_range_eq' P.mults[k].parts.length _ (fun q =>
      (p + 1 + ((P.mults[k].parts.take q).map partLines).flatten.length,
        ((P.mults[k].parts.take q).map fun wv => (wv.1.val, wv.2.map RPoly.val)).reverse)) _
      (by simp) ?parts]
    rotate_left
    · intro q hq
      have hwv := hv _ (List.getElem_mem hq)
      have hs := seg_flatten hparts q (by simpa using hq)
      simp only [List.getElem_map, ← List.map_take] at hs
      rw [partLines, seg_cons, seg_append, seg_cons] at hs
      obtain ⟨hW, hpoly, hV, hvec⟩ := hs
      rw [flatLen_succ _ _ _ hq]
      generalize hjdef : p + 1 + ((P.mults[k].parts.take q).map partLines).flatten.length = j
        at hW hpoly hV hvec ⊢
      rw [guard_some hW]
      simp only [Option.bind_some, polyAt_spec hpoly hwv.1]
      have hV' : toks (P.lines.toArray.getD (j + 1 + 1 + P.mults[k].parts[q].1.length) "") =
          ["VECTOR", toString P.mults[k].parts[q].2.length] := by
        rw [getD_congr (by simp [polyLines]; omega) hV]
        exact toks_lineS (by simp) (by simpa using ⟨kw _ (by decide), tokOK_nat _⟩)
      simp only [hV', String.toNat?_toString, Option.bind_some]
      rw [forIn_range_eq' P.mults[k].parts[q].2.length _ (fun t =>
        (j + 1 + 1 + P.mults[k].parts[q].1.length + 1 +
            ((P.mults[k].parts[q].2.take t).map polyLines).flatten.length,
          ((P.mults[k].parts[q].2.take t).map RPoly.val).reverse)) _ (by simp) ?vec]
      rotate_left
      · intro t ht
        have hs := seg_flatten hvec t (by simpa using ht)
        simp only [List.getElem_map] at hs
        have hs' := seg_congr (i := j + 1 + 1 + P.mults[k].parts[q].1.length + 1 +
          ((P.mults[k].parts[q].2.take t).map polyLines).flatten.length)
          (by simp [polyLines, List.map_take]; omega) hs
        simp only [polyAt_spec hs' (hwv.2 _ (List.getElem_mem ht)), Option.bind_some,
          Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rw [flatLen_succ _ _ _ ht]; simp [polyLines]; omega
        · simp only [List.map_take]
          rw [rev_take_succ _ t (by simpa using ht)]
          simp
      simp only [Option.bind_some, Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq,
        List.take_length, List.reverse_reverse]
      refine ⟨?_, ?_⟩
      · rw [partLines_length]; omega
      · simp only [List.map_take]
        rw [rev_take_succ _ q (by simpa using hq)]
        simp
    simp only [Option.bind_some, Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq,
      List.take_length]
    refine ⟨?_, ?_⟩
    · rw [← hpdef]; simp [multLines]; omega
    · simp only [List.map_take]
      rw [rev_take_succ _ k (by simpa using hk)]
      simp [RawMult.val]
  simp only [List.take_length, Option.bind_some]
  rw [guard_some ⟨hE, hsz.symm⟩]
  simp [RawProg.toProg]

/-! ### Packed data for the program file -/

/-- The integer with zigzag code `z` (`2n ↦ n`, `2n + 1 ↦ -n - 1`). -/
def unzigI (z : Nat) : Int :=
  if z % 2 = 0 then ((z / 2 : Nat) : Int) else -(((z + 1) / 2 : Nat) : Int)

/-- The rational field with codes `z` (zigzag numerator) and `d`: an integer if `d = 0`, else
`num/d`. -/
def rtokOf (z d : Nat) : RTok := (unzigI z, if d = 0 then none else some (d - 1))

/-- The `nv` exponents with base-16 code `e`, most significant first. -/
def expsOf (nv e : Nat) : List Nat := (List.range nv).map fun i => e / 16 ^ (nv - 1 - i) % 16

/-- The polynomial packed as `[z₁, d₁, e₁, z₂, d₂, e₂, …]`. -/
def rpolyOf (nv : Nat) : List Nat → RPoly
  | z :: d :: e :: r => (rtokOf z d, expsOf nv e) :: rpolyOf nv r
  | _ => []

/-- The polynomial packed in chunks. -/
def rpolyC (nv : Nat) (cs : List (List Nat)) : RPoly := rpolyOf nv cs.flatten

theorem rpolyOf_vars (nv : Nat) : ∀ (l : List Nat), ∀ m ∈ rpolyOf nv l, m.2.length = nv
  | z :: d :: e :: r, m, hm => by
    simp only [rpolyOf, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp [expsOf]
    · exact rpolyOf_vars nv r m hm
  | [], _, hm | [_], _, hm | [_, _], _, hm => by simp [rpolyOf] at hm

/-- A multiplier from its name, family, and packed parts (weight; vector). -/
def mkMult (name : String) (fam : Nat) (ps : List (List (List Nat) × List (List (List Nat)))) :
    RawMult :=
  ⟨name, fam, ps.map fun p => (rpolyC (nvars fam) p.1, p.2.map (rpolyC (nvars fam)))⟩

/-- A program from its irreducible representations, zonal polynomials (header; packed polynomial,
`4` variables) and packed multipliers. -/
def mkProg (irreps : List ((Nat × Nat) × List (List Nat)))
    (zonal : List (List Nat × List (List Nat)))
    (mults : List (String × Nat × List (List (List Nat) × List (List (List Nat))))) : RawProg :=
  ⟨irreps, zonal.map fun z => (z.1, rpolyC 4 z.2), mults.map fun m => mkMult m.1 m.2.1 m.2.2⟩

/-- The conditions of `RawProg.WF` that the packing does not give, as one boolean check. -/
def progCheckB (irreps : List ((Nat × Nat) × List (List Nat)))
    (mults : List (String × Nat × List (List (List Nat) × List (List (List Nat))))) : Bool :=
  irreps.all (fun e => e.2.all fun row => !row.isEmpty) &&
    mults.all fun m => !m.1.toList.contains '\n'

theorem mkProg_wf (irreps : List ((Nat × Nat) × List (List Nat)))
    (zonal : List (List Nat × List (List Nat)))
    (mults : List (String × Nat × List (List (List Nat) × List (List (List Nat)))))
    (h : progCheckB irreps mults = true) : (mkProg irreps zonal mults).WF := by
  simp only [progCheckB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at h
  refine ⟨fun e he row hr => by simpa using h.1 e he row hr, ?_, ?_⟩
  · intro m hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    exact h.2 c hc
  · intro m hm wv hwv
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hm
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hwv
    refine ⟨rpolyOf_vars _ _, fun v hv => ?_⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hv
    exact rpolyOf_vars _ _

end MathlibExt.Geometry.JaswalSlices
