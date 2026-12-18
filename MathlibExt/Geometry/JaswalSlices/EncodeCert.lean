/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.FileText

/-!
# An encoder for Jaswal's certificate files, and the decoder reading it back

`RawCert` holds a slice certificate file as its fields; `RawCert.render` writes the file text
(fields separated by one space, every line ended by a newline). `decodeCert_render`: under the
conditions `RawCert.WF` (no field contains a space or newline, cells have 19 fields, blocks are
upper triangles, …), Jaswal's decoder `decodeCert` reads `r.toCert` back from `r.render`.
`RawCert.checkB` is a boolean form of `RawCert.WF` for `decide +kernel`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files

/-- A line of space-separated fields. -/
def lineS (ts : List String) : String := " ".intercalate ts

/-- A field has no space and no newline. -/
def TokOK (t : String) : Prop := ' ' ∉ t.toList ∧ '\n' ∉ t.toList

/-- A field can start a line: it is not empty and does not start with `#`. -/
def HeadOK (t : String) : Prop := t.toList ≠ [] ∧ t.toList.head? ≠ some '#'

theorem toks_lineS {ts : List String} (hne : ts ≠ []) (h : ∀ t ∈ ts, TokOK t) :
    toks (lineS ts) = ts := by
  unfold toks lineS
  have e : (" ".intercalate ts).splitOn " " =
      ((String.singleton ' ').intercalate ts).splitOn (String.singleton ' ') := rfl
  rw [e, String.splitOn_intercalate_single ' ' hne fun t ht => (h t ht).1]

theorem not_mem_intercalate {α : Type} {x : α} {sep : List α} (hs : x ∉ sep) :
    ∀ {ls : List (List α)}, (∀ l ∈ ls, x ∉ l) → x ∉ sep.intercalate ls
  | [], _ => by simp
  | [l], h => by simpa using h l (by simp)
  | l :: l' :: ls, h => by
    rw [List.intercalate_cons_of_ne_nil (by simp)]
    simp only [List.mem_append, not_or]
    exact ⟨⟨h l (by simp), hs⟩, not_mem_intercalate hs fun m hm => h m (by simp [hm])⟩

theorem lineOK_lineS {t : String} {ts : List String} (h0 : HeadOK t)
    (h : ∀ u ∈ t :: ts, TokOK u) : LineOK (lineS (t :: ts)) := by
  unfold LineOK lineS
  rw [String.toList_intercalate]
  have hs : " ".toList = [' '] := by simp
  rw [hs]
  refine ⟨?_, ?_, ?_⟩
  · refine not_mem_intercalate (by simp) fun l hl => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    exact (h u hu).2
  · cases ts <;> simp [List.intercalate, h0.1]
  · obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil h0.1
    have : t.toList.head? = some c := by simp [hc]
    cases ts <;> simpa [List.intercalate, hc, List.head?] using h0.2


/-- A rational as the files write it: `z` (`none`), or `z/(k + 1)` (`some k`). -/
abbrev RTok := Int × Option Nat

/-- The field of a rational. -/
def RTok.str : RTok → String
  | (z, none) => toString z
  | (z, some k) => "/".intercalate [toString z, toString (k + 1)]

/-- The value of a rational. -/
def RTok.val : RTok → Rat
  | (z, none) => (z : Rat)
  | (z, some k) => (z : Rat) / ((k + 1 : Nat) : Rat)

theorem tokOK_int (z : Int) : TokOK (toString z) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases String.mem_toString_int h with h | h <;> simp_all

theorem tokOK_nat (n : Nat) : TokOK (toString n) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> have := String.mem_toString_nat h <;> simp_all

theorem headOK_int (z : Int) : HeadOK (toString z) := by
  refine ⟨String.toString_int_ne_nil z, fun h => ?_⟩
  have := String.mem_toString_int (List.mem_of_head? h)
  simp at this

theorem tokOK_rtok (t : RTok) : TokOK t.str := by
  obtain ⟨z, _ | k⟩ := t
  · exact tokOK_int z
  · simp only [RTok.str]
    rw [show "/" = String.singleton '/' from rfl]
    refine ⟨?_, ?_⟩ <;> rw [String.toList_intercalate] <;>
      refine not_mem_intercalate (by simp) fun l hl => ?_ <;>
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl
    · exact (tokOK_int z).1
    · exact (tokOK_nat _).1
    · exact (tokOK_int z).2
    · exact (tokOK_nat _).2

theorem ratTok_str (t : RTok) : ratTok t.str = some t.val := by
  obtain ⟨z, _ | k⟩ := t
  · unfold ratTok
    have e : (RTok.str (z, none)).splitOn "/" = [toString z] := by
      have h1 := String.splitOn_intercalate_single '/' (ts := [toString z]) (by simp) (by
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst ht
          intro h; rcases String.mem_toString_int h with h | h <;> simp_all)
      rw [String.intercalate_singleton] at h1
      exact h1
    rw [e]
    simp [RTok.val]
  · unfold ratTok
    have e : (RTok.str (z, some k)).splitOn "/" = [toString z, toString (k + 1)] := by
      simp only [RTok.str]
      rw [show "/" = String.singleton '/' from rfl]
      refine String.splitOn_intercalate_single '/' (by simp) ?_
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · intro h; rcases String.mem_toString_int h with h | h <;> simp_all
      · intro h; have := String.mem_toString_nat h; simp_all
    rw [e]
    simp [RTok.val]

/-- A `for` loop over `[:n]` in `Option` that yields `g (k + 1)` from `g k` at each step. -/
theorem forIn_range_eq {β : Type} (n : Nat) (f : Nat → β → Option (ForInStep β)) (g : Nat → β)
    (h : ∀ k < n, f k (g k) = some (.yield (g (k + 1)))) :
    forIn [:n] (g 0) f = some (g n) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  suffices ∀ m a, a + m = n → forIn (List.range' a m 1) (g a) f = some (g n) by
    simpa using this n 0 (by simp)
  intro m
  induction m with
  | zero => intro a ha; simp at ha; subst ha; rfl
  | succ m ih =>
    intro a ha
    rw [List.range'_succ, List.forIn_cons, h a (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact ih (a + 1) (by omega)

theorem forIn_range_eq' {β : Type} (n : Nat) (f : Nat → β → Option (ForInStep β)) (g : Nat → β)
    (init : β) (h0 : init = g 0) (h : ∀ k < n, f k (g k) = some (.yield (g (k + 1)))) :
    forIn [:n] init f = some (g n) := h0 ▸ forIn_range_eq n f g h

theorem rev_take_succ {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).reverse = l[k] :: (l.take k).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp

theorem guard_some {p : Prop} [Decidable p] (h : p) : (guard p : Option Unit) = some () := by
  simp [guard, h]

theorem mapM_toInt?_toString (row : List Int) :
    (row.map toString).mapM String.toInt? = some row := by
  induction row with
  | nil => rfl
  | cons z zs ih => rw [List.map_cons, List.mapM_cons, String.toInt?_toString, ih]; rfl

theorem blockHead_toArray (nm : List String) (t : String) :
    ("BLOCK" :: nm ++ [t]).toArray.size = nm.length + 2 ∧
    ("BLOCK" :: nm ++ [t]).toArray.getD 0 "" = "BLOCK" ∧
    ("BLOCK" :: nm ++ [t]).toArray.getD (("BLOCK" :: nm ++ [t]).toArray.size - 1) "" = t ∧
    (("BLOCK" :: nm ++ [t]).toArray.extract 1
      (("BLOCK" :: nm ++ [t]).toArray.size - 1)).toList = nm := by
  have hs : ("BLOCK" :: nm ++ [t]).toArray.size = nm.length + 2 := by simp
  refine ⟨hs, by simp [Array.getD_eq_getD_getElem?], ?_, ?_⟩
  · rw [hs, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      show nm.length + 2 - 1 = ("BLOCK" :: nm).length by simp,
      List.getElem?_append_right (by simp)]
    simp
  · rw [hs, Array.toList_extract]
    simp [List.extract]


/-- A certificate file as its fields: the encoder writes the file from these. -/
structure RawCert where
  /-- The name of the certificate. -/
  tag : String
  /-- The two numbers of the slice. -/
  lo : RTok
  /-- The second number of the slice. -/
  hi : RTok
  /-- The exponent `P`. -/
  pexp : Nat
  /-- `V_CERT`. -/
  vcert : RTok
  /-- The cells: `l`, `u` and the 17 further fields of the line. -/
  cells : List (RTok × RTok × List RTok)
  /-- The free integers. -/
  free : List (String × Int)
  /-- The blocks: the name, and the rows of the upper triangle. -/
  blocks : List (String × List (List Int))

/-- The line of a cell. -/
def cellLine (c : RTok × RTok × List RTok) : String :=
  lineS ("CELL" :: c.1.str :: c.2.1.str :: c.2.2.map RTok.str)

/-- The line of a free integer. -/
def freeLine (f : String × Int) : String := lineS [f.1, toString f.2]

/-- The lines of a block: its header, then its rows. -/
def blockLines (b : String × List (List Int)) : List String :=
  lineS ("BLOCK" :: toks b.1 ++ [toString b.2.length]) ::
    b.2.map fun row => lineS (row.map toString)

/-- The lines of the file of a certificate. -/
def RawCert.lines (r : RawCert) : List String :=
  [lineS ["CERTIFICATE", r.tag], "N 24", "CAP 1003/2000", "DELTA 16",
    lineS ["SLICE", r.lo.str, r.hi.str], lineS ["DENOM_EXP", toString r.pexp],
    lineS ["V_CERT", r.vcert.str], "CELLS 4"] ++ r.cells.map cellLine ++
  [lineS ["FREE", toString r.free.length]] ++ r.free.map freeLine ++
  [lineS ["BLOCKS", toString r.blocks.length]] ++ (r.blocks.map blockLines).flatten ++ ["END"]

/-- The text of the file of a certificate. -/
def RawCert.render (r : RawCert) : String := joinLines r.lines

/-- The certificate that the file of `r` states. -/
def RawCert.toCert (r : RawCert) : Cert where
  tag := r.tag
  lo := r.lo.val
  hi := r.hi.val
  pexp := r.pexp
  vcert := r.vcert.val
  cells := r.cells.map fun c => (c.1.val, c.2.1.val)
  free := r.free
  blocks := r.blocks.map fun b => (b.1, (b.2.map List.toArray).toArray)

/-- Row `k` of the upper rows `Q` has `Q.length - k` entries. -/
def RowsShape (Q : List (List Int)) : Prop := ∀ k (h : k < Q.length), Q[k].length = Q.length - k

/-- Row `i₀ + k` of a list of `n` rows has `n - (i₀ + k)` entries, checked row by row. -/
def rowsShapeB (n : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, q :: qs => q.length == n - i && rowsShapeB n (i + 1) qs

theorem rowsShapeB_spec (n : Nat) : ∀ (Q : List (List Int)) (i : Nat), rowsShapeB n i Q = true →
    ∀ k (h : k < Q.length), Q[k].length = n - (i + k)
  | [], _, _, k, h => absurd h (by simp)
  | q :: qs, i, h, k, hk => by
    simp only [rowsShapeB, Bool.and_eq_true, beq_iff_eq] at h
    rcases k with _ | k
    · simpa using h.1
    · have := rowsShapeB_spec n qs (i + 1) h.2 k (by simpa using hk)
      simp only [List.getElem_cons_succ, this]; congr 1; omega

theorem rowsShape_of_check (Q : List (List Int)) (h : rowsShapeB Q.length 0 Q = true) :
    RowsShape Q := fun k hk => by simpa using rowsShapeB_spec _ Q 0 h k hk

/-- The conditions under which the decoder reads back `r.toCert` from `r.render`. -/
structure RawCert.WF (r : RawCert) : Prop where
  tag : TokOK r.tag
  cells_len : r.cells.length = 4
  cells : ∀ c ∈ r.cells, c.2.2.length = 17
  free : ∀ f ∈ r.free, TokOK f.1 ∧ HeadOK f.1
  names : ∀ b ∈ r.blocks, '\n' ∉ b.1.toList
  rows : ∀ b ∈ r.blocks, RowsShape b.2


theorem tokOK_toks {s t : String} (h : '\n' ∉ s.toList) (ht : t ∈ toks s) : TokOK t :=
  ⟨(mem_toks ht).1, fun hn => h ((mem_toks ht).2 _ hn)⟩

theorem lineOK_lit {s : String} (h : s.toList ≠ [] ∧ '\n' ∉ s.toList ∧ s.toList.head? ≠ some '#') :
    LineOK s := ⟨h.2.1, h.1, h.2.2⟩

theorem tokOK_lit {s : String} (h : ' ' ∉ s.toList ∧ '\n' ∉ s.toList) : TokOK s := h

theorem headOK_lit {s : String} (h : s.toList ≠ [] ∧ s.toList.head? ≠ some '#') : HeadOK s := h

theorem RawCert.lines_ok (r : RawCert) (hr : r.WF) : ∀ l ∈ r.lines, LineOK l := by
  intro l hl
  simp only [RawCert.lines, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.mem_map, List.mem_flatten, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hl
  · exact lineOK_lineS (headOK_lit (by decide)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨tokOK_lit (by decide), hr.tag⟩)
  · exact lineOK_lit (by decide)
  · exact lineOK_lit (by decide)
  · exact lineOK_lit (by decide)
  · exact lineOK_lineS (headOK_lit (by decide)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨tokOK_lit (by decide), tokOK_rtok _, tokOK_rtok _⟩)
  · exact lineOK_lineS (headOK_lit (by decide)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨tokOK_lit (by decide), tokOK_nat _⟩)
  · exact lineOK_lineS (headOK_lit (by decide)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨tokOK_lit (by decide), tokOK_rtok _⟩)
  · exact lineOK_lit (by decide)
  rcases hl with ((((⟨c, -, rfl⟩ | rfl) | ⟨f, hf, rfl⟩) | rfl) | ⟨ls, ⟨b, hb, rfl⟩, hl⟩) | rfl
  · refine lineOK_lineS (headOK_lit (by decide)) ?_
    simp only [List.mem_cons, List.mem_map, forall_eq_or_imp]
    exact ⟨tokOK_lit (by decide), tokOK_rtok _, tokOK_rtok _, fun u ⟨t, _, e⟩ => e ▸ tokOK_rtok t⟩
  · exact lineOK_lineS (headOK_lit (by decide)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨tokOK_lit (by decide), tokOK_nat _⟩)
  · refine lineOK_lineS (hr.free f hf).2 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(hr.free f hf).1, tokOK_int _⟩
  · exact lineOK_lineS (headOK_lit (by decide)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨tokOK_lit (by decide), tokOK_nat _⟩)
  · simp only [blockLines, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨row, hrow, rfl⟩
    · rw [List.cons_append]
      refine lineOK_lineS (headOK_lit (by decide)) ?_
      intro u hu
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | hu | rfl
      · exact tokOK_lit (by decide)
      · exact tokOK_toks (hr.names b hb) hu
      · exact tokOK_nat _
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hrow
      have hlen := hr.rows b hb k hk
      obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil (l := b.2[k]) (by
        intro e; rw [e] at hlen; simp at hlen; omega)
      rw [hz, List.map_cons]
      refine lineOK_lineS (headOK_int z) ?_
      simp only [List.mem_cons, List.mem_map, forall_eq_or_imp]
      exact ⟨tokOK_int z, fun u ⟨t, _, e⟩ => e ▸ tokOK_int t⟩
  · exact lineOK_lit (by decide)


theorem getD_toArray_mid (A B C : List String) (k : Nat) (hk : k < B.length) :
    (A ++ B ++ C).toArray.getD (A.length + k) "" = B[k] := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  rfl

theorem getD_of_eq {l : List String} (A : List String) (x : String) (C : List String)
    (h : l = A ++ x :: C) : l.toArray.getD A.length "" = x := by
  subst h
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_append_right (by omega)]
  simp

/-- The lines of the first `k` blocks. -/
def blockOff (bs : List (String × List (List Int))) (k : Nat) : Nat :=
  ((bs.take k).map blockLines).flatten.length

theorem blockOff_succ (bs : List (String × List (List Int))) (k : Nat) (hk : k < bs.length) :
    blockOff bs (k + 1) = blockOff bs k + (1 + bs[k].2.length) := by
  unfold blockOff
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
    blockLines, List.length_cons, List.length_map]
  omega

theorem flatten_split (bs : List (String × List (List Int))) (k : Nat) (hk : k < bs.length) :
    (bs.map blockLines).flatten = ((bs.take k).map blockLines).flatten ++ blockLines bs[k] ++
      ((bs.drop (k + 1)).map blockLines).flatten := by
  have e : bs = bs.take k ++ bs[k] :: bs.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  conv => lhs; rw [e]
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
    List.append_assoc]

theorem RawCert.getD_head (r : RawCert) :
    r.lines.toArray.getD 0 "" = lineS ["CERTIFICATE", r.tag] ∧
    r.lines.toArray.getD 1 "" = "N 24" ∧ r.lines.toArray.getD 2 "" = "CAP 1003/2000" ∧
    r.lines.toArray.getD 3 "" = "DELTA 16" ∧
    r.lines.toArray.getD 4 "" = lineS ["SLICE", r.lo.str, r.hi.str] ∧
    r.lines.toArray.getD 5 "" = lineS ["DENOM_EXP", toString r.pexp] ∧
    r.lines.toArray.getD 6 "" = lineS ["V_CERT", r.vcert.str] ∧
    r.lines.toArray.getD 7 "" = "CELLS 4" := by
  simp [RawCert.lines, Array.getD_eq_getD_getElem?]

/-- The first eight lines of a certificate file. -/
def RawCert.head (r : RawCert) : List String :=
  [lineS ["CERTIFICATE", r.tag], "N 24", "CAP 1003/2000", "DELTA 16",
    lineS ["SLICE", r.lo.str, r.hi.str], lineS ["DENOM_EXP", toString r.pexp],
    lineS ["V_CERT", r.vcert.str], "CELLS 4"]

theorem RawCert.lines_eq (r : RawCert) : r.lines = r.head ++ r.cells.map cellLine ++
    ([lineS ["FREE", toString r.free.length]] ++ r.free.map freeLine ++
      [lineS ["BLOCKS", toString r.blocks.length]] ++ (r.blocks.map blockLines).flatten ++
      ["END"]) := by
  simp [RawCert.lines, RawCert.head]

theorem RawCert.getD_cell (r : RawCert) (hr : r.WF) (k : Nat) (hk : k < 4) :
    r.lines.toArray.getD (8 + k) "" = cellLine (r.cells[k]'(by rw [hr.cells_len]; exact hk)) := by
  rw [r.lines_eq, show 8 + k = r.head.length + k from rfl,
    getD_toArray_mid _ _ _ k (by simp [hr.cells_len, hk])]
  simp

theorem RawCert.lines_eq_free (r : RawCert) : r.lines =
    r.head ++ r.cells.map cellLine ++ [lineS ["FREE", toString r.free.length]] ++
      r.free.map freeLine ++ ([lineS ["BLOCKS", toString r.blocks.length]] ++
        (r.blocks.map blockLines).flatten ++ ["END"]) := by
  simp [RawCert.lines, RawCert.head]

theorem RawCert.getD_freeHead (r : RawCert) (hr : r.WF) :
    r.lines.toArray.getD 12 "" = lineS ["FREE", toString r.free.length] := by
  rw [show 12 = (r.head ++ r.cells.map cellLine).length by simp [RawCert.head, hr.cells_len]]
  exact getD_of_eq _ _ (r.free.map freeLine ++ [lineS ["BLOCKS", toString r.blocks.length]] ++
    (r.blocks.map blockLines).flatten ++ ["END"]) (by simp [RawCert.lines, RawCert.head])

theorem RawCert.getD_free (r : RawCert) (hr : r.WF) (k : Nat) (hk : k < r.free.length) :
    r.lines.toArray.getD (13 + k) "" = freeLine r.free[k] := by
  rw [r.lines_eq_free, show 13 + k = (r.head ++ r.cells.map cellLine ++
    [lineS ["FREE", toString r.free.length]]).length + k by
    simp [RawCert.head, hr.cells_len]]
  rw [getD_toArray_mid _ _ _ k (by simpa using hk)]
  simp

/-- The lines before the blocks. -/
def RawCert.pre (r : RawCert) : List String :=
  r.head ++ r.cells.map cellLine ++ [lineS ["FREE", toString r.free.length]] ++
    r.free.map freeLine ++ [lineS ["BLOCKS", toString r.blocks.length]]

theorem RawCert.pre_length (r : RawCert) (hr : r.WF) : r.pre.length = 14 + r.free.length := by
  simp [RawCert.pre, RawCert.head, hr.cells_len]; omega

theorem RawCert.lines_eq_pre (r : RawCert) :
    r.lines = r.pre ++ (r.blocks.map blockLines).flatten ++ ["END"] := by
  simp [RawCert.lines, RawCert.head, RawCert.pre]

theorem RawCert.getD_blocksHead (r : RawCert) (hr : r.WF) :
    r.lines.toArray.getD (13 + r.free.length) "" =
      lineS ["BLOCKS", toString r.blocks.length] := by
  rw [show 13 + r.free.length = (r.head ++ r.cells.map cellLine ++
    [lineS ["FREE", toString r.free.length]] ++ r.free.map freeLine).length by
    simp [RawCert.head, hr.cells_len]; omega]
  exact getD_of_eq _ _ ((r.blocks.map blockLines).flatten ++ ["END"])
    (by simp [RawCert.lines, RawCert.head])

theorem RawCert.getD_block (r : RawCert) (hr : r.WF) (k : Nat) (hk : k < r.blocks.length)
    (j : Nat) (hj : j < (blockLines r.blocks[k]).length) :
    r.lines.toArray.getD (14 + r.free.length + blockOff r.blocks k + j) "" =
      (blockLines r.blocks[k])[j] := by
  rw [r.lines_eq_pre, flatten_split _ k hk]
  have e : r.pre ++ (((r.blocks.take k).map blockLines).flatten ++ blockLines r.blocks[k] ++
      ((r.blocks.drop (k + 1)).map blockLines).flatten) ++ ["END"] =
      (r.pre ++ ((r.blocks.take k).map blockLines).flatten) ++ blockLines r.blocks[k] ++
      (((r.blocks.drop (k + 1)).map blockLines).flatten ++ ["END"]) := by simp
  rw [e, show 14 + r.free.length + blockOff r.blocks k + j =
    (r.pre ++ ((r.blocks.take k).map blockLines).flatten).length + j by
    simp [r.pre_length hr, blockOff]]
  exact getD_toArray_mid _ _ _ j hj

theorem RawCert.getD_end (r : RawCert) (hr : r.WF) :
    r.lines.toArray.getD (14 + r.free.length + blockOff r.blocks r.blocks.length) "" = "END" ∧
    r.lines.toArray.size = 14 + r.free.length + blockOff r.blocks r.blocks.length + 1 := by
  have hb : blockOff r.blocks r.blocks.length = ((r.blocks.map blockLines).flatten).length := by
    simp [blockOff]
  rw [r.lines_eq_pre, hb, ← r.pre_length hr]
  constructor
  · rw [show (r.pre.length + ((r.blocks.map blockLines).flatten).length) =
      (r.pre ++ (r.blocks.map blockLines).flatten).length + 0 by simp]
    rw [show r.pre ++ (r.blocks.map blockLines).flatten ++ ["END"] =
      r.pre ++ (r.blocks.map blockLines).flatten ++ ["END"] ++ [] by simp]
    rw [getD_toArray_mid _ _ _ 0 (by simp)]
    rfl
  · simp; omega

theorem decodeCert_render (r : RawCert) (hr : r.WF) : decodeCert r.render = some r.toCert := by
  unfold decodeCert RawCert.render
  rw [fileLines_joinLines _ (r.lines_ok hr)]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := r.getD_head
  have ok : ∀ ts : List String, ts ≠ [] → (∀ t ∈ ts, TokOK t) → toks (lineS ts) = ts :=
    fun _ => toks_lineS
  have kw : ∀ s : String, ' ' ∉ s.toList ∧ '\n' ∉ s.toList → TokOK s := fun _ h => h
  have t0 : toks (r.lines.toArray.getD 0 "") = ["CERTIFICATE", r.tag] := by
    rw [h0]; exact ok _ (by simp) (by simpa using ⟨kw _ (by decide), hr.tag⟩)
  have t4 : toks (r.lines.toArray.getD 4 "") = ["SLICE", r.lo.str, r.hi.str] := by
    rw [h4]; exact ok _ (by simp) (by simpa using ⟨kw _ (by decide), tokOK_rtok _, tokOK_rtok _⟩)
  have t5 : toks (r.lines.toArray.getD 5 "") = ["DENOM_EXP", toString r.pexp] := by
    rw [h5]; exact ok _ (by simp) (by simpa using ⟨kw _ (by decide), tokOK_nat _⟩)
  have t6 : toks (r.lines.toArray.getD 6 "") = ["V_CERT", r.vcert.str] := by
    rw [h6]; exact ok _ (by simp) (by simpa using ⟨kw _ (by decide), tokOK_rtok _⟩)
  have tF : toks (r.lines.toArray.getD 12 "") = ["FREE", toString r.free.length] := by
    rw [r.getD_freeHead hr]; exact ok _ (by simp) (by simpa using ⟨kw _ (by decide), tokOK_nat _⟩)
  have tB : toks (r.lines.toArray.getD (13 + r.free.length) "") =
      ["BLOCKS", toString r.blocks.length] := by
    rw [r.getD_blocksHead hr]
    exact ok _ (by simp) (by simpa using ⟨kw _ (by decide), tokOK_nat _⟩)
  have hE := r.getD_end hr
  simp only [t0, t4, t5, t6, h1, h2, h3, h7, ratTok_str, String.toNat?_toString]
  rw [forIn_range_eq' 4 _ (fun k => ((r.cells.take k).map fun c => (c.1.val, c.2.1.val)).reverse)
    [] rfl ?cells]
  rotate_left
  · intro k hk
    have hk' : k < r.cells.length := by rw [hr.cells_len]; exact hk
    have hc := r.getD_cell hr k hk
    have tc : toks (r.lines.toArray.getD (8 + k) "") = "CELL" :: (r.cells[k]).1.str ::
        (r.cells[k]).2.1.str :: (r.cells[k]).2.2.map RTok.str := by
      rw [hc, cellLine]
      refine ok _ (by simp) ?_
      intro t ht
      simp only [List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | rfl | rfl | ⟨u, -, rfl⟩
      · exact kw _ (by decide)
      all_goals exact tokOK_rtok _
    simp only [tc, List.length_map, hr.cells _ (List.getElem_mem hk'), ratTok_str]
    rw [guard_some trivial]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      ForInStep.yield.injEq]
    simp only [List.map_take]
    rw [rev_take_succ _ k (by simpa using hk')]
    simp
  simp only [tF, String.toNat?_toString, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [guard_some ⟨trivial, trivial, trivial⟩, guard_some trivial]
  simp only [Option.bind_some]
  rw [forIn_range_eq' r.free.length _ (fun k => (r.free.take k).reverse) [] rfl ?free]
  rotate_left
  · intro k hk
    have tf : toks (r.lines.toArray.getD (13 + k) "") = [r.free[k].1, toString r.free[k].2] := by
      rw [r.getD_free hr k hk, freeLine]
      refine ok _ (by simp) ?_
      simpa using ⟨(hr.free _ (List.getElem_mem hk)).1, tokOK_int _⟩
    simp only [tf, String.toInt?_toString, Option.bind_some,
      Option.some.injEq, ForInStep.yield.injEq]
    rw [rev_take_succ _ _ hk]
  simp only [tB, String.toNat?_toString, Option.bind_some, List.take_length]
  rw [forIn_range_eq' r.blocks.length _ (fun k => (14 + r.free.length + blockOff r.blocks k,
    ((r.blocks.take k).map fun b => (b.1, (b.2.map List.toArray).toArray)).reverse))
    _ (by simp [blockOff]; omega) ?blocks]
  rotate_left
  · intro k hk
    have hb := hr.names _ (List.getElem_mem hk)
    have hrows := hr.rows _ (List.getElem_mem hk)
    have th : toks (r.lines.toArray.getD (14 + r.free.length + blockOff r.blocks k) "") =
        "BLOCK" :: toks r.blocks[k].1 ++ [toString r.blocks[k].2.length] := by
      have := r.getD_block hr k hk 0 (by simp [blockLines])
      rw [Nat.add_zero] at this
      rw [this]
      simp only [blockLines, List.getElem_cons_zero]
      refine ok _ (by simp) ?_
      intro t ht
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | ht | rfl
      · exact kw _ (by decide)
      · exact tokOK_toks hb ht
      · exact tokOK_nat _
    have tr : ∀ j (hj : j < r.blocks[k].2.length),
        toks (r.lines.toArray.getD (14 + r.free.length + blockOff r.blocks k + 1 + j) "") =
          r.blocks[k].2[j].map toString := by
      intro j hj
      have := r.getD_block hr k hk (1 + j) (by simp [blockLines]; omega)
      rw [← Nat.add_assoc] at this
      rw [this]
      simp only [blockLines, Nat.add_comm 1 j, List.getElem_cons_succ, List.getElem_map]
      refine ok _ ?_ ?_
      · have := hrows j hj
        intro e
        rw [List.map_eq_nil_iff] at e
        rw [e] at this
        simp at this
        omega
      · intro t ht
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 ht
        exact tokOK_int z
    obtain ⟨hs, h0', hl, hx⟩ :=
      blockHead_toArray (toks r.blocks[k].1) (toString r.blocks[k].2.length)
    have hlen1 : 1 ≤ (toks r.blocks[k].1).length := List.length_pos_iff.2 (toks_ne_nil _)
    simp only [th, hl, hx, String.toNat?_toString, Option.bind_some, intercalate_toks]
    rw [guard_some ⟨by rw [hs]; omega, h0'⟩]
    simp only [Option.bind_some]
    rw [forIn_range_eq' r.blocks[k].2.length _
      (fun j => ((r.blocks[k].2.take j).map List.toArray).toArray) _ (by simp) ?rows]
    rotate_left
    · intro j hj
      simp only [tr j hj, mapM_toInt?_toString, Option.bind_some, hrows j hj]
      rw [guard_some trivial]
      simp only [Option.bind_some, Option.some.injEq, ForInStep.yield.injEq]
      simp only [List.map_take]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj)]
      simp
    simp only [Option.bind_some, Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [blockOff_succ _ _ hk]; omega
    · simp only [List.map_take, List.take_length]
      rw [rev_take_succ _ k (by simpa using hk)]
      simp
  simp only [Option.bind_some]
  rw [guard_some ⟨hE.1, hE.2.symm⟩]
  simp [RawCert.toCert, ← hr.cells_len]

/-! ### A checker for `RawCert.WF` -/

/-- `t` has no space and no newline. -/
def tokB (t : String) : Bool := !t.toList.contains ' ' && !t.toList.contains '\n'

/-- `t` is not empty and does not start with `#`. -/
def headB (t : String) : Bool := !t.toList.isEmpty && t.toList.head? != some '#'

theorem tokOK_of_tokB {t : String} (h : tokB t = true) : TokOK t := by
  simp only [tokB, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.contains_iff_mem] at h
  exact ⟨h.1, h.2⟩

theorem headOK_of_headB {t : String} (h : headB t = true) : HeadOK t := by
  simp only [headB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    bne_iff_ne, ne_eq] at h
  exact h

/-- The conditions of `RawCert.WF`, as one boolean check. -/
def RawCert.checkB (r : RawCert) : Bool :=
  tokB r.tag && r.cells.length == 4 && r.cells.all (fun c => c.2.2.length == 17) &&
    r.free.all (fun f => tokB f.1 && headB f.1) &&
    r.blocks.all (fun b => !b.1.toList.contains '\n' && rowsShapeB b.2.length 0 b.2)

theorem RawCert.wf_of_checkB (r : RawCert) (h : r.checkB = true) : r.WF := by
  simp only [RawCert.checkB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨ht, hc⟩, hcs⟩, hf⟩, hb⟩ := h
  exact ⟨tokOK_of_tokB ht, hc, hcs, fun f hf' => ⟨tokOK_of_tokB (hf f hf').1,
    headOK_of_headB (hf f hf').2⟩, fun b hb' => (hb b hb').1,
    fun b hb' => rowsShape_of_check _ (hb b hb').2⟩

end MathlibExt.Geometry.JaswalSlices
