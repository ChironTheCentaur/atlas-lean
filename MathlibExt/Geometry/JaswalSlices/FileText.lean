/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Decode
public import Batteries.Data.String.Lemmas
import all Init.Data.String.Legacy
import all Init.Data.ToString.Extra
import all Init.Data.Int.Repr
public import Std.Data.String.ToInt
public import Std.Data.String.ToNat

/-!
# Text lemmas for the decoder of Jaswal's certificate files

Lemmas on the legacy `String.splitOn` (by byte positions), which Jaswal's decoder
(`D4Packing.Capture.Files`, ported in `SpherePackingDimensionFour.Capture.Decode`) uses to cut
a file into lines and a line into fields: for a one-character separator it is `List.splitOn` on
the characters (`String.splitOn_single`); joining with the separator and splitting again is the
identity when no piece contains it. Also `toInt?`/`toNat?` of `toString`, and
`fileLines (joinLines ls) = ls` for lines that are not empty, not comments and have no newline.
-/

@[expose] public section

set_option autoImplicit false

namespace String

theorem splitOnAux_single (c : Char) (l m r : List Char) (acc : List String) :
    splitOnAux (ofList (l ++ m ++ r)) (singleton c) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ 0 acc =
      acc.reverse ++ (List.splitOnPPrepend (· == c) r m.reverse).map ofList := by
  unfold splitOnAux
  simp only [List.append_assoc, atEnd_iff, rawEndPos_ofList, utf8Len_append, Pos.Raw.mk_le_mk,
    Nat.add_le_add_iff_left, (by omega : utf8Len m + utf8Len r ≤ utf8Len m ↔ utf8Len r = 0),
    utf8Len_eq_zero, List.reverse_cons]
  split
  · subst r
    simpa using extract_of_valid l m []
  · obtain ⟨d, r, rfl⟩ := r.exists_cons_of_ne_nil ‹_›
    have hg := get_of_valid (l ++ m) (d :: r)
    have hn := next_of_valid (l ++ m) d r
    have hx := extract_of_valid l m (d :: r)
    simp only [List.append_assoc, utf8Len_append, List.headD_cons] at hg hn hx
    have hc0 : Pos.Raw.get (singleton c) 0 = c := by
      simpa using get_of_valid [] [c]
    rw [hg, hc0]
    split <;> rename_i h
    · have hn0 : Pos.Raw.next (singleton c) 0 = ⟨c.utf8Size⟩ := by
        simpa using next_of_valid [] c []
      have hdc : d = c := by simpa using h
      subst hdc
      rw [hn, hn0]
      have hend : (singleton d).rawEndPos = ⟨d.utf8Size⟩ := by
        simpa using rawEndPos_ofList [d]
      simp only [hend, Pos.Raw.mk_le_mk, Nat.le_refl, ↓reduceIte, Pos.Raw.unoffsetBy,
        Nat.add_sub_cancel]
      rw [hx]
      have := splitOnAux_single d (l ++ m ++ [d]) [] r ((ofList m) :: acc)
      simp only [List.append_assoc, List.cons_append, List.nil_append, utf8Len_append,
        utf8Len_cons, utf8Len_nil, Nat.zero_add, Nat.add_zero, List.reverse_cons] at this
      rw [← Nat.add_assoc] at this
      rw [this, List.splitOnPPrepend_cons_eq_ite]
      simp
    · rw [show Pos.Raw.unoffsetBy ⟨utf8Len l + utf8Len m⟩ 0 = ⟨utf8Len l + utf8Len m⟩ by
        simp [Pos.Raw.unoffsetBy]]
      rw [hn]
      have := splitOnAux_single c l (m ++ [d]) r acc
      simp only [List.append_assoc, List.cons_append, List.nil_append, utf8Len_append,
        utf8Len_cons, utf8Len_nil, Nat.zero_add, List.reverse_append] at this
      rw [Nat.add_assoc, this, List.splitOnPPrepend_cons_eq_ite]
      simp_all
termination_by r.length

theorem splitOn_single (c : Char) (s : String) :
    s.splitOn (singleton c) = (s.toList.splitOn c).map ofList := by
  rw [splitOn]
  have hne : (singleton c == "") = false := by
    simp [← String.toList_inj]
  rw [hne]
  simpa [List.splitOn_eq_splitOnP] using splitOnAux_single c [] [] s.toList []

/-- Splitting the join of pieces without the separator gives back the pieces. -/
theorem splitOn_intercalate_single (c : Char) {ts : List String} (hts : ts ≠ [])
    (h : ∀ t ∈ ts, c ∉ t.toList) :
    ((singleton c).intercalate ts).splitOn (singleton c) = ts := by
  rw [splitOn_single, toList_intercalate]
  have : (singleton c).toList = [c] := by simp
  rw [this, List.splitOn_intercalate]
  · simp
  · simpa using h
  · simpa using hts

theorem toInt?_toString (z : Int) : (toString z).toInt? = some z := by
  have : toString z = Int.repr z := rfl
  rw [this]
  cases z with
  | ofNat n =>
    exact toInt?_eq_some_of_toNat?_eq_some (Nat.toNat?_repr n)
  | negSucc n =>
    simp only [Int.repr]
    rw [toInt?_minus_append, Nat.toNat?_repr]
    rfl

theorem toNat?_toString (n : Nat) : (toString n).toNat? = some n := Nat.toNat?_repr n

/-- The characters of the decimal form of an integer are digits or `-`. -/
theorem mem_toString_int {z : Int} {c : Char} (h : c ∈ (toString z).toList) :
    c.isDigit ∨ c = '-' := by
  have : toString z = Int.repr z := rfl
  rw [this] at h
  cases z with
  | ofNat n =>
    left
    simp only [Int.repr, Nat.toList_repr] at h
    exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) h
  | negSucc n =>
    simp only [Int.repr, Nat.toList_repr, toList_append, List.mem_append] at h
    rcases h with h | h
    · right; simpa using h
    · left; exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) h

theorem mem_toString_nat {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit := by
  simp only [toString, Nat.toList_repr] at h
  exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) h

theorem toString_int_ne_nil (z : Int) : (toString z).toList ≠ [] := by
  have : toString z = Int.repr z := rfl
  rw [this]
  cases z <;> simp [Int.repr, Nat.toList_repr, Nat.toDigits_ne_nil]

theorem toString_nat_ne_nil (n : Nat) : (toString n).toList ≠ [] := by
  simp [toString, Nat.toList_repr, Nat.toDigits_ne_nil]

/-- The pieces of a file whose lines each end with a newline. -/
theorem splitOn_join_newline (ls : List String) (h : ∀ l ∈ ls, '\n' ∉ l.toList) :
    (String.join (ls.map (· ++ "\n"))).toList.splitOn '\n' = ls.map toList ++ [[]] := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, join_cons, toList_append, List.mem_cons, forall_eq_or_imp] at *
    rw [show "\n".toList = ['\n'] by simp, List.append_assoc, List.singleton_append,
      List.splitOn_eq_splitOnP, List.splitOnP_append_cons_of_forall_mem]
    · rw [← List.splitOn_eq_splitOnP, ih h.2]; rfl
    · intro x hx
      have : x ≠ '\n' := fun e => h.1 (e ▸ hx)
      simpa using this
    · simp

end String

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files

/-- A line of a file can be read: it has no newline, it is not empty, and it is not a comment. -/
def LineOK (l : String) : Prop :=
  '\n' ∉ l.toList ∧ l.toList ≠ [] ∧ l.toList.head? ≠ some '#'

/-- The text of a file of the lines `ls`, each ended by a newline. -/
def joinLines (ls : List String) : String := String.join (ls.map (· ++ "\n"))

theorem fileLines_joinLines (ls : List String) (h : ∀ l ∈ ls, LineOK l) :
    fileLines (joinLines ls) = ls.toArray := by
  unfold fileLines joinLines
  have e : (String.join (ls.map (· ++ "\n"))).splitOn "\n" =
      (String.join (ls.map (· ++ "\n"))).splitOn (String.singleton '\n') := rfl
  rw [e, String.splitOn_single, String.splitOn_join_newline ls (fun l hl => (h l hl).1)]
  congr 1
  rw [List.map_append, List.map_map, List.filter_append]
  simp only [List.map_cons, List.map_nil, String.ofList_nil]
  rw [List.filter_cons_of_neg (by simp), List.filter_nil, List.append_nil]
  rw [List.filter_eq_self.2]
  · simp [Function.comp_def]
  · intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    obtain ⟨_, hne, hh⟩ := h l' hl'
    simp only [Function.comp_apply, String.ofList_toList, ne_eq, decide_eq_true_eq]
    refine ⟨fun e => hne (by simp [e]), ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, String.startsWith_string_eq_false_iff]
    intro hp
    apply hh
    obtain ⟨t, ht⟩ := hp
    rw [← ht]; simp

end MathlibExt.Geometry.JaswalSlices

theorem List.mem_of_mem_splitOnP {α : Type} {p : α → Bool} :
    ∀ (xs : List α), ∀ l ∈ xs.splitOnP p, ∀ y ∈ l, y ∈ xs ∧ p y = false
  | [] => by simp
  | x :: xs => by
    have ih := List.mem_of_mem_splitOnP (p := p) xs
    rw [List.splitOnP_cons_eq_ite_modifyHead]
    intro l hl y hy
    split at hl
    · simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp at hy
      · exact ⟨List.mem_cons_of_mem _ (ih l hl y hy).1, (ih l hl y hy).2⟩
    · obtain ⟨h, t, e⟩ := List.exists_cons_of_ne_nil (List.splitOnP_ne_nil p xs)
      rw [e, List.modifyHead_cons] at hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨List.mem_cons_self, by simpa using ‹¬p y = true›⟩
        · have := ih h (by rw [e]; simp) y hy
          exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
      · have := ih l (by rw [e]; simp [hl]) y hy
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files

theorem toks_eq (s : String) : toks s = (s.toList.splitOn ' ').map String.ofList :=
  String.splitOn_single ' ' s

theorem intercalate_toks (s : String) : " ".intercalate (toks s) = s := by
  rw [← String.toList_inj, String.toList_intercalate, toks_eq, List.map_map]
  simp only [Function.comp_def, String.toList_ofList, List.map_id']
  exact List.intercalate_splitOn ' '

theorem toks_ne_nil (s : String) : toks s ≠ [] := by
  rw [toks_eq]; simp

theorem mem_toks {s : String} {t : String} (ht : t ∈ toks s) :
    ' ' ∉ t.toList ∧ ∀ c ∈ t.toList, c ∈ s.toList := by
  rw [toks_eq] at ht
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
  rw [List.splitOn_eq_splitOnP] at hl
  have := List.mem_of_mem_splitOnP _ l hl
  simp only [String.toList_ofList]
  refine ⟨fun h => ?_, fun c hc => (this c hc).1⟩
  simpa using (this ' ' h).2

end MathlibExt.Geometry.JaswalSlices
