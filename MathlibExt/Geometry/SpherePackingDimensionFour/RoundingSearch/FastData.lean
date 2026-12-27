/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastLevel

/-!
# Decoding the certificates of the rounding search of Lemma D.6

The certificates of the chunked level test (`FastLevel`) are large; they are stored as lists of
natural numbers (words of `376` bits, written in hexadecimal) and decoded inside the kernel by the
functions of this file. Nothing here needs a proof: the soundness theorems of `FastLevel` hold for
every certificate, so in particular for the decoded ones.

* `decodeM n c`: a matrix of size `n` with letters in base `4` (`0, 1, 2, 3` for `0, 1, 2, −1`).
* `decodeBlock n cs`: a block of matrices with their flags (the lowest bit).
* `decodeParent n ws`: the certificate of a parent of level `n − 1`.
* `decodeLags n ws`: the Lagrangian certificates of a block of level `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

/-- The letter of a base-`4` digit. -/
def letter (d : ℕ) : ℤ := if d = 3 then -1 else (d : ℤ)

/-- The matrix of size `n` with letters `c` (row by row, lowest digit first), `0` outside. -/
def decodeM (n c : ℕ) : M12 := Matrix.of fun i j =>
  if i.val < n ∧ j.val < n then letter (c / 4 ^ (i.val * n + j.val) % 4) else 0

/-- A block of matrices of size `n` with their flags (`true` alive): the lowest bit is the flag. -/
def decodeBlock (n : ℕ) (cs : List ℕ) : List (M12 × Bool) :=
  cs.map fun c => (decodeM n (c / 2), c % 2 == 1)

/-- The number of bits of a word. -/
def wordBits : ℕ := 376

/-- A reader of a list of words: the current word, its number of unread bits, the rest. -/
structure Rd where
  /-- The unread bits of the current word. -/
  cur : ℕ
  /-- Their number. -/
  av : ℕ
  /-- The next words. -/
  rest : List ℕ

/-- Read `w` bits (a field never crosses two words: the next word is started instead). -/
def rd (w : ℕ) (s : Rd) : ℕ × Rd :=
  if w ≤ s.av then (s.cur % 2 ^ w, ⟨s.cur / 2 ^ w, s.av - w, s.rest⟩)
  else match s.rest with
    | c :: cs => (c % 2 ^ w, ⟨c / 2 ^ w, wordBits - w, cs⟩)
    | [] => (0, ⟨0, 0, []⟩)

/-- The integer of a zigzag code (`0, 1, 2, 3, …` for `0, −1, 1, −2, …`). -/
def unzig (z : ℕ) : ℤ := if z % 2 = 0 then ((z / 2 : ℕ) : ℤ) else -(((z + 1) / 2 : ℕ) : ℤ)

/-- Read `n` items. -/
def rdList {α : Type} (f : Rd → α × Rd) : ℕ → Rd → List α × Rd
  | 0, s => ([], s)
  | n + 1, s =>
    let p := f s
    let q := rdList f n p.2
    (p.1 :: q.1, q.2)

/-- Read a grid point: `a` (zigzag, `wa` bits) and `e` (`6` bits). -/
def rdGrid (wa : ℕ) (s : Rd) : (ℤ × ℕ) × Rd :=
  let a := rd wa s
  let e := rd 6 a.2
  ((unzig a.1, e.1), e.2)

/-- Read an end: `l` (`4` bits), the side (`1` bit), the grid position (`wg` bits). -/
def rdEnd (wg : ℕ) (s : Rd) : CEnd × Rd :=
  let l := rd 4 s
  let b := rd 1 l.2
  let g := rd wg b.2
  ((l.1, b.1 == 1, g.1), g.2)

/-- Read the ends of a discard: their number (`4` bits), then the ends. -/
def rdEnds (wg : ℕ) (s : Rd) : List CEnd × Rd :=
  let n := rd 4 s
  rdList (rdEnd wg) n.1 n.2

/-- Read a grid: `wa` (`6` bits), the number of points (`16` bits), the points. -/
def rdGridList (s : Rd) : List (ℤ × ℕ) × Rd :=
  let wa := rd 6 s
  let n := rd 16 wa.2
  rdList (rdGrid wa.1) n.1 n.2

/-- Read a child reference of size `n`: block (`wb` bits), position (`wo` bits), permutation
(`4` bits each), signs (`1` bit each, `1` for `−1`). -/
def rdChild (n wb wo : ℕ) (s : Rd) : ChildRef × Rd :=
  let b := rd wb s
  let o := rd wo b.2
  let p := rdList (rd 4) n o.2
  let g := rdList (rd 1) n p.2
  ((b.1, o.1, p.1, g.1.map fun x => if x = 1 then -1 else 1), g.2)

/-- **The certificate of a parent** whose children have size `n`. -/
def decodeParent (n : ℕ) (ws : List ℕ) : ParentFast :=
  let s := (⟨0, 0, ws⟩ : Rd)
  let G := rdGridList s
  let nb := rd 24 G.2
  let bs := rdList (rd 1) nb.1 nb.2
  let nd := rd 24 bs.2
  let wg := rd 5 nd.2
  let ds := rdList (rdEnds wg.1) nd.1 wg.2
  let nc := rd 24 ds.2
  let wb := rd 5 nc.2
  let wo := rd 5 wb.2
  let cs := rdList (rdChild n wb.1 wo.1) nc.1 wo.2
  ⟨G.1, bs.1.map (· == 1), ds.1, cs.1⟩

/-- Read a row of `y` of size `n`: per entry a flag (`1` bit), then, if set, the entry (zigzag,
`wy` bits). -/
def rdYEntry (wy : ℕ) (s : Rd) : ℤ × Rd :=
  let f := rd 1 s
  if f.1 = 1 then let v := rd wy f.2; (unzig v.1, v.2) else (0, f.2)

/-- Read a Lagrangian certificate of size `n`, or nothing (flag bit `0`). -/
def rdLag (n : ℕ) (s : Rd) : Option LagFast × Rd :=
  let f := rd 1 s
  if f.1 = 1 then
    let wy := rd 6 f.2
    let y := rdList (rdList (rdYEntry wy.1) n) n wy.2
    let G := rdGridList y.2
    let wg := rd 5 G.2
    let E := rdEnds wg.1 wg.2
    (some ⟨y.1, G.1, E.1⟩, E.2)
  else (none, f.2)

/-- **The Lagrangian certificates** of a block of matrices of size `n`: the number (`16` bits),
then one item per matrix. -/
def decodeLags (n : ℕ) (ws : List ℕ) : List (Option LagFast) :=
  let s := (⟨0, 0, ws⟩ : Rd)
  let c := rd 16 s
  (rdList (rdLag n) c.1 c.2).1

end MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
