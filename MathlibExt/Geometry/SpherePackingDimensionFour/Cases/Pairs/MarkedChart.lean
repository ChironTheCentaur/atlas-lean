/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedTerms

/-!
# A chart of a marked certificate's row test from kernel-checked parts

The deposit checker of Jaswal (2026) proves each row bound `R_τ ≤ L_τ` of a marked certificate
(Theorem 4.5) on charts: polynomials `P` in at most three variables on a box, with a side condition
`G ≥ 0` (the Gram determinant of a triple, after the chart's change of variables). This file is the
generic form of `D4Packing.Reduction.triple_chart` with the side condition given as terms `G` of
the chart instead of the fixed `gramT`: the terms of `P` are cut into chunks, each bound against its
own rounded root (`bindLoF`), the tree's root is below the sum of the chunks' roots (`sumOK`), and
the tree is checked in parts (`checkCut`, `check_fill`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs

open PackedBernstein D4Packing.Reduction

/-- The parts of a chart's check that do not depend on the tree or on the chunks' roots. -/
def chartHead (c cP : Cfg) (x y kg FG : ℕ) (a b e : Axis) (P G : List Term) (s k : ℕ) : Bool :=
  decide c.Good && decide cP.Good && decide (cP.n0 = c.n0) && decide (cP.n1 = c.n1) &&
    decide (cP.n2 = c.n2) && a.ok && b.ok && e.ok && Terms.short a b e P &&
    Terms.short a b e G && decide (a.2.2 + 1 ≤ c.n0) && decide (b.2.2 + 1 ≤ c.n1) &&
    decide (e.2.2 + 1 ≤ c.n2) && Terms.fits c (Terms.homT a b e G) && c.okB x && c.okB y &&
    decide (P.length ≤ k * s) && bindUp c y kg FG (Terms.conv c (Terms.homT a b e G))

/-- **A chart**: `0 ≤ P` on the box of the axes where `0 ≤ G`, from its kernel-checked parts. -/
theorem marked_chart {c cP : Cfg} {x y kp kg FG : ℕ} {a b e : Axis} {P G : List Term} {s k : ℕ}
    (hh : chartHead c cP x y kg FG a b e P G s k = true) {xs Fs : List ℕ} (hl : xs.length = k)
    (hb : ∀ i < k, bindLoF cP (xs.getD i 0) kp (Fs.getD i 0) a b e (chunk s i P) = true)
    (hsum : sumOK c cP x xs = true) {t : Tree} {H : List (ℕ × ℕ)} {S : List Tree}
    (hSl : S.length = H.length)
    (hS : ∀ j < S.length, check c (S.getD j .P) (H.getD j (0, 0)).1 (H.getD j (0, 0)).2 = true)
    (hcut : checkCut c H t x y = true) (z : Fin 3 → ℝ)
    (hz0 : z 0 ∈ Set.Icc a.lo a.hi) (hz1 : z 1 ∈ Set.Icc b.lo b.hi)
    (hz2 : z 2 ∈ Set.Icc e.lo e.hi) (hG : 0 ≤ Terms.ev G z) : 0 ≤ Terms.ev P z := by
  simp only [chartHead, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hcP⟩, e0⟩, e1⟩, e2⟩, ha⟩, hb'⟩, he⟩, hsP⟩, hsG⟩, h0⟩, h1⟩, h2⟩,
    hfG⟩, hx⟩, hy⟩, hk⟩, hbG⟩ := hh
  exact Terms.sound_box_spec hc ha hb' he hsP hsG h0 h1 h2 hfG hx hy
    (bind_chunks hc hcP e0 e1 e2 hsP hk hl hb hsum) hbG (check_fill hSl hS t x y hcut) z hz0 hz1
    hz2 hG

/-- The parts' checks, listed, give the `hS` hypothesis of `marked_chart`. -/
theorem subs_of_forall₂ {c : Cfg} : ∀ {S : List Tree} {H : List (ℕ × ℕ)},
    List.Forall₂ (fun t h => check c t h.1 h.2 = true) S H →
    ∀ j < S.length, check c (S.getD j .P) (H.getD j (0, 0)).1 (H.getD j (0, 0)).2 = true
  | _, _, .nil, j, hj => by simp at hj
  | _, _, .cons h _, 0, _ => by simpa using h
  | _, _, .cons _ t, j + 1, hj => by simpa using subs_of_forall₂ t j (by simpa using hj)

/-! ### Compact data -/

/-- A natural number from its base-`2³²⁰` digits, most significant first (long literals as lists of
short ones). -/
def ofChunks (l : List ℕ) : ℕ :=
  l.foldl (fun acc c => acc * 2 ^ 320 + c) 0

/-- The first `k` fields of width `w` of `z`, least significant first. -/
def unpackN (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, z => z % 2 ^ w :: unpackN w k (z / 2 ^ w)

/-- The monomial `X ^ j` as a coefficient list. -/
def mono (j : ℕ) : List ℤ := List.replicate j 0 ++ [1]

/-- The terms `c · X^i Y^j Z^l` from the coefficients and the exponent triples. -/
def mkTerms : List ℤ → List ℕ → List Term
  | c :: cs, i :: j :: l :: es => (c, mono i, mono j, mono l) :: mkTerms cs es
  | _, _ => []

/-- `k` terms packed in two numbers: coefficients `c + 2 ^ (w - 1)` in fields of width `w` (`zc`),
exponents in fields of width `6` (`ze`). -/
def packedTerms (w k zc ze : ℕ) : List Term :=
  mkTerms ((unpackN w k zc).map fun v => (v : ℤ) - 2 ^ (w - 1)) (unpackN 6 (3 * k) ze)

/-! ### The packed root with one Horner evaluation along the first axis

`Terms.packedF` evaluates `hz β₀ (cvec j)` (a number as long as the whole tensor) for every degree
`j` of the first axis and multiplies each by its column; the kernel keeps all these long numbers.
`Terms.packedG` first forms the list `∑ⱼ Sⱼ · cvec j` of the first axis (short entries) and
evaluates `hz β₀` once. Both are equal (`Terms.packedG_eq`), so `bindLoG` is `bindLoF`. -/

/-- `∑_{j ∈ L} f j • g j` for lists `g j` of length `m`. -/
def lcombR (m : ℕ) (f : ℕ → ℤ) (g : ℕ → List ℤ) : List ℕ → List ℤ
  | [] => List.replicate m 0
  | j :: L => List.zipWith (· + ·) ((g j).map (f j * ·)) (lcombR m f g L)

theorem length_lcombR {m : ℕ} {f : ℕ → ℤ} {g : ℕ → List ℤ} (hg : ∀ j, (g j).length = m) :
    ∀ L : List ℕ, (lcombR m f g L).length = m
  | [] => by simp [lcombR]
  | j :: L => by simp [lcombR, length_lcombR hg L, hg j]

theorem hz_replicate_zero (b : ℤ) : ∀ m : ℕ, hz b (List.replicate m 0) = 0
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, hz, hz_replicate_zero b m]

theorem hz_lcombR (b : ℤ) {m : ℕ} {f : ℕ → ℤ} {g : ℕ → List ℤ} (hg : ∀ j, (g j).length = m) :
    ∀ L : List ℕ, hz b (lcombR m f g L) = (L.map fun j => hz b (g j) * f j).sum
  | [] => by simp [lcombR, hz_replicate_zero]
  | j :: L => by
    rw [lcombR, hz_zipWith b _ _ (by simp [length_lcombR hg L, hg j]), hz_map_mul,
      hz_lcombR b hg L, List.map_cons, List.sum_cons]
    ring

/-- The column of degree `j` of the first axis in `Terms.packedF`. -/
def Terms.colS (c : Cfg) (F : ℕ) (b e : Axis) (T : List Term) (j : ℕ) : ℤ :=
  (T.map fun t => t.1 * t.2.1.getD j 0 *
    (colz ((2 ^ (F * c.n2) : ℕ) : ℤ) (c.deg 1) b.2.2 b.1 b.2.1 t.2.2.1 *
      colz ((2 ^ F : ℕ) : ℤ) (c.deg 2) e.2.2 e.1 e.2.1 t.2.2.2)).sum

/-- `Terms.packedF` with one Horner evaluation along the first axis. -/
def Terms.packedG (c : Cfg) (F : ℕ) (a b e : Axis) (T : List Term) : ℤ :=
  hz ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ)
    (lcombR (c.deg 0 + 1) (Terms.colS c F b e T) (cvec (c.deg 0) a.2.2 a.1 a.2.1)
      (List.range (a.2.2 + 1)))

theorem Terms.packedG_eq (c : Cfg) (F : ℕ) (a b e : Axis) (T : List Term) :
    Terms.packedG c F a b e T = Terms.packedF c F a b e T := by
  have hg : ∀ j, (cvec (c.deg 0) a.2.2 a.1 a.2.1 j).length = c.deg 0 + 1 := fun j => by
    simp [cvec, IPoly.length_bvec]
  rw [Terms.packedG, hz_lcombR _ hg, Terms.packedF]
  rfl

/-- `bindLoF` computed with `Terms.packedG`. -/
def bindLoG (c : Cfg) (x k F : ℕ) (a b e : Axis) (T : List Term) : Bool :=
  decide (Terms.bndF c a b e T < ((2 ^ (F - 1) : ℕ) : ℤ)) && decide (0 < F) &&
    ((List.range c.N).zip (digs F 16 c.N (Terms.packedG c F a b e T +
      ((2 ^ (F - 1) : ℕ) : ℤ) * (rep c.N F : ℤ)).toNat)).all fun p =>
      decide (((c.field x p.1 : ℤ) - c.O) * ((2 ^ k : ℕ) : ℤ) + ((2 ^ (F - 1) : ℕ) : ℤ) ≤
        (p.2 : ℤ))

theorem bindLoG_eq (c : Cfg) (x k F : ℕ) (a b e : Axis) (T : List Term) :
    bindLoG c x k F a b e T = bindLoF c x k F a b e T := by
  rw [bindLoG, bindLoF, Terms.packedG_eq]

/-- `marked_chart` with the chunks bound by `bindLoG`. -/
theorem marked_chartG {c cP : Cfg} {x y kp kg FG : ℕ} {a b e : Axis} {P G : List Term} {s k : ℕ}
    (hh : chartHead c cP x y kg FG a b e P G s k = true) {xs Fs : List ℕ} (hl : xs.length = k)
    (hb : ∀ i < k, bindLoG cP (xs.getD i 0) kp (Fs.getD i 0) a b e (chunk s i P) = true)
    (hsum : sumOK c cP x xs = true) {t : Tree} {H : List (ℕ × ℕ)} {S : List Tree}
    (hSl : S.length = H.length)
    (hS : ∀ j < S.length, check c (S.getD j .P) (H.getD j (0, 0)).1 (H.getD j (0, 0)).2 = true)
    (hcut : checkCut c H t x y = true) (z : Fin 3 → ℝ)
    (hz0 : z 0 ∈ Set.Icc a.lo a.hi) (hz1 : z 1 ∈ Set.Icc b.lo b.hi)
    (hz2 : z 2 ∈ Set.Icc e.lo e.hi) (hG : 0 ≤ Terms.ev G z) : 0 ≤ Terms.ev P z :=
  marked_chart hh hl (fun i hi => by rw [← bindLoG_eq]; exact hb i hi) hsum hSl hS hcut z hz0 hz1
    hz2 hG

end D4Packing.CasePairs
