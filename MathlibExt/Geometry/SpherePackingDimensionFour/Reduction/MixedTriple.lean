/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedTerms

/-!
# The triple test of Proposition 3.7 of Jaswal (2026) from kernel-checked charts

A triple chart is a box `[l₀, h₀] × [l₁, h₁] × [l₂, h₂]` of three cosine pieces. On it the triple
test is the sign of the sum of products `mixTriple` (about 1750 terms) under the side condition
`gramT ≥ 0`. The kernel cannot convert so many terms in one declaration, nor check a tree of some
thousand boxes in one declaration, so a chart is checked in parts:

* `tripleHead`: the layout, the axes, the factor sizes, the Gram determinant's root bound and the
  number of chunks;
* `bindLoF` for each chunk of the terms (`chunk s i P`), against its own rounded root, and
  `sumOK`: the tree's root is below the sum of the chunks' roots (`bind_chunks`);
* the tree, cut into subtrees (`checkCut`, `check_fill`).

`triple_chart` puts them together, `tripleTest_of_sorted` covers all cosine triples from the
charts on sorted triples of pieces, by the symmetry `C(x, y, z) = C(y, x, z)` of a symmetric
certificate (`tripleOfInt_C_swap`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction

open Real Finset PackedBernstein D4Packing.PackingBounds

/-! ### A chart from its parts -/

/-- The parts of a chart's check that do not depend on the tree or on the chunks' roots. -/
def tripleHead (c cP : Cfg) (x y kg FG : ℕ) (a b e : Axis) (P : List Term) (s k : ℕ) : Bool :=
  decide c.Good && decide cP.Good && decide (cP.n0 = c.n0) && decide (cP.n1 = c.n1) &&
    decide (cP.n2 = c.n2) && a.ok && b.ok && e.ok && Terms.short a b e P &&
    Terms.short a b e gramT && decide (a.2.2 + 1 ≤ c.n0) && decide (b.2.2 + 1 ≤ c.n1) &&
    decide (e.2.2 + 1 ≤ c.n2) && Terms.fits c (Terms.homT a b e gramT) && c.okB x && c.okB y &&
    decide (P.length ≤ k * s) && bindUp c y kg FG (Terms.conv c (Terms.homT a b e gramT))

/-- **A chart of the triple test.** -/
theorem triple_chart {c cP : Cfg} {x y kp kg FG : ℕ} {a b e : Axis} {P : List Term} {s k : ℕ}
    (hh : tripleHead c cP x y kg FG a b e P s k = true) {xs Fs : List ℕ} (hl : xs.length = k)
    (hb : ∀ i < k, bindLoF cP (xs.getD i 0) kp (Fs.getD i 0) a b e (chunk s i P) = true)
    (hsum : sumOK c cP x xs = true) {t : Tree} {H : List (ℕ × ℕ)} {S : List Tree}
    (hSl : S.length = H.length)
    (hS : ∀ j < S.length, check c (S.getD j .P) (H.getD j (0, 0)).1 (H.getD j (0, 0)).2 = true)
    (hcut : checkCut c H t x y = true) (z : Fin 3 → ℝ)
    (hz0 : z 0 ∈ Set.Icc a.lo a.hi) (hz1 : z 1 ∈ Set.Icc b.lo b.hi)
    (hz2 : z 2 ∈ Set.Icc e.lo e.hi) (hG : 0 ≤ Terms.ev gramT z) : 0 ≤ Terms.ev P z := by
  simp only [tripleHead, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hcP⟩, e0⟩, e1⟩, e2⟩, ha⟩, hb'⟩, he⟩, hsP⟩, hsG⟩, h0⟩, h1⟩, h2⟩,
    hfG⟩, hx⟩, hy⟩, hk⟩, hbG⟩ := hh
  exact Terms.sound_box_spec hc ha hb' he hsP hsG h0 h1 h2 hfG hx hy
    (bind_chunks hc hcP e0 e1 e2 hsP hk hl hb hsum) hbG (check_fill hSl hS t x y hcut) z hz0 hz1
    hz2 hG

/-- The triple test on a chart from `triple_chart`'s conclusion for the terms `mixTriple`. -/
theorem triple_of_chart {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) (P : List ℤ) (d : ℕ)
    {Rn Rd : ℤ} (hRd : 0 < Rd) {R : ℝ} (hR : R = Rn / Rd) {fx fy fz : List Bool} {x y z : ℝ}
    (hx : SOK fx R x) (hy : SOK fy R y) (hz : SOK fz R z)
    (key : 0 ≤ Terms.ev (mixTriple U P d Rn Rd fx fy fz) ![x, y, z]) :
    (tripleOfInt q d R U).C x y z + (tripleOfInt q d R U).C x z y +
      (tripleOfInt q d R U).C y z x ≤ Sfun q P R x + Sfun q P R y + Sfun q P R z := by
  rw [ev_mixTriple hq U P d hRd hR hx hy hz] at key
  have hs : (0 : ℝ) < sig d Rd := by unfold sig; exact_mod_cast (by positivity : (0 : ℤ) < _)
  have hS : (0 : ℝ) < sigS (P.length - 5) Rd := by
    unfold sigS; exact_mod_cast (by positivity : (0 : ℤ) < _)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : (0 : ℝ) < q * (sig d Rd : ℝ) ^ 2 * sigS (P.length - 5) Rd * d.factorial := by
    have := Nat.factorial_pos d
    positivity
  linarith [(mul_nonneg_iff_of_pos_left hc).1 key]

/-! ### Symmetry -/

theorem Hk_swap (x y z : ℝ) : ∀ m, Hk m x y z = Hk m y x z
  | 0 => rfl
  | 1 => by simp only [Hk]; ring
  | m + 2 => by
    simp only [Hk]
    rw [Hk_swap x y z (m + 1), Hk_swap x y z m]
    ring

/-- The matrices `J̄_m` of `U` are symmetric (`m ≤ d`). -/
def symOK (U : List (List (List ℤ))) (d : ℕ) : Bool :=
  (List.range (d + 1)).all fun m => (List.range (sizeB d m)).all fun i =>
    (List.range (sizeB d m)).all fun j => decide (entJ U m i j = entJ U m j i)

theorem tripleOfInt_C_swap {U : List (List (List ℤ))} {d : ℕ} (h : symOK U d = true) (q : ℕ)
    (R x y z : ℝ) : (tripleOfInt q d R U).C x y z = (tripleOfInt q d R U).C y x z := by
  rw [tripleOfInt_C, tripleOfInt_C]
  refine sum_congr rfl fun m hm => ?_
  rw [Hk_swap x y z m]
  congr 1
  simp only [symOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hs := h m (mem_range.1 hm)
  unfold bil
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [JbOf, Matrix.of_apply]
  rw [hs i i.2 j j.2]
  ring

/-! ### All cosine triples from sorted pieces -/

/-- A property of triples that is invariant under the transpositions of the first two and of the
last two coordinates holds everywhere once it holds on all sorted triples of pieces covering the
range. -/
theorem triple_of_sorted {np : ℕ} (mem : ℕ → ℝ → Prop) (Ω : ℝ → ℝ → ℝ → Prop)
    (s12 : ∀ x y z, Ω x y z → Ω y x z) (s23 : ∀ x y z, Ω x y z → Ω x z y)
    (hch : ∀ i j k, i ≤ j → j ≤ k → k < np → ∀ x y z, mem i x → mem j y → mem k z → Ω x y z)
    {x y z : ℝ} {i j k : ℕ} (hi : i < np) (hj : j < np) (hk : k < np) (hx : mem i x)
    (hy : mem j y) (hz : mem k z) : Ω x y z := by
  rcases le_total i j with hij | hij <;> rcases le_total j k with hjk | hjk <;>
    rcases le_total i k with hik | hik
  · exact hch i j k hij hjk hk x y z hx hy hz
  · exact hch i j k hij hjk hk x y z hx hy hz
  · exact s23 _ _ _ (hch i k j hik hjk hj x z y hx hz hy)
  · exact s23 _ _ _ (s12 _ _ _ (hch k i j hik hij hj z x y hz hx hy))
  · exact s12 _ _ _ (hch j i k hij hik hk y x z hy hx hz)
  · exact s12 _ _ _ (s23 _ _ _ (hch j k i hjk hik hi y z x hy hz hx))
  · exact s12 _ _ _ (s23 _ _ _ (s12 _ _ _ (hch k j i hjk hij hi z y x hz hy hx)))
  · exact s12 _ _ _ (s23 _ _ _ (s12 _ _ _ (hch k j i hjk hij hi z y x hz hy hx)))

/-- The triple test of `MixedTests` for a symmetric certificate, from the test on charts of sorted
cosine pieces covering `[-1, top]`. -/
theorem tripleTest_of_sorted {q : ℕ} {U : List (List (List ℤ))} {d : ℕ} (hsym : symOK U d = true)
    (R : ℝ) (S : ℝ → ℝ) {np : ℕ} (mem : ℕ → ℝ → Prop) {top : ℝ}
    (hcov : ∀ x, -1 ≤ x → x ≤ top → ∃ i < np, mem i x)
    (hch : ∀ i j k, i ≤ j → j ≤ k → k < np → ∀ x y z, mem i x → mem j y → mem k z →
      0 ≤ 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 →
      (tripleOfInt q d R U).C x y z + (tripleOfInt q d R U).C x z y +
        (tripleOfInt q d R U).C y z x ≤ S x + S y + S z) :
    ∀ x y z, -1 ≤ x → x ≤ top → -1 ≤ y → y ≤ top → -1 ≤ z → z ≤ top →
      0 ≤ 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 →
      (tripleOfInt q d R U).C x y z + (tripleOfInt q d R U).C x z y +
        (tripleOfInt q d R U).C y z x ≤ S x + S y + S z := by
  intro x y z x1 x2 y1 y2 z1 z2
  obtain ⟨i, hi, hx⟩ := hcov x x1 x2
  obtain ⟨j, hj, hy⟩ := hcov y y1 y2
  obtain ⟨k, hk, hz⟩ := hcov z z1 z2
  have sw := tripleOfInt_C_swap hsym q R
  refine triple_of_sorted mem _ (fun x y z h hg => ?_) (fun x y z h hg => ?_) hch hi hj hk hx hy hz
  · have := h (by linarith)
    rw [sw y x z, sw y z x, sw x z y] at *
    linarith
  · have := h (by linarith)
    rw [sw z y x] at *
    linarith

/-! ### Charts with rational ends -/

/-- The cuts `1/2, R/2, 0.553, 0.60, 0.66` over `ℚ`. -/
def cutQ (R : ℚ) (c : ℕ) : ℚ := [1 / 2, R / 2, 553 / 1000, 6 / 10, 66 / 100].getD c 0

theorem cutR_cast (R : ℚ) (c : ℕ) : cutR (R : ℝ) c = (cutQ R c : ℝ) := by
  rcases c with _ | _ | _ | _ | _ | c <;> simp [cutR, cutQ]

/-- On `[lo, hi]` each ramp of `S` is linear or `0` as the flags `fl` say. -/
def sokQ (fl : List Bool) (R lo hi : ℚ) : Bool :=
  (List.range 5).all fun c => if fl.getD c false then decide (cutQ R c ≤ lo) else
    decide (hi ≤ cutQ R c)

theorem sok_of {fl : List Bool} {R lo hi : ℚ} (h : sokQ fl R lo hi = true) {x : ℝ}
    (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) : SOK fl (R : ℝ) x := by
  intro c hc
  simp only [sokQ, List.all_eq_true, List.mem_range] at h
  have := h c hc
  rw [cutR_cast]
  constructor
  · intro ht
    rw [ht] at this
    simp only [↓reduceIte, decide_eq_true_eq] at this
    exact le_trans (by exact_mod_cast this) h1
  · intro hf
    rw [hf] at this
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at this
    exact le_trans h2 (by exact_mod_cast this)

/-- The interval of an axis contains `[lo, hi]`. -/
def axCovers (a : Axis) (lo hi : ℚ) : Bool :=
  decide (((a.1.getD 0 0 : ℤ) : ℚ) / a.2.1 ≤ lo) &&
    decide (hi ≤ ((a.1.getD 0 0 + a.1.getD 1 0 : ℤ) : ℚ) / a.2.1)

theorem mem_of_axCovers {a : Axis} {lo hi : ℚ} (h : axCovers a lo hi = true) {x : ℝ}
    (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) : x ∈ Set.Icc a.lo a.hi := by
  simp only [axCovers, Bool.and_eq_true, decide_eq_true_eq] at h
  have e1 : (a.lo : ℝ) = ((((a.1.getD 0 0 : ℤ) : ℚ) / a.2.1 : ℚ) : ℝ) := by
    simp [Axis.lo]
  have e2 : (a.hi : ℝ) = ((((a.1.getD 0 0 + a.1.getD 1 0 : ℤ) : ℚ) / a.2.1 : ℚ) : ℝ) := by
    simp [Axis.hi]
  rw [Set.mem_Icc, e1, e2]
  exact ⟨le_trans (by exact_mod_cast h.1) h1, le_trans h2 (by exact_mod_cast h.2)⟩

/-- **A triple chart, assembled**: from the parts of its check, the triple test on the box
`[lo₀, hi₀] × [lo₁, hi₁] × [lo₂, hi₂]`, `R = Rn / Rd`. -/
theorem triple_chart_C {q : ℕ} (hq : 0 < q) (U : List (List (List ℤ))) (P : List ℤ) (d : ℕ)
    {Rn Rd : ℤ} (hRd : 0 < Rd) {fx fy fz : List Bool} {lo0 hi0 lo1 hi1 lo2 hi2 : ℚ}
    (sx : sokQ fx ((Rn : ℚ) / Rd) lo0 hi0 = true) (sy : sokQ fy ((Rn : ℚ) / Rd) lo1 hi1 = true)
    (sz : sokQ fz ((Rn : ℚ) / Rd) lo2 hi2 = true) {a b e : Axis} (ca : axCovers a lo0 hi0 = true)
    (cb : axCovers b lo1 hi1 = true) (ce : axCovers e lo2 hi2 = true) {c cP : Cfg}
    {x y kp kg FG s k : ℕ}
    (hh : tripleHead c cP x y kg FG a b e (mixTriple U P d Rn Rd fx fy fz) s k = true)
    {xs Fs : List ℕ} (hl : xs.length = k)
    (hb : ∀ i < k, bindLoF cP (xs.getD i 0) kp (Fs.getD i 0) a b e
      (chunk s i (mixTriple U P d Rn Rd fx fy fz)) = true)
    (hsum : sumOK c cP x xs = true) {t : Tree} {H : List (ℕ × ℕ)} {S : List Tree}
    (hSl : S.length = H.length)
    (hS : ∀ j < S.length, check c (S.getD j .P) (H.getD j (0, 0)).1 (H.getD j (0, 0)).2 = true)
    (hcut : checkCut c H t x y = true) :
    ∀ u v w : ℝ, (lo0 : ℝ) ≤ u → u ≤ hi0 → (lo1 : ℝ) ≤ v → v ≤ hi1 → (lo2 : ℝ) ≤ w → w ≤ hi2 →
      0 ≤ 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 →
      (tripleOfInt q d ((Rn : ℝ) / Rd) U).C u v w + (tripleOfInt q d ((Rn : ℝ) / Rd) U).C u w v +
        (tripleOfInt q d ((Rn : ℝ) / Rd) U).C v w u ≤
        Sfun q P ((Rn : ℝ) / Rd) u + Sfun q P ((Rn : ℝ) / Rd) v + Sfun q P ((Rn : ℝ) / Rd) w := by
  intro u v w u1 u2 v1 v2 w1 w2 hg
  have eR : (((Rn : ℚ) / Rd : ℚ) : ℝ) = (Rn : ℝ) / Rd := by push_cast; ring
  have hx := sok_of sx u1 u2
  have hy := sok_of sy v1 v2
  have hz := sok_of sz w1 w2
  rw [eR] at hx hy hz
  refine triple_of_chart hq U P d hRd rfl hx hy hz ?_
  refine triple_chart hh hl hb hsum hSl hS hcut ![u, v, w] (mem_of_axCovers ca u1 u2)
    (mem_of_axCovers cb v1 v2) (mem_of_axCovers ce w1 w2) ?_
  rw [ev_gramT]
  exact hg

end D4Packing.Reduction
