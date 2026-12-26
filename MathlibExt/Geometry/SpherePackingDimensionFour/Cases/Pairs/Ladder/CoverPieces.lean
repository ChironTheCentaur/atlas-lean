/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.PairRowPoly

@[expose] public section

set_option autoImplicit false

/-!
# Long covers from one kernel check per piece

A single kernel check `coverChk` of a cover of thirty pieces takes far longer than thirty checks of
one piece. These lemmas put a cover together from separate checks `oneOK` of its pieces, with
literal ends.
-/

namespace D4Packing.CasePairs.Ladder.CoverPieces

open D4Packing.CasePairs.Ordinary D4Packing.Reduction

/-- The last piece of a cover. -/
theorem last {Q : List ℤ} {d : ℤ} {N : ℕ} {u w : ℤ} (h : oneOK Q ([u, w], d, N) = true)
    (hw : 0 < w) : coverOK Q d N u [w] = true := by
  simp [coverOK, hw, h]

/-- A piece `[u, v]` before a cover that starts at `v`. -/
theorem cons {Q : List ℤ} {d : ℤ} {N : ℕ} {u v w w' : ℤ} {ws : List ℤ}
    (h : oneOK Q ([u, w], d, N) = true) (hw : 0 < w) (hv : u + w = v)
    (hr : coverOK Q d N v (w' :: ws) = true) : coverOK Q d N u (w :: w' :: ws) = true := by
  subst hv
  simp [coverOK, hw, h, hr]

/-- The check of a cover from the checks of its pieces. -/
theorem chk {Q : List ℤ} {d : ℤ} {N : ℕ} {ws : List ℤ} (h : coverOK Q d N 0 ws = true)
    (hd : 0 < d) (hs : ws.sum = d) : coverChk Q (d, N, ws) = true := by
  simp [coverChk, hd, hs, h]

/-- The eight chart checks of a pair row, one by one. -/
theorem charts {P : PairRowZ} {N : ℕ} {Bb W1 W2 H1 H2 E : ℤ} {cv : ChartCovers}
    (h0 : (0 < E ∧ 0 < H1 ∧ 0 < H2) ∧ ∀ i j, 0 < capV Bb W1 W2 H1 H2 E i j + E ^ 2)
    (hv : ∀ i j, coverChk (chartQ P [-(E ^ 2), capV Bb W1 W2 H1 H2 E i j + E ^ 2] (E ^ 2) N E
      [vtxZ H1 i] [vtxZ H2 j]) (cv.v i j) = true)
    (ha : ∀ j, coverChk (chartQ P [Bb * E + W2 * vtxZ H2 j, W1 * H1] (E ^ 2) N E
      [0, H1] [vtxZ H2 j]) (cv.ea j) = true)
    (hb : ∀ i, coverChk (chartQ P [Bb * E + W1 * vtxZ H1 i, W2 * H2] (E ^ 2) N E
      [vtxZ H1 i] [0, H2]) (cv.eb i) = true) :
    chartsOK P N Bb W1 W2 H1 H2 E cv = true := by
  obtain ⟨⟨hE, h1, h2⟩, hc⟩ := h0
  simp only [chartsOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hE, h1⟩, h2⟩, ⟨⟨hc _ _, hv _ _⟩, hc _ _, hv _ _⟩,
    ⟨hc _ _, hv _ _⟩, hc _ _, hv _ _⟩, ha _, ha _⟩, hb _, hb _⟩

end D4Packing.CasePairs.Ladder.CoverPieces
