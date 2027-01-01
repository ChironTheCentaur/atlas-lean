/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.PairCut

/-!
# Pair rows on the full box from eight individual chart checks

Provides `pairBound_boxZ`, the full-box counterpart of `T2d/PairCut.pairBound_cutZ`: it proves
`Charts.PairBound` on `[0, H₁/E] × [0, H₂/E]` from eight individual `coverChk` tests (four vertex
charts and four edge charts), allowing symmetric charts on diagonal pairs `(r, r)` to share a
single `coverChk` proof and pre-evaluated chart polynomials `chartQ`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a

open D4Packing.CasePairs.Ordinary D4Packing.MarkedBridge

/-- **The full box from eight individual chart checks** (`0 < H₁, H₂`): four vertex charts and
four edge charts, matching the interface of `pairBound_cutZ`. -/
theorem pairBound_boxZ {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (R : ℝ → ℝ → ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    {Bb W1 W2 E H1 H2 : ℤ} (hE : 0 < E) (p1 : 0 < H1) (p2 : 0 < H2)
    {v00 v10 v01 v11 ea0 ea1 eb0 eb1 : CoverData}
    (c00 : 0 < Bb * E + W1 * 0 + W2 * 0 + E ^ 2)
    (c10 : 0 < Bb * E + W1 * H1 + W2 * 0 + E ^ 2)
    (c01 : 0 < Bb * E + W1 * 0 + W2 * H2 + E ^ 2)
    (c11 : 0 < Bb * E + W1 * H1 + W2 * H2 + E ^ 2)
    (k00 : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * 0 + W2 * 0 + E ^ 2] (E ^ 2) N E [0] [0])
      v00 = true)
    (k10 : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * H1 + W2 * 0 + E ^ 2] (E ^ 2) N E [H1] [0])
      v10 = true)
    (k01 : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * 0 + W2 * H2 + E ^ 2] (E ^ 2) N E [0] [H2])
      v01 = true)
    (k11 : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * H1 + W2 * H2 + E ^ 2] (E ^ 2) N E [H1] [H2])
      v11 = true)
    (ka0 : coverChk (chartQ P [Bb * E + W2 * 0, W1 * H1] (E ^ 2) N E [0, H1] [0]) ea0 = true)
    (ka1 : coverChk (chartQ P [Bb * E + W2 * H2, W1 * H1] (E ^ 2) N E [0, H1] [H2]) ea1 = true)
    (kb0 : coverChk (chartQ P [Bb * E + W1 * 0, W2 * H2] (E ^ 2) N E [0] [0, H2]) eb0 = true)
    (kb1 : coverChk (chartQ P [Bb * E + W1 * H1, W2 * H2] (E ^ 2) N E [H1] [0, H2]) eb1 = true) :
    Charts.PairBound ((H1 : ℝ) / E) ((H2 : ℝ) / E) ((Bb : ℝ) / E) ((W1 : ℝ) / E) ((W2 : ℝ) / E)
      L R := by
  let cv : ChartCovers :=
    { v := fun i j => match i, j with
        | false, false => v00
        | true, false => v10
        | false, true => v01
        | true, true => v11
      ea := fun j => if j then ea1 else ea0
      eb := fun i => if i then eb1 else eb0 }
  have hok : chartsOK P N Bb W1 W2 H1 H2 E cv = true := by
    simp only [chartsOK, cv, capV, vtxZ, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨⟨⟨⟨hE, p1⟩, p2⟩, ⟨⟨⟨c00, k00⟩, ⟨c01, k01⟩⟩, ⟨⟨c10, k10⟩, ⟨c11, k11⟩⟩⟩⟩,
      ⟨ka0, ka1⟩⟩, ⟨kb0, kb1⟩⟩
  exact Charts.pairBound_of_charts A B1 B2 hR (pairCharts_of h R hR hok)

end D4Packing.CasePairs.T2a
