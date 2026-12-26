/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastMirror
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassATestE
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastSide

/-!
# Soundness of the fast class A engine: one row

The column tiles of a row (`tileOK`, `ClassAFastTiles`) and the dominance check on the stored matrix
(`ddOf`) give `TestE P D` for the decoded row data `D = E.dec.toD` (`testE_of_fast`): the stored
matrix is the engine matrix (`engine_digits`), the engine matrix is `K · RM` (`NM_eq`), and the
packed matrix `(Ml + Mlᵀ) / (2K)` of the dominance check is `symM RM`.
-/

@[expose] public section

open Finset Matrix

namespace SpherePackingDimensionFour.Capture

namespace FastEng

open KPack FastTab

/-- **`TestE` from the fast engine.** -/
theorem testE_of_fast (S s Pk den bL off offT : ℕ) (cv : List NP) (P : RowPQ) (Z : PZ) (C : SC)
    (E : RowEnc) (Ml V : List ℕ) (hf : RowFits P Z C E) (hS : 0 < S) (hs : S < s)
    (hcv : cv = cvTab S) (hoff : offT = offs S 367) (hB : engBnd Z C E < 2 ^ (S - 1))
    (ht : ∀ t ∈ tiles6, tileOK S offT t.1 t.2 cv Z C E Ml = true) (hden : den = 2 * C.K)
    (hg : (ddOf S s Pk den bL off Ml V).globOK = true)
    (hc : ∀ k < 367, (ddOf S s Pk den bL off Ml V).colOK k = true)
    (hr : ∀ i < 367, (ddOf S s Pk den bL off Ml V).rowOK i = true) :
    TestE P E.dec.toD := by
  obtain ⟨hl, hd⟩ := engine_digits S offT cv Z C E Ml hS hcv hoff hB ht
  refine testE_of_dd P E.dec.toD (ddOf S s Pk den bL off Ml V) ixEquiv ?_ hg hc hr
  have hK0 : (0 : ℚ) < C.K := by exact_mod_cast hf.K_pos
  ext a b
  have ha := ixToNat_lt a
  have hb := ixToNat_lt b
  have hN := NM_eq P Z C E hf
  change symM _ a b = ((ddOf S s Pk den bL off Ml V).Az (ixToNat a) (ixToNat b) : ℚ) /
    ((ddOf S s Pk den bL off Ml V).den : ℚ)
  rw [ddOf_Az S s Pk den bL off Ml V hS hs hl _ _ ha hb, hd _ ha _ hb, hd _ hb _ ha]
  push_cast
  rw [NH_NM, NH_NM, hN]
  simp only [symM, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  change _ = _ / ((den : ℕ) : ℚ)
  rw [hden]
  push_cast
  field_simp

/-- The six tiles, from the six checks. -/
lemma tiles6_all (S off : ℕ) (cv : List NP) (Z : PZ) (C : SC) (E : RowEnc) (Ml : List ℕ)
    (h0 : tileOK S off 0 3 cv Z C E Ml = true) (h1 : tileOK S off 3 6 cv Z C E Ml = true)
    (h2 : tileOK S off 6 9 cv Z C E Ml = true) (h3 : tileOK S off 9 12 cv Z C E Ml = true)
    (h4 : tileOK S off 12 16 cv Z C E Ml = true) (h5 : tileOK S off 16 24 cv Z C E Ml = true) :
    ∀ t ∈ tiles6, tileOK S off t.1 t.2 cv Z C E Ml = true := by
  intro t ht
  unfold tiles6 at ht
  rcases List.mem_cons.1 ht with rfl | ht; · exact h0
  rcases List.mem_cons.1 ht with rfl | ht; · exact h1
  rcases List.mem_cons.1 ht with rfl | ht; · exact h2
  rcases List.mem_cons.1 ht with rfl | ht; · exact h3
  rcases List.mem_cons.1 ht with rfl | ht; · exact h4
  rcases List.mem_cons.1 ht with rfl | ht; · exact h5
  exact absurd ht List.not_mem_nil

/-- **`CheckAC` from the fast engine**: `TestE` from the tiles and the dominance check, the side
fields from `sideOK` and the elimination of every `Z̃`. -/
theorem checkAC_of_fast (S s Pk den bL off offT : ℕ) (cv : List NP) (P : RowPQ) (Z : PZ)
    (C : SC) (E : RowEnc) (Ml V : List ℕ) (hf : RowFits P Z C E) (hS : 0 < S) (hs : S < s)
    (hcv : cv = cvTab S) (hoff : offT = offs S 367) (hB : engBnd Z C E < 2 ^ (S - 1))
    (ht : ∀ t ∈ tiles6, tileOK S offT t.1 t.2 cv Z C E Ml = true) (hden : den = 2 * C.K)
    (hg : (ddOf S s Pk den bL off Ml V).globOK = true)
    (hc : ∀ k < 367, (ddOf S s Pk den bL off Ml V).colOK k = true)
    (hr : ∀ i < 367, (ddOf S s Pk den bL off Ml V).rowOK i = true) (sig : Bool)
    (hP : P.toReal ∈ Set.range cellP ∪ {ladder1, ladder2, ladder3})
    (hsig : sig = true → P.toReal.sigma_max ≠ 0) (hside : sideOK sig E = true)
    (hpsd : ∀ k < E.zt.length, psdN 24 (ztQ E k) = true) : CheckAC P E.dec.toD := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := side_of_fast P E sig hP hsig hside hf.zsym hpsd
  exact ⟨h1, h2, h3, h4, h5, testE_of_fast S s Pk den bL off offT cv P Z C E Ml V hf hS hs hcv
    hoff hB ht hden hg hc hr⟩

end FastEng

end SpherePackingDimensionFour.Capture
