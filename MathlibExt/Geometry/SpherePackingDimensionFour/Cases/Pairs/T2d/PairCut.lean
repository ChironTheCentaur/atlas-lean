/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.FileData
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CutCharts

/-!
# Pair rows on the cut box by one-variable kernel tests

`Charts.pairChartsCut_of_pieces` and `Charts.pairChartsCut_flat` reduce the bound of a pair row
on `{0 ≤ a ≤ h₁, 0 ≤ b ≤ h₂, a + b ≤ 1}` to vertex charts (`VertexOK`) and edge charts (`EdgeOK`).
Here each of them comes from one `coverOK` test of `chartQ` (`chart_le`, `vtx_le`), with all the
numbers integers over `E` (marks, slopes, cap) and `E²` (cosines):

* `vertexOK_of`, `edgeOK_of`: one chart from one test;
* `pairBound_cutZ` (`H₁, H₂ ≤ E < H₁ + H₂`, ten charts), `pairBound_flatZ` (`H₂ = 0`, three
  charts): `Charts.PairBound` from the tests;
* `FileTab.pairBound`: the same for the pair row `rowP` of a file, on the statement's box.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary

open PackedBernstein D4Packing.MarkedBridge

/-- **A vertex chart**: marks `U_a/E`, `U_b/E`, every cosine up to the cap `C/E²`,
`C = B E + W₁ U_a + W₂ U_b`. -/
theorem vertexOK_of {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (R : ℝ → ℝ → ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    {Bb W1 W2 E Ua Ub : ℤ} (hE : 0 < E) (hc : 0 < Bb * E + W1 * Ua + W2 * Ub + E ^ 2)
    {D : ℤ} (hD : 0 < D) {M : ℕ} {ws : List ℤ} (hsum : ws.sum = D)
    (hk : coverOK (chartQ P [-(E ^ 2), Bb * E + W1 * Ua + W2 * Ub + E ^ 2] (E ^ 2) N E [Ua] [Ub])
      D M 0 ws = true) :
    Charts.VertexOK ((Bb : ℝ) / E) ((W1 : ℝ) / E) ((W2 : ℝ) / E) L R ((Ua : ℝ) / E)
      ((Ub : ℝ) / E) := by
  intro y hy0 hy1
  have hER : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  rw [hR]
  refine vtx_le h (pow_pos hE 2) hc hE hD hsum hk y hy0 (le_of_le_of_eq hy1 ?_)
  push_cast
  field_simp

/-- **An edge chart**: `a = (P_a + D_a s)/E`, `b = (P_b + D_b s)/E`, `s ∈ [0, 1]`, the cosine at
the cap. -/
theorem edgeOK_of {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (R : ℝ → ℝ → ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    {Bb W1 W2 E Pa Pb Da Db : ℤ} (hE : 0 < E) {D : ℤ} (hD : 0 < D) {M : ℕ} {ws : List ℤ}
    (hsum : ws.sum = D)
    (hk : coverOK (chartQ P [Bb * E + W1 * Pa + W2 * Pb, W1 * Da + W2 * Db] (E ^ 2) N E [Pa, Da]
      [Pb, Db]) D M 0 ws = true) :
    Charts.EdgeOK ((Bb : ℝ) / E) ((W1 : ℝ) / E) ((W2 : ℝ) / E) L R ((Pa : ℝ) / E) ((Pb : ℝ) / E)
      ((Da : ℝ) / E) ((Db : ℝ) / E) := by
  intro s hs0 hs1
  have hER : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have key := chart_le P A B1 B2 L h.hq h.hA h.hB1 h.hB2 h.hL (pow_pos hE 2) hE h.lA h.lB1 h.lB2
    hD hsum hk s ⟨hs0, hs1⟩
  simp only [IPoly.ev_cons, IPoly.ev_nil, mul_zero, add_zero] at key
  rw [hR]
  convert key using 3 <;> push_cast <;> field_simp <;> ring_nf

/-- **The cut box from ten charts** (`0 < H₁, H₂ ≤ E < H₁ + H₂`): vertices `(0,0)`, `(H₁,0)`,
`(0,H₂)`, `(H₁,E−H₁)`, `(E−H₂,H₂)` and the five edges, all over `E`. -/
theorem pairBound_cutZ {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (R : ℝ → ℝ → ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    {Bb W1 W2 E H1 H2 : ℤ} (hE : 0 < E) (p1 : 0 < H1) (p2 : 0 < H2) (q1 : H1 ≤ E) (q2 : H2 ≤ E)
    (q : E < H1 + H2) {v00 v10 v01 vA vB g1 g2 g3 g4 g5 : CoverData}
    (c00 : 0 < Bb * E + W1 * 0 + W2 * 0 + E ^ 2)
    (c10 : 0 < Bb * E + W1 * H1 + W2 * 0 + E ^ 2)
    (c01 : 0 < Bb * E + W1 * 0 + W2 * H2 + E ^ 2)
    (cA : 0 < Bb * E + W1 * H1 + W2 * (E - H1) + E ^ 2)
    (cB : 0 < Bb * E + W1 * (E - H2) + W2 * H2 + E ^ 2)
    (k00 : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * 0 + W2 * 0 + E ^ 2] (E ^ 2) N E [0] [0])
      v00 = true)
    (k10 : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * H1 + W2 * 0 + E ^ 2] (E ^ 2) N E [H1] [0])
      v10 = true)
    (k01 : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * 0 + W2 * H2 + E ^ 2] (E ^ 2) N E [0] [H2])
      v01 = true)
    (kA : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * H1 + W2 * (E - H1) + E ^ 2] (E ^ 2) N E [H1]
      [E - H1]) vA = true)
    (kB : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * (E - H2) + W2 * H2 + E ^ 2] (E ^ 2) N E
      [E - H2] [H2]) vB = true)
    (k1 : coverChk (chartQ P [Bb * E + W1 * 0 + W2 * 0, W1 * H1 + W2 * 0] (E ^ 2) N E [0, H1]
      [0, 0])
      g1 = true)
    (k2 : coverChk (chartQ P [Bb * E + W1 * 0 + W2 * 0, W1 * 0 + W2 * H2] (E ^ 2) N E [0, 0]
      [0, H2])
      g2 = true)
    (k3 : coverChk (chartQ P [Bb * E + W1 * H1 + W2 * 0, W1 * 0 + W2 * (E - H1)] (E ^ 2) N E
      [H1, 0] [0, E - H1]) g3 = true)
    (k4 : coverChk (chartQ P [Bb * E + W1 * 0 + W2 * H2, W1 * (E - H2) + W2 * 0] (E ^ 2) N E
      [0, E - H2] [H2, 0]) g4 = true)
    (k5 : coverChk (chartQ P [Bb * E + W1 * (E - H2) + W2 * H2,
      W1 * (H1 + H2 - E) + W2 * -(H1 + H2 - E)] (E ^ 2) N E [E - H2, H1 + H2 - E]
        [H2, -(H1 + H2 - E)]) g5 = true) :
    Charts.PairBound ((H1 : ℝ) / E) ((H2 : ℝ) / E) ((Bb : ℝ) / E) ((W1 : ℝ) / E) ((W2 : ℝ) / E)
      L R := by
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have z : ((0 : ℤ) : ℝ) / E = 0 := by simp
  have e1 : ((E - H1 : ℤ) : ℝ) / E = 1 - (H1 : ℝ) / E := by push_cast; field_simp
  have e2 : ((E - H2 : ℤ) : ℝ) / E = 1 - (H2 : ℝ) / E := by push_cast; field_simp
  have e3 : ((H1 + H2 - E : ℤ) : ℝ) / E = (H1 : ℝ) / E + (H2 : ℝ) / E - 1 := by
    push_cast; field_simp
  have e4 : ((-(H1 + H2 - E) : ℤ) : ℝ) / E = -((H1 : ℝ) / E + (H2 : ℝ) / E - 1) := by
    push_cast; field_simp
  refine Charts.pairBound_of_cut _ _ _ hR (Charts.pairChartsCut_of_pieces ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact div_pos (by exact_mod_cast p1) hER
  · exact div_pos (by exact_mod_cast p2) hER
  · rw [div_le_one hER]; exact_mod_cast q1
  · rw [div_le_one hER]; exact_mod_cast q2
  · rw [← add_div, one_lt_div hER]; exact_mod_cast q
  · simpa [z] using vertexOK_of h R hR hE c00 (coverChk_spec k00).1 (coverChk_spec k00).2.1
      (coverChk_spec k00).2.2
  · simpa [z] using vertexOK_of h R hR hE c10 (coverChk_spec k10).1 (coverChk_spec k10).2.1
      (coverChk_spec k10).2.2
  · simpa [z] using vertexOK_of h R hR hE c01 (coverChk_spec k01).1 (coverChk_spec k01).2.1
      (coverChk_spec k01).2.2
  · have := vertexOK_of h R hR hE cA (coverChk_spec kA).1 (coverChk_spec kA).2.1
      (coverChk_spec kA).2.2
    rw [e1] at this; exact this
  · have := vertexOK_of h R hR hE cB (coverChk_spec kB).1 (coverChk_spec kB).2.1
      (coverChk_spec kB).2.2
    rw [e2] at this; exact this
  · simpa [z] using edgeOK_of h R hR hE (coverChk_spec k1).1 (coverChk_spec k1).2.1
      (coverChk_spec k1).2.2
  · simpa [z] using edgeOK_of h R hR hE (coverChk_spec k2).1 (coverChk_spec k2).2.1
      (coverChk_spec k2).2.2
  · have := edgeOK_of h R hR hE (coverChk_spec k3).1 (coverChk_spec k3).2.1
      (coverChk_spec k3).2.2
    rw [z, e1] at this; exact this
  · have := edgeOK_of h R hR hE (coverChk_spec k4).1 (coverChk_spec k4).2.1
      (coverChk_spec k4).2.2
    rw [z, e2] at this; exact this
  · have := edgeOK_of h R hR hE (coverChk_spec k5).1 (coverChk_spec k5).2.1
      (coverChk_spec k5).2.2
    rw [e2, e3, e4] at this
    exact this

/-- **The flat box from three charts** (`H₂ = 0`, `0 < H₁ ≤ E`): vertices `(0,0)`, `(H₁,0)` and
the edge `b = 0`. -/
theorem pairBound_flatZ {P : PairRowZ} {N : ℕ} {A B1 B2 : ℝ → ℝ} {L : ℝ} (h : RowEnc P N A B1 B2 L)
    (R : ℝ → ℝ → ℝ → ℝ) (hR : ∀ y a b, R y a b = A y + B1 y * a + B2 y * b)
    {Bb W1 W2 E H1 : ℤ} (hE : 0 < E) (p1 : 0 < H1) (q1 : H1 ≤ E) {v00 v10 g1 : CoverData}
    (c00 : 0 < Bb * E + W1 * 0 + W2 * 0 + E ^ 2)
    (c10 : 0 < Bb * E + W1 * H1 + W2 * 0 + E ^ 2)
    (k00 : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * 0 + W2 * 0 + E ^ 2] (E ^ 2) N E [0] [0])
      v00 = true)
    (k10 : coverChk (chartQ P [-(E ^ 2), Bb * E + W1 * H1 + W2 * 0 + E ^ 2] (E ^ 2) N E [H1] [0])
      v10 = true)
    (k1 : coverChk (chartQ P [Bb * E + W1 * 0 + W2 * 0, W1 * H1 + W2 * 0] (E ^ 2) N E [0, H1]
      [0, 0])
      g1 = true) :
    Charts.PairBound ((H1 : ℝ) / E) 0 ((Bb : ℝ) / E) ((W1 : ℝ) / E) ((W2 : ℝ) / E) L R := by
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have z : ((0 : ℤ) : ℝ) / E = 0 := by simp
  refine Charts.pairBound_of_cut _ _ _ hR (Charts.pairChartsCut_flat ?_ ?_ ?_ ?_ ?_)
  · exact div_pos (by exact_mod_cast p1) hER
  · rw [div_le_one hER]; exact_mod_cast q1
  · simpa [z] using vertexOK_of h R hR hE c00 (coverChk_spec k00).1 (coverChk_spec k00).2.1
      (coverChk_spec k00).2.2
  · simpa [z] using vertexOK_of h R hR hE c10 (coverChk_spec k10).1 (coverChk_spec k10).2.1
      (coverChk_spec k10).2.2
  · simpa [z] using edgeOK_of h R hR hE (coverChk_spec k1).1 (coverChk_spec k1).2.1
      (coverChk_spec k1).2.2

namespace FileTab

open D4Packing.Marked

variable {c : ℕ} (T : FileTab c)

/-- The pair row `p` of a file as the row a `PairRowZ` encodes (`rowEnc_of`), and `rowP` affine
in the marks with those coefficients (`rowP_eq`). -/
theorem rowFacts {ι : Type} [Fintype ι] (S : System (Fin c) ι) (ubar : Fin c → ℚ)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hok : T.flowKeysOK = true) (p : Fin c × Fin c) {q N : ℕ} {Lz : ℤ} {P : PairRowZ}
    (hz : rowZOK T.fd (T.rowData ubar p) p.1 p.2 q N)
    (he : rowZ T.fd (T.rowData ubar p) p.1 p.2 q Lz = P) :
    RowEnc P N (fun y => QPoly.ev (rowA T.fd (T.rowData ubar p) p.1 p.2) y)
      (fun y => QPoly.ev (rowB1 T.fd (T.rowData ubar p) p.1 p.2) y)
      (fun y => QPoly.ev (rowB2 T.fd (T.rowData ubar p) p.1 p.2) y) ((Lz : ℝ) / q) ∧
    ∀ y a b, rowP S T.fd T.md p y a b = QPoly.ev (rowA T.fd (T.rowData ubar p) p.1 p.2) y +
      QPoly.ev (rowB1 T.fd (T.rowData ubar p) p.1 p.2) y * a +
      QPoly.ev (rowB2 T.fd (T.rowData ubar p) p.1 p.2) y * b := by
  subst he
  exact ⟨rowEnc_of _ _ _ _ Lz hz, fun y a b => by
    rw [rowP_eq T.fd S T.md p (T.spec S ubar hh hn hok p)]; ring⟩

end FileTab

/-- `ū ≤ H/E` in `ℚ` gives it in `ℝ`. -/
theorem ubar_le {x : ℚ} {H E : ℤ} (h : 0 ≤ x ∧ x ≤ (H : ℚ) / E) : (x : ℝ) ≤ (H : ℝ) / E := by
  have h2 : ((x : ℚ) : ℝ) ≤ (((H : ℚ) / E : ℚ) : ℝ) := Rat.cast_le.mpr h.2
  simpa using h2

end D4Packing.CasePairs.Ordinary
