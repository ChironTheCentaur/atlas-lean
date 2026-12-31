/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUV2CapKernel

@[expose] public section

set_option autoImplicit false

/-!
# Two-cap pair charts with empty corners

`UV2Row.ok` (`ChartsUV2CapKernel.lean`) tests every corner of the mark box on the cosines
`[−E², max (min (E² cap₁, E² cap₂, K)) (1 − E²)]`, so it always tests the floor `y = −1` there.
The corner condition of `Charts.PairChartsUV2K` asks nothing at a corner where one of the caps or
the ceiling is below `−1` (no cosine is admissible there). The cosine pieces of the count rows
(`gen_bent_json.py --counts`: the floor `y ≥ q'` of a piece is shifted to `−1`) have such corners,
and there the row of the piece is not the row of the slice, so the floor test fails.

`okE` is `ok` with each corner either tested as in `ok` (`some` pieces) or shown empty (`none`:
`min (E² cap₁, E² cap₂, K) < −E²`); `pairChartsUV2K_ofE` gives `PairChartsUV2K` from it, and
`okE_of_pieces` splits it into one declaration per sign test, as `ok_of_pieces`. The faces are
`ok`'s own (`faceOK`). This file adds to the kernel file and changes nothing in it.
-/

namespace D4Packing.MarkedBridge.UV2K

open D4Packing.Scalar D4Packing.MarkedBridge.UVK D4Packing.MarkedBridge.UVK.UVRow

namespace UV2Row

variable (u : UV2Row)

/-- A corner no cosine reaches: `min (E² cap₁, E² cap₂, K) < −E²`. -/
def cornerEmpty (α β : ℤ) : Bool :=
  decide (min (min (u.r.C * u.r.E + u.r.W1 * α + u.r.W2 * β) (u.C2 * u.r.E + u.W12 * α + u.W22 * β))
    u.r.K < -u.r.E ^ 2)

/-- A corner tested (`some` pieces, `cornerOK`) or shown empty (`none`). -/
def cornerOKE (α β : ℤ) : Option (List Strip) → Bool
  | none => u.cornerEmpty α β
  | some ps => u.cornerOK α β ps

theorem corner_leE (hq : 0 < u.r.q) (hl : u.r.lenOK = true) (hE : 0 < u.r.E) (α β : ℤ)
    (ps : Option (List Strip)) (hc : u.cornerOKE α β ps = true) (a b : ℝ) (ha : a = α / u.r.E)
    (hb : b = β / u.r.E) (y : ℝ) (hy0 : -1 ≤ y) (hy1 : y ≤ capF u.r u.face1 a b)
    (hy2 : y ≤ capF u.r u.face2 a b) (hyk : y ≤ u.r.K / (u.r.E : ℝ) ^ 2) :
    u.r.R y a b ≤ u.r.Lz / u.r.q := by
  cases ps with
  | some ps => exact u.corner_le hq hl hE α β ps hc a b ha hb y hy0 hy1 hy2 hyk
  | none =>
    exfalso
    have hE' : (0 : ℝ) < u.r.E := by exact_mod_cast hE
    have hE2 : (0 : ℝ) < (u.r.E : ℝ) ^ 2 := by positivity
    have hαE : a * u.r.E = α := by rw [ha, div_mul_cancel₀ _ hE'.ne']
    have hβE : b * u.r.E = β := by rw [hb, div_mul_cancel₀ _ hE'.ne']
    have h1 : y * (u.r.E : ℝ) ^ 2 ≤ u.r.C * u.r.E + u.r.W1 * α + u.r.W2 * β := by
      have := capF_mul u.r u.face1 hE a b
      have h3 := mul_le_mul_of_nonneg_right hy1 hE2.le
      simp only [face1] at this h3
      rw [hαE, hβE] at this
      linarith
    have h1' : y * (u.r.E : ℝ) ^ 2 ≤ u.C2 * u.r.E + u.W12 * α + u.W22 * β := by
      have := capF_mul u.r u.face2 hE a b
      have h3 := mul_le_mul_of_nonneg_right hy2 hE2.le
      simp only [face2] at this h3
      rw [hαE, hβE] at this
      linarith
    have h2 : y * (u.r.E : ℝ) ^ 2 ≤ u.r.K := by rwa [le_div_iff₀ hE2] at hyk
    have hlow : -((u.r.E : ℝ) ^ 2) ≤ y * (u.r.E : ℝ) ^ 2 := by nlinarith
    simp only [cornerOKE, cornerEmpty, decide_eq_true_eq] at hc
    have hc' : (min (min ((u.r.C : ℝ) * u.r.E + u.r.W1 * α + u.r.W2 * β)
        ((u.C2 : ℝ) * u.r.E + u.W12 * α + u.W22 * β)) (u.r.K : ℝ)) < -((u.r.E : ℝ) ^ 2) := by
      exact_mod_cast hc
    have := le_min (le_min h1 h1') h2
    linarith

/-- `ok` with each corner tested or shown empty. -/
def okE (t1 t2 : YRange) (k00 k02 k10 k12 : Option (List Strip2)) (strips1 strips2 : List Strip2) :
    Bool :=
  decide (0 < u.r.q) && decide (0 < u.r.E) && u.r.lenOK && decide (0 ≤ u.r.H1) &&
    decide (0 ≤ u.r.H2) &&
    u.cornerOKE 0 0 (k00.map (List.map Strip2.toStrip)) &&
    u.cornerOKE 0 u.r.H2 (k02.map (List.map Strip2.toStrip)) &&
    u.cornerOKE u.r.H1 0 (k10.map (List.map Strip2.toStrip)) &&
    u.cornerOKE u.r.H1 u.r.H2 (k12.map (List.map Strip2.toStrip)) &&
    faceOK u.r u.face1 t1 strips1 && faceOK u.r u.face2 t2 strips2

/-- **The pair charts under two caps, some corners empty, from one decidable test.** -/
theorem pairChartsUV2K_ofE (t1 t2 : YRange) (k00 k02 k10 k12 : Option (List Strip2))
    (strips1 strips2 : List Strip2) (h : u.okE t1 t2 k00 k02 k10 k12 strips1 strips2 = true) :
    Charts.PairChartsUV2K ((u.r.H1 : ℝ) / u.r.E) ((u.r.H2 : ℝ) / u.r.E) ((u.r.C : ℝ) / u.r.E)
      ((u.r.W1 : ℝ) / u.r.E) ((u.r.W2 : ℝ) / u.r.E) ((u.C2 : ℝ) / u.r.E)
      ((u.W12 : ℝ) / u.r.E) ((u.W22 : ℝ) / u.r.E) ((u.r.K : ℝ) / (u.r.E : ℝ) ^ 2)
      ((u.r.Lz : ℝ) / u.r.q) u.r.R := by
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, c00⟩, c02⟩, c10⟩, c12⟩, hf1⟩, hf2⟩ := h
  have hE' : (0 : ℝ) < u.r.E := by exact_mod_cast hE
  have hE2 : (0 : ℝ) < (u.r.E : ℝ) ^ 2 := by positivity
  refine ⟨fun a b ha hb y hy0 hy1 hy2 hyk => ?_, fun a b ha0 ha1 hb0 hb1 _ h12 hk => ?_,
    fun a b ha0 ha1 hb0 hb1 _ h21 hk => ?_⟩
  · have z : (0 : ℝ) = ((0 : ℤ) : ℝ) / u.r.E := by simp
    have hy1' : y ≤ capF u.r u.face1 a b := hy1
    have hy2' : y ≤ capF u.r u.face2 a b := hy2
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact u.corner_leE hq hl hE 0 0 _ c00 _ _ z z y hy0 hy1' hy2' hyk
    · exact u.corner_leE hq hl hE 0 u.r.H2 _ c02 _ _ z rfl y hy0 hy1' hy2' hyk
    · exact u.corner_leE hq hl hE u.r.H1 0 _ c10 _ _ rfl z y hy0 hy1' hy2' hyk
    · exact u.corner_leE hq hl hE u.r.H1 u.r.H2 _ c12 _ _ rfl rfl y hy0 hy1' hy2' hyk
  · change u.r.R (capF u.r u.face1 a b) a b ≤ _
    refine face_of u.r u.face1 hq hl hE t1 strips1 hf1 a b ha0 ha1 hb0 hb1 fun ρ hρ => ?_
    have h12' : capF u.r u.face1 a b ≤ capF u.r u.face2 a b := h12
    have hk' : capF u.r u.face1 a b ≤ u.r.K / (u.r.E : ℝ) ^ 2 := hk
    have e1 := mul_le_mul_of_nonneg_right h12' hE2.le
    have e2 := mul_le_mul_of_nonneg_right hk' hE2.le
    rw [div_mul_cancel₀ _ hE2.ne'] at e2
    rw [capF_mul u.r u.face1 hE, capF_mul u.r u.face2 hE] at e1
    rw [capF_mul u.r u.face1 hE] at e2
    simp only [face1, face2] at e1 e2
    simp only [face1, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;> simp only [RowOK] <;> push_cast <;> linarith
  · change u.r.R (capF u.r u.face2 a b) a b ≤ _
    refine face_of u.r u.face2 hq hl hE t2 strips2 hf2 a b ha0 ha1 hb0 hb1 fun ρ hρ => ?_
    have h21' : capF u.r u.face2 a b ≤ capF u.r u.face1 a b := h21
    have hk' : capF u.r u.face2 a b ≤ u.r.K / (u.r.E : ℝ) ^ 2 := hk
    have e1 := mul_le_mul_of_nonneg_right h21' hE2.le
    have e2 := mul_le_mul_of_nonneg_right hk' hE2.le
    rw [div_mul_cancel₀ _ hE2.ne'] at e2
    rw [capF_mul u.r u.face1 hE, capF_mul u.r u.face2 hE] at e1
    rw [capF_mul u.r u.face2 hE] at e2
    simp only [face1, face2] at e1 e2
    simp only [face2, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;> simp only [RowOK] <;> push_cast <;> linarith


/-- A corner's tiling (`some`) or its emptiness (`none`). -/
def cornerTile (α β : ℤ) : Option (List Strip2) → Bool
  | none => u.cornerEmpty α β
  | some k => tilesNE (-u.r.E ^ 2) (k.map Strip2.toStrip) (u.cornerY α β)

/-- The cheap part of `okE`: as `okBase`, a corner given `none` tested for emptiness. -/
def okBaseE (t1 t2 : YRange) (k00 k02 k10 k12 : Option (List Strip2))
    (strips1 strips2 : List Strip2) : Bool :=
  decide (0 < u.r.q) && decide (0 < u.r.E) && u.r.lenOK && decide (0 ≤ u.r.H1) &&
    decide (0 ≤ u.r.H2) &&
    u.cornerTile 0 0 k00 &&
    u.cornerTile 0 u.r.H2 k02 &&
    u.cornerTile u.r.H1 0 k10 &&
    u.cornerTile u.r.H1 u.r.H2 k12 &&
    faceBase u.r u.face1 t1 strips1 && faceBase u.r u.face2 t2 strips2 &&
    strips1.all (u.stripBase u.face1) && strips2.all (u.stripBase u.face2)

/-- The sign tests of a corner's pieces (nothing for an empty corner). -/
def CornerChk (α β : ℤ) : Option (List Strip2) → Prop
  | none => True
  | some k => ∀ p ∈ k, chk2 p.f true (u.r.cornerPoly α β p.toStrip) = true

theorem okE_of_pieces (t1 t2 : YRange) (k00 k02 k10 k12 : Option (List Strip2))
    (strips1 strips2 : List Strip2)
    (hb : u.okBaseE t1 t2 k00 k02 k10 k12 strips1 strips2 = true)
    (h00 : u.CornerChk 0 0 k00) (h02 : u.CornerChk 0 u.r.H2 k02) (h10 : u.CornerChk u.r.H1 0 k10)
    (h12 : u.CornerChk u.r.H1 u.r.H2 k12)
    (hs1 : ∀ st ∈ strips1, st.empty = false → stripChk u.r u.face1 st = true)
    (hs2 : ∀ st ∈ strips2, st.empty = false → stripChk u.r u.face2 st = true) :
    u.okE t1 t2 k00 k02 k10 k12 strips1 strips2 = true := by
  simp only [okBaseE, Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, t00⟩, t02⟩, t10⟩, t12⟩, ts1⟩, ts2⟩, b1⟩, b2⟩ := hb
  have cor : ∀ (α β : ℤ) (k : Option (List Strip2)),
      u.cornerTile α β k = true →
      u.CornerChk α β k → u.cornerOKE α β (k.map (List.map Strip2.toStrip)) = true := by
    intro α β k ht hk
    cases k with
    | none => exact ht
    | some k =>
      simp only [cornerTile] at ht
      simp only [Option.map_some, cornerOKE, cornerOK, Bool.and_eq_true, List.all_eq_true]
      refine ⟨ht, fun p hp => ?_⟩
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact hk p' hp'
  have fac : ∀ (F : Face) (t : YRange) (l : List Strip2), faceBase u.r F t l = true →
      (∀ st ∈ l, u.stripBase F st = true) →
      (∀ st ∈ l, st.empty = false → stripChk u.r F st = true) →
      faceOK u.r F t l = true := by
    intro F t l ht hb' hc
    simp only [faceOK, Bool.and_eq_true, List.all_eq_true]
    exact ⟨ht, fun st hst => u.stripOK_of F st (hb' st hst) (hc st hst)⟩
  simp only [okE, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hE⟩, hl⟩, hH1⟩, hH2⟩, cor _ _ _ t00 h00⟩, cor _ _ _ t02 h02⟩,
    cor _ _ _ t10 h10⟩, cor _ _ _ t12 h12⟩, fac _ _ _ ts1 b1 hs1⟩, fac _ _ _ ts2 b2 hs2⟩

end UV2Row

end D4Packing.MarkedBridge.UV2K
