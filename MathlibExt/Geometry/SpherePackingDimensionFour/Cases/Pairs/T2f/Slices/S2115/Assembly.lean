/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.StepSlice
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.SweepPieces
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.UVTie
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.Scalars
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.Psd

/-!
# Slice S2115 (row 1 of Table 4) as `StepCertF`

`Step.stepCertF_of_slice` for the slice `2.115246 ≤ v ≤ 2.25`: the mark bounds, constants and slopes
of the file are at least those of Lemma 6.3 (`hstep`, `hb`, `hw`), and the three pair rows
(`UVTie.piece..`), the scalar conditions and the positive semidefinite forms are proved. **Still open**
and passed as `Open`: the box piece of each of the three triple rows.

**`cert`: with these, row 1 of `Cert2624F2` holds.**
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace D4Packing.CasePairs.T2f.S2115.Assembly

open D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.MarkedBridge.Charts D4Packing.CasePairsData D4Packing.CasePairs D4Packing.CasePairs.T2f
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2f.Prices D4Packing.CasePairs.T2f.Quad
open D4Packing.CasePairs.T2f.S2115 D4Packing.CasePairs.T2d D4Packing.Cases D4Packing.CasePairs.Ordinary

/-- The moved terms of the file. -/
noncomputable abbrev M : MoveData (Fin 2) := mdK tabP kap

/-- The pair bounds of the file, by type. -/
noncomputable abbrev Lp : Fin 2 × Fin 2 → ℝ := FileTab.boundOf tab.ps upP

/-- The triple bounds of the file, by type. -/
noncomputable abbrev Lt : Fin 2 × Fin 2 × Fin 2 → ℝ := FileTab.boundOf tab.ts upT

theorem M_ps : M.ps = psM2 := rfl

theorem M_ts : M.ts = tsM2 := rfl

theorem Lp00 : Lp (0, 0) = (UV00.S2115_p00.row0.Lz : ℝ) / UV00.S2115_p00.row0.q := by
  have e : (tab.ps.zip upP).lookup ((0 : Fin 2), (0 : Fin 2)) = some (upP.getD 0 0) := by decide +kernel
  simp only [Lp, FileTab.boundOf, e, Option.getD_some]; norm_num [upP, UV00.S2115_p00.row0]

theorem Lp01 : Lp (0, 1) = (UV01.S2115_p01.row0.Lz : ℝ) / UV01.S2115_p01.row0.q := by
  have e : (tab.ps.zip upP).lookup ((0 : Fin 2), (1 : Fin 2)) = some (upP.getD 1 0) := by decide +kernel
  simp only [Lp, FileTab.boundOf, e, Option.getD_some]; norm_num [upP, UV01.S2115_p01.row0]

theorem Lp11 : Lp (1, 1) = (UV11.S2115_p11.row0.Lz : ℝ) / UV11.S2115_p11.row0.q := by
  have e : (tab.ps.zip upP).lookup ((1 : Fin 2), (1 : Fin 2)) = some (upP.getD 2 0) := by decide +kernel
  simp only [Lp, FileTab.boundOf, e, Option.getD_some]; norm_num [upP, UV11.S2115_p11.row0]

/-! ### Lemma 6.3's quantities for row 1 -/

theorem hG (s : ℝ) (hs : s ≤ 2.64) : PackingBounds.G s = ((2.64 - s) / 0.64) ^ 2 := G_eq hs

theorem hstep : ∀ r, stepH aSl (vSl (9/4 : ℝ)) (dSl PackingBounds.G 0 (9/4 : ℝ)) r ≤ H r ∧ H r ≤ 1 := by
  intro r; fin_cases r <;> simp (disch := norm_num) [stepH, aSl, vSl, dSl, f2, hG, H] <;>
    norm_num [min_def, max_def]

theorem hb : ∀ r s, kapA aSl r s ≤ B r s := by
  intro r s; fin_cases r <;> fin_cases s <;> norm_num [kapA, aSl, f2, Cases.kap, B]

theorem hw : ∀ r s, slopeW aSl (stepV aSl (vSl (9/4 : ℝ)) (dSl PackingBounds.G 0 (9/4 : ℝ)))
    (dSl PackingBounds.G 0 (9/4 : ℝ)) r s ≤ W r s := by
  intro r s; fin_cases r <;> fin_cases s <;>
    simp (disch := norm_num) [slopeW, stepV, aSl, vSl, dSl, f2, hG, W] <;>
    norm_num [min_def, max_def]

theorem hpos : ∀ r, 0 < H r := by intro r; fin_cases r <;> norm_num [H]

/-! ### The pair rows on `pairD` -/

theorem box2 {r s : Fin 2} (u : Fin 2 → ℝ) (hu : ∀ ρ ∈ boxRows ![r, s] H 0, ρ.ok u) :
    0 ≤ u 0 ∧ u 0 ≤ H r ∧ 0 ≤ u 1 ∧ u 1 ≤ H s := by
  have h0 := hu (eV 0 (-1), -(if r = 1 then (0 : ℝ) else 0)) (by simp [boxRows, List.finRange_succ])
  have h1 := hu (eV 0 1, H r) (by simp [boxRows, List.finRange_succ])
  have h2 := hu (eV 1 (-1), -(if s = 1 then (0 : ℝ) else 0)) (by simp [boxRows, List.finRange_succ])
  have h3 := hu (eV 1 1, H s) (by simp [boxRows, List.finRange_succ])
  have z (c : Prop) [Decidable c] : -(if c then (0 : ℝ) else 0) = 0 := by simp
  simp only [Row.ok, sum_eV, z] at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem bound00 : ∀ d ∈ pairD H (Step.linCap B W) (0, 0),
    mainP sys (fdm.G2M sys) 0 0 d.1 d.2.1 d.2.2 + M.movP (0, 0) d.1 d.2.1 d.2.2 ≤ Lp (0, 0) := by
  rw [Lp00]
  refine Step.bound_pairD (R := fun y a b => mainP sys (fdm.G2M sys) 0 0 y a b + M.movP (0, 0) y a b) ?_
  have h := UVTie.piece00 (boxRows ![0, 0] H 0) fun u hu => by
    have := box2 u hu
    norm_num [H, UV00.S2115_p00.row0] at this ⊢
    exact this
  convert h using 2
  · norm_num [B, UV00.S2115_p00.row0]
  · norm_num [W, UV00.S2115_p00.row0]

theorem bound01 : ∀ d ∈ pairD H (Step.linCap B W) (0, 1),
    mainP sys (fdm.G2M sys) 0 1 d.1 d.2.1 d.2.2 + M.movP (0, 1) d.1 d.2.1 d.2.2 ≤ Lp (0, 1) := by
  rw [Lp01]
  refine Step.bound_pairD (R := fun y a b => mainP sys (fdm.G2M sys) 0 1 y a b + M.movP (0, 1) y a b) ?_
  have h := UVTie.piece01 (boxRows ![0, 1] H 0) fun u hu => by
    have := box2 u hu
    norm_num [H, UV01.S2115_p01.row0] at this ⊢
    exact this
  convert h using 2
  · norm_num [B, UV01.S2115_p01.row0]
  · norm_num [W, UV01.S2115_p01.row0]

theorem bound11 : ∀ d ∈ pairD H (Step.linCap B W) (1, 1),
    mainP sys (fdm.G2M sys) 1 1 d.1 d.2.1 d.2.2 + M.movP (1, 1) d.1 d.2.1 d.2.2 ≤ Lp (1, 1) := by
  rw [Lp11]
  refine Step.bound_pairD (R := fun y a b => mainP sys (fdm.G2M sys) 1 1 y a b + M.movP (1, 1) y a b) ?_
  have h := UVTie.piece11 (boxRows ![1, 1] H 0) fun u hu => by
    have := box2 u hu
    norm_num [H, UV11.S2115_p11.row0] at this ⊢
    exact this
  convert h using 2
  · norm_num [B, UV11.S2115_p11.row0]
  · norm_num [W, UV11.S2115_p11.row0]

/-! ### The open inputs and the certificate -/

/-- The box piece of the triple row `(r, s, t)`, as `T<rst>.piece` proves it. -/
def Piece (r s t : Fin 2) : Prop :=
  TriplePiece (boxRows3 ![H r, H s, H t])
    (capOf ![B r s, B r t, B s t] (triW (W r s) (W s r) (W r t) (W t r) (W s t) (W t s)) 0)
    (capOf ![B r s, B r t, B s t] (triW (W r s) (W s r) (W r t) (W t r) (W s t) (W t s)) 1)
    (capOf ![B r s, B r t, B s t] (triW (W r s) (W s r) (W r t) (W t r) (W s t) (W t s)) 2)
    (rowL tab.ts upT (r, s, t) : ℝ) (trow sys (tab.fd.G3 sys) (mdK tab kap) (r, s, t))

/-- The conditions of row 1 not proved here: the box pieces of the triple rows. -/
structure Open : Prop where
  t000 : Piece 0 0 0
  t001 : Piece 0 0 1
  t011 : Piece 0 1 1

/-- The triple rows on `tripleD` from the pieces. -/
theorem hTB (O : Open) : ∀ t ∈ M.ts, ∀ d ∈ tripleD H (Step.linCap B W) t,
    mainT sys (fdm.fd.G3 sys) t.1 t.2.1 t.2.2 d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2
      + M.movT sys t d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2 ≤ Lt t := by
  intro t ht d hd
  rw [M_ts] at ht
  simp only [tsM2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact (Step.bound_tripleD O.t000 d hd).trans_eq (rowL_eq _ _ _)
  · exact (Step.bound_tripleD O.t001 d hd).trans_eq (rowL_eq _ _ _)
  · exact (Step.bound_tripleD O.t011 d hd).trans_eq (rowL_eq _ _ _)

/-- **Row 1 of `Cert2624F2` from the open inputs of the slice.** -/
theorem cert (O : Open) :
    StepCertF cls26 aSl (vSl (9/4 : ℝ)) (dSl PackingBounds.G 0 (9/4 : ℝ)) := by
  obtain ⟨hc, hS1, hN⟩ := Scalars.scalars
  refine Step.stepCertF_of_slice aSl (vSl (9/4 : ℝ)) (dSl PackingBounds.G 0 (9/4 : ℝ)) H B W S2115.G
    hstep hb hw fdm M Lp Lt (Scalars.cC : ℝ) hpos Psd.psdQ Psd.psdF rfl moms_nonneg M_ps M_ts hc hS1
    (fun p hp d hd => ?_) (hTB O) hN
  simp only [M_ps, psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact bound00 d hd
  · exact bound01 d hd
  · exact bound11 d hd

end D4Packing.CasePairs.T2f.S2115.Assembly
