/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.SliceAssembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2300.UV2Tie

/-!
# Slice S2300 (`slice_2.30-2.31`, row 4 of Table 4) as `BentCertF2`

`bentCertF2_of_slice` for the slice: Lemma E.2's hypotheses on the windows, steps and caps of row 4
(`bentHyp`), the side conditions of `BentCertF2`, the types (`layout26`), the moments on
`𝒰_{ℓ₀,ℓ}` (`moms_nonneg`) and the three pair rows on `bentPairD` (`UV2Tie.bound00/01/11`) are
proved here. **Still open** and passed as the fields of `Open`:

* `psdQ`, `psdF`: the `28` random forms and the root forms are positive semidefinite (to be
  generated as for the other files, `PsdData.congOK`);
* `hc`, `hS1`, `hN`: the scalar conditions of the identity and `C + Σ L < 0`, for the constant `c`
  (checked exactly by the generator `gen_slice_pairs.py`, not yet in Lean);
* `hTB`: the three triple rows at most their bounds on `bentTripleD` (the G4b cell sweep).

**`cert`: with these, row 4 of `Cert2624F2` holds.**
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace D4Packing.CasePairs.T2f.S2300.Assembly

open D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairsData D4Packing.CasePairs D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Counts
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2f.S2300 D4Packing.CasePairs.T2f.Asm
open D4Packing.CasePairs.T2d D4Packing.Cases D4Packing.CasePairs.Ordinary

/-- The moved terms of the file. -/
noncomputable abbrev M : MoveData (Fin 2) := mdK tabP kap

/-- The pair bounds of the file, by type. -/
noncomputable abbrev Lp : Fin 2 × Fin 2 → ℝ := FileTab.boundOf tab.ps upP

/-- The triple bounds of the file, by type. -/
noncomputable abbrev Lt : Fin 2 × Fin 2 × Fin 2 → ℝ := FileTab.boundOf tab.ts upT

theorem M_ps : M.ps = psM2 := rfl

theorem M_ts : M.ts = tsM2 := rfl

theorem Lp00 : Lp (0, 0) = UV2Tie.L00 := by
  have e : (tab.ps.zip upP).lookup ((0 : Fin 2), (0 : Fin 2)) = some (upP.getD 0 0) := by decide +kernel
  simp only [Lp, FileTab.boundOf, e, Option.getD_some]; norm_num [upP, UV2Tie.L00]

theorem Lp01 : Lp (0, 1) = UV2Tie.L01 := by
  have e : (tab.ps.zip upP).lookup ((0 : Fin 2), (1 : Fin 2)) = some (upP.getD 1 0) := by decide +kernel
  simp only [Lp, FileTab.boundOf, e, Option.getD_some]; norm_num [upP, UV2Tie.L01]

theorem Lp11 : Lp (1, 1) = UV2Tie.L11 := by
  have e : (tab.ps.zip upP).lookup ((1 : Fin 2), (1 : Fin 2)) = some (upP.getD 2 0) := by decide +kernel
  simp only [Lp, FileTab.boundOf, e, Option.getD_some]; norm_num [upP, UV2Tie.L11]

/-! ### Lemma E.2 and the side conditions for row 4 -/

theorem hG (s : ℝ) (hs : s ≤ 2.64) : PackingBounds.G s = ((2.64 - s) / 0.64) ^ 2 := G_eq hs

/-- **Lemma E.2's hypotheses for row 4** with the file's `ū`, `b`, `w`, `γ`. -/
theorem bentHyp : BentHyp aSl (vSl (231 / 100)) (dSl PackingBounds.G 0 (231 / 100)) H B W S2300.G := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_, fun r s => ?_,
    fun r s => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
  (try fin_cases r) <;> (try fin_cases s) <;>
    simp (disch := norm_num) [aSl, vSl, dSl, f2, hG, Cases.kap, tb, cb, H, B, W, S2300.G] <;>
    norm_num [max_def]

theorem hmin : ∀ r, min 1 ((vSl (231 / 100) r - aSl r) / dSl PackingBounds.G 0 (231 / 100) r) ≤ H r := by
  intro r; fin_cases r <;> simp (disch := norm_num) [aSl, vSl, dSl, f2, hG, H] <;> norm_num [min_def]

theorem hl : l ≤ H 1 := by norm_num [l, H]

theorem hsum : 1 ≤ 24 * H 0 + 2 * H 1 := by norm_num [H]

theorem hpos : ∀ r, 0 < H r := by intro r; fin_cases r <;> norm_num [H]

/-! ### The open inputs and the certificate -/

/-- The conditions of row 4 not yet proved in Lean (see the module doc), for the constant `c`. -/
structure Open (c : ℝ) : Prop where
  psdQ : ∀ k < fdm.fd.K, (fdm.fd.Qfull (k + 1)).PosSemidef
  psdF : ∀ α r k, k < fdm.fd.nr α r → (fdm.fd.Fm α r k).PosSemidef
  hc : c + M.lam = fdm.c0 + ∑ q, MarkedBridge.ncl cls26 q * fdm.G1M sys q 0
  hS1 : ∀ q, MarkedBridge.ncl cls26 q ≠ 0 →
    (shC M q - mgC M q) / MarkedBridge.ncl cls26 q = fdm.G1M sys q 1 - fdm.G1M sys q 0 + M.lam
  hN : c + (M.ps.map Lp).sum + (M.ts.map Lt).sum < 0
  hTB : ∀ t ∈ M.ts, ∀ d ∈ bentTripleD H l0 l B W S2300.G t.1 t.2.1 t.2.2,
    mainT sys (fdm.fd.G3 sys) t.1 t.2.1 t.2.2 d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2
      + M.movT sys t d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2 ≤ Lt t

/-- **Row 4 of `Cert2624F2` from the open inputs of the slice.** -/
theorem cert {c : ℝ} (O : Open c) :
    BentCertF2 aSl (vSl (231 / 100)) (dSl PackingBounds.G 0 (231 / 100)) 0 (145147 / 500000) := by
  obtain ⟨hP, hT, hWP, hWT, hside, hW, hone⟩ := layout26 H l0 l B W S2300.G
  refine bentCertF2_of_slice aSl (vSl (231 / 100)) (dSl PackingBounds.G 0 (231 / 100)) l0 l H B W S2300.G
    bentHyp hmin hl hsum fdm M Lp Lt c [] hpos O.psdQ O.psdF
    (fun δ hδ => by rw [UV2Tie.fdm_mode] at hδ; cases hδ)
    moms_nonneg hP hT hWP hWT hside hW O.hc O.hS1 hone (fun _ h => absurd h List.not_mem_nil)
    ?_ ?_ O.hTB O.hN
  · intro p hp hne d hd
    simp only [M_ps, psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [Lp00]; exact UV2Tie.bound00 d hd
    · exact absurd rfl hne
    · rw [Lp11]; exact UV2Tie.bound11 d hd
  · intro _ d hd
    rw [BentCounts.countsRow_nil, Lp01]
    exact UV2Tie.bound01 d hd

end D4Packing.CasePairs.T2f.S2300.Assembly
