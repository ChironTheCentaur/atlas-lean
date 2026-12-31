/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.BentCounts
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Layout

/-!
# A c2624 slice as `BentCertF2` (BB7-T2f G3 assembly)

The pieces of the slices of Table 4 (rows 2–13 of `Cert2624F2`) were built separately: the
mean-mode certificate `FormDataM` and its row identity (G3b, `MeanData.lean`), the slice's floors
and kinked caps (G3a, `BentPieces.lean`), the moments on `𝒰_{ℓ₀,ℓ}` (G3d, `Prices.lean`), the
counts of rows 12–13 (G3e, `Counts.lean`), the pair rows bounded on `bentPairD` (G4c,
`Slices/<S>/UV2Tie.lean`, `UV2TieCounts.lean`) and the triple rows' chart form (G3c, `QuadCharts`,
`RowShape`). This file joins them.

* `parts2_bent`: G3b's `parts2_ofM` with the slice's own sets `bentPairD`, `bentTripleD` in place
  of the box sets `pairD`, `tripleD` (the floors are needed for the row bounds, and
  `domainsContain_bentD` gives `DomainsContain` for them);
* `parts2_bent_counts`: the counts of a list `L` added to the row `(0, 1)` (`counts_steps`, `K = 2 J̄`);
  `L = []` for the slices without counts;
* `rowsBounded_bent_counts`: `RowsBounded` from a bound of each pair row on `bentPairD` (the row
  `(0, 1)` with `countsRow L`, which is what `UV2TieCounts.bound01` proves) and of each triple row
  on `bentTripleD`;
* **`bentCertF2_of_slice`**: `BentCertF2 a v d ℓ₀ ℓ` from Lemma E.2's hypotheses, the certificate's
  conditions, the row bounds and `C + Σ L < 0`.

Nothing here is specific to one slice; `Slices/<S>/Assembly.lean` instantiates it.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2f.Asm

open Finset D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairsData D4Packing.CasePairs D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.Counts
open D4Packing.CasePairs.T2f.BentCounts D4Packing.Cases
open scoped Classical

section

variable (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ)

/-- The slice's pair sets, by type. -/
def bPD (p : Fin 2 × Fin 2) : Set (ℝ × ℝ × ℝ) := bentPairD h ℓ0 ℓ b w γ p.1 p.2

/-- The slice's triple sets, by type. -/
def bTD (t : Fin 2 × Fin 2 × Fin 2) : Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) :=
  bentTripleD h ℓ0 ℓ b w γ t.1 t.2.1 t.2.2

/-- The pair rows of a slice: G3b's rows on the sets `bentPairD`. -/
noncomputable def prows (D : FormDataM (Fin 2)) (M : MoveData (Fin 2)) (Lp : Fin 2 × Fin 2 → ℝ) :
    List (PairRow (Fin 2)) :=
  pairRowsG (bentSys h ℓ0 ℓ b w γ) (D.G2M (bentSys h ℓ0 ℓ b w γ)) M (bPD h ℓ0 ℓ b w γ) Lp

/-- The triple rows of a slice: G3b's rows on the sets `bentTripleD`. -/
noncomputable def trows (D : FormDataM (Fin 2)) (M : MoveData (Fin 2))
    (Lt : Fin 2 × Fin 2 × Fin 2 → ℝ) : List (TripleRow (Fin 2)) :=
  tripleRowsG (bentSys h ℓ0 ℓ b w γ) (D.fd.G3 (bentSys h ℓ0 ℓ b w γ)) M (bTD h ℓ0 ℓ b w γ) Lt

/-- The pair rows of a slice with the counts of `L` on the row `(0, 1)`. -/
noncomputable def prowsC (D : FormDataM (Fin 2)) (M : MoveData (Fin 2)) (Lp : Fin 2 × Fin 2 → ℝ)
    (L : List CountSpec) : List (PairRow (Fin 2)) :=
  addCountsP 0 1 (fun J => 2 * J) (((bentSys h ℓ0 ℓ b w γ).pairTuples 0 1).card : ℝ)
    (prows h ℓ0 ℓ b w γ D M Lp) L

/-- The certificate of a slice: G3b's `Υ` plus the counts of `L`. -/
noncomputable def upsC (D : FormDataM (Fin 2)) (L : List CountSpec) :
    (Fin 26 → E4) → (Fin 26 → ℝ) → ℝ :=
  fun x u => D.ups (bentSys h ℓ0 ℓ b w γ) x u + countsSum (bentSys h ℓ0 ℓ b w γ) 0 1 L x u

theorem prows_D {D : FormDataM (Fin 2)} {M : MoveData (Fin 2)} {Lp : Fin 2 × Fin 2 → ℝ} :
    ∀ ρ ∈ prows h ℓ0 ℓ b w γ D M Lp, ρ.D = bentPairD h ℓ0 ℓ b w γ ρ.r ρ.s := by
  intro ρ hρ
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hρ
  rfl

theorem trows_D {D : FormDataM (Fin 2)} {M : MoveData (Fin 2)} {Lt : Fin 2 × Fin 2 × Fin 2 → ℝ} :
    ∀ ρ ∈ trows h ℓ0 ℓ b w γ D M Lt, ρ.D = bentTripleD h ℓ0 ℓ b w γ ρ.r ρ.s ρ.t := by
  intro ρ hρ
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hρ
  rfl

/-- **`Parts2` of a slice on its own sets** (`parts2_ofM` with `bentPairD`, `bentTripleD`). -/
theorem parts2_bent (D : FormDataM (Fin 2)) (M : MoveData (Fin 2))
    (Lp : Fin 2 × Fin 2 → ℝ) (Lt : Fin 2 × Fin 2 × Fin 2 → ℝ) (c : ℝ)
    (hpos : ∀ r, 0 < h r)
    (hQ : ∀ k < D.fd.K, (D.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < D.fd.nr α r → (D.fd.Fm α r k).PosSemidef)
    (hD : ∀ δ, D.mode = .disc δ →
      CapsS3 (bentSys h ℓ0 ℓ b w γ) ∧
        ∀ k < D.fd.K, (bentSys h ℓ0 ℓ b w γ).DiscountOK (k + 1) fun r => (δ (k + 1) r : ℝ))
    (hM : ∀ m ∈ D.moms, ∀ u ∈ (bentSys h ℓ0 ℓ b w γ).U, 0 ≤ m.eval (bentSys h ℓ0 ℓ b w γ) u)
    (hP : ∀ p ∈ M.ps, ((bentSys h ℓ0 ℓ b w γ).pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, ((bentSys h ℓ0 ℓ b w γ).tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (cls26 i) (cls26 j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (cls26 i) (cls26 j) (cls26 l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, MarkedBridge.ncl cls26 q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = D.c0 + ∑ q, MarkedBridge.ncl cls26 q * D.G1M (bentSys h ℓ0 ℓ b w γ) q 0)
    (hS1 : ∀ q, MarkedBridge.ncl cls26 q ≠ 0 →
      (shC M q - mgC M q) / MarkedBridge.ncl cls26 q =
        D.G1M (bentSys h ℓ0 ℓ b w γ) q 1 - D.G1M (bentSys h ℓ0 ℓ b w γ) q 0 + M.lam) :
    Parts2 (bentSys h ℓ0 ℓ b w γ) (D.ups (bentSys h ℓ0 ℓ b w γ)) c (prows h ℓ0 ℓ b w γ D M Lp)
      (trows h ℓ0 ℓ b w γ D M Lt) := by
  obtain ⟨ts, hts, hsum⟩ := D.isCertificateF (bentSys h ℓ0 ℓ b w γ) hpos hQ hF hD hM
  exact ⟨⟨ts, fun t ht => .base (hts t ht), hsum⟩,
    rowIdentity_of_decomp _ (D.decomp _ hpos) (D.affine1_G1M _) M _ Lp _ Lt c hP hT hWP hWT
      hside hW hc hS1,
    domainsContain_bentD h ℓ0 ℓ b w γ _ _ (prows_D h ℓ0 ℓ b w γ) (trows_D h ℓ0 ℓ b w γ)⟩

theorem prows_one (D : FormDataM (Fin 2)) (M : MoveData (Fin 2)) (Lp : Fin 2 × Fin 2 → ℝ)
    (hone : (M.ps.map fun p => if p.1 = 0 ∧ p.2 = 1 then (1 : ℝ) else 0).sum = 1) :
    ((prows h ℓ0 ℓ b w γ D M Lp).map
      fun ρ => if ρ.r = 0 ∧ ρ.s = 1 then (1 : ℝ) else 0).sum = 1 := by
  unfold prows pairRowsG
  rw [List.map_map]
  exact hone

/-- **The counts of `L` on the row `(0, 1)` keep `Parts2`** (`counts_steps`, `K = 2 J̄`). -/
theorem parts2_bent_counts {D : FormDataM (Fin 2)} {M : MoveData (Fin 2)}
    {Lp : Fin 2 × Fin 2 → ℝ} {Lt : Fin 2 × Fin 2 × Fin 2 → ℝ} {c : ℝ}
    (H : Parts2 (bentSys h ℓ0 ℓ b w γ) (D.ups (bentSys h ℓ0 ℓ b w γ)) c
      (prows h ℓ0 ℓ b w γ D M Lp) (trows h ℓ0 ℓ b w γ D M Lt))
    (hone : (M.ps.map fun p => if p.1 = 0 ∧ p.2 = 1 then (1 : ℝ) else 0).sum = 1)
    (L : List CountSpec)
    (hL : ∀ k ∈ L, ∀ j, cls26 j = 1 →
      IsTermF2 (bentSys h ℓ0 ℓ b w γ) ((bentSys h ℓ0 ℓ b w γ).Count j 0 k.Jbar k.J k.c)) :
    Parts2 (bentSys h ℓ0 ℓ b w γ) (upsC h ℓ0 ℓ b w γ D L) c (prowsC h ℓ0 ℓ b w γ D M Lp L)
      (trows h ℓ0 ℓ b w γ D M Lt) :=
  counts_steps (bentSys h ℓ0 ℓ b w γ) (by decide : (0 : Fin 2) ≠ 1) (fun J => 2 * J)
    (fun J => hK_bent J) L hL H (prows_one h ℓ0 ℓ b w γ D M Lp hone)

end

/-! ### The bounds of the rows -/

theorem addCountsP_L {C : Type} [Fintype C] [DecidableEq C] (s p : C) (Kf : ℝ → ℝ) (N : ℝ) :
    ∀ (L : List CountSpec) (P : List (PairRow C)),
      ((addCountsP s p Kf N P L).map fun ρ => ρ.L) = P.map fun ρ => ρ.L
  | [], P => rfl
  | k :: L, P => by
    simp only [addCountsP]
    rw [addCountsP_L s p Kf N L, addCountA_L]

section

variable {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {b w γ : Fin 2 → Fin 2 → ℝ}

/-- **`RowsBounded` for a slice**: each pair row of a type other than `(0, 1)` at most `L_p` on
`bentPairD`, the row `(0, 1)` with the counts (`countsRow L`) at most `L_01` there, and each
triple row at most `L_t` on `bentTripleD`. -/
theorem rowsBounded_bent_counts (D : FormDataM (Fin 2)) (M : MoveData (Fin 2))
    (Lp : Fin 2 × Fin 2 → ℝ) (Lt : Fin 2 × Fin 2 × Fin 2 → ℝ) (L : List CountSpec)
    (hPB : ∀ p ∈ M.ps, p ≠ (0, 1) → ∀ d ∈ bentPairD h ℓ0 ℓ b w γ p.1 p.2,
      mainP (bentSys h ℓ0 ℓ b w γ) (D.G2M (bentSys h ℓ0 ℓ b w γ)) p.1 p.2 d.1 d.2.1 d.2.2
        + M.movP p d.1 d.2.1 d.2.2 ≤ Lp p)
    (hP01 : (0, 1) ∈ M.ps → ∀ d ∈ bentPairD h ℓ0 ℓ b w γ 0 1,
      countsRow L (fun y a b' => mainP (bentSys h ℓ0 ℓ b w γ) (D.G2M (bentSys h ℓ0 ℓ b w γ)) 0 1
        y a b' + M.movP (0, 1) y a b') d.1 d.2.1 d.2.2 ≤ Lp (0, 1))
    (hTB : ∀ t ∈ M.ts, ∀ d ∈ bentTripleD h ℓ0 ℓ b w γ t.1 t.2.1 t.2.2,
      mainT (bentSys h ℓ0 ℓ b w γ) (D.fd.G3 (bentSys h ℓ0 ℓ b w γ)) t.1 t.2.1 t.2.2
          d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2
        + M.movT (bentSys h ℓ0 ℓ b w γ) t d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2 ≤ Lt t) :
    RowsBounded (prowsC h ℓ0 ℓ b w γ D M Lp L) (trows h ℓ0 ℓ b w γ D M Lt) := by
  refine ⟨fun ρ hρ d hd => ?_, fun ρ hρ d hd => ?_⟩
  · unfold prowsC at hρ
    rw [card_pairs01] at hρ
    obtain ⟨ρ0, h0, hA, hB⟩ := mem_addCountsP 0 1 L _ ρ hρ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h0
    by_cases ht : p.1 = 0 ∧ p.2 = 1
    · have e := hA ht
      have hp01 : p = (0, 1) := Prod.ext ht.1 ht.2
      subst e
      subst hp01
      exact hP01 hp d hd
    · have e := hB ht
      subst e
      exact hPB p hp (fun e => ht ⟨by rw [e], by rw [e]⟩) d hd
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hρ
    exact hTB t ht d hd

theorem boundNegative_bent_counts (D : FormDataM (Fin 2)) (M : MoveData (Fin 2))
    (Lp : Fin 2 × Fin 2 → ℝ) (Lt : Fin 2 × Fin 2 × Fin 2 → ℝ) (L : List CountSpec) (c : ℝ)
    (hN : c + (M.ps.map Lp).sum + (M.ts.map Lt).sum < 0) :
    BoundNegative c (prowsC h ℓ0 ℓ b w γ D M Lp L) (trows h ℓ0 ℓ b w γ D M Lt) := by
  unfold BoundNegative prowsC
  rw [addCountsP_L]
  unfold prows trows pairRowsG tripleRowsG
  simp only [List.map_map]
  exact hN

end

/-- **A slice of Table 4 as `BentCertF2`.** Lemma E.2's hypotheses on `(a, v, d, ū, b, w, γ)`, the
mean-mode certificate `D` with moved terms `M` (G3b), the counts `L` on the row `(0, 1)` (G3e),
the row bounds on the slice's sets and `C + Σ L < 0`. -/
theorem bentCertF2_of_slice (a v d : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (h : Fin 2 → ℝ)
    (b w γ : Fin 2 → Fin 2 → ℝ)
    (hB : BentHyp a v d h b w γ) (hmin : ∀ r, min 1 ((v r - a r) / d r) ≤ h r) (hl : ℓ ≤ h 1)
    (hsum : 1 ≤ 24 * h 0 + 2 * h 1)
    (D : FormDataM (Fin 2)) (M : MoveData (Fin 2))
    (Lp : Fin 2 × Fin 2 → ℝ) (Lt : Fin 2 × Fin 2 × Fin 2 → ℝ) (c : ℝ) (L : List CountSpec)
    (hpos : ∀ r, 0 < h r)
    (hQ : ∀ k < D.fd.K, (D.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < D.fd.nr α r → (D.fd.Fm α r k).PosSemidef)
    (hD : ∀ δ, D.mode = .disc δ →
      CapsS3 (bentSys h ℓ0 ℓ b w γ) ∧
        ∀ k < D.fd.K, (bentSys h ℓ0 ℓ b w γ).DiscountOK (k + 1) fun r => (δ (k + 1) r : ℝ))
    (hM : ∀ m ∈ D.moms, ∀ u ∈ (bentSys h ℓ0 ℓ b w γ).U, 0 ≤ m.eval (bentSys h ℓ0 ℓ b w γ) u)
    (hP : ∀ p ∈ M.ps, ((bentSys h ℓ0 ℓ b w γ).pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, ((bentSys h ℓ0 ℓ b w γ).tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (cls26 i) (cls26 j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (cls26 i) (cls26 j) (cls26 l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, MarkedBridge.ncl cls26 q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = D.c0 + ∑ q, MarkedBridge.ncl cls26 q * D.G1M (bentSys h ℓ0 ℓ b w γ) q 0)
    (hS1 : ∀ q, MarkedBridge.ncl cls26 q ≠ 0 →
      (shC M q - mgC M q) / MarkedBridge.ncl cls26 q =
        D.G1M (bentSys h ℓ0 ℓ b w γ) q 1 - D.G1M (bentSys h ℓ0 ℓ b w γ) q 0 + M.lam)
    (hone : (M.ps.map fun p => if p.1 = 0 ∧ p.2 = 1 then (1 : ℝ) else 0).sum = 1)
    (hL : ∀ k ∈ L, ∀ j, cls26 j = 1 →
      IsTermF2 (bentSys h ℓ0 ℓ b w γ) ((bentSys h ℓ0 ℓ b w γ).Count j 0 k.Jbar k.J k.c))
    (hPB : ∀ p ∈ M.ps, p ≠ (0, 1) → ∀ d ∈ bentPairD h ℓ0 ℓ b w γ p.1 p.2,
      mainP (bentSys h ℓ0 ℓ b w γ) (D.G2M (bentSys h ℓ0 ℓ b w γ)) p.1 p.2 d.1 d.2.1 d.2.2
        + M.movP p d.1 d.2.1 d.2.2 ≤ Lp p)
    (hP01 : (0, 1) ∈ M.ps → ∀ d ∈ bentPairD h ℓ0 ℓ b w γ 0 1,
      countsRow L (fun y a b' => mainP (bentSys h ℓ0 ℓ b w γ) (D.G2M (bentSys h ℓ0 ℓ b w γ)) 0 1
        y a b' + M.movP (0, 1) y a b') d.1 d.2.1 d.2.2 ≤ Lp (0, 1))
    (hTB : ∀ t ∈ M.ts, ∀ d ∈ bentTripleD h ℓ0 ℓ b w γ t.1 t.2.1 t.2.2,
      mainT (bentSys h ℓ0 ℓ b w γ) (D.fd.G3 (bentSys h ℓ0 ℓ b w γ)) t.1 t.2.1 t.2.2
          d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2
        + M.movT (bentSys h ℓ0 ℓ b w γ) t d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2 ≤ Lt t)
    (hN : c + (M.ps.map Lp).sum + (M.ts.map Lt).sum < 0) :
    BentCertF2 a v d ℓ0 ℓ :=
  ⟨b, w, γ, h, hB, hmin, hl, hsum, upsC h ℓ0 ℓ b w γ D L, c, prowsC h ℓ0 ℓ b w γ D M Lp L,
    trows h ℓ0 ℓ b w γ D M Lt,
    Parts2.toData2
      (parts2_bent_counts h ℓ0 ℓ b w γ
        (parts2_bent h ℓ0 ℓ b w γ D M Lp Lt c hpos hQ hF hD hM hP hT hWP hWT hside hW hc hS1)
        hone L hL)
      (rowsBounded_bent_counts D M Lp Lt L hPB hP01 hTB)
      (boundNegative_bent_counts D M Lp Lt L c hN)⟩

/-! ### The types of the slices

Every slice file has the pair types `(0,0), (0,1), (1,1)` and the triple types `(0,0,0), (0,0,1),
(0,1,1)` (T2d's `psM2`, `tsM2`); with the classes `cls26` (24 inner, 2 outer points) they meet the
type conditions of `rowIdentity_of_decomp`. -/

theorem ncl_26 (q : Fin 2) : MarkedBridge.ncl cls26 q = if q = 0 then 24 else 2 := by
  rw [T2d.ncl_cls2 (by norm_num)]; norm_num

theorem edge_26 : ∀ p ∈ T2d.psM2, ∀ q, MarkedBridge.ncl cls26 q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨
    wE T2d.tsM2 p q = 1 := by
  intro p hp q
  simp only [T2d.psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [ncl_26]
  rcases hp with rfl | rfl | rfl <;> fin_cases q <;>
    simp [-Finset.sum_boole, wE, T2d.tsM2, sideT, thirdT, cntS, ind, Fin.sum_univ_three] <;> norm_num

/-- **The type conditions of the slices** (as `T2d.layout_m2`, for 26 points). -/
theorem layout26 (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) :
    (∀ p ∈ T2d.psM2, ((bentSys h ℓ0 ℓ b w γ).pairTuples p.1 p.2).Nonempty) ∧
    (∀ t ∈ T2d.tsM2, ((bentSys h ℓ0 ℓ b w γ).tripleTuples t.1 t.2.1 t.2.2).Nonempty) ∧
    (∀ i j, i ≠ j → wP T2d.psM2 (cls26 i) (cls26 j) = 1) ∧
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT T2d.tsM2 (cls26 i) (cls26 j) (cls26 l) = 1) ∧
    (∀ t ∈ T2d.tsM2, ∀ e, (T2d.psM2.map fun p => ind (sideT t e = p)).sum = 1) ∧
    (∀ p ∈ T2d.psM2, ∀ q, MarkedBridge.ncl cls26 q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨
      wE T2d.tsM2 p q = 1) ∧
    (T2d.psM2.map fun p => if p.1 = 0 ∧ p.2 = 1 then (1 : ℝ) else 0).sum = 1 := by
  have three : ∀ i j l : Fin 26, i ≠ j → i ≠ l → j ≠ l →
      ¬ (cls26 i = 1 ∧ cls26 j = 1 ∧ cls26 l = 1) := fun i j l h1 h2 h3 h => by
    simp only [cls26, cls2] at h
    split_ifs at h with hi hj hl <;> first | exact absurd h (by decide) | omega
  refine ⟨?_, ?_, fun i j _ => T2d.wP_m2 _ _,
    fun i j l h1 h2 h3 => T2d.wT_m2 _ _ _ (three i j l h1 h2 h3), T2d.side_m2, edge_26,
    by simp [T2d.psM2]⟩
  · intro p hp
    simp only [T2d.psM2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨(0, 1), by simp [System.pairTuples, bentSys, cls2]⟩
    · exact ⟨(0, 24), by simp [System.pairTuples, bentSys, cls2]⟩
    · exact ⟨(24, 25), by simp [System.pairTuples, bentSys, cls2]⟩
  · intro t ht
    simp only [T2d.tsM2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨(0, 1, 2), by simp [System.tripleTuples, bentSys, cls2]⟩
    · exact ⟨(0, 1, 24), by simp [System.tripleTuples, bentSys, cls2]⟩
    · exact ⟨(0, 24, 25), by simp [System.tripleTuples, bentSys, cls2]⟩

end D4Packing.CasePairs.T2f.Asm
