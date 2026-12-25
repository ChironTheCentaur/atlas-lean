/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVSum

/-!
# The ladder assembly with pair rows bounded on `a + b ≤ 1`

`markedData_ladder` (`Assembly.lean`) takes the pair rows as box charts `PairChartsUVK`. Two pair rows of the cut
file `N23/m3` exceed their bounds at the corner of the mark box where `a + b > 1`, outside the statement's
domain. `markedData_ladderS` takes the pair rows as `PairBoundS`, their bounds on the marks with `a + b ≤ 1`
(`MarkedBound/Bridge/ChartsUVSum.lean`).

* `boundS_of_shift`: `PairBoundS` of an integer row gives `PairBoundS` of the Lean row, with its bound moved.
* `rowsBoundedM_ofBS`: `RowsBounded` on the caps `capK` from these pair bounds and `TripleBoundK`.
* `triplesK_withShare`: the triple rows do not read the shares, so `TriplesK` of a table is `TriplesK`
  of the table with other shares. (`Data/F23_3`, `Data/F23_4`, the tables the cut cells are stated on, have the
  shares of the base form; the shares of the full file differ on two pair rows.)
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ladder.LAsm

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.MarkedExplicit
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.FileTab
open D4Packing.CasePairs.Ladder.PairBind D4Packing.CasePairs.Ladder.LScal D4Packing.CasePairs.T2a
open D4Packing.MarkedBridge.Charts D4Packing.CasePairs.T2d
open scoped Classical

/-- `PairBoundS` of an integer row, moved by `L`, on a smaller box. -/
theorem boundS_of_shift (r : UVK.UVRow) (R : ℝ → ℝ → ℝ → ℝ) (L Lp h1 h2 c0 w1 w2 κ : ℝ)
    (he : ∀ y a b, R y a b = r.R y a b + L)
    (hC : PairBoundS ((r.H1 : ℝ) / r.E) ((r.H2 : ℝ) / r.E) ((r.C : ℝ) / r.E)
      ((r.W1 : ℝ) / r.E) ((r.W2 : ℝ) / r.E) ((r.K : ℝ) / (r.E : ℝ) ^ 2) ((r.Lz : ℝ) / r.q) r.R)
    (hH1 : h1 ≤ (r.H1 : ℝ) / r.E) (hH2 : h2 ≤ (r.H2 : ℝ) / r.E)
    (hc0 : (r.C : ℝ) / r.E = c0) (hw1 : (r.W1 : ℝ) / r.E = w1) (hw2 : (r.W2 : ℝ) / r.E = w2)
    (hκ : (r.K : ℝ) / (r.E : ℝ) ^ 2 = κ) (hL : (r.Lz : ℝ) / r.q + L = Lp) :
    PairBoundS h1 h2 c0 w1 w2 κ Lp R := by
  rw [hc0, hw1, hw2, hκ] at hC
  intro y a b ha0 ha1 hb0 hb1 hab hy0 hy1 hyk
  have := hC y a b ha0 (ha1.trans hH1) hb0 (hb1.trans hH2) hab hy0 hy1 hyk
  rw [he, ← hL]; linarith

/-- The box charts of an integer row as `PairBoundS`. -/
theorem boundS_of_charts {r : UVK.UVRow} {h1 h2 c0 w1 w2 κ L : ℝ}
    (hC : PairChartsUVK h1 h2 c0 w1 w2 κ L r.R) : PairBoundS h1 h2 c0 w1 w2 κ L r.R :=
  PairBoundS.of_chartsUVK _ _ _ _ (uvR_bil r) hC

/-- The triple rows do not read the shares. -/
theorem triplesK_withShare {T : FileTab 2} {ubar : Fin 2 → ℚ} {upT : List ℤ}
    {b w κ : Fin 2 → Fin 2 → ℚ} (sh : List ((Fin 2 × (Fin 2 × Fin 2)) × ℚ))
    (H : TripleK.TriplesK T ubar upT b w κ) :
    TripleK.TriplesK { T with share := sh } ubar upT b w κ := fun S hh hn t ht => H S hh hn t ht

/-- **`RowsBounded` on the caps `capK`**, the pair rows bounded on the marks with `a + b ≤ 1`. -/
theorem rowsBoundedM_ofBS {C ι : Type} [Fintype C] [Fintype ι] (S : System C ι) (D : FormDataM C)
    (M : MoveData C) (b w κ : C → C → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ)
    (hP : ∀ p ∈ M.ps, PairBoundS (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2) (w p.2 p.1)
      (κ p.1 p.2) (Lp p) (rowPM S D M p))
    (hT : ∀ t ∈ M.ts, TripleK.TripleBoundK (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1)
      (b t.1 t.2.2) (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1)
      (w t.2.1 t.2.2) (w t.2.2 t.2.1) (κ t.1 t.2.1) (κ t.1 t.2.2) (κ t.2.1 t.2.2) (Lt t)
      (rowT S D.fd M t)) :
    RowsBounded (pairRowsG S (D.G2M S) M (pairD S.h (capK b w κ)) Lp)
      (tripleRowsG S (D.fd.G3 S) M (tripleD S.h (capK b w κ)) Lt) := by
  constructor
  · intro ρ hρ d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab, hy0, hy1⟩ := hd
    exact hP p hp _ _ _ ha0 ha1 hb0 hb1 hab hy0 (hy1.trans (min_le_left _ _))
      (hy1.trans (min_le_right _ _))
  · intro ρ hρ d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨d0, d1⟩, hs, ⟨X0, X1⟩, ⟨Y0, Y1⟩, ⟨Z0, Z1⟩, hg⟩ := hd
    exact hT t ht _ _ _ _ _ _ a0 a1 b0 b1 d0 d1 hs X0 (X1.trans (min_le_left _ _)) Y0
      (Y1.trans (min_le_left _ _)) Z0 (Z1.trans (min_le_left _ _)) hg (X1.trans (min_le_right _ _))
      (Y1.trans (min_le_right _ _)) (Z1.trans (min_le_right _ _))

/-- **The marked certificate of a ladder file**, its pair rows bounded on the marks with `a + b ≤ 1`. -/
theorem markedData_ladderS {N m : ℕ} (hN : 3 ≤ N) (hm : 3 ≤ m) (T : FileTabM 2)
    (ubar : Fin 2 → ℚ) (upP upT : List ℤ) (b w κ : Fin 2 → Fin 2 → ℝ)
    (S : System (Fin 2) (Fin (N + m))) (hcl : S.cls = cls2 (n := N + m) N) (hS : S.MarksOK)
    (hh : ∀ r, S.h r = ubar r) (hpos : ∀ r, 0 < ubar r)
    (htn : T.tab.n = [N, m]) (hps : T.tab.ps = psM2) (hts : T.tab.ts = tsFull)
    (hQ : ∀ k < T.tab.fd.K, (T.tab.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < T.tab.fd.nr α r → (T.tab.fd.Fm α r k).PosSemidef)
    (hD : ∀ δ, T.fdm.mode = .disc δ →
      CapsS3 S ∧ ∀ k < T.tab.fd.K, S.DiscountOK (k + 1) fun r => (δ (k + 1) r : ℝ))
    (hmom : T.momsOK ubar = true)
    (hβ : ∀ r s a b', 0 ≤ a → a ≤ S.h r → 0 ≤ b' → b' ≤ S.h s → S.β r s a b' ≤ capK b w κ r s a b')
    (hsc : scalarsOKL T ubar upP upT = true)
    (hPC : ∀ p ∈ T.tab.md.ps, PairBoundS (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2)
      (w p.2 p.1) (κ p.1 p.2) (boundOf T.tab.ps upP p) (rowPM S T.fdm T.tab.md p))
    (hTC : ∀ t ∈ T.tab.md.ts, TripleK.TripleBoundK (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1)
      (b t.1 t.2.2) (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1)
      (w t.2.1 t.2.2) (w t.2.2 t.2.1) (κ t.1 t.2.1) (κ t.1 t.2.2) (κ t.2.1 t.2.2)
      (boundOf T.tab.ts upT t) (rowT S T.fdm.fd T.tab.md t)) :
    MarkedData S (T.fdm.ups S) (cC T ubar)
      (pairRowsG S (T.fdm.G2M S) T.tab.md (pairD S.h (capK b w κ)) (boundOf T.tab.ps upP))
      (tripleRowsG S (T.fdm.fd.G3 S) T.tab.md (tripleD S.h (capK b w κ))
        (boundOf T.tab.ts upT)) := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, hncl⟩ := layout_cls2_full hN hm S hcl
  have hn : ∀ q, ncl S.cls q = (T.tab.n.getD q 0 : ℝ) := fun q => by
    rw [hncl q, htn]; fin_cases q <;> simp
  have hmd_ps : T.tab.md.ps = psM2 := hps
  have hmd_ts : T.tab.md.ts = tsFull := hts
  obtain ⟨hc, hS1, hNg⟩ := scalarsL_of T S ubar hh hn upP upT hsc
  refine markedData_ofM S hS T.fdm T.tab.md (capK b w κ) _ _ (cC T ubar)
    (fun r => by rw [hh]; exact_mod_cast hpos r) hQ hF hD
    (T.moms_nonneg S hS ubar hh (fun r => by rw [hn r]) hmom) hβ
    (by rw [hmd_ps]; exact hP) (by rw [hmd_ts]; exact hTr) (by rw [hmd_ps]; exact hWP)
    (by rw [hmd_ts]; exact hWT) (by rw [hmd_ts, hmd_ps]; exact hside)
    (by rw [hmd_ps, hmd_ts]; exact hW) hc hS1
    (rowsBoundedM_ofBS S T.fdm T.tab.md b w κ _ _ hPC hTC) hNg

end D4Packing.CasePairs.Ladder.LAsm
