/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Layout
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Side
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleEx

/-!
# A base-form ladder file's `MarkedData` from its parts

The ladder files `N21/m5..m9` and `N22/m3, m4` have the base form (no ceilings, no moments), so their
certificates come from `FileTab.markedData_tab`, as those of `T2a/Certs.lean`:

* `Triples`: the named input, every triple row of the file bounded by its `L` on the statement's
  domain (`Charts.TripleBound`, marks with `a + b + d ≤ 1`), for every system with the file's mark
  bounds and class sizes;
* `triples_of_charts`: the same from the 63 charts of each triple row on the full box;
* `cCB`: the constant `C` of the file, read off `hc`;
* `markedData_base`: `MarkedData` of the 2-class system `cls2 N` on `N + m` points.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ladder.LBase

open D4Packing.MarkedBridge D4Packing.Marked D4Packing.MarkedExplicit
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a D4Packing.CasePairs.T2d

/-- The hypotheses "mark bounds `ubar`, class sizes `T.n`" on a system. -/
def Fits {ι : Type} [Fintype ι] (T : FileTab 2) (ubar : Fin 2 → ℚ) (S : System (Fin 2) ι) : Prop :=
  (∀ r, S.h r = ubar r) ∧ ∀ r, ncl S.cls r = (T.n.getD r 0 : ℝ)

/-- **Named input: the triple rows.** Every triple row of the file is at most its bound on the
domain of the statement (`a + b + d ≤ 1`, cosines up to `b + w u + w' u'`, Gram determinant
nonnegative), for every system with the file's mark bounds and class sizes. -/
def Triples (T : FileTab 2) (ubar : Fin 2 → ℚ) (upT : List ℤ) (b w : Fin 2 → Fin 2 → ℚ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), Fits T ubar S → ∀ t ∈ T.md.ts,
    Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1 : ℝ) (b t.1 t.2.2 : ℝ)
      (b t.2.1 t.2.2 : ℝ) (w t.1 t.2.1 : ℝ) (w t.2.1 t.1 : ℝ) (w t.1 t.2.2 : ℝ) (w t.2.2 t.1 : ℝ)
      (w t.2.1 t.2.2 : ℝ) (w t.2.2 t.2.1 : ℝ) (FileTab.boundOf T.ts upT t) (rowT S T.fd T.md t)

/-- `Triples` from the charts of every triple row on the full box `∏ [0, ū]`, in the form in which
the box-chart modules state them. -/
theorem triples_of_charts {T : FileTab 2} {ubar : Fin 2 → ℚ} {upT : List ℤ}
    {b w : Fin 2 → Fin 2 → ℚ}
    (H : ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), (∀ r, S.h r = (ubar r : ℝ)) →
      (∀ r, ncl S.cls r = (T.n.getD r 0 : ℝ)) → ∀ t ∈ T.md.ts,
      Charts.TripleCharts (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1 : ℝ) (b t.1 t.2.2 : ℝ)
        (b t.2.1 t.2.2 : ℝ) (w t.1 t.2.1 : ℝ) (w t.2.1 t.1 : ℝ) (w t.1 t.2.2 : ℝ)
        (w t.2.2 t.1 : ℝ) (w t.2.1 t.2.2 : ℝ) (w t.2.2 t.2.1 : ℝ)
        (((((T.ts.zip upT).lookup t).getD 0 : ℤ) : ℚ) : ℝ) (rowT S T.fd T.md t)) :
    Triples T ubar upT b w := fun S hS t ht => by
  obtain ⟨A, B0, B1, B2, hR⟩ := TripleEx.rowT_affT T S t
  have h := H S hS.1 hS.2 t ht
  rw [Rat.cast_intCast] at h
  exact Charts.tripleBound_of_charts A B0 B1 B2 hR h

/-- The constant `C` of a file, from the condition `C + λ = Σ_q n_q G1(q, 0)`. -/
def cCB (T : FileTab 2) (ubar : Fin 2 → ℚ) : ℚ :=
  ∑ q : Fin 2, (T.n.getD q 0 : ℚ) * T.G1q ubar q 0 - T.lam

/-- **A base-form ladder file's `MarkedData`.** -/
theorem markedData_base {N m : ℕ} (hN : 3 ≤ N) (hm : 3 ≤ m) (T : FileTab 2)
    (ubar : Fin 2 → ℚ) (upP upT : List ℤ) (b w : Fin 2 → Fin 2 → ℚ)
    (S : System (Fin 2) (Fin (N + m))) (hcl : S.cls = cls2 (n := N + m) N) (hS : S.MarksOK)
    (hh : ∀ r, S.h r = ubar r) (hpos : ∀ r, 0 < ubar r)
    (htn : T.n = [N, m]) (hps : T.ps = psM2) (hts : T.ts = tsFull)
    (hQ : ∀ k < T.fd.K, (T.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < T.fd.nr α r → (T.fd.Fm α r k).PosSemidef)
    (hβ : ∀ r s a b', 0 ≤ a → 0 ≤ b' →
      S.β r s a b' ≤ capA (fun r s => (b r s : ℝ)) (fun r s => (w r s : ℝ)) r s a b')
    (hsc : T.scalarsOK ubar (cCB T ubar) upP upT = true)
    (hPB : ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), Fits T ubar S → ∀ p ∈ T.md.ps,
      Charts.PairBound (S.h p.1) (S.h p.2) (b p.1 p.2 : ℝ) (w p.1 p.2 : ℝ) (w p.2 p.1 : ℝ)
        (FileTab.boundOf T.ps upP p) (rowP S T.fd T.md p))
    (hTB : Triples T ubar upT b w) :
    MarkedData S (T.fd.ups S) (cCB T ubar)
      (pairRows S T.fd T.md (pairD S.h (capA (fun r s => (b r s : ℝ)) fun r s => (w r s : ℝ)))
        (FileTab.boundOf T.ps upP))
      (tripleRows S T.fd T.md (tripleD S.h (capA (fun r s => (b r s : ℝ)) fun r s => (w r s : ℝ)))
        (FileTab.boundOf T.ts upT)) := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, hncl⟩ := layout_cls2_full hN hm S hcl
  have hn : ∀ q, ncl S.cls q = (T.n.getD q 0 : ℝ) := fun q => by
    rw [hncl q, htn]; fin_cases q <;> simp
  have hp : ∀ r, 0 < S.h r := fun r => by rw [hh]; exact_mod_cast hpos r
  have hmd_ps : T.md.ps = psM2 := hps
  have hmd_ts : T.md.ts = tsFull := hts
  exact T.markedData_tab S ubar (cCB T ubar) upP upT _ _ hS hh hn (fun r => (hp r).le)
    (fun r hr => absurd (hp r) hr) (fun r s a b' ha _ hb _ => hβ r s a b' ha hb) hQ hF
    (by rw [hmd_ps]; exact hP) (by rw [hmd_ts]; exact hTr) (by rw [hmd_ps]; exact hWP)
    (by rw [hmd_ts]; exact hWT) (by rw [hmd_ts, hmd_ps]; exact hside)
    (by rw [hmd_ps, hmd_ts]; exact hW) hsc (hPB S ⟨hh, hn⟩) (hTB S ⟨hh, hn⟩)

end D4Packing.CasePairs.Ladder.LBase
