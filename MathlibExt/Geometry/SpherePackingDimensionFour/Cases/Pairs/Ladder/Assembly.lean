/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Scalars
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.TripleK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Layout

/-!
# A ladder box file's `MarkedData` from its parts

`markedData_ladder`: `markedData_ofM` for a two-class `FileTabM` on the classes `cls2 N` of
`N + m` points (`3 ≤ N`, `3 ≤ m`), the pair types `(0,0), (0,1), (1,1)` and the four triple types
(`T2a.layout_cls2_full` gives the type conditions), with

* the caps `capK b w κ` (the linear cap cut by the cosine ceiling), `hβ` against them;
* the pair rows bounded by `PairChartsUVK` (`Ladder/Bind/F*.pairs`) and the triple rows by
  `TripleBoundK` under the cosine ceilings `κ` (`TripleK.rowsBoundedM_ofBK`), with the bounds `upP`,
  `upT`;
* `hc`, `hS1`, `hN` from one `LScal.scalarsOKL` (`Ladder/Bind/F*Scalars`), `hM` from `momsOK`;
* the positive semidefinite forms (`hQ`, `hF`) and the discount conditions (`hD`) as hypotheses.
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

/-- The moved terms of a `FileTab` are affine in the marks. -/
theorem flow_affP {c : ℕ} (T : FileTab c) (t : Fin c × Fin c × Fin c) (p : Fin c × Fin c) :
    AffP (T.md.flow t p) :=
  ⟨fun y => QPoly.ev (T.flowOf t p).1 y, fun y => QPoly.ev (T.flowOf t p).2.1 y,
    fun y => QPoly.ev (T.flowOf t p).2.2 y, fun y a b => by simp only [FileTab.md]; ring⟩

/-- **A ladder box file's `MarkedData`.** -/
theorem markedData_ladder {N m : ℕ} (hN : 3 ≤ N) (hm : 3 ≤ m) (T : FileTabM 2)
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
    (hPC : ∀ p ∈ T.tab.md.ps, PairChartsUVK (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2)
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
    (TripleK.rowsBoundedM_ofBK S T.fdm T.tab.md b w κ _ _ (flow_affP T.tab) hPC hTC) hNg

end D4Packing.CasePairs.Ladder.LAsm
