/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CountRow
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.TabScalars

@[expose] public section

set_option autoImplicit false

/-!
# A file's certificate from its parts

`markedData_tab`: `MarkedData` for the certificate a `FileTab` gives (forms `T.fd`, moves `T.md`,
constant `cC`, bounds `upP`, `upT` in the order of `T.ps`, `T.ts`, caps `capA b w`), from

* the system: `MarksOK`, `ū = ubar`, class sizes `T.n`, `0 ≤ ū`, no forms of state `1` where
  `ū = 0`, and caps `β ≤ capA b w`;
* the layout conditions of `markedData_of0` (`T2d/Layout.lean`);
* the PSD conditions (`T2d/Psd`), the scalar check `scalarsOK` (`T2d/Scalars.lean`);
* the bound of every pair row and every triple row on its domain (`PairBound`, `TripleBound`).

`markedData_tab_count`: the same with a count (Lemma C.4 (b)) on the pair row of type `(s, r_*)`.
-/

namespace D4Packing.CasePairs.Ordinary.FileTab

open D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge

variable {c : ℕ} (T : FileTab c)

/-- **A file's `MarkedData` from its parts.** -/
theorem markedData_tab {ι : Type} [Fintype ι] (S : System (Fin c) ι) (ubar : Fin c → ℚ)
    (cC : ℚ) (upP upT : List ℤ) (b w : Fin c → Fin c → ℝ)
    (hS : S.MarksOK) (hh : ∀ r, S.h r = ubar r) (hn : ∀ q, ncl S.cls q = (T.n.getD q 0 : ℝ))
    (hnn : ∀ r, 0 ≤ S.h r) (hnr : ∀ r, ¬ 0 < S.h r → T.fd.nr 1 r = 0)
    (hβ : ∀ r s a b', 0 ≤ a → a ≤ S.h r → 0 ≤ b' → b' ≤ S.h s → S.β r s a b' ≤ capA b w r s a b')
    (hQ : ∀ k < T.fd.K, (T.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < T.fd.nr α r → (T.fd.Fm α r k).PosSemidef)
    (hP : ∀ p ∈ T.md.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ T.md.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP T.md.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT T.md.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ T.md.ts, ∀ e, (T.md.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ T.md.ps, ∀ q,
      ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE T.md.ts p q = 1)
    (hsc : T.scalarsOK ubar cC upP upT = true)
    (hPB : ∀ p ∈ T.md.ps, Charts.PairBound (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2)
      (w p.2 p.1) (boundOf T.ps upP p) (rowP S T.fd T.md p))
    (hTB : ∀ t ∈ T.md.ts, Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1)
      (b t.1 t.2.2) (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1)
      (w t.2.1 t.2.2) (w t.2.2 t.2.1) (boundOf T.ts upT t) (rowT S T.fd T.md t)) :
    MarkedData S (T.fd.ups S) cC (pairRows S T.fd T.md (pairD S.h (capA b w)) (boundOf T.ps upP))
      (tripleRows S T.fd T.md (tripleD S.h (capA b w)) (boundOf T.ts upT)) := by
  obtain ⟨hc, hS1, hN⟩ := T.scalars_of S ubar cC upP upT hsc hh hn
  exact markedData_of0 S hS T.fd T.md (capA b w) _ _ cC hnn hnr hQ hF hβ hP hT hWP hWT hside hW
    hc hS1 (rowsBounded_bound S T.fd T.md b w _ _ hPB hTB) hN

/-- **A file's `MarkedData` with a count** (Lemma C.4 (b), constant coefficient `c₀ ≥ 0`, pole
alone in its class): as `markedData_tab`, the pair row of type `(s, r_*)` bounded by its `L` up to
the cosine `q` and by `L + c₀ N` on its whole domain, and `C + c₀ m + Σ L < 0`. -/
theorem markedData_tab_count {ι : Type} [Fintype ι] (S : System (Fin c) ι) (ubar : Fin c → ℚ)
    (cC : ℚ) (upP upT : List ℤ) (b w : Fin c → Fin c → ℝ)
    (hS : S.MarksOK) (hh : ∀ r, S.h r = ubar r) (hn : ∀ q, ncl S.cls q = (T.n.getD q 0 : ℝ))
    (hnn : ∀ r, 0 ≤ S.h r) (hnr : ∀ r, ¬ 0 < S.h r → T.fd.nr 1 r = 0)
    (hβ : ∀ r s a b', 0 ≤ a → a ≤ S.h r → 0 ≤ b' → b' ≤ S.h s → S.β r s a b' ≤ capA b w r s a b')
    (hQ : ∀ k < T.fd.K, (T.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < T.fd.nr α r → (T.fd.Fm α r k).PosSemidef)
    (hP : ∀ p ∈ T.md.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ T.md.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP T.md.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT T.md.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ T.md.ts, ∀ e, (T.md.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ T.md.ps, ∀ q,
      ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE T.md.ts p q = 1)
    (hsc : T.scalarsOK ubar cC upP upT = true)
    (pole : ι) (s : Fin c) (α0 : ℝ) (hPC : PoleCountOK S pole s α0) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (q : ℝ) (m : ℕ) (hct : D4Packing.Radial.CountTest q m α0)
    (huniq : ∀ j, S.cls j = S.cls pole → j = pole)
    (hone : (T.md.ps.map fun p => if p.1 = s ∧ p.2 = S.cls pole then (1 : ℝ) else 0).sum = 1)
    (hPB : ∀ p ∈ T.md.ps, p ≠ (s, S.cls pole) → Charts.PairBound (S.h p.1) (S.h p.2) (b p.1 p.2)
      (w p.1 p.2) (w p.2 p.1) (boundOf T.ps upP p) (rowP S T.fd T.md p))
    (hPq : Charts.PairBound (S.h s) (S.h (S.cls pole)) q 0 0 (boundOf T.ps upP (s, S.cls pole))
      (rowP S T.fd T.md (s, S.cls pole)))
    (hPk : Charts.PairBound (S.h s) (S.h (S.cls pole)) (b s (S.cls pole)) (w s (S.cls pole))
      (w (S.cls pole) s)
      (boundOf T.ps upP (s, S.cls pole) + c0 * ((S.pairTuples s (S.cls pole)).card : ℝ))
      (rowP S T.fd T.md (s, S.cls pole)))
    (hTB : ∀ t ∈ T.md.ts, Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1)
      (b t.1 t.2.2) (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1)
      (w t.2.1 t.2.2) (w t.2.2 t.2.1) (boundOf T.ts upT t) (rowT S T.fd T.md t))
    (hNc : (cC : ℝ) + c0 * m + (T.md.ps.map (boundOf T.ps upP)).sum +
      (T.md.ts.map (boundOf T.ts upT)).sum < 0) :
    MarkedData S (fun x u => T.fd.ups S x u + S.Count pole s m (Jb q) (fun _ => c0) x u)
      (cC + c0 * m)
      (addCount (pairRows S T.fd T.md (pairD S.h (capA b w)) (boundOf T.ps upP)) s (S.cls pole)
        (c0 * ((S.pairTuples s (S.cls pole)).card : ℝ)) (Jb q))
      (tripleRows S T.fd T.md (tripleD S.h (capA b w)) (boundOf T.ts upT)) := by
  obtain ⟨hc, hS1, -⟩ := T.scalars_of S ubar cC upP upT hsc hh hn
  refine markedData_count S (T.fd.ups S) cC _ _ (T.fd.isCertificateF0 S hnr hQ hF)
    (rowIdentity_of0 S T.fd T.md _ (boundOf T.ps upP) _ (boundOf T.ts upT) cC hnn hP hT hWP hWT
      hside hW hc hS1)
    (domainsContain_of S hS T.fd T.md (capA b w) _ _ hβ) pole s α0 hPC c0 hc0 q m hct huniq ?_
    (rowsBounded_count S T.fd T.md b w _ _ s (S.cls pole) _ q hPB hPq hPk hTB) ?_
  · unfold pairRows
    rw [List.map_map]
    refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans hone
    by_cases h : p.1 = s ∧ p.2 = S.cls pole <;> simp [h]
  · unfold pairRows tripleRows
    simpa only [List.map_map, Function.comp_def] using hNc

end D4Packing.CasePairs.Ordinary.FileTab
