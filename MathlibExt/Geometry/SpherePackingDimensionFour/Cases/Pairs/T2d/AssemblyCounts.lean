/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CountRows

@[expose] public section

set_option autoImplicit false

/-!
# A file's certificate with several counts on its pole pair row

`rowsBounded_counts`: `RowsBounded` when the pair row of type `(s, p)` less `k J(x, a)` is bounded
on its domain and every other row is bounded on its domain (any `J`).

`FileTab.markedData_tab_counts`: as `FileTab.markedData_tab_count` (`T2d/Assembly.lean`), with a
list `ks` of counts with constant coefficients (each a term of `IsTermF`, e.g. Lemma C.4 (b) or
C.5 (b)) in place of the one count of Lemma C.4 (b): the pair row of type `(s, r_*)` less
`N Σ_l c_l J_l(x, a)` bounded by its `L` on its whole domain, and `C + Σ_l c_l J̄_l + Σ L < 0`.
-/

namespace D4Packing.MarkedBridge

open D4Packing.Marked D4Packing.MarkedExplicit

variable {C ι : Type} [Fintype ι]

/-- **`RowsBounded` with a row of type `(s, p)` less `k J(x, a)`**, bounded on its domain. -/
theorem rowsBounded_counts (S : System C ι) (fd : FormData C) (M : MoveData C)
    (b w : C → C → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ)
    (s p : C) (k : ℝ) (J : ℝ → ℝ → ℝ)
    (hP : ∀ p' ∈ M.ps, p' ≠ (s, p) → Charts.PairBound (S.h p'.1) (S.h p'.2) (b p'.1 p'.2)
      (w p'.1 p'.2) (w p'.2 p'.1) (Lp p') (rowP S fd M p'))
    (hPc : Charts.PairBound (S.h s) (S.h p) (b s p) (w s p) (w p s) (Lp (s, p))
      (fun y a b' => rowP S fd M (s, p) y a b' - k * J y a))
    (hT : ∀ t ∈ M.ts, Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1)
      (b t.1 t.2.2) (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1)
      (w t.2.1 t.2.2) (w t.2.2 t.2.1) (Lt t) (rowT S fd M t)) :
    RowsBounded (addCount (pairRows S fd M (pairD S.h (capA b w)) Lp) s p k J)
      (tripleRows S fd M (tripleD S.h (capA b w)) Lt) := by
  constructor
  · intro ρ hρ d hd
    obtain ⟨ρ0, hρ0, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hρ0
    by_cases hm : p'.1 = s ∧ p'.2 = p
    · have e : p' = (s, p) := Prod.ext hm.1 hm.2
      subst e
      simp only [and_self, ↓reduceIte, countRow] at hd ⊢
      obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab, hy0, hy1⟩ := hd
      have := hPc _ _ _ ha0 ha1 hb0 hb1 hab hy0 hy1
      simpa only [rowP] using this
    · simp only [hm, ↓reduceIte] at hd ⊢
      have hne : p' ≠ (s, p) := fun e => hm (by rw [e]; exact ⟨rfl, rfl⟩)
      obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab, hy0, hy1⟩ := hd
      exact hP p' hp' hne _ _ _ ha0 ha1 hb0 hb1 hab hy0 hy1
  · intro ρ hρ d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ⟨hd0, hd1⟩, hs, ⟨hX0, hX1⟩, ⟨hY0, hY1⟩, ⟨hZ0, hZ1⟩, hg⟩ := hd
    exact hT t ht _ _ _ _ _ _ ha0 ha1 hb0 hb1 hd0 hd1 hs hX0 hX1 hY0 hY1 hZ0 hZ1 hg

end D4Packing.MarkedBridge

namespace D4Packing.CasePairs.Ordinary.FileTab

open D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge

variable {c : ℕ} (T : FileTab c)

/-- **A file's `MarkedData` with several counts** on the pair row of type `(s, r_*)` (pole alone
in its class `r_* ≠ s`): the counts `ks` are terms of `IsTermF`; that row less
`N Σ_l c_l J_l(x, a)` (`N` its number of ordered pairs) is bounded by its `L` on its domain; every
other row is bounded on its domain; and `C + Σ_l c_l J̄_l + Σ L < 0`. -/
theorem markedData_tab_counts {ι : Type} [Fintype ι] (S : System (Fin c) ι) (ubar : Fin c → ℚ)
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
    (pole : ι) (s : Fin c) (hne : S.cls pole ≠ s) (ks : List CountSpec)
    (hks : ∀ κ ∈ ks, IsTermF S (S.Count pole s κ.Jbar κ.J (fun _ => κ.c0)))
    (huniq : ∀ j, S.cls j = S.cls pole → j = pole)
    (hone : (T.md.ps.map fun p => if p.1 = s ∧ p.2 = S.cls pole then (1 : ℝ) else 0).sum = 1)
    (hPB : ∀ p ∈ T.md.ps, p ≠ (s, S.cls pole) → Charts.PairBound (S.h p.1) (S.h p.2) (b p.1 p.2)
      (w p.1 p.2) (w p.2 p.1) (boundOf T.ps upP p) (rowP S T.fd T.md p))
    (hPc : Charts.PairBound (S.h s) (S.h (S.cls pole)) (b s (S.cls pole)) (w s (S.cls pole))
      (w (S.cls pole) s) (boundOf T.ps upP (s, S.cls pole))
      (fun y a b' => rowP S T.fd T.md (s, S.cls pole) y a b' -
        ((S.pairTuples s (S.cls pole)).card : ℝ) * cSum ks y a))
    (hTB : ∀ t ∈ T.md.ts, Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1)
      (b t.1 t.2.2) (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1)
      (w t.2.1 t.2.2) (w t.2.2 t.2.1) (boundOf T.ts upT t) (rowT S T.fd T.md t))
    (hNc : (cC : ℝ) + (ks.map fun κ => κ.c0 * κ.Jbar).sum + (T.md.ps.map (boundOf T.ps upP)).sum +
      (T.md.ts.map (boundOf T.ts upT)).sum < 0) :
    MarkedData S (fun x u => T.fd.ups S x u + countsTerm S pole s ks x u)
      (cC + (ks.map fun κ => κ.c0 * κ.Jbar).sum)
      (addCount (pairRows S T.fd T.md (pairD S.h (capA b w)) (boundOf T.ps upP)) s (S.cls pole)
        ((S.pairTuples s (S.cls pole)).card : ℝ) (cSum ks))
      (tripleRows S T.fd T.md (tripleD S.h (capA b w)) (boundOf T.ts upT)) := by
  obtain ⟨hc, hS1, -⟩ := T.scalars_of S ubar cC upP upT hsc hh hn
  refine markedData_counts S (T.fd.ups S) cC _ _ (T.fd.isCertificateF0 S hnr hQ hF)
    (rowIdentity_of0 S T.fd T.md _ (boundOf T.ps upP) _ (boundOf T.ts upT) cC hnn hP hT hWP hWT
      hside hW hc hS1)
    (domainsContain_of S hS T.fd T.md (capA b w) _ _ hβ) pole s hne ks hks huniq ?_
    (rowsBounded_counts S T.fd T.md b w _ _ s (S.cls pole) _ (cSum ks) hPB hPc hTB) ?_
  · unfold pairRows
    rw [List.map_map]
    refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans hone
    by_cases h : p.1 = s ∧ p.2 = S.cls pole <;> simp [h]
  · unfold pairRows tripleRows
    simpa only [List.map_map, Function.comp_def] using hNc

end D4Packing.CasePairs.Ordinary.FileTab
