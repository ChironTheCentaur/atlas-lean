/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Layout
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Side

/-!
# The ordinary pairs: a file's `CertStdF n N` from its data, checks and row bounds

`CertStdF n N` (the field `cases.ordinary`) is `MarkedCertF` for the system `stdSys n N`: the
classes `cls2 N` on `n` points, the mark bounds `hStd N (n − N) 0` and the caps `capStd n N`.
`certStdF_of_tab` gives it from a file's `FileTab` (`markedData_tab`), with the caps of the
deposit file `D` (`OrdSide`, so the statement's cap is at most the file's affine cap) and the
type conditions of the file's layout.

The 23 ordinary files have three layouts: `n − N = 1` (pair types `(0,0), (0,1)`, triple types
`(0,0,0), (0,0,1)`; `layout_cls2_one` here), `n − N = 2` (`layout_cls2_m2`) and `n − N ≥ 3`
(`layout_cls2_full`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ordinary

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.MarkedExplicit
open D4Packing.CasePairs.T2d D4Packing.CasePairsData
open scoped Classical

/-- The system of `CertStdF n N`. -/
noncomputable def stdSys (n N : ℕ) : System (Fin 2) (Fin n) :=
  sysOf (cls2 (n := n) N) (hStd N (n - N) 0) (capStd n N)

theorem edge_one {N : ℕ} : ∀ p ∈ psPole, ∀ q,
    ncl (cls2 (n := N + 1) N) q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE tsPole p q = 1 := by
  intro p hp q
  simp only [psPole, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [ncl_cls2 (by omega)]
  rcases hp with rfl | rfl <;> fin_cases q <;>
    simp [-Finset.sum_boole, wE, tsPole, sideT, thirdT, cntS, ind, Fin.sum_univ_three] <;>
    norm_num

theorem cls2_one {N : ℕ} {i : Fin (N + 1)} (h : cls2 (n := N + 1) N i = 1) : i.val = N := by
  unfold cls2 at h
  split_ifs at h with hi
  · exact absurd h (by decide)
  · have := i.isLt
    omega

/-- **Type conditions for any 2-class system `cls2 (n := N + 1) N` with `3 ≤ N`** (one point of
class `1`): pair types `[(0,0), (0,1)]`, triple types `[(0,0,0), (0,0,1)]`. -/
theorem layout_cls2_one {N : ℕ} (hN : 3 ≤ N) (S : System (Fin 2) (Fin (N + 1)))
    (hc : S.cls = cls2 (n := N + 1) N) :
    (∀ p ∈ psPole, (S.pairTuples p.1 p.2).Nonempty) ∧
    (∀ t ∈ tsPole, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty) ∧
    (∀ i j, i ≠ j → wP psPole (S.cls i) (S.cls j) = 1) ∧
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT tsPole (S.cls i) (S.cls j) (S.cls l) = 1) ∧
    (∀ t ∈ tsPole, ∀ e, (psPole.map fun p => ind (sideT t e = p)).sum = 1) ∧
    (∀ p ∈ psPole, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE tsPole p q = 1) ∧
    (∀ q, ncl S.cls q = if q = 0 then (N : ℝ) else 1) := by
  have one : ∀ i j : Fin (N + 1), i ≠ j → ¬ (S.cls i = 1 ∧ S.cls j = 1) := fun i j hij h => by
    rw [hc] at h
    exact hij (Fin.ext ((cls2_one h.1).trans (cls2_one h.2).symm))
  refine ⟨?_, ?_, fun i j hij => wP_pole _ _ (one i j hij),
    fun i j l h1 h2 h3 => wT_pole _ _ _ (one i j h1) (one i l h2) (one j l h3), side_pole,
    by rw [hc]; exact edge_one, fun q => by
      rw [hc, ncl_cls2 (by omega)]; split_ifs <;> simp⟩
  · intro p hp
    simp only [psPole, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp [System.pairTuples, hc, cls2, show 0 < N by omega, show 1 < N by omega]
    · refine ⟨(⟨0, by omega⟩, ⟨N, by omega⟩), ?_⟩
      simp [System.pairTuples, hc, cls2, show 0 < N by omega]; omega
  · intro t ht
    simp only [tsPole, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
      simp [System.tripleTuples, hc, cls2, show 0 < N by omega, show 1 < N by omega,
        show 2 < N by omega]
    · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨N, by omega⟩), ?_⟩
      simp [System.tripleTuples, hc, cls2, show 0 < N by omega, show 1 < N by omega]; omega

/-- The triple-row obligation of an ordinary file: every triple row of the file at most its bound
on its domain, for the statement's system and the file's caps. -/
def OrdTriples (n N : ℕ) (T : FileTab 2) (upT : List ℤ) (D : DepCaps) : Prop :=
  ∀ t ∈ T.md.ts, Charts.TripleBound ((stdSys n N).h t.1) ((stdSys n N).h t.2.1)
    ((stdSys n N).h t.2.2) (D.bR t.1 t.2.1) (D.bR t.1 t.2.2) (D.bR t.2.1 t.2.2)
    (D.wR t.1 t.2.1) (D.wR t.2.1 t.1) (D.wR t.1 t.2.2) (D.wR t.2.2 t.1)
    (D.wR t.2.1 t.2.2) (D.wR t.2.2 t.2.1)
    (FileTab.boundOf T.ts upT t) (rowT (stdSys n N) T.fd T.md t)

/-- **`CertStdF n N` from a file.** The file's tables `T` (forms PSD, scalar checks), the caps
`D` of the deposit file with their side conditions, the type conditions of its layout, its pair
bounds and its triple bounds give the certificate of the ordinary pair `(n, N)`. -/
theorem certStdF_of_tab {n N : ℕ} (T : FileTab 2) (ubar : Fin 2 → ℚ) (cC : ℚ)
    (upP upT : List ℤ) (D : DepCaps) (side : OrdSide n N D)
    (hh : ∀ r, (stdSys n N).h r = ubar r)
    (hn : ∀ q, ncl (stdSys n N).cls q = (T.n.getD q 0 : ℝ))
    (hQ : ∀ k < T.fd.K, (T.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < T.fd.nr α r → (T.fd.Fm α r k).PosSemidef)
    (hP : ∀ p ∈ T.md.ps, ((stdSys n N).pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ T.md.ts, ((stdSys n N).tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP T.md.ps ((stdSys n N).cls i) ((stdSys n N).cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      wT T.md.ts ((stdSys n N).cls i) ((stdSys n N).cls j) ((stdSys n N).cls l) = 1)
    (hside : ∀ t ∈ T.md.ts, ∀ e, (T.md.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ T.md.ps, ∀ q,
      ncl (stdSys n N).cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE T.md.ts p q = 1)
    (hsc : T.scalarsOK ubar cC upP upT = true)
    (hPB : ∀ p ∈ T.md.ps, Charts.PairBound ((stdSys n N).h p.1) ((stdSys n N).h p.2)
      (D.bR p.1 p.2) (D.wR p.1 p.2) (D.wR p.2 p.1) (FileTab.boundOf T.ps upP p)
      (rowP (stdSys n N) T.fd T.md p))
    (hTB : OrdTriples n N T upT D) : CertStdF n N :=
  ⟨_, _, _, _, T.markedData_tab (stdSys n N) ubar cC upP upT D.bR D.wR (fun _ hu => hu) hh hn
    (fun r => (side.hpos r).le) (fun r hr => absurd (side.hpos r) hr)
    (fun r s _ _ ha _ hb _ => side.cap_le r s ha hb) hQ hF hP hT hWP hWT hside hW hsc hPB hTB⟩

end D4Packing.CasePairs.Ordinary
