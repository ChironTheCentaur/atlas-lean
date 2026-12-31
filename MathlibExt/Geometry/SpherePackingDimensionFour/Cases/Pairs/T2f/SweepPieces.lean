/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.SliceGlue
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.BentTie
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.TabScalars

/-!
# The triple rows of a slice from the pieces of the cell sweep

The cell sweep (G4b, `scripts/jaswal_slices/cells/gen_piece.py`) proves one theorem `dep` per
triple type `t`, floor branch `i` and cap parts `j`, `k`, `m` of the sides `01`, `02`, `12`.
`Sweep` is the conjunction of exactly these statements for one type `(r, s, t)` (`rowL` is the
sweep's `CellTab.L`); `tripleBound_of_sweep` turns it into the row bound on `bentTripleD`, the form
`bentCertF2_of_slice` asks for.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f

open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2f.Kappa D4Packing.MarkedBridge
open D4Packing.MarkedBridge.Charts

/-- The bound of the triple row `t`, as the cell tables state it (`CellTab.L`). -/
def rowL (ts : List (Fin 2 × Fin 2 × Fin 2)) (up : List ℤ) (t : Fin 2 × Fin 2 × Fin 2) : ℚ :=
  (((ts.zip up).lookup t).getD 0 : ℤ)

theorem rowL_eq (ts : List (Fin 2 × Fin 2 × Fin 2)) (up : List ℤ) (t : Fin 2 × Fin 2 × Fin 2) :
    (rowL ts up t : ℝ) = FileTab.boundOf ts up t := by
  simp [rowL, FileTab.boundOf]

/-- **All pieces of the triple row `(r, s, t)`**: for every floor branch `i` and every choice of the
cap parts of the three sides, the row is at most `L` on the piece. The body is the statement of the
sweep's theorem `dep` for branch `i` and combination `j k m`. -/
def Sweep (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s t : Fin 2) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ i < (markBranches ![r, s, t] h ℓ0 ℓ).length,
    ∀ j < (capParts h b w γ r s (0 : Fin 3) 1).length,
    ∀ k < (capParts h b w γ r t (0 : Fin 3) 2).length,
    ∀ m < (capParts h b w γ s t (1 : Fin 3) 2).length,
      TriplePiece ((markBranches ![r, s, t] h ℓ0 ℓ).getD i [] ++
          ((capParts h b w γ r s (0 : Fin 3) 1).getD j ([], (0, 0))).1 ++
          ((capParts h b w γ r t (0 : Fin 3) 2).getD k ([], (0, 0))).1 ++
          ((capParts h b w γ s t (1 : Fin 3) 2).getD m ([], (0, 0))).1)
        ((capParts h b w γ r s (0 : Fin 3) 1).getD j ([], (0, 0))).2
        ((capParts h b w γ r t (0 : Fin 3) 2).getD k ([], (0, 0))).2
        ((capParts h b w γ s t (1 : Fin 3) 2).getD m ([], (0, 0))).2 L R

theorem length_capParts_le {m : ℕ} (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2)
    (i j : Fin m) : (capParts h b w γ r s i j).length ≤ 2 := by
  unfold capParts; split_ifs <;> simp

theorem length_capParts_flat {m : ℕ} (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2)
    (i j : Fin m) (hγ : γ r s = 0) : (capParts h b w γ r s i j).length = 1 := by
  rw [capParts_flat h b w γ r s i j hγ]; rfl

theorem exists_getD {α : Type} {l : List α} {x : α} (d : α) (hx : x ∈ l) :
    ∃ i < l.length, l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨i, hi, by simp [hi]⟩

/-- **The row bound on `bentTripleD` from the pieces of the sweep.** -/
theorem tripleBound_of_sweep {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {b w γ : Fin 2 → Fin 2 → ℝ} {r s t : Fin 2}
    {L : ℝ} {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (H : Sweep h ℓ0 ℓ b w γ r s t L R) :
    ∀ d ∈ bentTripleD h ℓ0 ℓ b w γ r s t,
      R d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2 ≤ L := by
  refine bentTripleBound_of_pieces fun dom hdom p01 h01 p02 h02 p12 h12 => ?_
  obtain ⟨i, hi, rfl⟩ := exists_getD [] hdom
  obtain ⟨j, hj, rfl⟩ := exists_getD ([], (0, 0)) h01
  obtain ⟨k, hk, rfl⟩ := exists_getD ([], (0, 0)) h02
  obtain ⟨m, hm, rfl⟩ := exists_getD ([], (0, 0)) h12
  exact H i hi j hj k hk m hm

/-- A slice without bends and without the inner floor (`γ = 0`, `ℓ₀ = 0`): one box piece per type,
as `triplePiece_box` proves it, gives the sweep. -/
theorem sweep_of_box {h : Fin 2 → ℝ} {ℓ : ℝ} {b w γ : Fin 2 → Fin 2 → ℝ} {r s t : Fin 2}
    (h01 : γ r s = 0) (h02 : γ r t = 0) (h12 : γ s t = 0) {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hT : TriplePiece (boxRows3 ![h r, h s, h t])
      (capOf ![b r s, b r t, b s t] (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) 0)
      (capOf ![b r s, b r t, b s t] (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) 1)
      (capOf ![b r s, b r t, b s t] (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) 2)
      L R) : Sweep h 0 ℓ b w γ r s t L R := by
  have H := triplePieces_flat h ℓ b w γ r s t h01 h02 h12 L R hT
  have mem : ∀ {α : Type} (l : List α) (d : α) (i : ℕ), i < l.length → l.getD i d ∈ l :=
    fun l d i hi => by simp [hi]
  intro i hi j hj k hk m hm
  exact H _ (mem _ _ _ hi) _ (mem _ _ _ hj) _ (mem _ _ _ hk) _ (mem _ _ _ hm)

/-- The pair cap parts of a flat side at a cap given by its three numbers. -/
theorem pairPieces_flat (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2) (hγ : γ r s = 0)
    (dom : List (Row 2)) (L c w1 w2 : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (hc : b r s = c) (h1 : w r s = w1)
    (h2 : w s r = w2) (hP : PairPiece dom (c, ![w1, w2]) L R) :
    ∀ q ∈ capParts h b w γ r s (0 : Fin 2) 1, PairPiece (dom ++ q.1) q.2 L R := by
  intro q hq
  rw [capParts_flat h b w γ r s 0 1 hγ, List.mem_singleton] at hq
  subst hq
  intro y u hu hy hyc
  refine hP y u (fun ρ hρ => hu ρ (by simpa using hρ)) hy (hyc.trans (le_of_eq ?_))
  simp [Cap.val, Fin.sum_univ_two, eV, hc, h1, h2]

end D4Packing.CasePairs.T2f
