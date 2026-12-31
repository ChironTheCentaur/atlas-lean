/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.PairRowM
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.BentPairCharts

/-!
# Tying the two-cap charts of a bent slice to its Lean pair rows (BB7-T2f G4c, rung B)

The chart module of a bent row (`Slices/<slice>/UV2/P..`, `uv2_charts.py`) bounds `row0.R`, the
deposit's pair row **shifted** to the corner `(lo₁, lo₂)` of a floors' branch. This file gives the
pieces to tie it to the Lean pair row `mainP sys (fdm.G2M sys) r s + (mdK tabP kap).movP (r, s)`:

* `shA`, `shB1`, `shB2`: the coefficient lists of a row `A + B₁ a + B₂ b + W a b` shifted to
  `(l₁, l₂)`; `rowPM_shift_R`: under the decidable `ListsOK` of the shifted lists against an integer
  row `r`, the shifted Lean row is `r.R` (`PairRowM.rowPM_eq`);
* `markBranches00/01/11`: the floors' branches of the three pair types, as lists;
* `box_ok`, `floor_ok`: the box and floor rows of a branch at the marks;
* `bentPairBound_of_branches`: the bound on the slice's set `bentPairD` from one `BoundUV2` per
  branch (`bentPairPieces_of_chartsUV2` per branch, `bentPairBound_of_pieces`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.BentTie

open Finset D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts D4Packing.Marked
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.PairCh
open D4Packing.CasePairs.T2f.PairRowM D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2f.BentCh
open D4Packing.Cases

/-! ### Shifted coefficient lists -/

/-- The constant list of `A + B₁ (l₁ + a) + B₂ (l₂ + b) + W (l₁ + a)(l₂ + b)`. -/
def shA (A B1 B2 W : List ℚ) (l1 l2 : ℚ) : List ℚ :=
  QPoly.add (QPoly.add (QPoly.add A (QPoly.smul l1 B1)) (QPoly.smul l2 B2)) (QPoly.smul (l1 * l2) W)

/-- Its list of `a`. -/
def shB1 (B1 W : List ℚ) (l2 : ℚ) : List ℚ := QPoly.add B1 (QPoly.smul l2 W)

/-- Its list of `b`. -/
def shB2 (B2 W : List ℚ) (l1 : ℚ) : List ℚ := QPoly.add B2 (QPoly.smul l1 W)

theorem shift_R {Q : ℕ} {A B1 B2 W : List ℚ} {r : UVK.UVRow} (l1 l2 : ℚ)
    (h : ListsOK Q (shA A B1 B2 W l1 l2) (shB1 B1 W l2) (shB2 B2 W l1) W r) (y a b : ℝ) :
    QPoly.ev A y + ((l1 : ℝ) + a) * QPoly.ev B1 y + ((l2 : ℝ) + b) * QPoly.ev B2 y
      + ((l1 : ℝ) + a) * ((l2 : ℝ) + b) * QPoly.ev W y = r.R y a b := by
  rw [R_eq_of h]
  simp only [shA, shB1, shB2, QPoly.ev_add, QPoly.ev_smul]
  push_cast
  ring

variable {c : ℕ} {ι : Type} [Fintype ι]

/-- **The shifted Lean pair row is the integer row `r`**, from `ListsOK` of the shifted lists. -/
theorem rowPM_shift_R (D : FormDataM (Fin c)) (hm : D.mode = .mean) (S : System (Fin c) ι)
    (T : FileTab c) (hfd : D.fd = T.fd) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (hκ : kapOnSides κ) (p : Fin c × Fin c) {Dd : PairRowData} (hD : Dd.Spec S T.md p)
    {m1 m2 : ℚ}
    (hm1 : (D.moms.map fun m => ((m.A p.1 p.2 : ℝ) - m.d p.1)).sum = m1)
    (hm2 : (D.moms.map fun m => ((m.A p.2 p.1 : ℝ) - m.d p.2)).sum = m2)
    {Q : ℕ} {r : UVK.UVRow} (l1 l2 : ℚ)
    (h : ListsOK Q
      (shA (rowA T.fd Dd p.1 p.2) (rowB1 T.fd Dd p.1 p.2) (rowB2 T.fd Dd p.1 p.2)
        (rowW T.fd Dd.c p.1 p.2 m1 m2 (T.ts.map fun t => κ t p).sum) l1 l2)
      (shB1 (rowB1 T.fd Dd p.1 p.2) (rowW T.fd Dd.c p.1 p.2 m1 m2 (T.ts.map fun t => κ t p).sum) l2)
      (shB2 (rowB2 T.fd Dd p.1 p.2) (rowW T.fd Dd.c p.1 p.2 m1 m2 (T.ts.map fun t => κ t p).sum) l1)
      (rowW T.fd Dd.c p.1 p.2 m1 m2 (T.ts.map fun t => κ t p).sum) r) :
    shiftP l1 l2 (fun y a b => mainP S (D.G2M S) p.1 p.2 y a b + (mdK T κ).movP p y a b) = r.R := by
  funext y a b
  simp only [shiftP]
  rw [rowPM_eq D hm S T hfd κ p hD hm1 hm2 (kap_ind_sum κ hκ T.ts p), ← shift_R l1 l2 h y a b]

/-! ### The floors' branches -/

theorem markBranches00 (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) :
    markBranches ![(0 : Fin 2), 0] h ℓ0 ℓ =
      [boxRows ![(0 : Fin 2), 0] h ℓ0 ++ [(ones 2, 1 - ℓ0 - ℓ)]] :=
  rfl

theorem markBranches01 (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) :
    markBranches ![(0 : Fin 2), 1] h ℓ0 ℓ =
      [boxRows ![(0 : Fin 2), 1] h ℓ0 ++ [(eV (1 : Fin 2) (-1), -ℓ), (ones 2, 1 - ℓ0)],
       boxRows ![(0 : Fin 2), 1] h ℓ0 ++ [(ones 2, 1 - ℓ)]] :=
  rfl

theorem markBranches11 (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) :
    markBranches ![(1 : Fin 2), 1] h ℓ0 ℓ =
      [boxRows ![(1 : Fin 2), 1] h ℓ0 ++ [(eV (0 : Fin 2) (-1), -ℓ), (ones 2, 1)],
       boxRows ![(1 : Fin 2), 1] h ℓ0 ++ [(eV (1 : Fin 2) (-1), -ℓ), (ones 2, 1)]] :=
  rfl

/-- The box rows of a pair at the marks. -/
theorem box_ok {cls : Fin 2 → Fin 2} {h : Fin 2 → ℝ} {ℓ0 : ℝ} {u : Fin 2 → ℝ} {extra : List (Row 2)}
    (hu : ∀ ρ ∈ boxRows cls h ℓ0 ++ extra, ρ.ok u) (a : Fin 2) :
    (if cls a = 1 then ℓ0 else 0) ≤ u a ∧ u a ≤ h (cls a) := by
  have h1 := hu (eV a (-1), -(if cls a = 1 then ℓ0 else 0))
    (List.mem_append_left _ (by fin_cases a <;> simp [boxRows]))
  have h2 := hu (eV a 1, h (cls a)) (List.mem_append_left _ (by fin_cases a <;> simp [boxRows]))
  simp only [Row.ok, sum_eV] at h1 h2
  constructor <;> linarith

/-- The floor row `u_a ≥ ℓ` of a branch at the marks. -/
theorem floor_ok {u : Fin 2 → ℝ} {a : Fin 2} {ℓ : ℝ} (hu : Row.ok (eV a (-1), -ℓ) u) : ℓ ≤ u a := by
  simp only [Row.ok, sum_eV] at hu
  linarith

end D4Packing.CasePairs.T2f.BentTie
