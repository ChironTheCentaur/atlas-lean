/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.FileData
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Moments

/-!
# The data of a ladder file with a mode and mark moments, as tables

The N22/N23 ladder files of the Jaswal deposit carry fields beyond the base form: the mean mode
(`squares` present, N22 m6-8; every N23 file), the discount form (`discount`, N22 m9) and mark
moments (`squares`; N23 also `mass` and `spread`). `FileTabM c` holds such a file: its `FileTab`
(the forms and moved terms, with the shares of the home pair rows carrying the extra one-point
slope), the mode as a table (`ModeTab`) and the moments as named tables (`MomTab`).
`FileTabM.fdm` reads them as the bridge's `FormDataM`, whose pair rows are `G2M` and whose triple
rows are `FormData.G3` (`markedData_ofM`).

`FileTabM.moms_nonneg` discharges the hypothesis `hM` of `markedData_ofM` (every moment
nonnegative on `𝒰`) from one decidable check `MomTab.ok` per moment: `c ≥ 0`, the cap of a clip or
vertex spread at least `ū_r`, the size of a variance spread equal to the class size, and for the
mass matrix (two classes) nonnegative diagonal and determinant.

The generator `scripts/jaswal_ladder/gen_data.py --formdatam` writes the tables of a file and
checks exactly that a mirror of `G2M` (pairs) and of `G3` (triples) with these tables equals
`λ · (rows + upper)` of the deposit's own checker for the file's kind
(`two_class/products.py` `build_rows` for N22, `fixed_steps/lower23.py` `prepare` for N23).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ladder

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.CasePairs.Ordinary
open scoped Classical

/-- The mode of the forms `Q_k` as a table; the discounts as `δ[k - 1][r]`. -/
inductive ModeTab where
  | random
  | disc (δ : List (List ℚ))
  | mean

/-- The bridge's `Mode` of a mode table. -/
def ModeTab.toMode {c : ℕ} : ModeTab → Mode (Fin c)
  | .random => .random
  | .disc δ => .disc fun k r => (δ.getD (k - 1) []).getD r 0
  | .mean => .mean

/-- A mark moment of the deposit as a table (`Moments.lean`): `square r w a = w Σ (u_i − a)²`,
`clip r w h = w Σ u_i (h − u_i)`, `mass M = Σ M_rs U_r U_s`, `spreadVar r w n = w (n S_r − U_r²)`,
`spreadVert r w h k = w ((U_r − k h)² + k h² − S_r)`. -/
inductive MomTab (c : ℕ) where
  | square (r : Fin c) (w a : ℚ)
  | clip (r : Fin c) (w h : ℚ)
  | mass (M : List (List ℚ))
  | spreadVar (r : Fin c) (w n : ℚ)
  | spreadVert (r : Fin c) (w h : ℚ) (k : ℤ)

namespace MomTab

variable {c : ℕ}

/-- The entry `M[r][s]` of a table. -/
def ent (M : List (List ℚ)) (r s : ℕ) : ℚ := (M.getD r []).getD s 0

/-- The moment as a `ClassPoly2`. -/
noncomputable def toPoly : MomTab c → ClassPoly2 (Fin c)
  | .square r w a => ClassPoly2.square r w a
  | .clip r w h => ClassPoly2.clip r w h
  | .mass M => ClassPoly2.mass fun r s => ent M r s
  | .spreadVar r w n => ClassPoly2.spreadVar r w n
  | .spreadVert r w h k => ClassPoly2.spreadVert r w h k

/-- The decidable sign conditions of a moment, for the class sizes `n` and the caps `ub`. -/
def ok (n : List ℕ) (ub : Fin c → ℚ) : MomTab c → Bool
  | .square _ w _ => decide (0 ≤ w)
  | .clip r w h => decide (0 ≤ w) && decide (ub r ≤ h)
  | .mass M => decide (c = 2) && decide (0 ≤ ent M 0 0) && decide (0 ≤ ent M 1 1) &&
      decide ((ent M 0 1 + ent M 1 0) ^ 2 ≤ 4 * ent M 0 0 * ent M 1 1)
  | .spreadVar r w nn => decide (0 ≤ w) && decide (nn = (n.getD r 0 : ℚ))
  | .spreadVert r w h _ => decide (0 ≤ w) && decide (ub r ≤ h)

/-- A two-class quadratic form with nonnegative diagonal and discriminant `≤ 0` is nonnegative. -/
theorem quad_nonneg {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : b ^ 2 ≤ 4 * a * d) (x y : ℝ) :
    0 ≤ a * x ^ 2 + b * x * y + d * y ^ 2 := by
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0
    have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    subst hb0; nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg (2 * a * x + b * y), sq_nonneg y, mul_nonneg ha0.le (sq_nonneg y)]

/-- **A moment that passes `ok` is nonnegative on `𝒰`.** -/
theorem nonneg {ι : Type} [Fintype ι] (S : System (Fin c) ι) (hS : S.MarksOK) (n : List ℕ)
    (ub : Fin c → ℚ) (hh : ∀ r, S.h r = ub r) (hn : ∀ r, ncl S.cls r = n.getD r 0)
    (m : MomTab c) (hm : m.ok n ub = true) : ∀ u ∈ S.U, 0 ≤ m.toPoly.eval S u := by
  intro u hu
  cases m with
  | square r w a =>
    simp only [ok, decide_eq_true_eq] at hm
    exact ClassPoly2.square_nonneg S r hm a u
  | clip r w h =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact ClassPoly2.clip_nonneg S hS r hm.1 (by rw [hh]; exact_mod_cast hm.2) u hu
  | spreadVar r w nn =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact ClassPoly2.spreadVar_nonneg S r hm.1 (by rw [hn, hm.2]; push_cast; rfl) u
  | spreadVert r w h k =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact ClassPoly2.spreadVert_nonneg S hS r hm.1 (by rw [hh]; exact_mod_cast hm.2) k u hu
  | mass M =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨hc, h0⟩, h1⟩, hb⟩ := hm
    subst hc
    change 0 ≤ (ClassPoly2.mass fun (r s : Fin 2) => ent M r s).eval S u
    rw [ClassPoly2.eval_mass]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    have := quad_nonneg (a := (ent M 0 0 : ℝ)) (b := (ent M 0 1 : ℝ) + ent M 1 0)
      (d := (ent M 1 1 : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1)
      (by exact_mod_cast hb) (ucl S.cls u 0) (ucl S.cls u 1)
    linarith

end MomTab

/-- **A ladder file with a mode and mark moments.** -/
structure FileTabM (c : ℕ) where
  /-- The forms and moved terms; the home shares carry the extra one-point slope. -/
  tab : FileTab c
  /-- The kind of the forms `Q_k`. -/
  mode : ModeTab
  /-- The mark moments. -/
  moms : List (MomTab c)

namespace FileTabM

variable {c : ℕ} (T : FileTabM c)

/-- The certificate data of the file. -/
noncomputable def fdm : FormDataM (Fin c) where
  fd := T.tab.fd
  mode := T.mode.toMode
  moms := T.moms.map MomTab.toPoly

/-- Every moment passes its sign check. -/
def momsOK (ub : Fin c → ℚ) : Bool := T.moms.all (MomTab.ok T.tab.n ub)

/-- **The hypothesis `hM` of `markedData_ofM`** from the decidable `momsOK`. -/
theorem moms_nonneg {ι : Type} [Fintype ι] (S : System (Fin c) ι) (hS : S.MarksOK)
    (ub : Fin c → ℚ) (hh : ∀ r, S.h r = ub r) (hn : ∀ r, ncl S.cls r = T.tab.n.getD r 0)
    (hok : T.momsOK ub = true) : ∀ m ∈ T.fdm.moms, ∀ u ∈ S.U, 0 ≤ m.eval S u := by
  intro m hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  exact t.nonneg S hS T.tab.n ub hh hn (List.all_eq_true.mp hok t ht)

end FileTabM

end D4Packing.CasePairs.Ladder
