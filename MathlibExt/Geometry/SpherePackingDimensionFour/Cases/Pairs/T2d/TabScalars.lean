/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.FileData

/-!
# The one-point conditions of a file table, as one rational check

`markedData_of` (and `markedData_of0`) ask, besides the matrices and the rows, the one-point
conditions `c + λ = Σ_q n_q G1(q, 0)` (`hc`), `(ν_q − μ_q)/n_q = G1(q, 1) − G1(q, 0) + λ` for every
class with `n_q ≠ 0` (`hS1`) and `C + Σ L < 0` (`hN`). For a file table (`FileTab`) these are
equalities and an inequality of rational numbers: `G1q`, `shCq`, `mgCq` compute `G1`, `shC`,
`mgC` in `ℚ` (`G1_eq`, `shC_eq`, `mgC_eq`), and `scalarsOK` is one decidable check of all of them,
`scalars_of` its consequence.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ordinary.FileTab

open Finset D4Packing.MarkedBridge D4Packing.Marked
open scoped Classical

variable {c : ℕ} (T : FileTab c)

/-- `G1(q, a)` of the file's forms, in `ℚ`, with `ū` given by `ubar` (`a/0 = 0`, as in `ℝ`). -/
def G1q (ubar : Fin c → ℚ) (q : Fin c) (a : ℚ) : ℚ :=
  ∑ k ∈ range T.fd.K, (a * T.fd.Q (k + 1) (q, true) (q, true)
      + (1 - a) * T.fd.Q (k + 1) (q, false) (q, false))
  + ∑ α : Fin 2, ∑ k ∈ range (T.fd.nr α q),
      if k = 0 then (if α = 0 then 1 - a / ubar q else a) * T.fd.F α q 0 none none else 0

/-- The shares of the class `q` over the pair types, in `ℚ`. -/
def shCq (q : Fin c) : ℚ :=
  (T.ps.map fun p => (if p.1 = q ∨ p.2 = q then 1 else 0) * (T.share.lookup (q, p)).getD 0).sum

/-- The margins of the class `q` over the triple types, in `ℚ`. -/
def mgCq (q : Fin c) : ℚ :=
  (T.ts.map fun t => (if t.1 = q ∨ t.2.1 = q ∨ t.2.2 = q then 1 else 0) *
    (T.marg.lookup (t, q)).getD 0).sum

/-- The bound of the type `p` read from a list of bounds in the order of the types. -/
def boundOf {α : Type} [DecidableEq α] (ts : List α) (up : List ℤ) (p : α) : ℝ :=
  (((ts.zip up).lookup p).getD 0 : ℤ)

theorem G1_eq {ι : Type} (S : System (Fin c) ι) (ubar : Fin c → ℚ)
    (hh : ∀ r, S.h r = ubar r) (q : Fin c) (a : ℚ) :
    T.fd.G1 S q a = (T.G1q ubar q a : ℝ) := by
  unfold FormData.G1 G1q om
  push_cast
  congr 1
  refine sum_congr rfl fun α _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp_all

theorem shC_eq (q : Fin c) : shC T.md q = (T.shCq q : ℝ) := by
  unfold shC shCq ind
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, md]
  split_ifs <;> simp

theorem ind_cntC_ne (t : Fin c × Fin c × Fin c) (q : Fin c) :
    ind (cntC t q ≠ 0) = if t.1 = q ∨ t.2.1 = q ∨ t.2.2 = q then 1 else 0 := by
  unfold cntC ind
  simp only [Fin.sum_univ_three, posT, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  by_cases h1 : t.1 = q <;> by_cases h2 : t.2.1 = q <;> by_cases h3 : t.2.2 = q <;>
    norm_num [h1, h2, h3]

theorem mgC_eq (q : Fin c) : mgC T.md q = (T.mgCq q : ℝ) := by
  unfold mgC mgCq
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, ind_cntC_ne, md]
  split_ifs <;> simp

theorem boundOf_sum {α : Type} [DecidableEq α] (ts : List α) (up : List ℤ) (hd : ts.Nodup)
    (hl : ts.length = up.length) : (ts.map (boundOf ts up)).sum = ((up.sum : ℤ) : ℝ) := by
  induction ts generalizing up with
  | nil => cases up <;> simp_all
  | cons a ts ih =>
    cases up with
    | nil => simp at hl
    | cons b up =>
      have ha : a ∉ ts := (List.nodup_cons.mp hd).1
      have hm : ∀ x ∈ ts, boundOf (a :: ts) (b :: up) x = boundOf ts up x := fun x hx => by
        have hxa : (x == a) = false := beq_false_of_ne fun e => ha (e ▸ hx)
        simp [boundOf, List.lookup, hxa]
      simp only [List.map_cons, List.sum_cons, List.map_congr_left hm,
        ih up (List.nodup_cons.mp hd).2 (by simpa using hl)]
      simp [boundOf]

/-- **The one-point conditions and `C + Σ L < 0`, as one check** (`c = cC`, bounds `upP`, `upT`
in the order of `T.ps`, `T.ts`). -/
def scalarsOK (ubar : Fin c → ℚ) (cC : ℚ) (upP upT : List ℤ) : Bool :=
  decide (cC + T.lam = ∑ q : Fin c, (T.n.getD q 0 : ℚ) * T.G1q ubar q 0) &&
  (List.finRange c).all (fun q => decide (T.n.getD q 0 = 0 ∨
    (T.shCq q - T.mgCq q) / (T.n.getD q 0 : ℚ) = T.G1q ubar q 1 - T.G1q ubar q 0 + T.lam)) &&
  decide (cC + (upP.sum : ℚ) + (upT.sum : ℚ) < 0) &&
  decide T.ps.Nodup && decide T.ts.Nodup &&
  decide (T.ps.length = upP.length) && decide (T.ts.length = upT.length)

/-- **The consequences of `scalarsOK`**: `hc`, `hS1` and `hN` of `markedData_of` for a system
with mark bounds `ubar` and class sizes `T.n`. -/
theorem scalars_of {ι : Type} [Fintype ι] (S : System (Fin c) ι) (ubar : Fin c → ℚ) (cC : ℚ)
    (upP upT : List ℤ) (h : T.scalarsOK ubar cC upP upT = true)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ q, ncl S.cls q = (T.n.getD q 0 : ℝ)) :
    ((cC : ℝ) + T.md.lam = ∑ q, ncl S.cls q * T.fd.G1 S q 0) ∧
    (∀ q, ncl S.cls q ≠ 0 →
      (shC T.md q - mgC T.md q) / ncl S.cls q = T.fd.G1 S q 1 - T.fd.G1 S q 0 + T.md.lam) ∧
    ((cC : ℝ) + (T.md.ps.map (boundOf T.ps upP)).sum + (T.md.ts.map (boundOf T.ts upT)).sum
      < 0) := by
  simp only [scalarsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hS⟩, hN⟩, hdp⟩, hdt⟩, hlp⟩, hlt⟩ := h
  have hG : ∀ q (a : ℚ), T.fd.G1 S q a = (T.G1q ubar q a : ℝ) := T.G1_eq S ubar hh
  refine ⟨?_, fun q hq => ?_, ?_⟩
  · have e0 := hG
    simp only [hn]
    have : ∀ q, T.fd.G1 S q 0 = (T.G1q ubar q 0 : ℝ) := fun q => by simpa using hG q 0
    simp only [this, md]
    exact_mod_cast hc
  · rcases hS q with h0 | h1
    · exact absurd (by rw [hn q, h0]; simp) hq
    · have e1 : T.fd.G1 S q 1 = (T.G1q ubar q 1 : ℝ) := by simpa using hG q 1
      have e0 : T.fd.G1 S q 0 = (T.G1q ubar q 0 : ℝ) := by simpa using hG q 0
      rw [shC_eq, mgC_eq, hn q, e1, e0]
      simp only [md]
      exact_mod_cast h1
  · simp only [md]
    rw [boundOf_sum _ _ hdp hlp, boundOf_sum _ _ hdt hlt]
    have h3 := (Rat.cast_lt (K := ℝ)).mpr hN
    push_cast at h3 ⊢
    simp only [List.map_map, Function.comp_def, Rat.cast_intCast] at h3
    linarith

end D4Packing.CasePairs.Ordinary.FileTab
