/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Means

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the moved terms of the rows

The rows of the deposit (`checker/marked/marked.py`, `step_c_rows`) are the main parts `mainP`,
`mainT` plus moved terms that cancel in `Σ_τ 𝔼_τ R_τ` up to the one-point part: shares of the
marks and edges and flows on the pair rows, margins and sides on the triple rows. This file
defines them (`MoveData`, `movP`, `movT`) and computes their means.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype ι]

/-- The class at the position `a` of a triple type. -/
def posT (t : C × C × C) : Fin 3 → C := ![t.1, t.2.1, t.2.2]

/-- The type of the side `e` of a triple type: `0 ↦ (0, 1)`, `1 ↦ (0, 2)`, `2 ↦ (1, 2)`. -/
def sideT (t : C × C × C) : Fin 3 → C × C := ![(t.1, t.2.1), (t.1, t.2.2), (t.2.1, t.2.2)]

/-- The class of the point off the side `e` of a triple type. -/
def thirdT (t : C × C × C) : Fin 3 → C := ![t.2.2, t.2.1, t.1]

/-- The number of sides of the triple type `t` of type `p`. -/
noncomputable def cntS (t : C × C × C) (p : C × C) : ℝ := ∑ e : Fin 3, ind (sideT t e = p)

/-- The number of positions of the triple type `t` of class `q`. -/
noncomputable def cntC (t : C × C × C) (q : C) : ℝ := ∑ a : Fin 3, ind (posT t a = q)

/-- The data of the moved terms: the pair and triple types, `λ`, the shares `ν_{r,p}` of the
marks, the edges `E_p(x)`, the flows `Φ_{t,p}(x, a, b)` and the margins `μ_{t,r}`. -/
structure MoveData (C : Type) where
  /-- The pair types. -/
  ps : List (C × C)
  /-- The triple types. -/
  ts : List (C × C × C)
  /-- The constant `λ` moved onto the marks. -/
  lam : ℝ
  /-- The share `ν_{r,p}` of the mark of class `r` on the pair row `p`. -/
  share : C → C × C → ℝ
  /-- The edge `E_p(x)` of the pair type `p`. -/
  edge : C × C → ℝ → ℝ
  /-- The flow `Φ_{t,p}(x, a, b)` from the triple type `t` to its side type `p`. -/
  flow : C × C × C → C × C → ℝ → ℝ → ℝ → ℝ
  /-- The margin `μ_{t,r}` of the class `r` on the triple row `t`. -/
  marg : C × C × C → C → ℝ

namespace MoveData

variable (M : MoveData C)

/-- The moved terms of the pair row `p`:
`ν_{r,p} a + ν_{s,p} b` (`(ν_{r,p}/2)(a + b)` if `r = s`), `+ E_p(x)(1 − a − b)`, `+ Σ_t Φ_{t,p}`
over the triple types `t` with a side of type `p`. -/
noncomputable def movP (p : C × C) : ℝ → ℝ → ℝ → ℝ := fun y a b =>
  (if p.1 = p.2 then M.share p.1 p / 2 * (a + b) else M.share p.1 p * a + M.share p.2 p * b)
    + M.edge p y * (1 - a - b) + (M.ts.map fun t => ind (cntS t p ≠ 0) * M.flow t p y a b).sum

/-- The part of the side `e` of the triple row `t`, at its cosine `y`, the marks `a`, `b` of its
ends and the mark `c` of the third point: `(Φ_{t,p}(y, a, b) + k E_p(y) c) / m`, `p` the side's
type, `k` the number of third points of a pair of type `p` and `m` the number of sides of `t` of
type `p`. -/
noncomputable def sideTerm (S : System C ι) (t : C × C × C) (e : Fin 3) (y a b c : ℝ) : ℝ :=
  (M.flow t (sideT t e) y a b + (ncl S.cls (thirdT t e) - ind ((sideT t e).1 = thirdT t e)
      - ind ((sideT t e).2 = thirdT t e)) * M.edge (sideT t e) y * c) / cntS t (sideT t e)

/-- The moved terms of the triple row `t`: minus the margins `μ_{t,r}/m_r` on the marks of the
positions of class `r` (`m_r` their number), minus the three side parts. -/
noncomputable def movT (S : System C ι) (t : C × C × C) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun X Y Z A B D =>
  -(M.marg t t.1 / cntC t t.1 * A + M.marg t t.2.1 / cntC t t.2.1 * B
      + M.marg t t.2.2 / cntC t t.2.2 * D)
    - (M.sideTerm S t 0 X A B D + M.sideTerm S t 1 Y A D B + M.sideTerm S t 2 Z B D A)

end MoveData

/-! ## Means -/

theorem meanP_const_mul (S : System C ι) (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (r s : C) (x : ι → E4)
    (u : ι → ℝ) : meanP S (fun y a b => c * f y a b) r s x u = c * meanP S f r s x u := by
  unfold meanP; rw [← mul_sum, mul_div_assoc]

theorem meanT_const_mul (S : System C ι) (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r s t : C)
    (x : ι → E4) (u : ι → ℝ) :
    meanT S (fun X Y Z A B D => c * f X Y Z A B D) r s t x u = c * meanT S f r s t x u := by
  unfold meanT; rw [← mul_sum, mul_div_assoc]

theorem meanT_sub (S : System C ι) (f g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r s t : C)
    (x : ι → E4) (u : ι → ℝ) :
    meanT S (fun X Y Z A B D => f X Y Z A B D - g X Y Z A B D) r s t x u =
      meanT S f r s t x u - meanT S g r s t x u := by
  unfold meanT; rw [sum_sub_distrib, sub_div]

theorem meanT_neg (S : System C ι) (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r s t : C)
    (x : ι → E4) (u : ι → ℝ) :
    meanT S (fun X Y Z A B D => -f X Y Z A B D) r s t x u = -meanT S f r s t x u := by
  unfold meanT; rw [sum_neg_distrib, neg_div]

theorem meanT_div (S : System C ι) (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r s t : C)
    (x : ι → E4) (u : ι → ℝ) :
    meanT S (fun X Y Z A B D => f X Y Z A B D / c) r s t x u = meanT S f r s t x u / c := by
  unfold meanT; rw [← sum_div, div_right_comm]

/-- The sides of a triple of a type with a triple have pairs. -/
theorem pairs_of_triple (S : System C ι) (r s t : C) (h : (S.tripleTuples r s t).Nonempty) :
    (S.pairTuples r s).Nonempty ∧ (S.pairTuples r t).Nonempty ∧ (S.pairTuples s t).Nonempty := by
  obtain ⟨p, hp⟩ := h
  unfold System.tripleTuples at hp
  simp only [mem_filter, mem_univ, true_and] at hp
  obtain ⟨h1, h2, h3, hr, hs, ht⟩ := hp
  refine ⟨⟨(p.1, p.2.1), ?_⟩, ⟨(p.1, p.2.2), ?_⟩, ⟨(p.2.1, p.2.2), ?_⟩⟩ <;>
    simp [System.pairTuples, *]

end D4Packing.MarkedBridge
