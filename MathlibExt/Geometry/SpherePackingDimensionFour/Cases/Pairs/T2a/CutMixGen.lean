/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CutMix

/-!
# Box charts and cut charts together, for a triple with unequal classes

`CutMix` treats a triple of one class whose marks pass `1` only when all three are positive. Here
the classes are arbitrary:

* `cutOK_swap01_gen`, `cutOK_swap12_gen`: the vertex swaps of two marks of the same class;
* `cutOK_sum_lt`: with `3 ∈ J`, no point when the largest marks add up to less than `1`;
* `cutOK_sum_gt`: no point when the marks at their caps already add up to more than `1`;
* `tripleBound_cutQ`: the bound of a triple row of a file from its charts, with rational data.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.CutMix

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a

variable {h b : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} {L : ℝ}
  {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {F : Fin 3 → Option Bool} {J : Finset (Fin 4)}

/-- Swapping two marks of one class at the vertices `0`, `1`. -/
theorem cutOK_swap01_gen (hh : h 0 = h 1) (hb : b 1 = b 2) (w0 : w 0 0 = w 0 1)
    (w1 : w 1 0 = w 2 1) (w2 : w 1 2 = w 2 2)
    (hR : ∀ X Y Z A B D, R X Z Y B A D = R X Y Z A B D)
    (hOK : CutOK h b w L R (swap01F F) (swap01J4 J)) : CutOK h b w L R F J := by
  intro x u hu h0 h1 hx hJx hs hs1 hg
  have k0 : capS b w ![u 1, u 0, u 2] 0 = capS b w u 0 := by
    simp [capS, ends, w0]; ring
  have k1 : capS b w ![u 1, u 0, u 2] 1 = capS b w u 2 := by
    simp [capS, ends, hb, w1, w2]
  have k2 : capS b w ![u 1, u 0, u 2] 2 = capS b w u 1 := by
    simp [capS, ends, hb, w1, w2]
  have key := hOK ![x 0, x 2, x 1] ![u 1, u 0, u 2]
    (fun a => by
      fin_cases a
      · have := hu 1; rw [← hh] at this; exact this
      · have := hu 0; rw [hh] at this; exact this
      · exact hu 2)
    (fun a ha => by
      fin_cases a
      · exact h0 1 ha
      · exact h0 0 ha
      · exact h0 2 ha)
    (fun a ha => by
      fin_cases a
      · exact (h1 1 ha).trans hh.symm
      · exact (h1 0 ha).trans hh
      · exact h1 2 ha)
    (fun e => by
      fin_cases e
      · exact k0 ▸ hx 0
      · exact k1 ▸ hx 2
      · exact k2 ▸ hx 1)
    (fun e he => by
      have hm := mem_swap01J4 J e.castSucc he
      fin_cases e
      · exact (hJx 0 hm).trans k0.symm
      · exact (hJx 2 hm).trans k1.symm
      · exact (hJx 1 hm).trans k2.symm)
    (by simp; linarith)
    (fun h3 => by
      have := hs1 (mem_swap01J4 J 3 h3)
      simp; linarith)
    (by simp only [gram, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hg ⊢
        linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at key
  rwa [hR] at key

/-- Swapping two marks of one class at the vertices `1`, `2`. -/
theorem cutOK_swap12_gen (hh : h 1 = h 2) (hb : b 0 = b 1) (w0 : w 0 0 = w 1 0)
    (w1 : w 0 1 = w 1 2) (w2 : w 2 1 = w 2 2)
    (hR : ∀ X Y Z A B D, R Y X Z A D B = R X Y Z A B D)
    (hOK : CutOK h b w L R (swap12F F) (swap12J4 J)) : CutOK h b w L R F J := by
  intro x u hu h0 h1 hx hJx hs hs1 hg
  have k0 : capS b w ![u 0, u 2, u 1] 0 = capS b w u 1 := by
    simp [capS, ends, hb, w0, w1]
  have k1 : capS b w ![u 0, u 2, u 1] 1 = capS b w u 0 := by
    simp [capS, ends, hb, w0, w1]
  have k2 : capS b w ![u 0, u 2, u 1] 2 = capS b w u 2 := by
    simp [capS, ends, w2]; ring
  have key := hOK ![x 1, x 0, x 2] ![u 0, u 2, u 1]
    (fun a => by
      fin_cases a
      · exact hu 0
      · have := hu 2; rw [← hh] at this; exact this
      · have := hu 1; rw [hh] at this; exact this)
    (fun a ha => by
      fin_cases a
      · exact h0 0 ha
      · exact h0 2 ha
      · exact h0 1 ha)
    (fun a ha => by
      fin_cases a
      · exact h1 0 ha
      · exact (h1 2 ha).trans hh.symm
      · exact (h1 1 ha).trans hh)
    (fun e => by
      fin_cases e
      · exact k0 ▸ hx 1
      · exact k1 ▸ hx 0
      · exact k2 ▸ hx 2)
    (fun e he => by
      have hm := mem_swap12J4 J e.castSucc he
      fin_cases e
      · exact (hJx 1 hm).trans k0.symm
      · exact (hJx 0 hm).trans k1.symm
      · exact (hJx 2 hm).trans k2.symm)
    (by simp; linarith)
    (fun h3 => by
      have := hs1 (mem_swap12J4 J 3 h3)
      simp; linarith)
    (by simp only [gram, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hg ⊢
        linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at key
  rwa [hR] at key

/-- The largest mark at a vertex: `0` when the chart fixes it to `0`, else its cap. -/
def top (hA : Fin 3 → ℚ) (F : Fin 3 → Option Bool) (a : Fin 3) : ℚ :=
  if F a = some false then 0 else hA a

/-- The smallest mark at a vertex: its cap when the chart fixes it there, else `0`. -/
def bot (hA : Fin 3 → ℚ) (F : Fin 3 → Option Bool) (a : Fin 3) : ℚ :=
  if F a = some true then hA a else 0

/-- The marks cannot reach the cut. -/
theorem cutOK_sum_lt {hA : Fin 3 → ℚ} (h3 : (3 : Fin 4) ∈ J)
    (hs : top hA F 0 + top hA F 1 + top hA F 2 < 1) : CutOK (fun a => (hA a : ℝ)) b w L R F J := by
  intro x u hu h0 _ _ _ _ hs1 _
  exfalso
  have key : ∀ a, u a ≤ (top hA F a : ℝ) := fun a => by
    unfold top; split_ifs with hF
    · rw [h0 a hF]; simp
    · exact (hu a).2
  have hs' : (top hA F 0 : ℝ) + top hA F 1 + top hA F 2 < 1 := by exact_mod_cast hs
  linarith [key 0, key 1, key 2, hs1 h3]

/-- The marks at their caps already pass the cut. -/
theorem cutOK_sum_gt {hA : Fin 3 → ℚ} (hs : 1 < bot hA F 0 + bot hA F 1 + bot hA F 2) :
    CutOK (fun a => (hA a : ℝ)) b w L R F J := by
  intro x u hu _ h1 _ _ hs1 _ _
  exfalso
  have key : ∀ a, (bot hA F a : ℝ) ≤ u a := fun a => by
    unfold bot; split_ifs with hF
    · rw [h1 a hF]
    · simpa using (hu a).1
  have hs' : (1 : ℝ) < (bot hA F 0 : ℝ) + bot hA F 1 + bot hA F 2 := by exact_mod_cast hs
  linarith [key 0, key 1, key 2]

/-- **The bound of a triple row of a file from the charts of the cut domain**, each proved on the
whole box, by cells, or empty. -/
theorem tripleBound_cutQ {c : ℕ} {ι : Type} [Fintype ι] (T : FileTab c)
    (S : D4Packing.Marked.System (Fin c) ι) (t : Fin c × Fin c × Fin c) (L : ℝ)
    (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = nfree F →
      CutOK (fun a => (hA a : ℝ)) (fun e => (b e : ℝ)) (fun e a => (w e a : ℝ)) L
        (rowT S T.fd T.md t) F J) :
    TripleBound (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0) (w 1 2) (w 2 1)
      (w 2 2) L (rowT S T.fd T.md t) := by
  obtain ⟨A, B0, B1, B2, h⟩ := rowT_affT T S t
  exact tripleBound_of_cutOK A B0 B1 B2 h H

end D4Packing.CasePairs.T2a.CutMix
