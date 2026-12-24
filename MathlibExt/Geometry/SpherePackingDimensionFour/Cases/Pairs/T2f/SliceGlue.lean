/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.KappaCharts

/-!
# Flat slice pieces from box pieces (BB7-T2f G4)

For a slice without bends on the sides of a triple type and without the inner floor (`ℓ₀ = 0`),
every floor branch of `markBranches` contains the box rows and every cap list of `capParts` is the
single straight cap. So one `TriplePiece` on the box (`triplePiece_box`, from the 63 box charts)
gives all the pieces that `rowsBounded_bent` asks for (`triplePieces_flat`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.Kappa
open Finset D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts D4Packing.CasePairs.T2f

theorem boxRows_mem_branch {m : ℕ} (cls : Fin m → Fin 2) (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) :
    ∀ dom ∈ markBranches cls h ℓ0 ℓ, ∀ ρ ∈ boxRows cls h ℓ0, ρ ∈ dom := by
  intro dom hd ρ hρ
  unfold markBranches at hd
  split at hd
  · simp only [List.mem_singleton] at hd
    subst hd; exact List.mem_append_left _ hρ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact List.mem_append_left _ hρ
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hd
    exact List.mem_append_left _ hρ

theorem boxRows3_ok (cls : Fin 3 → Fin 2) (h : Fin 2 → ℝ) (u : Fin 3 → ℝ)
    (H : ∀ ρ ∈ boxRows cls h 0, ρ.ok u) : ∀ ρ ∈ boxRows3 (fun a => h (cls a)), ρ.ok u := by
  intro ρ hρ
  apply H
  simp only [boxRows3, List.mem_cons, List.not_mem_nil, or_false] at hρ
  simp only [boxRows, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, ite_self, neg_zero]
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨1, Or.inr rfl⟩
  · exact ⟨2, Or.inl rfl⟩
  · exact ⟨2, Or.inr rfl⟩

theorem capParts_flat {m : ℕ} (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2)
    (i j : Fin m) (hγ : γ r s = 0) :
    capParts h b w γ r s i j = [([], (b r s, fun a => eV i (w r s) a + eV j (w s r) a))] := by
  simp [capParts, hγ]

/-- **The flat bent pieces of a triple row from one box piece** (no bends on its three sides,
no inner floor `ℓ₀ = 0`): every floor branch is a subset of the box. -/
theorem triplePieces_flat (h : Fin 2 → ℝ) (ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s t : Fin 2)
    (h01 : γ r s = 0) (h02 : γ r t = 0) (h12 : γ s t = 0) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hT : TriplePiece (boxRows3 ![h r, h s, h t])
      (capOf ![b r s, b r t, b s t] (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) 0)
      (capOf ![b r s, b r t, b s t] (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) 1)
      (capOf ![b r s, b r t, b s t] (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) 2)
      L R) :
    ∀ dom ∈ markBranches ![r, s, t] h 0 ℓ,
      ∀ p01 ∈ capParts h b w γ r s (0 : Fin 3) 1,
      ∀ p02 ∈ capParts h b w γ r t (0 : Fin 3) 2,
      ∀ p12 ∈ capParts h b w γ s t (1 : Fin 3) 2,
        TriplePiece (dom ++ p01.1 ++ p02.1 ++ p12.1) p01.2 p02.2 p12.2 L R := by
  intro dom hd p01 hp01 p02 hp02 p12 hp12
  rw [capParts_flat _ _ _ _ _ _ _ _ h01, List.mem_singleton] at hp01
  rw [capParts_flat _ _ _ _ _ _ _ _ h02, List.mem_singleton] at hp02
  rw [capParts_flat _ _ _ _ _ _ _ _ h12, List.mem_singleton] at hp12
  subst hp01 hp02 hp12
  have e : ∀ (e : Fin 3), capOf ![b r s, b r t, b s t]
      (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) e =
      ![(b r s, fun a => eV 0 (w r s) a + eV 1 (w s r) a),
        (b r t, fun a => eV 0 (w r t) a + eV 2 (w t r) a),
        (b s t, fun a => eV 1 (w s t) a + eV 2 (w t s) a)] e := by
    intro e
    fin_cases e <;> refine Prod.ext rfl (funext fun a => ?_) <;> fin_cases a <;>
      simp [capOf, triW, eV]
  rw [e 0, e 1, e 2] at hT
  refine TriplePiece.mono (rows := boxRows3 ![h r, h s, h t]) hT fun u hu ρ hρ => ?_
  have hb := boxRows3_ok ![r, s, t] h u fun ρ' hρ' =>
    hu ρ' (by simpa using boxRows_mem_branch _ _ _ _ dom hd ρ' hρ')
  apply hb
  convert hρ using 2
  funext a; fin_cases a <;> rfl

/-! ## Vertex swaps of the mean-mode row (for `chartOK_swap01` / `chartOK_swap12`) -/

section swaps
open D4Packing.Marked D4Packing.MarkedBridge D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a
open D4Packing.CasePairs.T2f.Quad
open D4Packing.Marked D4Packing.MarkedBridge D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a D4Packing.CasePairs.T2f.Quad

theorem trow_swap01 {c : ℕ} {ι : Type} [Fintype ι] (T : FileTab c) (S : System (Fin c) ι)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    {t : Fin c × Fin c × Fin c} (h01 : t.1 = t.2.1)
    (hfl : (T.flowOf t (t.1, t.1)).2.1 = (T.flowOf t (t.1, t.1)).2.2) (X Y Z A B D : ℝ) :
    trow S (T.fd.G3 S) (mdK T κ) t X Z Y B A D = trow S (T.fd.G3 S) (mdK T κ) t X Y Z A B D := by
  rw [trow_mdK, trow_mdK, rowT_swap01 T S h01 hfl, qf_Qt, qf_Qt]
  rcases t with ⟨r, s, u⟩
  simp only at h01
  subst h01
  simp only [sideT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem trow_swap12 {c : ℕ} {ι : Type} [Fintype ι] (T : FileTab c) (S : System (Fin c) ι)
    (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    {t : Fin c × Fin c × Fin c} (h12 : t.2.1 = t.2.2)
    (hfl : (T.flowOf t (t.2.1, t.2.1)).2.1 = (T.flowOf t (t.2.1, t.2.1)).2.2) (X Y Z A B D : ℝ) :
    trow S (T.fd.G3 S) (mdK T κ) t Y X Z A D B = trow S (T.fd.G3 S) (mdK T κ) t X Y Z A B D := by
  rw [trow_mdK, trow_mdK, rowT_swap12 T S h12 hfl, qf_Qt, qf_Qt]
  rcases t with ⟨r, s, u⟩
  simp only at h12
  subst h12
  simp only [sideT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring
end swaps

end D4Packing.CasePairs.T2f.Kappa
