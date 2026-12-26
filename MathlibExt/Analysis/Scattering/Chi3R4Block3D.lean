/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3R4Inv3D

/-!
# χ⁽³⁾ Lemma T₂ glue: the block theorem in generic form

`blockY_of`: the kernel checks of a `Chi3Link*` module (rows equal to the certificate matrices,
`Σ_s D_s D̄_s = N`, coefficient bounds) together with `adj(M_s)·M_s = D_s·I` and `c ≤ N` on `[0, 1/2]`
give `‖Y_j‖ ≤ K β` on the block's coordinates from row bounds `β`.
-/

@[expose] public section

open Complex

namespace MathlibExt.Analysis.Scattering.Chi3R4Inv

open MathlibExt.Analysis.Scattering.Chi3Reflect3D MathlibExt.Analysis.Scattering.Chi3R4Coord
open MathlibExt.Analysis.Scattering.Chi3R4

theorem peval_embed (x : ℝ) : ∀ N : List ℤ, peval (x : ℂ) (N.map fun a => (a, 0)) = ((zeval x N : ℝ) : ℂ)
  | [] => by simp [peval, zeval]
  | a :: N => by
      simp only [List.map_cons, peval, zeval, peval_embed x N, toC]; push_cast; ring

theorem eq_of_isZero_sub (u : ℂ) (p q : GP) (h : isZero (padd p (pneg q)) = true) : peval u p = peval u q := by
  have := peval_of_isZero u _ h; rw [peval_padd, peval_pneg] at this; linear_combination this

/-- The block theorem in generic form: the kernel checks of a `Chi3Link*` module give `‖Y_j‖ ≤ K β`. -/
theorem blockY_of {n m : ℕ} (Ms As : Fin m → ℕ → ℕ → GP) (Ds : Fin m → GP) (sels : Fin m → List ℕ)
    (L : List (Fin 3 × Fin 3 × Fin 3 × Fin 3)) (hlen : L.length = n) (rowP : ℕ → ℕ → ℕ → GP)
    (hrows : ∀ s, ∀ k < n, (List.range n).all (fun j =>
      isZero (padd (Ms s k j) (pneg (wcolGP (rowP ((sels s).getD k 0) 0) (rowP ((sels s).getD k 0) 1)
        (rowP ((sels s).getD k 0) 2) (rowP ((sels s).getD k 0) 3) (L.getD j (0, 0, 0, 0)))))) = true)
    (hid : ∀ s (u : ℂ) {i j : ℕ}, i < n → j < n →
      ((List.range n).map fun k => peval u (As s i k) * peval u (Ms s k j)).sum =
        if i = j then peval u (Ds s) else 0)
    (Nl : List ℤ) (hN : isZero (padd (psum ((List.finRange m).map fun s => pmul (Ds s) (pconj (Ds s))))
      (pneg (Nl.map fun a => (a, 0)))) = true)
    (c : ℚ) (hc : (0 : ℝ) < c) (hNc : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 → (c : ℝ) ≤ zeval x Nl)
    (K : ℚ) (hcb : ∀ i < n, ∑ s, ((List.range n).map fun k => cbQ (pmul (pconj (Ds s)) (As s i k))).sum ≤
      K * c)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (Y : CTens4) {β : ℝ} (hβ : 0 ≤ β)
    (hrow : ∀ s, ∀ k < n, ‖(L.map fun t => wcol (fco (pv x (rowP ((sels s).getD k 0) 0)))
      (fco (pv x (rowP ((sels s).getD k 0) 1))) (fco (pv x (rowP ((sels s).getD k 0) 2)))
      (fco (pv x (rowP ((sels s).getD k 0) 3))) t * Y t.1 t.2.1 t.2.2.1 t.2.2.2).sum‖ ≤ β) :
    ∀ j < n, ‖Y (L.getD j (0, 0, 0, 0)).1 (L.getD j (0, 0, 0, 0)).2.1 (L.getD j (0, 0, 0, 0)).2.2.1
      (L.getD j (0, 0, 0, 0)).2.2.2‖ ≤ K * β := by
  set Y' : ℕ → ℂ := fun j => Y (L.getD j (0, 0, 0, 0)).1 (L.getD j (0, 0, 0, 0)).2.1
    (L.getD j (0, 0, 0, 0)).2.2.1 (L.getD j (0, 0, 0, 0)).2.2.2 with hY'
  have hrows' : ∀ s, ∀ k < n, ∀ j < n, peval (x : ℂ) (Ms s k j) = wcol (fco (pv x (rowP ((sels s).getD k 0) 0)))
      (fco (pv x (rowP ((sels s).getD k 0) 1))) (fco (pv x (rowP ((sels s).getD k 0) 2)))
      (fco (pv x (rowP ((sels s).getD k 0) 3))) (L.getD j (0, 0, 0, 0)) := by
    intro s k hk j hj
    have h := hrows s k hk
    simp only [List.all_eq_true, List.mem_range] at h
    rw [eq_of_isZero_sub _ _ _ (h j hj), peval_wcolGP]
  have hNsum : ∑ s, ‖peval (x : ℂ) (Ds s)‖ ^ 2 = zeval x Nl := by
    have h := eq_of_isZero_sub (x : ℂ) _ _ hN
    rw [peval_psum, peval_embed, List.map_map, ← Fin.sum_univ_def] at h
    apply Complex.ofReal_injective
    rw [← h]; push_cast; congr 1; ext s
    simp only [Function.comp, peval_pmul, peval_pconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  refine blk_bound n m Ms As Ds hx0 hx1 Y' hβ hc ?_ ?_ ?_ ?_
  · intro s i hi j hj; rw [← list_range_sum]; exact hid s _ hi hj
  · intro s k hk
    have e : ∑ j ∈ Finset.range n, peval (x : ℂ) (Ms s k j) * Y' j =
        (L.map fun t => wcol (fco (pv x (rowP ((sels s).getD k 0) 0)))
          (fco (pv x (rowP ((sels s).getD k 0) 1))) (fco (pv x (rowP ((sels s).getD k 0) 2)))
          (fco (pv x (rowP ((sels s).getD k 0) 3))) t * Y t.1 t.2.1 t.2.2.1 t.2.2.2).sum := by
      rw [list_sum_getD L (0, 0, 0, 0), hlen]
      exact Finset.sum_congr rfl fun j hj => by rw [hrows' s k hk j (Finset.mem_range.mp hj)]
    rw [e]; exact hrow s k hk
  · rw [hNsum]; exact hNc hx0 hx1
  · intro i hi
    have h' := hcb i hi
    have : ((∑ s, ((List.range n).map fun k => cbQ (pmul (pconj (Ds s)) (As s i k))).sum : ℚ) : ℝ) ≤
        ((K * c : ℚ) : ℝ) := by exact_mod_cast h'
    push_cast at this
    have lr : ∀ f : ℕ → ℝ, ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := fun f => by
      rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
    simpa only [Rat.cast_list_sum, List.map_map, Function.comp_def, lr] using this
end MathlibExt.Analysis.Scattering.Chi3R4Inv
