/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Domains

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the three-point forms of Lemma 4.4 (b) over points

The certificates of the deposit's `checker/marked/fixed_steps/pair_28_20_n22_m5.py` (the three
branches of `(28,20)` and the certificate for `N = 22` with five outer points) carry, besides the
forms of the base checker, root forms with a further block for the marked point (`lem:root(b)`):
`Σ_{r_i = r} Σ_M u_M Ψ^M_i`, which is `System.RootB`. For marks with `Σ_{ū_{r_M} > 0} u_M = 1`
such a form is a one-point part `eᵀFe`, a part over pairs and a part over triples, each at a root
`i` of class `r` (`rootB_eq`). Unlike the forms of Lemma 4.4 (a), the pair part is affine in the
mark `u_j` of the neighbour, and the triple part in the marks `u_j`, `u_l` of both neighbours.

Notation: `pb s y` is the vector of the powers of `y` in the block of the class `s`, `pf s y` the
same powers in the further block of `s` (zero if `ū_s ≤ 0`, where there is no further block), so
that `q^M_j = pb_j + [j = M] pf_j` (`qB_eq`).
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-! ## The vectors `q^M_j` -/

/-- The powers of `y` in the block of the class `s`. -/
noncomputable def pb {h : C → ℝ} (D : C → ℤ) (k : ℕ) (s : C) (y : ℝ) :
    D4Packing.Engine.IdxB C h D k → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ⟨s', t⟩) => if s = s' then y ^ (t : ℕ) else 0
  | Sum.inr (Sum.inr _) => 0

/-- The powers of `y` in the further block of the class `s`. -/
noncomputable def pf {h : C → ℝ} (D : C → ℤ) (k : ℕ) (s : C) (y : ℝ) :
    D4Packing.Engine.IdxB C h D k → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr ⟨s', t⟩) => if s = s'.1 then y ^ (t : ℕ) else 0

omit [Fintype ι] in
theorem qB_eq (h : C → ℝ) (D : C → ℤ) (k : ℕ) (cls : ι → C) (x : ι → E4) (i M j : ι) :
    D4Packing.Engine.qB h D k cls x i M j =
      pb (h := h) D k (cls j) (inner ℝ (x i) (x j)) +
        if j = M then pf (h := h) D k (cls j) (inner ℝ (x i) (x j)) else 0 := by
  funext z
  rcases z with z | ⟨s', t⟩ | ⟨s', t⟩
  · by_cases hj : j = M <;> simp [D4Packing.Engine.qB, pb, pf, hj]
  · by_cases hj : j = M <;> simp [D4Packing.Engine.qB, pb, pf, hj]
  · by_cases hj : j = M
    · simp [D4Packing.Engine.qB, pb, pf, hj]
    · simp [D4Packing.Engine.qB, pb, pf, hj]

/-- There is no further block for a class with `ū_s ≤ 0`. -/
theorem pf_zero {h : C → ℝ} (D : C → ℤ) (k : ℕ) (s : C) (y : ℝ) (hs : ¬ 0 < h s) :
    pf (h := h) D k s y = 0 := by
  funext z
  rcases z with z | z | ⟨s', t⟩
  · rfl
  · rfl
  · have : s ≠ s'.1 := fun e => hs (e ▸ s'.2)
    simp [pf, this]

/-! ## `Ψ^M_i` and its sum over the marked point -/

section Expand

variable {m : Type} [Fintype m]

omit [Fintype ι] in
/-- A double sum over a finite set with a Kronecker factor on one side. -/
theorem sum_sum_ite_left [DecidableEq ι] (E : Finset ι) (M : ι) (g : ι → ι → ℝ) :
    ∑ j ∈ E, ∑ l ∈ E, (if j = M then g j l else 0) =
      if M ∈ E then ∑ l ∈ E, g M l else 0 := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp

omit [Fintype ι] in
theorem sum_sum_ite_right [DecidableEq ι] (E : Finset ι) (M : ι) (g : ι → ι → ℝ) :
    ∑ j ∈ E, ∑ l ∈ E, (if l = M then g j l else 0) =
      if M ∈ E then ∑ j ∈ E, g j M else 0 := by
  simp_rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp

/-- `(b + [j = M] f)ᵀ F (b' + [l = M] f')` expanded. -/
theorem dot_ite (F : Matrix m m ℝ) (b f b' f' : m → ℝ) (P Q : Prop) [Decidable P] [Decidable Q] :
    (b + if P then f else 0) ⬝ᵥ F *ᵥ (b' + if Q then f' else 0) =
      b ⬝ᵥ F *ᵥ b' + (if Q then b ⬝ᵥ F *ᵥ f' else 0)
        + (if P then f ⬝ᵥ F *ᵥ b' + (if Q then f ⬝ᵥ F *ᵥ f' else 0) else 0) := by
  split_ifs <;> simp [add_dotProduct, dotProduct_add, mulVec_add] <;> ring

/-- `Ψ^M_i = Ψ_i + L_M`, `Ψ_i` the form with the vectors `b_j` and `L_M` the terms of the further
block at the marked point `M` (none if `M = i`). -/
theorem formB_ite [DecidableEq ι] (x : ι → E4) (i M : ι) (F : Matrix m m ℝ) (b f : ι → m → ℝ)
    (k : ℕ) (e : m → ℝ) :
    D4Packing.Engine.formB x i F (fun j => b j + if j = M then f j else 0) k e =
      D4Packing.Engine.formB x i F b k e +
        if M ∈ univ.erase i then
          2 * (e ⬝ᵥ F *ᵥ f M)
            + ∑ l ∈ univ.erase i, ((b l ⬝ᵥ F *ᵥ f M) *
                D4Packing.Engine.Hk k (inner ℝ (x i) (x l)) (inner ℝ (x i) (x M))
                  (inner ℝ (x l) (x M))
              + (f M ⬝ᵥ F *ᵥ b l) *
                D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x l))
                  (inner ℝ (x M) (x l)))
            + (f M ⬝ᵥ F *ᵥ f M) *
                D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M))
                  (inner ℝ (x M) (x M))
        else 0 := by
  unfold D4Packing.Engine.formB
  have e1 : ∀ j, e ⬝ᵥ F *ᵥ (b j + if j = M then f j else 0) =
      e ⬝ᵥ F *ᵥ b j + if j = M then e ⬝ᵥ F *ᵥ f j else 0 := by
    intro j; split_ifs <;> simp [mulVec_add, dotProduct_add]
  have e2 : ∀ j l, ((b j + if j = M then f j else 0) ⬝ᵥ F *ᵥ (b l + if l = M then f l else 0))
      * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)) =
      (b j ⬝ᵥ F *ᵥ b l) *
          D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))
        + (if l = M then (b j ⬝ᵥ F *ᵥ f l) *
          D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))
            else 0)
        + (if j = M then (f j ⬝ᵥ F *ᵥ b l) *
          D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))
            + (if l = M then (f j ⬝ᵥ F *ᵥ f l) *
          D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))
              else 0) else 0) := by
    intro j l
    rw [dot_ite]
    split_ifs <;> ring
  simp_rw [e1, e2, sum_add_distrib]
  rw [sum_ite_eq', sum_sum_ite_right, sum_sum_ite_left]
  by_cases hM : M ∈ univ.erase i
  · simp only [hM, ↓reduceIte, sum_add_distrib]
    rw [sum_ite_eq']
    simp only [hM, ↓reduceIte]
    ring
  · simp only [hM, ↓reduceIte]
    ring

end Expand

omit [Fintype ι] in
/-- A sum over ordered pairs of distinct elements of `E` does not change when the two are swapped. -/
theorem sum_offdiag_swap [DecidableEq ι] (E : Finset ι) (g : ι → ι → ℝ) :
    ∑ j ∈ E, ∑ l ∈ E.erase j, g j l = ∑ j ∈ E, ∑ l ∈ E.erase j, g l j := by
  have h1 := sum_sum_set_eq_diag_add E g
  have h2 := sum_sum_set_eq_diag_add E (fun j l => g l j)
  rw [Finset.sum_comm] at h2
  linarith

omit [Fintype ι] in
/-- `Σ_{M ∈ P} u_M (A + [M ∈ E] L_M) = (Σ_{M ∈ P} u_M) A + Σ_{M ∈ E} u_M L_M` when `L` vanishes
off `P`. -/
theorem sum_mass_ite (P E : Finset ι) (u : ι → ℝ) (A : ℝ) (L : ι → ℝ)
    (hL : ∀ M, M ∉ P → L M = 0) :
    ∑ M ∈ P, u M * (A + if M ∈ E then L M else 0) = (∑ M ∈ P, u M) * A + ∑ M ∈ E, u M * L M := by
  simp_rw [mul_add, sum_add_distrib, ← sum_mul]
  congr 1
  simp_rw [mul_ite, mul_zero]
  rw [sum_ite_mem]
  refine sum_subset inter_subset_right fun M hE hPE => ?_
  have : M ∉ P := fun hP => hPE (mem_inter.mpr ⟨hP, hE⟩)
  rw [hL M this, mul_zero]

variable (S : System C ι)

/-- `Σ_{ū_{r_M} > 0} u_M Ψ^M_i`: the mass `Σ u_M` times `Ψ_i` (with the vectors `pb_j`), plus the
terms of the further block at each marked point `M ≠ i`. -/
theorem sumM_formB (k : ℕ) (D : C → ℤ)
    (F : Matrix (D4Packing.Engine.IdxB C S.h D k) (D4Packing.Engine.IdxB C S.h D k) ℝ)
    (e : D4Packing.Engine.IdxB C S.h D k → ℝ) (x : ι → E4) (u : ι → ℝ) (i : ι) :
    ∑ M ∈ univ.filter (fun M => 0 < S.h (S.cls M)),
        u M * D4Packing.Engine.formB x i F (D4Packing.Engine.qB S.h D k S.cls x i M) k e =
      (∑ M ∈ univ.filter (fun M => 0 < S.h (S.cls M)), u M) *
          D4Packing.Engine.formB x i F
            (fun j => pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) k e
        + ∑ M ∈ univ.erase i, u M *
          (2 * (e ⬝ᵥ F *ᵥ pf D k (S.cls M) (inner ℝ (x i) (x M)))
            + ∑ l ∈ univ.erase i,
              ((pb D k (S.cls l) (inner ℝ (x i) (x l)) ⬝ᵥ F *ᵥ
                  pf D k (S.cls M) (inner ℝ (x i) (x M))) *
                D4Packing.Engine.Hk k (inner ℝ (x i) (x l)) (inner ℝ (x i) (x M))
                  (inner ℝ (x l) (x M))
              + (pf D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ
                  pb D k (S.cls l) (inner ℝ (x i) (x l))) *
                D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x l))
                  (inner ℝ (x M) (x l)))
            + (pf D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ
                pf D k (S.cls M) (inner ℝ (x i) (x M))) *
              D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M))
                (inner ℝ (x M) (x M))) := by
  have hq : ∀ M, D4Packing.Engine.qB S.h D k S.cls x i M =
      fun j => pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) +
        if j = M then pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) else 0 := fun M => by
    funext j; exact qB_eq S.h D k S.cls x i M j
  simp_rw [hq]
  have hf : ∀ M, (fun j => pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) +
      if j = M then pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) else 0) =
      (fun j => (fun j => pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) j +
        if j = M then (fun j => pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) j else 0) :=
    fun _ => rfl
  simp_rw [hf, formB_ite]
  rw [sum_mass_ite]
  intro M hM
  rw [mem_filter] at hM
  rw [pf_zero D k (S.cls M) _ (fun h => hM ⟨mem_univ _, h⟩)]
  simp


/-- **The three-point form (b) over points.** For marks with `Σ_{ū_{r_M} > 0} u_M = 1`,
`Σ_{r_i = r} Σ_M u_M Ψ^M_i` is a one-point part `eᵀFe`, a part over pairs
`2 eᵀF pb_j + pb_jᵀF pb_j H + u_j (2 eᵀF pf_j + (pb_jᵀF pf_j + pf_jᵀF pb_j + pf_jᵀF pf_j) H)` and a
part over triples `(pb_jᵀF pb_l + u_j pf_jᵀF pb_l + u_l pb_jᵀF pf_l) H_k(x_ij, x_il, x_jl)`, each at
a root `i` of class `r`. -/
theorem rootB_eq (r : C) (k : ℕ) (D : C → ℤ)
    (F : Matrix (D4Packing.Engine.IdxB C S.h D k) (D4Packing.Engine.IdxB C S.h D k) ℝ)
    (a : Fin (if k = 0 then 1 else 0) → ℝ) (x : ι → E4) (u : ι → ℝ)
    (hU : ∑ M ∈ univ.filter (fun M => 0 < S.h (S.cls M)), u M = 1) :
    S.RootB r k D F a x u =
      ∑ i, (if S.cls i = r then (D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a ⬝ᵥ F *ᵥ D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a) else 0)
      + sum2 (fun i j => if S.cls i = r then (2 * (D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) + (pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x j)) (inner ℝ (x j) (x j)) + u j * (2 * (D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) + ((pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) + (pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) + (pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x j)) (inner ℝ (x j) (x j)))) else 0)
      + sum3 (fun i j l => if S.cls i = r then (((pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) + u j * (pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) + u l * (pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l)))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))) else 0) := by
  unfold System.RootB
  rw [sum_congr rfl fun i _ => sumM_formB S k D F _ x u i]
  simp only [hU, one_mul]
  unfold sum2 sum3
  rw [sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hr : S.cls i = r
  swap
  · simp [hr]
  simp only [hr, ↓reduceIte]
  unfold D4Packing.Engine.formB
  set E := univ.erase i
  have hT : ∀ M ∈ E, ∑ l ∈ E, ((pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x l)) (inner ℝ (x i) (x M)) (inner ℝ (x l) (x M)) + (pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x l)) (inner ℝ (x M) (x l)))
      = ((pb (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M)) (inner ℝ (x M) (x M)) + (pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M)) (inner ℝ (x M) (x M)))
        + ∑ l ∈ E.erase M, ((pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x l)) (inner ℝ (x i) (x M)) (inner ℝ (x l) (x M)) + (pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x l)) (inner ℝ (x M) (x l))) :=
    fun M hM => (add_sum_erase E _ hM).symm
  have hF : ∑ M ∈ E, u M * (2 * (D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) + ∑ l ∈ E, ((pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x l)) (inner ℝ (x i) (x M)) (inner ℝ (x l) (x M)) + (pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x l)) (inner ℝ (x M) (x l))) + (pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M)) (inner ℝ (x M) (x M))) =
      ∑ M ∈ E, u M * (2 * (D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) + ((pb (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M)) (inner ℝ (x M) (x M)) + (pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M)) (inner ℝ (x M) (x M)))
          + (pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M)) (inner ℝ (x M) (x M)))
        + ∑ M ∈ E, ∑ l ∈ E.erase M, u M * ((pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x l)) (inner ℝ (x M) (x l)))
        + ∑ M ∈ E, ∑ l ∈ E.erase M, u M * ((pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x l)) (inner ℝ (x i) (x M)) (inner ℝ (x l) (x M))) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun M hM => ?_
    rw [hT M hM, sum_add_distrib, ← mul_sum, ← mul_sum]
    ring
  have hsw := sum_offdiag_swap E (fun M l => u M * ((pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x l)) (inner ℝ (x i) (x M)) (inner ℝ (x l) (x M))))
  have hd := sum_sum_set_eq_diag_add E (fun j l => (pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)))
  have hP : ∑ j ∈ E, (2 * (D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) + (pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x j)) (inner ℝ (x j) (x j)) + u j * (2 * (D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) + ((pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) + (pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) + (pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x j)) (inner ℝ (x j) (x j)))) =
      2 * ∑ j ∈ E, (D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) + ∑ j ∈ E, (pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x j)) (inner ℝ (x j) (x j))
        + ∑ M ∈ E, u M * (2 * (D4Packing.Engine.eB (h := S.h) (D := D) (k := k) a ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) + ((pb (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M)) (inner ℝ (x M) (x M)) + (pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M)) (inner ℝ (x M) (x M)))
          + (pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x M)) (inner ℝ (x M) (x M))) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hQ : ∑ j ∈ E, ∑ l ∈ E.erase j, (((pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) + u j * (pf (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) + u l * (pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l)))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))) =
      ∑ j ∈ E, ∑ l ∈ E.erase j, (pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))
        + ∑ M ∈ E, ∑ l ∈ E.erase M, u M * ((pf (h := S.h) D k (S.cls M) (inner ℝ (x i) (x M)) ⬝ᵥ F *ᵥ pb (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x M)) (inner ℝ (x i) (x l)) (inner ℝ (x M) (x l)))
        + ∑ j ∈ E, ∑ l ∈ E.erase j, u l * ((pb (h := S.h) D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ pf (h := S.h) D k (S.cls l) (inner ℝ (x i) (x l))) * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))) := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  beta_reduce
  rw [hP, hQ, hd, hF, ← hsw]
  ring


end D4Packing.MarkedBridge
