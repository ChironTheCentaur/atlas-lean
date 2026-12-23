/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Moved

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: a certificate given by data

The data of a certificate in the base form of the deposit (`checker/marked/marked.py`): integer
matrices `Q_k` (`k = 1, …, K`) on the labels `r`, `r′` for the random forms, and integer matrices
`F_{α,r,k}` (`k < n_{α,r}`) for the three-point forms of Lemma 4.4 (a), with degrees `D_α[r, s]`;
the matrices of the three-point forms are given on the anchor (`none`) and on the pairs
`(s, t)`, `t` the power of the block of the class `s`. `Υ` is the sum of the forms, and `G1`, `G2`,
`G3` its one-point, pair and triple parts.
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The data of the forms of a certificate. -/
structure FormData (C : Type) where
  /-- The number `K` of random forms. -/
  K : ℕ
  /-- `Q k`, on the labels `(r, false) = r` and `(r, true) = r′`, for `k = 1, …, K`. -/
  Q : ℕ → C × Bool → C × Bool → ℤ
  /-- The number of three-point forms of state `α` and class `r` (degrees `k < nr α r`). -/
  nr : Fin 2 → C → ℕ
  /-- The degrees `D_α[r, s]`. -/
  deg : Fin 2 → C → C → ℤ
  /-- `F_{α,r,k}` on the anchor (`none`) and the entries `(s, t)` of the blocks. -/
  F : Fin 2 → C → ℕ → Option (C × ℕ) → Option (C × ℕ) → ℤ

namespace FormData

variable (fd : FormData C)

/-- The index of an entry of `F_{α,r,k}` in the data. -/
def key {D : C → ℤ} {k : ℕ} : D4Packing.Engine.IdxA C D k → Option (C × ℕ)
  | Sum.inl _ => none
  | Sum.inr ⟨s, t⟩ => some (s, (t : ℕ))

/-- `Q_k` as a matrix on the labels of a system. -/
def Qm (S : System C ι) (k : ℕ) : Matrix S.Lab S.Lab ℝ := fun l l' => (fd.Q k l.1 l'.1 : ℝ)

/-- `F_{α,r,k}` as a matrix on its index set. -/
def Fm (α : Fin 2) (r : C) (k : ℕ) :
    Matrix (D4Packing.Engine.IdxA C (fd.deg α r) k) (D4Packing.Engine.IdxA C (fd.deg α r) k) ℝ :=
  fun i j => (fd.F α r k (key i) (key j) : ℝ)

/-- The list of the forms of the certificate. -/
noncomputable def terms (S : System C ι) : List ((ι → E4) → (ι → ℝ) → ℝ) :=
  ((List.range fd.K).map fun k => S.Grand (k + 1) (fd.Qm S (k + 1))) ++
    ([0, 1] : List (Fin 2)).flatMap fun α => (univ : Finset C).toList.flatMap fun r =>
      (List.range (fd.nr α r)).map fun k =>
        S.RootA r α k (fd.deg α r) (fd.Fm α r k) (fun _ => 1)

/-- `Υ`, the sum of the forms. -/
noncomputable def ups (S : System C ι) (x : ι → E4) (u : ι → ℝ) : ℝ :=
  ((fd.terms S).map fun t => t x u).sum

end FormData

/-! ## Dot products on the index sets of the three-point forms -/

theorem sum_idxA_qv {D : C → ℤ} {k : ℕ} (s : C) (y : ℝ) (g : D4Packing.Engine.IdxA C D k → ℝ) :
    ∑ i, qv D k s y i * g i =
      ∑ t : Fin (D4Packing.Engine.blen (D s) k), y ^ (t : ℕ) * g (Sum.inr ⟨s, t⟩) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [qv, zero_mul, sum_const_zero, zero_add]
  rw [sum_eq_single s]
  · simp
  · intro b _ hb
    refine sum_eq_zero fun t _ => ?_
    simp [Ne.symm hb]
  · simp

theorem sum_idxA_eA {D : C → ℤ} {k : ℕ} (g : D4Packing.Engine.IdxA C D k → ℝ) :
    ∑ i, D4Packing.Engine.eA (D := D) (k := k) (fun _ => 1) i * g i =
      ∑ t : Fin (if k = 0 then 1 else 0), g (Sum.inl t) := by
  rw [Fintype.sum_sum_type]
  simp [D4Packing.Engine.eA]

/-! ## The parts of `Υ` -/

/-- The weight `ω_α` at a mark `a` of class `r`: `1 − a/ū_r` for `α = 0`, `a` for `α = 1`. -/
noncomputable def om (S : System C ι) (α : Fin 2) (r : C) (a : ℝ) : ℝ :=
  if α = 0 then 1 - a / S.h r else a


namespace FormData

variable (fd : FormData C) (S : System C ι)

/-- The one-point part of `Υ` at a point of class `r` with mark `a`. -/
noncomputable def G1 (r : C) (a : ℝ) : ℝ :=
  ∑ k ∈ range fd.K, (a * fd.Q (k + 1) (r, true) (r, true)
      + (1 - a) * fd.Q (k + 1) (r, false) (r, false))
  + ∑ α : Fin 2, ∑ k ∈ range (fd.nr α r),
      if k = 0 then om S α r a * fd.F α r 0 none none else 0

/-- The pair part of `Υ` at an ordered pair of classes `(r, s)`, cosine `x`, marks `a`, `b`. -/
noncomputable def G2 (r s : C) (x a b : ℝ) : ℝ :=
  ∑ k ∈ range fd.K, D4Packing.Engine.Zk (k + 1) x *
      (a * fd.Q (k + 1) (r, true) (s, false) + b * fd.Q (k + 1) (r, false) (s, true)
        + (1 - a - b) * fd.Q (k + 1) (r, false) (s, false))
  + ∑ α : Fin 2, ∑ k ∈ range (fd.nr α r), om S α r a *
      (2 * (if k = 0 then ∑ t : Fin (D4Packing.Engine.blen (fd.deg α r s) 0),
          (fd.F α r 0 none (some (s, t)) : ℝ) * x ^ (t : ℕ) else 0)
        + (∑ t : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
            ∑ t' : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
              x ^ (t : ℕ) * (x ^ (t' : ℕ) * fd.F α r k (some (s, t)) (some (s, t'))))
          * (1 - x ^ 2) ^ k)

/-- The triple part of `Υ` at an ordered triple of classes, cosines `x_01`, `x_02`, `x_12` and
marks `a`, `b`, `d` (only the root's mark `a` enters). -/
noncomputable def G3 : Fn3 C := fun r s t X Y Z a _ _ =>
  ∑ α : Fin 2, ∑ k ∈ range (fd.nr α r), om S α r a *
    ((∑ t1 : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
        ∑ t2 : Fin (D4Packing.Engine.blen (fd.deg α r t) k),
          X ^ (t1 : ℕ) * (Y ^ (t2 : ℕ) * fd.F α r k (some (s, t1)) (some (t, t2))))
      * D4Packing.Engine.Hk k X Y Z)

end FormData

namespace FormData

variable (fd : FormData C)

theorem eFe (α : Fin 2) (r : C) (k : ℕ) :
    D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ fd.Fm α r k *ᵥ
        D4Packing.Engine.eA (fun _ => 1) = if k = 0 then (fd.F α r 0 none none : ℝ) else 0 := by
  simp only [dotProduct, mulVec]
  rw [sum_idxA_eA]
  simp_rw [mul_comm (fd.Fm α r k _ _)]
  simp_rw [sum_idxA_eA]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Fm, key]
  · have : (if k = 0 then 1 else 0) = 0 := by simp; omega
    simp only [Nat.pos_iff_ne_zero.mp hk, ↓reduceIte]
    rw [Fintype.sum_eq_zero]
    intro t; exact absurd t.2 (by simp [Nat.pos_iff_ne_zero.mp hk])

theorem eFq (α : Fin 2) (r : C) (k : ℕ) (s : C) (y : ℝ) :
    D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ fd.Fm α r k *ᵥ
        qv (fd.deg α r) k s y =
      if k = 0 then ∑ t : Fin (D4Packing.Engine.blen (fd.deg α r s) 0),
        (fd.F α r 0 none (some (s, t)) : ℝ) * y ^ (t : ℕ) else 0 := by
  simp only [dotProduct, mulVec]
  rw [sum_idxA_eA]
  simp_rw [mul_comm (fd.Fm α r k _ _)]
  simp_rw [sum_idxA_qv]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Fm, key, mul_comm]
  · simp only [Nat.pos_iff_ne_zero.mp hk, ↓reduceIte]
    rw [Fintype.sum_eq_zero]
    intro t; exact absurd t.2 (by simp [Nat.pos_iff_ne_zero.mp hk])

theorem qFq (α : Fin 2) (r : C) (k : ℕ) (s s' : C) (y y' : ℝ) :
    qv (fd.deg α r) k s y ⬝ᵥ fd.Fm α r k *ᵥ qv (fd.deg α r) k s' y' =
      ∑ t : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
        ∑ t' : Fin (D4Packing.Engine.blen (fd.deg α r s') k),
          y ^ (t : ℕ) * (y' ^ (t' : ℕ) * fd.F α r k (some (s, t)) (some (s', t'))) := by
  simp only [dotProduct, mulVec]
  rw [sum_idxA_qv]
  simp_rw [mul_comm (fd.Fm α r k _ _)]
  simp_rw [sum_idxA_qv]
  simp only [Fm, key, mul_sum]

end FormData

theorem list_sum_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

theorem list_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem list_fin2_sum (f : Fin 2 → ℝ) : (([0, 1] : List (Fin 2)).map f).sum = ∑ α, f α := by
  simp [Fin.sum_univ_two]

theorem sum2_finset_sum {α : Type} (s : Finset α) (f : α → ι → ι → ℝ) :
    ∑ a ∈ s, sum2 (f a) = sum2 (fun i j => ∑ a ∈ s, f a i j) := by
  unfold sum2; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [sum_comm]

theorem sum3_finset_sum {α : Type} (s : Finset α) (f : α → ι → ι → ι → ℝ) :
    ∑ a ∈ s, sum3 (f a) = sum3 (fun i j l => ∑ a ∈ s, f a i j l) := by
  unfold sum3; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun j _ => ?_; rw [sum_comm]

/-- Collapsing the sum over the classes `r` of terms that live at the class `c` only. -/
theorem collapse (c : C) (n : C → ℕ) (g : C → ℕ → ℝ) :
    ∑ r, ∑ k ∈ range (n r), (if c = r then g r k else 0) = ∑ k ∈ range (n c), g c k := by
  rw [sum_eq_single c]
  · exact sum_congr rfl fun k _ => by simp
  · intro r _ hr; exact sum_eq_zero fun k _ => by simp [Ne.symm hr]
  · simp

omit [Fintype C] [Fintype ι] in
theorem omega_eq (S : System C ι) (hpos : ∀ r, 0 < S.h r) (r : C) (u : ι → ℝ) (α : Fin 2)
    (i : ι) : D4Packing.Engine.omega S.h r u α i = om S α r (u i) := by
  unfold D4Packing.Engine.omega om
  simp [(hpos r).ne']

namespace FormData

variable (fd : FormData C)

theorem ups_eq_sum (S : System C ι) (x : ι → E4) (u : ι → ℝ) :
    fd.ups S x u = ∑ k ∈ range fd.K, S.Grand (k + 1) (fd.Qm S (k + 1)) x u +
      ∑ α : Fin 2, ∑ r, ∑ k ∈ range (fd.nr α r),
        S.RootA r α k (fd.deg α r) (fd.Fm α r k) (fun _ => 1) x u := by
  unfold ups terms
  rw [List.map_append, List.sum_append, list_sum_flatMap]
  congr 1
  · rw [List.map_map]; exact list_range_sum _ _
  · rw [list_fin2_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [list_sum_flatMap, Finset.sum_map_toList]
    refine sum_congr rfl fun r _ => ?_
    rw [List.map_map]; exact list_range_sum _ _

/-- **`Υ` over points.** For positive mark bounds, unit vectors and marks of sum `1`, `Υ` is the
sum of its one-point, pair and triple parts over the points, ordered pairs and ordered triples. -/
theorem ups_eq (S : System C ι) (hpos : ∀ r, 0 < S.h r) (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1)
    (u : ι → ℝ) (hu : ∑ i, u i = 1) :
    fd.ups S x u = ∑ i, fd.G1 S (S.cls i) (u i)
      + sum2 (fun i j => fd.G2 S (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j))
      + sum3 (at3 S (fd.G3 S) x u) := by
  have hxx : ∀ i, inner ℝ (x i) (x i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  rw [ups_eq_sum]
  simp_rw [grand_eq S hpos _ _ x u hu, rootA_eq S, hxx, D4Packing.Engine.Zk_one, mul_one,
    Hk_diag, omega_eq S hpos, sum_add_distrib, sum2_finset_sum, sum3_finset_sum]
  rw [sum_comm (s := range fd.K)]
  have h3 : (sum3 fun i j l => ∑ α : Fin 2, ∑ r, ∑ k ∈ range (fd.nr α r),
      if S.cls i = r then om S α r (u i) *
        (qv (fd.deg α r) k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ fd.Fm α r k *ᵥ
          qv (fd.deg α r) k (S.cls l) (inner ℝ (x i) (x l)) *
            D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l))
              (inner ℝ (x j) (x l))) else 0) = sum3 (at3 S (fd.G3 S) x u) := by
    congr 1; funext i j l
    unfold at3 G3
    refine sum_congr rfl fun α _ => ?_
    rw [collapse]
    simp only [qFq]
  have h2 : (sum2 fun i j => ∑ k ∈ range fd.K,
      (u i * fd.Qm S (k + 1) (mkd S hpos (S.cls i)) (S.plain (S.cls j)) +
        u j * fd.Qm S (k + 1) (S.plain (S.cls i)) (mkd S hpos (S.cls j)) +
        (1 - u i - u j) * fd.Qm S (k + 1) (S.plain (S.cls i)) (S.plain (S.cls j))) *
          D4Packing.Engine.Zk (k + 1) (inner ℝ (x i) (x j))) +
      (sum2 fun i j => ∑ α : Fin 2, ∑ r, ∑ k ∈ range (fd.nr α r),
        if S.cls i = r then om S α r (u i) *
          (2 * (D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ fd.Fm α r k *ᵥ
              qv (fd.deg α r) k (S.cls j) (inner ℝ (x i) (x j))) +
            qv (fd.deg α r) k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ fd.Fm α r k *ᵥ
              qv (fd.deg α r) k (S.cls j) (inner ℝ (x i) (x j)) *
                (1 - inner ℝ (x i) (x j) ^ 2) ^ k) else 0) =
      sum2 (fun i j => fd.G2 S (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j)) := by
    rw [← sum2_add]
    congr 1; funext i j
    unfold G2
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      simp only [Qm, mkd, System.marked, System.plain]; ring
    · refine sum_congr rfl fun α _ => ?_
      rw [collapse]
      simp only [eFq, qFq]
  have hr1 : ∀ α : Fin 2, ∑ r, ∑ k ∈ range (fd.nr α r), ∑ i, (if S.cls i = r then
      om S α r (u i) * (D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ
        fd.Fm α r k *ᵥ D4Packing.Engine.eA (fun _ => 1)) else 0) =
      ∑ i, ∑ k ∈ range (fd.nr α (S.cls i)),
        (if k = 0 then om S α (S.cls i) (u i) * fd.F α (S.cls i) 0 none none else 0) := by
    intro α
    have : ∀ r, ∑ k ∈ range (fd.nr α r), ∑ i, (if S.cls i = r then
        om S α r (u i) * (D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ
          fd.Fm α r k *ᵥ D4Packing.Engine.eA (fun _ => 1)) else 0) =
        ∑ i, ∑ k ∈ range (fd.nr α r), (if S.cls i = r then
          (if k = 0 then om S α r (u i) * fd.F α r 0 none none else 0) else 0) := by
      intro r; rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      rw [eFe]; split_ifs <;> simp
    rw [sum_congr rfl fun r _ => this r, sum_comm]
    exact sum_congr rfl fun i _ => collapse (S.cls i) (fd.nr α) _
  have h1 : (∑ y, ∑ k ∈ range fd.K,
      u y * fd.Qm S (k + 1) (mkd S hpos (S.cls y)) (mkd S hpos (S.cls y)) +
      ∑ k ∈ range fd.K, ∑ i, (1 - u i) * fd.Qm S (k + 1) (S.plain (S.cls i)) (S.plain (S.cls i)))
      + ∑ α : Fin 2, ∑ r, ∑ k ∈ range (fd.nr α r), ∑ i, (if S.cls i = r then
        om S α r (u i) * (D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ
          fd.Fm α r k *ᵥ D4Packing.Engine.eA (fun _ => 1)) else 0) =
      ∑ i, fd.G1 S (S.cls i) (u i) := by
    rw [sum_congr rfl fun α _ => hr1 α, sum_comm (s := range fd.K),
      sum_comm (s := univ (α := Fin 2)), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold G1
    rw [← sum_add_distrib]
    congr 1
  rw [← h1, ← h2, ← h3]; ring

end FormData

end D4Packing.MarkedBridge
