/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.RootB

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: forms of Lemma 4.4 (b) given by data

The deposit's `pair_28_20_n22_m5.py` adds to the base form the fields `augdeg` and `extra`: for
each root class `r`, integer matrices `F′_{r,k}` (`k ≤ max D′[r]`) on the anchor (`k = 0` only),
the blocks of the classes and the further block of the marked point. `RootBData` holds them with
degrees `degB r s` (the further block of `s` has the same powers as the block of `s`; a shorter
block of the deposit is this one with zero rows and columns). The weight is `1` at every root.

`G1R`, `G2R`, `G3R` are the one-point, pair and triple parts of the sum `upsR` of these forms
(`upsR_eq`): the pair part is affine in the neighbour's mark, the triple part in the marks of both
neighbours.
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The data of the forms of Lemma 4.4 (b) of a certificate. -/
structure RootBData (C : Type) where
  /-- The number of forms of root class `r` (orders `k < nb r`). -/
  nb : C → ℕ
  /-- The degrees `D′[r, s]`. -/
  degB : C → C → ℤ
  /-- `F′_{r,k}` on the anchor (`none`), the block entries `(false, s, t)` and the further block
  entries `(true, s, t)`. -/
  FB : C → ℕ → Option (Bool × C × ℕ) → Option (Bool × C × ℕ) → ℤ

/-- The index of an entry of `F′_{r,k}` in the data. -/
def keyB {h : C → ℝ} {D : C → ℤ} {k : ℕ} : D4Packing.Engine.IdxB C h D k → Option (Bool × C × ℕ)
  | Sum.inl _ => none
  | Sum.inr (Sum.inl ⟨s, t⟩) => some (false, s, (t : ℕ))
  | Sum.inr (Sum.inr ⟨s, t⟩) => some (true, s.1, (t : ℕ))

namespace RootBData

variable (rb : RootBData C)

/-- `F′_{r,k}` as a matrix on its index set. -/
def FBm (S : System C ι) (r : C) (k : ℕ) :
    Matrix (D4Packing.Engine.IdxB C S.h (rb.degB r) k) (D4Packing.Engine.IdxB C S.h (rb.degB r) k) ℝ :=
  fun i j => (rb.FB r k (keyB i) (keyB j) : ℝ)

/-- The list of the forms of Lemma 4.4 (b) of the certificate. -/
noncomputable def termsR (S : System C ι) : List ((ι → E4) → (ι → ℝ) → ℝ) :=
  (univ : Finset C).toList.flatMap fun r =>
    (List.range (rb.nb r)).map fun k => S.RootB r k (rb.degB r) (rb.FBm S r k) (fun _ => 1)

/-- Their sum. -/
noncomputable def upsR (S : System C ι) (x : ι → E4) (u : ι → ℝ) : ℝ :=
  ((rb.termsR S).map fun t => t x u).sum

/-- The one-point part at a point of class `r`. -/
noncomputable def G1R (r : C) : ℝ :=
  ∑ k ∈ range (rb.nb r), if k = 0 then (rb.FB r 0 none none : ℝ) else 0

/-- The part of a block pair `(β, s), (β', s')` of `F′_{r,k}` at the cosines `X`, `Y`. -/
noncomputable def blk (r : C) (k : ℕ) (β : Bool) (s : C) (β' : Bool) (s' : C) (X Y : ℝ) : ℝ :=
  ∑ t1 : Fin (D4Packing.Engine.blen (rb.degB r s) k),
    ∑ t2 : Fin (D4Packing.Engine.blen (rb.degB r s') k),
      X ^ (t1 : ℕ) * (Y ^ (t2 : ℕ) * rb.FB r k (some (β, s, t1)) (some (β', s', t2)))

/-- The anchor row of a block `(β, s)` of `F′_{r,0}` at the cosine `X`. -/
noncomputable def anc (r : C) (β : Bool) (s : C) (X : ℝ) : ℝ :=
  ∑ t : Fin (D4Packing.Engine.blen (rb.degB r s) 0), (rb.FB r 0 none (some (β, s, t)) : ℝ) * X ^ (t : ℕ)

/-- The pair part at an ordered pair of classes `(r, s)`, cosine `x` and the neighbour's mark `b`. -/
noncomputable def G2R (S : System C ι) (r s : C) (x b : ℝ) : ℝ :=
  ∑ k ∈ range (rb.nb r),
    ((2 * (if k = 0 then rb.anc r false s x else 0) + rb.blk r k false s false s x x * (1 - x ^ 2) ^ k)
      + b * (if 0 < S.h s then
          2 * (if k = 0 then rb.anc r true s x else 0)
            + (rb.blk r k false s true s x x + rb.blk r k true s false s x x
                + rb.blk r k true s true s x x) * (1 - x ^ 2) ^ k else 0))

/-- The triple part at an ordered triple of classes `(r, s, t)`, cosines `X = x_ij`, `Y = x_il`,
`Z = x_jl` and the neighbours' marks `b`, `d`. -/
noncomputable def G3R (S : System C ι) (r s t : C) (X Y Z b d : ℝ) : ℝ :=
  ∑ k ∈ range (rb.nb r),
    (rb.blk r k false s false t X Y + b * (if 0 < S.h s then rb.blk r k true s false t X Y else 0)
      + d * (if 0 < S.h t then rb.blk r k false s true t X Y else 0)) * D4Packing.Engine.Hk k X Y Z

end RootBData

/-! ## Dot products on the index sets of the forms (b) -/

theorem sum_idxB_pb {h : C → ℝ} {D : C → ℤ} {k : ℕ} (s : C) (y : ℝ)
    (g : D4Packing.Engine.IdxB C h D k → ℝ) :
    ∑ z, pb (h := h) D k s y z * g z =
      ∑ t : Fin (D4Packing.Engine.blen (D s) k), y ^ (t : ℕ) * g (Sum.inr (Sum.inl ⟨s, t⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [pb, zero_mul, sum_const_zero, zero_add, add_zero]
  rw [sum_eq_single s]
  · simp
  · intro b _ hb
    refine sum_eq_zero fun t _ => ?_
    simp [Ne.symm hb]
  · simp

theorem sum_idxB_pf {h : C → ℝ} {D : C → ℤ} {k : ℕ} (s : C) (y : ℝ)
    (g : D4Packing.Engine.IdxB C h D k → ℝ) :
    ∑ z, pf (h := h) D k s y z * g z =
      if hs : 0 < h s then ∑ t : Fin (D4Packing.Engine.blen (D s) k),
        y ^ (t : ℕ) * g (Sum.inr (Sum.inr ⟨⟨s, hs⟩, t⟩)) else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [pf, zero_mul, sum_const_zero, zero_add]
  rw [Fintype.sum_sigma]
  by_cases hs : 0 < h s
  · simp only [hs, ↓reduceDIte]
    rw [sum_eq_single (⟨s, hs⟩ : {s : C // 0 < h s})]
    · simp
    · intro b _ hb
      refine sum_eq_zero fun t _ => ?_
      have : s ≠ b.1 := fun e => hb (Subtype.ext e.symm)
      simp [this]
    · simp
  · simp only [hs, ↓reduceDIte]
    refine sum_eq_zero fun b _ => sum_eq_zero fun t _ => ?_
    have : s ≠ b.1 := fun e => hs (e ▸ b.2)
    simp [this]

theorem sum_idxB_eB {h : C → ℝ} {D : C → ℤ} {k : ℕ} (a : Fin (if k = 0 then 1 else 0) → ℝ)
    (g : D4Packing.Engine.IdxB C h D k → ℝ) :
    ∑ z, D4Packing.Engine.eB (h := h) (D := D) a z * g z = ∑ t, a t * g (Sum.inl t) := by
  rw [Fintype.sum_sum_type]
  simp [D4Packing.Engine.eB]

namespace RootBData

variable (rb : RootBData C) (S : System C ι)

omit [Fintype ι] in
theorem eFe (r : C) (k : ℕ) :
    D4Packing.Engine.eB (h := S.h) (D := rb.degB r) (k := k) (fun _ => 1) ⬝ᵥ rb.FBm S r k *ᵥ
        D4Packing.Engine.eB (fun _ => 1) = if k = 0 then (rb.FB r 0 none none : ℝ) else 0 := by
  simp only [dotProduct, mulVec]
  rw [sum_idxB_eB]
  simp_rw [mul_comm (rb.FBm S r k _ _)]
  simp_rw [sum_idxB_eB]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [FBm, keyB]
  · simp only [Nat.pos_iff_ne_zero.mp hk, ↓reduceIte]
    rw [Fintype.sum_eq_zero]
    intro t; exact absurd t.2 (by simp [Nat.pos_iff_ne_zero.mp hk])

omit [Fintype ι] in
theorem eFpb (r : C) (k : ℕ) (s : C) (y : ℝ) :
    D4Packing.Engine.eB (h := S.h) (D := rb.degB r) (k := k) (fun _ => 1) ⬝ᵥ rb.FBm S r k *ᵥ
        pb (rb.degB r) k s y = if k = 0 then rb.anc r false s y else 0 := by
  simp only [dotProduct, mulVec]
  rw [sum_idxB_eB]
  simp_rw [mul_comm (rb.FBm S r k _ _)]
  simp_rw [sum_idxB_pb]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [FBm, keyB, anc, mul_comm]
  · simp only [Nat.pos_iff_ne_zero.mp hk, ↓reduceIte]
    rw [Fintype.sum_eq_zero]
    intro t; exact absurd t.2 (by simp [Nat.pos_iff_ne_zero.mp hk])

omit [Fintype ι] in
theorem eFpf (r : C) (k : ℕ) (s : C) (y : ℝ) :
    D4Packing.Engine.eB (h := S.h) (D := rb.degB r) (k := k) (fun _ => 1) ⬝ᵥ rb.FBm S r k *ᵥ
        pf (rb.degB r) k s y =
      if 0 < S.h s then (if k = 0 then rb.anc r true s y else 0) else 0 := by
  simp only [dotProduct, mulVec]
  rw [sum_idxB_eB]
  simp_rw [mul_comm (rb.FBm S r k _ _)]
  simp_rw [sum_idxB_pf]
  by_cases hs : 0 < S.h s
  · simp only [hs, ↓reduceDIte, ↓reduceIte]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [FBm, keyB, anc, mul_comm]
    · simp only [Nat.pos_iff_ne_zero.mp hk, ↓reduceIte]
      rw [Fintype.sum_eq_zero]
      intro t; exact absurd t.2 (by simp [Nat.pos_iff_ne_zero.mp hk])
  · simp [hs]

omit [Fintype ι] in
theorem pbFpb (r : C) (k : ℕ) (s s' : C) (y y' : ℝ) :
    pb (h := S.h) (rb.degB r) k s y ⬝ᵥ rb.FBm S r k *ᵥ pb (rb.degB r) k s' y' =
      rb.blk r k false s false s' y y' := by
  simp only [dotProduct, mulVec]
  rw [sum_idxB_pb]
  simp_rw [mul_comm (rb.FBm S r k _ _)]
  simp_rw [sum_idxB_pb]
  simp only [FBm, keyB, blk, mul_sum]

omit [Fintype ι] in
theorem pfFpb (r : C) (k : ℕ) (s s' : C) (y y' : ℝ) :
    pf (h := S.h) (rb.degB r) k s y ⬝ᵥ rb.FBm S r k *ᵥ pb (rb.degB r) k s' y' =
      if 0 < S.h s then rb.blk r k true s false s' y y' else 0 := by
  simp only [dotProduct, mulVec]
  rw [sum_idxB_pf]
  simp_rw [mul_comm (rb.FBm S r k _ _)]
  simp_rw [sum_idxB_pb]
  by_cases hs : 0 < S.h s
  · simp only [hs, ↓reduceDIte, ↓reduceIte, FBm, keyB, blk, mul_sum]
  · simp [hs]

omit [Fintype ι] in
theorem pbFpf (r : C) (k : ℕ) (s s' : C) (y y' : ℝ) :
    pb (h := S.h) (rb.degB r) k s y ⬝ᵥ rb.FBm S r k *ᵥ pf (rb.degB r) k s' y' =
      if 0 < S.h s' then rb.blk r k false s true s' y y' else 0 := by
  simp only [dotProduct, mulVec]
  rw [sum_idxB_pb]
  simp_rw [mul_comm (rb.FBm S r k _ _)]
  simp_rw [sum_idxB_pf]
  by_cases hs : 0 < S.h s'
  · simp only [hs, ↓reduceDIte, ↓reduceIte, FBm, keyB, blk, mul_sum]
  · simp [hs]

omit [Fintype ι] in
theorem pfFpf (r : C) (k : ℕ) (s : C) (y y' : ℝ) :
    pf (h := S.h) (rb.degB r) k s y ⬝ᵥ rb.FBm S r k *ᵥ pf (rb.degB r) k s y' =
      if 0 < S.h s then rb.blk r k true s true s y y' else 0 := by
  simp only [dotProduct, mulVec]
  rw [sum_idxB_pf]
  simp_rw [mul_comm (rb.FBm S r k _ _)]
  simp_rw [sum_idxB_pf]
  by_cases hs : 0 < S.h s
  · simp only [hs, ↓reduceDIte, ↓reduceIte, FBm, keyB, blk, mul_sum]
  · simp [hs]

end RootBData

namespace RootBData

variable (rb : RootBData C) (S : System C ι)

theorem upsR_eq_sum (x : ι → E4) (u : ι → ℝ) :
    rb.upsR S x u = ∑ r, ∑ k ∈ range (rb.nb r),
      S.RootB r k (rb.degB r) (rb.FBm S r k) (fun _ => 1) x u := by
  unfold upsR termsR
  rw [list_sum_flatMap, Finset.sum_map_toList]
  refine sum_congr rfl fun r _ => ?_
  rw [List.map_map]; exact list_range_sum _ _

/-- **The forms (b) over points.** For unit vectors and marks with `Σ_{ū_{r_M} > 0} u_M = 1`,
`upsR` is the sum of its one-point, pair and triple parts. -/
theorem upsR_eq (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (u : ι → ℝ)
    (hU : ∑ M ∈ univ.filter (fun M => 0 < S.h (S.cls M)), u M = 1) :
    rb.upsR S x u = ∑ i, rb.G1R (S.cls i)
      + sum2 (fun i j => rb.G2R S (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u j))
      + sum3 (fun i j l => rb.G3R S (S.cls i) (S.cls j) (S.cls l) (inner ℝ (x i) (x j))
          (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)) (u j) (u l)) := by
  have hxx : ∀ i, inner ℝ (x i) (x i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  rw [upsR_eq_sum]
  simp_rw [rootB_eq S _ _ _ _ _ x u hU, hxx, Hk_diag, sum_add_distrib, sum2_finset_sum,
    sum3_finset_sum]
  congr 1
  congr 1
  · rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [collapse]
    unfold G1R
    refine sum_congr rfl fun k _ => ?_
    rw [eFe]
  · congr 1; funext i j
    rw [collapse]
    unfold G2R
    refine sum_congr rfl fun k _ => ?_
    rw [eFpb, eFpf, pbFpb, pbFpf, pfFpb, pfFpf]
    by_cases hs : 0 < S.h (S.cls j) <;> simp only [hs, ↓reduceIte] <;> ring
  · congr 1; funext i j l
    rw [collapse]
    unfold G3R
    refine sum_congr rfl fun k _ => ?_
    rw [pbFpb, pfFpb, pbFpf]

end RootBData

end D4Packing.MarkedBridge
