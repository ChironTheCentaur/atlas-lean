/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Rows

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the rows are affine in the marks

The charts of `Charts.lean` need the rows to be affine in the marks. `AffP` and `AffT` say so for
pair and triple rows; they are closed under sums and constant multiples, and the parts `G2`, `G3`
of `Υ`, the main rows and the moved terms (with affine flows) have them.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype ι]

/-- A pair row affine in its marks. -/
def AffP (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A B1 B2 : ℝ → ℝ, ∀ y a b, f y a b = A y + B1 y * a + B2 y * b

/-- A triple row affine in its marks. -/
def AffT (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A B0 B1 B2 : ℝ → ℝ → ℝ → ℝ, ∀ X Y Z a b d,
    f X Y Z a b d = A X Y Z + B0 X Y Z * a + B1 X Y Z * b + B2 X Y Z * d

namespace AffP

theorem add {f g : ℝ → ℝ → ℝ → ℝ} (hf : AffP f) (hg : AffP g) :
    AffP (fun y a b => f y a b + g y a b) := by
  obtain ⟨A, B, D, h⟩ := hf
  obtain ⟨A', B', D', h'⟩ := hg
  exact ⟨fun y => A y + A' y, fun y => B y + B' y, fun y => D y + D' y,
    fun y a b => by dsimp only; rw [h, h']; ring⟩

theorem const_mul (c : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : AffP f) : AffP (fun y a b => c * f y a b) := by
  obtain ⟨A, B, D, h⟩ := hf
  exact ⟨fun y => c * A y, fun y => c * B y, fun y => c * D y,
    fun y a b => by dsimp only; rw [h]; ring⟩

theorem swap {f : ℝ → ℝ → ℝ → ℝ} (hf : AffP f) : AffP (fun y a b => f y b a) := by
  obtain ⟨A, B, D, h⟩ := hf
  exact ⟨A, D, B, fun y a b => by dsimp only; rw [h]; ring⟩

theorem sum {α : Type} (s : Finset α) (g : α → ℝ → ℝ → ℝ → ℝ) (hg : ∀ k ∈ s, AffP (g k)) :
    AffP (fun y a b => ∑ k ∈ s, g k y a b) := by
  choose! A B D h using hg
  exact ⟨fun y => ∑ k ∈ s, A k y, fun y => ∑ k ∈ s, B k y, fun y => ∑ k ∈ s, D k y,
    fun y a b => by
      dsimp only
      rw [sum_congr rfl fun k hk => h k hk y a b, sum_add_distrib, sum_add_distrib, sum_mul,
        sum_mul]⟩

theorem list_sum {α : Type} (L : List α) (g : α → ℝ → ℝ → ℝ → ℝ) (hg : ∀ k ∈ L, AffP (g k)) :
    AffP (fun y a b => (L.map fun k => g k y a b).sum) := by
  induction L with
  | nil => exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun y a b => by simp⟩
  | cons k L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add (hg k (by simp)) (ih fun k' hk' => hg k' (by simp [hk']))

end AffP

namespace AffT

theorem add {f g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hf : AffT f) (hg : AffT g) :
    AffT (fun X Y Z a b d => f X Y Z a b d + g X Y Z a b d) := by
  obtain ⟨A, B0, B1, B2, h⟩ := hf
  obtain ⟨A', B0', B1', B2', h'⟩ := hg
  exact ⟨fun X Y Z => A X Y Z + A' X Y Z, fun X Y Z => B0 X Y Z + B0' X Y Z,
    fun X Y Z => B1 X Y Z + B1' X Y Z, fun X Y Z => B2 X Y Z + B2' X Y Z,
    fun X Y Z a b d => by dsimp only; rw [h, h']; ring⟩

theorem const_mul (c : ℝ) {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hf : AffT f) :
    AffT (fun X Y Z a b d => c * f X Y Z a b d) := by
  obtain ⟨A, B0, B1, B2, h⟩ := hf
  exact ⟨fun X Y Z => c * A X Y Z, fun X Y Z => c * B0 X Y Z, fun X Y Z => c * B1 X Y Z,
    fun X Y Z => c * B2 X Y Z, fun X Y Z a b d => by dsimp only; rw [h]; ring⟩

theorem neg {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hf : AffT f) :
    AffT (fun X Y Z a b d => -f X Y Z a b d) := by
  have := const_mul (-1) hf
  simpa using this

theorem sub {f g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hf : AffT f) (hg : AffT g) :
    AffT (fun X Y Z a b d => f X Y Z a b d - g X Y Z a b d) := by
  have := add hf (neg hg)
  simpa [sub_eq_add_neg] using this

theorem list_sum {α : Type} (L : List α) (g : α → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hg : ∀ k ∈ L, AffT (g k)) :
    AffT (fun X Y Z a b d => (L.map fun k => g k X Y Z a b d).sum) := by
  induction L with
  | nil => exact ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
      fun _ _ _ _ _ _ => by simp⟩
  | cons k L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add (hg k (by simp)) (ih fun k' hk' => hg k' (by simp [hk']))

/-- A function of one cosine and two of the marks, affine in them, is affine. -/
theorem of_side (g : ℝ → ℝ → ℝ → ℝ) (hg : AffP g) (e : Fin 3) :
    AffT (fun X Y Z a b d => g (![X, Y, Z] e) (![a, a, b] e) (![b, d, d] e)) := by
  obtain ⟨A, B, D, h⟩ := hg
  fin_cases e
  · exact ⟨fun X _ _ => A X, fun X _ _ => B X, fun X _ _ => D X, fun _ _ _ => 0,
      fun X Y Z a b d => by simp [h]⟩
  · exact ⟨fun _ Y _ => A Y, fun _ Y _ => B Y, fun _ _ _ => 0, fun _ Y _ => D Y,
      fun X Y Z a b d => by simp [h]⟩
  · exact ⟨fun _ _ Z => A Z, fun _ _ _ => 0, fun _ _ Z => B Z, fun _ _ Z => D Z,
      fun X Y Z a b d => by simp [h]⟩

end AffT

namespace FormData

variable (fd : FormData C) (S : System C ι)

omit [Fintype ι] in
theorem om_affP (α : Fin 2) (r : C) (K : ℝ → ℝ) :
    AffP (fun y a _ => om S α r a * K y) := by
  by_cases h : α = 0
  · exact ⟨K, fun y => -K y / S.h r, fun _ => 0, fun y a b => by simp [om, h]; ring⟩
  · exact ⟨fun _ => 0, K, fun _ => 0, fun y a b => by simp [om, h]; ring⟩

omit [Fintype ι] in
theorem G2_affP (r s : C) : AffP (fd.G2 S r s) := by
  unfold G2
  refine AffP.add (AffP.sum _ _ fun k _ => ?_) (AffP.sum _ _ fun α _ =>
    AffP.sum _ _ fun k _ => om_affP S α r _)
  exact ⟨fun y => D4Packing.Engine.Zk (k + 1) y * fd.Q (k + 1) (r, false) (s, false),
    fun y => D4Packing.Engine.Zk (k + 1) y * (fd.Q (k + 1) (r, true) (s, false)
      - fd.Q (k + 1) (r, false) (s, false)),
    fun y => D4Packing.Engine.Zk (k + 1) y * (fd.Q (k + 1) (r, false) (s, true)
      - fd.Q (k + 1) (r, false) (s, false)), fun y a b => by ring⟩

omit [Fintype ι] in
theorem om_sum_aff (r : C) (s : Fin 2 → Finset ℕ) (K : Fin 2 → ℕ → ℝ) (a : ℝ) :
    ∑ α : Fin 2, ∑ k ∈ s α, om S α r a * K α k =
      ∑ α : Fin 2, ∑ k ∈ s α, om S α r 0 * K α k
        + a * (∑ α : Fin 2, ∑ k ∈ s α, om S α r 1 * K α k
          - ∑ α : Fin 2, ∑ k ∈ s α, om S α r 0 * K α k) := by
  have e : ∀ (α : Fin 2) (k : ℕ),
      om S α r a * K α k = om S α r 0 * K α k + a * (om S α r 1 * K α k - om S α r 0 * K α k) := by
    intro α k; by_cases hα : α = 0 <;> simp [om, hα]; ring
  simp only [e, sum_add_distrib, mul_sum, mul_sub, sum_sub_distrib]

omit [Fintype ι] in
/-- `G3` is affine in the root's mark and does not see the other two. -/
theorem G3_aff (r s t : C) : ∃ K0 K1 : ℝ → ℝ → ℝ → ℝ, ∀ X Y Z a b d,
    fd.G3 S r s t X Y Z a b d = K0 X Y Z + K1 X Y Z * a := by
  refine ⟨fun X Y Z => fd.G3 S r s t X Y Z 0 0 0,
    fun X Y Z => fd.G3 S r s t X Y Z 1 0 0 - fd.G3 S r s t X Y Z 0 0 0, fun X Y Z a b d => ?_⟩
  unfold G3
  beta_reduce
  rw [mul_comm _ a]
  exact om_sum_aff S r (fun α => range (fd.nr α r)) (fun α k =>
    (∑ t1 : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
        ∑ t2 : Fin (D4Packing.Engine.blen (fd.deg α r t) k),
          X ^ (t1 : ℕ) * (Y ^ (t2 : ℕ) * fd.F α r k (some (s, t1)) (some (t, t2))))
      * D4Packing.Engine.Hk k X Y Z) a

end FormData

/-! ## The rows -/

/-- The main pair rows are affine in the marks. -/
theorem mainP_affP (S : System C ι) (G2 : C → C → ℝ → ℝ → ℝ → ℝ) (hG : ∀ r s, AffP (G2 r s))
    (r s : C) : AffP (mainP S G2 r s) :=
  AffP.const_mul _ (AffP.add (hG r s) (AffP.swap (hG s r)))

omit [Fintype ι] in
/-- The moved terms of a pair row are affine in the marks when the flows are. -/
theorem movP_affP (M : MoveData C) (hfl : ∀ t p, AffP (M.flow t p)) (p : C × C) :
    AffP (M.movP p) := by
  unfold MoveData.movP
  refine AffP.add (AffP.add ?_ ?_) (AffP.list_sum _ _ fun t _ => AffP.const_mul _ (hfl t p))
  · by_cases h : p.1 = p.2
    · exact ⟨fun _ => 0, fun _ => M.share p.1 p / 2, fun _ => M.share p.1 p / 2,
        fun y a b => by simp only [h, ↓reduceIte]; ring⟩
    · exact ⟨fun _ => 0, fun _ => M.share p.1 p, fun _ => M.share p.2 p,
        fun y a b => by simp only [h, ↓reduceIte]; ring⟩
  · exact ⟨fun y => M.edge p y, fun y => -M.edge p y, fun y => -M.edge p y,
      fun y a b => by ring⟩

/-- A term of the main triple rows is affine in the marks. -/
theorem termσ_affT (G3 : Fn3 C)
    (hG : ∀ r s t, ∃ K0 K1 : ℝ → ℝ → ℝ → ℝ, ∀ X Y Z a b d,
      G3 r s t X Y Z a b d = K0 X Y Z + K1 X Y Z * a)
    (r s t : C) (σ : Fin 3 × Fin 3 × Fin 3) :
    AffT (fun X Y Z A B D => termσ G3 r s t X Y Z A B D σ) := by
  obtain ⟨K0, K1, h⟩ := hG (![r, s, t] σ.1) (![r, s, t] σ.2.1) (![r, s, t] σ.2.2)
  let k0 : ℝ → ℝ → ℝ → ℝ := fun X Y Z => K0 (sd3 X Y Z σ.1 σ.2.1) (sd3 X Y Z σ.1 σ.2.2)
    (sd3 X Y Z σ.2.1 σ.2.2)
  let k1 : ℝ → ℝ → ℝ → ℝ := fun X Y Z => K1 (sd3 X Y Z σ.1 σ.2.1) (sd3 X Y Z σ.1 σ.2.2)
    (sd3 X Y Z σ.2.1 σ.2.2)
  refine ⟨k0, fun X Y Z => if σ.1 = 0 then k1 X Y Z else 0,
    fun X Y Z => if σ.1 = 1 then k1 X Y Z else 0, fun X Y Z => if σ.1 = 2 then k1 X Y Z else 0,
    fun X Y Z A B D => ?_⟩
  unfold termσ
  dsimp only
  rw [h]
  rcases σ with ⟨i, j, l⟩
  fin_cases i <;> simp [k0, k1]

/-- The main triple rows are affine in the marks. -/
theorem mainT_affT (S : System C ι) (G3 : Fn3 C)
    (hG : ∀ r s t, ∃ K0 K1 : ℝ → ℝ → ℝ → ℝ, ∀ X Y Z a b d,
      G3 r s t X Y Z a b d = K0 X Y Z + K1 X Y Z * a)
    (r s t : C) : AffT (mainT S G3 r s t) :=
  AffT.const_mul _ (AffT.list_sum perms3 (fun σ X Y Z A B D => termσ G3 r s t X Y Z A B D σ)
    fun σ _ => termσ_affT G3 hG r s t σ)

/-- The moved terms of a triple row are affine in the marks when the flows are. -/
theorem movT_affT (M : MoveData C) (S : System C ι) (hfl : ∀ t p, AffP (M.flow t p))
    (t : C × C × C) : AffT (M.movT S t) := by
  have side : ∀ (e : Fin 3) (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (i j l : Fin 3),
      (∀ X Y Z a b d, g X Y Z a b d = M.sideTerm S t e (![X, Y, Z] e) (![a, b, d] i)
        (![a, b, d] j) (![a, b, d] l)) → AffT g := by
    intro e g i j l hg
    obtain ⟨A, B, D, h⟩ := hfl t (sideT t e)
    set k := ncl S.cls (thirdT t e) - ind ((sideT t e).1 = thirdT t e)
      - ind ((sideT t e).2 = thirdT t e)
    set c := cntS t (sideT t e)
    have e1 : ∀ X Y Z a b d, g X Y Z a b d = (A (![X, Y, Z] e) + B (![X, Y, Z] e) * ![a, b, d] i
        + D (![X, Y, Z] e) * ![a, b, d] j) / c
          + k * M.edge (sideT t e) (![X, Y, Z] e) / c * ![a, b, d] l := by
      intro X Y Z a b d
      rw [hg, MoveData.sideTerm, h]
      ring
    have lin : ∀ (q : Fin 3) (K : ℝ → ℝ → ℝ → ℝ),
        AffT (fun X Y Z a b d => K X Y Z * ![a, b, d] q) := by
      intro q K
      fin_cases q
      · exact ⟨fun _ _ _ => 0, K, fun _ _ _ => 0, fun _ _ _ => 0, fun X Y Z a b d => by simp⟩
      · exact ⟨fun _ _ _ => 0, fun _ _ _ => 0, K, fun _ _ _ => 0, fun X Y Z a b d => by simp⟩
      · exact ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, K, fun X Y Z a b d => by simp⟩
    have hsum := AffT.add (AffT.add (AffT.add
      (⟨fun X Y Z => A (![X, Y, Z] e) / c, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
        fun X Y Z a b d => by ring⟩ : AffT fun X Y Z a b d => A (![X, Y, Z] e) / c)
      (lin i fun X Y Z => B (![X, Y, Z] e) / c)) (lin j fun X Y Z => D (![X, Y, Z] e) / c))
      (lin l fun X Y Z => k * M.edge (sideT t e) (![X, Y, Z] e) / c)
    obtain ⟨A', B0, B1, B2, h'⟩ := hsum
    exact ⟨A', B0, B1, B2, fun X Y Z a b d => by rw [e1, ← h']; ring⟩
  unfold MoveData.movT
  refine AffT.sub (AffT.neg ?_) (AffT.add (AffT.add (side 0 _ 0 1 2 fun _ _ _ _ _ _ => rfl)
    (side 1 _ 0 2 1 fun _ _ _ _ _ _ => rfl)) (side 2 _ 1 2 0 fun _ _ _ _ _ _ => rfl))
  exact ⟨fun _ _ _ => 0, fun _ _ _ => M.marg t t.1 / cntC t t.1,
    fun _ _ _ => M.marg t t.2.1 / cntC t t.2.1, fun _ _ _ => M.marg t t.2.2 / cntC t t.2.2,
    fun X Y Z a b d => by ring⟩

end D4Packing.MarkedBridge
