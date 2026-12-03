/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.StrongSzegoKreinAlgebra
public import Mathlib.Analysis.Complex.AbsMax

/-!

# The Fredholm–Szegő identity (work in progress)

-/

@[expose] public section

open scoped ENNReal
open Filter Topology

namespace StatMech.Onsager.Szego

/-- Row and column `ℓ¹` sums of an infinite matrix bounded by `a`. -/
def RCBdd (A : ℕ → ℕ → ℂ) (a : ℝ≥0∞) : Prop :=
  (∀ i, ∑' j, ‖A i j‖ₑ ≤ a) ∧ ∀ j, ∑' i, ‖A i j‖ₑ ≤ a

/-- Infinite matrices with uniformly bounded row and column `ℓ¹` sums. -/
def IsRC (A : ℕ → ℕ → ℂ) : Prop := ∃ a, a ≠ ∞ ∧ RCBdd A a

/-- The matrix product `(A B)_{ij} = ∑_k A_{ik} B_{kj}`. -/
noncomputable def imul (A B : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun i j => ∑' k, A i k * B k j

lemma RCBdd.entry {A : ℕ → ℕ → ℂ} {a : ℝ≥0∞} (h : RCBdd A a) (i j : ℕ) : ‖A i j‖ₑ ≤ a :=
  (le_tsum (fun j => ‖A i j‖ₑ) j).trans (h.1 i)

lemma RCBdd.transpose {A : ℕ → ℕ → ℂ} {a : ℝ≥0∞} (h : RCBdd A a) :
    RCBdd (fun i j => A j i) a := ⟨h.2, h.1⟩

lemma RCBdd.mono {A : ℕ → ℕ → ℂ} {a b : ℝ≥0∞} (h : RCBdd A a) (hab : a ≤ b) : RCBdd A b :=
  ⟨fun i => (h.1 i).trans hab, fun j => (h.2 j).trans hab⟩

lemma tsum_eNorm_mul_le {A B : ℕ → ℕ → ℂ} {b : ℝ≥0∞} (hB : RCBdd B b) (i j : ℕ) :
    ∑' k, ‖A i k * B k j‖ₑ ≤ (∑' k, ‖A i k‖ₑ) * b := by
  simp_rw [eNorm_mul]
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun k => by gcongr; exact hB.entry k j

lemma summable_mul_row {A B : ℕ → ℕ → ℂ} {a b : ℝ≥0∞} (hA : RCBdd A a) (hB : RCBdd B b)
    (ha : a ≠ ∞) (hb : b ≠ ∞) (i j : ℕ) : Summable fun k => A i k * B k j :=
  Summable.of_eNorm <| ne_top_of_le_ne_top (ENNReal.mul_ne_top ha hb)
    ((tsum_eNorm_mul_le hB i j).trans (by gcongr; exact hA.1 i))

lemma RCBdd.mul {A B : ℕ → ℕ → ℂ} {a b : ℝ≥0∞} (hA : RCBdd A a) (hB : RCBdd B b) :
    RCBdd (imul A B) (a * b) := by
  constructor
  · intro i
    calc ∑' j, ‖imul A B i j‖ₑ ≤ ∑' j, ∑' k, ‖A i k‖ₑ * ‖B k j‖ₑ :=
          tsum_le_tsum fun j => eNorm_tsum_le_tsum_eNorm.trans (by simp [eNorm_mul])
      _ = ∑' k, ‖A i k‖ₑ * ∑' j, ‖B k j‖ₑ := by
          rw [tsum_comm]; simp [ENNReal.tsum_mul_left]
      _ ≤ ∑' k, ‖A i k‖ₑ * b := tsum_le_tsum fun k => by gcongr; exact hB.1 k
      _ = (∑' k, ‖A i k‖ₑ) * b := ENNReal.tsum_mul_right
      _ ≤ a * b := by gcongr; exact hA.1 i
  · intro j
    calc ∑' i, ‖imul A B i j‖ₑ ≤ ∑' i, ∑' k, ‖A i k‖ₑ * ‖B k j‖ₑ :=
          tsum_le_tsum fun i => eNorm_tsum_le_tsum_eNorm.trans (by simp [eNorm_mul])
      _ = ∑' k, (∑' i, ‖A i k‖ₑ) * ‖B k j‖ₑ := by
          rw [tsum_comm]; simp [ENNReal.tsum_mul_right]
      _ ≤ ∑' k, a * ‖B k j‖ₑ := tsum_le_tsum fun k => by gcongr; exact hA.2 k
      _ = a * ∑' k, ‖B k j‖ₑ := ENNReal.tsum_mul_left
      _ ≤ a * b := by gcongr; exact hB.2 j

lemma imul_assoc {A B C : ℕ → ℕ → ℂ} {a b c : ℝ≥0∞} (hA : RCBdd A a) (hB : RCBdd B b)
    (hC : RCBdd C c) (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) :
    imul (imul A B) C = imul A (imul B C) := by
  funext i j
  simp only [imul]
  have hs : Summable (Function.uncurry fun k l => A i k * (B k l * C l j)) := by
    refine Summable.of_eNorm (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha hb) hc) ?_)
    rw [tsum_prod' (f := fun p : ℕ × ℕ => ‖Function.uncurry
      (fun k l => A i k * (B k l * C l j)) p‖ₑ)]
    calc ∑' k, ∑' l, ‖A i k * (B k l * C l j)‖ₑ ≤ ∑' k, ‖A i k‖ₑ * (b * c) := by
          refine tsum_le_tsum fun k => ?_
          simp_rw [eNorm_mul]
          rw [ENNReal.tsum_mul_left]
          gcongr
          have := tsum_eNorm_mul_le (A := B) hC k j
          simp_rw [eNorm_mul] at this
          exact this.trans (by gcongr; exact hB.1 k)
      _ = (∑' k, ‖A i k‖ₑ) * (b * c) := ENNReal.tsum_mul_right
      _ ≤ a * b * c := by rw [mul_assoc]; gcongr; exact hA.1 i
  calc ∑' l, (∑' k, A i k * B k l) * C l j = ∑' l, ∑' k, A i k * (B k l * C l j) := by
        refine tsum_congr fun l => ?_
        rw [← tsum_mul_right]; exact tsum_congr fun k => by ring
    _ = ∑' k, ∑' l, A i k * (B k l * C l j) := hs.tsum_comm
    _ = ∑' k, A i k * ∑' l, B k l * C l j := tsum_congr fun k => tsum_mul_left

lemma RCBdd.add {A B : ℕ → ℕ → ℂ} {a b : ℝ≥0∞} (hA : RCBdd A a) (hB : RCBdd B b) :
    RCBdd (A + B) (a + b) := by
  constructor
  · intro i
    calc ∑' j, ‖(A + B) i j‖ₑ ≤ ∑' j, (‖A i j‖ₑ + ‖B i j‖ₑ) :=
          tsum_le_tsum fun j => eNorm_add_le _ _
      _ = ∑' j, ‖A i j‖ₑ + ∑' j, ‖B i j‖ₑ := tsum_add
      _ ≤ a + b := add_le_add (hA.1 i) (hB.1 i)
  · intro j
    calc ∑' i, ‖(A + B) i j‖ₑ ≤ ∑' i, (‖A i j‖ₑ + ‖B i j‖ₑ) :=
          tsum_le_tsum fun i => eNorm_add_le _ _
      _ = ∑' i, ‖A i j‖ₑ + ∑' i, ‖B i j‖ₑ := tsum_add
      _ ≤ a + b := add_le_add (hA.2 j) (hB.2 j)

lemma RCBdd.neg {A : ℕ → ℕ → ℂ} {a : ℝ≥0∞} (hA : RCBdd A a) : RCBdd (-A) a := by
  simpa [RCBdd] using hA

lemma RCBdd.zero : RCBdd 0 0 := by simp [RCBdd]

/-- The identity matrix. -/
def idMat : ℕ → ℕ → ℂ := fun i j => if i = j then 1 else 0

lemma RCBdd.one : RCBdd idMat 1 := by
  constructor
  · intro i
    have : (fun j => ‖idMat i j‖ₑ) = fun j => if j = i then 1 else 0 := by
      funext j; by_cases h : i = j <;> simp [idMat, h, eq_comm]
    rw [this, tsum_ite_eq]
  · intro j
    have : (fun i => ‖idMat i j‖ₑ) = fun i => if i = j then 1 else 0 := by
      funext i; by_cases h : i = j <;> simp [idMat, h]
    rw [this, tsum_ite_eq]

lemma imul_idMat_left (A : ℕ → ℕ → ℂ) : imul idMat A = A := by
  funext i j
  simp only [imul, idMat, ite_mul, one_mul, zero_mul]
  exact tsum_ite_eq i (fun k => A k j) |>.trans rfl |> fun h => by
    rw [show (fun k => if i = k then A k j else 0) = fun k => if k = i then A k j else 0 from
      funext fun k => by simp [eq_comm]]
    exact tsum_ite_eq i _

lemma imul_idMat_right (A : ℕ → ℕ → ℂ) : imul A idMat = A := by
  funext i j
  simp only [imul, idMat, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq j _

lemma imul_add {A B C : ℕ → ℕ → ℂ} {a b c : ℝ≥0∞} (hA : RCBdd A a) (hB : RCBdd B b)
    (hC : RCBdd C c) (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) :
    imul A (B + C) = imul A B + imul A C := by
  funext i j
  simp only [imul, Pi.add_apply, mul_add]
  exact (summable_mul_row hA hB ha hb i j).tsum_add (summable_mul_row hA hC ha hc i j)

lemma add_imul {A B C : ℕ → ℕ → ℂ} {a b c : ℝ≥0∞} (hA : RCBdd A a) (hB : RCBdd B b)
    (hC : RCBdd C c) (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) :
    imul (A + B) C = imul A C + imul B C := by
  funext i j
  simp only [imul, Pi.add_apply, add_mul]
  exact (summable_mul_row hA hC ha hc i j).tsum_add (summable_mul_row hB hC hb hc i j)

/-- Infinite matrices with bounded row and column `ℓ¹` sums form a ring. -/
def RCMat : Type := {A : ℕ → ℕ → ℂ // IsRC A}

namespace RCMat

instance : Zero RCMat := ⟨⟨0, 0, ENNReal.zero_ne_top, RCBdd.zero⟩⟩
instance : One RCMat := ⟨⟨idMat, 1, ENNReal.one_ne_top, RCBdd.one⟩⟩
instance : Add RCMat := ⟨fun A B => ⟨A.1 + B.1, by
  obtain ⟨a, ha, hA⟩ := A.2; obtain ⟨b, hb, hB⟩ := B.2
  exact ⟨a + b, ENNReal.add_ne_top.2 ⟨ha, hb⟩, hA.add hB⟩⟩⟩
instance : Neg RCMat := ⟨fun A => ⟨-A.1, by
  obtain ⟨a, ha, hA⟩ := A.2; exact ⟨a, ha, hA.neg⟩⟩⟩
noncomputable instance : Mul RCMat := ⟨fun A B => ⟨imul A.1 B.1, by
  obtain ⟨a, ha, hA⟩ := A.2; obtain ⟨b, hb, hB⟩ := B.2
  exact ⟨a * b, ENNReal.mul_ne_top ha hb, hA.mul hB⟩⟩⟩

@[simp] lemma zero_val : (0 : RCMat).1 = 0 := rfl
@[simp] lemma one_val : (1 : RCMat).1 = idMat := rfl
@[simp] lemma add_val (A B : RCMat) : (A + B).1 = A.1 + B.1 := rfl
@[simp] lemma neg_val (A : RCMat) : (-A).1 = -A.1 := rfl
@[simp] lemma mul_val (A B : RCMat) : (A * B).1 = imul A.1 B.1 := rfl

@[ext] lemma ext {A B : RCMat} (h : A.1 = B.1) : A = B := Subtype.ext h

noncomputable instance : Ring RCMat where
  add_assoc A B C := ext (add_assoc _ _ _)
  zero_add A := ext (zero_add _)
  add_zero A := ext (add_zero _)
  add_comm A B := ext (add_comm _ _)
  neg_add_cancel A := ext (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc A B C := by
    obtain ⟨a, ha, hA⟩ := A.2; obtain ⟨b, hb, hB⟩ := B.2; obtain ⟨c, hc, hC⟩ := C.2
    exact ext (imul_assoc hA hB hC ha hb hc)
  one_mul A := ext (imul_idMat_left _)
  mul_one A := ext (imul_idMat_right _)
  zero_mul A := ext (by funext i j; simp [imul])
  mul_zero A := ext (by funext i j; simp [imul])
  left_distrib A B C := by
    obtain ⟨a, ha, hA⟩ := A.2; obtain ⟨b, hb, hB⟩ := B.2; obtain ⟨c, hc, hC⟩ := C.2
    exact ext (imul_add hA hB hC ha hb hc)
  right_distrib A B C := by
    obtain ⟨a, ha, hA⟩ := A.2; obtain ⟨b, hb, hB⟩ := B.2; obtain ⟨c, hc, hC⟩ := C.2
    exact ext (add_imul hA hB hC ha hb hc)

@[simp] lemma sub_val (A B : RCMat) : (A - B).1 = A.1 - B.1 := by
  rw [sub_eq_add_neg, add_val, neg_val, ← sub_eq_add_neg]

end RCMat

/-! ### Toeplitz and Hankel matrices -/

/-- `∑ₙ ‖f n‖` in `ℝ≥0∞`. -/
noncomputable def l1Z (f : ℤ → ℂ) : ℝ≥0∞ := ∑' n, ‖f n‖ₑ

/-- Lower Toeplitz `(f_{i-j})`. -/
def Tl (f : ℤ → ℂ) : ℕ → ℕ → ℂ := fun i j => f ((i : ℤ) - j)
/-- Upper Toeplitz `(f_{j-i})`. -/
def Tu (f : ℤ → ℂ) : ℕ → ℕ → ℂ := fun i j => f ((j : ℤ) - i)
/-- Hankel `(f_{i+j+1})`. -/
def Hk (f : ℤ → ℂ) : ℕ → ℕ → ℂ := fun i j => f ((i : ℤ) + j + 1)

lemma tsum_comp_le_l1Z (f : ℤ → ℂ) {e : ℕ → ℤ} (he : Function.Injective e) :
    ∑' k, ‖f (e k)‖ₑ ≤ l1Z f :=
  tsum_comp_le_tsum_of_injective he (fun n => ‖f n‖ₑ)

lemma rc_Tl (f : ℤ → ℂ) : RCBdd (Tl f) (l1Z f) :=
  ⟨fun i => tsum_comp_le_l1Z f (e := fun j : ℕ => (i : ℤ) - j) fun a b h => by
      simp only at h; omega,
    fun j => tsum_comp_le_l1Z f (e := fun i : ℕ => (i : ℤ) - j) fun a b h => by
      simp only at h; omega⟩

lemma rc_Tu (f : ℤ → ℂ) : RCBdd (Tu f) (l1Z f) := (rc_Tl f).transpose

lemma rc_Hk (f : ℤ → ℂ) : RCBdd (Hk f) (l1Z f) :=
  ⟨fun i => tsum_comp_le_l1Z f (e := fun j : ℕ => (i : ℤ) + j + 1) fun a b h => by
      simp only at h; omega,
    fun j => tsum_comp_le_l1Z f (e := fun i : ℕ => (i : ℤ) + j + 1) fun a b h => by
      simp only at h; omega⟩

/-- Convolution on `ℤ`. -/
noncomputable def conv (f g : ℤ → ℂ) (n : ℤ) : ℂ := ∑' m : ℤ, f m * g (n - m)

/-- A one-sided sequence: supported on `n ≥ 0`. -/
def OneSided (f : ℤ → ℂ) : Prop := ∀ n < 0, f n = 0

lemma imul_Tl_Tl {f g : ℤ → ℂ} (hf : OneSided f) (hg : OneSided g) :
    imul (Tl f) (Tl g) = Tl (conv f g) := by
  funext i j
  simp only [imul, Tl, conv]
  have he : Function.Injective fun k : ℕ => (i : ℤ) - k := fun a b h => by simp at h; omega
  rw [← he.tsum_eq (f := fun m => f m * g ((i : ℤ) - j - m))]
  · exact tsum_congr fun k => by congr 2; ring
  · intro m hm
    by_contra hr
    apply hm
    simp only [Set.mem_range, not_exists] at hr
    by_cases hm0 : m < 0
    · simp [hf m hm0]
    · rcases le_or_gt m i with h | h
      · exact absurd (by omega : (i : ℤ) - ((((i : ℤ) - m).toNat : ℕ) : ℤ) = m) (hr _)
      · simp [hg _ (by omega : (i : ℤ) - j - m < 0)]

lemma imul_Tu_Tu {f g : ℤ → ℂ} (hf : OneSided f) :
    imul (Tu f) (Tu g) = Tu (conv f g) := by
  funext i j
  simp only [imul, Tu, conv]
  have he : Function.Injective fun k : ℕ => (k : ℤ) - i := fun a b h => by simp at h; omega
  rw [← he.tsum_eq (f := fun m => f m * g ((j : ℤ) - i - m))]
  · exact tsum_congr fun k => by congr 2; ring
  · intro m hm
    by_contra hr
    apply hm
    simp only [Set.mem_range, not_exists] at hr
    by_cases hm0 : m < 0
    · simp [hf m hm0]
    · exact absurd (by omega : ((((m + i).toNat : ℕ)) : ℤ) - i = m) (hr _)

lemma conv_comm (f g : ℤ → ℂ) : conv f g = conv g f := by
  funext n
  simp only [conv]
  rw [← (Equiv.subLeft n).tsum_eq]
  exact tsum_congr fun m => by simp [mul_comm]

lemma eNorm_le_l1Z (f : ℤ → ℂ) (n : ℤ) : ‖f n‖ₑ ≤ l1Z f := le_tsum (fun n => ‖f n‖ₑ) n

/-- **Commutator of lower and upper Toeplitz**: `T(w̃) T(u) = T(u) T(w̃) + H(u) H(w)`. -/
lemma imul_Tu_Tl {u w : ℤ → ℂ} (hu : OneSided u) (hu1 : l1Z u ≠ ∞)
    (hw1 : l1Z w ≠ ∞) :
    imul (Tu w) (Tl u) = imul (Tl u) (Tu w) + imul (Hk u) (Hk w) := by
  funext i j
  simp only [imul, Tu, Tl, Hk, Pi.add_apply]
  set ψ : ℤ → ℂ := fun m => u ((i : ℤ) - m) * w ((j : ℤ) - m) with hψ
  have hψs : Summable ψ := by
    refine Summable.of_eNorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hu1 hw1) ?_)
    calc ∑' m, ‖ψ m‖ₑ ≤ ∑' m, ‖u ((i : ℤ) - m)‖ₑ * l1Z w := by
          refine tsum_le_tsum fun m => ?_
          simp only [hψ, eNorm_mul]; gcongr; exact eNorm_le_l1Z w _
      _ = (∑' m, ‖u ((i : ℤ) - m)‖ₑ) * l1Z w := ENNReal.tsum_mul_right
      _ ≤ l1Z u * l1Z w := by
          gcongr
          exact tsum_comp_le_tsum_of_injective (fun a b h => by simpa using h)
            (fun n => ‖u n‖ₑ)
  have h1 : ∑' k : ℕ, w ((k : ℤ) - i) * u ((k : ℤ) - j) = ∑' m, ψ m := by
    have he : Function.Injective fun k : ℕ => (i : ℤ) + j - k := fun a b h => by
      simp at h; omega
    rw [← he.tsum_eq (f := ψ)]
    · exact tsum_congr fun k => by simp only [hψ]; ring_nf
    · intro m hm
      by_contra hr
      apply hm
      simp only [Set.mem_range, not_exists] at hr
      by_cases hm0 : (i : ℤ) < m
      · simp [hψ, hu _ (by omega : (i : ℤ) - m < 0)]
      · exact absurd (by omega : (i : ℤ) + j - ((((i : ℤ) + j - m).toNat : ℕ) : ℤ) = m) (hr _)
  rw [h1, tsum_of_nat_of_neg_add_one (hψs.comp_injective Nat.cast_injective)
    (hψs.comp_injective fun a b h => by simpa using h)]
  congr 1
  exact tsum_congr fun k => by simp only [hψ]; ring_nf

/-- The Kronecker delta at `0`. -/
def deltaZ : ℤ → ℂ := fun n => if n = 0 then 1 else 0

lemma Tl_deltaZ : Tl deltaZ = idMat := by
  funext i j; simp [Tl, deltaZ, idMat, sub_eq_zero]

lemma Tu_deltaZ : Tu deltaZ = idMat := by
  funext i j; simp [Tu, deltaZ, idMat, sub_eq_zero, eq_comm]

/-- A Wiener–Hopf factor and its inverse: one-sided, absolutely summable, `f * f̄ = δ`. -/
structure FPair (f fb : ℤ → ℂ) : Prop where
  os : OneSided f
  osb : OneSided fb
  l1 : l1Z f ≠ ∞
  l1b : l1Z fb ≠ ∞
  inv : conv f fb = deltaZ

namespace RCMat

/-- `T(f)` (lower) as an element of the ring. -/
noncomputable def tl (f : ℤ → ℂ) (hf : l1Z f ≠ ∞) : RCMat := ⟨Tl f, _, hf, rc_Tl f⟩
/-- `T(f̃)` (upper) as an element of the ring. -/
noncomputable def tu (f : ℤ → ℂ) (hf : l1Z f ≠ ∞) : RCMat := ⟨Tu f, _, hf, rc_Tu f⟩
/-- `H(f)` as an element of the ring. -/
noncomputable def hk (f : ℤ → ℂ) (hf : l1Z f ≠ ∞) : RCMat := ⟨Hk f, _, hf, rc_Hk f⟩

lemma _root_.StatMech.Onsager.Szego.FPair.tl_mul {f fb : ℤ → ℂ} (h : FPair f fb) : tl f h.l1 * tl fb h.l1b = 1 :=
  ext (by rw [mul_val]; exact (imul_Tl_Tl h.os h.osb).trans (by rw [h.inv, Tl_deltaZ]; rfl))

lemma _root_.StatMech.Onsager.Szego.FPair.tl_mul' {f fb : ℤ → ℂ} (h : FPair f fb) : tl fb h.l1b * tl f h.l1 = 1 :=
  ext (by
    rw [mul_val]; exact (imul_Tl_Tl h.osb h.os).trans (by rw [conv_comm, h.inv, Tl_deltaZ]; rfl))

lemma _root_.StatMech.Onsager.Szego.FPair.tu_mul {f fb : ℤ → ℂ} (h : FPair f fb) : tu f h.l1 * tu fb h.l1b = 1 :=
  ext (by rw [mul_val]; exact (imul_Tu_Tu h.os).trans (by rw [h.inv, Tu_deltaZ]; rfl))

lemma _root_.StatMech.Onsager.Szego.FPair.tu_mul' {f fb : ℤ → ℂ} (h : FPair f fb) : tu fb h.l1b * tu f h.l1 = 1 :=
  ext (by
    rw [mul_val]; exact (imul_Tu_Tu h.osb).trans (by rw [conv_comm, h.inv, Tu_deltaZ]; rfl))

lemma tu_mul_tl {u w : ℤ → ℂ} (hu : OneSided u) (hu1 : l1Z u ≠ ∞)
    (hw1 : l1Z w ≠ ∞) :
    tu w hw1 * tl u hu1 = tl u hu1 * tu w hw1 + hk u hu1 * hk w hw1 :=
  ext (by simp only [add_val, mul_val]; exact imul_Tu_Tl hu hu1 hw1)

end RCMat

namespace RCMat

variable {u ub v vb : ℤ → ℂ}

/-- `B = T(a₊⁻¹) T(a₋) T(a₊) T(a₋⁻¹)`, the multiplicative commutator. -/
noncomputable def bmat (hu : FPair u ub) (hv : FPair v vb) : RCMat :=
  tl ub hu.l1b * tu v hv.l1 * tl u hu.l1 * tu vb hv.l1b

/-- `A = T(a₊⁻¹) H(a₊) H(ã₋) T(a₋⁻¹)`, so that `B = I + A`. -/
noncomputable def amat (hu : FPair u ub) (hv : FPair v vb) : RCMat :=
  tl ub hu.l1b * (hk u hu.l1 * hk v hv.l1) * tu vb hv.l1b

lemma bmat_eq (hu : FPair u ub) (hv : FPair v vb) : bmat hu hv = 1 + amat hu hv := by
  have hc := tu_mul_tl hu.os hu.l1 hv.l1
  have e : bmat hu hv = tl ub hu.l1b * (tu v hv.l1 * tl u hu.l1) * tu vb hv.l1b := by
    simp only [bmat, mul_assoc]
  rw [e, hc, mul_add, add_mul, amat]
  congr 1
  rw [← mul_assoc, hu.tl_mul', one_mul, hv.tu_mul]

/-- **Multiplicativity of the commutator in the anti-analytic factor**:
`A(v₁ v₂) = A(v₁) + A' + A(v₁) A'` with `A' = T(ṽ₁) A(v₂) T(ṽ₁⁻¹)`. -/
lemma amat_conv (hu : FPair u ub) {v₁ vb₁ v₂ vb₂ : ℤ → ℂ} (h₁ : FPair v₁ vb₁)
    (h₂ : FPair v₂ vb₂) (hv : FPair v vb) (ev : v = conv v₁ v₂) (evb : vb = conv vb₁ vb₂) :
    amat hu hv = amat hu h₁ + tu v₁ h₁.l1 * amat hu h₂ * tu vb₁ h₁.l1b +
      amat hu h₁ * (tu v₁ h₁.l1 * amat hu h₂ * tu vb₁ h₁.l1b) := by
  have e1 : tu v hv.l1 = tu v₁ h₁.l1 * tu v₂ h₂.l1 := ext (by
    rw [mul_val]; show Tu v = imul (Tu v₁) (Tu v₂); rw [imul_Tu_Tu h₁.os, ev])
  have e2 : tu vb hv.l1b = tu vb₂ h₂.l1b * tu vb₁ h₁.l1b := ext (by
    rw [mul_val]; show Tu vb = imul (Tu vb₂) (Tu vb₁); rw [imul_Tu_Tu h₂.osb, evb, conv_comm])
  have c1 : ∀ z, tu vb₁ h₁.l1b * (tu v₁ h₁.l1 * z) = z := fun z => by
    rw [← mul_assoc, h₁.tu_mul', one_mul]
  have c2 : ∀ z, tl u hu.l1 * (tl ub hu.l1b * z) = z := fun z => by
    rw [← mul_assoc, hu.tl_mul, one_mul]
  have key : 1 + amat hu hv =
      (1 + amat hu h₁) * (1 + tu v₁ h₁.l1 * amat hu h₂ * tu vb₁ h₁.l1b) := by
    have h1' : 1 + tu v₁ h₁.l1 * amat hu h₂ * tu vb₁ h₁.l1b =
        tu v₁ h₁.l1 * bmat hu h₂ * tu vb₁ h₁.l1b := by
      rw [bmat_eq, mul_add, add_mul, mul_one, h₁.tu_mul]
    rw [h1', ← bmat_eq, ← bmat_eq]
    simp only [bmat, e1, e2, mul_assoc, c1, c2]
  have : (1 + amat hu h₁) * (1 + tu v₁ h₁.l1 * amat hu h₂ * tu vb₁ h₁.l1b) =
      1 + (amat hu h₁ + tu v₁ h₁.l1 * amat hu h₂ * tu vb₁ h₁.l1b +
        amat hu h₁ * (tu v₁ h₁.l1 * amat hu h₂ * tu vb₁ h₁.l1b)) := by noncomm_ring
  rw [this] at key
  exact add_left_cancel key

/-- Transpose of an infinite matrix. -/
def trM (A : RCMat) : RCMat := ⟨fun i j => A.1 j i, by
  obtain ⟨a, ha, hA⟩ := A.2; exact ⟨a, ha, hA.transpose⟩⟩

lemma trM_mul (A B : RCMat) : trM (A * B) = trM B * trM A :=
  ext (by funext i j; simp only [trM, mul_val, imul]; exact tsum_congr fun k => mul_comm _ _)

lemma trM_tl (f : ℤ → ℂ) (hf : l1Z f ≠ ∞) : trM (tl f hf) = tu f hf := rfl
lemma trM_tu (f : ℤ → ℂ) (hf : l1Z f ≠ ∞) : trM (tu f hf) = tl f hf := rfl
lemma trM_hk (f : ℤ → ℂ) (hf : l1Z f ≠ ∞) : trM (hk f hf) = hk f hf :=
  ext (by funext i j; simp only [trM, hk, Hk]; ring_nf)

/-- `A(u, v)ᵀ = A(v, u)`. -/
lemma trM_amat (hu : FPair u ub) (hv : FPair v vb) : trM (amat hu hv) = amat hv hu := by
  simp only [amat, trM_mul, trM_tl, trM_tu, trM_hk, mul_assoc]

end RCMat

/-! ### `ℓ¹` matrices and the Fredholm determinant -/

/-- Entrywise `ℓ¹` norm `∑_{i,j} ‖A_{ij}‖` in `ℝ≥0∞`. -/
noncomputable def l1M (A : ℕ → ℕ → ℂ) : ℝ≥0∞ := ∑' p : ℕ × ℕ, ‖A p.1 p.2‖ₑ

lemma l1M_eq (A : ℕ → ℕ → ℂ) : l1M A = ∑' i, ∑' j, ‖A i j‖ₑ := by
  rw [l1M, tsum_prod']

lemma l1M_comm (A : ℕ → ℕ → ℂ) : l1M A = ∑' j, ∑' i, ‖A i j‖ₑ := by
  rw [l1M_eq, tsum_comm]

lemma rc_of_l1M (A : ℕ → ℕ → ℂ) : RCBdd A (l1M A) :=
  ⟨fun i => by rw [l1M_eq]; exact le_tsum (fun i => ∑' j, ‖A i j‖ₑ) i,
    fun j => by rw [l1M_comm]; exact le_tsum (fun j => ∑' i, ‖A i j‖ₑ) j⟩

lemma l1M_imul_le_aux (X Y : ℕ → ℕ → ℂ) :
    l1M (imul X Y) ≤ ∑' i, ∑' k, ‖X i k‖ₑ * ∑' j, ‖Y k j‖ₑ := by
  rw [l1M_eq]
  calc ∑' i, ∑' j, ‖imul X Y i j‖ₑ ≤ ∑' i, ∑' j, ∑' k, ‖X i k‖ₑ * ‖Y k j‖ₑ :=
        tsum_le_tsum fun i => tsum_le_tsum fun j =>
          eNorm_tsum_le_tsum_eNorm.trans (by simp [eNorm_mul])
    _ = ∑' i, ∑' k, ‖X i k‖ₑ * ∑' j, ‖Y k j‖ₑ := by
        refine tsum_congr fun i => ?_
        rw [tsum_comm]; simp [ENNReal.tsum_mul_left]

lemma l1M_imul_left {X Y : ℕ → ℕ → ℂ} {a : ℝ≥0∞} (hX : RCBdd X a) :
    l1M (imul X Y) ≤ a * l1M Y := by
  refine (l1M_imul_le_aux X Y).trans ?_
  rw [tsum_comm, l1M_eq, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [ENNReal.tsum_mul_right]
  gcongr; exact hX.2 k

lemma l1M_imul_right {X Y : ℕ → ℕ → ℂ} {b : ℝ≥0∞} (hY : RCBdd Y b) :
    l1M (imul X Y) ≤ l1M X * b := by
  refine (l1M_imul_le_aux X Y).trans ?_
  rw [l1M_eq, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun i => ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun k => by gcongr; exact hY.1 k

lemma l1M_add_le (A B : ℕ → ℕ → ℂ) : l1M (A + B) ≤ l1M A + l1M B := by
  rw [l1M, l1M, l1M, ← tsum_add]
  exact tsum_le_tsum fun p => eNorm_add_le _ _

lemma l1M_neg (A : ℕ → ℕ → ℂ) : l1M (-A) = l1M A := by simp [l1M]

lemma l1M_sub_le (A B : ℕ → ℕ → ℂ) : l1M (A - B) ≤ l1M A + l1M B := by
  rw [sub_eq_add_neg]; exact (l1M_add_le _ _).trans (by rw [l1M_neg])

/-- The Fredholm determinant `det (I + A) = lim det (I + A_N)`. -/
noncomputable def fdet (A : ℕ → ℕ → ℂ) : ℂ := limUnder atTop (cornerDet A)

lemma summable_of_l1M {A : ℕ → ℕ → ℂ} (h : l1M A ≠ ∞) :
    Summable fun p : ℕ × ℕ => ‖A p.1 p.2‖ :=
  tsum_eNorm_ne_top_iff_summable_norm.1 h

lemma tendsto_fdet {A : ℕ → ℕ → ℂ} (h : l1M A ≠ ∞) :
    Tendsto (cornerDet A) atTop (𝓝 (fdet A)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_cornerDet A (summable_of_l1M h)
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- Entrywise `ℓ¹` norm of a finite matrix. -/
noncomputable def fnorm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖

lemma fnorm_nonneg {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ fnorm X := by
  unfold fnorm; positivity

lemma fnorm_le_of_eNorm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∑ i, ∑ j, ‖X i j‖ₑ ≤ c) : fnorm X ≤ c.toReal := by
  have e : fnorm X = (∑ i, ∑ j, ‖X i j‖ₑ).toReal := by
    simp [fnorm, ENNReal.toReal_sum, eNorm_ne_top]
  rw [e]; exact ENNReal.toReal_mono hc h

lemma fin_sum_eNorm_le (A : ℕ → ℕ → ℂ) (N : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ₑ ≤ l1M A := by
  calc ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ₑ = ∑' p : Fin N × Fin N, ‖A p.1 p.2‖ₑ := by
        rw [tsum_fintype, Fintype.sum_prod_type]
    _ ≤ l1M A := tsum_comp_le_tsum_of_injective
        (f := fun p : Fin N × Fin N => ((p.1 : ℕ), (p.2 : ℕ)))
        (fun a b h => by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)) (fun p => ‖A p.1 p.2‖ₑ)

lemma fnorm_corner_le {A : ℕ → ℕ → ℂ} (h : l1M A ≠ ∞) (N : ℕ) :
    fnorm (corner A N) ≤ (l1M A).toReal :=
  fnorm_le_of_eNorm _ h (fin_sum_eNorm_le A N)

/-- **Perturbation**: if `det (I + Y_N) → L`, `‖X_N - Y_N‖₁ → 0` and both are bounded, then
`det (I + X_N) → L`. -/
lemma tendsto_det_of_perturb {X Y : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ} {L : ℂ} {K : ℝ}
    (hY : Tendsto (fun N => (1 + Y N).det) atTop (𝓝 L))
    (hXY : Tendsto (fun N => fnorm (X N - Y N)) atTop (𝓝 0))
    (hX : ∀ N, fnorm (X N) ≤ K) (hYK : ∀ N, fnorm (Y N) ≤ K) :
    Tendsto (fun N => (1 + X N).det) atTop (𝓝 L) := by
  have h0 : Tendsto (fun N => (1 + X N).det - (1 + Y N).det) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (by simpa using hXY.mul_const (Real.exp (K + K)))
    refine (norm_det_one_add_sub_le (X N) (Y N)).trans ?_
    have e : ∑ i, ∑ j, ‖X N i j - Y N i j‖ = fnorm (X N - Y N) := by simp [fnorm]
    have e2 : ∑ i, ∑ j, (‖X N i j‖ + ‖Y N i j‖) = fnorm (X N) + fnorm (Y N) := by
      simp [fnorm, Finset.sum_add_distrib]
    rw [e, e2]
    gcongr
    · exact fnorm_nonneg _
    · exact hX N
    · exact hYK N
  simpa using h0.add hY

lemma fnorm_sub_le {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ) : fnorm (P - Q) ≤ fnorm P + fnorm Q := by
  unfold fnorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by simpa using norm_sub_le (P i j) (Q i j)

lemma sum_fin_le_tsum (g : ℕ → ℝ≥0∞) (N : ℕ) : ∑ i : Fin N, g i ≤ ∑' i, g i := by
  rw [Fin.sum_univ_eq_sum_range (f := g)]; exact sum_le_tsum _

/-- Tail of the column sums. -/
noncomputable def colTail (A : ℕ → ℕ → ℂ) (N : ℕ) : ℝ≥0∞ := ∑' m, ∑' i, ‖A i (m + N)‖ₑ
/-- Tail of the row sums. -/
noncomputable def rowTail (A : ℕ → ℕ → ℂ) (N : ℕ) : ℝ≥0∞ := ∑' m, ∑' j, ‖A (m + N) j‖ₑ

lemma tendsto_colTail {A : ℕ → ℕ → ℂ} (h : l1M A ≠ ∞) :
    Tendsto (colTail A) atTop (𝓝 0) :=
  ENNReal.tendsto_sum_nat_add (fun k => ∑' i, ‖A i k‖ₑ) (by rwa [← l1M_comm])

lemma tendsto_rowTail {A : ℕ → ℕ → ℂ} (h : l1M A ≠ ∞) :
    Tendsto (rowTail A) atTop (𝓝 0) :=
  ENNReal.tendsto_sum_nat_add (fun k => ∑' j, ‖A k j‖ₑ) (by rwa [← l1M_eq])

lemma colTail_le (A : ℕ → ℕ → ℂ) (N : ℕ) : colTail A N ≤ l1M A := by
  rw [colTail, l1M_comm]
  exact tsum_comp_le_tsum_of_injective (fun a b h => by simpa using h)
    (fun k => ∑' i, ‖A i k‖ₑ)

lemma rowTail_le (A : ℕ → ℕ → ℂ) (N : ℕ) : rowTail A N ≤ l1M A := by
  rw [rowTail, l1M_eq]
  exact tsum_comp_le_tsum_of_injective (fun a b h => by simpa using h)
    (fun k => ∑' j, ‖A k j‖ₑ)

lemma toReal_tendsto_zero {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun N => (f N).toReal) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf
  simpa [Function.comp_def] using this

lemma corner_imul_sub {A B : ℕ → ℕ → ℂ} {a b : ℝ≥0∞} (hA : RCBdd A a) (hB : RCBdd B b)
    (ha : a ≠ ∞) (hb : b ≠ ∞) (N : ℕ) (i j : Fin N) :
    (corner (imul A B) N - corner A N * corner B N) i j = ∑' m, A i (m + N) * B (m + N) j := by
  simp only [Matrix.sub_apply, corner, Matrix.of_apply, Matrix.mul_apply, imul]
  rw [← (summable_mul_row hA hB ha hb i j).sum_add_tsum_nat_add N,
    Fin.sum_univ_eq_sum_range (f := fun k => A i k * B k j)]
  ring

lemma corner_add (A B : ℕ → ℕ → ℂ) (N : ℕ) : corner (A + B) N = corner A N + corner B N := by
  ext i j; simp [corner]

/-- **Product rule**: `det (I + A + B + A B) = det (I + A) det (I + B)` for `ℓ¹` matrices. -/
theorem fdet_add_add_imul {A B : ℕ → ℕ → ℂ} (hA : l1M A ≠ ∞) (hB : l1M B ≠ ∞) :
    fdet (A + B + imul A B) = fdet A * fdet B := by
  have hAB : l1M (imul A B) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hB) (l1M_imul_right (X := A) (rc_of_l1M B))
  have hS : l1M (A + B + imul A B) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hA, hB⟩, hAB⟩)
      ((l1M_add_le (A + B) (imul A B)).trans (add_le_add (l1M_add_le A B) le_rfl))
  set X : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ := fun N => corner (A + B + imul A B) N
  set Y : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ :=
    fun N => corner A N + corner B N + corner A N * corner B N
  have hY : Tendsto (fun N => (1 + Y N).det) atTop (𝓝 (fdet A * fdet B)) := by
    have e : ∀ N, (1 + Y N).det = cornerDet A N * cornerDet B N := fun N => by
      rw [cornerDet, cornerDet, ← Matrix.det_mul]
      congr 1
      simp only [Y, mul_add, add_mul, mul_one, one_mul, add_assoc]
    simp_rw [e]
    exact (tendsto_fdet hA).mul (tendsto_fdet hB)
  have hE : ∀ N, fnorm (X N - Y N) ≤ (colTail A N * l1M B).toReal := by
    intro N
    have e : X N - Y N = corner (imul A B) N - corner A N * corner B N := by
      simp only [X, Y, corner_add]
      rw [add_sub_add_left_eq_sub]
    rw [e]
    refine fnorm_le_of_eNorm _ (ENNReal.mul_ne_top (ne_top_of_le_ne_top hA (colTail_le A N)) hB) ?_
    simp_rw [corner_imul_sub (rc_of_l1M A) (rc_of_l1M B) hA hB N]
    calc ∑ i : Fin N, ∑ j : Fin N, ‖∑' m, A i (m + N) * B (m + N) j‖ₑ
        ≤ ∑ i : Fin N, ∑ j : Fin N, ∑' m, ‖A i (m + N)‖ₑ * ‖B (m + N) j‖ₑ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            eNorm_tsum_le_tsum_eNorm.trans (by simp [eNorm_mul])
      _ = ∑ i : Fin N, ∑' m, ‖A i (m + N)‖ₑ * ∑ j : Fin N, ‖B (m + N) j‖ₑ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          simp [Finset.mul_sum]
      _ ≤ ∑ i : Fin N, ∑' m, ‖A i (m + N)‖ₑ * l1M B := by
          gcongr with i _ m
          exact (sum_fin_le_tsum (fun j => ‖B (m + N) j‖ₑ) N).trans ((rc_of_l1M B).1 _)
      _ ≤ (∑' i, ∑' m, ‖A i (m + N)‖ₑ) * l1M B := by
          rw [← ENNReal.tsum_mul_right]
          refine (sum_fin_le_tsum (fun i => ∑' m, ‖A i (m + N)‖ₑ * l1M B) N).trans ?_
          exact le_of_eq (tsum_congr fun i => ENNReal.tsum_mul_right)
      _ = colTail A N * l1M B := by rw [colTail, tsum_comm]
  have hXY : Tendsto (fun N => fnorm (X N - Y N)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => fnorm_nonneg _) hE ?_
    have h1 : Tendsto (fun N => colTail A N * l1M B) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (tendsto_colTail hA) (Or.inr hB)
    exact toReal_tendsto_zero h1
  have hE' : ∀ N, fnorm (X N - Y N) ≤ (l1M A * l1M B).toReal := fun N =>
    (hE N).trans (ENNReal.toReal_mono (ENNReal.mul_ne_top hA hB)
      (mul_le_mul_left (colTail_le A N) _))
  have hXb : ∀ N, fnorm (X N) ≤ (l1M (A + B + imul A B)).toReal + (l1M A * l1M B).toReal :=
    fun N => (fnorm_corner_le hS N).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hYb : ∀ N, fnorm (Y N) ≤ (l1M (A + B + imul A B)).toReal + (l1M A * l1M B).toReal := by
    intro N
    have : Y N = X N - (X N - Y N) := by abel
    rw [this]
    exact (fnorm_sub_le _ _).trans (add_le_add (fnorm_corner_le hS N) (hE' N))
  exact tendsto_nhds_unique (tendsto_fdet hS) (tendsto_det_of_perturb hY hXY hXb hYb)

/-- `S'` upper triangular: `S'_{lj} = 0` for `j < l`. -/
def UpperTri (S : ℕ → ℕ → ℂ) : Prop := ∀ l j, j < l → S l j = 0

lemma imul_upper_eq {S : ℕ → ℕ → ℂ} (hS : UpperTri S) (P : ℕ → ℕ → ℂ) {N : ℕ} (i : ℕ)
    (j : Fin N) : imul P S i j = ∑ l : Fin N, P i l * S l j := by
  rw [imul, tsum_eq_sum (s := Finset.range N), ← Fin.sum_univ_eq_sum_range
    (f := fun l => P i l * S l j)]
  intro l hl
  rw [Finset.mem_range, not_lt] at hl
  rw [hS l j (by omega), mul_zero]

lemma corner_imul_upper {S : ℕ → ℕ → ℂ} (hS : UpperTri S) (P : ℕ → ℕ → ℂ) (N : ℕ) :
    corner (imul P S) N = corner P N * corner S N := by
  ext i j
  simp only [corner, Matrix.of_apply, Matrix.mul_apply]
  exact imul_upper_eq hS P i j

lemma corner_idMat (N : ℕ) : corner idMat N = 1 := by
  ext i j; simp [corner, idMat, Matrix.one_apply, Fin.ext_iff]

/-- Shift the columns by `N`. -/
def colShift (S : ℕ → ℕ → ℂ) (N : ℕ) : ℕ → ℕ → ℂ := fun i m => S i (m + N)
/-- Shift the rows by `N`. -/
def rowShift (A : ℕ → ℕ → ℂ) (N : ℕ) : ℕ → ℕ → ℂ := fun m l => A (m + N) l

lemma RCBdd.colShift {S : ℕ → ℕ → ℂ} {s : ℝ≥0∞} (h : RCBdd S s) (N : ℕ) :
    RCBdd (colShift S N) s :=
  ⟨fun i => (tsum_comp_le_tsum_of_injective (fun a b h => by simpa using h)
      (fun k => ‖S i k‖ₑ)).trans (h.1 i), fun m => h.2 (m + N)⟩

lemma l1M_rowShift (A : ℕ → ℕ → ℂ) (N : ℕ) : l1M (rowShift A N) = rowTail A N := by
  rw [l1M_eq]; rfl

/-- **Conjugation invariance**: `det (I + S A S') = det (I + A)` if `S S' = I` and `S'` is upper
triangular (so that `S_N S'_N = I_N`). -/
theorem fdet_conj {S S' A : ℕ → ℕ → ℂ} {s s' : ℝ≥0∞} (hS : RCBdd S s) (hS' : RCBdd S' s')
    (hs : s ≠ ∞) (hs' : s' ≠ ∞) (hup : UpperTri S') (hSS' : imul S S' = idMat)
    (hA : l1M A ≠ ∞) : fdet (imul (imul S A) S') = fdet A := by
  have hcS : ∀ N, corner S N * corner S' N = 1 := fun N => by
    rw [← corner_imul_upper hup, hSS', corner_idMat]
  have hSA : l1M (imul (imul S A) S') ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hs hA) hs')
      ((l1M_imul_right hS').trans (mul_le_mul_left (l1M_imul_left hS) _))
  set X : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ := fun N => corner (imul (imul S A) S') N
  set Y : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ :=
    fun N => corner S N * corner A N * corner S' N
  have hY : ∀ N, (1 + Y N).det = cornerDet A N := fun N => by
    have : 1 + Y N = corner S N * (1 + corner A N) * corner S' N := by
      simp only [Y, mul_add, add_mul, mul_one, hcS]
    rw [this, Matrix.det_mul, Matrix.det_mul, cornerDet, mul_comm (corner S N).det,
      mul_assoc, ← Matrix.det_mul, hcS, Matrix.det_one, mul_one]
  have hXY : ∀ N, X N - Y N = corner (imul (imul (colShift S N) (rowShift A N)) S') N := by
    intro N
    have h1 : corner (imul S A) N = corner S N * corner A N +
        corner (imul (colShift S N) (rowShift A N)) N := by
      rw [← sub_eq_iff_eq_add']
      ext i l
      rw [corner_imul_sub hS (rc_of_l1M A) hs hA]
      rfl
    simp only [X, Y, corner_imul_upper hup, h1, add_mul]
    abel
  set K : ℝ := (s * l1M A * s').toReal
  have hK : ∀ N, fnorm (X N - Y N) ≤ (s * rowTail A N * s').toReal := by
    intro N
    rw [hXY]
    refine fnorm_corner_le ?_ N |>.trans ?_ |> fun h => h
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hs
        (ne_top_of_le_ne_top hA (rowTail_le A N))) hs')
        ((l1M_imul_right hS').trans (mul_le_mul_left
          ((l1M_imul_left (hS.colShift N)).trans (by rw [l1M_rowShift])) _))
    · refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hs
        (ne_top_of_le_ne_top hA (rowTail_le A N))) hs') ?_
      exact (l1M_imul_right hS').trans (mul_le_mul_left
          ((l1M_imul_left (hS.colShift N)).trans (by rw [l1M_rowShift])) _)
  have hK' : ∀ N, fnorm (X N - Y N) ≤ K := fun N => (hK N).trans
    (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hs hA) hs')
      (mul_le_mul_left (mul_le_mul_right (rowTail_le A N) _) _))
  have hXb : ∀ N, fnorm (X N) ≤ K + K := fun N =>
    (fnorm_corner_le hSA N).trans (by
      refine le_add_of_le_of_nonneg (ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hs hA) hs') ?_) ENNReal.toReal_nonneg
      exact (l1M_imul_right hS').trans (mul_le_mul_left (l1M_imul_left hS) _))
  have hYb : ∀ N, fnorm (Y N) ≤ K + K + K := by
    intro N
    have : Y N = X N - (X N - Y N) := by abel
    rw [this]
    exact (fnorm_sub_le _ _).trans (add_le_add (hXb N) (hK' N))
  have hlim : Tendsto (fun N => fnorm (X N - Y N)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => fnorm_nonneg _) hK (toReal_tendsto_zero ?_)
    have h1 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul (tendsto_rowTail hA)
      (Or.inr hs)) (b := s') (Or.inr hs')
    simpa using h1
  have hYt : Tendsto (fun N => (1 + Y N).det) atTop (𝓝 (fdet A)) := by
    simp_rw [hY]; exact tendsto_fdet hA
  exact tendsto_nhds_unique (tendsto_fdet hSA) (tendsto_det_of_perturb hYt hlim
    (fun N => (hXb N).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)) hYb)

/-- **Transposition invariance**. -/
theorem fdet_transpose (A : ℕ → ℕ → ℂ) : fdet (fun i j => A j i) = fdet A := by
  unfold fdet
  congr 1
  funext N
  rw [cornerDet, cornerDet, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [corner, Matrix.one_apply, eq_comm]

/-! ### The bimultiplicative functional -/

namespace RCMat

variable {u ub v vb : ℤ → ℂ}

lemma l1M_amat_le (hu : FPair u ub) (hv : FPair v vb) :
    l1M (amat hu hv).1 ≤ l1Z ub * (l1M (Hk u) * l1Z v) * l1Z vb := by
  show l1M (imul (imul (Tl ub) (imul (Hk u) (Hk v))) (Tu vb)) ≤ _
  refine (l1M_imul_right (rc_Tu vb)).trans (mul_le_mul_left ?_ _)
  refine (l1M_imul_left (rc_Tl ub)).trans (mul_le_mul_right ?_ _)
  exact l1M_imul_right (rc_Hk v)

lemma l1M_amat_ne_top (hu : FPair u ub) (hv : FPair v vb) (hW : l1M (Hk u) ≠ ∞) :
    l1M (amat hu hv).1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hu.l1b
    (ENNReal.mul_ne_top hW hv.l1)) hv.l1b) (l1M_amat_le hu hv)

end RCMat

open RCMat in
/-- `Φ(a₊, a₋) = det (I + A) = det T(a₊⁻¹) T(a₋) T(a₊) T(a₋⁻¹)`. -/
noncomputable def phiWH {u ub v vb : ℤ → ℂ} (hu : FPair u ub) (hv : FPair v vb) : ℂ :=
  fdet (amat hu hv).1

lemma upperTri_Tu {f : ℤ → ℂ} (hf : OneSided f) : UpperTri (Tu f) :=
  fun l j h => hf _ (by omega)

open RCMat in
/-- **Multiplicativity in the anti-analytic factor.** -/
theorem phiWH_conv_v {u ub v vb v₁ vb₁ v₂ vb₂ : ℤ → ℂ} (hu : FPair u ub) (h₁ : FPair v₁ vb₁)
    (h₂ : FPair v₂ vb₂) (hv : FPair v vb) (ev : v = conv v₁ v₂) (evb : vb = conv vb₁ vb₂)
    (hW : l1M (Hk u) ≠ ∞) : phiWH hu hv = phiWH hu h₁ * phiWH hu h₂ := by
  have key := congrArg Subtype.val (amat_conv hu h₁ h₂ hv ev evb)
  simp only [add_val, mul_val] at key
  have hA1 := l1M_amat_ne_top hu h₁ hW
  have hA2 := l1M_amat_ne_top hu h₂ hW
  have hA' : l1M (imul (imul (Tu v₁) (amat hu h₂).1) (Tu vb₁)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top h₁.l1 hA2) h₁.l1b)
      ((l1M_imul_right (rc_Tu vb₁)).trans (mul_le_mul_left (l1M_imul_left (rc_Tu v₁)) _))
  unfold phiWH
  rw [key]
  change fdet ((amat hu h₁).1 + imul (imul (Tu v₁) (amat hu h₂).1) (Tu vb₁) +
    imul (amat hu h₁).1 (imul (imul (Tu v₁) (amat hu h₂).1) (Tu vb₁))) = _
  rw [fdet_add_add_imul hA1 hA', fdet_conj (rc_Tu v₁) (rc_Tu vb₁) h₁.l1 h₁.l1b
    (upperTri_Tu h₁.osb) (congrArg Subtype.val h₁.tu_mul) hA2]

open RCMat in
lemma phiWH_swap {u ub v vb : ℤ → ℂ} (hu : FPair u ub) (hv : FPair v vb) :
    phiWH hu hv = phiWH hv hu := by
  unfold phiWH
  rw [← trM_amat]
  exact (fdet_transpose _).symm

/-- **Multiplicativity in the analytic factor** (by transposition). -/
theorem phiWH_conv_u {u ub v vb u₁ ub₁ u₂ ub₂ : ℤ → ℂ} (hv : FPair v vb) (h₁ : FPair u₁ ub₁)
    (h₂ : FPair u₂ ub₂) (hu : FPair u ub) (eu : u = conv u₁ u₂) (eub : ub = conv ub₁ ub₂)
    (hW : l1M (Hk v) ≠ ∞) : phiWH hu hv = phiWH h₁ hv * phiWH h₂ hv := by
  rw [phiWH_swap, phiWH_swap h₁, phiWH_swap h₂]
  exact phiWH_conv_v hv h₁ h₂ hu eu eub hW

/-! ### The Toeplitz determinant as a truncated Fredholm determinant -/

lemma corner_imul_lower {L : ℕ → ℕ → ℂ} (hL : ∀ i k, i < k → L i k = 0) (Q : ℕ → ℕ → ℂ)
    (N : ℕ) : corner (imul L Q) N = corner L N * corner Q N := by
  ext i j
  simp only [corner, Matrix.of_apply, Matrix.mul_apply, imul]
  rw [tsum_eq_sum (s := Finset.range N), ← Fin.sum_univ_eq_sum_range
    (f := fun k => L i k * Q k j)]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  rw [hL i k (by omega), zero_mul]

lemma det_corner_Tl {u : ℤ → ℂ} (hu : OneSided u) (h0 : u 0 = 1) (N : ℕ) :
    (corner (Tl u) N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [corner, Tl, h0]
  · intro i j hij
    simp only [corner, Tl, Matrix.of_apply]
    exact hu _ (by have : (i : ℕ) < j := hij; omega)

lemma det_corner_Tu {v : ℤ → ℂ} (hv : OneSided v) (h0 : v 0 = 1) (N : ℕ) :
    (corner (Tu v) N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [corner, Tu, h0]
  · intro i j hij
    simp only [corner, Tu, Matrix.of_apply]
    exact hv _ (by have : (j : ℕ) < i := hij; omega)

open RCMat in
/-- **Finite Wiener–Hopf identity, commutator form**: `det P_N T(a₋) T(a₊) P_N = det (I + A_N)`. -/
theorem det_corner_Tu_Tl {u ub v vb : ℤ → ℂ} (hu : FPair u ub) (hv : FPair v vb)
    (hu0 : u 0 = 1) (hv0 : v 0 = 1) (N : ℕ) :
    (corner (imul (Tu v) (Tl u)) N).det = cornerDet (amat hu hv).1 N := by
  have hring : tu v hv.l1 * tl u hu.l1 = tl u hu.l1 * bmat hu hv * tu v hv.l1 := by
    have c1 : ∀ z, tl u hu.l1 * (tl ub hu.l1b * z) = z := fun z => by
      rw [← mul_assoc, hu.tl_mul, one_mul]
    have c2 : tu vb hv.l1b * tu v hv.l1 = 1 := hv.tu_mul'
    simp only [bmat, mul_assoc, c1, c2, mul_one]
  have h := congrArg (fun X : RCMat => (corner X.1 N).det) hring
  simp only [mul_val] at h
  change (corner (imul (Tu v) (Tl u)) N).det = _ at h
  rw [h]
  change (corner (imul (imul (Tl u) (bmat hu hv).1) (Tu v)) N).det = _
  rw [corner_imul_upper (upperTri_Tu hv.os), corner_imul_lower (L := Tl u)
    (fun i k hik => by simp only [Tl]; exact hu.os _ (by omega)), Matrix.det_mul, Matrix.det_mul,
    det_corner_Tl hu.os hu0, det_corner_Tu hv.os hv0, one_mul, mul_one, bmat_eq, add_val,
    corner_add, cornerDet]
  congr 1
  ext i j
  simp [corner, idMat, Matrix.one_apply, Fin.ext_iff]

lemma l1Z_ne_top_of_geomSeq {f : ℤ → ℂ} {C ρ : ℝ} (hf : GeomSeq f C ρ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : l1Z f ≠ ∞ :=
  tsum_eNorm_ne_top_iff_summable_norm.2 (hf.summable_norm hρ0 hρ1)

lemma conv_eq_of_convInv {f g : ℤ → ℂ} (h : ConvInv f g) : conv f g = deltaZ :=
  funext fun n => h n

lemma WHData.fpairU {u ub v vb : ℤ → ℂ} {C ρ : ℝ} (H : WHData u ub v vb C ρ) : FPair u ub :=
  ⟨H.gu.zero_of_neg, H.gub.zero_of_neg, l1Z_ne_top_of_geomSeq H.gu H.ρ_pos H.ρ_lt,
    l1Z_ne_top_of_geomSeq H.gub H.ρ_pos H.ρ_lt, conv_eq_of_convInv H.conv_u⟩

lemma WHData.fpairV {u ub v vb : ℤ → ℂ} {C ρ : ℝ} (H : WHData u ub v vb C ρ) : FPair v vb :=
  ⟨H.gv.zero_of_neg, H.gvb.zero_of_neg, l1Z_ne_top_of_geomSeq H.gv H.ρ_pos H.ρ_lt,
    l1Z_ne_top_of_geomSeq H.gvb H.ρ_pos H.ρ_lt, by rw [conv_comm]; exact conv_eq_of_convInv H.conv_v⟩

open RCMat in
/-- The truncated determinants of `szegoK c` are those of the commutator matrix `A`. -/
theorem cornerDet_szegoK_eq {c : ℤ → ℂ} (hc : GeomLog c) {C ρ : ℝ}
    (H : WHData (whU c) (whUb c) (whV c) (whVb c) C ρ)
    (hu : ∀ θ : ℝ, HasSum (fun n : ℤ => whU c n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)))
        (Complex.exp (gPlus c (Complex.exp ((θ : ℂ) * Complex.I)))))
    (hv : ∀ θ : ℝ, HasSum (fun n : ℤ => whV c n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)))
        (Complex.exp (gMinus c (Complex.exp ((θ : ℂ) * Complex.I))))) (N : ℕ) :
    cornerDet (szegoK c) N = cornerDet (amat H.fpairU H.fpairV).1 N := by
  have hentry : (Matrix.of fun i j : Fin N => circleFourierCoeff (expSymbol c)
      ((i : ℤ) - (j : ℤ))) = Complex.exp (c 0) • corner (imul (Tu (whV c)) (Tl (whU c))) N := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, corner, imul, Tu, Tl]
    exact circleFourierCoeff_expSymbol hc H hu hv i j
  have h1 := toeplitzDet_expSymbol_eq hc N
  rw [toeplitzDet, hentry, Matrix.det_smul, Fintype.card_fin, ← Complex.exp_nat_mul,
    det_corner_Tu_Tl H.fpairU H.fpairV H.u0 H.v0] at h1
  exact (mul_left_cancel₀ (Complex.exp_ne_zero _) h1).symm

/-! ### Coefficient bounds from Cauchy's estimate -/

section Cauchy

open Complex Real

/-- **Cauchy's estimate on a circle of radius `R > 1`**: if `‖F‖ ≤ K` on `|z| = R`, then the
circle coefficients of `F` satisfy `‖F̂_n‖ ≤ K R^{-n}` and vanish for `n < 0`. -/
theorem geomSeq_circleCoeff {F : ℂ → ℂ} {R₀ R K : ℝ} (hR1 : 1 < R) (hRR : R < R₀)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R₀)) (hK : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ K) :
    GeomSeq (circleCoeff F) K R⁻¹ := by
  have hR0 : 0 < R := by linarith
  set Rn : NNReal := ⟨R, hR0.le⟩ with hRn
  have hd : DifferentiableOn ℂ F (Metric.closedBall 0 (Rn : ℝ)) :=
    hF.mono (Metric.closedBall_subset_ball hRR)
  have hP := DifferentiableOn.hasFPowerSeriesOnBall hd (by rw [hRn]; exact_mod_cast hR0)
  set P := cauchyPowerSeries F 0 (Rn : ℝ)
  set a : ℤ → ℂ := fun n => if 0 ≤ n then P.coeff n.toNat else 0 with ha
  have hcont : ContinuousOn (fun θ : ℝ => ‖F (circleMap 0 R θ)‖) (Set.uIcc 0 (2 * π)) := by
    refine (continuous_norm.comp_continuousOn ?_)
    refine hd.continuousOn.comp (continuous_circleMap 0 R).continuousOn fun θ _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hR0]
    exact le_rfl
  have hM : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖F (circleMap 0 R θ)‖ ≤ K := by
    have h1 : ∫ θ in (0 : ℝ)..2 * π, ‖F (circleMap 0 R θ)‖ ≤ ∫ θ in (0 : ℝ)..2 * π, K :=
      intervalIntegral.integral_mono_on (by positivity) (hcont.intervalIntegrable)
        intervalIntegrable_const fun θ _ => hK _ (by simp [abs_of_pos hR0])
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖F (circleMap 0 R θ)‖
        ≤ (2 * π)⁻¹ * (2 * π * K) := by gcongr
      _ = K := by field_simp
  have hbound : GeomSeq a K R⁻¹ := by
    refine ⟨fun n hn => by simp [ha, not_le.mpr hn], fun n => ?_⟩
    simp only [ha]
    split_ifs with hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      simp only [Int.toNat_natCast, zpow_natCast]
      have h1 := norm_cauchyPowerSeries_le F 0 (Rn : ℝ) k
      have hRabs : |((Rn : NNReal) : ℝ)| = R := abs_of_pos hR0
      rw [hRabs] at h1
      rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef, inv_pow]
      refine h1.trans ?_
      rw [inv_pow]
      gcongr
      exact hM
    · simp only [norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hK R (by simp [abs_of_pos hR0])))
        (zpow_nonneg (by positivity) _)
  have hsum : ∀ θ : ℝ, HasSum (fun n : ℤ => a n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
      (F (Complex.exp ((θ : ℂ) * I))) := by
    intro θ
    set z := Complex.exp ((θ : ℂ) * I) with hz
    have hz1 : ‖z‖ = 1 := by rw [hz]; exact Complex.norm_exp_ofReal_mul_I θ
    have hmem : z ∈ Metric.eball (0 : ℂ) (Rn : ENNReal) := by
      rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, ← ofReal_norm, hz1]
      have : (1 : NNReal) < Rn := by
        rw [← NNReal.coe_lt_coe]; exact hR1
      simpa using this
    have hs := hP.hasSum hmem
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at hs
    have := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ =>
      (if 0 ≤ n then P.coeff n.toNat else 0) * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
      (hs.congr_fun ?_) (hasSum_zero.congr_fun ?_)
    · simpa [ha] using this
    · intro n
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hz, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    · intro n
      simp only [show ¬ ((0 : ℤ) ≤ -((n : ℤ) + 1)) by omega, ↓reduceIte, zero_mul]
  have heq : circleCoeff F = a := by
    funext d
    have hfun : (fun θ : ℝ => F (Complex.exp ((θ : ℂ) * I))) =
        fun θ : ℝ => ∑' n : ℤ, a n * Complex.exp (((id n : ℤ) : ℂ) * ((θ : ℂ) * I)) :=
      funext fun θ => (hsum θ).tsum_eq.symm
    rw [circleCoeff, hfun, circleFourierCoeff_tsum a id
      (hbound.summable_norm (by positivity) (inv_lt_one_of_one_lt₀ hR1)) d]
    simp only [id]
    exact tsum_ite_eq d a
  rw [heq]; exact hbound

lemma continuous_circle_comp {F : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R₀)) :
    Continuous fun θ : ℝ => F (Complex.exp ((θ : ℂ) * I)) := by
  refine hF.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp_ofReal_mul_I]; exact hR₀

lemma circleCoeff_sub {F G : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R₀)) (hG : DifferentiableOn ℂ G (Metric.ball 0 R₀))
    (n : ℤ) : circleCoeff (fun z => F z - G z) n = circleCoeff F n - circleCoeff G n := by
  simp only [circleCoeff, circleFourierCoeff, sub_mul]
  rw [intervalIntegral.integral_sub, mul_sub]
  · exact ((continuous_circle_comp hR₀ hF).mul (by fun_prop)).intervalIntegrable _ _
  · exact ((continuous_circle_comp hR₀ hG).mul (by fun_prop)).intervalIntegrable _ _

lemma circleCoeff_const_mul (s : ℂ) (F : ℂ → ℂ) (n : ℤ) :
    circleCoeff (fun z => s * F z) n = s * circleCoeff F n :=
  circleFourierCoeff_const_mul s _ n

lemma circleCoeff_one (n : ℤ) : circleCoeff (fun _ => (1 : ℂ)) n = deltaZ n :=
  circleFourierCoeff_one n

end Cauchy

/-! ### Geometric bounds -/

lemma eNorm_le_of_geomSeq {f : ℤ → ℂ} {C ρ : ℝ} (hf : GeomSeq f C ρ) (hρ0 : 0 ≤ ρ) (n : ℕ) :
    ‖f n‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal ρ ^ n := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow hρ0, ← ENNReal.ofReal_mul hf.C_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using hf.bound n

lemma geom_ofReal_tsum {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ENNReal.ofReal ρ ^ n = ENNReal.ofReal (1 - ρ)⁻¹ := by
  rw [ENNReal.tsum_geometric, ENNReal.ofReal_inv_of_pos (by linarith),
    ENNReal.ofReal_sub _ hρ0, ENNReal.ofReal_one]

lemma l1Z_le_of_geomSeq {f : ℤ → ℂ} {C ρ : ℝ} (hf : GeomSeq f C ρ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : l1Z f ≤ ENNReal.ofReal (C / (1 - ρ)) := by
  rw [l1Z, tsum_of_nat_of_neg_add_one (f := fun n : ℤ => ‖f n‖ₑ) CompleteLattice.summable
    CompleteLattice.summable]
  have h0 : ∀ k : ℕ, ‖f (-((k : ℤ) + 1))‖ₑ = 0 := fun k => by
    rw [hf.zero_of_neg _ (by omega)]; simp
  simp only [h0, tsum_zero, add_zero]
  calc ∑' k : ℕ, ‖f k‖ₑ ≤ ∑' k : ℕ, ENNReal.ofReal C * ENNReal.ofReal ρ ^ k :=
        tsum_le_tsum fun k => eNorm_le_of_geomSeq hf hρ0.le k
    _ = ENNReal.ofReal (C / (1 - ρ)) := by
        rw [ENNReal.tsum_mul_left, geom_ofReal_tsum hρ0.le hρ1, ← ENNReal.ofReal_mul hf.C_nonneg,
          div_eq_mul_inv]

lemma l1M_Hk_le_of_geomSeq {f : ℤ → ℂ} {C ρ : ℝ} (hf : GeomSeq f C ρ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : l1M (Hk f) ≤ ENNReal.ofReal (C / (1 - ρ) ^ 2) := by
  rw [l1M_eq]
  have hterm : ∀ i j : ℕ, ‖Hk f i j‖ₑ ≤
      ENNReal.ofReal C * (ENNReal.ofReal ρ ^ i * ENNReal.ofReal ρ ^ j) := by
    intro i j
    have h := eNorm_le_of_geomSeq hf hρ0.le (i + j + 1)
    simp only [Hk]
    push_cast at h
    refine h.trans ?_
    gcongr
    rw [← pow_add]
    exact pow_le_pow_of_le_one (zero_le)
      (ENNReal.ofReal_le_one.2 hρ1.le) (by omega)
  calc ∑' i, ∑' j, ‖Hk f i j‖ₑ ≤ ∑' i : ℕ, ∑' j : ℕ,
        ENNReal.ofReal C * (ENNReal.ofReal ρ ^ i * ENNReal.ofReal ρ ^ j) :=
        tsum_le_tsum fun i => tsum_le_tsum fun j => hterm i j
    _ = ENNReal.ofReal (C / (1 - ρ) ^ 2) := by
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, geom_ofReal_tsum hρ0.le hρ1]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hf.C_nonneg]
        congr 1
        field_simp

/-! ### The Wiener–Hopf factors `e^{s g}` -/

/-- Coefficients of `e^{s g(z)}` on the unit circle. -/
noncomputable def fac (g : ℂ → ℂ) (s : ℂ) : ℤ → ℂ := circleCoeff fun z => Complex.exp (s * g z)

section factors

variable {g : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀) (hg : DifferentiableOn ℂ g (Metric.ball 0 R₀))
include hR₀ hg

lemma fac_spec (s : ℂ) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ GeomSeq (fac g s) C ρ ∧
      fac g s 0 = Complex.exp (s * g 0) ∧
      ∀ θ : ℝ, HasSum (fun n : ℤ => fac g s n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)))
        (Complex.exp (s * g (Complex.exp ((θ : ℂ) * Complex.I)))) :=
  factor_spec hR₀ (hg.const_mul s)

lemma l1Z_fac_ne_top (s : ℂ) : l1Z (fac g s) ≠ ∞ := by
  obtain ⟨C, ρ, h0, h1, hG, -, -⟩ := fac_spec hR₀ hg s
  exact l1Z_ne_top_of_geomSeq hG h0 h1

lemma l1M_Hk_fac_ne_top (s : ℂ) : l1M (Hk (fac g s)) ≠ ∞ := by
  obtain ⟨C, ρ, h0, h1, hG, -, -⟩ := fac_spec hR₀ hg s
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (l1M_Hk_le_of_geomSeq hG h0 h1)

lemma fac_mul_eq_conv (s s' : ℂ) : fac g (s + s') = conv (fac g s) (fac g s') := by
  obtain ⟨C, ρ, h0, h1, hG, -, hF⟩ := fac_spec hR₀ hg s
  obtain ⟨C', ρ', h0', h1', hG', -, hF'⟩ := fac_spec hR₀ hg s'
  funext d
  have := circleFourierCoeff_mul (hG.summable_norm h0 h1) (hG'.summable_norm h0' h1') (s := 1)
    (by norm_num) hF (fun θ => by simpa using hF' θ) d
  simp only [one_mul] at this
  rw [fac, circleCoeff, conv, ← this]
  congr 1
  funext θ
  rw [← Complex.exp_add, add_mul]

lemma fpair_fac (s : ℂ) : FPair (fac g s) (fac g (-s)) := by
  obtain ⟨C, ρ, h0, h1, hG, -, hF⟩ := fac_spec hR₀ hg s
  obtain ⟨C', ρ', h0', h1', hG', -, hF'⟩ := fac_spec hR₀ hg (-s)
  refine ⟨hG.zero_of_neg, hG'.zero_of_neg, l1Z_ne_top_of_geomSeq hG h0 h1,
    l1Z_ne_top_of_geomSeq hG' h0' h1', ?_⟩
  have := fac_mul_eq_conv hR₀ hg s (-s)
  rw [← this, add_neg_cancel]
  funext n
  simp only [fac, zero_mul, Complex.exp_zero]
  exact circleCoeff_one n

lemma fac_zero_index (hg0 : g 0 = 0) (s : ℂ) : fac g s 0 = 1 := by
  obtain ⟨C, ρ, h0, h1, hG, h00, hF⟩ := fac_spec hR₀ hg s
  rw [h00, hg0, mul_zero, Complex.exp_zero]

end factors

lemma fac_zero (g : ℂ → ℂ) : fac g 0 = deltaZ := by
  funext n; simp only [fac, zero_mul, Complex.exp_zero]; exact circleCoeff_one n

/-! ### The bimultiplicative function `ψ(s, t)` -/

/-- `det (I + A)` for coefficient data, `A = T(ū) H(u) H(v) T(ṽ̄)`. -/
noncomputable def phiF (u ub v vb : ℤ → ℂ) : ℂ :=
  fdet (imul (imul (Tl ub) (imul (Hk u) (Hk v))) (Tu vb))

lemma phiWH_eq {u ub v vb : ℤ → ℂ} (hu : FPair u ub) (hv : FPair v vb) :
    phiWH hu hv = phiF u ub v vb := rfl

/-- `ψ(s, t) = det T(a₊^{-s}) T(a₋^{t}) T(a₊^{s}) T(a₋^{-t})` with `a± = e^{g±}`. -/
noncomputable def psiS (gp gm : ℂ → ℂ) (s t : ℂ) : ℂ :=
  phiF (fac gp s) (fac gp (-s)) (fac gm t) (fac gm (-t))

lemma fdet_zero : fdet 0 = 1 := by
  have : cornerDet 0 = fun _ => 1 := by
    funext N
    have : corner 0 N = 0 := by ext i j; simp [corner]
    rw [cornerDet, this, add_zero, Matrix.det_one]
  rw [fdet, this]
  exact tendsto_const_nhds.limUnder_eq

lemma Hk_deltaZ : Hk deltaZ = 0 := by
  funext i j; simp only [Hk, deltaZ, Pi.zero_apply]; split_ifs with h <;> [omega; rfl]

lemma imul_zero_left (B : ℕ → ℕ → ℂ) : imul 0 B = 0 := by funext i j; simp [imul]
lemma imul_zero_right (B : ℕ → ℕ → ℂ) : imul B 0 = 0 := by funext i j; simp [imul]

section psi

variable {gp gm : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀) (hp : DifferentiableOn ℂ gp (Metric.ball 0 R₀))
  (hm : DifferentiableOn ℂ gm (Metric.ball 0 R₀))
include hR₀ hp hm

lemma psiS_add_left (s s' t : ℂ) : psiS gp gm (s + s') t = psiS gp gm s t * psiS gp gm s' t :=
  phiWH_conv_u (fpair_fac hR₀ hm t) (fpair_fac hR₀ hp s) (fpair_fac hR₀ hp s')
    (fpair_fac hR₀ hp (s + s')) (fac_mul_eq_conv hR₀ hp s s')
    (by rw [neg_add]; exact fac_mul_eq_conv hR₀ hp (-s) (-s')) (l1M_Hk_fac_ne_top hR₀ hm t)

lemma psiS_add_right (s t t' : ℂ) : psiS gp gm s (t + t') = psiS gp gm s t * psiS gp gm s t' :=
  phiWH_conv_v (fpair_fac hR₀ hp s) (fpair_fac hR₀ hm t) (fpair_fac hR₀ hm t')
    (fpair_fac hR₀ hm (t + t')) (fac_mul_eq_conv hR₀ hm t t')
    (by rw [neg_add]; exact fac_mul_eq_conv hR₀ hm (-t) (-t')) (l1M_Hk_fac_ne_top hR₀ hp s)

omit hR₀ hp hm in
lemma psiS_zero_left (t : ℂ) : psiS gp gm 0 t = 1 := by
  simp [psiS, phiF, fac_zero, Hk_deltaZ, imul_zero_left, imul_zero_right, fdet_zero]

omit hR₀ hp hm in
lemma psiS_zero_right (s : ℂ) : psiS gp gm s 0 = 1 := by
  simp [psiS, phiF, fac_zero, Hk_deltaZ, imul_zero_left, imul_zero_right, fdet_zero]

lemma psiS_nat_mul_left (k : ℕ) (a t : ℂ) : psiS gp gm (k * a) t = psiS gp gm a t ^ k := by
  induction k with
  | zero => simp [psiS_zero_left]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, psiS_add_left hR₀ hp hm, ih, pow_succ]

lemma psiS_nat_mul_right (k : ℕ) (s a : ℂ) : psiS gp gm s (k * a) = psiS gp gm s a ^ k := by
  induction k with
  | zero => simp [psiS_zero_right]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, psiS_add_right hR₀ hp hm, ih, pow_succ]

/-- **`ψ(1, 1) = ψ(1/n, 1/n)^{n²}`**. -/
lemma psiS_one_one (n : ℕ) (hn : n ≠ 0) :
    psiS gp gm 1 1 = psiS gp gm (1 / n) (1 / n) ^ (n * n) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e : (1 : ℂ) = n * (1 / n) := by field_simp
  calc psiS gp gm 1 1 = psiS gp gm (n * (1 / n)) 1 := by rw [← e]
    _ = psiS gp gm (1 / n) 1 ^ n := psiS_nat_mul_left hR₀ hp hm n _ _
    _ = psiS gp gm (1 / n) (n * (1 / n)) ^ n := by rw [← e]
    _ = (psiS gp gm (1 / n) (1 / n) ^ n) ^ n := by rw [psiS_nat_mul_right hR₀ hp hm]
    _ = psiS gp gm (1 / n) (1 / n) ^ (n * n) := by rw [← pow_mul]

end psi

end StatMech.Onsager.Szego
