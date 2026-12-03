/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.StrongSzegoKreinAlgebra
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!

# The Fredholm–Szegő identity

`StrongSzegoKreinAlgebra` (PR #54) proves `D_N(a) = e^{N c₀} det (I + K_N)` for a geometric
log-symbol `c` and reduces the strong Szegő limit to one named `Prop`, `FredholmSzegoIdentity`:
`det (I + K_N) → E(c) = exp (∑_{k ≥ 1} k c_k c_{-k})`. This file **proves** it.

## i. What is proved, and what is assumed

Proved here, with no hypothesis (standard axioms only):

* `fredholmSzegoIdentity : FredholmSzegoIdentity`;
* hence the **strong Szegő theorem for geometric log-symbols** (`strongSzego_geomLog`),
  `D_N(φ_β) → M(β)²` for McCoy–Wu's row symbol above `β_c` (`tendsto_toeplitzDet_yangSymbol`), and
  PR #36's bridge with `StrongSzegoTheorem` removed: `Ising.magnetization 2 β = yangMagnetization β`
  from `McCoyWuToeplitzIdentity β` and `PlusStateRowClustering β` alone
  (`ising2D_magnetization_eq_yang`, `yangLatticeHypothesesF_iff`).

Assumed: nothing new. PR #36's general `StrongSzegoTheorem` (all Krein-algebra symbols) is not
proved; only its geometric case, which is all the bridge uses.

## ii. The route (bimultiplicativity and the `1/n` trick)

Infinite matrices on `ℕ × ℕ` with bounded row and column `ℓ¹` sums form a ring (`RCMat`); lower
and upper Toeplitz matrices `Tl f`, `Tu f` and the Hankel matrix `Hk f` live in it.

1. `T(w) T(u) = T(u) T(w) + H(u) H(w)` for `u` analytic (`imul_Tu_Tl`), so with `a₊ = e^{g₊}`
   (coefficients `u`, inverse `ū`) and `a₋ = e^{g₋}` (`v`, `v̄`),
   `T(ū) T(v) T(u) T(v̄) = I + A`, `A = T(ū) H(u) H(v) T(v̄)`, an `ℓ¹` matrix (`bmat_eq`).
2. `D_N(a) / G^N = det (I + A_N)` (`cornerDet_szegoK_eq`), so the limit is `fdet A`, the limit of
   the truncated determinants (`tendsto_fdet`).
3. `fdet` is multiplicative on `I + ℓ¹` (`fdet_add_add_imul`) and invariant under conjugation by
   unit-triangular Toeplitz matrices (`fdet_conj`) and transposition (`fdet_transpose`), so
   `ψ(s, t) = fdet A` for the factors `e^{s g₊}`, `e^{t g₋}` is multiplicative in each variable
   (`phiWH_conv_v`, `phiWH_conv_u`, `psiS_add_left`, `psiS_add_right`), and
   `ψ(1, 1) = ψ(1/n, 1/n)^{n²}` (`psiS_one_one`).
4. Second order: `‖det (I + X) - 1 - tr X‖ ≤ 4 ‖X‖₁²` (`norm_fdet_sub_itrace_le`), Cauchy bounds on
   the factor coefficients, and a matrix estimate (`l1M_amat_estimate`) give
   `‖ψ(ε, ε) - 1 - ε² σ‖ ≤ 8 K⁴ |ε|³` with `σ = tr H(γ₊) H(γ₋)` (`norm_psiS_sub_le`).
5. `(1 + σ/m + O(m^{-3/2}))^m → e^σ` along `ε = m^{-1/2}`, so `ψ(1, 1) = e^σ`
   (`psiS_one_one_eq_exp`), and `σ = ∑_{k ≥ 1} k c_k c_{-k}` (`sigmaHk_gPlus_gMinus`).

## iii. References

- H. Widom, *Asymptotic behavior of block Toeplitz matrices and determinants II*,
  Adv. Math. 21 (1976) 1-29
- A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, 2nd ed., Springer (2006),
  Ch. 10
- A. Böttcher and H. Widom, *Szegő via Jacobi*, arXiv:math/0604009 (2006)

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

/-! ### Second-order expansion of the determinant -/

lemma norm_trace_le_fnorm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : ‖X.trace‖ ≤ fnorm X := by
  rw [Matrix.trace, fnorm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact Finset.single_le_sum (f := fun j => ‖X i j‖) (fun j _ => norm_nonneg _)
    (Finset.mem_univ i)

lemma fnorm_smul {N : ℕ} (r : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) :
    fnorm (r • X) = ‖r‖ * fnorm X := by
  simp [fnorm, Finset.mul_sum]

lemma eq_zero_of_fnorm_eq_zero {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (h : fnorm X = 0) :
    X = 0 := by
  ext i j
  have h1 : ‖X i j‖ ≤ fnorm X := (Finset.single_le_sum (f := fun j => ‖X i j‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i => ∑ j, ‖X i j‖) (fun i _ => by positivity) (Finset.mem_univ i))
  rw [h] at h1
  simpa using h1

/-- **Second-order bound**: `‖det (I + X) - 1 - tr X‖ ≤ 4 ‖X‖₁²` for `‖X‖₁ ≤ 1`
(maximum modulus for `z ↦ (det (I + zX) - 1 - z tr X) / z²` on `|z| = 1/‖X‖₁`). -/
theorem norm_det_one_add_sub_trace_le {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : fnorm X ≤ 1) : ‖(1 + X).det - 1 - X.trace‖ ≤ 4 * fnorm X ^ 2 := by
  rcases (fnorm_nonneg X).eq_or_lt with h0 | hpos
  · rw [eq_zero_of_fnorm_eq_zero h0.symm]; simp [fnorm]
  set S := fnorm X with hS
  set q : Polynomial ℂ := (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) •
    X.map Polynomial.C)).divX.divX
  have hq : ∀ r : ℂ, (1 + r • X).det = 1 + X.trace * r + q.eval r * r ^ 2 :=
    fun r => Matrix.det_one_add_smul r X
  have h1 : (1 + X).det - 1 - X.trace = q.eval 1 := by
    have := hq 1; rw [one_smul] at this; rw [this]; ring
  rw [h1]
  set R := S⁻¹ with hR
  have hR0 : 0 < R := inv_pos.2 hpos
  have hR1 : 1 ≤ R := by rw [hR]; exact one_le_inv₀ hpos |>.2 hX
  have hRS : R * S = 1 := inv_mul_cancel₀ hpos.ne'
  have hsph : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R), ‖q.eval z‖ ≤ 4 * S ^ 2 := by
    intro z hz
    rw [frontier_ball _ hR0.ne', mem_sphere_zero_iff_norm] at hz
    have hz2 : q.eval z * z ^ 2 = (1 + z • X).det - 1 - X.trace * z := by rw [hq]; ring
    have hdet : ‖(1 + z • X).det - 1‖ ≤ Real.exp 1 := by
      have := norm_det_one_add_sub_le (z • X) 0
      simp only [add_zero, Matrix.det_one, Matrix.zero_apply, sub_zero, norm_zero] at this
      have e : ∑ i, ∑ j, ‖(z • X) i j‖ = 1 := by
        show fnorm (z • X) = 1
        rw [fnorm_smul, hz, ← hS, hRS]
      rw [e, one_mul] at this
      exact this
    have htr : ‖X.trace * z‖ ≤ 1 := by
      rw [norm_mul, hz, mul_comm, ← hRS]
      exact mul_le_mul_of_nonneg_left (norm_trace_le_fnorm X) hR0.le
    have hbound : ‖q.eval z‖ * R ^ 2 ≤ 4 := by
      rw [← hz, ← norm_pow, ← norm_mul, hz2]
      calc ‖(1 + z • X).det - 1 - X.trace * z‖ ≤ ‖(1 + z • X).det - 1‖ + ‖X.trace * z‖ :=
            norm_sub_le _ _
        _ ≤ Real.exp 1 + 1 := add_le_add hdet htr
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hR2 : S ^ 2 * R ^ 2 = 1 := by rw [← mul_pow, mul_comm, hRS, one_pow]
    calc ‖q.eval z‖ = ‖q.eval z‖ * R ^ 2 * S ^ 2 := by
          rw [mul_assoc, mul_comm (R ^ 2), hR2, mul_one]
      _ ≤ 4 * S ^ 2 := by gcongr
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (Polynomial.differentiable q).diffContOnCl hsph ?_
  rw [closure_ball _ hR0.ne', Metric.mem_closedBall, dist_zero_right, norm_one]
  exact hR1

/-! ### Trace and the infinite second-order bound -/

/-- The trace `∑ A_{ii}`. -/
noncomputable def itrace (A : ℕ → ℕ → ℂ) : ℂ := ∑' i, A i i

lemma summable_diag {A : ℕ → ℕ → ℂ} (hA : l1M A ≠ ∞) : Summable fun i => A i i :=
  Summable.of_norm ((summable_of_l1M hA).comp_injective (i := fun i : ℕ => (i, i))
    fun a b h => by simpa using h)

lemma norm_itrace_le {A : ℕ → ℕ → ℂ} (hA : l1M A ≠ ∞) : ‖itrace A‖ ≤ (l1M A).toReal := by
  rw [← toReal_eNorm]
  refine ENNReal.toReal_mono hA (eNorm_tsum_le_tsum_eNorm.trans ?_)
  exact tsum_comp_le_tsum_of_injective (f := fun i : ℕ => (i, i)) (fun a b h => by simpa using h)
    (fun p : ℕ × ℕ => ‖A p.1 p.2‖ₑ)

lemma itrace_sub {A B : ℕ → ℕ → ℂ} (hA : l1M A ≠ ∞) (hB : l1M B ≠ ∞) :
    itrace (A - B) = itrace A - itrace B :=
  (summable_diag hA).tsum_sub (summable_diag hB)

lemma tendsto_trace_corner {A : ℕ → ℕ → ℂ} (hA : l1M A ≠ ∞) :
    Tendsto (fun N => (corner A N).trace) atTop (𝓝 (itrace A)) := by
  have h := (summable_diag hA).hasSum.tendsto_sum_nat
  refine h.congr fun N => ?_
  rw [Matrix.trace, ← Fin.sum_univ_eq_sum_range (f := fun i => A i i)]
  rfl

/-- `‖det (I + A) - 1 - tr A‖ ≤ 4 ‖A‖₁²` for `‖A‖₁ ≤ 1`. -/
theorem norm_fdet_sub_itrace_le {A : ℕ → ℕ → ℂ} (hA : l1M A ≠ ∞) (h1 : (l1M A).toReal ≤ 1) :
    ‖fdet A - 1 - itrace A‖ ≤ 4 * (l1M A).toReal ^ 2 := by
  have ht : Tendsto (fun N => cornerDet A N - 1 - (corner A N).trace) atTop
      (𝓝 (fdet A - 1 - itrace A)) :=
    ((tendsto_fdet hA).sub_const 1).sub (tendsto_trace_corner hA)
  refine le_of_tendsto' ht.norm fun N => ?_
  refine (norm_det_one_add_sub_trace_le (corner A N) ((fnorm_corner_le hA N).trans h1)).trans ?_
  gcongr
  · exact fnorm_nonneg _
  · exact fnorm_corner_le hA N

/-! ### The matrix estimate -/

lemma Hk_sub_deltaZ (f : ℤ → ℂ) : Hk (f - deltaZ) = Hk f := by
  funext i j; simp only [Hk, Pi.sub_apply, deltaZ]; rw [ite_eq_right_iff.2 (fun h => by omega), sub_zero]

lemma rc_Hk' (f : ℤ → ℂ) : RCBdd (Hk f) (l1Z (f - deltaZ)) := by
  simpa [Hk_sub_deltaZ] using rc_Hk (f - deltaZ)

lemma l1Z_sub_ne_top {f g : ℤ → ℂ} (hf : l1Z f ≠ ∞) (hg : l1Z g ≠ ∞) : l1Z (f - g) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) ?_
  rw [l1Z, l1Z, l1Z, ← tsum_add]
  refine tsum_le_tsum fun n => ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
    (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le (f n) (g n))

lemma l1Z_deltaZ : l1Z deltaZ = 1 := by
  rw [l1Z]
  have : (fun n => ‖deltaZ n‖ₑ) = fun n => if n = 0 then 1 else 0 := by
    funext n; by_cases h : n = 0 <;> simp [deltaZ, h]
  rw [this, tsum_ite_eq]

namespace RCMat

lemma tl_sub_delta {f : ℤ → ℂ} (hf : l1Z f ≠ ∞) (hd : l1Z (f - deltaZ) ≠ ∞) :
    tl f hf = 1 + tl (f - deltaZ) hd :=
  ext (by
    funext i j; rw [add_val, one_val]
    show Tl f i j = idMat i j + Tl (f - deltaZ) i j
    by_cases h : i = j
    · subst h; simp [Tl, idMat, deltaZ]
    · have : (i : ℤ) - j ≠ 0 := by omega
      simp [Tl, idMat, deltaZ, h, this])

lemma tu_sub_delta {f : ℤ → ℂ} (hf : l1Z f ≠ ∞) (hd : l1Z (f - deltaZ) ≠ ∞) :
    tu f hf = 1 + tu (f - deltaZ) hd :=
  ext (by
    funext i j; rw [add_val, one_val]
    show Tu f i j = idMat i j + Tu (f - deltaZ) i j
    by_cases h : i = j
    · subst h; simp [Tu, idMat, deltaZ]
    · have : (j : ℤ) - i ≠ 0 := by omega
      simp [Tu, idMat, deltaZ, h, this])

lemma hk_sub {f g : ℤ → ℂ} (hf : l1Z f ≠ ∞) (hg : l1Z g ≠ ∞) :
    hk (f - g) (l1Z_sub_ne_top hf hg) = hk f hf - hk g hg := ext (by funext i j; rw [sub_val]; rfl)

end RCMat

open RCMat in
/-- **The matrix estimate**: with first-order quantities `≤ x`, second-order `≤ x²` and the
factors `≤ y`, `‖T(ū) H(u) H(v) T(ṽ̄) - H(a) H(b)‖₁ ≤ 4 y x³` and `‖T(ū) H(u) H(v) T(ṽ̄)‖₁ ≤ y² x²`. -/
theorem l1M_amat_estimate {u ub v vb a b : ℤ → ℂ} (hu : l1Z u ≠ ∞) (hub : l1Z ub ≠ ∞)
    (hv : l1Z v ≠ ∞) (hvb : l1Z vb ≠ ∞) (ha : l1Z a ≠ ∞) (hb : l1Z b ≠ ∞) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 1 ≤ y)
    (h_ub : l1Z ub ≤ ENNReal.ofReal y) (h_vb : l1Z vb ≤ ENNReal.ofReal y)
    (h_dub : l1Z (ub - deltaZ) ≤ ENNReal.ofReal x) (h_dvb : l1Z (vb - deltaZ) ≤ ENNReal.ofReal x)
    (h_Hu : l1M (Hk u) ≤ ENNReal.ofReal x) (h_dv : l1Z (v - deltaZ) ≤ ENNReal.ofReal x)
    (h_Ha : l1M (Hk a) ≤ ENNReal.ofReal x) (h_ru : l1M (Hk (u - a)) ≤ ENNReal.ofReal (x ^ 2))
    (h_rv : l1Z (v - b - deltaZ) ≤ ENNReal.ofReal (x ^ 2)) :
    l1M (imul (imul (Tl ub) (imul (Hk u) (Hk v))) (Tu vb) - imul (Hk a) (Hk b)) ≤
        ENNReal.ofReal (4 * y * x ^ 3) ∧
      l1M (imul (imul (Tl ub) (imul (Hk u) (Hk v))) (Tu vb)) ≤ ENNReal.ofReal (y ^ 2 * x ^ 2) := by
  have hdub := l1Z_sub_ne_top hub (l1Z_deltaZ ▸ ENNReal.one_ne_top)
  have hdvb := l1Z_sub_ne_top hvb (l1Z_deltaZ ▸ ENNReal.one_ne_top)
  set L := tl ub hub
  set l := tl (ub - deltaZ) hdub
  set U := tu vb hvb
  set w := tu (vb - deltaZ) hdvb
  set P := hk u hu
  set Q := hk v hv
  set α := hk a ha
  set β := hk b hb
  have hL : L = 1 + l := tl_sub_delta hub hdub
  have hU : U = 1 + w := tu_sub_delta hvb hdvb
  have hid : L * (P * Q) * U - α * β =
      l * (P * Q) * U + P * Q * w + (P - α) * Q + α * (Q - β) := by
    rw [hL, hU]; noncomm_ring
  have hA : (L * (P * Q) * U).1 = imul (imul (Tl ub) (imul (Hk u) (Hk v))) (Tu vb) := rfl
  have hAB : (L * (P * Q) * U - α * β).1 =
      imul (imul (Tl ub) (imul (Hk u) (Hk v))) (Tu vb) - imul (Hk a) (Hk b) := rfl
  -- bounds on the pieces
  have rQ : RCBdd Q.1 (ENNReal.ofReal x) := (rc_Hk' v).mono h_dv
  have rl : RCBdd l.1 (ENNReal.ofReal x) := (rc_Tl _).mono h_dub
  have rw' : RCBdd w.1 (ENNReal.ofReal x) := (rc_Tu _).mono h_dvb
  have rU : RCBdd U.1 (ENNReal.ofReal y) := (rc_Tu _).mono h_vb
  have rL : RCBdd L.1 (ENNReal.ofReal y) := (rc_Tl _).mono h_ub
  have hPQ : l1M (P * Q).1 ≤ ENNReal.ofReal x * ENNReal.ofReal x :=
    (l1M_imul_right rQ).trans (by gcongr; exact h_Hu)
  have hQb : Q - β = hk (v - b) (l1Z_sub_ne_top hv hb) := (hk_sub hv hb).symm
  have hPa : P - α = hk (u - a) (l1Z_sub_ne_top hu ha) := (hk_sub hu ha).symm
  have rQb : RCBdd (Q - β).1 (ENNReal.ofReal (x ^ 2)) := by
    rw [hQb]; exact (rc_Hk' _).mono h_rv
  have t1 : l1M (l * (P * Q) * U).1 ≤ ENNReal.ofReal x * (ENNReal.ofReal x * ENNReal.ofReal x) *
      ENNReal.ofReal y :=
    (l1M_imul_right rU).trans (by gcongr; exact (l1M_imul_left rl).trans (by gcongr))
  have t2 : l1M (P * Q * w).1 ≤ ENNReal.ofReal x * ENNReal.ofReal x * ENNReal.ofReal x :=
    (l1M_imul_right rw').trans (by gcongr)
  have t3 : l1M ((P - α) * Q).1 ≤ ENNReal.ofReal (x ^ 2) * ENNReal.ofReal x :=
    (l1M_imul_right rQ).trans (by gcongr; rw [hPa]; exact h_ru)
  have t4 : l1M (α * (Q - β)).1 ≤ ENNReal.ofReal x * ENNReal.ofReal (x ^ 2) :=
    (l1M_imul_right rQb).trans (by gcongr; exact h_Ha)
  constructor
  · rw [← hAB, hid]
    simp only [add_val]
    refine (l1M_add_le _ _).trans ?_
    refine (add_le_add (l1M_add_le _ _) t4).trans ?_
    refine (add_le_add (add_le_add (l1M_add_le _ _) t3) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add t1 t2) le_rfl) le_rfl).trans ?_
    have hx2 : 0 ≤ x ^ 2 := by positivity
    have hy0 : 0 ≤ y := by linarith
    have e1 : ENNReal.ofReal x * (ENNReal.ofReal x * ENNReal.ofReal x) * ENNReal.ofReal y =
        ENNReal.ofReal (x * (x * x) * y) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hx, ENNReal.ofReal_mul hx]
    have e2 : ENNReal.ofReal x * ENNReal.ofReal x * ENNReal.ofReal x = ENNReal.ofReal (x * x * x) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hx]
    have e3 : ENNReal.ofReal (x ^ 2) * ENNReal.ofReal x = ENNReal.ofReal (x ^ 2 * x) := by
      rw [ENNReal.ofReal_mul hx2]
    have e4 : ENNReal.ofReal x * ENNReal.ofReal (x ^ 2) = ENNReal.ofReal (x * x ^ 2) := by
      rw [ENNReal.ofReal_mul hx]
    rw [e1, e2, e3, e4, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx3 : 0 ≤ x ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hy hx3]
  · rw [← hA]
    refine (l1M_imul_right rU).trans ?_
    have h1 : l1M (L * (P * Q)).1 ≤ ENNReal.ofReal y * (ENNReal.ofReal x * ENNReal.ofReal x) :=
      (l1M_imul_left rL).trans (by gcongr)
    refine (mul_le_mul_of_nonneg_right h1 zero_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

/-! ### Quantitative factor bounds -/

lemma GeomSeq.smul {f : ℤ → ℂ} {C ρ : ℝ} (hf : GeomSeq f C ρ) (s : ℂ) :
    GeomSeq (s • f) (‖s‖ * C) ρ :=
  ⟨fun n hn => by simp [hf.zero_of_neg n hn], fun n => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.bound n) (norm_nonneg _)⟩

section facbounds

open Complex

variable {g : ℂ → ℂ} {R₀ R M : ℝ} (hR1 : 1 < R) (hRR : R < R₀)
  (hg : DifferentiableOn ℂ g (Metric.ball 0 R₀)) (hM : ∀ z : ℂ, ‖z‖ = R → ‖g z‖ ≤ M)
include hR1 hRR hg hM

omit hR1 hRR hg hM in
lemma norm_mul_le_of_bound {s w : ℂ} (hw : ‖w‖ ≤ M) : ‖s * w‖ ≤ ‖s‖ * M := by
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)

lemma geomSeq_coeff_g : GeomSeq (circleCoeff g) M R⁻¹ := geomSeq_circleCoeff hR1 hRR hg hM

lemma geomSeq_fac {s : ℂ} (hs : ‖s‖ * M ≤ 1) : GeomSeq (fac g s) 3 R⁻¹ := by
  refine geomSeq_circleCoeff hR1 hRR ((hg.const_mul s).cexp) fun z hz => ?_
  rw [Complex.norm_exp]
  calc Real.exp (s * g z).re ≤ Real.exp 1 :=
        Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_mul_le_of_bound (hM z hz)).trans hs))
    _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le

lemma fac_sub_delta_eq (s : ℂ) :
    fac g s - deltaZ = circleCoeff fun z => Complex.exp (s * g z) - 1 := by
  have hR₀ : 1 < R₀ := by linarith
  funext n
  have := circleCoeff_sub hR₀ (F := fun z => Complex.exp (s * g z)) (G := fun _ => (1 : ℂ))
    ((hg.const_mul s).cexp) (differentiableOn_const 1) n
  rw [Pi.sub_apply, ← circleCoeff_one n, fac]; exact this.symm

lemma fac_sub_lin_eq (s : ℂ) :
    fac g s - deltaZ - s • circleCoeff g =
      circleCoeff fun z => Complex.exp (s * g z) - 1 - s * g z := by
  have hR₀ : 1 < R₀ := by linarith
  rw [fac_sub_delta_eq hR1 hRR hg hM s]
  funext n
  have := circleCoeff_sub hR₀ (F := fun z => Complex.exp (s * g z) - 1) (G := fun z => s * g z)
    (((hg.const_mul s).cexp).sub_const 1) (hg.const_mul s) n
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← circleCoeff_const_mul]; exact this.symm

lemma geomSeq_fac_sub_delta {s : ℂ} (hs : ‖s‖ * M ≤ 1) :
    GeomSeq (fac g s - deltaZ) (2 * (‖s‖ * M)) R⁻¹ := by
  rw [fac_sub_delta_eq hR1 hRR hg hM s]
  refine geomSeq_circleCoeff hR1 hRR (((hg.const_mul s).cexp).sub_const 1) fun z hz => ?_
  have hw := norm_mul_le_of_bound (s := s) (hM z hz)
  exact (Complex.norm_exp_sub_one_le (hw.trans hs)).trans (by linarith)

lemma geomSeq_fac_sub_lin {s : ℂ} (hs : ‖s‖ * M ≤ 1) :
    GeomSeq (fac g s - deltaZ - s • circleCoeff g) ((‖s‖ * M) ^ 2) R⁻¹ := by
  rw [fac_sub_lin_eq hR1 hRR hg hM s]
  refine geomSeq_circleCoeff hR1 hRR ((((hg.const_mul s).cexp).sub_const 1).sub
    (hg.const_mul s)) fun z hz => ?_
  have hw := norm_mul_le_of_bound (s := s) (hM z hz)
  exact (Complex.norm_exp_sub_one_sub_id_le (hw.trans hs)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hw 2)

end facbounds

/-! ### The second-order estimate for `ψ(ε, ε)` -/

section l1bounds

variable {g : ℂ → ℂ} {R₀ R M : ℝ} (hR1 : 1 < R) (hRR : R < R₀)
  (hg : DifferentiableOn ℂ g (Metric.ball 0 R₀)) (hM : ∀ z : ℂ, ‖z‖ = R → ‖g z‖ ≤ M)
  {s : ℂ} (hs : ‖s‖ * M ≤ 1)
include hR1 hRR hg hM hs

private lemma q_facts : 0 < R⁻¹ ∧ R⁻¹ < 1 :=
  ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ hR1⟩

lemma l1Z_fac_le : l1Z (fac g s) ≤ ENNReal.ofReal (3 / (1 - R⁻¹)) :=
  l1Z_le_of_geomSeq (geomSeq_fac hR1 hRR hg hM hs) (q_facts hR1 hRR hg hM hs).1
    (q_facts hR1 hRR hg hM hs).2

lemma l1Z_fac_sub_delta_le :
    l1Z (fac g s - deltaZ) ≤ ENNReal.ofReal (2 * (‖s‖ * M) / (1 - R⁻¹)) :=
  l1Z_le_of_geomSeq (geomSeq_fac_sub_delta hR1 hRR hg hM hs) (q_facts hR1 hRR hg hM hs).1
    (q_facts hR1 hRR hg hM hs).2

lemma l1M_Hk_fac_le :
    l1M (Hk (fac g s)) ≤ ENNReal.ofReal (2 * (‖s‖ * M) / (1 - R⁻¹) ^ 2) := by
  rw [← Hk_sub_deltaZ]
  exact l1M_Hk_le_of_geomSeq (geomSeq_fac_sub_delta hR1 hRR hg hM hs)
    (q_facts hR1 hRR hg hM hs).1 (q_facts hR1 hRR hg hM hs).2

lemma l1M_Hk_lin_le :
    l1M (Hk (s • circleCoeff g)) ≤ ENNReal.ofReal (‖s‖ * M / (1 - R⁻¹) ^ 2) :=
  l1M_Hk_le_of_geomSeq ((geomSeq_coeff_g hR1 hRR hg hM).smul s)
    (q_facts hR1 hRR hg hM hs).1 (q_facts hR1 hRR hg hM hs).2

lemma l1M_Hk_fac_sub_lin_le :
    l1M (Hk (fac g s - s • circleCoeff g)) ≤ ENNReal.ofReal ((‖s‖ * M) ^ 2 / (1 - R⁻¹) ^ 2) := by
  rw [← Hk_sub_deltaZ, sub_right_comm]
  exact l1M_Hk_le_of_geomSeq (geomSeq_fac_sub_lin hR1 hRR hg hM hs)
    (q_facts hR1 hRR hg hM hs).1 (q_facts hR1 hRR hg hM hs).2

lemma l1Z_fac_sub_lin_le :
    l1Z (fac g s - s • circleCoeff g - deltaZ) ≤
      ENNReal.ofReal ((‖s‖ * M) ^ 2 / (1 - R⁻¹)) := by
  rw [sub_right_comm]
  exact l1Z_le_of_geomSeq (geomSeq_fac_sub_lin hR1 hRR hg hM hs)
    (q_facts hR1 hRR hg hM hs).1 (q_facts hR1 hRR hg hM hs).2

lemma l1Z_lin_ne_top : l1Z (s • circleCoeff g) ≠ ∞ :=
  l1Z_ne_top_of_geomSeq ((geomSeq_coeff_g hR1 hRR hg hM).smul s)
    (q_facts hR1 hRR hg hM hs).1 (q_facts hR1 hRR hg hM hs).2

end l1bounds

lemma itrace_Hk_smul (s : ℂ) (f h : ℤ → ℂ) :
    itrace (imul (Hk (s • f)) (Hk (s • h))) = s ^ 2 * itrace (imul (Hk f) (Hk h)) := by
  simp only [itrace, imul, Hk, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]; congr 1; funext i; rw [← tsum_mul_left]; congr 1; funext k; ring

/-- The constant of the second-order estimate. -/
noncomputable def kC (M R : ℝ) : ℝ := 3 * (M + 1) / (1 - R⁻¹) ^ 2

/-- Real inequalities behind the choice of `kC`. -/
lemma kC_facts {M R a : ℝ} (hR1 : 1 < R) (hM0 : 0 ≤ M) (ha : 0 ≤ a) :
    1 ≤ kC M R ∧ M ≤ kC M R ∧ 3 / (1 - R⁻¹) ≤ kC M R ∧
      2 * (a * M) / (1 - R⁻¹) ≤ kC M R * a ∧ 2 * (a * M) / (1 - R⁻¹) ^ 2 ≤ kC M R * a ∧
      a * M / (1 - R⁻¹) ^ 2 ≤ kC M R * a ∧ (a * M) ^ 2 / (1 - R⁻¹) ^ 2 ≤ (kC M R * a) ^ 2 ∧
      (a * M) ^ 2 / (1 - R⁻¹) ≤ (kC M R * a) ^ 2 := by
  have hq0 : 0 < R⁻¹ := inv_pos.2 (by linarith)
  have hq1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  set D := 1 - R⁻¹ with hD
  have hD0 : 0 < D := by linarith
  have hD1 : D ≤ 1 := by linarith
  set J := (D ^ 2)⁻¹ with hJ
  have hJ1 : 1 ≤ J := one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hD0.le hD1)
  have hDJ : D⁻¹ ≤ J := by
    rw [hJ]; exact inv_anti₀ (by positivity) (by nlinarith)
  have hD0' : 0 ≤ D⁻¹ := inv_nonneg.2 hD0.le
  have hK : kC M R = 3 * (M + 1) * J := by rw [kC, div_eq_mul_inv]
  simp only [div_eq_mul_inv, ← hJ, hK]
  have hMa : 0 ≤ a * M := mul_nonneg ha hM0
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith, by nlinarith, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hDJ hMa]
  · have : (a * M) ^ 2 * J ≤ (a * M) ^ 2 * J ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith [sq_nonneg (a * J), mul_nonneg (mul_nonneg ha ha) (mul_nonneg hM0 hM0)]
  · have h1 : (a * M) ^ 2 * D⁻¹ ≤ (a * M) ^ 2 * J :=
      mul_le_mul_of_nonneg_left hDJ (by positivity)
    have h2 : (a * M) ^ 2 * J ≤ (a * M) ^ 2 * J ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith [sq_nonneg (a * J), mul_nonneg (mul_nonneg ha ha) (mul_nonneg hM0 hM0)]

/-- `σ' = tr (H(γ₊) H(γ₋))`, the second-order coefficient of `ψ(ε, ε)`. -/
noncomputable def sigmaHk (gp gm : ℂ → ℂ) : ℂ :=
  itrace (imul (Hk (circleCoeff gp)) (Hk (circleCoeff gm)))

/-- **Second-order estimate**: `‖ψ(ε, ε) - 1 - ε² σ'‖ ≤ 8 K⁴ ‖ε‖³` for `K⁴ ‖ε‖ ≤ 1`. -/
theorem norm_psiS_sub_le {gp gm : ℂ → ℂ} {R₀ R M : ℝ} (hR1 : 1 < R) (hRR : R < R₀)
    (hp : DifferentiableOn ℂ gp (Metric.ball 0 R₀)) (hm : DifferentiableOn ℂ gm (Metric.ball 0 R₀))
    (hMp : ∀ z : ℂ, ‖z‖ = R → ‖gp z‖ ≤ M) (hMm : ∀ z : ℂ, ‖z‖ = R → ‖gm z‖ ≤ M) (hM0 : 0 ≤ M)
    {ε : ℂ} (hε : kC M R ^ 4 * ‖ε‖ ≤ 1) :
    ‖psiS gp gm ε ε - 1 - ε ^ 2 * sigmaHk gp gm‖ ≤ 8 * kC M R ^ 4 * ‖ε‖ ^ 3 := by
  have hR₀ : 1 < R₀ := by linarith
  set K := kC M R with hKdef
  set a := ‖ε‖ with hadef
  have ha : 0 ≤ a := norm_nonneg _
  obtain ⟨hK1, hMK, h3, h2D, h2D2, h1D2, hsq2, hsq1⟩ := kC_facts (a := a) hR1 hM0 ha
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK1
  have ha1 : a ≤ 1 := by nlinarith
  have hs : ‖ε‖ * M ≤ 1 := by
    have : K ≤ K ^ 4 := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
    nlinarith
  have hs' : ‖-ε‖ * M ≤ 1 := by rwa [norm_neg]
  have hx : 0 ≤ K * a := by positivity
  -- the four factors and the two linear terms
  have hu := l1Z_fac_ne_top hR₀ hp ε
  have hub := l1Z_fac_ne_top hR₀ hp (-ε)
  have hv := l1Z_fac_ne_top hR₀ hm ε
  have hvb := l1Z_fac_ne_top hR₀ hm (-ε)
  have ha' := l1Z_lin_ne_top hR1 hRR hp hMp hs
  have hb' := l1Z_lin_ne_top hR1 hRR hm hMm hs
  have hMa : ‖-ε‖ * M = a * M := by rw [norm_neg]
  have est := l1M_amat_estimate hu hub hv hvb ha' hb' hx hK1
    ((l1Z_fac_le hR1 hRR hp hMp hs').trans (ENNReal.ofReal_le_ofReal h3))
    ((l1Z_fac_le hR1 hRR hm hMm hs').trans (ENNReal.ofReal_le_ofReal h3))
    ((l1Z_fac_sub_delta_le hR1 hRR hp hMp hs').trans
      (ENNReal.ofReal_le_ofReal (by rw [hMa]; linarith)))
    ((l1Z_fac_sub_delta_le hR1 hRR hm hMm hs').trans
      (ENNReal.ofReal_le_ofReal (by rw [hMa]; linarith)))
    ((l1M_Hk_fac_le hR1 hRR hp hMp hs).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    ((l1Z_fac_sub_delta_le hR1 hRR hm hMm hs).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    ((l1M_Hk_lin_le hR1 hRR hp hMp hs).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    ((l1M_Hk_fac_sub_lin_le hR1 hRR hp hMp hs).trans
      (ENNReal.ofReal_le_ofReal (by linarith)))
    ((l1Z_fac_sub_lin_le hR1 hRR hm hMm hs).trans
      (ENNReal.ofReal_le_ofReal (by linarith)))
  obtain ⟨hE1, hE2⟩ := est
  set A := imul (imul (Tl (fac gp (-ε))) (imul (Hk (fac gp ε)) (Hk (fac gm ε))))
    (Tu (fac gm (-ε))) with hAdef
  set B := imul (Hk (ε • circleCoeff gp)) (Hk (ε • circleCoeff gm)) with hBdef
  have hpsi : psiS gp gm ε ε = fdet A := rfl
  have hA : l1M A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE2
  have hAB : l1M (A - B) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE1
  have hB : l1M B ≠ ∞ := by
    have : B = A - (A - B) := (sub_sub_cancel A B).symm
    rw [this]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA, hAB⟩) (l1M_sub_le _ _)
  have hAr : (l1M A).toReal ≤ K ^ 2 * (K * a) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hE2
  have hABr : (l1M (A - B)).toReal ≤ 4 * K * (K * a) ^ 3 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hE1
  have hA1 : (l1M A).toReal ≤ 1 := by
    refine hAr.trans ?_
    have : K ^ 2 * (K * a) ^ 2 = (K ^ 4 * a) * a := by ring
    rw [this]; nlinarith
  have hfd := norm_fdet_sub_itrace_le hA hA1
  have htr := norm_itrace_le hAB
  have hBtr : itrace B = ε ^ 2 * sigmaHk gp gm := itrace_Hk_smul ε _ _
  have heq : psiS gp gm ε ε - 1 - ε ^ 2 * sigmaHk gp gm =
      (fdet A - 1 - itrace A) + itrace (A - B) := by
    rw [hpsi, itrace_sub hA hB, hBtr]; ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have hsq : (l1M A).toReal ^ 2 ≤ (K ^ 2 * (K * a) ^ 2) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hAr 2
  have key : (K ^ 2 * (K * a) ^ 2) ^ 2 = (K ^ 4 * a) * (K ^ 4 * a ^ 3) := by ring
  have hK4a : 0 ≤ K ^ 4 * a ^ 3 := by positivity
  have : (K ^ 4 * a) * (K ^ 4 * a ^ 3) ≤ K ^ 4 * a ^ 3 :=
    mul_le_of_le_one_left hK4a hε
  nlinarith

/-! ### The limit: `ψ(1, 1) = exp σ'` -/

lemma exists_sphere_bound {g : ℂ → ℂ} {R₀ R : ℝ} (hRR : R < R₀)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R₀)) : ∃ M, ∀ z : ℂ, ‖z‖ = R → ‖g z‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    (hg.continuousOn.mono fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz; rw [Metric.mem_ball, dist_zero_right]; linarith)
  exact ⟨C, fun z hz => hC z (by rwa [mem_sphere_zero_iff_norm])⟩

/-- **`ψ(1, 1) = exp σ'`**: the bimultiplicative functional at `(1, 1)` is the exponential of
its second-order coefficient. -/
theorem psiS_one_one_eq_exp {gp gm : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hp : DifferentiableOn ℂ gp (Metric.ball 0 R₀)) (hm : DifferentiableOn ℂ gm (Metric.ball 0 R₀)) :
    psiS gp gm 1 1 = Complex.exp (sigmaHk gp gm) := by
  set R := (1 + R₀) / 2 with hRdef
  have hR1 : 1 < R := by linarith
  have hRR : R < R₀ := by linarith
  obtain ⟨Mp, hMp⟩ := exists_sphere_bound hRR hp (R := R)
  obtain ⟨Mm, hMm⟩ := exists_sphere_bound hRR hm (R := R)
  set M := max (max Mp Mm) 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMp' : ∀ z : ℂ, ‖z‖ = R → ‖gp z‖ ≤ M := fun z hz =>
    (hMp z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMm' : ∀ z : ℂ, ‖z‖ = R → ‖gm z‖ ≤ M := fun z hz =>
    (hMm z hz).trans ((le_max_right _ _).trans (le_max_left _ _))
  set K := kC M R
  set σ := sigmaHk gp gm
  have hK1 : 1 ≤ K := (kC_facts (a := 0) hR1 hM0 le_rfl).1
  have hK4 : 0 < K ^ 4 := by positivity
  -- `ε_m = 1 / √m`
  set e : ℕ → ℂ := fun m => (((Real.sqrt m)⁻¹ : ℝ) : ℂ) with hedef
  have he0 : Tendsto (fun m : ℕ => (Real.sqrt m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hnorm : ∀ m : ℕ, ‖e m‖ = (Real.sqrt m)⁻¹ := fun m => by
    simp only [hedef, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hsmall : ∀ᶠ m : ℕ in atTop, K ^ 4 * ‖e m‖ ≤ 1 := by
    filter_upwards [(tendsto_order.1 he0).2 (1 / K ^ 4) (by positivity)] with m hm
    rw [hnorm]; rw [lt_div_iff₀ hK4] at hm; linarith
  have hlim : Tendsto (fun m : ℕ => (m : ℂ) * (psiS gp gm (e m) (e m) - 1)) atTop (𝓝 σ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((he0.const_mul (8 * K ^ 4)).trans_eq (by ring) :
        Tendsto (fun m : ℕ => 8 * K ^ 4 * (Real.sqrt m)⁻¹) atTop (𝓝 0))
    filter_upwards [hsmall, eventually_ge_atTop 1] with m hsm hm1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
    have hsq0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
    have hme : (m : ℂ) * e m ^ 2 = 1 := by
      simp only [hedef]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow, hsq,
        mul_inv_cancel₀ hm0.ne', Complex.ofReal_one]
    have hrw : (m : ℂ) * (psiS gp gm (e m) (e m) - 1) - σ =
        (m : ℂ) * (psiS gp gm (e m) (e m) - 1 - e m ^ 2 * σ) := by
      rw [mul_sub (m : ℂ) _ (e m ^ 2 * σ), ← mul_assoc, hme, one_mul]
    rw [hrw, norm_mul, Complex.norm_natCast]
    have hb := norm_psiS_sub_le hR1 hRR hp hm hMp' hMm' hM0 hsm
    rw [hnorm] at hb
    calc (m : ℝ) * ‖psiS gp gm (e m) (e m) - 1 - e m ^ 2 * σ‖
        ≤ m * (8 * K ^ 4 * (Real.sqrt m)⁻¹ ^ 3) := mul_le_mul_of_nonneg_left hb hm0.le
      _ = 8 * K ^ 4 * (Real.sqrt m)⁻¹ := by
        have h : ∀ t : ℝ, 0 < t → t ^ 2 * (8 * K ^ 4 * t⁻¹ ^ 3) = 8 * K ^ 4 * t⁻¹ := by
          intro t ht; field_simp
        have := h _ hsq0; rwa [hsq] at this
  have hpow := (Complex.tendsto_one_add_pow_exp_of_tendsto hlim).comp
    (tendsto_atTop_mono (fun n : ℕ => Nat.le_mul_self n) tendsto_id)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  have hen : e (n * n) = 1 / (n : ℂ) := by
    simp only [hedef]
    rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg n)]
    push_cast; rw [one_div]
  simp only [Function.comp_apply, id, add_sub_cancel, hen]
  exact psiS_one_one hR₀ hp hm n hn0

/-! ### `σ' = ∑_{k ≥ 1} k c_k c_{-k}` for the Szegő log-symbol -/

section sigma

variable {c : ℤ → ℂ} {B r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
  (hcb : ∀ k : ℤ, ‖c k‖ ≤ B * r ^ k.natAbs)
include hr0 hr1 hcb

omit hr0 hr1 hcb in
lemma circleCoeff_tsum_pow {b : ℕ → ℂ} (hb : Summable fun k => ‖b k‖) (n : ℕ) :
    circleCoeff (fun z => ∑' k : ℕ, b k * z ^ (k + 1)) ((n : ℤ) + 1) = b n := by
  unfold circleCoeff
  have e : (fun θ : ℝ => ∑' k : ℕ, b k * Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1)) =
      fun θ : ℝ => ∑' k : ℕ, b k *
        Complex.exp ((((k : ℤ) + 1 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
    funext θ; congr 1; funext k
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [e, circleFourierCoeff_tsum b (fun k : ℕ => (k : ℤ) + 1) hb, tsum_eq_single n]
  · simp
  · intro k hk; rw [if_neg (by omega)]

omit hr0 hr1 hcb in
lemma summable_shift (hc : Summable fun k => ‖c k‖) (φ : ℕ → ℤ) (hφ : Function.Injective φ) :
    Summable fun k => ‖c (φ k)‖ := hc.comp_injective hφ

lemma circleCoeff_gPlus (n : ℕ) : circleCoeff (gPlus c) ((n : ℤ) + 1) = c ((n : ℤ) + 1) :=
  circleCoeff_tsum_pow (b := fun k : ℕ => c ((k : ℤ) + 1))
    (summable_shift (GeomLog.summable hr0 hr1 hcb) (fun k : ℕ => (k : ℤ) + 1)
      fun a b h => by simpa using h) n

lemma circleCoeff_gMinus (n : ℕ) : circleCoeff (gMinus c) ((n : ℤ) + 1) = c (-((n : ℤ) + 1)) :=
  circleCoeff_tsum_pow (b := fun k : ℕ => c (-((k : ℤ) + 1)))
    (summable_shift (GeomLog.summable hr0 hr1 hcb) (fun k : ℕ => -((k : ℤ) + 1))
      fun a b h => by simpa using h) n

/-- The summand `h n = c_{n+1} c_{-(n+1)}`. -/
private lemma norm_h_le (n : ℕ) :
    ‖c ((n : ℤ) + 1) * c (-((n : ℤ) + 1))‖ ≤ B ^ 2 * (r ^ 2) ^ n := by
  have h1 := hcb ((n : ℤ) + 1)
  have h2 := hcb (-((n : ℤ) + 1))
  rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega] at h1
  rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega] at h2
  rw [norm_mul]
  have hr1' : r ^ (n + 1) ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hcb 0); simpa using this
  calc ‖c ((n : ℤ) + 1)‖ * ‖c (-((n : ℤ) + 1))‖ ≤ (B * r ^ (n + 1)) * (B * r ^ (n + 1)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ (B * r ^ n) * (B * r ^ n) := by gcongr
    _ = B ^ 2 * (r ^ 2) ^ n := by ring

theorem sigmaHk_gPlus_gMinus :
    sigmaHk (gPlus c) (gMinus c) = ∑' k : ℕ, ((k : ℂ) + 1) * c (k + 1) * c (-((k : ℤ) + 1)) := by
  set h : ℕ → ℂ := fun n => c ((n : ℤ) + 1) * c (-((n : ℤ) + 1)) with hh
  have hentry : ∀ i k : ℕ, Hk (circleCoeff (gPlus c)) i k * Hk (circleCoeff (gMinus c)) k i =
      h (i + k) := by
    intro i k
    simp only [Hk, hh]
    rw [show (i : ℤ) + (k : ℤ) + 1 = ((i + k : ℕ) : ℤ) + 1 by push_cast; ring,
      show (k : ℤ) + (i : ℤ) + 1 = ((i + k : ℕ) : ℤ) + 1 by push_cast; ring,
      circleCoeff_gPlus hr0 hr1 hcb, circleCoeff_gMinus hr0 hr1 hcb]
  have hr2 : 0 ≤ r ^ 2 := by positivity
  have hr2' : r ^ 2 < 1 := by nlinarith
  have hs : Summable fun p : ℕ × ℕ => h (p.1 + p.2) := by
    refine Summable.of_norm_bounded
      ((((summable_geometric_of_lt_one hr2 hr2').mul_of_nonneg
        (summable_geometric_of_lt_one hr2 hr2') (fun _ => by positivity)
        (fun _ => by positivity))).mul_left (B ^ 2)) fun p => ?_
    refine (norm_h_le hr0 hr1 hcb _).trans (le_of_eq ?_)
    rw [pow_add]
  have lhs : sigmaHk (gPlus c) (gMinus c) = ∑' p : ℕ × ℕ, h (p.1 + p.2) := by
    rw [hs.tsum_prod]
    simp only [sigmaHk, itrace, imul, hentry]
  rw [lhs, ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq]
  have hs' : Summable fun x : (Σ n : ℕ, Finset.antidiagonal n) =>
      h ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x).1 +
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x).2) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2 hs
  rw [hs'.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  congr 1; funext n
  rw [tsum_fintype]
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (Finset.antidiagonal n) (fun x : ℕ × ℕ => h (x.1 + x.2))]
  rw [Finset.sum_congr rfl (g := fun _ => h n) fun x hx => by
    rw [Finset.mem_antidiagonal.1 hx], Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
    hh]
  push_cast; ring

end sigma

/-! ### The Fredholm–Szegő identity -/

lemma whU_eq_fac (c : ℤ → ℂ) : whU c = fac (gPlus c) 1 := by
  unfold whU fac; simp only [one_mul]

lemma whUb_eq_fac (c : ℤ → ℂ) : whUb c = fac (gPlus c) (-1) := by
  unfold whUb fac; simp only [neg_one_mul]

lemma whV_eq_fac (c : ℤ → ℂ) : whV c = fac (gMinus c) 1 := by
  unfold whV fac; simp only [one_mul]

lemma whVb_eq_fac (c : ℤ → ℂ) : whVb c = fac (gMinus c) (-1) := by
  unfold whVb fac; simp only [neg_one_mul]

open RCMat in
/-- **`FredholmSzegoIdentity` holds**: for every geometric log-symbol `c`,
`det (I + K_N) → exp (∑_{k ≥ 1} k c_k c_{-k})` with `K = szegoK c`. No hypothesis. -/
theorem fredholmSzegoIdentity : FredholmSzegoIdentity := by
  intro c hc
  obtain ⟨C, ρ, H, hu, hv⟩ := whData_of_geomLog hc
  have hW : l1M (Hk (whU c)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (l1M_Hk_le_of_geomSeq H.gu H.ρ_pos H.ρ_lt)
  have hlim := (tendsto_fdet (l1M_amat_ne_top H.fpairU H.fpairV hW)).congr fun N =>
    (cornerDet_szegoK_eq hc H hu hv N).symm
  obtain ⟨B, r, hr0, hr1, hcb⟩ := hc
  have hR := one_lt_radius hr0 hr1
  have hp := differentiableOn_gPlus hr0 hr1 hcb
  have hm := differentiableOn_gMinus hr0 hr1 hcb
  have e : fdet (amat H.fpairU H.fpairV).1 = szegoConstant c := by
    change phiF (whU c) (whUb c) (whV c) (whVb c) = _
    rw [whU_eq_fac, whUb_eq_fac, whV_eq_fac, whVb_eq_fac]
    change psiS (gPlus c) (gMinus c) 1 1 = _
    rw [psiS_one_one_eq_exp hR hp hm, sigmaHk_gPlus_gMinus hr0 hr1 hcb, szegoConstant]
  rwa [e] at hlim

/-- **Strong Szegő theorem for geometric log-symbols**, unconditional:
`D_N(e^{∑ c_k e^{ikθ}}) / e^{N c₀} → exp (∑_{k ≥ 1} k c_k c_{-k})`. -/
theorem strongSzego_geomLog {c : ℤ → ℂ} (hc : GeomLog c) :
    Tendsto (fun N : ℕ => toeplitzDet (expSymbol c) N / Complex.exp (N * c 0)) atTop
      (𝓝 (szegoConstant c)) :=
  strongSzego_of_geomLog fredholmSzegoIdentity hc

/-- Above `β_c`, `D_N(φ_β) → yangMagnetization β ^ 2`, with no hypothesis. -/
theorem tendsto_toeplitzDet_yangSymbol {β : ℝ} (hβ : ons_betaC < β) :
    Tendsto (fun N : ℕ => toeplitzDet (yangSymbol β) N) atTop
      (𝓝 ((yangMagnetization β ^ 2 : ℝ) : ℂ)) :=
  tendsto_toeplitzDet_yangSymbol_of_fredholm hβ fredholmSzegoIdentity

/-- **The bridge**, now resting only on `McCoyWuToeplitzIdentity` and `PlusStateRowClustering`. -/
theorem ising2D_magnetization_eq_yang {β : ℝ} (hβ : ons_betaC < β)
    (hT : McCoyWuToeplitzIdentity β) (hC : PlusStateRowClustering β) :
    Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_fredholm hβ fredholmSzegoIdentity hT hC

/-- `YangLatticeHypothesesF` reduces to the McCoy–Wu identity and row clustering above `β_c`. -/
lemma yangLatticeHypothesesF_iff :
    YangLatticeHypothesesF ↔
      ∀ β, ons_betaC < β → McCoyWuToeplitzIdentity β ∧ PlusStateRowClustering β :=
  ⟨fun H => H.2, fun H => ⟨fredholmSzegoIdentity, H⟩⟩

end StatMech.Onsager.Szego
