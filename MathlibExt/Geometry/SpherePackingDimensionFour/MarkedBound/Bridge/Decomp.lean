/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Explicit

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the terms as sums over points

For marks of sum `1` and positive mark bounds, the random form `G_k^rand` of Lemma 4.3 and the
three-point forms of Lemma 4.4 (a) are sums of a one-point part, a part over ordered pairs of
distinct points and a part over ordered triples of distinct points. These are the first steps of the
identity (4.3) for a certificate given by data.
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype ι]

/-- The sum over ordered pairs `(i, j)` of distinct points. -/
noncomputable def sum2 (f : ι → ι → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, f i j

/-- The sum over ordered triples `(i, j, l)` of distinct points. -/
noncomputable def sum3 (f : ι → ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, f i j l

theorem sum2_add (f g : ι → ι → ℝ) : sum2 (fun i j => f i j + g i j) = sum2 f + sum2 g := by
  simp [sum2, sum_add_distrib]

theorem sum3_add (f g : ι → ι → ι → ℝ) :
    sum3 (fun i j l => f i j l + g i j l) = sum3 f + sum3 g := by
  simp [sum3, sum_add_distrib]

/-- A full double sum is its diagonal plus its off-diagonal part. -/
theorem sum_sum_eq_diag_add (f : ι → ι → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + sum2 f := by
  unfold sum2
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_sum_erase _ _ (mem_univ i)]



variable (S : System C ι) (hpos : ∀ r, 0 < S.h r)

/-- The marked label `r′`, for positive mark bounds. -/
def mkd (r : C) : S.Lab := S.marked r (hpos r)

/-- `Σ_M u_M Q[ℓ^M_i, ℓ^M_i] = u_i Q[r_i′, r_i′] + (1 − u_i) Q[r_i, r_i]` for marks of sum `1`. -/
theorem sum_lab_diag (Q : Matrix S.Lab S.Lab ℝ) (u : ι → ℝ) (hu : ∑ i, u i = 1) (i : ι) :
    (∑ M, u M * Q (S.lab M (hpos _) i) (S.lab M (hpos _) i)) =
      u i * Q (mkd S hpos (S.cls i)) (mkd S hpos (S.cls i))
        + (1 - u i) * Q (S.plain (S.cls i)) (S.plain (S.cls i)) := by
  have key : ∀ M, u M * Q (S.lab M (hpos _) i) (S.lab M (hpos _) i) =
      u M * Q (S.plain (S.cls i)) (S.plain (S.cls i)) +
        (if M = i then u M * (Q (mkd S hpos (S.cls i)) (mkd S hpos (S.cls i))
          - Q (S.plain (S.cls i)) (S.plain (S.cls i))) else 0) := by
    intro M
    by_cases h : M = i
    · subst h; simp [System.lab, mkd]; ring
    · have h' : i ≠ M := fun e => h e.symm
      simp [System.lab, h, h']
  rw [sum_congr rfl fun M _ => key M, sum_add_distrib, ← sum_mul, hu, sum_ite_eq']
  simp; ring

/-- `Σ_M u_M Q[ℓ^M_i, ℓ^M_j] = u_i Q[r_i′, r_j] + u_j Q[r_i, r_j′] + (1 − u_i − u_j) Q[r_i, r_j]`
for `i ≠ j` and marks of sum `1`. -/
theorem sum_lab_off (Q : Matrix S.Lab S.Lab ℝ) (u : ι → ℝ) (hu : ∑ i, u i = 1) {i j : ι}
    (hij : i ≠ j) :
    (∑ M, u M * Q (S.lab M (hpos _) i) (S.lab M (hpos _) j)) =
      u i * Q (mkd S hpos (S.cls i)) (S.plain (S.cls j))
        + u j * Q (S.plain (S.cls i)) (mkd S hpos (S.cls j))
        + (1 - u i - u j) * Q (S.plain (S.cls i)) (S.plain (S.cls j)) := by
  set P := Q (S.plain (S.cls i)) (S.plain (S.cls j))
  have key : ∀ M, u M * Q (S.lab M (hpos _) i) (S.lab M (hpos _) j) =
      u M * P + (if M = i then u M * (Q (mkd S hpos (S.cls i)) (S.plain (S.cls j)) - P) else 0)
        + (if M = j then u M * (Q (S.plain (S.cls i)) (mkd S hpos (S.cls j)) - P) else 0) := by
    intro M
    by_cases h1 : M = i
    · subst h1
      have h2 : ¬ M = j := hij
      have h2' : j ≠ M := fun e => hij e.symm
      simp [System.lab, mkd, h2, h2', P]; ring
    · by_cases h2 : M = j
      · subst h2
        have h1' : i ≠ M := hij
        simp [System.lab, mkd, h1, h1', P]; ring
      · have h1' : i ≠ M := fun e => h1 e.symm
        have h2' : j ≠ M := fun e => h2 e.symm
        simp [System.lab, h1, h2, h1', h2', P]
  rw [sum_congr rfl fun M _ => key M, sum_add_distrib, sum_add_distrib, ← sum_mul, hu,
    sum_ite_eq', sum_ite_eq']
  simp; ring

/-- **The random form over points.** For positive mark bounds and marks of sum `1`,
`G_k^rand = Σ_i (u_i Q[r_i′, r_i′] + (1 − u_i) Q[r_i, r_i]) Z_k(x_ii)
  + Σ_{i ≠ j} (u_i Q[r_i′, r_j] + u_j Q[r_i, r_j′] + (1 − u_i − u_j) Q[r_i, r_j]) Z_k(x_ij)`. -/
theorem grand_eq (k : ℕ) (Q : Matrix S.Lab S.Lab ℝ) (x : ι → E4) (u : ι → ℝ)
    (hu : ∑ i, u i = 1) :
    S.Grand k Q x u =
      ∑ i, (u i * Q (mkd S hpos (S.cls i)) (mkd S hpos (S.cls i))
          + (1 - u i) * Q (S.plain (S.cls i)) (S.plain (S.cls i)))
          * D4Packing.Engine.Zk k (inner ℝ (x i) (x i))
        + sum2 (fun i j => (u i * Q (mkd S hpos (S.cls i)) (S.plain (S.cls j))
          + u j * Q (S.plain (S.cls i)) (mkd S hpos (S.cls j))
          + (1 - u i - u j) * Q (S.plain (S.cls i)) (S.plain (S.cls j)))
          * D4Packing.Engine.Zk k (inner ℝ (x i) (x j))) := by
  unfold System.Grand
  have h1 : ∀ M, (if hM : 0 < S.h (S.cls M) then
      u M * ∑ i, ∑ j, Q (S.lab M hM i) (S.lab M hM j) * D4Packing.Engine.Zk k (inner ℝ (x i) (x j))
      else 0) = ∑ i, ∑ j, u M * Q (S.lab M (hpos _) i) (S.lab M (hpos _) j)
        * D4Packing.Engine.Zk k (inner ℝ (x i) (x j)) := by
    intro M
    simp only [hpos (S.cls M), ↓reduceDIte]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [sum_congr rfl fun M _ => h1 M, sum_comm]
  have h2 : ∀ i, ∑ M, ∑ j, u M * Q (S.lab M (hpos _) i) (S.lab M (hpos _) j)
      * D4Packing.Engine.Zk k (inner ℝ (x i) (x j)) =
      ∑ j, (∑ M, u M * Q (S.lab M (hpos _) i) (S.lab M (hpos _) j))
        * D4Packing.Engine.Zk k (inner ℝ (x i) (x j)) := by
    intro i
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
  rw [sum_congr rfl fun i _ => h2 i, sum_sum_eq_diag_add]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_lab_diag S hpos Q u hu i]
  · unfold sum2
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    dsimp only
    rw [sum_lab_off S hpos Q u hu (Ne.symm (ne_of_mem_erase hj))]


/-- A double sum over a finite set is its diagonal plus its off-diagonal part. -/
theorem sum_sum_set_eq_diag_add {α : Type} [DecidableEq α] (E : Finset α) (f : α → α → ℝ) :
    ∑ j ∈ E, ∑ l ∈ E, f j l = ∑ j ∈ E, f j j + ∑ j ∈ E, ∑ l ∈ E.erase j, f j l := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← add_sum_erase _ _ hj]

/-- `H_k(y, y, 1) = (1 − y²)^k`. -/
theorem Hk_diag (k : ℕ) (y : ℝ) : D4Packing.Engine.Hk k y y 1 = (1 - y ^ 2) ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [D4Packing.Engine.Hk, D4Packing.TwoClass.Hk]
    | 1, _ => simp [D4Packing.Engine.Hk, D4Packing.TwoClass.Hk]; ring
    | k + 2, ih =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [D4Packing.Engine.Hk] at h1 h0 ⊢
      rw [D4Packing.TwoClass.Hk, h1, h0]
      have : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring

variable [Fintype C]

/-- The vector `q_j` of Lemma 4.4 (a) at the root `i` depends only on the class of `j` and on
`x_ij`: the powers of `y` in the block of the class `s`. -/
noncomputable def qv (D : C → ℤ) (k : ℕ) (s : C) (y : ℝ) : D4Packing.Engine.IdxA C D k → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨s', t⟩ => if s = s' then y ^ (t : ℕ) else 0

omit [Fintype ι] in
theorem qA_eq (D : C → ℤ) (k : ℕ) (cls : ι → C) (x : ι → E4) (i j : ι) :
    D4Packing.Engine.qA D k cls x i j = qv D k (cls j) (inner ℝ (x i) (x j)) := by
  funext z; rcases z with z | ⟨s', t⟩ <;> rfl

/-- **The three-point form (a) over points.** `Σ_{r_i = r} ω_α(i) Ψ_i` is a one-point part
`ω eᵀFe`, a part over pairs `ω (2 eᵀF q_j + q_jᵀ F q_j H_k(x_ij, x_ij, x_jj))` and a part over
triples `ω q_jᵀ F q_l H_k(x_ij, x_il, x_jl)`, each at a root `i` of class `r`. -/
theorem rootA_eq (r : C) (α : Fin 2) (k : ℕ) (D : C → ℤ)
    (F : Matrix (D4Packing.Engine.IdxA C D k) (D4Packing.Engine.IdxA C D k) ℝ)
    (a : Fin (if k = 0 then 1 else 0) → ℝ) (x : ι → E4) (u : ι → ℝ) :
    S.RootA r α k D F a x u =
      ∑ i, (if S.cls i = r then D4Packing.Engine.omega S.h r u α i *
          (D4Packing.Engine.eA a ⬝ᵥ F *ᵥ D4Packing.Engine.eA a) else 0)
      + sum2 (fun i j => if S.cls i = r then D4Packing.Engine.omega S.h r u α i *
          (2 * (D4Packing.Engine.eA a ⬝ᵥ F *ᵥ qv D k (S.cls j) (inner ℝ (x i) (x j)))
            + (qv D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ
                qv D k (S.cls j) (inner ℝ (x i) (x j)))
              * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x j))
                  (inner ℝ (x j) (x j))) else 0)
      + sum3 (fun i j l => if S.cls i = r then D4Packing.Engine.omega S.h r u α i *
          ((qv D k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ F *ᵥ qv D k (S.cls l) (inner ℝ (x i) (x l)))
            * D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l))
                (inner ℝ (x j) (x l))) else 0) := by
  unfold System.RootA sum2 sum3
  rw [sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hr : S.cls i = r
  · unfold D4Packing.Engine.formB
    simp only [qA_eq, hr, ↓reduceIte]
    rw [sum_sum_set_eq_diag_add]
    simp only [mul_add, mul_sum, sum_add_distrib]
    ring
  · simp [hr]

end D4Packing.MarkedBridge
