/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Converse of the Barrett–Johnson inequalities for totally nonnegative matrices

We prove the converse direction of the Barrett–Johnson inequalities for totally nonnegative
matrices (Skandera–Soskin, *Barrett–Johnson inequalities for totally nonnegative matrices*,
Linear Multilinear Algebra 73 (2025), no. 10, 2320–2343, Theorem 5.2; AimPL Problem 1.55).

Given nonincreasing partitions `λ, μ : Fin r → ℕ` summing to `n`, we construct the monotone
block-all-ones matrix `A = B(μᵀ)` whose `j`-th block has size `μᵀ_j = #{k : j < μ_k}`:
- `A` is totally nonnegative (every nondegenerate minor is a minor of the identity matrix).
- Its symmetrized Fischer product for `μ` is strictly positive, witnessed by the canonical
  partition assigning each diagram cell `(j, k)` to `k`.
- If `∑_{k < i} λ_k > ∑_{k < i} μ_k` for some `i`, then for every set partition of size profile
  `λ`, some part contains two elements in the same block (by counting cells across blocks and
  using `Antitone μ`), making every summand of the symmetrized Fischer product for `λ` vanish.
-/

namespace MathlibExt.Algebra.BarrettJohnsonConverse

private def blockMatrix {n : ℕ} (b : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix ℕ ℕ ℝ).submatrix b b

private lemma blockMatrix_isTotallyNonneg {n : ℕ} {b : Fin n → ℕ} (hb : Monotone b) :
    (blockMatrix b).IsTotallyNonneg := by
  intro m rows cols hrows hcols
  by_cases hr : Function.Injective (b ∘ rows)
  · by_cases hc : Function.Injective (b ∘ cols)
    · have hsr : StrictMono (b ∘ rows) := (hb.comp hrows.monotone).strictMono_of_injective hr
      have hsc : StrictMono (b ∘ cols) := (hb.comp hcols.monotone).strictMono_of_injective hc
      simpa [blockMatrix, Matrix.submatrix_submatrix] using
        (Matrix.IsTotallyNonneg.one (ι := ℕ) (R := ℝ)) hsr hsc
    · rw [Function.Injective] at hc
      push Not at hc
      obtain ⟨j₁, j₂, hjeq, hjne⟩ := hc
      have hdet : ((blockMatrix b).submatrix rows cols).det = 0 :=
        Matrix.det_zero_of_column_eq hjne fun i => by
          simp only [Matrix.submatrix_apply, blockMatrix, Function.comp_apply] at hjeq ⊢
          rw [hjeq]
      rw [hdet]
  · rw [Function.Injective] at hr
    push Not at hr
    obtain ⟨i₁, i₂, hieq, hine⟩ := hr
    have hdet : ((blockMatrix b).submatrix rows cols).det = 0 :=
      Matrix.det_zero_of_row_eq hine <| funext fun j => by
        simp only [Matrix.submatrix_apply, blockMatrix, Function.comp_apply] at hieq ⊢
        rw [hieq]
    rw [hdet]

private lemma det_principal_blockMatrix_of_inj {n : ℕ} {b : Fin n → ℕ} {P : Fin n → Prop}
    [DecidablePred P] (hinj : Function.Injective fun x : {x // P x} => b x.1) :
    ((blockMatrix b).submatrix (fun x : {x // P x} => x.1) (fun x => x.1)).det = 1 := by
  have h1 :
      (blockMatrix b).submatrix (fun x : {x // P x} => x.1) (fun x : {x // P x} => x.1) = 1 := by
    ext x y
    simp [blockMatrix, Matrix.one_apply, hinj.eq_iff]
  rw [h1, Matrix.det_one]

private lemma det_principal_blockMatrix_of_not_inj {n : ℕ} {b : Fin n → ℕ} {P : Fin n → Prop}
    [DecidablePred P] (hnot : ¬ Function.Injective fun x : {x // P x} => b x.1) :
    ((blockMatrix b).submatrix (fun x : {x // P x} => x.1) (fun x => x.1)).det = 0 := by
  rw [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨x₁, x₂, hbeq, hne⟩ := hnot
  exact Matrix.det_zero_of_row_eq hne <| funext fun y => by
    simp only [Matrix.submatrix_apply, blockMatrix]
    rw [hbeq]

private lemma det_principal_blockMatrix_nonneg {n : ℕ} (b : Fin n → ℕ) (P : Fin n → Prop)
    [DecidablePred P] :
    0 ≤ ((blockMatrix b).submatrix (fun x : {x // P x} => x.1) (fun x => x.1)).det := by
  by_cases h : Function.Injective fun x : {x // P x} => b x.1
  · rw [det_principal_blockMatrix_of_inj h]; exact zero_le_one
  · rw [det_principal_blockMatrix_of_not_inj h]

private def diagram (n : ℕ) {r : ℕ} (mu : Fin r → ℕ) : Finset (ℕ × Fin r) :=
  (Finset.range n ×ˢ (Finset.univ : Finset (Fin r))).filter fun p => p.1 < mu p.2

private lemma mem_diagram {n r : ℕ} {mu : Fin r → ℕ} (hsum : ∑ k, mu k = n)
    {j : ℕ} {k : Fin r} : (j, k) ∈ diagram n mu ↔ j < mu k := by
  simp only [diagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    and_true]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hle : mu k ≤ ∑ k', mu k' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  omega

private lemma card_diagram {n r : ℕ} {mu : Fin r → ℕ} (hsum : ∑ k, mu k = n) :
    (diagram n mu).card = n := by
  have hcard :
      (diagram n mu).card =
        ∑ k : Fin r, ((diagram n mu).filter fun p => p.2 = k).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  rw [hcard]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans hsum
  rw [← Finset.card_range (mu k)]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp
    rw [Finset.mem_range, ← hp.2]
    exact (mem_diagram hsum).mp hp.1
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨(j, k), Finset.mem_filter.mpr ⟨(mem_diagram hsum).mpr hj, rfl⟩, rfl⟩

private lemma encode_inj {r : ℕ} :
    Function.Injective fun p : ℕ × Fin r => p.1 * r + p.2.val := by
  intro p₁ p₂ h
  dsimp only at h
  have h1 : p₁.2.val < r := p₁.2.isLt
  have h2 : p₂.2.val < r := p₂.2.isLt
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
  have hfst : p₁.1 = p₂.1 := by
    have := congrArg (· / r) h
    rw [mul_comm p₁.1 r, mul_comm p₂.1 r, Nat.mul_add_div hr, Nat.mul_add_div hr,
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, add_zero, add_zero] at this
    exact this
  rw [hfst] at h
  have hsnd : p₁.2.val = p₂.2.val := by omega
  exact Prod.ext hfst (Fin.ext hsnd)

private lemma exists_block_labeling {n r : ℕ} {mu : Fin r → ℕ}
    (hr : 1 ≤ r) (hsum : ∑ k, mu k = n) :
    ∃ (b : Fin n → ℕ) (f₀ : Fin n → Fin r),
      Monotone b ∧
      (∀ x : Fin n, b x < n) ∧
      (∀ {x y : Fin n}, b x = b y → f₀ x = f₀ y → x = y) ∧
      (∀ k : Fin r, (Finset.univ.filter fun x => f₀ x = k).card = mu k) ∧
      (∀ j : ℕ, (Finset.univ.filter fun x : Fin n => b x = j).card =
        (Finset.univ.filter fun k : Fin r => j < mu k).card) := by
  have hrpos : 0 < r := by omega
  let codes : Finset ℕ := (diagram n mu).image fun p => p.1 * r + p.2.val
  have hcodes_card : codes.card = n := by
    rw [Finset.card_image_of_injective _ encode_inj, card_diagram hsum]
  let e : Fin n ↪o ℕ := codes.orderEmbOfFin hcodes_card
  let b : Fin n → ℕ := fun x => e x / r
  let f₀ : Fin n → Fin r := fun x => ⟨e x % r, Nat.mod_lt _ hrpos⟩
  have he_eq : ∀ x : Fin n, b x * r + (f₀ x).val = e x := fun x => by
    dsimp only [b, f₀]
    rw [mul_comm, Nat.div_add_mod]
  have hmem_diag : ∀ x : Fin n, b x < mu (f₀ x) := by
    intro x
    have hx : e x ∈ codes := Finset.orderEmbOfFin_mem codes hcodes_card x
    rcases Finset.mem_image.mp hx with ⟨⟨j, k⟩, hjk, hcode⟩
    have hj : b x = j := by
      dsimp only [b]
      rw [← hcode]
      have hk := k.isLt
      rw [mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hk, add_zero]
    have hk : f₀ x = k := by
      apply Fin.ext
      dsimp only [f₀]
      rw [← hcode]
      have hkl := k.isLt
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkl]
    rw [hj, hk]
    exact (mem_diagram hsum).mp hjk
  have hpair_inj : ∀ {x y : Fin n}, b x = b y → f₀ x = f₀ y → x = y := by
    intro x y hb_eq hf_eq
    apply e.injective
    rw [← he_eq x, ← he_eq y, hb_eq, hf_eq]
  have hpair_surj : ∀ (j : ℕ) (k : Fin r), j < mu k → ∃ x : Fin n, b x = j ∧ f₀ x = k := by
    intro j k hjk
    have hc : j * r + k.val ∈ codes :=
      Finset.mem_image.mpr ⟨(j, k), (mem_diagram hsum).mpr hjk, rfl⟩
    have hrange : Set.range e = (codes : Set ℕ) := Finset.range_orderEmbOfFin codes hcodes_card
    have hc' : j * r + k.val ∈ Set.range e := hrange.symm ▸ hc
    rcases hc' with ⟨x, hx⟩
    refine ⟨x, ?_, ?_⟩
    · dsimp only [b]; rw [hx]
      have hkl := k.isLt
      rw [mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hkl, add_zero]
    · apply Fin.ext; dsimp only [f₀]; rw [hx]
      have hkl := k.isLt
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkl]
  refine ⟨b, f₀, fun x y hxy => Nat.div_le_div_right (e.monotone hxy), ?_, hpair_inj, ?_, ?_⟩
  · intro x
    have h1 := hmem_diag x
    have h2 : mu (f₀ x) ≤ ∑ k', mu k' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  · intro k
    rw [← Finset.card_range (mu k)]
    refine Finset.card_bij (fun x _ => b x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_range, ← hx]
      exact hmem_diag x
    · intro x hx y hy hbeq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hpair_inj hbeq (hx.trans hy.symm)
    · intro j hj
      rw [Finset.mem_range] at hj
      obtain ⟨x, hbx, hfx⟩ := hpair_surj j k hj
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩, hbx⟩
  · intro j
    refine Finset.card_bij (fun x _ => f₀ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hx]; exact hmem_diag x
    · intro x hx y hy hfeq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hpair_inj (hx.trans hy.symm) hfeq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨x, hbx, hfx⟩ := hpair_surj j k hk
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hbx⟩, hfx⟩

private lemma fischer_pos_of_labeling {n r : ℕ} {mu : Fin r → ℕ}
    {b : Fin n → ℕ} {f₀ : Fin n → Fin r}
    (hpair_inj : ∀ {x y : Fin n}, b x = b y → f₀ x = f₀ y → x = y)
    (hf₀_card : ∀ k : Fin r, (Finset.univ.filter fun x => f₀ x = k).card = mu k) :
    0 < (∏ k, ((mu k).factorial : ℝ)) *
      ∑ f : Fin n → Fin r with ∀ k, (Finset.univ.filter fun x => f x = k).card = mu k,
        ∏ k, ((blockMatrix b).submatrix (fun x : {x // f x = k} => x.1) (fun x => x.1)).det := by
  refine mul_pos ?_ ?_
  · exact Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  · have hmem :
        f₀ ∈ Finset.univ.filter (fun f : Fin n → Fin r =>
          ∀ k, (Finset.univ.filter fun x => f x = k).card = mu k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, hf₀_card⟩
    have hterm :
        ∏ k, ((blockMatrix b).submatrix (fun x : {x // f₀ x = k} => x.1) (fun x => x.1)).det =
          1 := by
      refine Finset.prod_eq_one fun k _ => det_principal_blockMatrix_of_inj ?_
      intro x y hbeq
      exact Subtype.ext (hpair_inj hbeq (x.2.trans y.2.symm))
    have hle :
        (1 : ℝ) ≤
          ∑ f : Fin n → Fin r with ∀ k, (Finset.univ.filter fun x => f x = k).card = mu k,
            ∏ k, ((blockMatrix b).submatrix
              (fun x : {x // f x = k} => x.1) (fun x => x.1)).det := by
      calc
        (1 : ℝ) =
            ∏ k, ((blockMatrix b).submatrix
              (fun x : {x // f₀ x = k} => x.1) (fun x => x.1)).det := hterm.symm
        _ ≤ ∑ f : Fin n → Fin r with ∀ k, (Finset.univ.filter fun x => f x = k).card = mu k,
              ∏ k, ((blockMatrix b).submatrix
                (fun x : {x // f x = k} => x.1) (fun x => x.1)).det :=
          Finset.single_le_sum
            (f := fun f : Fin n → Fin r =>
              ∏ k, ((blockMatrix b).submatrix
                (fun x : {x // f x = k} => x.1) (fun x => x.1)).det)
            (fun f _ => Finset.prod_nonneg fun k _ =>
              det_principal_blockMatrix_nonneg b (fun x => f x = k))
            hmem
    linarith

private lemma fischer_zero_of_majorization_failure {n r : ℕ} {lam mu : Fin r → ℕ}
    {b : Fin n → ℕ} {i : ℕ}
    (hmu : Antitone mu) (hsum_mu : ∑ k, mu k = n)
    (hb_lt_n : ∀ x : Fin n, b x < n)
    (hblock_card : ∀ j : ℕ, (Finset.univ.filter fun x : Fin n => b x = j).card =
      (Finset.univ.filter fun k : Fin r => j < mu k).card)
    (hlt : ∑ k : Fin r with k.val < i, mu k < ∑ k : Fin r with k.val < i, lam k) :
    (∏ k, ((lam k).factorial : ℝ)) *
      ∑ f : Fin n → Fin r with ∀ k, (Finset.univ.filter fun x => f x = k).card = lam k,
        ∏ k, ((blockMatrix b).submatrix (fun x : {x // f x = k} => x.1) (fun x => x.1)).det =
      0 := by
  suffices hsum0 :
      ∀ f : Fin n → Fin r, (∀ k, (Finset.univ.filter fun x => f x = k).card = lam k) →
        ∏ k, ((blockMatrix b).submatrix
          (fun x : {x // f x = k} => x.1) (fun x => x.1)).det = 0 by
    rw [Finset.sum_eq_zero fun f hf => hsum0 f (Finset.mem_filter.mp hf).2, mul_zero]
  intro f hf
  by_contra hne
  have hinj : ∀ k : Fin r, Function.Injective fun x : {x // f x = k} => b x.1 := by
    intro k
    by_contra hnot
    exact hne (Finset.prod_eq_zero (Finset.mem_univ k) (det_principal_blockMatrix_of_not_inj hnot))
  let Si : Finset (Fin n) := Finset.univ.filter fun x => (f x).val < i
  have hSi_lam : Si.card = ∑ k : Fin r with k.val < i, lam k := by
    have hpart :
        Si.card = ∑ k : Fin r with k.val < i, (Finset.univ.filter fun x => f x = k).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [Si]
      · intro k₁ _ k₂ _ hk
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter] at hx₁ hx₂
        exact hk (hx₁.2.symm.trans hx₂.2)
    rw [hpart]
    exact Finset.sum_congr rfl fun k _ => hf k
  have hSi_blocks : Si.card = ∑ j ∈ Finset.range n, (Si.filter fun x => b x = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp [hb_lt_n x]
    · intro j₁ _ j₂ _ hj
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact hj (hx₁.2.symm.trans hx₂.2)
  have hblock_le : ∀ j ∈ Finset.range n,
      (Si.filter fun x => b x = j).card ≤
        (Finset.univ.filter fun k : Fin r => k.val < i ∧ j < mu k).card := by
    intro j _
    by_cases hex : ∃ k₀ : Fin r, i ≤ k₀.val ∧ j < mu k₀
    · rcases hex with ⟨k₀, hk₀_i, hk₀_j⟩
      have hsub : (Finset.univ.filter fun k : Fin r => k.val < i) ⊆
          Finset.univ.filter fun k : Fin r => k.val < i ∧ j < mu k := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        refine ⟨hk, lt_of_lt_of_le hk₀_j (hmu ?_)⟩
        exact Fin.le_iff_val_le_val.mpr (by omega)
      refine le_trans ?_ (Finset.card_le_card hsub)
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Si] at hx ⊢
        exact hx.1
      · intro x hx y hy hfeq
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        have hsub_eq := hinj (f x) (a₁ := ⟨x, rfl⟩) (a₂ := ⟨y, hfeq.symm⟩) (hx.2.trans hy.2.symm)
        exact congrArg Subtype.val hsub_eq
    · push Not at hex
      have hsub : (Finset.univ.filter fun k : Fin r => j < mu k) ⊆
          Finset.univ.filter fun k : Fin r => k.val < i ∧ j < mu k := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        refine ⟨?_, hk⟩
        by_contra hge
        exact absurd hk (not_lt.mpr (hex k (by omega)))
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [← hblock_card j]
      exact Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
  have hsum_mu_i :
      ∑ j ∈ Finset.range n, (Finset.univ.filter fun k : Fin r => k.val < i ∧ j < mu k).card =
        ∑ k : Fin r with k.val < i, mu k := by
    have h1 :
        ∑ j ∈ Finset.range n, (Finset.univ.filter fun k : Fin r => k.val < i ∧ j < mu k).card =
          ∑ j ∈ Finset.range n, ∑ k : Fin r with k.val < i, if j < mu k then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp_all
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hle : mu k ≤ ∑ k', mu k' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [← Finset.card_filter]
    have heq : (Finset.range n).filter (fun j => j < mu k) = Finset.range (mu k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [heq, Finset.card_range]
  have hle_final : ∑ k : Fin r with k.val < i, lam k ≤ ∑ k : Fin r with k.val < i, mu k := by
    rw [← hSi_lam, hSi_blocks, ← hsum_mu_i]
    exact Finset.sum_le_sum hblock_le
  omega

@[expose] public section

/-- **Converse of the Barrett–Johnson inequalities for totally nonnegative matrices
(Skandera–Soskin 2025, Theorem 5.2).** If `λ` and `μ` are nonincreasing length-`r` sequences
summing to `n` and the symmetrized Fischer product for `λ` dominates that for `μ` on every
totally nonnegative `n × n` real matrix, then `μ` majorizes `λ`. -/
public theorem barrettJohnsonConverse_of_tnn
    {n r : ℕ} {lam mu : Fin r → ℕ} (hr : 1 ≤ r)
    (_hlam : Antitone lam) (hmu : Antitone mu)
    (_hsum_lam : ∑ k, lam k = n) (hsum_mu : ∑ k, mu k = n)
    (hA : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsTotallyNonneg →
      (∏ k, ((mu k).factorial : ℝ)) *
        ∑ f : Fin n → Fin r with ∀ k, (Finset.univ.filter fun i => f i = k).card = mu k,
          ∏ k, (A.submatrix (fun i : {i // f i = k} => i.1) (fun i => i.1)).det ≤
      (∏ k, ((lam k).factorial : ℝ)) *
        ∑ f : Fin n → Fin r with ∀ k, (Finset.univ.filter fun i => f i = k).card = lam k,
          ∏ k, (A.submatrix (fun i : {i // f i = k} => i.1) (fun i => i.1)).det)
    (i : ℕ) :
    ∑ k : Fin r with k.val < i, lam k ≤ ∑ k : Fin r with k.val < i, mu k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, f₀, hb_mono, hb_lt_n, hpair_inj, hf₀_card, hblock_card⟩ :=
    exists_block_labeling hr hsum_mu
  have hmu_pos := fischer_pos_of_labeling hpair_inj hf₀_card
  have hlam_zero := fischer_zero_of_majorization_failure hmu hsum_mu hb_lt_n hblock_card hlt
  have hineq := hA (blockMatrix b) (blockMatrix_isTotallyNonneg hb_mono)
  linarith

end

end MathlibExt.Algebra.BarrettJohnsonConverse
