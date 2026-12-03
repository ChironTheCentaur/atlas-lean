/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!

# The strong Szegő theorem via Wiener–Hopf factorization

PR #36 (`YangLatticeMagnetizationBridge`) assumes `StrongSzegoTheorem`, the strong Szegő limit
theorem on the Krein algebra. This file proves its Wiener–Hopf half for log-symbols with
geometric decay `‖c_k‖ ≤ B r^{|k|}`, `0 < r < 1` (`GeomLog`), a class that contains McCoy–Wu's
row symbol for every `β > β_c` (`geomLog_yangLogCoeff`), and reduces the rest to one identity
about a fixed infinite matrix.

Write `a = exp (∑ c_k e^{ikθ}) = G a₋ a₊` with `G = e^{c₀}`, `a₊ = e^{g₊(e^{iθ})}`,
`a₋ = e^{g₋(e^{-iθ})}`, `g₊(z) = ∑_{k ≥ 1} c_k z^k`, `g₋(z) = ∑_{k ≥ 1} c_{-k} z^k`. Then
`T_N(a) = G (U L + X)` with `U = T_N(a₋)` upper and `L = T_N(a₊)` lower unitriangular and `X` the
tail of the matrix product, so `D_N(a) = G^N det (I + U⁻¹ X L⁻¹)`; after reversing the indices
`U⁻¹ X L⁻¹` is the `N × N` corner of one fixed matrix `K = α β`,
`α_{ir} = ∑_{p ≤ i} v̄_{i-p} v_{r+1+p}`, `β_{rj} = ∑_{q ≤ j} u_{r+1+q} ū_{j-q}`, where `u, ū, v, v̄`
are the coefficients of `a₊, a₊⁻¹, a₋, a₋⁻¹`.

## i. What is proved, and what is assumed

Proved here, with no hypothesis:

* `‖det (I + A) - det (I + B)‖ ≤ ‖A - B‖₁ e^{‖A‖₁ + ‖B‖₁}` for entrywise `ℓ¹` norms
  (`norm_det_one_add_sub_le`), so the truncated Fredholm determinants `det (I + K_N)` of any
  absolutely summable infinite matrix converge (`exists_tendsto_cornerDet`);
* the finite Wiener–Hopf identity `det T_N(a₋ a₊) = det (I + K_N)` (`det_toeplitz_eq_cornerDet`),
  for any coefficient data with geometric bounds and `u * ū = δ`, `v̄ * v = δ`;
* the Wiener–Hopf factors of a geometric log-symbol, from Cauchy's integral formula on a disc of
  radius `> 1` (`whData_of_geomLog`), and the Fourier coefficients of a product of absolutely
  convergent trigonometric series (`circleFourierCoeff_mul`);
* hence the **exact identity** `D_N(e^{∑ c_k e^{ikθ}}) = e^{N c₀} det (I + K_N)` with
  `K = szegoK c` and `∑ |K_{ij}| < ∞` (`toeplitzDet_expSymbol_eq`, `summable_norm_szegoK`), and
  `D_N / e^{N c₀}` **converges** (`exists_tendsto_toeplitzDet_div`).

Assumed, as one named `Prop` (a literature theorem, not proved here):

* `FredholmSzegoIdentity`: for geometric `c`, `det (I + K_N) → E(c) = exp (∑_{k ≥ 1} k c_k c_{-k})`.
  This is Widom's identity `det T(a) T(a⁻¹) = E(a)` in Hankel form. PR #36's
  `StrongSzegoTheorem` implies it (`fredholmSzegoIdentity_of_strongSzego`), so it is the weaker
  assumption: it concerns geometric symbols only, and the existence of the limit is proved.

Under it the strong Szegő limit holds for geometric symbols (`strongSzego_of_geomLog`) and PR #36's
bridge holds with `StrongSzegoTheorem` replaced by `FredholmSzegoIdentity`
(`ising2D_magnetization_eq_yang_of_fredholm`, `ising2D_magnetization_div_rpow_tendsto_of_fredholm`,
`ising2D_magnetization_log_div_log_tendsto_of_fredholm`).

So `StrongSzegoTheorem` is **not** discharged here: it is reduced to `FredholmSzegoIdentity`.

## ii. Table of contents

- A. Determinants of `I + A`: Lipschitz bound and convergence of truncations
- B. The finite Wiener–Hopf identity
- C. Fourier coefficients of absolutely convergent series and of products
- D. Coefficients of functions holomorphic past the unit circle
- E. The Wiener–Hopf factors of `exp (∑ c_k e^{ikθ})`
- F. The limit, the remaining identity, and the bridge

## iii. References

- H. Widom, *Asymptotic behavior of block Toeplitz matrices and determinants II*,
  Adv. Math. 21 (1976) 1-29
- A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, 2nd ed., Springer (2006),
  Ch. 2 and 10
- A. Böttcher and H. Widom, *Szegő via Jacobi*, arXiv:math/0604009 (2006)

-/

@[expose] public section

namespace StatMech.Onsager.Szego

open Real Filter Topology Set Complex
open StatMech.Onsager

/-! ## A. Determinants of `I + A` -/

/-- Telescoping bound for products. -/
lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x y : ι → ℂ)
    (m : ι → ℝ) (hx : ∀ k, ‖x k‖ ≤ m k) (hy : ∀ k, ‖y k‖ ≤ m k) :
    ‖∏ k ∈ s, x k - ∏ k ∈ s, y k‖ ≤ ∑ j ∈ s, ‖x j - y j‖ * ∏ k ∈ s.erase j, m k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hm : ∀ k, 0 ≤ m k := fun k => (norm_nonneg _).trans (hx k)
    have hys : ‖∏ k ∈ s, y k‖ ≤ ∏ k ∈ s, m k := by
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hy k)
    have hsplit : x a * ∏ k ∈ s, x k - y a * ∏ k ∈ s, y k =
        (x a - y a) * ∏ k ∈ s, y k + x a * (∏ k ∈ s, x k - ∏ k ∈ s, y k) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hys (norm_nonneg _)
    · rw [norm_mul]
      refine (mul_le_mul (hx a) ih (norm_nonneg _) (hm a)).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne (Ne.symm hja), Finset.prod_insert
        (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

/-- Sum over permutations is bounded by the sum over all functions, for nonneg summands. -/
lemma sum_perm_le_sum_fun {n : ℕ} (g : (Fin n → Fin n) → ℝ) (hg : ∀ f, 0 ≤ g f) :
    ∑ σ : Equiv.Perm (Fin n), g σ ≤ ∑ f : Fin n → Fin n, g f := by
  have := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map ⟨fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n),
      DFunLike.coe_injective⟩)) (fun f _ _ => hg f)
  simpa [Finset.sum_map] using this

/-- **Lipschitz bound for determinants**, column `ℓ¹` form: if `‖X i k‖, ‖Y i k‖ ≤ m i k`, then
`‖det X - det Y‖ ≤ ∑_j (∑_i ‖X i j - Y i j‖) ∏_{k ≠ j} ∑_i m i k`. -/
lemma norm_det_sub_det_le {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) (m : Fin n → Fin n → ℝ)
    (hX : ∀ i k, ‖X i k‖ ≤ m i k) (hY : ∀ i k, ‖Y i k‖ ≤ m i k) :
    ‖X.det - Y.det‖ ≤ ∑ j, (∑ i, ‖X i j - Y i j‖) * ∏ k ∈ Finset.univ.erase j, ∑ i, m i k := by
  have hm : ∀ i k, 0 ≤ m i k := fun i k => (norm_nonneg _).trans (hX i k)
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  -- the per-function bound
  set g : (Fin n → Fin n) → ℝ := fun f =>
    ∑ j, ‖X (f j) j - Y (f j) j‖ * ∏ k ∈ Finset.univ.erase j, m (f k) k with hgdef
  have hg0 : ∀ f, 0 ≤ g f := fun f => Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => hm _ _)
  calc ‖∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i, X (σ i) i -
        Equiv.Perm.sign σ • ∏ i, Y (σ i) i)‖
      ≤ ∑ σ : Equiv.Perm (Fin n), g σ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        rw [← smul_sub]
        have hs : ∀ z : ℂ, ‖Equiv.Perm.sign σ • z‖ = ‖z‖ := fun z => by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs]
        exact norm_prod_sub_prod_le _ _ _ (fun k => m (σ k) k) (fun k => hX _ _)
          (fun k => hY _ _)
    _ ≤ ∑ f : Fin n → Fin n, g f := sum_perm_le_sum_fun g hg0
    _ = ∑ j, (∑ i, ‖X i j - Y i j‖) * ∏ k ∈ Finset.univ.erase j, ∑ i, m i k := by
        rw [hgdef]; dsimp only
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        -- factor via `prod_univ_sum`
        have key : ∀ f : Fin n → Fin n, ‖X (f j) j - Y (f j) j‖ *
            ∏ k ∈ Finset.univ.erase j, m (f k) k =
            ∏ k, (if k = j then ‖X (f k) k - Y (f k) k‖ else m (f k) k) := by
          intro f
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte]
          congr 1
          exact Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
        simp_rw [key]
        have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin n)))
          (fun k i => if k = j then ‖X i k - Y i k‖ else m i k)).symm
        simp only [Fintype.piFinset_univ] at this
        rw [this, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        exact Finset.prod_congr rfl fun k hk => by
          simp [Finset.ne_of_mem_erase hk]


lemma sum_norm_one_apply {n : ℕ} (k : Fin n) :
    ∑ i, ‖(1 : Matrix (Fin n) (Fin n) ℂ) i k‖ = 1 := by
  simp [Matrix.one_apply, apply_ite (‖·‖)]

/-- `‖det (I + A) - det (I + B)‖ ≤ ‖A - B‖₁ · exp (‖A‖₁ + ‖B‖₁)` with entrywise `ℓ¹` norms. -/
lemma norm_det_one_add_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(1 + A).det - (1 + B).det‖ ≤
      (∑ i, ∑ j, ‖A i j - B i j‖) * Real.exp (∑ i, ∑ j, (‖A i j‖ + ‖B i j‖)) := by
  set m : Fin n → Fin n → ℝ := fun i k =>
    ‖(1 : Matrix (Fin n) (Fin n) ℂ) i k‖ + (‖A i k‖ + ‖B i k‖) with hm
  have h := norm_det_sub_det_le (1 + A) (1 + B) m
    (fun i k => by
      simp only [Matrix.add_apply, hm]
      exact (norm_add_le _ _).trans (by linarith [norm_nonneg (B i k)]))
    (fun i k => by
      simp only [Matrix.add_apply, hm]
      exact (norm_add_le _ _).trans (by linarith [norm_nonneg (A i k)]))
  refine h.trans ?_
  set E := Real.exp (∑ i, ∑ j, (‖A i j‖ + ‖B i j‖))
  have hcol : ∀ k, ∑ i, m i k = 1 + ∑ i, (‖A i k‖ + ‖B i k‖) := by
    intro k; simp only [hm, Finset.sum_add_distrib, sum_norm_one_apply]
  have hP : ∀ j, ∏ k ∈ Finset.univ.erase j, ∑ i, m i k ≤ E := by
    intro j
    calc ∏ k ∈ Finset.univ.erase j, ∑ i, m i k
        ≤ ∏ k, ∑ i, m i k := by
          refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
            (fun k _ => ?_) (fun k _ _ => ?_)
          · rw [hcol]; positivity
          · rw [hcol]; have : 0 ≤ ∑ i, (‖A i k‖ + ‖B i k‖) := by positivity
            linarith
      _ ≤ ∏ k, Real.exp (∑ i, (‖A i k‖ + ‖B i k‖)) := by
          refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
          · rw [hcol]; positivity
          · rw [hcol, add_comm]; exact Real.add_one_le_exp _
      _ = E := by
          rw [← Real.exp_sum, Finset.sum_comm]
  calc ∑ j, (∑ i, ‖(1 + A) i j - (1 + B) i j‖) * ∏ k ∈ Finset.univ.erase j, ∑ i, m i k
      ≤ ∑ j, (∑ i, ‖A i j - B i j‖) * E := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : ∀ i, (1 + A) i j - (1 + B) i j = A i j - B i j := fun i => by
          simp only [Matrix.add_apply]; ring
        simp_rw [this]
        exact mul_le_mul_of_nonneg_left (hP j) (by positivity)
    _ = (∑ i, ∑ j, ‖A i j - B i j‖) * E := by
        rw [← Finset.sum_mul, Finset.sum_comm]

/-- The `N × N` corner `(K i j)_{i, j < N}` of an infinite matrix. -/
noncomputable def corner (K : ℕ → ℕ → ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => K i j

/-- The truncated Fredholm determinant `det (I + K_N)`. -/
noncomputable def cornerDet (K : ℕ → ℕ → ℂ) (N : ℕ) : ℂ := (1 + corner K N).det

/-- The `N × N` corner padded by zeros to `M × M`. -/
noncomputable def padCorner (K : ℕ → ℕ → ℂ) (N M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => if (i : ℕ) < N ∧ (j : ℕ) < N then K i j else 0

lemma cornerDet_eq_det_pad (K : ℕ → ℕ → ℂ) {N M : ℕ} (h : N ≤ M) :
    cornerDet K N = (1 + padCorner K N M).det := by
  classical
  rw [Matrix.twoBlockTriangular_det _ (fun i : Fin M => (i : ℕ) < N)]
  · have h1 : (1 + padCorner K N M).toSquareBlockProp (fun i : Fin M => ¬ (i : ℕ) < N) = 1 := by
      ext i j
      have hi := i.2
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Matrix.submatrix_apply, Matrix.add_apply,
        padCorner, hi, Matrix.one_apply, Subtype.ext_iff]
    rw [h1, Matrix.det_one, mul_one]
    let e : Fin N ≃ {i : Fin M // (i : ℕ) < N} :=
      { toFun := fun i => ⟨Fin.castLE h i, by simp⟩
        invFun := fun i => ⟨i.1, i.2⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp }
    rw [← Matrix.det_submatrix_equiv_self e]
    unfold cornerDet
    congr 1
    ext i j
    simp [e, Matrix.toSquareBlockProp, Matrix.toBlock, padCorner, corner, Matrix.one_apply,
      Fin.ext_iff]
  · intro i hi j hj
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    simp [padCorner, hi, hij]

/-- **Truncated Fredholm determinants converge** for an absolutely summable infinite matrix. -/
theorem cauchySeq_cornerDet (K : ℕ → ℕ → ℂ)
    (hK : Summable fun p : ℕ × ℕ => ‖K p.1 p.2‖) : CauchySeq (cornerDet K) := by
  classical
  set f : ℕ × ℕ → ℝ := fun p => ‖K p.1 p.2‖ with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => norm_nonneg _
  set S := ∑' p, f p
  set s : ℕ → Finset (ℕ × ℕ) := fun N => Finset.range N ×ˢ Finset.range N with hsdef
  set g : ℕ → ℕ × ℕ → ℝ := fun N p => if p ∈ s N then 0 else f p with hgdef
  have hg0 : ∀ N p, 0 ≤ g N p := fun N p => by
    simp only [hgdef]; split_ifs; exacts [le_rfl, hf0 p]
  have hgs : ∀ N, Summable (g N) := fun N =>
    hK.of_nonneg_of_le (hg0 N) (fun p => by
      simp only [hgdef]; split_ifs; exacts [hf0 p, le_rfl])
  set T : ℕ → ℝ := fun N => ∑' p, g N p with hTdef
  have hT : Tendsto T atTop (𝓝 0) := by
    have hs : Tendsto s atTop atTop := by
      refine Filter.tendsto_atTop_finset_of_monotone (fun a b hab => ?_) (fun x => ?_)
      · exact Finset.product_subset_product (Finset.range_mono hab) (Finset.range_mono hab)
      · exact ⟨max x.1 x.2 + 1, by simp [s]⟩
    have := (tendsto_tsum_compl_atTop_zero f).comp hs
    refine this.congr fun N => ?_
    simp only [Function.comp_apply, hTdef]
    rw [show (∑' a : {x // x ∉ s N}, f a) = ∑' a : ({x | x ∉ s N} : Set (ℕ × ℕ)), f a from rfl,
      tsum_subtype]
    refine tsum_congr fun p => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hgdef]
    split_ifs <;> simp_all
  have hT0 : ∀ N, 0 ≤ T N := fun N => tsum_nonneg (hg0 N)
  -- sums over `Fin M × Fin M` as sums over `range M ×ˢ range M`
  have hfin : ∀ (M : ℕ) (h : ℕ → ℕ → ℝ), ∑ i : Fin M, ∑ j : Fin M, h i j =
      ∑ p ∈ Finset.range M ×ˢ Finset.range M, h p.1 p.2 := by
    intro M h
    rw [Finset.sum_product, Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin M, h i j)]
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => h i j) M
  have hstep : ∀ N M, N ≤ M →
      dist (cornerDet K M) (cornerDet K N) ≤ T N * Real.exp (2 * S) := by
    intro N M hNM
    rw [dist_eq_norm, cornerDet_eq_det_pad K hNM]
    refine (norm_det_one_add_sub_le (corner K M) (padCorner K N M)).trans ?_
    have hA : ∑ i : Fin M, ∑ j : Fin M, ‖corner K M i j - padCorner K N M i j‖ ≤ T N := by
      have : ∑ i : Fin M, ∑ j : Fin M, ‖corner K M i j - padCorner K N M i j‖ =
          ∑ i : Fin M, ∑ j : Fin M, g N ((i : ℕ), (j : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [corner, padCorner, Matrix.of_apply, hgdef, hsdef, Finset.mem_product,
          Finset.mem_range]
        split_ifs <;> simp [hf]
      rw [this, hfin M (fun i j => g N (i, j))]
      exact (hgs N).sum_le_tsum _ (fun p _ => hg0 N p)
    have hB : ∑ i : Fin M, ∑ j : Fin M, (‖corner K M i j‖ + ‖padCorner K N M i j‖) ≤ 2 * S := by
      have : ∀ i j : Fin M,
          ‖corner K M i j‖ + ‖padCorner K N M i j‖ ≤ 2 * f ((i : ℕ), (j : ℕ)) := by
        intro i j
        simp only [corner, padCorner, Matrix.of_apply, hf]
        split_ifs <;> simp [two_mul]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j).trans ?_
      rw [hfin M (fun i j => 2 * f (i, j)), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hK.sum_le_tsum _ (fun p _ => hf0 p)) (by norm_num)
    exact mul_le_mul hA (Real.exp_le_exp.mpr hB) (Real.exp_pos _).le (hT0 N)
  refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (T N * Real.exp (2 * S)))
    (fun n m N hn hm => ?_) ?_
  · calc dist (cornerDet K n) (cornerDet K m)
        ≤ dist (cornerDet K n) (cornerDet K N) + dist (cornerDet K N) (cornerDet K m) :=
          dist_triangle _ _ _
      _ ≤ T N * Real.exp (2 * S) + T N * Real.exp (2 * S) := by
          rw [dist_comm (cornerDet K N)]
          exact add_le_add (hstep N n hn) (hstep N m hm)
      _ = 2 * (T N * Real.exp (2 * S)) := by ring
  · simpa using (hT.mul_const (Real.exp (2 * S))).const_mul 2

/-- The Fredholm determinant `det (I + K)` exists as the limit of `det (I + K_N)`. -/
theorem exists_tendsto_cornerDet (K : ℕ → ℕ → ℂ)
    (hK : Summable fun p : ℕ × ℕ => ‖K p.1 p.2‖) : ∃ L, Tendsto (cornerDet K) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_cornerDet K hK)


/-! ## B. The finite Wiener–Hopf identity -/


/-- Geometric decay `‖f n‖ ≤ C ρⁿ` and support in `n ≥ 0`. -/
structure GeomSeq (f : ℤ → ℂ) (C ρ : ℝ) : Prop where
  zero_of_neg : ∀ n < 0, f n = 0
  bound : ∀ n : ℤ, ‖f n‖ ≤ C * ρ ^ n

lemma GeomSeq.C_nonneg {f : ℤ → ℂ} {C ρ : ℝ} (hf : GeomSeq f C ρ) : 0 ≤ C := by
  have := (norm_nonneg _).trans (hf.bound 0); simpa using this

lemma summable_shift_mul {f g : ℤ → ℂ} {C D ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hf : GeomSeq f C ρ) (hg : GeomSeq g D ρ) (s t : ℤ) :
    Summable fun m : ℕ => f (m + s) * g (m + t) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => C * D * ρ ^ (s + t) * (ρ ^ 2) ^ m) ?_ ?_
  · exact (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  · intro m
    rw [norm_mul]
    have h1 := hf.bound (m + s)
    have h2 := hg.bound (m + t)
    have hC := hf.C_nonneg
    calc ‖f (m + s)‖ * ‖g (m + t)‖ ≤ (C * ρ ^ ((m : ℤ) + s)) * (D * ρ ^ ((m : ℤ) + t)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C * D * ρ ^ (s + t) * (ρ ^ 2) ^ m := by
          rw [zpow_add₀ hρ0.ne', zpow_add₀ hρ0.ne', zpow_add₀ hρ0.ne', zpow_natCast, ← pow_mul,
            mul_comm 2 m, pow_mul]
          ring

variable (u ub v vb : ℤ → ℂ)

/-- `α(i, r) = ∑_{p ≤ i} v̄_{i-p} v_{r+1+p}`. -/
noncomputable def whAlpha (i r : ℕ) : ℂ :=
  ∑ p ∈ Finset.range (i + 1), vb ((i : ℤ) - p) * v ((r : ℤ) + 1 + p)

/-- `β(r, j) = ∑_{q ≤ j} u_{r+1+q} ū_{j-q}`. -/
noncomputable def whBeta (r j : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (j + 1), u ((r : ℤ) + 1 + q) * ub ((j : ℤ) - q)

/-- The fixed infinite matrix `K = α β`. -/
noncomputable def whK (i j : ℕ) : ℂ := ∑' r : ℕ, whAlpha v vb i r * whBeta u ub r j

/-- The convolution identity `∑_k f_k g_{n-k} = δ_{n0}`. -/
def ConvInv (f g : ℤ → ℂ) : Prop := ∀ n : ℤ, ∑' k : ℤ, f k * g (n - k) = if n = 0 then 1 else 0

variable {u ub v vb}

/-- Finite-section form of the convolution identity. -/
lemma sum_fin_conv {f g : ℤ → ℂ} (hf : ∀ n < 0, f n = 0) (hg : ∀ n < 0, g n = 0)
    (h : ConvInv f g) {N : ℕ} (i j : Fin N) :
    ∑ m : Fin N, f ((m : ℤ) - i) * g ((j : ℤ) - m) = if i = j then 1 else 0 := by
  have := h ((j : ℤ) - i)
  rw [tsum_eq_sum (s := Finset.univ.image fun m : Fin N => (m : ℤ) - i)] at this
  · rw [Finset.sum_image (fun a _ b _ hab => by simpa [Fin.ext_iff] using hab)] at this
    have e : ∀ m : Fin N, (j : ℤ) - i - ((m : ℤ) - i) = (j : ℤ) - m := fun m => by ring
    simp_rw [e] at this
    rw [this]
    by_cases hij : i = j
    · simp [hij]
    · have : (j : ℤ) - i ≠ 0 := by
        intro h0; apply hij; ext; omega
      simp [hij, this]
  · intro k hk
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
    by_cases hk0 : k < 0
    · simp [hf k hk0]
    · have hkN : (N : ℤ) - i ≤ k := by
        by_contra hlt
        push Not at hlt
        exact hk ⟨(k + i).toNat, by omega⟩ (by simp; omega)
      rw [hg _ (by omega), mul_zero]


/-- Finite-section form of the convolution identity, other orientation. -/
lemma sum_fin_conv' {f g : ℤ → ℂ} (hf : ∀ n < 0, f n = 0) (hg : ∀ n < 0, g n = 0)
    (h : ConvInv f g) {N : ℕ} (i j : Fin N) :
    ∑ m : Fin N, f ((i : ℤ) - m) * g ((m : ℤ) - j) = if i = j then 1 else 0 := by
  have := h ((i : ℤ) - j)
  rw [tsum_eq_sum (s := Finset.univ.image fun m : Fin N => (i : ℤ) - m)] at this
  · rw [Finset.sum_image (fun a _ b _ hab => by
      have : (a : ℤ) = b := by linarith
      exact Fin.ext (by exact_mod_cast this))] at this
    have e : ∀ m : Fin N, (i : ℤ) - j - ((i : ℤ) - m) = (m : ℤ) - j := fun m => by ring
    simp_rw [e] at this
    rw [this]
    by_cases hij : i = j
    · simp [hij]
    · have : (i : ℤ) - j ≠ 0 := by
        intro h0; apply hij; ext; omega
      simp [hij, this]
  · intro k hk
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
    by_cases hk0 : k < 0
    · simp [hf k hk0]
    · have hkN : (i : ℤ) + 1 ≤ k + j - (N : ℤ) + (N : ℤ) - j := by
        by_contra hlt
        push Not at hlt
        exact hk ⟨((i : ℤ) - k).toNat, by omega⟩ (by simp; omega)
      rw [hg _ (by omega), mul_zero]

/-- Hypotheses on the Wiener–Hopf data: four geometric sequences supported on `n ≥ 0`, with
`u₀ = v₀ = 1`, `u * ū = δ` and `v̄ * v = δ`. -/
structure WHData (u ub v vb : ℤ → ℂ) (C ρ : ℝ) : Prop where
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  gu : GeomSeq u C ρ
  gub : GeomSeq ub C ρ
  gv : GeomSeq v C ρ
  gvb : GeomSeq vb C ρ
  u0 : u 0 = 1
  v0 : v 0 = 1
  conv_u : ConvInv u ub
  conv_v : ConvInv vb v

section matrices
variable (u ub v vb) (N : ℕ)

/-- `T_N(a₋)`, upper unitriangular. -/
noncomputable def matU : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i m => v ((m : ℤ) - i)
/-- `T_N(a₋⁻¹)`. -/
noncomputable def matUb : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i m => vb ((m : ℤ) - i)
/-- `T_N(a₊)`, lower unitriangular. -/
noncomputable def matL : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun m j => u ((m : ℤ) - j)
/-- `T_N(a₊⁻¹)`. -/
noncomputable def matLb : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun m j => ub ((m : ℤ) - j)
/-- The tail `X_{pq} = ∑_{r ≥ 0} v_{N+r-p} u_{N+r-q}`. -/
noncomputable def matX : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun p q => ∑' r : ℕ, v ((N : ℤ) + r - p) * u ((N : ℤ) + r - q)

end matrices

variable {C ρ : ℝ}

lemma matUb_mul_matU (H : WHData u ub v vb C ρ) (N : ℕ) : matUb vb N * matU v N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, matUb, matU, Matrix.of_apply, Matrix.one_apply]
  exact sum_fin_conv H.gvb.zero_of_neg H.gv.zero_of_neg H.conv_v i j

lemma matL_mul_matLb (H : WHData u ub v vb C ρ) (N : ℕ) : matL u N * matLb ub N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, matL, matLb, Matrix.of_apply, Matrix.one_apply]
  exact sum_fin_conv' H.gu.zero_of_neg H.gub.zero_of_neg H.conv_u i j

lemma det_matU (H : WHData u ub v vb C ρ) (N : ℕ) : (matU v N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matU, H.v0]
  · intro i j hij
    simp only [matU, Matrix.of_apply]
    exact H.gv.zero_of_neg _ (by have : (j : ℕ) < i := hij; omega)

lemma det_matL (H : WHData u ub v vb C ρ) (N : ℕ) : (matL u N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [matL, H.u0]
  · intro i j hij
    simp only [matL, Matrix.of_apply]
    exact H.gu.zero_of_neg _ (by have : (i : ℕ) < j := hij; omega)


lemma natCast_rev {N : ℕ} (i : Fin N) : ((Fin.rev i : ℕ) : ℤ) = (N : ℤ) - i - 1 := by
  rw [Fin.val_rev]; have := i.2; push_cast [Nat.sub_add_comm, show (i : ℕ) + 1 ≤ N by omega]
  ring

lemma sum_alpha_rev (hvb : ∀ n < 0, vb n = 0) {N : ℕ} (i : Fin N) (r : ℕ) :
    ∑ p : Fin N, vb ((p : ℤ) - i) * v ((N : ℤ) + r - p) = whAlpha v vb (Fin.rev i) r := by
  rw [← Equiv.sum_comp (Fin.revPerm : Fin N ≃ Fin N)]
  simp only [Fin.revPerm_apply]
  have e : ∀ p : Fin N, vb (((Fin.rev p : ℕ) : ℤ) - i) * v ((N : ℤ) + r - (Fin.rev p : ℕ)) =
      vb (((Fin.rev i : ℕ) : ℤ) - (p : ℕ)) * v ((r : ℤ) + 1 + (p : ℕ)) := by
    intro p; rw [natCast_rev, natCast_rev]; congr 2 <;> ring
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun p => vb (((Fin.rev i : ℕ) : ℤ) - p) * v ((r : ℤ) + 1 + p)),
    whAlpha]
  symm
  refine Finset.sum_subset
    (Finset.range_subset_range.mpr (by have := i.2; simp [Fin.val_rev]; omega))
    (fun p hp hp' => ?_)
  simp only [Finset.mem_range] at hp hp'
  rw [hvb _ (by omega), zero_mul]

lemma sum_beta_rev (hub : ∀ n < 0, ub n = 0) {N : ℕ} (j : Fin N) (r : ℕ) :
    ∑ q : Fin N, u ((N : ℤ) + r - q) * ub ((q : ℤ) - j) = whBeta u ub r (Fin.rev j) := by
  rw [← Equiv.sum_comp (Fin.revPerm : Fin N ≃ Fin N)]
  simp only [Fin.revPerm_apply]
  have e : ∀ q : Fin N, u ((N : ℤ) + r - (Fin.rev q : ℕ)) * ub (((Fin.rev q : ℕ) : ℤ) - j) =
      u ((r : ℤ) + 1 + (q : ℕ)) * ub (((Fin.rev j : ℕ) : ℤ) - (q : ℕ)) := by
    intro q; rw [natCast_rev, natCast_rev]; congr 2 <;> ring
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun q => u ((r : ℤ) + 1 + q) * ub (((Fin.rev j : ℕ) : ℤ) - q)),
    whBeta]
  symm
  refine Finset.sum_subset
    (Finset.range_subset_range.mpr (by have := j.2; simp [Fin.val_rev]; omega))
    (fun q hq hq' => ?_)
  simp only [Finset.mem_range] at hq hq'
  rw [hub _ (by omega), mul_zero]

/-- **The finite Wiener–Hopf identity.** For Wiener–Hopf data, the `N × N` matrix
`(∑_{m ≥ 0} v_{m-i} u_{m-j})_{i,j}` (that is `T_N(a₋ a₊)`) has determinant `det (I + K_N)`. -/
theorem det_toeplitz_eq_cornerDet (H : WHData u ub v vb C ρ) (N : ℕ) :
    (Matrix.of fun i j : Fin N => ∑' m : ℕ, v ((m : ℤ) - i) * u ((m : ℤ) - j)).det =
      cornerDet (whK u ub v vb) N := by
  have hρ0 := H.ρ_pos
  have hρ1 := H.ρ_lt
  -- summability of the tails
  have hsum : ∀ s t : ℤ, Summable fun m : ℕ => v (m + s) * u (m + t) :=
    summable_shift_mul hρ0 hρ1 H.gv H.gu
  -- step 1: `A = U L + X`
  have hA : (Matrix.of fun i j : Fin N => ∑' m : ℕ, v ((m : ℤ) - i) * u ((m : ℤ) - j)) =
      matU v N * matL u N + matX u v N := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, matU, matL, matX]
    have hs : Summable fun m : ℕ => v ((m : ℤ) - i) * u ((m : ℤ) - j) := by
      simpa [sub_eq_add_neg] using hsum (-(i : ℤ)) (-(j : ℤ))
    rw [← hs.sum_add_tsum_nat_add N,
      Fin.sum_univ_eq_sum_range (fun m => v ((m : ℤ) - i) * u ((m : ℤ) - j))]
    congr 1
    refine tsum_congr fun r => ?_
    push_cast; ring_nf
  -- step 2: `A = U (1 + Y) L`
  have hUUb : matU v N * matUb vb N = 1 := mul_eq_one_comm.mp (matUb_mul_matU H N)
  have hLbL : matLb ub N * matL u N = 1 := mul_eq_one_comm.mp (matL_mul_matLb H N)
  set Y := matUb vb N * matX u v N * matLb ub N with hY
  have hA2 : matU v N * matL u N + matX u v N = matU v N * (1 + Y) * matL u N := by
    rw [hY, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUUb, Matrix.one_mul, Matrix.mul_assoc, hLbL,
      Matrix.mul_one]
  rw [hA, hA2, Matrix.det_mul, Matrix.det_mul, det_matU H, det_matL H, one_mul, mul_one]
  -- step 3: `1 + Y` is `1 + K_N` with indices reversed
  have hs2 : ∀ p q : Fin N, Summable fun r : ℕ =>
      v ((N : ℤ) + r - p) * u ((N : ℤ) + r - q) := fun p q => by
    have := hsum ((N : ℤ) - p) ((N : ℤ) - q)
    refine this.congr fun r => ?_
    ring_nf
  have hYK : ∀ i j : Fin N, Y i j = whK u ub v vb (Fin.rev i) (Fin.rev j) := by
    intro i j
    rw [hY, whK]
    simp only [Matrix.mul_apply, matUb, matX, matLb, Matrix.of_apply]
    set F : Fin N → Fin N → ℕ → ℂ := fun q p r =>
      vb ((p : ℤ) - i) * (v ((N : ℤ) + r - p) * u ((N : ℤ) + r - q)) * ub ((q : ℤ) - j) with hF
    have hFs : ∀ q p, Summable (F q p) := fun q p => ((hs2 p q).mul_left _).mul_right _
    have h1 : ∀ q : Fin N, (∑ p : Fin N, vb ((p : ℤ) - i) *
        ∑' r : ℕ, v ((N : ℤ) + r - p) * u ((N : ℤ) + r - q)) * ub ((q : ℤ) - j) =
        ∑' r, ∑ p, F q p r := by
      intro q
      rw [Summable.tsum_finsetSum (fun p _ => hFs q p), Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hF]; dsimp only
      rw [tsum_mul_right, tsum_mul_left]
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum (fun q _ => summable_sum fun p _ => hFs q p)]
    refine tsum_congr fun r => ?_
    rw [← sum_alpha_rev H.gvb.zero_of_neg i, ← sum_beta_rev H.gub.zero_of_neg j,
      Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [hF]; ring
  have h1Y : 1 + Y = (1 + corner (whK u ub v vb) N).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.one_apply, Fin.revPerm_apply,
      Fin.rev_inj, corner, Matrix.of_apply, hYK]
  rw [h1Y, Matrix.det_submatrix_equiv_self, cornerDet]


lemma GeomSeq.bound_nat {f : ℤ → ℂ} {C ρ : ℝ} (hf : GeomSeq f C ρ) (n : ℕ) :
    ‖f n‖ ≤ C * ρ ^ n := by simpa using hf.bound n

lemma norm_whAlpha_le (H : WHData u ub v vb C ρ) (i r : ℕ) :
    ‖whAlpha v vb i r‖ ≤ (i + 1) * C ^ 2 * ρ ^ (i + r + 1) := by
  unfold whAlpha
  refine (norm_sum_le _ _).trans ?_
  have hC := H.gu.C_nonneg
  have hρ := H.ρ_pos
  calc ∑ p ∈ Finset.range (i + 1), ‖vb ((i : ℤ) - p) * v ((r : ℤ) + 1 + p)‖
      ≤ ∑ p ∈ Finset.range (i + 1), C ^ 2 * ρ ^ (i + r + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpi : p ≤ i := by simp at hp; omega
        rw [norm_mul]
        have h1 : ‖vb ((i : ℤ) - p)‖ ≤ C * ρ ^ (i - p) := by
          have := H.gvb.bound_nat (i - p); push_cast [hpi] at this; exact this
        have h2 : ‖v ((r : ℤ) + 1 + p)‖ ≤ C * ρ ^ (r + 1 + p) := by
          have := H.gv.bound_nat (r + 1 + p); push_cast at this; exact this
        calc ‖vb ((i : ℤ) - p)‖ * ‖v ((r : ℤ) + 1 + p)‖
            ≤ (C * ρ ^ (i - p)) * (C * ρ ^ (r + 1 + p)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = C ^ 2 * ρ ^ (i + r + 1) := by
              rw [mul_mul_mul_comm, ← pow_add, sq]
              congr 2; omega
    _ = (i + 1) * C ^ 2 * ρ ^ (i + r + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

lemma norm_whBeta_le (H : WHData u ub v vb C ρ) (r j : ℕ) :
    ‖whBeta u ub r j‖ ≤ (j + 1) * C ^ 2 * ρ ^ (j + r + 1) := by
  unfold whBeta
  refine (norm_sum_le _ _).trans ?_
  have hC := H.gu.C_nonneg
  have hρ := H.ρ_pos
  calc ∑ q ∈ Finset.range (j + 1), ‖u ((r : ℤ) + 1 + q) * ub ((j : ℤ) - q)‖
      ≤ ∑ q ∈ Finset.range (j + 1), C ^ 2 * ρ ^ (j + r + 1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqj : q ≤ j := by simp at hq; omega
        rw [norm_mul]
        have h1 : ‖ub ((j : ℤ) - q)‖ ≤ C * ρ ^ (j - q) := by
          have := H.gub.bound_nat (j - q); push_cast [hqj] at this; exact this
        have h2 : ‖u ((r : ℤ) + 1 + q)‖ ≤ C * ρ ^ (r + 1 + q) := by
          have := H.gu.bound_nat (r + 1 + q); push_cast at this; exact this
        calc ‖u ((r : ℤ) + 1 + q)‖ * ‖ub ((j : ℤ) - q)‖
            ≤ (C * ρ ^ (r + 1 + q)) * (C * ρ ^ (j - q)) :=
              mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
          _ = C ^ 2 * ρ ^ (j + r + 1) := by
              rw [mul_mul_mul_comm, ← pow_add, sq]
              congr 2; omega
    _ = (j + 1) * C ^ 2 * ρ ^ (j + r + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

lemma norm_whK_le (H : WHData u ub v vb C ρ) (i j : ℕ) :
    ‖whK u ub v vb i j‖ ≤
      ((i + 1) * ρ ^ i) * ((j + 1) * ρ ^ j) * (C ^ 4 * ρ ^ 2 * (1 - ρ ^ 2)⁻¹) := by
  have hρ0 := H.ρ_pos
  have hρ1 := H.ρ_lt
  have hg := (hasSum_geometric_of_lt_one (r := ρ ^ 2) (by positivity) (by nlinarith)).mul_left
    ((i + 1) * C ^ 2 * ρ ^ (i + 1) * ((j + 1) * C ^ 2 * ρ ^ (j + 1)))
  refine (tsum_of_norm_bounded hg fun r => ?_).trans (le_of_eq (by ring))
  rw [norm_mul]
  refine (mul_le_mul (norm_whAlpha_le H i r) (norm_whBeta_le H r j) (norm_nonneg _)
    (by have := H.gu.C_nonneg; positivity)).trans (le_of_eq ?_)
  rw [← pow_mul]; ring

theorem summable_norm_whK (H : WHData u ub v vb C ρ) :
    Summable fun p : ℕ × ℕ => ‖whK u ub v vb p.1 p.2‖ := by
  have hρ0 := H.ρ_pos
  have hρ1 := H.ρ_lt
  have hs : Summable fun n : ℕ => ((n : ℝ) + 1) * ρ ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := ρ)
      (by rw [Real.norm_eq_abs, abs_of_pos hρ0]; exact hρ1)
    have h2 := summable_geometric_of_lt_one hρ0.le hρ1
    simpa [add_mul] using h1.add h2
  have hprod := (hs.mul_of_nonneg hs (fun n => by positivity) (fun n => by positivity)).mul_right
    (C ^ 4 * ρ ^ 2 * (1 - ρ ^ 2)⁻¹)
  exact hprod.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => norm_whK_le H p.1 p.2)


/-! ## C. Fourier coefficients of absolutely convergent series -/

/-- `∫₀^{2π} e^{ikθ} dθ = 2π δ_{k0}`. -/
lemma integral_exp_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp ((k : ℂ) * ((θ : ℂ) * I)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have e : ∀ θ : ℝ, (k : ℂ) * ((θ : ℂ) * I) = ((k : ℂ) * I) * θ := fun θ => by ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

/-- **Fourier coefficients of an absolutely convergent trigonometric series.** -/
theorem circleFourierCoeff_tsum {ι : Type*} [Countable ι] (w : ι → ℂ) (φ : ι → ℤ)
    (hw : Summable fun x => ‖w x‖) (d : ℤ) :
    circleFourierCoeff (fun θ => ∑' x, w x * Complex.exp ((φ x : ℂ) * ((θ : ℂ) * I))) d =
      ∑' x, if φ x = d then w x else 0 := by
  classical
  unfold circleFourierCoeff
  -- the integrand as a series of continuous maps
  let F : ι → C(ℝ, ℂ) := fun x =>
    ⟨fun θ => w x * Complex.exp (((φ x - d : ℤ) : ℂ) * ((θ : ℂ) * I)), by fun_prop⟩
  have hF : ∀ θ : ℝ, (∑' x, w x * Complex.exp ((φ x : ℂ) * ((θ : ℂ) * I))) *
      Complex.exp (-((d : ℂ) * ((θ : ℂ) * I))) = ∑' x, F x θ := by
    intro θ
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    simp only [F, ContinuousMap.coe_mk, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hF]
  have hnorm : ∀ x, ‖(F x).restrict (⟨Set.uIcc 0 (2 * π), isCompact_uIcc⟩ :
      TopologicalSpace.Compacts ℝ)‖ ≤ ‖w x‖ := by
    intro x
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun θ => ?_
    simp only [ContinuousMap.restrict_apply, F, ContinuousMap.coe_mk, norm_mul]
    have : ‖Complex.exp (((φ x - d : ℤ) : ℂ) * (((θ : ℝ) : ℂ) * I))‖ = 1 := by
      rw [show ((φ x - d : ℤ) : ℂ) * (((θ : ℝ) : ℂ) * I) = (((φ x - d : ℤ) * (θ : ℝ) : ℝ) : ℂ) * I
        by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this, mul_one]
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (hw.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm), ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [F, ContinuousMap.coe_mk]
  rw [intervalIntegral.integral_const_mul, integral_exp_int_mul]
  by_cases h : φ x = d
  · simp only [h, sub_self, ↓reduceIte]
    have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  · have : φ x - d ≠ 0 := sub_ne_zero.mpr h
    simp [h, this]


/-- **Fourier coefficients of a product.** If `F = ∑ aₙ e^{inθ}` and `G = ∑ bₘ e^{i s m θ}`
(`s = ±1`) absolutely, then the `d`-th coefficient of `F G` is `∑ₙ aₙ b_{s(d-n)}`. -/
theorem circleFourierCoeff_mul {a b : ℤ → ℂ} (ha : Summable fun n => ‖a n‖)
    (hb : Summable fun n => ‖b n‖) {s : ℤ} (hs : s * s = 1) {F G : ℝ → ℂ}
    (hF : ∀ θ : ℝ, HasSum (fun n : ℤ => a n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I))) (F θ))
    (hG : ∀ θ : ℝ, HasSum (fun m : ℤ => b m * Complex.exp (((s * m : ℤ) : ℂ) * ((θ : ℂ) * I)))
      (G θ)) (d : ℤ) :
    circleFourierCoeff (fun θ => F θ * G θ) d = ∑' n : ℤ, a n * b (s * (d - n)) := by
  have hab : Summable fun p : ℤ × ℤ => ‖a p.1 * b p.2‖ := by
    simpa [norm_mul] using ha.mul_norm hb
  have hFG : (fun θ => F θ * G θ) = fun θ : ℝ => ∑' p : ℤ × ℤ,
      (a p.1 * b p.2) * Complex.exp (((p.1 + s * p.2 : ℤ) : ℂ) * ((θ : ℂ) * I)) := by
    funext θ
    have hm := (hF θ).mul (hG θ) (by
      refine Summable.of_norm (hab.congr fun p => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have e1 : ‖Complex.exp ((p.1 : ℂ) * ((θ : ℂ) * I))‖ = 1 := by
        rw [show (p.1 : ℂ) * ((θ : ℂ) * I) = (((p.1 : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have e2 : ‖Complex.exp (((s * p.2 : ℤ) : ℂ) * ((θ : ℂ) * I))‖ = 1 := by
        rw [show ((s * p.2 : ℤ) : ℂ) * ((θ : ℂ) * I) = ((((s * p.2 : ℤ) : ℝ) * θ : ℝ) : ℂ) * I
          by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [e1, e2, mul_one, mul_one])
    rw [hm.tsum_eq.symm]
    refine tsum_congr fun p => ?_
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hFG, circleFourierCoeff_tsum _ _ hab d]
  have hsl : Summable fun p : ℤ × ℤ => if p.1 + s * p.2 = d then a p.1 * b p.2 else 0 :=
    Summable.of_norm (hab.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      split_ifs <;> simp only [norm_zero, le_refl, norm_nonneg]))
  rw [hsl.tsum_prod' (fun n => (Summable.of_norm (((hab.prod_factor n)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
      (fun m => by split_ifs <;> simp only [norm_zero, le_refl, norm_nonneg]))))]
  refine tsum_congr fun n => ?_
  have hiff : ∀ m : ℤ, (n + s * m = d) ↔ m = s * (d - n) := by
    intro m; constructor
    · intro h; rw [← h]; linear_combination (-m) * hs
    · intro h; rw [h]; linear_combination (d - n) * hs
  simp_rw [hiff]
  exact tsum_ite_eq _ _



/-! ## D. Coefficients of functions holomorphic past the unit circle -/

lemma GeomSeq.summable_norm {f : ℤ → ℂ} {C ρ : ℝ} (hf : GeomSeq f C ρ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : Summable fun n : ℤ => ‖f n‖ := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · exact ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left C).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => hf.bound_nat n)
  · exact summable_zero.congr fun n => by rw [hf.zero_of_neg _ (by omega), norm_zero]

/-- **Coefficients of a function holomorphic on a disc of radius `> 1`**: geometrically
decaying, and their series converges to the function on the unit circle. -/
theorem exists_geomSeq_of_differentiableOn {F : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R₀)) :
    ∃ (a : ℤ → ℂ) (C ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ GeomSeq a C ρ ∧ a 0 = F 0 ∧
      ∀ θ : ℝ, HasSum (fun n : ℤ => a n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
        (F (Complex.exp ((θ : ℂ) * I))) := by
  set R : ℝ := (1 + R₀) / 2 with hRdef
  have hR1 : 1 < R := by rw [hRdef]; linarith
  have hRR : R < R₀ := by rw [hRdef]; linarith
  have hR0 : 0 < R := by linarith
  set Rn : NNReal := ⟨R, hR0.le⟩ with hRn
  have hd : DifferentiableOn ℂ F (Metric.closedBall 0 (Rn : ℝ)) :=
    hF.mono (Metric.closedBall_subset_ball hRR)
  have hP := DifferentiableOn.hasFPowerSeriesOnBall hd (by rw [hRn]; exact_mod_cast hR0)
  set P := cauchyPowerSeries F 0 (Rn : ℝ)
  set M : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖F (circleMap 0 (Rn : ℝ) θ)‖ with hM
  have hM0 : 0 ≤ M := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _)
  refine ⟨fun n => if 0 ≤ n then P.coeff n.toNat else 0, M, R⁻¹, by positivity,
    inv_lt_one_of_one_lt₀ hR1, ⟨fun n hn => by simp [not_le.mpr hn], fun n => ?_⟩, ?_, ?_⟩
  · split_ifs with hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      simp only [Int.toNat_natCast, zpow_natCast]
      have h1 := norm_cauchyPowerSeries_le F 0 (Rn : ℝ) k
      have hRabs : |((Rn : NNReal) : ℝ)| = R := abs_of_pos hR0
      rw [← hM, hRabs] at h1
      rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
      simpa [inv_pow] using h1
    · simp only [norm_zero]; positivity
  · simp only [le_refl, ↓reduceIte, Int.toNat_zero]
    exact hP.hasFPowerSeriesAt.coeff_zero _
  · intro θ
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
    · simpa using this
    · intro n
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hz, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    · intro n
      simp only [show ¬ ((0 : ℤ) ≤ -((n : ℤ) + 1)) by omega, ↓reduceIte, zero_mul]


lemma GeomSeq.mono {f : ℤ → ℂ} {C ρ C' ρ' : ℝ} (hf : GeomSeq f C ρ) (hρ : 0 < ρ) (hCC : C ≤ C')
    (hρρ : ρ ≤ ρ') : GeomSeq f C' ρ' := by
  refine ⟨hf.zero_of_neg, fun n => ?_⟩
  rcases lt_or_ge n 0 with hn | hn
  · rw [hf.zero_of_neg n hn, norm_zero]
    exact mul_nonneg (hf.C_nonneg.trans hCC) (zpow_nonneg (hρ.le.trans hρρ) _)
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine (hf.bound_nat k).trans ?_
    simp only [zpow_natCast]
    exact mul_le_mul hCC (pow_le_pow_left₀ hρ.le hρρ k) (by positivity)
      (hf.C_nonneg.trans hCC)

/-- The Fourier coefficients of `θ ↦ F(e^{iθ})`. -/
noncomputable def circleCoeff (F : ℂ → ℂ) (n : ℤ) : ℂ :=
  circleFourierCoeff (fun θ => F (Complex.exp ((θ : ℂ) * I))) n

/-- For `F` holomorphic on a disc of radius `> 1`, the circle coefficients decay geometrically,
vanish at negative indices, start at `F 0`, and sum to `F` on the circle. -/
theorem circleCoeff_spec {F : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R₀)) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ GeomSeq (circleCoeff F) C ρ ∧ circleCoeff F 0 = F 0 ∧
      ∀ θ : ℝ, HasSum (fun n : ℤ => circleCoeff F n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
        (F (Complex.exp ((θ : ℂ) * I))) := by
  obtain ⟨a, C, ρ, hρ0, hρ1, ha, ha0, hs⟩ := exists_geomSeq_of_differentiableOn hR₀ hF
  have heq : circleCoeff F = a := by
    funext d
    have hfun : (fun θ : ℝ => F (Complex.exp ((θ : ℂ) * I))) =
        fun θ : ℝ => ∑' n : ℤ, a n * Complex.exp (((id n : ℤ) : ℂ) * ((θ : ℂ) * I)) :=
      funext fun θ => (hs θ).tsum_eq.symm
    rw [circleCoeff, hfun, circleFourierCoeff_tsum a id (ha.summable_norm hρ0 hρ1) d]
    simp only [id]
    exact tsum_ite_eq d a
  rw [heq]
  exact ⟨C, ρ, hρ0, hρ1, ha, ha0, hs⟩

/-! ## E. The Wiener–Hopf factors of `exp (∑ c_k e^{ikθ})` -/

/-- Geometric decay of the log-coefficients: `‖c k‖ ≤ B r^{|k|}` with `0 < r < 1`. -/
def GeomLog (c : ℤ → ℂ) : Prop :=
  ∃ B r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k : ℤ, ‖c k‖ ≤ B * r ^ k.natAbs

/-- `g₊(z) = ∑_{k ≥ 1} c_k z^k`. -/
noncomputable def gPlus (c : ℤ → ℂ) (z : ℂ) : ℂ := ∑' k : ℕ, c ((k : ℤ) + 1) * z ^ (k + 1)

/-- `g₋(z) = ∑_{k ≥ 1} c_{-k} z^k`. -/
noncomputable def gMinus (c : ℤ → ℂ) (z : ℂ) : ℂ := ∑' k : ℕ, c (-((k : ℤ) + 1)) * z ^ (k + 1)

lemma differentiableOn_tsum_pow {b : ℕ → ℂ} {B r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hb : ∀ k, ‖b k‖ ≤ B * r ^ (k + 1)) :
    DifferentiableOn ℂ (fun z => ∑' k : ℕ, b k * z ^ (k + 1))
      (Metric.ball 0 ((1 + r⁻¹) / 2)) := by
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hb 0)
    exact (mul_nonneg_iff_of_pos_right (pow_pos hr0 _)).mp this
  have hq : r * ((1 + r⁻¹) / 2) = (1 + r) / 2 := by field_simp; ring
  refine differentiableOn_tsum_of_summable_norm (u := fun k => B * ((1 + r) / 2) ^ (k + 1))
    ?_ (fun k => by fun_prop) Metric.isOpen_ball (fun k z hz => ?_)
  · exact ((summable_geometric_of_lt_one (r := (1 + r) / 2) (by positivity) (by linarith)).mul_left
      ((1 + r) / 2)).mul_left B |>.congr fun k => by ring
  · rw [norm_mul, norm_pow]
    have hz' : ‖z‖ ≤ (1 + r⁻¹) / 2 := by
      have := Metric.mem_ball.mp hz; rw [dist_zero_right] at this; exact this.le
    calc ‖b k‖ * ‖z‖ ^ (k + 1) ≤ (B * r ^ (k + 1)) * ((1 + r⁻¹) / 2) ^ (k + 1) :=
          mul_le_mul (hb k) (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity)
            (by positivity)
      _ = B * ((1 + r) / 2) ^ (k + 1) := by rw [mul_assoc, ← mul_pow, hq]

lemma one_lt_radius {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 < (1 + r⁻¹) / 2 := by
  have : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  linarith

lemma differentiableOn_gPlus {c : ℤ → ℂ} {B r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hc : ∀ k : ℤ, ‖c k‖ ≤ B * r ^ k.natAbs) :
    DifferentiableOn ℂ (gPlus c) (Metric.ball 0 ((1 + r⁻¹) / 2)) :=
  differentiableOn_tsum_pow hr0 hr1 fun k => by
    have := hc ((k : ℤ) + 1); rwa [show ((k : ℤ) + 1).natAbs = k + 1 by omega] at this

lemma differentiableOn_gMinus {c : ℤ → ℂ} {B r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hc : ∀ k : ℤ, ‖c k‖ ≤ B * r ^ k.natAbs) :
    DifferentiableOn ℂ (gMinus c) (Metric.ball 0 ((1 + r⁻¹) / 2)) :=
  differentiableOn_tsum_pow hr0 hr1 fun k => by
    have := hc (-((k : ℤ) + 1)); rwa [show (-((k : ℤ) + 1)).natAbs = k + 1 by omega] at this

lemma gPlus_zero (c : ℤ → ℂ) : gPlus c 0 = 0 := by simp [gPlus]
lemma gMinus_zero (c : ℤ → ℂ) : gMinus c 0 = 0 := by simp [gMinus]

/-- `a₊ = e^{g₊}`, `a₊⁻¹ = e^{-g₊}`, `a₋ = e^{g₋}`, `a₋⁻¹ = e^{-g₋}` (as functions of `z`). -/
noncomputable def whU (c : ℤ → ℂ) : ℤ → ℂ := circleCoeff fun z => Complex.exp (gPlus c z)
noncomputable def whUb (c : ℤ → ℂ) : ℤ → ℂ := circleCoeff fun z => Complex.exp (-gPlus c z)
noncomputable def whV (c : ℤ → ℂ) : ℤ → ℂ := circleCoeff fun z => Complex.exp (gMinus c z)
noncomputable def whVb (c : ℤ → ℂ) : ℤ → ℂ := circleCoeff fun z => Complex.exp (-gMinus c z)

/-- The fixed infinite matrix of the strong Szegő theorem for the log-symbol `c`. -/
noncomputable def szegoK (c : ℤ → ℂ) : ℕ → ℕ → ℂ := whK (whU c) (whUb c) (whV c) (whVb c)


/-- The Fourier coefficients of the constant `1`. -/
lemma circleFourierCoeff_one (d : ℤ) :
    circleFourierCoeff (fun _ => (1 : ℂ)) d = if d = 0 then 1 else 0 := by
  have h := circleFourierCoeff_tsum (ι := Unit) (fun _ => (1 : ℂ)) (fun _ => 0)
    Summable.of_finite d
  have hf : (fun θ : ℝ => ∑' _x : Unit, (1 : ℂ) * Complex.exp ((((fun _ => (0 : ℤ)) _x : ℤ) : ℂ) *
      ((θ : ℂ) * I))) = fun _ => (1 : ℂ) := by funext θ; simp
  rw [hf] at h
  rw [h]
  by_cases hd : d = 0
  · subst hd; simp
  · simp [hd, Ne.symm hd]

/-- Specification of one Wiener–Hopf factor `e^{s}` with `s` holomorphic past the circle. -/
lemma factor_spec {s : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hs : DifferentiableOn ℂ s (Metric.ball 0 R₀)) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ GeomSeq (circleCoeff fun z => Complex.exp (s z)) C ρ ∧
      circleCoeff (fun z => Complex.exp (s z)) 0 = Complex.exp (s 0) ∧
      ∀ θ : ℝ, HasSum (fun n : ℤ => circleCoeff (fun z => Complex.exp (s z)) n *
        Complex.exp ((n : ℂ) * ((θ : ℂ) * I))) (Complex.exp (s (Complex.exp ((θ : ℂ) * I)))) :=
  circleCoeff_spec hR₀ hs.cexp

/-- If `F G = 1` on the circle, the coefficient sequences are convolution inverses. -/
lemma convInv_of_mul_eq_one {a b : ℤ → ℂ} {F G : ℂ → ℂ} (ha : Summable fun n => ‖a n‖)
    (hb : Summable fun n => ‖b n‖)
    (hF : ∀ θ : ℝ, HasSum (fun n : ℤ => a n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
      (F (Complex.exp ((θ : ℂ) * I))))
    (hG : ∀ θ : ℝ, HasSum (fun n : ℤ => b n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
      (G (Complex.exp ((θ : ℂ) * I))))
    (h1 : ∀ z, F z * G z = 1) : ConvInv a b := by
  intro d
  have := circleFourierCoeff_mul ha hb (s := 1) (by norm_num) hF (fun θ => by simpa using hG θ) d
  simp only [h1, one_mul] at this
  rw [circleFourierCoeff_one] at this
  rw [← this]

lemma GeomLog.summable {c : ℤ → ℂ} {B r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hc : ∀ k : ℤ, ‖c k‖ ≤ B * r ^ k.natAbs) : Summable fun k => ‖c k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hc
    ((summable_geom_natAbs hr0.le hr1).mul_left B)

lemma norm_exp_int_mul (k : ℤ) (θ : ℝ) : ‖Complex.exp ((k : ℂ) * ((θ : ℂ) * I))‖ = 1 := by
  rw [show (k : ℂ) * ((θ : ℂ) * I) = (((k : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `∑_k c_k e^{ikθ} = c₀ + g₊(e^{iθ}) + g₋(e^{-iθ})`. -/
lemma tsum_logSymbol_split {c : ℤ → ℂ} {B r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hc : ∀ k : ℤ, ‖c k‖ ≤ B * r ^ k.natAbs) (θ : ℝ) :
    ∑' k : ℤ, c k * Complex.exp ((k : ℂ) * ((θ : ℂ) * I)) =
      c 0 + gPlus c (Complex.exp ((θ : ℂ) * I)) +
        gMinus c (Complex.exp (((-θ : ℝ) : ℂ) * I)) := by
  have hs : Summable fun k : ℤ => c k * Complex.exp ((k : ℂ) * ((θ : ℂ) * I)) :=
    Summable.of_norm_bounded (GeomLog.summable hr0 hr1 hc) fun k => by
      rw [norm_mul, norm_exp_int_mul, mul_one]
  have hinj : Function.Injective fun n : ℕ => -((n : ℤ) + 1) := by
    intro a b h
    simpa only [neg_inj, add_left_inj, Nat.cast_inj] using h
  have hs1 : Summable fun n : ℕ => c n * Complex.exp (((n : ℤ) : ℂ) * ((θ : ℂ) * I)) :=
    hs.comp_injective Nat.cast_injective
  have hs2 : Summable fun n : ℕ =>
      c (-((n : ℤ) + 1)) * Complex.exp (((-((n : ℤ) + 1) : ℤ) : ℂ) * ((θ : ℂ) * I)) :=
    hs.comp_injective hinj
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := fun k : ℤ => c k * Complex.exp ((k : ℂ) * ((θ : ℂ) * I))) hs1 hs2
  have hzero := hs1.tsum_eq_zero_add
  rw [hsplit, hzero]
  have e0 : c ((0 : ℕ) : ℤ) * Complex.exp ((((0 : ℕ) : ℤ) : ℂ) * ((θ : ℂ) * I)) = c 0 := by
    simp
  have e1 : ∑' b : ℕ, c ((b + 1 : ℕ) : ℤ) *
      Complex.exp ((((b + 1 : ℕ) : ℤ) : ℂ) * ((θ : ℂ) * I)) =
      gPlus c (Complex.exp ((θ : ℂ) * I)) := by
    unfold gPlus
    refine tsum_congr fun k => ?_
    rw [← Complex.exp_nat_mul]
    congr 2
  have e2 : ∑' n : ℕ, c (-((n : ℤ) + 1)) *
      Complex.exp (((-((n : ℤ) + 1) : ℤ) : ℂ) * ((θ : ℂ) * I)) =
      gMinus c (Complex.exp (((-θ : ℝ) : ℂ) * I)) := by
    unfold gMinus
    refine tsum_congr fun k => ?_
    rw [← Complex.exp_nat_mul]
    congr 2
    push_cast; ring
  rw [e0, e1, e2]


/-- **Wiener–Hopf data of a geometric log-symbol.** -/
theorem whData_of_geomLog {c : ℤ → ℂ} (hc : GeomLog c) :
    ∃ C ρ : ℝ, WHData (whU c) (whUb c) (whV c) (whVb c) C ρ ∧
      (∀ θ : ℝ, HasSum (fun n : ℤ => whU c n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
        (Complex.exp (gPlus c (Complex.exp ((θ : ℂ) * I))))) ∧
      (∀ θ : ℝ, HasSum (fun n : ℤ => whV c n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
        (Complex.exp (gMinus c (Complex.exp ((θ : ℂ) * I))))) := by
  obtain ⟨B, r, hr0, hr1, hcb⟩ := hc
  have hR := one_lt_radius hr0 hr1
  have hgP := differentiableOn_gPlus hr0 hr1 hcb
  have hgM := differentiableOn_gMinus hr0 hr1 hcb
  obtain ⟨C1, ρ1, h1p, h1l, g1, z1, s1⟩ := factor_spec hR hgP
  obtain ⟨C2, ρ2, h2p, h2l, g2, z2, s2⟩ := factor_spec hR hgP.neg
  obtain ⟨C3, ρ3, h3p, h3l, g3, z3, s3⟩ := factor_spec hR hgM
  obtain ⟨C4, ρ4, h4p, h4l, g4, z4, s4⟩ := factor_spec hR hgM.neg
  set C := max (max C1 C2) (max C3 C4)
  set ρ := max (max ρ1 ρ2) (max ρ3 ρ4)
  have hρ1 : ρ1 ≤ ρ := le_max_of_le_left (le_max_left _ _)
  have hρ2 : ρ2 ≤ ρ := le_max_of_le_left (le_max_right _ _)
  have hρ3 : ρ3 ≤ ρ := le_max_of_le_right (le_max_left _ _)
  have hρ4 : ρ4 ≤ ρ := le_max_of_le_right (le_max_right _ _)
  have hC1 : C1 ≤ C := le_max_of_le_left (le_max_left _ _)
  have hC2 : C2 ≤ C := le_max_of_le_left (le_max_right _ _)
  have hC3 : C3 ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC4 : C4 ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, ρ, ⟨h1p.trans_le hρ1, max_lt (max_lt h1l h2l) (max_lt h3l h4l),
    g1.mono h1p hC1 hρ1, g2.mono h2p hC2 hρ2, g3.mono h3p hC3 hρ3, g4.mono h4p hC4 hρ4,
    ?_, ?_, ?_, ?_⟩, s1, s3⟩
  · change circleCoeff (fun z => Complex.exp (gPlus c z)) 0 = 1
    rw [z1, gPlus_zero, Complex.exp_zero]
  · change circleCoeff (fun z => Complex.exp (gMinus c z)) 0 = 1
    rw [z3, gMinus_zero, Complex.exp_zero]
  · exact convInv_of_mul_eq_one (F := fun z => Complex.exp (gPlus c z))
      (G := fun z => Complex.exp (-gPlus c z))
      (g1.summable_norm h1p h1l) (g2.summable_norm h2p h2l) s1 s2 fun z => by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · exact convInv_of_mul_eq_one (F := fun z => Complex.exp (-gMinus c z))
      (G := fun z => Complex.exp (gMinus c z))
      (g4.summable_norm h4p h4l) (g3.summable_norm h3p h3l) s4 s3 fun z => by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

lemma circleFourierCoeff_const_mul (K : ℂ) (f : ℝ → ℂ) (d : ℤ) :
    circleFourierCoeff (fun θ => K * f θ) d = K * circleFourierCoeff f d := by
  unfold circleFourierCoeff
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- `expSymbol c θ = e^{c₀} a₊(e^{iθ}) a₋(e^{-iθ})`. -/
lemma expSymbol_eq_factor {c : ℤ → ℂ} {B r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hc : ∀ k : ℤ, ‖c k‖ ≤ B * r ^ k.natAbs) :
    expSymbol c = fun θ : ℝ => Complex.exp (c 0) *
      (Complex.exp (gPlus c (Complex.exp ((θ : ℂ) * I))) *
        Complex.exp (gMinus c (Complex.exp (((-θ : ℝ) : ℂ) * I)))) := by
  funext θ
  rw [expSymbol, tsum_logSymbol_split hr0 hr1 hc, Complex.exp_add, Complex.exp_add, mul_assoc]

/-- **Toeplitz entries of the symbol** in Wiener–Hopf form. -/
theorem circleFourierCoeff_expSymbol {c : ℤ → ℂ} (hc : GeomLog c) {C ρ : ℝ}
    (H : WHData (whU c) (whUb c) (whV c) (whVb c) C ρ)
    (hu : ∀ θ : ℝ, HasSum (fun n : ℤ => whU c n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
        (Complex.exp (gPlus c (Complex.exp ((θ : ℂ) * I)))))
    (hv : ∀ θ : ℝ, HasSum (fun n : ℤ => whV c n * Complex.exp ((n : ℂ) * ((θ : ℂ) * I)))
        (Complex.exp (gMinus c (Complex.exp ((θ : ℂ) * I))))) (i j : ℕ) :
    circleFourierCoeff (expSymbol c) ((i : ℤ) - j) =
      Complex.exp (c 0) * ∑' m : ℕ, whV c ((m : ℤ) - i) * whU c ((m : ℤ) - j) := by
  obtain ⟨B, r, hr0, hr1, hcb⟩ := hc
  rw [expSymbol_eq_factor hr0 hr1 hcb, circleFourierCoeff_const_mul]
  congr 1
  have hG : ∀ θ : ℝ, HasSum (fun m : ℤ => whV c m *
      Complex.exp ((((-1) * m : ℤ) : ℂ) * ((θ : ℂ) * I)))
      (Complex.exp (gMinus c (Complex.exp (((-θ : ℝ) : ℂ) * I)))) := fun θ =>
    (hv (-θ)).congr_fun fun m => by congr 2; push_cast; ring
  rw [circleFourierCoeff_mul (H.gu.summable_norm H.ρ_pos H.ρ_lt)
    (H.gv.summable_norm H.ρ_pos H.ρ_lt) (s := -1) (by norm_num) hu hG]
  -- reindex `n = m - j`
  rw [← (Equiv.subRight (j : ℤ)).tsum_eq]
  simp only [Equiv.subRight_apply]
  have e : ∀ m : ℤ, whU c (m - j) * whV c (-1 * ((i : ℤ) - j - (m - j))) =
      whV c (m - i) * whU c (m - j) := fun m => by
    rw [mul_comm]; congr 2; ring
  simp_rw [e]
  have hs1 : Summable fun m : ℕ => whV c ((m : ℤ) - i) * whU c ((m : ℤ) - j) := by
    simpa [sub_eq_add_neg] using summable_shift_mul H.ρ_pos H.ρ_lt H.gv H.gu (-(i : ℤ)) (-(j : ℤ))
  have hz : ∀ n : ℕ, whV c (-((n : ℤ) + 1) - i) * whU c (-((n : ℤ) + 1) - j) = 0 := fun n => by
    rw [H.gu.zero_of_neg _ (by omega), mul_zero]
  have hs2 : Summable fun n : ℕ => whV c (-((n : ℤ) + 1) - i) * whU c (-((n : ℤ) + 1) - j) := by
    simp_rw [hz]; exact summable_zero
  rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ => whV c (m - i) * whU c (m - j)) hs1 hs2]
  simp_rw [hz, tsum_zero, add_zero]

/-- **Exact finite form of the strong Szegő theorem**:
`D_N(e^{∑ c_k e^{ikθ}}) = e^{N c₀} det (I + K_N)` with `K = szegoK c` fixed. -/
theorem toeplitzDet_expSymbol_eq {c : ℤ → ℂ} (hc : GeomLog c) (N : ℕ) :
    toeplitzDet (expSymbol c) N = Complex.exp (N * c 0) * cornerDet (szegoK c) N := by
  obtain ⟨C, ρ, H, hu, hv⟩ := whData_of_geomLog hc
  have hentry : (Matrix.of fun i j : Fin N => circleFourierCoeff (expSymbol c)
      ((i : ℤ) - (j : ℤ))) = Complex.exp (c 0) • Matrix.of fun i j : Fin N =>
        ∑' m : ℕ, whV c ((m : ℤ) - i) * whU c ((m : ℤ) - j) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact circleFourierCoeff_expSymbol hc H hu hv i j
  rw [toeplitzDet, hentry, Matrix.det_smul, Fintype.card_fin, det_toeplitz_eq_cornerDet H N,
    ← Complex.exp_nat_mul]
  rfl

/-- `∑ |K_{ij}| < ∞` for `K = szegoK c`. -/
theorem summable_norm_szegoK {c : ℤ → ℂ} (hc : GeomLog c) :
    Summable fun p : ℕ × ℕ => ‖szegoK c p.1 p.2‖ := by
  obtain ⟨C, ρ, H, -, -⟩ := whData_of_geomLog hc
  exact summable_norm_whK H


/-! ## F. The limit, the remaining identity, and the bridge -/

/-- **The normalized Toeplitz determinants converge** for every geometric log-symbol:
`D_N(e^{∑ c_k e^{ikθ}}) / e^{N c₀} → det (I + K)`. No hypothesis. -/
theorem exists_tendsto_toeplitzDet_div {c : ℤ → ℂ} (hc : GeomLog c) :
    ∃ L, Tendsto (fun N : ℕ => toeplitzDet (expSymbol c) N / Complex.exp (N * c 0)) atTop
      (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_cornerDet (szegoK c) (summable_norm_szegoK hc)
  refine ⟨L, hL.congr fun N => ?_⟩
  rw [toeplitzDet_expSymbol_eq hc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- The Szegő constant `E(c) = exp (∑_{k ≥ 1} k c_k c_{-k})`. -/
noncomputable def szegoConstant (c : ℤ → ℂ) : ℂ :=
  Complex.exp (∑' k : ℕ, ((k : ℂ) + 1) * c (k + 1) * c (-((k : ℤ) + 1)))

/-- **Fredholm form of the Szegő constant** (named `Prop`, not proved here): for a geometric
log-symbol, `det (I + K_N) → E(c)` for the fixed matrix `K = szegoK c`. This is Widom's identity
`det T(a) T(a⁻¹) = E(a)` in Hankel form (Widom 1976; Böttcher–Silbermann 2006, §10.4). It is
implied by `StrongSzegoTheorem` (`fredholmSzegoIdentity_of_strongSzego`). -/
def FredholmSzegoIdentity : Prop :=
  ∀ c : ℤ → ℂ, GeomLog c → Tendsto (cornerDet (szegoK c)) atTop (𝓝 (szegoConstant c))

/-- **Strong Szegő theorem for geometric symbols**, from `FredholmSzegoIdentity`. -/
theorem strongSzego_of_geomLog (hF : FredholmSzegoIdentity) {c : ℤ → ℂ} (hc : GeomLog c) :
    Tendsto (fun N : ℕ => toeplitzDet (expSymbol c) N / Complex.exp (N * c 0)) atTop
      (𝓝 (szegoConstant c)) := by
  refine (hF c hc).congr fun N => ?_
  rw [toeplitzDet_expSymbol_eq hc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Geometric log-symbols lie in the Krein algebra. -/
lemma krein_of_geomLog {c : ℤ → ℂ} (hc : GeomLog c) :
    Summable (fun k => ‖c k‖) ∧ Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖ ^ 2) := by
  obtain ⟨B, r, hr0, hr1, hcb⟩ := hc
  refine ⟨GeomLog.summable hr0 hr1 hcb, ?_⟩
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hcb 0); simpa using this
  have hn : Summable fun n : ℕ => (n : ℝ) * (r ^ 2) ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r ^ 2)
      (by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith)
  have hz : Summable fun k : ℤ => (k.natAbs : ℝ) * (r ^ 2) ^ k.natAbs :=
    Summable.of_nat_of_neg (by simpa using hn) (by simpa using hn)
  refine (hz.mul_left (B ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  have h1 : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  calc (k.natAbs : ℝ) * ‖c k‖ ^ 2 ≤ (k.natAbs : ℝ) * (B * r ^ k.natAbs) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcb k) 2) (by positivity)
    _ = B ^ 2 * ((k.natAbs : ℝ) * (r ^ 2) ^ k.natAbs) := by ring

/-- `StrongSzegoTheorem` (PR #36's named `Prop`) implies `FredholmSzegoIdentity`, so the latter
is the weaker assumption. -/
theorem fredholmSzegoIdentity_of_strongSzego (hS : StrongSzegoTheorem) :
    FredholmSzegoIdentity := by
  intro c hc
  have h := hS c (krein_of_geomLog hc).1 (krein_of_geomLog hc).2
  refine h.congr fun N => ?_
  rw [toeplitzDet_expSymbol_eq hc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- McCoy–Wu's log-coefficients are geometric above `β_c`. -/
lemma geomLog_yangLogCoeff {β : ℝ} (hβ : ons_betaC < β) : GeomLog (yangLogCoeff β) := by
  have P := yangParams_of_lt hβ
  refine ⟨2, max (yangA1 β) (yangA2 β), lt_max_of_lt_left P.a1_pos,
    max_lt P.a1_lt P.a2_lt, fun k => (norm_yangLogCoeff_le hβ k).trans ?_⟩
  have h1 := pow_le_pow_left₀ P.a1_pos.le (le_max_left (yangA1 β) (yangA2 β)) k.natAbs
  have h2 := pow_le_pow_left₀ P.a2_pos.le (le_max_right (yangA1 β) (yangA2 β)) k.natAbs
  linarith

/-- Under `FredholmSzegoIdentity`, `D_N(φ_β) → yangMagnetization β ^ 2` (replaces PR #36's
`StrongSzegoTheorem` hypothesis by the weaker named `Prop`). -/
theorem tendsto_toeplitzDet_yangSymbol_of_fredholm {β : ℝ} (hβ : ons_betaC < β)
    (hF : FredholmSzegoIdentity) :
    Tendsto (fun N : ℕ => toeplitzDet (yangSymbol β) N) atTop
      (𝓝 ((yangMagnetization β ^ 2 : ℝ) : ℂ)) := by
  have h := strongSzego_of_geomLog hF (geomLog_yangLogCoeff hβ)
  rw [szegoConstant, yangSzegoConstant_eq hβ] at h
  simpa [yangLogCoeff_zero, yangSymbol_eq_expSymbol hβ] using h

/-- **The bridge** with `FredholmSzegoIdentity` in place of `StrongSzegoTheorem`. -/
theorem ising2D_magnetization_eq_yang_of_fredholm {β : ℝ} (hβ : ons_betaC < β)
    (hF : FredholmSzegoIdentity) (hT : McCoyWuToeplitzIdentity β)
    (hC : PlusStateRowClustering β) :
    Ising.magnetization 2 β = yangMagnetization β := by
  have hD := tendsto_toeplitzDet_yangSymbol_of_fredholm hβ hF
  have hG : Tendsto (fun N : ℕ => ((plusRowTwoPoint β N : ℝ) : ℂ)) atTop
      (𝓝 ((yangMagnetization β ^ 2 : ℝ) : ℂ)) := hD.congr fun N => (hT N).symm
  have hG' : Tendsto (fun N : ℕ => plusRowTwoPoint β N) atTop
      (𝓝 (yangMagnetization β ^ 2)) := by
    have := (Complex.continuous_re.tendsto _).comp hG
    simpa only [Function.comp_def, Complex.ofReal_re] using this
  have hsq : Ising.magnetization 2 β ^ 2 = yangMagnetization β ^ 2 :=
    tendsto_nhds_unique hC hG'
  have hc : 0 < ons_betaC := by
    unfold ons_betaC
    have : 1 < 1 + Real.sqrt 2 := by
      have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2); linarith
    have := Real.log_pos this
    linarith
  have hm := IsingFK.magnetization_nonneg 2 (by linarith : (0 : ℝ) ≤ β)
  exact (pow_left_inj₀ hm (yangMagnetization_nonneg β) two_ne_zero).mp hsq

/-- PR #36's hypotheses with `StrongSzegoTheorem` weakened to `FredholmSzegoIdentity`. -/
def YangLatticeHypothesesF : Prop :=
  FredholmSzegoIdentity ∧
    ∀ β, ons_betaC < β → McCoyWuToeplitzIdentity β ∧ PlusStateRowClustering β

lemma yangLatticeHypothesesF_of (H : YangLatticeHypotheses) : YangLatticeHypothesesF :=
  ⟨fredholmSzegoIdentity_of_strongSzego H.1, H.2⟩

lemma ising2D_magnetization_eventuallyEq_yang_of_fredholm (H : YangLatticeHypothesesF) :
    Ising.magnetization 2 =ᶠ[𝓝[>] ons_betaC] yangMagnetization :=
  eventuallyEq_nhdsWithin_of_eqOn fun _ hβ =>
    ising2D_magnetization_eq_yang_of_fredholm hβ H.1 (H.2 _ hβ).1 (H.2 _ hβ).2

/-- Lattice `β = 1/8` with amplitude `2^{7/16}`, under `YangLatticeHypothesesF`. -/
theorem ising2D_magnetization_div_rpow_tendsto_of_fredholm (H : YangLatticeHypothesesF) :
    Tendsto (fun β => Ising.magnetization 2 β / (β - ons_betaC) ^ (1 / 8 : ℝ))
      (𝓝[>] ons_betaC) (𝓝 yangAmplitude) := by
  refine yangMagnetization_div_rpow_tendsto.congr' ?_
  filter_upwards [ising2D_magnetization_eventuallyEq_yang_of_fredholm H] with β hβ
  rw [hβ]

/-- Lattice `β = 1/8`, log form, under `YangLatticeHypothesesF`. -/
theorem ising2D_magnetization_log_div_log_tendsto_of_fredholm (H : YangLatticeHypothesesF) :
    Tendsto (fun β => Real.log (Ising.magnetization 2 β) / Real.log (β - ons_betaC))
      (𝓝[>] ons_betaC) (𝓝 (1 / 8)) := by
  refine yangMagnetization_log_div_log_tendsto.congr' ?_
  filter_upwards [ising2D_magnetization_eventuallyEq_yang_of_fredholm H] with β hβ
  rw [hβ]

end StatMech.Onsager.Szego
