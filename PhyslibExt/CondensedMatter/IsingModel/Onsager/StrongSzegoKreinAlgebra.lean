/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge

/-!

# The strong Szegő theorem via Wiener–Hopf factorization (PARTIAL)

STATUS: PARTIAL. Not yet done: Wiener algebra layer (C), finite identity (E), limit (F).

## i. Plan

For a symbol `a = exp (∑ c_k e^{ikθ})` write `a = G · a₋ · a₊` with `G = e^{c₀}`,
`a₊ = exp (∑_{k ≥ 1} c_k e^{ikθ})` and `a₋ = exp (∑_{k ≥ 1} c_{-k} e^{-ikθ})`.
The finite Toeplitz matrix splits as `T_N(a) = G (U L + X)` with `U = T_N(a₋)` upper and
`L = T_N(a₊)` lower unitriangular, so `D_N(a) = G^N det (I + U⁻¹ X L⁻¹)`, and after reversing
the indices `U⁻¹ X L⁻¹` is the `N × N` corner of one fixed infinite matrix `K` built from Hankel
matrices of `a₊`, `a₋` and their inverses. The finite determinants `det (I + K_N)` converge
because `K` is absolutely summable.

## ii. Table of contents

- D. Determinants of `I + A`: a Lipschitz bound and convergence of truncations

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
      have : ∀ i j : Fin M, ‖corner K M i j‖ + ‖padCorner K N M i j‖ ≤ 2 * f ((i : ℕ), (j : ℕ)) := by
        intro i j
        simp only [corner, padCorner, Matrix.of_apply, hf]
        split_ifs <;> simp [two_mul]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j).trans ?_
      rw [hfin M (fun i j => 2 * f (i, j)), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hK.sum_le_tsum _ (fun p _ => hf0 p)) (by norm_num)
    exact mul_le_mul hA (Real.exp_le_exp.mpr hB) (Real.exp_pos _).le (hT0 N)
  refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (T N * Real.exp (2 * S))) (fun n m N hn hm => ?_) ?_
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
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by have := i.2; simp [Fin.val_rev]; omega))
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
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by have := j.2; simp [Fin.val_rev]; omega))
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
      split_ifs <;> simp; positivity))
  rw [hsl.tsum_prod' (fun n => (Summable.of_norm (((hab.prod_factor n)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun m => by split_ifs <;> simp; positivity))))]
  refine tsum_congr fun n => ?_
  have hiff : ∀ m : ℤ, (n + s * m = d) ↔ m = s * (d - n) := by
    intro m; constructor
    · intro h; rw [← h]; linear_combination (-m) * hs
    · intro h; rw [h]; linear_combination (d - n) * hs
  simp_rw [hiff]
  exact tsum_ite_eq _ _


end StatMech.Onsager.Szego
