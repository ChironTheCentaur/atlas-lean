/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.KadisonSinger
public import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureStateReduction

/-!
# Kadison–Singer: unique extension of pure states

This file closes the Kadison–Singer problem in its original form: every pure state on the
diagonal operators (the atomic masa `ℓ^∞`) of `B(ℓ²(ℕ))` extends to a unique state on `B(ℓ²(ℕ))`
(`pureStateUniqueExtension_holds`). It combines the finite Anderson paving theorem
`kadison_singer_paving` (Marcus–Spielman–Srivastava) with the pure-state lemmas of
`PureStateReduction`.

* `trunc`, `toEuc`, `ofEuc`, `finMatrix`: the truncation `Π_n` to the first `n` coordinates and
  the `n × n` block of an operator; `norm_finMatrix_le` (`‖M_n X‖ ≤ ‖X‖`),
  `norm_trunc_mul_trunc_le` (`‖Π_n X Π_n‖ ≤ ‖M_n X‖`) and `norm_le_of_forall_trunc`
  (`‖Π_n X Π_n‖ ≤ ε` for all `n` gives `‖X‖ ≤ ε`).
* `paving_ell2`: Anderson paving on `ℓ²(ℕ)`, from finite paving by compactness of the colourings
  `ℕ → Fin r` (Tychonoff). The truncated compression `Π_n P_j H P_j Π_n` depends only on the
  colours below `n`, so the good colourings at level `n` form a closed set, and these sets
  decrease in `n`.
* `IsPureDiagonalState.map_eq_comp_diagExpect`: a state extension `ψ` of a pure diagonal state
  `φ` is `φ ∘ E`. For self-adjoint zero-diagonal `H`, pave `H`; exactly one colour class has
  `φ (P_j) = 1`, so `ψ H = ψ (P_j H P_j)` and `‖ψ H‖ ≤ ‖P_j H P_j‖ ≤ ε`.

Source: R. V. Kadison and I. M. Singer, Extensions of pure states, Amer. J. Math. 81 (1959),
383–400; J. Anderson, Extensions, restrictions, and representations of states on C*-algebras,
Trans. Amer. Math. Soc. 249 (1979), 303–329; A. W. Marcus, D. A. Spielman and N. Srivastava,
Interlacing families II: Mixed characteristic polynomials and the Kadison–Singer problem,
Ann. of Math. (2) 182 (2015), 327–350.
-/

@[expose] public section

open scoped ComplexOrder ENNReal Matrix.Norms.L2Operator
open Filter Topology
open scoped Matrix

namespace MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState

/-! ### Diagonal projections -/

theorem norm_diagOp_le (a : lp (fun _ : ℕ => ℂ) ∞) : ‖diagOp a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

theorem norm_diagProj_le (S : Set ℕ) : ‖diagProj S‖ ≤ 1 := by
  refine (norm_diagOp_le _).trans (lp.norm_le_of_forall_le zero_le_one fun i => ?_)
  by_cases h : i ∈ S <;> simp [toLinfty, Set.indicator, h]

theorem diagProj_mul (S T : Set ℕ) : diagProj S * diagProj T = diagProj (S ∩ T) :=
  ext_basisVec fun j => by
    change diagProj S (diagProj T _) = _
    rw [diagProj_basisVec, map_smul, diagProj_basisVec, diagProj_basisVec, smul_smul]
    by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [Set.indicator, hS, hT]

theorem diagProj_apply_apply (S : Set ℕ) (x : Ell2) (i : ℕ) :
    diagProj S x i = (S.indicator 1 i : ℂ) * x i := rfl

theorem diagProj_congr {S T : Set ℕ} (h : S = T) : diagProj S = diagProj T := by rw [h]

/-! ### Truncation to the first `n` coordinates -/

/-- The truncation `Π_n = P_{[0,n)}`. -/
noncomputable def trunc (n : ℕ) : Op := diagProj (Set.Iio n)

theorem trunc_apply (n : ℕ) (x : Ell2) :
    trunc n x = ∑ k ∈ Finset.range n, lp.single 2 k (x k) := by
  ext i
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single]
  rw [Finset.sum_pi_single]
  change (Set.Iio n).indicator 1 i * x i = _
  by_cases h : i < n <;> simp [Set.indicator, h]

theorem tendsto_trunc (x : Ell2) : Tendsto (fun n => trunc n x) atTop (𝓝 x) := by
  simp only [trunc_apply]
  exact (lp.hasSum_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) x).tendsto_sum_nat

theorem norm_trunc_le (n : ℕ) : ‖trunc n‖ ≤ 1 := norm_diagProj_le _

theorem trunc_mul_trunc {m n : ℕ} (h : m ≤ n) : trunc m * trunc n = trunc m := by
  rw [trunc, trunc, diagProj_mul]
  congr 1
  ext i
  simp only [Set.mem_inter_iff, Set.mem_Iio]
  omega

theorem trunc_mul_trunc' {m n : ℕ} (h : m ≤ n) : trunc n * trunc m = trunc m := by
  rw [trunc, trunc, diagProj_mul]
  congr 1
  ext i
  simp only [Set.mem_inter_iff, Set.mem_Iio]
  omega

/-! ### Euclidean coordinates -/

/-- The first `n` coordinates of `x ∈ ℓ²`, as a vector of `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def toEuc (n : ℕ) (x : Ell2) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => x i

/-- The vector of `ℓ²` with first `n` coordinates `v` and zeros after. -/
noncomputable def ofEuc (n : ℕ) (v : EuclideanSpace ℂ (Fin n)) : Ell2 :=
  ∑ i : Fin n, v i • basisVec i

@[simp] theorem toEuc_apply (n : ℕ) (x : Ell2) (i : Fin n) : toEuc n x i = x i := rfl

theorem ofEuc_eq_sum_range (n : ℕ) (v : EuclideanSpace ℂ (Fin n)) :
    ofEuc n v = ∑ k ∈ Finset.range n,
      lp.single 2 k (if h : k < n then v ⟨k, h⟩ else 0) := by
  rw [ofEuc, Finset.sum_range (fun k => lp.single 2 k (if h : k < n then v ⟨k, h⟩ else 0))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left_of_eq_true (eq_true i.isLt), single_eq_smul_basisVec]

theorem norm_ofEuc (n : ℕ) (v : EuclideanSpace ℂ (Fin n)) : ‖ofEuc n v‖ = ‖v‖ := by
  have h := lp.norm_sum_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num)
    (fun k => if h : k < n then v ⟨k, h⟩ else 0) (Finset.range n)
  rw [← ofEuc_eq_sum_range] at h
  have h2 : ‖v‖ ^ (2 : ℝ) = ∑ k ∈ Finset.range n,
      ‖(if h : k < n then v ⟨k, h⟩ else 0 : ℂ)‖ ^ (2 : ℝ) := by
    rw [Real.rpow_two, EuclideanSpace.norm_sq_eq,
      Finset.sum_range (fun k => ‖(if h : k < n then v ⟨k, h⟩ else 0 : ℂ)‖ ^ (2 : ℝ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left_of_eq_true (eq_true i.isLt), Real.rpow_two]
  simp only [ENNReal.toReal_ofNat] at h
  rw [← h2, Real.rpow_two, Real.rpow_two] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem norm_toEuc_le (n : ℕ) (x : Ell2) : ‖toEuc n x‖ ≤ ‖x‖ := by
  have h := lp.sum_rpow_le_norm_rpow (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) x
    (Finset.range n)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have h2 : ‖toEuc n x‖ ^ 2 = ∑ k ∈ Finset.range n, ‖x k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_range (fun k => ‖x k‖ ^ 2)]
    rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h2 ▸ h)

theorem ofEuc_toEuc (n : ℕ) (x : Ell2) : ofEuc n (toEuc n x) = trunc n x := by
  rw [ofEuc_eq_sum_range, trunc_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_range.mp hk))]
  rfl

theorem ofEuc_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) : ofEuc n v i = v i := by
  rw [ofEuc, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, basisVec_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    have : (i : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
    simp [this]
  · simp

/-! ### The `n × n` matrix of an operator -/

/-- The top-left `n × n` block of the matrix of `X` in the standard basis:
`M i j = ⟪e_i, X e_j⟫`. -/
noncomputable def finMatrix (n : ℕ) (X : Op) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => X (basisVec j) i

theorem toEuc_apply_ofEuc (n : ℕ) (X : Op) (v : EuclideanSpace ℂ (Fin n)) :
    toEuc n (X (ofEuc n v)) = WithLp.toLp 2 (finMatrix n X *ᵥ WithLp.ofLp v) := by
  ext i
  simp only [toEuc_apply, ofEuc, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    finMatrix]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem norm_finMatrix_le (n : ℕ) (X : Op) : ‖finMatrix n X‖ ≤ ‖X‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (finMatrix n X)) v =
      toEuc n (X (ofEuc n v)) := by
    rw [toEuc_apply_ofEuc]
    rfl
  rw [this]
  calc ‖toEuc n (X (ofEuc n v))‖ ≤ ‖X (ofEuc n v)‖ := norm_toEuc_le _ _
    _ ≤ ‖X‖ * ‖ofEuc n v‖ := X.le_opNorm _
    _ = ‖X‖ * ‖v‖ := by rw [norm_ofEuc]

theorem norm_trunc_mul_trunc_apply_le (n : ℕ) (X : Op) (y : Ell2) :
    ‖(trunc n * X * trunc n) y‖ ≤ ‖finMatrix n X‖ * ‖y‖ := by
  have e : (trunc n * X * trunc n) y = ofEuc n (toEuc n (X (ofEuc n (toEuc n y)))) := by
    rw [ofEuc_toEuc, ofEuc_toEuc]
    rfl
  rw [e, norm_ofEuc, toEuc_apply_ofEuc]
  calc _ ≤ ‖finMatrix n X‖ * ‖toEuc n y‖ := Matrix.l2_opNorm_mulVec _ _
    _ ≤ ‖finMatrix n X‖ * ‖y‖ :=
      mul_le_mul_of_nonneg_left (norm_toEuc_le _ _) (norm_nonneg _)

theorem norm_trunc_mul_trunc_le (n : ℕ) (X : Op) :
    ‖trunc n * X * trunc n‖ ≤ ‖finMatrix n X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_trunc_mul_trunc_apply_le n X)

/-- **From truncations to `ℓ²`.** If every truncation `Π_n X Π_n` has norm at most `ε`, then
`‖X‖ ≤ ε`. -/
theorem norm_le_of_forall_trunc {X : Op} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ n, ‖trunc n * X * trunc n‖ ≤ ε) : ‖X‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun y => ?_
  have hsplit : ∀ n, (trunc n * X * trunc n) y =
      trunc n (X (trunc n y - y)) + trunc n (X y) := fun n => by
    change trunc n (X (trunc n y)) = _
    rw [map_sub, map_sub, sub_add_cancel]
  have h0 : Tendsto (fun n => trunc n (X (trunc n y - y))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖X‖ * ‖trunc n y - y‖) (fun n => ?_) ?_
    · calc ‖trunc n (X (trunc n y - y))‖ ≤ ‖trunc n‖ * ‖X (trunc n y - y)‖ :=
            (trunc n).le_opNorm _
        _ ≤ 1 * (‖X‖ * ‖trunc n y - y‖) :=
            mul_le_mul (norm_trunc_le n) (X.le_opNorm _) (norm_nonneg _) zero_le_one
        _ = ‖X‖ * ‖trunc n y - y‖ := one_mul _
    · have := ((tendsto_trunc y).sub_const y).norm
      simpa using this.const_mul ‖X‖
  have hlim : Tendsto (fun n => (trunc n * X * trunc n) y) atTop (𝓝 (X y)) := by
    simp only [hsplit]
    simpa using h0.add (tendsto_trunc (X y))
  refine le_of_tendsto hlim.norm (Eventually.of_forall fun n => ?_)
  calc ‖(trunc n * X * trunc n) y‖ ≤ ‖trunc n * X * trunc n‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)

/-! ### The matrix of a compression, and of a self-adjoint zero-diagonal operator -/

open MathlibExt.Analysis.CStarAlgebra.KadisonSingerWanted in
/-- The `n × n` block of `P_S X P_S`, for `S` the colour class `col⁻¹ {j}`, is the paving
compression of the `n × n` block of `X`. -/
theorem finMatrix_diagProj_mul {r : ℕ} (n : ℕ) (col : ℕ → Fin r) (j : Fin r) (X : Op) :
    finMatrix n (diagProj (col ⁻¹' {j}) * X * diagProj (col ⁻¹' {j})) =
      pavingProj n r (fun i => col i) j * finMatrix n X * pavingProj n r (fun i => col i) j := by
  ext i k
  rw [pavingProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change diagProj _ (X (diagProj _ (basisVec k))) i = _
  rw [diagProj_basisVec, map_smul, diagProj_apply_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  simp only [finMatrix]
  by_cases hi : col i = j <;> by_cases hk : col k = j <;>
    simp [Set.indicator, hi, hk, mul_comm]

theorem finMatrix_isHermitian (n : ℕ) {H : Op} (hH : IsSelfAdjoint H) :
    (finMatrix n H).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  simp only [finMatrix]
  rw [← inner_basisVec_left, ← inner_basisVec_left]
  have hadj : ContinuousLinearMap.adjoint H = H := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hH.star_eq
  rw [← ContinuousLinearMap.adjoint_inner_left H (basisVec i) (basisVec j), hadj]
  exact inner_conj_symm _ _

theorem finMatrix_diag (n : ℕ) (X : Op) (i : Fin n) : finMatrix n X i i = diagEntry X i := rfl

/-! ### Infinite paving -/

open MathlibExt.Analysis.CStarAlgebra.KadisonSingerWanted in
/-- **Anderson paving on `ℓ²(ℕ)`.** For every `ε > 0` there is `r > 0` such that every
self-adjoint operator `H` on `ℓ²(ℕ)` with zero diagonal and `‖H‖ ≤ 1` is paved by `r` diagonal
projections: there is a colouring `col : ℕ → Fin r` with `‖P_j H P_j‖ ≤ ε` for each colour class
`P_j = P_{col⁻¹ {j}}`. Obtained from the finite paving theorem `kadison_singer_paving` by
compactness of the colourings `ℕ → Fin r`. -/
theorem paving_ell2 (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ H : Op, IsSelfAdjoint H → (∀ i, diagEntry H i = 0) → ‖H‖ ≤ 1 →
      ∃ col : ℕ → Fin r, ∀ j,
        ‖diagProj (col ⁻¹' {j}) * H * diagProj (col ⁻¹' {j})‖ ≤ ε := by
  obtain ⟨r, hr, hpave⟩ := kadison_singer_paving ε hε
  refine ⟨r, hr, fun H hH hdiag hnorm => ?_⟩
  set Y : (ℕ → Fin r) → Fin r → Op := fun col j =>
    diagProj (col ⁻¹' {j}) * H * diagProj (col ⁻¹' {j}) with hY
  set K : ℕ → Set (ℕ → Fin r) := fun n =>
    {col | ∀ j, ‖trunc n * Y col j * trunc n‖ ≤ ε} with hK
  -- the truncated compression depends only on the colours below `n`
  have hsat : ∀ n (col col' : ℕ → Fin r), (∀ i : Fin n, col i = col' i) →
      ∀ j, trunc n * Y col j * trunc n = trunc n * Y col' j * trunc n := by
    intro n col col' hcc j
    have hset : Set.Iio n ∩ col ⁻¹' {j} = Set.Iio n ∩ col' ⁻¹' {j} := by
      ext i
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hi, h⟩; exact ⟨hi, (hcc ⟨i, hi⟩).symm.trans h⟩
      · rintro ⟨hi, h⟩; exact ⟨hi, (hcc ⟨i, hi⟩).trans h⟩
    have e : ∀ c : ℕ → Fin r, trunc n * Y c j * trunc n =
        diagProj (Set.Iio n ∩ c ⁻¹' {j}) * H * diagProj (c ⁻¹' {j} ∩ Set.Iio n) := by
      intro c
      simp only [hY, trunc]
      rw [← diagProj_mul, ← diagProj_mul]
      simp only [mul_assoc]
    rw [e, e, hset, Set.inter_comm (col ⁻¹' {j}), Set.inter_comm (col' ⁻¹' {j}), hset]
  have hne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨c, hc⟩ := hpave n (finMatrix n H) (finMatrix_isHermitian n hH)
      (fun i => (finMatrix_diag n H i).trans (hdiag i)) ((norm_finMatrix_le n H).trans hnorm)
    refine ⟨fun k => if h : k < n then c ⟨k, h⟩ else ⟨0, hr⟩, fun j => ?_⟩
    have hcol : (fun i : Fin n => (fun k => if h : k < n then c ⟨k, h⟩ else ⟨0, hr⟩) (i : ℕ)) =
        c := by
      funext i
      simp [i.isLt]
    refine (norm_trunc_mul_trunc_le n _).trans ?_
    simp only [hY]
    rw [finMatrix_diagProj_mul, hcol]
    exact hc j
  have hmono : ∀ n, K (n + 1) ⊆ K n := by
    intro n col hcol j
    have e : trunc n * Y col j * trunc n =
        trunc n * (trunc (n + 1) * Y col j * trunc (n + 1)) * trunc n := by
      have h1 := trunc_mul_trunc (Nat.le_succ n)
      have h2 := trunc_mul_trunc' (Nat.le_succ n)
      calc trunc n * Y col j * trunc n
          = (trunc n * trunc (n + 1)) * Y col j * (trunc (n + 1) * trunc n) := by rw [h1, h2]
        _ = _ := by simp only [mul_assoc]
    rw [e]
    calc ‖trunc n * (trunc (n + 1) * Y col j * trunc (n + 1)) * trunc n‖
        ≤ ‖trunc n‖ * ‖trunc (n + 1) * Y col j * trunc (n + 1)‖ * ‖trunc n‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ε * 1 := by
          gcongr
          · exact norm_trunc_le n
          · exact hcol j
          · exact norm_trunc_le n
      _ = ε := by ring
  have hclosed : ∀ n, IsClosed (K n) := by
    intro n
    let restr : (ℕ → Fin r) → (Fin n → Fin r) := fun col i => col i
    have hrestr : Continuous restr := continuous_pi fun i => continuous_apply _
    have : K n = restr ⁻¹' (restr '' K n) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro col ⟨col', hcol', hrr⟩ j
      have hcc : ∀ i : Fin n, col i = col' i := fun i => (congrFun hrr i).symm
      rw [hsat n col col' hcc j]
      exact hcol' j
    rw [this]
    exact (isClosed_discrete _).preimage hrestr
  obtain ⟨col, hcol⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    hmono hne (hclosed 0).isCompact hclosed
  rw [Set.mem_iInter] at hcol
  exact ⟨col, fun j => norm_le_of_forall_trunc hε.le fun n => hcol n j⟩

/-! ### Diagonal entries -/

theorem diagEntry_eq_inner (X : Op) (i : ℕ) :
    diagEntry X i = inner ℂ (basisVec i) (X (basisVec i)) := (inner_basisVec_left _ _).symm

theorem diagEntry_add (S T : Op) (i : ℕ) : diagEntry (S + T) i = diagEntry S i + diagEntry T i := by
  simp only [diagEntry_eq_inner, add_apply, inner_add_right]

theorem diagEntry_sub (S T : Op) (i : ℕ) : diagEntry (S - T) i = diagEntry S i - diagEntry T i := by
  simp only [diagEntry_eq_inner, sub_apply, inner_sub_right]

theorem diagEntry_smul (a : ℂ) (T : Op) (i : ℕ) : diagEntry (a • T) i = a * diagEntry T i := by
  simp only [diagEntry_eq_inner, smul_apply, inner_smul_right]

theorem diagEntry_star (T : Op) (i : ℕ) :
    diagEntry (star T) i = starRingEnd ℂ (diagEntry T i) := by
  rw [diagEntry_eq_inner, diagEntry_eq_inner, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

theorem diagEntry_diagExpect (T : Op) (i : ℕ) : diagEntry (diagExpect T) i = diagEntry T i := by
  rw [diagEntry, diagExpect_basisVec, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]
  simp

theorem diagEntry_sub_diagExpect (T : Op) (i : ℕ) : diagEntry (T - diagExpect T) i = 0 := by
  rw [diagEntry_sub, diagEntry_diagExpect, sub_self]

/-! ### Uniqueness -/

/-- A colouring partitions the identity into its colour-class projections. -/
theorem sum_diagProj_preimage {r : ℕ} (col : ℕ → Fin r) :
    ∑ j, diagProj (col ⁻¹' {j}) = 1 :=
  ext_basisVec fun k => by
    rw [sum_apply]
    simp only [diagProj_basisVec]
    rw [← Finset.sum_smul, Finset.sum_eq_single (col k)]
    · simp [Set.indicator]
    · intro b _ hb
      have : k ∉ col ⁻¹' {b} := fun h => hb h.symm
      simp [Set.indicator, this]
    · simp

/-- **The key estimate.** A state extension of a pure diagonal state vanishes on every
self-adjoint operator with zero diagonal and norm at most `1`. -/
theorem IsPureDiagonalState.map_eq_zero_of_norm_le_one {φ : Op → ℂ} (hφ : IsPureDiagonalState φ)
    {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ) (hext : ∀ T, IsDiagonal T → ψ T = φ T) {H : Op}
    (hH : IsSelfAdjoint H) (hdiag : ∀ i, diagEntry H i = 0) (hnorm : ‖H‖ ≤ 1) : ψ H = 0 := by
  have key : ∀ ε : ℝ, 0 < ε → ‖ψ H‖ ≤ ε := by
    intro ε hε
    obtain ⟨r, -, hpave⟩ := paving_ell2 ε hε
    obtain ⟨col, hcol⟩ := hpave H hH hdiag hnorm
    have hval : ∀ j, ψ (diagProj (col ⁻¹' {j})) = 0 ∨ ψ (diagProj (col ⁻¹' {j})) = 1 :=
      fun j => by
        rw [hext _ (isDiagonal_diagProj _)]
        exact hφ.diagProj_eq_zero_or_one _
    have hsum : ∑ j, ψ (diagProj (col ⁻¹' {j})) = 1 := by
      rw [← map_sum, sum_diagProj_preimage, hψ.1]
    obtain ⟨j, hj⟩ : ∃ j, ψ (diagProj (col ⁻¹' {j})) = 1 := by
      by_contra hno
      push Not at hno
      have h0 : ∀ j, ψ (diagProj (col ⁻¹' {j})) = 0 := fun j => (hval j).resolve_right (hno j)
      simp [h0] at hsum
    rw [state_extension_compress hψ hext (by rwa [← hext _ (isDiagonal_diagProj _)]) H]
    have hsa : IsSelfAdjoint (diagProj (col ⁻¹' {j}) * H * diagProj (col ⁻¹' {j})) := by
      have := hH.conjugate (diagProj (col ⁻¹' {j}))
      rwa [star_diagProj] at this
    exact (state_norm_le_of_isSelfAdjoint hψ hsa).trans (hcol j)
  by_contra hne
  have hpos : 0 < ‖ψ H‖ := norm_pos_iff.mpr hne
  have := key (‖ψ H‖ / 2) (half_pos hpos)
  linarith

/-- A state extension of a pure diagonal state vanishes on every self-adjoint operator with
zero diagonal. -/
theorem IsPureDiagonalState.map_eq_zero_of_isSelfAdjoint {φ : Op → ℂ}
    (hφ : IsPureDiagonalState φ) {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ)
    (hext : ∀ T, IsDiagonal T → ψ T = φ T) {H : Op} (hH : IsSelfAdjoint H)
    (hdiag : ∀ i, diagEntry H i = 0) : ψ H = 0 := by
  set c : ℝ := ‖H‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  set a : ℂ := ((c⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]; exact_mod_cast (inv_pos.mpr hc0).ne'
  have hsa : IsSelfAdjoint (a • H) := by
    rw [IsSelfAdjoint, star_smul, hH.star_eq, ha, Complex.star_def, Complex.conj_ofReal]
  have hdiag' : ∀ i, diagEntry (a • H) i = 0 := fun i => by rw [diagEntry_smul, hdiag, mul_zero]
  have hnorm : ‖a • H‖ ≤ 1 := by
    rw [norm_smul, ha, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc0),
      inv_mul_le_iff₀ hc0, hc]
    linarith
  have h := hφ.map_eq_zero_of_norm_le_one hψ hext hsa hdiag' hnorm
  rw [map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left ha0

/-- A state extension of a pure diagonal state vanishes on every operator with zero
diagonal. -/
theorem IsPureDiagonalState.map_eq_zero_of_diagEntry {φ : Op → ℂ}
    (hφ : IsPureDiagonalState φ) {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ)
    (hext : ∀ T, IsDiagonal T → ψ T = φ T) {A : Op} (hdiag : ∀ i, diagEntry A i = 0) :
    ψ A = 0 := by
  have hre : ∀ B : Op, (∀ i, diagEntry B i = 0) → ψ B + ψ (star B) = 0 := by
    intro B hB
    rw [← map_add]
    refine hφ.map_eq_zero_of_isSelfAdjoint hψ hext ?_ fun i => ?_
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_add,
        ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_star,
        add_comm]
    · rw [diagEntry_add, diagEntry_star, hB, map_zero, add_zero]
  have h1 := hre A hdiag
  have h2 := hre (Complex.I • A) fun i => by rw [diagEntry_smul, hdiag, mul_zero]
  rw [star_smul, map_smul, map_smul, Complex.star_def, Complex.conj_I, smul_eq_mul,
    smul_eq_mul] at h2
  have : (2 : ℂ) * Complex.I * ψ A = 0 := by linear_combination Complex.I * h1 + h2
  simpa [Complex.I_ne_zero] using this

/-- **Every state extension of a pure diagonal state is `φ ∘ E`.** -/
theorem IsPureDiagonalState.map_eq_comp_diagExpect {φ : Op → ℂ}
    (hφ : IsPureDiagonalState φ) {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ)
    (hext : ∀ T, IsDiagonal T → ψ T = φ T) (T : Op) : ψ T = φ (diagExpect T) := by
  have h0 := hφ.map_eq_zero_of_diagEntry hψ hext (diagEntry_sub_diagExpect T)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, hext _ (isDiagonal_diagExpect T)]

/-- Every pure state on the diagonal operators extends to a unique state on `B(ℓ²)`. -/
def pureStateUniqueExtension : Prop :=
  ∀ φ : Op → ℂ, IsPureDiagonalState φ →
    ∃ ψ : Op →ₗ[ℂ] ℂ, IsState ψ ∧ (∀ T, IsDiagonal T → ψ T = φ T) ∧
      ∀ ψ' : Op →ₗ[ℂ] ℂ, IsState ψ' → (∀ T, IsDiagonal T → ψ' T = φ T) → ψ' = ψ

/-- **The Kadison–Singer theorem** (Marcus–Spielman–Srivastava 2015, via Anderson paving):
every pure state on the diagonal operators of `B(ℓ²(ℕ))` has a unique state extension. -/
theorem pureStateUniqueExtension_holds : pureStateUniqueExtension := by
  intro φ hφ
  obtain ⟨ψ, hψ, hext⟩ := hφ.exists_state_extension
  refine ⟨ψ, hψ, hext, fun ψ' hψ' hext' => LinearMap.ext fun T => ?_⟩
  rw [hφ.map_eq_comp_diagExpect hψ' hext' T, hφ.map_eq_comp_diagExpect hψ hext T]

end MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState
