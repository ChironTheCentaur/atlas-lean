/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStepLattice
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WeightedBlockBound

/-!
# Smeared spin observables with complex coefficients

The observables of Z. Qiu (arXiv:2612.26587), Section `sec:raw`, are finite products of smeared
spins `Σ_{x ∈ A} c(x) σ_x` with complex coefficients. This file supplies what the transfer step
(`TransferStepLattice`) needs of them:

* `smeared A c` as a bounded continuous function, `smeared_apply`, and its real/imaginary split
  into two `latticeWeighted` sums;
* `dependsOn_smeared`, `dependsOn_prod`, `toLp_mem_halfL2`: a product of smeared spins supported in
  `S` lies in the `L²` half space `halfL2 μ S` (so in `axialV i h` when the supports sit above the
  plane);
* `critical_smeared_moment_le`: Qiu's `eq:fixed` for complex coefficients,
  `∫ ‖Σ c σ‖^p ≤ 2^p · 4 · √(8 (8K+2)^d p χ_n Σ ‖c‖²)^p`, from the real bound
  `critical_weighted_moment_le_doubling` of `WeightedBlockBound`;
* `integral_norm_prod_sq_le` (generalised Hölder through weighted AM-GM) and its consequence
  `critical_smeared_prod_sq_le`: the `L²` norm of a product of `k` smeared spins is bounded by the
  `2k`-th moments, uniformly in the supports.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BoundedContinuousFunction

namespace StatMech.Ising.Scaling.SmearedObservables

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-! ### Generalised Hölder for products (weighted AM-GM form) -/

section Holder

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pointwise: `∏ ‖Y_i‖² ≤ k⁻¹ Σ ‖Y_i‖^{2k}` for `k = #s ≥ 1` (weighted AM-GM). -/
lemma norm_prod_sq_le (s : Finset ι) (hs : s.Nonempty) (y : ι → ℂ) :
    ‖∏ i ∈ s, y i‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖y i‖ ^ (2 * s.card) := by
  have hk : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hk' : s.card ≠ 0 := hs.card_pos.ne'
  have key := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹)
    (fun i => ‖y i‖ ^ (2 * s.card)) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => by positivity)
  have hz : ∀ i ∈ s, (‖y i‖ ^ (2 * s.card)) ^ ((s.card : ℝ)⁻¹) = ‖y i‖ ^ 2 := by
    intro i _
    rw [pow_mul, Real.pow_rpow_inv_natCast (by positivity) hk']
  rw [prod_congr rfl hz, ← mul_sum] at key
  rw [norm_prod, ← prod_pow]
  exact key

/-- **Generalised Hölder** for a product of `k = #s ≥ 1` factors:
`∫ ‖∏ Y_i‖² ≤ k⁻¹ Σ ∫ ‖Y_i‖^{2k}`. -/
theorem integral_norm_prod_sq_le (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℂ)
    (hY : ∀ i ∈ s, Integrable (fun ω => ‖Y i ω‖ ^ (2 * s.card)) μ) :
    ∫ ω, ‖∏ i ∈ s, Y i ω‖ ^ 2 ∂μ ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ∫ ω, ‖Y i ω‖ ^ (2 * s.card) ∂μ := by
  rw [← integral_finsetSum _ hY, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
    ((integrable_finsetSum _ hY).const_mul _) (Filter.Eventually.of_forall fun ω => ?_)
  exact norm_prod_sq_le s hs (fun i => Y i ω)

/-- Uniform form: if every factor has `2k`-th moment at most `M`, so has the square of the
product. -/
theorem integral_norm_prod_sq_le_of_forall (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℂ)
    (hY : ∀ i ∈ s, Integrable (fun ω => ‖Y i ω‖ ^ (2 * s.card)) μ) {M : ℝ}
    (hM : ∀ i ∈ s, ∫ ω, ‖Y i ω‖ ^ (2 * s.card) ∂μ ≤ M) :
    ∫ ω, ‖∏ i ∈ s, Y i ω‖ ^ 2 ∂μ ≤ M := by
  refine (integral_norm_prod_sq_le s hs Y hY).trans ?_
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  calc (s.card : ℝ)⁻¹ * ∑ i ∈ s, ∫ ω, ‖Y i ω‖ ^ (2 * s.card) ∂μ
      ≤ (s.card : ℝ)⁻¹ * ∑ _i ∈ s, M := by gcongr with i hi; exact hM i hi
    _ = M := by rw [sum_const, nsmul_eq_mul]; field_simp

end Holder

/-! ### Smeared spins -/

/-- A spin as a bounded continuous complex function. -/
noncomputable def spinC (x : Site d) : ConfigSpace (Site d) →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun ω => ((spin ω x : ℝ) : ℂ), Complex.continuous_ofReal.comp (continuous_spin_apply x)⟩ 2
    (fun ω ω' => by
      have h1 : ∀ ω : ConfigSpace (Site d), ‖((spin ω x : ℝ) : ℂ)‖ ≤ 1 := fun ω => by
        rw [Complex.norm_real]; unfold spin; split_ifs <;> norm_num
      calc dist (((spin ω x : ℝ) : ℂ)) ((spin ω' x : ℝ) : ℂ)
          ≤ ‖((spin ω x : ℝ) : ℂ)‖ + ‖((spin ω' x : ℝ) : ℂ)‖ := by
            rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ 2 := by linarith [h1 ω, h1 ω'])

@[simp] lemma spinC_apply (x : Site d) (ω : ConfigSpace (Site d)) :
    spinC x ω = ((spin ω x : ℝ) : ℂ) := rfl

/-- The smeared spin `Σ_{x ∈ A} c(x) σ_x` with complex coefficients. -/
noncomputable def smeared (A : Finset (Site d)) (c : Site d → ℂ) : ConfigSpace (Site d) →ᵇ ℂ :=
  ∑ x ∈ A, c x • spinC x

lemma smeared_apply (A : Finset (Site d)) (c : Site d → ℂ) (ω : ConfigSpace (Site d)) :
    smeared A c ω = ∑ x ∈ A, c x * ((spin ω x : ℝ) : ℂ) := by
  simp [smeared]

/-- Real/imaginary split into two real lattice sums. -/
lemma smeared_apply_eq (A : Finset (Site d)) (c : Site d → ℂ) (ω : ConfigSpace (Site d)) :
    smeared A c ω = (latticeWeighted A (fun x => (c x).re) ω : ℂ) +
      (latticeWeighted A (fun x => (c x).im) ω : ℂ) * Complex.I := by
  rw [smeared_apply]
  unfold latticeWeighted
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [← Complex.re_add_im (c x)]
  ring

/-! ### Membership in the half spaces -/

lemma dependsOn_spinC {S : Set (Site d)} {x : Site d} (hx : x ∈ S) :
    LatticeReflection.DependsOn S (spinC x : ConfigSpace (Site d) → ℂ) := fun ω ω' h => by
  simp only [spinC_apply, spin, h x hx]

lemma dependsOn_smeared {S : Set (Site d)} {A : Finset (Site d)}
    (hA : (A : Set (Site d)) ⊆ S) (c : Site d → ℂ) :
    LatticeReflection.DependsOn S (smeared A c : ConfigSpace (Site d) → ℂ) := fun ω ω' h => by
  rw [smeared_apply, smeared_apply]
  refine sum_congr rfl fun x hx => ?_
  have := dependsOn_spinC (hA hx) ω ω' h
  simp only [spinC_apply] at this
  rw [this]

lemma dependsOn_prod {ι : Type*} {S : Set (Site d)} (s : Finset ι)
    (F : ι → ConfigSpace (Site d) →ᵇ ℂ)
    (hF : ∀ i ∈ s, LatticeReflection.DependsOn S (F i : _ → ℂ)) :
    LatticeReflection.DependsOn S ((∏ i ∈ s, F i : ConfigSpace (Site d) →ᵇ ℂ) : _ → ℂ) :=
  Finset.prod_induction F
    (fun G : ConfigSpace (Site d) →ᵇ ℂ => LatticeReflection.DependsOn S (G : _ → ℂ))
    (fun G H hG hH ω ω' h => by
      rw [show (G * H) ω = G ω * H ω from rfl, show (G * H) ω' = G ω' * H ω' from rfl,
        hG ω ω' h, hH ω ω' h])
    (fun _ _ _ => rfl) hF

lemma toLp_mem_halfL2 (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    {S : Set (Site d)} {F : ConfigSpace (Site d) →ᵇ ℂ}
    (hF : LatticeReflection.DependsOn S (F : _ → ℂ)) :
    F.toLp (E := ℂ) 2 μ ℂ ∈ halfL2 μ S :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem (p := halfBCF S) hF)

/-- A product of smeared spins all supported in `S` lies in `halfL2 μ S`. -/
theorem prod_smeared_mem_halfL2 (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    {ι : Type*} {S : Set (Site d)} (s : Finset ι) (A : ι → Finset (Site d))
    (c : ι → Site d → ℂ) (hA : ∀ i ∈ s, (A i : Set (Site d)) ⊆ S) :
    (∏ i ∈ s, smeared (A i) (c i)).toLp (E := ℂ) 2 μ ℂ ∈ halfL2 μ S :=
  toLp_mem_halfL2 μ (dependsOn_prod s _ fun i hi => dependsOn_smeared (hA i hi) (c i))

/-! ### `eq:fixed` for complex coefficients -/

/-- The square-root factor of `critical_weighted_moment_le_doubling`. -/
noncomputable def fixedRoot (d K n : ℕ) (p s : ℝ) : ℝ :=
  Real.sqrt (8 * ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ d * p * boxSum (critG d) n * s)

lemma fixedRoot_mono (hd : 2 < d) (K n : ℕ) {p s t : ℝ} (hp : 0 < p) (hst : s ≤ t) :
    fixedRoot d K n p s ≤ fixedRoot d K n p t := by
  have hb := (critical_boxSum_pos (d := d) (by omega) n).le
  unfold fixedRoot
  gcongr

lemma norm_rpow_le_two_rpow_mul (a b : ℝ) {p : ℝ} (hp : 0 < p) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ p ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
  have hn : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ 2 * max |a| |b| := by
    calc ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |a| + |b| := by simp [Complex.norm_real]
      _ ≤ 2 * max |a| |b| := by linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  calc ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ p ≤ (2 * max |a| |b|) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hn hp.le
    _ = 2 ^ p * (max |a| |b|) ^ p := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
        gcongr
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg a) p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg b) p]

lemma continuous_smeared (A : Finset (Site d)) (c : Site d → ℂ) :
    Continuous (fun ω : ConfigSpace (Site d) => smeared A c ω) := (smeared A c).continuous

lemma integrable_rpow_abs_latticeWeighted (μ : Measure (ConfigSpace (Site d)))
    [IsFiniteMeasure μ] (A : Finset (Site d)) (c : Site d → ℝ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω => |latticeWeighted A c ω| ^ p) μ := by
  refine Integrable.of_bound
    (((continuous_latticeWeighted A c).abs.rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable)
    ((∑ x ∈ A, |c x|) ^ p) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
  unfold latticeWeighted
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  have : |spin ω x| = 1 := by unfold spin; split_ifs <;> norm_num
  rw [this, mul_one]

/-- **Qiu `eq:fixed` for complex coefficients.** For `A ⊆ [-R, R]^d` with `R ≤ K n`, `n ≥ 2`,
`p > 0`:
`∫ ‖Σ_{x∈A} c(x) σ_x‖^p dμ_{β_c} ≤ 2^p · 4 · √(8 (8K+2)^d p χ_n Σ ‖c(x)‖²)^p`. -/
theorem critical_smeared_moment_le (hd : 2 < d) {K n R : ℕ} (hn : 2 ≤ n) (hR : R ≤ K * n)
    {A : Finset (Site d)} (hA : A ⊆ symBox d R) (c : Site d → ℂ) {p : ℝ} (hp : 0 < p) :
    ∫ ω, ‖smeared A c ω‖ ^ p ∂(critFree d) ≤
      2 ^ p * 4 * fixedRoot d K n p (∑ x ∈ A, ‖c x‖ ^ 2) ^ p := by
  set μ := critFree d
  set a := latticeWeighted A (fun x => (c x).re)
  set b := latticeWeighted A (fun x => (c x).im)
  have ia := integrable_rpow_abs_latticeWeighted μ A (fun x => (c x).re) hp
  have ib := integrable_rpow_abs_latticeWeighted μ A (fun x => (c x).im) hp
  have hre : ∑ x ∈ A, (c x).re ^ 2 ≤ ∑ x ∈ A, ‖c x‖ ^ 2 := sum_le_sum fun x _ => by
    rw [← Complex.normSq_eq_norm_sq, sq]; exact Complex.re_sq_le_normSq _
  have him : ∑ x ∈ A, (c x).im ^ 2 ≤ ∑ x ∈ A, ‖c x‖ ^ 2 := sum_le_sum fun x _ => by
    rw [← Complex.normSq_eq_norm_sq, sq]; exact Complex.im_sq_le_normSq _
  have Ba : ∫ ω, |a ω| ^ p ∂μ ≤ 2 * fixedRoot d K n p (∑ x ∈ A, ‖c x‖ ^ 2) ^ p :=
    (critical_weighted_moment_le_doubling hd hn hR hA _ hp).trans (by
      gcongr; exact fixedRoot_mono hd K n hp hre)
  have Bb : ∫ ω, |b ω| ^ p ∂μ ≤ 2 * fixedRoot d K n p (∑ x ∈ A, ‖c x‖ ^ 2) ^ p :=
    (critical_weighted_moment_le_doubling hd hn hR hA _ hp).trans (by
      gcongr; exact fixedRoot_mono hd K n hp him)
  calc ∫ ω, ‖smeared A c ω‖ ^ p ∂μ ≤ ∫ ω, 2 ^ p * (|a ω| ^ p + |b ω| ^ p) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
          ((ia.add ib).const_mul _) (Filter.Eventually.of_forall fun ω => ?_)
        simp only
        rw [smeared_apply_eq]
        exact norm_rpow_le_two_rpow_mul _ _ hp
    _ = 2 ^ p * (∫ ω, |a ω| ^ p ∂μ + ∫ ω, |b ω| ^ p ∂μ) := by
        rw [integral_const_mul, integral_add ia ib]
    _ ≤ 2 ^ p * (2 * fixedRoot d K n p (∑ x ∈ A, ‖c x‖ ^ 2) ^ p +
          2 * fixedRoot d K n p (∑ x ∈ A, ‖c x‖ ^ 2) ^ p) := by gcongr
    _ = 2 ^ p * 4 * fixedRoot d K n p (∑ x ∈ A, ‖c x‖ ^ 2) ^ p := by ring

lemma integrable_norm_pow_smeared (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    (A : Finset (Site d)) (c : Site d → ℂ) (k : ℕ) :
    Integrable (fun ω => ‖smeared A c ω‖ ^ k) μ :=
  Integrable.of_bound ((continuous_smeared A c).norm.pow k).aestronglyMeasurable
    (‖smeared A c‖ ^ k) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((smeared A c).norm_coe_le_norm ω) k)

/-- **`L²` bound of a product of `k` smeared spins** at `β_c`, uniform over supports in
`[-R, R]^d` (`R ≤ K n`) and coefficients with `Σ ‖c‖² ≤ C`:
`∫ ‖∏_i Σ c_i σ‖² ≤ 2^{2k} · 4 · √(8 (8K+2)^d (2k) χ_n C)^{2k}`. -/
theorem critical_smeared_prod_sq_le (hd : 2 < d) {K n R : ℕ} (hn : 2 ≤ n) (hR : R ≤ K * n)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (A : ι → Finset (Site d))
    (hA : ∀ i ∈ s, A i ⊆ symBox d R) (c : ι → Site d → ℂ) {C : ℝ}
    (hC : ∀ i ∈ s, ∑ x ∈ A i, ‖c i x‖ ^ 2 ≤ C) :
    ∫ ω, ‖∏ i ∈ s, smeared (A i) (c i) ω‖ ^ 2 ∂(critFree d) ≤
      2 ^ ((2 * s.card : ℕ) : ℝ) * 4 *
        fixedRoot d K n ((2 * s.card : ℕ) : ℝ) C ^ ((2 * s.card : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < ((2 * s.card : ℕ) : ℝ) := by
    have := hs.card_pos; exact_mod_cast (by omega : 0 < 2 * s.card)
  refine integral_norm_prod_sq_le_of_forall s hs (fun i ω => smeared (A i) (c i) ω)
    (fun i _ => integrable_norm_pow_smeared _ _ _ _) fun i hi => ?_
  have h := critical_smeared_moment_le hd hn hR (hA i hi) (c i) hp
  simp only [Real.rpow_natCast] at h ⊢
  refine h.trans ?_
  have h0 : 0 ≤ fixedRoot d K n ((2 * s.card : ℕ) : ℝ) (∑ x ∈ A i, ‖c i x‖ ^ 2) :=
    Real.sqrt_nonneg _
  gcongr
  exact fixedRoot_mono hd K n hp (hC i hi)

end StatMech.Ising.Scaling.SmearedObservables
