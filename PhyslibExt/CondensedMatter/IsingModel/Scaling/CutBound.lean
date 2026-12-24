/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutSlice
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.HcutSmeared

/-!
# Weighted `L²` bounds for smeared products (Qiu, `sec:raw`, piece 3e-3d)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`: "the two norms are bounded by ordinary `L²` norms and hence by Hölder and
`eq:fixed`". `CutSlice.norm_toLp_prod_smAt_sq_le` needs one bound `C` for every factor; here the
product is multilinear in the coefficients, so each factor carries its own `ℓ²` norm:

* `norm_toLp_prod_smAt_le`: `‖∏_{i ∈ s} smAt (Y_i) φ_i‖ ≤ fixedB K n s · ∏_{i ∈ s} ‖φ_i‖_{ℓ²}`
  (sites in `symBox R`, `R ≤ K n`), with `fixedB = 2^{|s|+1} fixedRoot(K, n, 2|s|, 1)^{|s|}`;
* `norm_toLp_prod_star_smAt_le`: the same for the conjugated product;
* `shiftY_sub_one_pow_apply`: `(E_w − 1)^p G (Y) = Σ_m (−1)^{p−m} C(p,m) G(Y + m w)`;
* `norm_Hcut_diff_le`: for a cut (`R₀`, `A`, `β`, step data `D`) whose upper labels `U` sit `ℓ`
  steps above and whose lower labels sit `ℓ` steps below the plane, the `p`-th difference of
  `H_{∏ φ}` along `v = β · 𝟙_U` is at most
  `fieldNorm⁻ᵏ fixedB(|Uᶜ|) fixedB(|U|) ∏_i ‖φ_i‖_{ℓ²} (p / 2ℓ)^p`;
* `exists_Hcut_slice`: along the same cut `j ↦ H_{∏ φ}(Y + j v)` is the trace on `j/n` of a
  holomorphic function on `|s| ≤ 8u` (`8un < 2ℓ`) bounded by the same constant without the
  last factor.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BoundedContinuousFunction

namespace StatMech.Ising.Scaling.CutBound

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.SmearedCorrelation StatMech.Ising.Scaling.SmearedObservables
open StatMech.Ising.Scaling.CutSlice

variable {d : ℕ}

/-- The `ℓ²` norm of a coefficient function. -/
noncomputable def l2 (φ : Site d →₀ ℂ) : ℝ := Real.sqrt (∑ z ∈ φ.support, ‖φ z‖ ^ 2)

theorem l2_nonneg (φ : Site d →₀ ℂ) : 0 ≤ l2 φ := Real.sqrt_nonneg _

theorem eq_zero_of_l2_eq_zero {φ : Site d →₀ ℂ} (h : l2 φ = 0) : φ = 0 := by
  rw [l2, Real.sqrt_eq_zero (sum_nonneg fun _ _ => by positivity)] at h
  ext z
  by_cases hz : z ∈ φ.support
  · have := (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h z hz
    simpa using this
  · exact Finsupp.notMem_support_iff.1 hz

theorem smAt_zero (Y : Site d) : smAt Y (0 : Site d →₀ ℂ) = 0 := by
  ext ω; simp [smAt_apply]

theorem smAt_smul (Y : Site d) (c : ℂ) (φ : Site d →₀ ℂ) : smAt Y (c • φ) = c • smAt Y φ := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, zero_smul, smAt_zero]
  ext ω
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smAt_apply,
    Finsupp.support_smul_eq hc, Finsupp.smul_apply, mul_sum, mul_assoc]

theorem l2_smul_inv {φ : Site d →₀ ℂ} (h : l2 φ ≠ 0) :
    ∑ z ∈ (((l2 φ : ℂ)⁻¹) • φ).support, ‖((((l2 φ : ℝ) : ℂ)⁻¹) • φ) z‖ ^ 2 = 1 := by
  have hpos : 0 < l2 φ := lt_of_le_of_ne (l2_nonneg φ) (Ne.symm h)
  rw [Finsupp.support_smul_eq (inv_ne_zero (by exact_mod_cast h))]
  simp only [Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos, mul_pow, ← mul_sum]
  have hs : ∑ z ∈ φ.support, ‖φ z‖ ^ 2 = l2 φ ^ 2 := by
    rw [l2, Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)]
  rw [hs, inv_pow, inv_mul_cancel₀ (by positivity)]

/-- The constant of the weighted bound. -/
noncomputable def fixedB (d K n : ℕ) (m : ℕ) : ℝ :=
  2 ^ (m + 1) * fixedRoot d K n ((2 * m : ℕ) : ℝ) 1 ^ m

theorem fixedB_nonneg (d K n m : ℕ) : 0 ≤ fixedB d K n m := by
  unfold fixedB; have := Real.sqrt_nonneg (8 * ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ d *
    ((2 * m : ℕ) : ℝ) * boxSum (critG d) n * 1)
  unfold fixedRoot; positivity

theorem norm_toLp_one :
    ‖(1 : ConfigSpace (Site d) →ᵇ ℂ).toLp 2 (critFree d) ℂ‖ = 1 := by
  have h := norm_toLp_sq (critFree d) (1 : ConfigSpace (Site d) →ᵇ ℂ)
  have h1 : ∫ ω, ‖(1 : ConfigSpace (Site d) →ᵇ ℂ) ω‖ ^ 2 ∂(critFree d) = 1 := by simp
  rw [h1] at h
  have h0 := norm_nonneg ((1 : ConfigSpace (Site d) →ᵇ ℂ).toLp 2 (critFree d) ℂ)
  nlinarith [h]

/-- Rescaling every factor to unit `ℓ²` norm. -/
theorem prod_smAt_eq_smul {ι : Type*} (s : Finset ι) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ)
    (h : ∀ i ∈ s, l2 (φ i) ≠ 0) :
    ∏ i ∈ s, smAt (Y i) (φ i) =
      ((∏ i ∈ s, l2 (φ i) : ℝ) : ℂ) • ∏ i ∈ s, smAt (Y i) ((((l2 (φ i) : ℝ) : ℂ)⁻¹) • φ i) := by
  ext ω
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, prod_apply',
    smAt_smul, prod_mul_distrib]
  rw [← mul_assoc, Complex.ofReal_prod, ← prod_mul_distrib]
  rw [prod_congr rfl fun i hi => mul_inv_cancel₀ (by exact_mod_cast h i hi), prod_const_one,
    one_mul]

/-- **Weighted `eq:fixed` bound**: each factor carries its own `ℓ²` norm. -/
theorem norm_toLp_prod_smAt_le (hd : 2 < d) {K n R : ℕ} (hn : 2 ≤ n) (hR : R ≤ K * n)
    {ι : Type*} (s : Finset ι) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ)
    (hY : ∀ i ∈ s, ∀ z ∈ (φ i).support, Y i + z ∈ symBox d R) :
    ‖(∏ i ∈ s, smAt (Y i) (φ i)).toLp 2 (critFree d) ℂ‖ ≤
      fixedB d K n s.card * ∏ i ∈ s, l2 (φ i) := by
  classical
  by_cases h0 : ∃ i ∈ s, l2 (φ i) = 0
  · obtain ⟨i, hi, h⟩ := h0
    rw [prod_eq_zero hi (by rw [eq_zero_of_l2_eq_zero h, smAt_zero]), map_zero, norm_zero]
    exact mul_nonneg (fixedB_nonneg _ _ _ _) (prod_nonneg fun _ _ => l2_nonneg _)
  push Not at h0
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    simp only [prod_empty, card_empty, fixedB, zero_add, pow_one, pow_zero, mul_one]
    rw [norm_toLp_one]; norm_num
  rw [prod_smAt_eq_smul s Y φ h0, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (prod_nonneg fun _ _ => l2_nonneg _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => l2_nonneg _)
  have hsq := norm_toLp_prod_smAt_sq_le hd hn hR s hs Y (fun i => (((l2 (φ i) : ℝ) : ℂ)⁻¹) • φ i)
    (fun i hi z hz => hY i hi z (Finsupp.support_smul hz)) (C := 1)
    (fun i hi => (l2_smul_inv (h0 i hi)).le)
  simp only [Real.rpow_natCast] at hsq
  have hB : 2 ^ (2 * s.card) * 4 * fixedRoot d K n ((2 * s.card : ℕ) : ℝ) 1 ^ (2 * s.card) =
      fixedB d K n s.card ^ 2 := by
    rw [fixedB]; ring
  rw [hB] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (fixedB_nonneg _ _ _ _) two_ne_zero).1 hsq

theorem norm_toLp_prod_star {ι : Type*} (s : Finset ι) (F : ι → ConfigSpace (Site d) →ᵇ ℂ) :
    ‖(∏ i ∈ s, star (F i)).toLp 2 (critFree d) ℂ‖ = ‖(∏ i ∈ s, F i).toLp 2 (critFree d) ℂ‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_toLp_sq, norm_toLp_sq]
  congr 1; funext ω
  rw [prod_apply', prod_apply']
  simp only [BoundedContinuousFunction.star_apply]
  rw [norm_prod, norm_prod]
  simp only [norm_star]

/-- The weighted bound for the conjugated product. -/
theorem norm_toLp_prod_star_smAt_le (hd : 2 < d) {K n R : ℕ} (hn : 2 ≤ n) (hR : R ≤ K * n)
    {ι : Type*} (s : Finset ι) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ)
    (hY : ∀ i ∈ s, ∀ z ∈ (φ i).support, Y i + z ∈ symBox d R) :
    ‖(∏ i ∈ s, star (smAt (Y i) (φ i))).toLp 2 (critFree d) ℂ‖ ≤
      fixedB d K n s.card * ∏ i ∈ s, l2 (φ i) := by
  rw [norm_toLp_prod_star]
  exact norm_toLp_prod_smAt_le hd hn hR s Y φ hY

/-! ### Differences and slices of the cut-off transform across one cut -/

open StatMech.Ising.Scaling.CutoffBinomial StatMech.Ising.Scaling.RawDiffInversion
open StatMech.Ising.Scaling.HcutSmeared StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.TransferStep StatMech.Ising.Scaling.TransferStepLattice
open StatMech.Ising.Scaling.ReflectionSemigroup

theorem shiftY_pow_apply {D : ℕ} (w : Fin D → ℤ) (m : ℕ) (G : (Fin D → ℤ) → ℂ)
    (Y : Fin D → ℤ) : ((shiftY w) ^ m) G Y = G (Y + (m : ℤ) • w) := by
  induction m generalizing G with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    change ((shiftY w) ^ m) (shiftY w G) Y = _
    rw [ih, shiftY_apply]
    congr 1
    push_cast
    rw [add_smul, one_smul, add_assoc]

theorem shiftY_sub_one_pow_apply {D : ℕ} (w : Fin D → ℤ) (p : ℕ) (G : (Fin D → ℤ) → ℂ)
    (Y : Fin D → ℤ) :
    ((shiftY w - 1) ^ p) G Y =
      ∑ m ∈ range (p + 1), ((-1 : ℂ) ^ (p - m) * (p.choose m : ℂ)) * G (Y + (m : ℤ) • w) := by
  rw [sub_eq_add_neg, (Commute.neg_one_right (shiftY w)).add_pow]
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  refine sum_congr rfl fun m _ => ?_
  have h : ((-1 : Module.End ℂ ((Fin D → ℤ) → ℂ)) ^ (p - m) * (p.choose m : Module.End ℂ _)) =
      algebraMap ℂ _ ((-1 : ℂ) ^ (p - m) * (p.choose m : ℂ)) := by
    rw [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [mul_assoc, h, Module.algebraMap_end_eq_smul_id]
  change ((shiftY w) ^ m) ((((-1 : ℂ) ^ (p - m) * (p.choose m : ℂ))) • G) Y = _
  rw [map_smul, Pi.smul_apply, shiftY_pow_apply, smul_eq_mul]

theorem l2_phased {k : ℕ} (n : ℕ) (ξ : Fin (k * 3) → ℝ) (φ : Fin k → Site 3 →₀ ℂ) (i : Fin k) :
    l2 (phased k n ξ φ i) = l2 (φ i) := by
  unfold l2
  rw [support_phased]
  simp only [norm_phased]

/-- The cut direction `v = β · 𝟙_U`. -/
def cutDir {k : ℕ} (β : Site 3) (U : Finset (Fin k)) : Fin k → Site 3 :=
  fun i => if i ∈ U then β else 0

theorem flatSite_add_smul_cutDir {k : ℕ} (Y : Fin k → Site 3) (β : Site 3) (U : Finset (Fin k))
    (j : ℤ) : flatSite k Y + j • flatSite k (cutDir β U) = flatSite k (Y + j • cutDir β U) := rfl

theorem add_smul_cutDir_apply {k : ℕ} (Y : Fin k → Site 3) (β : Site 3) (U : Finset (Fin k))
    (j : ℤ) (i : Fin k) :
    (Y + j • cutDir β U) i = Y i + if i ∈ U then j • β else 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, cutDir, smul_ite, smul_zero]

theorem fieldNorm_pos (n : ℕ) : 0 < fieldNorm 3 n ↔ 0 < n := by
  constructor
  · intro h
    by_contra hn
    have : n = 0 := by omega
    subst this
    simp [fieldNorm] at h
  · intro hn
    rw [fieldNorm]
    exact Real.sqrt_pos.2 (mul_pos (by positivity) (critical_boxSum_pos (by norm_num) n))

variable (R₀ : SiteReflection 3)

/-- **The `p`-th difference of `H` across one cut.** -/
theorem norm_Hcut_diff_le {k : ℕ} (A β : Site 3)
    (D : StepData (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt (by norm_num) A))
      (halfL2 (critFree 3) {x | 0 ≤ R₀.ℓ (x - A)}))
    (hU : ∀ x, D.U x = stepL2 (by norm_num) β x)
    (hU' : ∀ x, D.U' x = stepL2 (by norm_num) (-β) x)
    {n : ℕ} (hn : 2 ≤ n) (ξ : Fin (k * 3) → ℝ) (Y : Fin k → Site 3) (φ : Fin k → Site 3 →₀ ℂ)
    (U : Finset (Fin k)) (ℓ p : ℕ) (hℓ : 1 ≤ ℓ)
    (hup : ∀ i ∈ U, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (Y i + z - (ℓ : ℤ) • β - A))
    (hlo : ∀ i ∈ Uᶜ, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (R₀.θ (Y i + z - A) - (ℓ : ℤ) • β))
    {K R : ℕ} (hR : R ≤ K * n) (hY : ∀ i, ∀ z ∈ (φ i).support, Y i + z ∈ symBox 3 R) :
    ‖((shiftY (flatSite k (cutDir β U)) - 1) ^ p) (Hcut n ξ (flatCorr n k) (ptCut k φ))
        (flatSite k Y)‖ ≤
      (fieldNorm 3 n ^ k)⁻¹ * (fixedB 3 K n Uᶜ.card * fixedB 3 K n U.card *
        ∏ i, l2 (φ i)) * ((p : ℝ) / (2 * ℓ)) ^ p := by
  have : Fact (2 < 3) := ⟨by norm_num⟩
  have hn0 : 0 < n := by omega
  have hN := (fieldNorm_pos n).2 hn0
  rw [shiftY_sub_one_pow_apply]
  simp_rw [flatSite_add_smul_cutDir, Hcut_ptCut k n hn0]
  have hsum : ∑ m ∈ range (p + 1), ((-1 : ℂ) ^ (p - m) * (p.choose m : ℂ)) *
      (((fieldNorm 3 n ^ k : ℝ) : ℂ)⁻¹ * ∫ ω, (∏ i, smAt ((Y + (m : ℤ) • cutDir β U) i)
        (phased k n ξ φ i)) ω ∂(critFree 3)) =
      ((fieldNorm 3 n ^ k : ℝ) : ℂ)⁻¹ * ∑ m ∈ range (p + 1), ((-1 : ℂ) ^ (p - m) *
        (p.choose m : ℂ)) * ∫ ω, (∏ i, smAt (Y i + if i ∈ U then (m : ℤ) • β else 0)
          (phased k n ξ φ i)) ω ∂(critFree 3) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [add_smul_cutDir_apply]
    ring
  rw [hsum, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pow_pos hN k), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_pos hN k).le)
  have hsupp := support_phased k n ξ φ
  have key := cut_diff R₀ (by norm_num) A β D hU hU' Y (phased k n ξ φ) U ℓ p hℓ
    (fun i hi z hz => hup i hi z (by rwa [hsupp] at hz))
    (fun i hi z hz => hlo i hi z (by rwa [hsupp] at hz))
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have ha := norm_toLp_prod_star_smAt_le (by norm_num) hn hR Uᶜ Y (phased k n ξ φ)
    (fun i _ z hz => hY i z (by rwa [hsupp] at hz))
  have hc := norm_toLp_prod_smAt_le (by norm_num) hn hR U Y (phased k n ξ φ)
    (fun i _ z hz => hY i z (by rwa [hsupp] at hz))
  simp only [l2_phased] at ha hc
  calc _ ≤ (fixedB 3 K n Uᶜ.card * ∏ i ∈ Uᶜ, l2 (φ i)) *
        (fixedB 3 K n U.card * ∏ i ∈ U, l2 (φ i)) :=
        mul_le_mul ha hc (norm_nonneg _) (mul_nonneg (fixedB_nonneg _ _ _ _)
          (prod_nonneg fun _ _ => l2_nonneg _))
    _ = _ := by rw [← prod_compl_mul_prod U]; ring

/-- **The slice of `H` across one cut.** -/
theorem exists_Hcut_slice {k : ℕ} (A β : Site 3)
    (D : StepData (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt (by norm_num) A))
      (halfL2 (critFree 3) {x | 0 ≤ R₀.ℓ (x - A)}))
    (hU : ∀ x, D.U x = stepL2 (by norm_num) β x)
    (hU' : ∀ x, D.U' x = stepL2 (by norm_num) (-β) x)
    {n : ℕ} (hn : 2 ≤ n) (ξ : Fin (k * 3) → ℝ) (Y : Fin k → Site 3) (φ : Fin k → Site 3 →₀ ℂ)
    (U : Finset (Fin k)) (ℓ : ℕ)
    (hup : ∀ i ∈ U, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (Y i + z - (ℓ : ℤ) • β - A))
    (hlo : ∀ i ∈ Uᶜ, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (R₀.θ (Y i + z - A) - (ℓ : ℤ) • β))
    {K R : ℕ} (hR : R ≤ K * n) (hY : ∀ i, ∀ z ∈ (φ i).support, Y i + z ∈ symBox 3 R)
    {u : ℝ} (h8 : 8 * u * n < 2 * ℓ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 (8 * u)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (8 * u), ‖f z‖ ≤
        (fieldNorm 3 n ^ k)⁻¹ * (fixedB 3 K n Uᶜ.card * fixedB 3 K n U.card * ∏ i, l2 (φ i))) ∧
      ∀ j : ℤ, -(2 * ℓ : ℤ) < j → f (((j : ℝ) / n : ℝ) : ℂ) =
        Hcut n ξ (flatCorr n k) (ptCut k φ) (flatSite k (Y + j • cutDir β U)) := by
  have : Fact (2 < 3) := ⟨by norm_num⟩
  have hn0 : 0 < n := by omega
  have hN := (fieldNorm_pos n).2 hn0
  have hsupp := support_phased k n ξ φ
  obtain ⟨f, hf, hfC, hfj⟩ := cut_slice R₀ (by norm_num) A β D hU hU' Y (phased k n ξ φ) U ℓ
    (fun i hi z hz => hup i hi z (by rwa [hsupp] at hz))
    (fun i hi z hz => hlo i hi z (by rwa [hsupp] at hz)) hn0 h8
  refine ⟨fun z => ((fieldNorm 3 n ^ k : ℝ) : ℂ)⁻¹ * f z, (differentiableOn_const _).mul hf,
    fun z hz => ?_, fun j hj => ?_⟩
  · have ha := norm_toLp_prod_star_smAt_le (by norm_num) hn hR Uᶜ Y (phased k n ξ φ)
      (fun i _ z hz => hY i z (by rwa [hsupp] at hz))
    have hc := norm_toLp_prod_smAt_le (by norm_num) hn hR U Y (phased k n ξ φ)
      (fun i _ z hz => hY i z (by rwa [hsupp] at hz))
    simp only [l2_phased] at ha hc
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hN k)]
    refine mul_le_mul_of_nonneg_left ((hfC z hz).trans ?_) (inv_nonneg.2 (pow_pos hN k).le)
    calc _ ≤ (fixedB 3 K n Uᶜ.card * ∏ i ∈ Uᶜ, l2 (φ i)) *
          (fixedB 3 K n U.card * ∏ i ∈ U, l2 (φ i)) :=
          mul_le_mul ha hc (norm_nonneg _) (mul_nonneg (fixedB_nonneg _ _ _ _)
            (prod_nonneg fun _ _ => l2_nonneg _))
      _ = _ := by rw [← prod_compl_mul_prod U]; ring
  · simp only
    rw [hfj j hj, Hcut_ptCut k n hn0]
    simp only [add_smul_cutDir_apply]

end StatMech.Ising.Scaling.CutBound
