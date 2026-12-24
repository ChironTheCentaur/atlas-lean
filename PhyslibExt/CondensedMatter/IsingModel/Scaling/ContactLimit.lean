/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactLattice
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactMeasure

/-!
# The Limit Moment Measures and their Mass on the Diagonals

Fix an ultrafilter `𝒰` on the scales that contains every tail. The `k`-point functions of the
critical Ising model at scale `n`, paired with a compactly supported continuous function of the
configuration, are bounded uniformly in `n`, so they converge along `𝒰`; the limit is a positive
functional and hence a measure `confMeas 𝒰 ι` on configurations `ι → ℝ^d`, coinciding points
included. No subsequence is chosen.

* `setIntegral_diag`: on the diagonal `z i = z j` the limit measure is the product of the pair
  measure on its diagonal and the limit measure of the other points;
* `map_eq_of_sep`: if a volume preserving homeomorphism `r` of `ℝ^d` leaves the smeared moments of
  separated tests asymptotically invariant, and so do translations, then it preserves `confMeas`,
  mass on coinciding points included.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Contact

set_option linter.unusedFintypeInType false

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## Uniform bounds and linearity -/

lemma exists_confSupp {F : (ι → Fin d → ℝ) → ℝ} (hF : HasCompactSupport F) :
    ∃ A : ℕ, 1 ≤ A ∧ ConfSupp A F := by
  obtain ⟨R, hR⟩ := hF.isCompact.isBounded.subset_closedBall 0
  obtain ⟨A, hA⟩ := exists_nat_ge (max R 1)
  refine ⟨A, by exact_mod_cast (le_max_right _ _).trans hA, fun z hz c i => ?_⟩
  have h1 := hR (subset_tsupport F hz)
  rw [mem_closedBall_zero_iff] at h1
  exact ((norm_le_pi_norm (z c) i).trans (norm_le_pi_norm z c)).trans
    (h1.trans ((le_max_left _ _).trans hA))

lemma exists_supportedIn {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ c, HasCompactSupport (f c)) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ c, SupportedIn (A : ℝ) (f c) := by
  have h : ∀ c, ∃ A : ℕ, SupportedIn (A : ℝ) (f c) := fun c => by
    obtain ⟨R, hR⟩ := (hf c).isCompact.isBounded.subset_closedBall 0
    obtain ⟨A, hA⟩ := exists_nat_ge R
    refine ⟨A, fun z hz i => ?_⟩
    have h1 := hR (subset_tsupport (f c) hz)
    rw [mem_closedBall_zero_iff] at h1
    exact (norm_le_pi_norm z i).trans (h1.trans hA)
  choose A hA using h
  refine ⟨1 + ∑ c, A c, by omega, fun c z hz i => (hA c z hz i).trans ?_⟩
  exact_mod_cast (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
    (Nat.le_add_left _ 1)

lemma weight_nonneg (n : ℕ) (X : ι → Site d) :
    0 ≤ critE d (∏ c, spinCM (X c)) / fieldNorm d n ^ Fintype.card ι :=
  div_nonneg (critE_prod_nonneg fun _ => spinCM_mem _) (pow_nonneg (Real.sqrt_nonneg _) _)

/-- `confSum` is bounded uniformly in the scale. -/
lemma exists_confSum_bound (hd : 2 < d) {F : (ι → Fin d → ℝ) → ℝ} (hF : Continuous F)
    (hs : HasCompactSupport F) : ∃ C, ∀ n, 2 ≤ n → |confSum n F| ≤ C := by
  classical
  obtain ⟨A, -, hA⟩ := exists_confSupp hs
  obtain ⟨M, hM⟩ := hF.bounded_above_of_compact_support hs
  obtain ⟨K, hK0, hK⟩ := exists_prod_fld_bound (d := d) hd A 1 (Finset.univ : Finset ι)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * K, fun n hn => ?_⟩
  rw [confSum_eq_sum (by omega) hA]
  calc _ ≤ ∑ X ∈ Fintype.piFinset fun _ : ι => symBox d (A * n),
        M * ((∏ _c : ι, (1 : ℝ)) *
          (critE d (∏ c, spinCM (X c)) / fieldNorm d n ^ Fintype.card ι)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
        rw [abs_mul, abs_of_nonneg (weight_nonneg n X), Finset.prod_const_one, one_mul]
        exact mul_le_mul_of_nonneg_right (hM _) (weight_nonneg n X)
    _ = M * critE d (∏ _c : ι, fld A n fun _ => 1) := by
        rw [← Finset.mul_sum, sum_box_prod fun _ _ => 1]
    _ ≤ M * K := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (abs_critE_prod_le (hK n hn (fun _ _ => 1) fun _ _ => by simp))) hM0

lemma confSum_add {n : ℕ} (hn : 1 ≤ n) {F G : (ι → Fin d → ℝ) → ℝ} (hF : HasCompactSupport F)
    (hG : HasCompactSupport G) : confSum n (F + G) = confSum n F + confSum n G := by
  classical
  obtain ⟨A, -, hA⟩ := exists_confSupp hF
  obtain ⟨B, -, hB⟩ := exists_confSupp hG
  have h1 : ConfSupp (A + B) F := fun z hz c i => (hA z hz c i).trans (by push_cast; linarith)
  have h2 : ConfSupp (A + B) G := fun z hz c i => (hB z hz c i).trans (by push_cast; linarith)
  have h3 : ConfSupp (A + B) (F + G) := fun z hz => by
    by_cases h : F z = 0
    · exact h2 z fun h' => hz (by simp [h, h'])
    · exact h1 z h
  rw [confSum_eq_sum hn h1, confSum_eq_sum hn h2, confSum_eq_sum hn h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => add_mul _ _ _

lemma confSum_smul (n : ℕ) (r : ℝ) (F : (ι → Fin d → ℝ) → ℝ) :
    confSum n (r • F) = r * confSum n F := by
  unfold confSum
  rw [← tsum_mul_left]
  exact tsum_congr fun X => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma confSum_nonneg (n : ℕ) {F : (ι → Fin d → ℝ) → ℝ} (hF : ∀ z, 0 ≤ F z) : 0 ≤ confSum n F :=
  tsum_nonneg fun X => mul_nonneg (hF _) (weight_nonneg n X)

/-! ## The limit measure -/

section Limit

variable {𝒰 : Ultrafilter ℕ}

lemma eventually_two_le (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : ∀ᶠ n in (𝒰 : Filter ℕ), 2 ≤ n :=
  h𝒰 (eventually_ge_atTop 2)

lemma exists_tendsto_confSum (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {F : (ι → Fin d → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) :
    ∃ L, Tendsto (fun n => confSum n F) 𝒰 (𝓝 L) := by
  obtain ⟨C, hC⟩ := exists_confSum_bound hd hF hs
  have hmem : ∀ᶠ n in (𝒰 : Filter ℕ), confSum n F ∈ Set.Icc (-C) C := by
    filter_upwards [eventually_two_le h𝒰] with n hn using abs_le.mp (hC n hn)
  obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun n => confSum n F)
    (le_principal_iff.mpr hmem)
  exact ⟨L, hL⟩

lemma exists_tendsto_confSum_coe (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (F : CompactlySupportedContinuousMap (ι → Fin d → ℝ) ℝ) :
    ∃ L, Tendsto (fun n => confSum n F) 𝒰 (𝓝 L) :=
  exists_tendsto_confSum hd h𝒰 F.continuous F.hasCompactSupport

/-- The limit functional along `𝒰`, as a linear map. -/
noncomputable def confLin (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (ι : Type*) [Fintype ι] :
    CompactlySupportedContinuousMap (ι → Fin d → ℝ) ℝ →ₗ[ℝ] ℝ where
  toFun F := limUnder (𝒰 : Filter ℕ) fun n => confSum n F
  map_add' F G := by
    obtain ⟨a, ha⟩ := exists_tendsto_confSum_coe hd h𝒰 F
    obtain ⟨b, hb⟩ := exists_tendsto_confSum_coe hd h𝒰 G
    rw [ha.limUnder_eq, hb.limUnder_eq]
    refine ((ha.add hb).congr' ?_).limUnder_eq
    filter_upwards [eventually_two_le h𝒰] with n hn
    exact (confSum_add (by omega) F.hasCompactSupport G.hasCompactSupport).symm
  map_smul' r F := by
    obtain ⟨a, ha⟩ := exists_tendsto_confSum_coe hd h𝒰 F
    rw [ha.limUnder_eq]
    exact ((ha.const_mul r).congr fun n => (confSum_smul n r F).symm).limUnder_eq

lemma confLin_eq (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {F : CompactlySupportedContinuousMap (ι → Fin d → ℝ) ℝ} {a : ℝ}
    (ha : Tendsto (fun n => confSum n F) 𝒰 (𝓝 a)) : confLin hd h𝒰 ι F = a := ha.limUnder_eq

/-- The limit functional along `𝒰`. It is positive. -/
noncomputable def confFun (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (ι : Type*) [Fintype ι] :
    CompactlySupportedContinuousMap (ι → Fin d → ℝ) ℝ →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (confLin hd h𝒰 ι) fun F hF => by
    obtain ⟨a, ha⟩ := exists_tendsto_confSum_coe hd h𝒰 F
    rw [confLin_eq hd h𝒰 ha]
    exact ge_of_tendsto' ha fun n => confSum_nonneg n hF

/-- **The limit moment measure** on configurations of points, along `𝒰`. -/
noncomputable def confMeas (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (ι : Type*) [Fintype ι] :
    Measure (ι → Fin d → ℝ) := RealRMK.rieszMeasure (confFun hd h𝒰 ι)

instance (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) :
    IsFiniteMeasureOnCompacts (confMeas hd h𝒰 ι) := by
  unfold confMeas; infer_instance

/-- The `k`-point functions converge along `𝒰` to the limit measure, on every test. -/
theorem tendsto_confSum (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {F : (ι → Fin d → ℝ) → ℝ}
    (hF : Continuous F) (hs : HasCompactSupport F) :
    Tendsto (fun n => confSum n F) 𝒰 (𝓝 (∫ z, F z ∂(confMeas hd h𝒰 ι))) := by
  obtain ⟨a, ha⟩ := exists_tendsto_confSum hd h𝒰 hF hs
  have h := RealRMK.integral_rieszMeasure (confFun hd h𝒰 ι) ⟨⟨F, hF⟩, hs⟩
  have h2 : confFun hd h𝒰 ι ⟨⟨F, hF⟩, hs⟩ = a := confLin_eq hd h𝒰 ha
  rw [h2] at h
  have h3 : ∫ z, F z ∂(confMeas hd h𝒰 ι) = a := h
  rwa [h3]

lemma tendsto_confSum_prod (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {g : ι → (Fin d → ℝ) → ℝ} (hg : ∀ c, IsBump (g c)) :
    Tendsto (fun n => confSum n fun z => ∏ c, g c (z c)) 𝒰
      (𝓝 (∫ z, ∏ c, g c (z c) ∂(confMeas hd h𝒰 ι))) :=
  tendsto_confSum hd h𝒰 (continuous_prodTest fun c => (hg c).cont)
    (hasCompactSupport_prod fun c => (hg c).supp)

/-! ## The mass on a diagonal -/

/-- The cutoff `max 0 (1 - (m + 1) |u - v|)`. -/
noncomputable def nearCut (m : ℕ) (u v : Fin d → ℝ) : ℝ := max 0 (1 - (m + 1) * dist u v)

omit [Fintype ι] in
lemma continuous_nearCut (m : ℕ) (i j : ι) :
    Continuous fun z : ι → Fin d → ℝ => nearCut m (z i) (z j) := by
  unfold nearCut; fun_prop

lemma nearCut_nonneg (m : ℕ) (u v : Fin d → ℝ) : 0 ≤ nearCut m u v := le_max_left _ _

lemma nearCut_le_one (m : ℕ) (u v : Fin d → ℝ) : nearCut m u v ≤ 1 :=
  max_le zero_le_one (by have : 0 ≤ ((m : ℝ) + 1) * dist u v := by positivity
                         linarith)

lemma abs_sub_le_of_nearCut {m : ℕ} {u v : Fin d → ℝ} (h : nearCut m u v ≠ 0) (l : Fin d) :
    |u l - v l| ≤ 1 / ((m : ℝ) + 1) := by
  have h1 : dist u v ≤ 1 / ((m : ℝ) + 1) := by
    by_contra h'
    push Not at h'
    rw [div_lt_iff₀ (by positivity)] at h'
    exact h (max_eq_left (by linarith))
  exact (Real.dist_eq _ _ ▸ dist_le_pi_dist u v l).trans h1

lemma tendsto_nearCut (u v : Fin d → ℝ) :
    Tendsto (fun m => nearCut m u v) atTop (𝓝 (if u = v then 1 else 0)) := by
  split_ifs with h
  · subst h; simp [nearCut]
  · have h0 : 0 < dist u v := dist_pos.mpr h
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist u v)
    filter_upwards [eventually_ge_atTop N] with m hm
    have h1 : 1 / dist u v < (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [div_lt_iff₀ h0] at h1
    exact (max_eq_left (by linarith)).symm

omit [Fintype ι] in
/-- The cut-off integrals converge to the integral over the diagonal. -/
lemma tendsto_integral_nearCut [Countable ι] (ρ : Measure (ι → Fin d → ℝ)) {F : (ι → Fin d → ℝ) → ℝ}
    (hF : Integrable F ρ) (i j : ι) :
    Tendsto (fun m => ∫ z, nearCut m (z i) (z j) * F z ∂ρ) atTop
      (𝓝 (∫ z in {z | z i = z j}, F z ∂ρ)) := by
  rw [← integral_indicator (measurableSet_diag i j)]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
    (fun m => (continuous_nearCut m i j).aestronglyMeasurable.mul hF.1) hF.norm
    (fun m => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (nearCut_nonneg _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (nearCut_le_one _ _ _)
  · have h := (tendsto_nearCut (z i) (z j)).mul_const (F z)
    by_cases hz : z i = z j
    · simpa [Set.indicator, hz] using h
    · simpa [Set.indicator, hz] using h

lemma isBump_vec {f g : (Fin d → ℝ) → ℝ} (hf : IsBump f) (hg : IsBump g) (c : Fin 2) :
    IsBump (![f, g] c) := by fin_cases c <;> assumption

/-- A common bound for finitely many bumps. -/
lemma exists_bump_bound {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ c, IsBump (f c)) :
    ∃ M, 0 ≤ M ∧ ∀ c y, f c y ≤ M := by
  have hMc : ∀ c, ∃ M, ∀ y, ‖f c y‖ ≤ M := fun c =>
    (hf c).cont.bounded_above_of_compact_support (hf c).supp
  choose Mc hMc using hMc
  exact ⟨∑ c, |Mc c|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun c y =>
    ((le_abs_self _).trans (hMc c y)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun c => |Mc c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)))⟩

lemma tendsto_confSum_nearCut (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {g : ι → (Fin d → ℝ) → ℝ} (hg : ∀ c, IsBump (g c)) (m : ℕ) (i j : ι) :
    Tendsto (fun n => confSum n fun z => nearCut m (z i) (z j) * ∏ c, g c (z c)) 𝒰
      (𝓝 (∫ z, nearCut m (z i) (z j) * ∏ c, g c (z c) ∂(confMeas hd h𝒰 ι))) :=
  tendsto_confSum hd h𝒰
    ((continuous_nearCut m i j).mul (continuous_prodTest fun c => (hg c).cont))
    (hasCompactSupport_prod fun c => (hg c).supp).mul_left

/-- The lattice estimate near a diagonal, in the limit. -/
lemma exists_diag_error [DecidableEq ι] (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {i j : ι} [Fintype {c // c ∈ (Finset.univ.erase i).erase j}]
    {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ c, IsBump (f c)) (hij : i ≠ j) :
    ∃ K, ∀ m : ℕ, |(∫ z, nearCut m (z i) (z j) * ∏ c, f c (z c) ∂(confMeas hd h𝒰 ι)) -
      (∫ z, nearCut m (z 0) (z 1) * ∏ c, ![f i, f j] c (z c) ∂(confMeas hd h𝒰 (Fin 2))) *
        ∫ z, ∏ c, f c.1 (z c) ∂(confMeas hd h𝒰 {c // c ∈ (Finset.univ.erase i).erase j})| ≤
          K * (2 * (1 / ((m : ℝ) + 1)) + 0) ^ d := by
  obtain ⟨A, hA1, hA⟩ := exists_supportedIn fun c => (hf c).supp
  obtain ⟨M, hM0, hM⟩ := exists_bump_bound hf
  obtain ⟨K, hK0, hK⟩ := exists_contact_bound (d := d) hd hA1 hM0 hij
  refine ⟨K, fun m => ?_⟩
  have t1 := tendsto_confSum_nearCut hd h𝒰 hf m i j
  have t2 := tendsto_confSum_nearCut hd h𝒰 (isBump_vec (hf i) (hf j)) m 0 1
  have t3 := tendsto_confSum_prod
    (g := fun c : {c // c ∈ (Finset.univ.erase i).erase j} => f c.1) hd h𝒰 fun c => hf c
  have t4 : Tendsto (fun n : ℕ => K * (2 * (1 / ((m : ℝ) + 1)) + 1 / (n : ℝ)) ^ d) 𝒰
      (𝓝 (K * (2 * (1 / ((m : ℝ) + 1)) + 0) ^ d)) :=
    (((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow d).const_mul K).mono_left
      h𝒰
  refine le_of_tendsto_of_tendsto (t1.sub (t2.mul t3)).abs t4 ?_
  filter_upwards [eventually_two_le h𝒰] with n hn
  have h := hK n hn f (fun c => (hf c).nonneg) hM hA (nearCut m) (1 / ((m : ℝ) + 1))
    (by positivity) (nearCut_nonneg m) (nearCut_le_one m) fun u v => abs_sub_le_of_nearCut
  rw [confSum_prod (A := A) (f := fun c : {c // c ∈ (Finset.univ.erase i).erase j} => f c.1)
    (by omega) fun c => hA c,
    ← Finset.prod_subtype ((Finset.univ.erase i).erase j) (fun _ => Iff.rfl)
      fun c => fld A n (f c)]
  exact h

/-- **The limit measure factorizes on each diagonal.** -/
theorem setIntegral_diag [DecidableEq ι] (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {i j : ι} [Fintype {c // c ∈ (Finset.univ.erase i).erase j}]
    {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ c, IsBump (f c)) (hij : i ≠ j) :
    ∫ z in {z | z i = z j}, ∏ c, f c (z c) ∂(confMeas hd h𝒰 ι) =
      (∫ z in {z | z 0 = z 1}, ∏ c, ![f i, f j] c (z c) ∂(confMeas hd h𝒰 (Fin 2))) *
        ∫ z, ∏ c, f c.1 (z c)
          ∂(confMeas hd h𝒰 {c // c ∈ (Finset.univ.erase i).erase j}) := by
  obtain ⟨K, hK⟩ := exists_diag_error hd h𝒰 hf hij
  have l1 := tendsto_integral_nearCut (confMeas hd h𝒰 ι) (integrable_prodTest _ hf) i j
  have l2 := tendsto_integral_nearCut (confMeas hd h𝒰 (Fin 2))
    (integrable_prodTest _ (isBump_vec (hf i) (hf j))) 0 1
  have l3 : Tendsto (fun m : ℕ => K * (2 * (1 / ((m : ℝ) + 1)) + 0) ^ d) atTop (𝓝 0) := by
    have := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).add_const 0).pow d
    have := this.const_mul K
    rwa [mul_zero, add_zero, zero_pow (by omega), mul_zero] at this
  have l4 := squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact hK m) l3
  exact sub_eq_zero.mp (tendsto_nhds_unique (l1.sub (l2.mul_const _)) l4)

/-! ## Invariance -/

/-- A homeomorphism of `ℝ^d` acting on every point. -/
noncomputable def confHomeo (ι : Type*) (r : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) :
    (ι → Fin d → ℝ) ≃ₜ (ι → Fin d → ℝ) := Homeomorph.piCongrRight fun _ => r

omit [Fintype ι] in
lemma confHomeo_apply (r : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (z : ι → Fin d → ℝ) (c : ι) :
    confHomeo ι r z c = r (z c) := rfl

omit [Fintype ι] in
lemma isFiniteMeasureOnCompacts_map [Countable ι] (r : (Fin d → ℝ) ≃ₜ (Fin d → ℝ))
    (μ : Measure (ι → Fin d → ℝ)) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (μ.map (confHomeo ι r)) := ⟨fun K hK => by
  rw [Measure.map_apply (confHomeo ι r).continuous.measurable hK.measurableSet]
  exact ((confHomeo ι r).isCompact_preimage.mpr hK).measure_lt_top⟩

lemma IsBump.comp_homeo {f : (Fin d → ℝ) → ℝ} (hf : IsBump f) (r : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) :
    IsBump fun y => f (r y) :=
  ⟨hf.cont.comp r.continuous, hf.supp.comp_homeomorph r, fun _ => hf.nonneg _⟩

lemma integral_map_prodTest (r : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (μ : Measure (ι → Fin d → ℝ))
    (g : ι → (Fin d → ℝ) → ℝ) :
    ∫ z, ∏ c, g c (z c) ∂(μ.map (confHomeo ι r)) = ∫ z, ∏ c, g c (r (z c)) ∂μ :=
  integral_map_equiv (confHomeo ι r).toMeasurableEquiv _

/-- Asymptotic invariance of the smeared moments of `g` under `r`. -/
def AsympInv (r : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)) (g : ι → (Fin d → ℝ) → ℝ) : Prop :=
  Tendsto (fun n => confSum n (fun z => ∏ c, g c (r (z c))) - confSum n fun z => ∏ c, g c (z c))
    atTop (𝓝 0)

lemma integral_eq_of_asympInv (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {r : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)} {g : ι → (Fin d → ℝ) → ℝ} (hg : ∀ c, IsBump (g c))
    (h : AsympInv r g) :
    ∫ z, ∏ c, g c (r (z c)) ∂(confMeas hd h𝒰 ι) = ∫ z, ∏ c, g c (z c) ∂(confMeas hd h𝒰 ι) := by
  have hr : ∀ c, IsBump fun y => g c (r y) := fun c => (hg c).comp_homeo r
  unfold AsympInv at h
  have t1 := tendsto_confSum_prod (g := fun c y => g c (r y)) hd h𝒰 hr
  have t2 := tendsto_confSum_prod hd h𝒰 hg
  have t3 := tendsto_nhds_unique (t1.sub t2) (h.mono_left h𝒰)
  linarith

/-- The pair measure on its diagonal, as a measure on `ℝ^d`. -/
noncomputable def diagMeas (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : Measure (Fin d → ℝ) :=
  ((confMeas hd h𝒰 (Fin 2)).restrict {z | z 0 = z 1}).map fun z => z 0

/-- **The pair measure on its diagonal is a multiple of Lebesgue measure.** -/
theorem exists_diagMeas_eq (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (Htr : ∀ (y : Fin d → ℝ) (g : Fin 2 → (Fin d → ℝ) → ℝ), (∀ c, IsBump (g c)) →
      AsympInv (Homeomorph.addLeft y) g) :
    ∃ a : ℝ≥0, diagMeas hd h𝒰 = a • (volume : Measure (Fin d → ℝ)) := by
  set μ := confMeas hd h𝒰 (Fin 2)
  have hm0 : Measurable fun z : Fin 2 → Fin d → ℝ => z 0 := measurable_pi_apply 0
  have hinv : ∀ y, μ.map (confHomeo (Fin 2) (Homeomorph.addLeft y)) = μ := fun y => by
    have := isFiniteMeasureOnCompacts_map (Homeomorph.addLeft y) μ
    refine eq_of_prodTest fun g hg => ?_
    rw [integral_map_prodTest]
    exact integral_eq_of_asympInv hd h𝒰 hg (Htr y g hg)
  have h1 : (diagMeas hd h𝒰).IsAddLeftInvariant := ⟨fun y => by
    have hS : Measurable (confHomeo (Fin 2) (Homeomorph.addLeft y)) :=
      (confHomeo _ _).continuous.measurable
    unfold diagMeas
    rw [Measure.map_map (measurable_const_add y) hm0]
    have hpre : (confHomeo (Fin 2) (Homeomorph.addLeft y)) ⁻¹' {z | z 0 = z 1} =
        {z : Fin 2 → Fin d → ℝ | z 0 = z 1} := by
      ext z; simp [confHomeo_apply]
    have h := congrArg (fun ρ : Measure (Fin 2 → Fin d → ℝ) =>
      (ρ.restrict {z | z 0 = z 1}).map fun z => z 0) (hinv y)
    beta_reduce at h
    rw [Measure.restrict_map hS (measurableSet_diag 0 1), hpre, Measure.map_map hm0 hS] at h
    exact h⟩
  have h2 : IsFiniteMeasureOnCompacts (diagMeas hd h𝒰) := ⟨fun K hK => by
    unfold diagMeas
    rw [Measure.map_apply hm0 hK.measurableSet, Measure.restrict_apply (hm0 hK.measurableSet)]
    refine lt_of_le_of_lt (measure_mono fun z hz => ?_)
      (isCompact_univ_pi fun _ : Fin 2 => hK).measure_lt_top
    intro c _
    fin_cases c
    · exact hz.1
    · have := hz.2
      simp only [Set.mem_ofPred_eq] at this
      change z 1 ∈ K
      rw [← this]; exact hz.1⟩
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul (diagMeas hd h𝒰) volume⟩

lemma setIntegral_pair_diag (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {f g : (Fin d → ℝ) → ℝ}
    (hf : IsBump f) (hg : IsBump g) :
    ∫ z in {z | z 0 = z 1}, ∏ c, ![f, g] c (z c) ∂(confMeas hd h𝒰 (Fin 2)) =
      ∫ y, f y * g y ∂(diagMeas hd h𝒰) := by
  unfold diagMeas
  rw [integral_map (measurable_pi_apply 0).aemeasurable
    (hf.cont.mul hg.cont).aestronglyMeasurable]
  refine setIntegral_congr_fun (measurableSet_diag 0 1) fun z hz => ?_
  have hz' : z 0 = z 1 := hz
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← hz']

/-- **From separated tests to all tests.** If a volume preserving homeomorphism `r` leaves the
separated moments asymptotically invariant, and translations leave the pair moments asymptotically
invariant, then `r` preserves the limit moment measures of every order. -/
theorem map_eq_of_sep (hd : 2 < d) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {r : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)} (hr : MeasurePreserving r volume volume)
    (Htr : ∀ (y : Fin d → ℝ) (g : Fin 2 → (Fin d → ℝ) → ℝ), (∀ c, IsBump (g c)) →
      AsympInv (Homeomorph.addLeft y) g)
    (Hsep : ∀ (ι : Type) [Fintype ι] (g : ι → (Fin d → ℝ) → ℝ), (∀ c, IsBump (g c)) →
      (∃ δ > 0, ∀ c c', c ≠ c' → ∀ y y', g c y ≠ 0 → g c' y' ≠ 0 → δ ≤ dist y y') →
      AsympInv r g) :
    ∀ (k : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = k →
      (confMeas hd h𝒰 ι).map (confHomeo ι r) = confMeas hd h𝒰 ι := by
  classical
  obtain ⟨a, ha⟩ := exists_diagMeas_eq hd h𝒰 Htr
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ι _ hk
  have hfin := isFiniteMeasureOnCompacts_map r (confMeas hd h𝒰 ι)
  refine eq_of_inj_of_diag (restrict_inj_eq_of_sepTest fun g hg hgs => ?_) fun i j hij => ?_
  · rw [integral_map_prodTest]
    exact integral_eq_of_asympInv hd h𝒰 hg (Hsep ι g hg hgs)
  · have hS : Measurable (confHomeo ι r) := (confHomeo ι r).continuous.measurable
    have hpre : (confHomeo ι r) ⁻¹' {z | z i = z j} = {z : ι → Fin d → ℝ | z i = z j} := by
      ext z; simp [confHomeo_apply]
    rw [Measure.restrict_map hS (measurableSet_diag i j), hpre]
    have h1 : IsFiniteMeasureOnCompacts ((confMeas hd h𝒰 ι).restrict {z | z i = z j}) :=
      ⟨fun K hK => (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top⟩
    have h2 := isFiniteMeasureOnCompacts_map r
      ((confMeas hd h𝒰 ι).restrict {z | z i = z j})
    let : Fintype {c // c ∈ (Finset.univ.erase i).erase j} := Fintype.ofFinite _
    refine eq_of_prodTest fun g hg => ?_
    have hgr := fun c => (hg c).comp_homeo r
    have hcard : Fintype.card {c // c ∈ (Finset.univ.erase i).erase j} < k := by
      rw [← hk]
      exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := i)
        fun ⟨c, hc⟩ => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hc ▸ c.2))) rfl
    have hrest := ih _ hcard {c // c ∈ (Finset.univ.erase i).erase j} rfl
    rw [integral_map_prodTest, setIntegral_diag hd h𝒰 hgr hij, setIntegral_diag hd h𝒰 hg hij]
    refine congrArg₂ (· * ·) ?_ ?_
    swap
    · conv_rhs => rw [← hrest]
      exact (integral_map_prodTest r (confMeas hd h𝒰 {c // c ∈ (Finset.univ.erase i).erase j})
        fun c => g c.1).symm
    rw [setIntegral_pair_diag hd h𝒰 (hgr i) (hgr j),
      setIntegral_pair_diag hd h𝒰 (hg i) (hg j), ha]
    rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    congr 1
    exact hr.integral_comp r.measurableEmbedding fun y => g i y * g j y

/-- **All tests.** Under the same hypotheses the moments of all continuous compactly supported
tests, of either sign and with any supports, are asymptotically invariant along all scales. -/
theorem asympInv_of_sep (hd : 2 < d) {r : (Fin d → ℝ) ≃ₜ (Fin d → ℝ)}
    (hr : MeasurePreserving r volume volume)
    (Htr : ∀ (y : Fin d → ℝ) (g : Fin 2 → (Fin d → ℝ) → ℝ), (∀ c, IsBump (g c)) →
      AsympInv (Homeomorph.addLeft y) g)
    (Hsep : ∀ (ι : Type) [Fintype ι] (g : ι → (Fin d → ℝ) → ℝ), (∀ c, IsBump (g c)) →
      (∃ δ > 0, ∀ c c', c ≠ c' → ∀ y y', g c y ≠ 0 → g c' y' ≠ 0 → δ ≤ dist y y') →
      AsympInv r g) {ι : Type} [Fintype ι] {F : (ι → Fin d → ℝ) → ℝ} (hF : Continuous F)
    (hs : HasCompactSupport F) :
    Tendsto (fun n => confSum n (fun z => F (confHomeo ι r z)) - confSum n F) atTop (𝓝 0) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.mpr fun 𝒰 h𝒰 => ?_
  have t1 := tendsto_confSum hd h𝒰 (hF.comp (confHomeo ι r).continuous)
    (hs.comp_homeomorph (confHomeo ι r))
  have t2 := tendsto_confSum hd h𝒰 hF hs
  have e : ∫ z, F (confHomeo ι r z) ∂(confMeas hd h𝒰 ι) = ∫ z, F z ∂(confMeas hd h𝒰 ι) := by
    conv_rhs => rw [← map_eq_of_sep hd h𝒰 hr Htr Hsep _ ι rfl]
    exact (integral_map_equiv (confHomeo ι r).toMeasurableEquiv F).symm
  have h := t1.sub t2
  simp only [Function.comp_apply, e, sub_self] at h
  exact h

end Limit

end StatMech.Ising.Scaling.Contact
