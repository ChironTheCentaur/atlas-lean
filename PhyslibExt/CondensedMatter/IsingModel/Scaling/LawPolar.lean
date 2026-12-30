/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedCost
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLaw

/-!
# Qiu's Product Bound eq.(polar) on the 3D Ising Limit Law

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`reflection.tex`, Lemma `lem:sparse` and eq. `(polar)`; used in the proof of Lemma `lem:cost`
(`angle.tex`). For tests `f_1, …, f_J` with disjoint supports in a fixed box and `‖f_ℓ‖_∞ ≤ B`,
the polarization identity `J! ∏ X(f_ℓ) = E_ε[(∏ ε_ℓ) X(∑ ε_ℓ f_ℓ)^J]` and the moment bound
`‖X(f)‖_p ≤ C √p ‖f‖_∞` give `‖∏_ℓ X(f_ℓ)‖_r ≤ M^J` with `M` **independent of `J`**.
(Plain Hölder over the `J` factors would give `M ≈ √J`, which is too weak for `eq.(one)`.)

Main results:
* `polarization`: `∑_ε (∏ ε_ℓ)(∑ ε_ℓ g_ℓ)^J = 2^J J! ∏ g_ℓ` in any commutative ring;
* `eLpNorm_prod_le_of_signs`: `‖∏ g_ℓ‖_r ≤ R^J / J!` if every signed sum has `‖·‖_{rJ} ≤ R`;
* `eLpNorm_coordC_le`: `‖X(a) + i X(b)‖_p ≤ 4 √(c_A p) B` under the limit law;
* `eLpNorm_prod_le_law`: `‖∏ F_ℓ‖_r ≤ (polarConst d A r B)^J`, `polarConst = 4e√(c_A r) B`;
* `chainProd_eq_prod`: `chainProd β β' τ τ' N = ∏_{ℓ < 2N} chainFactor ℓ`;
* `polar_law`: **the eq.(polar) hypothesis `hpolar` of `cost_of_polar`** on the law, with `M`
  free of `N`;
* `polar_law_trunc`: the same for `β` dominated by `β₀ 1{‖β₀‖ > L}` (the difference cost of
  `cost_of_polar_sub`), with `M = M₄ (K₄/L)^{1/(2N)}`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.Polar

open Finset MeasureTheory ENNReal
open StatMech.Ising.Scaling.SlabInsertion (chainProd)

variable {R : Type*} [CommRing R]

/-- The sign `±1` of a Boolean. -/
def sgn (b : Bool) : R := if b then 1 else -1

theorem sgn_sum_pow (m : ℕ) : ∑ b : Bool, (sgn b : R) ^ m = 1 + (-1) ^ m := by
  simp [sgn]

theorem sign_average {J : ℕ} (φ : Fin J → Fin J) :
    ∑ ε : Fin J → Bool, (∏ ℓ, (sgn (ε ℓ) : R)) * ∏ i, sgn (ε (φ i)) =
      if Function.Bijective φ then 2 ^ J else 0 := by
  classical
  have hfib : ∀ ε : Fin J → Bool, ∏ i, (sgn (ε (φ i)) : R) =
      ∏ ℓ, sgn (ε ℓ) ^ (univ.filter fun i => φ i = ℓ).card := by
    intro ε
    rw [← Finset.prod_fiberwise univ φ (fun i => (sgn (ε (φ i)) : R))]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => (sgn (ε ℓ) : R)) (fun i hi => by
      rw [(Finset.mem_filter.1 hi).2]), Finset.prod_const]
  simp_rw [hfib, ← Finset.prod_mul_distrib, ← pow_succ']
  rw [← Fintype.prod_sum (fun ℓ b => (sgn b : R) ^ ((univ.filter fun i => φ i = ℓ).card + 1))]
  simp_rw [sgn_sum_pow]
  split_ifs with hφ
  · rw [show (2 : R) ^ J = ∏ _ℓ : Fin J, (2 : R) by simp]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    have : (univ.filter fun i => φ i = ℓ).card = 1 := by
      rw [Finset.card_eq_one]
      obtain ⟨i, hi⟩ := hφ.2 ℓ
      exact ⟨i, by ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
                   exact ⟨fun hk => hφ.1 (hk.trans hi.symm), fun hk => hk ▸ hi⟩⟩
    rw [this]; norm_num
  · have hs : ¬ Function.Surjective φ := fun h =>
      hφ ⟨Finite.injective_iff_surjective.2 h, h⟩
    obtain ⟨ℓ, hℓ⟩ := not_forall.1 hs
    refine Finset.prod_eq_zero (mem_univ ℓ) ?_
    have : (univ.filter fun i => φ i = ℓ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ hi => hℓ ⟨i, hi⟩
    rw [this]; norm_num

/-- **The polarization identity** (Qiu, proof of `lem:sparse`):
`2^J J! ∏ g_ℓ = ∑_ε (∏ ε_ℓ) (∑ ε_ℓ g_ℓ)^J`. -/
theorem polarization {J : ℕ} (g : Fin J → R) :
    ∑ ε : Fin J → Bool, (∏ ℓ, (sgn (ε ℓ) : R)) * (∑ ℓ, sgn (ε ℓ) * g ℓ) ^ J =
      (2 ^ J * J.factorial : R) * ∏ ℓ, g ℓ := by
  classical
  simp_rw [Fintype.sum_pow, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  have h : ∀ φ : Fin J → Fin J, ∑ ε : Fin J → Bool,
      (∏ ℓ, (sgn (ε ℓ) : R)) * ((∏ i, sgn (ε (φ i))) * ∏ i, g (φ i)) =
      if Function.Bijective φ then 2 ^ J * ∏ ℓ, g ℓ else 0 := by
    intro φ
    simp_rw [← mul_assoc, ← Finset.sum_mul, sign_average]
    split_ifs with hφ
    · rw [Fintype.prod_bijective φ hφ (fun i => g (φ i)) g (fun _ => rfl)]
    · simp
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (univ.filter fun φ : Fin J → Fin J => Function.Bijective φ).card = J.factorial := by
    rw [← Fintype.card_subtype, Fintype.card_congr Equiv.bijectiveEquiv]
    exact (Fintype.card_perm (α := Fin J)).trans (by rw [Fintype.card_fin])
  rw [hc]; ring




section Lp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem norm_sgn (b : Bool) : ‖(sgn b : ℂ)‖ = 1 := by cases b <;> simp [sgn]

/-- `‖G^J‖_r = ‖G‖_{rJ}^J`. -/
theorem eLpNorm_pow_eq {G : Ω → ℂ} (hG : AEStronglyMeasurable G μ) {J : ℕ} (hJ : 1 ≤ J)
    (r : ℝ≥0∞) : eLpNorm (fun ω => G ω ^ J) r μ = eLpNorm G (r * J) μ ^ J := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h := eLpNorm_norm_rpow G hG (p := r) hJ'
  rw [ENNReal.ofReal_natCast, ENNReal.rpow_natCast] at h
  simp_rw [Real.rpow_natCast] at h
  rw [← h]
  exact eLpNorm_congr_norm_ae (hG.pow J) (hG.norm.pow J) (Filter.Eventually.of_forall fun ω => by
    rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity)])

/-- **Polarized `L^r` bound for a product** (Qiu, `lem:sparse`): if every signed sum
`∑ ε_ℓ g_ℓ` has `‖·‖_{rJ} ≤ R`, then `‖∏ g_ℓ‖_r ≤ R^J / J!`. -/
theorem eLpNorm_prod_le_of_signs {J : ℕ} (hJ : 1 ≤ J) (g : Fin J → Ω → ℂ)
    (hg : ∀ ℓ, AEStronglyMeasurable (g ℓ) μ) {r : ℝ≥0∞} (hr : 1 ≤ r) {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ ε : Fin J → Bool,
      eLpNorm (fun ω => ∑ ℓ, sgn (ε ℓ) * g ℓ ω) (r * J) μ ≤ ENNReal.ofReal R) :
    eLpNorm (fun ω => ∏ ℓ, g ℓ ω) r μ ≤ ENNReal.ofReal (R ^ J / J.factorial) := by
  set c : ℂ := 2 ^ J * J.factorial with hc
  have hc0 : c ≠ 0 := by simp [hc, Nat.factorial_ne_zero]
  set G : (Fin J → Bool) → Ω → ℂ := fun ε ω => ∑ ℓ, sgn (ε ℓ) * g ℓ ω with hGdef
  have hGm : ∀ ε, AEStronglyMeasurable (G ε) μ := fun ε =>
    Finset.aestronglyMeasurable_fun_sum _ fun ℓ _ => (hg ℓ).const_mul _
  have hpt : (fun ω => ∏ ℓ, g ℓ ω) =
      c⁻¹ • ∑ ε : Fin J → Bool, fun ω => (∏ ℓ, (sgn (ε ℓ) : ℂ)) * G ε ω ^ J := by
    funext ω
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hGdef]
    rw [polarization, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have hterm : ∀ ε, eLpNorm (fun ω => (∏ ℓ, (sgn (ε ℓ) : ℂ)) * G ε ω ^ J) r μ ≤
      ENNReal.ofReal R ^ J := by
    intro ε
    have h1 : eLpNorm (fun ω => (∏ ℓ, (sgn (ε ℓ) : ℂ)) * G ε ω ^ J) r μ =
        eLpNorm (fun ω => G ε ω ^ J) r μ :=
      eLpNorm_congr_norm_ae (aestronglyMeasurable_const.mul ((hGm ε).pow J)) ((hGm ε).pow J)
        (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, norm_prod]; simp [norm_sgn])
    rw [h1, eLpNorm_pow_eq (hGm ε) hJ]
    exact pow_le_pow_left' (hG ε) J
  rw [hpt, eLpNorm_const_smul]
  refine (mul_le_mul_right (eLpNorm_sum_le hr) _).trans ?_
  refine (mul_le_mul_right (Finset.sum_le_sum fun ε _ => hterm ε) _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_pow hR]
  have hcn : ‖c⁻¹‖ₑ = ENNReal.ofReal (1 / (2 ^ J * J.factorial)) := by
    rw [← ofReal_norm, norm_inv, hc, norm_mul, norm_pow]
    simp
  rw [hcn, show ((2 ^ J : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 ^ J) by simp, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have : (0 : ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
  field_simp

end Lp


/-! ## Moments of the limit law with an explicit sup bound -/

section Law

variable {d : ℕ}

/-- The box constant of the lattice moment bound `latticeField_moment_le`:
`‖X(f)‖_p^p ≤ 2 (√(c_A p) ‖f‖_∞)^p` for tests of box radius `A`. -/
noncomputable def boxConst (d A : ℕ) : ℝ :=
  8 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d

theorem boxConst_nonneg (d A : ℕ) : 0 ≤ boxConst d A := by unfold boxConst; positivity

/-- **The product constant of eq.(polar)**: `M = 4 e √(c_A r) B`. -/
noncomputable def polarConst (d A r : ℕ) (B : ℝ) : ℝ :=
  4 * Real.exp 1 * Real.sqrt (boxConst d A * r) * B

theorem polarConst_nonneg (d A r : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ polarConst d A r B := by
  unfold polarConst; positivity

/-- Fatou for the limit law with any sup bound `B` of the test (not the chosen `T.bound j`). -/
theorem lintegral_abs_rpow_le_of_bound [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) (j : ℕ) {B : ℝ}
    (hB : ∀ y, |T.f j y| ≤ B) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (|x j| ^ p) ∂(isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (2 * (Real.sqrt (boxConst d (T.A j) * p) * B) ^ p) := by
  have hcont : Continuous fun x : ℕ → ℝ => |x j| ^ p :=
    (continuous_apply j).abs.rpow_const fun _ => Or.inr hp.le
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun n => (latticeLaw T (lawSubseq T hd n) : Measure (ℕ → ℝ))) hcont
    (fun x => by positivity)
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_lawSubseq T hd) hG
    ).trans ?_
  refine Filter.liminf_le_of_frequently_le (Filter.Eventually.of_forall fun n => ?_).frequently
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_latticeLaw T _ hcont)
    (Filter.Eventually.of_forall fun x => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_latticeLaw T _ hcont]
  exact Transfer.latticeField_moment_le hd (T.A j) (two_le_lawSubseq T hd n) hB hp

/-- `‖X(j)‖_p ≤ 2 √(c_A p) B` for `p ≥ 1` (complex-valued coordinate). -/
theorem eLpNorm_coord_le [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) (j : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y, |T.f j y| ≤ B) {p : ℕ} (hp : 1 ≤ p) :
    eLpNorm (fun x : ℕ → ℝ => (x j : ℂ)) p (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (2 * Real.sqrt (boxConst d (T.A j) * p) * B) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp' : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp' (ENNReal.natCast_ne_top p)
    (Continuous.aestronglyMeasurable (by fun_prop)), ENNReal.toReal_natCast]
  have h1 : ∫⁻ x, ‖((x j : ℝ) : ℂ)‖ₑ ^ (p : ℝ) ∂(isingLaw T hd : Measure (ℕ → ℝ)) =
      ∫⁻ x, ENNReal.ofReal (|x j| ^ (p : ℝ)) ∂(isingLaw T hd : Measure (ℕ → ℝ)) := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [h1]
  set S := Real.sqrt (boxConst d (T.A j) * p) * B with hS
  have hS0 : 0 ≤ S := by positivity
  calc (∫⁻ x, ENNReal.ofReal (|x j| ^ (p : ℝ)) ∂(isingLaw T hd : Measure (ℕ → ℝ))) ^ (1 / (p : ℝ))
      ≤ (ENNReal.ofReal (2 * S ^ (p : ℝ))) ^ (1 / (p : ℝ)) :=
        ENNReal.rpow_le_rpow (lintegral_abs_rpow_le_of_bound T hd j hB hp0) (by positivity)
    _ = ENNReal.ofReal (2 ^ (1 / (p : ℝ)) * S) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hS0,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ ENNReal.ofReal (2 * S) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hS0)
        calc (2 : ℝ) ^ (1 / (p : ℝ)) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                ((div_le_one hp0).2 (by exact_mod_cast hp))
          _ = 2 := Real.rpow_one 2
    _ = ENNReal.ofReal (2 * Real.sqrt (boxConst d (T.A j) * p) * B) := by rw [hS, mul_assoc]

theorem aestronglyMeasurable_coordC [MomentScales d] (T : TestFamily d) (hd : 2 < d) (a b : ℕ) :
    AEStronglyMeasurable (fun x : ℕ → ℝ => (x a : ℂ) + Complex.I * x b)
      (isingLaw T hd : Measure (ℕ → ℝ)) :=
  (Continuous.aestronglyMeasurable (by fun_prop))

/-- `‖X(a) + i X(b)‖_p ≤ 4 √(c_A p) B` for two tests of box `A` with sup bound `B`. -/
theorem eLpNorm_coordC_le [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) {a b A : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (ha : T.A a = A) (hb : T.A b = A) (hBa : ∀ y, |T.f a y| ≤ B) (hBb : ∀ y, |T.f b y| ≤ B)
    {p : ℕ} (hp : 1 ≤ p) :
    eLpNorm (fun x : ℕ → ℝ => (x a : ℂ) + Complex.I * x b) p (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (4 * Real.sqrt (boxConst d A * p) * B) := by
  have hm : ∀ j : ℕ, AEStronglyMeasurable (fun x : ℕ → ℝ => (x j : ℂ))
      (isingLaw T hd : Measure (ℕ → ℝ)) := fun j =>
    Continuous.aestronglyMeasurable (by fun_prop)
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hI : eLpNorm (fun x : ℕ → ℝ => Complex.I * (x b : ℂ)) p (isingLaw T hd : Measure (ℕ → ℝ)) =
      eLpNorm (fun x : ℕ → ℝ => (x b : ℂ)) p (isingLaw T hd : Measure (ℕ → ℝ)) :=
    eLpNorm_congr_norm_ae (aestronglyMeasurable_const.mul (hm b)) (hm b)
      (Filter.Eventually.of_forall fun x => by simp)
  refine (eLpNorm_add_le (f := fun x : ℕ → ℝ => (x a : ℂ))
    (g := fun x : ℕ → ℝ => Complex.I * (x b : ℂ)) hp1).trans ?_
  rw [hI]
  refine (add_le_add (eLpNorm_coord_le T hd a hB0 hBa hp)
    (eLpNorm_coord_le T hd b hB0 hBb hp)).trans
    (le_of_eq ?_)
  rw [ha, hb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- `R^J / J! ≤ (4e√(c r) B)^J` for `R = 4 √(c r J) B`. -/
theorem pow_div_factorial_le_polarConst (A r : ℕ) {B : ℝ} (hB0 : 0 ≤ B) {J : ℕ} (hJ : 1 ≤ J) :
    (4 * Real.sqrt (boxConst d A * (r * J : ℕ)) * B) ^ J / J.factorial ≤
      polarConst d A r B ^ J := by
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hfac : (0 : ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
  have hsq : Real.sqrt (boxConst d A * (r * J : ℕ)) =
      Real.sqrt (boxConst d A * r) * Real.sqrt J := by
    rw [Nat.cast_mul, ← mul_assoc, Real.sqrt_mul (mul_nonneg (boxConst_nonneg d A) (by positivity))]
  have hsJ : Real.sqrt J ≤ J := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [hJ0]
  have hJJ : (J : ℝ) ^ J / J.factorial ≤ Real.exp 1 ^ J := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (x := (J : ℝ)) (by positivity) J
  have hK0 : 0 ≤ 4 * Real.sqrt (boxConst d A * r) * B := by positivity
  have hP : polarConst d A r B = 4 * Real.sqrt (boxConst d A * r) * B * Real.exp 1 := by
    unfold polarConst; ring
  calc (4 * Real.sqrt (boxConst d A * (r * J : ℕ)) * B) ^ J / J.factorial
      = (4 * Real.sqrt (boxConst d A * r) * B) ^ J * (Real.sqrt J ^ J / J.factorial) := by
        rw [hsq, mul_div_assoc', ← mul_pow]; ring_nf
    _ ≤ (4 * Real.sqrt (boxConst d A * r) * B) ^ J * Real.exp 1 ^ J := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK0 J)
        calc Real.sqrt J ^ J / J.factorial ≤ (J : ℝ) ^ J / J.factorial :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsJ J) hfac.le
          _ ≤ _ := hJJ
    _ = polarConst d A r B ^ J := by rw [hP, mul_pow (4 * Real.sqrt (boxConst d A * r) * B)]

/-- **eq.(polar) on the limit law** (Qiu, `lem:sparse`): if every signed sum of the factors
`F_ℓ` is `X(a) + i X(b)` a.e. for tests `a, b` of box `A` with sup bound `B` (disjoint supports make
the signed sum of tests with `‖f_ℓ‖_∞ ≤ B` again bounded by `B`), then
`‖∏_ℓ F_ℓ‖_r ≤ (4e√(c_A r) B)^J`, uniformly in `J`. -/
theorem eLpNorm_prod_le_law [MomentScales d]
    (T : TestFamily d) (hd : 2 < d) {J : ℕ} (hJ : 1 ≤ J) {r : ℕ}
    (hr : 1 ≤ r) {A : ℕ} {B : ℝ} (hB0 : 0 ≤ B) (F : Fin J → (ℕ → ℝ) → ℂ)
    (hF : ∀ ℓ, AEStronglyMeasurable (F ℓ) (isingLaw T hd : Measure (ℕ → ℝ)))
    (hsum : ∀ ε : Fin J → Bool, ∃ a b : ℕ, T.A a = A ∧ T.A b = A ∧ (∀ y, |T.f a y| ≤ B) ∧
      (∀ y, |T.f b y| ≤ B) ∧ (fun x => ∑ ℓ, sgn (ε ℓ) * F ℓ x) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
        fun x => (x a : ℂ) + Complex.I * x b) :
    MemLp (fun x => ∏ ℓ, F ℓ x) r (isingLaw T hd : Measure (ℕ → ℝ)) ∧
      eLpNorm (fun x => ∏ ℓ, F ℓ x) r (isingLaw T hd : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal (polarConst d A r B ^ J) := by
  have hr1 : (1 : ℝ≥0∞) ≤ r := by exact_mod_cast hr
  have hrJ : 1 ≤ r * J := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hG : ∀ ε : Fin J → Bool, eLpNorm (fun x => ∑ ℓ, sgn (ε ℓ) * F ℓ x) ((r : ℝ≥0∞) * J)
      (isingLaw T hd : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal (4 * Real.sqrt (boxConst d A * (r * J : ℕ)) * B) := by
    intro ε
    obtain ⟨a, b, ha, hb, hBa, hBb, hae⟩ := hsum ε
    rw [eLpNorm_congr_ae hae, show ((r : ℝ≥0∞) * J) = ((r * J : ℕ) : ℝ≥0∞) by push_cast; ring]
    exact eLpNorm_coordC_le T hd hB0 ha hb hBa hBb hrJ
  have hle := (eLpNorm_prod_le_of_signs hJ F hF hr1 (by positivity) hG).trans
    (ENNReal.ofReal_le_ofReal (pow_div_factorial_le_polarConst A r hB0 hJ))
  exact ⟨lt_of_le_of_lt hle ENNReal.ofReal_lt_top, hle⟩

end Law

/-! ## The chain of insertions as a product of `2N` factors -/

section Chain

variable {Ω : Type*}

/-- The `ℓ`-th factor of `chainProd`: `β' (s^k ω)` for `ℓ = 2k`, `β (τ' (s^k ω))` for `ℓ = 2k+1`,
`s = τ ∘ τ'`. -/
noncomputable def chainFactor (β β' : Ω → ℂ) (τ τ' : Ω → Ω) (ℓ : ℕ) (ω : Ω) : ℂ :=
  if ℓ % 2 = 0 then β' ((τ ∘ τ')^[ℓ / 2] ω) else β (τ' ((τ ∘ τ')^[ℓ / 2] ω))

theorem chainProd_eq_prod (β β' : Ω → ℂ) (τ τ' : Ω → Ω) (N : ℕ) (ω : Ω) :
    chainProd β β' τ τ' N ω = ∏ ℓ : Fin (2 * N), chainFactor β β' τ τ' ℓ ω := by
  rw [Fin.prod_univ_eq_prod_range (fun ℓ => chainFactor β β' τ τ' ℓ ω)]
  induction N with
  | zero => simp [chainProd]
  | succ n ih =>
    rw [chainProd, Finset.prod_range_succ, ← chainProd, ih,
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
    congr 2
    · simp [chainFactor]
    · simp only [chainFactor]
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [h1, h2]

end Chain

/-! ## The `hpolar` hypothesis of `cost_of_polar` on the limit law -/

section PolarLaw

variable {d : ℕ}

/-- **Qiu's eq.(polar) as `hpolar`** (`cost_of_polar`, `TruncatedCost.lean`): for the chain
`chainProd β β' τ τ' N` on the limit law, if every signed sum of its `2N` factors is
`X(a) + i X(b)` a.e. for tests `a, b` of box `A` with sup bound `B`, then
`‖chainProd‖₂ ≤ M^{2N}` with `M = polarConst d A 2 B = 4e√(2 c_A) B`, **independent of `N`**. -/
theorem polar_law [MomentScales d] (T : TestFamily d) (hd : 2 < d) (β β' : (ℕ → ℝ) → ℂ)
    (τ τ' : (ℕ → ℝ) → (ℕ → ℝ)) (N : ℕ) (hN : 1 ≤ N) {A : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hF : ∀ ℓ : Fin (2 * N), AEStronglyMeasurable (chainFactor β β' τ τ' ℓ)
      (isingLaw T hd : Measure (ℕ → ℝ)))
    (hsum : ∀ ε : Fin (2 * N) → Bool, ∃ a b : ℕ, T.A a = A ∧ T.A b = A ∧ (∀ y, |T.f a y| ≤ B) ∧
      (∀ y, |T.f b y| ≤ B) ∧
      (fun x => ∑ ℓ, sgn (ε ℓ) * chainFactor β β' τ τ' ℓ x) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
        fun x => (x a : ℂ) + Complex.I * x b) :
    MemLp (chainProd β β' τ τ' N) 2 (isingLaw T hd : Measure (ℕ → ℝ)) ∧
      eLpNorm (chainProd β β' τ τ' N) 2 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal (polarConst d A 2 B ^ (2 * N)) := by
  have h := eLpNorm_prod_le_law T hd (J := 2 * N) (by omega) (r := 2) (by norm_num) hB0
    (fun ℓ => chainFactor β β' τ τ' ℓ) hF hsum
  have he : chainProd β β' τ τ' N = fun x => ∏ ℓ : Fin (2 * N), chainFactor β β' τ τ' ℓ x :=
    funext (chainProd_eq_prod β β' τ τ' N)
  rw [he]
  exact_mod_cast h

/-- **The difference cost version** (`cost_of_polar_sub`): if `β` is dominated by
`β₀ 1{‖β₀‖ > L}` (as `b_{L'} - b_L` is, `norm_truncC_sub_le`), the first copy gains `‖β₀‖₄ / L`:
`‖chainProd β β'‖₂ ≤ (M₄ (K₄/L)^{1/(2N)})^{2N}` with `M₄ = polarConst d A 4 B` from the signed
sums of the factors of `chainProd β₀ β'` and `‖β₀‖₄ ≤ K₄`. -/
theorem polar_law_trunc [MomentScales d] (T : TestFamily d) (hd : 2 < d) (β β₀ β' : (ℕ → ℝ) → ℂ)
    (τ τ' : (ℕ → ℝ) → (ℕ → ℝ))
    (hτ : MeasurePreserving τ (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd : Measure (ℕ → ℝ)))
    (hτ' : MeasurePreserving τ' (isingLaw T hd : Measure (ℕ → ℝ))
      (isingLaw T hd : Measure (ℕ → ℝ)))
    (N : ℕ) (hN : 1 ≤ N) {A : ℕ} {B L K₄ : ℝ} (hB0 : 0 ≤ B) (hL : 0 < L) (hK₄ : 0 ≤ K₄)
    (hβm : AEStronglyMeasurable β (isingLaw T hd : Measure (ℕ → ℝ)))
    (hβ₀m : AEStronglyMeasurable β₀ (isingLaw T hd : Measure (ℕ → ℝ)))
    (hβ : ∀ᵐ x ∂(isingLaw T hd : Measure (ℕ → ℝ)),
      ‖β x‖ ≤ {x | L < ‖β₀ x‖}.indicator (fun x => ‖β₀ x‖) x)
    (hβ₀4 : eLpNorm β₀ 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤ ENNReal.ofReal K₄)
    (hF : ∀ ℓ : Fin (2 * N), AEStronglyMeasurable (chainFactor β₀ β' τ τ' ℓ)
      (isingLaw T hd : Measure (ℕ → ℝ)))
    (hsum : ∀ ε : Fin (2 * N) → Bool, ∃ a b : ℕ, T.A a = A ∧ T.A b = A ∧ (∀ y, |T.f a y| ≤ B) ∧
      (∀ y, |T.f b y| ≤ B) ∧
      (fun x => ∑ ℓ, sgn (ε ℓ) * chainFactor β₀ β' τ τ' ℓ x) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
        fun x => (x a : ℂ) + Complex.I * x b) :
    MemLp (chainProd β β' τ τ' N) 2 (isingLaw T hd : Measure (ℕ → ℝ)) ∧
      eLpNorm (chainProd β β' τ τ' N) 2 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal ((polarConst d A 4 B * (K₄ / L) ^ (1 / (2 * N : ℝ))) ^ (2 * N)) := by
  set μ := (isingLaw T hd : Measure (ℕ → ℝ)) with hμ
  set s := τ ∘ τ' with hs
  have hsm : MeasurePreserving s μ μ := hτ.comp hτ'
  -- the untruncated chain in L⁴
  have h4 := eLpNorm_prod_le_law T hd (J := 2 * N) (by omega) (r := 4) (by norm_num) hB0
    (fun ℓ => chainFactor β₀ β' τ τ' ℓ) hF hsum
  have he : chainProd β₀ β' τ τ' N = fun x => ∏ ℓ : Fin (2 * N), chainFactor β₀ β' τ τ' ℓ x :=
    funext (chainProd_eq_prod β₀ β' τ τ' N)
  rw [← he] at h4
  have hc0m : AEStronglyMeasurable (chainProd β₀ β' τ τ' N) μ := by
    rw [he]; exact Finset.aestronglyMeasurable_fun_prod _ fun ℓ _ => hF ℓ
  -- the first copy carries the indicator
  have hβ0 : ∀ᵐ x ∂μ, ‖β x‖ ≤ ‖β₀ x‖ := hβ.mono fun x hx => hx.trans (by
    by_cases h : L < ‖β₀ x‖
    · rw [Set.indicator_of_mem (show x ∈ {x | L < ‖β₀ x‖} from h)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | L < ‖β₀ x‖} from h)]; exact norm_nonneg _)
  have hβ1 : ∀ᵐ x ∂μ, ‖β x‖ ≤ ‖β₀ x‖ / L * ‖β₀ x‖ := hβ.mono fun x hx => hx.trans (by
    by_cases h : L < ‖β₀ x‖
    · rw [Set.indicator_of_mem (show x ∈ {x | L < ‖β₀ x‖} from h)]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hL).2 h.le)
    · rw [Set.indicator_of_notMem (show x ∉ {x | L < ‖β₀ x‖} from h)]; positivity)
  have hk : ∀ k : ℕ, ∀ᵐ x ∂μ, ‖β (τ' (s^[k] x))‖ ≤ ‖β₀ (τ' (s^[k] x))‖ := fun k =>
    (hsm.iterate k).quasiMeasurePreserving.ae (hτ'.quasiMeasurePreserving.ae hβ0)
  have hpt : ∀ᵐ x ∂μ, ‖chainProd β β' τ τ' N x‖ ≤
      ‖β₀ (τ' x)‖ / L * ‖chainProd β₀ β' τ τ' N x‖ := by
    filter_upwards [ae_all_iff.2 hk, hτ'.quasiMeasurePreserving.ae hβ1] with x hx h1
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [chainProd, chainProd, Finset.prod_range_succ', Finset.prod_range_succ', norm_mul, norm_mul]
    simp only [Function.iterate_zero, id_eq, norm_mul]
    have htail : ‖∏ k ∈ Finset.range n, β' ((τ ∘ τ')^[k + 1] x) * β (τ' ((τ ∘ τ')^[k + 1] x))‖ ≤
        ‖∏ k ∈ Finset.range n, β' ((τ ∘ τ')^[k + 1] x) * β₀ (τ' ((τ ∘ τ')^[k + 1] x))‖ := by
      rw [norm_prod, norm_prod]
      refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hx (k + 1)) (norm_nonneg _)
    calc ‖∏ k ∈ Finset.range n, β' ((τ ∘ τ')^[k + 1] x) * β (τ' ((τ ∘ τ')^[k + 1] x))‖ *
          (‖β' x‖ * ‖β (τ' x)‖)
        ≤ ‖∏ k ∈ Finset.range n, β' ((τ ∘ τ')^[k + 1] x) * β₀ (τ' ((τ ∘ τ')^[k + 1] x))‖ *
          (‖β' x‖ * (‖β₀ (τ' x)‖ / L * ‖β₀ (τ' x)‖)) :=
        mul_le_mul htail (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by positivity)
          (norm_nonneg _)
      _ = _ := by ring
  -- Hölder 4, 4, 2
  have hgm : AEStronglyMeasurable (fun x => ‖β₀ (τ' x)‖ / L) μ :=
    (continuous_norm.div_const L).comp_aestronglyMeasurable (hβ₀m.comp_measurePreserving hτ')
  have hcm : AEStronglyMeasurable (chainProd β β' τ τ' N) μ := by
    rw [funext (chainProd_eq_prod β β' τ τ' N)]
    refine Finset.aestronglyMeasurable_fun_prod _ fun ℓ _ => ?_
    unfold chainFactor
    split_ifs with h
    · exact (hF ℓ).congr (Filter.Eventually.of_forall fun x => by simp [chainFactor, h])
    · exact (hβm.comp_measurePreserving (hτ'.comp (hsm.iterate _)))
  have := SlabInsertion.holderTriple_four_four_two
  have h42 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (fun (a : ℝ) (z : ℂ) => (a : ℂ) * z) 1 (by fun_prop) hgm hc0m
    (Filter.Eventually.of_forall fun x => by simp)
  have hmono : eLpNorm (chainProd β β' τ τ' N) 2 μ ≤
      eLpNorm (fun x => ((‖β₀ (τ' x)‖ / L : ℝ) : ℂ) * chainProd β₀ β' τ τ' N x) 2 μ :=
    eLpNorm_mono_ae hcm (hpt.mono fun x hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hx)
  have hg4 : eLpNorm (fun x => ‖β₀ (τ' x)‖ / L) 4 μ = ENNReal.ofReal L⁻¹ * eLpNorm β₀ 4 μ := by
    have : (fun x => ‖β₀ (τ' x)‖ / L) = L⁻¹ • fun x => ‖β₀ (τ' x)‖ := by
      funext x; simp [div_eq_inv_mul]
    rw [this, eLpNorm_const_smul, show (fun x => ‖β₀ (τ' x)‖) = fun x => ‖(β₀ ∘ τ') x‖ from rfl,
      eLpNorm_norm _ (hβ₀m.comp_measurePreserving hτ'),
      eLpNorm_comp_measurePreserving hβ₀m hτ', ← ofReal_norm,
      Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
  have hfin : eLpNorm (chainProd β β' τ τ' N) 2 μ ≤
      ENNReal.ofReal (K₄ / L * polarConst d A 4 B ^ (2 * N)) := by
    refine hmono.trans (h42.trans ?_)
    rw [ENNReal.coe_one, one_mul, hg4]
    calc ENNReal.ofReal L⁻¹ * eLpNorm β₀ 4 μ * eLpNorm (chainProd β₀ β' τ τ' N) 4 μ
        ≤ ENNReal.ofReal L⁻¹ * ENNReal.ofReal K₄ *
            ENNReal.ofReal (polarConst d A 4 B ^ (2 * N)) := by
          have h4' := h4.2
          rw [Nat.cast_ofNat] at h4'
          exact mul_le_mul' (mul_le_mul' le_rfl hβ₀4) h4'
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  refine ⟨lt_of_le_of_lt hfin ENNReal.ofReal_lt_top, hfin.trans (le_of_eq ?_)⟩
  congr 1
  have hM := polarConst_nonneg d A 4 hB0
  have hKL : 0 ≤ K₄ / L := div_nonneg hK₄ hL.le
  rw [mul_pow, ← Real.rpow_natCast ((K₄ / L) ^ (1 / (2 * N : ℝ))), ← Real.rpow_mul hKL]
  have hN0 : (2 * N : ℝ) ≠ 0 := by positivity
  rw [show (1 / (2 * N : ℝ)) * ((2 * N : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one]
  ring

end PolarLaw

end StatMech.Ising.Scaling.Law.Polar
