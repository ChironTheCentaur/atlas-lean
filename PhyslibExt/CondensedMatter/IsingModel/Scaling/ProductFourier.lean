/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzKernel
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WeightedDerivatives
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Weighted Fourier Transform in Many Points

For a Schwartz function `F` on `(ℝ^d)^k` let `prodTransform F = ρ_k² 𝓕(ρ_k² F)`, where
`ρ_k x = ∏ i, (1 + |x i|²)^(d + 1)`.

* `prodTransform_prod`: on a product `F x = ∏ i, f_i (x i)` it is the product of the one-point
  transforms `oneTransform (f_i)`.
* `norm_prodTransform_le`: it is bounded by `growthConst d k` times a Schwartz norm of `F` whose
  order `6 (d + 1) k` is linear in `k`.
* `growthConst_le`: `growthConst d k ≤ A^(k + 1) (k!)^(6 (d + 1))`.
-/

@[expose] public section

namespace StatMech.SchwartzKernel

open MeasureTheory Filter Topology SchwartzMap FourierTransform Finset Module
open scoped InnerProductSpace ENNReal ContDiff

variable {k d : ℕ}

/-- The Schwartz norm of order `p`: the largest of the seminorms `sup |x|^i |D^j F x|` with
`i, j ≤ p`. -/
noncomputable def schwartzNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ)
    (F : 𝓢(E, ℝ)) : ℝ :=
  ((Finset.Iic (p, p)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) F

lemma schwartzNorm_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ)
    (F : 𝓢(E, ℝ)) : 0 ≤ schwartzNorm p F := apply_nonneg _ _

/-! ## The weights -/

lemma wt_toLp (y : Fin d → ℝ) :
    wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) = (1 + ∑ a, y a ^ 2) ^ (d + 1) := by
  rw [wt, finrank_euclideanSpace_fin, EuclideanSpace.norm_sq_eq]
  simp

lemma bracket_pow (x : Fin k → Fin d → ℝ) (i : Fin k) :
    bracket x i ^ (d + 1) = wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (x i)) :=
  (wt_toLp (x i)).symm

/-- `∫ (1 + |y|²)^(-(d + 1)) dy`. -/
noncomputable def invWtMass (d : ℕ) : ℝ :=
  ∫ y : Fin d → ℝ, (wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y))⁻¹

lemma invWtMass_nonneg (d : ℕ) : 0 ≤ invWtMass d :=
  integral_nonneg fun _ => (inv_pos.mpr (wt_pos _)).le

lemma integrable_inv_wt_toLp : Integrable fun y : Fin d → ℝ =>
    (wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y))⁻¹ :=
  (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_of_integrable integrable_inv_wt

lemma integrable_prod_inv_wt : Integrable fun x : Fin k → Fin d → ℝ =>
    ∏ i, (wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (x i)))⁻¹ :=
  Integrable.fintype_prod (f := fun (_ : Fin k) (y : Fin d → ℝ) =>
    (wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y))⁻¹) fun _ => integrable_inv_wt_toLp

lemma integral_prod_inv_wt : ∫ x : Fin k → Fin d → ℝ,
    ∏ i, (wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (x i)))⁻¹ = invWtMass d ^ k := by
  have := integral_fintype_prod_volume_eq_pow (ι := Fin k) fun y : Fin d → ℝ =>
    (wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y))⁻¹
  rwa [Fintype.card_fin] at this

/-! ## The transform -/

/-- `F` times the square of the weight, as a complex function. -/
noncomputable def weighted (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) (x : Fin k → Fin d → ℝ) : ℂ :=
  (((∏ i, bracket x i ^ (2 * (d + 1))) * F x : ℝ) : ℂ)

/-- The pairing `∑ i, x i · ξ i`. -/
noncomputable def phase (k d : ℕ) :
    (Fin k → Fin d → ℝ) →L[ℝ] (Fin k → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  ∑ i, ∑ a, (coord i a).smulRight ((EuclideanSpace.proj (𝕜 := ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => EuclideanSpace ℝ (Fin d)) i))

lemma phase_apply (x : Fin k → Fin d → ℝ) (ξ : Fin k → EuclideanSpace ℝ (Fin d)) :
    phase k d x ξ = ∑ i, ∑ a, x i a * ξ i a := by
  simp [phase, coord_apply]

/-- The Fourier transform of `weighted F`. -/
noncomputable def prodFourier (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) :
    (Fin k → EuclideanSpace ℝ (Fin d)) → ℂ :=
  VectorFourier.fourierIntegral 𝐞 volume (phase k d).toLinearMap₁₂ (weighted F)

/-- `ρ_k² 𝓕(ρ_k² F)`. -/
noncomputable def prodTransform (F : 𝓢(Fin k → Fin d → ℝ, ℝ))
    (ξ : Fin k → EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((∏ i, wt _ (ξ i) ^ 2 : ℝ) : ℂ) * prodFourier F ξ

/-! ## Bounds for the derivatives -/

/-- The constant in the bound for the derivatives of `weighted F`. -/
noncomputable def derivConst (d k : ℕ) : ℝ :=
  ((d + 1) * ((4 * (d + 1) * k : ℕ) + 1) ^ 2 : ℝ) ^ (3 * (d + 1) * k) * 2 ^ (6 * (d + 1) * k)

lemma derivConst_nonneg (d k : ℕ) : 0 ≤ derivConst d k := by unfold derivConst; positivity

lemma contDiff_weighted (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) : ContDiff ℝ ∞ (weighted F) := by
  have h : DerivLE 0 (0 : Fin k → Fin d → ℝ) ‖iteratedFDeriv ℝ 0 (⇑F) 0‖ F :=
    ⟨F.smooth _, fun i hi => by rw [Nat.le_zero.mp hi]⟩
  exact Complex.ofRealCLM.contDiff.comp (h.weight_mul (2 * (d + 1))).1

lemma norm_iteratedFDeriv_weighted_le (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) {j : ℕ}
    (hj : j ≤ 4 * (d + 1) * k) (x : Fin k → Fin d → ℝ) :
    ‖iteratedFDeriv ℝ j (weighted F) x‖ ≤
      derivConst d k * schwartzNorm (6 * (d + 1) * k) F *
        ∏ i, (wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (x i)))⁻¹ := by
  set n := 4 * (d + 1) * k with hn
  set p := 6 * (d + 1) * k with hp
  set S := schwartzNorm p F
  have hS : 0 ≤ S := schwartzNorm_nonneg _ _
  have hr : 0 < 1 + ‖x‖ := by positivity
  have hnp : n ≤ p := by rw [hn, hp]; gcongr; norm_num
  have h1 : DerivLE n x (2 ^ p * S / (1 + ‖x‖) ^ p) F := ⟨F.smooth _, fun i hi => by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, p)) le_rfl (hi.trans hnp) F x⟩
  have h2 := h1.weight_mul (2 * (d + 1))
  have h3 : ‖iteratedFDeriv ℝ j (weighted F) x‖ ≤
      (1 + d * (‖x‖ + n) ^ 2) ^ (2 * (d + 1) * k) * (2 ^ p * S / (1 + ‖x‖) ^ p) := by
    have := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (x := x) h2.1.contDiffAt
      (i := j) (by exact_mod_cast le_top)
    exact this.trans_le (h2.2 j hj)
  -- one factor for all the brackets
  set R : ℝ := (d + 1) * ((n : ℝ) + 1) ^ 2 * (1 + ‖x‖) ^ 2 with hR
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h4 : 1 + (d : ℝ) * (‖x‖ + n) ^ 2 ≤ R := by
    have a1 : ‖x‖ + n ≤ (n + 1) * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
    have a2 : (‖x‖ + n) ^ 2 ≤ ((n + 1) * (1 + ‖x‖)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) a1 2
    have a3 : 1 ≤ ((n + 1) * (1 + ‖x‖)) ^ 2 :=
      one_le_pow₀ (by nlinarith [norm_nonneg x])
    rw [hR, mul_assoc, ← mul_pow]
    nlinarith
  have h5 : ∀ i, bracket x i ≤ R := fun i => by
    refine (bracket_le x i).trans (le_trans ?_ h4)
    gcongr
    linarith
  have hw : ∏ i, wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (x i)) ≤ R ^ ((d + 1) * k) := by
    calc _ = ∏ i, bracket x i ^ (d + 1) := prod_congr rfl fun i _ => (bracket_pow x i).symm
      _ ≤ ∏ _i : Fin k, R ^ (d + 1) := prod_le_prod₀
          (fun i _ => pow_nonneg (zero_le_one.trans (one_le_bracket x i)) _) fun i _ =>
          pow_le_pow_left₀ (zero_le_one.trans (one_le_bracket x i)) (h5 i) _
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, pow_mul]
  have hw0 : 0 < ∏ i, wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (x i)) :=
    prod_pos fun i _ => wt_pos _
  rw [prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hw0]
  have hR0 : 0 ≤ R := by positivity
  calc _ ≤ R ^ (2 * (d + 1) * k) * (2 ^ p * S / (1 + ‖x‖) ^ p) * R ^ ((d + 1) * k) := by
        refine mul_le_mul (h3.trans ?_) hw hw0.le (by positivity)
        gcongr
    _ = R ^ (3 * (d + 1) * k) * (2 ^ p * S / (1 + ‖x‖) ^ p) := by
        rw [show 3 * (d + 1) * k = 2 * (d + 1) * k + (d + 1) * k by ring, pow_add]; ring
    _ = derivConst d k * S := by
        rw [hR, mul_pow, ← pow_mul (1 + ‖x‖), show 2 * (3 * (d + 1) * k) = p by rw [hp]; ring,
          derivConst, ← hn, ← hp]
        field_simp

lemma integrable_iteratedFDeriv_weighted (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) {j : ℕ}
    (hj : j ≤ 4 * (d + 1) * k) : Integrable (iteratedFDeriv ℝ j (weighted F)) :=
  (integrable_prod_inv_wt.const_mul _).mono'
    ((contDiff_weighted F).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_iteratedFDeriv_weighted_le F hj x)

lemma integral_iteratedFDeriv_weighted_le (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) {j : ℕ}
    (hj : j ≤ 4 * (d + 1) * k) : ∫ x, ‖iteratedFDeriv ℝ j (weighted F) x‖ ≤
      derivConst d k * schwartzNorm (6 * (d + 1) * k) F * invWtMass d ^ k := by
  rw [← integral_prod_inv_wt, ← integral_const_mul]
  exact integral_mono (integrable_iteratedFDeriv_weighted F hj).norm
    (integrable_prod_inv_wt.const_mul _) fun x => norm_iteratedFDeriv_weighted_le F hj x

lemma integrable_weighted (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) : Integrable (weighted F) := by
  refine (integrable_iteratedFDeriv_weighted F (Nat.zero_le _)).norm.mono'
    (contDiff_weighted F).continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_iteratedFDeriv_zero]

/-! ## Bounds for the transform -/

/-- The constant in the bound for `prodTransform`. -/
noncomputable def growthConst (d k : ℕ) : ℝ :=
  (d + 1 : ℝ) ^ (2 * (d + 1) * k) * (2 ^ (4 * (d + 1) * k) * ((4 * (d + 1) * k : ℕ) + 1)) *
    (derivConst d k * invWtMass d ^ k)

lemma growthConst_nonneg (d k : ℕ) : 0 ≤ growthConst d k := by
  have := derivConst_nonneg d k
  have := invWtMass_nonneg d
  unfold growthConst; positivity

lemma continuous_phase : Continuous fun p : (Fin k → Fin d → ℝ) ×
    (Fin k → EuclideanSpace ℝ (Fin d)) => (phase k d).toLinearMap₁₂ p.1 p.2 :=
  ((phase k d).continuous.comp continuous_fst).clm_apply continuous_snd

lemma continuous_prodFourier (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) : Continuous (prodFourier F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_phase
    (integrable_weighted F)

lemma continuous_prodTransform (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) : Continuous (prodTransform F) := by
  unfold prodTransform
  refine (Complex.continuous_ofReal.comp ?_).mul (continuous_prodFourier F)
  exact continuous_finsetProd _ fun i _ => (continuous_wt.comp (continuous_apply i)).pow 2

/-- **The transform is bounded by a Schwartz norm.** -/
theorem norm_prodTransform_le (F : 𝓢(Fin k → Fin d → ℝ, ℝ))
    (ξ : Fin k → EuclideanSpace ℝ (Fin d)) :
    ‖prodTransform F ξ‖ ≤ growthConst d k * schwartzNorm (6 * (d + 1) * k) F := by
  set n := 4 * (d + 1) * k with hn
  set S := schwartzNorm (6 * (d + 1) * k) F
  have hS : 0 ≤ S := schwartzNorm_nonneg _ _
  set M := derivConst d k * S * invWtMass d ^ k with hM
  have hM0 : 0 ≤ M := by
    have := derivConst_nonneg d k
    have := invWtMass_nonneg d
    positivity
  -- the Fourier transform, and its product with powers of a coordinate
  have h0 : ‖prodFourier F ξ‖ ≤ M := by
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
    have := integral_iteratedFDeriv_weighted_le F (Nat.zero_le _)
    simpa only [norm_iteratedFDeriv_zero] using this
  have h1 : ∀ i a, |ξ i a| ^ n * ‖prodFourier F ξ‖ ≤ 2 ^ n * (n + 1) * M := fun i a => by
    have h2 := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (L := phase k d)
      (μ := (volume : Measure (Fin k → Fin d → ℝ))) (K := 0) (N := n) (f := weighted F)
      ((contDiff_weighted F).of_le (by exact_mod_cast le_top)) (fun l j hl hj => by
        have hl0 : l = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hl
        subst hl0
        simp only [pow_zero, one_mul]
        exact (integrable_iteratedFDeriv_weighted F (by exact_mod_cast hj)).norm)
      (k := 0) (n := n) le_rfl le_rfl (Pi.single i (Pi.single a 1)) ξ
    have h3 : phase k d (Pi.single i (Pi.single a 1)) ξ = ξ i a := by
      rw [phase_apply, sum_eq_single i, sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have h4 : ‖(Pi.single i (Pi.single a 1) : Fin k → Fin d → ℝ)‖ ≤ 1 := by
      rw [Pi.norm_single, Pi.norm_single, norm_one]
    rw [h3, norm_iteratedFDeriv_zero] at h2
    refine h2.trans ?_
    simp only [pow_zero, mul_one, zero_add, Nat.cast_zero, mul_zero, sum_product, sum_range_one,
      one_mul]
    have h5 : ∑ j ∈ range (n + 1), ∫ x, ‖iteratedFDeriv ℝ j (weighted F) x‖ ≤ (n + 1) * M := by
      refine (sum_le_sum fun j hj => integral_iteratedFDeriv_weighted_le F
        (Nat.lt_succ_iff.mp (mem_range.mp hj))).trans_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]
    have h6 : 0 ≤ ∑ j ∈ range (n + 1), ∫ x, ‖iteratedFDeriv ℝ j (weighted F) x‖ :=
      sum_nonneg fun j _ => integral_nonneg fun _ => norm_nonneg _
    calc _ ≤ 1 ^ n * 2 ^ n * ((n + 1) * M) := by gcongr
      _ = _ := by ring
  -- the weight
  let z : Fin k → Fin d → ℝ := fun i a => ξ i a
  have hz : ∀ i, wt _ (ξ i) ^ 2 = bracket z i ^ (2 * (d + 1)) := fun i => by
    rw [mul_comm 2, pow_mul, bracket_pow]
  have hprod : ∀ {t : ℝ}, 0 ≤ t → ‖z‖ ≤ t → 1 ≤ t →
      ∏ i, wt _ (ξ i) ^ 2 ≤ (d + 1 : ℝ) ^ (2 * (d + 1) * k) * t ^ n := fun {t} ht hzt ht1 => by
    calc _ = ∏ i, bracket z i ^ (2 * (d + 1)) := prod_congr rfl fun i _ => hz i
      _ ≤ ∏ _i : Fin k, ((d + 1) * t ^ 2) ^ (2 * (d + 1)) := prod_le_prod₀
          (fun i _ => pow_nonneg (zero_le_one.trans (one_le_bracket z i)) _) fun i _ => by
          refine pow_le_pow_left₀ (zero_le_one.trans (one_le_bracket z i)) ?_ _
          refine (bracket_le z i).trans ?_
          have a1 : ‖z‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzt 2
          have a2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
          have a3 : (d : ℝ) * ‖z‖ ^ 2 ≤ d * t ^ 2 := mul_le_mul_of_nonneg_left a1 d.cast_nonneg
          linarith
      _ = _ := by
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_pow, ← pow_mul, hn]
          congr 2; ring
  have hwn : 0 ≤ ∏ i, wt _ (ξ i) ^ 2 := prod_nonneg fun i _ => sq_nonneg _
  have key : (∏ i, wt _ (ξ i) ^ 2) * ‖prodFourier F ξ‖ ≤
      (d + 1 : ℝ) ^ (2 * (d + 1) * k) * (2 ^ n * (n + 1) * M) := by
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    rcases le_total ‖z‖ 1 with h | h
    · have h7 := hprod zero_le_one h le_rfl
      rw [one_pow, mul_one] at h7
      refine mul_le_mul h7 (h0.trans ?_) (norm_nonneg _) (by positivity)
      refine le_mul_of_one_le_left hM0 ?_
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · obtain ⟨i, a, hia⟩ : ∃ i a, ‖z‖ ≤ |ξ i a| := by
        by_contra hcon
        push Not at hcon
        have hz0 : 0 < ‖z‖ := one_pos.trans_le h
        exact lt_irrefl _ ((pi_norm_lt_iff hz0).mpr fun i =>
          (pi_norm_lt_iff hz0).mpr fun a => hcon i a)
      refine (mul_le_mul_of_nonneg_right (hprod (abs_nonneg _) hia (h.trans hia))
        (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 i a) (by positivity)
  rw [prodTransform, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwn]
  refine key.trans_eq ?_
  rw [growthConst, hM]; ring

/-- The constant grows at most like a power of `k!`. -/
theorem growthConst_le (d : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ,
    growthConst d k ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ (6 * (d + 1)) := by
  set N := d + 1 with hN
  set I := invWtMass d + 1 with hI
  have hI0 := invWtMass_nonneg d
  have hI1 : 1 ≤ I := by linarith
  set e := Real.exp 1
  have he : 1 ≤ e := Real.one_le_exp zero_le_one
  let B : ℝ := (d + 1 : ℝ) ^ (5 * N) * 2 ^ (10 * N) * e ^ (4 * N) * I * e ^ (4 * N * (6 * N))
  have hd1 : (1 : ℝ) ≤ d + 1 := by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
  have hB : 1 ≤ B := by
    have a1 : 1 ≤ (d + 1 : ℝ) ^ (5 * N) := one_le_pow₀ hd1
    have a2 : (1 : ℝ) ≤ 2 ^ (10 * N) := one_le_pow₀ one_le_two
    have a3 : 1 ≤ e ^ (4 * N) := one_le_pow₀ he
    have a4 : 1 ≤ e ^ (4 * N * (6 * N)) := one_le_pow₀ he
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3) hI1) a4
  have hE : 1 ≤ e ^ (6 * N) := one_le_pow₀ he
  refine ⟨B * e ^ (6 * N), one_le_mul_of_one_le_of_one_le hB hE, fun k => ?_⟩
  set n := 4 * N * k with hn
  have h1 : (n : ℝ) + 1 ≤ e ^ n := by
    rw [← Real.exp_nat_mul, mul_one]; exact Real.add_one_le_exp _
  have h2 : ((n : ℝ) + 1) ^ k ≤ e ^ (n + 1) * k.factorial := by
    have := Real.pow_div_factorial_le_exp ((n : ℝ) + 1) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at this
    refine this.trans_eq ?_
    rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
  have h3 : invWtMass d ^ k ≤ I ^ k := pow_le_pow_left₀ hI0 (by linarith) k
  calc growthConst d k = (d + 1 : ℝ) ^ (5 * N * k) * 2 ^ (10 * N * k) * (n + 1) * invWtMass d ^ k *
        (((n : ℝ) + 1) ^ k) ^ (6 * N) := by
        rw [growthConst, derivConst, ← hN, ← hn, mul_pow, ← pow_mul, ← pow_mul,
          show 5 * N * k = 2 * N * k + 3 * N * k by ring, pow_add,
          show 10 * N * k = n + 6 * N * k by rw [hn]; ring, pow_add,
          show k * (6 * N) = 2 * (3 * N * k) by ring]
        ring
    _ ≤ (d + 1 : ℝ) ^ (5 * N * k) * 2 ^ (10 * N * k) * e ^ n * I ^ k *
        (e ^ (n + 1) * k.factorial) ^ (6 * N) := by gcongr
    _ = B ^ k * e ^ (6 * N) * (k.factorial : ℝ) ^ (6 * N) := by
        simp only [B, mul_pow, ← pow_mul, hn, pow_add, pow_one]
        ring
    _ ≤ (B * e ^ (6 * N)) ^ (k + 1) * (k.factorial : ℝ) ^ (6 * N) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [mul_pow B (e ^ (6 * N)) (k + 1)]
        exact mul_le_mul (pow_le_pow_right₀ hB (Nat.le_succ k))
          (le_self_pow₀ hE (Nat.succ_ne_zero k)) (by positivity) (by positivity)

end StatMech.SchwartzKernel
