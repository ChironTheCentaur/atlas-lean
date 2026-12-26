/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugePot3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# MS8a-G1b: the `L²` side of the finite gauge

For `H ∈ L¹ ∩ L²` and a finite set `S` of scales, `G_j := H_j − ∂_j ψ_S` has Fourier transform
`Ĥ_j − ξ_j (ξ·Ĥ) Φ_S / |ξ|²` with `Φ_S = Σ_{k∈S} φ(2^{-k} ·)` (`fourier_habGsub`), so by Plancherel

`∫ Σ_j |H_j − ∂_j ψ_S|² ≤ 2 ∫ |Ĥ_⊥|² + 2 ∫ (1 − Φ_S)² |Ĥ|²` (`lintegral_habGsub_le`),

and along the symmetric scale sets `habS n = {-n, …, n}` the second term tends to `0`
(`tendsto_habTail`): `Φ_n(ξ) = β(2^{-n} ξ) − β(2^{n+1} ξ) → 1` for `ξ ≠ 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Real Topology
open scoped ENNReal LineDeriv SchwartzMap FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-! ## 1. The pieces are in `L¹ ∩ L²` -/

theorem norm_convK_le_of_bound {K f : R3 → ℂ} (hf : Integrable f) {M : ℝ}
    (hK : ∀ z, ‖K z‖ ≤ M) (a : R3) : ‖convK K f a‖ ≤ M * ∫ z, ‖f z‖ := by
  calc ‖convK K f a‖ ≤ ∫ z, ‖K z * f (a - z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * ‖f (a - z)‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((hf.comp_sub_left a).norm.const_mul M) (Eventually.of_forall fun z => by
            show ‖K z * f (a - z)‖ ≤ M * ‖f (a - z)‖
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK z) (norm_nonneg _))
    _ = M * ∫ z, ‖f z‖ := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun z => ‖f z‖)]

theorem memLp_two_of_bound {g : R3 → ℂ} (hg : Integrable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    MemLp g 2 := by
  rw [memLp_two_iff_integrable_sq_norm hg.1]
  refine (hg.norm.const_mul C).mono' (hg.1.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem integrable_convK_dil (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) : Integrable (convK (dil N κ) f) :=
  integrable_convK (integrable_dilS κ hN) hf

theorem memLp_convK_dil (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) : MemLp (convK (dil N κ) f) 2 :=
  memLp_two_of_bound (integrable_convK_dil κ hN hf)
    (norm_convK_le_of_bound hf (norm_dil_le hN (fun x => κ.norm_le_seminorm ℝ x)))

theorem rzT_eq_sum (K : 𝓢(R3, ℂ)) (S : Finset ℤ) (f : R3 → ℂ) :
    rzT K S f = fun a => ∑ k ∈ S, convK (dil ((2 : ℝ) ^ k) K) f a := rfl

theorem integrable_rzT (K : 𝓢(R3, ℂ)) (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) :
    Integrable (rzT K S f) := by
  rw [rzT_eq_sum]
  exact integrable_finsetSum S fun k _ =>
    integrable_convK_dil K (zpow_pos (by norm_num : (0 : ℝ) < 2) k) hf

theorem memLp_rzT (K : 𝓢(R3, ℂ)) (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) :
    MemLp (rzT K S f) 2 := by
  rw [rzT_eq_sum]
  exact memLp_finsetSum S fun k _ =>
    memLp_convK_dil K (zpow_pos (by norm_num : (0 : ℝ) < 2) k) hf

/-- The gauged component `G_j = H_j − ∂_j ψ_S`. -/
def habGsub (S : Finset ℤ) (H : Fin 3 → R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  H j x - ∑ l, rzT (lpK j l) S (H l) x

theorem habGsub_eq (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (j : Fin 3) (x : R3) : habGsub S H j x = H j x - pd j (habPsiC S H) x := by
  rw [habGsub, pd_habPsiC S hH]

theorem integrable_habGsub (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (j : Fin 3) : Integrable (habGsub S H j) :=
  (hH j).sub (integrable_finsetSum _ fun l _ => integrable_rzT _ S (hH l))

theorem memLp_habGsub (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (hH2 : ∀ l, MemLp (H l) 2) (j : Fin 3) : MemLp (habGsub S H j) 2 :=
  (hH2 j).sub (memLp_finsetSum _ fun l _ => memLp_rzT _ S (hH l))

/-! ## 2. The Fourier side -/

/-- The dyadic partial sum `Φ_S ξ = Σ_{k∈S} φ(2^{-k} ξ)`. -/
def habPhiS (S : Finset ℤ) (ξ : R3) : ℝ := ∑ k ∈ S, lpPhi (((2 : ℝ) ^ k)⁻¹ • ξ)

/-- The projection coefficient `ξ_j ξ_l / |ξ|²`. -/
def habP (ξ : R3) (j l : Fin 3) : ℝ := ξ j * ξ l / ‖ξ‖ ^ 2

theorem fourier_sub_eq {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : R3) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

theorem fourier_sum_eq {ι : Type*} (s : Finset ι) {f : ι → R3 → ℂ} (hf : ∀ i, Integrable (f i))
    (ξ : R3) : 𝓕 (fun x => ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, 𝓕 (f i) ξ := by
  simp only [Real.fourier_eq, Finset.smul_sum]
  exact integral_finsetSum _ fun i _ => (Real.fourierIntegral_convergent_iff ξ).2 (hf i)

theorem fourier_habGsub (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (j : Fin 3) (ξ : R3) :
    𝓕 (habGsub S H j) ξ =
      𝓕 (H j) ξ - ∑ l, ((habP ξ j l : ℝ) : ℂ) * (habPhiS S ξ : ℂ) * 𝓕 (H l) ξ := by
  have h1 : Integrable (fun x => ∑ l, rzT (lpK j l) S (H l) x) :=
    integrable_finsetSum _ fun l _ => integrable_rzT _ S (hH l)
  rw [show habGsub S H j = fun x => H j x - ∑ l, rzT (lpK j l) S (H l) x from rfl,
    fourier_sub_eq (hH j) h1, fourier_sum_eq _ (fun l => integrable_rzT _ S (hH l))]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fourier_rzT_lpK j l S (hH l), habP, habPhiS]
  push_cast
  rfl

/-! ## 3. The pointwise bound -/

/-- `|Ĥ_⊥|² = Σ_j |a_j − Σ_l (ξ_j ξ_l/|ξ|²) a_l|²`. -/
def habPerpSq (a : Fin 3 → ℂ) (ξ : R3) : ℝ :=
  ∑ j, ‖a j - ∑ l, ((habP ξ j l : ℝ) : ℂ) * a l‖ ^ 2

theorem norm_sum_mul_le_sq (a : Fin 3 → ℂ) (ξ : R3) :
    ‖∑ l, ((ξ l : ℝ) : ℂ) * a l‖ ^ 2 ≤ ‖ξ‖ ^ 2 * ∑ l, ‖a l‖ ^ 2 := by
  have h1 : ‖∑ l, ((ξ l : ℝ) : ℂ) * a l‖ ≤ ∑ l, |ξ l| * ‖a l‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => |ξ l|) (fun l => ‖a l‖)
  have h3 : ‖ξ‖ ^ 2 = ∑ l, |ξ l| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  calc ‖∑ l, ((ξ l : ℝ) : ℂ) * a l‖ ^ 2 ≤ (∑ l, |ξ l| * ‖a l‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by rw [h3]; exact h2

theorem sum_norm_par_le (a : Fin 3 → ℂ) (ξ : R3) :
    ∑ j, ‖∑ l, ((habP ξ j l : ℝ) : ℂ) * a l‖ ^ 2 ≤ ∑ l, ‖a l‖ ^ 2 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [habP]; positivity
  have hn : 0 < ‖ξ‖ ^ 2 := by positivity
  set p : ℂ := (∑ l, ((ξ l : ℝ) : ℂ) * a l) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)
  have hpar : ∀ j, ∑ l, ((habP ξ j l : ℝ) : ℂ) * a l = ((ξ j : ℝ) : ℂ) * p := by
    intro j
    simp only [p, habP, mul_div_assoc', Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  simp_rw [hpar, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.sum_mul]
  have h3 : ∑ j, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [h3]
  have hp : ‖p‖ ^ 2 = ‖∑ l, ((ξ l : ℝ) : ℂ) * a l‖ ^ 2 / (‖ξ‖ ^ 2) ^ 2 := by
    simp only [p, norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le, div_pow]
  rw [hp, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc ‖ξ‖ ^ 2 * ‖∑ l, ((ξ l : ℝ) : ℂ) * a l‖ ^ 2
      ≤ ‖ξ‖ ^ 2 * (‖ξ‖ ^ 2 * ∑ l, ‖a l‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_sum_mul_le_sq a ξ) hn.le
    _ = _ := by ring

/-- **Pointwise**: `Σ_j |a_j − Φ (P a)_j|² ≤ 2 |a_⊥|² + 2 (1 − Φ)² |a|²`. -/
theorem sum_norm_sub_phi_le (a : Fin 3 → ℂ) (ξ : R3) (c : ℝ) :
    ∑ j, ‖a j - ∑ l, ((habP ξ j l : ℝ) : ℂ) * (c : ℂ) * a l‖ ^ 2 ≤
      2 * habPerpSq a ξ + 2 * ((1 - c) ^ 2 * ∑ l, ‖a l‖ ^ 2) := by
  have hsplit : ∀ j, a j - ∑ l, ((habP ξ j l : ℝ) : ℂ) * (c : ℂ) * a l =
      (a j - ∑ l, ((habP ξ j l : ℝ) : ℂ) * a l) +
        (((1 - c : ℝ) : ℂ) * ∑ l, ((habP ξ j l : ℝ) : ℂ) * a l) := by
    intro j
    rw [Finset.mul_sum]
    simp only [mul_assoc]
    have : ∀ l, ((habP ξ j l : ℝ) : ℂ) * ((c : ℂ) * a l) =
        ((habP ξ j l : ℝ) : ℂ) * a l - ((1 - c : ℝ) : ℂ) * (((habP ξ j l : ℝ) : ℂ) * a l) := by
      intro l; push_cast; ring
    simp only [this, Finset.sum_sub_distrib]
    ring
  have hb : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    have := norm_add_le x y
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x + y), sq_nonneg (‖x‖ - ‖y‖)]
  calc ∑ j, ‖a j - ∑ l, ((habP ξ j l : ℝ) : ℂ) * (c : ℂ) * a l‖ ^ 2
      ≤ ∑ j, (2 * ‖a j - ∑ l, ((habP ξ j l : ℝ) : ℂ) * a l‖ ^ 2 +
          2 * ((1 - c) ^ 2 * ‖∑ l, ((habP ξ j l : ℝ) : ℂ) * a l‖ ^ 2)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hsplit j]
        refine (hb _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    _ = 2 * habPerpSq a ξ + 2 * ((1 - c) ^ 2 * ∑ j, ‖∑ l, ((habP ξ j l : ℝ) : ℂ) * a l‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          habPerpSq]
    _ ≤ _ := by
        have := sum_norm_par_le a ξ
        have h2 : (0:ℝ) ≤ (1 - c) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left this h2]

/-! ## 4. Plancherel -/

theorem continuous_fourier_of_integrable {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

theorem measurable_habP (j l : Fin 3) : Measurable fun ξ : R3 => habP ξ j l := by
  unfold habP
  exact (((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.measurable).mul
    ((EuclideanSpace.proj l : R3 →L[ℝ] ℝ).continuous.measurable)).div
    (continuous_norm.measurable.pow_const 2)

theorem measurable_habPerpSq {F : Fin 3 → R3 → ℂ} (hF : ∀ l, Measurable (F l)) :
    Measurable fun ξ => habPerpSq (fun l => F l ξ) ξ := by
  unfold habPerpSq
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  refine (((hF j).sub (Finset.measurable_fun_sum _ fun l _ => ?_)).norm).pow_const 2
  exact (Complex.measurable_ofReal.comp (measurable_habP j l)).mul (hF l)

theorem lintegral_sq_eq_fourier {g : R3 → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 = ∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ 2 := by
  have hF2 := memLp_two_fourier hg1 hg2
  have e : ∀ {f : R3 → ℂ}, MemLp f 2 → ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
    intro f hf
    rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
      (Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e hg2, e hF2, integral_norm_sq_fourier_eq hg1 hg2]

/-- **The `L²` bound for the finite gauge.** -/
theorem lintegral_habGsub_le (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (hH2 : ∀ l, MemLp (H l) 2) :
    ∫⁻ x, ∑ j, ‖habGsub S H j x‖ₑ ^ 2 ≤
      2 * (∫⁻ ξ, ENNReal.ofReal (habPerpSq (fun l => 𝓕 (H l) ξ) ξ)) +
        2 * ∫⁻ ξ, ENNReal.ofReal ((1 - habPhiS S ξ) ^ 2 * ∑ l, ‖𝓕 (H l) ξ‖ ^ 2) := by
  have hFm : ∀ l, Measurable (𝓕 (H l)) := fun l =>
    (continuous_fourier_of_integrable (hH l)).measurable
  rw [lintegral_finsetSum' _ fun j _ =>
    (integrable_habGsub S hH j).1.aemeasurable.eNorm.pow_const 2]
  simp_rw [fun j => lintegral_sq_eq_fourier (integrable_habGsub S hH j)
    (memLp_habGsub S hH hH2 j)]
  rw [← lintegral_finsetSum' _ fun j _ => ((continuous_fourier_of_integrable
    (integrable_habGsub S hH j)).measurable.eNorm.pow_const 2).aemeasurable]
  have hpt : ∀ ξ, ∑ j, ‖𝓕 (habGsub S H j) ξ‖ₑ ^ 2 ≤
      2 * ENNReal.ofReal (habPerpSq (fun l => 𝓕 (H l) ξ) ξ) +
        2 * ENNReal.ofReal ((1 - habPhiS S ξ) ^ 2 * ∑ l, ‖𝓕 (H l) ξ‖ ^ 2) := by
    intro ξ
    simp_rw [fourier_habGsub S hH, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    have h0 : 0 ≤ habPerpSq (fun l => 𝓕 (H l) ξ) ξ := by unfold habPerpSq; positivity
    have h1 : 0 ≤ (1 - habPhiS S ξ) ^ 2 * ∑ l, ‖𝓕 (H l) ξ‖ ^ 2 := by positivity
    have := sum_norm_sub_phi_le (fun l => 𝓕 (H l) ξ) ξ (habPhiS S ξ)
    refine (ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using this)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left (((measurable_habPerpSq hFm).ennreal_ofReal).const_mul _),
    lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]

/-! ## 5. The tail along symmetric dyadic windows -/

/-- The scale window `S_n = {-n, …, n}`. -/
def habS (n : ℕ) : Finset ℤ := (Finset.range (2 * n + 1)).image fun j : ℕ => (j : ℤ) - n

theorem habPhiS_habS (n : ℕ) (ξ : R3) :
    habPhiS (habS n) ξ =
      lpBumpC (((2 : ℝ) ^ (-(n : ℤ))) • ξ) - lpBumpC (((2 : ℝ) ^ ((n : ℤ) + 1)) • ξ) := by
  rw [habPhiS, habS, Finset.sum_image (fun a _ b _ h => by exact_mod_cast sub_left_injective h)]
  have := sum_lpPhi_range (n : ℤ) (2 * n + 1) ξ
  have e1 : (-(((2 * n + 1 : ℕ) : ℤ) - 1 - (n : ℤ))) = -(n : ℤ) := by push_cast; ring
  rw [e1] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zpow_neg]

theorem lpBumpC_nonneg (ξ : R3) : 0 ≤ lpBumpC ξ := lpBumpC.nonneg

theorem lpBumpC_le_one (ξ : R3) : lpBumpC ξ ≤ 1 := lpBumpC.le_one

theorem sq_one_sub_habPhiS_le (n : ℕ) (ξ : R3) : (1 - habPhiS (habS n) ξ) ^ 2 ≤ 4 := by
  rw [habPhiS_habS]
  have := lpBumpC_nonneg (((2 : ℝ) ^ (-(n : ℤ))) • ξ)
  have := lpBumpC_le_one (((2 : ℝ) ^ (-(n : ℤ))) • ξ)
  have := lpBumpC_nonneg (((2 : ℝ) ^ ((n : ℤ) + 1)) • ξ)
  have := lpBumpC_le_one (((2 : ℝ) ^ ((n : ℤ) + 1)) • ξ)
  nlinarith

theorem tendsto_habPhiS {ξ : R3} (hξ : ξ ≠ 0) :
    Tendsto (fun n : ℕ => habPhiS (habS n) ξ) atTop (𝓝 1) := by
  simp only [habPhiS_habS]
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    simp only [zpow_neg, zpow_natCast]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hA : Tendsto (fun n : ℕ => lpBumpC (((2 : ℝ) ^ (-(n : ℤ))) • ξ)) atTop (𝓝 1) := by
    have hc : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (-(n : ℤ))) • ξ) atTop (𝓝 0) := by
      simpa using h2.smul_const ξ
    have := (lpBumpC.continuous.tendsto 0).comp hc
    rwa [lpBumpC.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_self]; exact lpBumpC.rIn_pos.le)] at this
  have hB : ∀ᶠ n : ℕ in atTop, lpBumpC (((2 : ℝ) ^ ((n : ℤ) + 1)) • ξ) = 0 := by
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    filter_upwards [ht.eventually_ge_atTop (2 / ‖ξ‖)] with n hn
    refine lpBumpC.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      zpow_add₀ two_ne_zero, zpow_natCast, zpow_one]
    change 2 ≤ 2 ^ n * 2 * ‖ξ‖
    have := (div_le_iff₀ hpos).1 hn
    nlinarith
  have := hA.sub (tendsto_const_nhds.congr' (hB.mono fun n hn => hn.symm))
  simpa using this

theorem continuous_habPhiS (S : Finset ℤ) : Continuous (habPhiS S) := by
  unfold habPhiS
  exact continuous_finsetSum _ fun k _ =>
    contDiff_lpPhi.continuous.comp (continuous_const_smul _)

theorem lintegral_sum_fourier_sq_ne_top {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (hH2 : ∀ l, MemLp (H l) 2) :
    ∫⁻ ξ, ENNReal.ofReal (∑ l, ‖𝓕 (H l) ξ‖ ^ 2) ≠ (⊤ : ℝ≥0∞) := by
  have hFm : ∀ l, Measurable (𝓕 (H l)) := fun l =>
    (continuous_fourier_of_integrable (hH l)).measurable
  have e : ∀ ξ, ENNReal.ofReal (∑ l, ‖𝓕 (H l) ξ‖ ^ 2) = ∑ l, ‖𝓕 (H l) ξ‖ₑ ^ 2 := by
    intro ξ
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [e]
  rw [lintegral_finsetSum _ fun l _ => ((hFm l).eNorm.pow_const 2)]
  refine (ENNReal.sum_lt_top.2 fun l _ => ?_).ne
  rw [← lintegral_sq_eq_fourier (hH l) (hH2 l)]
  have hi := ((memLp_two_iff_integrable_sq_norm (hH2 l).aestronglyMeasurable).1 (hH2 l)).2
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hi
  rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The tail tends to zero** along the windows `S_n = {-n, …, n}`. -/
theorem tendsto_habTail {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (hH2 : ∀ l, MemLp (H l) 2) :
    Tendsto (fun n : ℕ =>
      ∫⁻ ξ, ENNReal.ofReal ((1 - habPhiS (habS n) ξ) ^ 2 * ∑ l, ‖𝓕 (H l) ξ‖ ^ 2))
      atTop (𝓝 0) := by
  have hFm : ∀ l, Measurable (𝓕 (H l)) := fun l =>
    (continuous_fourier_of_integrable (hH l)).measurable
  have hSm : Measurable fun ξ => ∑ l, ‖𝓕 (H l) ξ‖ ^ 2 :=
    Finset.measurable_fun_sum _ fun l _ => (hFm l).norm.pow_const 2
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : R3, 0 := by simp
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence
    (fun ξ => ENNReal.ofReal (4 * ∑ l, ‖𝓕 (H l) ξ‖ ^ 2)) (fun n => ?_) (fun n => ?_) ?_ ?_
  · exact ((((continuous_habPhiS _).measurable.const_sub 1).pow_const 2).mul hSm).ennreal_ofReal
  · refine Eventually.of_forall fun ξ => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right (sq_one_sub_habPhiS_le n ξ) (by positivity)
  · rw [show (fun ξ => ENNReal.ofReal (4 * ∑ l, ‖𝓕 (H l) ξ‖ ^ 2)) =
        fun ξ => 4 * ENNReal.ofReal (∑ l, ‖𝓕 (H l) ξ‖ ^ 2) from funext fun ξ => by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat],
      lintegral_const_mul _ hSm.ennreal_ofReal]
    exact ENNReal.mul_ne_top (by norm_num) (lintegral_sum_fourier_sq_ne_top hH hH2)
  · have hne : ∀ᵐ ξ ∂(volume : Measure R3), ξ ≠ 0 :=
      compl_mem_ae_iff.2 (measure_singleton (0 : R3))
    filter_upwards [hne] with ξ hξ
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_habPhiS hξ)).pow 2).mul_const
      (∑ l, ‖𝓕 (H l) ξ‖ ^ 2)
    have := (ENNReal.continuous_ofReal.tendsto _).comp this
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      ENNReal.ofReal_zero] at this
    exact this

/-- **G1b headline.** For every `η > 0` some window `S_n` gives
`‖H − ∇ψ_{S_n}‖₂² ≤ 2 ‖Ĥ_⊥‖₂² + η`. -/
theorem exists_habS_le {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    (hH2 : ∀ l, MemLp (H l) 2) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ n : ℕ, ∫⁻ x, ∑ j, ‖habGsub (habS n) H j x‖ₑ ^ 2 ≤
      2 * (∫⁻ ξ, ENNReal.ofReal (habPerpSq (fun l => 𝓕 (H l) ξ) ξ)) + η := by
  have ht := (ENNReal.Tendsto.const_mul (tendsto_habTail hH hH2)
    (Or.inr ENNReal.ofNat_ne_top) : Tendsto _ atTop (𝓝 ((2 : ℝ≥0∞) * 0)))
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  exact ⟨n, (lintegral_habGsub_le (habS n) hH hH2).trans (by gcongr)⟩

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
