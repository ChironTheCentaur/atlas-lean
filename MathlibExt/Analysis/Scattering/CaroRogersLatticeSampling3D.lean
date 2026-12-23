/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersLatticeSum3D
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Caro–Rogers lattice transfer, rung R3: forward sampling of a weighted `L²` norm

For `u ∈ 𝓢(ℝ³)` supported where a Schwartz cutoff `ψ` equals one, the Fourier transform reproduces
itself under convolution with `ψ̂`:

`û(p) = ∫ û(η) ψ̂(p - η) dη`  (`fourier_eq_integral_fourier_mul_of_mul_eq`).

From this reproducing identity alone, for every positive weight `W` that is moderate,
`W p ≤ A (1 + ‖p - η‖)² W η`, the samples of `F = û` at the shifted rotated lattice satisfy

`Σₙ W(pₙ) |F(pₙ)|² ≤ C · ∫ W |F|²`, with `C = A · ∫|ψ̂| · C_G · M(L)`

(`lintegral_sampling_le`), uniformly in the basis, the shift and the weight's parameters (only `A`
enters). Route: weighted Cauchy–Schwarz `(∫ a b)² ≤ (∫ a² b c)(∫ b / c)` with
`c(η) = W η (1 + ‖p - η‖)²`, moderation `W p / c(η) ≤ A`, Tonelli, and the lattice sum R2 applied
to `G(z) = |ψ̂(-z)| (1 + ‖z‖)²`. Everything is in `ℝ≥0∞`, so only measurability is needed.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersLatticeSampling3D

open MeasureTheory Real FourierTransform LineDeriv Laplacian ComplexConjugate
open scoped SchwartzMap ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.CaroRogersLatticeSum3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. The reproducing identity `û = û ⋆ ψ̂` -/

/-- **Fourier transform of a product.** If `w = ψ v` pointwise then
`ŵ(p) = ∫ v̂(η) ψ̂(p - η) dη`. -/
theorem fourier_eq_integral_of_eq_mul (ψ v w : 𝓢(R3, ℂ)) (hw : ∀ x, w x = ψ x * v x) (p : R3) :
    𝓕 w p = ∫ η, 𝓕 v η * 𝓕 ψ (p - η) := by
  have key : ∀ a b : ℝ, ((𝐞 (a + b) : Circle) : ℂ) = 𝐞 a * 𝐞 b := fun a b => by
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]
  have hinv : ∀ x, v x = ∫ η, (𝐞 ⟪η, x⟫ : ℂ) * 𝓕 v η := fun x => by
    have := congrFun (v.continuous.fourierInv_fourier_eq v.integrable (𝓕 v).integrable) x
    rw [← this, Real.fourierInv_eq]
    simp only [Circle.smul_def, smul_eq_mul, SchwartzMap.fourier_coe]
  have hF : Integrable (Function.uncurry fun (x η : R3) =>
      (𝐞 (-⟪x, p⟫) : ℂ) * ψ x * ((𝐞 ⟪η, x⟫ : ℂ) * 𝓕 v η)) (volume.prod volume) := by
    have hprod : Integrable (fun z : R3 × R3 => ψ z.1 * 𝓕 v z.2) (volume.prod volume) :=
      ψ.integrable.mul_prod (𝓕 v).integrable
    refine hprod.norm.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      fun_prop
    · simp [Function.uncurry]
  calc 𝓕 w p = ∫ x, (𝐞 (-⟪x, p⟫) : ℂ) * w x := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq]
        simp only [Circle.smul_def, smul_eq_mul]
    _ = ∫ x, (𝐞 (-⟪x, p⟫) : ℂ) * ψ x * v x := by simp_rw [mul_assoc, hw]
    _ = ∫ x, ∫ η, (𝐞 (-⟪x, p⟫) : ℂ) * ψ x * ((𝐞 ⟪η, x⟫ : ℂ) * 𝓕 v η) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [hinv x, ← integral_const_mul]
    _ = ∫ η, ∫ x, (𝐞 (-⟪x, p⟫) : ℂ) * ψ x * ((𝐞 ⟪η, x⟫ : ℂ) * 𝓕 v η) :=
        integral_integral_swap hF
    _ = ∫ η, 𝓕 v η * 𝓕 ψ (p - η) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        simp only
        rw [SchwartzMap.fourier_coe ψ, Real.fourier_eq (ψ : R3 → ℂ) (p - η),
          ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Circle.smul_def, smul_eq_mul]
        have h : -⟪x, p - η⟫ = -⟪x, p⟫ + ⟪η, x⟫ := by
          rw [inner_sub_right, real_inner_comm η x]; ring
        rw [h, key]
        ring

/-- **Reproducing identity.** If `ψ u = u` then `û(p) = ∫ û(η) ψ̂(p - η) dη`. -/
theorem fourier_eq_integral_fourier_mul_of_mul_eq (ψ u : 𝓢(R3, ℂ))
    (hψu : ∀ x, ψ x * u x = u x) (p : R3) :
    𝓕 u p = ∫ η, 𝓕 u η * 𝓕 ψ (p - η) :=
  fourier_eq_integral_of_eq_mul ψ u u (fun x => (hψu x).symm) p

/-! ## 2. Weighted Cauchy–Schwarz in `ℝ≥0∞` -/

/-- **Weighted Cauchy–Schwarz.** `(∫ a b)² ≤ (∫ a² b c)(∫ b c⁻¹)` for a weight `0 < c < ∞`. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {a b c : α → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) (hc : AEMeasurable c μ)
    (hc0 : ∀ x, c x ≠ 0) (hcT : ∀ x, c x ≠ ∞) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ^ 2 * b x * c x ∂μ) * ∫⁻ x, b x * (c x)⁻¹ ∂μ := by
  set f : α → ℝ≥0∞ := fun x => a x * (b x * c x) ^ (1 / 2 : ℝ)
  set g : α → ℝ≥0∞ := fun x => (b x * (c x)⁻¹) ^ (1 / 2 : ℝ)
  have hfg : ∀ x, (f * g) x = a x * b x := fun x => by
    simp only [Pi.mul_apply, f, g]
    rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have : b x * c x * (b x * (c x)⁻¹) = b x ^ (2 : ℝ) := by
      rw [ENNReal.rpow_two, mul_mul_mul_comm, ENNReal.mul_inv_cancel (hc0 x) (hcT x), mul_one,
        sq]
    rw [this, ← ENNReal.rpow_mul]
    norm_num
  have hf2 : ∀ x, f x ^ (2 : ℝ) = a x ^ 2 * b x * c x := fun x => by
    simp only [f]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul]
    norm_num
    rw [mul_assoc]
  have hg2 : ∀ x, g x ^ (2 : ℝ) = b x * (c x)⁻¹ := fun x => by
    simp only [g]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hfm : AEMeasurable f μ := ha.mul ((hb.mul hc).pow_const _)
  have hgm : AEMeasurable g μ := (hb.mul hc.inv).pow_const _
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hfm hgm
  simp_rw [hfg, hf2, hg2] at hH
  calc (∫⁻ x, a x * b x ∂μ) ^ 2
      ≤ ((∫⁻ x, a x ^ 2 * b x * c x ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, b x * (c x)⁻¹ ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ x, a x ^ 2 * b x * c x ∂μ) * ∫⁻ x, b x * (c x)⁻¹ ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-! ## 3. Sixth-order decay of a Schwartz kernel -/

/-- `C₆(K) = 2⁶ · sup_{m ≤ (6,0)} ‖K‖_m`. -/
def schwartzDecayConst6 (K : 𝓢(R3, ℂ)) : ℝ :=
  2 ^ 6 * (Finset.Iic ((6 : ℕ), (0 : ℕ))).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) K

theorem norm_schwartz_mul_sq_le (K : 𝓢(R3, ℂ)) (y : R3) :
    ‖K y‖ * (1 + ‖y‖) ^ 2 ≤ schwartzDecayConst6 K * (1 + ‖y‖)⁻¹ ^ 4 := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((6 : ℕ), (0 : ℕ)))
    (k := 6) (n := 0) le_rfl le_rfl K y
  rw [norm_iteratedFDeriv_zero] at h
  have hpos : 0 < (1 + ‖y‖) ^ 4 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖K y‖ * (1 + ‖y‖) ^ 2 * (1 + ‖y‖) ^ 4 = (1 + ‖y‖) ^ 6 * ‖K y‖ := by ring
    _ ≤ _ := h

/-- The lattice kernel `G(z) = |K(z)| (1 + ‖z‖)²`. -/
def crKerG (K : 𝓢(R3, ℂ)) (z : R3) : ℝ := ‖K z‖ * (1 + ‖z‖) ^ 2

theorem crKerG_nonneg (K : 𝓢(R3, ℂ)) (z : R3) : 0 ≤ crKerG K z := by
  unfold crKerG; positivity

theorem continuous_crKerG (K : 𝓢(R3, ℂ)) : Continuous (crKerG K) := by
  unfold crKerG; fun_prop

/-- R2 applied to `G`: `Σₙ G(pₙ - η) ≤ C₆(K) M(L)` and the sum converges. -/
theorem summable_tsum_crKerG_le (K : 𝓢(R3, ℂ)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (t : Fin 3 → ℝ) (η : R3) :
    Summable (fun n : Fin 3 → ℤ => crKerG K (crLatPt b L t n - η)) ∧
      ∑' n : Fin 3 → ℤ, crKerG K (crLatPt b L t n - η) ≤
        schwartzDecayConst6 K * crLatM L := by
  have hg : ∀ y : R3, ‖crKerG K (-y)‖ ≤ schwartzDecayConst6 K * (1 + ‖y‖)⁻¹ ^ 4 := fun y => by
    rw [Real.norm_of_nonneg (crKerG_nonneg K _)]
    have := norm_schwartz_mul_sq_le K (-y)
    rw [norm_neg] at this
    simpa only [crKerG, norm_neg] using this
  obtain ⟨hs, hle⟩ := summable_tsum_decay_crLatPt_le hg b hL t η
  have heq : ∀ n, ‖crKerG K (-(η - crLatPt b L t n))‖ = crKerG K (crLatPt b L t n - η) :=
    fun n => by rw [neg_sub, Real.norm_of_nonneg (crKerG_nonneg K _)]
  simp_rw [heq] at hs hle
  exact ⟨hs, hle⟩

/-! ## 4. The sampling estimate -/

/-- **Pointwise weighted bound.** If `F p = ∫ H η K(p - η) dη` and `W` is moderate, then
`W(p)|F(p)|² ≤ A ∫|K| · ∫ W(η)|H(η)|² G(p - η) dη` with `G = |K|(1 + ‖·‖)²`. -/
theorem ofReal_weight_mul_sq_le (K : 𝓢(R3, ℂ)) {F H : R3 → ℂ} (hH : Continuous H) {p : R3}
    (hrep : F p = ∫ η, H η * K (p - η)) {W : R3 → ℝ} (hW : Continuous W)
    (hWpos : ∀ η, 0 < W η) {A : ℝ} (hA : 0 ≤ A)
    (hmod : ∀ p η, W p ≤ A * (1 + ‖p - η‖) ^ 2 * W η) :
    ENNReal.ofReal (W p * ‖F p‖ ^ 2) ≤ ENNReal.ofReal (A * ∫ z, ‖K z‖) *
      ∫⁻ η, ENNReal.ofReal (W η * ‖H η‖ ^ 2) * ENNReal.ofReal (crKerG K (p - η)) := by
  set BK : ℝ := ∫ z, ‖K z‖
  set a : R3 → ℝ≥0∞ := fun η => ENNReal.ofReal ‖H η‖
  set bb : R3 → ℝ≥0∞ := fun η => ENNReal.ofReal ‖K (p - η)‖
  set c : R3 → ℝ≥0∞ := fun η => ENNReal.ofReal (W η * (1 + ‖p - η‖) ^ 2)
  have hc0 : ∀ η, c η ≠ 0 := fun η => by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos (hWpos η) (by positivity)
  have hcT : ∀ η, c η ≠ ∞ := fun η => ENNReal.ofReal_ne_top
  have ham : AEMeasurable a := (hH.norm.measurable.ennreal_ofReal).aemeasurable
  have hbm : AEMeasurable bb :=
    ((K.continuous.comp (continuous_const.sub continuous_id)).norm.measurable.ennreal_ofReal
      ).aemeasurable
  have hcm : AEMeasurable c := by
    refine (Measurable.ennreal_ofReal ?_).aemeasurable
    exact (hW.mul ((continuous_const.add
      (continuous_const.sub continuous_id).norm).pow 2)).measurable
  -- `|F p| ≤ ∫ |F| |K(p - ·)|`
  have h1 : ENNReal.ofReal ‖F p‖ ≤ ∫⁻ η, a η * bb η := by
    rw [hrep, ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun η => ?_
    simp only [a, bb, ← ofReal_norm, norm_mul]
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
  have hCS := lintegral_mul_sq_le volume ham hbm hcm hc0 hcT
  -- the second Cauchy–Schwarz factor, weighted by `W p`, is at most `A ∫ |K|`
  have h2 : ENNReal.ofReal (W p) * ∫⁻ η, bb η * (c η)⁻¹ ≤ ENNReal.ofReal (A * BK) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hle : ∀ η, ENNReal.ofReal (W p) * (bb η * (c η)⁻¹) ≤
        ENNReal.ofReal A * ENNReal.ofReal ‖K (p - η)‖ := fun η => by
      have hcpos : 0 < W η * (1 + ‖p - η‖) ^ 2 := mul_pos (hWpos η) (by positivity)
      have hratio : W p / (W η * (1 + ‖p - η‖) ^ 2) ≤ A := by
        rw [div_le_iff₀ hcpos]; linarith [hmod p η]
      calc ENNReal.ofReal (W p) * (bb η * (c η)⁻¹)
          = ENNReal.ofReal (W p / (W η * (1 + ‖p - η‖) ^ 2)) * bb η := by
            simp only [c]
            rw [ENNReal.ofReal_div_of_pos hcpos, div_eq_mul_inv]
            ring
        _ ≤ ENNReal.ofReal A * bb η := by gcongr
    calc ∫⁻ η, ENNReal.ofReal (W p) * (bb η * (c η)⁻¹)
        ≤ ∫⁻ η, ENNReal.ofReal A * ENNReal.ofReal ‖K (p - η)‖ := lintegral_mono hle
      _ = ENNReal.ofReal A * ∫⁻ η, ENNReal.ofReal ‖K (p - η)‖ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal A * ENNReal.ofReal BK := by
          congr 1
          have hint : Integrable (fun η => ‖K (p - η)‖) :=
            (K.integrable.comp_sub_left p).norm
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
          congr 1
          exact integral_sub_left_eq_self (fun z => ‖K z‖) volume p
      _ = ENNReal.ofReal (A * BK) := (ENNReal.ofReal_mul hA).symm
  -- the first factor is the claimed integral
  have h3 : ∫⁻ η, a η ^ 2 * bb η * c η =
      ∫⁻ η, ENNReal.ofReal (W η * ‖H η‖ ^ 2) * ENNReal.ofReal (crKerG K (p - η)) := by
    refine lintegral_congr fun η => ?_
    simp only [a, bb, c, crKerG]
    have hWη : 0 ≤ W η := (hWpos η).le
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hWη (sq_nonneg _))]
    congr 1
    ring
  have hWp : 0 ≤ W p := (hWpos p).le
  calc ENNReal.ofReal (W p * ‖F p‖ ^ 2)
      = ENNReal.ofReal (W p) * ENNReal.ofReal ‖F p‖ ^ 2 := by
        rw [ENNReal.ofReal_mul hWp, ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ENNReal.ofReal (W p) * (∫⁻ η, a η * bb η) ^ 2 := by gcongr
    _ ≤ ENNReal.ofReal (W p) *
          ((∫⁻ η, a η ^ 2 * bb η * c η) * ∫⁻ η, bb η * (c η)⁻¹) := by gcongr
    _ = (ENNReal.ofReal (W p) * ∫⁻ η, bb η * (c η)⁻¹) * ∫⁻ η, a η ^ 2 * bb η * c η := by ring
    _ ≤ ENNReal.ofReal (A * BK) * ∫⁻ η, a η ^ 2 * bb η * c η := by gcongr
    _ = _ := by rw [h3]

/-- **R3, forward sampling (abstract form).** Let `F` be continuous with the reproducing identity
`F p = ∫ F η K(p - η) dη` for a Schwartz kernel `K`, and let `W > 0` be a continuous weight that is
moderate: `W p ≤ A (1 + ‖p - η‖)² W η`. Then, over the shifted rotated `2L`-lattice,

`Σₙ W(pₙ) |F(pₙ)|² ≤ A · ∫|K| · C₆(K) · M(L) · ∫ W |F|²`.

The constant does not depend on the basis `b`, the shift `t`, or `W` beyond `A`. -/
theorem lintegral_sampling_le (K : 𝓢(R3, ℂ)) {F : R3 → ℂ} (hF : Continuous F)
    (hrep : ∀ p, F p = ∫ η, F η * K (p - η)) {W : R3 → ℝ} (hW : Continuous W)
    (hWpos : ∀ η, 0 < W η) {A : ℝ} (hA : 0 ≤ A)
    (hmod : ∀ p η, W p ≤ A * (1 + ‖p - η‖) ^ 2 * W η)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (t : Fin 3 → ℝ) :
    ∑' n : Fin 3 → ℤ, ENNReal.ofReal (W (crLatPt b L t n) * ‖F (crLatPt b L t n)‖ ^ 2) ≤
      ENNReal.ofReal (A * (∫ z, ‖K z‖) * (schwartzDecayConst6 K * crLatM L)) *
        ∫⁻ η, ENNReal.ofReal (W η * ‖F η‖ ^ 2) := by
  set BK : ℝ := ∫ z, ‖K z‖
  set CM : ℝ := schwartzDecayConst6 K * crLatM L
  have hBK : 0 ≤ BK := integral_nonneg fun _ => norm_nonneg _
  have hpt : ∀ p : R3, ENNReal.ofReal (W p * ‖F p‖ ^ 2) ≤
      ENNReal.ofReal (A * BK) *
        ∫⁻ η, ENNReal.ofReal (W η * ‖F η‖ ^ 2) * ENNReal.ofReal (crKerG K (p - η)) :=
    fun p => ofReal_weight_mul_sq_le K hF (hrep p) hW hWpos hA hmod
  -- sum over the lattice (Tonelli) and apply R2
  have hmeas : ∀ n : Fin 3 → ℤ, AEMeasurable (fun η =>
      ENNReal.ofReal (W η * ‖F η‖ ^ 2) * ENNReal.ofReal (crKerG K (crLatPt b L t n - η))) := by
    intro n
    refine (Measurable.mul (M := ℝ≥0∞) ?_ ?_).aemeasurable
    · exact (hW.mul (hF.norm.pow 2)).measurable.ennreal_ofReal
    · exact ((continuous_crKerG K).comp
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  have hsumG : ∀ η, ∑' n : Fin 3 → ℤ, ENNReal.ofReal (crKerG K (crLatPt b L t n - η)) ≤
      ENNReal.ofReal CM := fun η => by
    obtain ⟨hs, hle⟩ := summable_tsum_crKerG_le K b hL t η
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => crKerG_nonneg K _) hs]
    exact ENNReal.ofReal_le_ofReal hle
  have hCM : 0 ≤ CM := mul_nonneg (by unfold schwartzDecayConst6; positivity) (crLatM_nonneg L)
  calc ∑' n : Fin 3 → ℤ, ENNReal.ofReal (W (crLatPt b L t n) * ‖F (crLatPt b L t n)‖ ^ 2)
      ≤ ∑' n : Fin 3 → ℤ, ENNReal.ofReal (A * BK) * ∫⁻ η, ENNReal.ofReal (W η * ‖F η‖ ^ 2) *
          ENNReal.ofReal (crKerG K (crLatPt b L t n - η)) := tsum_le_tsum fun n => hpt _
    _ = ENNReal.ofReal (A * BK) * ∫⁻ η, ∑' n : Fin 3 → ℤ, ENNReal.ofReal (W η * ‖F η‖ ^ 2) *
          ENNReal.ofReal (crKerG K (crLatPt b L t n - η)) := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum hmeas]
    _ = ENNReal.ofReal (A * BK) * ∫⁻ η, ENNReal.ofReal (W η * ‖F η‖ ^ 2) *
          ∑' n : Fin 3 → ℤ, ENNReal.ofReal (crKerG K (crLatPt b L t n - η)) := by
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (A * BK) * ∫⁻ η, ENNReal.ofReal (W η * ‖F η‖ ^ 2) *
          ENNReal.ofReal CM := by
        gcongr with η
        exact hsumG η
    _ = ENNReal.ofReal (A * BK * CM) * ∫⁻ η, ENNReal.ofReal (W η * ‖F η‖ ^ 2) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (mul_nonneg hA hBK),
          ENNReal.ofReal_mul hA]
        ring

/-- **R3, forward sampling for Fourier transforms.** If `ψ u = u` (`u, ψ ∈ 𝓢(ℝ³)`) and `W > 0` is a
continuous moderate weight, `W p ≤ A (1 + ‖p - η‖)² W η`, then

`Σₙ W(pₙ) |û(pₙ)|² ≤ A · ∫|ψ̂| · C₆(ψ̂) · M(L) · ∫ W |û|²`

over the shifted rotated `2L`-lattice `pₙ = crLatPt b L t n`. -/
theorem lintegral_sampling_fourier_le (ψ u : 𝓢(R3, ℂ)) (hψu : ∀ x, ψ x * u x = u x)
    {W : R3 → ℝ} (hW : Continuous W) (hWpos : ∀ η, 0 < W η) {A : ℝ} (hA : 0 ≤ A)
    (hmod : ∀ p η, W p ≤ A * (1 + ‖p - η‖) ^ 2 * W η)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (t : Fin 3 → ℝ) :
    ∑' n : Fin 3 → ℤ, ENNReal.ofReal (W (crLatPt b L t n) * ‖𝓕 u (crLatPt b L t n)‖ ^ 2) ≤
      ENNReal.ofReal (A * (∫ z, ‖𝓕 ψ z‖) * (schwartzDecayConst6 (𝓕 ψ) * crLatM L)) *
        ∫⁻ η, ENNReal.ofReal (W η * ‖𝓕 u η‖ ^ 2) :=
  lintegral_sampling_le (𝓕 ψ) (𝓕 u).continuous
    (fourier_eq_integral_fourier_mul_of_mul_eq ψ u hψu) hW hWpos hA hmod b hL t

/-! ## 4b. R4: the weighted `L²` bound for a convolution (cutoff multiplier) -/

theorem integrable_crKerG (K : 𝓢(R3, ℂ)) : Integrable (crKerG K) := by
  have h0 : Integrable (fun z : R3 => ‖z‖ ^ 0 * ‖K z‖) := K.integrable_pow_mul volume 0
  have h1 : Integrable (fun z : R3 => ‖z‖ ^ 1 * ‖K z‖) := K.integrable_pow_mul volume 1
  have h2 : Integrable (fun z : R3 => ‖z‖ ^ 2 * ‖K z‖) := K.integrable_pow_mul volume 2
  refine ((h0.add (h1.const_mul 2)).add h2).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [crKerG, Pi.add_apply]
  ring

/-- **R4 (abstract form).** If `F p = ∫ H η K(p - η) dη` for all `p` and `W` is moderate, then
`∫ W |F|² ≤ A · ∫|K| · ∫ G · ∫ W |H|²` with `G = |K| (1 + ‖·‖)²`. -/
theorem lintegral_conv_weight_le (K : 𝓢(R3, ℂ)) {F H : R3 → ℂ} (hH : Continuous H)
    (hrep : ∀ p, F p = ∫ η, H η * K (p - η)) {W : R3 → ℝ} (hW : Continuous W)
    (hWpos : ∀ η, 0 < W η) {A : ℝ} (hA : 0 ≤ A)
    (hmod : ∀ p η, W p ≤ A * (1 + ‖p - η‖) ^ 2 * W η) :
    ∫⁻ p, ENNReal.ofReal (W p * ‖F p‖ ^ 2) ≤
      ENNReal.ofReal (A * (∫ z, ‖K z‖) * ∫ z, crKerG K z) *
        ∫⁻ η, ENNReal.ofReal (W η * ‖H η‖ ^ 2) := by
  set BK : ℝ := ∫ z, ‖K z‖
  set BG : ℝ := ∫ z, crKerG K z
  have hBK : 0 ≤ BK := integral_nonneg fun _ => norm_nonneg _
  set f : R3 → ℝ≥0∞ := fun η => ENNReal.ofReal (W η * ‖H η‖ ^ 2)
  set g : R3 → ℝ≥0∞ := fun z => ENNReal.ofReal (crKerG K z)
  have hfm : Measurable f := (hW.mul (hH.norm.pow 2)).measurable.ennreal_ofReal
  have hgm : Measurable g := (continuous_crKerG K).measurable.ennreal_ofReal
  have hinner : ∀ η, ∫⁻ p, g (p - η) = ENNReal.ofReal BG := fun η => by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_crKerG K).comp_sub_right η)
      (Filter.Eventually.of_forall fun _ => crKerG_nonneg K _)]
    congr 1
    exact integral_sub_right_eq_self (crKerG K) η
  have hprod : AEMeasurable (Function.uncurry fun (p η : R3) => f η * g (p - η))
      (volume.prod volume) := by
    refine (Measurable.mul (M := ℝ≥0∞) (hfm.comp measurable_snd) ?_).aemeasurable
    exact hgm.comp (measurable_fst.sub measurable_snd)
  calc ∫⁻ p, ENNReal.ofReal (W p * ‖F p‖ ^ 2)
      ≤ ∫⁻ p, ENNReal.ofReal (A * BK) * ∫⁻ η, f η * g (p - η) :=
        lintegral_mono fun p => ofReal_weight_mul_sq_le K hH (hrep p) hW hWpos hA hmod
    _ = ENNReal.ofReal (A * BK) * ∫⁻ η, ∫⁻ p, f η * g (p - η) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hprod]
    _ = ENNReal.ofReal (A * BK) * ∫⁻ η, f η * ENNReal.ofReal BG := by
        congr 1
        refine lintegral_congr fun η => ?_
        rw [lintegral_const_mul' _ _ (by simp [f]), hinner η]
    _ = ENNReal.ofReal (A * BK * BG) * ∫⁻ η, f η := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (mul_nonneg hA hBK)]
        ring

/-! ## 5. The `X^{1/2}_ζ` norm in Plancherel form -/

/-- `X_ζ² = |p_ζ(2πξ)|² + s²`, a real polynomial in `ξ`. -/
def crXSq (ζ : Fin 3 → ℂ) (s : ℝ) (ξ : R3) : ℝ := Complex.normSq (crZetaSym ζ ξ) + s ^ 2

theorem crXSq_eq (ζ : Fin 3 → ℂ) (s : ℝ) (ξ : R3) : crXSq ζ s ξ =
    (‖(2 * π) • ξ‖ ^ 2 - 2 * ∑ j, (ζ j).im * ((2 * π) * ξ j)) ^ 2 +
      (2 * ∑ j, (ζ j).re * ((2 * π) * ξ j)) ^ 2 + s ^ 2 := by
  simp only [crXSq, crZetaSym, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Complex.im_sum, Complex.I_re, Complex.I_im]
  simp
  ring_nf

theorem hasTemperateGrowth_crXSq (ζ : Fin 3 → ℂ) (s : ℝ) : (crXSq ζ s).HasTemperateGrowth := by
  have : crXSq ζ s = fun ξ => (‖(2 * π) • ξ‖ ^ 2 - 2 * ∑ j, (ζ j).im * ((2 * π) * ξ j)) ^ 2 +
      (2 * ∑ j, (ζ j).re * ((2 * π) * ξ j)) ^ 2 + s ^ 2 := funext (crXSq_eq ζ s)
  have h2 : ∀ ξ : R3, ‖(2 * π) • ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
  simp_rw [this, h2]
  fun_prop


theorem le_crXSq (ζ : Fin 3 → ℂ) (s : ℝ) (ξ : R3) : s ^ 2 ≤ crXSq ζ s ξ := by
  unfold crXSq; linarith [Complex.normSq_nonneg (crZetaSym ζ ξ)]

theorem crXWeight_rpow_eq (ζ : Fin 3 → ℂ) (s b : ℝ) (ξ : R3) :
    crXWeight ζ s ξ ^ b = crXSq ζ s ξ ^ (b / 2) := by
  have h0 : 0 ≤ crXSq ζ s ξ := (sq_nonneg s).trans (le_crXSq ζ s ξ)
  rw [crXWeight, Real.sqrt_eq_rpow, show Complex.normSq (crZetaSym ζ ξ) + s ^ 2 = crXSq ζ s ξ
    from rfl, ← Real.rpow_mul h0]
  congr 1; ring

theorem hasTemperateGrowth_crXWeightC (ζ : Fin 3 → ℂ) {s : ℝ} (hs : 0 < s) (b : ℝ) :
    (fun ξ : R3 => ((crXWeight ζ s ξ ^ b : ℝ) : ℂ)).HasTemperateGrowth := by
  have h := hasTemperateGrowth_rpow_of_pos_le (hasTemperateGrowth_crXSq ζ s) (pow_pos hs 2)
    (le_crXSq ζ s) (b / 2)
  simp_rw [crXWeight_rpow_eq]
  fun_prop

theorem crX_sq_eq_integral (ζ : Fin 3 → ℂ) {s : ℝ} (hs : 0 < s) (u : 𝓢(R3, ℂ)) :
    crX ζ s (1 / 2) u ^ 2 = ∫ ξ, crXWeight ζ s ξ * ‖𝓕 u ξ‖ ^ 2 := by
  rw [crX, ← norm_fourier_toL2_eq, fourier_fourierMultiplierCLM, norm_toL2_sq]
  congr 1
  funext ξ
  have hX : 0 ≤ crXWeight ζ s ξ := Real.sqrt_nonneg _
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_crXWeightC ζ hs _), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hX _), mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul hX]
  norm_num

/-- Pointwise form: `X_ζ |û|² = |X_ζ^{1/2} û|²`. -/
theorem crXWeight_mul_norm_sq_eq (ζ : Fin 3 → ℂ) {s : ℝ} (hs : 0 < s) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    crXWeight ζ s ξ * ‖𝓕 u ξ‖ ^ 2 =
      ‖smulLeftCLM ℂ (fun ξ : R3 => ((crXWeight ζ s ξ ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (𝓕 u) ξ‖ ^ 2 := by
  have hX : 0 ≤ crXWeight ζ s ξ := Real.sqrt_nonneg _
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_crXWeightC ζ hs _), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hX _), mul_pow,
    ← Real.rpow_natCast (crXWeight ζ s ξ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hX]
  norm_num

/-- `∫⁻ X_ζ |û|² = ‖u‖²_{X^{1/2}_ζ}` (as an extended real). -/
theorem lintegral_crXWeight_eq (ζ : Fin 3 → ℂ) {s : ℝ} (hs : 0 < s) (u : 𝓢(R3, ℂ)) :
    ∫⁻ ξ, ENNReal.ofReal (crXWeight ζ s ξ * ‖𝓕 u ξ‖ ^ 2) =
      ENNReal.ofReal (crX ζ s (1 / 2) u ^ 2) := by
  set h := smulLeftCLM ℂ (fun ξ : R3 => ((crXWeight ζ s ξ ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (𝓕 u)
  simp_rw [crXWeight_mul_norm_sq_eq ζ hs u]
  rw [crX_sq_eq_integral ζ hs u]
  simp_rw [crXWeight_mul_norm_sq_eq ζ hs u]
  exact (ofReal_integral_eq_lintegral_ofReal ((h.memLp 2).integrable_norm_pow (by norm_num))
    (Filter.Eventually.of_forall fun _ => by positivity)).symm

/-! ## 6. R3 and R4 for the Caro–Rogers weight `X_ζ` -/

theorem continuous_crZetaSym (ζ : Fin 3 → ℂ) : Continuous (crZetaSym ζ) := by
  unfold crZetaSym; fun_prop

theorem continuous_crXWeight (ζ : Fin 3 → ℂ) (s : ℝ) : Continuous (crXWeight ζ s) := by
  unfold crXWeight
  exact ((Complex.continuous_normSq.comp (continuous_crZetaSym ζ)).add continuous_const).sqrt

theorem crXWeight_pos (ζ : Fin 3 → ℂ) {s : ℝ} (hs : 0 < s) (ξ : R3) : 0 < crXWeight ζ s ξ :=
  Real.sqrt_pos.2 (by have := Complex.normSq_nonneg (crZetaSym ζ ξ); positivity)

/-- The R3 sampling constant `A · ∫|ψ̂| · C₆(ψ̂) · M(L)`. -/
def crSampConst (ψ : 𝓢(R3, ℂ)) (A L : ℝ) : ℝ :=
  A * (∫ z, ‖𝓕 ψ z‖) * (schwartzDecayConst6 (𝓕 ψ) * crLatM L)

/-- The R4 cutoff constant `A · ∫|ψ̂| · ∫ G(ψ̂)`. -/
def crCutConst (ψ : 𝓢(R3, ℂ)) (A : ℝ) : ℝ :=
  A * (∫ z, ‖𝓕 ψ z‖) * ∫ z, crKerG (𝓕 ψ) z

/-- **R3 for `X_ζ`.** If `ψ u = u` and `X_ζ` is moderate with constant `A`, then over the shifted
rotated `2L`-lattice `Σₙ X_ζ(pₙ)|û(pₙ)|² ≤ C · ‖u‖²_{X^{1/2}_ζ}`, `C = crSampConst ψ A L`. -/
theorem tsum_crXWeight_sampling_le (ψ u : 𝓢(R3, ℂ)) (hψu : ∀ x, ψ x * u x = u x)
    (ζ : Fin 3 → ℂ) {s : ℝ} (hs : 0 < s) {A : ℝ} (hA : 0 ≤ A)
    (hmod : ∀ p η, crXWeight ζ s p ≤ A * (1 + ‖p - η‖) ^ 2 * crXWeight ζ s η)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (t : Fin 3 → ℝ) :
    ∑' n : Fin 3 → ℤ,
        ENNReal.ofReal (crXWeight ζ s (crLatPt b L t n) * ‖𝓕 u (crLatPt b L t n)‖ ^ 2) ≤
      ENNReal.ofReal (crSampConst ψ A L) * ENNReal.ofReal (crX ζ s (1 / 2) u ^ 2) := by
  rw [← lintegral_crXWeight_eq ζ hs u]
  exact lintegral_sampling_fourier_le ψ u hψu (continuous_crXWeight ζ s) (crXWeight_pos ζ hs)
    hA hmod b hL t

/-- **R4, cutoff multiplier for `X^{1/2}_ζ`.** If `w = ψ v` pointwise and `X_ζ` is moderate with
constant `A`, then `‖w‖_{X^{1/2}_ζ} ≤ √(crCutConst ψ A) · ‖v‖_{X^{1/2}_ζ}`. -/
theorem crX_half_mul_le (ψ v w : 𝓢(R3, ℂ)) (hw : ∀ x, w x = ψ x * v x)
    (ζ : Fin 3 → ℂ) {s : ℝ} (hs : 0 < s) {A : ℝ} (hA : 0 ≤ A)
    (hmod : ∀ p η, crXWeight ζ s p ≤ A * (1 + ‖p - η‖) ^ 2 * crXWeight ζ s η) :
    crX ζ s (1 / 2) w ≤ Real.sqrt (crCutConst ψ A) * crX ζ s (1 / 2) v := by
  have h := lintegral_conv_weight_le (𝓕 ψ) (𝓕 v).continuous
    (fourier_eq_integral_of_eq_mul ψ v w hw) (continuous_crXWeight ζ s) (crXWeight_pos ζ hs)
    hA hmod
  have hC : 0 ≤ crCutConst ψ A := by
    have h1 : 0 ≤ ∫ z, crKerG (𝓕 ψ) z := integral_nonneg fun z => crKerG_nonneg (𝓕 ψ) z
    have h2 : 0 ≤ ∫ z, ‖𝓕 ψ z‖ := integral_nonneg fun z => norm_nonneg (𝓕 ψ z)
    exact mul_nonneg (mul_nonneg hA h2) h1
  rw [lintegral_crXWeight_eq ζ hs w, lintegral_crXWeight_eq ζ hs v,
    show A * (∫ z, ‖𝓕 ψ z‖) * ∫ z, crKerG (𝓕 ψ) z = crCutConst ψ A from rfl,
    ← ENNReal.ofReal_mul hC] at h
  have h2 : crX ζ s (1 / 2) w ^ 2 ≤ crCutConst ψ A * crX ζ s (1 / 2) v ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hv : 0 ≤ crX ζ s (1 / 2) v := norm_nonneg _
  have hw0 : 0 ≤ crX ζ s (1 / 2) w := norm_nonneg _
  calc crX ζ s (1 / 2) w = Real.sqrt (crX ζ s (1 / 2) w ^ 2) := (Real.sqrt_sq hw0).symm
    _ ≤ Real.sqrt (crCutConst ψ A * crX ζ s (1 / 2) v ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (crCutConst ψ A) * crX ζ s (1 / 2) v := by
        rw [Real.sqrt_mul hC, Real.sqrt_sq hv]

/-! ## 7. R5a: smooth cutoffs and locality of the `ℝ³` pairing -/

/-- A smooth radial cutoff `ψ ∈ 𝓢(ℝ³)`, equal to `1` on `closedBall 0 r` and `0` outside
`ball 0 R` (Mathlib's `ContDiffBump`). -/
def crCutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R) : 𝓢(R3, ℂ) :=
  let f : ContDiffBump (0 : R3) := ⟨r, R, hr, hrR⟩
  HasCompactSupport.toSchwartzMap (f := fun x => ((f x : ℝ) : ℂ))
    (f.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp f.contDiff)

theorem crCutoff_apply {r R : ℝ} (hr : 0 < r) (hrR : r < R) (x : R3) :
    crCutoff hr hrR x = (((⟨r, R, hr, hrR⟩ : ContDiffBump (0 : R3)) x : ℝ) : ℂ) := rfl

theorem crCutoff_eq_one {r R : ℝ} (hr : 0 < r) (hrR : r < R) {x : R3} (hx : ‖x‖ ≤ r) :
    crCutoff hr hrR x = 1 := by
  rw [crCutoff_apply, ContDiffBump.one_of_mem_closedBall _ (by simpa using hx)]
  simp

theorem crCutoff_eq_zero {r R : ℝ} (hr : 0 < r) (hrR : r < R) {x : R3} (hx : R ≤ ‖x‖) :
    crCutoff hr hrR x = 0 := by
  rw [crCutoff_apply, ContDiffBump.zero_of_le_dist _ (by simpa using hx)]
  simp

/-- Two nested cutoffs: if `R₁ ≤ r₂` then `ψ₂ ψ₁ = ψ₁`. -/
theorem crCutoff_mul_crCutoff {r₁ R₁ r₂ R₂ : ℝ} (hr₁ : 0 < r₁) (h₁ : r₁ < R₁) (hr₂ : 0 < r₂)
    (h₂ : r₂ < R₂) (h : R₁ ≤ r₂) (x : R3) :
    crCutoff hr₂ h₂ x * crCutoff hr₁ h₁ x = crCutoff hr₁ h₁ x := by
  by_cases hx : ‖x‖ ≤ r₂
  · rw [crCutoff_eq_one hr₂ h₂ hx, one_mul]
  · rw [crCutoff_eq_zero hr₁ h₁ (by linarith [not_le.1 hx]), mul_zero]

/-- A Schwartz function vanishing outside `closedBall 0 R` has its directional derivatives
vanishing there too. -/
theorem lineDeriv_vanish_of_vanish {R : ℝ} {u : 𝓢(R3, ℂ)} (hu : ∀ x : R3, R < ‖x‖ → u x = 0)
    (m : R3) : ∀ x : R3, R < ‖x‖ → (∂_{m} u) x = 0 := by
  intro x hx
  have hev : (u : R3 → ℂ) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hu y hy
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hev.fderiv_eq]
  simp

theorem crZetaOp_vanish_of_vanish {R : ℝ} {u : 𝓢(R3, ℂ)} (hu : ∀ x : R3, R < ‖x‖ → u x = 0)
    (ζ : Fin 3 → ℂ) : ∀ x : R3, R < ‖x‖ → crZetaOp ζ u x = 0 := by
  intro x hx
  have hΔ : (Δ u) x = 0 := by
    rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) u]
    simp only [sum_apply]
    exact Finset.sum_eq_zero fun i _ =>
      lineDeriv_vanish_of_vanish (lineDeriv_vanish_of_vanish hu _) _ x hx
  simp only [crZetaOp, add_apply, neg_apply, hΔ, neg_zero, zero_add,
    sum_apply, smul_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [lineDeriv_vanish_of_vanish hu _ x hx, smul_zero]

/-- **Locality of the `ℝ³` pairing.** If `u` vanishes outside `closedBall 0 R`, `ψ = 1` on
`ball 0 R'` with `R < R'`, and `w = ψ v`, then the pairing `⟨L_ζ u + q u, ·⟩` takes the same
value at `v` and at `w`. -/
theorem crPair_add_crQForm_eq_of_cutoff {R R' : ℝ} (hRR' : R < R') {u : 𝓢(R3, ℂ)}
    (hu : ∀ x : R3, R < ‖x‖ → u x = 0) {ψ v w : 𝓢(R3, ℂ)} (hψ : ∀ x : R3, ‖x‖ < R' → ψ x = 1)
    (hw : ∀ x, w x = ψ x * v x) (ζ : Fin 3 → ℂ) (a : R3 → Fin 3 → ℝ) :
    crPair (crZetaOp ζ u) v + crQForm a u v = crPair (crZetaOp ζ u) w + crQForm a u w := by
  have hvw : ∀ x : R3, ‖x‖ < R' → v x = w x := fun x hx => by rw [hw, hψ x hx, one_mul]
  have hdvw : ∀ (j : Fin 3) (x : R3), ‖x‖ < R' → (∂_{ej j} v) x = (∂_{ej j} w) x := by
    intro j x hx
    have hev : (v : R3 → ℂ) =ᶠ[nhds x] (w : R3 → ℂ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact hvw y hy
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      hev.fderiv_eq]
  have hL := crZetaOp_vanish_of_vanish hu ζ
  have hdu : ∀ (j : Fin 3) (x : R3), R < ‖x‖ → (∂_{ej j} u) x = 0 :=
    fun j => lineDeriv_vanish_of_vanish hu _
  -- pointwise: either `‖x‖ < R'` (where `v = w`, `∂v = ∂w`) or `‖x‖ > R` (where `u`, `∂u`, `L u`
  -- vanish)
  have hcase : ∀ x : R3, ‖x‖ < R' ∨ R < ‖x‖ := fun x => by
    by_cases h : ‖x‖ < R'
    · exact Or.inl h
    · exact Or.inr (by linarith [not_lt.1 h])
  have h1 : crPair (crZetaOp ζ u) v = crPair (crZetaOp ζ u) w := by
    unfold crPair
    congr 1; funext x
    rcases hcase x with h | h
    · rw [hvw x h]
    · rw [hL x h, zero_mul, zero_mul]
  have h2 : ∀ x, ((∑ j, a x j ^ 2 : ℝ) : ℂ) * u x * conj (v x) =
      ((∑ j, a x j ^ 2 : ℝ) : ℂ) * u x * conj (w x) := fun x => by
    rcases hcase x with h | h
    · rw [hvw x h]
    · rw [hu x h, mul_zero, zero_mul, zero_mul]
  have h3 : ∀ (j : Fin 3) x, ((a x j : ℝ) : ℂ) * (∂_{ej j} u x * conj (v x) +
        u x * conj (∂_{ej j} v x)) =
      ((a x j : ℝ) : ℂ) * (∂_{ej j} u x * conj (w x) + u x * conj (∂_{ej j} w x)) := by
    intro j x
    rcases hcase x with h | h
    · rw [hvw x h, hdvw j x h]
    · rw [hu x h, hdu j x h]; simp
  unfold crQForm
  rw [h1]
  simp_rw [h2, h3]

end MathlibExt.Analysis.Scattering.CaroRogersLatticeSampling3D
