/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12ConvolutionCircle3D
public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D
public import MathlibExt.Analysis.Scattering.W12SourceBound3D

/-!
# RC1 rung 2: the convolution bound (3.10) of arXiv 2612.17170v3 in Haberman's frame, n = 3

Paper proof: `board-1215-sidework/RC1-w12-calderon/r2/CONVOLUTION_PROOF.md`, Steps 1-8.
The unit-scale pieces (Steps 1-7 in coordinates `ℝ × ℂ`) are in `W12ConvolutionBound3D`,
`W12ConvolutionTorus3D`, `W12ConvolutionCircle3D`. This file moves them to Haberman's symbol
`p_ζ = habSym τ F` on `ℝ³` and rescales.

* `tcEquiv b`: the measure-preserving coordinates `z ↦ (⟪b₀,z⟫, ⟪b₁,z⟫ + i⟪b₂,z⟫) ∈ ℝ × ℂ`.
* `tδ_le_habSym`: symbol comparison, `dist(y, S) ≤ √3 |p₁(y)|` with `y = tcEquiv b (k - e₂)`.
* `unitI_le_small`, `unitI_le_large`: the unit-scale integral
  `I(ζ) = ∫_{‖k‖ ≤ R} |p₁(k)|⁻¹ |p₁(k - ζ)|⁻¹ dk`.
* `w12_conv_bound` (**(3.10)**): for `R ≥ 0`, `τ > 0`, `η ≠ 0`, uniformly in the frame,
  `∫_{‖k‖ ≤ Rτ} |p_ζ(k)|⁻¹ |p_ζ(k - η)|⁻¹ dk ≤ C_R τ / (‖η‖² + τ‖η‖)`, `C_R = convC R`.
* `body_scalar` (**(3.7)**, first bound): `∫ G(η) K_τ(η) dη ≤ C_R τ Γ_G(τ)` for any measurable
  `G ≥ 0`, with `K_τ` the integral of (3.10) and `Γ_G = gammaW` of `W12SourceBound3D`.
* `body_principal` (**(3.7)**, principal term): with `m_τ(k,η) = p_ζ(k) + p_ζ(k - η) + ‖η‖²`,
  `∫ Gr(η) ∫_{‖k‖ ≤ Rτ} |m_τ|² |p_ζ(k)|⁻¹ |p_ζ(k - η)|⁻¹ dk dη ≤ B_R τ³ ∫ Gr`, `B_R = bodyC R`.

The paper's frame is `d_a(ξ) = -p_ζ(ξ + τe₂)`; a `d_a`-ball of radius `Rτ` lies in the `p_ζ`-ball
of radius `(R + 1)τ`, so the paper's (3.7) and (3.10) follow with `R + 1` in place of `R`.

## Scope

Per `(a, τ)`, not averaged. Not here: the Plancherel identification of `‖L_τ 𝒜 s 𝒜‖²_{𝔖₂}` with
the left sides (done by the trace-decay thread, PT3).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D

open MeasureTheory Real Set Metric
open scoped ENNReal InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12ConvolutionBound3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Coordinates `ℝ³ → ℝ × ℂ` -/

/-- `(y₀, (y₁, y₂)) ↦ (y₀, y₁ + i y₂)`. -/
def splitEquiv : (Fin 3 → ℝ) ≃ᵐ ℝ × ℂ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi.symm)

theorem measurePreserving_splitEquiv : MeasurePreserving splitEquiv := by
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_pi.symm

/-- Orthonormal coordinates in `ℝ × ℂ`. -/
def tcEquiv (b : OrthonormalBasis (Fin 3) ℝ R3) : R3 ≃ᵐ ℝ × ℂ :=
  (coordEquiv b).trans splitEquiv

theorem measurePreserving_tcEquiv (b : OrthonormalBasis (Fin 3) ℝ R3) :
    MeasurePreserving (tcEquiv b) :=
  (measurePreserving_coordEquiv b).trans measurePreserving_splitEquiv

theorem tcEquiv_fst (b : OrthonormalBasis (Fin 3) ℝ R3) (z : R3) :
    (tcEquiv b z).1 = ⟪b 0, z⟫_ℝ := by
  rw [← coordEquiv_apply]; rfl

theorem tcEquiv_snd (b : OrthonormalBasis (Fin 3) ℝ R3) (z : R3) :
    (tcEquiv b z).2 = (⟪b 1, z⟫_ℝ : ℂ) + (⟪b 2, z⟫_ℝ : ℂ) * Complex.I := by
  rw [← coordEquiv_apply, ← coordEquiv_apply]; rfl

theorem tcEquiv_sub (b : OrthonormalBasis (Fin 3) ℝ R3) (z w : R3) :
    tcEquiv b (z - w) = tcEquiv b z - tcEquiv b w := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, tcEquiv_fst, inner_sub_right]
  · simp only [Prod.snd_sub, tcEquiv_snd, inner_sub_right]; push_cast; ring

theorem norm_sq_eq_tc (b : OrthonormalBasis (Fin 3) ℝ R3) (z : R3) :
    ‖z‖ ^ 2 = (tcEquiv b z).1 ^ 2 + ‖(tcEquiv b z).2‖ ^ 2 := by
  rw [norm_sq_eq_coord b z, tcEquiv_fst, tcEquiv_snd, ← coordEquiv_apply, ← coordEquiv_apply,
    ← coordEquiv_apply, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

theorem tcEquiv_ne_zero (b : OrthonormalBasis (Fin 3) ℝ R3) {z : R3} (hz : z ≠ 0) :
    tcEquiv b z ≠ 0 := by
  intro h
  apply hz
  have := norm_sq_eq_tc b z
  rw [h] at this
  simpa using this

/-- `max(|y₁|, ‖y₂‖) ≥ ‖z‖ / 2` (in fact `≥ ‖z‖/√2`). -/
theorem half_norm_le_max (b : OrthonormalBasis (Fin 3) ℝ R3) (z : R3) :
    ‖z‖ / 2 ≤ max |(tcEquiv b z).1| ‖(tcEquiv b z).2‖ := by
  have h := norm_sq_eq_tc b z
  set s := max |(tcEquiv b z).1| ‖(tcEquiv b z).2‖
  have h1 : (tcEquiv b z).1 ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h2 : ‖(tcEquiv b z).2‖ ^ 2 ≤ s ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have hs : 0 ≤ s := le_trans (abs_nonneg _) (le_max_left _ _)
  nlinarith [norm_nonneg z]

/-! ## Symbol comparison (Step 1 in Haberman's frame) -/

/-- `p₁(e₂ + z) = 1 - ‖z‖² + 2i⟪e₁, z⟫`. -/
theorem habSym_one_e2_add (F : HabFrame) (z : R3) :
    habSym 1 F (F.e2 + z) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪F.e1, z⟫_ℝ : ℝ) : ℂ) * Complex.I := by
  have h1 : F.e2 + z - (1 : ℝ) • F.e2 = z := by rw [one_smul]; abel
  rw [habSym_eq_shift, h1, inner_add_right, F.inner_e1_e2]
  push_cast; ring

/-- **Symbol comparison**: `dist(y, S) ≤ √3 |p₁(k)|`, `y = tcEquiv b (k - e₂)`. -/
theorem tδ_le_habSym (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3) (h0 : b 0 = F.e1)
    (k : R3) : tδ (tcEquiv b (k - F.e2)) ≤ √3 * ‖habSym 1 F k‖ := by
  set z := k - F.e2
  have hk : k = F.e2 + z := by simp [z]
  set t := (tcEquiv b z).1
  set w := ‖(tcEquiv b z).2‖
  have hn := norm_sq_eq_tc b z
  have ht : ⟪F.e1, z⟫_ℝ = t := by rw [← h0, ← tcEquiv_fst]
  have hp : ‖habSym 1 F k‖ ^ 2 = (t ^ 2 + w ^ 2 - 1) ^ 2 + 4 * t ^ 2 := by
    rw [hk, habSym_one_e2_add, Complex.sq_norm, Complex.normSq_add_mul_I, ht, hn]; ring
  have key := w12_symbol_lower t w (norm_nonneg _)
  rw [tδ]
  rw [show √3 * ‖habSym 1 F k‖ = √(3 * ‖habSym 1 F k‖ ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]]
  exact Real.sqrt_le_sqrt (by rw [hp]; exact key)

/-- `(‖a‖ₑ ‖b‖ₑ)⁻¹ ≤ 3 (tδ y tδ y')⁻¹` from the symbol comparison. -/
theorem inv_enorm_mul_le {a b : ℂ} {u v : ℝ} (hu : u ≤ √3 * ‖a‖) (hv : v ≤ √3 * ‖b‖)
    (hv0 : 0 ≤ v) :
    (‖a‖ₑ * ‖b‖ₑ)⁻¹ ≤ 3 * (ENNReal.ofReal (u * v))⁻¹ := by
  have huv : u * v ≤ 3 * (‖a‖ * ‖b‖) := by
    calc u * v ≤ (√3 * ‖a‖) * (√3 * ‖b‖) := mul_le_mul hu hv hv0 (by positivity)
      _ = 3 * (‖a‖ * ‖b‖) := by
        rw [show (√3 * ‖a‖) * (√3 * ‖b‖) = (√3 * √3) * (‖a‖ * ‖b‖) by ring,
          Real.mul_self_sqrt (by norm_num)]
  have h1 : ENNReal.ofReal (u * v) ≤ 3 * (‖a‖ₑ * ‖b‖ₑ) := by
    calc ENNReal.ofReal (u * v) ≤ ENNReal.ofReal (3 * (‖a‖ * ‖b‖)) := ENNReal.ofReal_le_ofReal huv
      _ = 3 * (‖a‖ₑ * ‖b‖ₑ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_norm, ofReal_norm]; norm_num
  have h3 : (3 : ℝ≥0∞) * (3 * (‖a‖ₑ * ‖b‖ₑ))⁻¹ = (‖a‖ₑ * ‖b‖ₑ)⁻¹ := by
    rw [ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [← h3]
  exact mul_le_mul_right (ENNReal.inv_le_inv.2 h1) 3

/-- `‖a‖ₑ⁻¹ ≤ 2 (tδ y)⁻¹` from the symbol comparison (`√3 ≤ 2`). -/
theorem inv_enorm_le {a : ℂ} {u : ℝ} (hu : u ≤ √3 * ‖a‖) :
    (‖a‖ₑ)⁻¹ ≤ 2 * (ENNReal.ofReal u)⁻¹ := by
  have h3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hu' : u ≤ 2 * ‖a‖ := hu.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  have h1 : ENNReal.ofReal u ≤ 2 * ‖a‖ₑ := by
    calc ENNReal.ofReal u ≤ ENNReal.ofReal (2 * ‖a‖) := ENNReal.ofReal_le_ofReal hu'
      _ = 2 * ‖a‖ₑ := by rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm]; norm_num
  have h3' : (2 : ℝ≥0∞) * (2 * ‖a‖ₑ)⁻¹ = (‖a‖ₑ)⁻¹ := by
    rw [ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [← h3']
  exact mul_le_mul_right (ENNReal.inv_le_inv.2 h1) 2

theorem volume_closedBall_le {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : R3) R) ≤ ENNReal.ofReal (8 * R ^ 3) := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := Real.pi_lt_four
  have : 0 ≤ R ^ 3 := by positivity
  nlinarith

/-! ## The unit-scale integral -/

/-- `I(ζ) = ∫_{‖k‖ ≤ R} |p₁(k)|⁻¹ |p₁(k - ζ)|⁻¹ dk` (`τ = 1`). -/
def unitI (F : HabFrame) (R : ℝ) (ζ : R3) : ℝ≥0∞ :=
  ∫⁻ k in closedBall (0 : R3) R, (‖habSym 1 F k‖ₑ * ‖habSym 1 F (k - ζ)‖ₑ)⁻¹

/-- The coordinate map `k ↦ tcEquiv b (k - e₂)`, centred on the zero circle of `p₁`. -/
def phiEquiv (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3) : R3 ≃ᵐ ℝ × ℂ :=
  (MeasurableEquiv.subRight F.e2).trans (tcEquiv b)

theorem phiEquiv_apply (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3) (k : R3) :
    phiEquiv F b k = tcEquiv b (k - F.e2) := rfl

theorem measurePreserving_phiEquiv (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3) :
    MeasurePreserving (phiEquiv F b) :=
  (measurePreserving_sub_right volume F.e2).trans (measurePreserving_tcEquiv b)

theorem phiEquiv_sub (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3) (k ζ : R3) :
    tcEquiv b (k - ζ - F.e2) = phiEquiv F b k - tcEquiv b ζ := by
  rw [phiEquiv_apply, ← tcEquiv_sub, sub_right_comm]

/-- Transport of a set integral and of the volume along `phiEquiv`. -/
theorem setLIntegral_phi (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3) (g : ℝ × ℂ → ℝ≥0∞)
    (B : Set R3) :
    ∫⁻ k in B, g (phiEquiv F b k) = ∫⁻ y in phiEquiv F b '' B, g y :=
  (measurePreserving_phiEquiv F b).setLIntegral_comp_emb (phiEquiv F b).measurableEmbedding g B

theorem volume_image_phi (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3) (B : Set R3) :
    volume (phiEquiv F b '' B) = volume B := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact ((measurePreserving_phiEquiv F b).symm (phiEquiv F b)).measure_preimage_equiv B

/-- **Unit scale, all shifts**: `I(ζ) ≤ 3 (4 |B_R| + 3π (K_{ζ'} + K_{-ζ'}))`, `ζ' = tcEquiv b ζ`. -/
theorem unitI_le_circK (F : HabFrame) (b : OrthonormalBasis (Fin 3) ℝ R3) (h0 : b 0 = F.e1)
    (R : ℝ) (ζ : R3) :
    unitI F R ζ ≤ 3 * (4 * volume (closedBall (0 : R3) R)
      + ENNReal.ofReal (3 * π) * (circK (tcEquiv b ζ) + circK (-tcEquiv b ζ))) := by
  set ζ' := tcEquiv b ζ
  set g : ℝ × ℂ → ℝ≥0∞ := fun y => (ENNReal.ofReal (tδ y * tδ (y - ζ')))⁻¹
  calc unitI F R ζ ≤ ∫⁻ k in closedBall (0 : R3) R, 3 * g (phiEquiv F b k) := by
        refine lintegral_mono fun k => ?_
        have h1 := tδ_le_habSym F b h0 k
        have h2 := tδ_le_habSym F b h0 (k - ζ)
        rw [phiEquiv_sub] at h2
        exact inv_enorm_mul_le h1 h2 (Real.sqrt_nonneg _)
    _ = 3 * ∫⁻ y in phiEquiv F b '' closedBall (0 : R3) R, g y := by
        rw [lintegral_const_mul' _ _ (by norm_num), setLIntegral_phi]
    _ ≤ 3 * (4 * volume (phiEquiv F b '' closedBall (0 : R3) R)
          + ENNReal.ofReal (3 * π) * (circK ζ' + circK (-ζ'))) :=
        mul_le_mul_right (setLIntegral_inv_tδ_mul_le ζ' _) 3
    _ = _ := by rw [volume_image_phi]

/-- `max(|ζ₁|, ‖ζ₂‖) ≤ ‖z‖`. -/
theorem max_le_norm (b : OrthonormalBasis (Fin 3) ℝ R3) (z : R3) :
    max |(tcEquiv b z).1| ‖(tcEquiv b z).2‖ ≤ ‖z‖ := by
  have h := norm_sq_eq_tc b z
  refine max_le ?_ ?_
  · refine (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq_abs]; nlinarith [sq_nonneg ‖(tcEquiv b z).2‖]
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by nlinarith [sq_nonneg (tcEquiv b z).1])

/-- **Unit scale, real form** (`ζ ≠ 0`, `R ≥ 0`):
`I(ζ) ≤ 96 R³ + 36π² (4 + 3‖ζ‖) + 72π²/‖ζ‖`. -/
theorem unitI_le_real (F : HabFrame) {R : ℝ} (hR : 0 ≤ R) {ζ : R3} (hζ : ζ ≠ 0) :
    unitI F R ζ ≤ ENNReal.ofReal (96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * ‖ζ‖) + 72 * π ^ 2 / ‖ζ‖) := by
  obtain ⟨b, h0, -⟩ := F.exists_basis
  set ζ' := tcEquiv b ζ
  have hζ' : ζ' ≠ 0 := tcEquiv_ne_zero b hζ
  set s := max |ζ'.1| ‖ζ'.2‖ with hs
  have hsn : max |(-ζ').1| ‖(-ζ').2‖ = s := by simp [hs]
  have hz : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hs1 : ‖ζ‖ / 2 ≤ s := half_norm_le_max b ζ
  have hs2 : s ≤ ‖ζ‖ := max_le_norm b ζ
  have hs0 : 0 < s := by linarith
  set L := 1 + 3 * Real.log (2 + s) + log⁺ (1 / s)
  have hK : circK ζ' ≤ ENNReal.ofReal (2 * π * L) := circK_le ζ' hζ'
  have hK' : circK (-ζ') ≤ ENNReal.ofReal (2 * π * L) := by
    have := circK_le (-ζ') (neg_ne_zero.2 hζ'); rwa [hsn] at this
  have hlog : Real.log (2 + s) ≤ 1 + ‖ζ‖ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + s by linarith); linarith
  have hplog : log⁺ (1 / s) ≤ 2 / ‖ζ‖ := by
    refine (Real.posLog_le_abs _).trans ?_
    rw [abs_of_pos (by positivity), div_le_div_iff₀ hs0 hz]; linarith
  have hL : L ≤ 4 + 3 * ‖ζ‖ + 2 / ‖ζ‖ := by simp only [L]; linarith
  have hL0 : 0 ≤ L := by
    have : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith)
    have : 0 ≤ log⁺ (1 / s) := Real.posLog_nonneg
    simp only [L]; linarith
  refine (unitI_le_circK F b h0 R ζ).trans ?_
  have hV := volume_closedBall_le (R := R) hR
  calc 3 * (4 * volume (closedBall (0 : R3) R) + ENNReal.ofReal (3 * π) * (circK ζ' + circK (-ζ')))
      ≤ 3 * (4 * ENNReal.ofReal (8 * R ^ 3) + ENNReal.ofReal (3 * π) *
          (ENNReal.ofReal (2 * π * L) + ENNReal.ofReal (2 * π * L))) := by gcongr
    _ = ENNReal.ofReal (96 * R ^ 3 + 36 * π ^ 2 * L) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have : 36 * π ^ 2 * L ≤ 36 * π ^ 2 * (4 + 3 * ‖ζ‖ + 2 / ‖ζ‖) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
        have he : 36 * π ^ 2 * (4 + 3 * ‖ζ‖ + 2 / ‖ζ‖) =
            36 * π ^ 2 * (4 + 3 * ‖ζ‖) + 72 * π ^ 2 / ‖ζ‖ := by ring
        linarith

/-- `∫_S dist(y, S₀)⁻¹ ≤ 2|S| + 3π²` for every set `S ⊆ ℝ × ℂ`. -/
theorem setLIntegral_inv_tδ_le (S : Set (ℝ × ℂ)) :
    ∫⁻ y in S, (ENNReal.ofReal (tδ y))⁻¹ ≤ 2 * volume S + ENNReal.ofReal (3 * π ^ 2) := by
  set N := {y : ℝ × ℂ | tδ y < 1 / 2}
  set f : ℝ × ℂ → ℝ≥0∞ := N.indicator
    (fun y => (ENNReal.ofReal (tδ y * max (tδ y) ((fun _ : ℝ => (1 : ℝ)) (Complex.arg y.2))))⁻¹)
  have hf : Measurable f := by
    refine Measurable.indicator ?_ (measurableSet_lt measurable_tδ measurable_const)
    exact (ENNReal.measurable_ofReal.comp (measurable_tδ.mul (measurable_tδ.max
      measurable_const))).inv
  have hpt : ∀ y, (ENNReal.ofReal (tδ y))⁻¹ ≤ f y + 2 := by
    intro y
    by_cases hy : tδ y < 1 / 2
    · refine le_trans (le_of_eq ?_) le_self_add
      rw [show f y = _ from Set.indicator_of_mem (show y ∈ N from hy) _]
      beta_reduce
      rw [max_eq_right (by linarith), mul_one]
    · refine le_trans ?_ le_add_self
      have h : (1 / 2 : ℝ) ≤ tδ y := not_lt.mp hy
      calc (ENNReal.ofReal (tδ y))⁻¹ ≤ (ENNReal.ofReal (1 / 2))⁻¹ :=
            ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal h)
        _ = 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have htor := torus_lintegral_le (fun _ => (1 : ℝ)) measurable_const
  have hinner : ∫⁻ σ in Ioo (-π) π, ∫⁻ r in Ioo (0 : ℝ) (1 / 2),
      (ENNReal.ofReal (max r ((fun _ : ℝ => (1 : ℝ)) σ)))⁻¹ = ENNReal.ofReal (π ^ 2 / π) := by
    have h1 : ∀ σ : ℝ, ∫⁻ r in Ioo (0 : ℝ) (1 / 2),
        (ENNReal.ofReal (max r ((fun _ : ℝ => (1 : ℝ)) σ)))⁻¹ = ENNReal.ofReal (1 / 2) := by
      intro σ
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ≥0∞)) (fun r hr => by
        beta_reduce; rw [max_eq_right (by linarith [hr.2]), ENNReal.ofReal_one, inv_one])]
      rw [setLIntegral_const, one_mul, Real.volume_Ioo]; norm_num
    refine (lintegral_congr fun σ => h1 σ).trans ?_
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; field_simp; ring
  calc ∫⁻ y in S, (ENNReal.ofReal (tδ y))⁻¹ ≤ ∫⁻ y in S, (f y + 2) := lintegral_mono hpt
    _ = (∫⁻ y in S, f y) + 2 * volume S := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
    _ ≤ (∫⁻ y, f y) + 2 * volume S := add_le_add (setLIntegral_le_lintegral _ _) le_rfl
    _ ≤ ENNReal.ofReal (3 * π) * ENNReal.ofReal (π ^ 2 / π) + 2 * volume S := by
        rw [← hinner]; exact add_le_add htor le_rfl
    _ = _ := by
        rw [add_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp

theorem two_mul_ofReal (a : ℝ) :
    (2 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
  rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- **Unit scale, large shifts**: for `‖ζ‖ ≥ 2R + 8`, `I(ζ) ≤ 16 (16 R³ + 3π²) / ‖ζ‖²`. -/
theorem unitI_le_large (F : HabFrame) {R : ℝ} (hR : 0 ≤ R) {ζ : R3} (hζ : 2 * R + 8 ≤ ‖ζ‖) :
    unitI F R ζ ≤ ENNReal.ofReal (16 * (16 * R ^ 3 + 3 * π ^ 2) / ‖ζ‖ ^ 2) := by
  obtain ⟨b, h0, -⟩ := F.exists_basis
  have hz : 0 < ‖ζ‖ := by linarith
  set c := ENNReal.ofReal (8 / ‖ζ‖ ^ 2)
  have hpt : ∀ k ∈ closedBall (0 : R3) R, (‖habSym 1 F k‖ₑ * ‖habSym 1 F (k - ζ)‖ₑ)⁻¹ ≤
      c * (2 * (ENNReal.ofReal (tδ (phiEquiv F b k)))⁻¹) := by
    intro k hk
    have hk' : ‖k‖ ≤ R := mem_closedBall_zero_iff.mp hk
    have hkz : ‖ζ‖ / 2 ≤ ‖k - ζ‖ := by
      have := norm_sub_norm_le ζ k; rw [norm_sub_rev] at this; linarith
    have hfar : ‖ζ‖ ^ 2 / 8 ≤ ‖habSym 1 F (k - ζ)‖ := by
      have h4 : 4 * (1 : ℝ) ≤ ‖k - ζ‖ := by linarith
      have := half_norm_sq_le_norm_habSym zero_le_one F h4
      have : (‖ζ‖ / 2) ^ 2 ≤ ‖k - ζ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hkz 2
      nlinarith
    rw [ENNReal.mul_inv (Or.inr eNorm_ne_top) (Or.inl eNorm_ne_top), mul_comm]
    refine mul_le_mul' ?_ (inv_enorm_le (tδ_le_habSym F b h0 k))
    rw [← ofReal_norm]
    show _ ≤ ENNReal.ofReal (8 / ‖ζ‖ ^ 2)
    rw [show 8 / ‖ζ‖ ^ 2 = (‖ζ‖ ^ 2 / 8)⁻¹ by rw [inv_div],
      ENNReal.ofReal_inv_of_pos (by positivity)]
    exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hfar)
  have hV := volume_closedBall_le (R := R) hR
  calc unitI F R ζ ≤ ∫⁻ k in closedBall (0 : R3) R,
        c * (2 * (ENNReal.ofReal (tδ (phiEquiv F b k)))⁻¹) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with k hk using hpt k hk
    _ = c * (2 * ∫⁻ y in phiEquiv F b '' closedBall (0 : R3) R, (ENNReal.ofReal (tδ y))⁻¹) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num),
          setLIntegral_phi F b (fun y => (ENNReal.ofReal (tδ y))⁻¹)]
    _ ≤ c * (2 * (2 * ENNReal.ofReal (8 * R ^ 3) + ENNReal.ofReal (3 * π ^ 2))) := by
        gcongr
        refine (setLIntegral_inv_tδ_le _).trans ?_
        rw [volume_image_phi]; gcongr
    _ = _ := by
        rw [two_mul_ofReal _, ← ENNReal.ofReal_add (by positivity) (by positivity),
          two_mul_ofReal _, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring

/-- The constant of (3.10): `M = 2R + 8`,
`C_R = (1 + M)((96R³ + 36π²(4 + 3M))M + 72π²) + 32(16R³ + 3π²)`. -/
def convC (R : ℝ) : ℝ :=
  (1 + (2 * R + 8)) * ((96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * (2 * R + 8))) * (2 * R + 8)
    + 72 * π ^ 2) + 32 * (16 * R ^ 3 + 3 * π ^ 2)

theorem convC_pos {R : ℝ} (hR : 0 ≤ R) : 0 < convC R := by unfold convC; positivity

/-- **Unit scale (3.10)**: `I(ζ) ≤ C_R / (‖ζ‖ + ‖ζ‖²)` for `R ≥ 0`, `ζ ≠ 0`. -/
theorem unitI_le (F : HabFrame) {R : ℝ} (hR : 0 ≤ R) {ζ : R3} (hζ : ζ ≠ 0) :
    unitI F R ζ ≤ ENNReal.ofReal (convC R / (‖ζ‖ + ‖ζ‖ ^ 2)) := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  set n := ‖ζ‖
  set M := 2 * R + 8
  have hM : 8 ≤ M := by simp only [M]; linarith
  have hR3 : 0 ≤ R ^ 3 := by positivity
  have hpi : 0 < π ^ 2 := by positivity
  rcases le_or_gt n M with hs | hl
  · refine (unitI_le_real F hR hζ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ (by positivity)]
    have hX : (96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * n) + 72 * π ^ 2 / n) * (n + n ^ 2) =
        (96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * n)) * (n * (1 + n)) + 72 * π ^ 2 * (1 + n) := by
      field_simp
    rw [hX]
    have hP : 96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * n) ≤ 96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * M) := by
      nlinarith
    have hQ : n * (1 + n) ≤ M * (1 + M) := by nlinarith
    have h1 : (96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * n)) * (n * (1 + n)) ≤
        (96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * M)) * (M * (1 + M)) :=
      mul_le_mul hP hQ (by positivity) (by positivity)
    have h2 : 72 * π ^ 2 * (1 + n) ≤ 72 * π ^ 2 * (1 + M) := by nlinarith
    have : convC R = (1 + M) * ((96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * M)) * M + 72 * π ^ 2)
        + 32 * (16 * R ^ 3 + 3 * π ^ 2) := rfl
    rw [this]; nlinarith
  · refine (unitI_le_large F hR hl.le).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : 0 ≤ (1 + M) * ((96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * M)) * M + 72 * π ^ 2) := by
      positivity
    have : convC R = (1 + M) * ((96 * R ^ 3 + 36 * π ^ 2 * (4 + 3 * M)) * M + 72 * π ^ 2)
        + 32 * (16 * R ^ 3 + 3 * π ^ 2) := rfl
    rw [this]
    have hK : 0 ≤ 16 * R ^ 3 + 3 * π ^ 2 := by positivity
    have hn1 : n + n ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hn1 hK, mul_nonneg hc (sq_nonneg n)]

/-! ## Step 8: rescaling -/

theorem lintegral_comp_smul_R3' (f : R3 → ℝ≥0∞) (hf : Measurable f) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ x, f x = ENNReal.ofReal (τ ^ 3) * ∫⁻ x, f (τ • x) := by
  have hm : Measurable (fun x : R3 => τ • x) := measurable_const_smul τ
  rw [← lintegral_map hf hm, Measure.map_addHaar_smul volume hτ.ne', lintegral_smul_measure,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

theorem continuous_habSym (τ : ℝ) (F : HabFrame) : Continuous (habSym τ F) := by
  unfold habSym; fun_prop

/-- Rescaling: `∫_{‖k‖ ≤ Rτ} |p_ζ(k)|⁻¹|p_ζ(k - η)|⁻¹ = τ⁻¹ I(η/τ)`. -/
theorem lintegral_habSym_eq_unitI (F : HabFrame) (R : ℝ) {τ : ℝ} (hτ : 0 < τ) (η : R3) :
    ∫⁻ k in closedBall (0 : R3) (R * τ), (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹ =
      ENNReal.ofReal τ⁻¹ * unitI F R (τ⁻¹ • η) := by
  set f : R3 → ℝ≥0∞ := fun k => (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹
  have hf : Measurable f :=
    (((continuous_habSym τ F).measurable.eNorm).mul
      (((continuous_habSym τ F).comp (continuous_sub_right η)).measurable.eNorm)).inv
  have hc0 : ENNReal.ofReal (τ ^ 4) ≠ 0 := by simp; positivity
  have hpt : ∀ x : R3, (closedBall (0 : R3) (R * τ)).indicator f (τ • x) =
      (closedBall (0 : R3) R).indicator
        (fun x => (ENNReal.ofReal (τ ^ 4))⁻¹ *
          (‖habSym 1 F x‖ₑ * ‖habSym 1 F (x - τ⁻¹ • η)‖ₑ)⁻¹) x := by
    intro x
    have hmem : τ • x ∈ closedBall (0 : R3) (R * τ) ↔ x ∈ closedBall (0 : R3) R := by
      simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
      rw [mul_comm R τ]; exact mul_le_mul_iff_of_pos_left hτ
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx]
      have hsub : τ • x - η = τ • (x - τ⁻¹ • η) := by
        rw [smul_sub, smul_inv_smul₀ hτ.ne']
      simp only [f, hsub, habSym_smul, eNorm_mul]
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [show ENNReal.ofReal (τ ^ 2) * ‖habSym 1 F x‖ₑ *
          (ENNReal.ofReal (τ ^ 2) * ‖habSym 1 F (x - τ⁻¹ • η)‖ₑ) =
          ENNReal.ofReal (τ ^ 4) * (‖habSym 1 F x‖ₑ * ‖habSym 1 F (x - τ⁻¹ • η)‖ₑ) by
        rw [show τ ^ 4 = τ ^ 2 * τ ^ 2 by ring, ENNReal.ofReal_mul (by positivity)]; ring]
      exact ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)
    · rw [Set.indicator_of_notMem (fun h => hx (hmem.1 h)), Set.indicator_of_notMem hx]
  rw [← lintegral_indicator measurableSet_closedBall,
    lintegral_comp_smul_R3' _ (hf.indicator measurableSet_closedBall) hτ]
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul' _ _ (by simpa using hc0),
    ← mul_assoc, unitI]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- **(3.10), n = 3, in Haberman's frame.** For `R ≥ 0`, `τ > 0`, `η ≠ 0`:
`∫_{‖k‖ ≤ Rτ} |p_ζ(k)|⁻¹ |p_ζ(k - η)|⁻¹ dk ≤ C_R τ / (‖η‖² + τ‖η‖)`, uniformly in the frame. -/
theorem w12_conv_bound (F : HabFrame) {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) {η : R3}
    (hη : η ≠ 0) :
    ∫⁻ k in closedBall (0 : R3) (R * τ), (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹ ≤
      ENNReal.ofReal (convC R * τ / (‖η‖ ^ 2 + τ * ‖η‖)) := by
  rw [lintegral_habSym_eq_unitI F R hτ η]
  have hζ : τ⁻¹ • η ≠ 0 := smul_ne_zero (inv_ne_zero hτ.ne') hη
  refine (mul_le_mul_right (unitI_le F hR hζ) _).trans (le_of_eq ?_)
  have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
  rw [← ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hτ]
  congr 1
  field_simp
  ring

/-! ## (3.7), first body bound: the scalar form -/

/-- **(3.7a)**, the scalar body bound, per `(a, τ)`: for every measurable `G ≥ 0` (`G = |ŝ|²`),
`∫ G(η) ∫_{‖k‖ ≤ Rτ} |p_ζ(k)|⁻¹|p_ζ(k - η)|⁻¹ dk dη ≤ C_R τ Γ_G(τ)`,
`Γ_G(τ) = ∫ G(η)/(‖η‖² + τ‖η‖) dη` (`gammaW`). -/
theorem body_scalar (F : HabFrame) {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (G : R3 → ℝ≥0∞) :
    ∫⁻ η, G η * ∫⁻ k in closedBall (0 : R3) (R * τ),
        (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹
      ≤ ENNReal.ofReal (convC R) * ENNReal.ofReal τ * gammaW τ G := by
  rw [gammaW, ← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure R3)) 0)]
    with η hη
  have hη0 : η ≠ 0 := hη
  have hn : 0 < ‖η‖ := norm_pos_iff.2 hη0
  calc G η * ∫⁻ k in closedBall (0 : R3) (R * τ), (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹
      ≤ G η * ENNReal.ofReal (convC R * τ / (‖η‖ ^ 2 + τ * ‖η‖)) :=
        mul_le_mul_right (w12_conv_bound F hR hτ hη0) _
    _ = _ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by have := convC_pos hR; positivity),
          ENNReal.ofReal_mul (convC_pos hR).le, ENNReal.ofReal_inv_of_pos (by positivity)]
        ring

/-! ## Shifted balls -/

/-- `∫_{‖y‖ ≤ R} |p₁(y - c)|⁻¹ dy ≤ 2(16R³ + 3π²)` for every shift `c`. -/
theorem setLIntegral_inv_habSym_shift_le (F : HabFrame) {R : ℝ} (hR : 0 ≤ R) (c : R3) :
    ∫⁻ y in closedBall (0 : R3) R, (‖habSym 1 F (y - c)‖ₑ)⁻¹ ≤
      ENNReal.ofReal (2 * (16 * R ^ 3 + 3 * π ^ 2)) := by
  obtain ⟨b, h0, -⟩ := F.exists_basis
  set e : R3 ≃ᵐ ℝ × ℂ := (MeasurableEquiv.subRight c).trans (phiEquiv F b)
  have he : MeasurePreserving e :=
    (measurePreserving_sub_right volume c).trans (measurePreserving_phiEquiv F b)
  have hev : ∀ y, e y = phiEquiv F b (y - c) := fun y => rfl
  have hV := volume_closedBall_le (R := R) hR
  calc ∫⁻ y in closedBall (0 : R3) R, (‖habSym 1 F (y - c)‖ₑ)⁻¹
      ≤ ∫⁻ y in closedBall (0 : R3) R, 2 * (ENNReal.ofReal (tδ (e y)))⁻¹ :=
        lintegral_mono fun y => by rw [hev]; exact inv_enorm_le (tδ_le_habSym F b h0 _)
    _ = 2 * ∫⁻ z in e '' closedBall (0 : R3) R, (ENNReal.ofReal (tδ z))⁻¹ := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          he.setLIntegral_comp_emb e.measurableEmbedding (fun z => (ENNReal.ofReal (tδ z))⁻¹)]
    _ ≤ 2 * (2 * ENNReal.ofReal (8 * R ^ 3) + ENNReal.ofReal (3 * π ^ 2)) := by
        gcongr
        refine (setLIntegral_inv_tδ_le _).trans ?_
        rw [MeasurableEquiv.image_eq_preimage_symm, (he.symm e).measure_preimage_equiv]
        gcongr
    _ = _ := by
        rw [two_mul_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul_ofReal]
        congr 1; ring

/-! ## (3.7), second body bound: the principal term -/

/-- The principal multiplier `p_ζ(k) + p_ζ(k - η) + ‖η‖²` (`= -2 · ½(d(ξ) + d(ξ - η) - |η|²)` in
the paper's frame `d = -p_ζ(· + τe₂)`). -/
def mSym (τ : ℝ) (F : HabFrame) (k η : R3) : ℂ :=
  habSym τ F k + habSym τ F (k - η) + ((‖η‖ ^ 2 : ℝ) : ℂ)

theorem self_mul_inv_le_one (x : ℝ≥0∞) : x * x⁻¹ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rcases eq_or_ne x ∞ with rfl | ht
  · simp
  rw [ENNReal.mul_inv_cancel h0 ht]

/-- `x² (xy)⁻¹ ≤ x y⁻¹` for finite `x, y`. -/
theorem sq_mul_inv_mul_le {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    x ^ 2 * (x * y)⁻¹ ≤ x * y⁻¹ := by
  rw [ENNReal.mul_inv (Or.inr hy) (Or.inl hx)]
  calc x ^ 2 * (x⁻¹ * y⁻¹) = x * (x * x⁻¹) * y⁻¹ := by ring
    _ ≤ x * 1 * y⁻¹ := by gcongr; exact self_mul_inv_le_one x
    _ = x * y⁻¹ := by rw [mul_one]

/-- `‖p₁(y - ζ) + ‖ζ‖²‖ ≤ ‖y‖² + 2‖y‖‖ζ‖ + 4‖y - ζ‖`. -/
theorem norm_habSym_sub_add_le (F : HabFrame) (y ζ : R3) :
    ‖habSym 1 F (y - ζ) + ((‖ζ‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖y‖ ^ 2 + 2 * ‖y‖ * ‖ζ‖ + 4 * ‖y - ζ‖ := by
  have hx : ‖y - ζ‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, ζ⟫_ℝ + ‖ζ‖ ^ 2 := norm_sub_sq_real y ζ
  have hyz : |⟪y, ζ⟫_ℝ| ≤ ‖y‖ * ‖ζ‖ := abs_real_inner_le_norm y ζ
  have h2 : |⟪F.e2, y - ζ⟫_ℝ| ≤ ‖y - ζ‖ := by
    have := abs_real_inner_le_norm F.e2 (y - ζ); rwa [F.norm_e2, one_mul] at this
  have h1 : |⟪F.e1, y - ζ⟫_ℝ| ≤ ‖y - ζ‖ := by
    have := abs_real_inner_le_norm F.e1 (y - ζ); rwa [F.norm_e1, one_mul] at this
  set u := ⟪y, ζ⟫_ℝ
  set v := ⟪F.e2, y - ζ⟫_ℝ
  set w := ⟪F.e1, y - ζ⟫_ℝ
  have hz : habSym 1 F (y - ζ) + ((‖ζ‖ ^ 2 : ℝ) : ℂ) =
      ((-‖y‖ ^ 2 + 2 * u + 2 * v : ℝ) : ℂ) + ((2 * w : ℝ) : ℂ) * Complex.I := by
    simp only [habSym, u, v, w]; rw [hx]; push_cast; ring
  rw [hz, Complex.norm_add_mul_I]
  set X := -‖y‖ ^ 2 + 2 * u + 2 * v
  have hX : |X| ≤ ‖y‖ ^ 2 + 2 * ‖y‖ * ‖ζ‖ + 2 * ‖y - ζ‖ := by
    have := abs_le.1 hyz; have := abs_le.1 h2
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg ‖y‖]
  have hW : |2 * w| ≤ 2 * ‖y - ζ‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsum : √(X ^ 2 + (2 * w) ^ 2) ≤ |X| + |2 * w| := by
    rw [show |X| + |2 * w| = √((|X| + |2 * w|) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [← sq_abs X, ← sq_abs (2 * w)]
    nlinarith [abs_nonneg X, abs_nonneg (2 * w)]
  linarith

/-- The unit-scale principal integral `∫_{‖y‖ ≤ R} |m₁(y, ζ)|² |p₁(y)|⁻¹ |p₁(y - ζ)|⁻¹ dy`. -/
def unitM (F : HabFrame) (R : ℝ) (ζ : R3) : ℝ≥0∞ :=
  ∫⁻ y in closedBall (0 : R3) R,
    ‖mSym 1 F y ζ‖ₑ ^ 2 * (‖habSym 1 F y‖ₑ * ‖habSym 1 F (y - ζ)‖ₑ)⁻¹

/-- The shifted-ball constant `E_R = 2(16R³ + 3π²)`. -/
def ballE (R : ℝ) : ℝ := 2 * (16 * R ^ 3 + 3 * π ^ 2)

/-- The unit-scale constant of (3.7b), `M = 2R + 8`. -/
def bodyC (R : ℝ) : ℝ :=
  3 * (3 * (R ^ 2 + 1) * ballE R + 3 * ((R + (2 * R + 8)) ^ 2 + 1) * ballE R
    + convC R * (2 * R + 8) ^ 3)
  + 8 * (4 * R ^ 2 + 6 * R + 7) ^ 2 * ballE R

theorem measurable_inv_habSym_comp (F : HabFrame) (c : R3) :
    Measurable fun y : R3 => (‖habSym 1 F (y - c)‖ₑ)⁻¹ :=
  ((continuous_habSym 1 F).comp (continuous_sub_right c)).measurable.eNorm.inv

/-- **Unit scale, small shifts** (`‖ζ‖ ≤ 2R + 8`). -/
theorem unitM_le_small (F : HabFrame) {R : ℝ} (hR : 0 ≤ R) {ζ : R3} (hζ : ‖ζ‖ ≤ 2 * R + 8) :
    unitM F R ζ ≤ ENNReal.ofReal (3 * (3 * (R ^ 2 + 1) * ballE R
      + 3 * ((R + (2 * R + 8)) ^ 2 + 1) * ballE R + convC R * (2 * R + 8) ^ 3)) := by
  set M := 2 * R + 8
  set A := ENNReal.ofReal (3 * (R ^ 2 + 1))
  set B := ENNReal.ofReal (3 * ((R + M) ^ 2 + 1))
  set n := ‖ζ‖
  have hE0 := setLIntegral_inv_habSym_shift_le F hR 0
  simp only [sub_zero] at hE0
  have hEζ := setLIntegral_inv_habSym_shift_le F hR ζ
  have hpt : ∀ y ∈ closedBall (0 : R3) R,
      ‖mSym 1 F y ζ‖ₑ ^ 2 * (‖habSym 1 F y‖ₑ * ‖habSym 1 F (y - ζ)‖ₑ)⁻¹ ≤
        3 * (A * (‖habSym 1 F (y - ζ)‖ₑ)⁻¹ + B * (‖habSym 1 F y‖ₑ)⁻¹
          + ENNReal.ofReal (n ^ 4) * (‖habSym 1 F y‖ₑ * ‖habSym 1 F (y - ζ)‖ₑ)⁻¹) := by
    intro y hy
    have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
    set a := habSym 1 F y
    set b := habSym 1 F (y - ζ)
    have ha : ‖a‖ ≤ 3 * (R ^ 2 + 1) := by
      have := norm_habSym_le zero_le_one F y
      have : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy' 2
      nlinarith
    have hb : ‖b‖ ≤ 3 * ((R + M) ^ 2 + 1) := by
      have := norm_habSym_le zero_le_one F (y - ζ)
      have h1 : ‖y - ζ‖ ≤ R + M := (norm_sub_le y ζ).trans (by linarith)
      have : ‖y - ζ‖ ^ 2 ≤ (R + M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith
    have hm : ‖mSym 1 F y ζ‖ ≤ ‖a‖ + ‖b‖ + n ^ 2 := by
      refine (norm_add₃_le).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hm2 : ‖mSym 1 F y ζ‖ₑ ^ 2 ≤ 3 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 + ENNReal.ofReal (n ^ 4)) := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have h0 : 0 ≤ ‖mSym 1 F y ζ‖ := norm_nonneg _
      have : ‖mSym 1 F y ζ‖ ^ 2 ≤ (‖a‖ + ‖b‖ + n ^ 2) ^ 2 := pow_le_pow_left₀ h0 hm 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - n ^ 2), sq_nonneg (‖b‖ - n ^ 2)]
    have hA : ‖a‖ₑ ≤ A := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ha
    have hB : ‖b‖ₑ ≤ B := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hb
    calc ‖mSym 1 F y ζ‖ₑ ^ 2 * (‖a‖ₑ * ‖b‖ₑ)⁻¹
        ≤ 3 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 + ENNReal.ofReal (n ^ 4)) * (‖a‖ₑ * ‖b‖ₑ)⁻¹ := by gcongr
      _ = 3 * (‖a‖ₑ ^ 2 * (‖a‖ₑ * ‖b‖ₑ)⁻¹ + ‖b‖ₑ ^ 2 * (‖b‖ₑ * ‖a‖ₑ)⁻¹
          + ENNReal.ofReal (n ^ 4) * (‖a‖ₑ * ‖b‖ₑ)⁻¹) := by rw [mul_comm ‖b‖ₑ ‖a‖ₑ]; ring
      _ ≤ 3 * (‖a‖ₑ * (‖b‖ₑ)⁻¹ + ‖b‖ₑ * (‖a‖ₑ)⁻¹
          + ENNReal.ofReal (n ^ 4) * (‖a‖ₑ * ‖b‖ₑ)⁻¹) :=
        mul_le_mul_right (add_le_add (add_le_add (sq_mul_inv_mul_le eNorm_ne_top eNorm_ne_top)
          (sq_mul_inv_mul_le eNorm_ne_top eNorm_ne_top)) le_rfl) 3
      _ ≤ _ := mul_le_mul_right (add_le_add (add_le_add (mul_le_mul_left hA _)
          (mul_le_mul_left hB _)) le_rfl) 3
  have hmeas1 : Measurable fun y : R3 => A * (‖habSym 1 F (y - ζ)‖ₑ)⁻¹ :=
    (measurable_inv_habSym_comp F ζ).const_mul A
  have hmeas2 : Measurable fun y : R3 => B * (‖habSym 1 F y‖ₑ)⁻¹ := by
    have := (measurable_inv_habSym_comp F 0).const_mul B; simpa using this
  have hthird : ENNReal.ofReal (n ^ 4) * unitI F R ζ ≤ ENNReal.ofReal (convC R * M ^ 3) := by
    rcases eq_or_ne ζ 0 with h | h
    · simp [n, h]
    have hn : 0 < n := norm_pos_iff.2 h
    refine (mul_le_mul_right (unitI_le F hR h) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hC := (convC_pos hR).le
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h3 : n ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hn.le hζ 3
    have he : convC R * n ^ 3 * (n + n ^ 2) = n ^ 4 * convC R + convC R * n ^ 5 := by ring
    have : n ^ 4 * convC R ≤ convC R * n ^ 3 * (n + n ^ 2) := by
      rw [he]; nlinarith [mul_nonneg hC (pow_nonneg hn.le 5)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hC, mul_nonneg hC (pow_nonneg hn.le 3)]
  calc unitM F R ζ ≤ ∫⁻ y in closedBall (0 : R3) R,
        3 * (A * (‖habSym 1 F (y - ζ)‖ₑ)⁻¹ + B * (‖habSym 1 F y‖ₑ)⁻¹
          + ENNReal.ofReal (n ^ 4) * (‖habSym 1 F y‖ₑ * ‖habSym 1 F (y - ζ)‖ₑ)⁻¹) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy using hpt y hy
    _ = 3 * (A * (∫⁻ y in closedBall (0 : R3) R, (‖habSym 1 F (y - ζ)‖ₑ)⁻¹)
          + B * (∫⁻ y in closedBall (0 : R3) R, (‖habSym 1 F y‖ₑ)⁻¹)
          + ENNReal.ofReal (n ^ 4) * unitI F R ζ) := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_add_left (show Measurable fun y : R3 => A * (‖habSym 1 F (y - ζ)‖ₑ)⁻¹
            + B * (‖habSym 1 F y‖ₑ)⁻¹ from hmeas1.add hmeas2),
          lintegral_add_left hmeas1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, unitI]
    _ ≤ 3 * (A * ENNReal.ofReal (ballE R) + B * ENNReal.ofReal (ballE R)
          + ENNReal.ofReal (convC R * M ^ 3)) := by
        gcongr
        · exact hEζ
        · exact hE0
    _ = _ := by
        have hE : 0 ≤ ballE R := by unfold ballE; positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by have := convC_pos hR; positivity),
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]

/-- **Unit scale, large shifts** (`‖ζ‖ ≥ 2R + 8`): `I_m(ζ) ≤ 8 (4R² + 6R + 7)² E_R`. -/
theorem unitM_le_large (F : HabFrame) {R : ℝ} (hR : 0 ≤ R) {ζ : R3} (hζ : 2 * R + 8 ≤ ‖ζ‖) :
    unitM F R ζ ≤ ENNReal.ofReal (8 * (4 * R ^ 2 + 6 * R + 7) ^ 2 * ballE R) := by
  set n := ‖ζ‖
  set D := 4 * R ^ 2 + 6 * R + 7
  have hn : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hpt : ∀ y ∈ closedBall (0 : R3) R,
      ‖mSym 1 F y ζ‖ₑ ^ 2 * (‖habSym 1 F y‖ₑ * ‖habSym 1 F (y - ζ)‖ₑ)⁻¹ ≤
        ENNReal.ofReal (8 * D ^ 2) * (‖habSym 1 F y‖ₑ)⁻¹ := by
    intro y hy
    have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
    have hkz : n / 2 ≤ ‖y - ζ‖ := by
      have := norm_sub_norm_le ζ y; rw [norm_sub_rev] at this; linarith
    have hfar : n ^ 2 / 8 ≤ ‖habSym 1 F (y - ζ)‖ := by
      have h4 : 4 * (1 : ℝ) ≤ ‖y - ζ‖ := by linarith
      have := half_norm_sq_le_norm_habSym zero_le_one F h4
      have : (n / 2) ^ 2 ≤ ‖y - ζ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hkz 2
      nlinarith
    have ha : ‖habSym 1 F y‖ ≤ 3 * (R ^ 2 + 1) := by
      have := norm_habSym_le zero_le_one F y
      have : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy' 2
      nlinarith
    have hm : ‖mSym 1 F y ζ‖ ≤ D * n := by
      have h1 := norm_habSym_sub_add_le F y ζ
      have h2 : ‖y - ζ‖ ≤ R + n := (norm_sub_le y ζ).trans (by linarith)
      have h3 : ‖mSym 1 F y ζ‖ ≤ ‖habSym 1 F y‖ +
          ‖habSym 1 F (y - ζ) + ((‖ζ‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [mSym, add_assoc]; exact norm_add_le _ _
      have : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy' 2
      have : ‖y‖ * n ≤ R * n := mul_le_mul_of_nonneg_right hy' hn.le
      have : 3 * (R ^ 2 + 1) + R ^ 2 + 4 * R ≤ (3 * (R ^ 2 + 1) + R ^ 2 + 4 * R) * n := by
        nlinarith
      simp only [D]; nlinarith
    have hm2 : ‖mSym 1 F y ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (D ^ 2 * n ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hm 2
    have hb : (‖habSym 1 F (y - ζ)‖ₑ)⁻¹ ≤ ENNReal.ofReal (8 / n ^ 2) := by
      rw [← ofReal_norm, show 8 / n ^ 2 = (n ^ 2 / 8)⁻¹ by rw [inv_div],
        ENNReal.ofReal_inv_of_pos (by positivity)]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hfar)
    rw [ENNReal.mul_inv (Or.inr eNorm_ne_top) (Or.inl eNorm_ne_top)]
    calc ‖mSym 1 F y ζ‖ₑ ^ 2 * ((‖habSym 1 F y‖ₑ)⁻¹ * (‖habSym 1 F (y - ζ)‖ₑ)⁻¹)
        ≤ ENNReal.ofReal (D ^ 2 * n ^ 2) * ((‖habSym 1 F y‖ₑ)⁻¹ * ENNReal.ofReal (8 / n ^ 2)) := by
          gcongr
      _ = ENNReal.ofReal (D ^ 2 * n ^ 2) * ENNReal.ofReal (8 / n ^ 2) * (‖habSym 1 F y‖ₑ)⁻¹ := by
          ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp
  have hE0 := setLIntegral_inv_habSym_shift_le F hR 0
  simp only [sub_zero] at hE0
  calc unitM F R ζ ≤ ∫⁻ y in closedBall (0 : R3) R,
        ENNReal.ofReal (8 * D ^ 2) * (‖habSym 1 F y‖ₑ)⁻¹ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy using hpt y hy
    _ = ENNReal.ofReal (8 * D ^ 2) * ∫⁻ y in closedBall (0 : R3) R, (‖habSym 1 F y‖ₑ)⁻¹ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (8 * D ^ 2) * ENNReal.ofReal (ballE R) := mul_le_mul_right hE0 _
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

theorem bodyC_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ bodyC R := by
  have := convC_pos hR
  unfold bodyC ballE; positivity

/-- **Unit scale (3.7b)**: `I_m(ζ) ≤ B_R` for every shift `ζ`. -/
theorem unitM_le (F : HabFrame) {R : ℝ} (hR : 0 ≤ R) (ζ : R3) :
    unitM F R ζ ≤ ENNReal.ofReal (bodyC R) := by
  have hE : 0 ≤ ballE R := by unfold ballE; positivity
  have hC := (convC_pos hR).le
  rcases le_or_gt ‖ζ‖ (2 * R + 8) with h | h
  · refine (unitM_le_small F hR h).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold bodyC; nlinarith [sq_nonneg (4 * R ^ 2 + 6 * R + 7)]
  · refine (unitM_le_large F hR h.le).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold bodyC
    have : 0 ≤ 3 * (3 * (R ^ 2 + 1) * ballE R + 3 * ((R + (2 * R + 8)) ^ 2 + 1) * ballE R
      + convC R * (2 * R + 8) ^ 3) := by positivity
    linarith

/-- `m_τ(τx, τζ) = τ² m₁(x, ζ)`. -/
theorem mSym_smul (τ : ℝ) (F : HabFrame) (x ζ : R3) :
    mSym τ F (τ • x) (τ • ζ) = ((τ ^ 2 : ℝ) : ℂ) * mSym 1 F x ζ := by
  rw [mSym, mSym, ← smul_sub, habSym_smul, habSym_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  push_cast; ring

/-- Rescaling: `∫_{‖k‖ ≤ Rτ} |m_τ(k,η)|²|p_ζ(k)|⁻¹|p_ζ(k - η)|⁻¹ = τ³ I_m(η/τ)`. -/
theorem lintegral_mSym_eq_unitM (F : HabFrame) (R : ℝ) {τ : ℝ} (hτ : 0 < τ) (η : R3) :
    ∫⁻ k in closedBall (0 : R3) (R * τ),
        ‖mSym τ F k η‖ₑ ^ 2 * (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹ =
      ENNReal.ofReal (τ ^ 3) * unitM F R (τ⁻¹ • η) := by
  set f : R3 → ℝ≥0∞ := fun k =>
    ‖mSym τ F k η‖ₑ ^ 2 * (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹
  have hcm : Continuous fun k => mSym τ F k η := by
    unfold mSym; exact ((continuous_habSym τ F).add
      ((continuous_habSym τ F).comp (continuous_sub_right η))).add continuous_const
  have hf : Measurable f :=
    (hcm.measurable.eNorm.pow_const 2).mul
      ((((continuous_habSym τ F).measurable.eNorm).mul
        (((continuous_habSym τ F).comp (continuous_sub_right η)).measurable.eNorm)).inv)
  set c := ENNReal.ofReal (τ ^ 2)
  have hc0 : c ≠ 0 := by simp [c]; positivity
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hpt : ∀ x : R3, (closedBall (0 : R3) (R * τ)).indicator f (τ • x) =
      (closedBall (0 : R3) R).indicator (fun x =>
        ‖mSym 1 F x (τ⁻¹ • η)‖ₑ ^ 2 *
          (‖habSym 1 F x‖ₑ * ‖habSym 1 F (x - τ⁻¹ • η)‖ₑ)⁻¹) x := by
    intro x
    have hmem : τ • x ∈ closedBall (0 : R3) (R * τ) ↔ x ∈ closedBall (0 : R3) R := by
      simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
      rw [mul_comm R τ]; exact mul_le_mul_iff_of_pos_left hτ
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx]
      have hm' : mSym τ F (τ • x) η = ((τ ^ 2 : ℝ) : ℂ) * mSym 1 F x (τ⁻¹ • η) := by
        rw [← mSym_smul, smul_inv_smul₀ hτ.ne']
      have hsub : τ • x - η = τ • (x - τ⁻¹ • η) := by
        rw [smul_sub, smul_inv_smul₀ hτ.ne']
      have hcn : ‖((τ ^ 2 : ℝ) : ℂ)‖ₑ = c := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      simp only [f]
      rw [hm', hsub, habSym_smul, habSym_smul]
      rw [eNorm_mul, eNorm_mul, eNorm_mul, hcn]
      set m := ‖mSym 1 F x (τ⁻¹ • η)‖ₑ
      set a := ‖habSym 1 F x‖ₑ
      set b := ‖habSym 1 F (x - τ⁻¹ • η)‖ₑ
      rw [show c * a * (c * b) = (c * c) * (a * b) by ring,
        ENNReal.mul_inv (Or.inl (mul_ne_zero hc0 hc0)) (Or.inl (ENNReal.mul_ne_top hct hct))]
      calc (c * m) ^ 2 * ((c * c)⁻¹ * (a * b)⁻¹)
          = m ^ 2 * (a * b)⁻¹ * ((c * c) * (c * c)⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel (mul_ne_zero hc0 hc0)
            (ENNReal.mul_ne_top hct hct), mul_one]
    · rw [Set.indicator_of_notMem (fun h => hx (hmem.1 h)), Set.indicator_of_notMem hx]
  rw [← lintegral_indicator measurableSet_closedBall,
    lintegral_comp_smul_R3' _ (hf.indicator measurableSet_closedBall) hτ]
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_closedBall, unitM]

/-- **(3.7b)**, the principal body bound, per `(a, τ)`: for every measurable `Gr ≥ 0`
(`Gr = |r̂|²`),
`∫ Gr(η) ∫_{‖k‖ ≤ Rτ} |m_τ(k,η)|² |p_ζ(k)|⁻¹ |p_ζ(k - η)|⁻¹ dk dη ≤ B_R τ³ ∫ Gr`. -/
theorem body_principal (F : HabFrame) {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (Gr : R3 → ℝ≥0∞) :
    ∫⁻ η, Gr η * ∫⁻ k in closedBall (0 : R3) (R * τ),
        ‖mSym τ F k η‖ₑ ^ 2 * (‖habSym τ F k‖ₑ * ‖habSym τ F (k - η)‖ₑ)⁻¹
      ≤ ENNReal.ofReal (bodyC R * τ ^ 3) * ∫⁻ η, Gr η := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η => ?_
  rw [lintegral_mSym_eq_unitM F R hτ η, mul_comm (ENNReal.ofReal (bodyC R * τ ^ 3))]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_mul (bodyC_nonneg hR), mul_comm]
  exact mul_le_mul_left (unitM_le F hR _) _

end MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D

end
