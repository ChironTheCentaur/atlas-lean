/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockUnif3D

/-!
# Row c4: the A1 rate corollary

`habStep2Bound_rate` turns the block theorem `habStep2Bound_block_unif` into a rate. For `s > 1/3`
a smallness `ε₀ > 0` depending only on `s` (and the fixed `R₀`, `θ`) is chosen; then for every
`t ∈ (0,1)` and norm bound `Mc` there are `C₁ C₂ c₀ c₁ T₀` such that on every block `T ≥ T₀`, with
`δ ≤ e^{-8T}`, `HabStep2Bound (𝓕 (A₁ − A₂)) ρ η β` holds with
`η ≤ C₁ (1 + S_A + M + K)² T^{-c₀}`, `c₀ = min (avgRate t) (min s (1/2))`, and
`β ≤ 2 m_A + C₂ T^{-c₁}`, `c₁ = min (cq/2) (avgRate t / 2)`.

Inputs: `HabRateNorms` (the finite norms, a plain conjunction, discharged from the class by the
Theorem A bridge), and two NAMED OPEN inputs that must be gone before Theorem A is called proved:
`HabA2Sq` (the `W^{t,3}` bound of the `A²`-containing `q`-data; not provable for `s < 1/2`, to be
removed by re-routing through the `A²` representation) and `HabA2Block` (A2's block export).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D

open MeasureTheory Set Metric LineDeriv
open scoped ENNReal NNReal SchwartzMap ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1BlockUnif3D

theorem rate_pieces {T c₀ : ℝ} (hT : 1 ≤ T) (hc0 : 0 < c₀) (hc : c₀ ≤ 1 / 2) :
    T⁻¹ ≤ T ^ (-c₀) ∧ (Real.sqrt T)⁻¹ ≤ T ^ (-c₀) := by
  have hT0 : 0 < T := by linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)

theorem exp_mul_poly_le (T : ℝ) : Real.exp (-(2 * T)) * (1 + 12 * T) ≤ 6 := by
  have h2 : 2 * T + 1 ≤ Real.exp (2 * T) := Real.add_one_le_exp _
  have h3 : Real.exp (-(2 * T)) * Real.exp (2 * T) = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-(2 * T)) := Real.exp_pos _
  calc Real.exp (-(2 * T)) * (1 + 12 * T) ≤ Real.exp (-(2 * T)) * (6 * Real.exp (2 * T)) := by
        gcongr; linarith
    _ = 6 := by rw [mul_left_comm, h3, mul_one]

theorem delta_exp_sq_le {T δ X W : ℝ} (hT : 0 ≤ T) (hδ : δ ≤ Real.exp (-(8 * T)))
    (hX0 : 0 ≤ X) (hX : X ≤ Real.exp (2 * T) * ((1 + 12 * T) * W)) :
    δ * X ^ 2 ≤ 36 * W ^ 2 := by
  have hW : 0 ≤ (1 + 12 * T) * W := by
    have := hX0.trans hX
    exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 this
  have hX2 : X ^ 2 ≤ (Real.exp (2 * T) * ((1 + 12 * T) * W)) ^ 2 := pow_le_pow_left₀ hX0 hX 2
  have e1 : Real.exp (-(8 * T)) * Real.exp (2 * T) ^ 2 = Real.exp (-(2 * T)) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have k := exp_mul_poly_le T
  have k0 : 0 ≤ Real.exp (-(2 * T)) * (1 + 12 * T) := by positivity
  have k2 : (Real.exp (-(2 * T)) * (1 + 12 * T)) ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ k0 k 2
  have hW1 : 0 ≤ 1 + 12 * T := by linarith
  calc δ * X ^ 2 ≤ Real.exp (-(8 * T)) * (Real.exp (2 * T) * ((1 + 12 * T) * W)) ^ 2 := by
        gcongr
    _ = (Real.exp (-(2 * T)) * (1 + 12 * T)) ^ 2 * W ^ 2 := by
        rw [mul_pow, ← mul_assoc, e1]; ring
    _ ≤ 6 ^ 2 * W ^ 2 := by gcongr
    _ = 36 * W ^ 2 := by norm_num

theorem habEta_le_rate {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ Ĉ : ℝ, 0 ≤ Ĉ ∧ ∀ {T δ e0 ej S M K I E G Λ c₀ : ℝ}, 1 ≤ T → 0 ≤ δ →
      δ ≤ Real.exp (-(8 * T)) → 0 ≤ e0 → e0 ≤ B → 0 ≤ ej → ej ≤ B * T ^ (-c₀) →
      0 ≤ S → S ≤ B * Λ → 0 ≤ M → M ≤ Λ → 0 ≤ K → K ≤ Λ → 0 ≤ I → I ≤ B * Λ ^ 2 →
      0 ≤ E → E ≤ B * T ^ (-c₀) → 0 ≤ G → G ≤ B → 1 ≤ Λ → 0 < c₀ → c₀ ≤ 1 / 2 →
      habEta C T δ e0 ej S M K I E G ≤ Ĉ * Λ ^ 2 * T ^ (-c₀) := by
  set D1 := 6 * (4 + 8 * C ^ 2 * B)
  refine ⟨D1 ^ 2 + B + 6 * C ^ 2 * B ^ 2 + 4 * C ^ 3 * B ^ 3 + 4 * C ^ 2 * B ^ 2 +
    4 * C ^ 3 * B ^ 3 + 2 * B, by positivity, ?_⟩
  intro T δ e0 ej S M K I E G Λ c₀ hT hδ0 hδ he0 he0B hej0 hej hS0 hS hM0 hM hK0 hK hI0 hI
    hE0 hE hG0 hG hΛ hc0 hc
  have hT0 : 0 < T := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨hu1, hu2⟩ := rate_pieces hT hc0 hc
  set u := T ^ (-c₀)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hT0.le _
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  have hsT2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hCS : 2 * (C * S) ≤ 2 * C * B * Λ := by nlinarith [mul_le_mul_of_nonneg_left hS hC]
  have hCS0 : 0 ≤ 2 * (C * S) := by positivity
  -- the δ term
  have hP : Real.sqrt (2 * T) ≤ 1 + 12 * T := by
    rw [show 1 + 12 * T = Real.sqrt ((1 + 12 * T) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hY : (1 + 12 * T) * (M + C * (2 * (C * S))) +
      3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))) ≤
        (1 + 12 * T) * (Λ * (4 + 8 * C ^ 2 * B)) := by
    have h1 : C * (2 * (C * S)) ≤ 2 * C ^ 2 * B * Λ := by
      nlinarith [mul_le_mul_of_nonneg_left hCS hC]
    have h2 : C * Real.sqrt (2 * T) * (2 * (C * S)) ≤ (1 + 12 * T) * (2 * C ^ 2 * B * Λ) := by
      have := mul_le_mul hP h1 (by positivity) (by linarith)
      nlinarith [Real.sqrt_nonneg (2 * T)]
    have h3 : 0 ≤ 2 * C ^ 2 * B * Λ := by positivity
    nlinarith
  have hY0 : 0 ≤ (1 + 12 * T) * (M + C * (2 * (C * S))) +
      3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S))) := by positivity
  set X := Real.exp (2 * T) * ((1 + 12 * T) * (M + C * (2 * (C * S))) +
      3 * (M + C * Real.sqrt (2 * T) * (2 * (C * S)))) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hX2 : δ * X ^ 2 ≤ Λ ^ 2 * D1 ^ 2 := by
    have := delta_exp_sq_le hT0.le hδ hX0
      (mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le)
    calc δ * X ^ 2 ≤ 36 * (Λ * (4 + 8 * C ^ 2 * B)) ^ 2 := this
      _ = Λ ^ 2 * D1 ^ 2 := by ring
  -- the ε₀ term
  have hM8 : Real.sqrt ((1 + 8 * T) * M ^ 2) ≤ 3 * Real.sqrt T * Λ := by
    rw [show 3 * Real.sqrt T * Λ = Real.sqrt ((3 * Real.sqrt T * Λ) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have : M ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hM0 hM 2
    rw [mul_pow, mul_pow, hsT2]
    calc (1 + 8 * T) * M ^ 2 ≤ (3 ^ 2 * T) * Λ ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hIn : I + C * e0 * (2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) + (2 * (C * S)) ^ 2)
      ≤ Λ ^ 2 * (B + 12 * C ^ 2 * B ^ 2 * Real.sqrt T + 4 * C ^ 3 * B ^ 3) := by
    have h1 : 2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) ≤
        2 * (3 * Real.sqrt T * Λ) * (2 * C * B * Λ) := by gcongr
    have h2 : (2 * (C * S)) ^ 2 ≤ (2 * C * B * Λ) ^ 2 := pow_le_pow_left₀ hCS0 hCS 2
    have h3 : C * e0 ≤ C * B := mul_le_mul_of_nonneg_left he0B hC
    have h4 : 0 ≤ 2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) + (2 * (C * S)) ^ 2 := by
      positivity
    calc _ ≤ B * Λ ^ 2 + C * B * (2 * (3 * Real.sqrt T * Λ) * (2 * C * B * Λ) +
          (2 * C * B * Λ) ^ 2) := by
          exact add_le_add hI (mul_le_mul h3 (add_le_add h1 h2) h4 (by positivity))
      _ = _ := by ring
  set In := I + C * e0 * (2 * Real.sqrt ((1 + 8 * T) * M ^ 2) * (2 * (C * S)) +
        (2 * (C * S)) ^ 2) with hIndef
  have hfrac : (δ * X ^ 2 + In) / (2 * T) ≤
      Λ ^ 2 * u * (D1 ^ 2 + B + 6 * C ^ 2 * B ^ 2 + 4 * C ^ 3 * B ^ 3) := by
    rw [div_le_iff₀ (by positivity)]
    have k1 : 1 ≤ T * u := by
      have := mul_le_mul_of_nonneg_left hu1 hT0.le; rwa [mul_inv_cancel₀ hT0.ne'] at this
    have k2 : 1 ≤ Real.sqrt T * u := by
      have := mul_le_mul_of_nonneg_left hu2 hsT.le; rwa [mul_inv_cancel₀ hsT.ne'] at this
    have hX' : ∀ X : ℝ, 0 ≤ X → X ≤ X * u * (2 * T) := by
      intro X hX
      have h1 := mul_le_mul_of_nonneg_left k1 hX
      have h2 : 0 ≤ X * (T * u) := by positivity
      have e : X * u * (2 * T) = 2 * (X * (T * u)) := by ring
      rw [e]; linarith
    have k3 : Real.sqrt T ≤ T * u := by
      have := mul_le_mul_of_nonneg_left k2 hsT.le
      rw [mul_one, ← mul_assoc, ← sq, hsT2] at this; exact this
    have a1 := hX' (Λ ^ 2 * D1 ^ 2) (by positivity)
    have a2 := hX' (Λ ^ 2 * B) (by positivity)
    have a4 := hX' (Λ ^ 2 * (4 * C ^ 3 * B ^ 3)) (by positivity)
    have a3 : Λ ^ 2 * (12 * C ^ 2 * B ^ 2 * Real.sqrt T) ≤
        Λ ^ 2 * (12 * C ^ 2 * B ^ 2 * (T * u)) := by gcongr
    have e2 : Λ ^ 2 * (B + 12 * C ^ 2 * B ^ 2 * Real.sqrt T + 4 * C ^ 3 * B ^ 3) =
      Λ ^ 2 * B + Λ ^ 2 * (12 * C ^ 2 * B ^ 2 * Real.sqrt T) + Λ ^ 2 * (4 * C ^ 3 * B ^ 3) := by
        ring
    rw [e2] at hIn
    have e3 : Λ ^ 2 * u * (D1 ^ 2 + B + 6 * C ^ 2 * B ^ 2 + 4 * C ^ 3 * B ^ 3) * (2 * T) =
      Λ ^ 2 * D1 ^ 2 * u * (2 * T) + Λ ^ 2 * B * u * (2 * T) +
      Λ ^ 2 * (12 * C ^ 2 * B ^ 2 * (T * u)) +
      Λ ^ 2 * (4 * C ^ 3 * B ^ 3) * u * (2 * T) := by ring
    rw [e3]
    linarith
  have hGt : G * (2 * M * (C / Real.sqrt T * (2 * (C * S)))) ≤ 4 * C ^ 2 * B ^ 2 * Λ ^ 2 * u := by
    have e : C / Real.sqrt T = C * (Real.sqrt T)⁻¹ := div_eq_mul_inv _ _
    rw [e]
    have hi : 0 ≤ (Real.sqrt T)⁻¹ := by positivity
    calc _ ≤ B * (2 * Λ * (C * u * (2 * C * B * Λ))) := by gcongr
      _ = _ := by ring
  have hJt : C * ej * (2 * (C * S)) ^ 2 ≤ 4 * C ^ 3 * B ^ 3 * Λ ^ 2 * u := by
    calc _ ≤ C * (B * u) * (2 * C * B * Λ) ^ 2 := by gcongr
      _ = _ := by ring
  have hEt : (K + 1) * E ≤ 2 * B * Λ ^ 2 * u := by
    calc _ ≤ (Λ + Λ) * (B * u) := by gcongr
      _ ≤ (Λ + Λ) * (B * u) * Λ := le_mul_of_one_le_right (by positivity) hΛ
      _ = _ := by ring
  unfold UnboundedMagneticA1Wire3D.habEta
  rw [← hXdef, ← hIndef]
  have e : (D1 ^ 2 + B + 6 * C ^ 2 * B ^ 2 + 4 * C ^ 3 * B ^ 3 + 4 * C ^ 2 * B ^ 2 +
    4 * C ^ 3 * B ^ 3 + 2 * B) * Λ ^ 2 * u = Λ ^ 2 * u * (D1 ^ 2 + B + 6 * C ^ 2 * B ^ 2 +
    4 * C ^ 3 * B ^ 3) + 4 * C ^ 2 * B ^ 2 * Λ ^ 2 * u + 4 * C ^ 3 * B ^ 3 * Λ ^ 2 * u +
    2 * B * Λ ^ 2 * u := by ring
  rw [e]
  linarith

theorem rpow_neg_le_inv {κ r T : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hT : κ ^ r⁻¹ ≤ T) :
    T ^ (-r) ≤ κ⁻¹ := by
  have h0 : 0 < κ ^ r⁻¹ := Real.rpow_pos_of_pos hκ _
  have hT0 : 0 < T := h0.trans_le hT
  have h1 : κ ≤ T ^ r := by
    calc κ = (κ ^ r⁻¹) ^ r := (Real.rpow_inv_rpow hκ.le hr.ne').symm
      _ ≤ T ^ r := Real.rpow_le_rpow h0.le hT hr.le
  rw [Real.rpow_neg hT0.le]
  exact inv_anti₀ hκ h1

theorem rpow_neg_le_one {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) : T ^ (-r) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)

theorem rpow_neg_anti {T a b : ℝ} (hT : 1 ≤ T) (hab : a ≤ b) : T ^ (-b) ≤ T ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le hT (by linarith)

/-- `(2 + log₂ T)^{1/3} ≤ L T^{r/2}` for `T ≥ 1`. -/
theorem logb_cbrt_le {r : ℝ} (hr : 0 < r) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {T : ℝ}, 1 ≤ T → (2 + Real.logb 2 T) ^ (1 / 3 : ℝ) ≤ L * T ^ (r / 2) := by
  set e := 3 * r / 2 with he
  have he0 : 0 < e := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A := 2 + 1 / (e * Real.log 2)
  have hA : 0 ≤ A := by positivity
  refine ⟨A ^ (1 / 3 : ℝ), Real.rpow_nonneg hA _, fun {T} hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hTe : 1 ≤ T ^ e := Real.one_le_rpow hT he0.le
  have hlog : Real.log T ≤ T ^ e / e := Real.log_le_rpow_div hT0.le he0
  have hlb : Real.logb 2 T ≤ T ^ e / (e * Real.log 2) := by
    rw [Real.logb, div_le_div_iff₀ hl2 (by positivity)]
    calc Real.log T * (e * Real.log 2) = (Real.log T * e) * Real.log 2 := by ring
      _ ≤ (T ^ e / e * e) * Real.log 2 := by gcongr
      _ = T ^ e * Real.log 2 := by field_simp
  have hlb0 : 0 ≤ Real.logb 2 T := Real.logb_nonneg (by norm_num) hT
  have h1 : 2 + Real.logb 2 T ≤ A * T ^ e := by
    have : T ^ e / (e * Real.log 2) = 1 / (e * Real.log 2) * T ^ e := by ring
    nlinarith
  calc (2 + Real.logb 2 T) ^ (1 / 3 : ℝ) ≤ (A * T ^ e) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h1 (by norm_num)
    _ = A ^ (1 / 3 : ℝ) * T ^ (r / 2) := by
        rw [Real.mul_rpow hA (Real.rpow_nonneg hT0.le _), ← Real.rpow_mul hT0.le]
        congr 2; rw [he]; ring

theorem ofReal_toReal_mul {X : ℝ≥0∞} (hX : X ≠ ⊤) (y : ℝ) :
    ENNReal.ofReal (X.toReal * y) = X * ENNReal.ofReal y := by
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hX]

theorem ofReal_nat_mul (n : ℕ) (y : ℝ) : ENNReal.ofReal (n * y) = n * ENNReal.ofReal y := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

theorem sum3_le {f : Fin 3 → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ j, f j ≤ c) : ∑ j, f j ≤ 3 * c := by
  calc ∑ j, f j ≤ ∑ _j : Fin 3, c := Finset.sum_le_sum fun j _ => h j
    _ = 3 * c := by simp

theorem ofReal_rpow_neg_le_one {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) :
    ENNReal.ofReal (T ^ (-r)) ≤ 1 :=
  ENNReal.ofReal_le_one.2 (rpow_neg_le_one hT hr)

theorem habD0_le_rate {s t T Mc : ℝ} {CA CQ : ℝ≥0∞} (hCA : CA ≠ ⊤) (hCQ : CQ ≠ ⊤) (ht0 : 0 < t)
    (hT : 1 ≤ T) (hMc : 0 ≤ Mc) {P₁ P₂ : MagPot}
    (nAd : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≤ ENNReal.ofReal Mc)
    (nZ : slobNorm t (stepZeroD0 P₁ P₂) ≤ ENNReal.ofReal Mc)
    (ngd : ∀ j, slobNorm t (fun x => P₁.g j x - P₂.g j x) ≤ ENNReal.ofReal Mc) :
    habD0 s t CA CQ T P₁ P₂ + 1 ≤
      ENNReal.ofReal (CA.toReal * ((6 : ℕ) * Mc) + CQ.toReal * ((4 : ℕ) * Mc) + 1) := by
  have hr := ofReal_rpow_neg_le_one (r := avgRate t) hT (avgRate_pos ht0).le
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_toReal_mul hCA,
    ofReal_toReal_mul hCQ, ofReal_nat_mul, ofReal_nat_mul]
  unfold habD0
  gcongr ?_ + ?_ + 1
  · rw [← Finset.mul_sum]
    calc 2 * (CA * ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x))
        ≤ 2 * (CA * (3 * ENNReal.ofReal Mc)) := by gcongr; exact sum3_le nAd
      _ = CA * (((6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc) := by push_cast; ring
  · calc CQ * ENNReal.ofReal (T ^ (-avgRate t)) *
          (slobNorm t (stepZeroD0 P₁ P₂) + ∑ j, slobNorm t (fun x => P₁.g j x - P₂.g j x))
        ≤ CQ * 1 * (ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc) := by
          gcongr
          exact sum3_le ngd
      _ = CQ * (((4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc) := by push_cast; ring

theorem habDB_le_rate {s t T Mc e₀ : ℝ} {CA CQ CZ : ℝ≥0∞} (hCA : CA ≠ ⊤) (hCQ : CQ ≠ ⊤)
    (hCZ : CZ ≠ ⊤) (he₀ : 0 ≤ e₀) (hT : 0 < T) (hMc : 0 ≤ Mc) {P : MagPot}
    (hsm : ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal e₀)
    (nZ : slobNorm t (stepZeroD0 (conjPot P) zeroPot) ≤ ENNReal.ofReal Mc)
    (ncg : ∀ j, slobNorm t (fun x => conj (P.g j x)) ≤ ENNReal.ofReal Mc) :
    habDB s t CA CQ CZ T P ≤ ENNReal.ofReal (CA.toReal * ((2 : ℕ) * e₀) +
      CQ.toReal * (T ^ (-avgRate t) * ((4 : ℕ) * Mc)) + CZ.toReal * e₀) := by
  have hu : 0 ≤ T ^ (-avgRate t) := Real.rpow_nonneg hT.le _
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_toReal_mul hCA,
    ofReal_toReal_mul hCQ, ofReal_toReal_mul hCZ, ofReal_nat_mul, ENNReal.ofReal_mul hu,
    ofReal_nat_mul]
  unfold habDB
  gcongr ?_ + ?_ + ?_
  · rw [← Finset.mul_sum]
    calc 2 * (CA * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))) ≤ 2 * (CA * ENNReal.ofReal e₀) := by
          gcongr
      _ = CA * (((2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal e₀) := by push_cast; ring
  · calc CQ * ENNReal.ofReal (T ^ (-avgRate t)) * (slobNorm t (stepZeroD0 (conjPot P) zeroPot) +
          ∑ j, slobNorm t (fun x => conj (P.g j x)))
        ≤ CQ * ENNReal.ofReal (T ^ (-avgRate t)) * (ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc) := by
          gcongr
          exact sum3_le ncg
      _ = CQ * (ENNReal.ofReal (T ^ (-avgRate t)) * (((4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc)) := by
          push_cast; ring
  · gcongr

theorem habJ_le_rate {t T Mc : ℝ} {CQj : ℝ≥0∞} (hCQj : CQj ≠ ⊤) (hT : 0 < T)
    {P₁ P₂ : MagPot} (npd : ∀ j, slobNorm t (potDiff P₁ P₂ j) ≤ ENNReal.ofReal Mc) :
    CQj * ENNReal.ofReal (T ^ (-avgRate t)) *
        ((1 + 9 ^ (1 / 3 : ℝ)) * (2 * ∑ j, slobNorm t (potDiff P₁ P₂ j))) ≤
      ENNReal.ofReal (CQj.toReal * (T ^ (-avgRate t) * ((10 : ℕ) * ((6 : ℕ) * Mc)))) := by
  have hu : 0 ≤ T ^ (-avgRate t) := Real.rpow_nonneg hT.le _
  rw [ofReal_toReal_mul hCQj, ENNReal.ofReal_mul hu, ofReal_nat_mul, ofReal_nat_mul,
    mul_assoc CQj]
  have h9 : (9 : ℝ≥0∞) ^ (1 / 3 : ℝ) ≤ 9 := by
    calc (9 : ℝ≥0∞) ^ (1 / 3 : ℝ) ≤ 9 ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 9 := ENNReal.rpow_one _
  gcongr CQj * (_ * ?_)
  calc (1 + 9 ^ (1 / 3 : ℝ)) * (2 * ∑ j, slobNorm t (potDiff P₁ P₂ j))
      ≤ (1 + 9) * (2 * (3 * ENNReal.ofReal Mc)) := by gcongr; exact sum3_le npd
    _ = ((10 : ℕ) : ℝ≥0∞) * (((6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc) := by push_cast; ring

theorem habSq_le_rate {t T Mc cq ηq : ℝ} {Cq : ℝ≥0∞} (hCq : Cq ≠ ⊤) (hT : 0 < T) (hMc : 0 ≤ Mc)
    (hηq : 0 ≤ ηq) {P₁ P₂ : MagPot} (n₁ : dataNorm t P₁.g0 P₁.g ≤ ENNReal.ofReal Mc)
    (n₂ : dataNorm t P₂.g0 P₂.g ≤ ENNReal.ofReal Mc) :
    Cq * ENNReal.ofReal (T ^ (-cq)) * (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g) +
        ENNReal.ofReal ηq ≤ ENNReal.ofReal (Cq.toReal * (T ^ (-cq) * ((2 : ℕ) * Mc)) + ηq) := by
  have hu : 0 ≤ T ^ (-cq) := Real.rpow_nonneg hT.le _
  rw [ENNReal.ofReal_add (by positivity) hηq, ofReal_toReal_mul hCq, ENNReal.ofReal_mul hu,
    ofReal_nat_mul, ← mul_assoc]
  gcongr
  calc dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g ≤ ENNReal.ofReal Mc + ENNReal.ofReal Mc := by
        gcongr
    _ = ((2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc := by push_cast; ring

theorem habG_le_rate {Mc : ℝ} {P₁ P₂ : MagPot}
    (nL3 : ∀ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal Mc) :
    2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal ((6 : ℕ) * Mc) := by
  rw [ofReal_nat_mul]
  calc 2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ 2 * (3 * ENNReal.ofReal Mc) := by
        gcongr; exact sum3_le nL3
    _ = ((6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Mc := by push_cast; ring

/-- The constant of the smoothing-error bound `E` of the block theorem. -/
def habKE (s Mc : ℝ) : ℝ≥0∞ :=
  2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
    (3 * (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * (2 * ENNReal.ofReal Mc)))

theorem habKE_ne_top {s Mc : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : habKE s Mc ≠ ⊤ := by
  have hV : volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  have hW : kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) ≠ ⊤ := by
    have : kerW s (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) hs1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  unfold habKE
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hV) (ENNReal.mul_ne_top (by simp)
    (ENNReal.mul_ne_top hW (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)))

theorem habE_le_rate {s T Mc : ℝ} {P₁ P₂ : MagPot}
    (n₁ : ∀ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal Mc)
    (n₂ : ∀ j, slobNorm s (fun x => (P₂.A j x : ℂ)) ≤ ENNReal.ofReal Mc) :
    2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        ∑ j, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) *
          ENNReal.ofReal ((100 * T) ^ (-s)) *
          (MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
              (fun x => (P₁.A j x : ℂ)) ^ (1 / 3 : ℝ) +
            MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
              (fun x => (P₂.A j x : ℂ)) ^ (1 / 3 : ℝ))) ≤
      habKE s Mc * ENNReal.ofReal ((100 * T) ^ (-s)) := by
  unfold habKE
  calc _ ≤ 2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        ∑ _j : Fin 3, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) *
          ENNReal.ofReal ((100 * T) ^ (-s)) * (2 * ENNReal.ofReal Mc)) := by
        gcongr with j
        rw [two_mul]
        exact add_le_add ((slobD_rpow_le_slobNorm s _).trans (n₁ j))
          ((slobD_rpow_le_slobNorm s _).trans (n₂ j))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

theorem habBeta1_le_rate {t T Mc cq : ℝ} {Cq : ℝ≥0∞} (hCq : Cq ≠ ⊤) (hT : 0 < T) (hMc : 0 ≤ Mc)
    {P₁ P₂ : MagPot} (n₁ : dataNorm t P₁.g0 P₁.g ≤ ENNReal.ofReal Mc)
    (n₂ : dataNorm t P₂.g0 P₂.g ≤ ENNReal.ofReal Mc) :
    2 * (Cq * ENNReal.ofReal (T ^ (-cq)) * (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g)) /
        ENNReal.ofReal (T ^ (-(cq / 2))) ≤
      ENNReal.ofReal (Cq.toReal * ((4 : ℕ) * Mc) * T ^ (-(cq / 2))) := by
  apply ENNReal.div_le_of_le_mul
  calc 2 * (Cq * ENNReal.ofReal (T ^ (-cq)) * (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g))
      ≤ 2 * (Cq * ENNReal.ofReal (T ^ (-cq)) * (ENNReal.ofReal Mc + ENNReal.ofReal Mc)) := by
        gcongr
    _ = _ := by
        have e : T ^ (-cq) = T ^ (-(cq / 2)) * T ^ (-(cq / 2)) := by
          rw [← Real.rpow_add hT]; ring_nf
        rw [e]
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_toReal hCq,
          ENNReal.ofReal_natCast]
        push_cast; ring

theorem habBeta2_le_rate {T Mc r lg Lg lam : ℝ} {C' : ℝ≥0∞} (hC' : C' ≠ ⊤) (hT : 0 < T)
    (hMc : 0 ≤ Mc) (hlam : 0 < lam) (hLg : 0 ≤ Lg) (hlg : lg ≤ Lg * T ^ (r / 2))
    {W₀ W₁ W₂ : ℝ≥0∞} {g g₁ g₂ : Fin 3 → ℝ≥0∞}
    (h0 : W₀ ≤ ENNReal.ofReal Mc) (h1 : W₁ ≤ ENNReal.ofReal Mc) (h2 : W₂ ≤ ENNReal.ofReal Mc)
    (hg : ∀ j, g j ≤ ENNReal.ofReal Mc) (hg₁ : ∀ j, g₁ j ≤ ENNReal.ofReal Mc)
    (hg₂ : ∀ j, g₂ j ≤ ENNReal.ofReal Mc) :
    (sph Set.univ)⁻¹ * (C' * ENNReal.ofReal lg * ENNReal.ofReal (T ^ (-r))) *
        ((W₀ + ∑ j, g j) + ((W₁ + ∑ j, g₁ j) + (W₂ + ∑ j, g₂ j)) / ENNReal.ofReal lam) ≤
      ENNReal.ofReal ((sph Set.univ)⁻¹.toReal * (C'.toReal * ((Lg * T ^ (r / 2)) * T ^ (-r)) *
        ((4 : ℕ) * Mc + (8 : ℕ) * Mc * lam⁻¹))) := by
  have hσ : (sph Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 sph_univ_ne_zero
  have hu : 0 ≤ T ^ (-r) := Real.rpow_nonneg hT.le _
  have hv : 0 ≤ Lg * T ^ (r / 2) := mul_nonneg hLg (Real.rpow_nonneg hT.le _)
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hlam]
  calc _ ≤ (sph Set.univ)⁻¹ * (C' * ENNReal.ofReal (Lg * T ^ (r / 2)) * ENNReal.ofReal (T ^ (-r))) *
        ((ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc) +
          ((ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc) +
          (ENNReal.ofReal Mc + 3 * ENNReal.ofReal Mc)) * ENNReal.ofReal lam⁻¹) := by
        gcongr
        · exact sum3_le hg
        · exact sum3_le hg₁
        · exact sum3_le hg₂
    _ = _ := by
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_toReal hσ,
          ENNReal.ofReal_toReal hC', ENNReal.ofReal_add, ENNReal.ofReal_natCast]
        push_cast; ring

theorem habI_le_rate {M Mc : ℝ} (hM : 0 ≤ M) (hMc : 0 ≤ Mc) {P₁ P₂ : MagPot}
    (nH : stepZeroHDat P₁ P₂ ≤ ENNReal.ofReal Mc) :
    (stepZeroHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal ≤ Mc * M ^ 2 := by
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [sq, ENNReal.ofReal_mul hMc, ENNReal.ofReal_mul hM]
  gcongr

theorem habS_le_rate {SA M K Sq Bq : ℝ} (hSA : 0 ≤ SA) (hM : 0 ≤ M) (hK : 0 ≤ K) (hSq : 0 ≤ Sq)
    (hSqB : Sq ≤ Bq) :
    Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2) ≤ (2 * (1 + Bq)) * (1 + SA + M + K) := by
  have hBq : 0 ≤ Bq := hSq.trans hSqB
  set Λ := 1 + SA + M + K
  have hΛ : 1 ≤ Λ := by simp only [Λ]; linarith
  rw [show (2 * (1 + Bq)) * Λ = Real.sqrt (((2 * (1 + Bq)) * Λ) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have h1 : SA ≤ Λ ^ 2 := by nlinarith
  have h2 : (Sq * M) ^ 2 ≤ (Bq * Λ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul hSqB (by simp only [Λ]; linarith) hM hBq) 2
  nlinarith

theorem le_sum6 {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    a ≤ a + b + c + d + e + f ∧ b ≤ a + b + c + d + e + f ∧ c ≤ a + b + c + d + e + f ∧
      d ≤ a + b + c + d + e + f ∧ e ≤ a + b + c + d + e + f ∧ f ≤ a + b + c + d + e + f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem rate_small {C a' z q' Mc u : ℝ} (hC : 0 ≤ C) (ha' : 0 ≤ a') (hz : 0 ≤ z) (hq' : 0 ≤ q')
    (hMc : 0 ≤ Mc) (hu : u ≤ (64 * (C + 1) * (q' * Mc + 1))⁻¹) :
    C * (2 * ((2 * a' + z) * (1 / (16 * (C + 1) * (2 * a' + z + 1)))) + 2 * (q' * u * (4 * Mc)) +
      1 / (8 * (C + 1))) ≤ 1 / 2 := by
  have u1 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have u3 : 0 ≤ C / (C + 1) := by positivity
  have k1 : C * (2 * ((2 * a' + z) * (1 / (16 * (C + 1) * (2 * a' + z + 1))))) ≤ 1 / 8 := by
    have : C * (2 * ((2 * a' + z) * (1 / (16 * (C + 1) * (2 * a' + z + 1))))) =
        (C / (C + 1)) * ((2 * a' + z) / (2 * a' + z + 1)) / 8 := by field_simp; ring
    rw [this]
    have u2 : (2 * a' + z) / (2 * a' + z + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have u4 : 0 ≤ (2 * a' + z) / (2 * a' + z + 1) := by positivity
    have := mul_le_mul u1 u2 u4 zero_le_one
    linarith
  have k2 : C * (2 * (q' * u * (4 * Mc))) ≤ 1 / 8 := by
    have h : C * (2 * (q' * u * (4 * Mc))) ≤
        C * (2 * (q' * (64 * (C + 1) * (q' * Mc + 1))⁻¹ * (4 * Mc))) := by gcongr
    refine h.trans ?_
    have : C * (2 * (q' * (64 * (C + 1) * (q' * Mc + 1))⁻¹ * (4 * Mc))) =
        (C / (C + 1)) * ((q' * Mc) / (q' * Mc + 1)) / 8 := by field_simp; ring
    rw [this]
    have u2 : (q' * Mc) / (q' * Mc + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have u4 : 0 ≤ (q' * Mc) / (q' * Mc + 1) := by positivity
    have := mul_le_mul u1 u2 u4 zero_le_one
    linarith
  have k3 : C * (1 / (8 * (C + 1))) ≤ 1 / 8 := by
    have : C * (1 / (8 * (C + 1))) = (C / (C + 1)) / 8 := by field_simp
    rw [this]; linarith
  have e : C * (2 * ((2 * a' + z) * (1 / (16 * (C + 1) * (2 * a' + z + 1)))) +
      2 * (q' * u * (4 * Mc)) + 1 / (8 * (C + 1))) =
      C * (2 * ((2 * a' + z) * (1 / (16 * (C + 1) * (2 * a' + z + 1))))) +
      C * (2 * (q' * u * (4 * Mc))) + C * (1 / (8 * (C + 1))) := by ring
  rw [e]; linarith

/-! ### The rate corollary -/

/-- **NAMED OPEN INPUT (the `A²` term); it must be removed before Theorem A is called proved.**
The `q`-type data of Step 0 and of the bilinear form contain `Σ Aⱼ²`; the class only gives
`A ∈ W^{s,3}`, so their `W^{t,3}` bounds are assumed here. For `s < 1/2` this bound can FAIL
(`A² ∉ L³`), so it is not to be proved as stated: it is to be removed by re-running the `q`-parts
on the data of the `A²` representation (`a2Rep`, `A² = div(χ g) − ∇χ·g`), which pairs with every
test function exactly as `Σ Aⱼ²` does and has finite `W^{t,3}` norm. -/
def HabA2Sq (t Mc : ℝ) (P₁ P₂ : MagPot) : Prop :=
  slobNorm t (stepZeroD0 P₁ P₂) ≤ ENNReal.ofReal Mc ∧
  slobNorm t (stepZeroD0 (conjPot P₁) zeroPot) ≤ ENNReal.ofReal Mc ∧
  slobNorm t (stepZeroD0 (conjPot P₂.negA) zeroPot) ≤ ENNReal.ofReal Mc

/-- The finite norms the block theorem uses, all bounded by `Mc` (a plain conjunction, discharged
from the class by the Theorem A bridge). -/
def HabRateNorms (s t Mc : ℝ) (P₁ P₂ : MagPot) : Prop :=
  (∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≤ ENNReal.ofReal Mc) ∧
  (∀ j, slobNorm t (fun x => P₁.g j x - P₂.g j x) ≤ ENNReal.ofReal Mc) ∧
  (∀ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal Mc) ∧
  (∀ j, slobNorm s (fun x => (P₂.A j x : ℂ)) ≤ ENNReal.ofReal Mc) ∧
  (∀ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal Mc) ∧
  (∀ j, slobNorm t (fun x => conj (P₁.g j x)) ≤ ENNReal.ofReal Mc) ∧
  (∀ j, slobNorm t (fun x => conj (P₂.g j x)) ≤ ENNReal.ofReal Mc) ∧
  (∀ j, slobNorm t (potDiff P₁ P₂ j) ≤ ENNReal.ofReal Mc) ∧
  stepZeroHDat P₁ P₂ ≤ ENNReal.ofReal Mc ∧
  dataNorm t P₁.g0 P₁.g ≤ ENNReal.ofReal Mc ∧ dataNorm t P₂.g0 P₂.g ≤ ENNReal.ofReal Mc ∧
  (∀ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal Mc)

set_option maxHeartbeats 1000000 in
-- one declaration threads about forty bounds through the block theorem
set_option linter.unusedVariables false in
/-- **Row c4: the A1 rate corollary (inputs `HabA2Block`, `HabA2Sq` OPEN).** -/
theorem habStep2Bound_rate {s : ℝ} (h2 : 1 / 3 < s) (hs1 : s ≤ 1) {R₀ : ℝ} (hR₀ : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {t : ℝ}, 0 < t → t < 1 → ∀ {Mc : ℝ}, 0 ≤ Mc →
    ∃ C₁ C₂ c₀ c₁ T₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ T₀ ∧
      ∀ {P₁ P₂ : MagPot} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
        (hAs₁ : ∀ j x, 1 / 2 < ‖x‖ → P₁.A j x = 0) (hAs₂ : ∀ j x, 1 / 2 < ‖x‖ → P₂.A j x = 0)
        (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
        (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
        {ψ : R3 → ℂ} (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1)
        (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
        (hψb : ∀ x, ‖ψ x‖ ≤ 1)
        (hAm₁ : ∀ j, Measurable (P₁.A j)) (hAm₂ : ∀ j, Measurable (P₂.A j))
        {rq Rq : ℝ} (hd₁ : HabAqData 1 P₁.g0 P₁.g) (hd₂ : HabAqData 1 P₂.g0 P₂.g)
        (hrR : rq < Rq) (hRq : Rq ≤ 2)
        (hv0₁ : ∀ x, rq < ‖x‖ → P₁.g0 x = 0) (hv₁ : ∀ j x, rq < ‖x‖ → P₁.g j x = 0)
        (hv0₂ : ∀ x, rq < ‖x‖ → P₂.g0 x = 0) (hv₂ : ∀ j x, rq < ‖x‖ → P₂.g j x = 0)
        (hN : HabRateNorms s t Mc P₁ P₂) (hA2 : HabA2Sq t Mc P₁ P₂)
        (hsm₁ : ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal ε₀)
        (hsm₂ : ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀),
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ Real.exp (-(8 * T)) → MagDataErrLe P₁ P₂ δ →
      ∀ {ρ SA M K : ℝ} {mA : ℝ≥0∞}, 0 ≤ SA → 0 ≤ M → 0 ≤ K → mA ≠ ⊤ →
      HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M K Rq mA →
      ∃ η β : ℝ, HabStep2Bound (fun j => 𝓕 (potDiff P₁ P₂ j)) ρ η β ∧
        η ≤ C₁ * (1 + SA + M + K) ^ 2 * T ^ (-c₀) ∧ β ≤ 2 * mA.toReal + C₂ * T ^ (-c₁) := by
  set a := max ((1 - s) / 4 + 1 / 6) (7 / 24) with ha_def
  have ha14 : 1 / 4 < a := lt_max_of_lt_right (by norm_num)
  have ha3 : a < 1 / 3 := max_lt (by linarith) (by norm_num)
  have h1 : 1 - 2 * a < s := by
    have := le_max_left ((1 - s) / 4 + 1 / 6) (7 / 24); linarith
  obtain ⟨C, hC, CA', CZ, hCA', hCZ, hB⟩ :=
    habStep2Bound_block_unif ha14 ha3 h1 h2 hs1 hR₀ hθ hθs
  set a' := CA'.toReal with ha'
  set z := CZ.toReal with hz
  have ha'0 : 0 ≤ a' := ENNReal.toReal_nonneg
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  set e₀ := 1 / (16 * (C + 1) * (2 * a' + z + 1)) with he₀
  have he₀0 : 0 < e₀ := by positivity
  refine ⟨e₀, he₀0, fun {t} ht0 ht1 {Mc} hMc => ?_⟩
  obtain ⟨CA, CQ, CQ', CQj, C', Cq, hCA, hCQ, hCQ', hCQj, hC', hCq, cq, T₀b, hcq, hT₀b, hBt⟩ :=
    hB ht0 ht1
  set r := avgRate t with hr_def
  have hr : 0 < r := avgRate_pos ht0
  have hs0 : 0 < s := by linarith
  set c₀ := min r (min s (1 / 2)) with hc₀
  have hc₀0 : 0 < c₀ := lt_min hr (lt_min hs0 (by norm_num))
  have hc₀h : c₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hc₀r : c₀ ≤ r := min_le_left _ _
  have hc₀s : c₀ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  set c₁ := min (cq / 2) (r / 2) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by linarith) (by linarith)
  obtain ⟨Lg, hLg0, hLg⟩ := logb_cbrt_le hr
  set lam := 1 / (8 * (C + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  set q' := CQ'.toReal with hq'
  have hq'0 : 0 ≤ q' := ENNReal.toReal_nonneg
  set κ := 64 * (C + 1) * (q' * Mc + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set T₀ := max (max T₀b (κ ^ r⁻¹)) 1 with hT₀
  set e0b := 6 * CA.toReal * Mc + 4 * CQ.toReal * Mc + 1 with he0b
  set Bj := CQj.toReal * (10 * (6 * Mc)) with hBj
  set Bq := Cq.toReal * (2 * Mc) + 1 with hBq
  set BS := 2 * (1 + Bq) with hBS
  set KE := habKE s Mc with hKE
  have hKE0 : KE ≠ ⊤ := habKE_ne_top hs0.le hs1
  set B := e0b + Bj + BS + Mc + KE.toReal + 6 * Mc with hBdef
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨Ĉ, hĈ0, hĈ⟩ := habEta_le_rate hC hB0
  set σ := (sph Set.univ)⁻¹.toReal with hσ
  set c' := C'.toReal with hc'
  set C₂ := Cq.toReal * (4 * Mc) + σ * (c' * Lg * (4 * Mc + 8 * Mc * lam⁻¹)) with hC₂
  refine ⟨Ĉ, C₂, c₀, c₁, T₀, hĈ0, by positivity, hc₀0, hc₁0, le_max_right _ _, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hAs₁ hAs₂ hg0₁ hg₁ hg0₂ hg₂ ψ hψ1 hψ0 hψb hAm₁ hAm₂ rq Rq hd₁ hd₂ hrR hRq hv0₁ hv₁
    hv0₂ hv₂ hN hA2 hsm₁ hsm₂ T hT δ hδ0 hδ hδE ρ SA M K mA hSA hM hK hmA hA2B
  obtain ⟨nAd, ngd, nA₁, nA₂, nA₂n, ncg₁, ncg₂, npd, nH, ndn₁, ndn₂, nL3⟩ := hN
  obtain ⟨nZ, nZ₁, nZ₂⟩ := hA2
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hTb : T₀b ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTκ : κ ^ r⁻¹ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hur : T ^ (-r) ≤ κ⁻¹ := rpow_neg_le_inv hκ0 hr hTκ
  have hur0 : 0 ≤ T ^ (-r) := Real.rpow_nonneg hT0.le _
  have fin : ∀ {x : ℝ≥0∞}, x ≤ ENNReal.ofReal Mc → x ≠ ⊤ :=
    fun h => (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hfj : ∑ j, slobNorm t (potDiff P₁ P₂ j) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => fin (npd j)
  -- the parameters of the block theorem at `T`
  set ηq := T ^ (-(cq / 2)) with hηq_def
  have hηq : 0 < ηq := Real.rpow_pos_of_pos hT0 _
  set Sq := Cq.toReal * (T ^ (-cq) * ((2 : ℕ) * Mc)) + ηq with hSq_def
  have hSq0 : 0 ≤ Sq := by positivity
  have hSqB : Sq ≤ Bq := by
    have h1 : T ^ (-cq) ≤ 1 := rpow_neg_le_one hT1 hcq.le
    have h2 : ηq ≤ 1 := rpow_neg_le_one hT1 (by linarith)
    have h3 : Cq.toReal * (T ^ (-cq) * ((2 : ℕ) * Mc)) ≤ Cq.toReal * (2 * Mc) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h1)
        ENNReal.toReal_nonneg
    exact add_le_add h3 h2
  set Xd := CA'.toReal * ((2 : ℕ) * e₀) + CQ'.toReal * (T ^ (-r) * ((4 : ℕ) * Mc)) +
    CZ.toReal * e₀ with hXd
  set ε := Xd + Xd + lam with hε_def
  have hε0 : 0 ≤ ε := by positivity
  have hCε : C * ε ≤ 1 / 2 := by
    have e : ε = 2 * ((2 * a' + z) * e₀) + 2 * (q' * T ^ (-r) * (4 * Mc)) + lam := by
      simp only [hε_def, hXd]; push_cast; ring
    rw [e]
    exact rate_small hC ha'0 hz0 hq'0 hMc hur
  set e0 := CA.toReal * ((6 : ℕ) * Mc) + CQ.toReal * ((4 : ℕ) * Mc) + 1 with he0_def
  have he00 : 0 ≤ e0 := by positivity
  set εj := CQj.toReal * (T ^ (-r) * ((10 : ℕ) * ((6 : ℕ) * Mc))) with hεj_def
  have hεj0 : 0 ≤ εj := by positivity
  set E := KE.toReal * (100 * T) ^ (-s) with hE_def
  have hE0 : 0 ≤ E := by positivity
  set G := ((6 : ℕ) : ℝ) * Mc with hG_def
  have hG0 : 0 ≤ G := by positivity
  set lg := (2 + Real.logb 2 T) ^ (1 / 3 : ℝ) with hlg
  set β := 2 * mA.toReal + Cq.toReal * ((4 : ℕ) * Mc) * T ^ (-(cq / 2)) +
    σ * (c' * ((Lg * T ^ (r / 2)) * T ^ (-r)) * ((4 : ℕ) * Mc + (8 : ℕ) * Mc * lam⁻¹))
    with hβ_def
  -- the inputs
  have hD0 := habD0_le_rate hCA hCQ ht0 hT1 hMc nAd nZ ngd
  have hJ := habJ_le_rate (P₁ := P₁) (P₂ := P₂) hCQj hT0 npd
  have hDB : habDB s t CA' CQ' CZ T P₁ + habDB s t CA' CQ' CZ T P₂.negA + ENNReal.ofReal lam ≤
      ENNReal.ofReal ε := by
    rw [hε_def, ENNReal.ofReal_add (by positivity) hlam0.le,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · exact habDB_le_rate hCA' hCQ' hCZ he₀0.le hT0 hMc hsm₁ nZ₁ ncg₁
    · exact habDB_le_rate hCA' hCQ' hCZ he₀0.le hT0 hMc hsm₂ nZ₂ ncg₂
  have hSqh := habSq_le_rate (t := t) (cq := cq) hCq hT0 hMc hηq.le ndn₁ ndn₂
  have hEh : 2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
          ∑ j, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) *
            ENNReal.ofReal ((100 * T) ^ (-s)) *
            (MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
                (fun x => (P₁.A j x : ℂ)) ^ (1 / 3 : ℝ) +
              MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D.slobD s
                (fun x => (P₂.A j x : ℂ)) ^ (1 / 3 : ℝ))) ≤ ENNReal.ofReal E := by
    rw [hE_def, ofReal_toReal_mul hKE0]
    exact habE_le_rate nA₁ nA₂
  have hGh := habG_le_rate nL3
  have hβh : 2 * mA + 2 * (Cq * ENNReal.ofReal (T ^ (-cq)) *
          (dataNorm t P₁.g0 P₁.g + dataNorm t P₂.g0 P₂.g)) / ENNReal.ofReal ηq +
        (sph Set.univ)⁻¹ * (C' * ENNReal.ofReal ((2 + Real.logb 2 T) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (T ^ (-avgRate t))) *
          ((slobNorm t (stepZeroD0 P₁ P₂) + ∑ j, slobNorm t (fun x => P₁.g j x - P₂.g j x)) +
            ((slobNorm t (stepZeroD0 (conjPot P₁) zeroPot) +
                ∑ j, slobNorm t (fun x => conj (P₁.g j x))) +
              (slobNorm t (stepZeroD0 (conjPot P₂.negA) zeroPot) +
                ∑ j, slobNorm t (fun x => conj (P₂.g j x)))) / ENNReal.ofReal lam) ≤
        ENNReal.ofReal β := by
    rw [hβ_def, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hmA, ENNReal.ofReal_ofNat]
    gcongr
    · exact habBeta1_le_rate hCq hT0 hMc ndn₁ ndn₂
    · exact habBeta2_le_rate hC' hT0 hMc hlam0 hLg0 (hLg hT1) nZ nZ₁ nZ₂ ngd ncg₁ ncg₂
  have key := hBt hP₁ hP₂ hAs₁ hAs₂ hg0₁ hg₁ hg0₂ hg₂ hψ1 hψ0 hψb hAm₁ hAm₂ hd₁ hd₂ hrR hRq hv0₁ hv₁ hv0₂
    hv₂ (fun j => fin (nAd j)) (fin nZ) (fun j => fin (ngd j)) (fun j => fin (nA₁ j))
    (fun j => fin (nA₂n j)) (fin nZ₁) (fin nZ₂) (fun j => fin (ncg₁ j)) (fun j => fin (ncg₂ j))
    hfj (fin nH) hTb hηq hlam0 hδ0 hSA hM hK he00 hεj0 hε0 hSq0 hE0 hG0 hδE hCε hA2B hD0 hJ hDB
    hSqh hEh hGh hβh
  refine ⟨_, β, key, ?_, ?_⟩ <;> clear key hβh hEh hDB hSqh hGh hJ hD0 hBt hA2B hδE
  · set Λ := 1 + SA + M + K with hΛ_def
    have hΛ : 1 ≤ Λ := by simp only [hΛ_def]; linarith
    have hMΛ : M ≤ Λ := by simp only [hΛ_def]; linarith
    have hKΛ : K ≤ Λ := by simp only [hΛ_def]; linarith
    have bB : e0b ≤ B ∧ Bj ≤ B ∧ BS ≤ B ∧ Mc ≤ B ∧ KE.toReal ≤ B ∧ 6 * Mc ≤ B :=
      le_sum6 (by positivity) (by positivity) (by positivity) hMc ENNReal.toReal_nonneg
        (by positivity)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bB
    have hu0 : 0 ≤ T ^ (-c₀) := Real.rpow_nonneg hT0.le _
    have he0B : e0 ≤ B := by
      have : e0 = e0b := by simp only [he0_def, he0b]; push_cast; ring
      rw [this]; exact b1
    have hεjB : εj ≤ B * T ^ (-c₀) := by
      have e : εj = Bj * T ^ (-r) := by simp only [hεj_def, hBj]; push_cast; ring
      rw [e]
      exact mul_le_mul b2 (rpow_neg_anti hT1 hc₀r) hur0 hB0
    have hSB : Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2) ≤ B * Λ :=
      (habS_le_rate hSA hM hK hSq0 hSqB).trans (mul_le_mul_of_nonneg_right b3 (by positivity))
    have hIB : (stepZeroHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal ≤ B * Λ ^ 2 := by
      have hΛ2 : 0 ≤ Λ ^ 2 := by positivity
      have hM2 : M ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hM hMΛ 2
      exact (habI_le_rate hM hMc nH).trans (mul_le_mul b4 hM2 (sq_nonneg M) hB0)
    have hEB : E ≤ B * T ^ (-c₀) := by
      have h1 : (100 * T) ^ (-s) ≤ T ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hT0 (by linarith) (by linarith)
      have h2 : T ^ (-s) ≤ T ^ (-c₀) := rpow_neg_anti hT1 hc₀s
      exact mul_le_mul b5 (h1.trans h2) (Real.rpow_nonneg (by positivity) _) hB0
    have hGB : G ≤ B := by
      have : G = 6 * Mc := by simp only [hG_def]; push_cast; ring
      rw [this]; exact b6
    exact hĈ hT1 hδ0 hδ he00 he0B hεj0 hεjB (Real.sqrt_nonneg _) hSB hM hMΛ hK hKΛ
      ENNReal.toReal_nonneg hIB hE0 hEB hG0 hGB hΛ hc₀0 hc₀h
  · have h1 : T ^ (-(cq / 2)) ≤ T ^ (-c₁) := rpow_neg_anti hT1 (min_le_left _ _)
    have h2 : Lg * T ^ (r / 2) * T ^ (-r) ≤ Lg * T ^ (-c₁) := by
      rw [mul_assoc, ← Real.rpow_add hT0, show r / 2 + -r = -(r / 2) by ring]
      exact mul_le_mul_of_nonneg_left (rpow_neg_anti hT1 (min_le_right _ _)) hLg0
    have hσ0 : 0 ≤ σ := ENNReal.toReal_nonneg
    have hc'0 : 0 ≤ c' := ENNReal.toReal_nonneg
    have hW : 0 ≤ ((4 : ℕ) : ℝ) * Mc + (8 : ℕ) * Mc * lam⁻¹ := by positivity
    have k1 : Cq.toReal * ((4 : ℕ) * Mc) * T ^ (-(cq / 2)) ≤ Cq.toReal * (4 * Mc) * T ^ (-c₁) := by
      push_cast; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have k2 : σ * (c' * ((Lg * T ^ (r / 2)) * T ^ (-r)) * ((4 : ℕ) * Mc + (8 : ℕ) * Mc * lam⁻¹)) ≤
        σ * (c' * Lg * (4 * Mc + 8 * Mc * lam⁻¹)) * T ^ (-c₁) := by
      calc _ ≤ σ * (c' * (Lg * T ^ (-c₁)) * ((4 : ℕ) * Mc + (8 : ℕ) * Mc * lam⁻¹)) := by
            gcongr
        _ = _ := by push_cast; ring
    have e : 2 * mA.toReal + C₂ * T ^ (-c₁) = 2 * mA.toReal + Cq.toReal * (4 * Mc) * T ^ (-c₁) +
        σ * (c' * Lg * (4 * Mc + 8 * Mc * lam⁻¹)) * T ^ (-c₁) := by simp only [hC₂]; ring
    rw [e, hβ_def]
    exact add_le_add (add_le_add le_rfl k1) k2

end MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
