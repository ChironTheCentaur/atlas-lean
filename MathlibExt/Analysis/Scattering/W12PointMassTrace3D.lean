/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
public import MathlibExt.Analysis.Scattering.W12CompressedTrace3D

/-!
# The point-mass trace bound for the free response (RC1, PT4e part c)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of `lem:step7c-w12` (lines 1135-1137): "The
response to `W_T − φ` has trace norm at most `‖W_T − φ‖₁`, since each point mass gives a rank-one
projection by Definition 2.4. Applying this before and after compression ...".

In Lean the response to a potential `V` alone is `freeQ F hη hηc he3 0 V 0`, a rank-one
integral `⟪k, Q g⟫ = ∫ V(x) ⟪k, u(x)⟫ ⟪v(x), g⟫` whose waves are the plane-wave families
`θ ↦ e^{i⟪κ(θ), x⟫}` with symbol `1`, so `‖u(x)‖, ‖v(x)‖ ≤ 1`.

* `trNormB_rankOne_le`, `trNormB_compress_rankOne_le`: for one rank-one integral with waves of
  norm `≤ 1`, the trace series are summable and `trNorm Q ≤ ‖c‖₁`, `trNorm (P Q P) ≤ ‖c‖₁` for
  every orthogonal projection `P` (waves `P u`, `P v`).
* `inner_freeQ_pot`: `freeQ` with `r = 0`, `G = 0` is the one-term rank-one integral.
* `trNormW_freeQ_pot_le`, `trNormW_compress_freeQ_pot_le`: the two bounds of the paper,
  `trNorm_W Q_V ≤ ∫ ‖V‖` and `trNorm_W (P Q_V P) ≤ ∫ ‖V‖`, with `TrSummable` of both (the inputs
  `hB`, `hPB` of `W12TraceSplit3D.trNormB_le_of_split`).

Status: DONE (PT4e part c).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12PointMassTrace3D

open MeasureTheory Filter
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: one rank-one integral with unit waves -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Countable ι] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **One rank-one integral with waves of norm `≤ 1`**: summable traces and `trNorm Q ≤ ‖c‖₁`. -/
theorem trNormB_rankOne_le (b : HilbertBasis ι ℂ H) {c : X → ℂ} (hc : Integrable c μ)
    {u v : X → H} (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    (hum : ∀ y, AEStronglyMeasurable (fun x => ⟪y, u x⟫_ℂ) μ)
    (hvm : ∀ y, AEStronglyMeasurable (fun x => ⟪v x, y⟫_ℂ) μ)
    {Q : H →L[ℂ] H} (hQ : ∀ k g, ⟪k, Q g⟫_ℂ = ∫ x, c x * (⟪k, u x⟫_ℂ * ⟪v x, g⟫_ℂ) ∂μ) :
    TrSummable b Q ∧ trNormB b Q ≤ ENNReal.ofReal (∫ x, ‖c x‖ ∂μ) := by
  have hQ' : ∀ k g, ⟪k, Q g⟫_ℂ =
      ∑ _j : Unit, ∫ x, c x * (⟪k, u x⟫_ℂ * ⟪v x, g⟫_ℂ) ∂μ := fun k g => by
    rw [Fintype.sum_unique]; exact hQ k g
  refine ⟨fun Z _ => (trace_rankOneInt (J := Unit) b (fun _ => c) (fun _ => hc) (fun _ => u)
    (fun _ => v) (A := 1) (fun _ => hu) (fun _ => hv) (fun _ => hum) (fun _ => hvm) Q hQ' Z).1,
    ?_⟩
  have := trNormB_rankOneInt_le (J := Unit) b (fun _ => c) (fun _ => hc) (fun _ => u)
    (fun _ => v) (A := 1) zero_le_one (fun _ => hu) (fun _ => hv) (fun _ => hum) (fun _ => hvm) Q
    hQ'
  simpa using this

/-- **The same after compression**: for an orthogonal projection `P`, `P Q P` is the rank-one
integral with waves `P u`, `P v` (still of norm `≤ 1`), so `trNorm (P Q P) ≤ ‖c‖₁`. -/
theorem trNormB_compress_rankOne_le (b : HilbertBasis ι ℂ H) {c : X → ℂ} (hc : Integrable c μ)
    {u v : X → H} (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    (hum : ∀ y, AEStronglyMeasurable (fun x => ⟪y, u x⟫_ℂ) μ)
    (hvm : ∀ y, AEStronglyMeasurable (fun x => ⟪v x, y⟫_ℂ) μ)
    {Q : H →L[ℂ] H} (hQ : ∀ k g, ⟪k, Q g⟫_ℂ = ∫ x, c x * (⟪k, u x⟫_ℂ * ⟪v x, g⟫_ℂ) ∂μ)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    TrSummable b (K.starProjection ∘L Q ∘L K.starProjection) ∧
      trNormB b (K.starProjection ∘L Q ∘L K.starProjection) ≤
        ENNReal.ofReal (∫ x, ‖c x‖ ∂μ) := by
  set P := K.starProjection
  have hPn : ∀ w : H, ‖P w‖ ≤ ‖w‖ := fun w => by
    have h := P.le_opNorm w
    have h1 := mul_le_mul_of_nonneg_right K.starProjection_norm_le (norm_nonneg w)
    rw [one_mul] at h1
    exact h.trans h1
  refine trNormB_rankOne_le b hc (u := fun x => P (u x)) (v := fun x => P (v x))
    (fun x => (hPn _).trans (hu x)) (fun x => (hPn _).trans (hv x)) (fun y => ?_) (fun y => ?_)
    (fun k g => ?_)
  · simp_rw [P, ← Submodule.inner_starProjection_left_eq_right]
    exact hum _
  · simp_rw [P, Submodule.inner_starProjection_left_eq_right]
    exact hvm _
  · change ⟪k, P (Q (P g))⟫_ℂ = _
    rw [← Submodule.inner_starProjection_left_eq_right, hQ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [P]
    rw [Submodule.inner_starProjection_left_eq_right, ← Submodule.inner_starProjection_left_eq_right
      K (v x)]

end Generic

/-! ## Section 2: the response to a potential alone -/

section FreeQ

variable {τ : ℝ} (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  (V : Lp ℂ ∞ (volume : Measure R3))

/-- The index of the potential term in `J10`. -/
abbrev jV : J10 := Sum.inr (Sum.inr (Sum.inr ()))

theorem ae_zeroLp : ∀ᵐ x ∂(volume : Measure R3), (0 : Lp ℂ ∞ (volume : Measure R3)) x = 0 :=
  Lp.coeFn_zero ℂ ∞ volume

theorem integrable_zeroLp : Integrable (fun x => (0 : Lp ℂ ∞ (volume : Measure R3)) x) :=
  (integrable_zero R3 ℂ volume).congr (ae_zeroLp.mono fun _ hx => hx.symm)

theorem integral_zeroLp_mul (w : R3 → ℂ) :
    ∫ x, (0 : Lp ℂ ∞ (volume : Measure R3)) x * w x = 0 := by
  rw [integral_congr_ae (g := fun _ => (0 : ℂ)) (ae_zeroLp.mono fun x hx => by simp)]
  simp

theorem integral_neg_zeroLp_mul (w : R3 → ℂ) :
    ∫ x, -(0 : Lp ℂ ∞ (volume : Measure R3)) x * w x = 0 := by
  rw [integral_congr_ae (g := fun _ => (0 : ℂ)) (ae_zeroLp.mono fun x hx => by simp)]
  simp

theorem norm_bJ_jV_le (ζ : Fin 3 → ℂ) (k : ℝ → R3) (θ : ℝ) : ‖bJ ζ k jV θ‖ ≤ 1 := by
  simp [bJ]

theorem norm_aJ_jV_le (ζ : Fin 3 → ℂ) (k : ℝ → R3) (θ : ℝ) : ‖aJ ζ k jV θ‖ ≤ 1 := by
  simp [aJ]

theorem norm_uQ_jV_le (x : R3) : ‖uQ τ F e3 jV x‖ ≤ 1 :=
  norm_waveU_le (continuous_bJ (continuous_circleFreq τ F.neg e3) jV)
    (norm_bJ_jV_le _ _) (continuous_circleFreq τ F.neg e3) x

theorem norm_vQ_jV_le (x : R3) : ‖vQ τ F e3 jV x‖ ≤ 1 :=
  norm_waveV_le (continuous_aJ (continuous_circleFreq τ F e3) jV)
    (norm_aJ_jV_le _ _) (continuous_circleFreq τ F e3) x

variable (hηV : ∀ᵐ x ∂(volume : Measure R3), conj (η x) * η x = 1 ∨ V x = 0)
  (hV : Integrable (fun x => V x))

include hηV in
theorem hηr_pot : ∀ᵐ x ∂(volume : Measure R3), conj (η x) * η x = 1 ∨
    ((0 : Lp ℂ ∞ (volume : Measure R3)) x = 0 ∧ V x = 0 ∧
      ∀ m : Fin 3, ((fun _ => (0 : Lp ℂ ∞ (volume : Measure R3))) m) x = 0) := by
  filter_upwards [hηV, ae_zeroLp] with x h1 h0
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h0, h1, fun _ => h0⟩

include hηV hV in
/-- **The response to a potential alone is one rank-one integral**:
`⟪k, freeQ 0 V 0 g⟫ = ∫ V(x) ⟪k, u(x)⟫ ⟪v(x), g⟫` with unit-symbol plane-wave families. -/
theorem inner_freeQ_pot (k g : Weights) :
    ⟪k, freeQ (τ := τ) F hη hηc he3 0 V (fun _ => 0) g⟫_ℂ =
      ∫ x, V x * (⟪k, uQ τ F e3 jV x⟫_ℂ * ⟪vQ τ F e3 jV x, g⟫_ℂ) := by
  rw [inner_freeQ_rankOne F hη hηc he3 0 V (fun _ => 0) (hηr_pot V hηV) integrable_zeroLp hV
    (fun _ => integrable_zeroLp) k g]
  simp only [Fintype.sum_sum_type, cQ, cJ, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    integral_zeroLp_mul, integral_neg_zeroLp_mul, Finset.sum_const_zero, zero_add]

include hηV hV in
/-- **PT4e (c), before compression**: `trNorm_W Q_V ≤ ‖V‖₁`, with summable traces. -/
theorem trNormW_freeQ_pot_le :
    TrSummable wBasis (freeQ (τ := τ) F hη hηc he3 0 V (fun _ => 0)) ∧
      trNormW (freeQ (τ := τ) F hη hηc he3 0 V (fun _ => 0)) ≤
        ENNReal.ofReal (∫ x, ‖V x‖) :=
  trNormB_rankOne_le wBasis hV (norm_uQ_jV_le F) (norm_vQ_jV_le F (e3 := e3))
    (aesm_inner_uQ F he3 jV) (aesm_inner_vQ F he3 jV) (inner_freeQ_pot F hη hηc he3 V hηV hV)

include hηV hV in
/-- **PT4e (c), after compression**: for every orthogonal projection `P`,
`trNorm_W (P Q_V P) ≤ ‖V‖₁`, with summable traces. -/
theorem trNormW_compress_freeQ_pot_le (K : Submodule ℂ Weights) [K.HasOrthogonalProjection] :
    TrSummable wBasis (K.starProjection ∘L freeQ (τ := τ) F hη hηc he3 0 V (fun _ => 0) ∘L
        K.starProjection) ∧
      trNormW (K.starProjection ∘L freeQ (τ := τ) F hη hηc he3 0 V (fun _ => 0) ∘L
        K.starProjection) ≤ ENNReal.ofReal (∫ x, ‖V x‖) :=
  trNormB_compress_rankOne_le wBasis hV (norm_uQ_jV_le F) (norm_vQ_jV_le F (e3 := e3))
    (aesm_inner_uQ F he3 jV) (aesm_inner_vQ F he3 jV) (inner_freeQ_pot F hη hηc he3 V hηV hV) K

end FreeQ

end MathlibExt.Analysis.Scattering.W12PointMassTrace3D
