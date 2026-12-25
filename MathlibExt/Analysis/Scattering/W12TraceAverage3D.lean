/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RotationRecover3D

/-!
# Averaging a per-frame trace bound (RC1, PT4f-1)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, end of the proof of Lemma 3.2 (`lem:step7c-w12`): the
per-frame bound

`‖Q_T(τ, F)‖_{𝔖₁} ≤ A(τ, F) + 2 √K(τ) √M_A(τ, F) + ε`   (`τ ∈ [T, 2T]`, every rotated frame)

is averaged over `τ ∈ [T, 2T]` (`avgT`) and over directions (`dirAvg`). Here `A` collects the
compressed-response terms (PT4d), `K` the rank count of the two tail packages (PT4a/c),
`M_A` the Hilbert–Schmidt bound of the deleted piece (PT4e (a), (b)) and `ε` the
`2 ‖W_T − φ‖₁` term (PT4e (c)).

If `avg A ≤ ε`, `avgT K = o(T)` and `avg M_A ≤ b / T` (with `b` depending on `ε` only), the
average tends to `0` (`tendsto_avg_of_frameBound`); `W12TraceDecay_of_frameBound` is the same
statement for the response `trNormQT` of `W12RotationRecover3D`.

## Measurability

`lintegral` is additive when every summand but one is measurable. `A` (jointly in `(τ, U)`)
and `K` (in `τ`) must be measurable; `M_A` need not be. The cross term is split by AM–GM,
`2 √K √M ≤ λ K + λ⁻¹ M` with `λ = s / T`, so that `M_A` stays the one non-measurable summand.

Status: DONE (PT4f-1). The per-frame bound for the mollified family is PT4f-2..5
(`r2/pt/PT4F_PLAN.md`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TraceAverage3D

open MeasureTheory Filter Set Real Topology
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the radial average `avgT` -/

theorem avgT_mono_Icc {T : ℝ} {f g : ℝ → ℝ≥0∞} (h : ∀ τ ∈ Icc T (2 * T), f τ ≤ g τ) :
    avgT T f ≤ avgT T g := by
  unfold avgT
  gcongr ?_ * ?_
  · exact le_rfl
  · exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall h))

theorem avgT_add_left {T : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) (g : ℝ → ℝ≥0∞) :
    avgT T (fun τ => f τ + g τ) = avgT T f + avgT T g := by
  unfold avgT
  rw [lintegral_add_left hf, mul_add]

theorem avgT_const_mul {T : ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞) (f : ℝ → ℝ≥0∞) :
    avgT T (fun τ => c * f τ) = c * avgT T f := by
  unfold avgT
  rw [lintegral_const_mul' _ _ hc, mul_left_comm]

theorem avgT_const {T : ℝ} (hT : 0 < T) (c : ℝ≥0∞) : avgT T (fun _ => c) = c := by
  unfold avgT
  rw [setLIntegral_const, Real.volume_Icc, show 2 * T - T = T by ring, mul_comm c, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top, one_mul]

/-! ## Section 2: AM–GM for the cross term -/

/-- `2 √k √m ≤ λ k + λ⁻¹ m` (`λ > 0`, `k ≥ 0`), in `ℝ≥0∞`. -/
theorem ofReal_two_sqrt_mul_le {k m lam : ℝ} (hk : 0 ≤ k) (hlam : 0 < lam) :
    ENNReal.ofReal (2 * (√k * √m)) ≤
      ENNReal.ofReal lam * ENNReal.ofReal k + ENNReal.ofReal lam⁻¹ * ENNReal.ofReal m := by
  rcases le_or_gt m 0 with hm | hm
  · rw [Real.sqrt_eq_zero'.2 hm, mul_zero, mul_zero, ENNReal.ofReal_zero]
    positivity
  rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx := Real.sq_sqrt hk
  have hy := Real.sq_sqrt hm.le
  have h0 : 0 ≤ (lam * √k - √m) ^ 2 := sq_nonneg _
  have e : lam * (lam⁻¹ * m) = m := by field_simp
  have h1 : lam * (lam * k) = (lam * √k) ^ 2 := by rw [mul_pow, hx]; ring
  have key : lam * (2 * (√k * √m)) ≤ lam * (lam * k + lam⁻¹ * m) := by
    rw [mul_add, e, h1]
    nlinarith [h0, hy]
  exact le_of_mul_le_mul_left key hlam

/-! ## Section 3: the averaged bound -/

/-- `ε`-criterion for `→ 0` in `ℝ≥0∞`, with a factor `4`. -/
theorem tendsto_zero_of_le_four {f : ℝ → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, f T ≤ 4 * ENNReal.ofReal ε) :
    Tendsto f atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  by_cases ht : e = ∞
  · exact Eventually.of_forall fun _ => ht ▸ le_top
  have hpos : 0 < e.toReal / 4 := by
    have := ENNReal.toReal_pos he.ne' ht
    positivity
  filter_upwards [h _ hpos] with T hT
  refine hT.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num),
    ENNReal.ofReal_toReal ht]

variable {Φ : ℝ → ℝ → HabFrame → R3 → ℝ≥0∞}

/-- The integral over rotations of the per-frame majorant `A + (λK + ε) + λ⁻¹ M`. -/
theorem lintegral_majorant_eq {A : Rot → ℝ≥0∞} (hA : Measurable A) (c d : ℝ≥0∞) (hd : d ≠ ∞)
    (M : Rot → ℝ≥0∞) :
    ∫⁻ U, A U + c + d * M U ∂rotRho = (∫⁻ U, A U ∂rotRho) + c + d * ∫⁻ U, M U ∂rotRho := by
  rw [lintegral_add_left (f := fun U => A U + c) (hA.add_const c), lintegral_add_left hA,
    lintegral_const,
    measure_univ, mul_one, lintegral_const_mul' _ _ hd]

/-- **PT4f-1, abstract form.** A per-frame bound `Φ ≤ A + 2 √K √M_A + ε` on `τ ∈ [T, 2T]` and every
rotated frame, with `A` jointly measurable and `avg A ≤ ε`, `K` measurable with
`avgT K = o(T)`, and `avg M_A ≤ b / T` (`b` depending on `ε` only), makes the `τ`- and
direction-averaged `Φ` tend to `0`. -/
theorem tendsto_avg_of_frameBound (F : HabFrame) (e3 : R3) (K : ℝ → ℝ → ℝ)
    (hKm : ∀ T, Measurable (K T)) (hK0 : ∀ T τ, 0 ≤ K T τ)
    (hKo : ∀ c : ℝ, 0 < c → ∀ᶠ T in atTop,
      avgT T (fun τ => ENNReal.ofReal (K T τ)) ≤ ENNReal.ofReal (c * T))
    (hbd : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ T in atTop,
      ∃ (A : ℝ → Rot → ℝ≥0∞) (MA : ℝ → Rot → ℝ), Measurable (Function.uncurry A) ∧
        avgT T (fun τ => ∫⁻ U, A τ U ∂rotRho) ≤ ENNReal.ofReal ε ∧
        avgT T (fun τ => ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) ≤ ENNReal.ofReal (b / T) ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot,
          Φ T τ (F.map (rotU U).symm) ((rotU U).symm e3) ≤
            A τ U + ENNReal.ofReal (2 * (√(K T τ) * √(MA τ U))) + ENNReal.ofReal ε) :
    Tendsto (fun T => avgT T (fun τ => dirAvg (Φ T τ) F e3)) atTop (𝓝 0) := by
  refine tendsto_zero_of_le_four fun ε hε => ?_
  obtain ⟨b, hb, hev⟩ := hbd ε hε
  set s : ℝ := (b + 1) / ε with hs
  have hs0 : 0 < s := by positivity
  filter_upwards [hev, hKo (ε / s) (by positivity), eventually_gt_atTop 0] with T hT hKT hT0
  obtain ⟨A, MA, hAm, hAavg, hMavg, hpt⟩ := hT
  set lam : ℝ := s / T with hlam
  have hlam0 : 0 < lam := by positivity
  have hAU : ∀ τ, Measurable (A τ) := fun τ => hAm.comp measurable_prodMk_left
  -- per frame: AM–GM on the cross term
  have hfr : ∀ τ ∈ Icc T (2 * T), dirAvg (Φ T τ) F e3 ≤
      (∫⁻ U, A τ U ∂rotRho) + (ENNReal.ofReal lam * ENNReal.ofReal (K T τ) + ENNReal.ofReal ε) +
        ENNReal.ofReal lam⁻¹ * ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho := by
    intro τ hτ
    rw [← lintegral_majorant_eq (hAU τ) _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun U => (hpt τ hτ U).trans ?_
    have := ofReal_two_sqrt_mul_le (m := MA τ U) (hK0 T τ) hlam0
    calc A τ U + ENNReal.ofReal (2 * (√(K T τ) * √(MA τ U))) + ENNReal.ofReal ε
        ≤ A τ U + (ENNReal.ofReal lam * ENNReal.ofReal (K T τ) +
          ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (MA τ U)) + ENNReal.ofReal ε := by gcongr
      _ = _ := by ring
  have hmeasA : Measurable fun τ => ∫⁻ U, A τ U ∂rotRho := hAm.lintegral_prod_right'
  have hmeasK : Measurable fun τ => ENNReal.ofReal lam * ENNReal.ofReal (K T τ) +
      ENNReal.ofReal ε :=
    ((ENNReal.measurable_ofReal.comp (hKm T)).const_mul _).add measurable_const
  -- the three averages
  have hKterm : ENNReal.ofReal lam * avgT T (fun τ => ENNReal.ofReal (K T τ)) ≤
      ENNReal.ofReal ε := by
    refine (mul_le_mul_of_nonneg_left hKT (by positivity)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hlam0.le]
    congr 1
    rw [hlam]
    field_simp
  have hMterm : ENNReal.ofReal lam⁻¹ *
      avgT T (fun τ => ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) ≤ ENNReal.ofReal ε := by
    refine (mul_le_mul_of_nonneg_left hMavg (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hlam0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : lam⁻¹ * (b / T) = b * ε / (b + 1) := by
      rw [hlam, hs]
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  calc avgT T (fun τ => dirAvg (Φ T τ) F e3)
      ≤ avgT T (fun τ => (∫⁻ U, A τ U ∂rotRho) + (ENNReal.ofReal lam * ENNReal.ofReal (K T τ) +
          ENNReal.ofReal ε) + ENNReal.ofReal lam⁻¹ * ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) :=
        avgT_mono_Icc hfr
    _ = avgT T (fun τ => ∫⁻ U, A τ U ∂rotRho) +
          (ENNReal.ofReal lam * avgT T (fun τ => ENNReal.ofReal (K T τ)) + ENNReal.ofReal ε) +
          ENNReal.ofReal lam⁻¹ * avgT T (fun τ => ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) := by
        rw [avgT_add_left (f := fun τ => (∫⁻ U, A τ U ∂rotRho) +
            (ENNReal.ofReal lam * ENNReal.ofReal (K T τ) + ENNReal.ofReal ε)) (hmeasA.add hmeasK),
          avgT_add_left hmeasA, avgT_const_mul ENNReal.ofReal_ne_top,
          avgT_add_left (f := fun τ => ENNReal.ofReal lam * ENNReal.ofReal (K T τ))
            ((ENNReal.measurable_ofReal.comp (hKm T)).const_mul _),
          avgT_const_mul ENNReal.ofReal_ne_top, avgT_const hT0]
    _ ≤ ENNReal.ofReal ε + (ENNReal.ofReal ε + ENNReal.ofReal ε) + ENNReal.ofReal ε := by
        gcongr
    _ = 4 * ENNReal.ofReal ε := by ring

/-- **PT4f-1 for the mollified response**: `W12TraceDecay` from a per-frame bound of `trNormQT`
of the shape of `tendsto_avg_of_frameBound`. -/
theorem W12TraceDecay_of_frameBound {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
    {h₁ h₂ : R3 → ℝ} (F : HabFrame) (e3 : R3) (K : ℝ → ℝ → ℝ)
    (hKm : ∀ T, Measurable (K T)) (hK0 : ∀ T τ, 0 ≤ K T τ)
    (hKo : ∀ c : ℝ, 0 < c → ∀ᶠ T in atTop,
      avgT T (fun τ => ENNReal.ofReal (K T τ)) ≤ ENNReal.ofReal (c * T))
    (hbd : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ T in atTop,
      ∃ (A : ℝ → Rot → ℝ≥0∞) (MA : ℝ → Rot → ℝ), Measurable (Function.uncurry A) ∧
        avgT T (fun τ => ∫⁻ U, A τ U ∂rotRho) ≤ ENNReal.ofReal ε ∧
        avgT T (fun τ => ∫⁻ U, ENNReal.ofReal (MA τ U) ∂rotRho) ≤ ENNReal.ofReal (b / T) ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot,
          trNormQT hη hηc h₁ h₂ T τ (F.map (rotU U).symm) ((rotU U).symm e3) ≤
            A τ U + ENNReal.ofReal (2 * (√(K T τ) * √(MA τ U))) + ENNReal.ofReal ε) :
    W12TraceDecay hη hηc h₁ h₂ F e3 :=
  tendsto_avg_of_frameBound (Φ := trNormQT hη hηc h₁ h₂) F e3 K hKm hK0 hKo hbd

end MathlibExt.Analysis.Scattering.W12TraceAverage3D
