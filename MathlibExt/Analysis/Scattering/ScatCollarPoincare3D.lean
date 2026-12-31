/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatConeFTC3D
public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# The uniform collar Poincaré estimate (tensor rigidity, rung 5b, part 2)

PARTIAL. Done so far: the abstract assembly (2a).

* `cone_l2_two`: the `L²` contracting FTC of `ScatConeFTC3D` with segments that start in a set
  `S₁` and land in a set `S₂`.
* `collar_assembly`: finitely many directions, a selection with `‖V‖² ≤ C_lin Σ_k 1_{A_k} |W_k|²`,
  `|W_k| ≤ ‖V‖`, `|H_k|² ≤ 2 G² + 2 C_acc² ‖V‖²` and `V = 0` on `S₂ \ A`. If
  `C_lin N (a + 2 b C_acc²) ≤ 1/2`, then `∫_A ‖V‖² ≤ 4 C_lin N b ∫_{S₂} G²`.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

open MathlibExt.Analysis.Scattering.ScatConeFTC3D

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The pointwise squared contracting FTC, in the `ℝ≥0∞` form used by the `L²` lemmas. -/
theorem pointwise_enorm_of_ode {w h b : ℝ → ℂ} {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hb : Continuous b) (hbκ : ∀ s ∈ Icc (0 : ℝ) L, κ ≤ (b s).re) (hw : ContinuousOn w (Icc 0 L))
    (hh : ContinuousOn h (Icc 0 L)) (hd : ∀ s ∈ Ioo (0 : ℝ) L, HasDerivAt w (h s + b s * w s) s) :
    ‖w 0‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) * ‖w L‖ₑ ^ 2 +
      ENNReal.ofReal (2 / κ) *
        ∫⁻ s in Ioc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-(κ * s))) * ‖h s‖ₑ ^ 2 := by
  have hr := cone_ftc_sq hκ hL hb hbκ hw hh hd
  have hint : IntegrableOn (fun s => Real.exp (-(κ * s)) * ‖h s‖ ^ 2) (Ioc 0 L) :=
    (((continuous_exp_neg_mul κ).continuousOn.mul (hh.norm.pow 2)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hlin : ∫⁻ s in Ioc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-(κ * s))) * ‖h s‖ₑ ^ 2 =
      ENNReal.ofReal (∫ s in (0 : ℝ)..L, Real.exp (-(κ * s)) * ‖h s‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hL, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    congr 1; funext s
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlin, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)]
  · exact ENNReal.ofReal_le_ofReal hr
  · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun s _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-- **`L²` contracting FTC, two sets.** Segments `s ↦ T s p` start at `p ∈ S₁`; the shift bound
`∫⁻_{S₁} g ∘ T s ≤ J ∫⁻_{S₂} g` says where they land. -/
theorem cone_l2_two [SFinite μ] {S₁ S₂ : Set X} (hS₁ : MeasurableSet S₁) {T : ℝ → X → X}
    (hT : Measurable fun q : ℝ × X => T q.1 q.2) {W H : X → ℂ} (hW : Measurable W)
    (hH : Measurable H) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) {J : ℝ≥0∞}
    (hJ : ∀ s ∈ Icc (0 : ℝ) L, ∀ g : X → ℝ≥0∞, Measurable g →
      ∫⁻ p in S₁, g (T s p) ∂μ ≤ J * ∫⁻ p in S₂, g p ∂μ)
    (hpt : ∀ p ∈ S₁, ‖W p‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) * ‖W (T L p)‖ₑ ^ 2 +
      ENNReal.ofReal (2 / κ) *
        ∫⁻ s in Ioc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-(κ * s))) * ‖H (T s p)‖ₑ ^ 2) :
    ∫⁻ p in S₁, ‖W p‖ₑ ^ 2 ∂μ ≤
      J * ENNReal.ofReal (2 * Real.exp (-(2 * κ * L))) * ∫⁻ p in S₂, ‖W p‖ₑ ^ 2 ∂μ +
        J * ENNReal.ofReal (2 / κ ^ 2) * ∫⁻ p in S₂, ‖H p‖ₑ ^ 2 ∂μ := by
  have hTs : ∀ s, Measurable (T s) := fun s => hT.comp (measurable_const.prodMk measurable_id)
  have hW2 : Measurable fun p => ‖W p‖ₑ ^ 2 := hW.eNorm.pow_const 2
  have hH2 : Measurable fun p => ‖H p‖ₑ ^ 2 := hH.eNorm.pow_const 2
  set a := ENNReal.ofReal (2 * Real.exp (-(2 * κ * L)))
  set c := ENNReal.ofReal (2 / κ)
  set e : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(κ * s)))
  have he : Measurable e := ENNReal.measurable_ofReal.comp (continuous_exp_neg_mul κ).measurable
  have hjoint : Measurable fun q : X × ℝ => e q.2 * ‖H (T q.2 q.1)‖ₑ ^ 2 :=
    (he.comp measurable_snd).mul (hH2.comp (hT.comp measurable_swap))
  calc ∫⁻ p in S₁, ‖W p‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ p in S₁, (a * ‖W (T L p)‖ₑ ^ 2 +
          c * ∫⁻ s in Ioc (0 : ℝ) L, e s * ‖H (T s p)‖ₑ ^ 2) ∂μ := setLIntegral_mono' hS₁ hpt
    _ = a * ∫⁻ p in S₁, ‖W (T L p)‖ₑ ^ 2 ∂μ +
          c * ∫⁻ p in S₁, (∫⁻ s in Ioc (0 : ℝ) L, e s * ‖H (T s p)‖ₑ ^ 2) ∂μ := by
        have hWT : Measurable fun p => ‖W (T L p)‖ₑ ^ 2 := hW2.comp (hTs L)
        rw [lintegral_add_left (hWT.const_mul a), lintegral_const_mul a hWT,
          lintegral_const_mul c hjoint.lintegral_prod_right']
    _ = a * ∫⁻ p in S₁, ‖W (T L p)‖ₑ ^ 2 ∂μ +
          c * ∫⁻ s in Ioc (0 : ℝ) L, (∫⁻ p in S₁, e s * ‖H (T s p)‖ₑ ^ 2 ∂μ) := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
    _ ≤ a * (J * ∫⁻ p in S₂, ‖W p‖ₑ ^ 2 ∂μ) +
          c * ∫⁻ s in Ioc (0 : ℝ) L, e s * (J * ∫⁻ p in S₂, ‖H p‖ₑ ^ 2 ∂μ) := by
        gcongr a * ?_ + c * ?_
        · exact hJ L ⟨hL, le_rfl⟩ _ hW2
        · refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hHT : Measurable fun p => ‖H (T s p)‖ₑ ^ 2 := hH2.comp (hTs s)
          rw [lintegral_const_mul _ hHT]
          gcongr
          exact hJ s ⟨hs.1.le, hs.2⟩ _ hH2
    _ ≤ a * (J * ∫⁻ p in S₂, ‖W p‖ₑ ^ 2 ∂μ) +
          c * (ENNReal.ofReal (1 / κ) * (J * ∫⁻ p in S₂, ‖H p‖ₑ ^ 2 ∂μ)) := by
        gcongr
        rw [lintegral_mul_const _ he]
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hL]
        · exact ENNReal.ofReal_le_ofReal (integral_exp_neg_le hκ)
        · exact (continuous_exp_neg_mul κ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact Filter.Eventually.of_forall fun s => (Real.exp_pos _).le
    _ = J * a * ∫⁻ p in S₂, ‖W p‖ₑ ^ 2 ∂μ +
          J * ENNReal.ofReal (2 / κ ^ 2) * ∫⁻ p in S₂, ‖H p‖ₑ ^ 2 ∂μ := by
        have hc : c * ENNReal.ofReal (1 / κ) = ENNReal.ofReal (2 / κ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
        rw [← hc]; ring

/-- **The abstract assembly.** `A ⊆ S₂`; on `A` the field `V` is controlled by finitely many
scalar components `W k` on selected sets `Ak k`; each component obeys an `L²` cone bound from
`Ak k` into `S₂` (as `cone_l2_two` gives, with `a = J·2e^{-2κL}`, `b = J·2/κ²`); the source
`H k` is bounded by `G` (the contracted `dsF v`) and `C_acc ‖V‖` (the connection terms); and
`V = 0` on `S₂ \ A`. If the coefficient is at most `1/2`, then `∫_A ‖V‖² ≤ 4 C_lin N b ∫_{S₂} G²`. -/
theorem collar_assembly {ι : Type*} [Fintype ι] {A S₂ : Set X} (hA : MeasurableSet A)
    (hS₂ : MeasurableSet S₂) (hAS : A ⊆ S₂) {Ak : ι → Set X} (hAk : ∀ k, MeasurableSet (Ak k))
    {E : Type*} [NormedAddCommGroup E] {V : X → E} {W H : ι → X → ℂ} {G : X → ℝ≥0∞}
    (hW : ∀ k, Measurable (W k)) (hV : Measurable fun p => ‖V p‖ₑ) (hG : Measurable G)
    {a b Clin Cacc : ℝ≥0∞}
    (hk : ∀ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ ≤
      a * ∫⁻ p in S₂, ‖W k p‖ₑ ^ 2 ∂μ + b * ∫⁻ p in S₂, ‖H k p‖ₑ ^ 2 ∂μ)
    (hsel : ∀ p ∈ A, ‖V p‖ₑ ^ 2 ≤ Clin * ∑ k, (Ak k).indicator (fun p => ‖W k p‖ₑ ^ 2) p)
    (hWV : ∀ k, ∀ p ∈ S₂, ‖W k p‖ₑ ≤ ‖V p‖ₑ)
    (hHG : ∀ k, ∀ p ∈ S₂, ‖H k p‖ₑ ^ 2 ≤ 2 * G p ^ 2 + 2 * Cacc ^ 2 * ‖V p‖ₑ ^ 2)
    (hV0 : ∀ p ∈ S₂ \ A, V p = 0)
    (hsmall : Clin * Fintype.card ι * (a + 2 * b * Cacc ^ 2) ≤ 2⁻¹)
    (hfin : ∫⁻ p in A, ‖V p‖ₑ ^ 2 ∂μ ≠ ∞) :
    ∫⁻ p in A, ‖V p‖ₑ ^ 2 ∂μ ≤ 2 * (Clin * Fintype.card ι * (2 * b) * ∫⁻ p in S₂, G p ^ 2 ∂μ) := by
  set Q := ∫⁻ p in A, ‖V p‖ₑ ^ 2 ∂μ
  set Γ := ∫⁻ p in S₂, G p ^ 2 ∂μ
  -- `V` vanishes off `A` inside `S₂`, so its `S₂`-integral is its `A`-integral
  have hQ : ∫⁻ p in S₂, ‖V p‖ₑ ^ 2 ∂μ = Q := by
    rw [← lintegral_inter_add_sdiff _ S₂ hA, inter_eq_right.2 hAS]
    rw [setLIntegral_congr_fun (hS₂.diff hA) (g := fun _ => 0) fun p hp => by simp [hV0 p hp]]
    simp only [lintegral_const, zero_mul, add_zero]
    rfl
  have hWk : ∀ k, ∫⁻ p in S₂, ‖W k p‖ₑ ^ 2 ∂μ ≤ Q := fun k => by
    rw [← hQ]
    exact setLIntegral_mono' hS₂ fun p hp => by gcongr; exact hWV k p hp
  have hHk : ∀ k, ∫⁻ p in S₂, ‖H k p‖ₑ ^ 2 ∂μ ≤ 2 * Γ + 2 * Cacc ^ 2 * Q := fun k => by
    calc ∫⁻ p in S₂, ‖H k p‖ₑ ^ 2 ∂μ ≤ ∫⁻ p in S₂, (2 * G p ^ 2 + 2 * Cacc ^ 2 * ‖V p‖ₑ ^ 2) ∂μ :=
          setLIntegral_mono' hS₂ (hHG k)
      _ = ∫⁻ p in S₂, 2 * G p ^ 2 ∂μ + ∫⁻ p in S₂, 2 * Cacc ^ 2 * ‖V p‖ₑ ^ 2 ∂μ :=
          lintegral_add_left ((hG.pow_const 2).const_mul 2) _
      _ = 2 * Γ + 2 * Cacc ^ 2 * Q := by
          rw [lintegral_const_mul _ (hG.pow_const 2), lintegral_const_mul _ (hV.pow_const 2), hQ]
  have hsum : Q ≤ Clin * ∑ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ := by
    calc Q ≤ ∫⁻ p in A, Clin * ∑ k, (Ak k).indicator (fun p => ‖W k p‖ₑ ^ 2) p ∂μ :=
          setLIntegral_mono' hA hsel
      _ ≤ ∫⁻ p, Clin * ∑ k, (Ak k).indicator (fun p => ‖W k p‖ₑ ^ 2) p ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = Clin * ∑ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ =>
            ((hW k).eNorm.pow_const 2).indicator (hAk k)), lintegral_finsetSum _ fun k _ =>
            ((hW k).eNorm.pow_const 2).indicator (hAk k)]
          congr 1
          exact Finset.sum_congr rfl fun k _ => lintegral_indicator (hAk k) _
  have hmain : Q ≤ Clin * Fintype.card ι * (a + 2 * b * Cacc ^ 2) * Q +
      Clin * Fintype.card ι * (2 * b) * Γ := by
    calc Q ≤ Clin * ∑ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ := hsum
      _ ≤ Clin * ∑ _k : ι, (a * Q + b * (2 * Γ + 2 * Cacc ^ 2 * Q)) := by
          gcongr with k
          exact (hk k).trans (by gcongr; exacts [hWk k, hHk k])
      _ = Clin * Fintype.card ι * (a + 2 * b * Cacc ^ 2) * Q +
          Clin * Fintype.card ι * (2 * b) * Γ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact absorb hfin hsmall hmain

end MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
