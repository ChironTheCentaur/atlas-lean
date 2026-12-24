/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanThm53Final3D

/-!
# Haberman (22): the multiplier half of Theorem 5.3, modulo the gradient term (AH81, Q6c)

* `HabThm53Eps`, `habAvgSmall_of_thm53Eps`: Theorem 5.3 in the form where, for each `η > 0`,
  the constant part satisfies `C k ≤ η` eventually (in place of `C k → 0`). `HabAvgSmall` fixes
  `ε` first, so this is enough; it is what the approximation `a = a' + g` gives, since
  Lemma 4.2 leaves a constant `K ‖g‖₃²` that is small but fixed once `g` is chosen.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal NNReal SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

section Eps

/-- **Theorem 5.3, `η`-form**: as `HabThm53` with `τ`-dependent `A`, but for each `η > 0` its
own data with `C k ≤ η` eventually. -/
def HabThm53Eps (a₁ a₂ : R3 → R3) : Prop :=
  ∀ F : HabFrame, ∀ η : ℝ≥0∞, 0 < η →
    ∃ (P : ℝ → Rot → ℝ≥0∞) (C : ℕ → ℝ≥0∞) (A : ℕ → ℝ → Rot → ℝ≥0∞) (p : ℝ),
    0 < p ∧ (∀ τ, Measurable (P τ)) ∧ (∀ k, Measurable (Function.uncurry (A k))) ∧
    (∀ (k : ℕ) (τ : ℝ), τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k) → ∀ U,
      habRatioSum τ (F.map (rotU U)) a₁ a₂ ≤ P τ U + C k + A k τ U) ∧
    Tendsto (fun k : ℕ => (ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, P τ U ∂rotRho) atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, C k ≤ η) ∧
    ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ((ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, A k τ U ^ p ∂rotRho) ≠ ⊤

/-- **`η`-form of Theorem 5.3 ⇒ `HabAvgSmall`** (Markov inside the `τ`-integral). -/
theorem habAvgSmall_of_thm53Eps {a₁ a₂ : R3 → R3} (h : HabThm53Eps a₁ a₂) :
    HabAvgSmall a₁ a₂ := by
  intro F ε hε δ hδ M₀
  set c : ℝ≥0∞ := ENNReal.ofReal (ε ^ 2)
  have hc0 : c ≠ 0 := by simp [c, hε.ne']
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set c3 : ℝ≥0∞ := c / 3
  have hc30 : c3 ≠ 0 := by simp [c3, hc0]
  have hc3t : c3 ≠ ⊤ := ENNReal.div_ne_top hct (by norm_num)
  obtain ⟨P, C, A, p, hp, hPm, hAm, hsplit, hP, hC, hA⟩ :=
    h F (c3 / 2) (ENNReal.half_pos hc30)
  have hc3p0 : c3 ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc30) hc3t).ne'
  have hc3pt : c3 ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hc3t
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ.ne').ne'
  have e1 : ∀ᶠ k : ℕ in atTop, (ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, P τ U ∂rotRho < δ / 2 * c3 :=
    (tendsto_order.1 hP).2 _ (pos_iff_ne_zero.2 (mul_ne_zero hδ2 hc30))
  have e2 : ∀ᶠ k : ℕ in atTop, C k < c3 :=
    hC.mono fun k hk => hk.trans_lt (ENNReal.half_lt_self hc30 hc3t)
  have e3 : ∀ᶠ k : ℕ in atTop, M₀ ≤ (2 : ℝ) ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop M₀
  have f4 : ∃ᶠ k : ℕ in atTop, (ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, A k τ U ^ p ∂rotRho < δ / 2 * c3 ^ p :=
    frequently_lt_of_tsum_inv_ne_top hA (pos_iff_ne_zero.2 (mul_ne_zero hδ2 hc3p0))
  obtain ⟨k, hk4, hk1, hk2, hk3⟩ := (f4.and_eventually (e1.and (e2.and e3))).exists
  set M : ℝ := 2 ^ k
  have hMpos : 0 < M := by positivity
  refine ⟨M, hk3, hMpos, ?_⟩
  have hAτ : ∀ τ, Measurable (A k τ) := fun τ =>
    (hAm k).comp (measurable_const.prodMk measurable_id)
  have hY : Measurable fun τ => (∫⁻ U, A k τ U ^ p ∂rotRho) / c3 ^ p :=
    (((hAm k).pow_const p).lintegral_prod_right').div_const _
  have hpt : ∀ τ ∈ Icc M (2 * M), rotRho (habBadSet τ F a₁ a₂ ε) ≤
      (∫⁻ U, P τ U ∂rotRho) / c3 + (∫⁻ U, A k τ U ^ p ∂rotRho) / c3 ^ p := by
    intro τ hτ
    have hsub : habBadSet τ F a₁ a₂ ε ⊆ {U | c3 ≤ P τ U} ∪ {U | c3 ^ p ≤ A k τ U ^ p} := by
      intro U hU
      by_contra hno
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno
      have hA' : A k τ U < c3 := by
        by_contra hle
        exact (not_le.2 hno.2) (ENNReal.rpow_le_rpow (not_lt.1 hle) hp.le)
      have hlt : habRatioSum τ (F.map (rotU U)) a₁ a₂ < c := by
        calc _ ≤ P τ U + C k + A k τ U := hsplit k τ hτ U
          _ < c3 + c3 + c3 := ENNReal.add_lt_add (ENNReal.add_lt_add hno.1 hk2) hA'
          _ = c := ENNReal.add_thirds c
      exact (not_le.2 hlt) (habBadSet_subset hε hU)
    calc rotRho (habBadSet τ F a₁ a₂ ε)
        ≤ rotRho ({U | c3 ≤ P τ U} ∪ {U | c3 ^ p ≤ A k τ U ^ p}) := measure_mono hsub
      _ ≤ rotRho {U | c3 ≤ P τ U} + rotRho {U | c3 ^ p ≤ A k τ U ^ p} := measure_union_le _ _
      _ ≤ _ := add_le_add (meas_ge_le_lintegral_div (hPm τ).aemeasurable hc30 hc3t)
          (meas_ge_le_lintegral_div ((hAτ τ).pow_const p).aemeasurable hc3p0 hc3pt)
  calc (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), rotRho (habBadSet τ F a₁ a₂ ε)
      ≤ (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M),
          ((∫⁻ U, P τ U ∂rotRho) / c3 + (∫⁻ U, A k τ U ^ p ∂rotRho) / c3 ^ p) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc hpt)
    _ = (ENNReal.ofReal M)⁻¹ * (∫⁻ τ in Icc M (2 * M), ∫⁻ U, P τ U ∂rotRho) / c3 +
          (ENNReal.ofReal M)⁻¹ * (∫⁻ τ in Icc M (2 * M), ∫⁻ U, A k τ U ^ p ∂rotRho) /
            c3 ^ p := by
        rw [lintegral_add_right _ hY]
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc30),
          lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc3p0), mul_add, ← mul_assoc,
          ← mul_assoc]
    _ ≤ δ / 2 + δ / 2 := add_le_add (ENNReal.div_le_of_le_mul hk1.le)
        (ENNReal.div_le_of_le_mul hk4.le)
    _ = δ := ENNReal.add_halves δ

/-- **`η`-form of Theorem 5.3 ⇒ `HabermanGoodFrames`.** -/
theorem habermanGoodFrames_of_thm53Eps {a₁ a₂ : R3 → R3} (h : HabThm53Eps a₁ a₂) :
    HabermanGoodFrames a₁ a₂ :=
  habermanGoodFrames_of_avgSmall (habAvgSmall_of_thm53Eps h)

end Eps

section Bilinear

/-- Plancherel for Schwartz functions, as an equality of `L²` seminorms. -/
theorem eLpNorm_fourier_two (u : 𝓢(R3, ℂ)) :
    eLpNorm (⇑(𝓕 u : 𝓢(R3, ℂ))) 2 volume = eLpNorm (⇑u) 2 volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq u
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  exact (ENNReal.toReal_eq_toReal_iff' ((𝓕 u : 𝓢(R3, ℂ)).memLp 2 volume).eLpNorm_ne_top
    (u.memLp 2 volume).eLpNorm_ne_top).1 h

/-- `‖u‖₂² ≤ τ⁻¹ ‖u‖²_{X^{1/2}_ζ}`. -/
theorem lintegral_sq_le_habX {τ : ℝ} (hτ : 0 < τ) (G : HabFrame) (u : 𝓢(R3, ℂ)) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 ≤ (ENNReal.ofReal τ)⁻¹ * habX τ G (1 / 2) u := by
  have h0 : ENNReal.ofReal τ ≠ 0 := by simpa using hτ
  have hP : ∫⁻ x, ‖u x‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 := by
    rw [← eLpNorm_two_sq_eq u.continuous.aestronglyMeasurable,
      ← eLpNorm_two_sq_eq (𝓕 u : 𝓢(R3, ℂ)).continuous.aestronglyMeasurable, eLpNorm_fourier_two]
  calc ∫⁻ x, ‖u x‖ₑ ^ 2
      = (ENNReal.ofReal τ)⁻¹ * (ENNReal.ofReal τ * ∫⁻ ξ, ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2) := by
        rw [hP, ← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl (L2_le_habXHat_half τ G _)

theorem holderTriple_two_two_one : ENNReal.HolderTriple 2 2 1 :=
  ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩

theorem three_inv_add_six_inv : (3 : ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹ := by
  have h := two_inv_add_three_inv_add_six_inv
  have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have hne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  rw [add_assoc, ← h2] at h
  exact (ENNReal.add_right_inj hne).1 h

theorem holderTriple_three_six_two : ENNReal.HolderTriple 3 6 2 :=
  ⟨three_inv_add_six_inv⟩

/-- `‖∫ φ u v‖² ≤ ‖φ‖∞² τ⁻² ‖u‖²_{X^{1/2}} ‖v‖²_{X^{1/2}}`, for a bounded `φ`. -/
theorem enorm_integral_mul_uv_sq_le {τ : ℝ} (hτ : 0 < τ) (G G' : HabFrame) {φ : R3 → ℂ}
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (u v : 𝓢(R3, ℂ)) :
    ‖∫ x, φ x * (u x * v x)‖ₑ ^ 2 ≤ ENNReal.ofReal B ^ 2 * (ENNReal.ofReal τ)⁻¹ ^ 2 *
      (habX τ G (1 / 2) u * habX τ G' (1 / 2) v) := by
  have hu : AEStronglyMeasurable (⇑u) volume := u.continuous.aestronglyMeasurable
  have hv : AEStronglyMeasurable (⇑v) volume := v.continuous.aestronglyMeasurable
  have h1 : ‖∫ x, φ x * (u x * v x)‖ₑ ≤
      ENNReal.ofReal B * (eLpNorm (⇑u) 2 volume * eLpNorm (⇑v) 2 volume) := by
    calc ‖∫ x, φ x * (u x * v x)‖ₑ
        ≤ ∫⁻ x, ‖φ x * (u x * v x)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, ENNReal.ofReal B * ‖u x • v x‖ₑ := lintegral_mono fun x => by
          rw [eNorm_mul, smul_eq_mul]
          gcongr
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB x)
      _ = ENNReal.ofReal B * eLpNorm (⇑u • ⇑v) 1 volume := by
          rw [eLpNorm_one_eq_lintegral_eNorm (hu.smul hv),
            ← lintegral_const_mul'' _ (hu.smul hv).eNorm]; rfl
      _ ≤ _ := by
          have := holderTriple_two_two_one
          gcongr
          exact eLpNorm_smul_le_mul_eLpNorm hu hv
  calc ‖∫ x, φ x * (u x * v x)‖ₑ ^ 2
      ≤ (ENNReal.ofReal B * (eLpNorm (⇑u) 2 volume * eLpNorm (⇑v) 2 volume)) ^ 2 := by gcongr
    _ = ENNReal.ofReal B ^ 2 * ((∫⁻ x, ‖u x‖ₑ ^ 2) * ∫⁻ x, ‖v x‖ₑ ^ 2) := by
        rw [mul_pow, mul_pow, eLpNorm_two_sq_eq hu, eLpNorm_two_sq_eq hv]
    _ ≤ ENNReal.ofReal B ^ 2 * (((ENNReal.ofReal τ)⁻¹ * habX τ G (1 / 2) u) *
          ((ENNReal.ofReal τ)⁻¹ * habX τ G' (1 / 2) v)) := by
        gcongr
        · exact lintegral_sq_le_habX hτ G u
        · exact lintegral_sq_le_habX hτ G' v
    _ = _ := by ring

/-- Hölder `(3, 3, 6, 6)`: `|∫ (|a|² - |a'|²) u v| ≤ ‖a - a'‖₃ ‖|a| + |a'|‖₃ ‖u‖₆ ‖v‖₆`. -/
theorem enorm_integral_sq_sub_uv_le {a a' : R3 → R3} (ha : AEStronglyMeasurable a)
    (ha' : AEStronglyMeasurable a') (u v : 𝓢(R3, ℂ)) :
    ‖∫ x, ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * (u x * v x)‖ₑ ≤
      eLpNorm (a - a') 3 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume *
        (eLpNorm (⇑u) 6 volume * eLpNorm (⇑v) 6 volume) := by
  set k1 : R3 → ℝ := fun x => ‖(a - a') x‖
  set k2 : R3 → ℝ := fun x => ‖a x‖ + ‖a' x‖
  have hk1 : AEStronglyMeasurable k1 := (ha.sub ha').norm
  have hk2 : AEStronglyMeasurable k2 := ha.norm.add ha'.norm
  have hu : AEStronglyMeasurable (⇑u) volume := u.continuous.aestronglyMeasurable
  have hv : AEStronglyMeasurable (⇑v) volume := v.continuous.aestronglyMeasurable
  have hpt : ∀ x, ‖((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * (u x * v x)‖ ≤
      ‖(k1 • ⇑u) x • (k2 • ⇑v) x‖ := by
    intro x
    simp only [Pi.smul_apply', smul_eq_mul, norm_mul, norm_smul, Complex.norm_real, k1, k2]
    have e : ‖a x‖ ^ 2 - ‖a' x‖ ^ 2 = (‖a x‖ - ‖a' x‖) * (‖a x‖ + ‖a' x‖) := by ring
    have hab : |‖a x‖ - ‖a' x‖| ≤ ‖(a - a') x‖ := by
      simpa using abs_norm_sub_norm_le (a x) (a' x)
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ ‖a x‖ + ‖a' x‖), Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a x‖ + ‖a' x‖)]
    have := norm_nonneg (u x); have := norm_nonneg (v x)
    have : 0 ≤ ‖a x‖ + ‖a' x‖ := by positivity
    calc |‖a x‖ - ‖a' x‖| * (‖a x‖ + ‖a' x‖) * (‖u x‖ * ‖v x‖)
        ≤ ‖(a - a') x‖ * (‖a x‖ + ‖a' x‖) * (‖u x‖ * ‖v x‖) := by gcongr
      _ = _ := by ring
  have h36 := holderTriple_three_six_two
  have h221 := holderTriple_two_two_one
  calc ‖∫ x, ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * (u x * v x)‖ₑ
      ≤ ∫⁻ x, ‖((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * (u x * v x)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, ‖((k1 • ⇑u) • (k2 • ⇑v)) x‖ₑ := lintegral_mono fun x => by
          rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = eLpNorm ((k1 • ⇑u) • (k2 • ⇑v)) 1 volume :=
        (eLpNorm_one_eq_lintegral_eNorm ((hk1.smul hu).smul (hk2.smul hv))).symm
    _ ≤ eLpNorm (k1 • ⇑u) 2 volume * eLpNorm (k2 • ⇑v) 2 volume :=
        eLpNorm_smul_le_mul_eLpNorm (hk1.smul hu) (hk2.smul hv)
    _ ≤ (eLpNorm k1 3 volume * eLpNorm (⇑u) 6 volume) *
          (eLpNorm k2 3 volume * eLpNorm (⇑v) 6 volume) := by
        gcongr
        · exact eLpNorm_smul_le_mul_eLpNorm hk1 hu
        · exact eLpNorm_smul_le_mul_eLpNorm hk2 hv
    _ = _ := by
        have e1 : eLpNorm k1 3 volume = eLpNorm (a - a') 3 volume :=
          eLpNorm_norm (a - a') (ha.sub ha')
        rw [e1]; ring

end Bilinear

section Split

theorem sq_add_four_le (x y z w : ℝ≥0∞) :
    (x + y + z + w) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  have := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
    (f := ![x, y, z, w]) (p := 2) (by norm_num)
  norm_num [Fin.sum_univ_succ] at this
  convert this using 2 <;> ring

/-- `x ↦ ∫ fderiv w x (b x)` is integrable for `b ∈ L¹` and Schwartz `w`. -/
theorem integrable_fderiv_apply {b : R3 → R3} (hb : Integrable b) (w : 𝓢(R3, ℂ)) :
    Integrable fun x => fderiv ℝ w x (b x) := by
  have e : (fun x => fderiv ℝ w x (b x)) = fun x =>
      ∑ j, (habCompR b j x : ℂ) * fderiv ℝ w x (EuclideanSpace.single j 1) :=
    funext fun x => by rw [fderiv_apply_eq_sum w x (b x)]; rfl
  rw [e]
  exact integrable_finsetSum _ fun j _ => integrable_habCompR_mul_fderiv hb w j

/-- The divergence `∑ⱼ ∂ⱼ a'ⱼ` of a smooth field, as a complex function. -/
def habDiv (a' : R3 → R3) (x : R3) : ℂ :=
  ∑ j, fderiv ℝ (fun y => ((a' y j : ℝ) : ℂ)) x (EuclideanSpace.single j 1)

theorem contDiff_habComp {a' : R3 → R3} (hs : ContDiff ℝ ∞ a') (j : Fin 3) :
    ContDiff ℝ ∞ (fun y => ((a' y j : ℝ) : ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)).contDiff.comp hs

theorem hasCompactSupport_habComp {a' : R3 → R3} (hc : HasCompactSupport a') (j : Fin 3) :
    HasCompactSupport (fun y => ((a' y j : ℝ) : ℂ)) :=
  hc.comp_left (g := Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)) (map_zero _)

theorem continuous_habDiv {a' : R3 → R3} (hs : ContDiff ℝ ∞ a') : Continuous (habDiv a') := by
  unfold habDiv
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((contDiff_habComp hs j).continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_habDiv {a' : R3 → R3} (hc : HasCompactSupport a') :
    HasCompactSupport (habDiv a') := by
  unfold habDiv
  rw [← Finset.sum_fn]
  refine HasCompactSupport.finset_sum (f := fun j x =>
    fderiv ℝ (fun y => ((a' y j : ℝ) : ℂ)) x (EuclideanSpace.single j 1)) fun j _ => ?_
  exact ((hasCompactSupport_habComp hc j).fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : R3 →L[ℝ] ℂ => L (EuclideanSpace.single j 1)) (by simp)

/-- Integration by parts: `∫ ∇w · a' = -∫ (div a') w` for smooth compactly supported `a'`. -/
theorem integral_fderiv_smooth_eq {a' : R3 → R3} (hs : ContDiff ℝ ∞ a')
    (hc : HasCompactSupport a') (w : 𝓢(R3, ℂ)) :
    ∫ x, fderiv ℝ w x (a' x) = -∫ x, habDiv a' x * w x := by
  have e : (fun x => fderiv ℝ w x (a' x)) = fun x =>
      ∑ j, ((a' x j : ℝ) : ℂ) * fderiv ℝ w x (EuclideanSpace.single j 1) :=
    funext fun x => fderiv_apply_eq_sum w x (a' x)
  have hj : ∀ j : Fin 3, ∫ x, ((a' x j : ℝ) : ℂ) * fderiv ℝ w x (EuclideanSpace.single j 1) =
      -∫ x, fderiv ℝ (fun y => ((a' y j : ℝ) : ℂ)) x (EuclideanSpace.single j 1) * w x := by
    intro j
    have hf := contDiff_habComp hs j
    have hfc := hasCompactSupport_habComp hc j
    have hdf : Continuous fun x =>
        fderiv ℝ (fun y => ((a' y j : ℝ) : ℂ)) x (EuclideanSpace.single j 1) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdw : Continuous fun x => fderiv ℝ w x (EuclideanSpace.single j 1) :=
      (w.smooth ⊤).continuous_fderiv (by simp) |>.clm_apply continuous_const
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => w.differentiableAt)
    · refine (hdf.mul w.continuous).integrable_of_hasCompactSupport ?_
      exact (((hfc.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : R3 →L[ℝ] ℂ => L (EuclideanSpace.single j 1)) (by simp))).mul_right
    · exact (hf.continuous.mul hdw).integrable_of_hasCompactSupport hfc.mul_right
    · exact (hf.continuous.mul w.continuous).integrable_of_hasCompactSupport hfc.mul_right
  have hint : ∀ j : Fin 3, Integrable fun x =>
      fderiv ℝ (fun y => ((a' y j : ℝ) : ℂ)) x (EuclideanSpace.single j 1) * w x := by
    intro j
    have hf := contDiff_habComp hs j
    refine (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      w.continuous).integrable_of_hasCompactSupport ?_
    exact (((hasCompactSupport_habComp hc j).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : R3 →L[ℝ] ℂ => L (EuclideanSpace.single j 1)) (by simp)).mul_right
  have hint2 : ∀ j : Fin 3, Integrable fun x =>
      ((a' x j : ℝ) : ℂ) * fderiv ℝ w x (EuclideanSpace.single j 1) := fun j =>
    integrable_habCompR_mul_fderiv
      (hs.continuous.integrable_of_hasCompactSupport (μ := volume) hc) w j
  rw [e, integral_finsetSum _ fun j _ => hint2 j]
  simp_rw [hj]
  unfold habDiv
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => hint j, Finset.sum_neg_distrib]

end Split

section Ratio

/-- The product `u v` of two Schwartz functions, as a Schwartz function. -/
def habProd (u v : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u v

theorem habProd_coe (u v : 𝓢(R3, ℂ)) : ⇑(habProd u v) = fun x => u x * v x := rfl

/-- The split `⟨q_a, w⟩ = ∫ |a'|² w + ∫ (|a|² - |a'|²) w + ∫ (div a') w - ∫ ∇w · (a - a')`. -/
theorem habPotForm_split_smooth {a a' : R3 → R3} (ha1 : Integrable a) (ha2 : MemLp a 2)
    (hs : ContDiff ℝ ∞ a') (hc : HasCompactSupport a') (w : 𝓢(R3, ℂ)) :
    habPotForm a w = (∫ x, ((‖a' x‖ ^ 2 : ℝ) : ℂ) * w x) +
      (∫ x, ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x) + (∫ x, habDiv a' x * w x) -
      ∫ x, fderiv ℝ w x ((a - a') x) := by
  have ha'1 : Integrable a' := hs.continuous.integrable_of_hasCompactSupport hc
  have ha'2 : MemLp a' 2 := hs.continuous.memLp_of_hasCompactSupport hc
  have h1 := integrable_ofReal_mul_schwartz (integrable_sq_norm ha'2) w
  have h2 : Integrable fun x => ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x :=
    integrable_ofReal_mul_schwartz ((integrable_sq_norm ha2).sub (integrable_sq_norm ha'2)) w
  have h3 := integrable_fderiv_apply ha'1 w
  have h4 := integrable_fderiv_apply (ha1.sub ha'1) w
  have e : (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * w x - fderiv ℝ w x (a x)) = fun x =>
      ((‖a' x‖ ^ 2 : ℝ) : ℂ) * w x + ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x -
        fderiv ℝ w x (a' x) - fderiv ℝ w x ((a - a') x) := by
    funext x
    have : a x = a' x + (a - a') x := by simp
    rw [this, map_add]
    simp only [Pi.sub_apply, add_sub_cancel]
    push_cast; ring
  unfold habPotForm
  rw [e]
  have s1 : ∫ x, (((‖a' x‖ ^ 2 : ℝ) : ℂ) * w x + ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x -
      fderiv ℝ w x (a' x) - fderiv ℝ w x ((a - a') x)) =
      (∫ x, (((‖a' x‖ ^ 2 : ℝ) : ℂ) * w x + ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x -
        fderiv ℝ w x (a' x))) - ∫ x, fderiv ℝ w x ((a - a') x) :=
    integral_sub ((h1.add h2).sub h3) h4
  have s2 : ∫ x, (((‖a' x‖ ^ 2 : ℝ) : ℂ) * w x + ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x -
      fderiv ℝ w x (a' x)) =
      (∫ x, (((‖a' x‖ ^ 2 : ℝ) : ℂ) * w x + ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x)) -
        ∫ x, fderiv ℝ w x (a' x) :=
    integral_sub (h1.add h2) h3
  have s3 : ∫ x, (((‖a' x‖ ^ 2 : ℝ) : ℂ) * w x + ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x) =
      (∫ x, ((‖a' x‖ ^ 2 : ℝ) : ℂ) * w x) + ∫ x, ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x :=
    integral_add h1 h2
  rw [s1, s2, s3, integral_fderiv_smooth_eq hs hc w]
  ring

theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **One multiplier ratio**, given the gradient term for `g = a - a'`. -/
theorem habMulRatio_le {τ : ℝ} (hτ : 0 < τ) (G : HabFrame) {a a' : R3 → R3}
    (ha1 : Integrable a) (ha2 : MemLp a 2) (hs : ContDiff ℝ ∞ a') (hc : HasCompactSupport a')
    {Bq Bd : ℝ} (hBq : ∀ x, ‖((‖a' x‖ ^ 2 : ℝ) : ℂ)‖ ≤ Bq) (hBd : ∀ x, ‖habDiv a' x‖ ≤ Bd)
    {C : ℝ≥0∞} (hC : ∀ (G' : HabFrame) (u : 𝓢(R3, ℂ)),
      eLpNorm (⇑u) 6 volume ≤ C * habX τ G' (1 / 2) u ^ (1 / 2 : ℝ))
    {Bg : ℝ≥0∞} (hg : ∀ u v : 𝓢(R3, ℂ),
      ‖∫ x, fderiv ℝ (fun y => u y * v y) x ((a - a') x)‖ₑ ^ 2 ≤
        Bg * (habX τ G (1 / 2) u * habX τ G.neg (1 / 2) v)) :
    habMulRatio τ G a ≤ 4 * (ENNReal.ofReal Bq ^ 2 * (ENNReal.ofReal τ)⁻¹ ^ 2 +
      (eLpNorm (a - a') 3 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume * (C * C)) ^ 2 +
      ENNReal.ofReal Bd ^ 2 * (ENNReal.ofReal τ)⁻¹ ^ 2 + Bg) := by
  have haa : AEStronglyMeasurable a := ha1.aestronglyMeasurable
  have ha'a : AEStronglyMeasurable a' := hs.continuous.aestronglyMeasurable
  refine iSup_le fun u => iSup_le fun v => ENNReal.div_le_of_le_mul ?_
  set X := habX τ G (1 / 2) u
  set Y := habX τ G.neg (1 / 2) v
  set w := habProd u v
  have hw : (fun x => u x * v x) = ⇑w := (habProd_coe u v).symm
  rw [hw, habPotForm_split_smooth ha1 ha2 hs hc w]
  set T1 := ∫ x, ((‖a' x‖ ^ 2 : ℝ) : ℂ) * w x
  set T2 := ∫ x, ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * w x
  set T3 := ∫ x, habDiv a' x * w x
  set T4 := ∫ x, fderiv ℝ w x ((a - a') x)
  have b1 : ‖T1‖ₑ ^ 2 ≤ ENNReal.ofReal Bq ^ 2 * (ENNReal.ofReal τ)⁻¹ ^ 2 * (X * Y) :=
    enorm_integral_mul_uv_sq_le hτ G G.neg hBq u v
  have b3 : ‖T3‖ₑ ^ 2 ≤ ENNReal.ofReal Bd ^ 2 * (ENNReal.ofReal τ)⁻¹ ^ 2 * (X * Y) :=
    enorm_integral_mul_uv_sq_le hτ G G.neg hBd u v
  have b4 : ‖T4‖ₑ ^ 2 ≤ Bg * (X * Y) := by
    have := hg u v; rwa [hw] at this
  have b2 : ‖T2‖ₑ ^ 2 ≤ (eLpNorm (a - a') 3 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume *
      (C * C)) ^ 2 * (X * Y) := by
    have h := enorm_integral_sq_sub_uv_le haa ha'a u v
    calc ‖T2‖ₑ ^ 2
        ≤ (eLpNorm (a - a') 3 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume *
          ((C * X ^ (1 / 2 : ℝ)) * (C * Y ^ (1 / 2 : ℝ)))) ^ 2 := by
          gcongr
          exact h.trans (by gcongr; exacts [hC G u, hC G.neg v])
      _ = _ := by
          rw [show ∀ p q r s : ℝ≥0∞, p * q * ((C * r) * (C * s)) = (p * q * (C * C)) * (r * s)
            from fun p q r s => by ring]
          simp only [mul_pow, sq_rpow_half]
  calc ‖T1 + T2 + T3 - T4‖ₑ ^ 2
      ≤ (‖T1‖ₑ + ‖T2‖ₑ + ‖T3‖ₑ + ‖T4‖ₑ) ^ 2 := by
        gcongr
        exact (eNorm_sub_le).trans (add_le_add ((eNorm_add_le _ _).trans
          (add_le_add (eNorm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 4 * (‖T1‖ₑ ^ 2 + ‖T2‖ₑ ^ 2 + ‖T3‖ₑ ^ 2 + ‖T4‖ₑ ^ 2) := sq_add_four_le _ _ _ _
    _ ≤ 4 * (ENNReal.ofReal Bq ^ 2 * (ENNReal.ofReal τ)⁻¹ ^ 2 * (X * Y) +
          (eLpNorm (a - a') 3 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume *
            (C * C)) ^ 2 * (X * Y) +
          ENNReal.ofReal Bd ^ 2 * (ENNReal.ofReal τ)⁻¹ ^ 2 * (X * Y) + Bg * (X * Y)) := by
        gcongr
    _ = _ := by ring

end Ratio

section AvgSum

/-- The dyadic `τ, U`-average of `Q` over the block `[2^k, 2^{k+1}]`. -/
def habAvgK (k : ℕ) (Q : ℝ → Rot → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 ^ k))⁻¹ * ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, Q τ U ∂rotRho

theorem measurable_section {Q : ℝ → Rot → ℝ≥0∞} (hQ : Measurable (Function.uncurry Q)) (τ : ℝ) :
    Measurable (Q τ) := hQ.comp (measurable_const.prodMk measurable_id)

theorem measurable_lintegral_section {Q : ℝ → Rot → ℝ≥0∞}
    (hQ : Measurable (Function.uncurry Q)) : Measurable fun τ => ∫⁻ U, Q τ U ∂rotRho :=
  Measurable.lintegral_prod_right' (f := fun p : ℝ × Rot => Q p.1 p.2) hQ

theorem habAvgK_add {Q : ℝ → Rot → ℝ≥0∞} (hQ : Measurable (Function.uncurry Q))
    (R : ℝ → Rot → ℝ≥0∞) (k : ℕ) :
    habAvgK k (fun τ U => Q τ U + R τ U) = habAvgK k Q + habAvgK k R := by
  unfold habAvgK
  have hin : ∀ τ, ∫⁻ U, (Q τ U + R τ U) ∂rotRho = ∫⁻ U, Q τ U ∂rotRho + ∫⁻ U, R τ U ∂rotRho :=
    fun τ => lintegral_add_left (measurable_section hQ τ) _
  simp_rw [hin]
  rw [lintegral_add_left (measurable_lintegral_section hQ), mul_add]

theorem habAvgK_const_mul (c : ℝ≥0∞) {Q : ℝ → Rot → ℝ≥0∞}
    (hQ : Measurable (Function.uncurry Q)) (k : ℕ) :
    habAvgK k (fun τ U => c * Q τ U) = c * habAvgK k Q := by
  unfold habAvgK
  have hin : ∀ τ, ∫⁻ U, c * Q τ U ∂rotRho = c * ∫⁻ U, Q τ U ∂rotRho :=
    fun τ => lintegral_const_mul c (measurable_section hQ τ)
  simp_rw [hin]
  rw [lintegral_const_mul c (measurable_lintegral_section hQ)]
  ring

theorem habAvgK_mono {Q R : ℝ → Rot → ℝ≥0∞} (h : ∀ τ U, Q τ U ≤ R τ U) (k : ℕ) :
    habAvgK k Q ≤ habAvgK k R := by
  unfold habAvgK
  exact mul_le_mul' le_rfl (lintegral_mono fun τ => lintegral_mono fun U => h τ U)

theorem measurable_uncurry_rpow {Q : ℝ → Rot → ℝ≥0∞} (hQ : Measurable (Function.uncurry Q))
    (p : ℝ) : Measurable (Function.uncurry fun τ U => Q τ U ^ p) := hQ.pow_const p

/-- The weighted sum of averages of `(A + B)^{3/2}` is finite if those of `A^{3/2}`, `B^{3/2}`
are. -/
theorem tsum_avg_add_ne_top {A B : ℕ → ℝ → Rot → ℝ≥0∞}
    (hA : ∀ k, Measurable (Function.uncurry (A k))) (hB : ∀ k, Measurable (Function.uncurry (B k)))
    (hsA : ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => A k τ U ^ (3 / 2 : ℝ)) ≠ ⊤)
    (hsB : ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => B k τ U ^ (3 / 2 : ℝ)) ≠ ⊤) :
    ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ *
      habAvgK k (fun τ U => (A k τ U + B k τ U) ^ (3 / 2 : ℝ)) ≠ ⊤ := by
  have hle : ∀ k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ *
      habAvgK k (fun τ U => (A k τ U + B k τ U) ^ (3 / 2 : ℝ)) ≤
      (2 : ℝ≥0∞) ^ (3 / 2 - 1 : ℝ) *
        (((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => A k τ U ^ (3 / 2 : ℝ)) +
          ((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => B k τ U ^ (3 / 2 : ℝ))) := by
    intro k
    calc ((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => (A k τ U + B k τ U) ^ (3 / 2 : ℝ))
        ≤ ((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => (2 : ℝ≥0∞) ^ (3 / 2 - 1 : ℝ) *
            (A k τ U ^ (3 / 2 : ℝ) + B k τ U ^ (3 / 2 : ℝ))) :=
          mul_le_mul' le_rfl (habAvgK_mono (fun τ U =>
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)) k)
      _ = _ := by
          rw [habAvgK_const_mul _ (Q := fun τ U => A k τ U ^ (3 / 2 : ℝ) + B k τ U ^ (3 / 2 : ℝ))
            (((hA k).pow_const _).add ((hB k).pow_const _)), habAvgK_add
            (measurable_uncurry_rpow (hA k) _) (fun τ U => B k τ U ^ (3 / 2 : ℝ))]
          ring
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_left, tsum_add]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))
    (ENNReal.add_ne_top.2 ⟨hsA, hsB⟩)

theorem tsum_avg_const_mul_ne_top (c : ℝ≥0∞) (hc : c ≠ ⊤) {A : ℕ → ℝ → Rot → ℝ≥0∞}
    (hA : ∀ k, Measurable (Function.uncurry (A k)))
    (hsA : ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => A k τ U ^ (3 / 2 : ℝ)) ≠ ⊤) :
    ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => (c * A k τ U) ^ (3 / 2 : ℝ)) ≠ ⊤ := by
  have e : ∀ k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => (c * A k τ U) ^ (3 / 2 : ℝ)) =
      c ^ (3 / 2 : ℝ) * (((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => A k τ U ^ (3 / 2 : ℝ))) := by
    intro k
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [habAvgK_const_mul _ (measurable_uncurry_rpow (hA k) _)]
    ring
  simp_rw [e]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc) hsA

end AvgSum

section Discharge

/-- **The gradient term of Haberman (22)**: Lemma 4.2 summed with Lemma 5.1 over the dyadic
blocks, for a fixed `g ∈ L³` of bounded support. It is named here and proved in the Lemma 4.2
thread (`habGradPart`, `HabermanLemma51HabT3D.lean`). -/
def HabGradPart : Prop :=
  ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : HabFrame) {g : R3 → R3}, Measurable g →
    eLpNorm g 3 volume ≠ ⊤ → ∀ {R : ℝ}, (∀ x, R < ‖x‖ → g x = 0) →
    ∃ A : ℕ → ℝ → Rot → ℝ≥0∞, (∀ k, Measurable (Function.uncurry (A k))) ∧
      (∀ (k : ℕ) (τ : ℝ), τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k) → ∀ (U : Rot) (u v : 𝓢(R3, ℂ)),
        ‖∫ x, fderiv ℝ (fun y => u y * v y) x (g x)‖ₑ ^ 2 ≤
          (A k τ U + K * eLpNorm g 3 volume ^ 2) *
            (habX τ (F.map (rotU U)) (1 / 2) u * habX τ (F.map (rotU U)).neg (1 / 2) v)) ∧
      ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ((ENNReal.ofReal (2 ^ k))⁻¹ *
        ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, A k τ U ^ (3 / 2 : ℝ) ∂rotRho) ≠ ⊤

theorem exists_small_radius {L η : ℝ≥0∞} (hL : L ≠ ⊤) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ENNReal.ofReal r ^ 2 * L < η := by
  have h0 : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using this
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ 2 * L) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := 2) h0) (Or.inr hL)
    simpa using this
  have e1 := (tendsto_order.1 ht).2 η hη
  have e2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have e3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨r, h1, h2, h3⟩ := (e2.and (e3.and e1)).exists
  exact ⟨r, h1, h2, h3⟩

theorem tendsto_inv_two_pow_sq :
    Tendsto (fun k : ℕ => (ENNReal.ofReal (2 ^ k))⁻¹ ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (2 ^ k)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun k : ℕ => (ENNReal.ofReal (2 ^ k))⁻¹) atTop (𝓝 0) :=
    ENNReal.inv_top ▸ tendsto_inv_iff.2 h1
  simpa using ENNReal.Tendsto.pow (n := 2) h2

/-- **Both multiplier ratios of one potential** (frames `UF` and `(UF)ᶜ`), from `HabGradPart`:
for each `η > 0` a constant part that is eventually `≤ η` plus a rotation part with finite
weighted `L^{3/2}` averages. -/
theorem habMulPair_eps (hGP : HabGradPart) {a : R3 → R3} (hm : Measurable a) (ha : MemLp a 3)
    {R : ℝ} (hR : ∀ x, R < ‖x‖ → a x = 0) (F : HabFrame) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (C : ℕ → ℝ≥0∞) (A : ℕ → ℝ → Rot → ℝ≥0∞), (∀ k, Measurable (Function.uncurry (A k))) ∧
      (∀ (k : ℕ) (τ : ℝ), τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k) → ∀ U,
        habMulRatio τ (F.map (rotU U)) a + habMulRatio τ (F.map (rotU U)).neg a ≤
          C k + A k τ U) ∧
      (∀ᶠ k in atTop, C k ≤ η) ∧
      ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * habAvgK k (fun τ U => A k τ U ^ (3 / 2 : ℝ)) ≠ ⊤ := by
  obtain ⟨K, hK, hG⟩ := hGP
  obtain ⟨C6, hC6t, hC6⟩ := habLemma33_13
  have ha1 : Integrable a :=
    memLp_one_iff_integrable.1 (memLp_of_memLp_three_of_support ha hR (by norm_num))
  have ha2 : MemLp a 2 := memLp_of_memLp_three_of_support ha hR (by norm_num)
  set S := eLpNorm a 3 volume
  have hSt : S ≠ ⊤ := ha.eLpNorm_ne_top
  set L : ℝ≥0∞ := 8 * ((2 * S + 1) ^ 2 * (C6 * C6) ^ 2 + K)
  have hLt : L ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hSt,
        by norm_num⟩)) (ENNReal.pow_ne_top (ENNReal.mul_ne_top hC6t hC6t)), hK⟩)
  obtain ⟨r, hr0, hr1, hrη⟩ := exists_small_radius hLt hη
  obtain ⟨a', hs, hc, hg3, -⟩ := exists_habApprox ha hR hr0
  set g : R3 → R3 := a - a' with hg_def
  obtain ⟨R', -, hR'⟩ := hc.exists_pos_le_norm
  have hgm : Measurable g := hm.sub hs.continuous.measurable
  have hgt : eLpNorm g 3 volume ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg3
  have hgR : ∀ x, max R R' < ‖x‖ → g x = 0 := by
    intro x hx
    have h1 := hR x (lt_of_le_of_lt (le_max_left _ _) hx)
    have h2 := hR' x (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx))
    simp [g, h1, h2]
  obtain ⟨A1, hA1m, hA1, hA1s⟩ := hG F hgm hgt hgR
  obtain ⟨A2, hA2m, hA2, hA2s⟩ := hG F.neg hgm hgt hgR
  have hq : Continuous fun x => ((‖a' x‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hs.continuous.norm.pow 2)
  have hqc : HasCompactSupport fun x => ((‖a' x‖ ^ 2 : ℝ) : ℂ) :=
    hc.comp_left (g := fun y : R3 => ((‖y‖ ^ 2 : ℝ) : ℂ)) (by simp)
  obtain ⟨Bq, hBq⟩ := hq.bounded_above_of_compact_support hqc
  obtain ⟨Bd, hBd⟩ := (continuous_habDiv hs).bounded_above_of_compact_support
    (hasCompactSupport_habDiv hc)
  set T := (eLpNorm g 3 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume * (C6 * C6)) ^ 2
  set c0 : ℝ≥0∞ := 8 * (T + K * eLpNorm g 3 volume ^ 2)
  set D : ℕ → ℝ≥0∞ := fun k => 8 * ((ENNReal.ofReal Bq ^ 2 + ENNReal.ofReal Bd ^ 2) *
    (ENNReal.ofReal (2 ^ k))⁻¹ ^ 2)
  have hAm : ∀ k, Measurable (Function.uncurry fun τ U => 4 * (A1 k τ U + A2 k τ U)) :=
    fun k => measurable_const.mul ((hA1m k).add (hA2m k))
  refine ⟨fun k => D k + c0, fun k τ U => 4 * (A1 k τ U + A2 k τ U), hAm,
    fun k τ hτ U => ?_, ?_, ?_⟩
  · have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ.1
    have hinv : (ENNReal.ofReal τ)⁻¹ ^ 2 ≤ (ENNReal.ofReal (2 ^ k))⁻¹ ^ 2 := by
      gcongr
      exact hτ.1
    have r1 := habMulRatio_le hτ0 (F.map (rotU U)) ha1 ha2 hs hc hBq hBd
      (fun G' u => hC6 hτ0 G' u) (fun u v => hA1 k τ hτ U u v)
    have r2 := habMulRatio_le hτ0 (F.neg.map (rotU U)) ha1 ha2 hs hc hBq hBd
      (fun G' u => hC6 hτ0 G' u) (fun u v => hA2 k τ hτ U u v)
    rw [HabFrame.map_neg_eq]
    calc habMulRatio τ (F.map (rotU U)) a + habMulRatio τ (F.neg.map (rotU U)) a
        ≤ 4 * (ENNReal.ofReal Bq ^ 2 * (ENNReal.ofReal (2 ^ k))⁻¹ ^ 2 + T +
              ENNReal.ofReal Bd ^ 2 * (ENNReal.ofReal (2 ^ k))⁻¹ ^ 2 +
              (A1 k τ U + K * eLpNorm g 3 volume ^ 2)) +
            4 * (ENNReal.ofReal Bq ^ 2 * (ENNReal.ofReal (2 ^ k))⁻¹ ^ 2 + T +
              ENNReal.ofReal Bd ^ 2 * (ENNReal.ofReal (2 ^ k))⁻¹ ^ 2 +
              (A2 k τ U + K * eLpNorm g 3 volume ^ 2)) := by
          refine add_le_add (r1.trans ?_) (r2.trans ?_) <;> gcongr
      _ = D k + c0 + 4 * (A1 k τ U + A2 k τ U) := by simp only [D, c0]; ring
  · have hc0 : c0 < η := by
      have hs3 : eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume ≤ 2 * S + 1 := by
        refine (eLpNorm_norm_add_norm_le ha.aestronglyMeasurable
          hs.continuous.aestronglyMeasurable).trans ?_
        gcongr
        exact hg3.trans (by simpa using hr1)
      calc c0 ≤ 8 * ((ENNReal.ofReal r * (2 * S + 1) * (C6 * C6)) ^ 2 +
            K * ENNReal.ofReal r ^ 2) := by
            simp only [c0, T]
            gcongr
        _ = ENNReal.ofReal r ^ 2 * L := by simp only [L]; ring
        _ < η := hrη
    have hDt : Tendsto D atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := 8 * (ENNReal.ofReal Bq ^ 2 + ENNReal.ofReal Bd ^ 2))
        tendsto_inv_two_pow_sq (Or.inr (by finiteness))
      simp only [mul_zero] at this
      refine this.congr fun k => ?_
      simp only [D]; ring
    have := (hDt.add (tendsto_const_nhds (x := c0)))
    rw [zero_add] at this
    exact ((tendsto_order.1 this).2 η hc0).mono fun k hk => hk.le
  · exact tsum_avg_const_mul_ne_top 4 (by norm_num) (A := fun k τ U => A1 k τ U + A2 k τ U)
      (fun k => (hA1m k).add (hA2m k)) (tsum_avg_add_ne_top hA1m hA2m hA1s hA2s)

/-- **Haberman's Theorem 5.3 (`η`-form) from the gradient term**, for measurable `L³` potentials
of bounded support. -/
theorem habThm53Eps_of_gradPart (hGP : HabGradPart) {a₁ a₂ : R3 → R3} (hm₁ : Measurable a₁)
    (hm₂ : Measurable a₂) (ha₁ : MemLp a₁ 3) (ha₂ : MemLp a₂ 3) {R : ℝ}
    (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0) : HabThm53Eps a₁ a₂ := by
  intro F η hη
  obtain ⟨P, hPm, -, hP, hPt⟩ := habPotSum_dyadic ha₁ ha₂ hR₁ hR₂ F
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨C1, A1, hA1m, hA1, hC1, hA1s⟩ := habMulPair_eps hGP hm₁ ha₁ hR₁ F hη2
  obtain ⟨C2, A2, hA2m, hA2, hC2, hA2s⟩ := habMulPair_eps hGP hm₂ ha₂ hR₂ F hη2
  refine ⟨P, fun k => C1 k + C2 k, fun k τ U => A1 k τ U + A2 k τ U, 3 / 2, by norm_num, hPm,
    fun k => (hA1m k).add (hA2m k), fun k τ hτ U => ?_, hPt, ?_,
    tsum_avg_add_ne_top hA1m hA2m hA1s hA2s⟩
  · rw [habRatioSum_eq]
    unfold habMulRatioSum
    calc habPotRatioSum τ (F.map (rotU U)) a₁ a₂ +
          (habMulRatio τ (F.map (rotU U)) a₁ + habMulRatio τ (F.map (rotU U)).neg a₁ +
            (habMulRatio τ (F.map (rotU U)) a₂ + habMulRatio τ (F.map (rotU U)).neg a₂))
        ≤ P τ U + ((C1 k + A1 k τ U) + (C2 k + A2 k τ U)) :=
          add_le_add (hP k τ hτ U) (add_le_add (hA1 k τ hτ U) (hA2 k τ hτ U))
      _ = _ := by ring
  · filter_upwards [hC1, hC2] with k h1 h2
    exact (add_le_add h1 h2).trans_eq (ENNReal.add_halves η)

/-- **`HabermanGoodFrames` from the gradient term.** -/
theorem habermanGoodFrames_of_gradPart (hGP : HabGradPart) {a₁ a₂ : R3 → R3}
    (hm₁ : Measurable a₁) (hm₂ : Measurable a₂) (ha₁ : MemLp a₁ 3) (ha₂ : MemLp a₂ 3) {R : ℝ}
    (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0) :
    HabermanGoodFrames a₁ a₂ :=
  habermanGoodFrames_of_thm53Eps (habThm53Eps_of_gradPart hGP hm₁ hm₂ ha₁ ha₂ hR₁ hR₂)

end Discharge

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
