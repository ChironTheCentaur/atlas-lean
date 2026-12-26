/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDyadicU1i3D

/-!
# Unbounded magnetic stability, MS2: Lemma U1(i) for full `u, v`

`habU1_full`: `τ |∫ A_{≤2^K} u conj v| ≤ C (‖A‖₃ + D_s(A)^{1/3}) X(u)^{1/2} X(v)^{1/2}` for Schwartz
`u, v` (not only their low-modulation parts), uniformly in `K`, `τ ≥ 8` and the frame. Haberman's
split (H:l.927-937): `u = Q_l u + Q_h u`; the `Q_h` terms by the high-modulation estimate and
Strichartz, the low–low term by `habU1i_slob`.

`habU1_grad`: `|∫ A (∂_e u) conj w| ≤ C (‖A‖₃ + D_s(A)^{1/3}) X(u)^{1/2} X(w)^{1/2}`
for the full `A`
(H:l.990-1041). The low–low term keeps only frequencies `≤ τ` of `A`
(`integral_lpLow_habLow_eq`, by Fubini on the Fourier side), and `∂_e u` is replaced there by the
gradient lift `gradLift` with `X(gradLift) ≤ (4πτ‖e‖)² X(u)`.
`habU1_full_slobNorm`, `habU1_grad_slobNorm`: the same in MS0's `slobNorm`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem ofReal_mul_rpow_five {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal 5 ^ (1 / 2 : ℝ) := by
  have e : ENNReal.ofReal τ = ENNReal.ofReal (τ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hτ.le]
  rw [e, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp

/-- A Hölder bound `‖∫ a f conj g‖ₑ ≤ ‖a‖₃ ‖g‖₆ ‖f‖₂`. -/
theorem enorm_integral_mul_conj_le {a f g : R3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ‖∫ x, a x * f x * conj (g x)‖ₑ ≤
      eLpNorm a 3 volume * eLpNorm g 6 volume * eLpNorm f 2 volume := by
  calc ‖∫ x, a x * f x * conj (g x)‖ₑ ≤ ∫⁻ x, ‖a x‖ₑ * ‖g x‖ₑ * ‖f x‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        congr 1; funext x
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (conj _), Complex.norm_conj, ofReal_norm]; ring
    _ ≤ _ := lintegral_mul3_le ha hg hf

/-- The same with the `L⁶` factor on the left function. -/
theorem enorm_integral_mul_conj_le' {a f g : R3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ‖∫ x, a x * f x * conj (g x)‖ₑ ≤
      eLpNorm a 3 volume * eLpNorm f 6 volume * eLpNorm g 2 volume := by
  calc ‖∫ x, a x * f x * conj (g x)‖ₑ ≤ ∫⁻ x, ‖a x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        congr 1; funext x
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (conj _), Complex.norm_conj, ofReal_norm]
    _ ≤ _ := lintegral_mul3_le ha hf hg

theorem integrable_mul_conj_of {a f g : R3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (ha3 : eLpNorm a 3 volume ≠ ⊤) (hf : AEStronglyMeasurable f volume)
    (hf6 : eLpNorm f 6 volume ≠ ⊤) (hg : AEStronglyMeasurable g volume)
    (hg2 : eLpNorm g 2 volume ≠ ⊤) : Integrable (fun x => a x * f x * conj (g x)) := by
  have hgc : AEStronglyMeasurable (fun x => conj (g x)) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hg)
  have := integrable_mul_mul ha ha3 hf hf6 hgc (by rwa [eLpNorm_conj])
  exact this.congr (Filter.Eventually.of_forall fun x => by simp only; ring)

theorem integrable_mul_conj_of' {a f g : R3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (ha3 : eLpNorm a 3 volume ≠ ⊤) (hf : AEStronglyMeasurable f volume)
    (hf2 : eLpNorm f 2 volume ≠ ⊤) (hg : AEStronglyMeasurable g volume)
    (hg6 : eLpNorm g 6 volume ≠ ⊤) : Integrable (fun x => a x * f x * conj (g x)) := by
  have hgc : AEStronglyMeasurable (fun x => conj (g x)) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hg)
  have := integrable_mul_mul ha ha3 hgc (by rwa [eLpNorm_conj]) hf hf2
  exact this.congr (Filter.Eventually.of_forall fun x => by simp only; ring)

/-- **Lemma U1(i), first half, for full `u, v`**: `τ ‖A_{≤2^K}‖_{τ,U} ≤ C ‖A‖_{W^{s,3}}`. -/
theorem habU1_full {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (h1 : 1 - 2 * a < s)
    (h2 : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      MemLp A 3 → slobD s A ≠ ⊤ → ∀ (K : ℕ) (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, lpLow ((2 : ℝ) ^ K) A x * u x * conj (v x)‖ₑ ≤
        C * (eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ)) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C13, hC13, h13⟩ := habLemma33_13
  set Lb := ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ
  set L := habLowConst
  set S5 := ENNReal.ofReal 5 ^ (1 / 2 : ℝ)
  refine ⟨dyConst s a + S5 * Lb * (C13 + L), ?_, ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨(dyConst_lt_top (by linarith) hs1).ne, ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      lintegral_fourierInv_lpBump_lt_top.ne) (ENNReal.add_ne_top.2 ⟨hC13, habLowConst_ne_top⟩)
  intro τ hτ8 F A hA hA3 hD K u v
  have hτ : 0 < τ := by linarith
  set B := lpLow ((2 : ℝ) ^ K) A
  set ul := habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set uh := habHighPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set vl := habLowPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set vh := habHighPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set Xu := habX τ F (1 / 2) u ^ (1 / 2 : ℝ)
  set Xv := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set A3 := eLpNorm A 3 volume
  set D3 := slobD s A ^ (1 / 3 : ℝ)
  have hN : (0 : ℝ) < 2 ^ K := by positivity
  have hBm : AEStronglyMeasurable B volume := (continuous_lpLow hN hA).aestronglyMeasurable
  have hB3 : eLpNorm B 3 volume ≤ Lb * A3 := eLpNorm_lpLow_le hN hA
  have hB3f : eLpNorm B 3 volume ≠ ⊤ :=
    (hB3.trans_lt (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3)).ne
  have hS := measurableSet_habLow τ F
  have fu := habPiece_facts hτ F hS subset_rfl (𝓕 u : 𝓢(R3, ℂ))
  have fv := habPiece_facts hτ F hS subset_rfl (𝓕 v : 𝓢(R3, ℂ))
  have huh2 : eLpNorm uh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 u : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have hvh2 : eLpNorm vh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 v : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have huhm : AEStronglyMeasurable uh volume := (continuous_habHighPart τ F u).aestronglyMeasurable
  have hvhm : AEStronglyMeasurable vh volume := (continuous_habHighPart τ F v).aestronglyMeasurable
  have hv6 : eLpNorm (⇑v) 6 volume ≠ ⊤ := (v.memLp 6).eLpNorm_ne_top
  have I1 : Integrable (fun x => B x * uh x * conj (v x)) :=
    integrable_mul_conj_of' hBm hB3f huhm huh2 v.continuous.aestronglyMeasurable hv6
  have I2 : Integrable (fun x => B x * ul x * conj (vh x)) :=
    integrable_mul_conj_of hBm hB3f fu.1 (ne_top_of_le_ne_top (habK_ne_top _ _) fu.2.1)
      hvhm hvh2
  have I3 : Integrable (fun x => B x * ul x * conj (vl x)) :=
    integrable_triple (integrable_piece hN lpBump hA) (memLp_habLowPart τ F u)
    (memLp_habLowPart τ F v)
  have hsplit : ∫ x, B x * u x * conj (v x) = (∫ x, B x * uh x * conj (v x)) +
      (∫ x, B x * ul x * conj (vh x)) + (∫ x, B x * ul x * conj (vl x)) := by
    have I12 : Integrable (fun x => B x * uh x * conj (v x) + B x * ul x * conj (vh x)) :=
      I1.add I2
    rw [← integral_add I1 I2, ← integral_add I12 I3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have eu := habLowPart_add_habHighPart τ F u x
    have ev := habLowPart_add_habHighPart τ F v x
    dsimp only
    rw [← eu, ← ev, map_add]
    ring
  have huh : eLpNorm uh 2 volume ≤ ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xu :=
    rpow_half_le_of_sq_le (eLpNorm_habHighPart_two_sq_le hτ F u)
  have hvh : eLpNorm vh 2 volume ≤ ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xv :=
    rpow_half_le_of_sq_le (eLpNorm_habHighPart_two_sq_le hτ F v)
  have T1 : ENNReal.ofReal τ * ‖∫ x, B x * uh x * conj (v x)‖ₑ ≤
      S5 * Lb * C13 * A3 * (Xu * Xv) := by
    calc ENNReal.ofReal τ * ‖∫ x, B x * uh x * conj (v x)‖ₑ
        ≤ ENNReal.ofReal τ * (eLpNorm B 3 volume * eLpNorm (⇑v) 6 volume * eLpNorm uh 2 volume) :=
          by gcongr; exact enorm_integral_mul_conj_le hBm huhm v.continuous.aestronglyMeasurable
      _ ≤ ENNReal.ofReal τ * ((Lb * A3) * (C13 * Xv) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xu)) := by
          gcongr
          exact h13 hτ F v
      _ = (ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * Lb * C13 * A3 *
            (Xu * Xv) := by ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T2 : ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vh x)‖ₑ ≤
      S5 * Lb * L * A3 * (Xu * Xv) := by
    calc ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vh x)‖ₑ
        ≤ ENNReal.ofReal τ * (eLpNorm B 3 volume * eLpNorm ul 6 volume * eLpNorm vh 2 volume) :=
          by gcongr; exact enorm_integral_mul_conj_le' hBm fu.1 hvhm
      _ ≤ ENNReal.ofReal τ * ((Lb * A3) * (L * Xu) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xv)) := by
          gcongr
          exact eLpNorm_habLowPart_six_le hτ F u
      _ = (ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * Lb * L * A3 *
            (Xu * Xv) := by ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T3 := habU1i_slob ha14 ha3 h1 h2 hs1 hτ8 F hA hA3 hD K u v
  rw [hsplit]
  calc ENNReal.ofReal τ * ‖(∫ x, B x * uh x * conj (v x)) + (∫ x, B x * ul x * conj (vh x)) +
        (∫ x, B x * ul x * conj (vl x))‖ₑ
      ≤ ENNReal.ofReal τ * ‖∫ x, B x * uh x * conj (v x)‖ₑ +
        ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vh x)‖ₑ +
        ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vl x)‖ₑ := by
        rw [← mul_add, ← mul_add]
        gcongr
        exact (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
    _ ≤ S5 * Lb * C13 * A3 * (Xu * Xv) + S5 * Lb * L * A3 * (Xu * Xv) +
        dyConst s a * (A3 + D3) * (Xu * Xv) := add_le_add (add_le_add T1 T2) T3
    _ ≤ S5 * Lb * C13 * A3 * (Xu * Xv) + S5 * Lb * L * A3 * (Xu * Xv) +
        dyConst s a * (A3 + D3) * (Xu * Xv) + S5 * Lb * (C13 + L) * D3 * (Xu * Xv) := le_self_add
    _ = _ := by ring

/-! ### MR3a: high frequencies of `A` drop out of the low–low term -/

theorem phase_add' (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, ← Complex.exp_add]; congr 1; push_cast; ring

theorem conj_phase (t : ℝ) : conj (phase t) = phase (-t) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

/-- **Triple Fubini**: `∫ A (𝓕⁻a) conj(𝓕⁻b) = ∫∫ a(η) conj b(ζ) 𝓕A(ζ − η)` for `A, a, b ∈ L¹`. -/
theorem integral_mul_fourierInv_conj {A a b : R3 → ℂ} (hA : Integrable A) (ha : Integrable a)
    (hb : Integrable b) :
    ∫ x, A x * 𝓕⁻ a x * conj (𝓕⁻ b x) =
      ∫ p : R3 × R3, a p.1 * conj (b p.2) * 𝓕 A (p.2 - p.1) := by
  set G : R3 → R3 × R3 → ℂ := fun x p =>
    phase (-inner ℝ x (p.2 - p.1)) * (A x * (a p.1 * conj (b p.2)))
  have hG : Integrable (Function.uncurry G) (volume.prod (volume.prod volume)) := by
    have h0 : Integrable (fun q : R3 × (R3 × R3) => A q.1 * (a q.2.1 * conj (b q.2.2)))
        (volume.prod (volume.prod volume)) := hA.mul_prod (ha.mul_prod
          (Complex.conjCLE.toContinuousLinearMap.integrable_comp hb))
    refine h0.bdd_mul (c := 1) ?_ ?_
    · exact (continuous_phase.comp (by fun_prop :
        Continuous fun q : R3 × (R3 × R3) => -inner ℝ q.1 (q.2.2 - q.2.1))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun q => (norm_phase _).le
  have h1 : ∀ x, A x * 𝓕⁻ a x * conj (𝓕⁻ b x) = ∫ p, G x p := by
    intro x
    rw [fourierInv_eq_phase, fourierInv_eq_phase, ← integral_conj, mul_assoc,
      ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [G, map_mul, conj_phase]
    rw [show -inner ℝ x (p.2 - p.1) = inner ℝ p.1 x + -inner ℝ p.2 x by
      rw [inner_sub_right, real_inner_comm x, real_inner_comm x]; ring, phase_add']
    ring
  have h2 : ∀ p : R3 × R3, ∫ x, G x p = a p.1 * conj (b p.2) * 𝓕 A (p.2 - p.1) := by
    intro p
    rw [fourier_eq_phase, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [G]; ring
  calc ∫ x, A x * 𝓕⁻ a x * conj (𝓕⁻ b x) = ∫ x, ∫ p, G x p :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ p, ∫ x, G x p := integral_integral_swap hG
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall h2)

theorem integrable_lpLow {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    Integrable (lpLow N A) := by
  have : lpLow N A = convolution (lpKer N) A (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext x; rw [lpLow_eq_conv hN hA, convolution_def]; rfl
  rw [this]; exact (integrable_lpKer hN).integrable_convolution _ hA

/-- `𝓕 (A_{≤N}) = b(·/N) 𝓕A` (Fourier inversion). -/
theorem fourier_lpLow {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    𝓕 (lpLow N A) = fun ξ => bumpF (N⁻¹ • ξ) * 𝓕 A ξ := by
  have hc : Continuous fun ξ : R3 => bumpF (N⁻¹ • ξ) * 𝓕 A ξ :=
    (contDiff_bumpF.continuous.comp (continuous_const_smul _)).mul
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hA)
  have hF : 𝓕 (fun ξ : R3 => bumpF (N⁻¹ • ξ) * 𝓕 A ξ) = fun x => lpLow N A (-x) := by
    funext x; rw [lpLow, Real.fourierInv_eq_fourier_neg, neg_neg]
  refine hc.fourier_fourierInv_eq (integrable_piece hN lpBump hA) ?_
  rw [hF]
  exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
    (integrable_lpLow hN hA)

/-- **MR3a (kill test)**: for `N ≥ τ`, `∫ A_{≤N} Q_l u conj(Q_l v) = ∫ A Q_l u conj(Q_l v)`. -/
theorem integral_lpLow_habLow_eq {τ N : ℝ} (hτ : 0 < τ) (hN : τ ≤ N) (F : HabFrame)
    {A : R3 → ℂ} (hA : Integrable A) (u v : 𝓢(R3, ℂ)) :
    ∫ x, lpLow N A x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x) =
      ∫ x, A x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x) := by
  have hN0 : 0 < N := hτ.trans_le hN
  have hS := measurableSet_habLow τ F
  have ha := ((𝓕 u : 𝓢(R3, ℂ)).integrable (μ := volume)).indicator hS
  have hb := ((𝓕 v : 𝓢(R3, ℂ)).integrable (μ := volume)).indicator hS
  simp only [habLowPart]
  rw [integral_mul_fourierInv_conj (integrable_lpLow hN0 hA) ha hb,
    integral_mul_fourierInv_conj hA ha hb, fourier_lpLow hN0 hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases h1 : p.1 ∈ habLow τ F
  · by_cases h2 : p.2 ∈ habLow τ F
    · have hd : ‖p.2 - p.1‖ ≤ N := by
        have := norm_sub_le p.2 p.1
        linarith [norm_le_of_mem_habLow hτ F h1, norm_le_of_mem_habLow hτ F h2]
      have hb1 : bumpF (N⁻¹ • (p.2 - p.1)) = 1 := by
        refine bumpF_eq_one ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN0.le)]
        exact (inv_mul_le_one₀ hN0).2 hd
      simp only [hb1, one_mul]
    · simp [Set.indicator_of_notMem h2]
  · simp [Set.indicator_of_notMem h1]

/-! ### MR2: gradient lift -/

open Real LineDeriv
open scoped ContDiff

/-- Fourier side of the lift: `b(ξ/τ) 𝓕(∂_e u)(ξ)`. -/
def gradLiftHat (τ : ℝ) (e : R3) (u : 𝓢(R3, ℂ)) : R3 → ℂ :=
  fun ξ => bumpF (τ⁻¹ • ξ) * (𝓕 (∂_{e} u) : 𝓢(R3, ℂ)) ξ

theorem contDiff_gradLiftHat (τ : ℝ) (e : R3) (u : 𝓢(R3, ℂ)) :
    ContDiff ℝ ∞ (gradLiftHat τ e u) :=
  (contDiff_bumpF.comp (contDiff_const_smul _)).mul ((𝓕 (∂_{e} u) : 𝓢(R3, ℂ)).smooth ⊤)

theorem hasCompactSupport_gradLiftHat {τ : ℝ} (hτ : 0 < τ) (e : R3) (u : 𝓢(R3, ℂ)) :
    HasCompactSupport (gradLiftHat τ e u) := by
  change HasCompactSupport ((fun ξ : R3 => bumpF (τ⁻¹ • ξ)) * ⇑(𝓕 (∂_{e} u) : 𝓢(R3, ℂ)))
  exact (hasCompactSupport_bumpF.comp_smul (inv_ne_zero hτ.ne')).mul_right

/-- **The gradient lift** `w = 𝓕⁻(b(·/τ) 𝓕(∂_e u))`: Schwartz, same low part as `∂_e u`,
`X(w) ≤ (4πτ‖e‖)² X(u)`. -/
def gradLift {τ : ℝ} (hτ : 0 < τ) (e : R3) (u : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  𝓕⁻ ((hasCompactSupport_gradLiftHat hτ e u).toSchwartzMap (contDiff_gradLiftHat τ e u))

theorem fourier_gradLift {τ : ℝ} (hτ : 0 < τ) (e : R3) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    (𝓕 (gradLift hτ e u) : 𝓢(R3, ℂ)) ξ = gradLiftHat τ e u ξ := by
  have h0 : (𝓕 (gradLift hτ e u) : 𝓢(R3, ℂ)) =
      (hasCompactSupport_gradLiftHat hτ e u).toSchwartzMap (contDiff_gradLiftHat τ e u) :=
    FourierTransform.fourier_fourierInv_eq _
  rw [h0]; rfl

theorem habLowPart_gradLift {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (e : R3) (u : 𝓢(R3, ℂ)) :
    habLowPart τ F (𝓕 (gradLift hτ e u) : 𝓢(R3, ℂ)) =
      habLowPart τ F (𝓕 (∂_{e} u) : 𝓢(R3, ℂ)) := by
  simp only [habLowPart]
  congr 1
  ext ξ
  by_cases h : ξ ∈ habLow τ F
  · rw [indicator_of_mem h, indicator_of_mem h, fourier_gradLift, gradLiftHat, bumpF_eq_one,
      one_mul]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le)]
    have := norm_le_of_mem_habLow hτ F h
    rw [inv_mul_le_iff₀ hτ]; linarith
  · rw [indicator_of_notMem h, indicator_of_notMem h]

theorem norm_gradLiftHat_le {τ : ℝ} (hτ : 0 < τ) (e : R3) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    ‖gradLiftHat τ e u ξ‖ ≤ 4 * π * τ * ‖e‖ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ := by
  have hp := Real.pi_pos
  have h0 := norm_nonneg ((𝓕 u : 𝓢(R3, ℂ)) ξ)
  by_cases h : 2 ≤ ‖τ⁻¹ • ξ‖
  · rw [gradLiftHat, bumpF_eq_zero h, zero_mul, norm_zero]; positivity
  have hξ : ‖ξ‖ ≤ 2 * τ := by
    rw [not_le, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le), inv_mul_lt_iff₀ hτ] at h
    linarith
  rw [gradLiftHat, norm_mul, fourier_lineDeriv_apply, norm_mul, norm_mul]
  have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [h2, Complex.norm_real, Real.norm_eq_abs]
  have hi : |inner ℝ ξ e| ≤ ‖ξ‖ * ‖e‖ := abs_real_inner_le_norm ξ e
  have hb := norm_bumpF_le (τ⁻¹ • ξ)
  have he := norm_nonneg e
  calc ‖bumpF (τ⁻¹ • ξ)‖ * (2 * π * |inner ℝ ξ e| * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖)
      ≤ 1 * (2 * π * (‖ξ‖ * ‖e‖) * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖) := by gcongr
    _ ≤ 1 * (2 * π * ((2 * τ) * ‖e‖) * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖) := by gcongr
    _ = _ := by ring

theorem habX_gradLift_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (e : R3) (u : 𝓢(R3, ℂ)) :
    habX τ F (1 / 2) (gradLift hτ e u) ≤
      ENNReal.ofReal ((4 * π * τ * ‖e‖) ^ 2) * habX τ F (1 / 2) u := by
  simp only [habX, habXHat]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [fourier_gradLift]
  have hn := norm_gradLiftHat_le hτ e u ξ
  have hsq : ‖gradLiftHat τ e u ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * π * τ * ‖e‖) ^ 2) * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  calc _ ≤ (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (2 * (1 / 2 : ℝ)) *
        (ENNReal.ofReal ((4 * π * τ * ‖e‖) ^ 2) * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2) :=
        mul_le_mul' le_rfl hsq
    _ = _ := by ring

theorem habX_gradLift_half_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (e : R3) (u : 𝓢(R3, ℂ)) :
    habX τ F (1 / 2) (gradLift hτ e u) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (4 * π * τ * ‖e‖) * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) := by
  have h := ENNReal.rpow_le_rpow (habX_gradLift_le hτ F e u) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hc : ENNReal.ofReal ((4 * π * τ * ‖e‖) ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (4 * π * τ * ‖e‖) := by
    have h0 : 0 ≤ 4 * π * τ * ‖e‖ := by have := Real.pi_pos; positivity
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul h0]
    norm_num
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hc] at h

/-! ### MR3: the `A·∇` term for the full `A` -/

/-- **Lemma U1(i), second half, one direction**:
`|∫ A (∂_e u) conj w| ≤ C ‖A‖_{W^{s,3}} X(u)^½ X(w)^½` for the full `A`
(all frequencies), uniformly in `τ ≥ 8` and the frame. -/
theorem habU1_grad {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (h1 : 1 - 2 * a < s)
    (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      MemLp A 3 → slobD s A ≠ ⊤ → ∀ (u w : 𝓢(R3, ℂ)),
      ‖∫ x, A x * (∂_{e} u) x * conj (w x)‖ₑ ≤
        C * (eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ)) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) := by
  obtain ⟨C13, hC13, h13⟩ := habLemma33_13
  set L := habLowConst
  set S5 := ENNReal.ofReal 5 ^ (1 / 2 : ℝ)
  set Kb := eLpNorm (habBernKer e : R3 → ℂ) 1 volume
  set R80 := ENNReal.ofReal (80 * ‖e‖ ^ 2) ^ (1 / 2 : ℝ)
  set P := ENNReal.ofReal (4 * π * ‖e‖)
  have hKb : Kb ≠ ⊤ := ((habBernKer e).memLp 1).eLpNorm_ne_top
  refine ⟨R80 * C13 + ENNReal.ofReal (1 / 2) * S5 * Kb * L + P * dyConst s a, ?_, ?_⟩
  · have hR : R80 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hS : S5 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hR hC13, ?_⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (dyConst_lt_top (by linarith) hs1).ne⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)
      hKb) habLowConst_ne_top
  intro τ hτ8 F A hA hA3 hD u w
  have hτ : 0 < τ := by linarith
  set du : 𝓢(R3, ℂ) := ∂_{e} u
  set dl := habLowPart τ F (𝓕 du : 𝓢(R3, ℂ))
  set dh := habHighPart τ F (𝓕 du : 𝓢(R3, ℂ))
  set wl := habLowPart τ F (𝓕 w : 𝓢(R3, ℂ))
  set wh := habHighPart τ F (𝓕 w : 𝓢(R3, ℂ))
  set Xu := habX τ F (1 / 2) u ^ (1 / 2 : ℝ)
  set Xw := habX τ F (1 / 2) w ^ (1 / 2 : ℝ)
  set A3 := eLpNorm A 3 volume
  set D3 := slobD s A ^ (1 / 3 : ℝ)
  have hAm : AEStronglyMeasurable A volume := hA.1
  have hA3f : A3 ≠ ⊤ := hA3.eLpNorm_ne_top
  have hS := measurableSet_habLow τ F
  have fd := habPiece_facts hτ F hS subset_rfl (𝓕 du : 𝓢(R3, ℂ))
  have fw := habPiece_facts hτ F hS subset_rfl (𝓕 w : 𝓢(R3, ℂ))
  have hdh2 : eLpNorm dh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 du : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 du : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have hwh2 : eLpNorm wh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 w : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 w : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have hdhm : AEStronglyMeasurable dh volume :=
    (continuous_habHighPart τ F du).aestronglyMeasurable
  have hwhm : AEStronglyMeasurable wh volume :=
    (continuous_habHighPart τ F w).aestronglyMeasurable
  have hw6 : eLpNorm (⇑w) 6 volume ≠ ⊤ := (w.memLp 6).eLpNorm_ne_top
  have hdl6 : eLpNorm dl 6 volume ≠ ⊤ := ne_top_of_le_ne_top (habK_ne_top _ _) fd.2.1
  have I1 : Integrable (fun x => A x * dh x * conj (w x)) :=
    integrable_mul_conj_of' hAm hA3f hdhm hdh2 w.continuous.aestronglyMeasurable hw6
  have I2 : Integrable (fun x => A x * dl x * conj (wh x)) :=
    integrable_mul_conj_of hAm hA3f fd.1 hdl6 hwhm hwh2
  have I3 : Integrable (fun x => A x * dl x * conj (wl x)) :=
    integrable_mul_conj_of hAm hA3f fd.1 hdl6 fw.1 fw.2.2
  have hsplit : ∫ x, A x * du x * conj (w x) = (∫ x, A x * dh x * conj (w x)) +
      (∫ x, A x * dl x * conj (wh x)) + (∫ x, A x * dl x * conj (wl x)) := by
    have I12 : Integrable (fun x => A x * dh x * conj (w x) + A x * dl x * conj (wh x)) :=
      I1.add I2
    rw [← integral_add I1 I2, ← integral_add I12 I3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have eu := habLowPart_add_habHighPart τ F du x
    have ev := habLowPart_add_habHighPart τ F w x
    dsimp only
    rw [← eu, ← ev, map_add]
    ring
  have T1 : ‖∫ x, A x * dh x * conj (w x)‖ₑ ≤ R80 * C13 * A3 * (Xu * Xw) := by
    calc ‖∫ x, A x * dh x * conj (w x)‖ₑ
        ≤ A3 * eLpNorm (⇑w) 6 volume * eLpNorm dh 2 volume :=
          enorm_integral_mul_conj_le hAm hdhm w.continuous.aestronglyMeasurable
      _ ≤ A3 * (C13 * Xw) * (R80 * Xu) := by
          gcongr
          · exact h13 hτ F w
          · exact rpow_half_le_of_sq_le (eLpNorm_habHighPart_deriv_two_sq_le hτ F u e)
      _ = _ := by ring
  have T2 : ‖∫ x, A x * dl x * conj (wh x)‖ₑ ≤
      ENNReal.ofReal (1 / 2) * S5 * Kb * L * A3 * (Xu * Xw) := by
    have hdl : eLpNorm dl 6 volume ≤ ENNReal.ofReal (τ / 2) * Kb * (L * Xu) :=
      (eLpNorm_habLowPart_deriv_six_le hτ F u e).trans
        (mul_le_mul' le_rfl (eLpNorm_habLowPart_six_le hτ F u))
    have hwh : eLpNorm wh 2 volume ≤ ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xw :=
      rpow_half_le_of_sq_le (eLpNorm_habHighPart_two_sq_le hτ F w)
    have hh : ENNReal.ofReal (τ / 2) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal τ := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    calc ‖∫ x, A x * dl x * conj (wh x)‖ₑ
        ≤ A3 * eLpNorm dl 6 volume * eLpNorm wh 2 volume :=
          enorm_integral_mul_conj_le' hAm fd.1 hwhm
      _ ≤ A3 * (ENNReal.ofReal (τ / 2) * Kb * (L * Xu)) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xw) := by gcongr
      _ = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal τ *
            ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * Kb * L * A3 * (Xu * Xw) := by
          rw [hh]; ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T3 : ‖∫ x, A x * dl x * conj (wl x)‖ₑ ≤ P * dyConst s a * (A3 + D3) * (Xu * Xw) := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt τ (by norm_num : (1 : ℝ) < 2)
    have e1 := integral_lpLow_habLow_eq hτ hK.le F hA du w
    have e2 := habLowPart_gradLift hτ F e u
    have hb := habU1i_slob ha14 ha3 h1 h2 hs1 hτ8 F hA hA3 hD K (gradLift hτ e u) w
    rw [e2, e1] at hb
    have hP : ENNReal.ofReal (4 * π * τ * ‖e‖) = ENNReal.ofReal τ * P := by
      rw [← ENNReal.ofReal_mul hτ.le]; ring_nf
    have hb' : ENNReal.ofReal τ * ‖∫ x, A x * dl x * conj (wl x)‖ₑ ≤
        ENNReal.ofReal τ * (P * dyConst s a * (A3 + D3) * (Xu * Xw)) := by
      refine hb.trans ?_
      calc dyConst s a * (A3 + D3) *
            (habX τ F (1 / 2) (gradLift hτ e u) ^ (1 / 2 : ℝ) * Xw)
          ≤ dyConst s a * (A3 + D3) * (ENNReal.ofReal (4 * π * τ * ‖e‖) * Xu * Xw) := by
            gcongr; exact habX_gradLift_half_le hτ F e u
        _ = _ := by rw [hP]; ring
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hτ) ENNReal.ofReal_ne_top).1 hb'
  rw [hsplit]
  calc ‖(∫ x, A x * dh x * conj (w x)) + (∫ x, A x * dl x * conj (wh x)) +
        (∫ x, A x * dl x * conj (wl x))‖ₑ
      ≤ ‖∫ x, A x * dh x * conj (w x)‖ₑ + ‖∫ x, A x * dl x * conj (wh x)‖ₑ +
        ‖∫ x, A x * dl x * conj (wl x)‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
    _ ≤ R80 * C13 * A3 * (Xu * Xw) + ENNReal.ofReal (1 / 2) * S5 * Kb * L * A3 * (Xu * Xw) +
        P * dyConst s a * (A3 + D3) * (Xu * Xw) := add_le_add (add_le_add T1 T2) T3
    _ ≤ R80 * C13 * A3 * (Xu * Xw) + ENNReal.ofReal (1 / 2) * S5 * Kb * L * A3 * (Xu * Xw) +
        P * dyConst s a * (A3 + D3) * (Xu * Xw) +
        (R80 * C13 + ENNReal.ofReal (1 / 2) * S5 * Kb * L) * D3 * (Xu * Xw) := le_self_add
    _ = _ := by ring

/-! ### Lemma U1(i) in MS0's `slobNorm` -/

theorem memLp_slobD_of_slobNorm {s : ℝ} {A : R3 → ℂ}
    (hS : UnboundedMagneticStability3D.slobNorm s A ≠ ⊤) : MemLp A 3 ∧ slobD s A ≠ ⊤ := by
  have hS' : eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ) ≠ ⊤ := hS
  refine ⟨memLp_iff.2 (ENNReal.add_ne_top.1 hS').1.lt_top, fun h => ?_⟩
  exact (ENNReal.add_ne_top.1 hS').2 (by rw [h, ENNReal.top_rpow_of_pos (by norm_num)])

/-- **Lemma U1(i), `A_{≤N}` part, MS0 norm**: `τ |⟨A_{≤2^K} u, v⟩| ≤ C ‖A‖_{W^{s,3}} X(u)^½ X(v)^½`
for Schwartz `u, v`, uniformly in `K`, `τ ≥ 8` and the frame. -/
theorem habU1_full_slobNorm {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      UnboundedMagneticStability3D.slobNorm s A ≠ ⊤ → ∀ (K : ℕ) (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, lpLow ((2 : ℝ) ^ K) A x * u x * conj (v x)‖ₑ ≤
        C * UnboundedMagneticStability3D.slobNorm s A *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := habU1_full ha14 ha3 h1 h2 hs1
  refine ⟨C, hC, fun hτ8 F A hA hS K u v => ?_⟩
  obtain ⟨hA3, hD⟩ := memLp_slobD_of_slobNorm hS
  exact hb hτ8 F hA hA3 hD K u v

/-- **Lemma U1(i), `A·∇` part, MS0 norm, all three directions with one constant**:
`|⟨A ∂_j u, w⟩| ≤ C ‖A‖_{W^{s,3}} X(u)^½ X(w)^½` for the full `A`. -/
theorem habU1_grad_slobNorm {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      UnboundedMagneticStability3D.slobNorm s A ≠ ⊤ → ∀ (j : Fin 3) (u w : 𝓢(R3, ℂ)),
      ‖∫ x, A x * (∂_{habE j} u) x * conj (w x)‖ₑ ≤
        C * UnboundedMagneticStability3D.slobNorm s A *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) := by
  choose C hC hb using fun j : Fin 3 => habU1_grad ha14 ha3 h1 h2 hs1 (habE j)
  refine ⟨∑ j, C j, ENNReal.sum_ne_top.2 fun j _ => hC j, fun hτ8 F A hA hS j u w => ?_⟩
  obtain ⟨hA3, hD⟩ := memLp_slobD_of_slobNorm hS
  refine (hb j hτ8 F hA hA3 hD u w).trans ?_
  gcongr
  · exact Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ j)
  · exact le_rfl

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
