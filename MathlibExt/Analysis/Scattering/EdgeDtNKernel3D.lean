/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module
public import MathlibExt.Analysis.Scattering.WeakDtNPairingContinuity3D
public import MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D

/-!
# The Laplace DtN map near a right-angle edge (AH106a adjacent-face Calderón, piece P3)

PARTIAL. This file collects the steps of P3 as they are proved.

* `abs_weakAnisoDtNPairing_sub_le_of_trace`: replacing Dirichlet data `G` by smooth data `u` whose
  trace differs from `G`'s by the trace of `Φ` changes the pairing by at most `K ‖Φ‖_{H¹} ‖H‖_{H¹}`.
* `norm_embH1_sq_le`: `‖Φ‖²_{H¹(Q_L)} ≤ |Q_L| (M₀² + 3 M₁²)` from pointwise bounds `|Φ| ≤ M₀`,
  `|∂ᵢΦ| ≤ M₁` on the cube.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.EdgeDtNKernel3D

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.WeakDtNPairingContinuity3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

section Generic

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
  (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c_min C_max A)

/-- **Data replacement**: if `u - Φ` and `G` have the same trace on `∂Q_L`, the pairings of `G`
and `u` differ by at most `C_max (C_max / c_min) ‖Φ‖ ‖H‖`. -/
theorem abs_weakAnisoDtNPairing_sub_le_of_trace {u Φ G : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hΦ : ContDiff ℝ 2 Φ) (hG : ContDiff ℝ 2 G)
    (htr : HasSameBdryTraceR L (u - Φ) G) (H : H1Box3 L) :
    |weakAnisoDtNPairing hL hc_min hA hE (embH1 L hL G (hG.of_le (by norm_num))) H -
        weakAnisoDtNPairing hL hc_min hA hE (embH1 L hL u (hu.of_le (by norm_num))) H| ≤
      C_max * (C_max / c_min) * ‖embH1 L hL Φ (hΦ.of_le (by norm_num))‖ * ‖H‖ := by
  have hmem := embH1_sub_mem_H10Box3_of_sameBdryTrace hL (hu.sub hΦ) hG htr
  have e1 := weakAnisoDtNPairing_congr_trace hL hc_min hA hE (h₁ := H) (h₂ := H) hmem
    (by simp)
  have e2 : embH1 L hL (fun x => u x - Φ x) (((hu.sub hΦ).of_le (by norm_num))) =
      embH1 L hL u (hu.of_le (by norm_num)) - embH1 L hL Φ (hΦ.of_le (by norm_num)) :=
    embH1_sub hL _ _
  rw [e2, weakAnisoDtNPairing_sub_left] at e1
  rw [← e1, sub_sub_cancel_left, abs_neg]
  exact abs_weakAnisoDtNPairing_le hL hc_min hA hE _ _

/-- **`H¹` norm from pointwise bounds** on the cube. -/
theorem norm_embH1_sq_le {Φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) {M₀ M₁ : ℝ}
    (h0 : ∀ x ∈ boxSetND b3 L, |Φ x| ≤ M₀) (h1 : ∀ x ∈ boxSetND b3 L, ∀ i, |gradVec Φ x i| ≤ M₁) :
    ‖embH1 L hL Φ hΦ‖ ^ 2 ≤ (μBox3 L).real Set.univ * (M₀ ^ 2 + 3 * M₁ ^ 2) := by
  rw [h1_norm_sq_eq, h1ValNormSq_embH1, h1GradNormSq_embH1]
  have hm := measurableSet_boxSetND b3 L
  have hpt : ∀ x ∈ boxSetND b3 L, (Φ x) ^ 2 + ∑ i : Fin 3, (gradVec Φ x i) ^ 2 ≤
      M₀ ^ 2 + 3 * M₁ ^ 2 := by
    intro x hx
    have a0 : (Φ x) ^ 2 ≤ M₀ ^ 2 := sq_le_sq' (abs_le.1 (h0 x hx)).1 (abs_le.1 (h0 x hx)).2
    have ai : ∀ i, (gradVec Φ x i) ^ 2 ≤ M₁ ^ 2 := fun i =>
      sq_le_sq' (abs_le.1 (h1 x hx i)).1 (abs_le.1 (h1 x hx i)).2
    rw [Fin.sum_univ_three]
    linarith [ai 0, ai 1, ai 2]
  have hc0 : Continuous fun x => (Φ x) ^ 2 := hΦ.continuous.pow 2
  have hc1 : Continuous fun x => ∑ i : Fin 3, (gradVec Φ x i) ^ 2 := by
    exact continuous_finsetSum _ fun i _ => (continuous_gradVec_coord_h1 hΦ i).pow 2
  have hi0 : IntegrableOn (fun x => (Φ x) ^ 2) (boxSetND b3 L) :=
    (hc0.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hi1 : IntegrableOn (fun x => ∑ i : Fin 3, (gradVec Φ x i) ^ 2) (boxSetND b3 L) :=
    (hc1.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  rw [← integral_add hi0 hi1]
  calc ∫ x in boxSetND b3 L, ((Φ x) ^ 2 + ∑ i : Fin 3, (gradVec Φ x i) ^ 2)
      ≤ ∫ _ in boxSetND b3 L, (M₀ ^ 2 + 3 * M₁ ^ 2) :=
        setIntegral_mono_on (hi0.add hi1) (integrableOn_const (by
          have h := measure_lt_top (μBox3 L) Set.univ
          rw [Measure.restrict_apply_univ] at h
          exact h.ne)) hm hpt
    _ = (μBox3 L).real Set.univ * (M₀ ^ 2 + 3 * M₁ ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Measure.real,
          Measure.restrict_apply_univ]

end Generic

section Face

open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D

/-- The face convolution `P_s * f`. -/
def faceConv (s : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ u, poisson2 s u * f (p - u)

theorem faceConv_eq_convolution (s : ℝ) (f : ℝ × ℝ → ℝ) :
    faceConv s f = convolution (poisson2 s) f (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext p; rw [convolution_mul]; rfl

theorem contDiff_faceConv {s : ℝ} (hs : 0 < s) {f : ℝ × ℝ → ℝ} (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (faceConv s f) := by
  rw [faceConv_eq_convolution]
  exact hfc.contDiff_convolution_right _ (integrable_poisson2 hs).locallyIntegrable hf

/-- A uniform error modulus for `P_s * f → 2π f`, for `C¹` compactly supported `f`. -/
theorem exists_faceConv_err {f : ℝ × ℝ → ℝ} (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ s, 0 < s → ∀ p, |faceConv s f p - 2 * Real.pi * f p| ≤ ε s := by
  obtain ⟨K, hK⟩ := hf.lipschitzWith_of_hasCompactSupport hfc one_ne_zero
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hM' : ∀ w, |f w| ≤ M := fun w => by simpa [Real.norm_eq_abs] using hM w
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  exact ⟨_, tendsto_poisson2_err hM0 K, fun s hs p => abs_poisson2_conv_sub_le hK hM' p hs⟩

/-- The face reflection as a continuous affine map: linear part `(v₁, v₂) ↦ (-v₁, v₂)`. -/
def reflLin : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_faceReflect (c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (faceReflect c) reflLin p := by
  have : faceReflect c = fun q => reflLin q + (2 * c, 0) := by
    funext q; simp [faceReflect, reflLin, sub_eq_neg_add]
  rw [this]
  exact reflLin.hasFDerivAt.add_const _

/-- The trace error on the Dirichlet face: `e_s = (P_s*g − (P_s*g)∘ρ)/2π − (g − g∘ρ)`. -/
def faceErr (s c : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (faceConv s g p - faceConv s g (faceReflect c p)) / (2 * Real.pi) -
    (g p - g (faceReflect c p))

theorem exists_faceErr_bound {g : ℝ × ℝ → ℝ} (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g)
    (c : ℝ) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ s, 0 < s → ∀ p, |faceErr s c g p| ≤ ε s := by
  obtain ⟨ε, hε, hb⟩ := exists_faceConv_err hgc hg
  refine ⟨fun s => (ε s + ε s) / (2 * Real.pi), by simpa using (hε.add hε).div_const _,
    fun s hs p => ?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have e : faceErr s c g p = ((faceConv s g p - 2 * Real.pi * g p) -
      (faceConv s g (faceReflect c p) - 2 * Real.pi * g (faceReflect c p))) / (2 * Real.pi) := by
    unfold faceErr; field_simp; ring
  rw [e, abs_div, abs_of_pos hpi]
  show _ ≤ (ε s + ε s) / (2 * Real.pi)
  gcongr
  exact (abs_sub _ _).trans (add_le_add (hb s hs p) (hb s hs _))

theorem fderiv_faceErr_apply {s : ℝ} (hs : 0 < s) {g : ℝ × ℝ → ℝ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (faceErr s c g) p v =
      (faceConv s (fun q => fderiv ℝ g q v) p -
          faceConv s (fun q => fderiv ℝ g q (reflLin v)) (faceReflect c p)) / (2 * Real.pi) -
        (fderiv ℝ g p v - fderiv ℝ g (faceReflect c p) (reflLin v)) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have hdc : Differentiable ℝ (faceConv s g) :=
    (contDiff_faceConv hs hgc hg).differentiable (by simp)
  have hdg : Differentiable ℝ g := hg1.differentiable one_ne_zero
  have hρ := hasFDerivAt_faceReflect c p
  have h1 := (hdc p).hasFDerivAt
  have h2 := (hdc (faceReflect c p)).hasFDerivAt.comp p hρ
  have h3 := (hdg p).hasFDerivAt
  have h4 := (hdg (faceReflect c p)).hasFDerivAt.comp p hρ
  have hfe : faceErr s c g = fun q => (2 * Real.pi)⁻¹ * (faceConv s g q -
      faceConv s g (faceReflect c q)) - (g q - g (faceReflect c q)) := by
    funext q; unfold faceErr; rw [div_eq_inv_mul]
  have h : HasFDerivAt (faceErr s c g)
      ((2 * Real.pi)⁻¹ • (fderiv ℝ (faceConv s g) p -
          (fderiv ℝ (faceConv s g) (faceReflect c p)).comp reflLin) -
        (fderiv ℝ g p - (fderiv ℝ g (faceReflect c p)).comp reflLin)) p := by
    rw [hfe]
    exact (((h1.sub h2).const_mul (2 * Real.pi)⁻¹)).sub (h3.sub h4)
  rw [h.fderiv]
  have e1 : ∀ q w, fderiv ℝ (faceConv s g) q w = faceConv s (fun q => fderiv ℝ g q w) q :=
    fun q w => fderiv_poisson2_conv_apply hs hgc hg1 q w
  simp [e1, ContinuousLinearMap.comp_apply, div_eq_mul_inv]
  ring

theorem exists_fderiv_faceErr_bound {g : ℝ × ℝ → ℝ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (v : ℝ × ℝ) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ s, 0 < s → ∀ p, |fderiv ℝ (faceErr s c g) p v| ≤ ε s := by
  have hD : ∀ w, HasCompactSupport (fun q => fderiv ℝ g q w) ∧
      ContDiff ℝ 1 (fun q => fderiv ℝ g q w) := fun w =>
    ⟨hgc.fderiv_apply (𝕜 := ℝ) w,
      ((hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)⟩
  obtain ⟨ε₁, hε₁, hb₁⟩ := exists_faceConv_err (hD v).1 (hD v).2
  obtain ⟨ε₂, hε₂, hb₂⟩ := exists_faceConv_err (hD (reflLin v)).1 (hD (reflLin v)).2
  refine ⟨fun s => (ε₁ s + ε₂ s) / (2 * Real.pi), by simpa using (hε₁.add hε₂).div_const _,
    fun s hs p => ?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [fderiv_faceErr_apply hs hgc hg]
  set A := faceConv s (fun q => fderiv ℝ g q v) p
  set B := faceConv s (fun q => fderiv ℝ g q (reflLin v)) (faceReflect c p)
  have e : (A - B) / (2 * Real.pi) - (fderiv ℝ g p v - fderiv ℝ g (faceReflect c p) (reflLin v)) =
      ((A - 2 * Real.pi * fderiv ℝ g p v) -
        (B - 2 * Real.pi * fderiv ℝ g (faceReflect c p) (reflLin v))) / (2 * Real.pi) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hpi]
  show _ ≤ (ε₁ s + ε₂ s) / (2 * Real.pi)
  gcongr
  exact (abs_sub _ _).trans (add_le_add (hb₁ s hs p) (hb₂ s hs _))

end Face

end MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
