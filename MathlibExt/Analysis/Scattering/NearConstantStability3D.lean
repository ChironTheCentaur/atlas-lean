/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCGOPairing3D
public import MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
public import MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
public import MathlibExt.Analysis.Scattering.NearConstantCGOBox3D

/-!
# Logarithmic stability near the identity, modulo gauge

Rung A4 (capstone) toward log stability for the anisotropic Calderón problem near the identity.

* `GaugeWithError`: the **named input** delivered by the gauge rung (A2): after a change of
  coordinates `D` that is the identity off `Q_{L+1/2}`, the perturbation `H = D_*(1 + P) - 1` is
  small in `C⁵`, vanishes off `Q_{L+1/2}`, is symmetric, has divergence `O(ε)` in Fourier form,
  and pairs weak solutions on `Q_{L+1}` with an error `O(ε)`, where `ε` bounds the DtN gap on `Q_L`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex

namespace MathlibExt.Analysis.Scattering.NearConstantStability3D
open scoped ENNReal ContDiff RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D
open MathlibExt.Analysis.Scattering.NearConstantCGOPairing3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
open MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantCGOBox3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Named input (rung A2, paper §1c, §2, §3).** For `P` small in `C¹⁸`, zero off `Q_L`, whose
weak DtN data are `ε`-close to those of `1` on `Q_L`, there is a coordinate change `D`, the
identity off `Q_{L+1/2}`, such that `H = D_*(1 + P) - 1` is `C⁵`-small, zero off `Q_{L+1/2}`,
symmetric, has `|κ · Ĥ(κ)| ≤ K ε |κ|`, and pairs weak `(1 + H)`-solutions `u` with weak harmonic `v` on
`Q_{L+1}` with an error: `|∫ H ∇u · ∇v| ≤ K ε ‖u‖ ‖v‖` (full `H¹(Q_{L+1})` norms). -/
def GaugeWithError (L : ℝ) (hL : 0 < L) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
      (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
      (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
      (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1),
      δ ≤ δ₀ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
      GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε →
      ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → D.F x = x) ∧
        ∃ H : R3 → Matrix (Fin 3) (Fin 3) ℝ,
          (∀ y, D.push (fun x => 1 + P x) y = 1 + H y) ∧
          MSmall 5 (K * δ) H ∧ (∀ y, y ∉ boxSetND b3 (L + 1 / 2) → H y = 0) ∧
          (∀ y, (H y).IsSymm) ∧
          (∀ (κ : R3) (k : Fin 3), ‖∑ i, (κ i : ℂ) * hatH H κ i k‖ ≤ K * ε * ‖κ‖) ∧
          ∀ u v : H1Box3 (L + 1),
            (∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
              h1AnisoBilin (L + 1) (fun x => 1 + H x) u e = 0) →
            (∀ e ∈ H10Box3 (L + 1) (pos_succ hL), h1AnisoBilin (L + 1) (fun _ => 1) v e = 0) →
            |h1AnisoBilin (L + 1) H u v| ≤ K * ε * ‖u‖ * ‖v‖

/-! ### Three frequency zones -/

section Split3

variable {F : R3 → ℂ} (hF2 : Integrable fun κ => ‖F κ‖ ^ 2)
  (hF5 : Integrable fun κ => ‖κ‖ ^ 5 * ‖F κ‖ ^ 2)

include hF2 hF5 in
/-- Very low frequencies (`|κ| < r₀`) from one bound, the middle range (`r₀ ≤ |κ| ≤ ρ`) from
another, high frequencies from the weighted norm. -/
theorem integral_norm_sq_split3 {r₀ ρ B₁ B₂ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ)
    (h1 : ∀ κ : R3, ‖κ‖ < r₀ → ‖F κ‖ ≤ B₁)
    (h2 : ∀ κ : R3, κ ≠ 0 → r₀ ≤ ‖κ‖ → ‖κ‖ ≤ ρ → ‖F κ‖ ≤ B₂) :
    ∫ κ, ‖F κ‖ ^ 2 ≤ B₁ ^ 2 * (r₀ ^ 3 * volume.real (Metric.closedBall (0 : R3) 1)) +
      B₂ ^ 2 * (ρ ^ 3 * volume.real (Metric.closedBall (0 : R3) 1)) +
        (∫ κ, ‖κ‖ ^ 5 * ‖F κ‖ ^ 2) / ρ ^ 5 := by
  have hind : ∀ r : ℝ, ∀ c : ℝ, Integrable ((Metric.closedBall (0 : R3) r).indicator fun _ => c) :=
    fun r c => (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have h := integral_mono_ae hF2 (((hind r₀ (B₁ ^ 2)).add (hind ρ (B₂ ^ 2))).add
    (hF5.div_const (ρ ^ 5))) (by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : R3))] with κ hκ
    simp only [Pi.add_apply]
    have h0 : 0 ≤ ‖κ‖ ^ 5 * ‖F κ‖ ^ 2 / ρ ^ 5 := by positivity
    have i1 : 0 ≤ (Metric.closedBall (0 : R3) r₀).indicator (fun _ => B₁ ^ 2) κ :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    have i2 : 0 ≤ (Metric.closedBall (0 : R3) ρ).indicator (fun _ => B₂ ^ 2) κ :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases hk1 : ‖κ‖ < r₀
    · rw [indicator_of_mem (by simpa using hk1.le)]
      have := pow_le_pow_left₀ (norm_nonneg _) (h1 κ hk1) 2
      linarith
    · by_cases hk : ‖κ‖ ≤ ρ
      · rw [indicator_of_mem (s := Metric.closedBall (0 : R3) ρ) (by simpa using hk)]
        have := pow_le_pow_left₀ (norm_nonneg _) (h2 κ hκ (not_lt.1 hk1) hk) 2
        linarith
      · have : ‖F κ‖ ^ 2 ≤ ‖κ‖ ^ 5 * ‖F κ‖ ^ 2 / ρ ^ 5 := by
          rw [le_div_iff₀ (by positivity), mul_comm]
          gcongr
          exact (not_le.1 hk).le
        linarith)
  refine h.trans_eq ?_
  have j1 : Integrable fun κ => (Metric.closedBall (0 : R3) r₀).indicator (fun _ => B₁ ^ 2) κ +
      (Metric.closedBall (0 : R3) ρ).indicator (fun _ => B₂ ^ 2) κ := (hind r₀ _).add (hind ρ _)
  have j2 : Integrable fun κ => ‖κ‖ ^ 5 * ‖F κ‖ ^ 2 / ρ ^ 5 := hF5.div_const _
  simp only [Pi.add_apply]
  rw [integral_add j1 j2, integral_add (hind r₀ _) (hind ρ _), integral_div,
    integral_indicator measurableSet_closedBall, integral_indicator measurableSet_closedBall,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.addHaar_real_closedBall' volume _ hr₀.le, Measure.addHaar_real_closedBall' volume _ hρ.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  ring

end Split3

/-! ### Pointwise bounds on `Ĥ` -/

theorem toReal_eLpNorm_sq {f : R3 → ℂ} (hf : MemLp f 2) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2]
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) := integral_nonneg fun _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Very low frequencies: `|Ĥ_ij(κ)|² ≤ |B_R| ∫ H_ij²`. -/
theorem norm_sq_hatH_le {R : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHc : ∀ i j, Continuous fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (κ : R3) (i j : Fin 3) :
    ‖hatH H κ i j‖ ^ 2 ≤ volume.real (Metric.closedBall (0 : R3) R) * ∫ x, (H x i j) ^ 2 := by
  set f : R3 → ℂ := fun x => (H x i j : ℂ)
  have hfc : Continuous f := continuous_ofReal.comp (hHc i j)
  have hfs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by simp [f, hHs x hx]
  have hf2 : MemLp f 2 := hfc.memLp_of_hasCompactSupport hfs
  set Bl := Metric.closedBall (0 : R3) R
  have : IsFiniteMeasure (volume.restrict Bl) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  set g : R3 → ℂ := Bl.indicator fun x => ew (cvec 0 (-κ)) x
  have hg2 : MemLp g 2 :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
      (MemLp.of_bound (contDiff_ew _).continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x => (norm_ew_imag (-κ) x).le))
  have e1 : hatH H κ i j = ∫ x, f x * g x := by
    simp only [hatH, Matrix.of_apply]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Bl
    · simp [g, indicator_of_mem hx, f]
    · simp [g, indicator_of_notMem hx, f, hHs x hx]
  have e2 : ∫ x, ‖g x‖ ^ 2 = volume.real Bl := by
    rw [← integral_indicator_one measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Bl
    · simp only [g]; rw [indicator_of_mem hx, indicator_of_mem hx]; simp [norm_ew_imag]
    · simp only [g]; rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  have e3 : ∫ x, ‖f x‖ ^ 2 = ∫ x, (H x i j) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x => by simp [f, sq_abs])
  rw [e1]
  have h := norm_integral_mul_le hf2 hg2
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, toReal_eLpNorm_sq hf2, toReal_eLpNorm_sq hg2, e2, e3] at h'
  linarith

set_option maxHeartbeats 400000 in
/-- The middle frequencies `r₀ ≤ |κ| ≤ ρ`: approximate Fourier identity (`frameValues_of_transfer`)
plus matrix recovery with the divergence error (`entries_le_of_frames_div`). -/
theorem norm_hatH_le_mid {R δ B β Y r₀ ρ : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHc : ∀ i j, Continuous fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) (hR : 0 < R) (hsym : ∀ x, (H x).IsSymm) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (htr : TransferLe (Metric.closedBall 0 R) (Metric.closedBall 0 R) (Metric.closedBall 0 R) H B)
    (hdv : ∀ (κ : R3) (j : Fin 3), ‖∑ i, (κ i : ℂ) * hatH H κ i j‖ ≤ β * ‖κ‖)
    (hY : ∫ x, frobSq (H x) = Y) (hr₀ : 0 < r₀) (hρ1 : 1 ≤ ρ)
    (hsm : (1 + ρ * (2 * R + 1) / Real.pi) * δ ≤ 1 / 4) {κ : R3} (hκ : κ ≠ 0)
    (h1 : r₀ ≤ ‖κ‖) (h2 : ‖κ‖ ≤ ρ) (i j : Fin 3) :
    ‖hatH H κ i j‖ ≤ 44 * (1 + (2 * R + 1) / Real.pi) * ρ * Y +
      (22 * volume.real (Metric.closedBall (0 : R3) R) * B * (1 + (r₀ ^ 2)⁻¹) + 500 * β) *
        Real.exp (2 * R * ρ) := by
  have hk : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  set k := ‖κ‖ with hk_def
  set ℓ := 2 * R + 1
  have hpi := Real.pi_pos
  have hℓ : 0 < ℓ := by positivity
  have hs2 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hk2 : k / √2 ≤ ρ := (div_le_self hk.le hs2).trans h2
  have hK1 : 1 + k / √2 * ℓ / Real.pi ≤ 1 + ρ * ℓ / Real.pi := by gcongr
  have hsmall : (1 + k / √2 * ℓ / Real.pi) * δ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hK1 hδ).trans hsm
  have hHm : ∀ i j, Measurable fun x => H x i j := fun i j => (hHc i j).measurable
  have hP := frameValues_of_transfer hHm hHs hHb hδ hR subset_rfl subset_rfl subset_rfl
    measurableSet_closedBall measurableSet_closedBall hB htr hκ hsmall
  have hs := hatH_symm hsym κ
  have key := entries_le_of_frames_div hs hκ hβ (fun j => hdv κ j) hP i j
  rw [hY] at key
  set V := volume.real (Metric.closedBall (0 : R3) R)
  have hV : 0 ≤ V := measureReal_nonneg
  have hY0 : 0 ≤ Y := hY ▸ integral_nonneg fun x => by unfold frobSq; positivity
  have hK2 : 1 + ρ * ℓ / Real.pi ≤ (1 + ℓ / Real.pi) * ρ := by
    have : ρ * ℓ / Real.pi = ℓ / Real.pi * ρ := by ring
    rw [this]; nlinarith [div_pos hℓ hpi]
  have hq : (1 + k ^ 2) / k ^ 2 ≤ 1 + (r₀ ^ 2)⁻¹ := by
    rw [add_div, div_self (by positivity), add_comm, one_div]
    gcongr
  have he : Real.exp (2 * R * k) ≤ Real.exp (2 * R * ρ) := by gcongr
  have he1 : 1 ≤ Real.exp (2 * R * ρ) := Real.one_le_exp (by positivity)
  have hE1 : 4 * (1 + k / √2 * ℓ / Real.pi) * Y ≤ 4 * ((1 + ℓ / Real.pi) * ρ) * Y := by
    gcongr; exact hK1.trans hK2
  have hE2 : 2 * V * B * (1 + k ^ 2) / k ^ 2 * Real.exp (2 * R * k) ≤
      2 * V * B * (1 + (r₀ ^ 2)⁻¹) * Real.exp (2 * R * ρ) := by
    have : 2 * V * B * (1 + k ^ 2) / k ^ 2 = 2 * V * B * ((1 + k ^ 2) / k ^ 2) := by ring
    rw [this]
    gcongr
  have hβe : β ≤ β * Real.exp (2 * R * ρ) := le_mul_of_one_le_right hβ he1
  refine key.trans ?_
  nlinarith [hE1, hE2, hβe]

end MathlibExt.Analysis.Scattering.NearConstantStability3D
