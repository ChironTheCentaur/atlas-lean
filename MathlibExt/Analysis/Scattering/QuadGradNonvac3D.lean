/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradAssembly3D

/-!
# The data hypothesis can be met: `QGDataClose` for `P₁ = P₂ = 0`

Review fix F1 of #1419. With zero coefficients, `w = u₁ − u₂` is harmonic in `Q`, `C²` on `Q̄`
and zero on `∂Q`. Green's identity for `(w², 1)` gives `∫_Q |∇w|² = 0`, so `∇w = 0` on `Q̄` and
the Neumann data of `u₁` and `u₂` agree.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology MeasureTheory

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

lemma bForm_zeroCoeff (u : R3 → ℝ) (x : R3) : bForm zeroCoeff u x = 0 := by
  simp [bForm, zeroCoeff]

lemma pd_mul_self {w : R3 → ℝ} {y : R3} (hy : DifferentiableAt ℝ w y) (i : Fin 3) :
    pd i (fun z => w z * w z) y = 2 * w y * pd i w y := by
  simp only [pd]
  rw [fderiv_fun_mul hy hy]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma lap_mul_self {w : R3 → ℝ} (hw : ContDiffOn ℝ 2 w cubeQc) {x : R3} (hx : x ∈ cubeQ) :
    lap (fun z => w z * w z) x = 2 * ∑ i, pd i w x ^ 2 + 2 * w x * lap w x := by
  have hwx : ContDiffAt ℝ 2 w x := hw.contDiffAt (cubeQc_mem_nhds hx)
  have h1 := hwx.differentiableAt (by norm_num)
  have hev : ∀ i, pd i (fun z => w z * w z) =ᶠ[𝓝 x] fun y => 2 * w y * pd i w y := fun i => by
    filter_upwards [isOpen_cubeQ.mem_nhds hx] with y hy
    exact pd_mul_self ((hw.contDiffAt (cubeQc_mem_nhds hy)).differentiableAt (by norm_num)) i
  simp only [lap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpw := differentiableAt_pd hwx i
  have H : HasFDerivAt (fun y => 2 * w y * pd i w y)
      ((2 * w x) • fderiv ℝ (pd i w) x + pd i w x • ((2 : ℝ) • fderiv ℝ w x)) x :=
    (h1.hasFDerivAt.const_mul 2).mul hpw.hasFDerivAt
  change fderiv ℝ (pd i (fun z => w z * w z)) x (Pi.single i 1) = _
  rw [(hev i).fderiv_eq, H.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  change 2 * w x * pd i (pd i w) x + pd i w x * (2 * pd i w x) = _
  ring

lemma closure_cubeQ : closure cubeQ = cubeQc := by
  rw [cubeQ, closure_pi_set]
  simp only [cubeQc, closure_Ioo Real.pi_pos.ne]

lemma pdW_mul_self_of_zero {w : R3 → ℝ} (hw : ContDiffOn ℝ 2 w cubeQc) {y : R3}
    (hy : y ∈ cubeQc) (hy0 : w y = 0) (i : Fin 3) : pdW i (fun z => w z * w z) y = 0 := by
  have hd : DifferentiableWithinAt ℝ w cubeQc y :=
    (hw.differentiableOn (by norm_num)) y hy
  simp only [pdW]
  rw [fderivWithin_fun_mul (uniqueDiffOn_cubeQc y hy) hd hd]
  simp [hy0]

/-- **Energy identity, zero form.** A `C²(Q̄)` function harmonic in `Q` and zero on `∂Q` has
zero gradient on all of `Q̄` (one-sided derivatives on the faces). -/
theorem pdW_eq_zero_of_harmonic {w : R3 → ℝ} (hw : ContDiffOn ℝ 2 w cubeQc)
    (hΔ : ∀ x ∈ cubeQ, lapW w x = 0) (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0) :
    ∀ x ∈ cubeQc, ∀ i, pdW i w x = 0 := by
  set φ : R3 → ℝ := fun z => w z * w z
  have hφ : ContDiffOn ℝ 2 φ cubeQc := hw.mul hw
  have hG := green_cube hφ (contDiffOn_const (c := (1 : ℝ)))
  set F : R3 → ℝ := fun x => ∑ i, pdW i w x ^ 2
  have hFc : ContinuousOn F cubeQc :=
    continuousOn_finsetSum _ fun i _ => (continuousOn_pdW hw i).pow 2
  have hin : ∀ x ∈ cubeQ, lapW φ x * 1 - φ x * lapW (fun _ => (1 : ℝ)) x = 2 * F x := by
    intro x hx
    rw [lapW_eq_lap _ hx, lapW_eq_lap _ hx, lap_mul_self hw hx]
    have h0 : lap w x = 0 := by rw [← lapW_eq_lap _ hx]; exact hΔ x hx
    have h1 : lap (fun _ => (1 : ℝ)) x = 0 := by simp [lap, pd_const]
    rw [h0, h1]
    simp only [F, pdW_eq_pd _ _ hx]
    ring
  have hface : ∀ i : Fin 3, ∀ c : ℝ, c = 0 ∨ c = π → ∀ y ∈ Icc (0 : Fin 2 → ℝ) (fun _ => π),
      gFlux φ (fun _ => (1 : ℝ)) i (Fin.insertNth i c y) = 0 := by
    intro i c hc y hy
    have hcI : c ∈ Icc 0 π := by
      rcases hc with rfl | rfl
      · exact ⟨le_rfl, Real.pi_pos.le⟩
      · exact ⟨Real.pi_pos.le, le_rfl⟩
    have hm := insertNth_mem_cubeQc i hcI hy
    have h0 := hb _ ⟨hm, insertNth_not_mem_cubeQ i hc y⟩
    rw [gFlux, pdW_mul_self_of_zero hw hm h0]
    simp [φ, h0]
  rw [setIntegral_congr_fun isOpen_cubeQ.measurableSet hin] at hG
  have hR : ∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
      gFlux φ (fun _ => (1 : ℝ)) i (Fin.insertNth i π y)) -
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gFlux φ (fun _ => (1 : ℝ)) i
        (Fin.insertNth i 0 y)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [setIntegral_congr_fun measurableSet_Icc (hface i π (Or.inr rfl)),
      setIntegral_congr_fun measurableSet_Icc (hface i 0 (Or.inl rfl))]
    simp
  rw [hR, integral_const_mul] at hG
  have hI : ∫ x in cubeQ, F x = 0 := by linarith
  have hF0 : ∀ x ∈ cubeQ, F x = 0 := by
    intro x₀ hx₀
    have hnn : ∀ x, 0 ≤ F x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
    by_contra hne
    have hpos : 0 < F x₀ := lt_of_le_of_ne (hnn x₀) (Ne.symm hne)
    have hint : IntegrableOn F cubeQ :=
      (hFc.integrableOn_compact isCompact_cubeQc).mono_set cubeQ_subset_cubeQc
    have hU : IsOpen (cubeQ ∩ F ⁻¹' Ioi 0) :=
      (hFc.mono cubeQ_subset_cubeQc).isOpen_inter_preimage isOpen_cubeQ isOpen_Ioi
    have hμ : 0 < volume (cubeQ ∩ F ⁻¹' Ioi 0) := hU.measure_pos volume ⟨x₀, hx₀, hpos⟩
    have := (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hnn) hint).mpr (hμ.trans_le (measure_mono fun x hx =>
        ⟨ne_of_gt hx.2, hx.1⟩))
    linarith
  have hQ : ∀ i, EqOn (pdW i w) (fun _ => 0) cubeQ := fun i x hx => by
    have h := hF0 x hx
    have hle : pdW i w x ^ 2 ≤ F x :=
      Finset.single_le_sum (f := fun j => pdW j w x ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have : pdW i w x ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  intro x hx i
  exact (hQ i).of_subset_closure (continuousOn_pdW hw i) continuousOn_const
    cubeQ_subset_cubeQc (closure_cubeQ ▸ le_rfl) hx

/-- **F1.** The data hypothesis holds for `P₁ = P₂ = 0` at every `δ`: any two small
solutions of `−Δu = 0` with the same Dirichlet data have the same Neumann data. -/
theorem qgDataClose_zero (ρ₀ r₀ δ : ℝ) :
    QGDataClose ρ₀ r₀ δ zeroCoeff zeroCoeff := by
  intro v _ _ u₁ u₂ h₁ h₂
  set w : R3 → ℝ := fun x => u₁ x - u₂ x
  have hw : ContDiffOn ℝ 2 w cubeQc := h₁.1.sub h₂.1
  have hΔ : ∀ x ∈ cubeQ, lapW w x = 0 := fun x hx => by
    rw [lapW_sub h₁.1 h₂.1 hx]
    have e1 := h₁.2.1 x hx; have e2 := h₂.2.1 x hx
    rw [bForm_zeroCoeff] at e1 e2
    linarith
  have hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0 := fun x hx => by
    simp only [w, h₁.2.2.1 x hx, h₂.2.2.1 x hx, sub_self]
  have hz := pdW_eq_zero_of_harmonic hw hΔ hb
  have hface : ∀ i : Fin 3, ∀ c : ℝ, c ∈ Icc 0 π → ∀ y ∈ Icc (0 : Fin 2 → ℝ) (fun _ => π),
      pdW i w (Fin.insertNth i c y) ^ 2 = 0 := fun i c hc y hy => by
    rw [hz _ (insertNth_mem_cubeQc i hc hy) i]; ring
  have h0 : faceSq w = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [setIntegral_congr_fun measurableSet_Icc
        (hface i 0 ⟨le_rfl, Real.pi_pos.le⟩),
      setIntegral_congr_fun measurableSet_Icc (hface i π ⟨Real.pi_pos.le, le_rfl⟩)]
    simp
  rw [h0]; positivity

end MathlibExt.Analysis.Scattering.QuadGradForward3D
