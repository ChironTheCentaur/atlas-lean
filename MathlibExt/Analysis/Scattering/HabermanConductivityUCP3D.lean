/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanRoughUCP3D
public import MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
public import MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D

/-!
# Unique continuation for `div (γ ∇u) = 0`, `γ ∈ W^{1,3}(ℝ³)`

For `γ = g²` and a weak solution `u ∈ H¹_loc` of `div (γ ∇u) = 0`, the function `v = g u` solves
`-Δv + (div a + ‖a‖²) v = 0` with `a = ∇ log g ∈ L³`. So unique continuation passes from
`HabermanRoughUCP3D` to the conductivity equation.

## Main results (0 hypotheses)

* `memLp_six_of_weakGrad`: Sobolev, `H¹ ⊂ L⁶`, for real functions with compact support.
* `habLocSol_of_cond`: `v = g u` solves the Schrödinger form.
* `unique_continuation_conductivity`: `u = 0` near one point of a preconnected open set gives
  `u = 0` a.e. on the set.
* `gradient_continuation_conductivity`: `∇u = 0` near one point gives `∇u = 0` a.e. on the set.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D

open MeasureTheory Filter Topology Metric Set Real
open scoped ENNReal NNReal Pointwise

open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
open MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D
open MathlibExt.Analysis.Scattering.HabermanLocalSource3D
open MathlibExt.Analysis.Scattering.HabermanCapVanishing3D
open MathlibExt.Analysis.Scattering.HabermanKelvin3D
open MathlibExt.Analysis.Scattering.HabermanRoughUCP3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Sobolev -/

/-- **Sobolev**: `u, ∇u ∈ L²` with compact support gives `u ∈ L⁶`. -/
theorem memLp_six_of_weakGrad {u : R3 → ℝ} {du : R3 → R3} (hu : MemLp u 2 volume)
    (hdu : MemLp du 2 volume) (huc : HasCompactSupport u) (hw : HasWeakGrad u du) :
    MemLp u 6 volume := by
  have hul := hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hdul := hdu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  set C : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) 2
  have hsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (molT (bumpSeq n) u) := fun n =>
    contDiff_molT _ hul
  have hev : ∀ᶠ n in atTop, eLpNorm (molT (bumpSeq n) u) 6 volume ≤
      C * (1 + eLpNorm du 2 volume) := by
    filter_upwards [(tendsto_lintegral_molG_sub hdu).eventually (gt_mem_nhds zero_lt_one),
      eventually_memLp_molG hdu] with n hn hnG
    have hgns := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure R3)) (F := ℝ)
      ((hsm n).of_le (by simp)) (hasCompactSupport_molT (bumpSeq n) huc)
      (p := 2) (p' := 6) (by norm_num) (by rw [finrank_euclideanSpace_fin]; norm_num)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    have e1 : eLpNorm (fderiv ℝ (molT (bumpSeq n) u)) 2 volume =
        eLpNorm (molG (bumpSeq n) du) 2 volume := by
      refine eLpNorm_congr_norm_ae
        ((hsm n).continuous_fderiv (by simp)).aestronglyMeasurable hnG.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [← gradient_molT hul hdul hw n x, gradient, LinearIsometryEquiv.norm_map]
    have hd := hnG.sub hdu
    have e2 : eLpNorm (molG (bumpSeq n) du - du) 2 volume ≤ 1 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hd.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
      exact ENNReal.rpow_le_one hn.le (by norm_num)
    have e3 : eLpNorm (molG (bumpSeq n) du) 2 volume ≤ 1 + eLpNorm du 2 volume := by
      calc eLpNorm (molG (bumpSeq n) du) 2 volume
          = eLpNorm ((molG (bumpSeq n) du - du) + du) 2 volume := by rw [sub_add_cancel]
        _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans (by gcongr)
    refine hgns.trans (mul_le_mul_right ?_ _)
    exact_mod_cast e1.le.trans e3
  have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6)
    (fun n => (hsm n).continuous.aestronglyMeasurable) u hu.aestronglyMeasurable
    (ae_tendsto_molT hul)
  refine (hfat.trans (liminf_le_of_frequently_le' hev.frequently)).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hdu.eLpNorm_lt_top⟩)

/-- `u a ∈ L²_loc` for `u ∈ H¹_loc`, `a ∈ L³`. -/
theorem memL2LocV_smul {u : R3 → ℝ} {du : R3 → R3} (hu : MemL2Loc u) (hdu : MemL2LocV du)
    (hw : HasWeakGrad u du) {a : R3 → R3} (ha3 : MemLp a 3 volume) :
    MemL2LocV fun x => u x • a x := by
  intro ψ hψ hψc
  obtain ⟨R, hR⟩ := hψc.isBounded.subset_closedBall (0 : R3)
  let b : ContDiffBump (0 : R3) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  have hul := MemL2Loc.locallyIntegrable hu
  have hdul := MemL2LocV.locallyIntegrable hdu
  have hbu : MemLp (fun x => b x * u x) 2 volume :=
    (hu b b.continuous b.hasCompactSupport).ae_eq (Eventually.of_forall fun x => mul_comm _ _)
  have hg := continuous_gradient_of_contDiff (b.contDiff (n := (⊤ : ℕ∞)))
  have hgc := hasCompactSupport_gradient b.hasCompactSupport
  have h2 : MemLp (fun x => u x • gradient b x) 2 volume := by
    refine (hu (fun x => ‖gradient b x‖) hg.norm hgc.norm).mono
      (hul.aestronglyMeasurable.smul hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_mul, norm_norm]
  have h6 := memLp_six_of_weakGrad hbu
    ((hdu b b.continuous b.hasCompactSupport).add h2) b.hasCompactSupport.mul_right
    (hasWeakGrad_smooth_mul b.contDiff hul hdul hw)
  have h3 := HabermanCGOSobolev3D.memLp_two_smul_of_six h6 ha3
  obtain ⟨K, hK⟩ := hψ.bounded_above_of_compact_support hψc
  refine h3.of_le_mul (c := K) (hψ.aestronglyMeasurable.smul
    (hul.aestronglyMeasurable.smul ha3.aestronglyMeasurable)) (Eventually.of_forall fun x => ?_)
  by_cases hx : ψ x = 0
  · rw [hx, zero_smul, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hK 0)) (norm_nonneg _)
  · have : b x = 1 := b.one_of_mem_closedBall
      (closedBall_subset_closedBall (le_max_left _ _) (hR (subset_tsupport _ hx)))
    rw [this, one_mul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

/-! ## Section 2: the conductivity equation -/

/-- `u ∈ H¹_loc(ℝ³)` solves `div (γ ∇u) = 0` weakly in `G`. -/
structure CondLocSol (G : Set R3) (γ u : R3 → ℝ) (du : R3 → R3) : Prop where
  u2 : MemL2Loc u
  du2 : MemL2LocV du
  weak : HasWeakGrad u du
  eq : ∀ φ : R3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ G → ∫ x, γ x * inner ℝ (du x) (gradient φ x) = 0

/-- The equation holds for `H¹` tests with compact support in `G`. -/
theorem CondLocSol.apply_weak {G : Set R3} {γ u : R3 → ℝ} {du : R3 → R3}
    (hs : CondLocSol G γ u du) (hG : IsOpen G) (hγm : AEStronglyMeasurable γ volume) {C : ℝ}
    (hγ : ∀ x, |γ x| ≤ C) {ψ : R3 → ℝ} {dψ : R3 → R3} (hψ : MemLp ψ 2 volume)
    (hψc : HasCompactSupport ψ) (hψG : tsupport ψ ⊆ G) (hdψ : MemLp dψ 2 volume)
    (hdψc : HasCompactSupport dψ) (hw : HasWeakGrad ψ dψ) :
    ∫ x, γ x * inner ℝ (du x) (dψ x) = 0 := by
  have hψl := hψ.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hdψl := hdψ.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  set K : Set R3 := closedBall (0 : R3) 1 + tsupport dψ
  have hK : IsCompact K := (isCompact_closedBall 0 1).add hdψc
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff hK
  have hA : MemLp (fun x => χ x • (γ x • du x)) 2 volume :=
    MemL2LocV.bdd_smul hs.du2 hγm hγ χ hχ hχc
  have hpt : ∀ w : R3 → R3, (∀ x, x ∉ K → w x = 0) →
      ∫ x, γ x * inner ℝ (du x) (w x) = ∫ x, inner ℝ (w x) (χ x • (γ x • du x)) := by
    intro w hw0
    congr 1; funext x
    by_cases hx : x ∈ K
    · rw [hχK x hx, one_smul, real_inner_smul_right, real_inner_comm]
    · rw [hw0 x hx, inner_zero_left, inner_zero_right, mul_zero]
  rw [hpt dψ fun x hx => image_eq_zero_of_notMem_tsupport fun h =>
    hx (tsupport_subset_closedBall_add _ h)]
  refine tendsto_nhds_unique (tendsto_integral_inner_molG hA hdψ)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_tsupport_molT_subset hψc hG hψG] with n hn
  have h := hs.eq _ (contDiff_molT (bumpSeq n) hψl) (hasCompactSupport_molT _ hψc) hn
  simp only [gradient_molT hψl hdψl hw n] at h
  rw [hpt _ fun x hx => by by_contra hne; exact hx (support_molG_subset dψ n hne)] at h
  exact h.symm

/-- **The Liouville transform**: `v = g u` solves `-Δv + (div a + ‖a‖²) v = 0`. -/
theorem habLocSol_of_cond {G : Set R3} (hG : IsOpen G) {c₀ c C : ℝ} {g₀ : R3 → ℝ}
    {dg₀ a : R3 → R3} (hC : HabCond c₀ c C g₀ dg₀ a) (ha2 : MemLp a 2 volume)
    (ha3 : MemLp a 3 volume) {u : R3 → ℝ} {du : R3 → R3}
    (hs : CondLocSol G (fun x => (c₀ + g₀ x) ^ 2) u du) :
    HabLocSol G a (fun _ => 0) (fun x => (c₀ + g₀ x) * u x)
      (fun x => (c₀ + g₀ x) • du x + u x • dg₀ x) := by
  have hua := memL2LocV_smul hs.u2 hs.du2 hs.weak ha3
  have hv : MemL2Loc fun x => (c₀ + g₀ x) * u x := MemL2Loc.bdd_mul hs.u2 hC.aesm hC.abs_le
  have hgua : MemL2LocV fun x => (c₀ + g₀ x) • (u x • a x) :=
    MemL2LocV.bdd_smul hua hC.aesm hC.abs_le
  have hva : MemL2LocV fun x => ((c₀ + g₀ x) * u x) • a x := by
    simpa only [mul_smul] using hgua
  have hdv : MemL2LocV fun x => (c₀ + g₀ x) • du x + u x • dg₀ x := by
    have h := MemL2LocV.add (MemL2LocV.bdd_smul hs.du2 hC.aesm hC.abs_le) hgua
    convert h using 3 with x
    rw [hC.dg_eq x, smul_comm]
  have ha := memL2LocV_of_memLp ha2
  refine
    { lv := MemL2Loc.locallyIntegrable hv
      ldv := MemL2LocV.locallyIntegrable hdv
      v2 := hv
      dv2 := hdv
      va2 := hva
      laa := (locallyIntegrable_inner_of_memL2LocV hva ha).congr
        (Eventually.of_forall fun x => ?_)
      ldva := locallyIntegrable_inner_of_memL2LocV hdv ha
      lva := MemL2LocV.locallyIntegrable hva
      lf := locallyIntegrable_const 0
      weak := hasWeakGrad_const_add_mul c₀ hC.mem hC.dmem hC.wg hs.u2
        (MemL2LocV.inner_const hs.du2) hs.weak
      eq := fun φ hφ hφc hφG => ?_ }
  · simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  -- the test function `φ / g`
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hg := continuous_gradient_of_contDiff hφ
  have hgc := hasCompactSupport_gradient hφc
  have hgL : MemLp (gradient φ) 2 volume := hg.memLp_of_hasCompactSupport hgc
  have hinvm : AEStronglyMeasurable (fun x => (c₀ + g₀ x)⁻¹) volume := hC.aesm.inv₀
  have hinvb := habCond_inv_abs_le hC
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hψ : MemLp (fun x => (c₀ + g₀ x)⁻¹ * φ x) 2 volume :=
    hφ2.of_le_mul (c := c⁻¹) (hinvm.mul hφ2.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hinvb x) (norm_nonneg _))
  have hψw := hasWeakGrad_inv_mul hC.c0 hC.pos hC.mem hC.dmem hC.wg hC.low
    (MemLp.memL2Loc hφ2) (fun e => MemLp.memL2Loc (memLp_inner_const hgL e))
    (hasWeakGrad_of_C1 (hφ.of_le (by simp)) hφc)
  have hψc : HasCompactSupport fun x => (c₀ + g₀ x)⁻¹ * φ x := hφc.mul_left
  have hψs : tsupport (fun x => (c₀ + g₀ x)⁻¹ * φ x) ⊆ tsupport φ :=
    closure_mono (Function.support_mul_subset_right _ _)
  have hdψ : MemLp (fun x => (c₀ + g₀ x)⁻¹ • gradient φ x -
      (φ x * ((c₀ + g₀ x) ^ 2)⁻¹) • dg₀ x) 2 volume := by
    refine MemLp.sub ?_ ?_
    · exact hgL.of_le_mul (c := c⁻¹) (hinvm.smul hgL.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hinvb x) (norm_nonneg _))
    · refine hC.dmem.of_le_mul (c := M * (c⁻¹) ^ 2)
        ((hφ.continuous.aestronglyMeasurable.mul (hC.aesm.pow 2).inv₀).smul
          hC.dmem.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_smul, norm_mul, ← inv_pow, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul (hM x) (pow_le_pow_left₀ (norm_nonneg _) (hinvb x) 2)
        (by positivity) ((norm_nonneg _).trans (hM x))
  have hdψc : HasCompactSupport (fun x => (c₀ + g₀ x)⁻¹ • gradient φ x -
      (φ x * ((c₀ + g₀ x) ^ 2)⁻¹) • dg₀ x) :=
    hφc.mono' fun x hx => by
      by_contra h
      exact hx (by simp [image_eq_zero_of_notMem_tsupport h, gradient_of_notMem_tsupport h])
  have h := hs.apply_weak hG (hC.aesm.pow 2) (C := C ^ 2) (fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC.abs_le x) 2) hψ hψc
    (hψs.trans hφG) hdψ hdψc hψw
  simp only [zero_mul, integral_zero]
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have hp := (hC.pos_at x).ne'
  rw [hC.dg_eq x]
  simp only [inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (gradient φ x) (a x)]
  field_simp
  ring

/-! ## Section 3: unique continuation -/

section UCP

variable {γ : R3 → ℝ} {dγ : R3 → R3} {c C R : ℝ}

/-- **Unique continuation for `div (γ ∇u) = 0`, `γ ∈ W^{1,3}`.** -/
theorem unique_continuation_conductivity (hγ : HabConductivityW13 γ dγ c C R) {G : Set R3}
    (hG : IsOpen G) (hconn : IsPreconnected G) {u : R3 → ℝ} {du : R3 → R3}
    (hs : CondLocSol G γ u du) {q : R3} (hqG : q ∈ G) {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ᵐ x ∂volume, x ∈ ball q ρ → u x = 0) :
    ∀ᵐ x ∂volume, x ∈ G → u x = 0 := by
  have hC := hγ.habCond
  have e : ∀ x, (1 + (Real.exp (habF γ x) - 1)) ^ 2 = γ x := fun x => by
    rw [add_sub_cancel, ← Real.exp_nat_mul, hγ.exp_two_habF x]; push_cast; rfl
  have hs' : CondLocSol G (fun x => (1 + (Real.exp (habF γ x) - 1)) ^ 2) u du := by
    simpa only [e] using hs
  have hL := habLocSol_of_cond hG hC (hγ.memLp_habA (by norm_num)) hγ.memLp_habA_three hs'
  have h := unique_continuation_rough hG hconn hγ.measurable_habA hγ.memLp_habA_three
    (hasCompactSupport_of_out hγ.habA_out) hL hqG hρ
    (hz.mono fun x hx hxb => by rw [hx hxb, mul_zero])
  filter_upwards [h] with x hx hxG
  exact (mul_eq_zero.1 (hx hxG)).resolve_left (hC.pos_at x).ne'

/-- A function whose weak gradient vanishes on a ball is constant on the concentric half ball. -/
theorem const_of_weakGrad_zero {u : R3 → ℝ} {du : R3 → R3} (hu : LocallyIntegrable u volume)
    (hdu : LocallyIntegrable du volume) (hw : HasWeakGrad u du) {q : R3} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ᵐ x ∂volume, x ∈ ball q ρ → du x = 0) :
    ∃ k : ℝ, ∀ᵐ x ∂volume, x ∈ ball q (ρ / 2) → u x = k := by
  have hB : (volume : Measure R3) (ball q (ρ / 2)) ≠ 0 :=
    (measure_ball_pos volume q (by linarith)).ne'
  have hlim := ae_tendsto_molT hu
  obtain ⟨x₀, hx₀, hx₀l⟩ : ∃ x₀ ∈ ball q (ρ / 2),
      Tendsto (fun n => molT (bumpSeq n) u x₀) atTop (𝓝 (u x₀)) := by
    by_contra hcon
    push Not at hcon
    exact hB (measure_mono_null (fun x hx => hcon x hx) hlim)
  refine ⟨u x₀, hlim.mono fun x hx hxb => tendsto_nhds_unique hx (hx₀l.congr' ?_)⟩
  filter_upwards [tendsto_bumpSeq_rOut.eventually (gt_mem_nhds (by linarith : 0 < ρ / 2))] with n hn
  have hgr : ∀ y ∈ ball q (ρ / 2), fderiv ℝ (molT (bumpSeq n) u) y = 0 := by
    intro y hy
    have h1 : molG (bumpSeq n) du y = 0 := by
      rw [molG, convolution_def]
      have hz' := ((Measure.measurePreserving_sub_left (volume : Measure R3) y)
        |>.quasiMeasurePreserving).ae hz
      refine integral_eq_zero_of_ae (hz'.mono fun t ht => ?_)
      by_cases htb : t ∈ ball (0 : R3) (bumpSeq n).rOut
      · have : du (y - t) = 0 := ht (by
          rw [mem_ball, dist_eq_norm] at *
          rw [sub_zero] at htb
          calc ‖y - t - q‖ = ‖(y - q) - t‖ := by congr 1; abel
            _ ≤ ‖y - q‖ + ‖t‖ := norm_sub_le _ _
            _ < ρ := by linarith)
        simp [this]
      · have : (bumpSeq n).normed volume t = 0 := by
          by_contra hne
          exact htb ((bumpSeq n).support_normed_eq (μ := (volume : Measure R3)) ▸
            Function.mem_support.2 hne)
        simp [this]
    rw [← gradient_molT hu hdu hw n y, gradient] at h1
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h1
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball q (ρ / 2)).isPreconnected
    ((contDiff_molT (bumpSeq n) hu).differentiable (by simp)).differentiableOn hgr hx₀ hxb

/-- **Unique continuation for gradients**: `∇u = 0` near one point gives `∇u = 0` a.e. on the
set. This is the form the Runge argument uses. -/
theorem gradient_continuation_conductivity (hγ : HabConductivityW13 γ dγ c C R) {G : Set R3}
    (hG : IsOpen G) (hconn : IsPreconnected G) {u : R3 → ℝ} {du : R3 → R3}
    (hs : CondLocSol G γ u du) {q : R3} (hqG : q ∈ G) {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ᵐ x ∂volume, x ∈ ball q ρ → du x = 0) :
    ∃ k : ℝ, (∀ᵐ x ∂volume, x ∈ G → u x = k) ∧ ∀ᵐ x ∂volume, x ∈ G → du x = 0 := by
  have hul := MemL2Loc.locallyIntegrable hs.u2
  have hdul := MemL2LocV.locallyIntegrable hs.du2
  obtain ⟨k, hk⟩ := const_of_weakGrad_zero hul hdul hs.weak hρ hz
  have hw' : HasWeakGrad (fun x => u x - k) du := by
    intro φ hφ hφc e
    rw [← hs.weak φ hφ hφc e]
    have h1 := hs.u2.integrable (continuous_fderiv_apply hφ e)
      (hasCompactSupport_fderiv_apply hφc e)
    have h2 : Integrable (fun x => k * fderiv ℝ φ x e) volume :=
      ((continuous_fderiv_apply hφ e).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hφc e)).const_mul k
    simp only [sub_mul]
    rw [integral_sub h1 h2, integral_const_mul, integral_fderiv_apply_eq_zero hφ hφc e, mul_zero,
      sub_zero]
  have hs' : CondLocSol G γ (fun x => u x - k) du :=
    { u2 := fun ψ hψ hψc => by
        have h1 := hs.u2 ψ hψ hψc
        have h2 : MemLp (fun x => k * ψ x) 2 volume :=
          (hψ.memLp_of_hasCompactSupport hψc).const_mul k
        exact (h1.sub h2).ae_eq (Eventually.of_forall fun x => by simp; ring)
      du2 := hs.du2
      weak := hw'
      eq := hs.eq }
  have h := unique_continuation_conductivity hγ hG hconn hs' hqG (by linarith : 0 < ρ / 2)
    (hk.mono fun x hx hxb => by rw [hx hxb, sub_self])
  refine ⟨k, h.mono fun x hx hxG => sub_eq_zero.1 (hx hxG), ?_⟩
  exact weakGrad_ae_zero hw' hdul hG h

end UCP

end MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D
