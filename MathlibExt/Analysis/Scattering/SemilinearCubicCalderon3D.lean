/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Semilinear equation `Δu = q u³` on the 3D cube: small-data forward problem (AH79N, part 1)

This file builds the forward problem for the semilinear Calderón problem
`Δu = q u³` on the open cube `Q_L = (-L/2, L/2]³` (as `boxSetND`), with a bounded measurable
potential `q`, in the weak `H¹` setting of `BoxSobolevH1DtN3D`. It is the first part of a
formalization of uniqueness by higher-order linearization (Kurylev–Lassas–Uhlmann;
Feizmohammadi–Oksanen, J. Differential Equations 2020; Lassas–Liimatainen–Lin–Salo,
Rev. Mat. Iberoam. 2021): the inverse step (third-order linearization, polarization and the
Calderón exponentials) is NOT in this file.

## Main results

* `eLpNorm_four_le_of_mem_H10`: the Sobolev embedding `H¹₀(Q_L) ⊂ L⁴(Q_L)`,
  `‖u‖₄ ≤ C₄ ‖∇u‖₂`. Derived from Mathlib's Gagliardo–Nirenberg–Sobolev inequality
  (`eLpNorm_le_eLpNorm_fderiv_of_le`) applied to a `C¹` cutoff `ε · cutS (u / ε)` of each
  `C²` function vanishing on the boundary, then `ε → 0` and closure in `H¹`.
* `abs_integral_mul4_le`: `|∫ q a b c d| ≤ M ‖a‖₄ ‖b‖₄ ‖c‖₄ ‖d‖₄`.
* `dirSolve`, `harmLift`: the Dirichlet solution operator on `H¹₀` and the weak harmonic
  lift of `F ∈ H¹`, by Lax–Milgram (`hilbert_lax_milgram_exists_unique`).
* `cubicFun`, `norm_cubicFun_sub_le`: the functional `φ ↦ ∫ q a³ φ` on `H¹₀` and its
  local Lipschitz bound.
* `exists_unique_small`, `exists_unique_smallSol`: **small-data well-posedness**. If the
  harmonic lift `H_F` of the boundary data has `8 K (1 + C₄)³ ‖H_F‖₄² ≤ 1`
  (`K = (1 + L²/12) M C₄`) and `H_F ∈ L⁴`, there is exactly one `u` with `u - F ∈ H¹₀`,
  `‖u - H_F‖ ≤ ‖H_F‖₄` and `∫ ∇u·∇v + ∫ q u³ v = 0` for every `v ∈ H¹₀`.
  Solvability is proved (Banach fixed point), not assumed.

## Scope

The hypothesis `val (harmLift F) ∈ L⁴` is kept: for smooth boundary data (the data used
later, harmonic exponentials) it holds since the harmonic lift is then the smooth function
itself, but that identification is not proved here. The Dirichlet-to-Neumann pairing,
the `ε³` expansion and the uniqueness theorem `q₁ = q₂` are the next parts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SemilinearCubicCalderon3D

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

/-! ## Section 1: a smooth cutoff of the identity near `0` -/

section Cutoff

/-- `cutS s = s · smoothTransition (s² - 1)`: zero for `s² ≤ 1`, the identity for `s² ≥ 2`. -/
def cutS (s : ℝ) : ℝ := s * Real.smoothTransition (s ^ 2 - 1)

theorem contDiff_cutS : ContDiff ℝ 1 cutS :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))

theorem cutS_eq_zero {s : ℝ} (hs : s ^ 2 ≤ 1) : cutS s = 0 := by
  simp [cutS, Real.smoothTransition.zero_of_nonpos (by linarith : s ^ 2 - 1 ≤ 0)]

theorem cutS_eq_self {s : ℝ} (hs : 2 ≤ s ^ 2) : cutS s = s := by
  simp [cutS, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s ^ 2 - 1)]

theorem abs_cutS_sub_le (s : ℝ) : |cutS s - s| ≤ 2 := by
  by_cases hs : 2 ≤ s ^ 2
  · rw [cutS_eq_self hs, sub_self, abs_zero]; norm_num
  · push Not at hs
    have h0 := Real.smoothTransition.nonneg (s ^ 2 - 1)
    have h1 := Real.smoothTransition.le_one (s ^ 2 - 1)
    have habs : |s| < 2 := by
      rw [abs_lt]; constructor <;> nlinarith
    have : cutS s - s = s * (Real.smoothTransition (s ^ 2 - 1) - 1) := by unfold cutS; ring
    rw [this, abs_mul]
    have : |Real.smoothTransition (s ^ 2 - 1) - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg s, abs_nonneg (Real.smoothTransition (s ^ 2 - 1) - 1)]

theorem exists_abs_deriv_cutS_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |deriv cutS s| ≤ B := by
  have hcont : Continuous (deriv cutS) := contDiff_cutS.continuous_deriv le_rfl
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max B₀ 1, le_max_of_le_right zero_le_one, fun s => ?_⟩
  by_cases hs : s ∈ Icc (-2 : ℝ) 2
  · have h := hB₀ s hs
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have hs2 : 2 < s ^ 2 := by
      simp only [mem_Icc, not_and_or, not_le] at hs
      rcases hs with h | h <;> nlinarith
    have hev : cutS =ᶠ[𝓝 s] id := by
      have hopen : IsOpen {t : ℝ | 2 < t ^ 2} :=
        isOpen_lt continuous_const (continuous_id.pow 2)
      filter_upwards [hopen.mem_nhds hs2] with t ht using cutS_eq_self (le_of_lt ht)
    rw [hev.deriv_eq, deriv_id]
    simp

end Cutoff

/-! ## Section 2: vanishing on the closed faces and the cut-off function -/

section CutoffFunction

theorem eq_boxPoint_self (z : R3) (j : Fin 3) :
    z = boxPoint b3 j ⟪b3 j, z⟫ (fun i => ⟪b3 (j.succAbove i), z⟫) := by
  unfold boxPoint
  rw [boxCoordEquiv_apply]
  have hins : (j.insertNth (α := fun _ => ℝ) ⟪b3 j, z⟫ fun i => ⟪b3 (j.succAbove i), z⟫) =
      fun k => ⟪b3 k, z⟫ := by
    funext k
    refine Fin.succAboveCases j ?_ (fun i => ?_) k
    · rw [Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]
  rw [hins]
  apply b3.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext k
  simp [b3.repr_apply_apply]

/-- A continuous function vanishing on the six faces (in the sense of `VanishesBoxBdryR`)
vanishes at every point of the closed box with some coordinate equal to `±L/2`, edges and
corners included. -/
theorem eq_zero_of_mem_closedFace {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : Continuous e)
    (hb : VanishesBoxBdryR L e) {x : R3} (hx : ∀ i, ⟪b3 i, x⟫ ∈ Icc (-L / 2) (L / 2))
    {j : Fin 3} (hj : ⟪b3 j, x⟫ = L / 2 ∨ ⟪b3 j, x⟫ = -L / 2) : e x = 0 := by
  set t := ⟪b3 j, x⟫ with ht
  let z : ℝ → R3 := fun c => c • x + ((1 - c) * t) • b3 j
  have hzc : Continuous z := by fun_prop
  have hz1 : z 1 = x := by simp [z]
  have hzk : ∀ c k, ⟪b3 k, z c⟫ = c * ⟪b3 k, x⟫ + (1 - c) * t * ⟪b3 k, b3 j⟫ := by
    intro c k; simp only [z, inner_add_right, inner_smul_right]
  have hzero : ∀ c ∈ Ioo (0 : ℝ) 1, e (z c) = 0 := by
    intro c hc
    have hjj : ⟪b3 j, z c⟫ = t := by
      rw [hzk, real_inner_self_eq_norm_sq, b3.orthonormal.1 j, ← ht]; ring
    have hy : (fun i => ⟪b3 (j.succAbove i), z c⟫) ∈ boxCube 2 L := by
      intro i _
      change ⟪b3 (j.succAbove i), z c⟫ ∈ Ioc (-L / 2) (L / 2)
      have hne : j.succAbove i ≠ j := Fin.succAbove_ne j i
      rw [hzk, b3.orthonormal.2 hne, mul_zero, add_zero]
      obtain ⟨h1, h2⟩ := hx (j.succAbove i)
      constructor <;> nlinarith [hc.1, hc.2]
    rw [eq_boxPoint_self (z c) j, hjj]
    rcases hj with h | h
    · rw [h]; exact (hb j _ hy).1
    · rw [h]; exact (hb j _ hy).2
  have hlim : Tendsto (fun c => e (z c)) (𝓝[<] 1) (𝓝 (e x)) := by
    rw [← hz1]
    exact ((he.comp hzc).tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : (fun c => e (z c)) =ᶠ[𝓝[<] 1] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with c hc using hzero c hc
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

/-- Scaled cutoff `ε · cutS (ε⁻¹ e(x))`. -/
def cutE (ε : ℝ) (e : R3 → ℝ) (x : R3) : ℝ := ε * cutS (ε⁻¹ * e x)

/-- The cut-off function extended by zero outside the box. -/
def cutV (L ε : ℝ) (e : R3 → ℝ) : R3 → ℝ := (boxSetND b3 L).indicator (cutE ε e)

theorem contDiff_cutE (ε : ℝ) {e : R3 → ℝ} (he : ContDiff ℝ 1 e) : ContDiff ℝ 1 (cutE ε e) :=
  contDiff_const.mul (contDiff_cutS.comp (contDiff_const.mul he))

theorem abs_cutE_sub_le {ε : ℝ} (hε : 0 < ε) (e : R3 → ℝ) (x : R3) :
    |cutE ε e x - e x| ≤ 2 * ε := by
  have h := abs_cutS_sub_le (ε⁻¹ * e x)
  have hx : cutE ε e x - e x = ε * (cutS (ε⁻¹ * e x) - ε⁻¹ * e x) := by
    unfold cutE; field_simp
  rw [hx, abs_mul, abs_of_pos hε]
  nlinarith

theorem cutE_eventuallyEq_zero {ε : ℝ} (hε : 0 < ε) {e : R3 → ℝ} (he : Continuous e) {x : R3}
    (hx : e x = 0) : cutE ε e =ᶠ[𝓝 x] fun _ => 0 := by
  have hev : ∀ᶠ y in 𝓝 x, |e y| < ε := by
    have : Tendsto (fun y => |e y|) (𝓝 x) (𝓝 0) := by
      simpa [hx, Function.comp_def] using ((continuous_abs.comp he).tendsto x)
    exact this.eventually (gt_mem_nhds hε)
  filter_upwards [hev] with y hy
  have hsq : (ε⁻¹ * e y) ^ 2 ≤ 1 := by
    rw [mul_pow, inv_pow]
    have : e y ^ 2 ≤ ε ^ 2 := by
      have := abs_lt.mp hy; nlinarith
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  simp [cutE, cutS_eq_zero hsq]

theorem isOpen_openBox (L : ℝ) : IsOpen {y : R3 | ∀ i, ⟪b3 i, y⟫ ∈ Ioo (-L / 2) (L / 2)} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_const.inner continuous_id)

theorem isClosed_closedBoxSet (L : ℝ) :
    IsClosed {y : R3 | ∀ i, ⟪b3 i, y⟫ ∈ Icc (-L / 2) (L / 2)} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_const.inner continuous_id)

/-- Near every point, `cutV` either agrees with the smooth `cutE` (interior points) or vanishes
identically (all other points). -/
theorem cutV_local {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) {e : R3 → ℝ} (he : Continuous e)
    (hb : VanishesBoxBdryR L e) (x : R3) :
    ((∀ i, ⟪b3 i, x⟫ ∈ Ioo (-L / 2) (L / 2)) ∧ cutV L ε e =ᶠ[𝓝 x] cutE ε e) ∨
      cutV L ε e =ᶠ[𝓝 x] fun _ => 0 := by
  by_cases hin : ∀ i, ⟪b3 i, x⟫ ∈ Ioo (-L / 2) (L / 2)
  · refine Or.inl ⟨hin, ?_⟩
    filter_upwards [(isOpen_openBox L).mem_nhds hin] with y hy
    exact indicator_of_mem (fun i => Ioo_subset_Ioc_self (hy i)) _
  · right
    by_cases hcl : ∀ i, ⟪b3 i, x⟫ ∈ Icc (-L / 2) (L / 2)
    · push Not at hin
      obtain ⟨j, hj⟩ := hin
      have hj' : ⟪b3 j, x⟫ = L / 2 ∨ ⟪b3 j, x⟫ = -L / 2 := by
        obtain ⟨h1, h2⟩ := hcl j
        simp only [mem_Ioo, not_and_or, not_lt] at hj
        rcases hj with h | h
        · right; linarith
        · left; linarith
      have h0 := eq_zero_of_mem_closedFace hL he hb hcl hj'
      filter_upwards [cutE_eventuallyEq_zero hε he h0] with y hy
      unfold cutV
      by_cases hmem : y ∈ boxSetND b3 L
      · rw [indicator_of_mem hmem, hy]
      · rw [indicator_of_notMem hmem]
    · filter_upwards [(isClosed_closedBoxSet L).isOpen_compl.mem_nhds hcl] with y hy
      refine indicator_of_notMem
        (fun (hy' : y ∈ boxSetND b3 L) => hy fun i => Ioc_subset_Icc_self (hy' i)) _

theorem contDiff_cutV {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) {e : R3 → ℝ} (he : ContDiff ℝ 1 e)
    (hb : VanishesBoxBdryR L e) : ContDiff ℝ 1 (cutV L ε e) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases cutV_local hL hε he.continuous hb x with ⟨_, h⟩ | h
  · exact (contDiff_cutE ε he).contDiffAt.congr_of_eventuallyEq h
  · exact contDiffAt_const.congr_of_eventuallyEq h

theorem norm_fderiv_cutE_le {ε : ℝ} (hε : 0 < ε) {e : R3 → ℝ} (he : ContDiff ℝ 1 e) {B : ℝ}
    (hB : ∀ s, |deriv cutS s| ≤ B) (x : R3) :
    ‖fderiv ℝ (cutE ε e) x‖ ≤ B * ‖fderiv ℝ e x‖ := by
  have hd1 : HasFDerivAt (fun y => ε⁻¹ * e y) (ε⁻¹ • fderiv ℝ e x) x :=
    ((he.differentiable one_ne_zero) x).hasFDerivAt.const_mul ε⁻¹
  have hd2 :=
    ((contDiff_cutS.differentiable one_ne_zero) (ε⁻¹ * e x)).hasDerivAt.comp_hasFDerivAt x hd1
  have hd3 := hd2.const_mul ε
  have hfd : fderiv ℝ (cutE ε e) x =
      ε • (deriv cutS (ε⁻¹ * e x) • (ε⁻¹ • fderiv ℝ e x)) := hd3.fderiv
  rw [hfd, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hε, abs_inv, abs_of_pos hε]
  have hn := norm_nonneg (fderiv ℝ e x)
  have h := hB (ε⁻¹ * e x)
  calc ε * (|deriv cutS (ε⁻¹ * e x)| * (ε⁻¹ * ‖fderiv ℝ e x‖))
      = |deriv cutS (ε⁻¹ * e x)| * ‖fderiv ℝ e x‖ := by field_simp
    _ ≤ B * ‖fderiv ℝ e x‖ := mul_le_mul_of_nonneg_right h hn

theorem norm_fderiv_cutV_le {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) {e : R3 → ℝ}
    (he : ContDiff ℝ 1 e) (hb : VanishesBoxBdryR L e) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ s, |deriv cutS s| ≤ B) (x : R3) :
    ‖fderiv ℝ (cutV L ε e) x‖ ≤ (boxSetND b3 L).indicator (fun y => B * ‖fderiv ℝ e y‖) x := by
  rcases cutV_local hL hε he.continuous hb x with ⟨hin, h⟩ | h
  · rw [h.fderiv_eq, indicator_of_mem (fun i => Ioo_subset_Ioc_self (hin i))]
    exact norm_fderiv_cutE_le hε he hB x
  · rw [h.fderiv_eq, fderiv_const_apply, norm_zero]
    exact indicator_nonneg (fun y _ => mul_nonneg hB0 (norm_nonneg _)) x

end CutoffFunction

/-! ## Section 3: the Gagliardo–Nirenberg–Sobolev bound for `C¹` functions vanishing on `∂Q_L` -/

section GNS

/-- A fixed bound for `|cutS'|`. -/
def cutSDerivBound : ℝ := exists_abs_deriv_cutS_le.choose

theorem cutSDerivBound_nonneg : 0 ≤ cutSDerivBound := exists_abs_deriv_cutS_le.choose_spec.1

theorem abs_deriv_cutS_le (s : ℝ) : |deriv cutS s| ≤ cutSDerivBound :=
  exists_abs_deriv_cutS_le.choose_spec.2 s

/-- The `L⁴`–`L²` Sobolev constant on the cube used below (Mathlib's GNS constant on the closed
cube, times the cutoff derivative bound). -/
def sobolevConst4 (L : ℝ) : ℝ≥0∞ :=
  (eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure R3) (closedBox3 L) 2 4 : ℝ≥0∞) *
    ENNReal.ofReal cutSDerivBound

theorem sobolevConst4_ne_top (L : ℝ) : sobolevConst4 L ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

theorem eLpNorm_cutV_le {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) {e : R3 → ℝ}
    (he : ContDiff ℝ 1 e) (hb : VanishesBoxBdryR L e) :
    eLpNorm (cutV L ε e) 4 volume ≤
      sobolevConst4 L * eLpNorm (fun y => ‖fderiv ℝ e y‖) 2 (μBox3 L) := by
  have hsupp : (cutV L ε e).support ⊆ closedBox3 L :=
    (support_indicator_subset).trans (boxSetND_subset_closedBox3 L)
  have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have hgns := eLpNorm_le_eLpNorm_fderiv_of_le (volume : Measure R3) (contDiff_cutV hL hε he hb)
    hsupp (p := 2) (q := 4) (by norm_num) (by rw [hfin]; norm_num) (by rw [hfin]; norm_num)
    (isCompact_closedBox3 L).isBounded
  refine hgns.trans ?_
  unfold sobolevConst4
  rw [mul_assoc]
  gcongr
  have hmono : eLpNorm (fderiv ℝ (cutV L ε e)) 2 volume ≤
      eLpNorm ((boxSetND b3 L).indicator (fun y => cutSDerivBound * ‖fderiv ℝ e y‖)) 2 volume :=
    eLpNorm_mono_real (((contDiff_cutV hL hε he hb).continuous_fderiv
      one_ne_zero).aestronglyMeasurable) fun x =>
      norm_fderiv_cutV_le hL hε he hb cutSDerivBound_nonneg abs_deriv_cutS_le x
  refine hmono.trans (le_of_eq ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet]
  have : (fun y => cutSDerivBound * ‖fderiv ℝ e y‖) = cutSDerivBound • fun y => ‖fderiv ℝ e y‖ :=
    rfl
  rw [this, eLpNorm_const_smul, Real.eNorm_eq_ofReal cutSDerivBound_nonneg]

/-- **GNS on the cube for `C¹` functions vanishing on `∂Q_L`:**
`‖e‖_{L⁴(Q_L)} ≤ C_L ‖∇e‖_{L²(Q_L)}`. -/
theorem eLpNorm_four_le_of_vanishes {L : ℝ} (hL : 0 < L) {e : R3 → ℝ}
    (he : ContDiff ℝ 1 e) (hb : VanishesBoxBdryR L e) :
    eLpNorm e 4 (μBox3 L) ≤ sobolevConst4 L * eLpNorm (fun y => ‖fderiv ℝ e y‖) 2 (μBox3 L) := by
  set R := sobolevConst4 L * eLpNorm (fun y => ‖fderiv ℝ e y‖) 2 (μBox3 L)
  set c : ℝ≥0∞ := (μBox3 L) univ ^ (ENNReal.toReal 4)⁻¹
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hstep : ∀ ε : ℝ, 0 < ε → eLpNorm e 4 (μBox3 L) ≤ R + c * ENNReal.ofReal (2 * ε) := by
    intro ε hε
    have hcont : Continuous (cutV L ε e) := (contDiff_cutV hL hε he hb).continuous
    have hpt : ∀ᵐ x ∂(μBox3 L), ‖e x‖ ≤ ‖cutV L ε e x‖ + ‖(2 * ε : ℝ)‖ := by
      rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
      refine Eventually.of_forall fun x hx => ?_
      have h := abs_cutE_sub_le hε e x
      rw [cutV, indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * ε)]
      have := abs_sub_abs_le_abs_sub (e x) (cutE ε e x)
      rw [abs_sub_comm] at this
      linarith
    have h1 : eLpNorm e 4 (μBox3 L) ≤
        eLpNorm (fun x => ‖cutV L ε e x‖ + ‖(2 * ε : ℝ)‖) 4 (μBox3 L) :=
      eLpNorm_mono_ae_real he.continuous.aestronglyMeasurable
        (hpt.mono fun x hx => by simpa using hx)
    have h2 : eLpNorm (fun x => ‖cutV L ε e x‖ + ‖(2 * ε : ℝ)‖) 4 (μBox3 L) ≤
        eLpNorm (fun x => ‖cutV L ε e x‖) 4 (μBox3 L) +
          eLpNorm (fun _ : R3 => ‖(2 * ε : ℝ)‖) 4 (μBox3 L) :=
      eLpNorm_add_le (by norm_num)
    have h3 : eLpNorm (fun x => ‖cutV L ε e x‖) 4 (μBox3 L) ≤ R := by
      rw [eLpNorm_norm _ hcont.aestronglyMeasurable]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_cutV_le hL hε he hb)
    have h4 : eLpNorm (fun _ : R3 => ‖(2 * ε : ℝ)‖) 4 (μBox3 L) ≤
        c * ENNReal.ofReal (2 * ε) := by
      have := eLpNorm_le_of_ae_bound (μ := μBox3 L) (p := 4)
        (f := fun _ : R3 => ‖(2 * ε : ℝ)‖) (C := 2 * ε) aestronglyMeasurable_const
        (Eventually.of_forall fun _ => by
          rw [norm_norm, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * ε)])
      simpa [c] using this
    calc eLpNorm e 4 (μBox3 L) ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ R + c * ENNReal.ofReal (2 * ε) := add_le_add h3 h4
  have hlim : Tendsto (fun ε : ℝ => R + c * ENNReal.ofReal (2 * ε)) (𝓝[>] 0) (𝓝 R) := by
    have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * ε)) (𝓝 0) (𝓝 (ENNReal.ofReal (2 * 0))) :=
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have := (ENNReal.Tendsto.const_mul h0 (Or.inr hc)).const_add R
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hstep ε hε)

end GNS

/-! ## Section 5: four-factor Hölder bound for the cubic term -/

section Holder4

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

instance holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]

/-- `L⁴` "norm" as a real number. -/
def n4 (μ : Measure α) (f : α → ℝ) : ℝ := (eLpNorm f 4 μ).toReal

theorem n4_nonneg (f : α → ℝ) : 0 ≤ n4 μ f := ENNReal.toReal_nonneg

theorem memLp_one_mul4 {a b c d : α → ℝ} (ha : MemLp a 4 μ) (hb : MemLp b 4 μ)
    (hc : MemLp c 4 μ) (hd : MemLp d 4 μ) :
    MemLp (fun x => a x * b x * (c x * d x)) 1 μ := by
  have hab : MemLp (fun x => a x * b x) 2 μ := ha.mul hb
  have hcd : MemLp (fun x => c x * d x) 2 μ := hc.mul hd
  exact hab.mul hcd

theorem eLpNorm_one_mul4_le {a b c d : α → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hc : AEStronglyMeasurable c μ)
    (hd : AEStronglyMeasurable d μ) :
    eLpNorm (fun x => a x * b x * (c x * d x)) 1 μ ≤
      eLpNorm a 4 μ * eLpNorm b 4 μ * (eLpNorm c 4 μ * eLpNorm d 4 μ) := by
  have hab : eLpNorm (fun x => a x * b x) 2 μ ≤ eLpNorm a 4 μ * eLpNorm b 4 μ :=
    eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) ha hb
  have hcd : eLpNorm (fun x => c x * d x) 2 μ ≤ eLpNorm c 4 μ * eLpNorm d 4 μ :=
    eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) hc hd
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := μ)
    (φ := fun x => a x * b x) (f := fun x => c x * d x) (ha.mul hb) (hc.mul hd)
  exact h.trans (mul_le_mul' hab hcd)

/-- **Four-factor Hölder bound:** if `|q| ≤ M` a.e. and `a, b, c, d ∈ L⁴`, then
`q a b c d` is integrable and `|∫ q a b c d| ≤ M ‖a‖₄ ‖b‖₄ ‖c‖₄ ‖d‖₄`. -/
theorem abs_integral_mul4_le {q a b c d : α → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hq : AEStronglyMeasurable q μ) (hqM : ∀ᵐ x ∂μ, |q x| ≤ M) (ha : MemLp a 4 μ)
    (hb : MemLp b 4 μ) (hc : MemLp c 4 μ)
    (hd : MemLp d 4 μ) :
    Integrable (fun x => q x * (a x * b x * (c x * d x))) μ ∧
      |∫ x, q x * (a x * b x * (c x * d x)) ∂μ| ≤ M * (n4 μ a * n4 μ b * (n4 μ c * n4 μ d)) := by
  have hg := memLp_one_mul4 ha hb hc hd
  have hgi : Integrable (fun x => a x * b x * (c x * d x)) μ := memLp_one_iff_integrable.1 hg
  have hint : Integrable (fun x => q x * (a x * b x * (c x * d x))) μ :=
    hgi.bdd_mul hq (hqM.mono fun x hx => by rwa [Real.norm_eq_abs])
  refine ⟨hint, ?_⟩
  have hM : ∀ᵐ x ∂μ, ‖q x * (a x * b x * (c x * d x))‖ ≤ M * ‖a x * b x * (c x * d x)‖ := by
    filter_upwards [hqM] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have h1 := norm_integral_le_of_norm_le (hgi.norm.const_mul M) hM
  rw [integral_const_mul, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hM0
  rw [integral_norm_eq_lintegral_eNorm hgi.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hgi.aestronglyMeasurable]
  have hle := eLpNorm_one_mul4_le ha.aestronglyMeasurable hb.aestronglyMeasurable
    hc.aestronglyMeasurable hd.aestronglyMeasurable
  have hfin : eLpNorm a 4 μ * eLpNorm b 4 μ * (eLpNorm c 4 μ * eLpNorm d 4 μ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top)
      (ENNReal.mul_ne_top hc.eLpNorm_ne_top hd.eLpNorm_ne_top)
  refine (ENNReal.toReal_mono hfin hle).trans (le_of_eq ?_)
  simp only [n4, ENNReal.toReal_mul]

end Holder4

/-! ## Section 4: the embedding `H¹₀(Q_L) ⊂ L⁴(Q_L)` -/

section Embedding

theorem h1ValLp_embH1_ae {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 1 e) :
    h1ValLp L (embH1 L hL e he) =ᵐ[μBox3 L] e := by
  filter_upwards [valProjCLM.coeFn_compLp (embH1 L hL e he).1,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 he)).coeFn_toLp] with x h1 h2
  change (valProjCLM.compLp (embH1 L hL e he).1) x = e x
  rw [h1]
  change valProjCLM (((memLp_two_μBox3_of_continuous L (continuous_jet4 he)).toLp (jet4 e)) x) = _
  rw [h2]
  simp [valProjCLM, jet4]

theorem norm_fderiv_le_norm_gradProj {e : R3 → ℝ} (x : R3) :
    ‖fderiv ℝ e x‖ ≤ ‖gradProjCLM (jet4 e x)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [EuclideanSpace.basisFun_apply]
  have hval : fderiv ℝ e x v = ⟪gradProjCLM (jet4 e x), v⟫ := by
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [gradProjCLM, jet4, gradVec]
  rw [hval, Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

theorem eLpNorm_fderiv_le_h1GradLp {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 1 e) :
    eLpNorm (fun y => ‖fderiv ℝ e y‖) 2 (μBox3 L) ≤
      ENNReal.ofReal ‖h1GradLp L (embH1 L hL e he)‖ := by
  have hae : ∀ᵐ x ∂(μBox3 L), ‖‖fderiv ℝ e x‖‖ ≤ ‖h1GradLp L (embH1 L hL e he) x‖ := by
    filter_upwards [gradProjCLM.coeFn_compLp (embH1 L hL e he).1,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 he)).coeFn_toLp] with x h1 h2
    change ‖‖fderiv ℝ e x‖‖ ≤ ‖(gradProjCLM.compLp (embH1 L hL e he).1) x‖
    rw [h1, norm_norm]
    change _ ≤ ‖gradProjCLM (((memLp_two_μBox3_of_continuous L (continuous_jet4 he)).toLp
      (jet4 e)) x)‖
    rw [h2]
    exact norm_fderiv_le_norm_gradProj x
  have hmeas : AEStronglyMeasurable (fun y => ‖fderiv ℝ e y‖) (μBox3 L) :=
    (he.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
  refine (eLpNorm_mono_ae_real hmeas hae).trans (le_of_eq ?_)
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

/-- The `L⁴` bound on embedded `C²` functions vanishing on `∂Q_L`. -/
theorem eLpNorm_four_embH1_le {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 2 e)
    (hb : VanishesBoxBdryR L e) :
    eLpNorm (h1ValLp L (embH1 L hL e (he.of_le (by norm_num)))) 4 (μBox3 L) ≤
      sobolevConst4 L * ENNReal.ofReal ‖h1GradLp L (embH1 L hL e (he.of_le (by norm_num)))‖ := by
  rw [eLpNorm_congr_ae (h1ValLp_embH1_ae hL _)]
  refine (eLpNorm_four_le_of_vanishes hL (he.of_le (by norm_num)) hb).trans ?_
  gcongr
  exact eLpNorm_fderiv_le_h1GradLp hL _

/-- **Sobolev embedding `H¹₀(Q_L) ⊂ L⁴(Q_L)`:** for every `u ∈ H¹₀(Q_L)`,
`‖u‖_{L⁴(Q_L)} ≤ C_L ‖∇u‖_{L²(Q_L)}`. -/
theorem eLpNorm_four_le_of_mem_H10 {L : ℝ} (hL : 0 < L) {u : H1Box3 L}
    (hu : u ∈ H10Box3 L hL) :
    eLpNorm (h1ValLp L u) 4 (μBox3 L) ≤ sobolevConst4 L * ENNReal.ofReal ‖h1GradLp L u‖ := by
  refine H10Box3_closed_prop hL (P := fun u => eLpNorm (h1ValLp L u) 4 (μBox3 L) ≤
    sobolevConst4 L * ENNReal.ofReal ‖h1GradLp L u‖) ?_
    (fun e he hb => eLpNorm_four_embH1_le hL he hb) u hu
  refine IsSeqClosed.isClosed fun u v hu huv => ?_
  have hval : Tendsto (fun n => h1ValLp L (u n)) atTop (𝓝 (h1ValLp L v)) :=
    ((h1ValLp L).continuous.tendsto v).comp huv
  have hmeas : TendstoInMeasure (μBox3 L) (fun n => ⇑(h1ValLp L (u n))) atTop
      ⇑(h1ValLp L v) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hval)
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hlow := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 4)
    (fun n => Lp.aestronglyMeasurable (h1ValLp L (u (ns n)))) _ (Lp.aestronglyMeasurable _) hae
  have hgrad : Tendsto (fun n => sobolevConst4 L * ENNReal.ofReal ‖h1GradLp L (u (ns n))‖)
      atTop (𝓝 (sobolevConst4 L * ENNReal.ofReal ‖h1GradLp L v‖)) := by
    have : Tendsto (fun n => ‖h1GradLp L (u (ns n))‖) atTop (𝓝 ‖h1GradLp L v‖) :=
      ((h1GradLp L).continuous.norm.tendsto v).comp (huv.comp hns.tendsto_atTop)
    exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal this)
      (Or.inr (sobolevConst4_ne_top L))
  calc eLpNorm (h1ValLp L v) 4 (μBox3 L)
      ≤ atTop.liminf fun n => eLpNorm (h1ValLp L (u (ns n))) 4 (μBox3 L) := hlow
    _ ≤ atTop.liminf fun n => sobolevConst4 L * ENNReal.ofReal ‖h1GradLp L (u (ns n))‖ :=
        liminf_le_liminf (Eventually.of_forall fun n => hu (ns n))
    _ = sobolevConst4 L * ENNReal.ofReal ‖h1GradLp L v‖ := hgrad.liminf_eq

/-- Real form: every `u ∈ H¹₀(Q_L)` has value in `L⁴(Q_L)` with
`‖u‖_{L⁴} ≤ C_L ‖u‖_{H¹}`, `C_L = (sobolevConst4 L).toReal`. -/
theorem memLp_four_and_le_of_mem_H10 {L : ℝ} (hL : 0 < L) {u : H1Box3 L}
    (hu : u ∈ H10Box3 L hL) :
    MemLp (h1ValLp L u) 4 (μBox3 L) ∧
      (eLpNorm (h1ValLp L u) 4 (μBox3 L)).toReal ≤ (sobolevConst4 L).toReal * ‖u‖ := by
  have h := eLpNorm_four_le_of_mem_H10 hL hu
  have hfin : sobolevConst4 L * ENNReal.ofReal ‖h1GradLp L u‖ ≠ ∞ :=
    ENNReal.mul_ne_top (sobolevConst4_ne_top L) ENNReal.ofReal_ne_top
  have hmem : MemLp (h1ValLp L u) 4 (μBox3 L) :=
    lt_of_le_of_lt h hfin.lt_top
  refine ⟨hmem, ?_⟩
  have hgrad : ‖h1GradLp L u‖ ≤ ‖u‖ := by
    have := h1_norm_sq_eq L u
    unfold h1ValNormSq h1GradNormSq at this
    nlinarith [norm_nonneg (h1GradLp L u), norm_nonneg u, sq_nonneg ‖h1ValLp L u‖]
  calc (eLpNorm (h1ValLp L u) 4 (μBox3 L)).toReal
      ≤ (sobolevConst4 L * ENNReal.ofReal ‖h1GradLp L u‖).toReal :=
        ENNReal.toReal_mono hfin h
    _ = (sobolevConst4 L).toReal * ‖h1GradLp L u‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
    _ ≤ (sobolevConst4 L).toReal * ‖u‖ :=
        mul_le_mul_of_nonneg_left hgrad ENNReal.toReal_nonneg

end Embedding

/-! ## Section 6: the Dirichlet form, its solver on `H¹₀(Q_L)` and the harmonic lift -/

section DirichletSolver

variable {L : ℝ} (hL : 0 < L)

theorem norm_h1GradLp_le (u : H1Box3 L) : ‖h1GradLp L u‖ ≤ ‖u‖ := by
  have := h1_norm_sq_eq L u
  unfold h1ValNormSq h1GradNormSq at this
  nlinarith [norm_nonneg (h1GradLp L u), norm_nonneg u, sq_nonneg ‖h1ValLp L u‖]

theorem norm_h1ValLp_le (u : H1Box3 L) : ‖h1ValLp L u‖ ≤ ‖u‖ := by
  have := h1_norm_sq_eq L u
  unfold h1ValNormSq h1GradNormSq at this
  nlinarith [norm_nonneg (h1ValLp L u), norm_nonneg u, sq_nonneg ‖h1GradLp L u‖]

/-- Dirichlet form `D(u, v) = ∫_{Q_L} ∇u · ∇v` on `H¹(Q_L)`. -/
def dirForm (L : ℝ) : H1Box3 L →L[ℝ] H1Box3 L →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (h1GradLp L) (h1GradLp L)

theorem dirForm_apply (u v : H1Box3 L) : dirForm L u v = ⟪h1GradLp L u, h1GradLp L v⟫ := rfl

theorem dirForm_symm (u v : H1Box3 L) : dirForm L u v = dirForm L v u := by
  rw [dirForm_apply, dirForm_apply, real_inner_comm]

theorem abs_dirForm_le (u v : H1Box3 L) : |dirForm L u v| ≤ ‖u‖ * ‖v‖ := by
  rw [dirForm_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (norm_h1GradLp_le u) (norm_h1GradLp_le v) (norm_nonneg _) (norm_nonneg _)

/-- The Dirichlet form restricted to `H¹₀(Q_L)`. -/
def dirForm0 (L : ℝ) (hL : 0 < L) : H10Box3 L hL →L[ℝ] H10Box3 L hL →L[ℝ] ℝ :=
  (dirForm L).bilinearComp (H10Box3 L hL).subtypeL (H10Box3 L hL).subtypeL

theorem dirForm0_apply (u v : H10Box3 L hL) : dirForm0 L hL u v = dirForm L u v := rfl

/-- Coercivity constant of the Dirichlet form on `H¹₀(Q_L)` (Poincaré). -/
def coercConst (L : ℝ) : ℝ := (1 + L ^ 2 / 12)⁻¹

theorem coercConst_pos (L : ℝ) : 0 < coercConst L := by unfold coercConst; positivity

theorem dirForm0_coercive (u : H10Box3 L hL) :
    coercConst L * ‖u‖ ^ 2 ≤ dirForm0 L hL u u := by
  rw [dirForm0_apply, dirForm_apply, real_inner_self_eq_norm_sq]
  have h := h10_norm_sq_le_grad hL u.2
  unfold h1GradNormSq at h
  have hn : ‖u‖ = ‖(u : H1Box3 L)‖ := rfl
  rw [hn, coercConst, inv_mul_le_iff₀ (by positivity)]
  exact h

theorem exists_unique_dirSolve (ℓ : StrongDual ℝ (H10Box3 L hL)) :
    ∃! w : H10Box3 L hL, ∀ v, dirForm0 L hL w v = ℓ v :=
  hilbert_lax_milgram_exists_unique (coercConst_pos L) one_pos (dirForm0 L hL)
    (fun u v => by rw [one_mul, dirForm0_apply]; exact abs_dirForm_le _ _)
    (dirForm0_coercive hL) ℓ

/-- The weak Dirichlet solver: `D(dirSolve ℓ, v) = ℓ v` for every `v ∈ H¹₀(Q_L)`. -/
def dirSolve (ℓ : StrongDual ℝ (H10Box3 L hL)) : H10Box3 L hL :=
  (exists_unique_dirSolve hL ℓ).choose

theorem dirSolve_spec (ℓ : StrongDual ℝ (H10Box3 L hL)) (v : H10Box3 L hL) :
    dirForm0 L hL (dirSolve hL ℓ) v = ℓ v :=
  (exists_unique_dirSolve hL ℓ).choose_spec.1 v

theorem dirSolve_unique (ℓ : StrongDual ℝ (H10Box3 L hL)) {w : H10Box3 L hL}
    (hw : ∀ v, dirForm0 L hL w v = ℓ v) : w = dirSolve hL ℓ :=
  (exists_unique_dirSolve hL ℓ).choose_spec.2 w hw

/-- Coercivity bound for any `w` with `D(w, ·) = ℓ` on `H¹₀`: `‖w‖ ≤ (1 + L²/12) ‖ℓ‖`. -/
theorem norm_le_of_dirForm0_eq {ℓ : StrongDual ℝ (H10Box3 L hL)} {w : H10Box3 L hL}
    (hw : ∀ v, dirForm0 L hL w v = ℓ v) : ‖w‖ ≤ (1 + L ^ 2 / 12) * ‖ℓ‖ := by
  have hc := dirForm0_coercive hL w
  rw [hw w] at hc
  have hl : ℓ w ≤ ‖ℓ‖ * ‖w‖ := (le_abs_self _).trans (ℓ.le_opNorm w)
  have hpos : 0 < coercConst L := coercConst_pos L
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos'
  · rw [← h0]; positivity
  · have : coercConst L * ‖w‖ ≤ ‖ℓ‖ := by nlinarith
    unfold coercConst at this
    rw [inv_mul_le_iff₀ (by positivity)] at this
    linarith

theorem norm_dirSolve_sub_le (ℓ₁ ℓ₂ : StrongDual ℝ (H10Box3 L hL)) :
    ‖dirSolve hL ℓ₁ - dirSolve hL ℓ₂‖ ≤ (1 + L ^ 2 / 12) * ‖ℓ₁ - ℓ₂‖ :=
  norm_le_of_dirForm0_eq hL fun v => by
    rw [map_sub, sub_apply, dirSolve_spec, dirSolve_spec,
      sub_apply]

theorem norm_dirSolve_le (ℓ : StrongDual ℝ (H10Box3 L hL)) :
    ‖dirSolve hL ℓ‖ ≤ (1 + L ^ 2 / 12) * ‖ℓ‖ :=
  norm_le_of_dirForm0_eq hL (dirSolve_spec hL ℓ)

/-- Boundary functional `v ↦ -D(F, v)` on `H¹₀`. -/
def liftFun (F : H1Box3 L) : StrongDual ℝ (H10Box3 L hL) :=
  -((dirForm L F).comp (H10Box3 L hL).subtypeL)

theorem norm_liftFun_le (F : H1Box3 L) : ‖liftFun hL F‖ ≤ ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [liftFun, neg_apply, ContinuousLinearMap.comp_apply, norm_neg,
    Submodule.subtypeL_apply, Real.norm_eq_abs]
  exact abs_dirForm_le _ _

/-- Weak harmonic lift `H_F = F + dirSolve (-D(F, ·))`: `H_F - F ∈ H¹₀`, `D(H_F, v) = 0`. -/
def harmLift (F : H1Box3 L) : H1Box3 L := F + (dirSolve hL (liftFun hL F) : H1Box3 L)

theorem harmLift_sub_mem (F : H1Box3 L) : harmLift hL F - F ∈ H10Box3 L hL := by
  simp [harmLift]

theorem dirForm_harmLift (F : H1Box3 L) {v : H1Box3 L} (hv : v ∈ H10Box3 L hL) :
    dirForm L (harmLift hL F) v = 0 := by
  have h := dirSolve_spec hL (liftFun hL F) ⟨v, hv⟩
  rw [dirForm0_apply] at h
  rw [harmLift, map_add, add_apply, h]
  simp [liftFun]

theorem norm_harmLift_sub_le (F : H1Box3 L) :
    ‖harmLift hL F - F‖ ≤ (1 + L ^ 2 / 12) * ‖F‖ := by
  have : harmLift hL F - F = (dirSolve hL (liftFun hL F) : H1Box3 L) := by
    simp [harmLift]
  rw [this]
  exact (norm_dirSolve_le hL _).trans (mul_le_mul_of_nonneg_left (norm_liftFun_le hL F)
    (by positivity))

/-- Uniqueness of the weak harmonic lift. -/
theorem eq_harmLift {F U : H1Box3 L} (hU : U - F ∈ H10Box3 L hL)
    (hD : ∀ v ∈ H10Box3 L hL, dirForm L U v = 0) : U = harmLift hL F := by
  have hdiff : U - harmLift hL F ∈ H10Box3 L hL := by
    have : U - harmLift hL F = (U - F) - (harmLift hL F - F) := by abel
    rw [this]; exact Submodule.sub_mem _ hU (harmLift_sub_mem hL F)
  have hz : (⟨U - harmLift hL F, hdiff⟩ : H10Box3 L hL) = 0 := by
    have h0 := norm_le_of_dirForm0_eq hL (ℓ := 0) (w := ⟨U - harmLift hL F, hdiff⟩)
      fun v => by
        rw [dirForm0_apply, zero_apply]
        change dirForm L (U - harmLift hL F) v = 0
        rw [map_sub, sub_apply, hD v v.2, dirForm_harmLift hL F v.2,
          sub_zero]
    rw [ContinuousLinearMap.opNorm_zero, mul_zero] at h0
    exact norm_le_zero_iff.1 h0
  have := congrArg Subtype.val hz
  simpa [sub_eq_zero] using this

theorem harmLift_smul (c : ℝ) (F : H1Box3 L) : harmLift hL (c • F) = c • harmLift hL F := by
  refine (eq_harmLift hL ?_ fun v hv => ?_).symm
  · rw [← smul_sub]; exact Submodule.smul_mem _ c (harmLift_sub_mem hL F)
  · rw [map_smul, smul_apply, dirForm_harmLift hL F hv, smul_zero]

theorem harmLift_add (F G : H1Box3 L) :
    harmLift hL (F + G) = harmLift hL F + harmLift hL G := by
  refine (eq_harmLift hL ?_ fun v hv => ?_).symm
  · have : harmLift hL F + harmLift hL G - (F + G) =
        (harmLift hL F - F) + (harmLift hL G - G) := by abel
    rw [this]; exact Submodule.add_mem _ (harmLift_sub_mem hL F) (harmLift_sub_mem hL G)
  · rw [map_add, add_apply, dirForm_harmLift hL F hv,
      dirForm_harmLift hL G hv, add_zero]

end DirichletSolver

/-! ## Section 7: a contraction lemma on a closed ball -/

section BallContraction

theorem exists_unique_fixed_in_ball {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (T : X → X) {r : ℝ} (hr : 0 ≤ r) (hmap : ∀ w, ‖w‖ ≤ r → ‖T w‖ ≤ r)
    (hlip : ∀ w₁ w₂, ‖w₁‖ ≤ r → ‖w₂‖ ≤ r → ‖T w₁ - T w₂‖ ≤ (1 / 2) * ‖w₁ - w₂‖) :
    ∃! w : X, ‖w‖ ≤ r ∧ T w = w := by
  let B := Metric.closedBall (0 : X) r
  have hB : ∀ w, w ∈ B ↔ ‖w‖ ≤ r := fun w => by simp [B, Metric.mem_closedBall]
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, (hB 0).2 (by simpa using hr)⟩⟩
  let f : B → B := fun w => ⟨T w, (hB _).2 (hmap w ((hB w).1 w.2))⟩
  have hf : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (T x) (T y) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : X) (y : X)
    rw [dist_eq_norm, dist_eq_norm]
    simpa using hlip x y ((hB x).1 x.2) ((hB y).1 y.2)
  set p : B := ContractingWith.fixedPoint f hf
  refine ⟨(p : X), ⟨(hB _).1 p.2,
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt (f := f) hf)⟩, ?_⟩
  rintro w ⟨hw, hTw⟩
  have hfix : Function.IsFixedPt f ⟨w, (hB w).2 hw⟩ := Subtype.ext hTw
  exact congrArg Subtype.val (ContractingWith.fixedPoint_unique (f := f) hf hfix)

end BallContraction

/-! ## Section 8: the cubic functional `φ ↦ ∫ q a³ φ` on `H¹₀(Q_L)` -/

section CubicFunctional

variable {L : ℝ} (hL : 0 < L)

/-- `q` is measurable on `Q_L` with `|q| ≤ M` a.e. -/
structure IsBddPot (L M : ℝ) (q : R3 → ℝ) : Prop where
  nonneg : 0 ≤ M
  meas : AEStronglyMeasurable q (μBox3 L)
  bound : ∀ᵐ x ∂(μBox3 L), |q x| ≤ M

/-- The value (`L²` representative) of an element of `H¹(Q_L)`. -/
def val (L : ℝ) (u : H1Box3 L) : R3 → ℝ := ⇑(h1ValLp L u)

theorem val_add (u v : H1Box3 L) : val L (u + v) =ᵐ[μBox3 L] val L u + val L v := by
  unfold val; rw [map_add]; exact Lp.coeFn_add _ _

theorem val_sub (u v : H1Box3 L) : val L (u - v) =ᵐ[μBox3 L] val L u - val L v := by
  unfold val; rw [map_sub]; exact Lp.coeFn_sub _ _

theorem val_smul (c : ℝ) (u : H1Box3 L) : val L (c • u) =ᵐ[μBox3 L] c • val L u := by
  unfold val; rw [map_smul]; exact Lp.coeFn_smul _ _

/-- The real Sobolev constant `C₄`. -/
def C4 (L : ℝ) : ℝ := (sobolevConst4 L).toReal

theorem C4_nonneg (L : ℝ) : 0 ≤ C4 L := ENNReal.toReal_nonneg

theorem memLp_val_of_mem {u : H1Box3 L} (hu : u ∈ H10Box3 L hL) : MemLp (val L u) 4 (μBox3 L) :=
  (memLp_four_and_le_of_mem_H10 hL hu).1

theorem n4_val_le_of_mem {u : H1Box3 L} (hu : u ∈ H10Box3 L hL) :
    n4 (μBox3 L) (val L u) ≤ C4 L * ‖u‖ :=
  (memLp_four_and_le_of_mem_H10 hL hu).2

theorem n4_congr {μ : Measure R3} {f g : R3 → ℝ} (h : f =ᵐ[μ] g) : n4 μ f = n4 μ g := by
  unfold n4; rw [eLpNorm_congr_ae h]

theorem n4_add_le {μ : Measure R3} {f g : R3 → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    n4 μ (f + g) ≤ n4 μ f + n4 μ g := by
  unfold n4
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

theorem n4_smul {μ : Measure R3} (c : ℝ) (f : R3 → ℝ) : n4 μ (c • f) = |c| * n4 μ f := by
  unfold n4
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

variable {M : ℝ} {q : R3 → ℝ}

/-- The integrand of the cubic functional. -/
theorem integrable_cubic (hq : IsBddPot L M q) {a φ : R3 → ℝ} (ha : MemLp a 4 (μBox3 L))
    (hφ : MemLp φ 4 (μBox3 L)) :
    Integrable (fun x => q x * (a x * a x * (a x * φ x))) (μBox3 L) :=
  (abs_integral_mul4_le hq.nonneg hq.meas hq.bound ha ha ha hφ).1

theorem abs_integral_cubic_le (hq : IsBddPot L M q) {a φ : R3 → ℝ} (ha : MemLp a 4 (μBox3 L))
    (hφ : MemLp φ 4 (μBox3 L)) :
    |∫ x, q x * (a x * a x * (a x * φ x)) ∂(μBox3 L)| ≤
      M * (n4 (μBox3 L) a * n4 (μBox3 L) a * (n4 (μBox3 L) a * n4 (μBox3 L) φ)) :=
  (abs_integral_mul4_le hq.nonneg hq.meas hq.bound ha ha ha hφ).2

/-- The cubic functional `φ ↦ ∫_{Q_L} q a³ φ` on `H¹₀(Q_L)`, for `a ∈ L⁴`. -/
def cubicFun (hq : IsBddPot L M q) {a : R3 → ℝ} (ha : MemLp a 4 (μBox3 L)) :
    StrongDual ℝ (H10Box3 L hL) :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ x, q x * (a x * a x * (a x * val L φ x)) ∂(μBox3 L)
      map_add' := fun φ ψ => by
        have hφ := memLp_val_of_mem hL φ.2
        have hψ := memLp_val_of_mem hL ψ.2
        rw [← integral_add (integrable_cubic hq ha hφ) (integrable_cubic hq ha hψ)]
        refine integral_congr_ae ?_
        filter_upwards [val_add (φ : H1Box3 L) ψ] with x hx
        change q x * (a x * a x * (a x * val L ((φ : H1Box3 L) + ψ) x)) = _
        rw [hx, Pi.add_apply]; ring
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [val_smul c (φ : H1Box3 L)] with x hx
        change q x * (a x * a x * (a x * val L (c • (φ : H1Box3 L)) x)) = _
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
    (M * n4 (μBox3 L) a ^ 3 * C4 L) fun φ => by
      change ‖∫ x, q x * (a x * a x * (a x * val L φ x)) ∂(μBox3 L)‖ ≤ _
      rw [Real.norm_eq_abs]
      refine (abs_integral_cubic_le hq ha (memLp_val_of_mem hL φ.2)).trans ?_
      have h1 := n4_val_le_of_mem hL φ.2
      have h0 := n4_nonneg (μ := μBox3 L) a
      have hφ : ‖(φ : H1Box3 L)‖ = ‖φ‖ := rfl
      rw [hφ] at h1
      have := hq.nonneg
      calc M * (n4 (μBox3 L) a * n4 (μBox3 L) a * (n4 (μBox3 L) a * n4 (μBox3 L) (val L φ)))
          ≤ M * (n4 (μBox3 L) a * n4 (μBox3 L) a * (n4 (μBox3 L) a * (C4 L * ‖φ‖))) := by
            gcongr
        _ = M * n4 (μBox3 L) a ^ 3 * C4 L * ‖φ‖ := by ring

theorem cubicFun_apply (hq : IsBddPot L M q) {a : R3 → ℝ} (ha : MemLp a 4 (μBox3 L))
    (φ : H10Box3 L hL) :
    cubicFun hL hq ha φ = ∫ x, q x * (a x * a x * (a x * val L φ x)) ∂(μBox3 L) := rfl

theorem norm_cubicFun_le (hq : IsBddPot L M q) {a : R3 → ℝ} (ha : MemLp a 4 (μBox3 L)) :
    ‖cubicFun hL hq ha‖ ≤ M * n4 (μBox3 L) a ^ 3 * C4 L :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg hq.nonneg (pow_nonneg (n4_nonneg a) 3)) (C4_nonneg L)) _

/-- Lipschitz bound for the cubic functional:
`‖N(a) - N(b)‖ ≤ M C₄ ‖a - b‖₄ (‖a‖₄ + ‖b‖₄)²`. -/
theorem norm_cubicFun_sub_le (hq : IsBddPot L M q) {a b : R3 → ℝ} (ha : MemLp a 4 (μBox3 L))
    (hb : MemLp b 4 (μBox3 L)) :
    ‖cubicFun hL hq ha - cubicFun hL hq hb‖ ≤
      M * C4 L * n4 (μBox3 L) (a - b) * (n4 (μBox3 L) a + n4 (μBox3 L) b) ^ 2 := by
  have hd : MemLp (a - b) 4 (μBox3 L) := ha.sub hb
  have hM := hq.nonneg
  have hna := n4_nonneg (μ := μBox3 L) a
  have hnb := n4_nonneg (μ := μBox3 L) b
  have hnd := n4_nonneg (μ := μBox3 L) (a - b)
  have hC := C4_nonneg L
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
  have hφ := memLp_val_of_mem hL φ.2
  set f := val L φ
  have hφn : n4 (μBox3 L) f ≤ C4 L * ‖φ‖ := n4_val_le_of_mem hL φ.2
  have hfn := n4_nonneg (μ := μBox3 L) f
  let μ := μBox3 L
  have h1 := abs_integral_mul4_le hM hq.meas hq.bound hd ha ha hφ
  have h2 := abs_integral_mul4_le hM hq.meas hq.bound hd hb ha hφ
  have h3 := abs_integral_mul4_le hM hq.meas hq.bound hd hb hb hφ
  have hsplit : cubicFun hL hq ha φ - cubicFun hL hq hb φ =
      ∫ x, q x * ((a - b) x * a x * (a x * f x)) ∂μ +
        ∫ x, q x * ((a - b) x * b x * (a x * f x)) ∂μ +
        ∫ x, q x * ((a - b) x * b x * (b x * f x)) ∂μ := by
    rw [cubicFun_apply, cubicFun_apply, ← integral_sub (integrable_cubic hq ha hφ)
      (integrable_cubic hq hb hφ), ← integral_add h1.1 h2.1]
    have e := integral_add (μ := μBox3 L) (f := fun x => q x * ((a - b) x * a x * (a x * f x)) +
      q x * ((a - b) x * b x * (a x * f x))) (h1.1.add h2.1) h3.1
    rw [← e]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  rw [sub_apply, hsplit, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add h1.2 h2.2) h3.2).trans ?_
  set A := n4 μ a; set Bn := n4 μ b; set D := n4 μ (a - b); set Fn := n4 μ f
  have key : M * (D * A * (A * Fn)) + M * (D * Bn * (A * Fn)) + M * (D * Bn * (Bn * Fn)) ≤
      M * D * (A + Bn) ^ 2 * Fn := by
    have : M * D * (A + Bn) ^ 2 * Fn - (M * (D * A * (A * Fn)) + M * (D * Bn * (A * Fn)) +
        M * (D * Bn * (Bn * Fn))) = M * D * (A * Bn) * Fn := by ring
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hM hnd) (mul_nonneg hna hnb)) hfn]
  refine key.trans ?_
  calc M * D * (A + Bn) ^ 2 * Fn ≤ M * D * (A + Bn) ^ 2 * (C4 L * ‖φ‖) := by gcongr
    _ = M * C4 L * D * (A + Bn) ^ 2 * ‖φ‖ := by ring

end CubicFunctional

/-! ## Section 9: small-data solution of `Δu = q u³` by a Banach fixed point -/

section SmallData

variable {L : ℝ} (hL : 0 < L) {M : ℝ} {q : R3 → ℝ} (hq : IsBddPot L M q) {a0 : R3 → ℝ}

/-- The contraction constant `K = (1 + L²/12) M C₄`. -/
def contrK (L M : ℝ) : ℝ := (1 + L ^ 2 / 12) * M * C4 L

theorem contrK_nonneg (hq : IsBddPot L M q) : 0 ≤ contrK L M := by
  have := hq.nonneg; have := C4_nonneg L; unfold contrK; positivity

theorem memLp_shift (ha0 : MemLp a0 4 (μBox3 L)) (w : H10Box3 L hL) :
    MemLp (a0 + val L w) 4 (μBox3 L) :=
  ha0.add (memLp_val_of_mem hL w.2)

/-- The fixed-point map `w ↦ -G[q (a₀ + w)³]`, `G` the Dirichlet solution operator. -/
def fpMap (ha0 : MemLp a0 4 (μBox3 L)) (w : H10Box3 L hL) : H10Box3 L hL :=
  dirSolve hL (-cubicFun hL hq (memLp_shift hL ha0 w))

theorem n4_shift_le (ha0 : MemLp a0 4 (μBox3 L)) (w : H10Box3 L hL) :
    n4 (μBox3 L) (a0 + val L w) ≤ n4 (μBox3 L) a0 + C4 L * ‖w‖ :=
  (n4_add_le ha0 (memLp_val_of_mem hL w.2)).trans (by gcongr; exact n4_val_le_of_mem hL w.2)

theorem norm_fpMap_le (ha0 : MemLp a0 4 (μBox3 L)) (w : H10Box3 L hL) :
    ‖fpMap hL hq ha0 w‖ ≤ contrK L M * n4 (μBox3 L) (a0 + val L w) ^ 3 := by
  calc ‖fpMap hL hq ha0 w‖
      ≤ (1 + L ^ 2 / 12) * ‖-cubicFun hL hq (memLp_shift hL ha0 w)‖ := norm_dirSolve_le hL _
    _ ≤ (1 + L ^ 2 / 12) * (M * n4 (μBox3 L) (a0 + val L w) ^ 3 * C4 L) := by
        rw [ContinuousLinearMap.opNorm_neg]; gcongr; exact norm_cubicFun_le hL hq _
    _ = contrK L M * n4 (μBox3 L) (a0 + val L w) ^ 3 := by unfold contrK; ring

theorem norm_fpMap_sub_le (ha0 : MemLp a0 4 (μBox3 L)) (w₁ w₂ : H10Box3 L hL) :
    ‖fpMap hL hq ha0 w₁ - fpMap hL hq ha0 w₂‖ ≤
      contrK L M * n4 (μBox3 L) (val L ((w₁ - w₂ : H10Box3 L hL) : H1Box3 L)) *
        (n4 (μBox3 L) (a0 + val L w₁) + n4 (μBox3 L) (a0 + val L w₂)) ^ 2 := by
  have hd : n4 (μBox3 L) ((a0 + val L w₁) - (a0 + val L w₂)) =
      n4 (μBox3 L) (val L ((w₁ - w₂ : H10Box3 L hL) : H1Box3 L)) := by
    refine n4_congr ?_
    filter_upwards [val_sub (w₁ : H1Box3 L) w₂] with x hx
    change _ = val L ((w₁ : H1Box3 L) - w₂) x
    rw [hx]; simp only [Pi.add_apply, Pi.sub_apply]; ring
  calc ‖fpMap hL hq ha0 w₁ - fpMap hL hq ha0 w₂‖
      ≤ (1 + L ^ 2 / 12) * ‖-cubicFun hL hq (memLp_shift hL ha0 w₁) -
          -cubicFun hL hq (memLp_shift hL ha0 w₂)‖ := norm_dirSolve_sub_le hL _ _
    _ = (1 + L ^ 2 / 12) * ‖cubicFun hL hq (memLp_shift hL ha0 w₁) -
          cubicFun hL hq (memLp_shift hL ha0 w₂)‖ := by
        rw [neg_sub_neg, ← neg_sub, ContinuousLinearMap.opNorm_neg]
    _ ≤ (1 + L ^ 2 / 12) * (M * C4 L * n4 (μBox3 L) ((a0 + val L w₁) - (a0 + val L w₂)) *
          (n4 (μBox3 L) (a0 + val L w₁) + n4 (μBox3 L) (a0 + val L w₂)) ^ 2) := by
        gcongr; exact norm_cubicFun_sub_le hL hq _ _
    _ = _ := by rw [hd]; unfold contrK; ring

variable (a0) in
/-- The smallness condition `8 K (1 + C₄)³ ‖a₀‖₄² ≤ 1`. -/
def SmallData (L M : ℝ) : Prop :=
  8 * contrK L M * (1 + C4 L) ^ 3 * n4 (μBox3 L) a0 ^ 2 ≤ 1

theorem n4_shift_le_ball (ha0 : MemLp a0 4 (μBox3 L)) {w : H10Box3 L hL}
    (hw : ‖w‖ ≤ n4 (μBox3 L) a0) :
    n4 (μBox3 L) (a0 + val L w) ≤ (1 + C4 L) * n4 (μBox3 L) a0 := by
  have := mul_le_mul_of_nonneg_left hw (C4_nonneg L)
  linarith [n4_shift_le hL ha0 w]

theorem fpMap_mapsTo (ha0 : MemLp a0 4 (μBox3 L)) (hs : SmallData a0 L M)
    {w : H10Box3 L hL} (hw : ‖w‖ ≤ n4 (μBox3 L) a0) :
    ‖fpMap hL hq ha0 w‖ ≤ n4 (μBox3 L) a0 := by
  have hK := contrK_nonneg hq
  have hC := C4_nonneg L
  have hh0 : 0 ≤ n4 (μBox3 L) a0 := n4_nonneg _
  have hX0 : 0 ≤ contrK L M * (1 + C4 L) ^ 3 * n4 (μBox3 L) a0 ^ 2 :=
    mul_nonneg (mul_nonneg hK (pow_nonneg (by linarith) 3)) (sq_nonneg _)
  have hX : contrK L M * (1 + C4 L) ^ 3 * n4 (μBox3 L) a0 ^ 2 ≤ 1 := by
    unfold SmallData at hs; nlinarith
  calc ‖fpMap hL hq ha0 w‖ ≤ contrK L M * n4 (μBox3 L) (a0 + val L w) ^ 3 :=
        norm_fpMap_le hL hq ha0 w
    _ ≤ contrK L M * ((1 + C4 L) * n4 (μBox3 L) a0) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n4_nonneg _)
          (n4_shift_le_ball hL ha0 hw) 3) hK
    _ = (contrK L M * (1 + C4 L) ^ 3 * n4 (μBox3 L) a0 ^ 2) * n4 (μBox3 L) a0 := by ring
    _ ≤ 1 * n4 (μBox3 L) a0 := mul_le_mul_of_nonneg_right hX hh0
    _ = n4 (μBox3 L) a0 := one_mul _

theorem fpMap_lip (ha0 : MemLp a0 4 (μBox3 L)) (hs : SmallData a0 L M)
    {w₁ w₂ : H10Box3 L hL} (h₁ : ‖w₁‖ ≤ n4 (μBox3 L) a0) (h₂ : ‖w₂‖ ≤ n4 (μBox3 L) a0) :
    ‖fpMap hL hq ha0 w₁ - fpMap hL hq ha0 w₂‖ ≤ 1 / 2 * ‖w₁ - w₂‖ := by
  have hK := contrK_nonneg hq
  have hC := C4_nonneg L
  set C := C4 L
  set hh := n4 (μBox3 L) a0
  set K := contrK L M
  have hh0 : 0 ≤ hh := n4_nonneg _
  have hn1 := n4_shift_le_ball hL ha0 h₁
  have hn2 := n4_shift_le_ball hL ha0 h₂
  have hS : (n4 (μBox3 L) (a0 + val L w₁) + n4 (μBox3 L) (a0 + val L w₂)) ^ 2 ≤
      (2 * (1 + C) * hh) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (n4_nonneg _) (n4_nonneg _)) (by linarith) 2
  have hD : n4 (μBox3 L) (val L ((w₁ - w₂ : H10Box3 L hL) : H1Box3 L)) ≤ C * ‖w₁ - w₂‖ :=
    n4_val_le_of_mem hL (w₁ - w₂).2
  have hY0 : 0 ≤ 8 * K * (1 + C) ^ 2 * hh ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) (sq_nonneg _)) (sq_nonneg _)
  have hY : 8 * K * (1 + C) ^ 2 * hh ^ 2 * C ≤ 1 :=
    calc 8 * K * (1 + C) ^ 2 * hh ^ 2 * C ≤ 8 * K * (1 + C) ^ 2 * hh ^ 2 * (1 + C) :=
          mul_le_mul_of_nonneg_left (by linarith) hY0
      _ = 8 * K * (1 + C) ^ 3 * hh ^ 2 := by ring
      _ ≤ 1 := hs
  have hd0 := norm_nonneg (w₁ - w₂)
  calc ‖fpMap hL hq ha0 w₁ - fpMap hL hq ha0 w₂‖
      ≤ K * n4 (μBox3 L) (val L ((w₁ - w₂ : H10Box3 L hL) : H1Box3 L)) *
        (n4 (μBox3 L) (a0 + val L w₁) + n4 (μBox3 L) (a0 + val L w₂)) ^ 2 :=
        norm_fpMap_sub_le hL hq ha0 w₁ w₂
    _ ≤ K * (C * ‖w₁ - w₂‖) * (2 * (1 + C) * hh) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hD hK) hS (sq_nonneg _)
          (mul_nonneg hK (mul_nonneg hC hd0))
    _ = (8 * K * (1 + C) ^ 2 * hh ^ 2 * C) * ‖w₁ - w₂‖ / 2 := by ring
    _ ≤ 1 / 2 * ‖w₁ - w₂‖ := by nlinarith

/-- **Small-data solvability (abstract form).** If `a₀ ∈ L⁴` is small
(`8 K (1 + C₄)³ ‖a₀‖₄² ≤ 1`) there is exactly one `w ∈ H¹₀` with `‖w‖ ≤ ‖a₀‖₄` and
`∫ ∇w·∇v = -∫ q (a₀ + w)³ v` for all `v ∈ H¹₀`. -/
theorem exists_unique_small (ha0 : MemLp a0 4 (μBox3 L)) (hs : SmallData a0 L M) :
    ∃! w : H10Box3 L hL, ‖w‖ ≤ n4 (μBox3 L) a0 ∧
      ∀ v, dirForm0 L hL w v = -cubicFun hL hq (memLp_shift hL ha0 w) v := by
  have hfix : ∀ w, fpMap hL hq ha0 w = w ↔
      ∀ v, dirForm0 L hL w v = -cubicFun hL hq (memLp_shift hL ha0 w) v := by
    intro w
    constructor
    · intro h v
      have := dirSolve_spec hL (-cubicFun hL hq (memLp_shift hL ha0 w)) v
      rw [show dirSolve hL (-cubicFun hL hq (memLp_shift hL ha0 w)) = w from h] at this
      rw [this]; rfl
    · intro h
      exact (dirSolve_unique hL _ fun v => by rw [h v]; rfl).symm
  obtain ⟨w, ⟨hw, hTw⟩, huniq⟩ := exists_unique_fixed_in_ball (fpMap hL hq ha0) (n4_nonneg a0)
    (fun w hw => fpMap_mapsTo hL hq ha0 hs hw) (fun w₁ w₂ h₁ h₂ => fpMap_lip hL hq ha0 hs h₁ h₂)
  exact ⟨w, ⟨hw, (hfix w).1 hTw⟩, fun w' ⟨hw', h'⟩ => huniq w' ⟨hw', (hfix w').2 h'⟩⟩

include hq in
/-- **Small-data well-posedness of `Δu = q u³` on `Q_L`.** For boundary data `F ∈ H¹(Q_L)`
whose harmonic lift `H_F` has small `L⁴` norm, there is exactly one `u ∈ H¹(Q_L)` with
`u - F ∈ H¹₀`, `‖u - H_F‖ ≤ ‖H_F‖₄`, and `∫ ∇u·∇v + ∫ q u³ v = 0` for all `v ∈ H¹₀`. -/
theorem exists_unique_smallSol (F : H1Box3 L) (hH : MemLp (val L (harmLift hL F)) 4 (μBox3 L))
    (hs : SmallData (val L (harmLift hL F)) L M) :
    ∃! u : H1Box3 L, u - F ∈ H10Box3 L hL ∧
      ‖u - harmLift hL F‖ ≤ n4 (μBox3 L) (val L (harmLift hL F)) ∧
      ∀ v ∈ H10Box3 L hL, dirForm L u v +
        ∫ x, q x * (val L u x * val L u x * (val L u x * val L v x)) ∂(μBox3 L) = 0 := by
  obtain ⟨w, ⟨hw, hweq⟩, huniq⟩ := exists_unique_small hL hq hH hs
  have hint : ∀ (w : H10Box3 L hL) (v : H1Box3 L) (hv : v ∈ H10Box3 L hL),
      ∫ x, q x * (val L (harmLift hL F + w) x * val L (harmLift hL F + w) x *
        (val L (harmLift hL F + w) x * val L v x)) ∂(μBox3 L) =
        cubicFun hL hq (memLp_shift hL hH w) ⟨v, hv⟩ := by
    intro w v hv
    rw [cubicFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [val_add (harmLift hL F) (w : H1Box3 L)] with x hx
    rw [hx]
  have hweak : ∀ (w : H10Box3 L hL) (v : H1Box3 L) (hv : v ∈ H10Box3 L hL),
      dirForm L (harmLift hL F + w) v +
        ∫ x, q x * (val L (harmLift hL F + w) x * val L (harmLift hL F + w) x *
          (val L (harmLift hL F + w) x * val L v x)) ∂(μBox3 L) =
        dirForm0 L hL w ⟨v, hv⟩ + cubicFun hL hq (memLp_shift hL hH w) ⟨v, hv⟩ := by
    intro w v hv
    have h0 : dirForm L (harmLift hL F) v = 0 := dirForm_harmLift hL F hv
    have h2 : dirForm L (harmLift hL F + (w : H1Box3 L)) v =
        dirForm L (harmLift hL F) v + dirForm L w v := by
      rw [map_add]; rfl
    have h3 : dirForm0 L hL w ⟨v, hv⟩ = dirForm L w v := dirForm0_apply hL w ⟨v, hv⟩
    have h4 := hint w v hv
    linarith
  refine ⟨harmLift hL F + w, ⟨?_, ?_, fun v hv => ?_⟩, ?_⟩
  · have : harmLift hL F + (w : H1Box3 L) - F = (harmLift hL F - F) + w := by abel
    rw [this]; exact add_mem (harmLift_sub_mem hL F) w.2
  · rw [add_sub_cancel_left]; exact hw
  · rw [hweak w v hv, hweq ⟨v, hv⟩, neg_add_cancel]
  · rintro U ⟨hUF, hUn, hUeq⟩
    have hmem : U - harmLift hL F ∈ H10Box3 L hL := by
      have := sub_mem hUF (harmLift_sub_mem hL F)
      rwa [sub_sub_sub_cancel_right] at this
    obtain ⟨w', hw'⟩ : ∃ w' : H10Box3 L hL, (w' : H1Box3 L) = U - harmLift hL F :=
      ⟨⟨_, hmem⟩, rfl⟩
    have hU : U = harmLift hL F + w' := by rw [hw']; abel
    have hww : w' = w := by
      refine huniq w' ⟨?_, fun v => ?_⟩
      · change ‖(w' : H1Box3 L)‖ ≤ _; rw [hw']; exact hUn
      · have e := hUeq v v.2
        rw [hU, hweak w' v v.2] at e
        linarith
    rw [hU, hww]

end SmallData

end MathlibExt.Analysis.Scattering.SemilinearCubicCalderon3D
