/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
public import MathlibExt.Analysis.Scattering.ChordCapFormKernel3D

/-!
# The weighted cap form as a kernel form (`BR-13n`, piece `WA3`): chord velocities

A shell chord is the exponential map near its launch (`shellGeodesic_eq_expMap`); here its
velocity is too: `t • γ'(t) = ∂ₛφ(z, t v)(1)`, the arrival velocity at time `1` of the geodesic
launched with `t v`. This is what turns a weight `W(γ t, γ' t)` along the chord into a function
of the end point `y = exp_z(t v)` on each sheet.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.ThinCapAttKernel3D

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **The velocity of a shell chord near its launch.** Under the hypotheses of
`shellGeodesic_eq_expMap`, `t • γ'(t) = ∂ₛφ(z, t v)(1)` for `|t| < τ`. -/
theorem shellGeodesic_vel_eq (hF : IsGeodesicFamily g W C S δ T φ P) {γ γ' γ'' : ℝ → E3}
    {r₀ R a b : ℝ} (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b)
    (hshell : outerShell3D r₀ R ⊆ W) {z v : E3} (h0 : γ 0 = z) (h0' : γ' 0 = v) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P) (hτa : τ ≤ -a)
    (hτb : τ ≤ b) (hτv : τ * ‖v‖ ≤ ρ) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) :
    t • γ' t = (φ (z, t • v) 1).2 := by
  have htτ : |t| < τ := abs_lt.2 ht
  obtain ⟨τ', htτ', hτ'τ⟩ := exists_between htτ
  have hτ'0 : 0 < τ' := (abs_nonneg t).trans_lt htτ'
  set q : E3 × E3 := (z, τ' • v)
  have hq : q ∈ P := hP _ (by
    rw [mem_ball_zero_iff]; exact norm_smul_lt_of_le hτ'0.le hτ'τ hρ hτv)
  have hT1 : (1 : ℝ) < T := hF.one_lt
  have hcs : ∀ s ∈ Icc (-τ') τ', τ'⁻¹ * s ∈ Ioo (-T) T := fun s hs => by
    have h1 : |τ'⁻¹ * s| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hτ'0, inv_mul_le_iff₀ hτ'0, mul_one]; exact abs_le.2 hs
    exact abs_lt.1 (h1.trans_lt hT1)
  set k : ℝ → E3 × E3 := fun s => scaleVel τ'⁻¹ (φ q (τ'⁻¹ * s))
  set f : ℝ → E3 × E3 := fun s => (γ s, γ' s)
  have hab : ∀ s ∈ Icc (-τ') τ', s ∈ Ioo a b := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfk := geodesic_eqOn hF (f := f) (k := k) (b := τ')
    (fun s hs => by
      have hsab := hab s hs
      have hn : Icc a b ∈ 𝓝 s := Icc_mem_nhds hsab.1 hsab.2
      have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hsab
      have hsh := hγ.in_shell s hsI
      have hco : IsCoercive (g (γ s)) := hF.coercive _ (hshell hsh)
      have h1 := (hγ.hasDeriv_γ s hsI).hasDerivAt hn
      have h2 := (hγ.hasDeriv_γ' s hsI).hasDerivAt hn
      refine ⟨(h1.prodMk h2).congr_deriv ?_, hshell hsh⟩
      simp only [geodesicField, f, eq_christoffel_of_koszul hco (hγ.ode s hsI)])
    (fun s hs => ⟨hasDerivAt_scaleVel_flow hF hq _ (hcs s hs), by
      simpa [k, scaleVel_apply] using (hF.C_subset (hF.mem_C hq (hcs s hs))).1⟩)
    (by simp [f, k, h0, h0', hF.init _ hq, scaleVel_apply, q, smul_smul,
      inv_mul_cancel₀ hτ'0.ne'])
    hτ'0
  have htI : t ∈ Ioo (-τ') τ' := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h := congrArg Prod.snd (hfk htI)
  simp only [f, k, scaleVel_apply] at h
  have htv : (z, t • v) ∈ P := hP (t • v) (by
    rw [mem_ball_zero_iff, norm_smul]
    rcases (norm_nonneg v).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact hρ
    · exact (mul_lt_mul_of_pos_right htτ h).trans_le hτv)
  have hcv : (τ'⁻¹ * t) • (τ' • v) = t • v := by
    rw [smul_smul]; congr 1; field_simp
  have hfs := flow_smul hF hq (c := τ'⁻¹ * t) (by rw [hcv]; exact htv)
    ⟨by linarith [hT1], hT1⟩ (by rw [mul_one]; exact hcs t (Ioo_subset_Icc_self htI))
  rw [hcv, mul_one] at hfs
  rw [hfs, scaleVel_apply, h, smul_smul, mul_comm]

end MathlibExt.Analysis.Scattering.ThinCapAttKernel3D
