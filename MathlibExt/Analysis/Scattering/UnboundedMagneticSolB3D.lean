/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D

/-!
# Smooth tests give MS0's weak solutions (Theorem A, MS5b-1)

MS0 (frozen) defines `IsMagSolB P u Gu` by testing `magForm` over `B = ball 0 1` against every
`IsH10B` function. A CGO is built against smooth tests. This file closes the gap:

* `magIntegrand_eq_lin`: `magIntegrand P u Gu w Gw = Σⱼ αⱼ Gwⱼ + β w` with
  `αⱼ = Guⱼ + iAⱼu − gⱼu` and `β = −iΣⱼ Aⱼ(Guⱼ + iAⱼu) + g₀u − Σⱼ gⱼGuⱼ`;
* `memLp_magAlpha`, `memLp_magBeta`: `αⱼ ∈ L²(B_R)`, `β ∈ L^{6/5}(B_R)` when `A, g ∈ L³(B_R)`,
  `g₀ ∈ L^{3/2}(B_R)`, `u ∈ L⁶(B_R)`, `Gu ∈ L²(B_R)` (Hölder);
* `ae_grad_eq_zero_of_isH10B`: an `IsH10B` gradient vanishes a.e. off `B` (fundamental lemma on
  the open exterior, the sphere is null);
* `isMagSolB_of_smooth`: if `∫_{B_R} magIntegrand P u Gu θ ∇θ = 0` for every smooth `θ` with
  support in `B_R` (`R > 1`), then `IsMagSolB P u Gu`. Uses the MS5-K kill theorem
  `form_eq_zero_of_isH10B`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D

open MeasureTheory Metric Filter
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D

/-! ## Section 1: the linear decomposition of the integrand -/

/-- `αⱼ = Guⱼ + iAⱼu − gⱼu`. -/
def magAlpha (P : MagPot) (u : R3 → ℂ) (Gu : Fin 3 → R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  Gu j x + Complex.I * (P.A j x : ℂ) * u x - P.g j x * u x

/-- `β = −iΣⱼ Aⱼ(Guⱼ + iAⱼu) + g₀u − Σⱼ gⱼGuⱼ`. -/
def magBeta (P : MagPot) (u : R3 → ℂ) (Gu : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  -(Complex.I * ∑ j, (P.A j x : ℂ) * (Gu j x + Complex.I * (P.A j x : ℂ) * u x)) +
    P.g0 x * u x - ∑ j, P.g j x * Gu j x

theorem magIntegrand_eq_lin (P : MagPot) (u : R3 → ℂ) (Gu : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Gw : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand P u Gu w Gw x = (∑ j, magAlpha P u Gu j x * Gw j x) + magBeta P u Gu x * w x := by
  simp only [magIntegrand, magAlpha, magBeta, Fin.sum_univ_three]
  ring

/-! ## Section 2: Hölder memberships -/

theorem holderTriple_of_inv {p q r : ℝ≥0} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : p⁻¹ + q⁻¹ = r⁻¹) : ENNReal.HolderTriple (p : ℝ≥0∞) q r :=
  ⟨by rw [← ENNReal.coe_inv hp, ← ENNReal.coe_inv hq, ← ENNReal.coe_inv hr, ← ENNReal.coe_add, h]⟩

instance holderTriple_3_6_2 : ENNReal.HolderTriple 3 6 2 := by
  have := holderTriple_of_inv (p := 3) (q := 6) (r := 2) (by norm_num) (by norm_num) (by norm_num)
    (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  exact_mod_cast this

instance holderTriple_3_2_65 : ENNReal.HolderTriple 3 2 (6 / 5) := by
  have := holderTriple_of_inv (p := 3) (q := 2) (r := 6 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  rw [show ((6 / 5 : ℝ≥0) : ℝ≥0∞) = 6 / 5 by rw [ENNReal.coe_div (by norm_num)]; norm_num] at this
  exact_mod_cast this

instance holderTriple_32_6_65 : ENNReal.HolderTriple (3 / 2) 6 (6 / 5) := by
  have := holderTriple_of_inv (p := 3 / 2) (q := 6) (r := 6 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  rw [show ((6 / 5 : ℝ≥0) : ℝ≥0∞) = 6 / 5 by rw [ENNReal.coe_div (by norm_num)]; norm_num,
    show ((3 / 2 : ℝ≥0) : ℝ≥0∞) = 3 / 2 by rw [ENNReal.coe_div (by norm_num)]; norm_num] at this
  exact_mod_cast this

variable {μ : Measure R3} {P : MagPot} {u : R3 → ℂ} {Gu : Fin 3 → R3 → ℂ}

theorem memLp_A_mul (hA : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 μ) (hu : MemLp u 6 μ) (j : Fin 3) :
    MemLp (fun x => (P.A j x : ℂ) * u x) 2 μ := (hA j).fun_mul hu

theorem memLp_magAlpha (hA : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 μ)
    (hg : ∀ j, MemLp (P.g j) 3 μ) (hu : MemLp u 6 μ) (hGu : ∀ j, MemLp (Gu j) 2 μ) (j : Fin 3) :
    MemLp (magAlpha P u Gu j) 2 μ := by
  have h1 : MemLp (fun x => Complex.I * (P.A j x : ℂ) * u x) 2 μ :=
    ((memLp_A_mul hA hu j).const_mul Complex.I).ae_eq
      (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)
  exact ((hGu j).add h1).sub ((hg j).fun_mul hu)

theorem memLp_magBeta (hA : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 μ)
    (hg : ∀ j, MemLp (P.g j) 3 μ) (hg0 : MemLp P.g0 (3 / 2) μ) (hu : MemLp u 6 μ)
    (hGu : ∀ j, MemLp (Gu j) 2 μ) :
    MemLp (magBeta P u Gu) (6 / 5) μ := by
  have hin : ∀ j, MemLp (fun x => Gu j x + Complex.I * (P.A j x : ℂ) * u x) 2 μ := fun j =>
    (hGu j).add (((memLp_A_mul hA hu j).const_mul Complex.I).ae_eq
      (Eventually.of_forall fun x => (mul_assoc _ _ _).symm))
  have hs1 : MemLp (fun x => ∑ j, (P.A j x : ℂ) * (Gu j x + Complex.I * (P.A j x : ℂ) * u x))
      (6 / 5) μ :=
    memLp_finsetSum _ (fun j _ => (hA j).fun_mul (hin j))
  have hs2 : MemLp (fun x => ∑ j, P.g j x * Gu j x) (6 / 5) μ :=
    memLp_finsetSum _ (fun j _ => (hg j).fun_mul (hGu j))
  exact ((hs1.const_mul Complex.I).neg.add (hg0.fun_mul hu)).sub hs2 |>.ae_eq
    (Eventually.of_forall fun x => rfl)

/-! ## Section 3: `IsH10B` gradients vanish off `B` -/

theorem ae_grad_eq_zero_of_isH10B {w : R3 → ℂ} {Gw : Fin 3 → R3 → ℂ} (hw : IsH10B w Gw)
    (j : Fin 3) : ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → Gw j x = 0 := by
  obtain ⟨-, -, hG2, hweak, hw0⟩ := hw
  set U : Set R3 := (closedBall (0 : R3) 1)ᶜ
  have hU : IsOpen U := isClosed_closedBall.isOpen_compl
  have hloc : LocallyIntegrableOn (Gw j) U volume :=
    ((hG2 j).locallyIntegrable (by norm_num)).locallyIntegrableOn U
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgU => by
    set φ : R3 → ℂ := fun x => (g x : ℂ)
    have hφ : IsTest φ := ⟨Complex.ofRealCLM.contDiff.comp hg,
      hgc.comp_left Complex.ofReal_zero⟩
    have htφ : tsupport φ ⊆ U := (tsupport_comp_subset Complex.ofReal_zero g).trans hgU
    have h0 : ∫ x, w x * pd j φ x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hw0] with x hx
      by_cases hxt : x ∈ tsupport φ
      · have : x ∉ ball (0 : R3) 1 := fun hb =>
          htφ hxt (ball_subset_closedBall hb)
        simp [hx this]
      · simp [pd, fderiv_of_notMem_tsupport ℝ hxt]
    have h1 := hweak φ hφ j
    rw [h0, eq_comm, neg_eq_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [φ, Complex.real_smul, mul_comm]
  have hsph : ∀ᵐ x ∂(volume : Measure R3), x ∉ sphere (0 : R3) 1 :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 1)
  filter_upwards [hzero, hsph] with x hx hxs hxb
  refine hx ?_
  simp only [U, Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  simp only [mem_ball, dist_zero_right, not_lt] at hxb
  simp only [mem_sphere, dist_zero_right] at hxs
  exact lt_of_le_of_ne hxb (Ne.symm hxs)

/-! ## Section 4: smooth tests in `B_R` give `IsMagSolB` -/

/-- **MS5b-1.** A weak `H¹(B)` function whose form vanishes on smooth tests supported in `B_R`
(`R > 1`) solves MS0's equation in the frozen `IsH10B` sense. -/
theorem isMagSolB_of_smooth {R : ℝ} (hR : 1 < R)
    (hA : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 (volume.restrict (ball (0 : R3) R)))
    (hg : ∀ j, MemLp (P.g j) 3 (volume.restrict (ball (0 : R3) R)))
    (hg0 : MemLp P.g0 (3 / 2) (volume.restrict (ball (0 : R3) R)))
    (hH1 : IsH1B u Gu) (hu : MemLp u 6 (volume.restrict (ball (0 : R3) R)))
    (hGu : ∀ j, MemLp (Gu j) 2 (volume.restrict (ball (0 : R3) R)))
    (hsm : ∀ θ, IsTest θ → tsupport θ ⊆ ball (0 : R3) R →
      ∫ x in ball (0 : R3) R, magIntegrand P u Gu θ (fun j => pd j θ) x = 0) :
    IsMagSolB P u Gu := by
  refine ⟨hH1, fun w Gw hw => ?_⟩
  have hsol : ∀ θ, IsTest θ → tsupport θ ⊆ ball (0 : R3) R →
      ∫ x in ball (0 : R3) R, (∑ j, magAlpha P u Gu j x * pd j θ x) + magBeta P u Gu x * θ x =
        0 := fun θ hθ hts => by
    rw [← hsm θ hθ hts]
    exact integral_congr_ae (Eventually.of_forall fun x => (magIntegrand_eq_lin _ _ _ _ _ x).symm)
  have key := form_eq_zero_of_isH10B hR (memLp_magAlpha hA hg hu hGu)
    (memLp_magBeta hA hg hg0 hu hGu) hsol hw
  have hR' : ∫ x in ball (0 : R3) R, magIntegrand P u Gu w Gw x = 0 := by
    rw [← key]
    exact integral_congr_ae (Eventually.of_forall fun x => magIntegrand_eq_lin _ _ _ _ _ x)
  have hgz := fun j => ae_grad_eq_zero_of_isH10B hw j
  have hsub : ball (0 : R3) 1 ⊆ ball (0 : R3) R := ball_subset_ball hR.le
  unfold magForm
  rw [← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_ball.nullMeasurableSet hsub, hR']
  filter_upwards [hw.2.2.2.2, hgz 0, hgz 1, hgz 2] with x h0 h1 h2 h3 hx
  have hxb : x ∉ ball (0 : R3) 1 := hx.2
  have hG : ∀ j, Gw j x = 0 := fun j => by
    fin_cases j
    · exact h1 hxb
    · exact h2 hxb
    · exact h3 hxb
  simp [magIntegrand, h0 hxb, hG]

end MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
