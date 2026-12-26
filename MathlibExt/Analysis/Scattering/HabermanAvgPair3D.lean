/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgSlab3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSectorPair3D

/-!
# MS4 K1: the averaged agradestimate, pair by pair

K1a (kill test): in a modulation pair `(μ, ν)` with `μ ≤ ν`, the potential may be replaced by its
slab projection `P^{e₁}_{≤ν}`, multiplier `psi1 (ν⁻¹ ⟨e₁, ξ⟩)` (Haberman 2018, l.973-975): the
product of the two modulation pieces has Fourier support in `|⟨e₁, ξ⟩| ≤ (μ + ν)/(2π) ≤ ν`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanSectorFourier3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem psi1_eq_one {y : ℝ} (h : |y| ≤ 1) : psi1 y = 1 := by
  rw [psi1, bump1R.one_of_mem_closedBall (by simpa [bump1R, Real.norm_eq_abs] using h),
    Complex.ofReal_one]

theorem continuous_psi1 : Continuous psi1 := contDiff_psi1.continuous

theorem two_pi_abs_inner_e1_le {τ μ : ℝ} (F : HabFrame) {η : R3}
    (h : habMod τ F (freq η) ≤ μ) : 2 * Real.pi * |inner ℝ F.e1 η| ≤ μ := by
  have h1 : |inner ℝ F.e1 (freq η)| ≤ habMod τ F (freq η) := le_max_left _ _
  rw [freq, inner_smul_right, abs_mul, abs_of_pos (by positivity)] at h1
  exact h1.trans h

/-- **K1a (kill test)**: the slab projection `P^{e₁}_{≤ν}` can be inserted in a `(μ, ν)` pair. -/
theorem integral_pair_slab_eq {τ μ ν : ℝ} (hν : 0 < ν) (hμν : μ ≤ ν) (F : HabFrame)
    {H a b : R3 → ℂ} (hH : Integrable H) (ha : Integrable a) {K : ℝ} (haK : ∀ ξ, ‖a ξ‖ ≤ K)
    (ha2 : MemLp a 2) (hb : Integrable b) (hb2 : MemLp b 2)
    (haS : ∀ η, a η ≠ 0 → habMod τ F (freq η) ≤ μ)
    (hbT : ∀ ζ, b ζ ≠ 0 → habMod τ F (freq ζ) ≤ ν) :
    ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ b x) =
      ∫ x, 𝓕⁻ (fun ξ => psi1 (ν⁻¹ * inner ℝ F.e1 ξ) * H ξ) x * 𝓕⁻ a x * conj (𝓕⁻ b x) := by
  set Hp : R3 → ℂ := fun ξ => psi1 (ν⁻¹ * inner ℝ F.e1 ξ) * H ξ with hHp_def
  set Hq : R3 → ℂ := fun ξ => (1 - psi1 (ν⁻¹ * inner ℝ F.e1 ξ)) * H ξ with hHq_def
  have hcont : Continuous fun ξ : R3 => psi1 (ν⁻¹ * inner ℝ F.e1 ξ) :=
    continuous_psi1.comp (continuous_const.mul (continuous_const.inner continuous_id))
  have hIp : Integrable Hp :=
    hH.bdd_mul (c := 1) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_psi1_le _)
  have hIq : Integrable Hq :=
    hH.bdd_mul (c := 2) (continuous_const.sub hcont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (norm_sub_le _ _).trans (by
        rw [norm_one]; linarith [norm_psi1_le (ν⁻¹ * inner ℝ F.e1 ‹R3›)]))
  have hsplit : H = Hp + Hq := by funext ξ; simp only [Pi.add_apply, hHp_def, hHq_def]; ring
  have hF : 𝓕⁻ H = 𝓕⁻ Hp + 𝓕⁻ Hq := by rw [hsplit]; exact fourierInv_add_of_integrable hIp hIq
  have hf2 := memLp_fourierInv_two ha ha2
  have hg2 := memLp_fourierInv_two hb hb2
  have hzero : ∫ x, 𝓕⁻ Hq x * 𝓕⁻ a x * conj (𝓕⁻ b x) = 0 := by
    refine integral_fourierInv_triple_eq_zero hIq ha haK hb hb2 fun η ζ hη hζ => ?_
    have h1 := two_pi_abs_inner_e1_le F (haS η hη)
    have h2 := two_pi_abs_inner_e1_le F (hbT ζ hζ)
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hd : |inner ℝ F.e1 (ζ - η)| ≤ ν := by
      rw [inner_sub_right]
      have h3 : 2 * Real.pi * |inner ℝ F.e1 ζ - inner ℝ F.e1 η| ≤ 2 * ν := by
        have := abs_sub (inner ℝ F.e1 ζ) (inner ℝ F.e1 η)
        nlinarith [Real.pi_pos]
      by_contra hc
      push Not at hc
      nlinarith
    have hy : |ν⁻¹ * inner ℝ F.e1 (ζ - η)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hν), inv_mul_le_iff₀ hν, mul_one]; exact hd
    simp only [hHq_def, psi1_eq_one hy, sub_self, zero_mul]
  rw [hF]
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_triple hIp hf2 hg2) (by
    simpa [mul_assoc] using integrable_triple hIq hf2 hg2), hzero, add_zero]

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
