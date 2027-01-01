/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FamilyGeodCore3D
public import MathlibExt.Analysis.Scattering.CapToEuclid3D
public import MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-!
# The frame geodesic ODE on a polar cap chart of any metric (5d step 6, class family)

For a smooth metric `G` and a polar cap chart with `s₀ > 0`:

* `law_chart`: `DΨ Γ^{Ψ*G}(a, b) = Γ^G(Ψ w)(DΨ a, DΨ b) + D²Ψ(a, b)` (`chrMap_pullBy`).
* `cov_chart`: `∇_{V_i} V_j = Σ_k Γp k i j V_k` in the form `FamilyGeodCore3D` takes.
* `hasDerivAt_vel_chart`: a curve with frame velocity `vel` whose image `Ψ ∘ γ` has velocity `U`
  solving the `G`-geodesic equation at `t` solves `vel' = -Γp(vel, vel)` at `t`, wherever the frame
  is independent (`x ≠ 0`).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology

noncomputable section

namespace MathlibExt.Analysis.Scattering.FamilyChart3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.CapToEuclid3D (chrMap chrMap_apply chrMap_pullBy
  pullMetric_eq_pullBy)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ} {G : Form3D}

/-- `DΨ` is onto when `s₀ > 0`. -/
lemma surj_fderiv_Ψ (hs : 0 < s₀ r d η) (w : E3) :
    Function.Surjective (fderiv ℝ (Ψ O r d η) w) := by
  have hinj : Function.Injective (fderiv ℝ (Ψ O r d η) w) := by
    intro a b h
    have := fderiv_Ψ_injective hs w (a := a - b) (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.1 this
  exact (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (Ψ O r d η) w : E3 →ₗ[ℝ] E3))).1 hinj

lemma inj_fderiv_Ψ (hs : 0 < s₀ r d η) (w : E3) :
    Function.Injective (fderiv ℝ (Ψ O r d η) w) := fun a b h =>
  sub_eq_zero.1 (fderiv_Ψ_injective hs w (a := a - b) (by rw [map_sub, h, sub_self]))

/-- **The Christoffel law of the pulled metric.** -/
theorem law_chart (hs : 0 < s₀ r d η)
    (hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G)
    (w a b : E3) :
    fderiv ℝ (Ψ O r d η) w (chrMap (pullMetric O r d η G) w a b) =
      chrMap G (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w a) (fderiv ℝ (Ψ O r d η) w b) +
        fderiv ℝ (fderiv ℝ (Ψ O r d η)) w a b := by
  rw [pullMetric_eq_pullBy]
  refine chrMap_pullBy contDiff_Ψ (hG.smooth.differentiable (by norm_num)) hG.symm
    (fun z a ha => ?_) (surj_fderiv_Ψ hs w) a b
  obtain ⟨C, hC, hCG⟩ := hG.coercive z
  exact lt_of_lt_of_le (by have := norm_pos_iff.2 ha; positivity) (hCG a)

/-- **`∇_{V_i} V_j = Σ_k Γp k i j V_k`** in the form of the core lemma. -/
lemma cov_chart (hs : 0 < s₀ r d η) (w : E3) (i j : Fin 3) :
    fderiv ℝ (fun w => frame r d η w j) w (frame r d η w i) +
        chrMap (pullMetric O r d η G) w (frame r d η w i) (frame r d η w j) =
      ∑ k, Γp r d η (pullMetric O r d η G) w k i j • frame r d η w k := by
  rw [← cov_frame hs w i j, cov, chrMap_apply]
  simp only [Finset.sum_smul]

/-- **The frame geodesic ODE from a `G`-geodesic after `Ψ`.** -/
theorem hasDerivAt_vel_chart (hs : 0 < s₀ r d η)
    (hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G)
    {γ vel U : ℝ → E3} {t : ℝ} {D : E3}
    (hγ : HasDerivAt γ (∑ i, vel t i • frame r d η (γ t) i) t)
    (hline : ∀ᶠ s in 𝓝 t, fderiv ℝ (Ψ O r d η) (γ s) (∑ i, vel s i • frame r d η (γ s) i) = U s)
    (hU : HasDerivAt U (-chrMap G (Ψ O r d η (γ t)) (U t) (U t)) t)
    (hvel : HasDerivAt vel D t) (hx : xc r d η (γ t) ≠ 0) :
    HasDerivAt vel (WithLp.toLp 2 fun k => -∑ i, ∑ j,
      Γp r d η (pullMetric O r d η G) (γ t) k i j * vel t i * vel t j) t := by
  have hind : ∀ c : Fin 3 → ℝ, ∑ k, c k • frame r d η (γ t) k = 0 → ∀ k, c k = 0 := by
    intro c hc k
    have hsc : scale r d η (γ t) k ≠ 0 := by
      have hρ : 0 < ρc r d η (γ t) := ρc_pos hs _
      unfold scale; split_ifs
      · exact div_ne_zero (pow_ne_zero 2 hx) hρ.ne'
      · exact hx
    have h := congrArg (fun v : E3 => v k) hc
    have h2 : (∑ i, c i • frame r d η (γ t) i) k = c k * scale r d η (γ t) k := by
      fin_cases k <;> simp [Fin.sum_univ_three, frame, e]
    simp only at h
    rw [h2] at h
    simpa [PiLp.zero_apply, hsc] using h
  exact MathlibExt.Analysis.Scattering.FamilyGeodCore3D.hasDerivAt_vel_of_geod
    (fun i => (contDiff_frame (n := 1) hs i).differentiable one_ne_zero) (cov_chart hs)
    contDiff_Ψ (law_chart hs hG) (inj_fderiv_Ψ hs) hγ hline hU hvel hind

end MathlibExt.Analysis.Scattering.FamilyChart3D
