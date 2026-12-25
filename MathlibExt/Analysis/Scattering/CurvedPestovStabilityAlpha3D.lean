/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStability3D
public import MathlibExt.Analysis.Scattering.CurvedPestovTailEstimateAlpha3D
public import MathlibExt.Analysis.Scattering.CurvedPestovCapGeometry3D

/-!
# Tensor ray transform stability with some positive curvature (TENSOR-TOMO-POS-3D, rung 4)

AH104's `exists_tensor_stability` assumes `K ≤ 0`, and uses it only through the mode estimate
`wNormSq_quad_add_mode_one_le`. Here that estimate is replaced by its `α`-controlled version
`wNormSq_quad_add_mode_one_le_alpha` (Paternain–Salo–Uhlmann tail estimate, `α > 3/8`), which allows
positive curvature. The geometry hypotheses (`ConvexFoliation`, `StrictlyConvexOver`) are unchanged.

## Credits and scope
The form of the estimate (interior `H¹`-in-direction norm of `I f` on the sphere bundle over `Ω`)
is AH104's. Published stability for the geodesic ray transform on tensors under a convex foliation,
`n ≥ 3`, is Stefanov–Uhlmann–Vasy (J. Anal. Math. 2018, arXiv:1410.5145); the cap metric here has a
convex foliation (`CurvedPestovCapGeometry3D.convexFoliation_cap`). Paternain–Salo–Uhlmann
(arXiv:1404.7009) state injectivity results only; they supply the `α`-controlled route (Def. 4.1,
Lemma 5.3, Thm 9.1 analogues) used to drop `K ≤ 0`. This file formalizes a known result; it is not
claimed new. Rank-2 tensors, dimension 3, conformal metrics `e^{2μ}δ`, tensors supported in a
compact subset of `Ω`.

## Main results
* `exists_tensor_stability_alpha`: the AH104 estimate
  `∫_Ω e^{-μ}|f − dˢW|² ≤ C ∫_Ω ∫_{S²}(|I f|² + |∇_s I f|²)` under
  `AlphaControlledOn μ Ω α`, `α > 3/8`.
* `exists_tensor_stability_cap`: the cap `μ = −ε|x|²` (`K = 4ε > 0` at `0`) on `ball 0 ρ`, `ρ ≤ 1`,
  `ε ≤ 1/400`, from the cap's convex foliation and strict convexity as hypotheses.
* `exists_tensor_stability_cap_ball`: the same with those hypotheses discharged by
  `CurvedPestovCapGeometry3D.convexFoliation_cap` / `strictlyConvexOver_cap` (`ε (R+1)² < 1/2`).
* `exists_eq_symDeriv_of_rayTensor_eq_zero_cap`: on the cap, `I f = 0` gives `f = dˢW`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStability3D

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (geoX_congr)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation tilt contDiff_tilt
  ballDefining contDiff_ballDefining ball_eq_ballDefining convexFoliation_flat
  convexFoliation_tilt curvForm_tilt_nonpos)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D (StrictlyConvexOver
  strictlyConvexOver_flat strictlyConvexOver_tilt)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv conformalChristoffel)

noncomputable section

local notation "P3" => CurvedPestovTensorTomography3D.Phase 3
local notation "E3" => CurvedPestovTensorTomography3D.Ed 3


variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

theorem exists_tensor_stability_alpha {α : ℝ} (hα : 3 / 8 < α)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) (hαc : AlphaControlledOn μ Ω α)
    {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧ (∀ k, ∀ x ∈ frontier Ω, W k x = 0) ∧
        ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 ≤
          C * ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas := by
  have hμ3 : ContDiff ℝ 3 μ := by
    exact_mod_cast hμ.of_le (m := ((3 : ℕ) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)
  have hμd : Differentiable ℝ μ := hμ3.differentiable (by norm_num)
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  obtain ⟨k, hk, hk0, hT⟩ := exists_transport_with_source hμ hR hh hfol hΩ hΩR hsc hKc hKΩ
  -- radial profile
  let ψb : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set ψ : ℝ → ℝ := fun t => ψb t with hψdef
  have hψ : ContDiff ℝ 3 ψ := ψb.contDiff
  have hψ1 : ψ 1 = 1 := ψb.one_of_mem_closedBall (by simp [ψb])
  have hψ0 : ∀ r < (1 / 2 : ℝ), ψ r = 0 := fun r hr => ψb.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; simp only [ψb]; linarith)
  have hψb : ∀ r, (3 / 2 : ℝ) < r → ψ r = 0 := fun r hr => ψb.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; simp only [ψb]; linarith)
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  set χ : ℝ → ℝ := fun r => ψ r * r with hχdef
  have hχ : ContDiff ℝ 3 χ := hψ.mul contDiff_id
  have hχ0 : ∀ r < (1 / 2 : ℝ), χ r = 0 := fun r hr => by simp [hχdef, hψ0 r hr]
  have hχb : ∀ r, (3 / 2 : ℝ) < r → χ r = 0 := fun r hr => by simp [hχdef, hψb r hr]
  obtain ⟨C, hC0, hC⟩ := exists_source_bound hμ.continuous (hχ.of_le (by norm_num)) ha hχ0 hχb
    hΩo hΩR (hk.of_le (by norm_num)) hk0
  obtain ⟨c, hc, hlow⟩ := exists_wNormSq_lower_bound hψ.continuous ha hψ0 hψb hψ1
  set c' : ℝ := 2 / 3 + 12 / (32 * α - 12) with hc'
  set κ : ℝ := max 1 (c' / 2) with hκ
  have hκ0 : 0 ≤ κ := le_trans zero_le_one (le_max_left _ _)
  refine ⟨κ * C / c, by positivity, fun f hf hfs hfK => ?_⟩
  obtain ⟨g, j, hg, hj, hgR, hg0, hjI, hXg⟩ := hT f hf hfK
  set w : P3 → ℝ := homExt ψ g with hw
  set G : P3 → ℝ := homExt χ fun q => k q * j q with hG
  have hwC : ContDiff ℝ 3 w := by
    have := contDiff_homExt (n := 3) (by exact_mod_cast hψ) ha hψ0 (g := g) (by exact_mod_cast hg)
    exact_mod_cast this
  have hGC : ContDiff ℝ 3 G := by
    have := contDiff_homExt (n := 3) (by exact_mod_cast hχ) ha hχ0 (g := fun q => k q * j q)
      (by exact_mod_cast hk.mul hj)
    exact_mod_cast this
  have hA : PestovAdmissible Ω w := by
    refine ⟨hwC, hasCompactSupport_homExt hψb hgR, ?_, 1 / 2, ha,
      fun x ξ hξ => homExt_eq_zero_of_norm_lt hψ0 g x ξ hξ⟩
    intro x hx ξ
    by_cases hξ : ξ = 0
    · exact homExt_eq_zero_of_norm_lt hψ0 g x ξ (by simp [hξ])
    · have : g (x, ‖ξ‖⁻¹ • ξ) = 0 := hg0 x hx _ (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)])
      simp [hw, homExt, dirMap, this]
  have hGc : HasCompactSupport G := hasCompactSupport_homExt hχb (M := R) fun q hq => by
    rw [hk0 q fun h => by have := hΩR h; simp at this; linarith, zero_mul]
  have hA1 := pestovAdmissible_fibreProj hA 1
  set W := modeCovector μ w with hWdef
  have hWC : ∀ l, ContDiff ℝ 3 (W l) := fun l => by
    have := contDiff_modeCovector (n := 3) (by exact_mod_cast hμ3) (w := w)
      (by exact_mod_cast hA1.1) l
    exact_mod_cast this
  have hWd : ∀ l, Differentiable ℝ (W l) := fun l => (hWC l).differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  -- the quadratic right-hand side
  have hsph : ∀ q : P3, q.2 ≠ 0 → ‖(dirMap q).2‖ = 1 := fun q hq => by
    simp [dirMap, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
  have hGX : ∀ q : P3, q.1 ∈ Ω → G q - geoX μ w q =
      homExt χ (fun p => Real.exp (-μ p.1) ^ 2 * quadForm (fun i j => f i j p.1) p.2) q := by
    intro q hq
    rw [hw, geoX_homExt_eq μ hψd ha hψ0 hgd q]
    by_cases hξ : q.2 = 0
    · simp [hG, homExt, hξ, hχ0 0 ha]
    · have := hXg q.1 hq _ (hsph q hξ)
      simp only [hG, homExt]
      rw [show geoX μ g (dirMap q) = geoX μ g (q.1, (dirMap q).2) from rfl, this]
      simp only [quadForm, dirMap, hχdef]
      ring
  have hX1 : ∀ q : P3, geoX μ (fibreProj 1 w) q = -homExt χ
      (fun p => Real.exp (-μ p.1) ^ 2 * quadForm (fun i j => symDeriv μ W i j p.1) p.2) q := by
    intro q
    have hcd : Differentiable ℝ (covecFn μ W) := by
      have := contDiff_covecFn (n := 3) (by exact_mod_cast hμ3) (W := W)
        (fun l => by exact_mod_cast hWC l)
      exact this.differentiable (by norm_num)
    rw [hw, fibreProj_one_homExt μ hψ1 (hψ0 0 ha) g, ← hw, ← hWdef,
      geoX_homExt_eq μ hψd ha hψ0 hcd q]
    simp only [homExt, geoX_covecFn hμd hWd, hχdef]
    ring
  have hFQ : IsFibreQuad (fun p => G p - geoX μ w p) Ω := by
    intro x hx r hr
    refine ⟨fun i j => χ r * (Real.exp (-μ x) ^ 2 * (r⁻¹ ^ 2 * f i j x)), fun ξ hξ => ?_⟩
    simp only [hGX (x, ξ) hx, homExt, dirMap, quadForm, hξ, Finset.mul_sum, PiLp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hmain0 := wNormSq_quad_add_mode_one_le_alpha hμ3 hΩo hΩc hα hαc hA (hGC.of_le (by norm_num))
    hGc ha (fun x ξ hξ => homExt_eq_zero_of_norm_lt hχ0 _ x ξ hξ) hFQ
  have hwG := wNormSq_nonneg μ Ω G
  have hvG : 0 ≤ vEnergy (fun x => Real.exp (3 * μ x)) 0 G G :=
    integral_nonneg fun q => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hmain : wNormSq μ Ω (fun p => G p - geoX μ w p + geoX μ (fibreProj 1 w) p) ≤
      κ * (2 * wNormSq μ Ω G + 2 * vEnergy (fun x => Real.exp (3 * μ x)) 0 G G) := by
    have h1 : (1 : ℝ) ≤ κ := le_max_left _ _
    have h2 : c' / 2 ≤ κ := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 hwG, mul_le_mul_of_nonneg_right h2 hvG]
  have hl := hlow μ hμ.continuous Ω hΩo R hΩR (fun i j x => f i j x - symDeriv μ W i j x)
    (fun i j => (hf i j).continuous.sub (continuous_symDeriv (hμ3.of_le (by norm_num))
      (fun l => (hWC l).of_le (by norm_num)) i j))
    (fun i j x => by simp only [hfs i j x, symDeriv_symm μ W i j x])
    (fun p => G p - geoX μ w p + geoX μ (fibreProj 1 w) p) (fun q hq => by
      simp only [hGX q hq.1, hX1 q, homExt, quadForm, sub_mul, Finset.sum_sub_distrib]
      ring)
  refine ⟨W, hWC, fun l x hx => ?_, ?_⟩
  · simp [hWdef, modeCovector, hA1.2.2.1 x hx]
  have hdir : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → dirEnergy j (x, s) =
      rayTensor hμ hR f x s ^ 2 + ‖fderiv ℝ (rayTensor hμ hR f x) s‖ ^ 2 := by
    intro x hx s hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hev : (fun ξ : E3 => j (x, ‖ξ‖⁻¹ • ξ)) =ᶠ[𝓝 s] rayTensor hμ hR f x := by
      filter_upwards [isOpen_ne.mem_nhds hs0] with ξ hξ using hjI x hx ξ hξ
    rw [← hev.fderiv_eq, norm_fderiv_dir_sq (hj.differentiable (by norm_num)) x hs,
      ← hjI x hx s hs0, hs]
    simp [dirEnergy]
  have hint : ∫ x in Ω, ∫ s, dirEnergy j (x, (s : E3)) ∂sphMeas =
      ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
        ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas :=
    setIntegral_congr_fun hΩo.measurableSet fun x hx =>
      integral_congr_ae (Eventually.of_forall fun s => hdir x hx s (by simp))
  rw [← hint, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  refine hl.trans (hmain.trans (le_of_le_of_eq
    (mul_le_mul_of_nonneg_left (hC j (hj.of_le (by norm_num))) hκ0) (by ring)))

/-- **Stability on the positive-curvature cap** `g = e^{−2ε|x|²}δ` (`K = 4ε > 0` at the origin,
`curvForm_cap_origin`), on `Ω = ball 0 ρ` with `ρ ≤ min R 1`, `0 ≤ ε ≤ 1/400`. The convex foliation
and strict convexity of `|x|² − ρ²` for the cap metric are hypotheses here. -/
theorem exists_tensor_stability_cap {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 400) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hρ1 : ρ ≤ 1)
    (hfol : ConvexFoliation (capFactor ε) hR (ballDefining ρ))
    (hsc : StrictlyConvexOver (capFactor ε) hR (ballDefining ρ) (closedBall 0 ρ))
    {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
        ∫ x in ball (0 : E3) ρ, Real.exp (-capFactor ε x) *
            ∑ i, ∑ j, (f i j x - symDeriv (capFactor ε) W i j x) ^ 2 ≤
          C * ∫ x in ball (0 : E3) ρ, ∫ s, (rayTensor (contDiff_capFactor ε) hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor (contDiff_capFactor ε) hR f x) (s : E3)‖ ^ 2) ∂sphMeas :=
  exists_tensor_stability_alpha (contDiff_capFactor ε) hR (α := 1 / 2) (by norm_num)
    (contDiff_ballDefining ρ) hfol (ball_eq_ballDefining hρ) (convex_ball 0 ρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact hsc)
    (alphaControlledOn_cap hε0 hε isOpen_ball (convex_ball 0 ρ) (ball_subset_ball hρ1)) hKc hKρ

/-- **Stability on the positive-curvature cap, unconditional**: the geometric hypotheses of
`exists_tensor_stability_cap` are supplied by `CurvedPestovCapGeometry3D` for `ε (R + 1)² < 1/2`. -/
theorem exists_tensor_stability_cap_ball {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 400)
    (hεR : ε * (R + 1) ^ 2 < 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hρ1 : ρ ≤ 1)
    {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
        ∫ x in ball (0 : E3) ρ, Real.exp (-capFactor ε x) *
            ∑ i, ∑ j, (f i j x - symDeriv (capFactor ε) W i j x) ^ 2 ≤
          C * ∫ x in ball (0 : E3) ρ, ∫ s, (rayTensor (contDiff_capFactor ε) hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor (contDiff_capFactor ε) hR f x) (s : E3)‖ ^ 2) ∂sphMeas :=
  exists_tensor_stability_cap hR hε0 hε hρ hρR hρ1
    (CurvedPestovCapGeometry3D.convexFoliation_cap hR hε0 hεR ρ)
    (CurvedPestovCapGeometry3D.strictlyConvexOver_cap hR hε0 hεR hρR) hKc hKρ

/-- A concrete instance: `ε = 1/400`, `R = ρ = 1`. The metric has `K = 1/100 > 0` somewhere
(`cap_witness`), so `K ≤ 0` (AH104) does not apply. -/
theorem exists_tensor_stability_cap_witness {K : Set E3} (hKc : IsCompact K)
    (hKρ : K ⊆ ball 0 1) :
    curvForm (capFactor (1 / 400)) 0 (EuclideanSpace.single 0 1) ![0, 1, 0] = 1 / 100 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : E3) 1), W k x = 0) ∧
        ∫ x in ball (0 : E3) 1, Real.exp (-capFactor (1 / 400) x) *
            ∑ i, ∑ j, (f i j x - symDeriv (capFactor (1 / 400)) W i j x) ^ 2 ≤
          C * ∫ x in ball (0 : E3) 1, ∫ s,
            (rayTensor (contDiff_capFactor (1 / 400)) one_pos f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor (contDiff_capFactor (1 / 400)) one_pos f x) (s : E3)‖ ^ 2)
              ∂sphMeas :=
  ⟨cap_witness.1, exists_tensor_stability_cap_ball one_pos (by norm_num) (by norm_num)
    (by norm_num) one_pos le_rfl le_rfl hKc hKρ⟩

/-- **Uniqueness up to gauge on the cap**: if the geodesic ray transform of `f` vanishes on the
interior sphere bundle, then `f = dˢW` on `ball 0 ρ`, with `W = 0` on the sphere. -/
theorem exists_eq_symDeriv_of_rayTensor_eq_zero_cap {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 400)
    {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hρ1 : ρ ≤ 1)
    (hfol : ConvexFoliation (capFactor ε) hR (ballDefining ρ))
    (hsc : StrictlyConvexOver (capFactor ε) hR (ballDefining ρ) (closedBall 0 ρ))
    {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ)
    (f : Fin 3 → Fin 3 → E3 → ℝ) (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfK : ∀ i j x, f i j x ≠ 0 → x ∈ K)
    (hI : ∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, rayTensor (contDiff_capFactor ε) hR f x s = 0) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
      (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
      ∫ x in ball (0 : E3) ρ, Real.exp (-capFactor ε x) *
          ∑ i, ∑ j, (f i j x - symDeriv (capFactor ε) W i j x) ^ 2 = 0 := by
  obtain ⟨C, -, hC⟩ := exists_tensor_stability_cap hR hε0 hε hρ hρR hρ1 hfol hsc hKc hKρ
  obtain ⟨W, hW, hWb, hle⟩ := hC f hf hfs hfK
  refine ⟨W, hW, hWb, le_antisymm ?_ (integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _))⟩
  have h0 : ∫ x in ball (0 : E3) ρ, ∫ s, (rayTensor (contDiff_capFactor ε) hR f x (s : E3) ^ 2 +
      ‖fderiv ℝ (rayTensor (contDiff_capFactor ε) hR f x) (s : E3)‖ ^ 2) ∂sphMeas = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hz : rayTensor (contDiff_capFactor ε) hR f x = 0 := funext (hI x hx)
    simp [hz]
  rw [h0, mul_zero] at hle
  exact hle

end

end MathlibExt.Analysis.Scattering.CurvedPestovStability3D
