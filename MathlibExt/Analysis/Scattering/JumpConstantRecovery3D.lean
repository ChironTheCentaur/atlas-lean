/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughJumpInteriorCalderon3D

/-!
# AH102a-K: the jump constant is determined too (3D)

`RoughJumpInteriorCalderon3D.rough_jump_interior_calderon_3D` (AH102a, #1199) recovers the
inclusion and the conductivity inside it when `γ_j = k b_j` on the inclusion with the SAME known
constant `k`. Here the two constants `k₁, k₂` are unknown and may differ; equal weak DtN maps
force `k₁ = k₂`, and then the AH102a theorem applies.

## Route: monotonicity plus a localized potential (no singular solutions, no flat patch)

Suppose `k₂ < k₁`. For every `γ₂`-harmonic Dirichlet lift `u`, equal DtN maps give
`∫_Q w |∇u|² ≤ 0`, `w = (γ₂/γ₁)(γ₁ - γ₂)` (`lift_mono_neg`). Take an open preconnected `V`
(the Runge excluded set) on which the conductivity is `1` (on the outer part `Vo`) or the collar
constant (elsewhere, a.e.): there `w ≥ 0`, so `∫_{Q \ V} w |∇u|² ≤ 0`. Runge across the jump
(`rungeOuterApprox_across`, unique continuation on `V` only, which is piecewise constant)
passes this to every `v` that is `γ₂`-harmonic off `V` (`nonneg_of_approx`).

The localized potential: a ball `B(z, s)` in the collar, outside `V`, whose annulus
`B(z, 4s) \ B̄(z, s)` lies in `V`. `v = χ · x₀` with `χ` a bump equal to `1` on `B(z, 2s)` and
`0` off `B(z, 3s)`. Off `V` it is `x₀` (harmonic, conductivity `k₂`) or `0`, so `v` is
`γ₂`-harmonic off `V`; its energy off `V` is `(k₂/k₁)(k₁ - k₂) |B(z, s)| > 0`. Contradiction.

Nothing is needed about the rough background, the rough core or `∂D`: the energy of `v` off `V`
lives in the collar ball, where both conductivities are the constants.

## Results

1. `jump_const_le` (abstract): `k₁ ≤ k₂` from equal weak DtN maps.
2. `rough_jump_constant_calderon_3D` (no named hypotheses): the AH102a hypotheses with `k₁, k₂`
   in place of `k`, plus one collar ball with a connecting set, give `k₁ = k₂`, `D₁ = D₂` and
   `γ₁ = γ₂` a.e.

## Attribution

Monotonicity inequalities: Ikehata 1998, Kang–Seo–Sheen 1997. Localized potentials via Runge
approximation: Gebauer 2008, Harrach 2013. The application to the jump constant and the Lean
proof are ours.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.JumpConstantRecovery3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
open MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D (IsCorkscrewAt)
open MathlibExt.Analysis.Scattering.BackgroundTransfer3D
open MathlibExt.Analysis.Scattering.RungeAcrossJump3D
open MathlibExt.Analysis.Scattering.RoughJumpInteriorCalderon3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Section 1: the localized potential `χ · x₀` -/

section Potential

variable (z : R3) {s : ℝ} (hs : 0 < s)

/-- The bump at `z`: `1` on `B̄(z, 2s)`, `0` off `B(z, 3s)`. -/
noncomputable def locBump : ContDiffBump z :=
  ctrBump z (r₁ := 2 * s) (r₂ := 3 * s) (by linarith) (by linarith)

/-- The localized potential `χ(x) · x₀`. -/
noncomputable def locPot (x : R3) : ℝ := locBump z hs x * x 0

theorem contDiff_locPot : ContDiff ℝ 2 (locPot z hs) :=
  (locBump z hs).contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff

/-- Near a point of `B(z, 2s)` the potential is the coordinate `x₀`. -/
theorem locPot_eventuallyEq_coord {x : R3} (hx : dist x z < 2 * s) :
    locPot z hs =ᶠ[𝓝 x] fun y => y 0 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with y hy
  have h1 : locBump z hs y = 1 :=
    (locBump z hs).one_of_mem_closedBall (ball_subset_closedBall hy)
  simp [locPot, h1]

/-- Near a point outside `B̄(z, 3s)` the potential is `0`. -/
theorem locPot_eventuallyEq_zero {x : R3} (hx : 3 * s < dist x z) :
    locPot z hs =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
  have hopen : IsOpen {y : R3 | 3 * s < dist y z} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  filter_upwards [hopen.mem_nhds hx] with y hy
  have h0 : locBump z hs y = 0 := (locBump z hs).zero_of_le_dist (le_of_lt hy)
  simp [locPot, h0]

theorem gradVec_congr {f g : R3 → ℝ} {x : R3} (h : f =ᶠ[𝓝 x] g) : gradVec f x = gradVec g x := by
  funext i; simp [gradVec, h.fderiv_eq]

theorem gradVec_coord (x : R3) :
    gradVec (fun y : R3 => y 0) x = fun i => if i = 0 then 1 else 0 := by
  have h : (fun y : R3 => y 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) := rfl
  funext i
  rw [gradVec, h, ContinuousLinearMap.fderiv]
  by_cases hi : i = 0 <;> simp [hi, eq_comm]

theorem gradVec_zero (x : R3) : gradVec (fun _ : R3 => (0 : ℝ)) x = 0 := by
  funext i; simp [gradVec]

/-- On `B(z, 2s)` the gradient is `e₀`. -/
theorem gradVec_locPot_near {x : R3} (hx : dist x z < 2 * s) :
    gradVec (locPot z hs) x = fun i => if i = 0 then 1 else 0 := by
  rw [gradVec_congr (locPot_eventuallyEq_coord z hs hx), gradVec_coord]

/-- Off `B̄(z, 3s)` the gradient vanishes. -/
theorem gradVec_locPot_far {x : R3} (hx : 3 * s < dist x z) : gradVec (locPot z hs) x = 0 := by
  rw [gradVec_congr (locPot_eventuallyEq_zero z hs hx), gradVec_zero]

/-- `Δ (χ x₀) = 0` on `B(z, 2s)` and off `B̄(z, 3s)`. -/
theorem divAnisoOpR_locPot {x : R3} (hx : dist x z < 2 * s ∨ 3 * s < dist x z) :
    divAnisoOpR (isoMat3 fun _ => 1) (locPot z hs) x = 0 := by
  rw [divAnisoOpR_one]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨a, hev⟩ : ∃ a : ℝ, (fun y => gradVec (locPot z hs) y i) =ᶠ[𝓝 x] fun _ => a := by
    rcases hx with hx | hx
    · refine ⟨if i = 0 then 1 else 0, ?_⟩
      filter_upwards [(locPot_eventuallyEq_coord z hs hx).eventuallyEq_nhds] with y hy
      rw [gradVec_congr hy, gradVec_coord]
    · refine ⟨0, ?_⟩
      filter_upwards [(locPot_eventuallyEq_zero z hs hx).eventuallyEq_nhds] with y hy
      rw [gradVec_congr hy, gradVec_zero]; rfl
  rw [hev.fderiv_eq]
  simp

end Potential

/-! ## Section 2: the jump constant, abstract form -/

/-- **The jump constant is determined (abstract form).** Let `γ₁, γ₂` be bounded measurable
conductivities with equal weak DtN maps. Let `V ⊇ Vo` be open preconnected, `Vo` reaching outside
the closed cube, `γ_j = 1` on `Vo`, and `V \ Vo` (a.e.) inside a set `C` where `γ₁ = k₁`,
`γ₂ = k₂`. If a ball `B(z, s)` with `B(z, 4s) ⊆ C ∩ Q_L` misses `V` while its annulus
`B(z, 4s) \ B̄(z, s)` lies in `V`, then `k₁ ≤ k₂`. -/
theorem jump_const_le {L c_min C_max k₁ k₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {V Vo C : Set R3} (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hVo1 : ∀ x ∈ Vo, γ₁ x = 1 ∧ γ₂ x = 1) (hC : ∀ x ∈ C, γ₁ x = k₁ ∧ γ₂ x = k₂)
    (hVC : ∀ᵐ x ∂volume, x ∈ V → x ∉ Vo → x ∈ C)
    {z : R3} {s : ℝ} (hs : 0 < s) (hzC : ball z (4 * s) ⊆ C)
    (hzbox : ball z (4 * s) ⊆ boxSetND b3 L) (hann : ball z (4 * s) \ closedBall z s ⊆ V)
    (hhole : Disjoint (ball z s) V)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    k₁ ≤ k₂ := by
  by_contra hlt
  push Not at hlt
  have hzz : z ∈ C := hzC (mem_ball_self (by positivity))
  have hk₁ : 0 < k₁ := (hC z hzz).1 ▸ hc_min.trans_le (hb₁ z).1
  have hk₂ : 0 < k₂ := (hC z hzz).2 ▸ hc_min.trans_le (hb₂ z).1
  have hBm : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  -- the localized potential
  set φ := locPot z hs with hφdef
  have hφ : ContDiff ℝ 2 φ := contDiff_locPot z hs
  set v := embH1 L hL φ (hφ.of_le (by norm_num)) with hvdef
  have htr : HasC2TraceH1 hL v := ⟨φ, hφ, by rw [sub_self]; exact zero_mem _⟩
  have hjet : ∀ᵐ x ∂(μBox3 L), v.1 x = jet4 φ x := embH1_ae hL (hφ.of_le (by norm_num))
  have hjet' : ∀ᵐ x ∂volume, x ∈ boxSetND b3 L → v.1 x = jet4 φ x :=
    (ae_restrict_iff' hBm).mp hjet
  have hgfar : ∀ x, 4 * s ≤ dist x z → gradProjCLM (jet4 φ x) = 0 := fun x hx => by
    have h0 := gradVec_locPot_far z hs (x := x) (by linarith)
    ext i; rw [gradProjCLM_jet4, h0]; rfl
  have hin : ∀ x, x ∉ V → dist x z < 4 * s → dist x z ≤ s := fun x hxV hx => by
    by_contra h; push Not at h
    exact hxV (hann ⟨mem_ball.mpr hx, fun h' => by rw [mem_closedBall] at h'; linarith⟩)
  -- `v` is `γ₂`-harmonic off `V`
  have hharm : IsHarmonicOffSet hL (isoMat3 γ₂) V v := by
    intro e he he0
    have hk : h1AnisoBilin L (isoMat3 γ₂) v e = k₂ * h1AnisoBilin L (isoMat3 fun _ => 1) v e := by
      rw [h1AnisoBilin_isoMat3, h1AnisoBilin_isoMat3, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [he0, hjet] with x hx hxj
      by_cases hxV : x ∈ V
      · simp [gradDot_eq_inner, hx hxV]
      · by_cases hd : dist x z < 4 * s
        · have hxC : x ∈ C := hzC (mem_ball.mpr (by linarith [hin x hxV hd]))
          simp only [(hC x hxC).2]; ring
        · simp [gradDot_eq_inner, hxj, hgfar x (not_lt.mp hd)]
    rw [hk, h1AnisoBilin_embH1_eq_neg_div hL one_pos (contDiff_isoMat3 contDiff_const)
      (isAnisoElliptic_one le_rfl le_rfl) hφ he, neg_eq_zero.mpr, mul_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [he0] with x hx
    by_cases hxV : x ∈ V
    · simp [hx hxV]
    · have hcase : dist x z < 2 * s ∨ 3 * s < dist x z := by
        by_cases hd : dist x z < 4 * s
        · exact Or.inl (by linarith [hin x hxV hd])
        · exact Or.inr (by linarith [not_lt.mp hd])
      simp [hφdef, divAnisoOpR_locPot z hs hcase]
  -- Runge across the jump on `V`
  have hAo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → isoMat3 γ₂ x = 1 :=
    Eventually.of_forall fun x hx => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, (hVo1 x hx).2, one_smul]
  have hAk : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo →
      isoMat3 γ₂ x = k₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    (ae_restrict_of_ae hVC).mono fun x hx hxV hxo => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, (hC x (hx hxV hxo)).2]
  have happ := rungeOuterApprox_across hL hc_min hk₂.ne' hE₂ hV hVc hVo hVoc hVoV hVout hAo hAk
    v htr hharm
  -- weights
  have hCpos : 0 < C_max := hc_min.trans_le ((hb₁ 0).1.trans (hb₁ 0).2)
  have hdiffb : ∀ x, |γ₁ x - γ₂ x| ≤ C_max := fun x => by
    rw [abs_le]; constructor <;> linarith [hb₁ x, hb₂ x]
  have hratiob : ∀ x, |-(γ₂ x / γ₁ x * (γ₁ x - γ₂ x))| ≤ C_max / c_min * C_max := fun x => by
    have hg1 : 0 < γ₁ x := hc_min.trans_le (hb₁ x).1
    rw [abs_neg, abs_mul, abs_of_pos (div_pos (hc_min.trans_le (hb₂ x).1) hg1)]
    refine mul_le_mul ?_ (hdiffb x) (abs_nonneg _) (by positivity)
    rw [div_le_div_iff₀ hg1 hc_min]
    nlinarith [hb₁ x, hb₂ x]
  have hratiob' : ∀ x, ‖γ₂ x / γ₁ x * (γ₁ x - γ₂ x)‖ ≤ C_max / c_min * C_max := fun x => by
    rw [Real.norm_eq_abs, ← abs_neg]; exact hratiob x
  have hWm : AEStronglyMeasurable (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x)) volume :=
    ((hm₂.div hm₁).mul (hm₁.sub hm₂)).aestronglyMeasurable
  set T := boxSetND b3 L \ V with hTdef
  have hTbox : T ⊆ boxSetND b3 L := sdiff_subset
  have hμT : volume.restrict T ≤ μBox3 L := Measure.restrict_mono hTbox le_rfl
  -- `w ≥ 0` on `V`
  have hWV : ∀ᵐ x ∂volume, x ∈ V → 0 ≤ γ₂ x / γ₁ x * (γ₁ x - γ₂ x) := by
    filter_upwards [hVC] with x hx hxV
    by_cases hxo : x ∈ Vo
    · rw [(hVo1 x hxo).1, (hVo1 x hxo).2]; simp
    · rw [(hC x (hx hxV hxo)).1, (hC x (hx hxV hxo)).2]
      exact mul_nonneg (div_pos hk₂ hk₁).le (sub_nonneg.mpr hlt.le)
  -- the monotonicity inequality off `V`, passed to `v`
  have hnn : 0 ≤ ∫ x in T, -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x)) * ‖gradProjCLM (v.1 x)‖ ^ 2 := by
    refine nonneg_of_approx (w := fun x => -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x))) hTbox subset_rfl
      hWm.neg.restrict hratiob v.1 fun ε hε => ?_
    obtain ⟨g, hg, hgε⟩ := happ ε hε
    refine ⟨_, hgε, ?_⟩
    beta_reduce
    set u := weakAnisoDirichletLiftMeas hL hc_min hE₂ (embH1 L hL g (hg.of_le (by norm_num)))
    have hneg := lift_mono_neg hL hc_min hE₁ hE₂ hm₁.aestronglyMeasurable
      hm₂.aestronglyMeasurable hb₁ hb₂ _ (hdtn g g hg hg)
    have hF : IntegrableOn (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (u.1 x)‖ ^ 2)
        (boxSetND b3 L) :=
      (integrable_norm_gradProj_sq u.1).bdd_mul hWm.restrict (Eventually.of_forall hratiob')
    have hsplit := integral_inter_add_sdiff hV.measurableSet hF
    have hVpos : 0 ≤ ∫ x in boxSetND b3 L ∩ V,
        γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (u.1 x)‖ ^ 2 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem (hBm.inter hV.measurableSet), ae_restrict_of_ae hWV]
        with x hx hxw
      exact mul_nonneg (hxw hx.2) (by positivity)
    simp only [neg_mul, integral_neg]
    linarith
  -- the energy of `v` off `V` is positive
  set c₀ := k₂ / k₁ * (k₁ - k₂) with hc₀
  have hc₀pos : 0 < c₀ := mul_pos (div_pos hk₂ hk₁) (sub_pos.mpr hlt)
  have hballT : ball z s ⊆ T := fun x hx =>
    ⟨hzbox (ball_subset_ball (by linarith) hx), Set.disjoint_left.mp hhole hx⟩
  have hGint : IntegrableOn (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2)
      T :=
    ((integrable_norm_gradProj_sq v.1).mono_measure hμT).bdd_mul hWm.restrict
      (Eventually.of_forall hratiob')
  have hG0 : 0 ≤ᵐ[volume.restrict T]
      fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (hBm.diff hV.measurableSet), ae_restrict_of_ae hjet']
      with x hx hxj
    by_cases hd : dist x z < 4 * s
    · have hxC : x ∈ C := hzC (mem_ball.mpr (by linarith [hin x hx.2 hd]))
      rw [Pi.zero_apply, (hC x hxC).1, (hC x hxC).2]
      exact mul_nonneg (mul_nonneg (div_pos hk₂ hk₁).le (sub_nonneg.mpr hlt.le)) (by positivity)
    · simp [hxj hx.1, hgfar x (not_lt.mp hd)]
  have hball_eq : ∫ x in ball z s, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2 =
      ∫ x in ball z s, c₀ := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [hjet'] with x hxj hx
    have hxC : x ∈ C := hzC (ball_subset_ball (by linarith) hx)
    have hd : dist x z < 2 * s := by rw [mem_ball] at hx; linarith
    rw [hxj (hballT hx).1, (hC x hxC).1, (hC x hxC).2, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    have hgv := gradVec_locPot_near z hs hd
    rw [← hφdef] at hgv
    simp only [gradProjCLM_jet4, hgv]
    simp [hc₀]
  have hvol : 0 < volume.real (ball z s) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hs).ne' measure_ball_lt_top.ne
  have hpos : 0 < ∫ x in T, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2 := by
    calc (0 : ℝ) < volume.real (ball z s) * c₀ := mul_pos hvol hc₀pos
      _ = ∫ x in ball z s, c₀ := by rw [setIntegral_const, smul_eq_mul]
      _ = _ := hball_eq.symm
      _ ≤ _ := setIntegral_mono_set hGint hG0 (Eventually.of_forall hballT)
  simp only [neg_mul, integral_neg] at hnn
  linarith

/-! ## Section 3: the fused theorem, no named hypotheses -/

section Fused

variable {c : R3} {r₁ r₂ : ℝ}
variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}
variable {b₁ b₂ : R3 → ℝ} {db₁ db₂ : R3 → R3} {c₃ C₃ c₄ C₄ R' : ℝ}

/-- **AH102a-K: rough `W^{1,3}` background, unknown jump inclusion, rough conductivity inside it,
and unknown jump constants (3D), no named hypotheses.** The hypotheses of
`rough_jump_interior_calderon_3D` with `γ_j = k_j b_j` on `D_j` for two unknown constants
`k₁, k₂ > 0`, plus one collar ball: `B(z, 4s) ⊆ D₁ \ B(c, r₁)` and an open preconnected `V'`
containing the annulus `B(z, 4s) \ B̄(z, s)`, missing `B(z, s)`, meeting the outer region
`coreRegion D₁ D₂ R₁ p`, and outside it lying a.e. in `D₁ \ B(c, r₁)`. Then equal weak DtN maps
give `k₁ = k₂`, `D₁ = D₂` and `γ₁ = γ₂` a.e. -/
theorem rough_jump_constant_calderon_3D
    {L c_min C_max R₁ R₂ k₁ k₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hβ₁ : HabConductivityW13 β₁ dβ₁ c₁ C₁ R) (hβ₂ : HabConductivityW13 β₂ dβ₂ c₂ C₂ R)
    (hR₁ : 0 < R₁) (hRR₁ : R < R₁) (hR₁₂ : R₁ < R₂) (hR₂L : R₂ < L / 2)
    {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hBΩ : ball 0 R₂ ⊆ Ω)
    (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hreg₁ : interior (closure D₁) = D₁) (hreg₂ : interior (closure D₂) = D₂)
    (hsep₁ : Disjoint (closure D₁) (ball 0 R₂)) (hsep₂ : Disjoint (closure D₂) (ball 0 R₂))
    (hconn₁ : IsPreconnected (Ω \ (closure D₁ ∪ closedBall 0 R₁)))
    (hconn₂ : IsPreconnected (Ω \ (closure D₂ ∪ closedBall 0 R₁)))
    (hpR₁ : R₁ < ‖p‖) (hpR₂ : ‖p‖ < R₂)
    (hγβ₁ : ∀ x, x ∉ D₁ → γ₁ x = β₁ x) (hγβ₂ : ∀ x, x ∉ D₂ → γ₂ x = β₂ x)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hjump₂ : ∀ x₀ ∈ frontier D₂, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₂ ∩ ball x₀ r, δ ≤ σ * (γ₂ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hcork₂ : ∀ x₀ ∈ frontier D₂, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₂ x₀ κ r₀)
    (hVout : (coreRegion D₁ D₂ R₁ p \ closedBox3 L).Nonempty)
    -- the interior model, with two unknown constants
    (hb₁W : HabConductivityW13 b₁ db₁ c₃ C₃ R') (hb₂W : HabConductivityW13 b₂ db₂ c₄ C₄ R')
    (hR'L : R' < L / 2) (hk₁ : 0 < k₁) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hcL : ‖c‖ + r₂ ≤ L / 2) (hcD : ball c r₂ ⊆ D₁)
    (hin₁ : ∀ x ∈ D₁, γ₁ x = k₁ * b₁ x) (hin₂ : ∀ x ∈ D₂, γ₂ x = k₂ * b₂ x)
    (hb₁c : ∀ x, r₁ ≤ dist x c → b₁ x = 1) (hb₂c : ∀ x, r₁ ≤ dist x c → b₂ x = 1)
    -- the connecting set of AH102a
    {W : Set R3} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWshell : ball c r₂ \ closedBall c r₁ ⊆ W)
    (hWcore : (W ∩ coreRegion D₁ D₂ R₁ p).Nonempty)
    (hWD : ∀ᵐ x ∂volume, x ∈ W → x ∉ coreRegion D₁ D₂ R₁ p → x ∈ D₁ ∧ r₁ ≤ dist x c)
    -- the collar ball and its connecting set (for the constant)
    {V' : Set R3} (hV' : IsOpen V') (hV'c : IsPreconnected V')
    (hV'core : (V' ∩ coreRegion D₁ D₂ R₁ p).Nonempty)
    (hV'D : ∀ᵐ x ∂volume, x ∈ V' → x ∉ coreRegion D₁ D₂ R₁ p → x ∈ D₁ ∧ r₁ ≤ dist x c)
    {z : R3} {s : ℝ} (hs : 0 < s) (hzD : ball z (4 * s) ⊆ D₁)
    (hzc : ∀ x ∈ ball z (4 * s), r₁ ≤ dist x c)
    (hann : ball z (4 * s) \ closedBall z s ⊆ V') (hhole : Disjoint (ball z s) V')
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    k₁ = k₂ ∧ D₁ = D₂ ∧ γ₁ =ᵐ[volume] γ₂ := by
  obtain ⟨hD, -⟩ := rough_jump_calderon_3D hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hβ₁ hβ₂ hR₁ hRR₁
    hR₁₂ hR₂L hΩ hΩbox hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁ hconn₂ hpR₁ hpR₂
    hγβ₁ hγβ₂ hjump₁ hjump₂ hcork₁ hcork₂ hVout hdtn
  set Vo := coreRegion D₁ D₂ R₁ p with hVodef
  have hone : ∀ {γ β : R3 → ℝ} {dβ : R3 → R3} {c' C' : ℝ} {D : Set R3},
      HabConductivityW13 β dβ c' C' R → (∀ x, x ∉ D → γ x = β x) →
      ∀ x, x ∉ closure D → R₁ < ‖x‖ → γ x = 1 := by
    intro γ β dβ c' C' D hβ hγβ x hx hn
    rw [hγβ x (fun hD' => hx (subset_closure hD'))]; exact hβ.out x (by linarith)
  have hVo1 : ∀ x ∈ Vo, γ₁ x = 1 ∧ γ₂ x = 1 := fun x hx => by
    have h' := coreRegion_subset D₁ D₂ R₁ p hx
    simp only [mem_compl_iff, mem_union, not_or, mem_closedBall_zero_iff, not_le] at h'
    exact ⟨hone hβ₁ hγβ₁ x h'.1.1 h'.2, hone hβ₂ hγβ₂ x h'.1.2 h'.2⟩
  have hVoD : ∀ x ∈ Vo, x ∉ D₁ := fun x hx hxD => by
    have h' := coreRegion_subset D₁ D₂ R₁ p hx
    simp only [mem_compl_iff, mem_union, not_or] at h'
    exact h'.1.1 (subset_closure hxD)
  obtain ⟨q, hqV, hqo⟩ := hV'core
  have hVc : IsPreconnected (V' ∪ Vo) :=
    IsPreconnected.union q hqV hqo hV'c isPreconnected_connectedComponentIn
  set C := {x : R3 | x ∈ D₁ ∧ r₁ ≤ dist x c} with hCdef
  have hC : ∀ x ∈ C, γ₁ x = k₁ ∧ γ₂ x = k₂ := fun x hx => by
    rw [hin₁ x hx.1, hb₁c x hx.2, hin₂ x (hD ▸ hx.1), hb₂c x hx.2, mul_one, mul_one]
    exact ⟨rfl, rfl⟩
  have hVC : ∀ᵐ x ∂volume, x ∈ V' ∪ Vo → x ∉ Vo → x ∈ C := by
    filter_upwards [hV'D] with x hx hxV hxo
    exact hx (hxV.resolve_right hxo) hxo
  have hzC : ball z (4 * s) ⊆ C := fun x hx => ⟨hzD hx, hzc x hx⟩
  have hzbox : ball z (4 * s) ⊆ boxSetND b3 L := hzD.trans (hD₁Ω.trans hΩbox)
  have hhole' : Disjoint (ball z s) (V' ∪ Vo) := by
    refine disjoint_union_right.mpr ⟨hhole, Set.disjoint_left.mpr fun x hx hxo => ?_⟩
    exact hVoD x hxo (hzD (ball_subset_ball (by linarith) hx))
  have hVopen : IsOpen (V' ∪ Vo) := hV'.union (isOpen_coreRegion D₁ D₂ R₁ p)
  have hle := jump_const_le hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hVopen hVc
    (isOpen_coreRegion D₁ D₂ R₁ p) isPreconnected_connectedComponentIn subset_union_right hVout
    hVo1 hC hVC hs hzC hzbox (hann.trans subset_union_left) hhole' hdtn
  have hge := jump_const_le hL hc_min hm₂ hm₁ hb₂ hb₁ hE₂ hE₁ hVopen hVc
    (isOpen_coreRegion D₁ D₂ R₁ p) isPreconnected_connectedComponentIn subset_union_right hVout
    (fun x hx => (hVo1 x hx).symm) (fun x hx => (hC x hx).symm) hVC hs hzC hzbox
    (hann.trans subset_union_left) hhole' (fun g h hg hh => (hdtn g h hg hh).symm)
  have hk : k₁ = k₂ := le_antisymm hle hge
  subst hk
  exact ⟨rfl, rough_jump_interior_calderon_3D hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hβ₁ hβ₂ hR₁ hRR₁
    hR₁₂ hR₂L hΩ hΩbox hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁ hconn₂ hpR₁ hpR₂
    hγβ₁ hγβ₂ hjump₁ hjump₂ hcork₁ hcork₂ hVout hb₁W hb₂W hR'L hk₁ hr₁ hr₁₂ hcL hcD hin₁ hin₂
    hb₁c hb₂c hW hWc hWshell hWcore hWD hdtn⟩

end Fused

end MathlibExt.Analysis.Scattering.JumpConstantRecovery3D
