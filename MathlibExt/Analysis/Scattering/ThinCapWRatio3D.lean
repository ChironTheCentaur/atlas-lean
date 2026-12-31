/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-!
# The launch-normalised weight ratio is an amplitude (`BR-13n`, `WRatio`)

PARTIAL: skeleton.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

noncomputable section

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapWRatio3D

/-! ## Generic lemmas -/

section Generic

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A `C²` map near a compact set is Lipschitz, with Lipschitz derivative, uniformly (the
vector-valued form of `exists_uniform_C2`). -/
theorem exists_uniform_C2_vec {Φ : X → F} {K₀ : Set X} (hK₀ : IsCompact K₀)
    (hΦ : ∀ x ∈ K₀, ContDiffAt ℝ 2 Φ x) :
    ∃ δ > 0, ∃ M, 0 ≤ M ∧ ∀ k ∈ K₀, ∀ x y : X, dist x k ≤ δ → dist y k ≤ δ →
      ContDiffAt ℝ 2 Φ x ∧ ‖Φ x - Φ y‖ ≤ M * ‖x - y‖ ∧
        ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ M * ‖x - y‖ ∧ ‖fderiv ℝ Φ x‖ ≤ M := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have hN : IsOpen {x | ContDiffAt ℝ 2 Φ x} := isOpen_iff_mem_nhds.2 fun x hx =>
    ContDiffAt.eventually hx (by simp)
  obtain ⟨δ, hδ, hsub⟩ := hK₀.exists_cthickening_subset_open hN hΦ
  have hK : IsCompact (cthickening δ K₀) := hK₀.cthickening
  have h1 : LocallyLipschitzOn (cthickening δ K₀) Φ := fun x hx => by
    obtain ⟨L, t, ht, hL⟩ := (ContDiffAt.of_le (show ContDiffAt ℝ 2 Φ x from hsub hx)
      (m := 1) (by norm_num)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  have h2 : LocallyLipschitzOn (cthickening δ K₀) (fderiv ℝ Φ) := fun x hx => by
    obtain ⟨L, t, ht, hL⟩ := (ContDiffAt.fderiv_right
      (show ContDiffAt ℝ 2 Φ x from hsub hx) (m := 1) (by norm_num)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L₁, hL₁⟩ := h1.exists_lipschitzOnWith_of_compact hK
  obtain ⟨L₂, hL₂⟩ := h2.exists_lipschitzOnWith_of_compact hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hL₂.continuousOn
  refine ⟨δ, hδ, L₁ + L₂ + |B|, by positivity, fun k hk x y hx hy => ?_⟩
  have hxK : x ∈ cthickening δ K₀ := mem_cthickening_of_dist_le x k δ K₀ hk hx
  have hyK : y ∈ cthickening δ K₀ := mem_cthickening_of_dist_le y k δ K₀ hk hy
  have e1 := hL₁.dist_le_mul x hxK y hyK
  have e2 := hL₂.dist_le_mul x hxK y hyK
  rw [dist_eq_norm, dist_eq_norm] at e1 e2
  have hn := norm_nonneg (x - y)
  have h3 : (0 : ℝ) ≤ L₁ := L₁.2
  have h4 : (0 : ℝ) ≤ L₂ := L₂.2
  have h5 := abs_nonneg B
  exact ⟨hsub hxK, e1.trans (by gcongr; linarith), e2.trans (by gcongr; linarith),
    (hB x hxK).trans (by linarith [le_abs_self B])⟩

end Generic

section Diag

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A function constant along the diagonal near `(a, a)` has `D K (a, a) ∘ (id, id) = 0`. -/
theorem fderiv_comp_diag_eq_zero {K : X × X → ℝ} {a : X} (hK : DifferentiableAt ℝ K (a, a))
    {c : ℝ} (hc : ∀ᶠ x in 𝓝 a, K (x, x) = c) :
    fderiv ℝ K (a, a) ∘L (ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X) = 0 := by
  have hd : HasFDerivAt (fun x : X => (x, x))
      ((ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X)) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_id a)
  have h1 := HasFDerivAt.comp (f := fun x : X => (x, x)) a hK.hasFDerivAt hd
  have h2 : HasFDerivAt (K ∘ fun x : X => (x, x)) (0 : X →L[ℝ] ℝ) a :=
    (hasFDerivAt_const c a).congr_of_eventuallyEq (hc.mono fun x hx => hx)
  exact h1.unique h2

/-- **The cancellation.** For `K` with `D K (a, a) ∘ (id, id) = 0`, the derivative of
`K ∘ (A, B)` is bounded by `‖D K (b) - D K (a)‖ ‖A'‖ + ‖D K (b)‖ ‖B' - A'‖`. -/
theorem norm_comp_prod_le {K₁ K₀ : X × X →L[ℝ] ℝ}
    (hdiag : K₀ ∘L (ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X) = 0)
    (A' B' : Y →L[ℝ] X) :
    ‖K₁ ∘L A'.prod B'‖ ≤ ‖K₁ - K₀‖ * ‖A'‖ + ‖K₁‖ * ‖B' - A'‖ := by
  have e : K₁ ∘L A'.prod B' = (K₁ - K₀) ∘L A'.prod A' + K₁ ∘L (0 : Y →L[ℝ] X).prod (B' - A') +
      (K₀ ∘L (ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X)) ∘L A' := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.zero_apply]
    rw [show (A' v, B' v) = (A' v, A' v) + (0, B' v - A' v) by ext <;> simp, map_add]; ring
  rw [e, hdiag, ContinuousLinearMap.zero_comp, add_zero]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_of_eq ?_)
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_mk, max_self]
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_of_eq ?_)
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]

end Diag

section NormSmul

variable {Y E F : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Dividing by `‖f‖` costs one power of `‖f‖` in the derivative. -/
theorem exists_hasFDerivAt_inv_norm_smul {f : Y → E} {V : Y → F} {f' : Y →L[ℝ] E}
    {V' : Y →L[ℝ] F} {p : Y} (hf : HasFDerivAt f f' p) (hV : HasFDerivAt V V' p) (h0 : f p ≠ 0) :
    ∃ D : Y →L[ℝ] F, HasFDerivAt (fun x => ‖f x‖⁻¹ • V x) D p ∧
      ‖D‖ ≤ ‖V'‖ / ‖f p‖ + ‖f'‖ * ‖V p‖ / ‖f p‖ ^ 2 := by
  have hr : 0 < ‖f p‖ := norm_pos_iff.2 h0
  have hN : HasFDerivAt (fun v : E => ‖v‖) (fderiv ℝ (fun v : E => ‖v‖) (f p)) (f p) :=
    ((contDiffAt_norm ℝ (n := 1) h0).differentiableAt one_ne_zero).hasFDerivAt
  have hNb : ‖fderiv ℝ (fun v : E => ‖v‖) (f p)‖ ≤ 1 := by
    simpa using hN.le_of_lipschitz lipschitzWith_one_norm
  have hn := hN.comp p hf
  have h1 := (hasDerivAt_inv hr.ne').comp_hasFDerivAt p hn
  refine ⟨_, h1.smul hV, (norm_add_le _ _).trans ?_⟩
  have e1 : ‖(‖f p‖⁻¹) • V'‖ = ‖V'‖ / ‖f p‖ := by
    rw [norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
  have hc : ‖fderiv ℝ (fun v : E => ‖v‖) (f p) ∘L f'‖ ≤ ‖f'‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      calc _ ≤ 1 * ‖f'‖ := by gcongr
        _ = ‖f'‖ := one_mul _)
  have e2 : ‖((-(‖f p‖ ^ 2)⁻¹) • (fderiv ℝ (fun v : E => ‖v‖) (f p) ∘L f')).smulRight (V p)‖ ≤
      ‖f'‖ * ‖V p‖ / ‖f p‖ ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg, norm_inv, norm_pow,
      norm_norm, div_eq_mul_inv]
    calc _ ≤ (‖f p‖ ^ 2)⁻¹ * ‖f'‖ * ‖V p‖ := by gcongr
      _ = _ := by ring
  exact add_le_add e1.le e2

end NormSmul

/-! ## The arrival-velocity defect -/

section Vel

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Ω : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- The arrival-velocity defect `(φ q 1).2 - q.2`: the velocity at time `1` minus the launch
velocity. -/
def velG (φ : E3 × E3 → ℝ → E3 × E3) (q : E3 × E3) : E3 := (φ q 1).2 - q.2

theorem contDiffOn_velG (hF : IsGeodesicFamily g Ω C S δ T φ P) :
    ContDiffOn ℝ 2 (velG φ) P := by
  have h := contDiffOn_geodesic_flow hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C
    hF.C_subset hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem
  have hm : ContDiffOn ℝ 2 (fun p : E3 × E3 => (p, (1 : ℝ))) P :=
    contDiffOn_id.prodMk contDiffOn_const
  have h2 := ContDiffOn.comp (g := fun z : (E3 × E3) × ℝ => φ z.1 z.2) h hm
    (fun p hp => ⟨hp, hF.Icc_subset ⟨zero_le_one, le_rfl⟩⟩)
  exact (contDiff_snd.comp_contDiffOn h2).sub contDiff_snd.contDiffOn

/-- **The velocity defect is quadratic**: `‖velG (z, w)‖ ≤ c ‖w‖²`. -/
theorem exists_velG_bound (hF : IsGeodesicFamily g Ω C S δ T φ P) :
    ∃ c, 0 ≤ c ∧ ∀ z w : E3, (z, w) ∈ P → (z, (0 : E3)) ∈ P → ‖velG φ (z, w)‖ ≤ c * ‖w‖ ^ 2 := by
  obtain ⟨Lf, hL⟩ := hF.exists_lipschitz
  have hK : IsCompact (Prod.fst '' C) := hF.isCompact_C.image continuous_fst
  have hKW : Prod.fst '' C ⊆ Ω := by
    rintro _ ⟨p, hp, rfl⟩; exact (hF.C_subset hp).1
  obtain ⟨B, hB0, hB⟩ := exists_christoffel_sq_bound hF.isOpen_W hF.contDiffOn_g hF.coercive hK
    hKW
  refine ⟨B * Real.exp Lf ^ 2, by positivity, fun z w hzw hz0 => ?_⟩
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖sprayAlong g φ (z, w) s‖ ≤
      B * Real.exp Lf ^ 2 * ‖w‖ ^ 2 := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have hd := hF.dist_flow_le hL hzw hz0 hsI
    rw [hF.flow_zero hz0 (hF.Icc_subset hsI)] at hd
    have hdist : dist (z, w) (z, (0 : E3)) = ‖w‖ := by
      simp [dist_eq_norm]
    rw [hdist] at hd
    have hv : ‖(φ (z, w) s).2‖ ≤ ‖w‖ * Real.exp Lf := by
      have h1 : ‖(φ (z, w) s).2‖ ≤ dist (φ (z, w) s) (z, 0) := by
        calc ‖(φ (z, w) s).2‖ = ‖(φ (z, w) s - (z, 0)).2‖ := by simp
          _ ≤ ‖φ (z, w) s - (z, 0)‖ := norm_snd_le _
          _ = dist (φ (z, w) s) (z, 0) := (dist_eq_norm _ _).symm
      refine h1.trans (hd.trans ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_of_le_one_right Lf.coe_nonneg hsI.2)) (norm_nonneg _)
    have hA := hB _ ⟨φ (z, w) s, hF.mem_C hzw (hF.Icc_subset hsI), rfl⟩ (φ (z, w) s).2
    calc ‖sprayAlong g φ (z, w) s‖ ≤ B * ‖(φ (z, w) s).2‖ ^ 2 := hA
      _ ≤ B * (‖w‖ * Real.exp Lf) ^ 2 := by gcongr
      _ = B * Real.exp Lf ^ 2 * ‖w‖ ^ 2 := by ring
  have hA := contDiffOn_sprayAlong hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C
    hF.C_subset hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem
  have hAc : ContinuousOn (sprayAlong g φ (z, w)) (Icc 0 1) := by
    have := hA.continuousOn.comp (Continuous.continuousOn (f := fun s : ℝ => ((z, w), s))
      (by fun_prop)) (fun s hs => ⟨hzw, hF.Icc_subset hs⟩)
    exact this
  have hint : ∫ s in (0 : ℝ)..1, sprayAlong g φ (z, w) s = velG φ (z, w) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (φ (z, w) s).2)
      (f' := sprayAlong g φ (z, w))
      (fun s hs => (hF.deriv _ hzw s (hF.Icc_subset (by
        rwa [uIcc_of_le zero_le_one] at hs))).snd)
      (hAc.intervalIntegrable_of_Icc zero_le_one)]
    simp [velG, hF.init _ hzw]
  rw [← hint]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa using this

/-- **The velocity defect has zero derivative on the zero section.** -/
theorem hasFDerivAt_velG_zero (hF : IsGeodesicFamily g Ω C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) :
    HasFDerivAt (velG φ) (0 : E3 × E3 →L[ℝ] E3) (z₀, 0) := by
  obtain ⟨c, hc0, hc⟩ := exists_velG_bound hF
  obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 hF.isOpen_P _ hz
  have h00 : velG φ (z₀, 0) = 0 := by
    have := hc z₀ 0 hz hz; simpa using this
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun k hk => ?_
  have hball : ball (0 : E3 × E3) (min ε (k / (c + 1))) ∈ 𝓝 (0 : E3 × E3) :=
    ball_mem_nhds _ (lt_min hε (by positivity))
  filter_upwards [hball] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ < ε := hh.trans_le (min_le_left _ _)
  have hh2 : ‖h‖ < k / (c + 1) := hh.trans_le (min_le_right _ _)
  have e : (z₀, (0 : E3)) + h = (z₀ + h.1, h.2) := by ext <;> simp
  have hp : (z₀ + h.1, h.2) ∈ P := e ▸ hεP (by simpa [dist_eq_norm] using hh1)
  have hp0 : ((z₀ + h.1), (0 : E3)) ∈ P := hεP (by
    rw [mem_ball, Prod.dist_eq]
    simp only [dist_self_add_left, dist_self, norm_nonneg, sup_of_le_left]
    exact lt_of_le_of_lt (norm_fst_le h) hh1)
  have hb := hc (z₀ + h.1) h.2 hp hp0
  have hsnd : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  simp only [h00, sub_zero, ContinuousLinearMap.zero_apply]
  rw [e]
  calc ‖velG φ (z₀ + h.1, h.2)‖ ≤ c * ‖h.2‖ ^ 2 := hb
    _ ≤ c * ‖h‖ ^ 2 := by gcongr
    _ ≤ (c + 1) * ‖h‖ * ‖h‖ := by nlinarith [norm_nonneg h]
    _ ≤ k * ‖h‖ := by
        gcongr
        rw [lt_div_iff₀ (by positivity)] at hh2
        linarith

end Vel

/-! ## The metric normalisation -/

section Norm

variable {g : Form3D}

/-- The inverse metric length `|v|_{g(x)}⁻¹` of `q = (x, v)`. -/
def nrm (g : Form3D) (q : E3 × E3) : ℝ := (√(g q.1 q.2 q.2))⁻¹

/-- The metric-unit vector `v / |v|_{g(x)}`. -/
def unitG (g : Form3D) (q : E3 × E3) : E3 := nrm g q • q.2

theorem metric_pos (hg : SmoothMetric g) (x : E3) {v : E3} (hv : v ≠ 0) : 0 < g x v v := by
  obtain ⟨c, hc, h⟩ := hg.coercive x
  have := h v
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith [mul_pos (mul_pos hc hn) hn]

theorem contDiffAt_nrm (hg : SmoothMetric g) {q : E3 × E3} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ 2 (nrm g) q := by
  have hQ : ContDiff ℝ 2 (fun q : E3 × E3 => g q.1 q.2 q.2) :=
    (((hg.smooth.of_le (by norm_num)).comp contDiff_fst).clm_apply contDiff_snd).clm_apply
      contDiff_snd
  have hp := metric_pos hg q.1 hq
  exact (hQ.contDiffAt.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'

theorem contDiffAt_unitG (hg : SmoothMetric g) {q : E3 × E3} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ 2 (unitG g) q :=
  (contDiffAt_nrm hg hq).smul contDiffAt_snd

theorem nrm_smul {x e : E3} {t : ℝ} (ht : 0 < t) : nrm g (x, t • e) = t⁻¹ * nrm g (x, e) := by
  simp only [nrm, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [show t * (t * g x e e) = t ^ 2 * g x e e by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq ht.le, mul_inv]

/-- `|w|_g⁻¹ w` only sees the direction of `w`. -/
theorem nrm_smul_self (x w : E3) : nrm g (x, w) • w = unitG g (x, ‖w‖⁻¹ • w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [unitG, nrm]
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e : w = ‖w‖ • (‖w‖⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  conv_lhs => rw [e, nrm_smul hr]
  simp only [unitG, smul_smul]
  congr 1
  field_simp

theorem nrm_eq (x w : E3) : nrm g (x, w) = ‖w‖⁻¹ * nrm g (x, ‖w‖⁻¹ • w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [nrm]
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e : w = ‖w‖ • (‖w‖⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  conv_lhs => rw [e, nrm_smul hr]

end Norm

/-! ## The two-sheet ratio as a function of the two phase points -/

section Ratio

variable {N : ℕ}

/-- The entries of the two-sheet ratio as a function of the launch point `a` and the arrival
point `b` of `E3 × E3`. -/
def ratioK (W : MWeight N) (i j : Fin N) (x : (E3 × E3) × (E3 × E3)) : ℝ :=
  entry ((1 / 2 : ℝ) • ((W x.1.1 x.1.2).inverse ∘L W x.2.1 x.2.2 +
    (W x.1.1 (-x.1.2)).inverse ∘L W x.2.1 (-x.2.2))) i j

theorem contDiff_entry (i j : Fin N) :
    ContDiff ℝ 2 (fun A : Vec N →L[ℝ] Vec N => entry A i j) :=
  contDiff_const.inner ℝ (contDiff_id.clm_apply contDiff_const)

theorem exists_equiv_of_isUnit {A : Vec N →L[ℝ] Vec N} (hA : IsUnit A) :
    ∃ e : Vec N ≃L[ℝ] Vec N, (e : Vec N →L[ℝ] Vec N) = A :=
  ⟨ContinuousLinearEquiv.unitsEquiv ℝ (Vec N) hA.unit, by
    ext v; simp [ContinuousLinearEquiv.unitsEquiv_apply]⟩

theorem inverse_comp_self {A : Vec N →L[ℝ] Vec N} (hA : IsUnit A) :
    A.inverse ∘L A = ContinuousLinearMap.id ℝ (Vec N) := by
  obtain ⟨e, rfl⟩ := exists_equiv_of_isUnit hA
  rw [ContinuousLinearMap.inverse_equiv]
  ext v; simp

theorem contDiffAt_inverse_comp {W : MWeight N} {U : Set (E3 × E3)} (hU : IsOpen U)
    (hW : ContDiffOn ℝ 2 (fun q : E3 × E3 => W q.1 q.2) U) (hu : ∀ q ∈ U, IsUnit (W q.1 q.2))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E3 × E3} {x : X}
    (hf : ContDiffAt ℝ 2 f x) (hx : f x ∈ U) :
    ContDiffAt ℝ 2 (fun y => (W (f y).1 (f y).2).inverse) x := by
  obtain ⟨e, he⟩ := exists_equiv_of_isUnit (hu _ hx)
  have hi : ContDiffAt ℝ 2 ContinuousLinearMap.inverse (W (f x).1 (f x).2) := by
    rw [← he]; exact contDiffAt_map_inverse e
  have hWf : ContDiffAt ℝ 2 (fun y => W (f y).1 (f y).2) x :=
    (hW.contDiffAt (hU.mem_nhds hx)).comp x hf
  exact hi.comp x hWf

theorem contDiffAt_ratioK {W : MWeight N} {U : Set (E3 × E3)} (hU : IsOpen U)
    (hW : ContDiffOn ℝ 2 (fun q : E3 × E3 => W q.1 q.2) U) (hu : ∀ q ∈ U, IsUnit (W q.1 q.2))
    (i j : Fin N) {x : (E3 × E3) × (E3 × E3)} (h1 : x.1 ∈ U) (h2 : x.2 ∈ U)
    (h1' : (x.1.1, -x.1.2) ∈ U) (h2' : (x.2.1, -x.2.2) ∈ U) :
    ContDiffAt ℝ 2 (ratioK W i j) x := by
  have hWc : ∀ {f : (E3 × E3) × (E3 × E3) → E3 × E3}, ContDiffAt ℝ 2 f x → f x ∈ U →
      ContDiffAt ℝ 2 (fun y => W (f y).1 (f y).2) x := fun hf hx =>
    (hW.contDiffAt (hU.mem_nhds hx)).comp x hf
  have a1 := contDiffAt_inverse_comp hU hW hu (f := fun y : (E3 × E3) × (E3 × E3) => y.1) contDiffAt_fst h1
  have a2 := contDiffAt_inverse_comp hU hW hu (f := fun y : (E3 × E3) × (E3 × E3) => (y.1.1, -y.1.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_fst.snd.neg) h1'
  have b1 := hWc (f := fun y : (E3 × E3) × (E3 × E3) => y.2) contDiffAt_snd h2
  have b2 := hWc (f := fun y : (E3 × E3) × (E3 × E3) => (y.2.1, -y.2.2)) (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.neg)
    h2'
  exact (contDiff_entry i j).contDiffAt.comp x (((a1.clm_comp b1).add (a2.clm_comp b2)).const_smul
    (1 / 2 : ℝ))

theorem ratioK_diag {W : MWeight N} (i j : Fin N) {a : E3 × E3} (ha : IsUnit (W a.1 a.2))
    (ha' : IsUnit (W a.1 (-a.2))) : ratioK W i j (a, a) = if i = j then 1 else 0 := by
  simp only [ratioK, inverse_comp_self ha, inverse_comp_self ha']
  rw [show (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Vec N) + ContinuousLinearMap.id ℝ (Vec N)) =
    ContinuousLinearMap.id ℝ (Vec N) by ext v; simp; ring]
  simp only [entry, ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left,
    PiLp.single_apply, map_one, one_mul]

end Ratio

/-! ## The chord maps -/

section Chord

variable {N : ℕ} {g : Form3D} {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3}

/-- The launch point and its Euclidean direction, `(z, ψ / |ψ|)`. -/
def Zm (ψ : E3 × E3 → E3) (x : E3 × E3) : E3 × E3 := (x.1, ‖ψ x‖⁻¹ • ψ x)

/-- The velocity defect divided by `|ψ|`. -/
def Hm (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (x : E3 × E3) : E3 :=
  ‖ψ x‖⁻¹ • velG φ (x.1, ψ x)

/-- The launch phase point `(z, u)`, `u` the metric-unit launch velocity. -/
def Am (g : Form3D) (ψ : E3 × E3 → E3) (x : E3 × E3) : E3 × E3 := (x.1, unitG g (Zm ψ x))

/-- The arrival phase point `(y, u')`. -/
def Bm (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (x : E3 × E3) : E3 × E3 :=
  (x.2, unitG g (Zm ψ x) + nrm g (Zm ψ x) • Hm φ ψ x)

theorem entry_id (i j : Fin N) :
    entry (ContinuousLinearMap.id ℝ (Vec N)) i j = if i = j then 1 else 0 := by
  simp only [entry, ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left,
    PiLp.single_apply, map_one, one_mul]

/-- Off the diagonal, the entries of `wRatio` are `ratioK` at the launch and arrival points. -/
theorem entry_wRatio_eq (W : MWeight N) (i j : Fin N) {x : E3 × E3} (hx : x.1 ≠ x.2) :
    entry (wRatio g φ ψ W x) i j = ratioK W i j (Am g ψ x, Bm g φ ψ x) := by
  have h1 : nrm g (x.1, ψ x) • ψ x = unitG g (Zm ψ x) := nrm_smul_self x.1 (ψ x)
  have h2 : nrm g (x.1, ψ x) • (φ (x.1, ψ x) 1).2 =
      unitG g (Zm ψ x) + nrm g (Zm ψ x) • Hm φ ψ x := by
    have e : (φ (x.1, ψ x) 1).2 = ψ x + velG φ (x.1, ψ x) := by simp [velG]
    rw [e, smul_add, h1, nrm_eq, Hm, Zm, smul_smul, mul_comm]
  simp only [wRatio, if_neg hx, ratioK, Am, Bm]
  rw [show (√(g x.1 (ψ x) (ψ x)))⁻¹ = nrm g (x.1, ψ x) from rfl, h1, h2]

theorem norm_prod_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X →L[ℝ] Y) (h : X →L[ℝ] Z) {a b : ℝ} (hf : ‖f‖ ≤ a) (hh : ‖h‖ ≤ b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : ‖f.prod h‖ ≤ a + b := by
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_mk]
  exact max_le (hf.trans (by linarith)) (hh.trans (by linarith))

/-- **The derivative bound at one point.** -/
theorem exists_deriv_bound {W : MWeight N} {i j : Fin N} {p : E3 × E3} {r : ℝ}
    (hr : r = ‖p.2 - p.1‖) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {ψ' : E3 × E3 →L[ℝ] E3} (hψ : HasFDerivAt ψ ψ' p) (hψb : ‖ψ'‖ ≤ 3)
    (hw1 : r / 2 ≤ ‖ψ p‖) (hw2 : ‖ψ p‖ ≤ 2 * r)
    {Mv cv Mu MK : ℝ} (hMv : 0 ≤ Mv) (hcv : 0 ≤ cv) (hMu : 0 ≤ Mu) (hMK : 0 ≤ MK)
    {G' : E3 × E3 →L[ℝ] E3} (hG : HasFDerivAt (velG φ) G' (p.1, ψ p))
    (hGb : ‖G'‖ ≤ Mv * ‖ψ p‖) (hvb : ‖velG φ (p.1, ψ p)‖ ≤ cv * ‖ψ p‖ ^ 2)
    {U' : E3 × E3 →L[ℝ] E3} (hU : HasFDerivAt (unitG g) U' (Zm ψ p)) (hUb : ‖U'‖ ≤ Mu)
    {N' : E3 × E3 →L[ℝ] ℝ} (hN : HasFDerivAt (nrm g) N' (Zm ψ p)) (hNb : ‖N'‖ ≤ Mu)
    (hnb : |nrm g (Zm ψ p)| ≤ Mu)
    {K₁ K₀ : (E3 × E3) × (E3 × E3) →L[ℝ] ℝ}
    (hK : HasFDerivAt (ratioK W i j) K₁ (Am g ψ p, Bm g φ ψ p))
    (hK10 : ‖K₁ - K₀‖ ≤ MK * ‖Bm g φ ψ p - Am g ψ p‖) (hK1 : ‖K₁‖ ≤ MK)
    (hdiag : K₀ ∘L (ContinuousLinearMap.id ℝ (E3 × E3)).prod
      (ContinuousLinearMap.id ℝ (E3 × E3)) = 0) :
    ‖Bm g φ ψ p - Am g ψ p‖ ≤ (1 + 2 * Mu * cv) * r ∧
    ∃ D : E3 × E3 →L[ℝ] ℝ, HasFDerivAt (fun x => ratioK W i j (Am g ψ x, Bm g φ ψ x)) D p ∧
      ‖D‖ ≤ MK * (1 + 2 * Mu * cv) * (1 + 13 * Mu) + MK * (2 + Mu * (4 * Mv + 29 * cv)) := by
  have hw0 : 0 < ‖ψ p‖ := by linarith
  have hψ0 : ψ p ≠ 0 := norm_pos_iff.1 hw0
  set w := ‖ψ p‖ with hw
  -- the direction
  obtain ⟨E', hE, hEb⟩ := exists_hasFDerivAt_inv_norm_smul hψ hψ hψ0
  have hEb' : ‖E'‖ ≤ 12 / r := by
    refine hEb.trans ?_
    rw [← hw, show ‖ψ'‖ * w / w ^ 2 = ‖ψ'‖ / w by field_simp]
    rw [← add_div, div_le_div_iff₀ hw0 hr0]
    nlinarith [norm_nonneg ψ']
  have hZ : HasFDerivAt (Zm ψ) ((ContinuousLinearMap.fst ℝ E3 E3).prod E') p :=
    hasFDerivAt_fst.prodMk hE
  set Z' := (ContinuousLinearMap.fst ℝ E3 E3).prod E' with hZ'
  have hZb : ‖Z'‖ ≤ 1 + 12 / r :=
    norm_prod_le _ _ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) hEb' zero_le_one (by positivity)
  have hUZ : HasFDerivAt (fun x => unitG g (Zm ψ x)) (U' ∘L Z') p := hU.comp p hZ
  have hNZ : HasFDerivAt (fun x => nrm g (Zm ψ x)) (N' ∘L Z') p := hN.comp p hZ
  have hUZb : ‖U' ∘L Z'‖ ≤ Mu * (1 + 12 / r) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
  have hNZb : ‖N' ∘L Z'‖ ≤ Mu * (1 + 12 / r) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
  -- the velocity defect
  have hV : HasFDerivAt (fun x => velG φ (x.1, ψ x))
      (G' ∘L (ContinuousLinearMap.fst ℝ E3 E3).prod ψ') p :=
    HasFDerivAt.comp (g := velG φ) (f := fun x : E3 × E3 => (x.1, ψ x)) p hG
      (hasFDerivAt_fst.prodMk hψ)
  have hVb : ‖G' ∘L (ContinuousLinearMap.fst ℝ E3 E3).prod ψ'‖ ≤ Mv * w * 4 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hGb
      ((norm_prod_le _ _ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) hψb zero_le_one
          (by norm_num)).trans (by norm_num)) (norm_nonneg _) (by positivity))
  obtain ⟨H', hH, hHb⟩ := exists_hasFDerivAt_inv_norm_smul hψ hV hψ0
  have hHb' : ‖H'‖ ≤ 4 * Mv + 3 * cv := by
    refine hHb.trans ?_
    rw [← hw]
    have t1 : ‖G' ∘L (ContinuousLinearMap.fst ℝ E3 E3).prod ψ'‖ / w ≤ 4 * Mv := by
      rw [div_le_iff₀ hw0]; linarith
    have t2 : ‖ψ'‖ * ‖velG φ (p.1, ψ p)‖ / w ^ 2 ≤ 3 * cv := by
      rw [div_le_iff₀ (by positivity)]
      calc ‖ψ'‖ * ‖velG φ (p.1, ψ p)‖ ≤ 3 * (cv * w ^ 2) := by gcongr
        _ = 3 * cv * w ^ 2 := by ring
    linarith
  have hHp : ‖Hm φ ψ p‖ ≤ 2 * cv * r := by
    simp only [Hm, norm_smul, norm_inv, norm_norm]
    rw [← hw, inv_mul_le_iff₀ hw0]
    calc _ ≤ cv * w ^ 2 := hvb
      _ = w * (cv * w) := by ring
      _ ≤ w * (cv * (2 * r)) := by gcongr
      _ = w * (2 * cv * r) := by ring
  -- the product `nrm • H`
  have hNH := hNZ.smul hH
  set D2 := nrm g (Zm ψ p) • H' + (N' ∘L Z').smulRight (Hm φ ψ p) with hD2
  have hD2b : ‖D2‖ ≤ Mu * (4 * Mv + 29 * cv) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
    have a1 : |nrm g (Zm ψ p)| * ‖H'‖ ≤ Mu * (4 * Mv + 3 * cv) :=
      mul_le_mul hnb hHb' (norm_nonneg _) hMu
    have a2 : ‖N' ∘L Z'‖ * ‖Hm φ ψ p‖ ≤ Mu * (1 + 12 / r) * (2 * cv * r) :=
      mul_le_mul hNZb hHp (norm_nonneg _) (by positivity)
    have a3 : Mu * (1 + 12 / r) * (2 * cv * r) = Mu * (2 * cv) * (r + 12) := by
      field_simp
    have a4 : Mu * (2 * cv) * (r + 12) ≤ Mu * (2 * cv) * 13 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- the launch and arrival maps
  have hA : HasFDerivAt (Am g ψ) ((ContinuousLinearMap.fst ℝ E3 E3).prod (U' ∘L Z')) p :=
    hasFDerivAt_fst.prodMk hUZ
  have hB : HasFDerivAt (Bm g φ ψ) ((ContinuousLinearMap.snd ℝ E3 E3).prod (U' ∘L Z' + D2)) p :=
    hasFDerivAt_snd.prodMk (hUZ.add hNH)
  set A' := (ContinuousLinearMap.fst ℝ E3 E3).prod (U' ∘L Z') with hA'
  set B' := (ContinuousLinearMap.snd ℝ E3 E3).prod (U' ∘L Z' + D2) with hB'
  have hAb : r * ‖A'‖ ≤ 1 + 13 * Mu := by
    have h := norm_prod_le _ _ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) hUZb zero_le_one
      (by positivity)
    have e : r * (1 + Mu * (1 + 12 / r)) = r + Mu * r + 12 * Mu := by field_simp; ring
    calc r * ‖A'‖ ≤ r * (1 + Mu * (1 + 12 / r)) := mul_le_mul_of_nonneg_left h hr0.le
      _ ≤ 1 + 13 * Mu := by
          rw [e]; have := mul_le_mul_of_nonneg_left hr1 hMu; linarith
  have hBA : B' - A' = (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3).prod D2 := by
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
    · rfl
    · show (U' ∘L Z' + D2) v - (U' ∘L Z') v = D2 v
      rw [ContinuousLinearMap.add_apply]; abel
  have hsf : ‖ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      have h1 := norm_fst_le v
      have h2 := norm_snd_le v
      calc ‖(ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3) v‖
          = ‖v.2 - v.1‖ := rfl
        _ ≤ ‖v.2‖ + ‖v.1‖ := norm_sub_le _ _
        _ ≤ 2 * ‖v‖ := by linarith
  have hBAb : ‖B' - A'‖ ≤ 2 + Mu * (4 * Mv + 29 * cv) := by
    rw [hBA]; exact norm_prod_le _ _ hsf hD2b (by norm_num) (by positivity)
  -- the distance of the two phase points
  have hdist : ‖Bm g φ ψ p - Am g ψ p‖ ≤ (1 + 2 * Mu * cv) * r := by
    have e : Bm g φ ψ p - Am g ψ p = (p.2 - p.1, nrm g (Zm ψ p) • Hm φ ψ p) := by
      ext <;> simp [Am, Bm]
    rw [e, Prod.norm_mk, norm_smul, Real.norm_eq_abs, ← hr]
    have hmc : 0 ≤ 2 * Mu * cv * r := by positivity
    refine max_le (by linarith) ?_
    calc |nrm g (Zm ψ p)| * ‖Hm φ ψ p‖ ≤ Mu * (2 * cv * r) := mul_le_mul hnb hHp (norm_nonneg _) hMu
      _ ≤ (1 + 2 * Mu * cv) * r := by linarith
  refine ⟨hdist, _, HasFDerivAt.comp (g := ratioK W i j)
    (f := fun x => (Am g ψ x, Bm g φ ψ x)) p hK (hA.prodMk hB), ?_⟩
  refine (norm_comp_prod_le hdiag A' B').trans ?_
  have b1 : ‖K₁ - K₀‖ * ‖A'‖ ≤ MK * (1 + 2 * Mu * cv) * (1 + 13 * Mu) := by
    calc ‖K₁ - K₀‖ * ‖A'‖ ≤ MK * ((1 + 2 * Mu * cv) * r) * ‖A'‖ := by
          gcongr; exact hK10.trans (by gcongr)
      _ = MK * (1 + 2 * Mu * cv) * (r * ‖A'‖) := by ring
      _ ≤ _ := by gcongr
  have b2 : ‖K₁‖ * ‖B' - A'‖ ≤ MK * (2 + Mu * (4 * Mv + 29 * cv)) := by gcongr
  linarith

end Chord

end MathlibExt.Analysis.Scattering.ThinCapWRatio3D
