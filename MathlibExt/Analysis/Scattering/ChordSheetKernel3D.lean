/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordDirection3D

/-!
# The two sheets at one chart point as a kernel (`BR-13c-V2`)

At a chart point `x`, the direction integral of `ChordDirection3D.inner_normL_eq`'s right side is
a kernel integral over `exp_x(B_ρ)`: each sheet by `ChordCapFormKernel3D.sheet_eq_kernel`, the
backward one turned forward by the antipodal map. The sheet weight is the cut amplitude at the ray
point with the factor `|ω|_g⁻¹`, capped so that it is bounded. Its kernel is the amplitude over
`|ψ|² J`, which on the ball holding the support of the field is `V2`'s `sheetKer` with the chart
amplitudes and the Jacobian `J⁻¹`.

## Main results

* `integrableOn_curvedKernel`: the kernel side of the change of variables is integrable.
* `sphere_sheets_eq_kernel`: the direction integral of both sheets as kernel integrals.
* `curvedKernel_sheetWeight`: the kernel of a sheet weight is `A / (|ψ|² J)`.
* `kernel_integral_eq`: the kernel integral at `x` in `V2`'s form, over all `y`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ChordNoReentry3D
open MathlibExt.Analysis.Scattering.ChordLaunchUnique3D
open MathlibExt.Analysis.Scattering.ChordChartPart3D
open MathlibExt.Analysis.Scattering.ChordWindow3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.ChordAmpMatch3D
open MathlibExt.Analysis.Scattering.CapChartTangency3D

open MathlibExt.Analysis.Scattering.ChordLaunchChart3D
open MathlibExt.Analysis.Scattering.ChordKernelReg3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

open MathlibExt.Analysis.Scattering.ChordDirection3D
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordSheetKernel3D


variable {g : Form3D} {φ : E3 × E3 → ℝ → E3 × E3}

/-- **The kernel side is integrable**, under the hypotheses of the change of variables. -/
theorem integrableOn_curvedKernel {W : E3 × E3 × ℝ → ℝ} {ψ : E3 × E3 → E3}
    {f : E3 → ℝ} {z : E3} {ρ B m : ℝ}
    (hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, 0 < expJac g φ (z, w))
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψ (z, expMap g φ (z, w)) = w)
    (hWm : Measurable W) (hWb : ∀ x, |W x| ≤ B) (hfm : Measurable f) (hfb : ∀ y, |f y| ≤ m) :
    IntegrableOn (fun y => curvedKernel g φ W ψ (z, y) * f y)
      ((fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ) := by
  set e : E3 → E3 := fun w => expMap g φ (z, w)
  set k : E3 → ℝ := fun w => W (z, ‖w‖⁻¹ • w, ‖w‖) * f (e w)
  have hcont : ContinuousOn e (ball (0 : E3) ρ) := fun w hw =>
    (hd w hw).continuousAt.continuousWithinAt
  have hk : AEStronglyMeasurable k (volume.restrict (ball (0 : E3) ρ)) := by
    have h1 : Measurable fun w : E3 => W (z, ‖w‖⁻¹ • w, ‖w‖) := hWm.comp (by fun_prop)
    have h2 : AEMeasurable (fun w => f (e w)) (volume.restrict (ball (0 : E3) ρ)) :=
      hfm.comp_aemeasurable (hcont.aemeasurable measurableSet_ball)
    exact (h1.aemeasurable.mul h2).aestronglyMeasurable
  have hkb : ∀ w ∈ ball (0 : E3) ρ, |k w| ≤ B * m := fun w _ => by
    rw [abs_mul]
    exact mul_le_mul (hWb _) (hfb _) (abs_nonneg _) ((abs_nonneg _).trans (hWb 0))
  have hrad : IntegrableOn (fun w : E3 => (B * m) * (‖w‖ ^ 2)⁻¹) (ball (0 : E3) ρ) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => (B * m) * (r ^ 2)⁻¹)]
    refine (integrableOn_const (μ := volume) (s := Ioo (0 : ℝ) ρ) (C := B * m)
      measure_Ioo_lt_top.ne).congr_fun
      (fun t ht => ?_) measurableSet_Ioo
    have : t ≠ 0 := ht.1.ne'
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    field_simp
  have hint : IntegrableOn (fun w => k w / ‖w‖ ^ 2) (ball (0 : E3) ρ) := by
    simp only [div_eq_mul_inv]
    refine hrad.mono' (hk.mul
      (by fun_prop : Measurable fun w : E3 => (‖w‖ ^ 2)⁻¹).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg ‖w‖))]
    exact mul_le_mul_of_nonneg_right (hkb w hw) (inv_nonneg.2 (sq_nonneg ‖w‖))
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball
    (fun w hw => (hd w hw).hasFDerivAt.hasFDerivWithinAt) (fun w hw w' hw' h => by
      rw [← hinv w hw, ← hinv w' hw']; exact congrArg (fun y => ψ (z, y)) h)]
  refine hint.congr_fun (fun w hw => ?_) measurableSet_ball
  have hJw : (fderiv ℝ e w).det = expJac g φ (z, w) := rfl
  have hJ0 := hJ w hw
  rw [hJw, abs_of_pos hJ0, smul_eq_mul, curvedKernel]
  simp only [e, hinv w hw]
  by_cases hw0 : w = 0
  · simp [k, hw0]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    simp only [k, e]
    field_simp


open Classical in
/-- The chart exponential at `x`, extended by `x` off `B_ρ`: measurable everywhere. -/
noncomputable def expPiece (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3) (x : E3) (ρ : ℝ) :
    E3 → E3 :=
  (ball (0 : E3) ρ).piecewise (fun v => expMap g φ (x, v)) fun _ => x

lemma expPiece_of_mem {x v : E3} {ρ : ℝ} (hv : v ∈ ball (0 : E3) ρ) :
    expPiece g φ x ρ v = expMap g φ (x, v) := by
  classical
  exact piecewise_eq_of_mem _ _ _ hv

lemma measurable_expPiece {x : E3} {ρ : ℝ}
    (hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (x, w)) w) :
    Measurable (expPiece g φ x ρ) := by
  classical
  exact ContinuousOn.measurable_piecewise (fun w hw => (hd w hw).continuousAt.continuousWithinAt)
    continuousOn_const measurableSet_ball

/-- The weight of sheet `b`, entry `(i, j)`, in launch time: `|ω|_g⁻¹ · cutAmp(x, exp_x(s ω̂))`,
`ω̂ = ω / |ω|_g`, with `|ω|_g` capped below by `κ` so that the weight is bounded. -/
noncomputable def sheetWeight (A : E3 × E3 → ℝ) (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3)
    (x : E3) (ρ κ : ℝ) (q : E3 × E3 × ℝ) : ℝ :=
  (max (√(g q.1 q.2.1 q.2.1)) κ)⁻¹ * A (q.1, expPiece g φ x ρ (q.2.2 • unitLaunch g q.1 q.2.1))

lemma measurable_sheetWeight {A : E3 × E3 → ℝ} (hA : Measurable A) {x : E3} {ρ κ : ℝ}
    (hE : Measurable (expPiece g φ x ρ)) :
    Measurable fun y : E3 × ℝ => sheetWeight A g φ x ρ κ (x, y) := by
  have hgc : Continuous fun u : E3 => g x u u := by fun_prop
  have hs : Measurable fun y : E3 × ℝ => √(g x y.1 y.1) :=
    (hgc.measurable.comp measurable_fst).sqrt
  have hU : Measurable fun y : E3 × ℝ => y.2 • unitLaunch g x y.1 := by
    unfold unitLaunch
    exact measurable_snd.smul (hs.inv.smul measurable_fst)
  exact (hs.max measurable_const).inv.mul (hA.comp (measurable_const.prodMk (hE.comp hU)))

lemma abs_sheetWeight_le {A : E3 × E3 → ℝ} {B : ℝ} (hB : ∀ q, |A q| ≤ B) {x : E3} {ρ κ : ℝ}
    (hκ : 0 < κ) (q : E3 × E3 × ℝ) : |sheetWeight A g φ x ρ κ q| ≤ κ⁻¹ * B := by
  have hm : κ ≤ max (√(g q.1 q.2.1 q.2.1)) κ := le_max_right _ _
  have hm0 : 0 < max (√(g q.1 q.2.1 q.2.1)) κ := lt_of_lt_of_le hκ hm
  rw [sheetWeight, abs_mul, abs_inv, abs_of_pos hm0]
  exact mul_le_mul (inv_anti₀ hκ hm) (hB _) (abs_nonneg _) (inv_nonneg.2 hκ.le)

lemma sheetWeight_on_sphere {A : E3 × E3 → ℝ} {x : E3} {ρ κ : ℝ} (ω : sphere (0 : E3) 1)
    (hκg : κ ≤ √(g x ω ω)) (hgw : 0 < √(g x ω ω)) {s : ℝ} (hs : s ∈ Ioo 0 (√(g x ω ω) * ρ)) :
    sheetWeight A g φ x ρ κ (x, (ω : E3), s) =
      (√(g x ω ω))⁻¹ * A (x, expMap g φ (x, s • unitLaunch g x ω)) := by
  have hω : ‖(ω : E3)‖ = 1 := by simp
  have hmem : s • unitLaunch g x ω ∈ ball (0 : E3) ρ := by
    rw [mem_ball_zero_iff, norm_smul, unitLaunch, norm_smul, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), hω, mul_one, Real.norm_of_nonneg hs.1.le,
      ← div_eq_mul_inv, div_lt_iff₀ hgw, mul_comm]
    exact hs.2
  simp only [sheetWeight, max_eq_left hκg, expPiece_of_mem hmem]


/-- **The two sheets at one chart point, as kernel integrals.** The direction integral of the
per-direction form of `inner_normL_eq`, with amplitudes `A b i j` measurable and bounded, is
`∑ᵢ ∑ⱼ Fᵢ(x) ∫_{exp_x(B_ρ)} (K⁺ᵢⱼ + K⁻ᵢⱼ)(x, y) Fⱼ(y) dy`. The backward sheet is turned forward
by the antipodal map of the sphere. -/
theorem sphere_sheets_eq_kernel (hg : SmoothMetric g) {ψ : E3 × E3 → E3} {x : E3} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (x, w)) w)
    (hJ : ∀ w ∈ ball (0 : E3) ρ, 0 < expJac g φ (x, w))
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψ (x, expMap g φ (x, w)) = w) {κ : ℝ} (hκ : 0 < κ)
    (hκg : ∀ ω : sphere (0 : E3) 1, κ ≤ √(g x ω ω))
    {A : Bool → Fin 3 → Fin 3 → E3 × E3 → ℝ} {B : ℝ} (hA : ∀ b i j, Measurable (A b i j))
    (hB : ∀ b i j q, |A b i j q| ≤ B) {F : E3 → E3} (hFm : Measurable F) {m : ℝ}
    (hFb : ∀ y, ‖F y‖ ≤ m) :
    ∫ ω : sphere (0 : E3) 1, (∑ i : Fin 3, ∑ j : Fin 3, F x i * (√(g x ω ω))⁻¹ *
        ((∫ u in Ioo 0 (√(g x ω ω) * ρ), A true i j (x, expMap g φ (x, u • launch g x ω)) *
            F (expMap g φ (x, u • launch g x ω)) j) +
          ∫ u in Ioo 0 (√(g x ω ω) * ρ), A false i j (x, expMap g φ (x, (-u) • launch g x ω)) *
            F (expMap g φ (x, (-u) • launch g x ω)) j)) ∂(volume : Measure E3).toSphere =
      ∑ i : Fin 3, ∑ j : Fin 3, F x i *
        ∫ y in (fun w => expMap g φ (x, w)) '' ball (0 : E3) ρ,
          (∑ b : Bool, curvedKernel g φ (launchWeight g (sheetWeight (A b i j) g φ x ρ κ)) ψ
            (x, y)) * F y j := by
  have hcz : IsCoercive (g x) := hg.coercive x
  have hE := measurable_expPiece (g := g) (φ := φ) hd
  have hfm : ∀ j : Fin 3, Measurable fun y => F y j := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.measurable.comp hFm
  have hfb : ∀ (j : Fin 3) y, |F y j| ≤ m := fun j y => by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (F y) j).trans (hFb y)
  set Φ : Bool → Fin 3 → Fin 3 → sphere (0 : E3) 1 → ℝ := fun b i j ω =>
    ∫ s in Ioo 0 (√(g x ω ω) * ρ), sheetWeight (A b i j) g φ x ρ κ (x, (ω : E3), s) *
      F (expMap g φ (x, s • unitLaunch g x ω)) j with hΦ
  have hsk := fun b i j => sheet_eq_kernel (ψ := ψ) hρ.le hd hJ hinv hcz
    (measurable_sheetWeight (hA b i j) hE) (abs_sheetWeight_le (hB b i j) hκ) (hfm j) (hfb j)
  have hI : ∀ b i j, Integrable (Φ b i j) (volume : Measure E3).toSphere := fun b i j =>
    (hsk b i j).1
  have hIn : ∀ b i j, Integrable (fun ω => Φ b i j (sphereNeg ω))
      (volume : Measure E3).toSphere := fun b i j => by
    have h : MeasurePreserving sphereNegEquiv (volume : Measure E3).toSphere
        (volume : Measure E3).toSphere := measurePreserving_sphereNeg
    exact (h.integrable_comp_emb sphereNegEquiv.measurableEmbedding).2 (hI b i j)
  have hgw : ∀ ω : sphere (0 : E3) 1, 0 < √(g x ω ω) := fun ω =>
    sqrt_pos_of_coercive hcz (ω := ω) (by rintro h; simpa [h] using ω.2)
  -- the integrand, sheet by sheet
  have hpt : ∀ ω : sphere (0 : E3) 1, (∑ i : Fin 3, ∑ j : Fin 3, F x i * (√(g x ω ω))⁻¹ *
        ((∫ u in Ioo 0 (√(g x ω ω) * ρ), A true i j (x, expMap g φ (x, u • launch g x ω)) *
            F (expMap g φ (x, u • launch g x ω)) j) +
          ∫ u in Ioo 0 (√(g x ω ω) * ρ), A false i j (x, expMap g φ (x, (-u) • launch g x ω)) *
            F (expMap g φ (x, (-u) • launch g x ω)) j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, F x i * (Φ true i j ω + Φ false i j (sphereNeg ω)) := fun ω => by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_add, ← integral_const_mul, ← integral_const_mul]
    have hneg : g x (sphereNeg ω) (sphereNeg ω) = g x ω ω := by simp [sphereNeg]
    congr 2
    · refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [sheetWeight_on_sphere ω (hκg ω) (hgw ω) hu, launch_eq_unitLaunch]
      ring
    · simp only [hΦ, hneg]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hu' : u ∈ Ioo 0 (√(g x (sphereNeg ω) (sphereNeg ω)) * ρ) := by rwa [hneg]
      rw [sheetWeight_on_sphere (sphereNeg ω) (hκg _) (hgw _) hu', hneg, launch_eq_unitLaunch]
      have : (-u) • unitLaunch g x ω = u • unitLaunch g x ((sphereNeg ω : sphere (0 : E3) 1) :
          E3) := by
        simp [sphereNeg, unitLaunch_neg, neg_smul, smul_neg]
      rw [this]
      ring
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => integrable_finsetSum _ fun j _ =>
      ((hI true i j).add (hIn false i j)).const_mul _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum]
  swap
  · exact fun j _ => ((hI true i j).add (hIn false i j)).const_mul _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_add (hI true i j) (hIn false i j),
    integral_sphereNeg (Φ false i j), (hsk true i j).2, (hsk false i j).2]
  congr 1
  have hint : ∀ b, IntegrableOn (fun y => curvedKernel g φ
      (launchWeight g (sheetWeight (A b i j) g φ x ρ κ)) ψ (x, y) * F y j)
      ((fun w => expMap g φ (x, w)) '' ball (0 : E3) ρ) := fun b =>
    integrableOn_curvedKernel (W := frozenWeight g (sheetWeight (A b i j) g φ x ρ κ) x) hd hJ
      hinv (measurable_frozenWeight (measurable_sheetWeight (hA b i j) hE))
      (abs_frozenWeight_le (abs_sheetWeight_le (hB b i j) hκ)) (hfm j) (hfb j)
  simp_rw [Fintype.sum_bool, add_mul]
  rw [integral_add (hint true) (hint false)]


/-- The kernel of a sheet weight is the amplitude over `|ψ|² J`. -/
lemma curvedKernel_sheetWeight {ψ : E3 × E3 → E3} {A : E3 × E3 → ℝ} {x y : E3} {ρ κ : ℝ}
    (hκg : ∀ u : E3, ‖u‖ = 1 → κ ≤ √(g x u u)) (hκ : 0 < κ) (hv : ψ (x, y) ∈ ball (0 : E3) ρ)
    (hy : expMap g φ (x, ψ (x, y)) = y) :
    curvedKernel g φ (launchWeight g (sheetWeight A g φ x ρ κ)) ψ (x, y) =
      A (x, y) / (‖ψ (x, y)‖ ^ 2 * expJac g φ (x, ψ (x, y))) := by
  unfold curvedKernel
  obtain ⟨v, hvdef⟩ : ∃ v, ψ (x, y) = v := ⟨_, rfl⟩
  simp only [hvdef] at hv hy ⊢
  by_cases hv0 : v = 0
  · simp [hv0]
  congr 1
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨u, hudef⟩ : ∃ u, ‖v‖⁻¹ • v = u := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := by
    rw [← hudef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have huu : ‖u‖⁻¹ • u = u := by rw [hu1, inv_one, one_smul]
  have ha := hκg u hu1
  have ha0 : 0 < √(g x u u) := lt_of_lt_of_le hκ ha
  have hpt : (√(g x u u) * ‖v‖) • unitLaunch g x u = v := by
    rw [unitLaunch, smul_smul, mul_right_comm, mul_inv_cancel₀ ha0.ne', one_mul, ← hudef,
      smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hudef, launchWeight, huu, sheetWeight]
  simp only [max_eq_left ha, hpt, expPiece_of_mem hv, hy]
  rw [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]


/-- **The kernel integral at one chart point in `V2`'s form.** If the ball `B(x₁, ρ₁)` holding the
support of `F` lies in `exp_x(B_ρ)`, the kernel integral over `exp_x(B_ρ)` of the cut amplitudes
is the integral over all `y` of `sheetKer` with the chart amplitudes and the Jacobian `J⁻¹`. -/
theorem kernel_integral_eq {G : Form3D} {DΦ₂ : Weight} {e : OpenPartialHomeomorph E3 E3}
    {ψ : E3 × E3 → E3} {exitT : E3 → E3 → ℝ} {χ : ℝ → ℝ} {x₁ x : E3} {ρ₁ ρ κ h : ℝ}
    (hd : ∀ w ∈ ball (0 : E3) ρ, DifferentiableAt ℝ (fun w => expMap g φ (x, w)) w)
    (hinv : ∀ w ∈ ball (0 : E3) ρ, ψ (x, expMap g φ (x, w)) = w)
    (hκg : ∀ u : E3, ‖u‖ = 1 → κ ≤ √(g x u u)) (hκ : 0 < κ) (hx : x ∈ ball x₁ ρ₁)
    (hsub : ∀ y ∈ ball x₁ ρ₁, ψ (x, y) ∈ ball (0 : E3) ρ ∧ expMap g φ (x, ψ (x, y)) = y)
    (hψx : ψ (x, x) = 0) {F : E3 → E3} (hF0 : ∀ y ∉ ball x₁ ρ₁, F y = 0) (i j : Fin 3) :
    ∫ y in (fun w => expMap g φ (x, w)) '' ball (0 : E3) ρ,
        (∑ b : Bool, curvedKernel g φ (launchWeight g
          (sheetWeight (cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j) g φ x ρ κ)) ψ (x, y)) *
          F y j =
      ∫ y, (∑ b : Bool, sheetKer χ x₁ 1 h x (ψ (x, y))
        (chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j (x, y) *
          (expJac g φ (x, ψ (x, y)))⁻¹)) * F y j := by
  have hS : MeasurableSet ((fun w => expMap g φ (x, w)) '' ball (0 : E3) ρ) :=
    measurable_image_of_fderivWithin measurableSet_ball
      (fun w hw => (hd w hw).hasFDerivAt.hasFDerivWithinAt) (fun w hw w' hw' h => by
        rw [← hinv w hw, ← hinv w' hw']; exact congrArg (fun y => ψ (x, y)) h)
  rw [← integral_indicator hS]
  congr 1
  funext y
  by_cases hy : y ∈ ball x₁ ρ₁
  · have hyS : y ∈ (fun w => expMap g φ (x, w)) '' ball (0 : E3) ρ :=
      ⟨ψ (x, y), (hsub y hy).1, (hsub y hy).2⟩
    rw [indicator_of_mem hyS]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [curvedKernel_sheetWeight hκg hκ (hsub y hy).1 (hsub y hy).2]
    by_cases hxy : x = y
    · subst hxy
      simp [cutAmp, sheetKer, hψx]
    · simp only [cutAmp, hx, hy, ne_eq, hxy, not_false_eq_true, and_self, ite_true, sheetKer]
      rw [div_eq_mul_inv, mul_inv]
      ring
  · simp [hF0 y hy]

end MathlibExt.Analysis.Scattering.ChordSheetKernel3D
