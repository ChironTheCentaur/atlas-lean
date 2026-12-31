/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D

/-!
# `C²` dependence of the chord weight `DΦ₂` on the launch point (BR-12j, item 3)

For a globally Lipschitz `C³` field on a finite-dimensional space, the space derivative
`D(p, τ) = ∂_p fwdFlow p τ` is `C²` in `(p, τ)`, with uniform bounds on `∂_p D` and `∂_p² D` over
a ball of launch points and a compact time window.

The proof runs `contDiffOn_two_flow_joint` (#1540) on the augmented field
`(x, J) ↦ (X x, DX x ∘ J)`, which is `C²` when `X` is `C³`. Its two-sided flow is
`(q, J) ↦ (twoFlow q s, D(q, s) ∘ J)`, with negative times from the forward flow of `-X`.

## Assumed

`ContDiff ℝ 3 X` and global Lipschitz bounds for `X` and `-X`. For the package
`conformalChordFlowOfMetric` this means a `C⁴` metric `g₁` and a `C⁴` factor `f`.

No novelty is claimed: standard ODE theory.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal
open MathlibExt.Analysis.ODE.FlowContDiffDependence
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D

namespace MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {K K' : ℝ≥0}

/-- The variational equation for `τ ↦ ∂_q fwdFlow q τ`. -/
theorem hasDerivWithinAt_fderiv_fwdFlow [ProperSpace E] (hX : LipschitzWith K X)
    (hX1 : ContDiff ℝ 1 X) (q : E) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => fderiv ℝ (fun q => fwdFlow hX q s) q)
      ((fderiv ℝ X (fwdFlow hX q t)).comp (fderiv ℝ (fun q => fwdFlow hX q t) q)) (Icc 0 T) t := by
  obtain ⟨J, hJ0, hJ⟩ := exists_variational hX hX1 q hT
  have hEq : ∀ t ∈ Icc (0 : ℝ) T, fderiv ℝ (fun q => fwdFlow hX q t) q = J t := fun t ht =>
    (hasFDerivAt_fwdFlow hX hX1 hT hJ0 hJ t ht).fderiv
  intro t ht
  have h := (hJ t ht).congr (fun u hu => hEq u hu) (hEq t ht)
  rwa [← hEq t ht] at h

variable (hX : LipschitzWith K X) (hY : LipschitzWith K' fun p => -X p)

/-- The space derivative of the two-sided flow. -/
noncomputable def twoD (q : E) (s : ℝ) : E →L[ℝ] E :=
  if 0 ≤ s then fderiv ℝ (fun q => fwdFlow hX q s) q
  else fderiv ℝ (fun q => fwdFlow hY q (-s)) q

lemma twoD_zero (q : E) : twoD hX hY q 0 = ContinuousLinearMap.id ℝ E := by
  simp only [twoD, le_refl, ite_true, fwdFlow_zero]
  exact fderiv_fun_id

lemma twoD_of_nonneg {s : ℝ} (hs : 0 ≤ s) (q : E) :
    twoD hX hY q s = fderiv ℝ (fun q => fwdFlow hX q s) q := by
  simp [twoD, hs]

/-- `s ↦ twoD q s` solves the variational equation of `X` along `twoFlow q` at every time. -/
theorem hasDerivAt_twoD [ProperSpace E] (hX1 : ContDiff ℝ 1 X) (q : E) (s : ℝ) :
    HasDerivAt (twoD hX hY q) ((fderiv ℝ X (twoFlow hX hY q s)).comp (twoD hX hY q s)) s := by
  have hY1 : ContDiff ℝ 1 (fun p => -X p) := hX1.neg
  have hfY : ∀ y, fderiv ℝ (fun p => -X p) y = -fderiv ℝ X y := fun y =>
    fderiv_neg (f := X)
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 := (hasDerivWithinAt_fderiv_fwdFlow hY hY1 q (T := -s + 1) (by linarith) (-s)
      ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
    have h2 := h1.scomp s (hasDerivAt_neg s)
    have hev : twoD hX hY q =ᶠ[𝓝 s]
        ((fun s => fderiv ℝ (fun q => fwdFlow hY q s) q) ∘ fun t => -t) := by
      filter_upwards [eventually_lt_nhds hs] with t ht
      simp [twoD, not_le.2 ht]
    have hv1 : twoD hX hY q s = fderiv ℝ (fun q => fwdFlow hY q (-s)) q := by
      simp [twoD, not_le.2 hs]
    have hv2 : twoFlow hX hY q s = fwdFlow hY q (-s) := by simp [twoFlow, not_le.2 hs]
    rw [hv1, hv2]
    convert h2.congr_of_eventuallyEq hev using 1
    rw [hfY]; simp
  · have hR0 := (hasDerivWithinAt_fderiv_fwdFlow hX hX1 q zero_le_one 0
      ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    have hR := hR0.congr (f₁ := twoD hX hY q)
      (fun t ht => twoD_of_nonneg hX hY (show (0 : ℝ) ≤ t from ht) q)
      (twoD_of_nonneg hX hY le_rfl q)
    have hL0 : HasDerivWithinAt (fun s => fderiv ℝ (fun q => fwdFlow hY q s) q)
        ((fderiv ℝ (fun p => -X p) (fwdFlow hY q 0)).comp
          (fderiv ℝ (fun q => fwdFlow hY q 0) q)) (Ici 0) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact (hasDerivWithinAt_fderiv_fwdFlow hY hY1 q zero_le_one 0
        ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    have hL1 := hL0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      (s := Iic 0) (fun t ht => by simpa using ht)
    have hL := hL1.congr (f₁ := twoD hX hY q) (fun t ht => by
        rcases eq_or_lt_of_le (show t ≤ 0 from ht) with h | h
        · simp [h, twoD, fwdFlow_zero]
        · simp [twoD, not_le.2 h])
      (by simp [twoD, fwdFlow_zero])
    have hval : (fderiv ℝ X (twoFlow hX hY q 0)).comp (twoD hX hY q 0) = fderiv ℝ X q := by
      rw [twoFlow_zero, twoD_zero]; rfl
    have hR' : HasDerivWithinAt (twoD hX hY q) (fderiv ℝ X q) (Ici 0) 0 := by
      convert hR using 1
      rw [fwdFlow_zero, ← twoD_of_nonneg hX hY le_rfl q, twoD_zero]; rfl
    have hL' : HasDerivWithinAt (twoD hX hY q) (fderiv ℝ X q) (Iic 0) 0 := by
      convert hL using 1
      simp only [fwdFlow_zero, hfY, fderiv_fun_id]
      ext v; simp
    rw [hval]
    have := hL'.union hR'
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · have h1 := (hasDerivWithinAt_fderiv_fwdFlow hX hX1 q (T := s + 1) (by linarith) s
      ⟨hs.le, by linarith⟩).hasDerivAt (Icc_mem_nhds hs (by linarith))
    have hev : twoD hX hY q =ᶠ[𝓝 s] fun s => fderiv ℝ (fun q => fwdFlow hX q s) q := by
      filter_upwards [eventually_gt_nhds hs] with t ht
      exact twoD_of_nonneg hX hY ht.le q
    have hv2 : twoFlow hX hY q s = fwdFlow hX q s := by simp [twoFlow, hs.le]
    rw [twoD_of_nonneg hX hY hs.le, hv2]
    exact h1.congr_of_eventuallyEq hev

omit [CompleteSpace E] in
lemma lipschitz_fwdFlow_time [CompleteSpace E] {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith ⟨Real.exp (K * s), (Real.exp_pos _).le⟩ fun q => fwdFlow hX q s :=
  LipschitzWith.of_dist_le_mul fun a b => by
    change _ ≤ Real.exp (K * s) * _
    rw [mul_comm]; exact dist_fwdFlow_le hX a b hs

/-- `‖∂_q twoFlow q s‖ ≤ exp ((K + K') |s|)`. -/
theorem norm_twoD_le (q : E) (s : ℝ) : ‖twoD hX hY q s‖ ≤ Real.exp ((K + K' : ℝ) * |s|) := by
  have hK : (0 : ℝ) ≤ K := K.2
  have hK' : (0 : ℝ) ≤ K' := K'.2
  by_cases hs : 0 ≤ s
  · rw [twoD_of_nonneg hX hY hs]
    refine (norm_fderiv_le_of_lipschitz ℝ (lipschitz_fwdFlow_time hX hs)).trans ?_
    change Real.exp _ ≤ _
    rw [abs_of_nonneg hs]
    exact Real.exp_le_exp.2 (by nlinarith)
  · have hs' : 0 ≤ -s := by linarith
    simp only [twoD, hs, ite_false]
    refine (norm_fderiv_le_of_lipschitz ℝ (lipschitz_fwdFlow_time hY hs')).trans ?_
    change Real.exp _ ≤ _
    rw [abs_of_neg (not_le.1 hs)]
    exact Real.exp_le_exp.2 (by nlinarith)

theorem norm_twoFlow_le (q : E) (s : ℝ) :
    ‖twoFlow hX hY q s‖ ≤ ‖twoFlow hX hY 0 s‖ + ‖q‖ * Real.exp ((K + K' : ℝ) * |s|) := by
  have hK : (0 : ℝ) ≤ K := K.2
  have hK' : (0 : ℝ) ≤ K' := K'.2
  have hd : dist (twoFlow hX hY q s) (twoFlow hX hY 0 s) ≤
      ‖q‖ * Real.exp ((K + K' : ℝ) * |s|) := by
    by_cases hs : 0 ≤ s
    · simp only [twoFlow, hs, ite_true]
      refine (dist_fwdFlow_le hX q 0 hs).trans ?_
      rw [dist_zero_right, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)
    · have hs' : 0 ≤ -s := by linarith
      simp only [twoFlow, hs, ite_false]
      refine (dist_fwdFlow_le hY q 0 hs').trans ?_
      rw [dist_zero_right, abs_of_neg (not_le.1 hs)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)
  have := norm_le_norm_add_norm_sub' (twoFlow hX hY q s) (twoFlow hX hY 0 s)
  rw [← dist_eq_norm] at this
  linarith

/-- The augmented two-sided flow `(q, J) ↦ (twoFlow q s, ∂_q twoFlow q s ∘ J)`. -/
noncomputable def augFlow (z : E × (E →L[ℝ] E)) (s : ℝ) : E × (E →L[ℝ] E) :=
  (twoFlow hX hY z.1 s, (twoD hX hY z.1 s).comp z.2)

lemma augFlow_zero (z : E × (E →L[ℝ] E)) : augFlow hX hY z 0 = z := by
  change (twoFlow hX hY z.1 0, (twoD hX hY z.1 0).comp z.2) = z
  rw [twoFlow_zero, twoD_zero]
  rfl

theorem hasDerivAt_augFlow [ProperSpace E] (hX1 : ContDiff ℝ 1 X) (z : E × (E →L[ℝ] E))
    (s : ℝ) :
    HasDerivAt (augFlow hX hY z) (augField X (fderiv ℝ X) (augFlow hX hY z s)) s := by
  have h1 := hasDerivAt_twoFlow hX hY z.1 s
  have h2 := (hasDerivAt_twoD hX hY hX1 z.1 s).clm_comp (hasDerivAt_const s z.2)
  have h := h1.prodMk h2
  convert h using 1
  · rfl
  · change (X (twoFlow hX hY z.1 s), (fderiv ℝ X (twoFlow hX hY z.1 s)).comp
      ((twoD hX hY z.1 s).comp z.2)) = _
    rw [ContinuousLinearMap.comp_zero, add_zero, ContinuousLinearMap.comp_assoc]

/-- **Joint `C²` dependence of the augmented flow** on `(q, J, s)` over a box. -/
theorem contDiffOn_augFlow [FiniteDimensional ℝ E] (hX3 : ContDiff ℝ 3 X) (r T : ℝ) :
    ContDiffOn ℝ 2 (fun z : (E × (E →L[ℝ] E)) × ℝ => augFlow hX hY z.1 z.2)
      ((ball (0 : E) r ×ˢ ball (0 : E →L[ℝ] E) 2) ×ˢ Ioo (-T) T) := by
  have hK : (0 : ℝ) ≤ K := K.2
  have hK' : (0 : ℝ) ≤ K' := K'.2
  have hX1 : ContDiff ℝ 1 X := hX3.of_le (by norm_num)
  have hc : Continuous fun s => twoFlow hX hY 0 s :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_twoFlow hX hY 0 s).continuousAt
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (hc.norm.continuousOn)
  set e := Real.exp ((K + K' : ℝ) * T)
  set B := A + r * e + 2 * e
  have hF : ContDiff ℝ 2 (augField X (fderiv ℝ X)) := by
    unfold augField
    exact ((hX3.of_le (by norm_num)).comp contDiff_fst).prodMk
      (((hX3.fderiv_right (m := 2) (by norm_num)).comp contDiff_fst).clm_comp contDiff_snd)
  have hSC : ∀ x ∈ closedBall (0 : E × (E →L[ℝ] E)) B,
      closedBall x 1 ⊆ closedBall (0 : E × (E →L[ℝ] E)) (B + 1) := fun x hx =>
    closedBall_subset_closedBall' (by rw [mem_closedBall] at hx; linarith)
  refine contDiffOn_two_flow_joint isOpen_univ hF.contDiffOn (isCompact_closedBall _ _)
    (subset_univ _) one_pos hSC (isOpen_ball.prod isOpen_ball) (fun z _ => augFlow_zero hX hY z)
    (fun z _ s _ => hasDerivAt_augFlow hX hY hX1 z s) ?_
  rintro ⟨q, J⟩ ⟨hq, hJ⟩ s hs
  rw [mem_ball_zero_iff] at hq hJ
  have hsT : |s| ≤ T := abs_le.2 ⟨hs.1.le, hs.2.le⟩
  have hes : Real.exp ((K + K' : ℝ) * |s|) ≤ e := Real.exp_le_exp.2 (by nlinarith)
  have he : 0 < e := Real.exp_pos _
  have hAs : ‖twoFlow hX hY 0 s‖ ≤ A := by
    simpa using hA s (Ioo_subset_Icc_self hs)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hAs
  have h1 : ‖twoFlow hX hY q s‖ ≤ A + r * e := by
    have := norm_twoFlow_le hX hY q s
    have : ‖q‖ * Real.exp ((K + K' : ℝ) * |s|) ≤ r * e :=
      mul_le_mul hq.le hes (Real.exp_pos _).le ((norm_nonneg _).trans hq.le)
    linarith
  have h2 : ‖(twoD hX hY q s).comp J‖ ≤ 2 * e := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul hJ.le ((norm_twoD_le hX hY q s).trans hes) (norm_nonneg _) zero_le_two
  have hr : 0 ≤ r := (norm_nonneg _).trans hq.le
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (by simp only [augFlow]; nlinarith) (by simp only [augFlow]; nlinarith)

/-- **The flow derivative is jointly `C²`** in `(q, s)`, for a `C³` field. -/
theorem contDiff_twoD [FiniteDimensional ℝ E] (hX3 : ContDiff ℝ 3 X) :
    ContDiff ℝ 2 (fun z : E × ℝ => twoD hX hY z.1 z.2) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  set r := ‖w.1‖ + 1
  set T := |w.2| + 1
  set O : Set (E × ℝ) := ball (0 : E) r ×ˢ Ioo (-T) T
  have hO : IsOpen O := isOpen_ball.prod isOpen_Ioo
  have hw : w ∈ O := ⟨by rw [mem_ball_zero_iff]; linarith,
    by constructor <;> linarith [neg_abs_le w.2, le_abs_self w.2]⟩
  set ι : E × ℝ → (E × (E →L[ℝ] E)) × ℝ := fun v => ((v.1, ContinuousLinearMap.id ℝ E), v.2)
  have hι : ContDiff ℝ 2 ι :=
    (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have hmaps : MapsTo ι O ((ball (0 : E) r ×ˢ ball (0 : E →L[ℝ] E) 2) ×ˢ Ioo (-T) T) :=
    fun v hv => ⟨⟨hv.1, by
      rw [mem_ball_zero_iff]
      exact (ContinuousLinearMap.norm_id_le).trans_lt one_lt_two⟩, hv.2⟩
  have h := contDiff_snd.comp_contDiffOn
    ((contDiffOn_augFlow hX hY hX3 r T).comp hι.contDiffOn hmaps)
  refine (h.congr fun v _ => ?_).contDiffAt (hO.mem_nhds hw)
  simp [ι, augFlow, Function.comp_def]

end Generic

end MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
