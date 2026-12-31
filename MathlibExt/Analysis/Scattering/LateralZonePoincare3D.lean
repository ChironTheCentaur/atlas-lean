/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
public import MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D

/-!
# The lateral `v₂` bound of rung 5d (tensor rigidity, the "corner" piece)

PARTIAL, PARKED FALLBACK (2026-12-31). Only the two abstract lemmas below are proved. The lateral
bound they were meant for is now covered by another route (region minus the inner core, one-set
collar Poincaré), so the rest of this plan is not being written.

The planned use (not proved here): bound `v₂` on `region ∩ {x < η (1 + λ_t + λ_w)} ∩ {|y| > Ylo}`
by `(C / F²) ∫ ‖p‖²` on the same set plus `2 ∫_{slab} ‖v₂‖²`, with #1684's tilted directional FTC
along outward directions only, run on the same cap chart with a much larger `η₂` so that segments
may leave the true region, where test fields vanish.

* `collar_assembly_two`, `collar_poincare_two`: #1684's assembly and collar Poincaré estimate
  without `v = 0` on `S₂ \ A`; that mass moves to the right with the small factor `2 ε`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.LateralZonePoincare3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatConeFTC3D (absorb)
open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

/-! ## The two-set assembly -/

section Abstract

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **The abstract assembly, two sets.** As `ScatCollarPoincare3D.collar_assembly`, but `V` need
not vanish on `S₂ \ A`: with `ε = C_lin N (a C_w + 2 b C_acc²) ≤ 1/2`,
`∫_A ‖V‖² ≤ 2 (C_lin N (2 b) ∫_{S₂} G² + ε ∫_{S₂ \ A} ‖V‖²)`. -/
theorem collar_assembly_two {ι : Type*} [Fintype ι] {A S₂ : Set X} (hA : MeasurableSet A)
    (hS₂ : MeasurableSet S₂) (hAS : A ⊆ S₂) {Ak : ι → Set X} (hAk : ∀ k, MeasurableSet (Ak k))
    {E : Type*} [NormedAddCommGroup E] {V : X → E} {W H : ι → X → ℂ} {G : X → ℝ≥0∞}
    (hW : ∀ k, Measurable (W k)) (hV : Measurable fun p => ‖V p‖ₑ) (hG : Measurable G)
    {a b Clin Cacc : ℝ≥0∞}
    (hk : ∀ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ ≤
      a * ∫⁻ p in S₂, ‖W k p‖ₑ ^ 2 ∂μ + b * ∫⁻ p in S₂, ‖H k p‖ₑ ^ 2 ∂μ)
    (hsel : ∀ p ∈ A, ‖V p‖ₑ ^ 2 ≤ Clin * ∑ k, (Ak k).indicator (fun p => ‖W k p‖ₑ ^ 2) p)
    {Cw : ℝ≥0∞} (hWV : ∀ k, ∀ p ∈ S₂, ‖W k p‖ₑ ^ 2 ≤ Cw * ‖V p‖ₑ ^ 2)
    (hHG : ∀ k, ∀ p ∈ S₂, ‖H k p‖ₑ ^ 2 ≤ 2 * G p ^ 2 + 2 * Cacc ^ 2 * ‖V p‖ₑ ^ 2)
    (hsmall : Clin * Fintype.card ι * (a * Cw + 2 * b * Cacc ^ 2) ≤ 2⁻¹)
    (hfin : ∫⁻ p in A, ‖V p‖ₑ ^ 2 ∂μ ≠ ∞) :
    ∫⁻ p in A, ‖V p‖ₑ ^ 2 ∂μ ≤
      2 * (Clin * Fintype.card ι * (2 * b) * ∫⁻ p in S₂, G p ^ 2 ∂μ +
        Clin * Fintype.card ι * (a * Cw + 2 * b * Cacc ^ 2) * ∫⁻ p in S₂ \ A, ‖V p‖ₑ ^ 2 ∂μ) := by
  set Q := ∫⁻ p in A, ‖V p‖ₑ ^ 2 ∂μ
  set R := ∫⁻ p in S₂ \ A, ‖V p‖ₑ ^ 2 ∂μ
  set Γ := ∫⁻ p in S₂, G p ^ 2 ∂μ
  set ε := Clin * Fintype.card ι * (a * Cw + 2 * b * Cacc ^ 2)
  have hQ : ∫⁻ p in S₂, ‖V p‖ₑ ^ 2 ∂μ = Q + R := by
    rw [← lintegral_inter_add_sdiff _ S₂ hA, inter_eq_right.2 hAS]
  have hWk : ∀ k, ∫⁻ p in S₂, ‖W k p‖ₑ ^ 2 ∂μ ≤ Cw * (Q + R) := fun k => by
    rw [← hQ, ← lintegral_const_mul _ (hV.pow_const 2)]
    exact setLIntegral_mono' hS₂ fun p hp => hWV k p hp
  have hHk : ∀ k, ∫⁻ p in S₂, ‖H k p‖ₑ ^ 2 ∂μ ≤ 2 * Γ + 2 * Cacc ^ 2 * (Q + R) := fun k => by
    calc ∫⁻ p in S₂, ‖H k p‖ₑ ^ 2 ∂μ ≤ ∫⁻ p in S₂, (2 * G p ^ 2 + 2 * Cacc ^ 2 * ‖V p‖ₑ ^ 2) ∂μ :=
          setLIntegral_mono' hS₂ (hHG k)
      _ = ∫⁻ p in S₂, 2 * G p ^ 2 ∂μ + ∫⁻ p in S₂, 2 * Cacc ^ 2 * ‖V p‖ₑ ^ 2 ∂μ :=
          lintegral_add_left ((hG.pow_const 2).const_mul 2) _
      _ = 2 * Γ + 2 * Cacc ^ 2 * (Q + R) := by
          rw [lintegral_const_mul _ (hG.pow_const 2), lintegral_const_mul _ (hV.pow_const 2), hQ]
  have hsum : Q ≤ Clin * ∑ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ := by
    calc Q ≤ ∫⁻ p in A, Clin * ∑ k, (Ak k).indicator (fun p => ‖W k p‖ₑ ^ 2) p ∂μ :=
          setLIntegral_mono' hA hsel
      _ ≤ ∫⁻ p, Clin * ∑ k, (Ak k).indicator (fun p => ‖W k p‖ₑ ^ 2) p ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = Clin * ∑ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ =>
            ((hW k).eNorm.pow_const 2).indicator (hAk k)), lintegral_finsetSum _ fun k _ =>
            ((hW k).eNorm.pow_const 2).indicator (hAk k)]
          congr 1
          exact Finset.sum_congr rfl fun k _ => lintegral_indicator (hAk k) _
  have hmain : Q ≤ ε * Q + (Clin * Fintype.card ι * (2 * b) * Γ + ε * R) := by
    calc Q ≤ Clin * ∑ k, ∫⁻ p in Ak k, ‖W k p‖ₑ ^ 2 ∂μ := hsum
      _ ≤ Clin * ∑ _k : ι, (a * (Cw * (Q + R)) + b * (2 * Γ + 2 * Cacc ^ 2 * (Q + R))) := by
          gcongr with k
          exact (hk k).trans (by gcongr; exacts [hWk k, hHk k])
      _ = ε * Q + (Clin * Fintype.card ι * (2 * b) * Γ + ε * R) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact absorb hfin hsmall hmain

end Abstract

/-! ## The two-set collar Poincaré estimate -/

section Collar

variable {ch : ScatChart} {r : ℝ}

/-- **The collar Poincaré estimate, two sets.** As `ScatCollarPoincare3D.collar_poincare`, with
two changes. `v` need not vanish on `S₂ \ A`: its mass there moves to the right with the factor
`2 ε` (`ε` the smallness coefficient). And the connection bound is only needed on `S₂ ∩ U`, a set
off which `v` vanishes; there it is `Γ_B'`, which replaces `G.ΓB` everywhere. -/
theorem collar_poincare_two (G : CollarGeom ch r) {F : ℝ} (hF : 0 < F) {v : E3 → Vec3C}
    (hv : ContDiff ℝ 1 v) {U : Set E3} {ΓB : ℝ} (hΓ0 : 0 ≤ ΓB)
    (hΓ : ∀ z ∈ G.S₂ ∩ U, ∀ k i j, |ch.Γs z k i j| ≤ ΓB) (hvU : ∀ z ∈ G.S₂, z ∉ U → v z = 0)
    (hfin : ∫⁻ p in G.A, ‖v p‖ₑ ^ 2 ∂ch.measureF r ≠ ∞)
    (hsmall : G.Clin * Fintype.card G.ι *
      ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
        2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * ΓB) ^ 2) ≤ 2⁻¹) :
    ∫⁻ p in G.A, ‖v p‖ₑ ^ 2 ∂ch.measureF r ≤
      2 * (G.Clin * Fintype.card G.ι * (2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2))) *
        ∫⁻ p in G.S₂, (9 * ‖ch.dsF F v p‖ₑ) ^ 2 ∂ch.measureF r +
        G.Clin * Fintype.card G.ι *
          ((G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) * 9 +
            2 * (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) * ENNReal.ofReal (27 * ΓB) ^ 2) *
          ∫⁻ p in G.S₂ \ G.A, ‖v p‖ₑ ^ 2 ∂ch.measureF r) := by
  set μ := ch.measureF r
  have : SFinite μ := by simp only [μ, ScatChart.measureF]; infer_instance
  have hκ : 0 < F * G.cone := mul_pos hF G.cone_pos
  have hL := G.L_pos
  have hvc := hv.continuous
  have hdsFm := measurable_dsF ch G.measurable_x F hvc
  have hsrcm : ∀ k, Measurable (src ch F v (G.dir k)) := fun k =>
    ((continuous_contr (G.dir k)).measurable.comp hdsFm).add
      (continuous_accTerm hvc (G.dir k)).measurable
  have hcm : ∀ k, Measurable (comp v (G.dir k)) := fun k => (continuous_comp hvc _).measurable
  -- the pointwise cone bound along each segment
  have hpt : ∀ k, ∀ p ∈ G.Ak k, ‖comp v (G.dir k) p‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L))) *
        ‖comp v (G.dir k) (G.T k G.L p)‖ₑ ^ 2 + ENNReal.ofReal (2 / (F * G.cone)) *
        ∫⁻ s in Ioc (0 : ℝ) G.L, ENNReal.ofReal (Real.exp (-((F * G.cone) * s))) *
          ‖src ch F v (G.dir k) (G.T k s p)‖ₑ ^ 2 := by
    intro k p hp
    set d := G.dir k
    have hcT : ContinuousOn (fun s => G.T k s p) (Icc 0 G.L) := fun s hs =>
      (G.flow k p hp s hs).continuousAt.continuousWithinAt
    have hmaps : MapsTo (fun s => G.T k s p) (Icc 0 G.L) ch.region := fun s hs =>
      G.inRegion k p hp s hs
    have hgc : ContinuousOn (fun σ => gammaX ch d (G.T k σ p)) (Icc 0 G.L) :=
      (continuousOn_gammaX ch d).comp hcT hmaps
    set b : ℝ → ℂ := fun s => ((F * gammaX ch d (G.T k (projIcc 0 G.L hL.le s) p) : ℝ) : ℂ)
    have hb : Continuous b := by
      have : Continuous fun s => gammaX ch d (G.T k (projIcc 0 G.L hL.le s) p) :=
        hgc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun s => (projIcc 0 G.L hL.le s).2
      exact Complex.continuous_ofReal.comp (continuous_const.mul this)
    have hpr : ∀ s ∈ Icc (0 : ℝ) G.L, ((projIcc 0 G.L hL.le s : Icc 0 G.L) : ℝ) = s :=
      fun s hs => by rw [projIcc_of_mem _ hs]
    have hbκ : ∀ s ∈ Icc (0 : ℝ) G.L, F * G.cone ≤ (b s).re := fun s hs => by
      simp only [b, Complex.ofReal_re, hpr s hs]
      exact mul_le_mul_of_nonneg_left (G.cone_le k p hp s hs) hF.le
    have hw : ContinuousOn (fun s => comp v d (G.T k s p)) (Icc 0 G.L) :=
      (continuous_comp hvc d).comp_continuousOn hcT
    have hh : ContinuousOn (fun s => src ch F v d (G.T k s p)) (Icc 0 G.L) := by
      have : ContinuousOn (src ch F v d) ch.region :=
        ((continuous_contr d).comp_continuousOn (continuousOn_dsF ch F hv)).add
          (continuous_accTerm hvc d).continuousOn
      exact this.comp hcT hmaps
    have hd : ∀ s ∈ Ioo (0 : ℝ) G.L, HasDerivAt (fun s => comp v d (G.T k s p))
        (src ch F v d (G.T k s p) + b s * comp v d (G.T k s p)) s := fun s hs => by
      have hs' := Ioo_subset_Icc_self hs
      have hder := hasDerivAt_comp_along ch F (G.flow k p hp s hs') (G.inRegion k p hp s hs')
        ((hv.differentiable one_ne_zero) _)
      convert hder using 1
      simp only [src, b, hpr s hs']
      ring
    have := pointwise_enorm_of_ode hκ hL.le hb hbκ hw hh hd
    simpa only [G.T_zero] using this
  -- the `L²` bound for each direction
  have hk : ∀ k, ∫⁻ p in G.Ak k, ‖comp v (G.dir k) p‖ₑ ^ 2 ∂μ ≤
      (G.J * ENNReal.ofReal (2 * Real.exp (-(2 * (F * G.cone) * G.L)))) *
        ∫⁻ p in G.S₂, ‖comp v (G.dir k) p‖ₑ ^ 2 ∂μ +
      (G.J * ENNReal.ofReal (2 / (F * G.cone) ^ 2)) *
        ∫⁻ p in G.S₂, ‖src ch F v (G.dir k) p‖ₑ ^ 2 ∂μ := fun k =>
    cone_l2_two (G.measurableSet_Ak k) (G.measurable_T k) (hcm k) (hsrcm k) hκ hL.le (G.push k)
      (hpt k)
  refine collar_assembly_two (μ := μ) G.measurableSet_A G.measurableSet_S₂ G.A_subset
    G.measurableSet_Ak (V := v) (W := fun k => comp v (G.dir k))
    (H := fun k => src ch F v (G.dir k)) (G := fun p => 9 * ‖ch.dsF F v p‖ₑ) hcm
    hvc.measurable.eNorm (measurable_const.mul hdsFm.eNorm) hk ?_ (Cw := 9) ?_
    (Cacc := ENNReal.ofReal (27 * ΓB)) ?_ hsmall hfin
  · intro p hp
    refine (G.select p hp (v p)).trans_eq ?_
    congr 1
  · intro k p _
    have h3 := norm_comp_le v (G.dir_le k) p
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (comp v (G.dir k) p)])
  · intro k p hp
    have hc := norm_contr_le (ch.dsF F v p) (G.dir_le k)
    have ha : ‖accTerm ch v (G.dir k) p‖ ≤ 27 * ΓB * ‖v p‖ := by
      by_cases hpU : p ∈ U
      · exact norm_accTerm_le ch v (G.dir_le k) (hΓ p ⟨hp, hpU⟩)
      · have h0 : v p = 0 := hvU p hp hpU
        have : accTerm ch v (G.dir k) p = 0 := by simp [accTerm, h0]
        rw [this, norm_zero]; positivity
    have hH : ‖src ch F v (G.dir k) p‖ ≤ 9 * ‖ch.dsF F v p‖ + 27 * ΓB * ‖v p‖ :=
      (norm_add_le _ _).trans (add_le_add hc ha)
    have h0 : 0 ≤ 27 * ΓB := by linarith
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
    exact sq_bound_aux (norm_nonneg _) (norm_nonneg _) h0 (norm_nonneg _) hH

end Collar

end MathlibExt.Analysis.Scattering.LateralZonePoincare3D
