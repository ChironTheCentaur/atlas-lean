/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxCutoffMul3D
public import MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D

/-!
# The background transfer (AH97b rung 2b + 2c)

Proof of `RoughJumpInclusionCalderon3D.BackgroundTransfer3D`, the one named hypothesis of the
fused rough-background + jump-inclusion theorem.

Setting: `γ_j = β_j` on `B(0, R₂)`, `β₁ = β₂` for `‖x‖ > R`, `γ_j = 1` on an open preconnected
`V ⊇ B(0,R₂) \ B̄(0,R₁)` reaching outside the closed cube, `R < R₁ < R₂ < L/2`. Take weakly
`β_j`-harmonic `v_j ∈ H¹(Q_L)` and the smooth bump `χ` (`= 1` on `B̄(0,R₁)`, support in
`B(0,R₂)`).

* **2b** (`isHarmonicOffSet_cutH1`): `w_j = χ v_j` lies in `H¹₀(Q_L)` and is `γ_j`-harmonic
  against every test vanishing on `V`: off `V` we have `∇χ = 0` and `χ γ_j = χ β_j`, so
  `∫ γ_j ∇(χ v)·∇e = ∫ β_j ∇v·∇(χ e) = 0`.
* **2c** (`integral_eq_zero_of_approx`): Runge (`rungeOuterApprox_of_outer`) approximates `w_j`
  on `Q_L \ V` by `γ_j`-harmonic lifts `u_j`; equal DtN maps give
  `∫_{Q_L \ V} (γ₁ - γ₂) ∇u₂·∇u₁ = 0`, and the limit gives the same for `w_j`.
* Finally `(γ₁ - γ₂) ∇w₂·∇w₁ = (β₁ - β₂) ∇v₂·∇v₁` a.e. on `Q_L \ V`, and `β₁ = β₂` on `V`.

With the transfer proved, the fused rough-background + jump-inclusion theorem holds with no named
hypothesis: `rough_jump_calderon_3D` (`D₁ = D₂` and `β₁ = β₂` a.e.) and
`rough_jump_calderon_3D_off` (`γ₁ = γ₂` a.e. off the inclusion).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BackgroundTransfer3D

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
open MathlibExt.Analysis.Scattering.BoxC2Dense3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D (IsCorkscrewAt)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN (boxPoint boxCoordEquiv_inner)

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Section 1: the shell cutoff -/

/-- The smooth bump at `0`, `= 1` on `B̄(0, R₁)`, supported in `B(0, R₂)`. -/
def shellBump {R₁ R₂ : ℝ} (h0 : 0 < R₁) (h : R₁ < R₂) : ContDiffBump (0 : R3) :=
  ⟨R₁, R₂, h0, h⟩

variable {R₁ R₂ : ℝ} (h0 : 0 < R₁) (h : R₁ < R₂)

theorem shellBump_eq_one {x : R3} (hx : ‖x‖ ≤ R₁) : shellBump h0 h x = 1 :=
  (shellBump h0 h).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)

theorem shellBump_eq_zero {x : R3} (hx : R₂ ≤ ‖x‖) : shellBump h0 h x = 0 :=
  (shellBump h0 h).zero_of_le_dist (by rw [dist_zero_right]; exact hx)

/-- `∇χ = 0` off the open shell `R₁ < ‖x‖ < R₂` (global max `1` inside, global min `0`
outside). -/
theorem gradVec_shellBump {x : R3} (hx : x ∉ ball 0 R₂ \ closedBall 0 R₁) :
    gradVec (shellBump h0 h) x = 0 := by
  have hfd : fderiv ℝ (shellBump h0 h) x = 0 := by
    by_cases h1 : ‖x‖ ≤ R₁
    · refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [shellBump_eq_one h0 h h1]; exact (shellBump h0 h).le_one
    · have h2 : R₂ ≤ ‖x‖ := by
        by_contra h2
        exact hx ⟨mem_ball_zero_iff.mpr (by linarith), fun hc =>
          h1 (mem_closedBall_zero_iff.mp hc)⟩
      refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [shellBump_eq_zero h0 h h2]; exact (shellBump h0 h).nonneg
  funext i
  simp [gradVec, hfd]

theorem exists_isCut_shellBump : ∃ M, IsCut (shellBump h0 h) M := by
  set f := shellBump h0 h
  have hfc : Continuous (fun x => fderiv ℝ f x) :=
    (f.contDiff (n := 1)).continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ :=
    hfc.bounded_above_of_compact_support (f.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨max 1 C, f.contDiff, le_max_of_le_left zero_le_one, fun x => ?_, fun x j => ?_⟩
  · rw [abs_of_nonneg f.nonneg]; exact f.le_one.trans (le_max_left _ _)
  · have h1 : |gradVec f x j| ≤ ‖fderiv ℝ f x‖ := by
      have := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single j 1)
      rwa [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 j, mul_one,
        Real.norm_eq_abs] at this
    exact h1.trans ((hC x).trans (le_max_right _ _))

/-- A point of a face of `∂Q_L` has norm `≥ L/2`. -/
theorem norm_boxPoint_ge {L : ℝ} (j : Fin 3) (y : Fin 2 → ℝ) {t : ℝ}
    (ht : |t| = L / 2) : L / 2 ≤ ‖boxPoint b3 j t y‖ := by
  have hin : ⟪b3 j, boxPoint b3 j t y⟫ = t := by
    rw [boxPoint, boxCoordEquiv_inner, Fin.insertNth_apply_same]
  have := abs_real_inner_le_norm (b3 j) (boxPoint b3 j t y)
  rw [hin, ht, b3.orthonormal.1 j, one_mul] at this
  exact this

theorem vanishes_shellBump {L : ℝ} (hR₂L : R₂ < L / 2) :
    VanishesBoxBdryR L (shellBump h0 h) := fun j y _ => by
  refine ⟨shellBump_eq_zero h0 h ?_, shellBump_eq_zero h0 h ?_⟩
  · exact hR₂L.le.trans (norm_boxPoint_ge j y (abs_of_pos (by linarith)))
  · refine hR₂L.le.trans (norm_boxPoint_ge j y ?_)
    rw [abs_of_neg (by linarith)]; ring

/-! ## Section 2 (rung 2b): the cut-off solution is harmonic off `V` -/

/-- **Rung 2b.** If `∇χ = 0` and `χ γ = χ β` off `V`, then for a weakly `β`-harmonic `v` the
cut-off `χ v` is `γ`-harmonic against every `e ∈ H¹₀(Q_L)` whose jet vanishes on `V`. -/
theorem isHarmonicOffSet_cutH1 {L : ℝ} (hL : 0 < L) {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M)
    {γ β : R3 → ℝ} {V : Set R3} (hgrad : ∀ x, x ∉ V → gradVec χ x = 0)
    (hχγ : ∀ x, x ∉ V → χ x * γ x = χ x * β x) {v : H1Box3 L}
    (hv : IsWeakHarmonicMeas L hL (isoMat3 β) v) :
    IsHarmonicOffSet hL (isoMat3 γ) V (cutH1 hc v) := by
  intro e he hV
  have h0 := hv (cutH1 hc e) (cutH1_mem_H10Box3 hc hL he)
  rw [h1AnisoBilin_isoMat3] at h0 ⊢
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [cutH1_ae hc v, cutH1_ae hc e, hV] with x hcv hce hVx
  unfold gradDot h1Grad
  rw [hcv, hce]
  by_cases hx : x ∈ V
  · have hz : (e : H1Ambient L) x = 0 := hVx hx
    simp [hz]
  · have hg := hgrad x hx
    have hcg := hχγ x hx
    simp only [cutVec_succ, hg, Pi.zero_apply, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination ((v : H1Ambient L) x i.succ * (e : H1Ambient L) x i.succ) * hcg

/-! ## Section 3 (rung 2c): the approximation limit -/

/-- `|⟨a,b⟩ - ⟨c,e⟩| ≤ (2/η)(‖a-c‖² + ‖b-e‖²) + η(‖c‖² + ‖e‖²)` for `0 < η ≤ 1`. -/
theorem abs_inner_sub_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c e : E) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    |⟪a, b⟫ - ⟪c, e⟫| ≤ 2 / η * (‖a - c‖ ^ 2 + ‖b - e‖ ^ 2) + η * (‖c‖ ^ 2 + ‖e‖ ^ 2) := by
  have hid : ⟪a, b⟫ - ⟪c, e⟫ = ⟪a - c, b - e⟫ + ⟪a - c, e⟫ + ⟪c, b - e⟫ := by
    simp only [inner_sub_left, inner_sub_right]; abel
  have i1 := abs_real_inner_le_norm (a - c) (b - e)
  have i2 := abs_real_inner_le_norm (a - c) e
  have i3 := abs_real_inner_le_norm c (b - e)
  set p := ‖a - c‖; set q := ‖b - e‖; set r := ‖c‖; set s := ‖e‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have habs : |⟪a, b⟫ - ⟪c, e⟫| ≤ p * q + p * s + r * q := by
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add i1 i2)) i3)
  have hkey : η * (p * q + p * s + r * q) ≤ 2 * (p ^ 2 + q ^ 2) + η ^ 2 * (r ^ 2 + s ^ 2) := by
    nlinarith [sq_nonneg (p - η * s), sq_nonneg (q - η * r), sq_nonneg (p - q),
      mul_nonneg hp hq, mul_le_mul_of_nonneg_right hη1 (mul_nonneg hp hq)]
  have : p * q + p * s + r * q ≤ 2 / η * (p ^ 2 + q ^ 2) + η * (r ^ 2 + s ^ 2) := by
    rw [div_mul_eq_mul_div, ← sub_nonneg]
    have : 2 * (p ^ 2 + q ^ 2) / η + η * (r ^ 2 + s ^ 2) - (p * q + p * s + r * q) =
        (2 * (p ^ 2 + q ^ 2) + η ^ 2 * (r ^ 2 + s ^ 2) - η * (p * q + p * s + r * q)) / η := by
      field_simp
    rw [this]; exact div_nonneg (by linarith) hη.le
  linarith

theorem integrable_inner_gradProj {L : ℝ} {μ : Measure R3} (hμ : μ ≤ μBox3 L)
    (F G : H1Ambient L) :
    Integrable (fun x => ⟪gradProjCLM (F x), gradProjCLM (G x)⟫) μ := by
  have hF := (gradProjCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F))
  have hG := (gradProjCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable G))
  refine ((((integrable_norm_gradProj_sq F).add (integrable_norm_gradProj_sq G)).mono_measure
    hμ)).mono' ((continuous_inner.comp_aestronglyMeasurable (hF.prodMk hG)).mono_measure hμ)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖gradProjCLM (F x)‖ - ‖gradProjCLM (G x)‖)]

/-- **The limit step (rung 2c).** If `∫_T d ⟨∇U, ∇W⟩ = 0` for jets `U, W` approximating `F, G`
in `L²(T; ℝ⁴)`, `T ⊆ Q_L`, and `d` is bounded, then `∫_T d ⟨∇F, ∇G⟩ = 0`. -/
theorem integral_eq_zero_of_approx {L K : ℝ} {T : Set R3} (hT : T ⊆ boxSetND b3 L)
    {d : R3 → ℝ} (hd : AEStronglyMeasurable d (volume.restrict T)) (hK : ∀ x, |d x| ≤ K)
    (F G : H1Ambient L)
    (happ : ∀ ε > 0, ∃ U W : H1Ambient L, ∫ x in T, ‖U x - F x‖ ^ 2 < ε ∧
      ∫ x in T, ‖W x - G x‖ ^ 2 < ε ∧
      ∫ x in T, d x * ⟪gradProjCLM (U x), gradProjCLM (W x)⟫ = 0) :
    ∫ x in T, d x * ⟪gradProjCLM (F x), gradProjCLM (G x)⟫ = 0 := by
  have hK0 : 0 ≤ K := (abs_nonneg (d 0)).trans (hK 0)
  have hμT : volume.restrict T ≤ μBox3 L := Measure.restrict_mono hT le_rfl
  have hint : ∀ P Q : H1Ambient L, Integrable
      (fun x => d x * ⟪gradProjCLM (P x), gradProjCLM (Q x)⟫) (volume.restrict T) :=
    fun P Q => (integrable_inner_gradProj hμT P Q).bdd_mul hd
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)
  have hsq : ∀ P : H1Ambient L, Integrable (fun x => ‖gradProjCLM (P x)‖ ^ 2)
      (volume.restrict T) := fun P => (integrable_norm_gradProj_sq P).mono_measure hμT
  -- `∫_T ‖∇P - ∇Q‖² ≤ ∫_T ‖P - Q‖²`
  have hdint : ∀ P Q : H1Ambient L, Integrable
      (fun x => ‖gradProjCLM (P x) - gradProjCLM (Q x)‖ ^ 2) (volume.restrict T) := by
    intro P Q
    refine (((integrable_norm_sub_sq P Q).mono_measure hμT)).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · exact ((gradProjCLM.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable P)).sub (gradProjCLM.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable Q))).norm.pow 2 |>.mono_measure hμT
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradProjCLM_le _) 2
  have hgle : ∀ P Q : H1Ambient L, ∫ x in T, ‖gradProjCLM (P x) - gradProjCLM (Q x)‖ ^ 2 ≤
      ∫ x in T, ‖P x - Q x‖ ^ 2 := fun P Q =>
    integral_mono (hdint P Q) ((integrable_norm_sub_sq P Q).mono_measure hμT) fun x => by
      rw [← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradProjCLM_le _) 2
  set I := ∫ x in T, d x * ⟪gradProjCLM (F x), gradProjCLM (G x)⟫
  set B := ∫ x in T, (‖gradProjCLM (F x)‖ ^ 2 + ‖gradProjCLM (G x)‖ ^ 2)
  have hB0 : 0 ≤ B := integral_nonneg fun x => by positivity
  have key : ∀ η > 0, η ≤ 1 → |I| ≤ η * (K * (4 + B)) := by
    intro η hη hη1
    obtain ⟨U, W, hU, hW, hz⟩ := happ (η ^ 2) (by positivity)
    set X := ∫ x in T, ‖gradProjCLM (U x) - gradProjCLM (F x)‖ ^ 2
    set Y := ∫ x in T, ‖gradProjCLM (W x) - gradProjCLM (G x)‖ ^ 2
    have hA : Integrable (fun x => 2 / η * (‖gradProjCLM (U x) - gradProjCLM (F x)‖ ^ 2 +
        ‖gradProjCLM (W x) - gradProjCLM (G x)‖ ^ 2)) (volume.restrict T) :=
      ((hdint U F).add (hdint W G)).const_mul _
    have hC : Integrable (fun x => η * (‖gradProjCLM (F x)‖ ^ 2 +
        ‖gradProjCLM (G x)‖ ^ 2)) (volume.restrict T) := ((hsq F).add (hsq G)).const_mul _
    have hR : Integrable (fun x => K * (2 / η *
        (‖gradProjCLM (U x) - gradProjCLM (F x)‖ ^ 2 +
          ‖gradProjCLM (W x) - gradProjCLM (G x)‖ ^ 2) +
        η * (‖gradProjCLM (F x)‖ ^ 2 + ‖gradProjCLM (G x)‖ ^ 2))) (volume.restrict T) :=
      (hA.add hC).const_mul K
    have hval : ∫ x in T, K * (2 / η *
        (‖gradProjCLM (U x) - gradProjCLM (F x)‖ ^ 2 +
          ‖gradProjCLM (W x) - gradProjCLM (G x)‖ ^ 2) +
        η * (‖gradProjCLM (F x)‖ ^ 2 + ‖gradProjCLM (G x)‖ ^ 2)) =
        K * (2 / η * (X + Y) + η * B) := by
      rw [integral_const_mul, integral_add hA hC, integral_const_mul, integral_const_mul,
        integral_add (hdint U F) (hdint W G)]
    have hdiff : I = -∫ x in T, (d x * ⟪gradProjCLM (U x), gradProjCLM (W x)⟫ -
        d x * ⟪gradProjCLM (F x), gradProjCLM (G x)⟫) := by
      rw [integral_sub (hint U W) (hint F G), hz]; ring
    have hle : |I| ≤ K * (2 / η * (X + Y) + η * B) := by
      rw [← hval, hdiff, abs_neg, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hR (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul (hK x) (abs_inner_sub_inner_le _ _ _ _ hη hη1) (abs_nonneg _) hK0
    have h1 := (hgle U F).trans hU.le
    have h2 := (hgle W G).trans hW.le
    have h3 : 2 / η * (X + Y) ≤ 4 * η := by
      have : 2 / η * (η ^ 2 + η ^ 2) = 4 * η := by field_simp; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    have h4 : K * (2 / η * (X + Y) + η * B) ≤ K * (4 * η + η * B) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    nlinarith
  refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
  have := eq_zero_of_abs_le (I := I) (M := K * (4 + B)) (by positivity) fun ε hε => by
    rcases le_or_gt ε 1 with h1 | h1
    · exact key ε hε h1
    · exact (key 1 one_pos le_rfl).trans (mul_le_mul_of_nonneg_right h1.le (by positivity))
  rw [this, abs_zero]

/-! ## Section 4: assembly -/

theorem gradProj_cutVec {χ : R3 → ℝ} {x : R3} (hg : gradVec χ x = 0) (a : E4) :
    gradProjCLM (cutVec χ x a) = χ x • gradProjCLM a := by
  ext i
  change cutVec χ x a i.succ = χ x * a i.succ
  rw [cutVec_succ, hg, Pi.zero_apply, zero_mul, add_zero]

/-- **`BackgroundTransfer3D` holds** (AH97b rung 2). -/
theorem backgroundTransfer3D : BackgroundTransfer3D := by
  intro L c_min C_max R R₁ R₂ hL hc_min γ₁ γ₂ β₁ β₂ hE₁ hE₂ V hm₁ hm₂ hb₁ hb₂ hR₁0 hRR₁ hR₁₂
    hR₂L hγβ₁ hγβ₂ hββ hVo hVc hVout hV₁ hV₂ hshell hdtn v₁ v₂ hv₁ hv₂
  obtain ⟨M, hc⟩ := exists_isCut_shellBump hR₁0 hR₁₂
  set χ := shellBump hR₁0 hR₁₂ with hχ
  have hχb : VanishesBoxBdryR L χ := vanishes_shellBump hR₁0 hR₁₂ hR₂L
  have hgrad : ∀ x, x ∉ V → gradVec χ x = 0 := fun x hx =>
    gradVec_shellBump hR₁0 hR₁₂ fun hs => hx (hshell hs)
  have hχγ : ∀ {γ β : R3 → ℝ}, (∀ x, ‖x‖ < R₂ → γ x = β x) → ∀ x, χ x * γ x = χ x * β x := by
    intro γ β hγβ x
    by_cases hx : ‖x‖ < R₂
    · rw [hγβ x hx]
    · rw [hχ, shellBump_eq_zero hR₁0 hR₁₂ (not_lt.mp hx), zero_mul, zero_mul]
  have hw₁ : IsHarmonicOffSet hL (isoMat3 γ₁) V (cutH1 hc v₁) :=
    isHarmonicOffSet_cutH1 hL hc hgrad (fun x _ => hχγ hγβ₁ x) hv₁
  have hw₂ : IsHarmonicOffSet hL (isoMat3 γ₂) V (cutH1 hc v₂) :=
    isHarmonicOffSet_cutH1 hL hc hgrad (fun x _ => hχγ hγβ₂ x) hv₂
  have htr : ∀ v : H1Box3 L, HasC2TraceH1 hL (cutH1 hc v) := fun v =>
    ⟨0, contDiff_const, by
      rw [embH1_zero, sub_zero]; exact cutH1_mem_H10Box3_of_vanishes hc hL hχb v⟩
  have hA : ∀ {γ : R3 → ℝ}, (∀ x ∈ V, γ x = 1) →
      ∀ᵐ x ∂(μBox3 L), x ∈ V → isoMat3 γ x = 1 := fun hγ =>
    Eventually.of_forall fun x hx => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, hγ x hx, one_smul]
  have hRu₁ := rungeOuterApprox_of_outer hL hc_min hE₁ hVo hVc hVout (hA hV₁)
  have hRu₂ := rungeOuterApprox_of_outer hL hc_min hE₂ hVo hVc hVout (hA hV₂)
  have hZ := habermanBoxAlessandriniZero_of_equalDtN_uncond hL hc_min hdtn
  have hbox : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  set T := boxSetND b3 L \ V with hTdef
  have hTsub : T ⊆ boxSetND b3 L := sdiff_subset
  have hTm : MeasurableSet T := hbox.diff hVo.measurableSet
  have hK : ∀ x, |γ₁ x - γ₂ x| ≤ C_max - c_min := fun x =>
    abs_sub_le_iff.mpr ⟨by linarith [(hb₁ x).2, (hb₂ x).1], by linarith [(hb₁ x).1, (hb₂ x).2]⟩
  -- the limit: `∫_T (γ₁ - γ₂) ∇w₂·∇w₁ = 0`
  have hlim : ∫ x in T, (γ₁ x - γ₂ x) *
      ⟪gradProjCLM ((cutH1 hc v₂ : H1Ambient L) x), gradProjCLM ((cutH1 hc v₁ : H1Ambient L) x)⟫ =
      0 := by
    refine integral_eq_zero_of_approx hTsub (hm₁.sub hm₂).aestronglyMeasurable hK _ _ ?_
    intro ε hε
    obtain ⟨g₂, hg₂, h₂⟩ := hRu₂ _ (htr v₂) hw₂ ε hε
    obtain ⟨g₁, hg₁, h₁⟩ := hRu₁ _ (htr v₁) hw₁ ε hε
    refine ⟨_, _, h₂, h₁, ?_⟩
    have hz := hZ _ _ (weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁
      (embH1 L hL g₁ (hg₁.of_le (by norm_num))))
      (weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂
        (embH1 L hL g₂ (hg₂.of_le (by norm_num))))
    rw [isoMat3_sub, h1AnisoBilin_isoMat3] at hz
    rw [← hz, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hbox hTsub fun x hx => ?_]
    · refine setIntegral_congr_fun hTm fun x _ => ?_
      simp only [gradDot_eq_inner, Pi.sub_apply]
    · have hxV : x ∈ V := by
        by_contra h; exact hx.2 ⟨hx.1, h⟩
      simp [hV₁ x hxV, hV₂ x hxV]
  rw [isoMat3_sub, h1AnisoBilin_isoMat3,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hbox hTsub fun x hx => ?_]
  · rw [← hlim]
    refine setIntegral_congr_ae hTm ?_
    filter_upwards [(ae_restrict_iff' hbox).mp (cutH1_ae hc v₁),
      (ae_restrict_iff' hbox).mp (cutH1_ae hc v₂)] with x h1 h2 hxT
    have hxV : x ∉ V := hxT.2
    rw [h1 hxT.1, h2 hxT.1, gradProj_cutVec (hgrad x hxV), gradProj_cutVec (hgrad x hxV),
      inner_smul_left, inner_smul_right, gradDot_eq_inner]
    by_cases hxR : ‖x‖ < R₂
    · have hxR₁ : ‖x‖ ≤ R₁ := by
        by_contra h
        exact hxV (hshell ⟨mem_ball_zero_iff.mpr hxR, fun hc' =>
          h (mem_closedBall_zero_iff.mp hc')⟩)
      rw [hχ, shellBump_eq_one hR₁0 hR₁₂ hxR₁, hγβ₁ x hxR, hγβ₂ x hxR]
      simp
    · rw [hχ, shellBump_eq_zero hR₁0 hR₁₂ (not_lt.mp hxR), hββ x (by linarith)]
      simp
  · have hxV : x ∈ V := by
      by_contra h; exact hx.2 ⟨hx.1, h⟩
    have : β₁ x = β₂ x := by
      by_cases hxR : ‖x‖ < R₂
      · rw [← hγβ₁ x hxR, ← hγβ₂ x hxR, hV₁ x hxV, hV₂ x hxV]
      · exact hββ x (by linarith)
    simp [this]

/-! ## Section 5: the fused theorem with no named hypothesis -/

section Fused

variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- **AH97b: a rough `W^{1,3}` background plus an unknown jump inclusion (3D), no named
hypotheses.** Bounded measurable `γ_j = β_j` off `D_j`, with `β_j` Haberman `W^{1,3}`
conductivities (`= 1` for `‖x‖ > R`), `γ_j` jumping across `∂D_j` (corkscrew boundary), the
inclusions away from `B(0, R₂)`: equal weak `H¹` DtN maps give `D₁ = D₂` and `β₁ = β₂` a.e. -/
theorem rough_jump_calderon_3D
    {L c_min C_max R₁ R₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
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
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    D₁ = D₂ ∧ β₁ =ᵐ[volume] β₂ :=
  rough_jump_calderon_3D_of_transfer backgroundTransfer3D hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂
    hβ₁ hβ₂ hR₁ hRR₁ hR₁₂ hR₂L hΩ hΩbox hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁
    hconn₂ hpR₁ hpR₂ hγβ₁ hγβ₂ hjump₁ hjump₂ hcork₁ hcork₂ hVout hdtn

/-- **AH97b, conductivity form.** Under the hypotheses of `rough_jump_calderon_3D`,
`γ₁ = γ₂` a.e. off the (common) inclusion. -/
theorem rough_jump_calderon_3D_off
    {L c_min C_max R₁ R₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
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
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    ∀ᵐ x ∂volume, x ∉ D₁ → γ₁ x = γ₂ x :=
  rough_jump_calderon_3D_of_transfer_off backgroundTransfer3D hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂
    hβ₁ hβ₂ hR₁ hRR₁ hR₁₂ hR₂L hΩ hΩbox hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁
    hconn₂ hpR₁ hpR₂ hγβ₁ hγβ₂ hjump₁ hjump₂ hcork₁ hcork₂ hVout hdtn

end Fused

end MathlibExt.Analysis.Scattering.BackgroundTransfer3D
