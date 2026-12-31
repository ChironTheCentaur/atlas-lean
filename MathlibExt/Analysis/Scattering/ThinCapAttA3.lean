/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttKernel3D

/-!
# The weighted cap form is the two-sheet kernel form (`BR-13n`, piece `WA3`)

`wa3 : A2Statement → WRatioStatement → WA3Statement`. At each base point the weighted chord
integrals are ray integrals with a matrix factor (`ThinCapAttKernel3D`), whose two sheets become
the kernels `sheetKer` with amplitudes `expJac⁻¹ · entry(W(z, ±u)⁻¹ W(y, ±u'))`; their sum is twice
the kernel of the mean, `expJac⁻¹ · entry(wRatio)`.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttKernel3D
open MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.ThinCapAttA3

lemma abs_entry_le {N : ℕ} (A : Vec N →L[ℝ] Vec N) (i j : Fin N) : |entry A i j| ≤ ‖A‖ := by
  unfold entry
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have h2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  rw [h1, one_mul]
  simpa [h2] using A.le_opNorm (EuclideanSpace.single j (1 : ℝ))

lemma entry_half_add {N : ℕ} (A B : Vec N →L[ℝ] Vec N) (i j : Fin N) :
    entry ((1 / 2 : ℝ) • (A + B)) i j = (1 / 2) * (entry A i j + entry B i j) := by
  simp [entry, inner_add_right, inner_smul_right]
  ring

/-- Norm bounds of a `B`-unit vector, for `c₀ |v|² ≤ B v v ≤ Cg |v|²`. -/
lemma norm_bounds_of_unit {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} {c₀ Cg : ℝ} (hc₀ : 0 < c₀) (hCg : 0 < Cg)
    (hlow : ∀ v, c₀ * ‖v‖ ^ 2 ≤ B v v) (hup : ∀ v, B v v ≤ Cg * ‖v‖ ^ 2) {v : E3}
    (hv : B v v = 1) : (√Cg)⁻¹ ≤ ‖v‖ ∧ ‖v‖ ≤ (√c₀)⁻¹ := by
  have h1 := hlow v
  have h2 := hup v
  rw [hv] at h1 h2
  have hn := norm_nonneg v
  have hsC := Real.sqrt_pos.2 hCg
  have hsc := Real.sqrt_pos.2 hc₀
  constructor
  · rw [← one_div, div_le_iff₀ hsC]
    have h3 : 1 ≤ (‖v‖ * √Cg) ^ 2 := by rw [mul_pow, Real.sq_sqrt hCg.le]; linarith
    have h4 := (one_le_sq_iff_one_le_abs _).1 h3
    rwa [abs_of_nonneg (by positivity)] at h4
  · rw [← one_div, le_div_iff₀ hsc]
    have h3 : (‖v‖ * √c₀) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hc₀.le]; linarith
    have h4 := (sq_le_one_iff_abs_le_one _).1 h3
    rwa [abs_of_nonneg (by positivity)] at h4

/-- The forward launch time and vector of a nonzero `V`: `t₀ L(V̂) = V` with `t₀ = |V|_g`. -/
lemma launch_time_fwd (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z : E3) {V : E3}
    (hs : 0 < √(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V))) (hV : V ≠ 0) :
    (√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖) • unitLaunch g z (‖V‖⁻¹ • V) = V := by
  rw [unitLaunch, smul_smul, smul_smul]
  have hn : ‖V‖ ≠ 0 := norm_ne_zero_iff.2 hV
  have : √(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖ * (√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)))⁻¹ * ‖V‖⁻¹
      = 1 := by
    rw [mul_right_comm _ ‖V‖, mul_inv_cancel₀ hs.ne', one_mul, mul_inv_cancel₀ hn]
  rw [this, one_smul]

lemma launch_time_bwd (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z : E3) {V : E3}
    (hs : 0 < √(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V))) (hV : V ≠ 0) :
    (-(√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖)) • unitLaunch g z (-(‖V‖⁻¹ • V)) = V := by
  rw [unitLaunch_neg, smul_neg, neg_smul, neg_neg]
  exact launch_time_fwd g z hs hV

section Cut

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

lemma unit_smul {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} {w : E3} (hw : 0 < B w w) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    B ((σ * (√(B w w))⁻¹) • w) ((σ * (√(B w w))⁻¹) • w) = 1 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs := Real.sqrt_pos.2 hw
  simp only [map_smul, smul_apply, smul_eq_mul]
  have : (√(B w w))⁻¹ * (√(B w w))⁻¹ * B w w = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hw.le, inv_mul_cancel₀ hw.ne']
  calc σ * (√(B w w))⁻¹ * (σ * (√(B w w))⁻¹ * B w w)
      = (σ * σ) * ((√(B w w))⁻¹ * (√(B w w))⁻¹ * B w w) := by ring
    _ = 1 := by rw [hσ2, this, one_mul]

/-- **Every launch vector over the ball is in the cut**: the arrival velocity is nonzero and the
entry of the signed ratio is below `Bw² + 1`, `Bw` bounding the weight and its inverse on `g`-unit
vectors over `B̄(x₁, ρ)`. -/
lemma cut_bound (hF : IsGeodesicFamily g W C S δ T φ P) (hsymm : ∀ x u w, g x u w = g x w u)
    {N : ℕ} {Λ : MWeight N} {x₁ : E3} {ρ c₀ Cg Bw : ℝ} (hc₀ : 0 < c₀) (hCg : 0 < Cg)
    (hlow : ∀ x v, c₀ * ‖v‖ ^ 2 ≤ g x v v) (hup : ∀ y ∈ closedBall x₁ ρ, ∀ v, g y v v ≤ Cg * ‖v‖ ^ 2)
    (hBw : ∀ y ∈ closedBall x₁ ρ, ∀ v : E3, (√Cg)⁻¹ ≤ ‖v‖ → ‖v‖ ≤ (√c₀)⁻¹ →
      ‖Λ y v‖ ≤ Bw ∧ ‖(Λ y v).inverse‖ ≤ Bw)
    {z : E3} (hz : z ∈ closedBall x₁ ρ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : E3} (hw : w ≠ 0)
    (hP : (z, w) ∈ P) (hy : (φ (z, w) 1).1 ∈ closedBall x₁ ρ) (i j : Fin N) :
    (φ (z, w) 1).2 ≠ 0 ∧ |entry (sRatio g φ Λ z σ w) i j| < Bw * Bw + 1 := by
  have hgw : 0 < g z w w := by
    have h1 := hlow z w; have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
    nlinarith [mul_pos hc₀ (pow_pos h2 2)]
  have h1T : (1 : ℝ) ∈ Ioo (-T) T := ⟨by linarith [hF.one_lt], hF.one_lt⟩
  have hsp := speed_flow hF hsymm hP h1T
  simp only at hsp
  have hv0 : (φ (z, w) 1).2 ≠ 0 := by
    intro h; rw [h] at hsp; simp at hsp; linarith
  refine ⟨hv0, ?_⟩
  set n := σ * (√(g z w w))⁻¹
  have ha := unit_smul hgw hσ
  have hgy : 0 < g (φ (z, w) 1).1 (φ (z, w) 1).2 (φ (z, w) 1).2 := by rw [hsp]; exact hgw
  have hb : g (φ (z, w) 1).1 (n • (φ (z, w) 1).2) (n • (φ (z, w) 1).2) = 1 := by
    have := unit_smul hgy hσ
    rwa [hsp] at this
  have hza := norm_bounds_of_unit hc₀ hCg (hlow z) (hup z hz) ha
  have hyb := norm_bounds_of_unit hc₀ hCg (hlow _) (hup _ hy) hb
  have k1 := (hBw z hz _ hza.1 hza.2).2
  have k2 := (hBw _ hy _ hyb.1 hyb.2).1
  have hBw0 : 0 ≤ Bw := (norm_nonneg _).trans k1
  calc |entry (sRatio g φ Λ z σ w) i j| ≤ ‖sRatio g φ Λ z σ w‖ := abs_entry_le _ _ _
    _ ≤ ‖(Λ z (n • w)).inverse‖ * ‖Λ (φ (z, w) 1).1 (n • (φ (z, w) 1).2)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ Bw * Bw := mul_le_mul k1 k2 (norm_nonneg _) hBw0
    _ < Bw * Bw + 1 := by linarith

end Cut

section Chord

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **Components of the weighted ray integral** are sums of scalar ray integrals with the cut
ray factor: at every time `t ≠ 0` with `F(exp_z(t u)) ≠ 0`, the normalised weight
`W(z, u)⁻¹ W(exp_z(t u), γ'(t))` is the signed ratio at `t u`, which lies in the cut. -/
theorem component_eq_sum (hF : IsGeodesicFamily g W C S δ T φ P) {N : ℕ} {Λ : MWeight N}
    {x₁ z u : E3} {ρW ρ' τ : ℝ} (hu : g z u u = 1) (hτ : τ * ‖u‖ ≤ ρ')
    (hP : ∀ w ∈ ball (0 : E3) ρ', (z, w) ∈ P)
    (hd : ContinuousOn (fun w => expMap g φ (z, w)) (ball (0 : E3) ρ'))
    {F : E3 → Vec N} (hFm : ∀ j, Measurable fun y => F y j) {m : ℝ} (hFb : ∀ y j, |F y j| ≤ m)
    (hFimg : ∀ y, F y ≠ 0 → y ∈ closedBall x₁ ρW)
    {Gp Gm : Fin N → Fin N → Set E3}
    (hGp : ∀ i j w, w ≠ 0 → (z, w) ∈ P → (φ (z, w) 1).1 ∈ closedBall x₁ ρW → w ∈ Gp i j)
    (hGm : ∀ i j w, w ≠ 0 → (z, w) ∈ P → (φ (z, w) 1).1 ∈ closedBall x₁ ρW → w ∈ Gm i j)
    {A : Fin N → Fin N → ℝ → ℝ} {BA : ℝ}
    (hA : ∀ i j t, A i j t = if 0 < t then
      (Gp i j).indicator (fun w => entry (sRatio g φ Λ z 1 w) i j) (t • u) else
      (Gm i j).indicator (fun w => entry (sRatio g φ Λ z (-1) w) i j) (t • u))
    (hAm : ∀ i j, Measurable (A i j)) (hAb : ∀ i j t, |A i j t| ≤ BA) (i : Fin N) :
    (∫ t in Ioo (-τ) τ, (Λ z u).inverse
        (Λ (expMap g φ (z, t • u)) (chordVel φ z u t) (F (expMap g φ (z, t • u))))) i =
      ∑ j, ∫ t in Ioo (-τ) τ, A i j t * F (expMap g φ (z, t • u)) j := by
  set y : ℝ → E3 := fun t => expMap g φ (z, t • u)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hmem : ∀ t ∈ Ioo (-τ) τ, t • u ∈ ball (0 : E3) ρ' := fun t ht => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    exact (mul_lt_mul_of_pos_right (abs_lt.2 ht) (norm_pos_iff.2 hu0)).trans_le hτ
  -- the pointwise identity, entry by entry
  have hpt : ∀ t ∈ Ioo (-τ) τ, t ≠ 0 → ∀ i' j,
      entry ((Λ z u).inverse ∘L Λ (y t) (chordVel φ z u t)) i' j * F (y t) j =
        A i' j t * F (y t) j := by
    intro t ht ht0 i' j
    by_cases hFy : F (y t) = 0
    · simp [hFy]
    congr 1
    set w := t • u
    have hw0 : w ≠ 0 := smul_ne_zero ht0 hu0
    have hPw := hP w (hmem t ht)
    have hyw : (φ (z, w) 1).1 = y t := hF.flow_one hPw
    have hcb := hFimg _ hFy
    rw [← hyw] at hcb
    have hsg := sign_mul_inv_sqrt (B := g z) hu ht0
    have hvel : chordVel φ z u t = t⁻¹ • (φ (z, w) 1).2 := by simp [ThinCapAttKernel3D.chordVel, ht0]; rfl
    have hu' : t⁻¹ • w = u := by simp [w, smul_smul, inv_mul_cancel₀ ht0]
    rw [hA]
    split_ifs with htp
    · simp only [htp, ↓reduceIte] at hsg
      rw [indicator_of_mem (hGp i' j w hw0 hPw hcb)]
      simp only [sRatio]
      rw [hsg, hu', hyw, ← hvel]
    · simp only [htp, ↓reduceIte] at hsg
      rw [indicator_of_mem (hGm i' j w hw0 hPw hcb)]
      simp only [sRatio]
      rw [hsg, hu', hyw, ← hvel]
  -- measurability and bounds of the scalar terms
  have hyc : ContinuousOn y (Ioo (-τ) τ) :=
    hd.comp (by fun_prop : Continuous fun t : ℝ => t • u).continuousOn hmem
  have hint : ∀ i' j, IntegrableOn (fun t => A i' j t * F (y t) j) (Ioo (-τ) τ) := by
    intro i' j
    have hmeas : AEStronglyMeasurable (fun t => A i' j t * F (y t) j)
        (volume.restrict (Ioo (-τ) τ)) :=
      ((hAm i' j).aemeasurable.mul
        ((hFm j).comp_aemeasurable (hyc.aemeasurable measurableSet_Ioo))).aestronglyMeasurable
    refine (integrableOn_const (C := BA * m) (s := Ioo (-τ) τ) (μ := volume)
      measure_Ioo_lt_top.ne).mono' hmeas (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hAb _ _ _) (hFb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hAb i' j 0))
  set Y : ℝ → Vec N := fun t =>
    ∑ i', (∑ j, A i' j t * F (y t) j) • EuclideanSpace.single i' (1 : ℝ)
  have hYi : ∀ t i', Y t i' = ∑ j, A i' j t * F (y t) j := fun t i' => by
    simp [Y, Pi.single_apply]
  have hXY : ∀ t ∈ Ioo (-τ) τ, t ≠ 0 →
      (Λ z u).inverse (Λ (y t) (chordVel φ z u t) (F (y t))) = Y t := by
    intro t ht ht0
    ext i'
    rw [hYi, ← ContinuousLinearMap.comp_apply, apply_eq_sum_entry]
    exact Finset.sum_congr rfl fun j _ => hpt t ht ht0 i' j
  have hYint : IntegrableOn Y (Ioo (-τ) τ) :=
    integrable_finsetSum _ fun i' _ =>
      (integrable_finsetSum _ fun j _ => hint i' j).smul_const _
  have hcongr : ∫ t in Ioo (-τ) τ, (Λ z u).inverse
      (Λ (expMap g φ (z, t • u)) (chordVel φ z u t) (F (expMap g φ (z, t • u)))) =
      ∫ t in Ioo (-τ) τ, Y t := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume] with t ht0 ht
    exact hXY t ht (by simpa using ht0)
  rw [hcongr]
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hYint
  have hcomp' : (∫ t in Ioo (-τ) τ, Y t) i = ∫ t in Ioo (-τ) τ, Y t i := by
    simpa using hcomp.symm
  rw [hcomp']
  simp only [hYi]
  exact integral_finsetSum _ fun j _ => hint i j

end Chord

section Merge

variable {g : Form3D} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **The two sheets add up to twice the kernel of the mean.** For the ray factor of the two cut
sheets, the forward and the backward kernel integrals of `f` over `exp_z(B_ρ')` sum to
`∫ 2 sheetKer(expJac⁻¹ · entry(wRatio)) f`, when `f` lives where the cut is `1`. -/
theorem kernel_merge (hF : IsGeodesicFamily g univ C S δ T φ P) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w) {χ : ℝ → ℝ} (hχ : ∀ l, χ (-l) = χ l)
    (hχm : Continuous χ) (hχ0 : ∀ l, 0 ≤ χ l) (hχ1 : ∀ l, χ l ≤ 1) {x₁ : E3} {d h : ℝ}
    {ψ : E3 × E3 → E3} {z : E3} {ρ' ρW : ℝ} (hρ' : 0 < ρ')
    (hP : ∀ w ∈ ball (0 : E3) ρ', (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧
      ψ (z, expMap g φ (z, w)) = w)
    {N : ℕ} {Λ : MWeight N} (i j : Fin N) {Gp Gm : Set E3} (hGpo : IsOpen Gp) (hGmo : IsOpen Gm)
    (hcp : ContinuousOn (fun w => entry (sRatio g φ Λ z 1 w) i j) Gp)
    (hcm : ContinuousOn (fun w => entry (sRatio g φ Λ z (-1) w) i j) Gm) {BA : ℝ} (hBA : 0 ≤ BA)
    (hbp : ∀ w ∈ Gp, |entry (sRatio g φ Λ z 1 w) i j| < BA)
    (hbm : ∀ w ∈ Gm, |entry (sRatio g φ Λ z (-1) w) i j| < BA)
    (hGp : ∀ w, w ≠ 0 → (z, w) ∈ P → (φ (z, w) 1).1 ∈ closedBall x₁ ρW → w ∈ Gp)
    (hGm : ∀ w, w ≠ 0 → (z, w) ∈ P → (φ (z, w) 1).1 ∈ closedBall x₁ ρW → w ∈ Gm)
    {f : E3 → ℝ} (hfm : Measurable f) {m : ℝ} (hfb : ∀ y, |f y| ≤ m)
    (hfimg : ∀ y, f y ≠ 0 → ψ (z, y) ∈ ball (0 : E3) ρ' ∧ expMap g φ (z, ψ (z, y)) = y ∧
      y ∈ closedBall x₁ ρW) :
    (∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ',
        curvedKernel g φ (launchWeight g (fwdTWeight (metricWeight g χ x₁ d h)
          (rayFactor (unitLaunch g z) Gp Gm (fun w => entry (sRatio g φ Λ z 1 w) i j)
            (fun w => entry (sRatio g φ Λ z (-1) w) i j)))) ψ (z, y) * f y) +
      (∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ',
        curvedKernel g φ (launchWeight g (bwdTWeight (metricWeight g χ x₁ d h)
          (rayFactor (unitLaunch g z) Gp Gm (fun w => entry (sRatio g φ Λ z 1 w) i j)
            (fun w => entry (sRatio g φ Λ z (-1) w) i j)))) ψ (z, y) * f y) =
      ∫ y, 2 * sheetKer χ x₁ d h z (ψ (z, y))
        ((expJac g φ (z, ψ (z, y)))⁻¹ * entry (wRatio g φ ψ Λ (z, y)) i j) * f y := by
  set A := rayFactor (unitLaunch g z) Gp Gm (fun w => entry (sRatio g φ Λ z 1 w) i j)
    (fun w => entry (sRatio g φ Λ z (-1) w) i j)
  set Wh := metricWeight g χ x₁ d h
  have hcz : IsCoercive (g z) := hF.coercive z (mem_univ z)
  have hd : ∀ w ∈ ball (0 : E3) ρ', DifferentiableAt ℝ (fun w => expMap g φ (z, w)) w :=
    fun w hw => (hasFDerivAt_expMap_snd hF (p := (z, w)) (hP w hw).1).differentiableAt
  have hJ := fun w hw => (hP w hw).2.1
  have hinv := fun w hw => (hP w hw).2.2
  have hL : Measurable (unitLaunch g z) := by
    unfold unitLaunch
    have : Continuous fun u : E3 => g z u u := by fun_prop
    exact (this.measurable.sqrt.inv).smul measurable_id
  have hAm : Measurable fun x : E3 × ℝ => A x.1 x.2 :=
    measurable_rayFactor hL hGpo hGmo hcp hcm
  have hAb : ∀ u t, |A u t| ≤ BA := abs_rayFactor_le hBA hbp hbm
  have hWm : Measurable (Wh z) := measurable_metricWeight hχm z
  have hWb : ∀ z ω, |Wh z ω| ≤ (√c₀)⁻¹ := abs_metricWeight_le hc₀ hlow hχ0 hχ1
  have hfwm : Measurable fun x : E3 × ℝ => fwdTWeight Wh A (z, x) :=
    (hWm.comp (measurable_dirOf.comp measurable_fst)).mul hAm
  have hbwm : Measurable fun x : E3 × ℝ => bwdTWeight Wh A (z, x) :=
    (hWm.comp (measurable_dirOf.comp measurable_fst.neg)).mul
      (hAm.comp (measurable_fst.neg.prodMk measurable_snd.neg))
  have hfwb : ∀ x, |fwdTWeight Wh A x| ≤ (√c₀)⁻¹ * BA := fun x => by
    rw [fwdTWeight, abs_mul]
    exact mul_le_mul (hWb _ _) (hAb _ _) (abs_nonneg _) (by positivity)
  have hbwb : ∀ x, |bwdTWeight Wh A x| ≤ (√c₀)⁻¹ * BA := fun x => by
    rw [bwdTWeight, abs_mul]
    exact mul_le_mul (hWb _ _) (hAb _ _) (abs_nonneg _) (by positivity)
  have hIf : IntegrableOn (fun y => curvedKernel g φ (launchWeight g (fwdTWeight Wh A)) ψ (z, y) *
      f y) ((fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ') :=
    integrableOn_curvedKernel (Wk := frozenWeight g (fwdTWeight Wh A) z) hd hJ hinv
      (measurable_frozenWeight hfwm) (abs_frozenWeight_le hfwb) hfm hfb
  have hIb : IntegrableOn (fun y => curvedKernel g φ (launchWeight g (bwdTWeight Wh A)) ψ (z, y) *
      f y) ((fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ') :=
    integrableOn_curvedKernel (Wk := frozenWeight g (bwdTWeight Wh A) z) hd hJ hinv
      (measurable_frozenWeight hbwm) (abs_frozenWeight_le hbwb) hfm hfb
  rw [← integral_add hIf hIb]
  have hout : ∀ y ∉ (fun w => expMap g φ (z, w)) '' ball (0 : E3) ρ',
      2 * sheetKer χ x₁ d h z (ψ (z, y))
        ((expJac g φ (z, ψ (z, y)))⁻¹ * entry (wRatio g φ ψ Λ (z, y)) i j) * f y = 0 := by
    intro y hy
    by_cases hfy : f y = 0
    · simp [hfy]
    exfalso
    obtain ⟨h1, h2, -⟩ := hfimg y hfy
    exact hy ⟨ψ (z, y), h1, h2⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  by_cases hfy : f y = 0
  · simp [hfy]
  obtain ⟨hψb, hψe, hyc⟩ := hfimg y hfy
  rw [kernel_fwdT hc₀ hlow φ ψ A z y, kernel_bwdT hc₀ hlow hχ φ ψ A z y]
  set V := ψ (z, y)
  by_cases hV : V = 0
  · simp [hV, sheetKer_zero_left]
  have hV1 : ‖‖V‖⁻¹ • V‖ = 1 := norm_smul_inv_norm hV
  have hs : 0 < √(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) :=
    sqrt_pos_of_coercive hcz (by rw [← norm_ne_zero_iff, hV1]; exact one_ne_zero)
  have hPV := (hP V hψb).1
  have hyV : (φ (z, V) 1).1 = y := by rw [hF.flow_one hPV]; exact hψe
  have hcb : (φ (z, V) 1).1 ∈ closedBall x₁ ρW := by rw [hyV]; exact hyc
  have hAf : A (‖V‖⁻¹ • V) (√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖) =
      entry (sRatio g φ Λ z 1 V) i j := by
    simp only [A, rayFactor, mul_pos hs (norm_pos_iff.2 hV), ↓reduceIte,
      launch_time_fwd g z hs hV, indicator_of_mem (hGp V hV hPV hcb)]
  have hAb' : A (-(‖V‖⁻¹ • V)) (-(√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖)) =
      entry (sRatio g φ Λ z (-1) V) i j := by
    have hneg : ¬ (0 < -(√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖)) := by
      have := mul_pos hs (norm_pos_iff.2 hV); linarith
    simp only [A, rayFactor, hneg, ↓reduceIte, launch_time_bwd g z hs hV,
      indicator_of_mem (hGm V hV hPV hcb)]
  rw [hAf, hAb']
  have hzy : z ≠ y := by
    rintro rfl
    apply hV
    have h0 := (hP 0 (mem_ball_self hρ')).2.2
    have hz0 : (z, (0 : E3)) ∈ P := (hP 0 (mem_ball_self hρ')).1
    have he : expMap g φ (z, 0) = z := by
      rw [← hF.flow_one hz0, hF.flow_zero hz0 ⟨by linarith [hF.one_lt], hF.one_lt⟩]
    rw [he] at h0
    exact h0
  have hwr : entry (wRatio g φ ψ Λ (z, y)) i j =
      (1 / 2) * (entry (sRatio g φ Λ z 1 V) i j + entry (sRatio g φ Λ z (-1) V) i j) := by
    simp only [wRatio, hzy, ↓reduceIte]
    rw [entry_half_add]
    simp only [sRatio, one_mul, neg_one_mul, neg_smul, hyV, V]
  rw [hwr]
  simp only [sheetKer]
  ring

end Merge

section PerPoint

variable {g : Form3D} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **The weighted cap form's integrand at one base point.** When every launch the weight sees runs
on a chord of the shell that meets the support of `F` only inside `exp_z(B_ρ')`, the inner integral
is `Σᵢ Σⱼ Fᵢ(z) ∫ 2 sheetKer(expJac⁻¹ · entry(wRatio)ᵢⱼ) Fⱼ`. -/
theorem inner_wChord_eq_kernel (hF : IsGeodesicFamily g univ C S δ T φ P)
    (hsymm : ∀ x u w, g x u w = g x w u) {c₀ Cg : ℝ} (hc₀ : 0 < c₀) (hCg : 0 < Cg)
    (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w) {x₁ : E3} {ρW : ℝ}
    (hup : ∀ y ∈ closedBall x₁ ρW, ∀ v, g y v v ≤ Cg * ‖v‖ ^ 2)
    {N : ℕ} {Λ : MWeight N} (hΛ : IsBallWeight Λ x₁ ρW) {Bw : ℝ} (hBw0 : 0 ≤ Bw)
    (hBw : ∀ y ∈ closedBall x₁ ρW, ∀ v : E3, (√Cg)⁻¹ ≤ ‖v‖ → ‖v‖ ≤ (√c₀)⁻¹ →
      ‖Λ y v‖ ≤ Bw ∧ ‖(Λ y v).inverse‖ ≤ Bw)
    {χ : ℝ → ℝ} (hχ : ∀ l, χ (-l) = χ l) (hχm : Continuous χ) (hχ0 : ∀ l, 0 ≤ χ l)
    (hχ1 : ∀ l, χ l ≤ 1) {d h : ℝ}
    {ψ : E3 × E3 → E3} {z : E3} (hz : z ∈ closedBall x₁ ρW) {ρ' : ℝ} (hρ' : 0 < ρ')
    (hP : ∀ w ∈ ball (0 : E3) ρ', (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧
      ψ (z, expMap g φ (z, w)) = w)
    {r₀ R c₁ C' M K : ℝ} (hR : 0 < R) (hc₁ : 0 < c₁) (hC' : 0 < C') (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₁) * M * R < 1)
    (hg : CollarMetricBounds g (metricDeriv g) r₀ R c₁ C' M)
    (hK : DerivLipschitz (metricDeriv g) R K)
    {F : E3 → Vec N} (hFm : ∀ j, Measurable fun y => F y j) {m : ℝ} (hFb : ∀ y j, |F y j| ≤ m)
    (hFimg : ∀ y, F y ≠ 0 → ψ (z, y) ∈ ball (0 : E3) ρ' ∧ expMap g φ (z, ψ (z, y)) = y ∧
      y ∈ closedBall x₁ ρW)
    (hNR : NoReturnChords g r₀ R (metricWeight g χ x₁ d h) (fun y => ‖F y‖) z ρ') :
    inner ℝ (F z) (∫ ω : sphere (0 : E3) 1, metricWeight g χ x₁ d h z ω •
        wChordIntegral g (metricDeriv g) r₀ R Λ F z (launch g z ω)
        ∂(volume : Measure E3).toSphere) =
      ∑ i, ∑ j, F z i * ∫ y, 2 * sheetKer χ x₁ d h z (ψ (z, y))
        ((expJac g φ (z, ψ (z, y)))⁻¹ * entry (wRatio g φ ψ Λ (z, y)) i j) * F y j := by
  set B := Bw * Bw + 1
  have hB0 : 0 ≤ B := by positivity
  have hcz : IsCoercive (g z) := hF.coercive z (mem_univ z)
  have hep := fun i j => exists_open_sRatio hF hΛ hz (mem_univ z) one_ne_zero (Λ := Λ) i j B
  have hem := fun i j => exists_open_sRatio hF hΛ hz (mem_univ z)
    (neg_ne_zero.2 one_ne_zero) (Λ := Λ) i j B
  choose Gp hGpo hcp hbp hGp using hep
  choose Gm hGmo hcm hbm hGm using hem
  have hGp' : ∀ i j w, w ≠ 0 → (z, w) ∈ P → (φ (z, w) 1).1 ∈ closedBall x₁ ρW → w ∈ Gp i j :=
    fun i j w hw hPw hy => by
      obtain ⟨hv, hb⟩ := cut_bound hF hsymm hc₀ hCg hlow hup hBw hz (Or.inl rfl) hw hPw hy i j
      exact hGp i j w hw hPw hy hv hb
  have hGm' : ∀ i j w, w ≠ 0 → (z, w) ∈ P → (φ (z, w) 1).1 ∈ closedBall x₁ ρW → w ∈ Gm i j :=
    fun i j w hw hPw hy => by
      obtain ⟨hv, hb⟩ := cut_bound hF hsymm hc₀ hCg hlow hup hBw hz (Or.inr rfl) hw hPw hy i j
      exact hGm i j w hw hPw hy hv hb
  set A : Fin N → Fin N → E3 → ℝ → ℝ := fun i j => rayFactor (unitLaunch g z) (Gp i j) (Gm i j)
    (fun w => entry (sRatio g φ Λ z 1 w) i j) (fun w => entry (sRatio g φ Λ z (-1) w) i j)
  have hL : Measurable (unitLaunch g z) := by
    unfold unitLaunch
    have : Continuous fun u : E3 => g z u u := by fun_prop
    exact (this.measurable.sqrt.inv).smul measurable_id
  have hAm : ∀ i j, Measurable fun x : E3 × ℝ => A i j x.1 x.2 := fun i j =>
    measurable_rayFactor hL (hGpo i j) (hGmo i j) (hcp i j) (hcm i j)
  have hAb : ∀ i j u t, |A i j u t| ≤ B := fun i j =>
    abs_rayFactor_le hB0 (hbp i j) (hbm i j)
  have hd : ContinuousOn (fun w => expMap g φ (z, w)) (ball (0 : E3) ρ') := fun w hw =>
    (hasFDerivAt_expMap_snd hF (p := (z, w)) (hP w hw).1).differentiableAt.continuousAt
      |>.continuousWithinAt
  have hsq : ∀ ω : sphere (0 : E3) 1, 0 < √(g z ω ω) := fun ω =>
    sqrt_pos_of_coercive hcz (ω := ω) (by rintro h; simpa [h] using ω.2)
  have hLn : ∀ ω : sphere (0 : E3) 1, ‖unitLaunch g z ω‖ = (√(g z ω ω))⁻¹ := fun ω => by
    rw [unitLaunch, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp
  have hFimg' : ∀ y, F y ≠ 0 → y ∈ closedBall x₁ ρW := fun y hy => (hFimg y hy).2.2
  have key := inner_vec_eq_kernel hF hρ' hP (Wh := metricWeight g χ x₁ d h)
    (measurable_metricWeight hχm z) (abs_metricWeight_le hc₀ hlow hχ0 hχ1) hAm hAb hFm hFb
    (fun ω => wChordIntegral g (metricDeriv g) r₀ R Λ F z (launch g z ω)) (fun ω hω i => by
      obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h0', hγa, hγb, hτa, hτb, hNRω⟩ := hNR ω hω
      have hτv : √(g z ω ω) * ρ' * ‖launch g z ω‖ ≤ ρ' := by
        rw [launch_eq_unitLaunch, hLn, mul_right_comm, mul_inv_cancel₀ (hsq ω).ne', one_mul]
      simp only
      rw [wChordIntegral_eq_integral_expMap hF Λ F hR hc₁ hC' hM hK0 hconv hg hK hγ ha hb hγa hγb
        (subset_univ _) h0 h0' hρ' (fun w hw => (hP w hw).1) hτa hτb hτv
        (fun t ht ht' => norm_eq_zero.1 (hNRω t ht ht'))]
      have hωn : ‖(ω : E3)‖ = 1 := by simp
      exact component_eq_sum hF (launch_unit hc₀ (hlow z) hωn) hτv (fun w hw => (hP w hw).1) hd
        hFm hFb hFimg' hGp' hGm' (A := fun i j t => A i j ω t) (fun _ _ _ => rfl)
        (fun i j => (hAm i j).comp (measurable_const.prodMk measurable_id))
        (fun i j t => hAb i j ω t) i) (F z)
  rw [key]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact kernel_merge hF hc₀ hlow hχ hχm hχ0 hχ1 hρ' hP i j (hGpo i j) (hGmo i j) (hcp i j)
    (hcm i j) hB0 (hbp i j) (hbm i j) (hGp' i j) (hGm' i j) (hFm j) (fun y => hFb y j)
    (fun y hy => hFimg y fun h0 => hy (by simp [h0]))

end PerPoint

end MathlibExt.Analysis.Scattering.ThinCapAttA3
