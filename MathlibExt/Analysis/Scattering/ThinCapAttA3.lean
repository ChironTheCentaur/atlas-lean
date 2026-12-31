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

end MathlibExt.Analysis.Scattering.ThinCapAttA3
