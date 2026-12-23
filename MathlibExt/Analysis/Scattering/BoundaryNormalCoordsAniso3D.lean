/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D

@[expose] public section

set_option autoImplicit false

/-!
# Boundary Normal Coordinates for 3D Anisotropic Conductivities and Weak `H¹` Gauge Invariance

In dimension `n = 3` a conductivity `A` and a Riemannian metric `g` determine each other by
`A = √(det g) • g⁻¹` (Lee–Uhlmann), equivalently `g = adj A` and `√(det g) = det A`. Boundary
normal coordinates for `g` along a face `{x₂ = -L/2}` mean `g e₂ = e₂` there, i.e.
`g₂₂ = 1, g₀₂ = g₁₂ = 0`. In terms of the conductivity this is

  `A₀₂ = A₁₂ = 0` and `A₂₂ = det A = √(det g)`,

**not** `A₂₂ = 1`. This file proves the corrected normalisation, refutes the uncorrected one with
an explicit witness, and shows that the normalisation `A₂₂ = 1, A₀₂ = A₁₂ = 0` is nevertheless
reachable, by a different (non-geodesic) global boundary-fixing diffeomorphism gauge, with the weak
`H¹(Q_L)` DtN map unchanged.

## Main results

* `sqrt_det_adjugate3`, `sqrt_det_smul_inv_adjugate3`: the 3D conductivity–metric dictionary
  `g = adj A`, `√(det g) = det A`, `A = √(det g) • g⁻¹`.
* `adjugate_col_two_iff`: `g e₂ = e₂ ↔ A e₂ = (det A) e₂` (pointwise boundary-normal condition).
* `isOrderNBdryNormalGauge_zero_iff`: the order-`0` boundary-normal gauge of
  `GaugeFreeAnisoBdryJetAndAnalyticDtN3D` is exactly `A₀₂ = A₁₂ = 0, A₂₂ = det A` on the patch.
* `bdryNormal_cond_ne_one_witness`: a constant conductivity in exact boundary-normal gauge with
  `A₂₂ = 3 ≠ 1`, so `(Ψ_* A)₂₂ = 1` does not follow from normal coordinates.
* `exists_bdryNormal_diffeo_cond_3D_H1`: geodesic boundary-normal gauge as a global `C^∞`
  boundary-fixing diffeomorphism, stated in conductivity terms, with weak `H¹` DtN invariance.
* `exists_unitNormalCond_diffeo_3D_H1`: a global `C^∞` boundary-fixing diffeomorphism with
  `(Φ_* A)₀₂ = (Φ_* A)₁₂ = 0` and `(Φ_* A)₂₂ = 1` on the patch, with weak `H¹` DtN invariance.

The face is the bottom face `{x₂ = -L/2}` patch `B(x₀, δ)` used by the existing gauge
constructions; the brief's face `{x₀ = L/2}` differs only by a relabelling of coordinates, which is
not formalised here.
-/

namespace MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D

/-! ## Section 1: The 3D conductivity–metric dictionary -/

section Dictionary

/-- `√(det g) = det A` for the metric `g = adj A` of a 3D conductivity with `det A > 0`. -/
theorem sqrt_det_adjugate3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 < A.det) :
    Real.sqrt A.adjugate.det = A.det := by
  rw [Matrix.det_adjugate, Fintype.card_fin]
  exact Real.sqrt_sq hA.le

/-- The 3D Lee–Uhlmann dictionary: `A = √(det g) • g⁻¹` with `g = adj A`. -/
theorem sqrt_det_smul_inv_adjugate3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 < A.det) :
    Real.sqrt A.adjugate.det • A.adjugate⁻¹ = A := by
  rw [sqrt_det_adjugate3 hA]
  have hinv : A.adjugate⁻¹ = A.det⁻¹ • A := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
  rw [hinv, smul_smul, mul_inv_cancel₀ hA.ne', one_smul]

/-- Pointwise boundary-normal condition, metric side `g e₂ = e₂` versus conductivity side
`A e₂ = (det A) e₂`, for `g = adj A` and `det A ≠ 0`. -/
theorem adjugate_col_two_iff {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    (A.adjugate 0 2 = 0 ∧ A.adjugate 1 2 = 0 ∧ A.adjugate 2 2 = 1) ↔
      (A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 2 2 = A.det) := by
  have hcol : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, ∀ i : Fin 3,
      (M *ᵥ Pi.single 2 1) i = M i 2 := fun M i => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hAadj : A *ᵥ (A.adjugate *ᵥ Pi.single 2 1) = A.det • Pi.single 2 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hadjA : A.adjugate *ᵥ (A *ᵥ Pi.single 2 1) = A.det • Pi.single 2 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hv : A.adjugate *ᵥ Pi.single 2 1 = (Pi.single 2 1 : Fin 3 → ℝ) := by
      ext i; rw [hcol]; fin_cases i <;> simp [h0, h1, h2]
    rw [hv] at hAadj
    have e := fun i => congrFun hAadj i
    refine ⟨?_, ?_, ?_⟩
    · simpa [hcol] using e 0
    · simpa [hcol] using e 1
    · simpa [hcol] using e 2
  · rintro ⟨h0, h1, h2⟩
    have hv : A *ᵥ Pi.single 2 1 = A.det • (Pi.single 2 1 : Fin 3 → ℝ) := by
      ext i; rw [hcol]; fin_cases i <;> simp [h0, h1, h2]
    rw [hv, Matrix.mulVec_smul] at hadjA
    have hv2 : A.adjugate *ᵥ Pi.single 2 1 = (Pi.single 2 1 : Fin 3 → ℝ) :=
      smul_right_injective _ hA hadjA
    have e := fun i => congrFun hv2 i
    refine ⟨?_, ?_, ?_⟩
    · simpa [hcol] using e 0
    · simpa [hcol] using e 1
    · simpa [hcol] using e 2

/-- One direction of `adjugate_col_two_iff` needs no invertibility. -/
theorem col_two_of_adjugate_col_two {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : A.adjugate 0 2 = 0 ∧ A.adjugate 1 2 = 0 ∧ A.adjugate 2 2 = 1) :
    A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 2 2 = A.det := by
  have hcol : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, ∀ i : Fin 3,
      (M *ᵥ Pi.single 2 1) i = M i 2 := fun M i => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hAadj : A *ᵥ (A.adjugate *ᵥ Pi.single 2 1) = A.det • Pi.single 2 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨h0, h1, h2⟩ := h
  have hv : A.adjugate *ᵥ Pi.single 2 1 = (Pi.single 2 1 : Fin 3 → ℝ) := by
    ext i; rw [hcol]; fin_cases i <;> simp [h0, h1, h2]
  rw [hv] at hAadj
  have e := fun i => congrFun hAadj i
  refine ⟨?_, ?_, ?_⟩
  · simpa [hcol] using e 0
  · simpa [hcol] using e 1
  · simpa [hcol] using e 2

/-- Explicit conductivity `diag(2, 1/2, 3)`: its metric `adj A = diag(3/2, 6, 1)` is in exact
boundary-normal form along `e₂`, yet `A₂₂ = det A = 3 ≠ 1`. -/
noncomputable def bncWitness : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 1 / 2, 0; 0, 0, 3]

theorem bncWitness_det : bncWitness.det = 3 := by
  simp [bncWitness, Matrix.det_fin_three]

theorem bncWitness_adjugate_col_two :
    bncWitness.adjugate 0 2 = 0 ∧ bncWitness.adjugate 1 2 = 0 ∧
      bncWitness.adjugate 2 2 = 1 := by
  simp [bncWitness, Matrix.adjugate_fin_three]

theorem bncWitness_cond_ne_one : bncWitness 2 2 = 3 ∧ bncWitness 2 2 ≠ 1 := by
  simp [bncWitness]

end Dictionary

/-! ## Section 2: The order-`0` boundary-normal gauge in conductivity terms -/

section BdryNormalCond

/-- The order-`0` boundary-normal gauge (`g = adj A`, `g e₂ = e₂` on the patch) is, for a
conductivity with nonvanishing determinant on the patch, exactly
`A₀₂ = A₁₂ = 0` and `A₂₂ = det A` there. -/
theorem isOrderNBdryNormalGauge_zero_iff {L δ : ℝ} {x₀ : R2} {A : AnisoMatR 3}
    (hdet : ∀ x' ∈ Metric.ball x₀ δ, (A (pt3 x' (-L / 2))).det ≠ 0) :
    IsOrderNBdryNormalGauge L x₀ δ 0 A ↔
      ∀ x' ∈ Metric.ball x₀ δ,
        A (pt3 x' (-L / 2)) 0 2 = 0 ∧ A (pt3 x' (-L / 2)) 1 2 = 0 ∧
          A (pt3 x' (-L / 2)) 2 2 = (A (pt3 x' (-L / 2))).det := by
  constructor
  · intro h x' hx'
    obtain ⟨h0, h1, h2⟩ := h x' hx' 0 le_rfl
    simp only [iterDirDerivR] at h0 h1 h2
    exact (adjugate_col_two_iff (hdet x' hx')).mp ⟨h0, h1, by linarith⟩
  · intro h x' hx' k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    obtain ⟨h0, h1, h2⟩ := (adjugate_col_two_iff (hdet x' hx')).mpr (h x' hx')
    simp only [iterDirDerivR]
    exact ⟨h0, h1, by rw [h2]; ring⟩

/-- The uncorrected normalisation fails: the constant field `bncWitness` is in exact order-`0`
boundary-normal gauge on every patch, but its `(2,2)` entry is `3`, not `1`. -/
theorem bdryNormal_cond_ne_one_witness (L δ : ℝ) (x₀ : R2) :
    IsOrderNBdryNormalGauge L x₀ δ 0 (fun _ => bncWitness) ∧
      ∀ x' ∈ Metric.ball x₀ δ, (fun _ : R3 => bncWitness) (pt3 x' (-L / 2)) 2 2 ≠ 1 := by
  refine ⟨fun x' _ k hk => ?_, fun _ _ => bncWitness_cond_ne_one.2⟩
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  obtain ⟨h0, h1, h2⟩ := bncWitness_adjugate_col_two
  simp only [iterDirDerivR]
  exact ⟨h0, h1, by rw [h2]; ring⟩

/-- Positive determinant of a uniformly elliptic `3 × 3` conductivity. -/
theorem det_pos_of_isAnisoElliptic {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) (x : R3) : 0 < (A x).det := by
  have hpd : (A x).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(hE x).1, fun v hv => ?_⟩
    have hsum : 0 < ∑ i : Fin 3, v i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
        simpa using sq_pos_of_ne_zero hi⟩
    have h := ((hE x).2 v).1
    simpa using (mul_pos hc hsum).trans_le h
  exact hpd.det_pos

end BdryNormalCond

/-! ## Section 3: Global gauge diffeomorphisms with weak `H¹` DtN invariance -/

section GlobalGauge

private lemma bnc_clmToMat_comp (L₂ L₁ : R3 →L[ℝ] R3) :
    clmToMat (L₂.comp L₁) = clmToMat L₂ * clmToMat L₁ := by
  ext i j
  simp only [clmToMat, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  have hdec : L₁ (EuclideanSpace.single j (1 : ℝ)) =
      ∑ k : Fin 3, (L₁ (EuclideanSpace.single j 1) k) • EuclideanSpace.single k (1 : ℝ) := by
    ext m
    fin_cases m <;>
      simp [Fin.sum_univ_three, EuclideanSpace.single]
  conv_lhs => rw [hdec, map_sum]
  simp only [Fin.sum_univ_three, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma bnc_clmToMat_id : clmToMat (ContinuousLinearMap.id ℝ R3) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clmToMat, EuclideanSpace.single]

private lemma bnc_inner_b3_eq (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- Patch points are fixed by every global box diffeomorphism. -/
private lemma bnc_fix_patch {L δ : ℝ} {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2)
    (hx1 : |x₀ 1| + δ < L / 2) {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ)
    {x' : R2} (hx' : x' ∈ Metric.ball x₀ δ) : Φ (pt3 x' (-L / 2)) = pt3 x' (-L / 2) := by
  have hlt : ‖x' - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
  have hmem : (fun j : Fin 2 => x' j) ∈ boxCube 2 L := by
    intro α _; fin_cases α
    · have h1 : |x' 0 - x₀ 0| < δ := by
        have := PiLp.norm_apply_le (x' - x₀) 0
        simpa [Real.norm_eq_abs] using this.trans_lt hlt
      have h2 := abs_lt.mp h1
      have h3 := le_abs_self (x₀ 0)
      have h4 := neg_abs_le (x₀ 0)
      change -L / 2 < x' 0 ∧ x' 0 ≤ L / 2
      exact ⟨by linarith, by linarith⟩
    · have h1 : |x' 1 - x₀ 1| < δ := by
        have := PiLp.norm_apply_le (x' - x₀) 1
        simpa [Real.norm_eq_abs] using this.trans_lt hlt
      have h2 := abs_lt.mp h1
      have h3 := le_abs_self (x₀ 1)
      have h4 := neg_abs_le (x₀ 1)
      change -L / 2 < x' 1 ∧ x' 1 ≤ L / 2
      exact ⟨by linarith, by linarith⟩
  have hp_bp : pt3 x' (-L / 2) = boxPoint b3 2 (-L / 2) (fun j : Fin 2 => x' j) := by
    ext i; fin_cases i
    · have h := boxPoint_inner_succAbove b3 2 (-L / 2) (fun j : Fin 2 => x' j) 0
      rw [show (2 : Fin 3).succAbove 0 = 0 from rfl, bnc_inner_b3_eq] at h
      simpa [pt3, b3] using h.symm
    · have h := boxPoint_inner_succAbove b3 2 (-L / 2) (fun j : Fin 2 => x' j) 1
      rw [show (2 : Fin 3).succAbove 1 = 1 from rfl, bnc_inner_b3_eq] at h
      simpa [pt3, b3] using h.symm
    · have h := boxPoint_inner_same b3 2 (-L / 2) (fun j : Fin 2 => x' j)
      rw [bnc_inner_b3_eq] at h
      simpa [pt3, b3] using h.symm
  rw [hp_bp]; exact (h.fix_bdry 2 _ hmem).2

/-- **Geodesic boundary-normal gauge in conductivity terms, with weak `H¹` invariance.**
For any smooth uniformly elliptic `A`, a global `C^∞` boundary-fixing diffeomorphism puts
`A' = Φ_* A` into order-`0` boundary normal coordinates of its metric `adj A'`; on the patch this
reads `A'₀₂ = A'₁₂ = 0` and `A'₂₂ = det A' = √(det (adj A'))`, and `A'` has the same weak
`H¹(Q_L)` DtN map as `A`. -/
theorem exists_bdryNormal_diffeo_cond_3D_H1 {L c C δ : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hδ : 0 < δ) {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) :
    ∃ (Φ Ψ : R3 → R3) (h : IsGlobalBoxDiffeo L Φ Ψ) (c' C' : ℝ) (hc' : 0 < c')
      (hE₁ : IsAnisoElliptic c' C' A) (hE₂ : IsAnisoElliptic c' C' (boxDiffeoPush Φ Ψ A)),
      HasEqualWeakH1AnisoDtN hL hc' (continuous_boxDiffeoPush h fun i j => (hA i j).continuous)
          (fun i j => (hA i j).continuous) hE₂ hE₁ ∧
      ∀ x' ∈ Metric.ball x₀ δ,
        boxDiffeoPush Φ Ψ A (pt3 x' (-L / 2)) 0 2 = 0 ∧
        boxDiffeoPush Φ Ψ A (pt3 x' (-L / 2)) 1 2 = 0 ∧
        boxDiffeoPush Φ Ψ A (pt3 x' (-L / 2)) 2 2 = (boxDiffeoPush Φ Ψ A (pt3 x' (-L / 2))).det ∧
        Real.sqrt (boxDiffeoPush Φ Ψ A (pt3 x' (-L / 2))).adjugate.det =
          (boxDiffeoPush Φ Ψ A (pt3 x' (-L / 2))).det := by
  obtain ⟨Φ, Ψ, h, hBNG⟩ := exists_order0_bdryNormal_diffeo_3D hL hc hδ hx0 hx1 hA hE
  obtain ⟨c', C', hc', hE₁, hE₂⟩ := exists_isAnisoElliptic_boxDiffeoPush hc h hE
  refine ⟨Φ, Ψ, h, c', C', hc', hE₁, hE₂,
    hasEqualWeakH1AnisoDtN_boxDiffeoPush hL hc' h _ hE₁ hE₂, fun x' hx' => ?_⟩
  have hpos := det_pos_of_isAnisoElliptic hc' hE₂ (pt3 x' (-L / 2))
  obtain ⟨h0, h1, h2⟩ :=
    ((isOrderNBdryNormalGauge_zero_iff fun y _ =>
      (det_pos_of_isAnisoElliptic hc' hE₂ (pt3 y (-L / 2))).ne').mp hBNG) x' hx'
  exact ⟨h0, h1, h2, sqrt_det_adjugate3 hpos⟩

/-- **Unit-normal-conductivity gauge (the normalisation `A₂₂ = 1`), with weak `H¹` invariance.**
For any smooth uniformly elliptic `A` there is a global `C^∞` boundary-fixing diffeomorphism
`(Φ, Ψ)` of `Q_L` with `(Φ_* A)₀₂ = (Φ_* A)₁₂ = 0` and `(Φ_* A)₂₂ = 1` on the patch, and `Φ_* A`
has the same weak `H¹(Q_L)` DtN map as `A`. This is the geodesic gauge followed by a vertical
warp with normal stretch `det A'`; it is not boundary normal coordinates for `adj (Φ_* A)`. -/
theorem exists_unitNormalCond_diffeo_3D_H1 {L c C δ : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hδ : 0 < δ) {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) :
    ∃ (Φ Ψ : R3 → R3) (h : IsGlobalBoxDiffeo L Φ Ψ) (c' C' : ℝ) (hc' : 0 < c')
      (hE₁ : IsAnisoElliptic c' C' A) (hE₂ : IsAnisoElliptic c' C' (boxDiffeoPush Φ Ψ A)),
      HasEqualWeakH1AnisoDtN hL hc' (continuous_boxDiffeoPush h fun i j => (hA i j).continuous)
          (fun i j => (hA i j).continuous) hE₂ hE₁ ∧
      ∀ x' ∈ Metric.ball x₀ δ,
        boxDiffeoPush Φ Ψ A (pt3 x' (-L / 2)) 0 2 = 0 ∧
        boxDiffeoPush Φ Ψ A (pt3 x' (-L / 2)) 1 2 = 0 ∧
        boxDiffeoPush Φ Ψ A (pt3 x' (-L / 2)) 2 2 = 1 := by
  obtain ⟨Φ₁, Ψ₁, h₁, hBNG⟩ := exists_order0_bdryNormal_diffeo_3D hL hc hδ hx0 hx1 hA hE
  set A₁ := boxDiffeoPush Φ₁ Ψ₁ A
  have hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j) :=
    contDiff_boxDiffeoPush h₁ hA
  obtain ⟨c₁, C₁, hc₁, _, hE₁'⟩ := exists_isAnisoElliptic_boxDiffeoPush hc h₁ hE
  have hpt : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => pt3 y (-L / 2)) := by
    unfold pt3
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.smul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.smul contDiff_const)).add
        contDiff_const
  have h22 : ∀ y : R2, 0 < A₁ (pt3 y (-L / 2)) 2 2 := fun y => by
    have h := ((hE₁' (pt3 y (-L / 2))).2 (Pi.single 2 1)).1
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at h
    linarith
  let s : R2 → ℝ := fun y => A₁ (pt3 y (-L / 2)) 2 2
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := (hA₁ 2 2).comp hpt
  obtain ⟨Φ₂, Ψ₂, h₂, hJ₂⟩ := exists_vertWarp_boxDiffeo hL hδ hx0 hx1 hs h22
  have hD := h₂.comp h₁
  obtain ⟨c', C', hc', hE₁, hE₂⟩ := exists_isAnisoElliptic_boxDiffeoPush hc hD hE
  refine ⟨Φ₂ ∘ Φ₁, Ψ₁ ∘ Ψ₂, hD, c', C', hc', hE₁, hE₂,
    hasEqualWeakH1AnisoDtN_boxDiffeoPush hL hc' hD _ hE₁ hE₂, fun x' hx' => ?_⟩
  set p := pt3 x' (-L / 2)
  have hcol := col_two_of_adjugate_col_two (by
    obtain ⟨e0, e1, e2⟩ := hBNG x' hx' 0 le_rfl
    simp only [iterDirDerivR] at e0 e1 e2
    exact ⟨e0, e1, by linarith⟩ : (A₁ p).adjugate 0 2 = 0 ∧ (A₁ p).adjugate 1 2 = 0 ∧
      (A₁ p).adjugate 2 2 = 1)
  have hΨ₂p : Ψ₂ p = p := bnc_fix_patch hx0 hx1 h₂.symm hx'
  have hK := hJ₂ x' hx'
  have hsp : 0 < s x' := h22 x'
  have hJ : clmToMat (fderiv ℝ Φ₂ (Ψ₂ p)) = !![1, 0, 0; 0, 1, 0; 0, 0, (s x')⁻¹] := by
    have hJK : clmToMat (fderiv ℝ Φ₂ (Ψ₂ p)) * clmToMat (fderiv ℝ Ψ₂ p) = 1 := by
      have hd1 : DifferentiableAt ℝ Φ₂ (Ψ₂ p) := h₂.smooth.differentiable (by simp) _
      have hd2 : DifferentiableAt ℝ Ψ₂ p := h₂.smooth_inv.differentiable (by simp) _
      rw [← bnc_clmToMat_comp, ← fderiv_comp p hd1 hd2]
      have hid : Φ₂ ∘ Ψ₂ = id := funext h₂.right_inv
      rw [hid, fderiv_id, bnc_clmToMat_id]
    have hKK : clmToMat (fderiv ℝ Ψ₂ p) * !![1, 0, 0; 0, 1, 0; 0, 0, (s x')⁻¹] = 1 := by
      rw [hK]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hsp.ne']
    calc clmToMat (fderiv ℝ Φ₂ (Ψ₂ p))
        = clmToMat (fderiv ℝ Φ₂ (Ψ₂ p)) * (clmToMat (fderiv ℝ Ψ₂ p) *
            !![1, 0, 0; 0, 1, 0; 0, 0, (s x')⁻¹]) := by rw [hKK, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hJK, Matrix.one_mul]
  rw [boxDiffeoPush_comp h₂ h₁]
  change pushforwardMatAt (clmToMat (fderiv ℝ Φ₂ (Ψ₂ p))) (A₁ (Ψ₂ p)) 0 2 = 0 ∧
    pushforwardMatAt (clmToMat (fderiv ℝ Φ₂ (Ψ₂ p))) (A₁ (Ψ₂ p)) 1 2 = 0 ∧
    pushforwardMatAt (clmToMat (fderiv ℝ Φ₂ (Ψ₂ p))) (A₁ (Ψ₂ p)) 2 2 = 1
  rw [hJ, hΨ₂p]
  have hsdef : s x' = A₁ p 2 2 := rfl
  obtain ⟨c0, c1, _⟩ := hcol
  simp only [pushforwardMatAt, Matrix.det_fin_three, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp [c0]
  · simp [c1]
  · rw [← hsdef]
    have hne : s x' ≠ 0 := hsp.ne'
    simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    rw [abs_of_pos (inv_pos.mpr hsp), inv_inv]
    field_simp

end GlobalGauge

end MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D
