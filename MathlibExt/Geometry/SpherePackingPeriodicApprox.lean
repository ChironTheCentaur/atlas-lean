/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PeriodicPackingDensity

/-!
# Periodic approximation, the D₄ lower bound, and the unconditional Cohn–Elkies bound in ℝ⁴

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics 157
(2003), 689--714, arXiv:math/0110009, Appendix A; D. de Laat, F. M. de Oliveira Filho and
F. Vallentin, *Upper bounds for packings of spheres of several radii*, Forum of Mathematics,
Sigma 2 (2014), arXiv:1206.2608, Table 1.

## Main results

* `periodicLowerDensityGe`: lower density bound `N · vol(B_ρ) / covol(Λ) ≤ upperDensity P` for
  a periodic packing with `N` distinct lattice cosets.
* `lowerBound_dLOV2014_proved`: the `D₄` checkerboard lattice packing gives
  `π² / 16 ≤ spherePackingDensity4`.
* `periodicApproximation_proved`: every packing density in `ℝ⁴` is approximated arbitrarily
  closely by periodic packings (`∀ ε > 0, ∃ P, P.IsPeriodic ∧ Δ₄ ≤ upperDensity P + ε`).
* `spherePackingDensity4_le_of_cohnElkies`: unconditional Cohn–Elkies upper bound on
  `spherePackingDensity4` from any admissible radial Schwartz test function `f` at radius `r > 0`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Metric Topology
open scoped Pointwise
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Analysis.Fourier.CohnElkiesLP
open MathlibExt.Geometry.PeriodicPackingDensity

noncomputable section

namespace MathlibExt.Geometry.SpherePackingPeriodicApprox

/-! ### Scaling invariance of packing density -/

/-- Rescale a packing `P` by a positive factor `s > 0`. -/
def scalePacking (P : Packing) {s : ℝ} (hs : 0 < s) : Packing where
  radius := s * P.radius
  radius_pos := mul_pos hs P.radius_pos
  centers := (s • ·) '' P.centers
  interior_disjoint := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne
    have hne' : c₁ ≠ c₂ := fun h => hne (by rw [h])
    have hd : Disjoint (ball c₁ P.radius) (ball c₂ P.radius) := P.interior_disjoint hc₁ hc₂ hne'
    change Disjoint (ball (s • c₁) (s * P.radius)) (ball (s • c₂) (s * P.radius))
    rw [Set.disjoint_left] at hd ⊢
    intro x hx₁ hx₂
    rw [mem_ball, dist_eq_norm] at hx₁ hx₂
    have h1 : s⁻¹ • x ∈ ball c₁ P.radius := by
      rw [mem_ball, dist_eq_norm]
      have : s⁻¹ • x - c₁ = s⁻¹ • (x - s • c₁) := by
        rw [smul_sub, inv_smul_smul₀ hs.ne']
      rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      calc s⁻¹ * ‖x - s • c₁‖ < s⁻¹ * (s * P.radius) :=
            mul_lt_mul_of_pos_left hx₁ (inv_pos.2 hs)
        _ = P.radius := by field_simp
    have h2 : s⁻¹ • x ∈ ball c₂ P.radius := by
      rw [mem_ball, dist_eq_norm]
      have : s⁻¹ • x - c₂ = s⁻¹ • (x - s • c₂) := by
        rw [smul_sub, inv_smul_smul₀ hs.ne']
      rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      calc s⁻¹ * ‖x - s • c₂‖ < s⁻¹ * (s * P.radius) :=
            mul_lt_mul_of_pos_left hx₂ (inv_pos.2 hs)
        _ = P.radius := by field_simp
    exact hd h1 h2

theorem packingRegion_scalePacking (P : Packing) {s : ℝ} (hs : 0 < s) :
    packingRegion (scalePacking P hs) = (s • ·) '' packingRegion P := by
  ext y
  simp only [packingRegion, packedBall, scalePacking, Set.mem_iUnion, Set.mem_image,
    mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hy⟩
    refine ⟨s⁻¹ • y, ⟨c, hc, ?_⟩, smul_inv_smul₀ hs.ne' y⟩
    have : s⁻¹ • y - c = s⁻¹ • (y - s • c) := by rw [smul_sub, inv_smul_smul₀ hs.ne']
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    calc s⁻¹ * ‖y - s • c‖ ≤ s⁻¹ * (s * P.radius) :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hs.le)
      _ = P.radius := by field_simp
  · rintro ⟨x, ⟨c, hc, hx⟩, rfl⟩
    refine ⟨s • c, ⟨c, hc, rfl⟩, ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hx hs.le

theorem finiteRadiusDensity_scalePacking (P : Packing) {s : ℝ} (hs : 0 < s)
    (p : Space) (R : PositiveRadius) :
    finiteRadiusDensity (scalePacking P hs) (s • p) ⟨s * R, mul_pos hs R.2⟩ =
      finiteRadiusDensity P p R := by
  have hball : ball (s • p) (s * (R : ℝ)) = (s • ·) '' ball p (R : ℝ) := by
    ext y
    simp only [mem_ball, Set.mem_image, dist_eq_norm]
    constructor
    · intro hy
      refine ⟨s⁻¹ • y, ?_, smul_inv_smul₀ hs.ne' y⟩
      have : s⁻¹ • y - p = s⁻¹ • (y - s • p) := by rw [smul_sub, inv_smul_smul₀ hs.ne']
      rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      calc s⁻¹ * ‖y - s • p‖ < s⁻¹ * (s * (R : ℝ)) :=
            mul_lt_mul_of_pos_left hy (inv_pos.2 hs)
        _ = (R : ℝ) := by field_simp
    · rintro ⟨x, hx, rfl⟩
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_lt_mul_of_pos_left hx hs
  have hinter : packingRegion (scalePacking P hs) ∩ ball (s • p) (s * (R : ℝ)) =
      (s • ·) '' (packingRegion P ∩ ball p (R : ℝ)) := by
    rw [packingRegion_scalePacking, hball]
    exact (Set.image_inter (smul_right_injective Space hs.ne')).symm
  have hsmul : ∀ A : Set Space, volume ((s • ·) '' A) = ENNReal.ofReal (s ^ 4) * volume A := by
    intro A
    have h := Measure.addHaar_smul volume s A
    rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hs 4)] at h
    exact h
  rw [finiteRadiusDensity, finiteRadiusDensity, hinter, hball, hsmul, hsmul]
  have hs0 : ENNReal.ofReal (s ^ 4) ≠ 0 := by simp [pow_pos hs 4]
  have hst : ENNReal.ofReal (s ^ 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact ENNReal.mul_div_mul_left _ _ hs0 hst

theorem centeredRadiusDensity_scalePacking (P : Packing) {s : ℝ} (hs : 0 < s)
    (R : PositiveRadius) :
    centeredRadiusDensity (scalePacking P hs) ⟨s * R, mul_pos hs R.2⟩ =
      centeredRadiusDensity P R := by
  unfold centeredRadiusDensity
  apply le_antisymm
  · refine iSup_le fun q => ?_
    have h := finiteRadiusDensity_scalePacking P hs (s⁻¹ • q) R
    rw [smul_inv_smul₀ hs.ne'] at h
    rw [h]
    exact le_iSup (fun p => finiteRadiusDensity P p R) (s⁻¹ • q)
  · refine iSup_le fun p => ?_
    rw [← finiteRadiusDensity_scalePacking P hs p R]
    exact le_iSup (fun q => finiteRadiusDensity (scalePacking P hs) q ⟨s * R, mul_pos hs R.2⟩)
      (s • p)

theorem upperDensity_scalePacking (P : Packing) {s : ℝ} (hs : 0 < s) :
    upperDensity (scalePacking P hs) = upperDensity P := by
  let f1 : PositiveRadius → PositiveRadius := fun R => ⟨s * R, mul_pos hs R.2⟩
  let f2 : PositiveRadius → PositiveRadius := fun R => ⟨s⁻¹ * R, mul_pos (inv_pos.2 hs) R.2⟩
  have hf1 : Tendsto f1 atTop atTop := tendsto_atTop_atTop.2 fun b =>
    ⟨f2 b, fun R hR => Subtype.coe_le_coe.1 (by
      change (b : ℝ) ≤ s * (R : ℝ)
      have h' : s⁻¹ * (b : ℝ) ≤ (R : ℝ) := Subtype.coe_le_coe.2 hR
      calc (b : ℝ) = s * (s⁻¹ * (b : ℝ)) := by field_simp
        _ ≤ s * (R : ℝ) := mul_le_mul_of_nonneg_left h' hs.le)⟩
  have hf2 : Tendsto f2 atTop atTop := tendsto_atTop_atTop.2 fun b =>
    ⟨f1 b, fun R hR => Subtype.coe_le_coe.1 (by
      change (b : ℝ) ≤ s⁻¹ * (R : ℝ)
      have h' : s * (b : ℝ) ≤ (R : ℝ) := Subtype.coe_le_coe.2 hR
      calc (b : ℝ) = s⁻¹ * (s * (b : ℝ)) := by field_simp
        _ ≤ s⁻¹ * (R : ℝ) := mul_le_mul_of_nonneg_left h' (inv_nonneg.2 hs.le))⟩
  have hcomp1 : centeredRadiusDensity P = centeredRadiusDensity (scalePacking P hs) ∘ f1 :=
    funext fun R => (centeredRadiusDensity_scalePacking P hs R).symm
  have hcomp2 : centeredRadiusDensity (scalePacking P hs) = centeredRadiusDensity P ∘ f2 := by
    funext R
    have h := centeredRadiusDensity_scalePacking P hs (f2 R)
    have hR : (⟨s * (f2 R : ℝ), mul_pos hs (f2 R).2⟩ : PositiveRadius) = R :=
      Subtype.ext (by dsimp [f2]; field_simp)
    rw [hR] at h
    exact h
  apply le_antisymm
  · rw [upperDensity, upperDensity, hcomp2]
    exact hf2.limsup_comp_le_limsup
  · rw [upperDensity, upperDensity, hcomp1]
    exact hf1.limsup_comp_le_limsup

theorem isPeriodic_scalePacking {P : Packing} (hP : P.IsPeriodic) {s : ℝ} (hs : 0 < s) :
    (scalePacking P hs).IsPeriodic := by
  classical
  obtain ⟨b, offsets, hcent⟩ := hP
  refine ⟨b.unitsSMul (fun _ => Units.mk0 s hs.ne'), offsets.image (s • ·), ?_⟩
  have hspan : (Submodule.span ℤ (Set.range (b.unitsSMul (fun _ => Units.mk0 s hs.ne'))) :
      Set Space) = (s • ·) '' (Submodule.span ℤ (Set.range b) : Set Space) := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_image]
    constructor
    · intro hy
      refine ⟨s⁻¹ • y, ?_, smul_inv_smul₀ hs.ne' y⟩
      have hsub : Submodule.span ℤ (Set.range (b.unitsSMul (fun _ => Units.mk0 s hs.ne'))) ≤
          (Submodule.span ℤ (Set.range b)).comap
            ((LinearMap.lsmul ℝ Space s⁻¹).restrictScalars ℤ) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
          LinearMap.lsmul_apply, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
          inv_smul_smul₀ hs.ne']
        exact Submodule.subset_span ⟨i, rfl⟩
      exact hsub hy
    · rintro ⟨w, hw, rfl⟩
      have hsub : Submodule.span ℤ (Set.range b) ≤
          (Submodule.span ℤ (Set.range (b.unitsSMul (fun _ => Units.mk0 s hs.ne')))).comap
            ((LinearMap.lsmul ℝ Space s).restrictScalars ℤ) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
          LinearMap.lsmul_apply]
        have hi : s • b i = (b.unitsSMul (fun _ => Units.mk0 s hs.ne')) i := by
          simp [Module.Basis.unitsSMul_apply, Units.smul_def]
        rw [hi]
        exact Submodule.subset_span ⟨i, rfl⟩
      exact hsub hw
  ext y
  simp only [scalePacking, hcent, hspan, Set.mem_image, Set.mem_iUnion, Finset.mem_image,
    exists_prop]
  constructor
  · rintro ⟨_, ⟨c, hc, w, hw, rfl⟩, rfl⟩
    exact ⟨s • c, ⟨c, hc, rfl⟩, s • w, ⟨w, hw, rfl⟩, (smul_add s c w).symm⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨c + w, ⟨c, hc, w, hw, rfl⟩, smul_add s c w⟩

/-! ### General lower density bound for periodic packings -/

/-- **Lower density of a periodic packing.** If `P` has centers `⋃_{c ∈ F} (c + Λ)` with
`Λ = span ℤ {bᵢ}` and distinct `(c, w)` giving distinct centers, then
`#F · vol(B_ρ) / covol(Λ) ≤ upperDensity P`. -/
theorem periodicLowerDensityGe (P : Packing) (b : Module.Basis (Fin 4) ℝ Space)
    (offsets : Finset Space)
    (hcent : P.centers = ⋃ c ∈ offsets,
      (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space))
    (hinj : ∀ c₁ ∈ offsets, ∀ c₂ ∈ offsets,
      ∀ w₁ ∈ (Submodule.span ℤ (Set.range b) : Set Space),
      ∀ w₂ ∈ (Submodule.span ℤ (Set.range b) : Set Space),
      c₁ + w₁ = c₂ + w₂ → c₁ = c₂ ∧ w₁ = w₂) :
    ENNReal.ofReal ((offsets.card : ℝ) * (volume (ball (0 : Space) P.radius)).toReal /
      latticeDet (basisEquiv b)) ≤ upperDensity P := by
  classical
  set L := Submodule.span ℤ (Set.range b)
  by_cases hoff : offsets.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hoff
    simp [hoff]
  obtain ⟨D₀, hD₀⟩ := (ZSpan.fundamentalDomain_isBounded b).subset_closedBall (0 : Space)
  set D := max D₀ 0
  have hD : ZSpan.fundamentalDomain b ⊆ closedBall (0 : Space) D :=
    hD₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hD0 : 0 ≤ D := le_max_right _ _
  set M : ℝ := max (offsets.sup' hoff (fun c => ‖c‖)) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ c ∈ offsets, ‖c‖ ≤ M := fun c hc =>
    (Finset.le_sup' (f := fun x : Space => ‖x‖) hc).trans (le_max_left _ _)
  set A : ℝ := M + P.radius + D + 1
  have hA0 : 0 < A := by linarith [P.radius_pos]
  set cv : ℝ := latticeDet (basisEquiv b)
  have hcv : 0 < cv := latticeDet_pos (basisEquiv b)
  set V : ℝ := (volume (ball (0 : Space) P.radius)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set K : ℝ := (offsets.card : ℝ) * V / cv
  have hball : ∀ {r : ℝ}, 0 ≤ r →
      volume (ball (0 : Space) r) =
        ENNReal.ofReal (r ^ 4 * (volume (ball (0 : Space) 1)).toReal) := by
    intro r hr
    rw [Measure.addHaar_ball volume (0 : Space) hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg hr 4), ENNReal.ofReal_toReal measure_ball_ne_top]
  have hfd_ge : ∀ R : PositiveRadius, A < (R : ℝ) →
      ENNReal.ofReal (K * (1 - A / (R : ℝ)) ^ 4) ≤ centeredRadiusDensity P R := by
    intro R hRA
    have hR0 : 0 < (R : ℝ) := R.2
    set S : ℝ := (R : ℝ) - A
    have hS0 : 0 < S := sub_pos.2 hRA
    have hfin : (ball (0 : Space) ((R : ℝ) - M - P.radius) ∩ (L : Set Space)).Finite :=
      ZSpan.setFinite_inter b isBounded_ball
    set s : Finset L := (hfin.preimage Subtype.val_injective.injOn).toFinset
    have hmem : ∀ g : L, g ∈ s ↔ ‖(g : Space)‖ < (R : ℝ) - M - P.radius := by
      intro g
      simp [s, dist_zero_right]
    have hcov : ball (0 : Space) S ⊆ ⋃ g ∈ s, (g : Space) +ᵥ ZSpan.fundamentalDomain b := by
      intro y hy
      rw [mem_ball, dist_zero_right] at hy
      set g : L := ZSpan.floor b y
      have hfr : ZSpan.fract b y ∈ ZSpan.fundamentalDomain b :=
        ZSpan.fract_mem_fundamentalDomain b y
      have hsum : (g : Space) + ZSpan.fract b y = y := by
        rw [ZSpan.fract_apply]
        exact add_sub_cancel (g : Space) y
      have hfr_norm : ‖ZSpan.fract b y‖ ≤ D := by simpa using hD hfr
      have hgn : ‖(g : Space)‖ < (R : ℝ) - M - P.radius := by
        have h1 : (g : Space) = y - ZSpan.fract b y := eq_sub_of_add_eq hsum
        rw [h1]
        calc ‖y - ZSpan.fract b y‖ ≤ ‖y‖ + ‖ZSpan.fract b y‖ := norm_sub_le _ _
          _ < S + D := by linarith
          _ = (R : ℝ) - M - P.radius - 1 := by simp only [S, A]; ring
          _ < (R : ℝ) - M - P.radius := by linarith
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨g, (hmem g).2 hgn, ZSpan.fract b y, hfr, hsum⟩
    have hcard : volume (ball (0 : Space) S) ≤
        (s.card : ENNReal) * ENNReal.ofReal cv := by
      calc volume (ball (0 : Space) S)
          ≤ volume (⋃ g ∈ s, (g : Space) +ᵥ ZSpan.fundamentalDomain b) := measure_mono hcov
        _ ≤ ∑ g ∈ s, volume ((g : Space) +ᵥ ZSpan.fundamentalDomain b) :=
            measure_biUnion_finset_le _ _
        _ = (s.card : ENNReal) * ENNReal.ofReal cv := by
            simp only [measure_vadd, volume_fundamentalDomain, Finset.sum_const, nsmul_eq_mul, cv]
    set pairs : Finset (Space × L) := offsets ×ˢ s
    have hdisj : (pairs : Set (Space × L)).PairwiseDisjoint
        (fun p => ball (p.1 + (p.2 : Space)) P.radius) := by
      rintro ⟨c₁, g₁⟩ hp₁ ⟨c₂, g₂⟩ hp₂ hne
      simp only [Finset.mem_coe, Finset.mem_product, pairs] at hp₁ hp₂
      have hc1 : c₁ + (g₁ : Space) ∈ P.centers := by
        rw [hcent]; exact Set.mem_biUnion hp₁.1 ⟨g₁, g₁.2, rfl⟩
      have hc2 : c₂ + (g₂ : Space) ∈ P.centers := by
        rw [hcent]; exact Set.mem_biUnion hp₂.1 ⟨g₂, g₂.2, rfl⟩
      have hne' : c₁ + (g₁ : Space) ≠ c₂ + (g₂ : Space) := by
        intro heq
        have ⟨h1, h2⟩ := hinj c₁ hp₁.1 c₂ hp₂.1 g₁ g₁.2 g₂ g₂.2 heq
        exact hne (Prod.ext h1 (Subtype.ext h2))
      exact P.interior_disjoint hc1 hc2 hne'
    have hsub : (⋃ p ∈ pairs, ball (p.1 + (p.2 : Space)) P.radius) ⊆
        packingRegion P ∩ ball (0 : Space) (R : ℝ) := by
      refine Set.iUnion₂_subset fun ⟨c, g⟩ hp => ?_
      simp only [Finset.mem_product, pairs] at hp
      intro x hx
      refine ⟨?_, ?_⟩
      · refine Set.mem_biUnion ?_ (ball_subset_closedBall hx)
        rw [hcent]; exact Set.mem_biUnion hp.1 ⟨g, g.2, rfl⟩
      · rw [mem_ball, dist_eq_norm] at hx
        rw [mem_ball, dist_zero_right]
        have hx' : x = (x - (c + (g : Space))) + c + (g : Space) := by abel
        have htri1 : ‖x‖ ≤ ‖(x - (c + (g : Space))) + c‖ + ‖(g : Space)‖ := by
          conv_lhs => rw [hx']
          exact norm_add_le _ _
        have htri2 : ‖(x - (c + (g : Space))) + c‖ ≤ ‖x - (c + (g : Space))‖ + ‖c‖ :=
          norm_add_le _ _
        linarith [hM c hp.1, (hmem g).1 hp.2]
    have hpack : (offsets.card : ENNReal) * (s.card : ENNReal) *
        volume (ball (0 : Space) P.radius) ≤
        volume (packingRegion P ∩ ball (0 : Space) (R : ℝ)) := by
      calc (offsets.card : ENNReal) * (s.card : ENNReal) * volume (ball (0 : Space) P.radius)
          = (pairs.card : ENNReal) * volume (ball (0 : Space) P.radius) := by
              rw [Finset.card_product, Nat.cast_mul]
        _ = ∑ p ∈ pairs, volume (ball (p.1 + (p.2 : Space)) P.radius) := by
              simp only [Measure.addHaar_ball_center volume _ P.radius,
                Finset.sum_const, nsmul_eq_mul]
        _ = volume (⋃ p ∈ pairs, ball (p.1 + (p.2 : Space)) P.radius) :=
              (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
        _ ≤ volume (packingRegion P ∩ ball (0 : Space) (R : ℝ)) := measure_mono hsub
    have hmul : (offsets.card : ENNReal) * volume (ball (0 : Space) S) *
        volume (ball (0 : Space) P.radius) ≤
        volume (packingRegion P ∩ ball (0 : Space) (R : ℝ)) * ENNReal.ofReal cv := by
      calc (offsets.card : ENNReal) * volume (ball (0 : Space) S) *
            volume (ball (0 : Space) P.radius)
          ≤ (offsets.card : ENNReal) * ((s.card : ENNReal) * ENNReal.ofReal cv) *
              volume (ball (0 : Space) P.radius) := by gcongr
        _ = ((offsets.card : ENNReal) * (s.card : ENNReal) *
              volume (ball (0 : Space) P.radius)) * ENNReal.ofReal cv := by ring
        _ ≤ volume (packingRegion P ∩ ball (0 : Space) (R : ℝ)) * ENNReal.ofReal cv := by gcongr
    refine le_trans ?_ (le_iSup (fun p => finiteRadiusDensity P p R) (0 : Space))
    rw [finiteRadiusDensity, ENNReal.le_div_iff_mul_le (Or.inl (observationVolume_ne_zero 0 R))
      (Or.inl (observationVolume_ne_top 0 R))]
    have hcv_ne0 : ENNReal.ofReal cv ≠ 0 := by simp [hcv]
    have hcv_net : ENNReal.ofReal cv ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_left hcv_ne0 hcv_net]
    refine le_trans ?_ hmul
    rw [hball hS0.le, hball hR0.le, ← ENNReal.ofReal_toReal (measure_ball_ne_top (x := (0 : Space))
      (r := P.radius))]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hSfac : (1 - A / (R : ℝ)) ^ 4 * (R : ℝ) ^ 4 = S ^ 4 := by
      rw [← mul_pow]; congr 1; simp only [S]; field_simp
    calc K * (1 - A / (R : ℝ)) ^ 4 * ((R : ℝ) ^ 4 * (volume (ball (0 : Space) 1)).toReal) * cv
        = (cv * K) * ((1 - A / (R : ℝ)) ^ 4 * (R : ℝ) ^ 4) *
            (volume (ball (0 : Space) 1)).toReal := by ring
      _ = ((offsets.card : ℝ) * V) * S ^ 4 * (volume (ball (0 : Space) 1)).toReal := by
            rw [hSfac]; simp only [K]; field_simp
      _ = (offsets.card : ℝ) * (S ^ 4 * (volume (ball (0 : Space) 1)).toReal) *
            (volume (ball (0 : Space) P.radius)).toReal := by simp only [V]; ring
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  have hcoe : Tendsto (fun R : PositiveRadius => (R : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun x => ⟨⟨max x 1, by positivity⟩, fun R hR =>
      (le_max_left x 1).trans (Subtype.coe_le_coe.2 hR)⟩
  have ht : Tendsto (fun R : PositiveRadius => ENNReal.ofReal (K * (1 - A / (R : ℝ)) ^ 4))
      atTop (nhds (ENNReal.ofReal K)) := by
    have h := (((tendsto_const_nhds (x := A)).div_atTop hcoe).const_sub 1).pow 4 |>.const_mul K
    simpa using ENNReal.tendsto_ofReal h
  have hev : ∀ᶠ R : PositiveRadius in atTop,
      ENNReal.ofReal (K * (1 - A / (R : ℝ)) ^ 4) ≤ centeredRadiusDensity P R := by
    filter_upwards [hcoe.eventually (eventually_gt_atTop A)] with R hR
    exact hfd_ge R hR
  calc ENNReal.ofReal K
      = limsup (fun R : PositiveRadius => ENNReal.ofReal (K * (1 - A / (R : ℝ)) ^ 4)) atTop :=
        ht.limsup_eq.symm
    _ ≤ limsup (centeredRadiusDensity P) atTop := limsup_le_limsup hev
    _ = upperDensity P := rfl

/-! ### The D₄ checkerboard lattice lower bound (`π² / 16 ≤ spherePackingDensity4`) -/

/-- The `D₄` lattice matrix (rows = coordinates, columns = basis vectors). -/
def d4Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0; 1, -1, 1, 0; 0, 0, -1, 1; 0, 0, 0, -1]

theorem det_d4Matrix : d4Matrix.det = -2 := by
  rw [Matrix.det_succ_row_zero]
  simp [d4Matrix, Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove]
  norm_num

/-- The `D₄` basis of `ℝ⁴`. -/
def d4Basis : Module.Basis (Fin 4) ℝ Space :=
  (Pi.basisFun ℝ (Fin 4)).map
    (((Matrix.toLin' d4Matrix).equivOfDetNeZero
        (by rw [LinearMap.det_toLin', det_d4Matrix]; norm_num)).trans
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toLinearEquiv)

theorem d4Basis_apply (i j : Fin 4) : d4Basis j i = d4Matrix i j := by
  simp only [d4Basis, Module.Basis.map_apply, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv]
  change ((Matrix.toLin' d4Matrix).equivOfDetNeZero _ (Pi.basisFun ℝ (Fin 4) j)) i = d4Matrix i j
  simp [LinearMap.equivOfDetNeZero, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single]

theorem latticeDet_d4Basis : latticeDet (basisEquiv d4Basis) = 2 := by
  rw [latticeDet]
  have hdet : LinearMap.det (basisEquiv d4Basis).toLinearEquiv.toLinearMap = d4Matrix.det := by
    have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (basisEquiv d4Basis).toLinearEquiv.toLinearMap = d4Matrix := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have h1 : (basisEquiv d4Basis).toLinearEquiv.toLinearMap
          ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j) = d4Basis j := by
        change ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv d4Basis (Equiv.refl _))
          ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j) = d4Basis j
        exact Module.Basis.equiv_apply _ _ _ _
      rw [h1]
      have hrepr : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr (d4Basis j)) i =
          d4Basis j i := by simp
      rw [hrepr, d4Basis_apply]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hmat]
  rw [hdet, det_d4Matrix]
  norm_num

theorem d4Lattice_norm_sq_ge_two {w : Space} (hw : w ∈ Submodule.span ℤ (Set.range d4Basis))
    (hne : w ≠ 0) : (2 : ℝ) ≤ ‖w‖ ^ 2 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨n, rfl⟩ := hw
  have hcoord : ∀ i : Fin 4, (∑ j : Fin 4, n j • d4Basis j) i =
      ∑ j : Fin 4, d4Matrix i j * (n j : ℝ) := by
    intro i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ (n j) (d4Basis j), PiLp.smul_apply, smul_eq_mul,
      d4Basis_apply, mul_comm]
  have h0 : (∑ j : Fin 4, n j • d4Basis j) 0 = ((n 0 + n 1 : ℤ) : ℝ) := by
    rw [hcoord 0, Fin.sum_univ_four]; simp [d4Matrix]
  have h1 : (∑ j : Fin 4, n j • d4Basis j) 1 = ((n 0 - n 1 + n 2 : ℤ) : ℝ) := by
    rw [hcoord 1, Fin.sum_univ_four]; simp [d4Matrix]; ring
  have h2 : (∑ j : Fin 4, n j • d4Basis j) 2 = ((-n 2 + n 3 : ℤ) : ℝ) := by
    rw [hcoord 2, Fin.sum_univ_four]; simp [d4Matrix]
  have h3 : (∑ j : Fin 4, n j • d4Basis j) 3 = ((-n 3 : ℤ) : ℝ) := by
    rw [hcoord 3, Fin.sum_univ_four]; simp [d4Matrix]
  set a0 : ℤ := n 0 + n 1
  set a1 : ℤ := n 0 - n 1 + n 2
  set a2 : ℤ := -n 2 + n 3
  set a3 : ℤ := -n 3
  have hnorm : ‖∑ j : Fin 4, n j • d4Basis j‖ ^ 2 =
      ((a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, h0, h1, h2, h3]
    simp only [Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  have hne_int : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ≠ 0 := by
    intro hz
    have h0' : a0 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
    have h1' : a1 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
    have h2' : a2 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
    have h3' : a3 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
    apply hne
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3, h0', h1', h2', h3']
  have hpos : 0 < a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
    have hnn : 0 ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by positivity
    omega
  have heven : Even (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
    have hsum : a0 + a1 + a2 + a3 = 2 * n 0 := by simp only [a0, a1, a2, a3]; ring
    have hpar : ∀ x : ℤ, Even (x ^ 2 - x) := fun x => by
      rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k ^ 2 - k, by ring⟩
      · exact ⟨2 * k ^ 2 + k, by ring⟩
    have hdiff : (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (a0 + a1 + a2 + a3) =
        (a0 ^ 2 - a0) + (a1 ^ 2 - a1) + (a2 ^ 2 - a2) + (a3 ^ 2 - a3) := by ring
    have he1 : Even ((a0 ^ 2 - a0) + (a1 ^ 2 - a1) + (a2 ^ 2 - a2) + (a3 ^ 2 - a3)) :=
      (((hpar a0).add (hpar a1)).add (hpar a2)).add (hpar a3)
    obtain ⟨k1, hk1⟩ := he1
    exact ⟨k1 + n 0, by omega⟩
  obtain ⟨k, hk⟩ := heven
  have hge2 : (2 : ℤ) ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by omega
  rw [hnorm]
  exact_mod_cast hge2

/-- The `D₄` sphere packing of radius `√2 / 2` in `ℝ⁴`. -/
def d4Packing : Packing where
  radius := Real.sqrt 2 / 2
  radius_pos := by positivity
  centers := (Submodule.span ℤ (Set.range d4Basis) : Set Space)
  interior_disjoint := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (ball c₁ (Real.sqrt 2 / 2)) (ball c₂ (Real.sqrt 2 / 2))
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_ball, dist_eq_norm] at hx₁ hx₂
    have hsub : c₁ - c₂ ∈ Submodule.span ℤ (Set.range d4Basis) :=
      Submodule.sub_mem _ hc₁ hc₂
    have hge := d4Lattice_norm_sq_ge_two hsub (sub_ne_zero.2 hne)
    have htri : ‖c₁ - c₂‖ < Real.sqrt 2 := by
      have : c₁ - c₂ = (x - c₂) - (x - c₁) := by abel
      calc ‖c₁ - c₂‖ ≤ ‖x - c₂‖ + ‖x - c₁‖ := by rw [this]; exact norm_sub_le _ _
        _ < Real.sqrt 2 / 2 + Real.sqrt 2 / 2 := add_lt_add hx₂ hx₁
        _ = Real.sqrt 2 := by ring
    have hsq : ‖c₁ - c₂‖ ^ 2 < 2 := by
      calc ‖c₁ - c₂‖ ^ 2 < (Real.sqrt 2) ^ 2 :=
            pow_lt_pow_left₀ htri (norm_nonneg _) two_ne_zero
        _ = 2 := Real.sq_sqrt (by norm_num)
    linarith

/-- **Lower bound for sphere packing in dimension four (`D₄` lattice):**
`π² / 16 ≤ spherePackingDensity4`. -/
theorem lowerBound_dLOV2014_proved :
    ENNReal.ofReal (Real.pi ^ 2 / 16) ≤ spherePackingDensity4 := by
  have hcent : d4Packing.centers =
      ⋃ c ∈ ({(0 : Space)} : Finset Space),
        (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range d4Basis) : Set Space) := by
    ext x; simp [d4Packing]
  have hlow := periodicLowerDensityGe d4Packing d4Basis {0} hcent (by
    intro c₁ hc₁ c₂ hc₂ w₁ _ w₂ _ heq
    simp only [Finset.mem_singleton] at hc₁ hc₂
    subst hc₁; subst hc₂
    simpa using heq)
  have hvol : (volume (ball (0 : Space) d4Packing.radius)).toReal = Real.pi ^ 2 / 8 := by
    rw [Measure.addHaar_ball volume (0 : Space) d4Packing.radius_pos.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      show volume (ball (0 : Space) 1) = ENNReal.ofReal (Real.pi ^ 2 / 2) from unitBallVolume4_eq,
      ENNReal.toReal_ofReal (by positivity)]
    have h4 : d4Packing.radius ^ 4 = 1 / 4 := by
      change (Real.sqrt 2 / 2) ^ 4 = 1 / 4
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2 / 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
        _ = 2 ^ 2 / 16 := by rw [hsq]
        _ = 1 / 4 := by norm_num
    rw [h4]
    ring
  rw [Finset.card_singleton, Nat.cast_one, one_mul, hvol, latticeDet_d4Basis] at hlow
  have h16 : (Real.pi ^ 2 / 8) / 2 = Real.pi ^ 2 / 16 := by ring
  rw [h16] at hlow
  exact hlow.trans (le_iSup upperDensity d4Packing)

/-! ### Periodic approximation in ℝ⁴ (Cohn–Elkies Appendix A) -/

/-- Half-open hypercube `[-L, L)^4` in `ℝ⁴`. -/
def hypercube (L : ℝ) : Set Space :=
  (WithLp.ofLp (p := 2) (V := Fin 4 → ℝ)) ⁻¹' Set.pi Set.univ (fun _ => Set.Ico (-L) L)

theorem measurableSet_hypercube (L : ℝ) : MeasurableSet (hypercube L) := by
  unfold hypercube
  exact (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).measurable

theorem volume_hypercube {L : ℝ} (hL : 0 ≤ L) :
    volume (hypercube L) = ENNReal.ofReal ((2 * L) ^ 4) := by
  rw [hypercube, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet]
  simp only [volume_pi_pi, Real.volume_Ico, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← two_mul, ENNReal.ofReal_pow (by positivity)]

theorem hypercube_subset_ball {L : ℝ} (hL : 0 < L) :
    hypercube L ⊆ ball (0 : Space) (2 * L + 1) := by
  intro x hx
  rw [mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 4 * L ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have hcoord : ∀ i : Fin 4, ‖x i‖ ^ 2 ≤ L ^ 2 := fun i => by
      have hi := hx i (Set.mem_univ i)
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [hi.1, hi.2]
    linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  have hle : ‖x‖ ≤ 2 * L := by
    nlinarith [norm_nonneg x]
  linarith

/-- Fubini averaging lemma: for any measurable set `U ⊆ ball p R` and `L > 0`, some translate
`x₀ + hypercube L` captures at least `(2L)^4 · vol(U) / vol(ball p (R + 2L + 1))` of `U`. -/
theorem exists_translate_hypercube_inter_ge {U : Set Space} (hUm : MeasurableSet U)
    {p : Space} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (hU : U ⊆ ball p R) :
    ∃ x₀ : Space,
      volume U * ENNReal.ofReal ((2 * L) ^ 4) ≤
        volume (U ∩ (x₀ +ᵥ hypercube L)) * volume (ball p (R + (2 * L + 1))) := by
  have hUfin : volume U ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono hU)
  set W : Set Space := ball p (R + (2 * L + 1))
  have hWpos : 0 < volume W := Metric.measure_ball_pos volume p (by linarith)
  have hWfin : volume W ≠ ⊤ := measure_ball_ne_top
  have hmeas_ind : Measurable (fun q : Space × Space =>
      (U ×ˢ hypercube L).indicator (fun _ => (1 : ENNReal)) (q.2, q.2 - q.1)) :=
    Measurable.indicator measurable_const
      ((hUm.prod (measurableSet_hypercube L)).preimage
        (measurable_snd.prodMk (measurable_snd.sub measurable_fst)))
  have hlhs : ∀ x : Space, volume (U ∩ (x +ᵥ hypercube L)) =
      ∫⁻ y : Space,
        (U ×ˢ hypercube L).indicator (fun _ => (1 : ENNReal)) (y, y - x) := by
    intro x
    have heq : (fun y : Space =>
        (U ×ˢ hypercube L).indicator (fun _ => (1 : ENNReal)) (y, y - x)) =
        (U ∩ (x +ᵥ hypercube L)).indicator (fun _ => (1 : ENNReal)) := by
      ext y
      by_cases h : y ∈ U ∩ (x +ᵥ hypercube L)
      · have hyU : y ∈ U := h.1
        have hyC : y - x ∈ hypercube L := by
          rcases h.2 with ⟨z, hz, rfl⟩
          simpa using hz
        simp [h, Set.mem_prod, hyU, hyC]
      · have hnot : ¬ (y ∈ U ∧ y - x ∈ hypercube L) := by
          rintro ⟨hyU, hyC⟩
          exact h ⟨hyU, y - x, hyC, add_sub_cancel x y⟩
        simp [h, Set.mem_prod, hnot]
    rw [heq, lintegral_indicator (hUm.inter ((measurableSet_hypercube L).const_vadd x))]
    simp
  have hfub : ∫⁻ x : Space, volume (U ∩ (x +ᵥ hypercube L)) =
      volume U * ENNReal.ofReal ((2 * L) ^ 4) := by
    simp_rw [hlhs]
    rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
    have hrhs : ∀ y : Space,
        ∫⁻ x : Space, (U ×ˢ hypercube L).indicator (fun _ => (1 : ENNReal)) (y, y - x) =
          U.indicator (fun _ => ENNReal.ofReal ((2 * L) ^ 4)) y := by
      intro y
      by_cases hy : y ∈ U
      · simp only [Set.indicator_of_mem hy]
        have heq : (fun x : Space =>
            (U ×ˢ hypercube L).indicator (fun _ => (1 : ENNReal)) (y, y - x)) =
            fun x => (hypercube L).indicator (fun _ => (1 : ENNReal)) (y - x) := by
          ext x; by_cases hx : y - x ∈ hypercube L <;> simp [Set.mem_prod, hy, hx]
        rw [heq, lintegral_sub_left_eq_self
          (fun u => (hypercube L).indicator (fun _ => (1 : ENNReal)) u) y,
          lintegral_indicator (measurableSet_hypercube L)]
        simp [volume_hypercube hL.le]
      · simp only [Set.indicator_of_notMem hy]
        have heq : (fun x : Space =>
            (U ×ˢ hypercube L).indicator (fun _ => (1 : ENNReal)) (y, y - x)) =
            fun _ => (0 : ENNReal) := by
          ext x; simp [Set.mem_prod, hy]
        rw [heq, lintegral_zero]
    simp_rw [hrhs, lintegral_indicator hUm]
    simp [mul_comm]
  have hsupp : ∀ x : Space, x ∉ W → volume (U ∩ (x +ᵥ hypercube L)) = 0 := by
    intro x hxW
    have hempty : U ∩ (x +ᵥ hypercube L) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hyU, z, hz, rfl⟩
      apply hxW
      have hyB : dist (x + z) p < R := by simpa using hU hyU
      have hzB : ‖z‖ < 2 * L + 1 := by
        simpa [mem_ball, dist_zero_right] using hypercube_subset_ball hL hz
      rw [dist_eq_norm] at hyB
      rw [mem_ball, dist_eq_norm]
      have : x - p = (x + z - p) - z := by abel
      calc ‖x - p‖ ≤ ‖x + z - p‖ + ‖z‖ := by rw [this]; exact norm_sub_le _ _
        _ < R + (2 * L + 1) := add_lt_add hyB hzB
    rw [hempty, measure_empty]
  have hfubW : ∫⁻ x in W, volume (U ∩ (x +ᵥ hypercube L)) =
      volume U * ENNReal.ofReal ((2 * L) ^ 4) := by
    rw [← hfub, ← lintegral_indicator measurableSet_ball]
    congr 1 with x
    change W.indicator (fun x => volume (U ∩ (x +ᵥ hypercube L))) x =
      volume (U ∩ (x +ᵥ hypercube L))
    by_cases hx : x ∈ W
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, hsupp x hx]
  by_contra hall
  push Not at hall
  set c : ENNReal := volume U * ENNReal.ofReal ((2 * L) ^ 4) / volume W
  have hc_top : c ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top hUfin ENNReal.ofReal_ne_top) hWpos.ne'
  have hlt : ∀ x, volume (U ∩ (x +ᵥ hypercube L)) < c := fun x => by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hWpos.ne') (Or.inl hWfin)]
    exact hall x
  have hμne : (volume.restrict W) ≠ 0 := by
    intro h0
    have := congrArg (fun m : Measure Space => m Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at this
    exact hWpos.ne' this
  have hfi : ∫⁻ x in W, volume (U ∩ (x +ᵥ hypercube L)) ≠ ⊤ := by
    rw [hfubW]
    exact ENNReal.mul_ne_top hUfin ENNReal.ofReal_ne_top
  have hint_lt : ∫⁻ x in W, volume (U ∩ (x +ᵥ hypercube L)) < ∫⁻ _ in W, c :=
    lintegral_strict_mono hμne aemeasurable_const hfi (Filter.Eventually.of_forall hlt)
  rw [setLIntegral_const, hfubW, ENNReal.div_mul_cancel hWpos.ne' hWfin] at hint_lt
  exact lt_irrefl _ hint_lt

/-- **Periodic approximation in dimension four (Cohn–Elkies Appendix A):**
for every `ε > 0`, there is a periodic packing `P` in `ℝ⁴` with
`spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal ε`. -/
theorem periodicApproximation_proved :
    ∀ ε : ℝ, 0 < ε → ∃ P : Packing,
      P.IsPeriodic ∧ spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal ε := by
  classical
  intro ε hε
  have hΔle : spherePackingDensity4 ≤ 1 := upperBound_trivial_proved
  have hΔfin : spherePackingDensity4 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hΔle
  set Δ : ℝ := spherePackingDensity4.toReal
  have hΔ0 : 0 ≤ Δ := ENNReal.toReal_nonneg
  have hΔ1 : Δ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hΔle
    simpa using this
  have hΔeq : spherePackingDensity4 = ENNReal.ofReal Δ := (ENNReal.ofReal_toReal hΔfin).symm
  by_cases hsmall : Δ ≤ ε
  · refine ⟨d4Packing, ⟨d4Basis, {0}, by ext x; simp [d4Packing]⟩, ?_⟩
    rw [hΔeq]
    exact (ENNReal.ofReal_le_ofReal hsmall).trans le_add_self
  push Not at hsmall
  have hε1 : ε < 1 := lt_of_lt_of_le hsmall hΔ1
  have hQex : ∃ Q : Packing, ENNReal.ofReal (Δ - ε / 4) < upperDensity Q := by
    by_contra hno
    push Not at hno
    have hle : spherePackingDensity4 ≤ ENNReal.ofReal (Δ - ε / 4) := iSup_le hno
    rw [hΔeq, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle
    linarith
  obtain ⟨Q, hQ⟩ := hQex
  set r : ℝ := Q.radius
  have hr : 0 < r := Q.radius_pos
  have hLimL : Tendsto (fun L : ℝ => ((L - r) / (L + r)) ^ 4) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℝ => (1 - r / L) / (1 + r / L)) atTop (nhds 1) := by
      have h0 := (tendsto_const_nhds (x := r)).div_atTop tendsto_id
      have hnum : Tendsto (fun L : ℝ => 1 - r / L) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub h0
      have hden : Tendsto (fun L : ℝ => 1 + r / L) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add h0
      have hq := hnum.div hden (by norm_num)
      simpa [Pi.div_def] using hq
    have h2 : Tendsto (fun L : ℝ => ((1 - r / L) / (1 + r / L)) ^ 4) atTop (nhds 1) := by
      simpa using h1.pow 4
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (max r 0)] with L hL
    have hL0 : 0 < L := lt_of_le_of_lt (le_max_right _ _) hL
    have hLr : 0 < L + r := by linarith
    congr 1
    field_simp
  obtain ⟨L, hLgt, hLfac⟩ : ∃ L : ℝ, 2 * r < L ∧ 1 - ε / 4 ≤ ((L - r) / (L + r)) ^ 4 := by
    have hev1 : ∀ᶠ L in atTop, 2 * r < L := eventually_gt_atTop (2 * r)
    have hev2 : ∀ᶠ L in atTop, 1 - ε / 4 < ((L - r) / (L + r)) ^ 4 :=
      hLimL.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨L, h1, h2⟩ := (hev1.and hev2).exists
    exact ⟨L, h1, h2.le⟩
  have hLr_pos : 0 < L - r := by linarith
  have hLpos : 0 < L := by linarith
  set B : ℝ := 2 * (L - r) + 1
  have hB0 : 0 < B := by positivity
  have hLimR : Tendsto (fun R : ℝ => (R / (R + B)) ^ 4) atTop (nhds 1) := by
    have h1 : Tendsto (fun R : ℝ => (1 : ℝ) / (1 + B / R)) atTop (nhds 1) := by
      have h0 := (tendsto_const_nhds (x := B)).div_atTop tendsto_id
      have hden : Tendsto (fun R : ℝ => 1 + B / R) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add h0
      have hq := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
      simpa [Pi.div_def] using hq
    have h2 : Tendsto (fun R : ℝ => ((1 : ℝ) / (1 + B / R)) ^ 4) atTop (nhds 1) := by
      simpa using h1.pow 4
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    congr 1
    field_simp
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → 1 - ε / 4 ≤ (R / (R + B)) ^ 4 := by
    have hev := hLimR.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 4 < 1))
    rw [eventually_atTop] at hev
    obtain ⟨R₀, hR₀⟩ := hev
    exact ⟨max R₀ 1, fun R hR => (hR₀ R ((le_max_left _ _).trans hR)).le⟩
  have hRp : ∃ (R : PositiveRadius) (p : Space),
      max R₀ 1 ≤ (R : ℝ) ∧ ENNReal.ofReal (Δ - ε / 4) < finiteRadiusDensity Q p R := by
    have hfreq : ∃ᶠ R : PositiveRadius in atTop,
        ENNReal.ofReal (Δ - ε / 4) < centeredRadiusDensity Q R :=
      Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hQ
    have hev : ∀ᶠ R : PositiveRadius in atTop, max R₀ 1 ≤ (R : ℝ) := by
      rw [eventually_atTop]
      exact ⟨⟨max R₀ 1, by positivity⟩, fun R hR => Subtype.coe_le_coe.2 hR⟩
    obtain ⟨R, hR1, hR2⟩ := (hfreq.and_eventually hev).exists
    rw [centeredRadiusDensity, lt_iSup_iff] at hR1
    obtain ⟨p, hp⟩ := hR1
    exact ⟨R, p, hR2, hp⟩
  obtain ⟨R, p, hRge, hQdens⟩ := hRp
  have hRfac : 1 - ε / 4 ≤ ((R : ℝ) / ((R : ℝ) + B)) ^ 4 :=
    hR₀ (R : ℝ) ((le_max_left _ _).trans hRge)
  set U : Set Space := packingRegion Q ∩ ball p (R : ℝ)
  have hUm : MeasurableSet U := (packingRegion_measurable Q).inter measurableSet_ball
  obtain ⟨x₀, hx₀⟩ := exists_translate_hypercube_inter_ge hUm R.2 hLr_pos Set.inter_subset_right
  have hF_fin : (Q.centers ∩ (x₀ +ᵥ hypercube L)).Finite := by
    have hsub : Q.centers ∩ (x₀ +ᵥ hypercube L) ⊆ ball x₀ (2 * L + 1) := by
      rintro c ⟨_, z, hz, rfl⟩
      have hz' := hypercube_subset_ball hLpos hz
      rw [mem_ball, dist_zero_right] at hz'
      simpa [mem_ball, dist_eq_norm] using hz'
    have hdisj : (Q.centers ∩ (x₀ +ᵥ hypercube L)).PairwiseDisjoint (fun c => ball c r) :=
      Q.interior_disjoint.subset Set.inter_subset_left
    by_contra hinf
    rw [Set.not_finite] at hinf
    have hball_pos : 0 < (volume (ball (0 : Space) r)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_ne_top
    obtain ⟨N, hN⟩ := exists_nat_gt
      ((volume (ball x₀ (2 * L + 1 + r))).toReal / (volume (ball (0 : Space) r)).toReal)
    obtain ⟨sN, hsN_sub, hsN_card⟩ := hinf.exists_subset_card_eq N
    have hdisjN : (sN : Set Space).PairwiseDisjoint (fun c => ball c r) := hdisj.subset hsN_sub
    have hsubN : (⋃ c ∈ sN, ball c r) ⊆ ball x₀ (2 * L + 1 + r) := by
      refine Set.iUnion₂_subset fun c hc => ?_
      intro y hy
      have hcB : dist c x₀ < 2 * L + 1 := hsub (hsN_sub hc)
      rw [mem_ball] at hy ⊢
      calc dist y x₀ ≤ dist y c + dist c x₀ := dist_triangle y c x₀
        _ < r + (2 * L + 1) := add_lt_add hy hcB
        _ = 2 * L + 1 + r := by ring
    have hvolN : (N : ENNReal) * volume (ball (0 : Space) r) ≤
        volume (ball x₀ (2 * L + 1 + r)) := by
      calc (N : ENNReal) * volume (ball (0 : Space) r)
          = (sN.card : ENNReal) * volume (ball (0 : Space) r) := by rw [hsN_card]
        _ = ∑ c ∈ sN, volume (ball c r) := by
              simp only [Measure.addHaar_ball_center volume _ r, Finset.sum_const, nsmul_eq_mul]
        _ = volume (⋃ c ∈ sN, ball c r) :=
              (measure_biUnion_finset hdisjN fun _ _ => measurableSet_ball).symm
        _ ≤ volume (ball x₀ (2 * L + 1 + r)) := measure_mono hsubN
    have hreal := ENNReal.toReal_mono measure_ball_ne_top hvolN
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    have hN' : (volume (ball x₀ (2 * L + 1 + r))).toReal <
        (N : ℝ) * (volume (ball (0 : Space) r)).toReal :=
      (div_lt_iff₀ hball_pos).1 hN
    linarith
  set F : Finset Space := hF_fin.toFinset
  have hF_mem : ∀ c, c ∈ F ↔ c ∈ Q.centers ∧ c ∈ x₀ +ᵥ hypercube L := by
    intro c; simp [F]
  have hUcov : U ∩ (x₀ +ᵥ hypercube (L - r)) ⊆ ⋃ c ∈ F, closedBall c r := by
    rintro y ⟨⟨hyQ, _⟩, z, hz, rfl⟩
    simp only [packingRegion, packedBall, Set.mem_iUnion] at hyQ
    obtain ⟨c, hcQ, hyc⟩ := hyQ
    refine Set.mem_biUnion ((hF_mem c).2 ⟨hcQ, ?_⟩) hyc
    refine ⟨c - x₀, ?_, add_sub_cancel x₀ c⟩
    intro i _
    have hzi := hz i (Set.mem_univ i)
    have hdiff : |(x₀ + z) i - c i| ≤ r := by
      have h1 : ‖(x₀ + z) i - c i‖ ≤ ‖(x₀ + z) - c‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le ((x₀ + z) - c) i
      rw [mem_closedBall, dist_eq_norm] at hyc
      simpa [Real.norm_eq_abs] using h1.trans hyc
    have hcoord : (c - x₀) i = z i - ((x₀ + z) i - c i) := by simp; ring
    rw [hcoord]
    have habs := abs_le.1 hdiff
    exact ⟨by linarith [hzi.1, habs.2], by linarith [hzi.2, habs.1]⟩
  have hFvol : volume (U ∩ (x₀ +ᵥ hypercube (L - r))) ≤
      (F.card : ENNReal) * volume (ball (0 : Space) r) := by
    calc volume (U ∩ (x₀ +ᵥ hypercube (L - r)))
        ≤ volume (⋃ c ∈ F, closedBall c r) := measure_mono hUcov
      _ ≤ ∑ c ∈ F, volume (closedBall c r) := measure_biUnion_finset_le _ _
      _ = (F.card : ENNReal) * volume (ball (0 : Space) r) := by
          simp only [Measure.addHaar_closedBall_eq_addHaar_ball,
            Measure.addHaar_ball_center volume _ r, Finset.sum_const, nsmul_eq_mul]
  set s : ℝ := 2 * (L + r)
  have hs : 0 < s := by positivity
  let b : Module.Basis (Fin 4) ℝ Space :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul (fun _ => Units.mk0 s hs.ne')
  have hb_apply : ∀ (i j : Fin 4), b j i = if i = j then s else 0 := fun i j => by
    simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, PiLp.smul_apply,
      smul_eq_mul, OrthonormalBasis.coe_toBasis]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hb_det : latticeDet (basisEquiv b) = s ^ 4 := by
    rw [latticeDet]
    have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (basisEquiv b).toLinearEquiv.toLinearMap = Matrix.diagonal (fun _ : Fin 4 => s) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have h1 : (basisEquiv b).toLinearEquiv.toLinearMap
          ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j) = b j := by
        change ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv b (Equiv.refl _))
          ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j) = b j
        exact Module.Basis.equiv_apply _ _ _ _
      rw [h1]
      have hrepr : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr (b j)) i = b j i := by simp
      rw [hrepr, hb_apply, Matrix.diagonal_apply]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hmat,
      Matrix.det_diagonal]
    simp [abs_of_pos hs]
  have hw_coord : ∀ w ∈ (Submodule.span ℤ (Set.range b) : Set Space),
      ∃ n : Fin 4 → ℤ, ∀ i, w i = s * (n i : ℝ) := by
    intro w hw
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨n, rfl⟩ := hw
    refine ⟨n, fun i => ?_⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hsum : ∑ j : Fin 4, (n j • b j) i = ∑ j : Fin 4, if i = j then s * (n j : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ (n j) (b j), PiLp.smul_apply, smul_eq_mul, hb_apply]
      split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq]
    simp
  have hsep_cosets : ∀ c₁ ∈ F, ∀ c₂ ∈ F,
      ∀ w₁ ∈ (Submodule.span ℤ (Set.range b) : Set Space),
      ∀ w₂ ∈ (Submodule.span ℤ (Set.range b) : Set Space),
      w₁ ≠ w₂ → 2 * r < ‖(c₁ + w₁) - (c₂ + w₂)‖ := by
    intro c₁ hc₁ c₂ hc₂ w₁ hw₁ w₂ hw₂ hne
    obtain ⟨n₁, hn₁⟩ := hw_coord w₁ hw₁
    obtain ⟨n₂, hn₂⟩ := hw_coord w₂ hw₂
    have hex : ∃ i : Fin 4, n₁ i ≠ n₂ i := by
      by_contra hall
      push Not at hall
      apply hne
      ext i; rw [hn₁ i, hn₂ i, hall i]
    obtain ⟨i, hi⟩ := hex
    have hdiff_n : (1 : ℝ) ≤ |(n₁ i : ℝ) - (n₂ i : ℝ)| := by
      have : (1 : ℤ) ≤ |n₁ i - n₂ i| := Int.one_le_abs (sub_ne_zero.2 hi)
      exact_mod_cast this
    have hc1' := ((hF_mem c₁).1 hc₁).2
    have hc2' := ((hF_mem c₂).1 hc₂).2
    rcases hc1' with ⟨z₁, hz₁, rfl⟩
    rcases hc2' with ⟨z₂, hz₂, rfl⟩
    have hz1i := hz₁ i (Set.mem_univ i)
    have hz2i := hz₂ i (Set.mem_univ i)
    have hzdiff : |z₁ i - z₂ i| < 2 * L := abs_lt.2 ⟨by linarith [hz1i.1, hz2i.2],
      by linarith [hz1i.2, hz2i.1]⟩
    have hwi : |w₁ i - w₂ i| ≥ s := by
      rw [hn₁ i, hn₂ i, ← mul_sub, abs_mul, abs_of_pos hs]
      nlinarith
    have hcoord_le : ‖((x₀ + z₁ + w₁) - (x₀ + z₂ + w₂)) i‖ ≤ ‖(x₀ + z₁ + w₁) - (x₀ + z₂ + w₂)‖ :=
      PiLp.norm_apply_le _ i
    have hcoord_eq : ((x₀ + z₁ + w₁) - (x₀ + z₂ + w₂)) i = (w₁ i - w₂ i) + (z₁ i - z₂ i) := by
      simp; ring
    rw [hcoord_eq, Real.norm_eq_abs] at hcoord_le
    have hrev := abs_sub_abs_le_abs_sub (w₁ i - w₂ i) (-(z₁ i - z₂ i))
    rw [sub_neg_eq_add, abs_neg] at hrev
    have hs_eq : s = 2 * L + 2 * r := by simp only [s]; ring
    change 2 * r < ‖(x₀ + z₁ + w₁) - (x₀ + z₂ + w₂)‖
    linarith
  let P : Packing :=
    { radius := r
      radius_pos := hr
      centers := ⋃ c ∈ F, (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space)
      interior_disjoint := by
        intro p₁ hp₁ p₂ hp₂ hne
        simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hp₁ hp₂
        rcases hp₁ with ⟨c₁, hc₁, w₁, hw₁, rfl⟩
        rcases hp₂ with ⟨c₂, hc₂, w₂, hw₂, rfl⟩
        change Disjoint (ball (c₁ + w₁) r) (ball (c₂ + w₂) r)
        by_cases hw : w₁ = w₂
        · subst hw
          have hne' : c₁ ≠ c₂ := fun h => hne (by rw [h])
          have hd : Disjoint (ball c₁ r) (ball c₂ r) :=
            Q.interior_disjoint ((hF_mem c₁).1 hc₁).1 ((hF_mem c₂).1 hc₂).1 hne'
          rw [Set.disjoint_left] at hd ⊢
          intro x hx₁ hx₂
          rw [mem_ball, dist_eq_norm] at hx₁ hx₂
          refine hd (a := x - w₁) ?_ ?_
          · rw [mem_ball, dist_eq_norm]; convert hx₁ using 2; abel
          · rw [mem_ball, dist_eq_norm]; convert hx₂ using 2; abel
        · have hsep := hsep_cosets c₁ hc₁ c₂ hc₂ w₁ hw₁ w₂ hw₂ hw
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          rw [mem_ball, dist_eq_norm] at hx₁ hx₂
          have : (c₁ + w₁) - (c₂ + w₂) = (x - (c₂ + w₂)) - (x - (c₁ + w₁)) := by abel
          have htri : ‖(c₁ + w₁) - (c₂ + w₂)‖ ≤ ‖x - (c₂ + w₂)‖ + ‖x - (c₁ + w₁)‖ := by
            rw [this]; exact norm_sub_le _ _
          linarith }
  have hinj : ∀ c₁ ∈ F, ∀ c₂ ∈ F,
      ∀ w₁ ∈ (Submodule.span ℤ (Set.range b) : Set Space),
      ∀ w₂ ∈ (Submodule.span ℤ (Set.range b) : Set Space),
      c₁ + w₁ = c₂ + w₂ → c₁ = c₂ ∧ w₁ = w₂ := by
    intro c₁ hc₁ c₂ hc₂ w₁ hw₁ w₂ hw₂ heq
    have hw : w₁ = w₂ := by
      by_contra hne
      have hsep := hsep_cosets c₁ hc₁ c₂ hc₂ w₁ hw₁ w₂ hw₂ hne
      rw [heq, sub_self, norm_zero] at hsep
      linarith
    subst hw
    exact ⟨add_right_cancel heq, rfl⟩
  have hPper : P.IsPeriodic := ⟨b, F, rfl⟩
  have hPlow := periodicLowerDensityGe P b F rfl hinj
  rw [hb_det] at hPlow
  refine ⟨P, hPper, ?_⟩
  rw [hΔeq]
  have hball4 : ∀ (q : Space) {t : ℝ}, 0 ≤ t →
      volume (ball q t) = ENNReal.ofReal (t ^ 4 * (volume (ball (0 : Space) 1)).toReal) := by
    intro q t ht
    rw [Measure.addHaar_ball volume q ht, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg ht 4), ENNReal.ofReal_toReal measure_ball_ne_top]
  have hchain : ENNReal.ofReal ((Δ - ε / 4) * ((R : ℝ) / ((R : ℝ) + B)) ^ 4 *
      ((L - r) / (L + r)) ^ 4) ≤
      ENNReal.ofReal ((F.card : ℝ) * (volume (ball (0 : Space) r)).toReal / s ^ 4) := by
    have hUge : ENNReal.ofReal (Δ - ε / 4) * volume (ball p (R : ℝ)) ≤ volume U := by
      have h1 := hQdens.le
      rw [finiteRadiusDensity, ENNReal.le_div_iff_mul_le (Or.inl (observationVolume_ne_zero p R))
        (Or.inl (observationVolume_ne_top p R))] at h1
      exact h1
    have h1 : ENNReal.ofReal (Δ - ε / 4) * volume (ball p (R : ℝ)) *
        ENNReal.ofReal ((2 * (L - r)) ^ 4) ≤
        ((F.card : ENNReal) * volume (ball (0 : Space) r)) * volume (ball p ((R : ℝ) + B)) := by
      calc ENNReal.ofReal (Δ - ε / 4) * volume (ball p (R : ℝ)) *
            ENNReal.ofReal ((2 * (L - r)) ^ 4)
          ≤ volume U * ENNReal.ofReal ((2 * (L - r)) ^ 4) := by gcongr
        _ ≤ volume (U ∩ (x₀ +ᵥ hypercube (L - r))) * volume (ball p ((R : ℝ) + B)) := hx₀
        _ ≤ ((F.card : ENNReal) * volume (ball (0 : Space) r)) * volume (ball p ((R : ℝ) + B)) := by
            gcongr
    have hu_pos : 0 < (volume (ball (0 : Space) 1)).toReal :=
      ENNReal.toReal_pos unitBallVolume4_ne_zero unitBallVolume4_ne_top
    have hR0 : 0 < (R : ℝ) := R.2
    have hRB0 : 0 < (R : ℝ) + B := by linarith
    have h1r := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_ne_top)
        measure_ball_ne_top) h1
    rw [hball4 p hR0.le, hball4 p hRB0.le] at h1r
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ Δ - ε / 4),
      ENNReal.toReal_ofReal
        (by positivity : 0 ≤ (R : ℝ) ^ 4 * (volume (ball (0 : Space) 1)).toReal),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * (L - r)) ^ 4),
      ENNReal.toReal_ofReal
        (by positivity : 0 ≤ ((R : ℝ) + B) ^ 4 * (volume (ball (0 : Space) 1)).toReal)] at h1r
    refine ENNReal.ofReal_le_ofReal ?_
    have hs4 : (2 * (L - r)) ^ 4 / s ^ 4 = ((L - r) / (L + r)) ^ 4 := by
      simp only [s]; rw [← div_pow]; congr 1; field_simp
    have hR4 : (R : ℝ) ^ 4 / ((R : ℝ) + B) ^ 4 = ((R : ℝ) / ((R : ℝ) + B)) ^ 4 :=
      (div_pow _ _ 4).symm
    have hpos_fac : 0 < ((R : ℝ) + B) ^ 4 * (volume (ball (0 : Space) 1)).toReal := by positivity
    rw [le_div_iff₀ (by positivity : 0 < s ^ 4)]
    have hstep : (Δ - ε / 4) * ((R : ℝ) / ((R : ℝ) + B)) ^ 4 * ((L - r) / (L + r)) ^ 4 * s ^ 4 *
        (((R : ℝ) + B) ^ 4 * (volume (ball (0 : Space) 1)).toReal) =
        (Δ - ε / 4) * ((R : ℝ) ^ 4 * (volume (ball (0 : Space) 1)).toReal) *
          (2 * (L - r)) ^ 4 := by
      rw [← hs4, ← hR4]; field_simp
    refine le_of_mul_le_mul_right ?_ hpos_fac
    rw [hstep]
    exact h1r
  have hnum : Δ - ε ≤ (Δ - ε / 4) * ((R : ℝ) / ((R : ℝ) + B)) ^ 4 * ((L - r) / (L + r)) ^ 4 := by
    have hΔe : 0 ≤ Δ - ε / 4 := by linarith
    have he4 : 0 ≤ 1 - ε / 4 := by linarith
    have h1 : (Δ - ε / 4) * (1 - ε / 4) ≤ (Δ - ε / 4) * ((R : ℝ) / ((R : ℝ) + B)) ^ 4 :=
      mul_le_mul_of_nonneg_left hRfac hΔe
    have h2 : (Δ - ε / 4) * (1 - ε / 4) * (1 - ε / 4) ≤
        (Δ - ε / 4) * ((R : ℝ) / ((R : ℝ) + B)) ^ 4 * ((L - r) / (L + r)) ^ 4 :=
      (mul_le_mul_of_nonneg_right h1 he4).trans (mul_le_mul_of_nonneg_left hLfac (by positivity))
    have hprod : Δ - ε ≤ (Δ - ε / 4) * (1 - ε / 4) * (1 - ε / 4) := by
      nlinarith [sq_nonneg ε]
    exact hprod.trans h2
  have hfin : ENNReal.ofReal (Δ - ε) ≤ upperDensity P :=
    (ENNReal.ofReal_le_ofReal hnum).trans (hchain.trans hPlow)
  calc ENNReal.ofReal Δ = ENNReal.ofReal ((Δ - ε) + ε) := by ring_nf
    _ = ENNReal.ofReal (Δ - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add (by linarith) hε.le
    _ ≤ upperDensity P + ENNReal.ofReal ε := by gcongr

/-! ### Unconditional Cohn–Elkies upper bound for all packings in ℝ⁴ -/

/-- **Unconditional Cohn–Elkies bound in `ℝ⁴`.** For any radius `r > 0` and any Schwartz
function `f : 𝓢(ℝ⁴, ℂ)` with `Re f(y) ≤ 0` for `‖y‖ ≥ r`, `Re 𝓕 f ≥ 0`, and `Re 𝓕 f(0) > 0`,
`spherePackingDensity4 ≤ vol(B_{r/2}) · Re f(0) / Re 𝓕 f(0)`. -/
theorem spherePackingDensity4_le_of_cohnElkies {r : ℝ} (hr : 0 < r) (f : SchwartzMap Space ℂ)
    (hf : ∀ y, r ≤ ‖y‖ → (f y).re ≤ 0)
    (hFf : ∀ ξ, 0 ≤ (FourierTransform.fourier (⇑f) ξ).re)
    (hF0 : 0 < (FourierTransform.fourier (⇑f) 0).re) :
    spherePackingDensity4 ≤ ENNReal.ofReal
      ((volume (ball (0 : Space) (r / 2))).toReal * (f 0).re /
        (FourierTransform.fourier (⇑f) 0).re) := by
  set B : ENNReal := ENNReal.ofReal
    ((volume (ball (0 : Space) (r / 2))).toReal * (f 0).re /
      (FourierTransform.fourier (⇑f) 0).re)
  have hper : ∀ P : Packing, P.IsPeriodic → upperDensity P ≤ B := by
    intro P hP
    by_cases hne : P.centers.Nonempty
    · set s : ℝ := (r / 2) / P.radius
      have hs : 0 < s := by positivity [P.radius_pos]
      set P' : Packing := scalePacking P hs
      have hP'r : P'.radius = r / 2 := by
        change ((r / 2) / P.radius) * P.radius = r / 2
        field_simp [P.radius_pos.ne']
      have hP'ne : P'.centers.Nonempty := hne.image _
      have hP'per : P'.IsPeriodic := isPeriodic_scalePacking hP hs
      have hbd := upperDensity_le_of_isPeriodic_cohnElkies hP'per hP'ne f
        (fun y hy => hf y (by linarith [hP'r])) hFf hF0
      rw [hP'r] at hbd
      rw [← upperDensity_scalePacking P hs]
      exact hbd
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hreg : packingRegion P = ∅ := by simp [packingRegion, hne]
      have hz : centeredRadiusDensity P = fun _ => (0 : ENNReal) := funext fun R => by
        simp [centeredRadiusDensity, finiteRadiusDensity, hreg]
      have h0 : upperDensity P = 0 := by
        rw [upperDensity, hz]
        exact tendsto_const_nhds.limsup_eq
      rw [h0]
      exact bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, hP, hle⟩ := periodicApproximation_proved (ε : ℝ) (by exact_mod_cast hε)
  have hcoe : ENNReal.ofReal (ε : ℝ) = (ε : ENNReal) := ENNReal.ofReal_coe_nnreal
  rw [hcoe] at hle
  calc spherePackingDensity4 ≤ upperDensity P + (ε : ENNReal) := hle
    _ ≤ B + (ε : ENNReal) := by gcongr; exact hper P hP

end MathlibExt.Geometry.SpherePackingPeriodicApprox
