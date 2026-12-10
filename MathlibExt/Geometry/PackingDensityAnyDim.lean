/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PeriodicPackingDensity

/-!
# Packing density and the Cohn–Elkies bound for periodic packings in every dimension

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Theorem 3.1 and Appendix A.

The four-dimensional development (`SpherePackingDensityFour`, `PeriodicPackingDensity`) written
for `EuclideanSpace ℝ (Fin d)` with `d` arbitrary:

* `Packing d`, `packingRegion`, `finiteRadiusDensity`, `centeredRadiusDensity`, `upperDensity`,
  `spherePackingDensity d` and `Packing.IsPeriodic`, with the same meaning as the `d = 4`
  definitions (closed balls of a common radius with disjoint interiors; the supremum over
  observation centres is taken before the radius limsup).
* `spherePackingDensity_le_one`: the trivial bound.
* `upperDensity_le_of_lattice`: a packing with centres `⋃_{c ∈ F} (c + Λ)` has upper density at
  most `N · vol(B_ρ) / covol(Λ)`, `N` the number of cosets of `Λ` met by `F`.
* `upperDensity_le_of_isPeriodic_cohnElkies`: Cohn–Elkies Theorem 3.1 for periodic packings:
  `upperDensity P ≤ vol(B_ρ) · Re f(0) / Re 𝓕 f(0)` for every Schwartz `f` with `Re f ≤ 0`
  outside the ball of radius `2ρ` and `Re 𝓕 f ≥ 0`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Metric
open scoped Pointwise FourierTransform SchwartzMap
open MathlibExt.Analysis.Fourier.CohnElkiesLP

noncomputable section

namespace MathlibExt.Geometry.PackingDensityAnyDim

/-- **Euclidean space of dimension `d`.** -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- **Positive radii.** The real numbers `R > 0`, ordered as reals. -/
abbrev PositiveRadius := {R : ℝ // 0 < R}

/-- **Packings of congruent balls in `ℝ^d`.** A radius `r > 0` and a set of centres whose open
balls of radius `r` are pairwise disjoint. -/
structure Packing (d : ℕ) where
  radius : ℝ
  radius_pos : 0 < radius
  centers : Set (Space d)
  interior_disjoint : centers.PairwiseDisjoint (fun c => Metric.ball c radius)

variable {d : ℕ}

/-- The packed closed ball of radius `r` about `c`. -/
def packedBall (P : Packing d) (c : Space d) : Set (Space d) := closedBall c P.radius

/-- The region covered by a packing: the union of its closed balls. -/
def packingRegion (P : Packing d) : Set (Space d) := ⋃ c ∈ P.centers, packedBall P c

/-- The fraction of the open ball `B(p, R)` covered by the packing, in `[0, ∞]`. -/
def finiteRadiusDensity (P : Packing d) (p : Space d) (R : PositiveRadius) : ENNReal :=
  volume (packingRegion P ∩ ball p (R : ℝ)) / volume (ball p (R : ℝ))

/-- The supremum over observation centres `p` of `finiteRadiusDensity P p R`. -/
def centeredRadiusDensity (P : Packing d) (R : PositiveRadius) : ENNReal :=
  ⨆ p : Space d, finiteRadiusDensity P p R

/-- **Upper density of a packing:** `limsup_{R → ∞} sup_p vol(U_P ∩ B(p, R)) / vol(B(p, R))`. -/
def upperDensity (P : Packing d) : ENNReal :=
  Filter.limsup (centeredRadiusDensity P) Filter.atTop

variable (d) in
/-- **Sphere-packing density of `ℝ^d`:** the supremum of the upper densities of all packings. -/
def spherePackingDensity : ENNReal := ⨆ P : Packing d, upperDensity P

/-- **Periodic packings.** The centres are `⋃_{c ∈ F} (c + span ℤ {bᵢ})` for a basis `b` of
`ℝ^d` and a finite set `F`. -/
def Packing.IsPeriodic (P : Packing d) : Prop :=
  ∃ (b : Module.Basis (Fin d) ℝ (Space d)) (offsets : Finset (Space d)),
    P.centers = ⋃ c ∈ offsets,
      (fun w : Space d => c + w) '' (Submodule.span ℤ (Set.range b) : Set (Space d))

section Trivial

theorem finiteRadiusDensity_le_one (P : Packing d) (p : Space d) (R : PositiveRadius) :
    finiteRadiusDensity P p R ≤ 1 := by
  rw [finiteRadiusDensity, ENNReal.div_le_iff (measure_ball_pos volume p R.2).ne'
    measure_ball_ne_top, one_mul]
  exact measure_mono Set.inter_subset_right

theorem centeredRadiusDensity_le_one (P : Packing d) (R : PositiveRadius) :
    centeredRadiusDensity P R ≤ 1 :=
  iSup_le fun p => finiteRadiusDensity_le_one P p R

theorem upperDensity_le_one (P : Packing d) : upperDensity P ≤ 1 :=
  Filter.limsup_le_of_le (h := Filter.Eventually.of_forall (centeredRadiusDensity_le_one P))

/-- **Trivial bound:** `Δ_d ≤ 1`. -/
theorem spherePackingDensity_le_one : spherePackingDensity d ≤ 1 :=
  iSup_le upperDensity_le_one

/-- A packing with no centres has upper density `0`. -/
theorem upperDensity_eq_zero_of_centers_eq_empty {P : Packing d} (h : P.centers = ∅) :
    upperDensity P = 0 := by
  have hreg : packingRegion P = ∅ := by simp [packingRegion, h]
  have hfin : ∀ R, centeredRadiusDensity P R = 0 := fun R => by
    simp [centeredRadiusDensity, finiteRadiusDensity, hreg]
  simp [upperDensity, funext hfin]

end Trivial

section Periodic

/-- `ℝ^d` is nontrivial for `d ≠ 0`. -/
instance instNontrivialSpace [NeZero d] : Nontrivial (Space d) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos d)

/-- **One coset, one ball.** The closed `ρ`-balls about the points of `c + Λ` cover at most
`vol(closedBall 0 ρ) · vol(B(0, R + ρ + D)) / covol(Λ)` of `B(p, R)`, when the fundamental
domain of `Λ` lies in `closedBall 0 D`. -/
theorem volume_coset_balls_inter_ball_mul_le (b : Module.Basis (Fin d) ℝ (Space d)) {D : ℝ}
    (hD : ZSpan.fundamentalDomain b ⊆ closedBall 0 D) (ρ : ℝ) (c p : Space d) (R : ℝ) :
    volume ((⋃ w ∈ (Submodule.span ℤ (Set.range b) : Set (Space d)), closedBall (c + w) ρ) ∩
        ball p R) * ENNReal.ofReal (latticeDet (basisEquiv b)) ≤
      volume (closedBall (0 : Space d) ρ) * volume (ball (0 : Space d) (R + ρ + D)) := by
  set L := Submodule.span ℤ (Set.range b)
  have hfin : (ball (p - c) (R + ρ) ∩ (L : Set (Space d))).Finite :=
    ZSpan.setFinite_inter b isBounded_ball
  set s : Finset L := (hfin.preimage Subtype.val_injective.injOn).toFinset
  have hmem : ∀ g : L, g ∈ s ↔ dist (g : Space d) (p - c) < R + ρ := by
    intro g
    simp [s]
  have hsub : (⋃ w ∈ (L : Set (Space d)), closedBall (c + w) ρ) ∩ ball p R ⊆
      ⋃ g ∈ s, closedBall (c + (g : Space d)) ρ := by
    rintro x ⟨hx, hxp⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨⟨w, hw⟩, (hmem _).2 ?_, hxw⟩
    rw [mem_closedBall, dist_eq_norm] at hxw
    rw [mem_ball, dist_eq_norm] at hxp
    rw [dist_eq_norm]
    calc ‖w - (p - c)‖ = ‖(x - p) - (x - (c + w))‖ := by congr 1; abel
      _ ≤ ‖x - p‖ + ‖x - (c + w)‖ := norm_sub_le _ _
      _ < R + ρ := by linarith
  have hcard := PeriodicPackingDensity.card_mul_volume_fundamentalDomain_le b hD (p - c) (R + ρ) s
    fun g hg => (hmem g).1 hg
  rw [PeriodicPackingDensity.volume_fundamentalDomain, Measure.addHaar_ball_center] at hcard
  calc volume ((⋃ w ∈ (L : Set (Space d)), closedBall (c + w) ρ) ∩ ball p R) *
        ENNReal.ofReal (latticeDet (basisEquiv b))
      ≤ (∑ g ∈ s, volume (closedBall (c + (g : Space d)) ρ)) *
          ENNReal.ofReal (latticeDet (basisEquiv b)) :=
        mul_le_mul_left ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)) _
    _ = volume (closedBall (0 : Space d) ρ) *
          ((s.card : ENNReal) * ENNReal.ofReal (latticeDet (basisEquiv b))) := by
        simp only [Measure.addHaar_closedBall_center volume _ ρ, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ volume (closedBall (0 : Space d) ρ) * volume (ball (0 : Space d) (R + ρ + D)) :=
        mul_le_mul_right hcard _

open scoped Classical in
/-- **Periodic packings, one ball.** With centres `⋃_{c ∈ F} (c + Λ)` and fundamental domain of
`Λ` inside `closedBall 0 D`, `vol(U ∩ B(p, R)) · covol(Λ) ≤ N · vol(B̄_ρ) · vol(B(0, R + ρ + D))`.
-/
theorem volume_packingRegion_inter_ball_mul_le (P : Packing d)
    (b : Module.Basis (Fin d) ℝ (Space d)) (offsets : Finset (Space d))
    (hcent : P.centers = ⋃ c ∈ offsets,
      (fun w : Space d => c + w) '' (Submodule.span ℤ (Set.range b) : Set (Space d)))
    {D : ℝ} (hD : ZSpan.fundamentalDomain b ⊆ closedBall 0 D) (p : Space d) (R : ℝ) :
    volume (packingRegion P ∩ ball p R) * ENNReal.ofReal (latticeDet (basisEquiv b)) ≤
      ((offsets.image
          (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card :
          ENNReal) *
        (volume (closedBall (0 : Space d) P.radius) *
          volume (ball (0 : Space d) (R + P.radius + D))) := by
  set L := Submodule.span ℤ (Set.range b)
  set Q := offsets.image (QuotientAddGroup.mk (s := L.toAddSubgroup))
  set t : Finset (Space d) := Q.image Quotient.out
  set A : Space d → Set (Space d) := fun r => ⋃ w ∈ (L : Set (Space d)), closedBall (r + w) P.radius
  have hsub : packingRegion P ∩ ball p R ⊆ ⋃ r ∈ t, A r ∩ ball p R := by
    rintro x ⟨hx, hxp⟩
    simp only [packingRegion, packedBall, hcent, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨_, ⟨c, hc, w, hw, rfl⟩, hxw⟩ := hx
    set r := Quotient.out (QuotientAddGroup.mk (s := L.toAddSubgroup) c)
    have hrt : r ∈ t := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hc)
    have hrc : -r + c ∈ L := by
      have : (QuotientAddGroup.mk (s := L.toAddSubgroup) r) = QuotientAddGroup.mk c :=
        QuotientAddGroup.out_eq' _
      exact QuotientAddGroup.eq.1 this
    refine Set.mem_biUnion hrt ⟨?_, hxp⟩
    simp only [A, Set.mem_iUnion]
    refine ⟨-r + c + w, L.add_mem hrc hw, ?_⟩
    have : r + (-r + c + w) = c + w := by abel
    rwa [this]
  have hcard : t.card ≤ Q.card := Finset.card_image_le
  calc volume (packingRegion P ∩ ball p R) * ENNReal.ofReal (latticeDet (basisEquiv b))
      ≤ (∑ r ∈ t, volume (A r ∩ ball p R)) * ENNReal.ofReal (latticeDet (basisEquiv b)) :=
        mul_le_mul_left ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)) _
    _ = ∑ r ∈ t, volume (A r ∩ ball p R) * ENNReal.ofReal (latticeDet (basisEquiv b)) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _r ∈ t, volume (closedBall (0 : Space d) P.radius) *
          volume (ball (0 : Space d) (R + P.radius + D)) :=
        Finset.sum_le_sum fun r _ =>
          volume_coset_balls_inter_ball_mul_le b hD P.radius r p R
    _ = (t.card : ENNReal) * (volume (closedBall (0 : Space d) P.radius) *
          volume (ball (0 : Space d) (R + P.radius + D))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q.card : ENNReal) * (volume (closedBall (0 : Space d) P.radius) *
          volume (ball (0 : Space d) (R + P.radius + D))) :=
        mul_le_mul_left (by exact_mod_cast hcard) _

open scoped Classical in
/-- **Periodic packings, density in one ball:** at most
`N · vol(B_ρ) / covol(Λ) · (1 + (ρ + D)/R)^d`. -/
theorem finiteRadiusDensity_le [NeZero d] (P : Packing d)
    (b : Module.Basis (Fin d) ℝ (Space d)) (offsets : Finset (Space d))
    (hcent : P.centers = ⋃ c ∈ offsets,
      (fun w : Space d => c + w) '' (Submodule.span ℤ (Set.range b) : Set (Space d)))
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ZSpan.fundamentalDomain b ⊆ closedBall 0 D) (p : Space d)
    (R : PositiveRadius) :
    finiteRadiusDensity P p R ≤ ENNReal.ofReal
      (((offsets.image
          (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
        (volume (ball (0 : Space d) P.radius)).toReal / latticeDet (basisEquiv b) *
        (1 + (P.radius + D) / R) ^ d) := by
  set N : ℕ := (offsets.image
    (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card
  set V : ℝ := (volume (ball (0 : Space d) P.radius)).toReal
  set cv : ℝ := latticeDet (basisEquiv b)
  set u : ℝ := (volume (ball (0 : Space d) 1)).toReal
  set a : ℝ := P.radius + D
  have hR : (0 : ℝ) < R := R.2
  have ha : 0 ≤ a := add_nonneg P.radius_pos.le hD0
  have hcv : 0 < cv := latticeDet_pos _
  have hu : 0 < u := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_ne_top
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hball : ∀ (x : Space d) {r : ℝ}, 0 ≤ r →
      volume (ball x r) = ENNReal.ofReal (r ^ d * u) := by
    intro x r hr
    rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg hr d), ENNReal.ofReal_toReal measure_ball_ne_top]
  have hcl : volume (closedBall (0 : Space d) P.radius) = ENNReal.ofReal V := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, ENNReal.ofReal_toReal measure_ball_ne_top]
  have hmain := volume_packingRegion_inter_ball_mul_le P b offsets hcent hD p R
  rw [hcl, hball 0 (by linarith : (0 : ℝ) ≤ R + P.radius + D)] at hmain
  set m := volume (packingRegion P ∩ ball p R)
  have hm : m ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono Set.inter_subset_right)
  rw [← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hV,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hV
      (mul_nonneg (pow_nonneg (by linarith [P.radius_pos]) _) hu.le)))] at hmain
  rw [finiteRadiusDensity]
  change m / _ ≤ _
  rw [← ENNReal.ofReal_toReal hm, hball p hR.le,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  have hfac : (1 + a / R) ^ d * R ^ d = (R + a) ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  have hRa : R + P.radius + D = R + a := by ring
  rw [hRa] at hmain
  calc m.toReal = m.toReal * cv / cv := by field_simp
    _ ≤ N * (V * ((R + a) ^ d * u)) / cv := by gcongr
    _ = N * V / cv * (1 + a / R) ^ d * (R ^ d * u) := by
        rw [← hfac]; field_simp

open scoped Classical in
/-- **Upper density of a periodic packing.** A packing with centres `⋃_{c ∈ F} (c + Λ)` has upper
density at most `N · vol(B_ρ) / covol(Λ)`, `N` the number of cosets of `Λ = span ℤ {bᵢ}` met by
`F`. -/
theorem upperDensity_le_of_lattice [NeZero d] (P : Packing d) (b : Module.Basis (Fin d) ℝ (Space d))
    (offsets : Finset (Space d))
    (hcent : P.centers = ⋃ c ∈ offsets,
      (fun w : Space d => c + w) '' (Submodule.span ℤ (Set.range b) : Set (Space d))) :
    upperDensity P ≤ ENNReal.ofReal
      (((offsets.image
          (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
        (volume (ball (0 : Space d) P.radius)).toReal / latticeDet (basisEquiv b)) := by
  obtain ⟨D₀, hD₀⟩ := (ZSpan.fundamentalDomain_isBounded b).subset_closedBall (0 : Space d)
  set D := max D₀ 0
  have hD : ZSpan.fundamentalDomain b ⊆ closedBall 0 D :=
    hD₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hD0 : 0 ≤ D := le_max_right _ _
  set K : ℝ := ((offsets.image
      (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
    (volume (ball (0 : Space d) P.radius)).toReal / latticeDet (basisEquiv b)
  have hle : ∀ R : PositiveRadius, centeredRadiusDensity P R ≤
      ENNReal.ofReal (K * (1 + (P.radius + D) / R) ^ d) := fun R =>
    iSup_le fun p => finiteRadiusDensity_le P b offsets hcent hD0 hD p R
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  have hcoe : Tendsto (fun R : PositiveRadius => (R : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun x => ⟨⟨max x 1, by positivity⟩, fun R hR =>
      (le_max_left x 1).trans (Subtype.coe_le_coe.2 hR)⟩
  have ht : Tendsto (fun R : PositiveRadius => ENNReal.ofReal (K * (1 + (P.radius + D) / R) ^ d))
      atTop (nhds (ENNReal.ofReal K)) := by
    have h := (((tendsto_const_nhds (x := P.radius + D)).div_atTop hcoe).const_add 1).pow d
      |>.const_mul K
    simpa using ENNReal.tendsto_ofReal h
  calc upperDensity P = limsup (centeredRadiusDensity P) atTop := rfl
    _ ≤ limsup (fun R : PositiveRadius =>
          ENNReal.ofReal (K * (1 + (P.radius + D) / R) ^ d)) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ = ENNReal.ofReal K := ht.limsup_eq

open scoped Classical in
/-- **Cohn–Elkies bound for a periodic packing, coset-count form.** For centres
`⋃_{c ∈ F} (c + Λ)` (`F` nonempty) and Schwartz `f` with `Re f(y) ≤ 0` for `‖y‖ ≥ 2ρ` and
`Re 𝓕 f ≥ 0`: `N · Re 𝓕 f(0) ≤ covol(Λ) · Re f(0)`. -/
theorem cohnElkies_periodicPacking_bound (P : Packing d) (b : Module.Basis (Fin d) ℝ (Space d))
    (offsets : Finset (Space d))
    (hP : P.centers = ⋃ c ∈ offsets,
      (fun w : Space d => c + w) '' (Submodule.span ℤ (Set.range b) : Set (Space d)))
    (hne : offsets.Nonempty) (f : 𝓢(Space d, ℂ))
    (hf : ∀ y, 2 * P.radius ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) :
    ((offsets.image
        (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
      (𝓕 (⇑f) 0).re ≤ latticeDet (basisEquiv b) * (f 0).re := by
  set L := Submodule.span ℤ (Set.range b) with hL
  set Q := offsets.image (QuotientAddGroup.mk (s := L.toAddSubgroup)) with hQ
  set A := basisEquiv b
  have : Nonempty Q := ⟨⟨_, Finset.mem_image_of_mem _ hne.choose_spec⟩⟩
  let x : Q → Space d := fun q => Quotient.out (q.1 : Space d ⧸ L.toAddSubgroup)
  have hmk : ∀ q : Q, (QuotientAddGroup.mk (x q) : Space d ⧸ L.toAddSubgroup) = q.1 :=
    fun q => Quotient.out_eq' _
  have hAL : ∀ n : Fin d → ℤ, A (intPt n) ∈ L := fun n =>
    (mem_span_iff_basisEquiv b _).mpr ⟨n, rfl⟩
  have hcenter : ∀ (q : Q) (v : Space d), v ∈ L → x q + v ∈ P.centers := by
    intro q v hv
    obtain ⟨c, hc, hcq⟩ := Finset.mem_image.mp q.2
    have h1 : (QuotientAddGroup.mk c : Space d ⧸ L.toAddSubgroup) =
        QuotientAddGroup.mk (x q) := by
      rw [hmk, hcq]
    have hl : -c + x q ∈ L := QuotientAddGroup.eq.mp h1
    rw [hP]
    refine Set.mem_biUnion hc ⟨-c + x q + v, L.add_mem hl hv, ?_⟩
    simp only
    abel
  have hdist : ∀ j k (n : Fin d → ℤ), x j - x k + A (intPt n) = 0 → j = k := by
    intro j k n h
    have hk : x k = x j + A (intPt n) :=
      (eq_of_sub_eq_zero (by rw [← h]; abel)).symm
    have : (QuotientAddGroup.mk (x j) : Space d ⧸ L.toAddSubgroup) =
        QuotientAddGroup.mk (x k) := by
      refine QuotientAddGroup.eq.mpr ?_
      rw [hk, neg_add_cancel_left]
      exact hAL n
    rw [hmk, hmk] at this
    exact Subtype.ext this
  have hsep : ∀ j k (n : Fin d → ℤ), x j - x k + A (intPt n) ≠ 0 →
      2 * P.radius ≤ ‖x j - x k + A (intPt n)‖ := by
    intro j k n hz
    have h1 := hcenter j (A (intPt n)) (hAL n)
    have h2 : x k ∈ P.centers := by simpa using hcenter k 0 L.zero_mem
    have hne' : x j + A (intPt n) ≠ x k := by
      intro h; apply hz; rw [← h]; abel
    have hdisj := P.interior_disjoint h1 h2 hne'
    have := (disjoint_ball_ball_iff P.radius_pos P.radius_pos).mp hdisj
    rw [dist_eq_norm] at this
    have heq : x j + A (intPt n) - x k = x j - x k + A (intPt n) := by abel
    rw [heq] at this
    linarith
  have := cohnElkies_periodic_upperBound A x f hdist hsep hf hFf
  simpa [Fintype.card_coe] using this

/-- **Cohn–Elkies density bound for periodic packings** (CE2003 Theorem 3.1). Every periodic
packing `P` of radius `ρ` and every Schwartz `f` with `Re f(y) ≤ 0` for `‖y‖ ≥ 2ρ`,
`Re 𝓕 f ≥ 0` and `Re 𝓕 f(0) > 0` satisfy `upperDensity P ≤ vol(B_ρ) · Re f(0) / Re 𝓕 f(0)`.
A packing with no centres has density `0`, so the bound needs `Re f(0) ≥ 0`, which follows. -/
theorem upperDensity_le_of_isPeriodic_cohnElkies [NeZero d] {P : Packing d} (hP : P.IsPeriodic)
    (hne : P.centers.Nonempty) (f : 𝓢(Space d, ℂ))
    (hf : ∀ y, 2 * P.radius ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re)
    (hF0 : 0 < (𝓕 (⇑f) 0).re) :
    upperDensity P ≤ ENNReal.ofReal
      ((volume (ball (0 : Space d) P.radius)).toReal * (f 0).re / (𝓕 (⇑f) 0).re) := by
  classical
  obtain ⟨b, offsets, hcent⟩ := hP
  have hoff : offsets.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    rw [hcent] at hp
    obtain ⟨c, hc, -⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨c, hc⟩
  refine (upperDensity_le_of_lattice P b offsets hcent).trans (ENNReal.ofReal_le_ofReal ?_)
  set N : ℝ := ((offsets.image
    (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ)
  set V := (volume (ball (0 : Space d) P.radius)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hdet := latticeDet_pos (basisEquiv b)
  have h := cohnElkies_periodicPacking_bound P b offsets hcent hoff f hf hFf
  rw [div_le_div_iff₀ hdet hF0]
  calc N * V * (𝓕 (⇑f) 0).re = V * (N * (𝓕 (⇑f) 0).re) := by ring
    _ ≤ V * (latticeDet (basisEquiv b) * (f 0).re) := mul_le_mul_of_nonneg_left h hV
    _ = V * (f 0).re * latticeDet (basisEquiv b) := by ring

end Periodic

end MathlibExt.Geometry.PackingDensityAnyDim
