/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-!
# Inverse Obstacle Kirchhoff (Physical-Optics) Shape Tomography in `ℝ³`

Board side-work rung M2. A sound-soft obstacle `K ⊂ ℝ³` is probed by plane waves `e^{ik⟪x,θ⟫}`
and its backscatter far field `A(-θ, θ; k)` is recorded. In the Kirchhoff physical-optics (PO)
model the normal derivative on the lit side is `2∂ₙuⁱ` and vanishes on the shadow side; Bojarski's
identity then turns symmetrised backscatter data into the Fourier transform of `1_K`. The identity
is exact **for the PO amplitude**, not for the exact Helmholtz far field: this file defines the PO
amplitude and proves the identity for it, then recovers the obstacle.

## Model (what `poBackscatter` is)

For a compact convex `K` and unit `θ`, the lit side is parametrised by its shadow on `θ^⊥`: over
`p ∈ θ^⊥ ∩ (K + ℝθ)` the lit point is the entry point `y₋(p)` and `-⟪θ, n⟫ dS = dp`. So
`A_PO(-θ, θ; k) = (ik / 2π) ∫_{θ^⊥ ∩ (K + ℝθ)} e^{2ik⟪y₋(p), θ⟫} dp`, which is the definition used.
The `θ^⊥`-integral of a line-constant function is written as an integral over the unit slab
`{|⟪x, θ⟫| ≤ 1/2}` (`integral_eq_setIntegral_slab_integral_line`, `entryHeight_add_smul`), so no
surface or subspace measure is needed. The equality of this projected form with the surface integral
`-(ik/2π) ∫_{∂K, ⟪n,θ⟫<0} ⟪θ, n⟫ e^{2ik⟪y,θ⟫} dS` is the classical area formula for convex bodies
and is **not** formalised here.

## Main results

1. `integral_eq_setIntegral_slab_integral_line`: `∫_{ℝ³} g = ∫_{slab θ} ∫_ℝ g(x + sθ) ds dx`.
2. `chord_eq_Icc`, `measurable_entryHeight`, `measurable_exitHeight`, `entryHeight_add_smul`:
   chords of a compact convex body are intervals; entry/exit heights are measurable and
   line-constant.
3. `poBackscatter_add_conj_neg` (**Bojarski, PO model**): for compact convex `K`, unit `θ`, `k ≠ 0`,
   `A_PO(-θ, θ; k) + conj A_PO(θ, -θ; k) = (k² / π) ∫_K e^{2ik⟪y,θ⟫} dy`, and
   `poBackscatter_add_conj_neg_eq_fourier`: the right side is `(k²/π) 𝓕(1_K)(-(k/π)θ)`.
4. `indicator_ae_eq_of_poBackscatter_eq`: PO data for all unit `θ` and all `k > 0` determine `1_K`
   a.e. (compact convex `K`).
5. `eq_of_poBackscatter_eq`: for convex bodies (nonempty interior) the data determine `K` itself;
   `supportFunction_eq_sSup_volume_pos` gives `h_K(θ) = sup {t : vol(K ∩ {⟪y,θ⟫ > t}) > 0}`, a
   formula in the a.e. class of `1_K`, and `supportFunction_eq_of_poBackscatter_eq` recovers `h_K`.
6. `closedBall_admissible`: the hypotheses are satisfiable (unit ball).

## Not attacked

Exact Helmholtz far fields (PO is a high-frequency model, not an exact theorem); the
surface-integral form of the PO amplitude; non-convex obstacles (multiple lit patches,
shadowing); bistatic PO data; quantitative stability; reconstruction from band-limited data or
finitely many `(θ, k)`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology Function
open _root_.Complex
open scoped ENNReal RealInnerProductSpace ComplexConjugate Pointwise

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: slab Fubini -/

section Slab

/-- The unit-thickness slab `{x : |⟪x, θ⟫| ≤ 1/2}` transverse to `θ`. -/
def slab (θ : R3) : Set R3 := {x | |⟪x, θ⟫| ≤ 1 / 2}

theorem measurableSet_slab (θ : R3) : MeasurableSet (slab θ) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem slab_neg (θ : R3) : slab (-θ) = slab θ := by
  ext x; simp [slab, inner_neg_right, abs_neg]

theorem mem_slab_sub_smul_iff {θ : R3} (hθ : ‖θ‖ = 1) (y : R3) (s : ℝ) :
    y - s • θ ∈ slab θ ↔ s ∈ Icc (⟪y, θ⟫ - 1 / 2) (⟪y, θ⟫ + 1 / 2) := by
  have h1 : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  simp only [slab, mem_ofPred_eq, inner_sub_left, inner_smul_left, h1, RCLike.conj_to_real,
    mul_one, abs_le, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Line weight `ι_θ(y, s) = 1_{slab θ}(y - sθ)`; it has unit integral in `s`. -/
def lineWeight (θ y : R3) (s : ℝ) : ℝ := (slab θ).indicator (fun _ => (1 : ℝ)) (y - s • θ)

theorem lineWeight_eq_indicator {θ : R3} (hθ : ‖θ‖ = 1) (y : R3) :
    lineWeight θ y = (Icc (⟪y, θ⟫ - 1 / 2) (⟪y, θ⟫ + 1 / 2)).indicator (fun _ => (1 : ℝ)) := by
  ext s
  by_cases hs : s ∈ Icc (⟪y, θ⟫ - 1 / 2) (⟪y, θ⟫ + 1 / 2)
  · rw [lineWeight, indicator_of_mem hs, indicator_of_mem ((mem_slab_sub_smul_iff hθ y s).mpr hs)]
  · rw [lineWeight, indicator_of_notMem hs,
      indicator_of_notMem (fun h => hs ((mem_slab_sub_smul_iff hθ y s).mp h))]

theorem integral_lineWeight {θ : R3} (hθ : ‖θ‖ = 1) (y : R3) :
    ∫ s : ℝ, lineWeight θ y s = 1 := by
  rw [lineWeight_eq_indicator hθ, integral_indicator measurableSet_Icc, setIntegral_const]
  simp [Real.volume_real_Icc]
  norm_num

theorem measurable_lineWeight (θ : R3) : Measurable (uncurry (lineWeight θ)) :=
  (measurable_const.indicator (measurableSet_slab θ)).comp (by fun_prop)

theorem lineWeight_nonneg (θ y : R3) (s : ℝ) : 0 ≤ lineWeight θ y s :=
  indicator_nonneg (fun _ _ => zero_le_one) _

/-- **Slab Fubini.** For a unit vector `θ` and integrable measurable `g`,
`∫_{ℝ³} g = ∫_{slab θ} ∫_ℝ g(x + sθ) ds dx`: the slab is a unit-thickness copy of `θ^⊥`, so
`∫_{slab θ} F` is the `θ^⊥`-integral of any `F` that is constant along the lines `x + ℝθ`. -/
theorem integral_eq_setIntegral_slab_integral_line {θ : R3} (hθ : ‖θ‖ = 1) {g : R3 → ℂ}
    (hgm : Measurable g) (hg : Integrable g) :
    ∫ y, g y = ∫ x in slab θ, ∫ s : ℝ, g (x + s • θ) := by
  set w : R3 → ℝ → ℂ := fun y s => (lineWeight θ y s : ℂ) * g y
  set F : ℝ → R3 → ℂ := fun s x => (slab θ).indicator (fun x => g (x + s • θ)) x
  have hwm : Measurable (uncurry w) :=
    (measurable_ofReal.comp (measurable_lineWeight θ)).mul (hgm.comp measurable_fst)
  have hnw : ∀ y s, ‖w y s‖ = lineWeight θ y s * ‖g y‖ := fun y s => by
    simp [w, Complex.norm_real, abs_of_nonneg (lineWeight_nonneg θ y s)]
  have hw : Integrable (uncurry w) ((volume : Measure R3).prod (volume : Measure ℝ)) := by
    rw [integrable_prod_iff hwm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · simp only [uncurry_apply_pair, w]
      refine Integrable.mul_const ?_ _
      rw [lineWeight_eq_indicator hθ]
      exact ((integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator
        measurableSet_Icc).ofReal
    · simp only [uncurry_apply_pair, hnw, integral_mul_const, integral_lineWeight hθ, one_mul]
      exact hg.norm
  have hFw : ∀ s x, F s x = w (x + s • θ) s := fun s x => by
    simp only [F, w, lineWeight, add_sub_cancel_right]
    by_cases hx : x ∈ slab θ <;> simp [hx]
  have hFm : Measurable (uncurry F) := by
    have : uncurry F = fun p : ℝ × R3 => uncurry w (p.2 + p.1 • θ, p.1) := by
      ext ⟨s, x⟩; exact hFw s x
    rw [this]; exact hwm.comp (by fun_prop)
  have hF : Integrable (uncurry F) ((volume : Measure ℝ).prod (volume : Measure R3)) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
    · simp only [uncurry_apply_pair, F]
      exact (hg.comp_add_right (s • θ)).indicator (measurableSet_slab θ)
    · have : (fun s => ∫ x, ‖uncurry F (s, x)‖) = fun s => ∫ y, ‖uncurry w (y, s)‖ := by
        ext s
        simp only [uncurry_apply_pair, hFw]
        exact integral_add_right_eq_self (fun y => ‖w y s‖) (s • θ)
      rw [this]
      exact hw.integral_norm_prod_right
  calc ∫ y, g y = ∫ y, ∫ s, w y s := by
        congr 1; ext y; symm
        simp only [w]
        rw [integral_mul_const, integral_complex_ofReal, integral_lineWeight hθ, ofReal_one,
          one_mul]
    _ = ∫ s, ∫ y, w y s := integral_integral_swap hw
    _ = ∫ s, ∫ x, F s x := by
        congr 1; ext s
        simp only [hFw]
        exact (integral_add_right_eq_self (fun y => w y s) (s • θ)).symm
    _ = ∫ x, ∫ s, F s x := integral_integral_swap hF
    _ = ∫ x in slab θ, ∫ s : ℝ, g (x + s • θ) := by
        rw [← integral_indicator (measurableSet_slab θ)]
        congr 1; ext x
        by_cases hx : x ∈ slab θ <;> simp [F, hx]

end Slab

/-! ### Section 2: chords of a convex obstacle along `θ` -/

section Chord

/-- The chord parameters `{s : x + sθ ∈ K}` of the line `x + ℝθ`. -/
def chord (K : Set R3) (θ x : R3) : Set ℝ := {s | x + s • θ ∈ K}

/-- The shadow cylinder `K + ℝθ`: points whose `θ`-line meets `K`. -/
def shadowCyl (K : Set R3) (θ : R3) : Set R3 := {x | (chord K θ x).Nonempty}

/-- Height `⟪y₋, θ⟫` of the entry point `y₋ = x + (inf chord)θ` (first hit along `θ`). -/
def entryHeight (K : Set R3) (θ x : R3) : ℝ := ⟪x, θ⟫ + sInf (chord K θ x)

/-- Height `⟪y₊, θ⟫` of the exit point `y₊ = x + (sup chord)θ` (last hit along `θ`). -/
def exitHeight (K : Set R3) (θ x : R3) : ℝ := ⟪x, θ⟫ + sSup (chord K θ x)

theorem chord_neg (K : Set R3) (θ x : R3) : chord K (-θ) x = -chord K θ x := by
  ext s; simp [chord, smul_neg, neg_smul]

theorem shadowCyl_neg (K : Set R3) (θ : R3) : shadowCyl K (-θ) = shadowCyl K θ := by
  ext x; simp [shadowCyl, chord_neg]

theorem entryHeight_neg (K : Set R3) (θ x : R3) :
    entryHeight K (-θ) x = -exitHeight K θ x := by
  rw [entryHeight, exitHeight, chord_neg, Real.sInf_neg, inner_neg_right]; ring

theorem chord_bddAbove_bddBelow {K : Set R3} (hK : Bornology.IsBounded K) {θ : R3}
    (hθ : ‖θ‖ = 1) (x : R3) : BddAbove (chord K θ x) ∧ BddBelow (chord K θ x) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  have hb : ∀ s ∈ chord K θ x, |s| ≤ R + ‖x‖ := fun s hs => by
    have h1 := mem_closedBall_zero_iff.mp (hR hs)
    have h2 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by
      calc ‖s • θ‖ = ‖(x + s • θ) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + s • θ‖ + ‖x‖ := norm_sub_le _ _
    rw [norm_smul, hθ, mul_one, Real.norm_eq_abs] at h2
    linarith
  exact ⟨⟨R + ‖x‖, fun s hs => (le_abs_self s).trans (hb s hs)⟩,
    ⟨-(R + ‖x‖), fun s hs => by have := hb s hs; rw [abs_le] at this; linarith⟩⟩

theorem isClosed_chord {K : Set R3} (hK : IsClosed K) (θ x : R3) : IsClosed (chord K θ x) :=
  hK.preimage (by fun_prop)

theorem convex_chord {K : Set R3} (hK : Convex ℝ K) (θ x : R3) : Convex ℝ (chord K θ x) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  have h := hK hs₁ hs₂ ha hb hab
  simp only [chord, mem_ofPred_eq, smul_eq_mul] at h ⊢
  convert h using 1
  calc x + (a * s₁ + b * s₂) • θ = (a + b) • x + (a * s₁ + b * s₂) • θ := by
        rw [hab, one_smul]
    _ = a • (x + s₁ • θ) + b • (x + s₂ • θ) := by module

/-- For a compact convex obstacle, every nonempty chord is the closed interval between the entry
and exit parameters. -/
theorem chord_eq_Icc {K : Set R3} (hKc : IsCompact K) (hKv : Convex ℝ K) {θ : R3}
    (hθ : ‖θ‖ = 1) {x : R3} (hx : (chord K θ x).Nonempty) :
    chord K θ x = Icc (sInf (chord K θ x)) (sSup (chord K θ x)) := by
  obtain ⟨hA, hB⟩ := chord_bddAbove_bddBelow hKc.isBounded hθ x
  have hcl := isClosed_chord hKc.isClosed θ x
  ext s
  constructor
  · intro hs; exact ⟨csInf_le hB hs, le_csSup hA hs⟩
  · intro hs
    have hoc := (convex_iff_ordConnected.mp (convex_chord hKv θ x)).out
      (hcl.csInf_mem hx hB) (hcl.csSup_mem hx hA)
    exact hoc hs

theorem shadowCyl_eq_add (K : Set R3) (θ : R3) :
    shadowCyl K θ = K + (fun t : ℝ => t • θ) '' univ := by
  ext x
  simp only [shadowCyl, chord, Set.Nonempty, mem_ofPred_eq, Set.mem_add, mem_image, mem_univ,
    true_and]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨_, hs, _, ⟨-s, rfl⟩, by rw [neg_smul]; abel⟩
  · rintro ⟨y, hy, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨-t, by rw [neg_smul]; simpa [add_assoc] using hy⟩

theorem isClosed_shadowCyl {K : Set R3} (hKc : IsCompact K) (θ : R3) :
    IsClosed (shadowCyl K θ) := by
  rw [shadowCyl_eq_add]
  exact (isClosedMap_smul_left θ _ isClosed_univ).add_left_of_isCompact hKc

theorem measurable_sInf_chord {K : Set R3} (hKc : IsCompact K) {θ : R3} (hθ : ‖θ‖ = 1) :
    Measurable fun x => sInf (chord K θ x) := by
  refine measurable_of_Iic fun c => ?_
  have hset : (fun x => sInf (chord K θ x)) ⁻¹' Iic c =
      (K + (fun t : ℝ => t • θ) '' Ici (-c)) ∪ ((shadowCyl K θ)ᶜ ∩ {_x | 0 ≤ c}) := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_union, Set.mem_add, mem_image, mem_Ici, mem_inter_iff,
      mem_compl_iff, shadowCyl, mem_ofPred_eq]
    by_cases hx : (chord K θ x).Nonempty
    · obtain ⟨_, hB⟩ := chord_bddAbove_bddBelow hKc.isBounded hθ x
      have hmem := (isClosed_chord hKc.isClosed θ x).csInf_mem hx hB
      simp only [hx, not_true_eq_false, false_and, or_false]
      constructor
      · intro h
        exact ⟨_, hmem, _, ⟨-sInf (chord K θ x), by linarith, rfl⟩, by rw [neg_smul]; abel⟩
      · rintro ⟨y, hy, _, ⟨t, ht, rfl⟩, rfl⟩
        have : -t ∈ chord K θ (y + t • θ) := by
          simp only [chord, mem_ofPred_eq, neg_smul]; simpa [add_assoc] using hy
        linarith [csInf_le hB this]
    · have he : chord K θ x = ∅ := not_nonempty_iff_eq_empty.mp hx
      simp only [he, Real.sInf_empty]
      constructor
      · exact fun h => Or.inr ⟨not_nonempty_empty, h⟩
      · rintro (⟨y, hy, _, ⟨t, _, rfl⟩, rfl⟩ | h)
        · exact absurd ⟨-t, by simp only [chord, mem_ofPred_eq, neg_smul]; simpa [add_assoc]
            using hy⟩ hx
        · exact h.2
  rw [hset]
  refine (((isClosedMap_smul_left θ _ isClosed_Ici).add_left_of_isCompact
    hKc).measurableSet).union ?_
  exact (isClosed_shadowCyl hKc θ).measurableSet.compl.inter (MeasurableSet.const _)

theorem measurable_entryHeight {K : Set R3} (hKc : IsCompact K) {θ : R3} (hθ : ‖θ‖ = 1) :
    Measurable (entryHeight K θ) :=
  (measurable_id.inner measurable_const).add (measurable_sInf_chord hKc hθ)

theorem measurable_exitHeight {K : Set R3} (hKc : IsCompact K) {θ : R3} (hθ : ‖θ‖ = 1) :
    Measurable (exitHeight K θ) := by
  have : exitHeight K θ = fun x => -entryHeight K (-θ) x := by
    ext x; rw [entryHeight_neg, neg_neg]
  rw [this]
  exact (measurable_entryHeight hKc (by rw [norm_neg, hθ])).neg

theorem mem_chord_add_smul (K : Set R3) (θ x : R3) (t s : ℝ) :
    s ∈ chord K θ (x + t • θ) ↔ s + t ∈ chord K θ x := by
  simp only [chord, mem_ofPred_eq, add_smul, add_assoc, add_comm (s • θ)]

/-- The entry height is constant along each line `x + ℝθ` that meets `K`, so the physical-optics
integrand below is a function on `θ^⊥` and its slab integral is its `θ^⊥`-integral. -/
theorem entryHeight_add_smul {K : Set R3} (hKc : IsCompact K) {θ : R3} (hθ : ‖θ‖ = 1)
    {x : R3} (hx : x ∈ shadowCyl K θ) (t : ℝ) :
    entryHeight K θ (x + t • θ) = entryHeight K θ x := by
  have h1 : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  have hx' : (chord K θ x).Nonempty := hx
  obtain ⟨_, hB⟩ := chord_bddAbove_bddBelow hKc.isBounded hθ x
  obtain ⟨_, hB'⟩ := chord_bddAbove_bddBelow hKc.isBounded hθ (x + t • θ)
  have hmem := (isClosed_chord hKc.isClosed θ x).csInf_mem hx' hB
  have hne' : (chord K θ (x + t • θ)).Nonempty :=
    ⟨sInf (chord K θ x) - t, (mem_chord_add_smul K θ x t _).mpr (by rwa [sub_add_cancel])⟩
  have key : sInf (chord K θ (x + t • θ)) = sInf (chord K θ x) - t := by
    refine le_antisymm (csInf_le hB' ((mem_chord_add_smul K θ x t _).mpr
      (by rwa [sub_add_cancel]))) (le_csInf hne' fun s hs => ?_)
    have := csInf_le hB ((mem_chord_add_smul K θ x t s).mp hs)
    linarith
  rw [entryHeight, entryHeight, key, inner_add_left, real_inner_smul_left, h1]
  ring

/-- The transverse window `slab θ ∩ shadowCyl K θ` of a bounded obstacle is bounded. -/
theorem slab_inter_shadowCyl_subset {K : Set R3} {R : ℝ} (hR : K ⊆ closedBall 0 R)
    {θ : R3} (hθ : ‖θ‖ = 1) : slab θ ∩ shadowCyl K θ ⊆ closedBall 0 (2 * R + 1) := by
  rintro x ⟨hxs, s, hs⟩
  have hy := mem_closedBall_zero_iff.mp (hR hs)
  have hxs' : |⟪x, θ⟫| ≤ 1 / 2 := hxs
  have h1 : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  have hin : ⟪x + s • θ, θ⟫ = ⟪x, θ⟫ + s := by
    rw [inner_add_left, real_inner_smul_left, h1, mul_one]
  have hcs : |⟪x + s • θ, θ⟫| ≤ R := by
    calc |⟪x + s • θ, θ⟫| ≤ ‖x + s • θ‖ * ‖θ‖ := abs_real_inner_le_norm _ _
      _ ≤ R := by rw [hθ, mul_one]; exact hy
  rw [hin] at hcs
  have hsb : |s| ≤ R + 1 / 2 := by
    rw [abs_le] at hxs' hcs ⊢; constructor <;> linarith
  rw [mem_closedBall_zero_iff]
  calc ‖x‖ = ‖(x + s • θ) - s • θ‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x + s • θ‖ + ‖s • θ‖ := norm_sub_le _ _
    _ ≤ R + (R + 1 / 2) := by
        rw [norm_smul, hθ, mul_one, Real.norm_eq_abs]; exact add_le_add hy hsb
    _ ≤ 2 * R + 1 := by linarith

end Chord

/-! ### Section 3: the physical-optics backscatter amplitude and Bojarski's identity -/

section Bojarski

/-- **Kirchhoff physical-optics backscatter amplitude** `A_PO(-θ, θ; k)` of a sound-soft obstacle
`K` under the incident plane wave `e^{ik⟪x,θ⟫}`. Physical optics puts `∂ₙu = 2∂ₙuⁱ` on the lit
side `{⟪n, θ⟫ < 0}` and `0` on the shadow side, so
`A_PO(-θ, θ; k) = -(ik / 2π) ∫_{lit} ⟪θ, n⟫ e^{2ik⟪y,θ⟫} dS(y)`.
On the lit side of a convex body `-⟪θ, n⟫ dS` is the projected area element `dp` on `θ^⊥`, and the
lit point over `p` is the entry point `y₋(p)`; this definition is that projected form,
`(ik / 2π) ∫_{θ^⊥ ∩ (K + ℝθ)} e^{2ik⟪y₋(p), θ⟫} dp`, with the `θ^⊥`-integral of the line-constant
integrand written as an integral over the unit slab (`integral_eq_setIntegral_slab_integral_line`).
-/
def poBackscatter (K : Set R3) (θ : R3) (k : ℝ) : ℂ :=
  (I * k / (2 * Real.pi)) *
    ∫ x in slab θ ∩ shadowCyl K θ, exp (2 * I * k * entryHeight K θ x)

/-- `conj A_PO(θ, -θ; k)` is the exit-point (shadow-side) integral. -/
theorem conj_poBackscatter_neg (K : Set R3) (θ : R3) (k : ℝ) :
    conj (poBackscatter K (-θ) k) = -(I * k / (2 * Real.pi)) *
      ∫ x in slab θ ∩ shadowCyl K θ, exp (2 * I * k * exitHeight K θ x) := by
  rw [poBackscatter, slab_neg, shadowCyl_neg, map_mul, ← integral_conj]
  congr 1
  · simp [map_div₀, conj_ofReal, map_ofNat]; ring
  · congr 1; ext x
    rw [← exp_conj, entryHeight_neg]
    simp [map_mul, conj_ofReal, map_ofNat]

/-- The line integral of the obstacle's plane-wave phase along `x + ℝθ`. -/
theorem integral_line_indicator_exp {K : Set R3} (hKc : IsCompact K) (hKv : Convex ℝ K)
    {θ : R3} (hθ : ‖θ‖ = 1) {k : ℝ} (hk : k ≠ 0) (x : R3) :
    ∫ s : ℝ, K.indicator (fun y => exp (2 * I * k * ⟪y, θ⟫)) (x + s • θ) =
      (shadowCyl K θ).indicator (fun x => (exp (2 * I * k * exitHeight K θ x) -
        exp (2 * I * k * entryHeight K θ x)) / (2 * I * k)) x := by
  have h1 : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  have hline : (fun s : ℝ => K.indicator (fun y => exp (2 * I * k * ⟪y, θ⟫)) (x + s • θ)) =
      (chord K θ x).indicator (fun s => exp (2 * I * k * ⟪x, θ⟫) * exp ((2 * I * k) * s)) := by
    ext s
    by_cases hs : s ∈ chord K θ x
    · rw [indicator_of_mem hs, indicator_of_mem (show x + s • θ ∈ K from hs), ← Complex.exp_add,
        inner_add_left, real_inner_smul_left, h1, mul_one]
      congr 1; push_cast; ring
    · rw [indicator_of_notMem hs, indicator_of_notMem (show x + s • θ ∉ K from hs)]
  rw [hline]
  by_cases hx : (chord K θ x).Nonempty
  · have hx' : x ∈ shadowCyl K θ := hx
    rw [indicator_of_mem hx', chord_eq_Icc hKc hKv hθ hx,
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le]
    · have hc : (2 * I * k : ℂ) ≠ 0 := by
        simp [hk, Complex.I_ne_zero]
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, exitHeight,
        entryHeight]
      rw [mul_div_assoc', mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> congr 1 <;> push_cast <;> ring
    · obtain ⟨hA, hB⟩ := chord_bddAbove_bddBelow hKc.isBounded hθ x
      exact (csInf_le hB hx.some_mem).trans (le_csSup hA hx.some_mem)
  · have he : chord K θ x = ∅ := not_nonempty_iff_eq_empty.mp hx
    have hx' : x ∉ shadowCyl K θ := hx
    rw [he, indicator_empty, indicator_of_notMem hx', integral_zero]

/-- **Bojarski identity in the physical-optics model.** For a compact convex sound-soft obstacle
`K`, a unit direction `θ` and `k ≠ 0`,
`A_PO(-θ, θ; k) + conj A_PO(θ, -θ; k) = (k² / π) ∫_K e^{2ik⟪y, θ⟫} dy`. -/
theorem poBackscatter_add_conj_neg {K : Set R3} (hKc : IsCompact K) (hKv : Convex ℝ K)
    {θ : R3} (hθ : ‖θ‖ = 1) {k : ℝ} (hk : k ≠ 0) :
    poBackscatter K θ k + conj (poBackscatter K (-θ) k) =
      ((k : ℂ) ^ 2 / Real.pi) * ∫ y in K, exp (2 * I * k * ⟪y, θ⟫) := by
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  have hW : MeasurableSet (slab θ ∩ shadowCyl K θ) :=
    (measurableSet_slab θ).inter (isClosed_shadowCyl hKc θ).measurableSet
  have hWfin : volume (slab θ ∩ shadowCyl K θ) ≠ ∞ :=
    ((measure_mono (slab_inter_shadowCyl_subset hR hθ)).trans_lt measure_closedBall_lt_top).ne
  have hint : ∀ h : R3 → ℝ, Measurable h →
      IntegrableOn (fun x => exp (2 * I * k * h x)) (slab θ ∩ shadowCyl K θ) := by
    intro h hh
    refine Measure.integrableOn_of_bounded (M := 1) hWfin ?_ (Eventually.of_forall fun x => ?_)
    · exact (Complex.measurable_exp.comp (measurable_const.mul
        (measurable_ofReal.comp hh))).aestronglyMeasurable
    · rw [show (2 * I * k * h x : ℂ) = ((2 * k * h x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have hgm : Measurable (K.indicator fun y : R3 => exp (2 * I * k * ⟪y, θ⟫)) :=
    (Complex.measurable_exp.comp (measurable_const.mul (measurable_ofReal.comp
      (measurable_id.inner measurable_const)))).indicator hKc.isClosed.measurableSet
  have hg : Integrable (K.indicator fun y : R3 => exp (2 * I * k * ⟪y, θ⟫)) := by
    refine (Measure.integrableOn_of_bounded (M := 1) (hKc.measure_lt_top.ne)
      ?_ (Eventually.of_forall fun y => ?_)).integrable_indicator hKc.isClosed.measurableSet
    · exact (Complex.measurable_exp.comp (measurable_const.mul (measurable_ofReal.comp
        (measurable_id.inner measurable_const)))).aestronglyMeasurable
    · rw [show (2 * I * k * ⟪y, θ⟫ : ℂ) = ((2 * k * ⟪y, θ⟫ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have hK : ∫ y in K, exp (2 * I * k * ⟪y, θ⟫) =
      ((∫ x in slab θ ∩ shadowCyl K θ, exp (2 * I * k * exitHeight K θ x)) -
        ∫ x in slab θ ∩ shadowCyl K θ, exp (2 * I * k * entryHeight K θ x)) / (2 * I * k) := by
    rw [← integral_indicator hKc.isClosed.measurableSet,
      integral_eq_setIntegral_slab_integral_line hθ hgm hg]
    simp_rw [integral_line_indicator_exp hKc hKv hθ hk]
    rw [setIntegral_indicator (isClosed_shadowCyl hKc θ).measurableSet, integral_div,
      integral_sub (hint _ (measurable_exitHeight hKc hθ)) (hint _ (measurable_entryHeight hKc hθ))]
  rw [conj_poBackscatter_neg, hK, poBackscatter]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Bojarski identity, Fourier form.** The symmetrised physical-optics backscatter data are the
Fourier transform of the obstacle's indicator on the sphere of radius `k / π`:
`A_PO(-θ, θ; k) + conj A_PO(θ, -θ; k) = (k² / π) 𝓕(1_K)(-(k / π) θ)`. -/
theorem poBackscatter_add_conj_neg_eq_fourier {K : Set R3} (hKc : IsCompact K)
    (hKv : Convex ℝ K) {θ : R3} (hθ : ‖θ‖ = 1) {k : ℝ} (hk : k ≠ 0) :
    poBackscatter K θ k + conj (poBackscatter K (-θ) k) =
      ((k : ℂ) ^ 2 / Real.pi) * 𝓕 (K.indicator fun _ => (1 : ℂ)) (-(k / Real.pi) • θ) := by
  rw [poBackscatter_add_conj_neg hKc hKv hθ hk, Real.fourier_eq]
  congr 1
  rw [← integral_indicator hKc.isClosed.measurableSet]
  congr 1; ext y
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy, indicator_of_mem hy, Circle.smul_def, smul_eq_mul, mul_one,
      Real.fourierChar_apply]
    congr 1
    rw [inner_smul_right]
    push_cast
    field_simp
  · simp [hy]

end Bojarski

/-! ### Section 4: shape recovery -/

section Recovery

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

theorem integrable_indicator_one {K : Set R3} (hKc : IsCompact K) :
    Integrable (K.indicator fun _ => (1 : ℂ)) :=
  (integrableOn_const hKc.measure_lt_top.ne).integrable_indicator hKc.isClosed.measurableSet

theorem memLp_two_indicator_one {K : Set R3} (hKc : IsCompact K) :
    MemLp (K.indicator fun _ => (1 : ℂ)) 2 :=
  memLp_indicator_const 2 hKc.isClosed.measurableSet.nullMeasurableSet 1
    (Or.inr hKc.measure_lt_top.ne)

theorem norm_inv_norm_smul {ξ : R3} (hξ : ξ ≠ 0) : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]

/-- Two compact sets with the same indicator Fourier transform off the origin have a.e. equal
indicators. -/
theorem indicator_ae_eq_of_fourier_eq {K₁ K₂ : Set R3} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hF : ∀ ξ : R3, ξ ≠ 0 →
      𝓕 (K₁.indicator fun _ => (1 : ℂ)) ξ = 𝓕 (K₂.indicator fun _ => (1 : ℂ)) ξ) :
    (K₁.indicator fun _ => (1 : ℂ)) =ᵐ[volume] K₂.indicator fun _ => (1 : ℂ) := by
  have h1L := memLp_two_indicator_one hK₁
  have h2L := memLp_two_indicator_one hK₂
  have hne : ∀ᵐ ξ : R3, ξ ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  have hLp_fourier_eq : (𝓕 (h1L.toLp (K₁.indicator fun _ => (1 : ℂ))) : L2R 3) =
      𝓕 (h2L.toLp (K₂.indicator fun _ => (1 : ℂ))) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd (d := 3) (integrable_indicator_one hK₁) h1L,
      fourier_ae_eq_L2_Rd (d := 3) (integrable_indicator_one hK₂) h2L, hne] with ξ h1 h2 h0
    rw [← h1, ← h2, hF ξ h0]
  have hLp_eq : h1L.toLp (K₁.indicator fun _ => (1 : ℂ)) =
      h2L.toLp (K₂.indicator fun _ => (1 : ℂ)) :=
    (Lp.fourierTransformₗᵢ (Rd 3) ℂ).injective hLp_fourier_eq
  filter_upwards [h1L.coeFn_toLp, h2L.coeFn_toLp, Lp.ext_iff.mp hLp_eq] with x hx1 hx2 hxeq
  rw [← hx1, ← hx2, hxeq]

/-- **Indicator recovery.** Two compact convex obstacles with the same physical-optics backscatter
data `A_PO(-θ, θ; k)` for every unit `θ` and every `k > 0` have a.e. equal indicators. -/
theorem indicator_ae_eq_of_poBackscatter_eq {K₁ K₂ : Set R3} (hK₁ : IsCompact K₁)
    (hv₁ : Convex ℝ K₁) (hK₂ : IsCompact K₂) (hv₂ : Convex ℝ K₂)
    (hdata : ∀ θ : R3, ‖θ‖ = 1 → ∀ k : ℝ, 0 < k → poBackscatter K₁ θ k = poBackscatter K₂ θ k) :
    (K₁.indicator fun _ => (1 : ℂ)) =ᵐ[volume] K₂.indicator fun _ => (1 : ℂ) := by
  refine indicator_ae_eq_of_fourier_eq hK₁ hK₂ fun ξ hξ => ?_
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set θ : R3 := -(‖ξ‖⁻¹ • ξ)
  have hθ : ‖θ‖ = 1 := by rw [norm_neg, norm_inv_norm_smul hξ]
  have hθ' : ‖-θ‖ = 1 := by rw [norm_neg, hθ]
  set k : ℝ := Real.pi * ‖ξ‖
  have hk : 0 < k := by positivity
  have hξeq : -(k / Real.pi) • θ = ξ := by
    simp only [θ, k, smul_neg, smul_smul]
    rw [mul_div_cancel_left₀ _ Real.pi_ne_zero, neg_mul, mul_inv_cancel₀ hn.ne', neg_smul,
      one_smul, neg_neg]
  have e₁ := poBackscatter_add_conj_neg_eq_fourier hK₁ hv₁ hθ hk.ne'
  have e₂ := poBackscatter_add_conj_neg_eq_fourier hK₂ hv₂ hθ hk.ne'
  rw [hdata θ hθ k hk, hdata (-θ) hθ' k hk, e₂, hξeq] at e₁
  have hc : ((k : ℂ) ^ 2 / Real.pi) ≠ 0 := by
    have : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    positivity
  exact (mul_left_cancel₀ hc e₁).symm

/-- A closed convex body is contained in any closed set whose indicator agrees with its own a.e. -/
theorem subset_of_indicator_ae_eq {K₁ K₂ : Set R3} (hv₁ : Convex ℝ K₁) (hc₁ : IsClosed K₁)
    (hi₁ : (interior K₁).Nonempty) (hc₂ : IsClosed K₂)
    (h : (K₁.indicator fun _ => (1 : ℂ)) =ᵐ[volume] K₂.indicator fun _ => (1 : ℂ)) :
    K₁ ⊆ K₂ := by
  have hint : interior K₁ ⊆ K₂ := by
    intro y hy
    by_contra hy₂
    have hU : IsOpen (interior K₁ ∩ K₂ᶜ) := isOpen_interior.inter hc₂.isOpen_compl
    have hpos : 0 < volume (interior K₁ ∩ K₂ᶜ) := hU.measure_pos volume ⟨y, hy, hy₂⟩
    have hnull : volume {x | (K₁.indicator fun _ => (1 : ℂ)) x ≠
        K₂.indicator (fun _ => (1 : ℂ)) x} = 0 := ae_iff.mp h
    refine hpos.ne' (measure_mono_null (fun x hx => ?_) hnull)
    simp [indicator_of_mem (interior_subset hx.1), indicator_of_notMem hx.2]
  calc K₁ = closure K₁ := hc₁.closure_eq.symm
    _ = closure (interior K₁) := (hv₁.closure_interior_eq_closure_of_nonempty_interior hi₁).symm
    _ ⊆ K₂ := closure_minimal hint hc₂

/-- **Shape uniqueness.** Two compact convex obstacles with nonempty interior and the same
physical-optics backscatter data for every unit `θ` and every `k > 0` coincide. -/
theorem eq_of_poBackscatter_eq {K₁ K₂ : Set R3} (hK₁ : IsCompact K₁) (hv₁ : Convex ℝ K₁)
    (hi₁ : (interior K₁).Nonempty) (hK₂ : IsCompact K₂) (hv₂ : Convex ℝ K₂)
    (hi₂ : (interior K₂).Nonempty)
    (hdata : ∀ θ : R3, ‖θ‖ = 1 → ∀ k : ℝ, 0 < k → poBackscatter K₁ θ k = poBackscatter K₂ θ k) :
    K₁ = K₂ := by
  have h := indicator_ae_eq_of_poBackscatter_eq hK₁ hv₁ hK₂ hv₂ hdata
  exact (subset_of_indicator_ae_eq hv₁ hK₁.isClosed hi₁ hK₂.isClosed h).antisymm
    (subset_of_indicator_ae_eq hv₂ hK₂.isClosed hi₂ hK₁.isClosed h.symm)

/-- The support function `h_K(θ) = sup_{y ∈ K} ⟪y, θ⟫`. -/
def supportFunction (K : Set R3) (θ : R3) : ℝ := sSup ((fun y => ⟪y, θ⟫) '' K)

/-- **Support function from the indicator's a.e. class.** For a compact convex body with nonempty
interior, `h_K(θ) = sup {t : vol(K ∩ {⟪y, θ⟫ > t}) > 0}`; the right side only sees `1_K` a.e. -/
theorem supportFunction_eq_sSup_volume_pos {K : Set R3} (hKc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (θ : R3) :
    supportFunction K θ = sSup {t : ℝ | 0 < volume (K ∩ {y | t < ⟪y, θ⟫})} := by
  have hne : K.Nonempty := hi.mono interior_subset
  obtain ⟨y₀, hy₀, hmax⟩ := hKc.exists_isMaxOn hne
    (continuous_id.inner continuous_const : Continuous fun y : R3 => ⟪y, θ⟫).continuousOn
  have hsup : supportFunction K θ = ⟪y₀, θ⟫ := by
    refine le_antisymm (csSup_le (hne.image _) ?_) (le_csSup ?_ ⟨y₀, hy₀, rfl⟩)
    · rintro _ ⟨y, hy, rfl⟩; exact hmax hy
    · exact ⟨⟪y₀, θ⟫, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  have hset : {t : ℝ | 0 < volume (K ∩ {y | t < ⟪y, θ⟫})} = Iio ⟪y₀, θ⟫ := by
    ext t
    simp only [mem_ofPred_eq, mem_Iio]
    constructor
    · intro h
      by_contra ht
      replace ht := not_lt.mp ht
      have : K ∩ {y | t < ⟪y, θ⟫} = ∅ := by
        ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
          not_lt]
        exact fun hy => (hmax hy).trans ht
      rw [this, measure_empty] at h
      exact lt_irrefl _ h
    · intro ht
      have hU : IsOpen {y : R3 | t < ⟪y, θ⟫} := isOpen_lt continuous_const (by fun_prop)
      have hcl : y₀ ∈ closure (interior K) := by
        rw [hv.closure_interior_eq_closure_of_nonempty_interior hi]; exact subset_closure hy₀
      obtain ⟨z, hzU, hz⟩ := (_root_.mem_closure_iff.mp hcl) _ hU ht
      refine lt_of_lt_of_le ((isOpen_interior.inter hU).measure_pos volume ⟨z, hz, hzU⟩) ?_
      exact measure_mono (inter_subset_inter_left _ interior_subset)
  rw [hsup, hset, csSup_Iio]

/-- **Support-function recovery.** Same physical-optics data ⇒ same support function in every
direction (via the a.e. formula `supportFunction_eq_sSup_volume_pos`). -/
theorem supportFunction_eq_of_poBackscatter_eq {K₁ K₂ : Set R3} (hK₁ : IsCompact K₁)
    (hv₁ : Convex ℝ K₁) (hi₁ : (interior K₁).Nonempty) (hK₂ : IsCompact K₂)
    (hv₂ : Convex ℝ K₂) (hi₂ : (interior K₂).Nonempty)
    (hdata : ∀ θ : R3, ‖θ‖ = 1 → ∀ k : ℝ, 0 < k → poBackscatter K₁ θ k = poBackscatter K₂ θ k)
    (θ : R3) : supportFunction K₁ θ = supportFunction K₂ θ := by
  rw [eq_of_poBackscatter_eq hK₁ hv₁ hi₁ hK₂ hv₂ hi₂ hdata]

/-- **Non-vacuity.** The unit ball is an admissible obstacle (compact, convex, nonempty interior),
so the Bojarski identity applies to it with a nonzero right side at `k → 0`-independent volume. -/
theorem closedBall_admissible :
    IsCompact (closedBall (0 : R3) 1) ∧ Convex ℝ (closedBall (0 : R3) 1) ∧
      (interior (closedBall (0 : R3) 1)).Nonempty :=
  ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    ⟨0, by rw [interior_closedBall 0 one_ne_zero]; exact mem_ball_self one_pos⟩⟩

end Recovery

end MathlibExt.Analysis.Scattering.InverseObstacleKirchhoffShapeTomography3D
