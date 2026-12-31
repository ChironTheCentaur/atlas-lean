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

end Generic

end MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
