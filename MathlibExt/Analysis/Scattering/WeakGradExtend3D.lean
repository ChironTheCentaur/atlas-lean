/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KillingWeakRegularity3D

/-!
# Extending a weak gradient by zero (tensor rigidity, end theorem, fromCap step 3b)

A field that has a weak gradient on an open `U` and vanishes, with its gradient, off a compact
`K ⊆ U`, has the same weak gradient on every set, in particular on the whole ball. The test
function `ψ` is replaced by `ψ f` for a smooth `f` equal to `1` near `K` with compact support in
`U`; on `K` nothing changes, and off `K` both integrands vanish.

* `exists_cutoff_one_near`: the smooth `f` (from Mathlib's `exists_contDiff_support_eq_eq_one_iff`).
* `HasWeakGradOn.of_vanish_off`: the extension.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeakGradExtend3D

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A smooth cutoff equal to `1` near a compact `K` inside an open `U`.** -/
theorem exists_cutoff_one_near {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hf, -, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hts : tsupport f ⊆ cthickening δ K := by
    rw [tsupport, hs]; exact closure_thickening_subset_cthickening δ K
  refine ⟨f, hf, ?_, hts.trans hsub, fun x hx => ?_⟩
  · exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport f) hts
  · have hn : thickening (δ / 2) K ∈ 𝓝 x :=
      isOpen_thickening.mem_nhds (self_subset_thickening (half_pos hδ) K hx)
    filter_upwards [hn] with y hy
    exact (h1 y).1 (thickening_subset_cthickening _ _ hy)

variable [MeasurableSpace E] [BorelSpace E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Extension by zero.** A weak gradient on the open `U` of a field that vanishes, with its
gradient, off a compact `K ⊆ U` is a weak gradient on every set `W`. -/
theorem HasWeakGradOn.of_vanish_off {w : E → V} {G : E → E →L[ℝ] V} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hw : ∀ z ∉ K, w z = 0)
    (hG : ∀ z ∉ K, G z = 0) (h : HasWeakGradOn w G U) (W : Set E) : HasWeakGradOn w G W := by
  intro ψ hψ hψc _ u
  obtain ⟨f, hf, hfc, hfU, h1⟩ := exists_cutoff_one_near hK hU hKU
  have hφ : ContDiff ℝ ∞ (ψ * f) := hψ.mul hf
  have hφc : HasCompactSupport (ψ * f) := hfc.mul_left
  have hφs : tsupport (ψ * f) ⊆ U := (tsupport_mul_subset_right).trans hfU
  have e := h (ψ * f) hφ hφc hφs u
  have hint : ∀ x, fderiv ℝ (ψ * f) x u • w x = fderiv ℝ ψ x u • w x := by
    intro x
    by_cases hx : x ∈ K
    · have hfx : f x = 1 := (h1 x hx).self_of_nhds
      have hdf : fderiv ℝ f x = 0 := by
        rw [(h1 x hx).fderiv_eq]; exact fderiv_const_apply _
      have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      rw [fderiv_mul ((hψ.of_le hd1).differentiable one_ne_zero x)
        ((hf.of_le hd1).differentiable one_ne_zero x), hfx, hdf]
      simp
    · simp [hw x hx]
  have hint2 : ∀ x, (ψ * f) x • G x u = ψ x • G x u := by
    intro x
    by_cases hx : x ∈ K
    · simp [(h1 x hx).self_of_nhds]
    · simp [hG x hx]
  simp only [hint, hint2] at e
  exact e

/-- **A weak gradient vanishes where the field does.** If `w` has the weak gradient `G` on `U`
and `w = 0` a.e. on an open `W ⊆ U`, then `G = 0` a.e. on `W` (for `G` locally integrable on
`W`). -/
theorem HasWeakGradOn.ae_zero_of_ae_zero [CompleteSpace V] {w : E → V} {G : E → E →L[ℝ] V}
    {U W : Set E} (h : HasWeakGradOn w G U) (hW : IsOpen W) (hWU : W ⊆ U)
    (hG : LocallyIntegrableOn G W) (hw : ∀ᵐ z ∂volume, z ∈ W → w z = 0) :
    ∀ᵐ z ∂volume, z ∈ W → G z = 0 := by
  refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG fun ψ hψ hψc hψs => ?_
  have hint : Integrable fun x => ψ x • G x :=
    integrable_smul_of_tsupport hψ.continuous hψc hψs hG
  ext u
  rw [ContinuousLinearMap.integral_apply hint u, zero_apply]
  simp only [smul_apply]
  have e := h ψ hψ hψc (hψs.trans hWU) u
  have h0 : ∫ x, fderiv ℝ ψ x u • w x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hw] with x hx
    by_cases hxW : x ∈ W
    · simp [hx hxW]
    · have : x ∉ tsupport ψ := fun h' => hxW (hψs h')
      simp [fderiv_of_notMem_tsupport ℝ this]
  rw [h0] at e
  exact neg_eq_zero.1 e.symm

end MathlibExt.Analysis.Scattering.WeakGradExtend3D
