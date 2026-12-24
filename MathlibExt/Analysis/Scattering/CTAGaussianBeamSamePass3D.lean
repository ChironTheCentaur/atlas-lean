/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D

/-!
# Same-pass charts agree (DKLS gluing, piece G1)

For Gaussian beams along self-crossing geodesics (Dos Santos Ferreira–Kurylev–Lassas–Salo 2016,
Sec. 3–4) the geodesic is cut into short pieces `I_j`, each with its own inverse tube chart
`(Θ_j, V_j)` of the **same** tube chart `Φ`, and the beam is the sum of the cut beams. The cut-off
derivatives cancel where two pieces overlap because there the two charts are the same map. This
file proves that fact.

If `(Θ₁, V₁)` and `(Θ₂, V₂)` are `TubeInverseChart`s of one `Φ` on `[a₁, b₁] × [-δ₁, δ₁]` and
`[a₂, b₂] × [-δ₂, δ₂]`, then for `t ∈ (a₁, b₁) ∩ (a₂, b₂)` and `|s| < min δ₁ δ₂`, near `Φ(t, s)`
both `V₁` and `V₂` hold and `Θ₁ = Θ₂`. Proof: `Θ₁` is continuous at `Φ(t, s)` and sends it to
`(t, s)`, an interior point of both boxes; for `y` nearby, `Θ₁ y` is in the second box, so
`Θ₂ y = Θ₂ (Φ (Θ₁ y)) = Θ₁ y`.

No injectivity of `Φ` beyond the two boxes is used, so the statement holds at a self-crossing of
the geodesic as long as `t` is the parameter of the **same pass** in both pieces.

## Main results

* `TubeInverseChart.eventually_eq`: the two charts agree near `Φ(t, s)`.
* `TubeInverseChart.cutW_eventuallyEq`: hence so do the cut-off transverse profiles.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.TubeInverseChart

open Set Filter Topology
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)

variable {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2}
  {a₁ b₁ δ₁ C₁ D₁ : ℝ} {β₁ : ℝ → ℝ} {Θ₁ : R2 → ℝ × ℝ} {V₁ : Set R2}
  {a₂ b₂ δ₂ C₂ D₂ : ℝ} {β₂ : ℝ → ℝ} {Θ₂ : R2 → ℝ × ℝ} {V₂ : Set R2}

/-- **Same-pass lemma.** Two inverse tube charts of the same `Φ` agree near `Φ(t, s)` when `t`
is interior to both parameter intervals and `|s|` is below both widths. -/
theorem eventually_eq
    (h₁ : TubeInverseChart μ Φ a₁ b₁ δ₁ C₁ D₁ β₁ Θ₁ V₁)
    (h₂ : TubeInverseChart μ Φ a₂ b₂ δ₂ C₂ D₂ β₂ Θ₂ V₂) {t s : ℝ}
    (ht₁ : t ∈ Ioo a₁ b₁) (ht₂ : t ∈ Ioo a₂ b₂) (hs₁ : |s| < δ₁) (hs₂ : |s| < δ₂) :
    ∀ᶠ y in 𝓝 (Φ (t, s)), y ∈ V₁ ∧ y ∈ V₂ ∧ Θ₁ y = Θ₂ y := by
  have hbox₁ : (t, s) ∈ Icc a₁ b₁ ×ˢ Icc (-δ₁) δ₁ :=
    ⟨Ioo_subset_Icc_self ht₁, (abs_le.mp hs₁.le).1, (abs_le.mp hs₁.le).2⟩
  have hbox₂ : (t, s) ∈ Icc a₂ b₂ ×ˢ Icc (-δ₂) δ₂ :=
    ⟨Ioo_subset_Icc_self ht₂, (abs_le.mp hs₂.le).1, (abs_le.mp hs₂.le).2⟩
  have hV₁ : Φ (t, s) ∈ V₁ := h₁.image_subset ⟨(t, s), hbox₁, rfl⟩
  have hV₂ : Φ (t, s) ∈ V₂ := h₂.image_subset ⟨(t, s), hbox₂, rfl⟩
  have hcont : ContinuousAt Θ₁ (Φ (t, s)) :=
    (h₁.contDiffOn.continuousOn).continuousAt (h₁.isOpen.mem_nhds hV₁)
  have hΘ : Θ₁ (Φ (t, s)) = (t, s) := h₁.left_inv _ hbox₁
  set B : Set (ℝ × ℝ) := (Ioo a₁ b₁ ∩ Ioo a₂ b₂) ×ˢ (Ioo (-δ₁) δ₁ ∩ Ioo (-δ₂) δ₂)
  have hBo : IsOpen B := (isOpen_Ioo.inter isOpen_Ioo).prod (isOpen_Ioo.inter isOpen_Ioo)
  have hB : Θ₁ (Φ (t, s)) ∈ B := by
    rw [hΘ]
    exact ⟨⟨ht₁, ht₂⟩, ⟨abs_lt.mp hs₁, abs_lt.mp hs₂⟩⟩
  have hpre : ∀ᶠ y in 𝓝 (Φ (t, s)), Θ₁ y ∈ B := hcont.preimage_mem_nhds (hBo.mem_nhds hB)
  filter_upwards [hpre, h₁.isOpen.mem_nhds hV₁, h₂.isOpen.mem_nhds hV₂] with y hy hy₁ hy₂
  refine ⟨hy₁, hy₂, ?_⟩
  have hy2box : Θ₁ y ∈ Icc a₂ b₂ ×ˢ Icc (-δ₂) δ₂ :=
    ⟨Ioo_subset_Icc_self hy.1.2, Ioo_subset_Icc_self hy.2.2⟩
  calc Θ₁ y = Θ₂ (Φ (Θ₁ y)) := (h₂.left_inv _ hy2box).symm
    _ = Θ₂ y := by rw [h₁.right_inv y hy₁]

/-- The cut-off transverse profiles of two same-pass charts agree near `Φ(t, s)`. -/
theorem cutW_eventuallyEq
    (h₁ : TubeInverseChart μ Φ a₁ b₁ δ₁ C₁ D₁ β₁ Θ₁ V₁)
    (h₂ : TubeInverseChart μ Φ a₂ b₂ δ₂ C₂ D₂ β₂ Θ₂ V₂) {t s : ℝ}
    (ht₁ : t ∈ Ioo a₁ b₁) (ht₂ : t ∈ Ioo a₂ b₂) (hs₁ : |s| < δ₁) (hs₂ : |s| < δ₂)
    (τ : ℝ) (H : ℝ → ℂ) (χ : ℝ → ℝ) (A : ℝ → ℂ) :
    cutW τ H χ A Θ₁ V₁ =ᶠ[𝓝 (Φ (t, s))] cutW τ H χ A Θ₂ V₂ := by
  filter_upwards [h₁.eventually_eq h₂ ht₁ ht₂ hs₁ hs₂] with y ⟨hy₁, hy₂, hΘ⟩
  simp only [cutW, hy₁, hy₂, ↓reduceIte, hΘ]

end MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.TubeInverseChart
