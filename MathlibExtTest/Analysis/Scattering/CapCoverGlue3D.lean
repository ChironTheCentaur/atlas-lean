/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverGlue3D
import MathlibExt.Analysis.Scattering.ShellRestCurved3D

/-!
# Tests for `CapCoverGlue3D`: axiom guards and curved/flat `exists_kof` wiring check

Confirms that `CapCoverGlue3D.glue_caps` matches the exact `Kof` export of
`ShellRestCurved3D.exists_kof` with zero non-standard axioms.
-/

namespace MathlibExtTest.CapCoverGlue3D

open Set MeasureTheory
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D)
open MathlibExt.Analysis.Scattering.UCOnTau3D (shellXt)
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D (Omega)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D (ShellData)
open MathlibExt.Analysis.Scattering.CapCoverGeom3D (pieceOf)
open MathlibExt.Analysis.Scattering.CapCoverDepth3D (depth)
open MathlibExt.Analysis.Scattering.CapCoverSplit3D (caps)
open MathlibExt.Analysis.Scattering.CapCoverGlue3D
open MathlibExt.Analysis.Scattering.ShellRestCurved3D (colC levC exists_kof)
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)

/-- **Wiring check**: `CapCoverGlue3D.glue_caps` directly consumes the `Kof` family produced by
`ShellRestCurved3D.exists_kof` for any curved smooth `C⁴` convex metric `G`. -/
theorem glue_caps_of_exists_kof (sc : ShellClassBridge3D.ShellScalings) {G : Form3D}
    (hGm : ThinCapDefs3D.SmoothMetric G) (hG : ContDiff ℝ 4 G) {τlo r₁ r₀ R R₀ κ : ℝ}
    (hτ : 0 < τlo) (hτ₁ : τlo ≤ r₁) (h0 : 0 ≤ R₀) (hR : R₀ < R) (hκ : 0 < κ)
    (hconv : ∀ z : E3, r₁ ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ ShellConvexExtension3D.sphereForm G z v)
    (D : ShellData R G) (hDR₀ : D.R₀ = R₀) :
    ∃ d > 0, ∃ Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass,
      (∀ m, 0 < ηcap Kof d r₁ D.R₀ R sc.l₂ m) ∧
      ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → ∀ η, 0 < η → η ≤ ηcap Kof d r₁ D.R₀ R sc.l₂ m →
        ∀ σ, (∃ x ∈ levC D r₀, x.1 ≤ σ) →
        (∀ p, (σ, p) ∈ levC D r₀ →
          σ ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m) →
        ∀ g : E3 → Sym6,
        (∀ᵐ z ∂volume, z ∉ D.Mset → g z = 0) →
        (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0) →
        (∀ c ∈ caps (Kof := Kof) G τlo D.R₀ R m η σ,
          ∃ u, D.bdry u ∧ (∀ᵐ z ∂volume, z ∈ pieceOf c → g z = D.ds u z) ∧
            ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ ∩ pieceOf c → u z = 0) →
        ∃ v₂, D.bdry v₂ ∧
          (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) (σ - depth d r₁ D.R₀ R sc.l₂ m η) →
            g z = D.ds v₂ z) ∧
          ∀ᵐ z ∂volume, z ∈ colC D σ → v₂ z = 0 := by
  obtain ⟨d, hd0, _, _, _, _, _, Kof, hK⟩ :=
    exists_kof sc hG hGm (hτ.trans_le hτ₁) (h0.trans_lt hR) hκ hconv
  refine ⟨d, hd0, Kof,
    fun m => ηcap_pos Kof hd0 (hτ.trans_le hτ₁) (hDR₀ ▸ hR) sc.l₂_pos m, ?_⟩
  exact glue_caps hGm D (fun _ => sdiff_subset) hd0 hτ hτ₁ sc.l₂_pos fun m hm hroom => by
    obtain ⟨-, -, -, -, h5, -, -, h8, h9, -, h11⟩ := hK m hm hroom
    exact ⟨h5, h8, h9, h11⟩

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverGlue3D.shellBdry_finset_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shellBdry_finset_sum

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverGlue3D.finset_sum_cutE_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finset_sum_cutE_eq

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverGlue3D.exists_pou_coneP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_pou_coneP

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverGlue3D.glue_cone_layer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glue_cone_layer

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverGlue3D.ηcap_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ηcap_pos

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverGlue3D.glue_caps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glue_caps

/--
info: 'MathlibExtTest.CapCoverGlue3D.glue_caps_of_exists_kof' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glue_caps_of_exists_kof

end MathlibExtTest.CapCoverGlue3D
