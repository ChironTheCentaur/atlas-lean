/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapDefs3D

/-!
# The glue of the curved vector thin-cap line (`BR-13c-1`, `V6`)

`v6 : V6Statement`. If on an open set about every point of every level `S_{r_c}`,
`r_c ∈ (r₀, R]`, the per-cap conclusion `PerCapVanishing` holds (data on the chords with exits
on `S_{R'}` that stay above `r_c - δ`), then #1579's injectivity hypothesis holds with exits on
`S_{R'}` (`CollarGradInjectivityExit`). The proof is #1600's cover argument, through #1590's
finite cover of a level (`exists_shell_subset_of_cover`); the data depth is the sum of the depths
of the finitely many caps, plus the depth of the covered collar.

The statement is generic in the weight and in where the per-cap conclusion comes from: from a
global estimate (`V6a`, the flat line) or through a chart (`V5`, the curved line).
-/

@[expose] public section

open Set Metric
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecThinCapGlue3D

/-- **`V6`: per-cap conclusions on open sets about every point of every level give
`CollarGradInjectivityExit`.** -/
theorem v6 : V6Statement := by
  intro g Dg DΦ₂ r₀ R R' hr₀ hrR _ hcap r_c hr
  have hr0 : 0 < r_c := hr₀.trans hr.1
  have hcap' : ∀ p ∈ sphere (0 : E3) r_c, ∃ (δ : ℝ) (U : Set E3), 0 < δ ∧ δ ≤ r_c - r₀ ∧
      IsOpen U ∧ p ∈ U ∧ PerCapVanishing g Dg DΦ₂ r₀ R' r_c δ U := fun p hp =>
    hcap r_c hr p (by simpa using hp)
  choose! δ U hδ0 _ hUo hpU hvan using hcap'
  obtain ⟨t, htS, δ', hδ', -, hcov⟩ :=
    LensCoverCollarInjectivity3D.exists_shell_subset_of_cover hr0 U fun p hp => ⟨hUo p hp, hpU p hp⟩
  have hsum : 0 ≤ ∑ p ∈ t, δ p := Finset.sum_nonneg fun p hp => (hδ0 p (htS p hp)).le
  refine ⟨δ' + ∑ p ∈ t, δ p, by linarith, δ', ⟨hδ', by linarith⟩,
    fun f w hf hf0 hw hdata x _ hx1 hx2 => ?_⟩
  obtain ⟨p, hpt, hxp⟩ := hcov x hx1 hx2
  have hpS := htS p hpt
  have hle : δ p ≤ δ' + ∑ q ∈ t, δ q := by
    have := Finset.single_le_sum (fun q hq => (hδ0 q (htS q hq)).le) hpt
    linarith
  refine hvan p hpS f w hf hf0 hw (fun γ γ' γ'' T hγ ha hb hin => hdata γ γ' γ'' T hγ ha hb
    fun s hs => ?_) x hxp hx2
  linarith [hin s hs]

end MathlibExt.Analysis.Scattering.VecThinCapGlue3D
