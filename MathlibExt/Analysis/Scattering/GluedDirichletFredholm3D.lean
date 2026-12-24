/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D
public import MathlibExt.Analysis.Scattering.DomainFredholm3D

/-!
# Glued-domain Dirichlet well-posedness with the Fredholm reduction discharged (`AH94-WP`)

`GluedDirichletWellPosed3D` (rung R5) carries the Fredholm reduction as the hypothesis
`DomFredholmReduction`. This file proves it from `DomainFredholm3D.schrodWellPosedDom_of_injective`
(rung R4, with Rellich from `DomainRellich3D`) and restates the glued-domain results without it.

## Main results

* `domFredholmReduction : DomFredholmReduction`.
* `gluedSchrodWP_iff'`: `GluedSchrodWP r` iff `r` is regular and `0` is not a Dirichlet
  eigenvalue of `-Δ + r` on the glued domain.
* `gluedCalderon_of_noZeroDirichletEigen'`: full-data Calderón on the glued domain for regular
  potentials with no Dirichlet eigenvalue `0`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.GluedDirichletFredholm3D

open MeasureTheory
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.GluedDomainFullDataCalderon3D
open MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D
open MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D
open MathlibExt.Analysis.Scattering.DomainFredholm3D

/-- **The Fredholm reduction holds** (`AH94-WP` rung R4 with Rellich discharged). -/
theorem domFredholmReduction : DomFredholmReduction :=
  fun hΩ _ hL hΩL q h => schrodWellPosedDom_of_injective hΩ hL hΩL q h

/-- **`GluedSchrodWP r` iff `r` is regular and `0` is not a Dirichlet eigenvalue** of `-Δ + r` on
the glued domain. -/
theorem gluedSchrodWP_iff' {L ρ : ℝ} {c : R3} (hρ : 0 < ρ) (r : R3 → ℝ) :
    GluedSchrodWP (L := L) (ρ := ρ) (c := c) r ↔
      ∃ h : GluedRegular L ρ c r, GluedNoZeroDirichletEigen h :=
  gluedSchrodWP_iff domFredholmReduction hρ r

/-- **Full-data Calderón on the glued domain** for regular potentials for which `0` is not a
Dirichlet eigenvalue, with no further hypothesis. -/
theorem gluedCalderon_of_noZeroDirichletEigen' {L ρ : ℝ} {c : R3} (hρ : 0 < ρ)
    {r₁ r₂ : R3 → ℝ} (h₁ : GluedRegular L ρ c r₁) (h₂ : GluedRegular L ρ c r₂)
    (hN₁ : GluedNoZeroDirichletEigen h₁) (hN₂ : GluedNoZeroDirichletEigen h₂)
    (hD : gluedSchrodData (L := L) (ρ := ρ) (c := c) r₁ = gluedSchrodData r₂) :
    ∀ x ∈ gluedDomain L ρ c, ‖x - c‖ ≠ ρ → r₁ x = r₂ x :=
  gluedCalderon_of_noZeroDirichletEigen domFredholmReduction hρ h₁ h₂ hN₁ hN₂ hD

end MathlibExt.Analysis.Scattering.GluedDirichletFredholm3D
