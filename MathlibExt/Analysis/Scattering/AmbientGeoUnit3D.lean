/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeneralFamily3D
public import MathlibExt.Analysis.Scattering.UnitFamChr3D

/-!
# Ambient geodesics at every speed from the unit-band flow (#1800)

`ambientGeo hG : AmbientGeo G` for a `UnitMetric G R₀ cG` (#1800): a launch `(p, u)` with `u ≠ 0`
runs the band flow from `(p, u / √E)`, `E = G p u u`, at time `√E · t`; `u = 0` stays at `p`. The
geodesic equation `Y'' = -Γ(Y', Y')` survives the time rescaling because `Γ` is bilinear. This is
the input `A` of `GeneralFamily3D.trueFam_famG`.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set ContinuousLinearMap

noncomputable section

namespace MathlibExt.Analysis.Scattering.AmbientGeoUnit3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.UnitFamChr3D
open MathlibExt.Analysis.Scattering.GeneralFamily3D (AmbientGeo)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (chrMap)

variable {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R₀ cG : ℝ} (hG : UnitMetric G R₀ cG)

/-- The speed `√(G p u u)`. -/
def spd (p u : E3) : ℝ := Real.sqrt (G p u u)

/-- The unit launch `(p, u / √E)`. -/
def unitLaunch (p u : E3) : E3 × E3 := (p, (spd (G := G) p u)⁻¹ • u)

include hG in
lemma spd_pos {p u : E3} (hu : u ≠ 0) : 0 < spd (G := G) p u :=
  Real.sqrt_pos.2 (hG.pos p u hu)

include hG in
lemma unitLaunch_mem_band {p u : E3} (hu : u ≠ 0) :
    unitLaunch (G := G) p u ∈ hG.sprayData.band := by
  have hs := spd_pos hG (p := p) hu
  have hE : 0 < G p u u := hG.pos p u hu
  change hG.sprayData.G p ((spd (G := G) p u)⁻¹ • u) ((spd (G := G) p u)⁻¹ • u) ∈ Icc _ _
  change G p ((spd (G := G) p u)⁻¹ • u) ((spd (G := G) p u)⁻¹ • u) ∈ Icc _ _
  simp only [map_smul, smul_apply, smul_eq_mul]
  have h2 : spd (G := G) p u ^ 2 = G p u u := Real.sq_sqrt hE.le
  have : (spd (G := G) p u)⁻¹ * ((spd (G := G) p u)⁻¹ * G p u u) = 1 := by
    rw [← h2]; field_simp
  rw [this]; norm_num

/-- `chrB = chrMap` (the same bilinear map, two files). -/
lemma chrB_eq_chrMap (z : E3) : chrB G z = chrMap G z := rfl

/-- **Ambient geodesics of a `UnitMetric`, at every start and speed.** -/
def ambientGeo : AmbientGeo G where
  Y p u t := if u = 0 then p else hG.γ (unitLaunch (G := G) p u) (spd (G := G) p u * t)
  Yd p u t := if u = 0 then 0 else
    spd (G := G) p u • hG.vel (unitLaunch (G := G) p u) (spd (G := G) p u * t)
  Y_zero p u := by
    split_ifs with hu
    · rfl
    · simp only [mul_zero, UnitMetric.γ]
      rw [hG.sprayData.isGlobalFlow_sflow.zero]; rfl
  Yd_zero p u := by
    split_ifs with hu
    · exact hu.symm
    · simp only [mul_zero, UnitMetric.vel]
      rw [hG.sprayData.isGlobalFlow_sflow.zero]
      change spd (G := G) p u • ((spd (G := G) p u)⁻¹ • u) = u
      rw [smul_smul, mul_inv_cancel₀ (spd_pos hG hu).ne', one_smul]
  hasDerivAt_Y p u t := by
    by_cases hu : u = 0
    · simp only [hu, ↓reduceIte]; exact hasDerivAt_const t p
    · simp only [hu, ↓reduceIte]
      have hm := unitLaunch_mem_band hG (p := p) hu
      have h1 := (hG.sprayData.geodesic_of_mem_band hm (spd (G := G) p u * t)).1
      have hl : HasDerivAt (fun s => spd (G := G) p u * s) (spd (G := G) p u) t := by
        simpa using (hasDerivAt_id t).const_mul (spd (G := G) p u)
      exact h1.scomp t hl
  hasDerivAt_Yd p u t := by
    by_cases hu : u = 0
    · simp only [hu, ↓reduceIte, map_zero, neg_zero]
      exact hasDerivAt_const t 0
    · simp only [hu, ↓reduceIte]
      have hm := unitLaunch_mem_band hG (p := p) hu
      have h2 := (hG.sprayData.geodesic_of_mem_band hm (spd (G := G) p u * t)).2
      have hl : HasDerivAt (fun s => spd (G := G) p u * s) (spd (G := G) p u) t := by
        simpa using (hasDerivAt_id t).const_mul (spd (G := G) p u)
      have h3 := (h2.scomp t hl).const_smul (spd (G := G) p u)
      refine h3.congr_deriv ?_
      change spd (G := G) p u • spd (G := G) p u • -(chrB G _ _ _) = _
      rw [chrB_eq_chrMap]
      simp only [map_smul, smul_apply, smul_neg, smul_smul]
      rfl

end MathlibExt.Analysis.Scattering.AmbientGeoUnit3D
