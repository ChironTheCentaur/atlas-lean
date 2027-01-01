/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
public import MathlibExt.Analysis.Scattering.UnitFamChr3D

/-!
# unitFam: the unit-speed launch family as a `GeoLaunchFamily (E3 × E3)`

RULING_UNITFAM steps 2-4, packaged: for a `UnitMetric G R₀ c_G` (`C²`, symmetric, uniformly
coercive, Euclidean for `‖z‖ ≥ R₀`), `unitFam` has launches `E3 × E3`, `ν = vol|_band`
(`1/4 ≤ G x v v ≤ 4`), `γ m t = (φ_t m).1`, `vel m t = (φ_t m).2` for the flow `φ` of the truncated
spray. Every launch of the band runs along a `G`-geodesic on every interval
(`unitFam_isGGeodesicOn`), so `IsChord` reads true chords of `G`; `G (vel) (vel)` is constant.

This file only packages `UnitFamChr3D` (compiled, gated in the cloud) into the structures of the
heavy closure (`GlobalTensorRigidity3D`, `ShellGlobalChart3D`); it is NOT compiled in the cloud.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnitFamLaunch3D

open Set MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.UnitFamChr3D

variable {G : PolarCapScatChart3D.Form3D} {R₀ cG : ℝ}

/-- **The unit-speed launch family** (RULING_UNITFAM steps 2-4). -/
def unitFam (hG : UnitMetric G R₀ cG) : GlobalTensorRigidity3D.GeoLaunchFamily (E3 × E3) where
  ν := hG.ν
  sFinite := hG.sFinite_ν
  γ := hG.γ
  vel := hG.vel
  measurable_γ := hG.measurable_γ
  measurable_vel := hG.measurable_vel
  density := hG.density

/-- **Every band launch is a `G`-geodesic on every interval.** -/
theorem unitFam_isGGeodesicOn (hG : UnitMetric G R₀ cG) {m : E3 × E3}
    (hm : m ∈ hG.sprayData.band) (a b : ℝ) :
    ShellGlobalChart3D.IsGGeodesicOn G ((unitFam hG).γ m) ((unitFam hG).vel m) a b :=
  fun t _ => ⟨(hG.geodesic hm t).1.hasDerivWithinAt, (hG.geodesic hm t).2.hasDerivWithinAt⟩

/-- The launch data at time `0`: `γ m 0 = m.1`, `vel m 0 = m.2`. -/
theorem unitFam_zero (hG : UnitMetric G R₀ cG) (m : E3 × E3) :
    (unitFam hG).γ m 0 = m.1 ∧ (unitFam hG).vel m 0 = m.2 := by
  have h := hG.sprayData.isGlobalFlow_sflow.zero m
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end MathlibExt.Analysis.Scattering.UnitFamLaunch3D
