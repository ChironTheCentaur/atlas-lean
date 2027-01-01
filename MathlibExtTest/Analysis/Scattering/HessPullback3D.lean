/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HessPullback3D

/-!
# Tests for `HessPullback3D` (bend positivity step 1)
-/

namespace MathlibExtTest.Analysis.Scattering.HessPullback3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)
open MathlibExt.Analysis.Scattering.HessPullback3D

/-- The flat metric `⟪·, ·⟫`. -/
noncomputable def G0 : MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Form3D :=
  fun _ => (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ)

/-- Non-vacuity: every hypothesis of `hessG_pull` is met by the flat metric, `Φ = id`, `f = ‖·‖²`. -/
example (w u v : E3) :
    hessG (pull id G0) ((fun x : E3 => ‖x‖ ^ 2) ∘ id) w u v =
      hessG G0 (fun x : E3 => ‖x‖ ^ 2) (id w) (fderiv ℝ id w u) (fderiv ℝ id w v) :=
  hessG_pull contDiff_id contDiff_const (fun _ a b => real_inner_comm b a)
    (fun a ha => by simpa [G0] using real_inner_self_pos.2 ha)
    (fun a ha => by simpa using ha) (contDiff_norm_sq ℝ).contDiffAt u v

/-- The basis expansion of a vector: `Σ_i X_i e_i = X`. -/
example (X : E3) : ∑ i, X i • MathlibExt.Analysis.Scattering.PolarCapScatChart3D.e i = X :=
  sum_e X

/--
info: 'MathlibExt.Analysis.Scattering.HessPullback3D.koszul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms koszul_eq

/--
info: 'MathlibExt.Analysis.Scattering.HessPullback3D.chr_pull_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chr_pull_frame

/--
info: 'MathlibExt.Analysis.Scattering.HessPullback3D.hessG_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hessG_pull

/--
info: 'MathlibExt.Analysis.Scattering.HessPullback3D.hessG_pullMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hessG_pullMetric

/--
info: 'MathlibExt.Analysis.Scattering.HessPullback3D.isUnit_det_gmat_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isUnit_det_gmat_at

end MathlibExtTest.Analysis.Scattering.HessPullback3D
