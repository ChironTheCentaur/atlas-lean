/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseFrame3D

open MeasureTheory Set
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

/-! Statement freeze and axiom audit for MS7 (frame average, ball/tail, §4.1 rate). -/

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The frame convention agrees with MS3's `frameZ` (#1414): one frame `U` means the same in
MS3, MS6 and MS7. -/
example (U : Rot) :
    rotFrameZ U = MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.frameZ (rotU U) := by
  funext j
  apply Complex.ext <;>
    simp [rotFrameZ, MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.frameZ,
      MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.frameZ', bv]

example (Hh : Fin 3 → R3 → ℂ) (r : ℝ) (U : Rot) :
    habJ Hh r U = ∑ j, rotFrameZ U j * Hh j (r • rotU U (bv 2)) := rfl

example (v : Fin 3 → ℂ) (ω : R3) :
    perpSq v ω = ∑ j, ‖v j‖ ^ 2 - ‖∑ j, (ω j : ℂ) * v j‖ ^ 2 := rfl

example (Hh : Fin 3 → R3 → ℂ) (ρ η β : ℝ) :
    HabStep2Bound Hh ρ η β ↔ ∃ Bad : Set Rot, MeasurableSet Bad ∧
      rotRho Bad ≤ ENNReal.ofReal β ∧ ∀ r ∈ Ioc 0 ρ, ∀ U ∉ Bad, ‖habJ Hh r U‖ ≤ η := Iff.rfl

example (N0 N1 c1 s : ℝ) : habTheta1 N0 N1 c1 s =
    1 / 2 * min (1 / 8) (min (c1 - 3 * habB N0 N1 c1) (min (habA N1 - 3 * habB N0 N1 c1)
      (2 * s * habB N0 N1 c1))) := rfl

example (N0 N1 c1 : ℝ) :
    habB N0 N1 c1 = min (1 / (8 * (3 + N0))) (min (1 / (8 * N1) / 6) (c1 / 6)) := rfl

example (g : Rot) : rotRho.map (· * g) = rotRho := rotRho_map_mul_right g

example : rotRho.inv = rotRho := rotRho_inv

example (Hh : Fin 3 → R3 → ℂ) (hH : ∀ j, Measurable (Hh j)) (r : ℝ) :
    ENNReal.ofReal (Real.sqrt 2) * sphAvg (perpG Hh r) 1 ≤ 2 * ∫⁻ U, ‖habJ Hh r U‖ₑ ∂rotRho :=
  sqrt_two_mul_sphAvg_perpG_le Hh hH r

example (Hh : Fin 3 → R3 → ℂ) (hH : ∀ j, Measurable (Hh j))
    {K ρ η β : ℝ} (hK : ∀ x, ∑ j, ‖Hh j x‖ ^ 2 ≤ K ^ 2) (hK0 : 0 ≤ K) (hρ : 0 ≤ ρ) (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hstep : HabStep2Bound Hh ρ η β) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, perpSqG Hh ξ ≤
      ENNReal.ofReal (4 * Real.pi / 3 * ρ ^ 3) *
        ENNReal.ofReal (K * (Real.sqrt 2 * η + 2 * K * β)) :=
  lintegral_closedBall_perpSqG_le Hh hH hK hK0 hρ hη hβ hstep

example (H : Fin 3 → R3 → ℝ) :
    MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.curlHm1Sq H ≤
      ∫⁻ k, perpSqG (fun j => 𝓕 (fun x => (H j x : ℂ))) k := curlHm1Sq_le H

example (H : Fin 3 → R3 → ℝ) (hH : ∀ j, Measurable (𝓕 (fun x => (H j x : ℂ))))
    {N0 N1 c1 s C1 C2 K B T η β : ℝ} (hN0 : 0 ≤ N0) (hN1 : 0 < N1) (hc1 : 0 < c1) (hs : 0 < s)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hK0 : 0 ≤ K) (hB0 : 0 ≤ B) (hT : 1 ≤ T) (hη0 : 0 ≤ η)
    (hβ0 : 0 ≤ β)
    (hK : ∀ x, ∑ j, ‖𝓕 (fun x => (H j x : ℂ)) x‖ ^ 2 ≤ K ^ 2)
    (hstep : HabStep2Bound (fun j => 𝓕 (fun x => (H j x : ℂ))) (T ^ habB N0 N1 c1) η β)
    (hη : η ≤ C1 * (T ^ habB N0 N1 c1) ^ N0 * (T ^ habA N1) ^ (2 * N1) * T ^ (-(1 / 2 : ℝ)))
    (hβ : β ≤ C2 * (T ^ (-c1) + (T ^ habA N1) ^ (-1 : ℝ)))
    (hB : ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s)) *
      ENNReal.ofReal (∑ j, ‖𝓕 (fun x => (H j x : ℂ)) k‖ ^ 2) ≤ ENNReal.ofReal B) :
    MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.curlHm1Sq H ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (4 * Real.pi / 3 * K * (Real.sqrt 2 * C1 + 4 * K * C2) + B) *
        T ^ (-habTheta1 N0 N1 c1 s)) :=
  habCurlRate H hH hN0 hN1 hc1 hs hC1 hC2 hK0 hB0 hT hη0 hβ0 hK hstep hη hβ hB

example {N0 N1 c1 s : ℝ} (hN0 : 0 ≤ N0) (hN1 : 0 < N1) (hc1 : 0 < c1) (hs : 0 < s) :
    0 < habTheta1 N0 N1 c1 s := habTheta1_pos hN0 hN1 hc1 hs

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.rotRho_map_mul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotRho_map_mul_right

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.rotRho_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotRho_inv

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.sqrt_two_mul_perp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_two_mul_perp_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.sqrt_two_mul_sphAvg_perpG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_two_mul_sphAvg_perpG_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.lintegral_closedBall_perpSqG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_perpSqG_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.lagrange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lagrange

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.curlHm1Sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curlHm1Sq_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.lintegral_tail_perpSqG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_tail_perpSqG_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.curlHm1Sq_le_ball_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curlHm1Sq_le_ball_tail

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.ball_tail_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_tail_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.habTheta1_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habTheta1_pos

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D.habCurlRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCurlRate
