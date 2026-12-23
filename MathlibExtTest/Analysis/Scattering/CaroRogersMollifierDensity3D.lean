/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D

open MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D
open MeasureTheory
open scoped SchwartzMap

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D.exists_schwartz_H1_approx_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_schwartz_H1_approx_box

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D.hbdry_of_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hbdry_of_face

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D.fderiv_crMoll_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_crMoll_indicator

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D.tendsto_lintegral_crMoll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_lintegral_crMoll

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D.lipschitzWith_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lipschitzWith_indicator

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D.indicator_crClosedBox_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_crClosedBox_eq

/-- Statement pin: the R7 interface agreed with the lattice-transfer assembly, verbatim. -/
example : ∀ {L R : ℝ}, 0 < L → 0 < R → 3 * (L / 2) ^ 2 < R ^ 2 →
    ∀ {F : EuclideanSpace ℝ (Fin 3) → ℂ}, ContDiff ℝ 1 F →
    (∀ x : EuclideanSpace ℝ (Fin 3), (∀ j, |x j| ≤ L / 2) → (∃ j, |x j| = L / 2) → F x = 0) →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ u : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ), (∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ → u x = 0) ∧
      eLpNorm ((crBoxSet L).indicator F - ⇑u) 2 volume ≤ ENNReal.ofReal ε ∧
      ∀ w : EuclideanSpace ℝ (Fin 3),
        eLpNorm ((crBoxSet L).indicator (fun x => fderiv ℝ F x w) - fun x => fderiv ℝ u x w) 2
          volume ≤ ENNReal.ofReal (ε * ‖w‖) :=
  fun hL hR hLR _ hF hbdry _ hε => exists_schwartz_H1_approx_box hL hR hLR hF hbdry hε

/-- Definition pin: `crBoxSet` is the half-open standard cube. -/
example (L : ℝ) :
    crBoxSet L = {x : EuclideanSpace ℝ (Fin 3) | ∀ j, x j ∈ Set.Ioc (-L / 2) (L / 2)} :=
  rfl
