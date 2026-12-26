/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQPair3D

open MeasureTheory LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

/-! Statement freeze for assembly rung A2-3b-0 (bridge to the Lemma aq pairing). -/

example (P : MagPot) (a w : 𝓢(R3, ℂ)) (x : R3) :
    conj (srcQI P w (schwartzConj a) x) =
      P.g0 x * a x * conj (w x) - ∑ j, P.g j x * pd j (fun y => a y * conj (w y)) x :=
  srcQI_conj_eq P a w x

example {P : MagPot} (hP : MagIntCoeff P) (a w : 𝓢(R3, ℂ)) :
    srcQ P a w = conj (qPair P.g0 P.g a w) := srcQ_eq_conj_qPair hP a w

example {P : MagPot} (hP : MagIntCoeff P) (a w : 𝓢(R3, ℂ)) :
    ‖srcQ P a w‖ₑ = ‖qPair P.g0 P.g a w‖ₑ := eNorm_srcQ_eq hP a w
