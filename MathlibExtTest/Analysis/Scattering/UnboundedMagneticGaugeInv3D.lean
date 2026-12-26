/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeInv3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Metric
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ContDiff

/-! Statement freeze for MS8-G4 (gauge invariance of the weak data error). -/

example (ψ : R3 → ℝ) (x : R3) : gaugeE ψ x = Complex.exp (-(Complex.I * (ψ x : ℂ))) := rfl

example (j : Fin 3) (ψ : R3 → ℝ) (x : R3) :
    pdR j ψ x = fderiv ℝ ψ x (EuclideanSpace.single j 1) := rfl

example (P : MagPot) (ψ : R3 → ℝ) :
    P.gauge ψ = ⟨fun j x => P.A j x + pdR j ψ x, P.g0, P.g⟩ := rfl

example {P₁ P₂ : MagPot} {δ : ℝ} (h : MagDataErrLe P₁ P₂ δ) {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ball (0 : R3) 1)
    (hA : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB) (hg0 : MemLp P₂.g0 3 μB)
    (hg : ∀ j, MemLp (P₂.g j) 3 μB) : MagDataErrLe P₁ (P₂.gauge ψ) δ :=
  h.gauge hψ hψc hψs hA hg0 hg

example (P : MagPot) {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ball (0 : R3) 1)
    (hA : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 μB) (hg0 : MemLp P.g0 3 μB)
    (hg : ∀ j, MemLp (P.g j) 3 μB) : MagDataErrLe P (P.gauge ψ) 0 :=
  magDataErrLe_gauge_self P hψ hψc hψs hA hg0 hg

example {u m : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : IsH1B u G)
    (hm : ContDiff ℝ ∞ m) (hmc : HasCompactSupport m) (hms : tsupport m ⊆ ball (0 : R3) 1) :
    IsH10B (fun x => m x * u x) (fun j x => m x * G j x + pd j m x * u x) :=
  hu.mul_isH10B hm hmc hms
