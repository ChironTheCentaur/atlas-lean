/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrameVariationChart3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FrameVariationChart3D`
-/

open MathlibExt.Analysis.Scattering.FrameVariationChart3D
open MathlibExt.Analysis.Scattering.FrameVariationSymbol3D
open MathlibExt.Analysis.Scattering.FrameVariationLink3D
open MathlibExt.Analysis.Scattering.FrameVariationSob3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Statement fidelity: the headline, restated verbatim (size `x_j R`, constant
`832 · G · max(K,1)⁶ · max(C₀,0)`). -/
example {S : ℝ} (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {U : Set (Fin 5 → ℝ)} {C₀ : ℝ} (hB : ParamSymbolBound S χ U C₀) (hUc : Convex ℝ U)
    (hUA : ∀ q ∈ U, FrameAdmissible q)
    {R xj G K : ℝ} (hR : 0 < R) (hx : 0 < xj) (hxR : xj * R ≤ 1) (hG : 0 ≤ G) (hK : 0 ≤ K)
    {φ aZ : E3 → ℝ} {pZ : E3 → Fin 4 → ℝ} {pj : Fin 4 → ℝ} (i j : Fin 6)
    {V : Set E3} (hVo : IsOpen V) (hBV : Metric.closedBall 0 R ⊆ V)
    (hφ : ContDiff ℝ 3 φ) (hφs : ∀ Z, R < ‖Z‖ → φ Z = 0)
    (hφd : ∀ Z, ∀ m : ℕ, m ≤ 3 → ‖iteratedFDeriv ℝ m φ Z‖ ≤ G / R ^ m)
    (hQ : ContDiffOn ℝ 3 (frameQ aZ pZ) V) (hQU : ∀ Z ∈ V, frameQ aZ pZ Z ∈ U)
    (hQd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameQ aZ pZ) Z‖ ≤ (K * xj) ^ m)
    (hQj : kerParam4 pj ∈ U) (hQ0 : ∀ Z ∈ V, ‖frameQ aZ pZ Z - kerParam4 pj‖ ≤ K * xj * R)
    (hc : ContDiffOn ℝ 3 (frameC aZ i j) V) (hc0 : ∀ Z ∈ V, |frameC aZ i j Z - 1| ≤ K * xj * R)
    (hcd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameC aZ i j) Z‖ ≤ (K * xj) ^ m) :
    SymbolScale (eFrameSym S χ φ aZ pZ pj i j) R (xj * R)
      (832 * G * max K 1 ^ 6 * max C₀ 0) :=
  eFrameSym_symbolScale hS hχ hB hUc hUA hR hx hxR hG hK i j hVo hBV hφ hφs hφd hQ hQU hQd hQj
    hQ0 hc hc0 hcd

/-- Non-control: the size-`1` statement (no lower bound on `x_j R` anywhere) follows. -/
example {S : ℝ} (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {U : Set (Fin 5 → ℝ)} {C₀ : ℝ} (hB : ParamSymbolBound S χ U C₀) (hUc : Convex ℝ U)
    (hUA : ∀ q ∈ U, FrameAdmissible q)
    {R xj G K : ℝ} (hR : 0 < R) (hx : 0 < xj) (hxR : xj * R ≤ 1) (hG : 0 ≤ G) (hK : 0 ≤ K)
    {φ aZ : E3 → ℝ} {pZ : E3 → Fin 4 → ℝ} {pj : Fin 4 → ℝ} (i j : Fin 6)
    {V : Set E3} (hVo : IsOpen V) (hBV : Metric.closedBall 0 R ⊆ V)
    (hφ : ContDiff ℝ 3 φ) (hφs : ∀ Z, R < ‖Z‖ → φ Z = 0)
    (hφd : ∀ Z, ∀ m : ℕ, m ≤ 3 → ‖iteratedFDeriv ℝ m φ Z‖ ≤ G / R ^ m)
    (hQ : ContDiffOn ℝ 3 (frameQ aZ pZ) V) (hQU : ∀ Z ∈ V, frameQ aZ pZ Z ∈ U)
    (hQd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameQ aZ pZ) Z‖ ≤ (K * xj) ^ m)
    (hQj : kerParam4 pj ∈ U) (hQ0 : ∀ Z ∈ V, ‖frameQ aZ pZ Z - kerParam4 pj‖ ≤ K * xj * R)
    (hc : ContDiffOn ℝ 3 (frameC aZ i j) V) (hc0 : ∀ Z ∈ V, |frameC aZ i j Z - 1| ≤ K * xj * R)
    (hcd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameC aZ i j) Z‖ ≤ (K * xj) ^ m) :
    SymbolScale (eFrameSym S χ φ aZ pZ pj i j) R 1 (832 * G * max K 1 ^ 6 * max C₀ 0) :=
  SymbolScale.mono_eps (eFrameSym_symbolScale hS hχ hB hUc hUA hR hx hxR hG hK i j hVo hBV hφ hφs
    hφd hQ hQU hQd hQj hQ0 hc hc0 hcd) (by positivity) hxR

/-- The chart arithmetic at a sample point. -/
example : (2 * (1 / 4 : ℝ)) ^ 2 ≤ max 2 1 ^ 3 * ((1 / 4) * 2) / 2 ^ 2 :=
  chart_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The abstract joint-continuity lemma on a toy family `g q ζ = q + ζ` (Lipschitz constant `1`,
uniform in `ζ`). -/
example : ContinuousOn (fun p : ℝ × ℝ => p.1 + p.2) (Set.univ ×ˢ Set.univ) :=
  continuousOn_uncurry_of_lipschitz (g := fun q ζ => q + ζ) (L := 1)
    (fun ζ q _ q' _ => by simp) (fun q _ => continuous_const.add continuous_id)
