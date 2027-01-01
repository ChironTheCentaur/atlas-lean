/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BendFloorChart3D
public import MathlibExt.Analysis.Scattering.PolarBoxFamily3D

/-!
# The Christoffel input `hX` of the bend floor from the class bound (REVIEW_1799 N2)

`chrX_class`: on every chart `c : ChartAt K` with `η ≤ famEta K` (`PolarBoxFamily3D`, #1796), every
region point has `|chr⁰ᵢⱼ(Ψ^*G)| ≤ X0K K`, the class Christoffel constant of `chr_pt_class`. This
is the hypothesis `hX` of `BendFloorChart3D.vel0_floor_at` / `bend_floor_class` with
`X0 = X0K K`. No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set

noncomputable section

namespace MathlibExt.Analysis.Scattering.BendChrClass3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (chr pullMetric region xc)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.BendPositivity3D (xc_le_of_region)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm)

/-- **`hX` from the class Christoffel bound**: on a chart with `η ≤ famEta K`, every region point
has `|chr k i j| ≤ X0K K` (all rows; the bend floor uses row `0`). -/
theorem chrX_class {K : ChartClass} (c : ChartAt K) (hη : c.η ≤ famEta K) :
    ∀ w ∈ c.ch.region, ∀ k i j, |chr (pullMetric c.O c.rr c.d c.η c.G) w k i j| ≤ X0K K := by
  intro w hw k i j
  have hw' : w ∈ region c.O c.rr c.d c.η (K.l₂ * c.η) := hw
  have hf := famEta_facts c.η_pos.le hη
  have hηc : c.η ≤ etaChr K := hf.2.2.2.2.2.2
  have hm := c.mem
  have hx0 : 0 ≤ xc c.rr c.d c.η w := hw'.1.le
  have hxle : xc c.rr c.d c.η w ≤ chrX K := by
    have h1 := xc_le_of_region (O := c.O) hm.rr_pos.le hm.d_pos.le c.s₀_pos hw'
    have hl := K.l₂_pos
    unfold chrX
    nlinarith [c.η_pos]
  have hy : ynorm w ≤ chrY K := by
    refine (ynorm_le_of_region hη hw').trans ?_
    unfold chrY
    have hσ := chrSig_nonneg (K := K)
    have h1 : √(chrSig K * c.η) ≤ √(chrSig K * etaChr K) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hηc hσ)
    have h2 : 0 ≤ (1 + K.l₂) * etaChr K := by
      have := K.l₂_pos; have := etaChr_pos (K := K); positivity
    linarith
  exact (chr_pt_class c hηc w hx0 hxle hy k i j).1

/-- The row-`0` form `bend_floor_class` takes. -/
theorem chrX_row0 {K : ChartClass} (c : ChartAt K) (hη : c.η ≤ famEta K) :
    ∀ w ∈ c.ch.region, ∀ i j, |chr (pullMetric c.O c.rr c.d c.η c.G) w 0 i j| ≤ X0K K :=
  fun w hw i j => chrX_class c hη w hw 0 i j

/-- `X0K K ≥ 0` (needed by `etaBend`). -/
lemma X0K_nonneg {K : ChartClass} (c : ChartAt K) (hη : c.η ≤ famEta K)
    (hne : (c.ch.region).Nonempty) : 0 ≤ X0K K := by
  obtain ⟨w, hw⟩ := hne
  exact (abs_nonneg _).trans (chrX_class c hη w hw 0 0 0)

end MathlibExt.Analysis.Scattering.BendChrClass3D
