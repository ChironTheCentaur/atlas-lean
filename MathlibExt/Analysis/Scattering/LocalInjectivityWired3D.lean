/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.LocalInjectivityHeadline3D
public import MathlibExt.Analysis.Scattering.LateralSectorCollar3D
public import MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D

/-!
# The 5d headline with the lateral inputs discharged

`psiCutoffFacts : PsiCutoffFacts K` for every class `K`, from the cutoff lemmas of
`LateralSectorCollar3D` (`Yc_pos`, `contDiff_psi`, `psi_eq_one` on the core `U ⊇ M ∩ region`,
`psi_frame_le` with `psiBound_small`), all at `η ≤ min (ηLat K) 1`. With
`LateralSectorCollar3D.lateralSectorCollar` this removes two of the eight named inputs of
`LocalInjectivityHeadline3D.local_injectivity`: `localInjectivity_wired` takes the remaining six.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LocalInjectivityWired3D

open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D
open MathlibExt.Analysis.Scattering.LocalInjectivityHeadline3D
open MathlibExt.Analysis.Scattering.LateralSectorCollar3D
open MathlibExt.Analysis.Scattering.LateralCoverClass3D (ηLat ηLat_pos)

/-- **The cutoff facts**, for every class. -/
theorem psiCutoffFacts (K : ChartClass) : PsiCutoffFacts K := by
  intro ψ₀ ψ₁ h₀ h₁ ε hε
  obtain ⟨D₀, hD₀0, hD₀⟩ := exists_profile_deriv_le h₀
  obtain ⟨D₁, hD₁0, hD₁⟩ := exists_profile_deriv_le h₁
  obtain ⟨ηA, hηA, hA⟩ := psiBound_small (K := K) hD₀0 hD₁0 hε
  refine ⟨min (ηLat K.toChartClass) (min ηA 1), lt_min (ηLat_pos _) (lt_min hηA one_pos),
    fun c hc => ?_⟩
  have hL : c.η ≤ ηLat K.toChartClass := hc.trans (min_le_left _ _)
  have hηA' : c.η ≤ ηA := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη1 : c.η ≤ 1 := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Yc_pos c hL, contDiff_psi c hL h₀ h₁, fun z hz hzM => ?_, fun z hz j => ?_⟩
  · exact psi_eq_one c hL h₀ h₁ (mem_U_of_mem_M c hL hz hzM)
  · exact (psi_frame_le c hL hη1 h₀ h₁ hD₀ hD₁ z hz j).trans (hA c hL hηA')

variable {K : ChartClass} {Nt : NormalOps K} {Bx : BoxSystem K}

/-- **The 5d headline, lateral inputs discharged**: `LocalInjectivity K Nt` from the six
remaining named inputs. -/
theorem localInjectivity_wired (hCoV : NormalKernelCoV K Nt) (hCRP : ClosedRangePot K)
    (hStar : StarSolBound K Bx Nt) (hNUB : NormalUpperBound K Bx Nt) (hHZ : HZero K Bx)
    (hCT : CTInstanceDsF K) : LocalInjectivity K Nt :=
  local_injectivity hCoV hCRP hStar hNUB hHZ hCT (lateralSectorCollar K) (psiCutoffFacts K)

/-- **The 5d headline from the five inputs the end theorem carries** (REVIEW_1784_SECOND N1):
`CTInstanceDsF` is `CollarOuterPoincareClass3D.ctInstanceDsF` (#1753), for every class. -/
theorem localInjectivity_five (hCoV : NormalKernelCoV K Nt) (hCRP : ClosedRangePot K)
    (hStar : StarSolBound K Bx Nt) (hNUB : NormalUpperBound K Bx Nt) (hHZ : HZero K Bx) :
    LocalInjectivity K Nt :=
  localInjectivity_wired hCoV hCRP hStar hNUB hHZ
    (MathlibExt.Analysis.Scattering.CollarOuterPoincareClass3D.ctInstanceDsF K)

end MathlibExt.Analysis.Scattering.LocalInjectivityWired3D
