/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellClassBridge3D
public import MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-!
# The shell's caps as 5d charts (adapter for `CapSplit.classBridge`, #1725)

For the shell data `S` (`ShellClassBridge3D.ShellBridgeData`), `Kof S r χ` is 5d's class: the
shell's shared class `S.K` with the weight `r` and the launch cutoff `χ`. Every cap `(O, level r')`
of a level in the margin class gives, at every admitted height `η ∈ (0, η̄]`, a 5d chart
`chartAt S … O hr η hη : LocalInjectivity3D.ChartAt (Kof S r χ)` with

* `(chartAt …).η = η` (`chartAt_η`, by `rfl`: this is `CapSplit.classBridge`);
* its chart the polar cap chart with `η₂ = λ₂ η` (`chartAt_region`, `rfl`);
* its collar inside the shell's collar after `Ψ` (`image_collar_subset`).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellChartAt3D

open Set
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Ψ region)
open MathlibExt.Analysis.Scattering.ShellClassBridge3D
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)
open MathlibExt.Analysis.Scattering.UCOnTau3D (shellXt)

variable (S : ShellBridgeData) (wr : ℝ) (χ : ℝ → ℝ)
  (hχ : ∃ ε > 0, ∀ lam ∈ Ioo (-ε) ε, χ lam ≠ 0)

/-- **5d's class for the shell**: `S.K` with the weight `wr` and the launch cutoff `χ`. -/
def Kof : LocalInjectivity3D.ChartClass := { S.K with r := wr, χ := χ, χ_ne_zero := hχ, G := S.G }

theorem Kof_toChartClass : (Kof S wr χ hχ).toChartClass = S.K := rfl

/-- **A cap of the shell as a 5d chart** at an admitted height `η`. -/
def chartAt (O : E3 ≃ₗᵢ[ℝ] E3) {r : ℝ}
    (hr : r ∈ UniformLayerStep3D.ChartClass (sphereMarg S.d S.r₀ S.R) S.m) (η : ℝ)
    (hη : η ∈ Ioc 0 S.K.ηbar) : LocalInjectivity3D.ChartAt (Kof S wr χ hχ) where
  O := O
  rr := r
  d := S.d
  G := S.G
  Ucol := shellCollar S.r₀ S.R S.m
  xt := shellXt S.R
  η := η
  mem := S.mem O hr
  metric_eq := rfl
  η_pos := hη.1
  s₀_pos := S.s₀_pos hr hη

variable {S wr χ hχ}

/-- `CapSplit.classBridge`: the chart's height is the requested one. -/
theorem chartAt_η (O : E3 ≃ₗᵢ[ℝ] E3) {r : ℝ}
    (hr : r ∈ UniformLayerStep3D.ChartClass (sphereMarg S.d S.r₀ S.R) S.m) (η : ℝ)
    (hη : η ∈ Ioc 0 S.K.ηbar) : (chartAt S wr χ hχ O hr η hη).η = η := rfl

/-- The chart is the polar cap chart with `η₂ = λ₂ η`. -/
theorem chartAt_region (O : E3 ≃ₗᵢ[ℝ] E3) {r : ℝ}
    (hr : r ∈ UniformLayerStep3D.ChartClass (sphereMarg S.d S.r₀ S.R) S.m) (η : ℝ)
    (hη : η ∈ Ioc 0 S.K.ηbar) :
    (chartAt S wr χ hχ O hr η hη).ch.region = region O r S.d η (S.K.l₂ * η) := rfl

/-- **The chart's collar sits inside the shell's collar** (after `Ψ`). -/
theorem image_collar_subset (O : E3 ≃ₗᵢ[ℝ] E3) {r : ℝ}
    (hr : r ∈ UniformLayerStep3D.ChartClass (sphereMarg S.d S.r₀ S.R) S.m) (η : ℝ)
    (hη : η ∈ Ioc 0 S.K.ηbar) :
    Ψ O r S.d η '' (chartAt S wr χ hχ O hr η hη).collar ⊆ shellCollar S.r₀ S.R S.m := by
  refine (image_mono fun w hw => subset_closure ?_).trans (S.image_closure_subset O hr hη)
  exact hw.1

end MathlibExt.Analysis.Scattering.ShellChartAt3D
