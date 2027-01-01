/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverGeom3D
import MathlibExt.Analysis.Scattering.CapCoverDepth3D

/-!
# The caps of the cover: `CapSplit.caps`, `classBridge`, `piece`, `fromCap`

The caps of level `σ` at height `η` are **all** charts of the class that meet the hypotheses of
`capGeom_pieceOf` at that level and height (`capOK`), in every direction: no field of `CapSplit` asks
the caps to be finite, and the glue picks a finite subfamily itself (`exists_level_dirs`). Then
* `classBridge` is the first conjunct (`c.η = η`);
* `fromCap` is `fromCap_of_geom` with `toCap := capRead` and `piece := pieceOf`, the geometry being
  `capGeom_pieceOf` (the chart's metric is `G` by the second conjunct).

No mathematical novelty is claimed.
-/

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace MathlibExt.Analysis.Scattering.CapCoverSplit3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D)
open MathlibExt.Analysis.Scattering.CapCoverGeom3D (slope pieceOf capGeom_pieceOf)
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D (Omega)
open MathlibExt.Analysis.Scattering.UCOnTau3D (shellXt)

variable {K : LocalInjectivity3D.ChartClass}

/-- **An admissible cap of level `σ` at height `η`**: the hypotheses of `capGeom_pieceOf`, with
`c.η = η` and the chart's metric `G`. -/
def capOK (G : Form3D) (τlo R₀ R η σ : ℝ) (c : LocalInjectivity3D.ChartAt K) : Prop :=
  c.η = η ∧ c.G = G ∧ c.η ≤ CapFieldBdry3D.ηKorn K ∧ c.η ≤ (1 + c.d) * c.rr / 2 ∧
    slope c * c.η ≤ 1 ∧ τlo ≤ c.rr - c.η / 2 ∧ c.rr ≤ R₀ ∧ c.rr ≤ σ ∧
    ((c.rr = σ ∧ c.rr + K.l₂ * c.η ≤ R) ∨ c.rr = R₀)

theorem capGeom_of_capOK {G : Form3D} {τlo R₀ R η σ : ℝ} {Mset : Set E3}
    {c : LocalInjectivity3D.ChartAt K} (h : capOK G τlo R₀ R η σ c) (hτ0 : 0 ≤ τlo)
    (hband : {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < R₀} ⊆ Mset) (hMsub : Mset ⊆ closedBall 0 R₀) :
    CapFieldBdry3D.CapGeom c G Mset (pieceOf c) (Omega (shellXt R) σ) := by
  obtain ⟨-, hG, hK, hηr, hγ, hτ, hrR₀, hσ, htop⟩ := h
  exact capGeom_pieceOf c hG hK hηr hγ hτ0 hτ hband hMsub hrR₀ hσ htop

/-- The cap set of `CapSplit.caps`. -/
def caps {ι : Type*} {Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass} (G : Form3D) (τlo R₀ R : ℝ)
    (m : ι → ℝ) (η σ : ℝ) : Set (LocalInjectivity3D.ChartAt (Kof m)) :=
  {c | capOK G τlo R₀ R η σ c}

/-- **`CapSplit.classBridge`** for `caps` (unconditionally). -/
theorem classBridge_caps {ι : Type*} {Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass}
    {G : Form3D} {τlo R₀ R : ℝ} (m : ι → ℝ) (η σ : ℝ) :
    ∀ c ∈ caps (Kof := Kof) G τlo R₀ R m η σ, c.η = η :=
  fun _ hc => hc.1

/-- **`CapSplit.fromCap`** for `caps`, `toCap := capRead`, `piece := pieceOf`, on shell data with
the band `{τlo ≤ ‖z‖ < R₀} ⊆ M` (`hMband`) and `τlo ≥ 0`. -/
theorem fromCap_caps {ι : Type*} {R : ℝ} {G : Form3D} (D : GlobalTensorRigidity3D.ShellData R G)
    {Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass} {τlo : ℝ} (hτ0 : 0 ≤ τlo)
    (hband : {z : E3 | τlo ≤ ‖z‖ ∧ ‖z‖ < D.R₀} ⊆ D.Mset) :
    ∀ m η σ (g : E3 → Sym6), (∀ᵐ z ∂volume, z ∉ D.Mset → g z = 0) →
      (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0) →
      ∀ c ∈ caps (Kof := Kof) G τlo D.R₀ R m η σ, ∀ F,
      GlobalTensorRigidity3D.CapPot c F (CapFieldBdry3D.capRead c g) →
      ∃ u, D.bdry u ∧ (∀ᵐ z ∂volume, z ∈ pieceOf c → g z = D.ds u z) ∧
        ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ ∩ pieceOf c → u z = 0 :=
  CapFieldBdry3D.fromCap_of_geom D (caps G τlo D.R₀ R) (fun _ c => pieceOf c)
    fun _ _ _ _ hc => capGeom_of_capOK hc hτ0 hband D.Mset_sub

/-! ## Charts in a given direction -/

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀) in
/-- **The chart of a class member** at height `η`, with the class's metric `G` (`metric_eq` from
`K.G = G`). -/
def mkCap {O : E3 ≃ₗᵢ[ℝ] E3} {r d : ℝ} {G : Form3D} {Ucol : Set E3} {xt : E3 → ℝ} {η : ℝ}
    (hmem : K.Mem O r d G Ucol xt) (hKG : K.G = G) (hη : 0 < η) (hs : 0 < s₀ r d η) :
    LocalInjectivity3D.ChartAt K where
  O := O
  rr := r
  d := d
  G := G
  Ucol := Ucol
  xt := xt
  η := η
  mem := hmem
  metric_eq := hKG.symm
  η_pos := hη
  s₀_pos := hs

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀) in
/-- `s₀ > 0` from `η ≤ (1 + d) r/2`. -/
theorem s₀_pos_of {r d η : ℝ} (hr : 0 < r) (hd : 0 < d) (hη : 0 < η)
    (hηr : η ≤ (1 + d) * r / 2) : 0 < s₀ r d η := by
  unfold s₀; nlinarith

/-- **A class member gives an admissible cap** (`capOK`) in its direction, under the height and level
conditions. -/
theorem capOK_mkCap {O : E3 ≃ₗᵢ[ℝ] E3} {r d : ℝ} {G : Form3D} {Ucol : Set E3} {xt : E3 → ℝ}
    {η τlo R₀ R σ : ℝ} (hmem : K.Mem O r d G Ucol xt) (hKG : K.G = G) (hη : 0 < η)
    (hηK : η ≤ CapFieldBdry3D.ηKorn K) (hηr : η ≤ (1 + d) * r / 2)
    (hγ : (1 + d) / (4 * d * K.rhi) * η ≤ 1) (hτ : τlo ≤ r - η / 2) (hrR₀ : r ≤ R₀) (hσ : r ≤ σ)
    (htop : (r = σ ∧ r + K.l₂ * η ≤ R) ∨ r = R₀) :
    capOK G τlo R₀ R η σ
      (mkCap hmem hKG hη (s₀_pos_of hmem.rr_pos hmem.d_pos hη hηr)) :=
  ⟨rfl, rfl, hηK, hηr, hγ, hτ, hrR₀, hσ, htop⟩

/-! ## The glue, trivial case: the layer misses `M` -/

theorem ds_zero {R : ℝ} {G : Form3D} (D : GlobalTensorRigidity3D.ShellData R G) (z : E3) :
    D.ds 0 z = 0 := by
  change GlobalTensorRigidity3D.dsE G 0 z = 0
  simp [GlobalTensorRigidity3D.dsE, UCOnTau3D.edsE, ScatTensorDefs3D.toSym6]
  rfl

/-- **The glue when the layer starts at or above `R₀`** (`ρ > 0`, or `σ ≥ R₀ + depth`): `v₂ := 0`,
since `Ω_{σ'} ⊆ {‖z‖ > R₀}` misses `M ⊆ closedBall 0 R₀` and `g = 0` a.e. off `M`. -/
theorem glue_of_le {R : ℝ} {G : Form3D} (D : GlobalTensorRigidity3D.ShellData R G) {σ' : ℝ}
    (hσ' : D.R₀ ≤ σ') (Col : Set E3) (g : E3 → Sym6) (hMz : ∀ᵐ z ∂volume, z ∉ D.Mset → g z = 0) :
    ∃ v₂, D.bdry v₂ ∧ (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ' → g z = D.ds v₂ z) ∧
      ∀ᵐ z ∂volume, z ∈ Col → v₂ z = 0 := by
  refine ⟨0, GlobalTensorRigidity3D.shellBdry_zero _ _, ?_, Filter.Eventually.of_forall
    fun z _ => rfl⟩
  filter_upwards [hMz] with z hz hzΩ
  rw [ds_zero]
  refine hz fun hzM => ?_
  have hb := D.Mset_sub hzM
  rw [mem_closedBall, dist_zero_right] at hb
  have h0 := D.R₀_nonneg
  simp only [Omega, shellXt, mem_setOf_eq] at hzΩ
  split_ifs at hzΩ with h
  · linarith
  · linarith

/-! ## The glue: two caps' potentials agree on a connected overlap -/

/-- **Agreement on an overlap** (glue step 2): two fields of the shell class `shellBdry M (ball 0 R)`
with equal `d^s` a.e. on an open preconnected `U ⊆ ball 0 R`, agreeing a.e. on a nonempty open
`W ⊆ U` (the anchor above the level, where both vanish), agree a.e. on `U` (`glue_euclid`,
`Γ = chrBil G`). -/
theorem agree_on_overlap {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G) {M U W : Set E3} {R : ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUB : U ⊆ ball 0 R)
    {u₁ u₂ : E3 → UCOnTau3D.EField}
    (h₁ : GlobalTensorRigidity3D.shellBdry M (ball 0 R) u₁)
    (h₂ : GlobalTensorRigidity3D.shellBdry M (ball 0 R) u₂)
    (heq : ∀ᵐ z ∂volume, z ∈ U →
      GlobalTensorRigidity3D.dsE G u₁ z = GlobalTensorRigidity3D.dsE G u₂ z)
    (hWo : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty)
    (hW : ∀ᵐ z ∂volume, z ∈ W → u₁ z = u₂ z) :
    ∀ᵐ z ∂volume, z ∈ U → u₁ z = u₂ z := by
  have hsym := GlobalTensorRigidity3D.chrBil_symm hG
  refine UCOnTau3D.glue_euclid (ShellGlobalChart3D.contDiff_chrBil hG).contDiffOn hU hUc
    (h₁.2.1.mono hUB) (h₂.2.1.mono hUB) ?_ hWo hWU hWne hW
  filter_upwards [heq] with z hz hzU
  have e1 : u₁ - u₂ + u₂ = u₁ := sub_add_cancel u₁ u₂
  have hd : GlobalTensorRigidity3D.dsE G (u₁ - u₂) z = 0 := by
    have := congrFun (GlobalTensorRigidity3D.dsE_add G (u₁ - u₂) u₂) z
    rw [e1, Pi.add_apply, hz hzU] at this
    exact (add_eq_right.1 this.symm)
  have he := (GlobalTensorRigidity3D.dsE_eq_zero_iff hsym _ z).1 hd
  have := congrFun (UCOnTau3D.edsE_add (ShellGlobalChart3D.chrBil G) (u₁ - u₂) u₂) z
  rw [e1, Pi.add_apply, he, zero_add] at this
  exact this

end MathlibExt.Analysis.Scattering.CapCoverSplit3D
