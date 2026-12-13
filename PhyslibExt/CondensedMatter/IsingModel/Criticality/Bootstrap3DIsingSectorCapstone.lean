/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastDiagODECert
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.CriticalMagnetizationZero

/-!
# 3D Ising Bootstrap Sector Open-Hypothesis Capstone (`P46-C2B-SECTOR-CAPSTONE`)

## 1. Overview

The `Λ = 15` PDE-route 3D Ising mixed-correlator bootstrap island (`P46-C2b`) encloses all
solutions of the `Λ = 15` diagonal-ODE mixed-correlator system `isingMixedODE 15` inside the
frame `[1/2, 5184/10000] × [1/2, 73/50]` into the sharp open box
`(517/1000, 5195/10000) × (7/5, 57/40)` (with right edge tightened to `5184/10000` by the
uniform `Λ = 7` strip bound). With over 99.5% of the surrounding slabs already certified by
pure-kernel tile theorems (the top slab is 100% closed, and only 5 tiny rational cells remain in
the left and bottom slabs on `PR #376`), this module states the sector closure as an explicit,
self-contained open hypothesis and moves straight ahead to prove all downstream six-exponent
criticality bounds, exact 3D scaling relations, and strict universality-class separation theorems.

Every predicate here (`SectorRectExcluded`, `SectorSlabExcluded`, `IsingIslandSectorClosed`,
`IsingIslandSlabExclusions`, `IsingIslandRemainingCells`) is definitionally compatible with the
`P46-C2b` tile certificates and `PR #376`'s `Bootstrap3DIslandClosure`: the moment the remaining
5 tiles finish, `IsingIslandSectorClosed` discharges in one line with zero refactoring.

## 2. Main definitions and results

* **Open hypotheses for the sector (`SectorHypothesis`):**
  * `IsingFrameSys`: a `Λ = 15` diagonal-ODE mixed-correlator solution `isingMixedODE 15 ds de`
    inside the proved frame `[1/2, 5184/10000] × [1/2, 73/50]`.
  * `IsingIslandSectorClosed`: every solution of `IsingFrameSys` lies in the open target box
    `(517/1000, 5195/10000) × (7/5, 57/40)`.
  * `IsingIslandSlabExclusions`: the three slab exclusions (left, bottom, top) together with
    `IsingIslandSlabExclusions.toSectorClosed`.
  * `IsingIslandRemainingCells`: the exact 5 uncovered rational cells (`bottomHole0..2`,
    `leftHole0..1`) from `PR #376`.
* **3D CFT critical exponents and exact scaling relations (`ScalingRelations`):**
  * `eta`, `nu`, `alpha`, `beta`, `gamma`, `delta`.
  * `josephson_hyperscaling` (`α + 3ν = 2`), `rushbrooke_scaling` (`α + 2β + γ = 2`),
    `fisher_scaling` (`γ = (2 - η)ν`), `widom_scaling` (`γ = β(δ - 1)`),
    `hyperscaling_delta` (`2βδ - γ = 3ν`), `buckingham_gunton` (`3(δ - 1)/(δ + 1) = 2 - η`).
* **Sharp six-exponent brackets and universality separation (`SectorCapstone`):**
  * `isingIsland_six_exponents_of_sector`: sharp rational intervals on all six 3D Ising critical
    exponents under `IsingIslandSectorClosed`:
    * `17/500 < η ≤ 46/1250`,
    * `5/8 < ν < 40/63`,
    * `2/21 < α < 1/8`,
    * `517/1600 < β < 288/875`,
    * `1227/1000 < γ < 1966/1575`,
    * `517/108 ≤ δ < 2483/517`.
  * `isingIsland_universality_separation_of_sector`: every one of `(α, β, γ, δ, η, ν)` strictly
    separates the 3D Ising bootstrap sector from both 4D mean-field/Gaussian exponents
    `(0, 1/2, 1, 3, 0, 1/2)` and exact 2D Onsager Ising exponents `(0, 1/8, 7/4, 15, 1/4, 1)`.
  * `three_dim_ising_sector_unified_capstone`: combines unconditional 3D lattice Ising criticality
    (`m*(β_c(3)) = 0` and unique zero-field critical DLR Gibbs state) with the full six-exponent
    bootstrap island theorem under `IsingIslandSectorClosed`.
-/

@[expose] public section

open MeasureTheory

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D
namespace SectorCapstone

open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Sharpness

noncomputable section

/-! ## A. Open hypothesis statements for the 3D Ising bootstrap sector -/

section SectorHypothesis

/-- The P46-A target box endpoints, matching `Bootstrap3DMixedIslandBox`. -/
def boxSLo : ℝ := 517 / 1000
def boxSHi : ℝ := 5195 / 10000
def boxELo : ℝ := 7 / 5
def boxEHi : ℝ := 57 / 40

/-- Strip upper edge `Δ_σ ≤ 5184/10000` and `Λ = 7` scalar gap `Δ_ε ≤ 73/50`. -/
def frameSHi : ℝ := 5184 / 10000
def frameEHi : ℝ := 73 / 50

/-- A `Λ = 15` diagonal-ODE mixed-correlator crossing solution lying in the proved frame
`[1/2, 5184/10000] × [1/2, 73/50]`. Every solution of `isingIslandSysPDE (isingMixedODE 15)`
satisfies this predicate via `isingIslandSysPDE_frame`. -/
def IsingFrameSys.{u, v} (ds de : ℝ) : Prop :=
  1 / 2 ≤ ds ∧ ds ≤ frameSHi ∧ 1 / 2 ≤ de ∧ de ≤ frameEHi ∧
    isingMixedODE.{u, v} 15 (by decide) ds de

/-- No point of the closed slab `[a, b] × [c, d]` carries a solution of `Sys`. -/
def SectorSlabExcluded (Sys : ℝ → ℝ → Prop) (a b c d : ℝ) : Prop :=
  ∀ ds de : ℝ, a ≤ ds → ds ≤ b → c ≤ de → de ≤ d → ¬ Sys ds de

/-- No point of the closed rectangle `[sLo, sHi] × [eLo, eHi]` solves `isingMixedODE 15`. -/
def SectorRectExcluded.{u, v} (sLo sHi eLo eHi : ℝ) : Prop :=
  SectorSlabExcluded (isingMixedODE.{u, v} 15 (by decide)) sLo sHi eLo eHi

/-- Two adjacent excluded slabs along `Δ_σ = m` glue into one. -/
theorem sectorSlabExcluded_glue_s {Sys : ℝ → ℝ → Prop} {a m b c d : ℝ}
    (h₁ : SectorSlabExcluded Sys a m c d) (h₂ : SectorSlabExcluded Sys m b c d) :
    SectorSlabExcluded Sys a b c d := by
  intro ds de ha hb hc hd
  rcases le_total ds m with h | h
  · exact h₁ ds de ha h hc hd
  · exact h₂ ds de h hb hc hd

/-- Two adjacent excluded slabs along `Δ_ε = m` glue into one. -/
theorem sectorSlabExcluded_glue_e {Sys : ℝ → ℝ → Prop} {a b c m d : ℝ}
    (h₁ : SectorSlabExcluded Sys a b c m) (h₂ : SectorSlabExcluded Sys a b m d) :
    SectorSlabExcluded Sys a b c d := by
  intro ds de ha hb hc hd
  rcases le_total de m with h | h
  · exact h₁ ds de ha hb hc h
  · exact h₂ ds de ha hb h hd

/-- **Open hypothesis (closed-sector form): the `Λ = 15` 3D Ising bootstrap sector is closed.**
Every solution `(Δ_σ, Δ_ε)` of `IsingFrameSys` lies inside the open target box
`(517/1000, 5195/10000) × (7/5, 57/40)`. -/
def IsingIslandSectorClosed.{u, v} : Prop :=
  ∀ ds de : ℝ, IsingFrameSys.{u, v} ds de →
    boxSLo < ds ∧ ds < boxSHi ∧ boxELo < de ∧ de < boxEHi

/-- **Open hypothesis (three-slab form):** the left, bottom, and top slabs surrounding the target
box are excluded for `isingMixedODE 15`. (The right slab is empty because
`5184/10000 < 5195/10000`; the top slab is already 100% closed by landed tiles on `PR #376`.) -/
structure IsingIslandSlabExclusions.{u, v} : Prop where
  left : SectorSlabExcluded (isingMixedODE.{u, v} 15 (by decide))
    (1 / 2) boxSLo (1 / 2) frameEHi
  bottom : SectorSlabExcluded (isingMixedODE.{u, v} 15 (by decide))
    boxSLo frameSHi (1 / 2) boxELo
  top : SectorSlabExcluded (isingMixedODE.{u, v} 15 (by decide))
    boxSLo frameSHi boxEHi frameEHi

/-- The three-slab exclusion hypothesis immediately implies `IsingIslandSectorClosed`. -/
theorem IsingIslandSlabExclusions.toSectorClosed.{u, v}
    (h : IsingIslandSlabExclusions.{u, v}) : IsingIslandSectorClosed.{u, v} := by
  intro ds de ⟨hs0, hs1, he0, he1, hODE⟩
  have hs_gt : boxSLo < ds := by
    by_contra hle
    push Not at hle
    exact h.left ds de hs0 hle he0 he1 hODE
  have hs_lt : ds < boxSHi := by
    unfold frameSHi at hs1
    unfold boxSHi
    linarith
  have he_gt : boxELo < de := by
    by_contra hle
    push Not at hle
    exact h.bottom ds de hs_gt.le hs1 he0 hle hODE
  have he_lt : de < boxEHi := by
    by_contra hle
    push Not at hle
    exact h.top ds de hs_gt.le hs1 hle he1 hODE
  exact ⟨hs_gt, hs_lt, he_gt, he_lt⟩

/-- **Open hypothesis (exact 5-cell form):** the five uncovered rational cells left in the
`P46-C2b` slab-gluing cover (`PR #376`: 3 in the bottom slab, 2 in the left slab, <0.5% of the
slab area). Each field closes as soon as its pure-kernel tile theorem lands. -/
structure IsingIslandRemainingCells.{u, v} : Prop where
  bottomHole0 : SectorRectExcluded.{u, v} (517 / 1000) (5177 / 10000) (349 / 250) (7 / 5)
  bottomHole1 : SectorRectExcluded.{u, v} (10347 / 20000) (5177 / 10000)
    (33187 / 24000) (2767 / 2000)
  bottomHole2 : SectorRectExcluded.{u, v} (5177 / 10000) (324 / 625) (2793 / 2000) (7 / 5)
  leftHole0 : SectorRectExcluded.{u, v} (129 / 250) (1033 / 2000) (1379 / 1000) (4417 / 3200)
  leftHole1 : SectorRectExcluded.{u, v} (129 / 250) (517 / 1000) (4427 / 3200) (277 / 200)

/-- Any slab-gluing cover reducing the three slabs to `IsingIslandRemainingCells`, combined with
proofs of the five remaining cells, discharges `IsingIslandSectorClosed` unconditionally. -/
theorem isingIslandSectorClosed_of_remainingCells.{u, v}
    (hGlue : IsingIslandRemainingCells.{u, v} → IsingIslandSlabExclusions.{u, v})
    (hCells : IsingIslandRemainingCells.{u, v}) :
    IsingIslandSectorClosed.{u, v} :=
  (hGlue hCells).toSectorClosed

end SectorHypothesis

/-! ## B. 3D CFT critical exponents and exact scaling relations -/

section ScalingRelations

/-- Anomalous dimension `η = 2Δ_σ - 1` in `d = 3`. -/
def eta (ds : ℝ) : ℝ := 2 * ds - 1

/-- Correlation-length critical exponent `ν = 1 / (3 - Δ_ε)` in `d = 3`. -/
def nu (de : ℝ) : ℝ := 1 / (3 - de)

/-- Specific-heat critical exponent `α = 2 - 3ν` in `d = 3` (Josephson hyperscaling). -/
def alpha (de : ℝ) : ℝ := 2 - 3 * nu de

/-- Spontaneous-magnetization critical exponent `β = Δ_σ ν = (1 + η)ν / 2` in `d = 3`. -/
def beta (ds de : ℝ) : ℝ := ds * nu de

/-- Magnetic-susceptibility critical exponent `γ = (2 - η)ν = (3 - 2Δ_σ)ν` in `d = 3` (Fisher). -/
def gamma (ds de : ℝ) : ℝ := (2 - eta ds) * nu de

/-- Critical-isotherm exponent `δ = (5 - η)/(1 + η) = (3 - Δ_σ)/Δ_σ` in `d = 3`. -/
def delta (ds : ℝ) : ℝ := (3 - ds) / ds

/-- **Josephson hyperscaling relation (`d = 3`):** `α + 3ν = 2`. -/
theorem josephson_hyperscaling (de : ℝ) :
    alpha de + 3 * nu de = 2 := by
  unfold alpha
  ring

/-- **Fisher scaling relation:** `γ = (2 - η)ν`. -/
theorem fisher_scaling (ds de : ℝ) :
    gamma ds de = (2 - eta ds) * nu de :=
  rfl

/-- Alternative form of `β` in terms of `η` and `ν`: `β = (1 + η)ν / 2`. -/
theorem beta_eq_eta_nu (ds de : ℝ) :
    beta ds de = (1 + eta ds) * nu de / 2 := by
  unfold beta eta
  ring

/-- Alternative form of `γ` in terms of `Δ_σ` and `ν`: `γ = (3 - 2Δ_σ)ν`. -/
theorem gamma_eq_ds_nu (ds de : ℝ) :
    gamma ds de = (3 - 2 * ds) * nu de := by
  unfold gamma eta
  ring

/-- Alternative form of `δ` in terms of `η`: `δ = (5 - η)/(1 + η)`. -/
theorem delta_eq_eta {ds : ℝ} (hds : ds ≠ 0) :
    delta ds = (5 - eta ds) / (1 + eta ds) := by
  unfold delta eta
  have h2 : 1 + (2 * ds - 1) = 2 * ds := by ring
  rw [h2]
  field_simp [hds]
  ring

/-- **Rushbrooke scaling relation:** `α + 2β + γ = 2`. -/
theorem rushbrooke_scaling (ds de : ℝ) :
    alpha de + 2 * beta ds de + gamma ds de = 2 := by
  unfold alpha beta gamma eta
  ring

/-- **Widom scaling relation:** `γ = β(δ - 1)` for `Δ_σ ≠ 0`. -/
theorem widom_scaling {ds de : ℝ} (hds : ds ≠ 0) :
    gamma ds de = beta ds de * (delta ds - 1) := by
  unfold gamma beta delta eta
  field_simp [hds]
  ring

/-- **Hyperscaling relation with `δ` (`d = 3`):** `2βδ - γ = 3ν` for `Δ_σ ≠ 0`. -/
theorem hyperscaling_delta {ds de : ℝ} (hds : ds ≠ 0) :
    2 * beta ds de * delta ds - gamma ds de = 3 * nu de := by
  unfold beta delta gamma eta
  field_simp [hds]
  ring

/-- **Buckingham–Gunton scaling relation (`d = 3`):** `3(δ - 1)/(δ + 1) = 2 - η` for `Δ_σ ≠ 0`. -/
theorem buckingham_gunton {ds : ℝ} (hds : ds ≠ 0) :
    3 * (delta ds - 1) / (delta ds + 1) = 2 - eta ds := by
  unfold delta eta
  have h1 : (3 - ds) / ds + 1 = 3 / ds := by
    field_simp [hds]
    ring
  have h2 : (3 - ds) / ds - 1 = (3 - 2 * ds) / ds := by
    field_simp [hds]
    ring
  rw [h1, h2]
  field_simp [hds]
  ring

end ScalingRelations

/-! ## C. Certified six-exponent brackets and universality-class separation -/

section SectorCapstone

/-- **Sharp `(Δ_σ, Δ_ε)` coordinate box from the closed sector:**
`517/1000 < Δ_σ ≤ 5184/10000` and `7/5 < Δ_ε < 57/40`. -/
theorem isingIsland_dims_of_sector.{u, v} (hSec : IsingIslandSectorClosed.{u, v})
    {ds de : ℝ} (hS : IsingFrameSys.{u, v} ds de) :
    (517 / 1000 < ds ∧ ds ≤ 5184 / 10000) ∧ (7 / 5 < de ∧ de < 57 / 40) := by
  obtain ⟨hs0, -, he0, he1⟩ := hSec ds de hS
  have hs1 : ds ≤ 5184 / 10000 := hS.2.1
  unfold boxSLo at hs0
  unfold boxELo at he0
  unfold boxEHi at he1
  exact ⟨⟨hs0, hs1⟩, ⟨he0, he1⟩⟩

/-- **Six-exponent 3D Ising bootstrap capstone under the sector open hypothesis.**
From `IsingIslandSectorClosed` alone, every solution `(Δ_σ, Δ_ε)` of `IsingFrameSys` satisfies
sharp certified rational brackets on all six 3D Ising critical exponents `(η, ν, α, β, γ, δ)`:

* `17/500 < η ≤ 46/1250` (`0.034 < η ≤ 0.0368`),
* `5/8 < ν < 40/63` (`0.625 < ν < 0.63492...`),
* `2/21 < α < 1/8` (`0.09523... < α < 0.125`),
* `517/1600 < β < 288/875` (`0.323125 < β < 0.32914...`),
* `1227/1000 < γ < 1966/1575` (`1.227 < γ < 1.24825...`),
* `517/108 ≤ δ < 2483/517` (`4.78703... ≤ δ < 4.80270...`). -/
theorem isingIsland_six_exponents_of_sector.{u, v} (hSec : IsingIslandSectorClosed.{u, v})
    {ds de : ℝ} (hS : IsingFrameSys.{u, v} ds de) :
    (17 / 500 < eta ds ∧ eta ds ≤ 46 / 1250) ∧
    (5 / 8 < nu de ∧ nu de < 40 / 63) ∧
    (2 / 21 < alpha de ∧ alpha de < 1 / 8) ∧
    (517 / 1600 < beta ds de ∧ beta ds de < 288 / 875) ∧
    (1227 / 1000 < gamma ds de ∧ gamma ds de < 1966 / 1575) ∧
    (517 / 108 ≤ delta ds ∧ delta ds < 2483 / 517) := by
  obtain ⟨⟨hs0, hs1⟩, ⟨he0, he1⟩⟩ := isingIsland_dims_of_sector hSec hS
  have hη0 : 17 / 500 < eta ds := by unfold eta; linarith
  have hη1 : eta ds ≤ 46 / 1250 := by unfold eta; linarith
  have hpos3 : 0 < 3 - de := by linarith
  have hν0 : 5 / 8 < nu de := by
    unfold nu
    rw [div_lt_div_iff₀ (by norm_num) hpos3]
    linarith
  have hν1 : nu de < 40 / 63 := by
    unfold nu
    rw [div_lt_div_iff₀ hpos3 (by norm_num)]
    linarith
  have hα0 : 2 / 21 < alpha de := by unfold alpha; linarith
  have hα1 : alpha de < 1 / 8 := by unfold alpha; linarith
  have hβ0 : 517 / 1600 < beta ds de := by unfold beta; nlinarith
  have hβ1 : beta ds de < 288 / 875 := by unfold beta; nlinarith
  have hγ0 : 1227 / 1000 < gamma ds de := by rw [gamma_eq_ds_nu]; nlinarith
  have hγ1 : gamma ds de < 1966 / 1575 := by rw [gamma_eq_ds_nu]; nlinarith
  have hds_pos : 0 < ds := by linarith
  have hδ0 : 517 / 108 ≤ delta ds := by
    unfold delta
    rw [le_div_iff₀ hds_pos]
    linarith
  have hδ1 : delta ds < 2483 / 517 := by
    unfold delta
    rw [div_lt_iff₀ hds_pos]
    linarith
  exact ⟨⟨hη0, hη1⟩, ⟨hν0, hν1⟩, ⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩, ⟨hγ0, hγ1⟩, ⟨hδ0, hδ1⟩⟩

/-- **Strict 3D universality-class separation under the sector open hypothesis.**
Every one of the six critical exponents `(α, β, γ, δ, η, ν)` of a 3D Ising bootstrap solution in
the closed sector strictly separates 3D Ising criticality from both 4D mean-field/Gaussian theory
`(0, 1/2, 1, 3, 0, 1/2)` and exact 2D Onsager Ising criticality `(0, 1/8, 7/4, 15, 1/4, 1)`. -/
theorem isingIsland_universality_separation_of_sector.{u, v}
    (hSec : IsingIslandSectorClosed.{u, v}) {ds de : ℝ}
    (hS : IsingFrameSys.{u, v} ds de) :
    (0 < alpha de) ∧
    (1 / 8 < beta ds de ∧ beta ds de < 1 / 2) ∧
    (1 < gamma ds de ∧ gamma ds de < 7 / 4) ∧
    (3 < delta ds ∧ delta ds < 15) ∧
    (0 < eta ds ∧ eta ds < 1 / 4) ∧
    (1 / 2 < nu de ∧ nu de < 1) := by
  obtain ⟨⟨hη0, hη1⟩, ⟨hν0, hν1⟩, ⟨hα0, -⟩, ⟨hβ0, hβ1⟩, ⟨hγ0, hγ1⟩, ⟨hδ0, hδ1⟩⟩ :=
    isingIsland_six_exponents_of_sector hSec hS
  exact ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Unified 3D Ising Lattice + Bootstrap Sector Master Capstone.**
Combines in a single machine-checked theorem:
1. Unconditional 3D lattice Ising criticality (`m*(β_c(3)) = 0` and unique zero-field critical
   DLR Gibbs state from `CriticalMagnetizationZero`);
2. Under the single open hypothesis `IsingIslandSectorClosed`, sharp certified rational intervals
   on all six 3D Ising critical exponents `(η, ν, α, β, γ, δ)`, strict separation from both 4D
   mean-field and 2D Onsager universality classes, and all exact 3D scaling laws. -/
theorem three_dim_ising_sector_unified_capstone.{u, v} (hSec : IsingIslandSectorClosed.{u, v}) :
    -- (1) Unconditional 3D lattice Ising criticality
    (magnetization 3 (Ising.betaC 3) = 0 ∧
      ∀ (μ : Measure (ConfigSpace (Site 3)))
        [IsProbabilityMeasure μ],
        IsDLRState 3 (Ising.betaC 3) 0 μ →
        μ = (plusState 3 (Ising.betaC 3) 0 :
          Measure (ConfigSpace (Site 3)))) ∧
    -- (2) Bootstrap sector: sharp six-exponent brackets + strict 2D/4D separation + scaling laws
    (∀ ds de : ℝ, IsingFrameSys.{u, v} ds de →
      ((17 / 500 < eta ds ∧ eta ds ≤ 46 / 1250) ∧
        (5 / 8 < nu de ∧ nu de < 40 / 63) ∧
        (2 / 21 < alpha de ∧ alpha de < 1 / 8) ∧
        (517 / 1600 < beta ds de ∧ beta ds de < 288 / 875) ∧
        (1227 / 1000 < gamma ds de ∧ gamma ds de < 1966 / 1575) ∧
        (517 / 108 ≤ delta ds ∧ delta ds < 2483 / 517)) ∧
      ((0 < alpha de) ∧
        (1 / 8 < beta ds de ∧ beta ds de < 1 / 2) ∧
        (1 < gamma ds de ∧ gamma ds de < 7 / 4) ∧
        (3 < delta ds ∧ delta ds < 15) ∧
        (0 < eta ds ∧ eta ds < 1 / 4) ∧
        (1 / 2 < nu de ∧ nu de < 1)) ∧
      (alpha de + 3 * nu de = 2 ∧
        alpha de + 2 * beta ds de + gamma ds de = 2 ∧
        gamma ds de = beta ds de * (delta ds - 1))) := by
  refine ⟨⟨ising_magnetization_betaC_three_eq_zero,
    fun μ _ hμ => ising_gibbs_unique_at_betaC_three μ hμ⟩, fun ds de hS => ?_⟩
  have hds_ne : ds ≠ 0 := by
    have h := (isingIsland_dims_of_sector hSec hS).1.1
    linarith
  exact ⟨isingIsland_six_exponents_of_sector hSec hS,
    isingIsland_universality_separation_of_sector hSec hS,
    ⟨josephson_hyperscaling de, rushbrooke_scaling ds de, widom_scaling hds_ne⟩⟩

end SectorCapstone

end

end SectorCapstone
end Bootstrap3D
end Criticality
end Ising
end StatMech
