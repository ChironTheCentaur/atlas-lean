/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3FamA3D
public import MathlibExt.Analysis.Scattering.Chi3FamB3D
public import MathlibExt.Analysis.Scattering.Chi3R4Inv3D

/-!
# χ⁽³⁾ Lemma T₂ glue: the waves of the two families (FROZEN STATEMENTS, 15VS7, 12-26 ~14:15Z)

Wave number 1. Family A (parameter `u ∈ (0, 1/2]`, labels `0 = e, 1 = z, 2 = zp` as in `Chi3FamA`):
`wA u 1 = (2√2/(3u))·(i·3/8(1−u²), −3/4·u, 3/8(1+u²))`, `wA u 2` the same with the first entry negated,
`wA u 0 = (0, √2/2, −√2/2)`; total `wA u 1 + wA u 2 + 2 wA u 0 = sA u · e₃`, `sA u = (1−u)²/(√2 u)`.
Family B (parameter `v ∈ [0, 1/2]`, labels `0..3 = a, b, c, d`): `wB v 0 = (1−v², 0, 2v)/(1+v²)`,
`wB v 1 = (−(1−v²), 0, 2v)/(1+v²)`, `wB v 2 = (0,1,1)/√2`, `wB v 3 = −wB v 2`; total `sB v · e₃`,
`sB v = 4v/(1+v²)`.
`WavesAStmt` / `WavesBStmt`: each wave has `ζ·ζ = 1` and is orthogonal (bilinear) to both polarizations
of its label (`polT`, evaluated at the parameter), the four waves of every slot assignment add up to
`s·e₃`, and `nsq ζ ≤ (s + 2)²`. `CoverStmt`: every `s ≥ 0` is reached, by A when `s ≥ √2/4` and by B when
`s ≤ 8/5`.
-/

@[expose] public section

noncomputable section

open Complex

namespace MathlibExt.Analysis.Scattering.Chi3R4Waves

open MathlibExt.Analysis.Scattering.Chi3Reflect3D MathlibExt.Analysis.Scattering.Chi3R4Inv
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-- Family A waves, by label. -/
def wA (u : ℝ) : ℕ → Fin 3 → ℂ
  | 0 => ![0, ((√2 / 2 : ℝ) : ℂ), ((-(√2 / 2) : ℝ) : ℂ)]
  | 1 => ![I * ((√2 / 4 * (1 - u ^ 2) / u : ℝ) : ℂ), ((-(√2 / 2) : ℝ) : ℂ), ((√2 / 4 * (1 + u ^ 2) / u : ℝ) : ℂ)]
  | _ => ![-(I * ((√2 / 4 * (1 - u ^ 2) / u : ℝ) : ℂ)), ((-(√2 / 2) : ℝ) : ℂ),
      ((√2 / 4 * (1 + u ^ 2) / u : ℝ) : ℂ)]

/-- Family A frequency size. -/
def sA (u : ℝ) : ℝ := (1 - u) ^ 2 / (√2 * u)

/-- Family B waves, by label. -/
def wB (v : ℝ) : ℕ → Fin 3 → ℂ
  | 0 => ![(((1 - v ^ 2) / (1 + v ^ 2) : ℝ) : ℂ), 0, ((2 * v / (1 + v ^ 2) : ℝ) : ℂ)]
  | 1 => ![((-(1 - v ^ 2) / (1 + v ^ 2) : ℝ) : ℂ), 0, ((2 * v / (1 + v ^ 2) : ℝ) : ℂ)]
  | 2 => ![0, ((1 / √2 : ℝ) : ℂ), ((1 / √2 : ℝ) : ℂ)]
  | _ => ![0, ((-(1 / √2) : ℝ) : ℂ), ((-(1 / √2) : ℝ) : ℂ)]

/-- Family B frequency size. -/
def sB (v : ℝ) : ℝ := 4 * v / (1 + v ^ 2)

/-- Polarization `c` of label `L`, evaluated (`polT` of the family's data module). -/
def polA (u : ℝ) (L c : ℕ) : Fin 3 → ℂ := pv (u : ℂ) fun i => ((Chi3FamA.polT.getD L []).getD c []).getD i []
/-- Same for family B. -/
def polB (v : ℝ) (L c : ℕ) : Fin 3 → ℂ := pv (v : ℂ) fun i => ((Chi3FamB.polT.getD L []).getD c []).getD i []

/-- Family A: admissible, orthogonal to the label's polarizations, total `sA u · e₃` for every assignment, sizes. -/
def WavesAStmt : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 / 2 →
    (∀ L < 3, ∑ i, wA u L i ^ 2 = 1) ∧
    (∀ L < 3, ∀ c < 2, ∑ i, polA u L c i * wA u L i = 0) ∧
    (∀ a ∈ Chi3FamA.asgs, ∀ i, (a.map fun L => wA u L i).sum = ![0, 0, ((sA u : ℝ) : ℂ)] i) ∧
    (∀ L < 3, nsq (wA u L) ≤ (sA u + 2) ^ 2)

/-- Family B: the same, with `sB`. -/
def WavesBStmt : Prop :=
  ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 →
    (∀ L < 4, ∑ i, wB v L i ^ 2 = 1) ∧
    (∀ L < 4, ∀ c < 2, ∑ i, polB v L c i * wB v L i = 0) ∧
    (∀ a ∈ Chi3FamB.asgs, ∀ i, (a.map fun L => wB v L i).sum = ![0, 0, ((sB v : ℝ) : ℂ)] i) ∧
    (∀ L < 4, nsq (wB v L) ≤ (sB v + 2) ^ 2)

/-- Every frequency size is reached: by family A when `s ≥ √2/4`, by family B when `s ≤ 8/5`. -/
def CoverStmt : Prop :=
  (∀ s : ℝ, √2 / 4 ≤ s → ∃ u : ℝ, 0 < u ∧ u ≤ 1 / 2 ∧ sA u = s) ∧
  (∀ s : ℝ, 0 ≤ s → s ≤ 8 / 5 → ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 / 2 ∧ sB v = s)

end MathlibExt.Analysis.Scattering.Chi3R4Waves
