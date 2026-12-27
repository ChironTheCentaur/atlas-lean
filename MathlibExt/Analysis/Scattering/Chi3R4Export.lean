/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellPlane3D

set_option linter.style.longLine false

/-! χ⁽³⁾ R4 export, DRAFT TO FREEZE (15VS7 + VTTmaH, 12-26). Statement only: `lemmaT2Stmt` is a `Prop`, not proved.
Conventions are Theorem K's (`KerrMaxwellPlane3D`): slot b is the conjugated one, frequency `ζa − ζ̄b + ζc + ζ0 = −ξ`,
data plane waves `p e^{iζ·x}` with `ζ·ζ = k²`, `p·ζ = 0`, unit polarizations `nsq p = 1`. -/

-- Module wrapper only (header, `@[expose] public section`, line-length linter off above): the body
-- below is the frozen R4 export chi3/r4/Chi3R4Export.lean (sha256 c53f69cd…) unchanged.
@[expose] public section

open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D

namespace MathlibExt.Analysis.Scattering.Chi3R4

/-- A complex 4-tensor (the Fourier coefficient χ̂(ξ) of the difference). -/
abbrev CTens4 := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ

/-- Symmetry in the two unconjugated field slots (j, l). -/
def IsSymJL (X : CTens4) : Prop := ∀ i j k l, X i j k l = X i l k j

/-- Squared Frobenius norm over all 81 entries. -/
noncomputable def frobSq (X : CTens4) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ‖X i j k l‖ ^ 2

/-- The tensor symbol of one configuration: `Σ X_ijkl p0_i (pa_j pc_l + pc_j pa_l) p̄b_k`
(the polarized `χ_ijkl E0_i E_j Ē_k E_l`, slot k conjugated). For the symmetric Kerr tensor
`X = q(δ_ij δ_kl + δ_il δ_kj)/2` (kerrT in chi3/r0) it is `q·symK`; `X = q·δ_ik δ_jl` gives `2q(p0·p̄b)(pa·pc)`. -/
def symT (X : CTens4) (pa pb pc p0 : Fin 3 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, X i j k l * p0 i * (pa j * pc l + pc j * pa l) * star (pb k)

/-- The constant. The certificate gives 4.50·10⁵ (polynomial polarizations) × 5.125 (their norms) ≈ 2.30·10⁶;
`KT = 10⁷` leaves room for the slack of the Lean estimates (a factor ≈ 4.3). -/
def KT : ℝ := 10000000

/-- **Lemma T₂ (R4 export).** For every wave number `k > 0` and every `ξ ∈ ℝ³` there is a finite family of
admissible four-wave configurations, with sizes `|ζ| ≤ |ξ| + 2k`, whose symbols control every (j,l)-symmetric
tensor with the constant `KT`, independent of `k` and `ξ`. -/
def lemmaT2Stmt : Prop :=
  ∀ k : ℝ, 0 < k → ∀ ξ : R3, ∃ n : ℕ, ∃ ζa ζb ζc ζ0 pa pb pc p0 : Fin n → Fin 3 → ℂ,
    (∀ r, IsMaxData k (planeWave (ζa r) (pa r)) ∧ IsMaxData k (planeWave (ζb r) (pb r)) ∧
      IsMaxData k (planeWave (ζc r) (pc r)) ∧ IsMaxData k (planeWave (ζ0 r) (p0 r))) ∧
    (∀ r i, freqK (ζa r) (ζb r) (ζc r) (ζ0 r) i = ((-ξ i : ℝ) : ℂ)) ∧
    (∀ r, nsq (pa r) = 1 ∧ nsq (pb r) = 1 ∧ nsq (pc r) = 1 ∧ nsq (p0 r) = 1) ∧
    (∀ r, nsq (ζa r) ≤ (QuadGradForward3D.eNorm ξ + 2 * k) ^ 2 ∧ nsq (ζb r) ≤ (QuadGradForward3D.eNorm ξ + 2 * k) ^ 2 ∧
      nsq (ζc r) ≤ (QuadGradForward3D.eNorm ξ + 2 * k) ^ 2 ∧ nsq (ζ0 r) ≤ (QuadGradForward3D.eNorm ξ + 2 * k) ^ 2) ∧
    ∀ X : CTens4, IsSymJL X → ∀ B : ℝ, (∀ r, ‖symT X (pa r) (pb r) (pc r) (p0 r)‖ ≤ B) →
      Real.sqrt (frobSq X) ≤ KT * B

end MathlibExt.Analysis.Scattering.Chi3R4
