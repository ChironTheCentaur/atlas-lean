/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellNonVacuity3D
public import MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

/-!
# Non-vacuity of Theorem T's hypothesis with `χ ≠ χ′` (χ⁽³⁾ line, rung R6)

For every radius `r₁ > 0` there are sizes `ρ₀, r₀ ∈ (0, r₁]` such that, for every `δ > 0`, two
**different** tensors in `𝒯(a, M)` have `δ`-close data in the sense of R0's `TDataClose`. The
pair is the Kerr pair of Theorem K's example (`kerrNonVacuousK`), taken as Kerr tensors
`kerrT q`, `kerrT q′`: R0's `polT_kerrT` turns Kerr solutions into tensor solutions.

* `tClass_kerrT`: `q ∈ 𝒦(a, M)` gives `kerrT q ∈ 𝒯(a, M)`.
* `isSmallSolT_kerrT`: a small Kerr solution is a small tensor solution for `kerrT q`.
* `chi3NonVacuousT`: the statement above.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

lemma tClass_kerrT {a M : ℝ} (hM : 0 ≤ M) {q : R3 → ℝ} (hq : KClass a M q) :
    TClass a M (kerrT q) := by
  refine ⟨tSymm_kerrT q, fun i j k l => ?_⟩
  set t : ℝ := ((if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)) / 2 with ht
  have ht0 : 0 ≤ t := by rw [ht]; split_ifs <;> norm_num
  have ht1 : t ≤ 1 := by rw [ht]; split_ifs <;> norm_num
  have e : (fun x => kerrT q x i j k l) = fun x => t * q x := by
    funext x; simp only [kerrT, ht]; ring
  rw [e]
  refine kClass_mono (kClass_const_mul hq t) (by positivity) ?_
  rw [abs_of_nonneg ht0]
  nlinarith

lemma kerrT_diag (q : R3 → ℝ) (x : R3) : kerrT q x 0 0 0 0 = q x := by
  simp only [kerrT, and_self, ite_true]
  ring

lemma isSmallSolT_kerrT {q : R3 → ℝ} {k r₀ : ℝ} {v u : VF} (h : IsSmallSolK q k r₀ v u) :
    IsSmallSolT (kerrT q) k r₀ v u :=
  ⟨h.1, fun x hx => by rw [polT_kerrT]; exact h.2.1 x hx, h.2.2.1, h.2.2.2⟩

lemma tDataClose_kerrT {k ρ₀ r₀ δ : ℝ} {q q' : R3 → ℝ} (h : KDataClose k ρ₀ r₀ δ q q') :
    TDataClose k ρ₀ r₀ δ (kerrT q) (kerrT q') := fun v hv hvρ => by
  obtain ⟨u, u', hu, hu', hd⟩ := h v hv hvρ
  exact ⟨u, u', isSmallSolT_kerrT hu, isSmallSolT_kerrT hu', hd⟩

/-- **Non-vacuity of Theorem T's hypothesis with `χ ≠ χ′`.** -/
def Chi3NonVacuousT : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k → (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
    ∀ r₁ : ℝ, 0 < r₁ → ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ δ : ℝ, 0 < δ → ∃ χ χ' : Tens4, TClass a M χ ∧ TClass a M χ' ∧ χ ≠ χ' ∧
        TDataClose k ρ₀ r₀ δ χ χ'

theorem chi3NonVacuousT : Chi3NonVacuousT := by
  intro a ha ha2 M hM k hk hk2 r₁ hr₁
  obtain ⟨ρ₀, r₀, h1, h2, h3, h4, H⟩ := kerrNonVacuousK a ha ha2 M hM k hk hk2 r₁ hr₁
  refine ⟨ρ₀, r₀, h1, h2, h3, h4, fun δ hδ => ?_⟩
  obtain ⟨q, q', hq, hq', hne, hD⟩ := H δ hδ
  refine ⟨kerrT q, kerrT q', tClass_kerrT hM.le hq, tClass_kerrT hM.le hq', fun he => hne ?_,
    tDataClose_kerrT hD⟩
  funext x
  rw [← kerrT_diag q x, ← kerrT_diag q' x, he]

end MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D
