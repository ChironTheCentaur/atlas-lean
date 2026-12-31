/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
public import MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D

/-!
# SUV Lemma `lemma:A` for the weights of the SU identity (W1b on W1a)

The weights of `SUVHamiltonianIdentity3D` are `suvA F j z τ` (SUV's `A^j_i`, eq. (4)) and the
corrected `suvB Gm₁ F r z τ`, evaluated at the exit time `τ`. In SUV coordinates `p = (x, q, λ)`
given by a chart `κc : Coord Q → Phase3` into the phase space, with `τ = exitTime α δ`:

* `suvA_edge_bound`: every edge word of `p ↦ suvA F j (κc p) (τ_δ p) + ½ eʲ` is `≤ C √δ` on SUV's
  region (SUV: `A = -½ δ + O(√δ)` in `C^k_sc`);
* `suvB_edge_bound`: every edge word of `p ↦ suvB Gm₁ F r (κc p) (τ_δ p)` is `≤ C √δ`, hence
  bounded (SUV: `B = O(1)`; the corrected weight vanishes at `τ = 0`, `suvB_zero`, which gives the
  stronger rate).

Named inputs (not proved here): joint smoothness of `(p, t) ↦ F.DΦ (κc p) t` (the flow package,
W1c), smoothness of `p ↦ Gm₁ (κc p).1`, and `ExitTimeHyp` for the level curve in the chart
(NL-2's normal coordinates; the convexity constant comes from the foliation margin).

Credit: P. Stefanov, G. Uhlmann, A. Vasy, Ann. of Math. 194 (2021), Lemmas `lemma:tau`, `lemma:A`.
-/

@[expose] public section

open Set
open scoped ContDiff
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.SUVWeightEdgeBounds3D

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  {Gm₁ Gm₂ : CoMetric3D} {DGm₂ : CoDeriv3D}
  {α : Coord Q → ℝ → ℝ} {Uq Kq : Set Q} {r₀ t₁ κ Λ₀ : ℝ}

/-- **SUV Lemma `lemma:A` for `A`.** `‖w (A(τ_δ) + ½ eʲ)‖ ≤ C √δ` on SUV's region, every edge word
`w`, uniformly in `δ ∈ (0, δ₁]`. -/
theorem suvA_edge_bound (F : HamFlow Gm₂ DGm₂) (κc : Coord Q → Phase3)
    (hD : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => F.DΦ (κc z.1) z.2))
    (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) (hKq : IsCompact Kq) (hKU : Kq ⊆ Uq)
    (j : Fin 3) (w : List (EdgeOp Q)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, SUVRegion Kq Λ₀ δ p →
      ‖edgeWord w (fun p => suvA F j (κc p) (exitTime α δ p) - (-(1 / 2 : ℝ)) • eDual j) p‖ ≤
        C * Real.sqrt δ := by
  have hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => suvA F j (κc z.1) z.2) := by
    unfold suvA
    exact (contDiff_const (c := (-(1 / 2) : ℝ))).smul
      (contDiff_snd.comp (hD.clm_apply contDiff_const))
  exact weight_edge_bound_sqrt h hΛ hKq hKU hW _ (fun p => suvA_zero F j (κc p)) w

/-- **SUV Lemma `lemma:A` for the corrected `B`.** `‖w B(τ_δ)‖ ≤ C √δ` on SUV's region, every edge
word `w`, uniformly in `δ ∈ (0, δ₁]`. -/
theorem suvB_edge_bound (F : HamFlow Gm₂ DGm₂) (κc : Coord Q → Phase3)
    (hD : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => F.DΦ (κc z.1) z.2))
    (hG : ContDiff ℝ ∞ (fun p => Gm₁ (κc p).1))
    (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) (hKq : IsCompact Kq) (hKU : Kq ⊆ Uq)
    (r : Fin 3) (w : List (EdgeOp Q)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, SUVRegion Kq Λ₀ δ p →
      ‖edgeWord w (fun p => suvB Gm₁ F r (κc p) (exitTime α δ p) - 0) p‖ ≤ C * Real.sqrt δ := by
  have hW : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => suvB Gm₁ F r (κc z.1) z.2) := by
    unfold suvB
    have hv : ContDiff ℝ ∞ (fun z : Coord Q × ℝ => ((Gm₁ (κc z.1).1 (eDual r), (0 : Cov3)) :
        Phase3)) :=
      ((hG.comp contDiff_fst).clm_apply contDiff_const).prodMk contDiff_const
    exact contDiff_snd.comp (hD.clm_apply hv)
  exact weight_edge_bound_sqrt h hΛ hKq hKU hW _ (fun p => suvB_zero F r (κc p)) w

end MathlibExt.Analysis.Scattering.SUVWeightEdgeBounds3D
