/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D

/-!
# Disjoint Source / Receiver Partial-Data 3D Calderón with Known Collar (`AH90`)

Sources (Dirichlet traces) are supported in one open rectangle `Γ_D` of the front face
`{x 0 = L/2}` of the cube `Q_L`, and the Neumann flux is only read on a second open rectangle
`Γ_N` of the same face. `Γ_D` and `Γ_N` may be **disjoint**.

## Main results

1. `HasEqualWeakH1DisjointPatchMeasurableDtN`: equality of the weak `H¹(Q_L)` conormal DtN
   pairings `⟨Λ_{A₁} g, h⟩ = ⟨Λ_{A₂} g, h⟩` for every `g ∈ C²(ℝ³)` vanishing on `∂Q_L \ Γ_D`
   and every `h ∈ C²(ℝ³)` vanishing on `∂Q_L \ Γ_N` (continuous-tensor twin
   `HasEqualWeakH1DisjointPatchDtN`, and the equivalence between them).
2. `disjoint_patch_alessandrini_iff`: the **exact localized Alessandrini identity**, valid for
   ANY pair of measurable `L∞` uniformly elliptic symmetric tensors (no collar): the localized
   data agree iff `∫_{Q_L} (∇u₂ʰ)ᵀ (A₁ - A₂) ∇u₁ᵍ = 0` for all such `g, h`, where `u_kᵍ` is the
   weak `A_k`-harmonic Dirichlet lift of `g`.
3. `hasEqualWeakH1MeasurableAnisoDtN_of_disjoint_patch_known_collar`: if both tensors equal `1`
   a.e. outside `closedBall 0 R` (`2 R < L`), the disjoint localized data determine the
   **full-boundary** weak `H¹` DtN pairing.
4. Uniqueness corollaries: `γ₁ = γ₂` for `C¹` isotropic conductivities (via Haberman–Tataru,
   `AH60`) and `A = 1` a.e. for `L∞` monotone anisotropic tensors (via `AH64`).
5. `disjoint_patch_test_pair_witness`: explicit `C²` source/receiver traces with disjoint
   supports, showing the hypothesis really only pairs data on disjoint pieces of the boundary.

## Honest scope

The uniqueness part uses the known collar: for a fixed source `g`, `w = u₁ - u₂ ∈ H¹₀(Q_L)` is
weakly harmonic in the collar and has zero flux on `Γ_N`, so it vanishes on the collar
(`AH65`'s unique-continuation mechanism,
`weakAnisoDtNPairingMeas_eq_all_right_of_patch_known_collar`);
this is applied once from `Γ_N` and, after the symmetry `⟨Λ g, h⟩ = ⟨Λ h, g⟩`, once from `Γ_D`.
No Carleman estimate is used.

NOT covered:
* disjoint-data uniqueness without a known collar near the boundary (open in 3D in general);
* the Kenig–Sjöstrand–Uhlmann (2007) / Chung front-face–back-face results, whose input and
  output sets cover complementary faces relative to a point outside the convex hull and
  always overlap, so they are not disjoint-data results;
* rectangles on faces other than `{x 0 = L/2}`, or on two different faces.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DisjointSourceMeasPartialData3D

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D

/-! ## Section 1: Disjoint localized data and the localized Alessandrini identity -/

section Definitions

/-- **Disjoint source/receiver localized weak `H¹` DtN equality (measurable `L∞` tensors).**
Sources `g ∈ C²(ℝ³)` vanish on `∂Q_L` outside the front-face rectangle
`Γ_D = {L/2} × (a₁, b₁) × (a₂, b₂)`; receivers `h ∈ C²(ℝ³)` vanish outside
`Γ_N = {L/2} × (c₁, d₁) × (c₂, d₂)`. No relation between `Γ_D` and `Γ_N` is assumed. -/
def HasEqualWeakH1DisjointPatchMeasurableDtN {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ g →
    VanishesOutsidePatch3D L c₁ d₁ c₂ d₂ h →
    weakAnisoDtNPairingMeas hL hc_min hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairingMeas hL hc_min hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

/-- Continuous-tensor twin of `HasEqualWeakH1DisjointPatchMeasurableDtN`. -/
def HasEqualWeakH1DisjointPatchDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ g →
    VanishesOutsidePatch3D L c₁ d₁ c₂ d₂ h →
    weakAnisoDtNPairing hL hc_min hA₁_cont hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairing hL hc_min hA₂_cont hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

/-- The measurable and continuous disjoint localized predicates agree for continuous tensors. -/
theorem hasEqualWeakH1DisjointPatchMeasurableDtN_iff_continuous {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) :
    HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂
        (isMeasurableAnisoElliptic_of_continuous hA₁_cont hE₁)
        (isMeasurableAnisoElliptic_of_continuous hA₂_cont hE₂) ↔
      HasEqualWeakH1DisjointPatchDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂
        hA₁_cont hA₂_cont hE₁ hE₂ := by
  constructor <;> intro H g h hg hh hgD hhN
  · have h1 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₁_cont hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    have h2 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₂_cont hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    rw [← h1, ← h2]
    exact H g h hg hh hgD hhN
  · have h1 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₁_cont hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    have h2 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₂_cont hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    rw [h1, h2]
    exact H g h hg hh hgD hhN

/-- Full-boundary weak `H¹` DtN equality implies the disjoint localized one (so the hypothesis
of the main theorem is satisfiable whenever the full data agree). -/
theorem hasEqualWeakH1DisjointPatchMeasurableDtN_of_full {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    (hfull : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hE₁ hE₂ :=
  fun g h hg hh _ _ => hfull g h hg hh

/-- Same-patch local data (`AH65`) is the special case `Γ_D = Γ_N`. -/
theorem hasEqualWeakH1LocalPatchMeasurableDtN_iff_disjoint_self {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (a₁ b₁ a₂ b₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) :
    HasEqualWeakH1LocalPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ hE₁ hE₂ ↔
      HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ a₁ b₁ a₂ b₂ hE₁ hE₂ :=
  Iff.rfl

/-- **Exact localized Alessandrini identity** for one source `g` supported in `Γ_D` and one
receiver `h` supported in `Γ_N`, for ANY measurable `L∞` tensors:
`⟨Λ_{A₁} g, h⟩ - ⟨Λ_{A₂} g, h⟩ = ∫_{Q_L} (∇u₂ʰ)ᵀ (A₁ - A₂) (∇u₁ᵍ) dx`. -/
theorem localized_alessandrini_identity {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    weakAnisoDtNPairingMeas hL hc_min hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) -
      weakAnisoDtNPairingMeas hL hc_min hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      h1AnisoBilin L (fun x => A₁ x - A₂ x)
        (weakAnisoDirichletLiftMeas hL hc_min hE₂ (embH1 L hL h (hh.of_le (by norm_num))))
        (weakAnisoDirichletLiftMeas hL hc_min hE₁ (embH1 L hL g (hg.of_le (by norm_num)))) :=
  weak_aniso_alessandrini_H1_meas hL hc_min hE₁ hE₂ _ _

/-- **Localized Alessandrini criterion:** the disjoint localized data agree iff the
interior bilinear form `∫ (∇u₂ʰ)ᵀ (A₁ - A₂) ∇u₁ᵍ` vanishes for every source `g` supported in
`Γ_D` and every receiver `h` supported in `Γ_N`. No collar or regularity is assumed. -/
theorem disjoint_patch_alessandrini_iff {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) :
    HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hE₁ hE₂ ↔
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ g →
        VanishesOutsidePatch3D L c₁ d₁ c₂ d₂ h →
        h1AnisoBilin L (fun x => A₁ x - A₂ x)
          (weakAnisoDirichletLiftMeas hL hc_min hE₂ (embH1 L hL h (hh.of_le (by norm_num))))
          (weakAnisoDirichletLiftMeas hL hc_min hE₁
            (embH1 L hL g (hg.of_le (by norm_num)))) = 0 := by
  constructor
  · intro H g h hg hh hgD hhN
    rw [← localized_alessandrini_identity hL hc_min hE₁ hE₂ g h hg hh,
      H g h hg hh hgD hhN, sub_self]
  · intro H g h hg hh hgD hhN
    have h0 := H g h hg hh hgD hhN
    rw [← localized_alessandrini_identity hL hc_min hE₁ hE₂ g h hg hh] at h0
    exact sub_eq_zero.mp h0

end Definitions

/-! ## Section 2: Disjoint localized data determine the full DtN under a known collar -/

section CollarUpgrade

/-- **Disjoint source/receiver data → full-boundary weak `H¹` DtN (`AH90` main reduction).**
For measurable `L∞` uniformly elliptic symmetric tensors `A₁, A₂` equal to `1` a.e. outside
`closedBall 0 R` (`0 ≤ R`, `2 R < L`), equality of the pairings for sources supported in the
front-face rectangle `Γ_D` and receivers supported in the front-face rectangle `Γ_N` forces
equality for ALL `C²` sources and receivers. `Γ_D` and `Γ_N` may be disjoint. -/
theorem hasEqualWeakH1MeasurableAnisoDtN_of_disjoint_patch_known_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hloc : HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂
      hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ := by
  -- Pass 1 (unique continuation from the receiver patch `Γ_N`): every source supported in
  -- `Γ_D` gives equal pairings against ALL receivers.
  have hpass1 : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ g →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) :=
    fun g h hg hh hgD =>
      weakAnisoDtNPairingMeas_eq_all_right_of_patch_known_collar hL hR hRL hc_min
        hc₁ h3 hd₁ hc₂ h4 hd₂ hE₁ hE₂ hA₁_collar hA₂_collar hg
        (fun φ hφ hφN => hloc g φ hg hφ hgD hφN) h hh
  -- Pass 2 (symmetry, then unique continuation from the source patch `Γ_D`).
  intro g h hg hh
  refine weakAnisoDtNPairingMeas_eq_all_right_of_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ hE₁ hE₂ hA₁_collar hA₂_collar hg (fun φ hφ hφD => ?_) h hh
  rw [weakAnisoDtNPairingMeas_symm hL hc_min hE₁, weakAnisoDtNPairingMeas_symm hL hc_min hE₂]
  exact hpass1 φ g hφ hg hφD

/-- Continuous-tensor counterpart of
`hasEqualWeakH1MeasurableAnisoDtN_of_disjoint_patch_known_collar`. -/
theorem hasEqualWeakH1AnisoDtN_of_disjoint_patch_known_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hA₁_collar : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hloc : HasEqualWeakH1DisjointPatchDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂
      hA₁_cont hA₂_cont hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂ := by
  rw [← hasEqualWeakH1MeasurableAnisoDtN_iff_continuous hL hc_min hA₁_cont hA₂_cont hE₁ hE₂]
  exact hasEqualWeakH1MeasurableAnisoDtN_of_disjoint_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ hc₁ h3 hd₁ hc₂ h4 hd₂
    (isMeasurableAnisoElliptic_of_continuous hA₁_cont hE₁)
    (isMeasurableAnisoElliptic_of_continuous hA₂_cont hE₂)
    (Eventually.of_forall hA₁_collar) (Eventually.of_forall hA₂_collar)
    ((hasEqualWeakH1DisjointPatchMeasurableDtN_iff_continuous hL hc_min a₁ b₁ a₂ b₂
      c₁ d₁ c₂ d₂ hA₁_cont hA₂_cont hE₁ hE₂).mpr hloc)

end CollarUpgrade

/-! ## Section 3: Uniqueness corollaries -/

section Applications

/-- The identity tensor is uniformly elliptic with any constants `c_min ≤ 1 ≤ C_max`. -/
theorem id_elliptic_bounds {c_min C_max : ℝ} (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    (v : Fin 3 → ℝ) :
    c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ∧
      dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2) := by
  rw [Matrix.one_mulVec]
  have hsq : dotProduct v v = ∑ i : Fin 3, v i ^ 2 := by
    unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsq]
  have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- **`C¹` isotropic 3D Calderón uniqueness from disjoint source/receiver patches with known
collar (`AH90` + `AH60`).** `γ₁, γ₂ ∈ C¹(ℝ³)`, bounded in `[c_min, C_max]`, with
`tsupport (γ_k - 1) ⊆ closedBall 0 R`, `2 R < L`. Equal localized data with sources on `Γ_D`
and receivers on `Γ_N` (possibly disjoint front-face rectangles) force `γ₁ = γ₂`. -/
theorem disjoint_patch_c1_calderon_uniqueness_3D_H1
    {R L c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hloc : HasEqualWeakH1DisjointPatchDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    γ₁ = γ₂ := by
  have hcol : ∀ {γ : R3 → ℝ}, tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R →
      ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → isoMat3 γ x = 1 := by
    intro γ hsupp x hx
    have hnot : x ∉ tsupport (fun z => γ z - 1) := fun hm => hx (hsupp hm)
    have h0 : γ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ z - 1) hnot
    have h1x : γ x = 1 := sub_eq_zero.mp h0
    simp [isoMat3, h1x]
  have hfull := hasEqualWeakH1AnisoDtN_of_disjoint_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ hc₁ h3 hd₁ hc₂ h4 hd₂
    (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)
    (hcol hsupp₁) (hcol hsupp₂) hloc
  exact haberman_tataru_c1_calderon_3D_H1 hL hR hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hfull

/-- **`L∞` monotone anisotropic uniqueness (`A₂ ⪰ 1`) from disjoint source/receiver patches with
known collar (`AH90` + `AH64`).** -/
theorem disjoint_patch_measurable_aniso_monotone_ge_3D_H1
    {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≤ dotProduct v ((A₂ x).mulVec v))
    (hloc : HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂
      (isMeasurableAnisoElliptic_const Matrix.isSymm_one (id_elliptic_bounds hc_le hC_ge)) hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hfull := hasEqualWeakH1MeasurableAnisoDtN_of_disjoint_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ hc₁ h3 hd₁ hc₂ h4 hd₂
    (isMeasurableAnisoElliptic_const Matrix.isSymm_one (id_elliptic_bounds hc_le hC_ge)) hE₂
    (Eventually.of_forall fun _ _ => rfl) hA₂_collar hloc
  exact measurable_aniso_calderon_monotone_ge_const_bg_3D_H1 hL hc_min Matrix.isSymm_one
    (id_elliptic_bounds hc_le hC_ge) hE₂ hmono hfull

/-- **`L∞` monotone anisotropic uniqueness (`A₂ ⪯ 1`) from disjoint source/receiver patches with
known collar (`AH90` + `AH64`).** -/
theorem disjoint_patch_measurable_aniso_monotone_le_3D_H1
    {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((A₂ x).mulVec v) ≤ dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v))
    (hloc : HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂
      (isMeasurableAnisoElliptic_const Matrix.isSymm_one (id_elliptic_bounds hc_le hC_ge)) hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hfull := hasEqualWeakH1MeasurableAnisoDtN_of_disjoint_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ hc₁ h3 hd₁ hc₂ h4 hd₂
    (isMeasurableAnisoElliptic_const Matrix.isSymm_one (id_elliptic_bounds hc_le hC_ge)) hE₂
    (Eventually.of_forall fun _ _ => rfl) hA₂_collar hloc
  exact measurable_aniso_calderon_monotone_le_const_bg_3D_H1 hL hc_min Matrix.isSymm_one
    (id_elliptic_bounds hc_le hC_ge) hE₂ hmono hfull

end Applications

/-! ## Section 4: Disjointness witness -/

section Witness

/-- Bump on `ℝ` centred at `c` with outer radius `r` (`r > 0`), equal to `1` near `c`. -/
def bumpR (c r : ℝ) (hr : 0 < r) : ContDiffBump c :=
  ⟨r / 2, r, by positivity, by linarith⟩

theorem bumpR_zero {c r : ℝ} (hr : 0 < r) {t : ℝ} (ht : r ≤ |t - c|) : bumpR c r hr t = 0 :=
  (bumpR c r hr).zero_of_le_dist (by rw [Real.dist_eq]; exact ht)

theorem bumpR_center {c r : ℝ} (hr : 0 < r) : bumpR c r hr c = 1 :=
  (bumpR c r hr).one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_self, bumpR]; positivity)

/-- **Disjointness witness.** On the cube `Q_L`, the source rectangle
`Γ_D = {L/2} × (-3L/8, -L/8) × (-L/8, L/8)` and receiver rectangle
`Γ_N = {L/2} × (L/8, 3L/8) × (-L/8, L/8)` are disjoint, and there are smooth traces
`g` (supported in `Γ_D`) and `h` (supported in `Γ_N`), both nonzero at a front-face point,
whose product vanishes identically. So `HasEqualWeakH1DisjointPatchMeasurableDtN` with these
rectangles pairs data on genuinely disjoint pieces of `∂Q_L`. -/
theorem disjoint_patch_test_pair_witness {L : ℝ} (hL : 0 < L) :
    (∀ s : ℝ, ¬ ((-3 * L / 8 < s ∧ s < -L / 8) ∧ (L / 8 < s ∧ s < 3 * L / 8))) ∧
    ∃ g h : R3 → ℝ, ContDiff ℝ 2 g ∧ ContDiff ℝ 2 h ∧
      VanishesOutsidePatch3D L (-3 * L / 8) (-L / 8) (-L / 8) (L / 8) g ∧
      VanishesOutsidePatch3D L (L / 8) (3 * L / 8) (-L / 8) (L / 8) h ∧
      g (boxPoint b3 0 (L / 2) ![-L / 4, 0]) = 1 ∧
      h (boxPoint b3 0 (L / 2) ![L / 4, 0]) = 1 ∧
      ∀ x : R3, g x * h x = 0 := by
  have hr : 0 < L / 8 := by positivity
  have hrχ : 0 < L / 4 := by positivity
  let χ := bumpR (L / 2) (L / 4) hrχ
  let ηD := bumpR (-L / 4) (L / 8) hr
  let ηN := bumpR (L / 4) (L / 8) hr
  let η₂ := bumpR 0 (L / 8) hr
  let g : R3 → ℝ := fun x => χ (x 0) * ηD (x 1) * η₂ (x 2)
  let h : R3 → ℝ := fun x => χ (x 0) * ηN (x 1) * η₂ (x 2)
  have hχ0 : ∀ t, t ≤ L / 4 → χ t = 0 := fun t ht =>
    bumpR_zero hrχ (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
  have hη₂0 : ∀ t, t ≤ -L / 8 ∨ L / 8 ≤ t → η₂ t = 0 := fun t ht =>
    bumpR_zero hr (by
      rcases ht with ht | ht
      · rw [sub_zero, abs_of_neg (by linarith)]; linarith
      · rw [sub_zero, abs_of_pos (by linarith)]; exact ht)
  have hηD0 : ∀ t, t ≤ -3 * L / 8 ∨ -L / 8 ≤ t → ηD t = 0 := fun t ht =>
    bumpR_zero hr (by
      rcases ht with ht | ht
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith)
  have hηN0 : ∀ t, t ≤ L / 8 ∨ 3 * L / 8 ≤ t → ηN t = 0 := fun t ht =>
    bumpR_zero hr (by
      rcases ht with ht | ht
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith)
  have hcoord : ∀ (r : ℝ) (y : Fin 2 → ℝ), boxPoint b3 0 r y 0 = r := fun r y => by
    have hh := boxPoint_inner_same b3 0 r y
    rwa [show ⟪b3 0, boxPoint b3 0 r y⟫ = boxPoint b3 0 r y 0 by
      simp [b3, EuclideanSpace.inner_single_left]] at hh
  have hsucc : ∀ (r : ℝ) (y : Fin 2 → ℝ) (a : Fin 2),
      boxPoint b3 0 r y ((0 : Fin 3).succAbove a) = y a := fun r y a => by
    have hh := boxPoint_inner_succAbove b3 0 r y a
    rwa [show ⟪b3 ((0 : Fin 3).succAbove a), boxPoint b3 0 r y⟫ =
        boxPoint b3 0 r y ((0 : Fin 3).succAbove a) by
      simp [b3, EuclideanSpace.inner_single_left]] at hh
  have hp1 : ∀ (r : ℝ) (y : Fin 2 → ℝ), boxPoint b3 0 r y 1 = y 0 := fun r y => hsucc r y 0
  have hp2 : ∀ (r : ℝ) (y : Fin 2 → ℝ), boxPoint b3 0 r y 2 = y 1 := fun r y => hsucc r y 1
  have hdisj : ∀ s : ℝ, ¬ ((-3 * L / 8 < s ∧ s < -L / 8) ∧ (L / 8 < s ∧ s < 3 * L / 8)) :=
    fun s ⟨⟨_, hs⟩, ⟨hs', _⟩⟩ => by linarith
  refine ⟨hdisj, g, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((χ.contDiff.comp (by fun_prop)).mul (ηD.contDiff.comp (by fun_prop))).mul
      (η₂.contDiff.comp (by fun_prop))
  · exact ((χ.contDiff.comp (by fun_prop)).mul (ηN.contDiff.comp (by fun_prop))).mul
      (η₂.contDiff.comp (by fun_prop))
  · exact vanishesOutsidePatch3D_separable (R_cut := L / 4) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hχ0 hηD0 hη₂0
  · exact vanishesOutsidePatch3D_separable (R_cut := L / 4) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hχ0 hηN0 hη₂0
  · change χ _ * ηD _ * η₂ _ = 1
    rw [hcoord, hp1, hp2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hχc : χ (L / 2) = 1 := bumpR_center hrχ
    have hηc : ηD (-L / 4) = 1 := bumpR_center hr
    have h₂c : η₂ 0 = 1 := bumpR_center hr
    rw [hχc, hηc, h₂c]; norm_num
  · change χ _ * ηN _ * η₂ _ = 1
    rw [hcoord, hp1, hp2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hχc : χ (L / 2) = 1 := bumpR_center hrχ
    have hηc : ηN (L / 4) = 1 := bumpR_center hr
    have h₂c : η₂ 0 = 1 := bumpR_center hr
    rw [hχc, hηc, h₂c]; norm_num
  · intro x
    change χ (x 0) * ηD (x 1) * η₂ (x 2) * (χ (x 0) * ηN (x 1) * η₂ (x 2)) = 0
    rcases le_or_gt (x 1) 0 with hx | hx
    · rw [hηN0 (x 1) (Or.inl (by linarith))]; ring
    · rw [hηD0 (x 1) (Or.inr (by linarith))]; ring

/-- **Master capstone (`AH90`).** Bundles: the localized Alessandrini criterion (any measurable
`L∞` tensors), the disjoint-patch → full-DtN reduction under a known collar, `C¹` isotropic
uniqueness, and the disjointness witness. -/
theorem disjoint_source_meas_partial_data_3D_capstone :
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ)
      {A₁ A₂ : AnisoMatR 3}
      (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
      (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂),
      HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hE₁ hE₂ ↔
        ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
          VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ g →
          VanishesOutsidePatch3D L c₁ d₁ c₂ d₂ h →
          h1AnisoBilin L (fun x => A₁ x - A₂ x)
            (weakAnisoDirichletLiftMeas hL hc_min hE₂ (embH1 L hL h (hh.of_le (by norm_num))))
            (weakAnisoDirichletLiftMeas hL hc_min hE₁
              (embH1 L hL g (hg.of_le (by norm_num)))) = 0) ∧
    (∀ {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (_hR : 0 ≤ R)
      (_hRL : 2 * R < L) (hc_min : 0 < c_min),
      -L / 2 ≤ a₁ → a₁ < b₁ → b₁ ≤ L / 2 → -L / 2 ≤ a₂ → a₂ < b₂ → b₂ ≤ L / 2 →
      -L / 2 ≤ c₁ → c₁ < d₁ → d₁ ≤ L / 2 → -L / 2 ≤ c₂ → c₂ < d₂ → d₂ ≤ L / 2 →
      ∀ {A₁ A₂ : AnisoMatR 3}
        (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
        (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂),
        (∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1) →
        (∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1) →
        HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hE₁ hE₂ →
        HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) ∧
    (∀ {R L c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (_hR : 0 ≤ R)
      (_hRL : 2 * R < L) (hc_min : 0 < c_min),
      -L / 2 ≤ a₁ → a₁ < b₁ → b₁ ≤ L / 2 → -L / 2 ≤ a₂ → a₂ < b₂ → b₂ ≤ L / 2 →
      -L / 2 ≤ c₁ → c₁ < d₁ → d₁ ≤ L / 2 → -L / 2 ≤ c₂ → c₂ < d₂ → d₂ ≤ L / 2 →
      ∀ {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂),
        tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R →
        tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R →
        ∀ (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
          (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
          HasEqualWeakH1DisjointPatchDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂
            (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
            (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) →
          γ₁ = γ₂) ∧
    (∀ {L : ℝ}, 0 < L →
      ∃ g h : R3 → ℝ, ContDiff ℝ 2 g ∧ ContDiff ℝ 2 h ∧
        VanishesOutsidePatch3D L (-3 * L / 8) (-L / 8) (-L / 8) (L / 8) g ∧
        VanishesOutsidePatch3D L (L / 8) (3 * L / 8) (-L / 8) (L / 8) h ∧
        g (boxPoint b3 0 (L / 2) ![-L / 4, 0]) = 1 ∧
        h (boxPoint b3 0 (L / 2) ![L / 4, 0]) = 1 ∧
        ∀ x : R3, g x * h x = 0) := by
  refine ⟨?_, ?_, ?_, fun hL => (disjoint_patch_test_pair_witness hL).2⟩
  · intro L c_min C_max hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ A₁ A₂ hE₁ hE₂
    exact disjoint_patch_alessandrini_iff hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hE₁ hE₂
  · intro L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hL hR hRL hc_min ha₁ h1 hb₁ ha₂ h2 hb₂
      hc₁ h3 hd₁ hc₂ h4 hd₂ A₁ A₂ hE₁ hE₂ hcol₁ hcol₂ hloc
    exact hasEqualWeakH1MeasurableAnisoDtN_of_disjoint_patch_known_collar hL hR hRL hc_min
      ha₁ h1 hb₁ ha₂ h2 hb₂ hc₁ h3 hd₁ hc₂ h4 hd₂ hE₁ hE₂ hcol₁ hcol₂ hloc
  · intro R L c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hL hR hRL hc_min ha₁ h1 hb₁ ha₂ h2 hb₂
      hc₁ h3 hd₁ hc₂ h4 hd₂ γ₁ γ₂ hγ₁ hγ₂ hs₁ hs₂ hb₁' hb₂' hloc
    exact disjoint_patch_c1_calderon_uniqueness_3D_H1 hL hR hRL hc_min
      ha₁ h1 hb₁ ha₂ h2 hb₂ hc₁ h3 hd₁ hc₂ h4 hd₂ hγ₁ hγ₂ hs₁ hs₂ hb₁' hb₂' hloc

end Witness

end MathlibExt.Analysis.Scattering.DisjointSourceMeasPartialData3D
