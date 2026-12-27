/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SHGMaxwellPolar3D

/-!
# Consequences of uniqueness of small solutions (rung R2, first half, of the SHG line)

Plan: `diffraction-tomography/shg/LEAN_PLAN.md` §4, rung R2; interface
`diffraction-tomography/shg/r23/INTERFACE.md`. Uniqueness itself needs the forward machinery of R1
(the two-channel map `PhiS` and its contraction), so here it is the named property `SUniq`, and R1's
existence result is the named property `SExistSize`. This file proves everything R3 and R5 need
**from** those two properties:

* `sSharpSize_of_uniq`: `SUniq` + `SExistSize` give R3's input `SSharpSize` (on a smaller radius);
* `sDataClose_all_of_uniq`: under `SUniq`, R0's data hypothesis `SDataClose` (stated with `∃`)
  bounds the 2ω data of **every** pair of small solutions;
* `existsUnique_of_uniq`: existence and uniqueness of the small solution, so the 2ω data map is
  well defined.

`SUniq` and `SExistSize` are hypotheses here, never axioms. The second half of R2
(`exists_sUniq`, on R1's `SFwdData`, `PhiS`, `SRep`, `norm_PhiS_sub_le`) discharges `SUniq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/-- **Uniqueness of small solutions** (the property R2 proves from R1's machinery). Below `r₁`,
two small solutions for the same tensors and the same ω-datum agree on `Q̄`, in both channels. -/
def SUniq (a M k r₁ : ℝ) : Prop :=
  ∀ ρ₀ r₀ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
    ∀ χ χo : Tens, SClass a M χ → SClass a M χo → ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ →
      ∀ u₁ u₂ u₁' u₂' : VF, IsSmallSolS χ χo k r₀ v u₁ u₂ → IsSmallSolS χ χo k r₀ v u₁' u₂' →
        EqOn u₁ u₁' cubeQc ∧ EqOn u₂ u₂' cubeQc

/-- **Existence with sizes** (the property R1 proves). Below `r₁`, a datum of `C⁴` size `ρ` has a
small solution with `‖u₁ − v‖_{W²,𝒫} ≤ C ρ³` and both corrections in the ball of radius `C ρ²`. -/
def SExistSize (a M k r₁ C : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r₁ →
    ∀ χ χo : Tens, SClass a M χ → SClass a M χo → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
      ∃ u₁ u₂ : VF, IsSmallSolS χ χo k (C * ρ ^ 2) v u₁ u₂ ∧
        W2PNormLe (fun x => u₁ x - v x) (C * ρ ^ 3)

lemma nonneg_of_w2PNormLe {w : VF} {r : ℝ} (h : W2PNormLe w r) : 0 ≤ r :=
  (Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => by positivity).trans h.2

lemma isSmallSolS_mono {χ χo : Tens} {k r₀ r₀' : ℝ} {v u₁ u₂ : VF}
    (hu : IsSmallSolS χ χo k r₀ v u₁ u₂) (hr : r₀ ≤ r₀') : IsSmallSolS χ χo k r₀' v u₁ u₂ :=
  ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, w2PNormLe_mono hu.2.2.2.2.2.1 hr,
    w2PNormLe_mono hu.2.2.2.2.2.2 hr⟩

/-- On `Q`, an ω-field whose correction is `W²,𝒫`-small is pointwise close to its datum. -/
theorem norm_sub_le_of_w2P {k r : ℝ} {v u₁ : VF} (hv : IsMaxData k v)
    (hc : ContinuousOn u₁ cubeQc)
    (ht : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u₁ x j = v x j)
    (hW : W2PNormLe (fun x => u₁ x - v x) r) {x : R3} (hx : x ∈ cubeQ) : ‖u₁ x - v x‖ ≤ r := by
  have hvC : ContinuousOn v cubeQc := hv.1.continuous.continuousOn
  refine (norm_le_sum_norm _).trans ?_
  exact sum_norm_le_of_w2PNormLe (w := fun x => u₁ x - v x) (hc.sub hvC)
    (fun x hx i hi j hj => by simp [ht x hx i hi j hj]) hW hx

/-- **Sharp size from uniqueness and existence.** `SUniq` and `SExistSize` on `r₁` give R3's input
`SSharpSize` on the radius `min (min r₁ 1) (r₁ / (C + 1))`. -/
theorem sSharpSize_of_uniq {a M k r₁ C : ℝ} (hr₁ : 0 < r₁) (hC : 0 ≤ C)
    (hU : SUniq a M k r₁) (hE : SExistSize a M k r₁ C) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ 1 ∧ r₂ ≤ r₁ ∧ SSharpSize a M k r₂ C := by
  set r₂ := min (min r₁ 1) (r₁ / (C + 1)) with hr₂
  have hC1 : 0 < C + 1 := by linarith
  have hr₂pos : 0 < r₂ := lt_min (lt_min hr₁ one_pos) (div_pos hr₁ hC1)
  have hr₂1 : r₂ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₂r : r₂ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂C : r₂ ≤ r₁ / (C + 1) := min_le_right _ _
  refine ⟨r₂, hr₂pos, hr₂1, hr₂r, ?_⟩
  intro ρ r₀ hρ hr hρ₂ hr₀₂ χ χo hχ hχo v hv hvρ u₁ u₂ hu x hx
  have hρ1 : ρ ≤ 1 := hρ₂.trans hr₂1
  have hρr : ρ ≤ r₁ := hρ₂.trans hr₂r
  have hCρ : C * ρ ^ 2 ≤ r₁ := by
    have h1 : ρ ^ 2 ≤ ρ := by nlinarith
    have h2 : (C + 1) * ρ ≤ r₁ := by
      have := hρ₂.trans hr₂C
      rwa [le_div_iff₀ hC1, mul_comm] at this
    nlinarith
  obtain ⟨w₁, w₂, hw, hwS⟩ := hE ρ hρ hρr χ χo hχ hχo v hv hvρ
  set R := max r₀ (C * ρ ^ 2)
  have hR0 : 0 ≤ R := le_max_of_le_left hr
  have hRr : R ≤ r₁ := max_le (hr₀₂.trans hr₂r) hCρ
  have heq := (hU ρ R hρ hR0 hρr hRr χ χo hχ hχo v hv hvρ u₁ u₂ w₁ w₂
    (isSmallSolS_mono hu (le_max_left _ _)) (isSmallSolS_mono hw (le_max_right _ _))).1
  rw [heq (cubeQ_subset_cubeQc hx)]
  exact norm_sub_le_of_w2P hv hw.1.continuousOn
    (fun x hx i hi j hj => (hw.2.2.2.2.1 x hx i hi j hj).1) hwS hx

lemma sUniq_mono {a M k r r' : ℝ} (h : SUniq a M k r) (hr : r' ≤ r) : SUniq a M k r' :=
  fun ρ₀ r₀ h0 h1 h2 h3 => h ρ₀ r₀ h0 h1 (h2.trans hr) (h3.trans hr)

lemma sExistSize_mono {a M k r r' C : ℝ} (h : SExistSize a M k r C) (hr : r' ≤ r) :
    SExistSize a M k r' C :=
  fun ρ h0 h1 => h ρ h0 (h1.trans hr)

/-- `SSharpSize` from uniqueness and existence on (possibly different) radii. -/
theorem sSharpSize_of_exists {a M k : ℝ} (hU : ∃ r, 0 < r ∧ SUniq a M k r)
    (hE : ∃ r C, 0 < r ∧ 0 ≤ C ∧ SExistSize a M k r C) :
    ∃ r₂ C₃ : ℝ, 0 < r₂ ∧ r₂ ≤ 1 ∧ 0 ≤ C₃ ∧ SSharpSize a M k r₂ C₃ := by
  obtain ⟨r, hr, hU⟩ := hU
  obtain ⟨r', C, hr', hC, hE⟩ := hE
  obtain ⟨r₂, h2, h21, -, hS⟩ := sSharpSize_of_uniq (lt_min hr hr') hC
    (sUniq_mono hU (min_le_left _ _)) (sExistSize_mono hE (min_le_right _ _))
  exact ⟨r₂, C, h2, h21, hC, hS⟩

/-- **The data hypothesis bounds every pair.** Under `SUniq`, if the 2ω data maps are `δ`-close in
R0's `∃`-form (`SDataClose`), then **every** pair of small solutions `(u₁,u₂)` for `(χ,χo)` and
`(u₁′,u₂′)` for `(χ′,χo′)` with the same ω-datum has `‖ν×∇×(u₂ − u₂′)‖²_{L²(∂Q)} ≤ δ²`. -/
theorem sDataClose_all_of_uniq {a M k r₁ : ℝ} (hU : SUniq a M k r₁) :
    ∀ ρ₀ r₀ δ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ χo χ' χo' : Tens, SClass a M χ → SClass a M χo → SClass a M χ' → SClass a M χo' →
      SDataClose k ρ₀ r₀ δ χ χo χ' χo' →
      ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ → ∀ u₁ u₂ u₁' u₂' : VF,
        IsSmallSolS χ χo k r₀ v u₁ u₂ → IsSmallSolS χ' χo' k r₀ v u₁' u₂' →
          tanCurlSq (fun x => u₂ x - u₂' x) ≤ δ ^ 2 := by
  intro ρ₀ r₀ δ hρ hr hρ₁ hr₀₁ χ χo χ' χo' hχ hχo hχ' hχo' hD v hv hvρ u₁ u₂ u₁' u₂' hu hu'
  obtain ⟨w₁, w₂, w₁', w₂', hw, hw', hδ⟩ := hD v hv hvρ
  have e1 := (hU ρ₀ r₀ hρ hr hρ₁ hr₀₁ χ χo hχ hχo v hv hvρ u₁ u₂ w₁ w₂ hu hw).2
  have e2 := (hU ρ₀ r₀ hρ hr hρ₁ hr₀₁ χ' χo' hχ' hχo' v hv hvρ u₁' u₂' w₁' w₂' hu' hw').2
  rw [tanCurlSq_congr (g := fun x => w₂ x - w₂' x) fun x hx => by simp only [e1 hx, e2 hx]]
  exact hδ

/-- **Existence and uniqueness.** Under `SUniq` and `SExistSize` (with `C ρ² ≤ r₀`), every datum
of `C⁴` size `ρ` has a small solution in the ball of radius `r₀`, unique on `Q̄`: the 2ω data map
is well defined. -/
theorem existsUnique_of_uniq {a M k r₁ C : ℝ} (hU : SUniq a M k r₁) (hE : SExistSize a M k r₁ C)
    {ρ r₀ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ r₁) (hr₀₁ : r₀ ≤ r₁) (hCr : C * ρ ^ 2 ≤ r₀)
    {χ χo : Tens} (hχ : SClass a M χ) (hχo : SClass a M χo) {v : VF} (hv : IsMaxData k v)
    (hvρ : C4LeV v ρ) :
    ∃ u₁ u₂ : VF, IsSmallSolS χ χo k r₀ v u₁ u₂ ∧ ∀ u₁' u₂' : VF,
      IsSmallSolS χ χo k r₀ v u₁' u₂' → EqOn u₁ u₁' cubeQc ∧ EqOn u₂ u₂' cubeQc := by
  obtain ⟨u₁, u₂, hu, -⟩ := hE ρ hρ hρ₁ χ χo hχ hχo v hv hvρ
  have hr : 0 ≤ r₀ := (nonneg_of_w2PNormLe hu.2.2.2.2.2.2).trans hCr
  have hu0 := isSmallSolS_mono hu hCr
  exact ⟨u₁, u₂, hu0, fun u₁' u₂' hu' =>
    hU ρ r₀ hρ hr hρ₁ hr₀₁ χ χo hχ hχo v hv hvρ u₁ u₂ u₁' u₂' hu0 hu'⟩

end MathlibExt.Analysis.Scattering.SHGMaxwellStability3D
