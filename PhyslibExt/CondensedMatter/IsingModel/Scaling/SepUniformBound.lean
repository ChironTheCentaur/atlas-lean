/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenQBound
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensityHolds
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepUniformLattice

/-!
# `SepUniformBound` for the 3D Ising limit density

The last input of `evenQBounded_of_sepUniformBound` (#1219): the separated density `S` of the
critical 3D Ising limit moments is bounded at minimum sup separation `δ`, by a constant that does
not depend on the diameter of the configuration. Qiu (`reflection.tex`, `sec:regularity`) proves
this by reflection-positivity cuts; we use our own Ising-specific lattice route
(`SepUniformLattice`: Messager–Miracle-Solé + the Gaussian upper bound), then pass to the limit.

* `abs_S_le_of_sep` (**R4**, the limit): `|SepDensity.S _ k x| ≤ sepConst k δ` at every `x` whose
  points are pairwise `δ` apart. `S _ k x` is the pointwise limit of `roundedCorr` along
  `isingSubseq` (`lattice_limit_identify`, inputs `rawDiffBound_holds`), and the lattice values
  are bounded there for all large `n` by `abs_normCorr_le_of_sep`.
* `IsSepDensity.eqOn_sepSet`: density uniqueness, two separated densities agree on `𝒞_k`.
* `sepUniformBound_of_isSepDensity` (main): every family `S n` of separated densities
  (`IsSepDensity`) of the 3D Ising limit satisfies `SepUniformBound S`, given the Gaussian upper
  bound `GaussianMomentBound 3` (a named input, R2).
* `sepUniformBound_S`: the same for the canonical density `fun n => SepDensity.S _ n`.
* `evenQBounded_S`: with #1219, `EvenQBounded` for the real density (given R2 and `hperp`).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.SepUniform

open MeasureTheory Filter Topology Metric
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.SepDensity
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction

/-- The `2 < 3` used throughout. -/
theorem hd3 : 2 < 3 := by norm_num

lemma mem_sepSet_of_sep {k : ℕ} {x : Fin k → Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ a b, a ≠ b → δ ≤ dist (x a) (x b)) : x ∈ sepSet 3 k := by
  intro a b hab h
  have := hx a b hab
  rw [h, dist_self] at this
  linarith

/-- The canonical density is the pointwise limit of the rounded lattice values on `𝒞_k`. -/
theorem tendsto_roundedCorr_S [MomentScales 3]
    {k : ℕ} {x : Fin k → Fin 3 → ℝ} (hx : x ∈ sepSet 3 k) :
    Tendsto (fun m => roundedCorr 3 (isingSubseq hd3 m) k x) atTop (𝓝 (S hd3 k x)) := by
  obtain ⟨r, hr, C, hC, N₀, hB, hL⟩ := CutDecay.rawDiffBound_holds k x hx
  obtain ⟨f, -, hconv, -⟩ := lattice_limit_identify hd3 x hr hC N₀ hB hL
  have hT := hconv.tendsto_at (mem_closedBall_self hr.le)
  have hS : S hd3 k x = f x := hT.limUnder_eq
  rwa [hS]

/-- **R4.** `|S x| ≤ sepConst k δ` at every configuration of minimum separation `≥ δ`. -/
theorem abs_S_le_of_sep [MomentScales 3]
    (hG : GaussianMomentBound 3) {k : ℕ} {x : Fin k → Fin 3 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hx : ∀ a b, a ≠ b → δ ≤ dist (x a) (x b)) :
    |S hd3 k x| ≤ sepConst k δ := by
  have hT := (tendsto_roundedCorr_S (mem_sepSet_of_sep hδ hx)).abs
  refine le_of_tendsto hT ?_
  have hev : ∀ᶠ m in atTop, 2 / δ ≤ (isingSubseq hd3 m : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_isingSubseq hd3)).eventually_ge_atTop _
  filter_upwards [hev] with m hm
  have hn : 2 ≤ (isingSubseq hd3 m : ℝ) * δ := by
    rwa [div_le_iff₀ hδ] at hm
  exact abs_normCorr_le_of_sep hG hδ hx hn

/-- The canonical density is a separated density. -/
theorem isSepDensity_S [MomentScales 3] (k : ℕ) : IsSepDensity hd3 k (S hd3 k) :=
  ⟨continuousOn_S hd3 (CutDecay.rawDiffBound_holds k),
    fun _ hδ _ hA _ ht htA => sepRep hd3 (CutDecay.rawDiffBound_holds k) hδ hA ht htA⟩

/-- **Density uniqueness**: two separated densities of the same order agree on `𝒞_k`. -/
theorem IsSepDensity.eqOn_sepSet [MomentScales 3] {k : ℕ} {S₁ S₂ : (Fin k → Fin 3 → ℝ) → ℝ}
    (h₁ : IsSepDensity hd3 k S₁) (h₂ : IsSepDensity hd3 k S₂) :
    Set.EqOn S₁ S₂ (sepSet 3 k) := by
  intro x hx
  refine sub_eq_zero.1 (eq_zero_of_integral_tents (g := fun x => S₁ x - S₂ x)
    (h₁.1.sub h₂.1) ?_ hx)
  intro x₀ _ r hr hclU hsep
  have hsepT := sepTests_tent hsep
  have hA1 : ∀ i, 1 ≤ ⌈‖x₀ i‖ + r⌉₊ + 1 := fun _ => by omega
  have e₁ := h₁.2 r hr _ hA1 _ hsepT fun i => tent_supportedIn (x₀ i)
  have e₂ := h₂.2 r hr _ hA1 _ hsepT fun i => tent_supportedIn (x₀ i)
  have hsuppT : tsupport (tentProd x₀ r) ⊆ closedBall x₀ r := tsupport_tentProd_subset x₀ hr
  have hI1 : Integrable fun x => S₁ x * tentProd x₀ r x :=
    integrable_of_tsupport sepSet_isOpen
      (h₁.1.mul (continuous_tentProd x₀ r).continuousOn) (isCompact_closedBall x₀ r) hclU
      (tsupport_mul_subset_right.trans hsuppT)
  have hI2 : Integrable fun x => S₂ x * tentProd x₀ r x :=
    integrable_of_tsupport sepSet_isOpen
      (h₂.1.mul (continuous_tentProd x₀ r).continuousOn) (isCompact_closedBall x₀ r) hclU
      (tsupport_mul_subset_right.trans hsuppT)
  have : (fun x => (S₁ x - S₂ x) * tentProd x₀ r x) =
      fun x => S₁ x * tentProd x₀ r x - S₂ x * tentProd x₀ r x := by
    funext x; ring
  rw [this, integral_sub hI1 hI2]
  simp only [tentProd] at e₁ e₂ ⊢
  rw [← e₁, ← e₂, sub_self]

/-- **`SepUniformBound` for the 3D Ising limit density** (main): every family of separated
densities of the critical 3D Ising limit moments is bounded at minimum separation `δ`, uniformly
in the diameter, given the Gaussian upper bound (R2). -/
theorem sepUniformBound_of_isSepDensity [MomentScales 3] (hG : GaussianMomentBound 3)
    (S' : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ) (hS : ∀ n, IsSepDensity hd3 n (S' n)) :
    SepUniformBound S' := by
  intro n δ hδ
  refine ⟨sepConst n δ, fun x hx => ?_⟩
  have hxs := mem_sepSet_of_sep hδ hx
  rw [IsSepDensity.eqOn_sepSet (hS n) (isSepDensity_S n) hxs]
  exact abs_S_le_of_sep hG hδ hx

/-- The canonical density `S` satisfies `SepUniformBound`, given R2. -/
theorem sepUniformBound_S [MomentScales 3] (hG : GaussianMomentBound 3) :
    SepUniformBound (fun n => S hd3 n) :=
  sepUniformBound_of_isSepDensity hG _ isSepDensity_S

/-- **`EvenQBounded` for the real 3D Ising density**, given R2 and perp-disjoint centre tests
(the latter becomes `c.f_perp` once `TwoConfig` carries that field). -/
theorem evenQBounded_S [MomentScales 3] (hG : GaussianMomentBound 3) {i j : Fin 3} (hij : i ≠ j)
    (hperp : ∀ m (c : TwoConfig 3 m i j), Disjoint ((AngularInduction.coordFrame hij).perp '' tsupport c.fm)
      ((AngularInduction.coordFrame hij).perp '' tsupport c.fp)) :
    EvenQBounded hij (fun n => S hd3 n) :=
  evenQBounded_of_sepUniformBound hij (sepUniformBound_S hG) hperp

end StatMech.Ising.Scaling.SepUniform
