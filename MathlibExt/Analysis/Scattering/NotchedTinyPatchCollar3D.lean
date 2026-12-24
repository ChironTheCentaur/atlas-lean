/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NotchedSlabVanish3D
public import MathlibExt.Analysis.Scattering.NotchedTestApprox3D
public import MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D

/-!
# Tiny-Patch Collar Step on the Notched Cube (`AH88N`)

`AH91`'s `TinyPatchCollarStep` on `Ω = Q_L \ B̄_ρ(c)` (`c` on the wedge edge, notch clear of the
four accessible faces), in the Schrödinger form, on `AH94`'s weak `H¹(Ω)` layer.

## Status: PARTIAL

* Rung 1b (notched half), `embH1Dom_mem_H10Dom_notched`: a `C²` function vanishing on `∂Q_L` and
  near the closed notch ball restricts to an element of `H¹₀(Ω)`.
* Not yet done: rung 2 (final cutoff step), rung 3 (concrete `localData` and the step).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.NotchedTinyPatchCollar3D

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NotchedTestApprox3D

/-! ## Section 1: Tests vanishing on `∂Q_L` and near the notch lie in `H¹₀(Ω)` -/

section TestsInH10

/-- `H¹(Ω)` distances are bounded by `H¹(Q_L)` distances for `Ω ⊆ Q_L`. -/
lemma norm_embH1Dom_sub_le {L : ℝ} (hL : 0 < L) {Ω : Set R3} (hΩB : Ω ⊆ boxSetND b3 L)
    {a b : R3 → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hma : MemLp (jet4 a) 2 (μDom Ω)) (hmb : MemLp (jet4 b) 2 (μDom Ω)) :
    ‖embH1Dom a ha hma - embH1Dom b hb hmb‖ ≤ ‖embH1 L hL a ha - embH1 L hL b hb‖ := by
  change ‖hma.toLp (jet4 a) - hmb.toLp (jet4 b)‖ ≤
    ‖(memLp_two_μBox3_of_continuous L (continuous_jet4 ha)).toLp (jet4 a) -
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hb)).toLp (jet4 b)‖
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono
    ((memLp_two_μBox3_of_continuous L (continuous_jet4 ha)).sub
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hb))).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hΩB le_rfl))

/-- **`AH88N` rung 1b (notched half).** A `C²` function vanishing on `∂Q_L` and on the open ball
`‖x - c‖ < r` (`ρ < r`) restricts to an element of `H¹₀` of the notched cube. -/
theorem embH1Dom_mem_H10Dom_notched {L ρ r : ℝ} (hL : 0 < L) {c : R3} (hr : ρ < r)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hb : VanishesBoxBdryR L φ)
    (hφc : ∀ x : R3, ‖x - c‖ < r → φ x = 0)
    (hm : MemLp (jet4 φ) 2 (μDom (notchedCubeDom L ρ c))) :
    embH1Dom φ (hφ.of_le (by norm_num)) hm ∈ H10Dom (measurableSet_notchedCubeDom L ρ c) := by
  set Ω := notchedCubeDom L ρ c
  have hΩB : Ω ⊆ boxSetND b3 L :=
    (notchedCubeDom_subset_openCube3 L ρ c).trans (openCube3_subset_boxSetND L)
  change _ ∈ ((h10PreDom Ω).topologicalClosure : Set (H1Dom Ω))
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨θ, hθ, η, hη, hθ0, hclose⟩ := exists_interiorCutoff_approx hL hφ hb (half_pos hδ)
  let e : R3 → ℝ := fun x => θ x * φ x
  have he : ContDiff ℝ 2 e := hθ.mul hφ
  let K : Set R3 := {x : R3 | ∀ i : Fin 3, |x i| ≤ L / 2 - η} ∩ {x : R3 | r ≤ ‖x - c‖}
  have hKc : IsClosed K := by
    refine IsClosed.inter ?_ (isClosed_le continuous_const (by fun_prop))
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs) continuous_const
  have hsuppK : Function.support e ⊆ K := fun x hx => by
    refine ⟨fun i => ?_, ?_⟩
    · by_contra h
      have h' : L / 2 - η < |x i| := lt_of_not_ge h
      exact hx (by simp only [e, hθ0 x ⟨i, h'.le⟩, zero_mul])
    · by_contra h
      have h' : ‖x - c‖ < r := lt_of_not_ge h
      exact hx (by simp only [e, hφc x h', mul_zero])
  have htsK : tsupport e ⊆ K := closure_minimal hsuppK hKc
  have hKb : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : R3)) (r := 2 * L)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_coords hL fun k => (hx.1 k).trans (by linarith)
  have hT : IsDomTest Ω e := by
    refine ⟨HasCompactSupport.of_support_subset_isCompact
      (Metric.isCompact_of_isClosed_isBounded hKc hKb) hsuppK, fun x hx => ?_⟩
    have hxK := htsK hx
    refine ⟨fun i => ?_, lt_of_lt_of_le hr hxK.2⟩
    have := abs_le.mp (hxK.1 i)
    constructor <;> linarith
  have hme := memLp_jet4_of_hasCompactSupport Ω (he.of_le (by norm_num)) hT.1
  refine ⟨embH1Dom e (he.of_le (by norm_num)) hme, ⟨e, he, hT, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  calc ‖embH1Dom φ (hφ.of_le (by norm_num)) hm - embH1Dom e (he.of_le (by norm_num)) hme‖
      = ‖embH1Dom e (he.of_le (by norm_num)) hme - embH1Dom φ (hφ.of_le (by norm_num)) hm‖ :=
        norm_sub_rev _ _
    _ ≤ ‖embH1 L hL e (he.of_le (by norm_num)) - embH1 L hL φ (hφ.of_le (by norm_num))‖ :=
        norm_embH1Dom_sub_le hL hΩB _ _ hme hm
    _ ≤ δ / 2 := hclose
    _ < δ := half_lt_self hδ

end TestsInH10

end MathlibExt.Analysis.Scattering.NotchedTinyPatchCollar3D
