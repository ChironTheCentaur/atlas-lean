/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.ChordNullSubCore3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChordNullSubCore3D` (C1 of `nullSub`)

Axiom guards on every theorem the C1 chain rests on, and a non-vacuity instance of
`ae_chord_sub`: straight lines (`Γ = 0`) launched from every point of `ℝ³` with Lebesgue launch
measure (density `1` at every time), and a NONZERO smooth compactly supported potential
`u = (φ, Dφ)`, `φ = bump • L`. Its weak gradient is its classical one (`weakGradOn_of_smooth`, by
mathlib's integration by parts), so every hypothesis of `ae_chord_sub` is met by real data.
-/

namespace MathlibExtTest.ChordNullSubCore3D

open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.ChordFTCWeak3D (EField IsGeodOn
  instNormedAddCommGroupEField instContinuousSubEField)
open MathlibExt.Analysis.Scattering.ChordNullSubCore3D
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (Sym6 E3)

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullSubCore3D.ae_chord_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_chord_sub

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullSubCore3D.memLp_dsF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_dsF

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullSubCore3D.aestronglyMeasurable_dsF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aestronglyMeasurable_dsF

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullSubCore3D.aestronglyMeasurable_of_locInt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aestronglyMeasurable_of_locInt

/--
info: 'MathlibExt.Analysis.Scattering.ChordNullWeak3D.ae_chord_weak'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChordNullWeak3D.ae_chord_weak

/--
info: 'MathlibExt.Analysis.Scattering.ChordSymPair3D.inner_symPair_dsMat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChordSymPair3D.inner_symPair_dsMat

/--
info: 'MathlibExt.Analysis.Scattering.WeakMollifier3D.exists_smooth_approx'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeakMollifier3D.exists_smooth_approx

/--
info: 'MathlibExt.Analysis.Scattering.ChordFTCWeak3D.ae_integral_pair_eq_zero_of_approx'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChordFTCWeak3D.ae_integral_pair_eq_zero_of_approx

/--
info: 'MathlibExt.Analysis.Scattering.ChordFTCWeak3D.integral_pair_smooth_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChordFTCWeak3D.integral_pair_smooth_eq_zero

/-! ## Non-vacuity -/

/-- A `C¹` compactly supported field has its classical derivative as weak gradient. -/
theorem weakGradOn_of_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {φ : E3 → W} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) (U : Set E3) :
    WeakMollifier3D.WeakGradOn φ (fderiv ℝ φ) U := by
  intro ψ hψ hψc _ e
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hdψ : Continuous fun x => fderiv ℝ ψ x e :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun x => fderiv ℝ ψ x e • φ x) volume :=
    (hdψ.smul hφ.continuous).integrable_of_hasCompactSupport hcs.smul_left
  have i2 : Integrable (fun x => ψ x • fderiv ℝ φ x e) volume :=
    (hψ1.continuous.smul hdφ).integrable_of_hasCompactSupport hψc.smul_right
  have i3 : Integrable (fun x => ψ x • φ x) volume :=
    (hψ1.continuous.smul hφ.continuous).integrable_of_hasCompactSupport hψc.smul_right
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (μ := volume)
    (v := e) (f := ψ) (g := φ) i1 i2 i3
    (fun x _ => hψ1.differentiable one_ne_zero x) (fun x _ => hφ.differentiable one_ne_zero x)
  rw [h, neg_neg]

/-- The bump of radii `1/2 < 1` at `0`. -/
noncomputable def bump : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- A fixed nonzero covector: `z ↦ z₀` read in `ℂ`. -/
noncomputable def L0 : E3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3))

/-- The test potential: `φ = bump • L0`, smooth, supported in `‖z‖ ≤ 1`, nonzero at `0`. -/
noncomputable def φ0 : E3 → (E3 →L[ℝ] ℂ) := fun z => bump z • L0

theorem contDiff_φ0 : ContDiff ℝ 1 φ0 :=
  (bump.contDiff (n := 1)).smul contDiff_const

theorem φ0_zero : φ0 0 ≠ 0 := by
  intro h
  have hb : bump 0 = 1 := bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le)
  have h1 : φ0 0 (EuclideanSpace.single 0 1) = 0 := by rw [h]; rfl
  simp [φ0, L0, hb] at h1

theorem φ0_eq_zero {z : E3} (hz : z ∉ closedBall (0 : E3) 1) : φ0 z = 0 := by
  have : bump z = 0 := bump.zero_of_le_dist (by simpa [bump, dist_zero_right] using
    (le_of_lt (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h))))
  show bump z • L0 = 0
  rw [this]
  ext x
  simp

theorem hasCompactSupport_φ0 : HasCompactSupport φ0 :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1) fun _ hz => φ0_eq_zero hz

/-- The test field `u = (φ0, Dφ0)` (nonzero). -/
noncomputable def u0 : E3 → EField := fun z => (φ0 z, fderiv ℝ φ0 z)

theorem u0_eq_zero {z : E3} (hz : z ∉ closedBall (0 : E3) 1) : u0 z = 0 := by
  have hev : φ0 =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
    exact φ0_eq_zero hy
  simp [u0, φ0_eq_zero hz, hev.fderiv_eq]

/-- Straight lines from every point, in direction `e₀`. -/
noncomputable def line (x : E3) (t : ℝ) : E3 := x + t • EuclideanSpace.single 0 1

theorem measurable_line : Measurable fun p : E3 × ℝ => line p.1 p.2 := by
  unfold line; fun_prop

theorem map_line_le (t : ℝ) :
    (volume : Measure E3).map (fun x => line x t) ≤ (1 : ℝ≥0∞) • volume := by
  rw [one_smul]
  exact (map_add_right_eq_self (μ := (volume : Measure E3)) _).le

/-- **Non-vacuity**: every hypothesis of `ae_chord_sub` holds for real data (a nonzero smooth
potential, straight lines of unit launch density, `Γ = 0`), so its conclusion is produced. -/
theorem ae_chord_sub_instance :
    ∀ᵐ x ∂(volume : Measure E3), ∀ a b, a ≤ b →
      IsGeodOn (fun _ => 0) (line x) (fun _ => EuclideanSpace.single 0 1) a b →
      2 < ‖line x a‖ → 2 < ‖line x b‖ → ∀ g : E3 → Sym6,
        ∫ t in Icc a b, (ball (0 : E3) 2).indicator (fun _ => (1 : ℂ)) (line x t) *
            ⟪ScatTensorDefs3D.symPair (EuclideanSpace.single 0 1),
              (g - dsF (fun _ => 0) u0) (line x t)⟫_ℂ =
          ∫ t in Icc a b, (ball (0 : E3) 2).indicator (fun _ => (1 : ℂ)) (line x t) *
            ⟪ScatTensorDefs3D.symPair (EuclideanSpace.single 0 1), g (line x t)⟫_ℂ := by
  have hc0 : Continuous φ0 := contDiff_φ0.continuous
  have hc1 : Continuous (fderiv ℝ φ0) := contDiff_φ0.continuous_fderiv one_ne_zero
  exact ae_chord_sub volume line (fun _ _ => EuclideanSpace.single 0 1) measurable_line
    measurable_const (fun _ => ⟨1, by simp, fun t _ => map_line_le t⟩) continuous_const
    (fun _ _ _ => rfl) (by norm_num : (1 : ℝ) < 2)
    (Eventually.of_forall fun _ hz => u0_eq_zero hz)
    (hc0.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (hc1.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (weakGradOn_of_smooth contDiff_φ0 hasCompactSupport_φ0 _)

/-- The instance's potential is not zero, so its `dsF` is not forced to vanish by the data. -/
theorem u0_ne_zero : u0 0 ≠ 0 := fun h => φ0_zero (congrArg Prod.fst h)

/--
info: 'MathlibExt.Analysis.Scattering.ChordFTCWeak3D.map_launch_ac' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChordFTCWeak3D.map_launch_ac

/-- Non-vacuity of `map_launch_ac`: constant chords `γ_m ≡ m` under Lebesgue launches, density
bound `C = 1`. -/
example : ((volume : Measure E3).prod (volume.restrict (Icc (-1 : ℝ) 1))).map
    (fun p : E3 × ℝ => (fun (m : E3) (_ : ℝ) => m) p.1 p.2) ≪ volume :=
  ChordFTCWeak3D.map_launch_ac volume (fun m _ => m) measurable_fst (C := 1)
    (fun _ _ => by simp [Measure.map_id'])

end MathlibExtTest.ChordNullSubCore3D
