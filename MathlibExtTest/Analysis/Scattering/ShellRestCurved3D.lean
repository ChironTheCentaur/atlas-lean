/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.ShellRestCurved3D
import MathlibExt.Analysis.Scattering.ShellBumpWitness3D

/-!
# Tests for `ShellRestCurved3D`: non-vacuity on the curved bump metric, controls

* `bump_sphereForm`: the bump metric `G_ε = (1 + sin z₀/20) δ` (`ShellBumpWitness3D.Gb`, not
  constant, curvature `R₁₂₁₂ ≠ 0` on paper) meets `hrest`'s convexity form on `1 ≤ ‖z‖ ≤ 3` with
  `κ = 19/100`, through the F5 bridge and `bump_conv`.
* `bump_kof`: `exists_kof` at `G_ε` (`r₁ = 1`, `R = 3`) gives a class with a MEMBER cap of the
  metric `G_ε` at the level `2` (so the class is not empty), with `κmin`, `c_G` exported.
* `bump_inputs`, `bump_shellRest`: the layer instance and `ShellRest` at `G_ε`, `M = closedBall 0 2`,
  `R = 3`, `r₀ = 3/2`, from the rung inputs and a cap split only.
* Controls: `flat_hess_ne_mul` (the F5 factor is `‖z‖⁻¹`, not `‖z‖`: they differ at `z = 2 e₀`),
  `fam_true_old_imp_new` (F1's new field is weaker than the old one).
-/

noncomputable section

namespace MathlibExtTest.ShellRestCurved3D

open Set Filter MeasureTheory
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.UCOnTau3D (shellXt)
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
open MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D
open MathlibExt.Analysis.Scattering.ShellClassBridge3D
open MathlibExt.Analysis.Scattering.ShellRestCurved3D
open MathlibExt.Analysis.Scattering.ShellBumpWitness3D
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)
open MathlibExt.Analysis.Scattering.ShellConvexExtension3D (sphereForm)

/-- **`hrest`'s convexity at the bump metric**, `κ = 19/100`, on `1 ≤ ‖z‖ ≤ 3`. -/
theorem bump_sphereForm : ∀ z : E3, 1 ≤ ‖z‖ → ‖z‖ ≤ 3 → ∀ v : E3, inner ℝ z v = 0 →
    (19 / 100 : ℝ) * ‖v‖ ^ 2 ≤ sphereForm Gb z v := by
  intro z hz1 hz3 v hv
  have hn : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hn
  have ht : fderiv ℝ (fun y : E3 => ‖y‖) z v = 0 := (fderiv_norm_eq_zero_iff hz0 v).2 hv
  have h := bump_conv hz0 hz3 v ht
  rw [norm_fderiv_norm hz0, mul_one, hessG_norm_tangent hz0 hv] at h
  have hc := Gb_coercive z v
  have hε : (1 - ε) = 19 / 20 := by norm_num [ε]
  rw [hε] at hc
  -- `sphereForm = ‖z‖ · Hess ≥ ‖z‖ (1/5)(19/20)‖v‖² ≥ (19/100)‖v‖²`
  have h1 : (1 / 5 : ℝ) * (19 / 20 * ‖v‖ ^ 2) ≤ ‖z‖⁻¹ * sphereForm Gb z v :=
    le_trans (mul_le_mul_of_nonneg_left hc (by norm_num)) h
  have h2 : sphereForm Gb z v = ‖z‖ * (‖z‖⁻¹ * sphereForm Gb z v) := by
    field_simp
  have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  rw [h2]
  nlinarith

/-- **Non-vacuity of the curved classes**: at `G_ε` there are a depth `d`, exported constants and a
margin vector `m > 0` with room whose class `Kof m` (with metric `G_ε`) holds a cap of the metric `G_ε` at the level
`2` (for every rotation). -/
theorem bump_kof : ∃ d > 0, ∃ κ' > 0, ∃ cG > 0,
    ∃ Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass, ∃ m : Fin 4 → ℝ, (∀ i, 0 < m i) ∧
      (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).r = 0 ∧ (Kof m).G = Gb ∧
      ∀ O : E3 ≃ₗᵢ[ℝ] E3, (Kof m).Mem O 2 d Gb (shellCollar 1 3 m) (shellXt 3) := by
  obtain ⟨d, hd0, hd1, κ', hκ', cG, hcG, Kof, hK⟩ := exists_kof σb
    (contDiff_Gb.of_le (by exact_mod_cast le_top)) smoothMetric_Gb (r₁ := 1) (R := 3)
    (κ := 19 / 100) one_pos (by norm_num) (by norm_num) bump_sphereForm
  set m : Fin 4 → ℝ := sphereMarg d 1 3 2
  have hm : ∀ i, 0 < m i := TauChartFamily3D.sphereMarg_pos hd0 (by norm_num) (by norm_num)
    (by norm_num)
  have hle : (1 : ℝ) + m 2 ≤ 3 - m 3 := by norm_num [m, sphereMarg]
  obtain ⟨h1, h2, h3, -, -, -, -, hG, -, -, h8⟩ := hK m hm hle
  exact ⟨d, hd0, κ', hκ', cG, hcG, Kof, m, hm, h2, h3, h1, hG, fun O => h8 O 2 fun i => le_rfl⟩

/-- The shell data at the bump metric: `M = closedBall 0 2`, `R = 3`. -/
def bumpD : ShellData 3 Gb :=
  shellDataOf (Metric.closedBall 0 2) (R₀ := 2) (by norm_num) (by norm_num) subset_rfl

/-- **The layer instance at the curved bump metric**, from the rung inputs only. -/
theorem bump_inputs {Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass} (O : RungOpen Kof)
    (f : E3 → Sym6) {d : ℝ} (hd : 0 < d) :
    TensorRigidityInputs Kof O.Bx O.Nt volume (shellXt 3) bumpD.ds bumpD.bdry f bumpD.nullS
      (colC bumpD) (3 / 2) 3 (sphereMarg d 1 3) Prod.fst (levC bumpD (3 / 2))
      (shellAdm bumpD.Mset (Metric.ball 0 3)) :=
  curved_inputs bumpD smoothMetric_Gb O f hd zero_le_one (by norm_num)
    (by norm_num [bumpD, shellDataOf])

/-- **`ShellRest` at the curved bump metric** from the rung inputs and a cap split. -/
theorem bump_shellRest :
    ∃ d > 0, ∃ Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass, ∀ f : E3 → Sym6,
      ∀ O : RungOpen Kof, CapSplit bumpD Kof O.Nt (colC bumpD) (sphereMarg d 1 3) Prod.fst
          (levC bumpD (3 / 2)) →
        ShellRest ℝ (Fin 4) Unit (3 / 2) 3 Gb (Metric.closedBall 0 2) f := by
  obtain ⟨d, hd0, -, -, -, -, -, Kof, -, hS⟩ := shellRest_of_rungs σb smoothMetric_Gb
    (contDiff_Gb.of_le (by exact_mod_cast le_top)) (τlo := 1) (r₁ := 1) (r₀ := 3 / 2) (R := 3)
    (R₀ := 2) one_pos le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨19 / 100, by norm_num, bump_sphereForm⟩ (M := Metric.closedBall 0 2) subset_rfl 0
  refine ⟨d, hd0, Kof, fun f O Sp => ?_⟩
  exact curved_shellRest bumpD smoothMetric_Gb O f hd0 zero_le_one (by norm_num)
    (by norm_num [bumpD, shellDataOf]) Sp

/-- **`M` need not be closed**: shell data, hence the layer instance, for the OPEN ball
`M = ball 0 2` (the end theorem does not assume `IsClosed M`). -/
def bumpOpenD : ShellData 3 Gb :=
  shellDataOf (Metric.ball 0 2) (R₀ := 2) (by norm_num) (by norm_num) Metric.ball_subset_closedBall

theorem bumpOpen_not_closed : ¬ IsClosed bumpOpenD.Mset := by
  intro h
  have hcl : closure (Metric.ball (0 : E3) 2) = Metric.ball 0 2 := h.closure_eq
  rw [closure_ball (0 : E3) (by norm_num)] at hcl
  have hmem : (EuclideanSpace.single 0 2 : E3) ∈ Metric.closedBall (0 : E3) 2 := by
    simp [PiLp.norm_single]
  rw [hcl] at hmem
  simp [PiLp.norm_single] at hmem

theorem bumpOpen_inputs {Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass} (O : RungOpen Kof)
    (f : E3 → Sym6) {d : ℝ} (hd : 0 < d) :
    TensorRigidityInputs Kof O.Bx O.Nt volume (shellXt 3) bumpOpenD.ds bumpOpenD.bdry f
      bumpOpenD.nullS (colC bumpOpenD) (3 / 2) 3 (sphereMarg d 1 3) Prod.fst
      (levC bumpOpenD (3 / 2)) (shellAdm bumpOpenD.Mset (Metric.ball 0 3)) :=
  curved_inputs bumpOpenD smoothMetric_Gb O f hd zero_le_one (by norm_num)
    (by norm_num [bumpOpenD, shellDataOf])

/-! ## Controls -/

/-- **F5 control**: the bridge's factor is `‖z‖⁻¹`; with `‖z‖` it would be false (flat metric,
`z = 2 e₀`, `u = e₁`: `Hess = 1/2`, `sphereForm = 1`). -/
theorem flat_hess_ne_mul :
    let z : E3 := EuclideanSpace.single 0 2
    let u : E3 := EuclideanSpace.single 1 1
    hessG OuterShellBoundaryRigidityConditional3D.euclid3D (fun y : E3 => ‖y‖) z u u ≠
      ‖z‖ * sphereForm OuterShellBoundaryRigidityConditional3D.euclid3D z u := by
  intro z u
  have hz0 : z ≠ 0 := by
    intro h; have := congrArg (fun w : E3 => w 0) h; simp [z] at this
  have hzu : inner ℝ z u = 0 := by simp [z, u, EuclideanSpace.inner_single_left]
  rw [hessG_norm_tangent hz0 hzu]
  have hn : ‖z‖ = 2 := by simp [z, PiLp.norm_single]
  have hs : sphereForm OuterShellBoundaryRigidityConditional3D.euclid3D z u = 1 := by
    rw [sphereForm, ShellConvexExtensionBuild3D.chrBil_of_eq_euclid Filter.EventuallyEq.rfl]
    simp [u, PiLp.norm_single]
  rw [hn, hs]; norm_num

/-- **F1 control**: the old `fam_true` (every chart) gives the new one (charts of height
`≤ ηfam`), so the restriction only weakens what a supplier must prove. -/
theorem fam_true_old_imp_new {K : LocalInjectivity3D.ChartClass} (ηfam : ℝ)
    (fam : ∀ c : LocalInjectivity3D.ChartAt K, ScatTensorDefs3D.CurveFamily c.ch)
    (h : ∀ c, LocalInjectivity3D.TrueFam K (fam c)) :
    ∀ c : LocalInjectivity3D.ChartAt K, c.η ≤ ηfam → LocalInjectivity3D.TrueFam K (fam c) :=
  fun c _ => h c

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ShellRestCurved3D.shellRest_of_rungs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellRest_of_rungs

/--
info: 'MathlibExtTest.ShellRestCurved3D.bump_kof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bump_kof

/--
info: 'MathlibExtTest.ShellRestCurved3D.bump_shellRest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bump_shellRest

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.capWrapper_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capWrapper_of_split

end MathlibExtTest.ShellRestCurved3D
