/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D

/-!
# The flat instance of `ShellRest`: the standing test of the tensor rigidity end theorem

VACUITY_AUDIT (2027-01-01) found four vacuities (F1, F4, F6, F7), all inside `hrest`, the one
hypothesis of `global_tensor_rigidity_metric` that `metric_hyps_flat` does not check. This file
instantiates `ShellRest` for the flat metric, field by field, at the level that exposed them:

* metric `G = δ` (`euclid3D`), chart ball `R = 6`, `M = closedBall 0 2` (`R₀ = 2`);
* `τlo = 1/8 < r₀ = 1/4` (strict, F7), margins `sphereMarg (1/2) (3/16) 6` with inner radius
  `3/16 ∈ (τlo, r₀)`, levels `S = [7/32, 5] × Unit` reaching below `r₀`;
* boundary class `shellBdry M (ball 0 6)`, UC class `shellAdm M (ball 0 6)` (F4), collar
  `Col σ = Ω_σ \ closure M`, layer data `nullF g σ := NullG 6 δ g` (the X-ray data itself).

Every Prop field of `TensorRigidityInputs` is either

* **PROVED** here (`compactS`, `tauCont`, `tauPos`, `cutoff`, `colSub`, `ucOnTau`, `admSub`,
  `dsAdd`, `bdryAdd`, `bdryZero`, `topEmpty`; `ShellData.layer_of_geod`), or
* **OPEN**, a field of `FlatOpen` with its owner, or of `CapSplit` (all open):
  | field | owner |
  |---|---|
  | `hZero` | "Prove frozen Hodge split" |
  | `starSol` | "Supply headline inputs for tensor rigidity" (lateral cut; F1: false on the admSet region as stated, RULING_LATERAL) |
  | `normalUpper` | "Assemble solenoidal bound" |
  | `closedRange` | "Prove local injectivity" |
  | `kernelCoV` | "Prove kernel L2 to H1 bounds" (A2) |
  | `localInjectivity` | "Prove local injectivity" (#1716, rung 5d's theorem) |
  | `nullSub` | "Prove uniform layer step" / "Finish X-ray data step" (`I(d^s u) = 0`, `u` in the class) |
  | `CapSplit.*` | "Finish X-ray data step" (`nForm` with `0 < F`, F2; cap data), "Build geodesic families" (`fam_true`, TrueFam c′), "Wire tensor rigidity end theorem" (`caps`, `glue`) |

`flat_shellRest` assembles `ShellRest` from exactly `FlatOpen` and a `CapSplit`: nothing else is
missing at the flat metric.

**Planted controls** (the old, false statements must FAIL; each is a `¬` theorem):

* F4 `old_ucOnTau_false`: `ucOnTau` with the bare class `AdmE (ball 0 6)` is false (a constant
  one-form, `τ = 5`, `σ = 7`: the collar is empty).
* F6 `old_tauPos_false`: the dropped margin `(1 + d) r − 1` is negative at the level `7/32`, so the
  old `tauPos` fails on `S`; `old_margin_forbids_small`: it fails at EVERY level `r ≤ 2/3`.
* F7 `old_levels_false`: `ShellRest`'s level field fails for levels starting above `r₀`.
* F7 `old_inner_gap`: with the margins' inner radius at `r₀` (the old choice), a class chart has
  level `≥ r₀ + m 2`, so the loop level `r₀ + m 2 / 2` has none (`old_inner_no_chart`), while
  `flat_levels_covered` gives one uniform class containing a chart at EVERY level of `[r₀, 5]`.

Each new input of the end theorem gets its flat instance here.
-/

noncomputable section

namespace MathlibExtTest.GlobalTensorRigidityFlat3D

open Set MeasureTheory
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.UCOnTau3D (EField shellXt AdmE)
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D (Omega)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
open MathlibExt.Analysis.Scattering.GlobalTensorRigidityMetric3D

/-! ## The flat data -/

/-- The flat metric `δ`. -/
noncomputable abbrev flatG : PolarCapScatChart3D.Form3D :=
  OuterShellBoundaryRigidityConditional3D.euclid3D

/-- The manifold `M = closedBall 0 2`. -/
abbrev Mf : Set E3 := Metric.closedBall 0 2

theorem smooth_flatG : ThinCapDefs3D.SmoothMetric flatG := PolarCapScatChart3D.smoothMetric_euclid

/-- The shell data: `R = 6`, `M = closedBall 0 2`, layer data = the X-ray data `NullG 6 δ`. -/
noncomputable def flatD : ShellData 6 flatG where
  Mset := Mf
  R₀ := 2
  R₀_nonneg := by norm_num
  R₀_lt := by norm_num
  Mset_sub := subset_rfl
  Mset_closed := Metric.isClosed_closedBall
  nullF := fun g _ => ShellGlobalChart3D.NullG 6 flatG g
  layer_of_geod := fun _ _ hf _ _ => hf

/-- The margins: inner radius `3/16`, strictly between `τlo = 1/8` and `r₀ = 1/4` (F7). -/
noncomputable def margF : ℝ → Fin 4 → ℝ := TauChartFamily3D.sphereMarg (1 / 2) (3 / 16) 6

/-- Charts indexed by their level. -/
def qF : ℝ × Unit → ℝ := fun x => x.1

/-- The levels `[7/32, 5]`, reaching below `r₀ = 1/4` (F7). -/
def SF : Set (ℝ × Unit) := Icc (7 / 32) 5 ×ˢ univ

/-- The collar of the level `σ`. -/
def ColF (σ : ℝ) : Set E3 := Omega (shellXt 6) σ \ closure Mf

/-- The UC class (F4). -/
def admF : (E3 → EField) → Prop := shellAdm Mf (Metric.ball 0 6)

/-! ## The proved fields -/

theorem flat_compactS : IsCompact SF := isCompact_Icc.prod isCompact_univ

theorem flat_tauCont : ∀ i, ContinuousOn (fun x => margF (qF x) i) SF := fun i =>
  ((TauChartFamily3D.continuous_sphereMarg _ _ _ i).comp continuous_fst).continuousOn

theorem flat_tauPos : ∀ x ∈ SF, ∀ i, 0 < margF (qF x) i := fun x hx i =>
  TauChartFamily3D.sphereMarg_pos (by norm_num) (by simp only [qF]; linarith [hx.1.1])
    (by simp only [qF]; linarith [hx.1.1]) (by simp only [qF]; linarith [hx.1.2]) i

/-- **F7, the new choice: every level of `[r₀, 5]` has a chart in `S`, and one class holds them
all.** -/
theorem flat_levels_covered : ∃ m : Fin 4 → ℝ, (∀ i, 0 < m i) ∧
    ∀ σ ∈ Icc (1 / 4 : ℝ) 5, (σ, ()) ∈ SF ∧ qF (σ, ()) ∈ UniformLayerStep3D.ChartClass margF m := by
  obtain ⟨-, m, hm, hS⟩ := TauChartFamily3D.sphere_uniform_class (B := Unit) (d := 1 / 2)
    (r₀ := 3 / 16) (R := 6) (by norm_num) (by norm_num) flat_compactS
    (fun x hx => ⟨by linarith [hx.1.1], by linarith [hx.1.1], by linarith [hx.1.2]⟩)
  refine ⟨m, hm, fun σ hσ => ?_⟩
  have hmem : (σ, ()) ∈ SF := ⟨⟨by linarith [hσ.1], hσ.2⟩, trivial⟩
  exact ⟨hmem, hS _ hmem⟩

theorem flat_colSub : ∀ σ, ColF σ ⊆ Omega (shellXt 6) σ := fun _ => sdiff_subset

/-- **F4, the new class: `ucOnTau` is a theorem.** -/
theorem flat_ucOnTau : ∀ τ σ, τ < σ →
    TauChartFamily3D.UCOnAE volume (shellXt 6) flatD.ds admF τ (ColF σ) := fun τ σ _ =>
  ucOnTau_shellAdm smooth_flatG (R₀ := 2) (by norm_num) (by norm_num) subset_rfl τ (ColF σ)

theorem flat_admSub : ∀ u w, flatD.bdry u → flatD.bdry w → admF (u - w) := fun _ _ hu hw =>
  shellBdry_shellAdm_sub hu hw

theorem flat_dsAdd : ∀ u w, flatD.ds (u + w) =ᵐ[volume] flatD.ds u + flatD.ds w := fun u w =>
  Filter.EventuallyEq.of_eq (dsE_add flatG u w)

theorem flat_bdryAdd : ∀ u w, flatD.bdry u → flatD.bdry w → flatD.bdry (u + w) :=
  fun _ _ hu hw => shellBdry_add hu hw

theorem flat_bdryZero : flatD.bdry 0 := shellBdry_zero _ _

theorem flat_topEmpty : Omega (shellXt 6) 6 = ∅ := omega_shellXt_top (by norm_num)

/-- **`cutoff` is a theorem, for every instance**: `CutoffAt` asks for a class field that agrees
with `v` (and whose `d^s` agrees with `d^s v`) a.e. on `Ω_{τ+ε}`, and `v` itself is one, since a
potential carries the boundary condition (`IsPotAE.2`). No cutoff function is needed. -/
theorem cutoffAt_self {M V W : Type*} [MeasurableSpace M] {μ : Measure M} {xt : M → ℝ}
    {ds : (M → V) → M → W} {bdry : (M → V) → Prop} {f : M → W} {τ ε : ℝ} {v : M → V}
    (hv : TauChartFamily3D.IsPotAE μ xt ds bdry f τ v) :
    TauChartFamily3D.CutoffAt μ xt ds bdry τ ε v :=
  ⟨v, hv.2, Filter.Eventually.of_forall fun _ _ => rfl, Filter.Eventually.of_forall fun _ _ => rfl⟩

theorem flat_cutoff {f : E3 → Sym6} : ∀ ε > 0, ∀ τ, (1 / 4 : ℝ) < τ → τ ≤ 6 → ∀ v,
    TauChartFamily3D.IsPotAE volume (shellXt 6) flatD.ds flatD.bdry f τ v →
    TauChartFamily3D.CutoffAt volume (shellXt 6) flatD.ds flatD.bdry τ ε v :=
  fun _ _ _ _ _ _ hv => cutoffAt_self hv

/-! ## The open fields -/

/-- **The open inputs at the flat metric**, with their owners (table in the module docstring).
`f` is the data tensor. -/
structure FlatOpen (f : E3 → Sym6) where
  Kof : (Fin 4 → ℝ) → LocalInjectivity3D.ChartClass
  Bx : ∀ m, LocalInjectivity3D.BoxSystem (Kof m)
  Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)
  hZero : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.HZero (Kof m) (Bx m)
  starSol : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.StarSolBound (Kof m) (Bx m) (Nt m)
  normalUpper : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
    LocalInjectivity3D.NormalUpperBound (Kof m) (Bx m) (Nt m)
  closedRange : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.ClosedRangePot (Kof m)
  kernelCoV : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.NormalKernelCoV (Kof m) (Nt m)
  localInjectivity : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
    LocalInjectivity3D.HZero (Kof m) (Bx m) →
    LocalInjectivity3D.StarSolBound (Kof m) (Bx m) (Nt m) →
    LocalInjectivity3D.NormalUpperBound (Kof m) (Bx m) (Nt m) →
    LocalInjectivity3D.ClosedRangePot (Kof m) →
    LocalInjectivity3D.NormalKernelCoV (Kof m) (Nt m) →
    LocalInjectivity3D.LocalInjectivity (Kof m) (Nt m)
  nullSub : ∀ u σ, flatD.bdry u → flatD.nullS f σ → flatD.nullS (f - flatD.ds u) σ

/-- **The flat rung inputs from the open ones**: every other field is proved above. -/
theorem flat_inputs {f : E3 → Sym6} (O : FlatOpen f) :
    TensorRigidityInputs O.Kof O.Bx O.Nt volume (shellXt 6) flatD.ds flatD.bdry f flatD.nullS
      ColF (1 / 4) 6 margF qF SF admF where
  hZero := O.hZero
  starSol := O.starSol
  normalUpper := O.normalUpper
  closedRange := O.closedRange
  kernelCoV := O.kernelCoV
  localInjectivity := O.localInjectivity
  compactS := flat_compactS
  tauCont := flat_tauCont
  tauPos := flat_tauPos
  cutoff := flat_cutoff
  colSub := flat_colSub
  ucOnTau := flat_ucOnTau
  admSub := flat_admSub
  dsAdd := flat_dsAdd
  bdryAdd := flat_bdryAdd
  bdryZero := flat_bdryZero
  nullSub := O.nullSub
  topEmpty := flat_topEmpty

/-- **The flat instance of `hrest`**: `ShellRest` at `G = δ`, `R = 6`, `r₀ = 1/4`, from the open
inputs and a cap split, and nothing else. -/
theorem flat_shellRest {f : E3 → Sym6} (O : FlatOpen f)
    (Sp : CapSplit flatD O.Kof O.Nt ColF margF qF SF) :
    ShellRest ℝ (Fin 4) Unit (1 / 4) 6 flatG Mf f :=
  ⟨flatD, O.Kof, O.Bx, O.Nt, ColF, margF, qF, SF, rfl, ⟨5, by show (2 : ℝ) < 5; norm_num,
    fun σ hσ => ⟨(), (flat_levels_covered.choose_spec.2 σ hσ).1⟩⟩, ⟨Sp⟩, ⟨flat_inputs O⟩⟩

/-- **Planted control F7 for `ShellRest`'s level field**: levels starting above `r₀` (here `1/2`,
as with margins relative to `r₀`) fail it. -/
theorem old_levels_false : ¬ ∃ RS : ℝ, (2 : ℝ) < RS ∧
    ∀ σ ∈ Icc (1 / 4 : ℝ) RS, ∃ p : Unit, (σ, p) ∈ Icc (1 / 2 : ℝ) 5 ×ˢ (univ : Set Unit) := by
  rintro ⟨RS, hRS, h⟩
  obtain ⟨p, hp⟩ := h (1 / 4) ⟨le_rfl, by linarith⟩
  have := hp.1.1
  norm_num at this

/-! ## Planted controls: the old statements must fail -/

/-- A nonzero constant covector. -/
noncomputable def a₀ : E3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))

theorem a₀_ne : a₀ ≠ 0 := by
  intro h
  have := congrArg (fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) h
  simp [a₀] at this

/-- The constant one-form has `d^s = 0` for the flat metric (everywhere). -/
theorem dsE_constBallE (z : E3) : dsE flatG (constBallE 6 a₀) z = 0 := by
  have hΓ : ShellGlobalChart3D.chrBil flatG z = 0 :=
    ShellConvexExtensionBuild3D.chrBil_of_eq_euclid Filter.EventuallyEq.rfl
  have h2 : (constBallE 6 a₀ z).2 = 0 := congrFun (constBallE_snd 6 a₀) z
  simp only [dsE, UCOnTau3D.edsE, hΓ, h2]
  ext k
  simp [ScatTensorDefs3D.toSym6]

/-- **Planted control F4: `ucOnTau` with the bare class `AdmE` is FALSE** (at `τ = 5`, `σ = 7 ≥ R`,
where the collar is empty, the constant one-form is admissible and `d^s`-free but not zero). -/
theorem old_ucOnTau_false : ¬ ∀ τ σ : ℝ, τ < σ →
    TauChartFamily3D.UCOnAE volume (shellXt 6) flatD.ds (AdmE (Metric.ball 0 6)) τ (ColF σ) := by
  intro h
  have hadm : AdmE (Metric.ball 0 6) (constBallE 6 a₀) := (constBallE_mem 6 a₀).2.1
  have h7 : Omega (shellXt 6) 7 = ∅ := by
    ext z
    simp only [Omega, shellXt, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    split_ifs with hz <;> linarith
  have hu := h 5 7 (by norm_num) (constBallE 6 a₀) hadm
    (Filter.Eventually.of_forall fun z _ => dsE_constBallE z)
    (Filter.Eventually.of_forall fun z hz => by
      rw [ColF, h7] at hz; exact absurd hz.1 (notMem_empty z))
  rw [UCOnTau3D.omega_shell (by norm_num)] at hu
  set A := {z : E3 | 5 < ‖z‖ ∧ ‖z‖ < 6}
  have hA : IsOpen A := by
    change IsOpen ({z : E3 | 5 < ‖z‖} ∩ {z : E3 | ‖z‖ < 6})
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hne : A.Nonempty := by
    refine ⟨(11 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), ?_, ?_⟩ <;>
      simp [norm_smul] <;> norm_num
  have hpos : 0 < volume A := hA.measure_pos volume hne
  have hnull : volume A = 0 := by
    rw [ae_iff] at hu
    refine measure_mono_null (fun z hzA => ?_) hu
    simp only [Classical.not_imp, mem_ofPred_eq]
    refine ⟨hzA, fun h0 => a₀_ne ?_⟩
    have := congrArg Prod.fst h0
    have hz6 : z ∈ Metric.closedBall (0 : E3) 6 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hzA.2.le
    simpa [constBallE, hz6] using this
  exact hpos.ne' hnull

/-- The dropped first component of the old `sphereMarg` (`(1 + d) r − 1`). -/
def oldMarg0 (d r : ℝ) : ℝ := (1 + d) * r - 1

/-- **Planted control F6: the old margin fails `tauPos` on `S`** (at the level `7/32`). -/
theorem old_tauPos_false : ¬ ∀ x ∈ SF, 0 < oldMarg0 (1 / 2) (qF x) := by
  intro h
  have := h (7 / 32, ()) ⟨⟨le_rfl, by norm_num⟩, trivial⟩
  simp only [oldMarg0, qF] at this
  norm_num at this

/-- **F6: the old margin forbade every level `r ≤ 1/(1 + d)`** (here `d = 1/2`, `r ≤ 2/3`): so for
`r₀ < 2/3` the layers near `r₀` had no class charts, whatever the metric. -/
theorem old_margin_forbids_small {r : ℝ} (hr : r ≤ 2 / 3) : ¬ 0 < oldMarg0 (1 / 2) r := by
  simp only [oldMarg0, not_lt]
  linarith

/-- **Planted control F7: margins with inner radius `r₀` (the old choice) keep every class chart at
level `≥ r₀ + m 2`.** -/
theorem old_inner_gap {m : Fin 4 → ℝ} {r : ℝ}
    (hr : r ∈ UniformLayerStep3D.ChartClass (TauChartFamily3D.sphereMarg (1 / 2) (1 / 4) 6) m) :
    1 / 4 + m 2 ≤ r := by
  have := hr 2
  simp only [TauChartFamily3D.sphereMarg] at this
  norm_num at this
  linarith

/-- **F7: with the old inner radius, the loop level `r₀ + m 2 / 2 ∈ (r₀, r₀ + m 2)` has no class
chart**, for every positive margin vector `m`; `CapSplit.glue` would then be asked there with no
caps (false). Contrast `flat_levels_covered`. -/
theorem old_inner_no_chart {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) :
    1 / 4 + m 2 / 2 ∉
      UniformLayerStep3D.ChartClass (TauChartFamily3D.sphereMarg (1 / 2) (1 / 4) 6) m := by
  intro h
  have := old_inner_gap h
  linarith [hm 2]

end MathlibExtTest.GlobalTensorRigidityFlat3D

end

/-! ## Axiom guards -/

/--
info: 'MathlibExtTest.GlobalTensorRigidityFlat3D.flat_shellRest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.GlobalTensorRigidityFlat3D.flat_shellRest

/--
info: 'MathlibExtTest.GlobalTensorRigidityFlat3D.flat_levels_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.GlobalTensorRigidityFlat3D.flat_levels_covered

/--
info: 'MathlibExtTest.GlobalTensorRigidityFlat3D.old_ucOnTau_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.GlobalTensorRigidityFlat3D.old_ucOnTau_false

/--
info: 'MathlibExtTest.GlobalTensorRigidityFlat3D.old_tauPos_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.GlobalTensorRigidityFlat3D.old_tauPos_false

/--
info: 'MathlibExtTest.GlobalTensorRigidityFlat3D.old_inner_no_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.GlobalTensorRigidityFlat3D.old_inner_no_chart
/--
info: 'MathlibExtTest.GlobalTensorRigidityFlat3D.flat_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.GlobalTensorRigidityFlat3D.flat_cutoff
