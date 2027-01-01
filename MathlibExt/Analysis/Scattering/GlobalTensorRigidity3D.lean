/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TauChartFamily3D
public import MathlibExt.Analysis.Scattering.UCOnTau3D
public import MathlibExt.Analysis.Scattering.LocalInjectivity3D
public import MathlibExt.Analysis.Scattering.ShellGlobalChart3D
public import MathlibExt.Analysis.Scattering.KernelToBox3D
public import MathlibExt.Analysis.Scattering.ScatStarSolJoins3D
public import MathlibExt.Analysis.Scattering.ShellChordWindowBand3D
public import MathlibExt.Analysis.Scattering.LocalInjectivityWired3D
public import MathlibExt.Analysis.Scattering.ClosedRangePotClass3D

/-!
# Global tensor rigidity: the end-theorem skeleton (tensor rigidity step 9)

This file wires the end theorem of the curved `3D` symmetric 2-tensor rigidity line from ONE
structure, `TensorRigidityInputs`, whose fields are the inputs that are still open. Each field is
taken verbatim from the module of the rung that builds it:

* the named hypotheses of rung 5d (`LocalInjectivity3D`) that are still open: `HZero`,
  `StarSolBound`, `NormalUpperBound`, `NormalKernelCoV` (a.e. form), for the class `Kof m` attached
  to every positive margin vector `m`, with ONE box system `Bx m` and ONE normal operator family
  `Nt m`. `ClosedRangePot` (`ClosedRangePotClass3D.closedRangePot`, #1790) and rung 5d's theorem
  (`LocalInjectivityWired3D.localInjectivity_five`) hold for EVERY class, so they are no longer
  fields (REVIEW_1792_MERGED T1);
* the cap-to-layer bridge of rung 6a part 1 (`capsToLayer`: the `τ`-family, finitely many caps,
  `GlueCaps`, the cutoff `χ v`, the a.e. step): `LocalInjectivity (Kof m)` gives rung 6a's
  class-quantitative `LocalInj` on every `Ω_τ` whose chart lies in the margin class `m`;
* the `τ`-family of charts (`tauCont`, `tauPos`) and unique continuation on each `Ω_τ`
  (`ucOnTau`).

The end theorem `global_tensor_rigidity` then runs rung 6a (`exists_uniform_class`,
`localStep_of_localInj`) and rung 6b (`layer_stripping`) from the empty top layer `Ω_{τ₁} = ∅`
down to `Ω_{τ₀}`: if the transform vanishes on every layer (`null σ` for `σ ≤ τ₁`), then
`f = d^s w` on `Ω_{τ₀}` with `w` meeting the boundary condition.

As each rung lands, its field is replaced by a term and this file must still compile. The field
list and the owner of each field are kept in `herglotz-d1/t3-scat-4f/end/STATUS_END.md` (project
folder), together with every place where two pieces do not yet fit.

No mathematical novelty is claimed. The method is that of P. Stefanov, G. Uhlmann, A. Vasy
(boundary rigidity: J. Amer. Math. Soc. 29 (2016), arXiv:1306.2995; the local tensor transform:
J. Anal. Math. 136 (2018), 151-208, arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D

open Set MeasureTheory MathlibExt.Analysis.Scattering.TensorLayerStripping3D

/-- **`NormalKernelCoV`, almost everywhere** (skeleton change 2, RULING_EXIT_FRAME addendum 3):
`N u = 0` as soon as the transform of a representative `g` of `u` vanishes at almost
every launch that the normal form reads (cut `χ(λ) ≠ 0`, `θ ∈ (0, 2π]`, base point in the
region). For every `F ≥ F₀` (the C4 ask "∀ F" is not needed: 5d reads only `F ≥ F₀`). The data
give `B_F = 0` only there and only a.e.; B1's kernel identity
(`N = B_F^* B_F`, `bfCLM_ae_eq`) gives this form, after passing to a measurable representative
(the launch pushforward is absolutely continuous: `CurveTransformL2F3D.BF_ae_congr`). It implies
5d's `NormalKernelCoV` (same quantifier order `∃ F₀, ∀ F ≥ F₀, ∃ η₁`, C1 of #1794)
(`NormalKernelCoVAE.toCoV`), so 5d is unchanged. Owner: "Prove kernel L2 to H1 bounds" (A2). -/
def NormalKernelCoVAE (K : LocalInjectivity3D.ChartClass) (Nt : LocalInjectivity3D.NormalOps K) :
    Prop :=
  ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∀ c : LocalInjectivity3D.ChartAt K, c.η ≤ η₁ →
    ∀ fam : ScatTensorDefs3D.CurveFamily c.ch, LocalInjectivity3D.TrueFam K fam →
    ∀ (u : c.ch.L2F K.r) (g : ScatTensorDefs3D.E3 → ScatTensorDefs3D.Sym6),
      (u : ScatTensorDefs3D.E3 → ScatTensorDefs3D.Sym6) =ᵐ[c.ch.measureF K.r] g →
      (∀ᵐ m ∂(volume : Measure (ScatTensorDefs3D.E3 × ℝ × ℝ)), K.χ m.2.1 ≠ 0 →
        m.2.2 ∈ Ioc 0 (2 * Real.pi) → m.1 ∈ c.ch.region → fam.BF F g m.1 m.2.1 m.2.2 = 0) →
      Nt c F fam u = 0

/-- The a.e. form gives 5d's `NormalKernelCoV` (whose premise asks `B_F = 0` at every launch). -/
theorem NormalKernelCoVAE.toCoV {K : LocalInjectivity3D.ChartClass}
    {Nt : LocalInjectivity3D.NormalOps K} (h : NormalKernelCoVAE K Nt) :
    LocalInjectivity3D.NormalKernelCoV K Nt := by
  obtain ⟨F₀, h⟩ := h
  refine ⟨F₀, fun F hF => ?_⟩
  obtain ⟨η₁, hη₁, h⟩ := h F hF
  exact ⟨η₁, hη₁, fun c hc fam hfam u g hug hBF =>
    h c hc fam hfam u g hug (Filter.Eventually.of_forall fun m hχ _ _ => hBF _ _ _ hχ)⟩

section Inputs

variable {X V W P ι B : Type*} [TopologicalSpace B] [MeasurableSpace X] [AddCommGroup V]
  [AddCommGroup W]

/-- **The cap wrapper**, as a statement: from 5d's local injectivity on the class `Kof m` to 6a's
`LocalInjAE` on every layer all of whose charts lie in the margin class `m`, with one layer depth
for each cap depth. On the shell it is proved from named pieces (`CapSplit`,
`capWrapper_of_split`). -/
def CapWrapper (Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass)
    (Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)) (μ : Measure X)
    (xt : X → ℝ) (ds : (X → V) → X → W) (bdry : (X → V) → Prop)
    (nullF : (X → W) → ℝ → Prop) (Col : ℝ → Set X) (marg : P → ι → ℝ)
    (q : ℝ × B → P) (S : Set (ℝ × B)) : Prop :=
  ∀ m : ι → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.LocalInjectivity (Kof m) (Nt m) →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ c : ℝ, 0 < c ∧
      ∀ σ, (∃ x ∈ S, x.1 ≤ σ) →
        (∀ p, (σ, p) ∈ S → q (σ, p) ∈ UniformLayerStep3D.ChartClass marg m) →
        TauChartFamily3D.LocalInjAE μ xt ds bdry nullF Col σ c

/-- **The open inputs of the end theorem.** `Kof m` is the 5d chart class attached to the margin
vector `m` of rung 6a; `Bx m` and `Nt m` are the box-norm system and the normal operator family
that every 5d hypothesis of that class speaks of. `μ`, `xt`, `ds`, `bdry`, `f`, `nullF`, `Col`,
`marg`, `q`, `S` are the data of the a.e. layer stripping (`TauChartFamily3D`): charts indexed by
(level, base point) in the compact `S`. Every field is open (owner in `STATUS_END.md`). -/
structure TensorRigidityInputs (Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass)
    (Bx : ∀ m, LocalInjectivity3D.BoxSystem (Kof m))
    (Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)) (μ : Measure X)
    (xt : X → ℝ) (ds : (X → V) → X → W) (bdry : (X → V) → Prop) (f : X → W)
    (nullF : (X → W) → ℝ → Prop) (Col : ℝ → Set X) (τ₀ τ₁ : ℝ) (marg : P → ι → ℝ)
    (q : ℝ × B → P) (S : Set (ℝ × B)) (adm : (X → V) → Prop) : Prop where
  /-- Hodge rung (H-zero): owner "Prove frozen Hodge split". -/
  hZero : ∀ m : ι → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.HZero (Kof m) (Bx m)
  /-- `(★sol′)` for the true `N`: owner "Assemble solenoidal bound" (4f-D, #1713). -/
  starSol : ∀ m : ι → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.StarSolBound (Kof m) (Bx m) (Nt m)
  /-- 4f-U operator instantiation: owner "Assemble solenoidal bound". -/
  normalUpper : ∀ m : ι → ℝ, (∀ i, 0 < m i) →
    LocalInjectivity3D.NormalUpperBound (Kof m) (Bx m) (Nt m)
  /-- B1, N's kernel by main's change of variables (#1717): owner "Prove kernel L2 to H1
  bounds" (A2). -/
  kernelCoVAE : ∀ m : ι → ℝ, (∀ i, 0 < m i) → NormalKernelCoVAE (Kof m) (Nt m)
  /-- `S` is compact: owner "Prove uniform layer step". -/
  compactS : IsCompact S
  /-- The chart margins are continuous on `S`: owner "Prove uniform layer step". -/
  tauCont : ∀ i, ContinuousOn (fun x => marg (q x) i) S
  /-- The chart margins are positive on `S` (strict convexity of the level sets): owner
  "Prove uniform layer step". -/
  tauPos : ∀ x ∈ S, ∀ i, 0 < marg (q x) i
  /-- The collar of a level lies in its layer: owner "Prove uniform layer step". -/
  colSub : ∀ σ, Col σ ⊆ Omega xt σ
  /-- Unique continuation on each `Ω_τ` from the collar (`UCOnTau3D`). Asked at every `τ < σ`,
  including `σ ≥ R` where the collar is empty (VACUITY_AUDIT F4): false for the bare class `AdmE`,
  a theorem for the shell class `shellAdm` (`ucOnTau_shellAdm`), which `ShellRest` fixes. -/
  ucOnTau : ∀ τ σ, τ < σ → TauChartFamily3D.UCOnAE μ xt ds adm τ (Col σ)
  /-- Differences of boundary-condition fields are admissible for unique continuation: owner
  "Prove uniform layer step". -/
  admSub : ∀ u w, bdry u → bdry w → adm (u - w)
  /-- The weak `d^s` is additive a.e. (linearity of `Dom`): owner "Prove uniform layer step". -/
  dsAdd : ∀ u w, ds (u + w) =ᵐ[μ] ds u + ds w
  /-- The boundary condition is closed under addition: owner "Prove uniform layer step". -/
  bdryAdd : ∀ u w, bdry u → bdry w → bdry (u + w)
  /-- `0` meets the boundary condition: owner "Prove uniform layer step". -/
  bdryZero : bdry 0
  /-- The transform data survive subtracting a potential (`N` kills `dsF '' Dom`, B2): owners
  "Prove local injectivity" (NormalKillsPot) and "Prove uniform layer step" (`nullF`). -/
  nullSub : ∀ u σ, bdry u → nullF f σ → nullF (f - ds u) σ
  /-- The top layer is empty (`x̃ < τ₁` on the shell): owner "Prove uniform layer step". -/
  topEmpty : Omega xt τ₁ = ∅
  /-- Some level of `S` is at most `τ₀` (CAP_GLUE_SCOPE): the layer steps are asked only at levels
  at or above a level of `S`, and the loop's levels `σ > τ₀` are. On the shell `S`'s levels start
  at `r₀ = τ₀` (`ShellRest`'s level field). -/
  lowS : ∃ x ∈ S, x.1 ≤ τ₀

end Inputs

section EndTheorem

variable {X V W P ι B : Type*} [TopologicalSpace B] [MeasurableSpace X] [AddCommGroup V]
  [AddCommGroup W] [Finite ι]

omit [AddCommGroup V] [AddCommGroup W] [Finite ι] in
/-- The empty top layer: when `Ω_{τ₁} = ∅`, `0` is a potential there. -/
theorem isPotAE_zero_of_empty [Zero V] {μ : Measure X} {xt : X → ℝ} {ds : (X → V) → X → W}
    {bdry : (X → V) → Prop} {f : X → W} {τ₁ : ℝ} (htop : Omega xt τ₁ = ∅) (h0 : bdry 0) :
    TauChartFamily3D.IsPotAE μ xt ds bdry f τ₁ 0 :=
  ⟨Filter.Eventually.of_forall fun p hp => by rw [htop] at hp; exact absurd hp (notMem_empty p),
    h0⟩

/-- **The end theorem (skeleton).** From the open inputs: if the transform data of `f` vanish on
every layer below `τ₁` (`I f = 0`), then `f = d^s w` a.e. on `Ω_{τ₀}` with `w` meeting the
boundary condition. -/
theorem global_tensor_rigidity {Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass}
    {Bx : ∀ m, LocalInjectivity3D.BoxSystem (Kof m)}
    {Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)} {μ : Measure X}
    {xt : X → ℝ} {ds : (X → V) → X → W} {bdry : (X → V) → Prop} {f : X → W}
    {nullF : (X → W) → ℝ → Prop} {Col : ℝ → Set X} {τ₀ τ₁ : ℝ} {marg : P → ι → ℝ}
    {q : ℝ × B → P} {S : Set (ℝ × B)} {adm : (X → V) → Prop}
    (I : TensorRigidityInputs Kof Bx Nt μ xt ds bdry f nullF Col τ₀ τ₁ marg q S adm)
    (hcap : CapWrapper Kof Nt μ xt ds bdry nullF Col marg q S)
    (hnull : ∀ σ, σ ≤ τ₁ → nullF f σ) :
    ∃ w, bdry w ∧ ∀ᵐ p ∂μ, p ∈ Omega xt τ₀ → f p = ds w p := by
  -- rung 5d on every class, from its five named hypotheses; then the cap wrapper
  have hquant : TauChartFamily3D.QuantLocalInjIdx marg q S
      fun _ σ c => TauChartFamily3D.LocalInjAE μ xt ds bdry nullF Col σ c := by
    intro m hm
    have hLI : LocalInjectivity3D.LocalInjectivity (Kof m) (Nt m) :=
      LocalInjectivityWired3D.localInjectivity_five (I.kernelCoVAE m hm).toCoV
        (ClosedRangePotClass3D.closedRangePot (Kof m)) (I.starSol m hm) (I.normalUpper m hm)
        (I.hZero m hm)
    obtain ⟨η₀, hη₀, hη⟩ := hcap m hm hLI
    exact ⟨η₀, hη₀, fun η h1 h2 => hη η h1 h2⟩
  -- rungs 6a + 6b, a.e.: one class on `S`, the uniform step, strip from the empty top layer
  obtain ⟨v, hv, -⟩ := TauChartFamily3D.uniform_layer_stripping_ae (μ := μ) I.compactS I.dsAdd
    I.bdryAdd I.nullSub I.tauCont I.tauPos hquant I.colSub I.admSub I.ucOnTau hnull
    (isPotAE_zero_of_empty I.topEmpty I.bdryZero) I.lowS
  exact ⟨v, hv.2, hv.1⟩

end EndTheorem

/-! ## The end theorem on the true space (reviewer T1, T3)

`X := E3`, `μ := volume`, `x̃ := shellXt R` (so `Ω_τ` is the annulus `τ < ‖z‖ < R`, `UCOnTau3D`),
fields `V := WField` (a one-form with its weak derivative, as `UCOnTau3D.wds` takes it) and
tensors `W := Sym6`. The global objects that do not exist in Lean yet (JOIN_AUDIT A9: the global
weak `d^s`, the boundary class, the layer data, and "`I f = 0` on every affine geodesic") are the
fields of `ShellData`, with their real types, so later joins are checked against this statement. -/

section A8

/-! ### A8: the normal operators from linear ones (`normalCLM`, #1713)

5d reads `N` as a family of continuous linear maps (`NormalOps`). A concrete `N` (#1730's
`normalFn`) is first a LINEAR map; `ntOfLin` makes it continuous where it is bounded (and `0`
elsewhere), with the same values there (`ntOfLin_apply`). `normalUpperBound_ntOfLin` gives 5d's
`NormalUpperBound` from the box bound of the linear maps plus the box cover (#1713's
`norm_le_of_normalUpperBound`, which supplies the boundedness). -/

open ScatStarSolBoxNorms3D in
/-- **The normal operators of a linear family**: `normalCLM` where a bound exists, else `0`. -/
def ntOfLin {K : LocalInjectivity3D.ChartClass}
    (N : ∀ (c : LocalInjectivity3D.ChartAt K) (_F : ℝ) (_fam : ScatTensorDefs3D.CurveFamily c.ch),
      c.ch.L2F K.r →ₗ[ℂ] c.ch.L2F K.r) : LocalInjectivity3D.NormalOps K := fun c F fam =>
  open Classical in
  if h : ∃ C, ∀ u, ‖N c F fam u‖ ≤ C * ‖u‖ then
    ScatStarSolJoins3D.normalCLM (N c F fam) h.choose h.choose_spec
  else 0

theorem ntOfLin_apply {K : LocalInjectivity3D.ChartClass}
    {N : ∀ (c : LocalInjectivity3D.ChartAt K) (_F : ℝ) (_fam : ScatTensorDefs3D.CurveFamily c.ch),
      c.ch.L2F K.r →ₗ[ℂ] c.ch.L2F K.r} {c : LocalInjectivity3D.ChartAt K} {F : ℝ}
    {fam : ScatTensorDefs3D.CurveFamily c.ch} (h : ∃ C, ∀ u, ‖N c F fam u‖ ≤ C * ‖u‖)
    (u : c.ch.L2F K.r) : ntOfLin N c F fam u = N c F fam u := by
  simp only [ntOfLin, h, ↓reduceDIte, ScatStarSolJoins3D.normalCLM_apply]

open ScatStarSolBoxNorms3D in
/-- **A8 wired**: the box bound of a linear family, with the box cover of `L2F`, is 5d's
`NormalUpperBound` for `ntOfLin`. -/
theorem normalUpperBound_ntOfLin {K : LocalInjectivity3D.ChartClass}
    {Bx : LocalInjectivity3D.BoxSystem K}
    {N : ∀ (c : LocalInjectivity3D.ChartAt K) (_F : ℝ) (_fam : ScatTensorDefs3D.CurveFamily c.ch),
      c.ch.L2F K.r →ₗ[ℂ] c.ch.L2F K.r}
    (h : ∃ η₁ > 0, ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ CU : ℝ, 0 ≤ CU ∧
      ∀ c : LocalInjectivity3D.ChartAt K, c.η ≤ η₁ → ∀ fam : ScatTensorDefs3D.CurveFamily c.ch,
        LocalInjectivity3D.TrueFam K fam →
        NormalUpperBoundOn (Bx c F).B (fun u => ‖u‖) (N c F fam) CU ∧
        ∃ cc > 0, ∃ l2 : (Bx c F).ι → c.ch.L2F K.r → ℝ,
          (∀ v, ENNReal.ofReal cc * ENNReal.ofReal ‖v‖ ^ 2 ≤ ∑' j, ENNReal.ofReal (l2 j v) ^ 2) ∧
          ∀ j v, l2 j v ≤ (Bx c F).B.h1 j ((Bx c F).B.cut j v)) :
    LocalInjectivity3D.NormalUpperBound K Bx (ntOfLin N) := by
  obtain ⟨η₁, hη₁, F₀, hF⟩ := h
  refine ⟨F₀, fun F hF₀ => ?_⟩
  obtain ⟨CU, hCU, hc⟩ := hF F hF₀
  refine ⟨η₁, hη₁, CU, fun c hcη fam hfam u => ?_⟩
  obtain ⟨hN, cc, hcc, l2, hcov, hl2⟩ := hc c hcη fam hfam
  have hb : ∃ C, ∀ u, ‖N c F fam u‖ ≤ C * ‖u‖ :=
    ⟨_, ScatStarSolJoins3D.norm_le_of_normalUpperBound (Bx c F).B (fun u => ‖u‖) l2
      (N c F fam) hcc hCU (fun _ => norm_nonneg _) hcov hl2 hN⟩
  rw [ntOfLin_apply hb]
  exact hN u

end A8

section Shell

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.UCOnTau3D (WField EField edsE edsE_add shellXt omega_shell)

/-! ### The global `d^s` of the shell (A9, from `ShellGlobalChart3D`, #1728)

The layer step's UC (`ucOnTau_shell_euclid`) is stated for the Euclidean weak `d^s`
`edsE (chrBil G)` on `EField`, a bilinear form. The end theorem reads tensors in `Sym6`, so the
shell's `d^s` is `dsE G`: `edsE (chrBil G)` read on the standard basis and halved. On a smooth
one-form `v` it is `ShellGlobalChart3D.dsG` (`dsG_eq_dsE`), and it vanishes exactly where
`edsE` does (`dsE_eq_zero_iff`), so UC passes from `edsE` to `dsE` (`ucOnAE_dsE`). -/

/-- **The global weak `d^s` of the shell metric `G`**, in `Sym6`. -/
def dsE (G : PolarCapScatChart3D.Form3D) (w : E3 → EField) : E3 → Sym6 := fun z =>
  ScatTensorDefs3D.toSym6 fun i j =>
    edsE (ShellGlobalChart3D.chrBil G) w z (PolarCapScatChart3D.e i) (PolarCapScatChart3D.e j) / 2

theorem dsE_add (G : PolarCapScatChart3D.Form3D) (u w : E3 → EField) :
    dsE G (u + w) = dsE G u + dsE G w := by
  funext z
  simp only [dsE, edsE_add, Pi.add_apply]
  ext k
  simp [ScatTensorDefs3D.toSym6, add_div, mul_add]

/-- On a one-form with a derivative, `dsE` is `ShellGlobalChart3D.dsG` (#1728's global `d^s_g`). -/
theorem dsG_eq_dsE {R : ℝ} {G : PolarCapScatChart3D.Form3D} {hG : ThinCapDefs3D.SmoothMetric G}
    (hG' : Differentiable ℝ G) {v : E3 → ScatTensorDefs3D.Vec3C} {z : E3}
    (hv : DifferentiableAt ℝ v z) :
    ShellGlobalChart3D.dsG R G hG v z = dsE G (ShellGlobalChart3D.eFieldOf v) z :=
  ShellGlobalChart3D.dsG_eq_half_edsE hG' hv

/-- A real-bilinear form on `E3` is determined by its values on basis pairs. -/
theorem bilin_eq_sum_basis (A : E3 →L[ℝ] E3 →L[ℝ] ℂ) (u v : E3) :
    A u v = ∑ i, ∑ j, ((u i * v j : ℝ) : ℂ) * A (PolarCapScatChart3D.e i)
      (PolarCapScatChart3D.e j) := by
  conv_lhs => rw [← ShellGlobalChart3D.sum_smul_e u, ← ShellGlobalChart3D.sum_smul_e v]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- A bilinear form vanishing on basis pairs vanishes. -/
theorem edsE_eq_zero_of_basis (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (w : E3 → EField) (z : E3)
    (h : ∀ i j, edsE Γ w z (PolarCapScatChart3D.e i) (PolarCapScatChart3D.e j) = 0) :
    edsE Γ w z = 0 := by
  set A : E3 →L[ℝ] E3 →L[ℝ] ℂ := (w z).2 + (w z).2.flip -
    (2 : ℝ) • ((ContinuousLinearMap.compL ℝ E3 E3 ℂ (w z).1).comp (Γ z)) with hA
  have hE : ∀ u v, edsE Γ w z u v = A u v := by
    intro u v
    simp only [edsE, hA, sub_apply, add_apply,
      ContinuousLinearMap.flip_apply, smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.compL_apply,
      Complex.real_smul]
    push_cast
    ring
  funext u v
  rw [hE, bilin_eq_sum_basis]
  simp [← hE, h]

/-- With a symmetric `Γ`, `dsE` vanishes exactly where `edsE` does. -/
theorem dsE_eq_zero_iff {G : PolarCapScatChart3D.Form3D}
    (hsym : ∀ z u v, ShellGlobalChart3D.chrBil G z u v = ShellGlobalChart3D.chrBil G z v u)
    (w : E3 → EField) (z : E3) :
    dsE G w z = 0 ↔ edsE (ShellGlobalChart3D.chrBil G) w z = 0 := by
  constructor
  · intro h0
    refine edsE_eq_zero_of_basis _ w z fun i j => ?_
    have hT : ∀ a b : Fin 3,
        edsE (ShellGlobalChart3D.chrBil G) w z (PolarCapScatChart3D.e a)
          (PolarCapScatChart3D.e b) / 2 =
        edsE (ShellGlobalChart3D.chrBil G) w z (PolarCapScatChart3D.e b)
          (PolarCapScatChart3D.e a) / 2 := by
      intro a b
      simp only [edsE, hsym z (PolarCapScatChart3D.e a)]
      ring
    have := ScatTensorDefs3D.unsym_toSym6 hT i j
    simp only [dsE] at h0
    rw [h0] at this
    have hz : ScatTensorDefs3D.unsym 0 i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp [ScatTensorDefs3D.unsym]
    rw [hz] at this
    linear_combination -2 * this
  · intro h0
    simp only [dsE, h0]
    ext k
    simp [ScatTensorDefs3D.toSym6]

/-- **UC passes from `edsE` to `dsE`** (they vanish together). -/
theorem ucOnAE_dsE {G : PolarCapScatChart3D.Form3D}
    (hsym : ∀ z u v, ShellGlobalChart3D.chrBil G z u v = ShellGlobalChart3D.chrBil G z v u)
    {xt : E3 → ℝ} {adm : (E3 → EField) → Prop} {τ : ℝ} {C : Set E3}
    (h : TauChartFamily3D.UCOnAE volume xt (edsE (ShellGlobalChart3D.chrBil G)) adm τ C) :
    TauChartFamily3D.UCOnAE volume xt (dsE G) adm τ C := by
  intro u hu hds hC
  refine h u hu ?_ hC
  filter_upwards [hds] with z hz hzΩ
  exact (dsE_eq_zero_iff hsym u z).1 (hz hzΩ)

/-- `Γ = chrBil G` is symmetric for a smooth metric. -/
theorem chrBil_symm {G : PolarCapScatChart3D.Form3D} (hG : ThinCapDefs3D.SmoothMetric G)
    (z u v : E3) : ShellGlobalChart3D.chrBil G z u v = ShellGlobalChart3D.chrBil G z v u := by
  have hG' : Differentiable ℝ G :=
    (hG.smooth.differentiable (by norm_num))
  rw [ShellGlobalChart3D.chrBil_apply, ShellGlobalChart3D.chrBil_apply, Finset.sum_congr rfl]
  intro k _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [PolarCapScatChart3D.chr_symm hG' hG.symm z k j i]
  ring_nf

/-- **The layer step's UC field on the shell, from `ucOnTau_shell_euclid`** (#1718): for the
smooth metric `G`, `dsE G` has UC on `Ω_τ` from any collar containing `Ω_σ \ closure M_set`. -/
theorem ucOnTau_shell_dsE {G : PolarCapScatChart3D.Form3D} (hG : ThinCapDefs3D.SmoothMetric G)
    {Ut Mset C : Set E3} {R R₀ τ σ : ℝ} (hτ : 0 ≤ τ) (hτσ : τ < σ) (hσR : σ < R) (hR₀ : R₀ < R)
    (hM : Mset ⊆ Metric.closedBall 0 R₀) (hUt : Omega (shellXt R) τ ⊆ Ut)
    (hC : Omega (shellXt R) σ \ closure Mset ⊆ C) :
    TauChartFamily3D.UCOnAE volume (shellXt R) (dsE G) (UCOnTau3D.AdmE Ut) τ C := by
  have h := UCOnTau3D.ucOnTau_shell_euclid hτ hτσ hσR hR₀ hM
    (ShellGlobalChart3D.contDiff_chrBil hG).contDiffOn hUt
  intro u hu hds hCu
  refine ucOnAE_dsE (chrBil_symm hG) h u hu hds ?_
  filter_upwards [hCu] with z hz hz' using hz (hC hz')

/-! ### A10: `I_g f = 0` gives `N(e^{-F/x} f) = 0` (the derivation lemma)

For a geodesic family of #1728's `shellChart` whose curve from `(z, λ, θ)` is a chord window
(ends outside the closed ball, outside `M` off `[a, b]`), `NullG` kills `rayI` (`nullG_family`),
so by 5d's F5 (`BF_conj`) `B_F (e^{-F/x} f) = e^{-F/x(z)} I f = 0` for EVERY weight `F`. #1730's
`N = normalFn` is linear in the transform (`normalFn_zero`), so `N (e^{-F/x} f) = 0` at every base
point all of whose launches are chord windows, hence a.e. on any set of such points. -/

section A10

open scoped InnerProductSpace

variable {R : ℝ} {G : PolarCapScatChart3D.Form3D} {hG : ThinCapDefs3D.SmoothMetric G}

/-- #1728's global chart of the shell. -/
local notation "SC" => ShellGlobalChart3D.shellChart R G hG

/-- #1725's binding of a curve family to the launch space `E3 × ℝ × ℝ` of
`ShellChordWindowBand3D`: `Φ((z, λ, θ), t) = γ_{z,λ,θ}(t)`. -/
def famΦ (fam : ScatTensorDefs3D.CurveFamily SC) (q : (E3 × ℝ × ℝ) × ℝ) : E3 :=
  fam.γ q.1.1 q.1.2.1 q.1.2.2 q.2

/-- **The windowed transform** (A10 re-ruling): `B_F` with the chord window `ϑ_w` of the launch
(`ShellChordWindowBand3D.shellWindow`, levels `R² + x/4`, `R² + x/2`) under the integral. The
integrand carries the indicator of `M`, so it is already cut to `closedBall 0 R` (ruling: every
lemma carrying `ϑ_w` is applied after the cut). -/
def BFw (fam : ScatTensorDefs3D.CurveFamily SC) (x F : ℝ) (u : E3 → Sym6) (z : E3)
    (lam θ : ℝ) : ℂ :=
  ∫ t : ℝ, (ShellChordWindowBand3D.shellWindow (famΦ fam) R x (z, lam, θ) t : ℂ) *
    ((SC).region.indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
      ((Real.exp (F / (SC).x (fam.γ z lam θ t) - F / (SC).x z) : ℝ) : ℂ) *
      ⟪ScatTensorDefs3D.symPair (fam.vel z lam θ t), u (fam.γ z lam θ t)⟫_ℂ)

/-- **The named window inputs at a launch** (owner: thread "Prove no-reentry window"; not derived
here): both exits through the level `R² + x/2`, the start inside `R² + x/4`, and `‖γ‖²` twice
differentiable with `(‖γ‖²)″ ≥ 0` wherever `‖γ‖ > R`. -/
structure WindowAt (fam : ScatTensorDefs3D.CurveFamily SC) (x : ℝ) (z : E3) (lam θ : ℝ) :
    Prop where
  hexf : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖fam.γ z lam θ t‖ ^ 2
  hexb : ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖fam.γ z lam θ (-t)‖ ^ 2
  h0 : ‖z‖ ^ 2 < R ^ 2 + x / 4
  rad : ∃ φ' φ'' : ℝ → ℝ, (∀ s, HasDerivAt (fun t => ‖fam.γ z lam θ t‖ ^ 2) (φ' s) s) ∧
    (∀ s, HasDerivAt φ' (φ'' s) s) ∧ ∀ s, R ^ 2 < ‖fam.γ z lam θ s‖ ^ 2 → 0 ≤ φ'' s

/-- The window is jointly measurable in launch and time, from continuity and the exits alone
(ruling: window levels need only measurability). -/
theorem measurable_famWindow {fam : ScatTensorDefs3D.CurveFamily SC}
    (hΦ : Continuous (famΦ fam)) {x : ℝ} (hx : 0 ≤ x)
    (hex : ∀ z lam θ, (∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖fam.γ z lam θ t‖ ^ 2) ∧
      ∃ t, 0 ≤ t ∧ R ^ 2 + x / 2 ≤ ‖fam.γ z lam θ (-t)‖ ^ 2) :
    Measurable fun q : (E3 × ℝ × ℝ) × ℝ =>
      ShellChordWindowBand3D.shellWindow (famΦ fam) R x q.1 q.2 :=
  ShellChordWindowBand3D.measurable_shellWindow hΦ (fun p => (hex p.1 p.2.1 p.2.2).1)
    (fun p => (hex p.1 p.2.1 p.2.2).2) hx

/-- **A10, the transform** (re-ruled): `NullG` gives `B_F^w (e^{-F/x} f) = 0` at every launch with
the named window inputs, for every `F`. The chord is `[a′, b′]` of the window; no chord-window
hypothesis. -/
theorem nullG_BFw_conjDown {f : E3 → Sym6} (hf : ShellGlobalChart3D.NullG R G f)
    {fam : ScatTensorDefs3D.CurveFamily SC} (hg : fam.IsGeodesic) (hΦ : Continuous (famΦ fam))
    {x : ℝ} (hx : 0 < x) (F : ℝ) {z : E3} {lam θ : ℝ} (hw : WindowAt fam x z lam θ) :
    BFw fam x F (LocalInjectivity3D.conjDown SC F f) z lam θ = 0 := by
  obtain ⟨hexf, hexb, h0, φ', φ'', hd, hd', hconv⟩ := hw
  have h0' : ‖famΦ fam ((z, lam, θ), 0)‖ ^ 2 < R ^ 2 + x / 4 := by
    simpa [famΦ, fam.start] using h0
  have hcut : ∀ t, R < ‖famΦ fam ((z, lam, θ), t)‖ →
      (SC).region.indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
        ((Real.exp (F / (SC).x (fam.γ z lam θ t) - F / (SC).x z) : ℝ) : ℂ) *
        ⟪ScatTensorDefs3D.symPair (fam.vel z lam θ t),
          LocalInjectivity3D.conjDown SC F f (fam.γ z lam θ t)⟫_ℂ
        = 0 := by
    intro t ht
    have : fam.γ z lam θ t ∉ (SC).region := by
      change fam.γ z lam θ t ∉ Metric.ball 0 R
      simp only [Metric.mem_ball, dist_zero_right, not_lt]
      exact ht.le
    rw [Set.indicator_of_notMem this, zero_mul, zero_mul]
  rw [BFw, ShellChordWindowBand3D.shellWindow_chord (Φ := famΦ fam) (p := (z, lam, θ)) hΦ hx
    hd hd' hconv hexf hexb h0' hcut]
  -- the ends `a′, b′` are outside the closed ball, at the level `R² + x/2`
  have hc : R ^ 2 + x / 4 < R ^ 2 + x / 2 := by linarith
  have hb0 : ShellChordWindowBand3D.bwdR (famΦ fam) ((z, lam, θ), 0) < R ^ 2 + x / 2 := by
    simp only [ShellChordWindowBand3D.bwdR, neg_zero]; linarith
  have hf0 : ShellChordWindowBand3D.fwdR (famΦ fam) ((z, lam, θ), 0) < R ^ 2 + x / 2 := by
    simp only [ShellChordWindowBand3D.fwdR]; linarith
  have ha := ShellChordWindowBand3D.hitTime_eq (f := ShellChordWindowBand3D.bwdR (famΦ fam))
    (c := R ^ 2 + x / 2) (p := (z, lam, θ)) (ShellChordWindowBand3D.continuous_bwdR hΦ) hexb hb0
  have hb := ShellChordWindowBand3D.hitTime_eq (f := ShellChordWindowBand3D.fwdR (famΦ fam))
    (c := R ^ 2 + x / 2) (p := (z, lam, θ)) (ShellChordWindowBand3D.continuous_fwdR hΦ) hexf hf0
  have hout : ∀ w : E3, ‖w‖ ^ 2 = R ^ 2 + x / 2 → R < ‖w‖ := by
    intro w hw'
    by_contra hn
    push Not at hn
    rcases le_or_gt 0 R with hR | hR
    · have := pow_le_pow_left₀ (norm_nonneg w) hn 2; linarith
    · linarith [norm_nonneg w]
  obtain ⟨h1, h2, h3, h4⟩ := ShellChordWindowBand3D.shellEnds_order (Φ := famΦ fam) (R := R)
    (p := (z, lam, θ)) hΦ hx hexf hexb h0'
  have hea : (ShellChordWindowBand3D.shellEnds (famΦ fam) R x (z, lam, θ)).1 =
      -ShellChordWindowBand3D.hitTime (ShellChordWindowBand3D.bwdR (famΦ fam)) (R ^ 2 + x / 2)
        (z, lam, θ) := rfl
  have heb : (ShellChordWindowBand3D.shellEnds (famΦ fam) R x (z, lam, θ)).2.2.2 =
      ShellChordWindowBand3D.hitTime (ShellChordWindowBand3D.fwdR (famΦ fam)) (R ^ 2 + x / 2)
        (z, lam, θ) := rfl
  have hRa : R < ‖fam.γ z lam θ (ShellChordWindowBand3D.shellEnds (famΦ fam) R x
      (z, lam, θ)).1‖ := by
    rw [hea]; exact hout _ ha
  have hRb : R < ‖fam.γ z lam θ (ShellChordWindowBand3D.shellEnds (famΦ fam) R x
      (z, lam, θ)).2.2.2‖ := by
    rw [heb]; exact hout _ hb
  have hI := hf _ _ _ _ ⟨by linarith,
    ShellGlobalChart3D.isGGeodesicOn_of_family fam hg z lam θ _ _, hRa, hRb⟩
  have hpt : ∀ t, (SC).region.indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
        ((Real.exp (F / (SC).x (fam.γ z lam θ t) - F / (SC).x z) : ℝ) : ℂ) *
        ⟪ScatTensorDefs3D.symPair (fam.vel z lam θ t),
          LocalInjectivity3D.conjDown SC F f (fam.γ z lam θ t)⟫_ℂ =
      ((Real.exp (-F / (SC).x z) : ℝ) : ℂ) *
        ((Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
          ⟪ScatTensorDefs3D.symPair (fam.vel z lam θ t), f (fam.γ z lam θ t)⟫_ℂ) := by
    intro t
    simp only [LocalInjectivity3D.conjDown, inner_smul_right]
    have he : Real.exp (F / (SC).x (fam.γ z lam θ t) - F / (SC).x z) *
        Real.exp (-F / (SC).x (fam.γ z lam θ t)) = Real.exp (-F / (SC).x z) := by
      rw [← Real.exp_add]; congr 1; ring
    have he' : ((Real.exp (F / (SC).x (fam.γ z lam θ t) - F / (SC).x z) : ℝ) : ℂ) *
        ((Real.exp (-F / (SC).x (fam.γ z lam θ t)) : ℝ) : ℂ) =
        ((Real.exp (-F / (SC).x z) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, he]
    change _ = _ * ((SC).region.indicator _ _ * _)
    calc _ = (SC).region.indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
          (((Real.exp (F / (SC).x (fam.γ z lam θ t) - F / (SC).x z) : ℝ) : ℂ) *
            ((Real.exp (-F / (SC).x (fam.γ z lam θ t)) : ℝ) : ℂ)) *
          ⟪ScatTensorDefs3D.symPair (fam.vel z lam θ t), f (fam.γ z lam θ t)⟫_ℂ := by ring
      _ = _ := by rw [he']; ring
  simp only [hpt]
  rw [integral_const_mul]
  simp only [ShellGlobalChart3D.IgRay] at hI
  rw [hI, mul_zero]

/-- **A10, the normal operator** (re-ruled): at a base point all of whose launches carry the named
window inputs, #1730's `N = normalFn` of the windowed `B_F^w (e^{-F/x} f)` vanishes. -/
theorem nullG_normalFn_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : E3 → Sym6} (hf : ShellGlobalChart3D.NullG R G f)
    {fam : ScatTensorDefs3D.CurveFamily SC} (hg : fam.IsGeodesic) (hΦ : Continuous (famΦ fam))
    {x : ℝ} (hx : 0 < x)
    (F S : ℝ) (χ ζ : ℝ → ℝ) (xf : E3 → ℝ) (κ : E3 → ℝ → ℝ) (p : E3 → ℝ → ℝ → V) {z : E3}
    (hw : ∀ lam θ, WindowAt fam x z lam θ) :
    KernelToBox3D.normalFn F S χ ζ xf κ p
      (fun z' lam θ => BFw fam x F (LocalInjectivity3D.conjDown SC F f) z' lam θ) z = 0 := by
  have hb : (fun z' lam θ => BFw fam x F (LocalInjectivity3D.conjDown SC F f) z' lam θ) z =
      (fun _ _ _ => (0 : ℂ)) z := by
    funext lam θ
    exact nullG_BFw_conjDown hf hg hΦ hx F (hw lam θ)
  simp only [KernelToBox3D.normalFn, KernelToBox3D.normalFnW] at *
  simp only [hb]
  simp

/-- **A10, a.e.** (re-ruled): `N` of `B_F^w (e^{-F/x} f)` vanishes a.e. on the set `A` of base
points whose launches carry the window inputs, for any measure. No chord-window hypothesis. -/
theorem nullG_normalFn_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : E3 → Sym6} (hf : ShellGlobalChart3D.NullG R G f)
    {fam : ScatTensorDefs3D.CurveFamily SC} (hg : fam.IsGeodesic) (hΦ : Continuous (famΦ fam))
    {x : ℝ} (hx : 0 < x)
    (F S : ℝ) (χ ζ : ℝ → ℝ) (xf : E3 → ℝ) (κ : E3 → ℝ → ℝ) (p : E3 → ℝ → ℝ → V)
    (μ : Measure E3) {A : Set E3} (hA : ∀ z ∈ A, ∀ lam θ, WindowAt fam x z lam θ) :
    ∀ᵐ z ∂μ, z ∈ A → KernelToBox3D.normalFn F S χ ζ xf κ p
      (fun z' lam θ => BFw fam x F (LocalInjectivity3D.conjDown SC F f) z' lam θ) z = 0 :=
  Filter.Eventually.of_forall fun z hz =>
    nullG_normalFn_zero hf hg hΦ hx F S χ ζ xf κ p (hA z hz)

end A10

/-! ### The boundary class (plan owner ruling, RULING_BDRY_NOREENTRY.md §1, 20:50Z revision)

`shellBdry M U u`: `u = 0` a.e. outside `M` (the extension-by-zero form of SUV's `∂M` condition)
AND `u` admissible on the open set `U` (the ball `‖z‖ < R`): locally integrable with a weak
gradient (`AdmE`). Both are closed conditions; no density or limits. -/

set_option maxSynthPendingDepth 3

/-- `f` is `L²` on every compact subset of `U` (`L²_loc(U)`). -/
def L2Loc {W : Type*} [NormedAddCommGroup W] (U : Set E3) (f : E3 → W) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K)

theorem L2Loc.zero {W : Type*} [NormedAddCommGroup W] (U : Set E3) :
    L2Loc U (fun _ : E3 => (0 : W)) := fun _ _ _ => MemLp.zero

theorem L2Loc.add {W : Type*} [NormedAddCommGroup W] {U : Set E3} {f g : E3 → W}
    (hf : L2Loc U f) (hg : L2Loc U g) : L2Loc U (fun z => f z + g z) := fun K hK hKU =>
  (hf K hK hKU).add (hg K hK hKU)

theorem L2Loc.sub {W : Type*} [NormedAddCommGroup W] {U : Set E3} {f g : E3 → W}
    (hf : L2Loc U f) (hg : L2Loc U g) : L2Loc U (fun z => f z - g z) := fun K hK hKU =>
  (hf K hK hKU).sub (hg K hK hKU)

/-- A continuous CLM-valued coefficient keeps `L²_loc`. -/
theorem L2Loc.clm {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {U : Set E3} {M : E3 → W →L[ℝ] W'}
    (hM : ContinuousOn M U) {f : E3 → W} (hf : L2Loc U f) : L2Loc U (fun z => M z (f z)) := by
  intro K hK hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hM.mono hKU)
  have hMm : AEStronglyMeasurable M (volume.restrict K) :=
    (hM.mono hKU).aestronglyMeasurable hK.measurableSet
  refine (hf K hK hKU).of_le_mul (c := C) ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hMm.prodMk (hf K hK hKU).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact (M z).le_of_opNorm_le (hC z hz) (f z)

/-- **The boundary class**: zero a.e. outside `M`, admissible on `U`, with components and
gradient in `L²_loc(U)` (ruling 20:55Z). -/
def shellBdry (M U : Set E3) (u : E3 → EField) : Prop :=
  (∀ᵐ z ∂volume, z ∉ M → u z = 0) ∧ UCOnTau3D.AdmE U u ∧
    L2Loc U (fun z => (u z).1) ∧ L2Loc U (fun z => (u z).2)

theorem admE_zero (U : Set E3) : UCOnTau3D.AdmE U (0 : E3 → EField) :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ _ _ e => by simp⟩

theorem admE_add {U : Set E3} {u w : E3 → EField} (hu : UCOnTau3D.AdmE U u)
    (hw : UCOnTau3D.AdmE U w) : UCOnTau3D.AdmE U (u + w) := by
  have h := hu.sub ((admE_zero U).sub hw)
  have e : u - (0 - w) = u + w := by abel
  rwa [e] at h

theorem shellBdry_zero (M U : Set E3) : shellBdry M U 0 :=
  ⟨Filter.Eventually.of_forall fun _ _ => rfl, admE_zero U, L2Loc.zero U, L2Loc.zero U⟩

theorem shellBdry_add {M U : Set E3} {u w : E3 → EField} (hu : shellBdry M U u)
    (hw : shellBdry M U w) : shellBdry M U (u + w) := by
  refine ⟨?_, admE_add hu.2.1 hw.2.1, hu.2.2.1.add hw.2.2.1, hu.2.2.2.add hw.2.2.2⟩
  filter_upwards [hu.1, hw.1] with z h1 h2 hz
  rw [Pi.add_apply, h1 hz, h2 hz, add_zero]

theorem shellBdry_sub {M U : Set E3} {u w : E3 → EField} (hu : shellBdry M U u)
    (hw : shellBdry M U w) : shellBdry M U (u - w) := by
  refine ⟨?_, hu.2.1.sub hw.2.1, hu.2.2.1.sub hw.2.2.1, hu.2.2.2.sub hw.2.2.2⟩
  filter_upwards [hu.1, hw.1] with z h1 h2 hz
  rw [Pi.sub_apply, h1 hz, h2 hz, sub_zero]

/-- **Admissibility** on any `Ω_τ ⊆ U` (what `admSub` and `ucOnTau_shell_dsE` take). -/
theorem shellBdry_admSub {M U V : Set E3} {u w : E3 → EField} (hu : shellBdry M U u)
    (hw : shellBdry M U w) (hVU : V ⊆ U) : UCOnTau3D.AdmE V (u - w) :=
  (hu.2.1.sub hw.2.1).mono hVU

/-- **The collar is forced**: with `M ⊆ closedBall 0 R₀`, a field of the class vanishes a.e. on
`ball 0 R \ closedBall 0 R₀` (nonempty and open when `0 ≤ R₀ < R`): this is what makes unique
continuation from the collar bite. -/
theorem shellBdry_collar_zero {M U : Set E3} {R₀ R : ℝ} (hM : M ⊆ Metric.closedBall 0 R₀)
    {u : E3 → EField} (hu : shellBdry M U u) :
    ∀ᵐ z ∂volume, z ∈ Metric.ball 0 R \ Metric.closedBall 0 R₀ → u z = 0 := by
  filter_upwards [hu.1] with z h hz
  exact h fun hzM => hz.2 (hM hzM)

/-- The constant field `(a, 0)` on the closed ball, `0` outside. -/
def constBallE (R : ℝ) (a : E3 →L[ℝ] ℂ) : E3 → EField :=
  (Metric.closedBall (0 : E3) R).indicator fun _ => ((a, 0) : EField)

lemma constBallE_fst (R : ℝ) (a : E3 →L[ℝ] ℂ) :
    (fun z => (constBallE R a z).1) = (Metric.closedBall (0 : E3) R).indicator fun _ => a := by
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : E3) R <;> simp [constBallE, hz]

lemma constBallE_snd (R : ℝ) (a : E3 →L[ℝ] ℂ) :
    (fun z => (constBallE R a z).2) = fun _ => 0 := by
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : E3) R <;> simp [constBallE, hz]

/-- **Control (REVIEW_BDRY_RULING 1): with `R₀ = R` the class is too weak.** Every constant
`(a, 0)` on the closed ball is in `shellBdry (closedBall 0 R) (ball 0 R)`. -/
theorem constBallE_mem (R : ℝ) (a : E3 →L[ℝ] ℂ) :
    shellBdry (Metric.closedBall 0 R) (Metric.ball 0 R) (constBallE R a) := by
  have hli : LocallyIntegrable ((Metric.closedBall (0 : E3) R).indicator fun _ => a) volume :=
    (locallyIntegrable_const a).indicator Metric.isClosed_closedBall.measurableSet
  refine ⟨Filter.Eventually.of_forall fun z hz => by simp [constBallE, hz], ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [constBallE_fst]; exact hli.locallyIntegrableOn _
  · rw [constBallE_snd]; exact locallyIntegrableOn_zero
  · rw [constBallE_fst, constBallE_snd]
    intro ψ hψ hψc hψs u
    have hc := CollarPoincareDensity3D.hasWeakGradOn_of_contDiff
      (contDiff_const (c := a)) (Metric.ball (0 : E3) R) ψ hψ hψc hψs u
    have hc0 : ∫ x, fderiv ℝ ψ x u • a = 0 := by rw [hc]; simp
    simp only [zero_apply, smul_zero, integral_zero, neg_zero]
    rw [← hc0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : E3) R
    · simp [Metric.ball_subset_closedBall hx]
    · have : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hψs h)
      simp [this]
  · intro K hK _
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    rw [constBallE_fst]
    have hs : MeasurableSet (Metric.closedBall (0 : E3) R) := measurableSet_closedBall
    exact MemLp.indicator (μ := volume.restrict K) hs.nullMeasurableSet (memLp_const a)
  · intro K _ _
    rw [constBallE_snd]; exact MemLp.zero

/-- **Control: with `0 ≤ R₀ < R` the same constant (`a ≠ 0`) is NOT in the class.** -/
theorem constBallE_not_mem {R₀ R : ℝ} (h0 : 0 ≤ R₀) (hR : R₀ < R) {a : E3 →L[ℝ] ℂ}
    (ha : a ≠ 0) : ¬ shellBdry (Metric.closedBall 0 R₀) (Metric.ball 0 R) (constBallE R a) := by
  intro h
  have hz := shellBdry_collar_zero (R := R) (le_refl _) h
  set A := Metric.ball (0 : E3) R \ Metric.closedBall 0 R₀
  have hA : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hne : A.Nonempty := by
    obtain ⟨v, hv⟩ : ∃ v : E3, ‖v‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨((R₀ + R) / 2) • v, ?_, ?_⟩
    · simp [norm_smul, hv, abs_of_pos (by linarith : (0 : ℝ) < R₀ + R)]; linarith
    · simp [norm_smul, hv, abs_of_pos (by linarith : (0 : ℝ) < R₀ + R)]; linarith
  have hpos : 0 < volume A := hA.measure_pos volume hne
  have hnull : volume A = 0 := by
    rw [ae_iff] at hz
    refine measure_mono_null (fun z hzA => ?_) hz
    simp only [Classical.not_imp, mem_ofPred_eq]
    refine ⟨hzA, fun h0' => ha ?_⟩
    have := congrArg Prod.fst h0'
    simpa [constBallE, Metric.ball_subset_closedBall hzA.1] using this
  exact hpos.ne' hnull

/-- **The cutoff of a field** by a real `χ`: `χ u` with its product-rule gradient
`χ ∂u + dχ ⊗ u`. -/
def cutE (χ : E3 → ℝ) (u : E3 → EField) (z : E3) : EField :=
  (χ z • (u z).1, χ z • (u z).2 + (fderiv ℝ χ z).smulRight ((u z).1))

/-- **The cutoff keeps the class**, for `χ` that is `C¹` on the open `U`. -/
theorem shellBdry_cutoff {M U : Set E3} (hU : IsOpen U) {u : E3 → EField} {χ : E3 → ℝ}
    (hχ : ContDiffOn ℝ 1 χ U) (hu : shellBdry M U u) : shellBdry M U (cutE χ u) := by
  obtain ⟨h0, ⟨h1, h2, h3⟩, l1, l2⟩ := hu
  have hc1 : ContinuousOn (fun z => χ z • ContinuousLinearMap.id ℝ (E3 →L[ℝ] ℂ)) U :=
    hχ.continuousOn.smul continuousOn_const
  have hc2 : ContinuousOn (fun z => χ z • ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3 →L[ℝ] ℂ)) U :=
    hχ.continuousOn.smul continuousOn_const
  have hd : ContinuousOn (fun z => ContinuousLinearMap.smulRightL ℝ E3 (E3 →L[ℝ] ℂ)
      (fderiv ℝ χ z)) U :=
    (ContinuousLinearMap.smulRightL ℝ E3 (E3 →L[ℝ] ℂ)).continuous.comp_continuousOn
      (hχ.continuousOn_fderiv_of_isOpen hU le_rfl)
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [h0] with z h hz
    have e := h hz
    simp only [cutE, e, Prod.fst_zero, Prod.snd_zero, smul_zero, zero_add]
    ext <;> simp
  · simpa [cutE] using KillingWeakRegularity3D.locallyIntegrableOn_clm_continuousOn hU hc1 h1
  · have := (KillingWeakRegularity3D.locallyIntegrableOn_clm_continuousOn hU hc2 h2).add
      (KillingWeakRegularity3D.locallyIntegrableOn_clm_continuousOn hU hd h1)
    exact this
  · simpa [cutE] using h3.smul_contDiffOn hU h1 h2 hχ
  · simpa [cutE] using L2Loc.clm hc1 l1
  · simpa [cutE] using (L2Loc.clm hc2 l2).add (L2Loc.clm hd l1)

/-- `dsE` is pointwise in the field: fields equal at `z` have equal `dsE` at `z`. -/
theorem dsE_congr_pt (G : PolarCapScatChart3D.Form3D) {u w : E3 → EField} {z : E3}
    (h : u z = w z) : dsE G u z = dsE G w z := by
  simp only [dsE, edsE, h]

/-- **Gluing the cap potentials** (CapSplit.glue's conclusion) once they agree: if per-cap
potentials `u i` of `g` on pieces `P i` covering `Ω` all agree a.e. on their pieces with ONE of
them, `u i₀` (UC on the overlaps, `glue_euclid`), then `u i₀` is a potential of `g` on `Ω`
vanishing on the collar. No regularity is lost: `u i₀` is already in the class. -/
theorem glue_of_agree (G : PolarCapScatChart3D.Form3D) {ι : Type*} [Countable ι]
    {P : ι → Set E3} {u : ι → E3 → EField} {g : E3 → Sym6} {Ω C : Set E3} (i₀ : ι)
    (hcov : Ω ⊆ ⋃ i, P i) (hpot : ∀ i, ∀ᵐ z ∂volume, z ∈ P i → g z = dsE G (u i) z)
    (hcol : ∀ i, ∀ᵐ z ∂volume, z ∈ C ∩ P i → u i z = 0)
    (hagree : ∀ i, ∀ᵐ z ∂volume, z ∈ P i → u i z = u i₀ z) :
    (∀ᵐ z ∂volume, z ∈ Ω → g z = dsE G (u i₀) z) ∧ ∀ᵐ z ∂volume, z ∈ C ∩ Ω → u i₀ z = 0 := by
  have hp := ae_all_iff.2 hpot
  have hc := ae_all_iff.2 hcol
  have ha := ae_all_iff.2 hagree
  constructor
  · filter_upwards [hp, ha] with z h1 h2 hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hz)
    rw [h1 i hi, dsE_congr_pt G (h2 i hi)]
  · filter_upwards [hc, ha] with z h1 h2 hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hz.2)
    rw [← h2 i hi]
    exact h1 i ⟨hz.1, hi⟩

/-- **UC's input**: two fields of the class agree a.e. on `Ω \ closure M` (the collar of
`ucOnTau_shell_dsE`). -/
theorem shellBdry_uc {M U : Set E3} {u w : E3 → EField} (hu : shellBdry M U u)
    (hw : shellBdry M U w) (Ω : Set E3) : ∀ᵐ z ∂volume, z ∈ Ω \ closure M → (u - w) z = 0 := by
  filter_upwards [(shellBdry_sub hu hw).1] with z h hz
  exact h fun hzM => hz.2 (subset_closure hzM)

/-! ### The admissibility class of unique continuation (VACUITY_AUDIT F4, 2027-01-01)

`TensorRigidityInputs.ucOnTau` is asked at EVERY `τ < σ`, and the layer loop calls it at
`σ = τ + ε` with `τ` up to `τ₁ = R`. For `σ ≥ R` the collar `Col σ ⊆ Ω_σ` is empty, so with the bare
class `AdmE Ut` the field is false (flat metric, a constant one-form: `constOneForm_not_ucOnTau` in
the test file `GlobalTensorRigidityFlat3D`). The fix: the admissibility class carries the
boundary condition's support, `u = 0` a.e. off `M` (`shellAdm`). Differences of boundary-class
fields stay in it (`shellBdry_shellAdm_sub`), and UC then holds on every `Ω_τ` from ANY collar
(`ucOnTau_shellAdm`): it applies `ucOnTau_shell_dsE` at `σ′ = (max (max τ 0) R₀ + R)/2 < R`, whose
collar `Ω_{σ′} \ closure M` is where the class already vanishes. -/

/-- **The admissibility class of UC on the shell**: admissible on `U` (`AdmE`) and zero a.e. off
`M`. -/
def shellAdm (M U : Set E3) (u : E3 → EField) : Prop :=
  UCOnTau3D.AdmE U u ∧ ∀ᵐ z ∂volume, z ∉ M → u z = 0

/-- `admSub` for `shellAdm`: differences of boundary-class fields are in it. -/
theorem shellBdry_shellAdm_sub {M U : Set E3} {u w : E3 → EField} (hu : shellBdry M U u)
    (hw : shellBdry M U w) : shellAdm M U (u - w) :=
  ⟨hu.2.1.sub hw.2.1, (shellBdry_sub hu hw).1⟩

/-- Points off the ball `‖z‖ < R` and the origin are the only points outside every `Ω_τ`, `τ ≥ 0`:
if `τ < x̃ z` but not `max τ 0 < x̃ z`, then `x̃ z ≤ 0`. -/
theorem shellXt_nonpos_or {R : ℝ} {z : E3} (h : shellXt R z ≤ 0) : z = 0 ∨ R ≤ ‖z‖ := by
  unfold shellXt at h
  split_ifs at h with hz
  · exact Or.inl (norm_le_zero_iff.1 h)
  · exact Or.inr (not_lt.1 hz)

/-- **`ucOnTau` on the shell for `shellAdm`, at every `τ`, from every collar `C`** (F4 fix). -/
theorem ucOnTau_shellAdm {G : PolarCapScatChart3D.Form3D} (hG : ThinCapDefs3D.SmoothMetric G)
    {M : Set E3} {R R₀ : ℝ} (h0 : 0 ≤ R₀) (hR₀ : R₀ < R) (hM : M ⊆ Metric.closedBall 0 R₀)
    (τ : ℝ) (C : Set E3) :
    TauChartFamily3D.UCOnAE volume (shellXt R) (dsE G) (shellAdm M (Metric.ball 0 R)) τ C := by
  intro u hu hds _
  have hR : 0 < R := h0.trans_lt hR₀
  by_cases hτR : R ≤ τ
  · refine Filter.Eventually.of_forall fun z hz => absurd hz ?_
    simp only [Omega, mem_ofPred_eq, not_lt]
    unfold shellXt
    split_ifs with h
    · linarith
    · linarith
  replace hτR : τ < R := lt_of_not_ge hτR
  set τ' := max τ 0 with hτ'
  have hτ'0 : 0 ≤ τ' := le_max_right _ _
  have hτ'R : τ' < R := max_lt hτR hR
  set σ' := (max τ' R₀ + R) / 2 with hσ'
  have hmax : max τ' R₀ < R := max_lt hτ'R hR₀
  have hτσ : τ' < σ' := by have := le_max_left τ' R₀; linarith
  have hσR : σ' < R := by linarith
  have hUt : Omega (shellXt R) τ' ⊆ Metric.ball 0 R := by
    rw [omega_shell hτ'0]
    intro z hz
    simpa using hz.2
  have hUC := ucOnTau_shell_dsE hG (Ut := Metric.ball 0 R) (Mset := M)
    (C := Omega (shellXt R) σ' \ closure M) hτ'0 hτσ hσR hR₀ hM hUt subset_rfl
  have hds' : ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) τ' → dsE G u z = 0 := by
    filter_upwards [hds] with z hz hz' using hz (Omega_anti _ (le_max_left _ _) hz')
  have hC' : ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ' \ closure M → u z = 0 := by
    filter_upwards [hu.2] with z hz hz' using hz fun hzM => hz'.2 (subset_closure hzM)
  have h1 := hUC u hu.1 hds' hC'
  have hne : ∀ᵐ z ∂(volume : Measure E3), z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h1, hu.2, hne] with z hz1 hz2 hz0 hzΩ
  by_cases hzτ' : z ∈ Omega (shellXt R) τ'
  · exact hz1 hzτ'
  · have hle : shellXt R z ≤ 0 := by
      simp only [Omega, mem_ofPred_eq, not_lt] at hzτ' hzΩ
      rcases le_total τ 0 with h | h
      · rwa [hτ', max_eq_right h] at hzτ'
      · rw [hτ', max_eq_left h] at hzτ'; linarith
    rcases shellXt_nonpos_or hle with h | h
    · exact absurd h hz0
    · refine hz2 fun hzM => ?_
      have := hM hzM
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith

/-- **The regularity class of the data** (REVIEW_1725_METRIC_SECOND F1): `f` measurable and `L²` on
`M`, the class the estimates live in. It excludes `d^s(|z - p|^{-1/2} a)`-type fields, which are not
`L²` near `p` yet satisfy `NullG` (their non-integrable chords read as `0`). -/
def ShellReg (Mset : Set E3) (f : E3 → Sym6) : Prop :=
  AEStronglyMeasurable f volume ∧ MemLp f 2 (volume.restrict Mset)

/-- **A launch family of curves of bounded density** (RULING_EXIT_FRAME addendum 3,
REVIEW_1789 R1):
launches `m` in `E3 × ℝ × ℝ` with an s-finite launch measure `ν`, Euclidean curves `γ m` with
velocities `vel m`, both jointly measurable in `(m, t)`, and for every time bound `T` one constant
`C` with `ν.map (γ · t) ≤ C • volume` for `|t| ≤ T` (the launch-time pushforward has bounded
density). A launch flow with an invariant density gives this (Liouville): the UNIT-SPEED
`G`-geodesic family is of this kind. The cap family in its own speed `α ~ x` need NOT be: the time
change can fold at `t ≈ 1/|Xα|` (REVIEW_1789_B D1). So the cap launches are reached from the
unit-speed family by a local diffeomorphism of launches, with the ray integral scaled by `α`; that
transfer is a separate step, not this structure. No geodesic condition is asked: only the chords
(`IsChord`, a `G`-geodesic condition) are read. Generic in the launch type `Λ` (RULING_UNITFAM
step 1): the unit-speed family lives on 6-dimensional (position, velocity) launches, the flat
control on `E3 × ℝ × ℝ`. -/
structure GeoLaunchFamily (Λ : Type*) [MeasurableSpace Λ] where
  /-- The launch measure. -/
  ν : Measure Λ
  sFinite : SFinite ν
  /-- The curves. -/
  γ : Λ → ℝ → E3
  /-- Their velocities. -/
  vel : Λ → ℝ → E3
  measurable_γ : Measurable fun p : Λ × ℝ => γ p.1 p.2
  measurable_vel : Measurable fun p : Λ × ℝ => vel p.1 p.2
  density : ∀ T : ℝ, ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ t, |t| ≤ T → ν.map (fun m => γ m t) ≤ C • volume

/-- **The layer data** (RULING_EXIT_FRAME addendum 3, skeleton change 1): `g` is measurable and
`L²` on `M`, vanishes a.e. off `M` (C2: chord integrals are Bochner integrals, so the support
condition is what stops non-integrable chords from reading `0`), and for every launch family of
bounded density, a.e. launch has `I_g g = 0` on every `G`-chord of its curve. Unlike `NullG` it is
a.e.-robust in `g` (so it survives subtracting weak potentials: `nullSub`), and it reads `G` only
through `IsChord` (C3). -/
def ChordNull (R : ℝ) (G : PolarCapScatChart3D.Form3D) (Mset : Set E3) (g : E3 → Sym6) : Prop :=
  ShellReg Mset g ∧ (∀ᵐ z ∂volume, z ∉ Mset → g z = 0) ∧
    ∀ (Λ : Type) [MeasurableSpace Λ] (fl : GeoLaunchFamily Λ), ∀ᵐ m ∂fl.ν, ∀ a b,
      ShellGlobalChart3D.IsChord R G (fl.γ m) (fl.vel m) a b →
      ShellGlobalChart3D.IgRay R g (fl.γ m) (fl.vel m) a b = 0

/-- **`NullG` gives the layer data** (A10, `layer_of_geod`): pointwise chord data give the a.e. ones
for every family. -/
theorem chordNull_of_nullG {R : ℝ} {G : PolarCapScatChart3D.Form3D} {Mset : Set E3}
    {f : E3 → Sym6} (hreg : ShellReg Mset f) (hsupp : ∀ z, z ∉ Mset → f z = 0)
    (hf : ShellGlobalChart3D.NullG R G f) : ChordNull R G Mset f :=
  ⟨hreg, Filter.Eventually.of_forall hsupp,
    fun _ _ _ => Filter.Eventually.of_forall fun _ a b h => hf _ _ a b h⟩

/-- **The global objects of the shell** of `E3` with the metric `G`. `d^s` is `dsE G`
(A9, #1728), `I_g f = 0` is `ShellGlobalChart3D.NullG R G f` (#1728) and the boundary class is
`shellBdry M U` (ruling §1); only `M`, `U`, the layer data and their derivation from `NullG` are
fields. -/
structure ShellData (R : ℝ) (G : PolarCapScatChart3D.Form3D) where
  /-- The manifold `M ⊆ E3` (the closed shell in the application; `M` need not be closed: no
  proof uses it, and `ShellData.ds_eq_zero_off` needs only the class's pointwise vanishing). -/
  Mset : Set E3
  /-- The radius of a closed ball containing `M`, strictly inside the ball `‖z‖ < R` on which
  fields of the class are admissible (REVIEW_BDRY_RULING 1: with `R₀ = R` constants are in it). -/
  R₀ : ℝ
  R₀_nonneg : 0 ≤ R₀
  R₀_lt : R₀ < R
  Mset_sub : Mset ⊆ Metric.closedBall 0 R₀

/-- **The layer data** of the shell: `ChordNull` (the a.e. chord data on `M`), at every level
(skeleton change 1, RULING_EXIT_FRAME addendum 3; it was an open field). -/
abbrev ShellData.nullF {R : ℝ} {G : PolarCapScatChart3D.Form3D} (D : ShellData R G)
    (g : E3 → Sym6) (_σ : ℝ) : Prop :=
  ChordNull R G D.Mset g

/-- **T3 / A10 (was an open field):** `I_g f = 0` on every chord, `f` measurable, `L²` on `M` and
`0` off `M`, gives the layer data on every layer. -/
theorem ShellData.layer_of_geod {R : ℝ} {G : PolarCapScatChart3D.Form3D} (D : ShellData R G)
    {f : E3 → Sym6} (hreg : ShellReg D.Mset f) (hsupp : ∀ z, z ∉ D.Mset → f z = 0)
    (hf : ShellGlobalChart3D.NullG R G f) (σ : ℝ) : D.nullF f σ :=
  chordNull_of_nullG hreg hsupp hf

/-- The shell's boundary class: `shellBdry M`. -/
abbrev ShellData.bdry {R : ℝ} {G : PolarCapScatChart3D.Form3D} (D : ShellData R G) :
    (E3 → EField) → Prop :=
  shellBdry D.Mset (Metric.ball 0 R)

/-- **The layer data with SUV's support condition** (REVIEW_1725_BDRY F1, plan owner 21:29Z):
`g` is null at level `σ` and vanishes a.e. off `M`. Without the support condition a tensor
`dsE G w₀` with `w₀` supported in the band `R₀ < ‖z‖ < R` is null and has no class potential. -/
def ShellData.nullS {R : ℝ} {G : PolarCapScatChart3D.Form3D} (D : ShellData R G) (g : E3 → Sym6)
    (σ : ℝ) : Prop :=
  D.nullF g σ ∧ ∀ᵐ z ∂volume, z ∉ D.Mset → g z = 0

/-- The shell's `d^s`. -/
abbrev ShellData.ds {R : ℝ} {G : PolarCapScatChart3D.Form3D} (_ : ShellData R G) :
    (E3 → EField) → E3 → Sym6 :=
  dsE G

/-- A class field has `d^s = 0` a.e. off `M`: `d^s` is pointwise in the field and its gradient,
and the class makes both vanish a.e. off `M`. -/
theorem ShellData.ds_eq_zero_off {R : ℝ} {G : PolarCapScatChart3D.Form3D} (D : ShellData R G)
    {w : E3 → EField} (hw : D.bdry w) : ∀ᵐ z ∂volume, z ∉ D.Mset → D.ds w z = 0 := by
  filter_upwards [hw.1] with z hz hzM
  have h0 : dsE G w z = dsE G (fun _ => 0) z := dsE_congr_pt G (hz hzM)
  change dsE G w z = 0
  rw [h0]
  simp [dsE, edsE, ScatTensorDefs3D.toSym6]
  rfl

/-- **Control for REVIEW_1725_BDRY F1: the support hypothesis is necessary.** The end theorem's
conclusion forces `f = 0` a.e. off `M` on the closed shell, so a null tensor `dsE G w₀` with
`w₀` supported in the band `R₀ < ‖z‖ < R` is excluded only by `hsupp`; without `hsupp` the
statement would be false for it. -/
theorem ShellData.supp_of_potential {R : ℝ} {G : PolarCapScatChart3D.Form3D} (D : ShellData R G)
    {f : E3 → Sym6} {w : E3 → EField} {A : Set E3} (hw : D.bdry w)
    (hf : ∀ᵐ z ∂volume, z ∈ A → f z = D.ds w z) : ∀ᵐ z ∂volume, z ∈ A \ D.Mset → f z = 0 := by
  filter_upwards [hf, D.ds_eq_zero_off hw] with z h1 h2 hz
  rw [h1 hz.1, h2 hz.2]

/-- The top layer of the shell is empty. -/
theorem omega_shellXt_top {R : ℝ} (hR : 0 ≤ R) : Omega (shellXt R) R = ∅ := by
  ext z
  simp only [Omega, shellXt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  split_ifs with h
  · exact fun h' => (lt_irrefl _ (h'.trans h))
  · exact fun h' => (not_lt.2 hR) h'

variable {P ι B : Type*} [TopologicalSpace B]

/-- **5d's conclusion on one cap** (copied from `LocalInjectivity3D.LocalInjectivity`): `h` is
`d^s(e^{F/x} v₂)` on the cap `M`, with `v₂ ∈ Dom` and `v₂ = 0` a.e. on the collar. -/
def CapPot {K : LocalInjectivity3D.ChartClass} (c : LocalInjectivity3D.ChartAt K) (F : ℝ)
    (h : E3 → Sym6) : Prop :=
  ∃ (w : ℕ → E3 → ScatTensorDefs3D.Vec3C) (v₂ : E3 → ScatTensorDefs3D.Vec3C) (p : E3 → Sym6),
    (∀ n, c.ch.IsTestField (w n)) ∧
    AEStronglyMeasurable v₂ volume ∧ AEStronglyMeasurable p volume ∧
    Filter.Tendsto (fun n => eLpNorm (w n - v₂) 2 (c.ch.measureF K.r)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - p) 2 (c.ch.measureF K.r)) Filter.atTop
      (nhds 0) ∧
    (∀ᵐ z ∂(c.ch.measureF K.r).restrict c.ch.region, p z = LocalInjectivity3D.conjDown c.ch F h z) ∧
    (∀ᵐ z ∂volume.restrict c.collar, v₂ z = 0)

/-- **The cap wrapper, split into its named pieces** (REVIEW_1725 T2; JOIN_AUDIT 23:55Z). -/
structure CapSplit {R : ℝ} {G : PolarCapScatChart3D.Form3D} (D : ShellData R G)
    (Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass)
    (Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)) (Col : ℝ → Set E3) (marg : P → ι → ℝ)
    (q : ℝ × B → P) (S : Set (ℝ × B)) where
  /-- The caps of the level `σ` at height `η` (finitely many, Lebesgue number): owner "Wire
  tensor rigidity end theorem". -/
  caps : ∀ m, ℝ → ℝ → Set (LocalInjectivity3D.ChartAt (Kof m))
  /-- The layer depth served by the caps at height `η`: owner "Wire tensor rigidity end
  theorem". -/
  depth : (ι → ℝ) → ℝ → ℝ
  depth_pos : ∀ m η, 0 < η → 0 < depth m η
  /-- E1 / ClassBridge: a cap of a level in the margin class `m` is a chart of `Kof m` at height
  `η`: owner "Prove uniform layer step". -/
  classBridge : ∀ m : ι → ℝ, (∀ i, 0 < m i) → ∀ η σ,
    (∀ p, (σ, p) ∈ S → q (σ, p) ∈ UniformLayerStep3D.ChartClass marg m) →
    ∀ c ∈ caps m η σ, c.η = η
  /-- A9: a global tensor read in a cap's frame and cut to `M ∩ Ω₂`: owner "Prove closed
  range". -/
  toCap : ∀ m, LocalInjectivity3D.ChartAt (Kof m) → (E3 → Sym6) → E3 → Sym6
  toCap_supp : ∀ m c g z, z ∉ c.M ∩ c.ch.region → toCap m c g z = 0
  /-- The cap height below which the launch-pinned families are true (the bend-floor height
  `etaChClass`, `η_Y` and the family heights): owner "Build geodesic families for tensor rigidity
  charts" (REVIEW_REMAINING_INPUTS R3). -/
  ηfam : (ι → ℝ) → ℝ
  ηfam_pos : ∀ m, 0 < ηfam m
  /-- The launch-pinned family of each cap. `fam` is total (a `CurveFamily` always exists: the
  constant curves), but it is asked to be TRUE only on charts of height `c.η ≤ ηfam m`
  (REMAINING_INPUTS F1, REVIEW_REMAINING_INPUTS R3: TrueFam on every chart of every class at every
  height up to `η̄` may be false, which would make `CapSplit` uninhabited). -/
  fam : ∀ m (c : LocalInjectivity3D.ChartAt (Kof m)), ScatTensorDefs3D.CurveFamily c.ch
  fam_true : ∀ m c, c.η ≤ ηfam m → LocalInjectivity3D.TrueFam (Kof m) (fam m c)
  /-- A10: the layer data give 5d's N-form data on every cap: owner "Wire tensor rigidity end
  theorem" (derivation lemma), with A2's concrete `N`. It receives the layer step's support
  condition `g = 0` a.e. on `Ω_σ` (RULING_EXIT_FRAME addendum 2). Order `∃ F₁, ∀ F ≥ F₁, ∃ ηN`
  (REVIEW_REMAINING_INPUTS R2, 5d's order): the height may depend on the weight, since the last
  step (`B_F = 0 ⇒ N = 0`, `kernelCoVAE`) holds only for `F ≥ F₀′` and `η ≤ η₁(F)`; `0 < F` (the
  weight `e^{-2F/x}` puts `capRead g` into `L²(μ_r)`, VACUITY_AUDIT F2). -/
  nForm : ∀ m, ∃ F₁, ∀ F, F₁ ≤ F → 0 < F → ∃ ηN > 0, ∀ η σ (g : E3 → Sym6), η ≤ ηN →
    (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0) →
    D.nullF g (σ - depth m η) → ∀ c ∈ caps m η σ,
    AEStronglyMeasurable (toCap m c g) volume ∧
    ∃ hmem : MemLp (LocalInjectivity3D.conjDown c.ch F (toCap m c g)) 2
        (c.ch.measureF (Kof m).r), Nt m c F (fam m c) (hmem.toLp _) = 0
  /-- The part of the layer a cap serves. -/
  piece : ∀ m, LocalInjectivity3D.ChartAt (Kof m) → Set E3
  /-- A9 back: 5d's conclusion on a cap is a global potential on its piece, vanishing on the part
  of the piece above the level, `Ω_σ ∩ piece` (where `g = 0`): owner "Prove closed range".
  The anchor is `Ω_σ`, not `Col σ` (REVIEW_REMAINING_INPUTS R1: the pieces lie in `M` and
  `Col σ = Ω_σ \ closure M` outside it, so `Col σ ∩ piece = ∅` and the old anchor fixed nothing);
  the piece must reach a fixed amount above `σ`. -/
  fromCap : ∀ m η σ (g : E3 → Sym6), (∀ᵐ z ∂volume, z ∉ D.Mset → g z = 0) →
    (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0) →
    ∀ c ∈ caps m η σ, ∀ F, CapPot c F (toCap m c g) →
    ∃ u, D.bdry u ∧ (∀ᵐ z ∂volume, z ∈ piece m c → g z = D.ds u z) ∧
      ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ ∩ piece m c → u z = 0
  /-- The cap height below which the caps exist and cover (Korn's height, the class's `η̄`, the
  cone and depth choices of the cap cover): owner "Assemble cap cover for tensor rigidity"
  (CAP_GLUE_SCOPE: above every admitted height no chart exists, `caps = ∅`, and `glue` would ask an
  arbitrary `g` to be a potential). -/
  ηcap : (ι → ℝ) → ℝ
  ηcap_pos : ∀ m, 0 < ηcap m
  /-- The gluing (Lebesgue number, `GlueCapsWeak3D`, UC on the connected overlaps from their open
  parts above `σ`): owner "Wire tensor rigidity end theorem". It receives `g = 0` on `Ω_σ` (R1):
  then `v₂ := 0` on `Ω_σ`, which gives `v₂ = 0` on `Col σ ⊆ Ω_σ`. It is asked only at heights
  `η ≤ ηcap m` and at levels at or above a level of `S` (CAP_GLUE_SCOPE). -/
  glue : ∀ m : ι → ℝ, (∀ i, 0 < m i) → ∀ η, 0 < η → η ≤ ηcap m → ∀ σ, (∃ x ∈ S, x.1 ≤ σ) →
    (∀ p, (σ, p) ∈ S → q (σ, p) ∈ UniformLayerStep3D.ChartClass marg m) → ∀ g : E3 → Sym6,
    (∀ᵐ z ∂volume, z ∉ D.Mset → g z = 0) →
    (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ → g z = 0) →
    (∀ c ∈ caps m η σ, ∃ u, D.bdry u ∧ (∀ᵐ z ∂volume, z ∈ piece m c → g z = D.ds u z) ∧
      ∀ᵐ z ∂volume, z ∈ Omega (shellXt R) σ ∩ piece m c → u z = 0) →
    ∃ v₂, D.bdry v₂ ∧
      (∀ᵐ z ∂volume, z ∈ Omega (shellXt R) (σ - depth m η) → g z = D.ds v₂ z) ∧
      ∀ᵐ z ∂volume, z ∈ Col σ → v₂ z = 0

omit [TopologicalSpace B] in
/-- **The cap wrapper from its pieces.** The weight is fixed first, `F = max (max F₀ F₁) 1`
(5d's `F₀` and nForm's `F₁`), then the heights: `η ≤ min η₀(F) (min ηN(F) (min ηfam ηcap))`. -/
theorem capWrapper_of_split {R : ℝ} {G : PolarCapScatChart3D.Form3D} {D : ShellData R G}
    {Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass}
    {Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)} {Col : ℝ → Set E3} {marg : P → ι → ℝ}
    {q : ℝ × B → P} {S : Set (ℝ × B)} (Sp : CapSplit D Kof Nt Col marg q S) :
    CapWrapper Kof Nt volume (shellXt R) D.ds D.bdry D.nullS Col marg q S := by
  intro m hm hLI
  obtain ⟨F₀, hF⟩ := hLI
  obtain ⟨F₁, hF₁⟩ := Sp.nForm m
  set F := max (max F₀ F₁) 1 with hFdef
  have hF0 : F₀ ≤ F := (le_max_left _ _).trans (le_max_left _ _)
  have hF1 : F₁ ≤ F := (le_max_right _ _).trans (le_max_left _ _)
  have hFpos : 0 < F := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨η₀, hη₀, h5⟩ := hF F hF0
  obtain ⟨ηN, hηN, hN'⟩ := hF₁ F hF1 hFpos
  refine ⟨min η₀ (min ηN (min (Sp.ηfam m) (Sp.ηcap m))),
    lt_min hη₀ (lt_min hηN (lt_min (Sp.ηfam_pos m) (Sp.ηcap_pos m))),
    fun η h1 h2 => ⟨Sp.depth m η, Sp.depth_pos m η h1, fun σ hlo hσ g hΩ hn => ?_⟩⟩
  have hηN' : η ≤ ηN := h2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηf : η ≤ Sp.ηfam m :=
    h2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηc : η ≤ Sp.ηcap m :=
    h2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine Sp.glue m hm η h1 hηc σ hlo hσ g hn.2 hΩ fun c hc => ?_
  have hcη' : c.η = η := Sp.classBridge m hm η σ hσ c hc
  have hcη : c.η ≤ η₀ := hcη' ▸ h2.trans (min_le_left _ _)
  obtain ⟨hmeas, hmem, hN⟩ := hN' η σ g hηN' hΩ hn.1 c hc
  exact Sp.fromCap m η σ g hn.2 hΩ c hc F
    (h5 c hcη (Sp.fam m c) (Sp.fam_true m c (hcη' ▸ hηf)) (Sp.toCap m c g) hmeas
      (Sp.toCap_supp m c g) hmem hN)

/-- The two boundary spheres of the shell are null, so a.e. on the open shell is a.e. on the
closed shell `M = {r₀ ≤ ‖z‖ ≤ R}`. -/
theorem ae_closedShell_of_ae_shell {r₀ R : ℝ} {p : E3 → Prop}
    (h : ∀ᵐ z ∂volume, z ∈ {z : E3 | r₀ < ‖z‖ ∧ ‖z‖ < R} → p z) :
    ∀ᵐ z ∂volume, z ∈ {z : E3 | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R} → p z := by
  have h0 : ∀ᵐ z ∂(volume : Measure E3), z ∉ Metric.sphere (0 : E3) r₀ ∪ Metric.sphere 0 R := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    exact measure_union_null (Measure.addHaar_sphere _ _ _) (Measure.addHaar_sphere _ _ _)
  filter_upwards [h, h0] with z hz hs hzM
  apply hz
  simp only [mem_union, Metric.mem_sphere, dist_zero_right, not_or] at hs
  exact ⟨lt_of_le_of_ne hzM.1 (Ne.symm hs.1), lt_of_le_of_ne hzM.2 hs.2⟩

variable [Finite ι]

/-- **The end theorem on the true space (skeleton).** On the shell `M = {r₀ ≤ ‖z‖ ≤ R}` of `E3`
with Lebesgue measure: if `f = 0` off `M_set` (SUV: `f` lives on `M`; REVIEW_1725_BDRY F1;
pointwise, since `NullG` integrates `f` along curves, which are null sets)
and `I_g f = 0` on every affine `G`-geodesic (`NullG R G f`, #1728), then
`f = d^s w` a.e. on `M` with `w` in the boundary class. `d^s` is `dsE G`, the rest of the global
objects are `ShellData`, the cap wrapper is `CapSplit`'s pieces, the rest is
`TensorRigidityInputs`. -/
theorem global_tensor_rigidity_true {r₀ R : ℝ} {G : PolarCapScatChart3D.Form3D} (hr₀ : 0 ≤ r₀)
    (D : ShellData R G)
    {Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass}
    {Bx : ∀ m, LocalInjectivity3D.BoxSystem (Kof m)}
    {Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)} {f : E3 → Sym6} {Col : ℝ → Set E3}
    {marg : P → ι → ℝ} {q : ℝ × B → P} {S : Set (ℝ × B)} {adm : (E3 → EField) → Prop}
    (Sp : CapSplit D Kof Nt Col marg q S)
    (I : TensorRigidityInputs Kof Bx Nt volume (shellXt R) D.ds D.bdry f D.nullS Col r₀ R marg
      q S adm)
    (hreg : ShellReg D.Mset f) (hf : ShellGlobalChart3D.NullG R G f)
    (hsupp : ∀ z, z ∉ D.Mset → f z = 0) :
    ∃ w, D.bdry w ∧ ∀ᵐ z ∂volume, z ∈ {z : E3 | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R} → f z = D.ds w z := by
  obtain ⟨w, hw, hae⟩ :=
    global_tensor_rigidity I (capWrapper_of_split Sp) fun σ hσ =>
      ⟨D.layer_of_geod hreg hsupp hf σ, Filter.Eventually.of_forall hsupp⟩
  rw [omega_shell hr₀] at hae
  exact ⟨w, hw, ae_closedShell_of_ae_shell hae⟩

end Shell

end MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
