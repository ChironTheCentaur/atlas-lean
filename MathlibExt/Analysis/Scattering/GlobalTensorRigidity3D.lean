/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UniformLayerStep3D
public import MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-!
# Global tensor rigidity: the end-theorem skeleton (tensor rigidity step 9)

This file wires the end theorem of the curved `3D` symmetric 2-tensor rigidity line from ONE
structure, `TensorRigidityInputs`, whose fields are the inputs that are still open. Each field is
taken verbatim from the module of the rung that builds it:

* the named hypotheses of rung 5d (`LocalInjectivity3D`): `HZero`, `StarSolBound`,
  `NormalUpperBound`, `ClosedRangePot`, `NormalKernelCoV`, for the class `Kof m` attached to every
  positive margin vector `m`, with ONE box system `Bx m` and ONE normal operator family `Nt m`;
* rung 5d's theorem itself (`localInjectivity`): those hypotheses give `LocalInjectivity (Kof m)`;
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
(J. Amer. Math. Soc. 29 (2016); Ann. of Math. 2018; arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D

open Set MathlibExt.Analysis.Scattering.TensorLayerStripping3D

section Inputs

variable {X V W P ι : Type*} [AddCommGroup V] [AddCommGroup W]

/-- **The open inputs of the end theorem.** `Kof m` is the 5d chart class attached to the margin
vector `m` of rung 6a; `Bx m` and `Nt m` are the box-norm system and the normal operator family
that every 5d hypothesis of that class speaks of. `xt`, `ds`, `bdry`, `f`, `null`, `Col`, `marg`,
`q` are rung 6a/6b's data on the layer range `[τ₀, τ₁]`. Every field is open (owner in
`STATUS_END.md`). -/
structure TensorRigidityInputs (Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass)
    (Bx : ∀ m, LocalInjectivity3D.BoxSystem (Kof m))
    (Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m))
    (xt : X → ℝ) (ds : (X → V) → X → W) (bdry : (X → V) → Prop) (f : X → W)
    (null : ℝ → Prop) (Col : ℝ → Set X) (τ₀ τ₁ : ℝ) (marg : P → ι → ℝ) (q : ℝ → P) : Prop where
  /-- Hodge rung (H-zero): owner "Prove frozen Hodge split". -/
  hZero : ∀ m : ι → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.HZero (Kof m) (Bx m)
  /-- `(★sol′)` for the true `N`: owner "Assemble solenoidal bound" (4f-D, #1713). -/
  starSol : ∀ m : ι → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.StarSolBound (Kof m) (Bx m) (Nt m)
  /-- 4f-U operator instantiation: owner "Assemble solenoidal bound". -/
  normalUpper : ∀ m : ι → ℝ, (∀ i, 0 < m i) →
    LocalInjectivity3D.NormalUpperBound (Kof m) (Bx m) (Nt m)
  /-- 3d (#1712), with `δ₀ ≤ 1/(136R)`: owner "Prove local injectivity" (instantiation). -/
  closedRange : ∀ m : ι → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.ClosedRangePot (Kof m)
  /-- B1, N's kernel by main's change of variables: owner "Prove kernel L2 to H1 bounds" (A2). -/
  kernelCoV : ∀ m : ι → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.NormalKernelCoV (Kof m) (Nt m)
  /-- Rung 5d's theorem: owner "Prove local injectivity" (#1716). -/
  localInjectivity : ∀ m : ι → ℝ, (∀ i, 0 < m i) →
    LocalInjectivity3D.HZero (Kof m) (Bx m) →
    LocalInjectivity3D.StarSolBound (Kof m) (Bx m) (Nt m) →
    LocalInjectivity3D.NormalUpperBound (Kof m) (Bx m) (Nt m) →
    LocalInjectivity3D.ClosedRangePot (Kof m) →
    LocalInjectivity3D.NormalKernelCoV (Kof m) (Nt m) →
    LocalInjectivity3D.LocalInjectivity (Kof m)
  /-- Rung 6a part 1 (τ-family, caps, `GlueCaps`, cutoff, a.e.): owner "Prove uniform layer
  step". From local injectivity on one cap of the class to rung 6a's `LocalInj` on every `Ω_τ`
  whose chart lies in the margin class `m`, with one layer depth for each cap depth. -/
  capsToLayer : ∀ m : ι → ℝ, (∀ i, 0 < m i) → LocalInjectivity3D.LocalInjectivity (Kof m) →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ c : ℝ, 0 < c ∧
      ∀ τ, q τ ∈ UniformLayerStep3D.ChartClass marg m →
        UniformLayerStep3D.LocalInj xt ds bdry f null Col τ c
  /-- The chart margins of `Ω_τ` are continuous on `[τ₀, τ₁]`: owner "Prove uniform layer step"
  (TauChartFamily3D). -/
  tauCont : ∀ i, ContinuousOn (fun τ => marg (q τ) i) (Icc τ₀ τ₁)
  /-- The chart margins of `Ω_τ` are positive on `[τ₀, τ₁]` (strict convexity of the level
  sets): owner "Prove uniform layer step". -/
  tauPos : ∀ τ ∈ Icc τ₀ τ₁, ∀ i, 0 < marg (q τ) i
  /-- Unique continuation on each `Ω_τ` from the collar (UCOnTau): owner "Prove uniform layer
  step". -/
  ucOnTau : ∀ τ, τ₀ < τ → τ ≤ τ₁ → UniformLayerStep3D.UCOn xt ds Col τ

end Inputs

section EndTheorem

variable {X V W P ι : Type*} [AddCommGroup V] [AddCommGroup W] [Finite ι]

omit [AddCommGroup W] [Finite ι] in
/-- The empty top layer: when `Ω_{τ₁} = ∅`, `0` is a potential there. -/
theorem isPot_zero_of_empty {xt : X → ℝ} {ds : (X → V) → X → W} {bdry : (X → V) → Prop}
    {f : X → W} {τ₁ : ℝ} (htop : Omega xt τ₁ = ∅) (h0 : bdry 0) :
    IsPot xt ds bdry f τ₁ 0 :=
  ⟨fun p hp => by rw [htop] at hp; exact absurd hp (notMem_empty p), h0⟩

/-- **The end theorem (skeleton).** From the open inputs: if `d^s` is additive, the boundary
condition is closed under addition and holds for `0`, the top layer `Ω_{τ₁}` is empty, and the
transform vanishes on every layer below `τ₁`, then `f = d^s w` on `Ω_{τ₀}` with `w` meeting the
boundary condition. -/
theorem global_tensor_rigidity {Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass}
    {Bx : ∀ m, LocalInjectivity3D.BoxSystem (Kof m)}
    {Nt : ∀ m, LocalInjectivity3D.NormalOps (Kof m)}
    {xt : X → ℝ} {ds : (X → V) → X → W} {bdry : (X → V) → Prop} {f : X → W}
    {null : ℝ → Prop} {Col : ℝ → Set X} {τ₀ τ₁ : ℝ} {marg : P → ι → ℝ} {q : ℝ → P}
    (I : TensorRigidityInputs Kof Bx Nt xt ds bdry f null Col τ₀ τ₁ marg q)
    (hds : ∀ u w, ds (u + w) = ds u + ds w) (hbdry : ∀ u w, bdry u → bdry w → bdry (u + w))
    (h0 : bdry 0) (htop : Omega xt τ₁ = ∅) (hnull : ∀ σ, σ ≤ τ₁ → null σ) :
    ∃ w, bdry w ∧ ∀ p ∈ Omega xt τ₀, f p = ds w p := by
  -- rung 6a: one margin class for the whole compact layer range
  obtain ⟨m, hm, hK⟩ := UniformLayerStep3D.exists_uniform_class isCompact_Icc I.tauCont I.tauPos
  -- rung 5d on that class, from its five named hypotheses
  have hLI := I.localInjectivity m hm (I.hZero m hm) (I.starSol m hm) (I.normalUpper m hm)
    (I.closedRange m hm) (I.kernelCoV m hm)
  -- rung 6a part 1: from one cap to the layer, one depth `c` for the cap depth `η₀ / 2`
  obtain ⟨η₀, hη₀, hη⟩ := I.capsToLayer m hm hLI
  obtain ⟨c, hc, hstep⟩ := hη (η₀ / 2) (by linarith) (by linarith)
  have hLS : LocalStep xt ds bdry f null c τ₀ τ₁ :=
    UniformLayerStep3D.localStep_of_localInj hds hbdry hc
      (fun τ h0 h1 => hstep τ (hK τ ⟨h0.le, h1⟩)) I.ucOnTau
  -- rung 6b: strip from the empty top layer down to `τ₀`
  obtain ⟨v, hv, -⟩ := layer_stripping hLS (fun σ _ h => hnull σ h) (isPot_zero_of_empty htop h0)
  exact ⟨v, hv.2, hv.1⟩

end EndTheorem

end MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
