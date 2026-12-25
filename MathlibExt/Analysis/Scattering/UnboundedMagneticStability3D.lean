/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Stability for the 3D magnetic Calderón problem with unbounded real `A`: statement + Step 0

Rung MS0 of the line "stability for unbounded magnetic potentials" (Theorem A of the paper step
`haberman-mag-stab-3d/PAPER_STEP.md`, §2 and §3 Step 0). The class is Haberman's unbounded class
(arXiv:1512.01580, IMRN 2018), with `A` **real** (slightly smaller than Haberman's, who allows
complex `A`), and a modulus `t > 0` on `q`. Wording: the result is **possibly new**; nothing here
proves it.

This file

* **fixes the statement** `UnboundedMagStabThmA : Prop` (Theorem A, log rate, `1/3 < s < 1`);
  it is not proved here;
* **proves Step 0** (`norm_stepZero_le`): the integral identity with data error,
  `|∫_B [iH·(u₁∇u₂ − u₂∇u₁) + (A₁² − A₂²)u₁u₂] + ⟨q₁ − q₂, u₁u₂⟩| ≤ δ ‖u₁‖_{H¹(B)} ‖u₂‖_{H¹(B)}`
  for `u₁` solving `L_{A₁,q₁} u₁ = 0` and `u₂` solving `L_{−A₂,q₂} u₂ = 0` in `B = ball 0 1`.
  Step 0 uses only `A ∈ L³`, `q` given by `L³` densities and `u ∈ L⁶ ∩ H¹`: no `L^∞` bound, no
  smallness.

## Formulation (every choice, and why it is faithful)

* `B = ball 0 1 ⊂ ℝ³`, `L_{A,q} = −(∇ + iA)² + q`, `A : ℝ³ → ℝ³` real.
* **Sobolev–Slobodeckij norms.** `W^{s,p} = B^s_{p,p}` (Haberman's convention). For `0 < s < 1`
  and `p = 3` the Slobodeckij norm
  `slobNorm s f = ‖f‖_{L³} + (∬ |f(x) − f(y)|³/|x − y|^{3+3s})^{1/3}` is equivalent
  to the `B^s_{3,3}` norm (constants depending on `s` only). In the theorem `ε₀`
  is existential and depends on `s`, and every constant depends on `(s, t, M)`, so the theorem with
  Slobodeckij norms is equivalent to the theorem with Besov norms.
* **The electric potential `q ∈ W^{-1+t,3}`** is given by densities `g₀` and `gⱼ ∈ W^{t,3}`
  (`j = 0, 1, 2`), `q = g₀ + ∑ⱼ ∂ⱼ gⱼ` (`qDist`). Every `q ∈ B^{-1+t}_{3,3}`
  supported in `closedBall 0 (1/2)`
  has such a representation with `gᵢ` supported in `closedBall 0 (3/4)` and
  `∑ ‖gᵢ‖_{W^{t,3}} ≤ C ‖q‖_{B^{-1+t}_{3,3}}` (lift + Riesz transforms, then a cut-off), and
  conversely. Again `M` is universally quantified and constants depend on `M`, so this is
  equivalent. The support condition `supp q ⊂ closedBall 0 (1/2)` is stated on the distribution.
* **Weak solutions in the Lax–Milgram sense** (`IsMagSolB`): `u ∈ H¹(B) ∩ L⁶(B)` with
  `Q_{A,q}(u, w) = 0` for every `w ∈ H¹₀(B)`, where `H¹₀(B)` (`IsH10B`) is the class of `H¹(ℝ³)`
  functions (with `L⁶`) vanishing a.e. off `B`, and
  `Q_{A,q}(u, w) = ∫_B ∑ⱼ (∂ⱼu + iAⱼu)(∂ⱼw − iAⱼw) + ⟨q, uw⟩` (`magForm`).
  The `L⁶` requirement is automatic (Sobolev, `H¹ ⊂ L⁶` in 3D); it is written so that no integral
  in the form is a junk value. Testing on `H¹₀(B)` is equivalent to testing on `C_c^∞(B)` by density
  of `C_c^∞(B)` in `H¹₀(B)` and continuity of the form on `H¹ ∩ L⁶` (not proved here;
  `isH10B_of_isTestIn` gives the direction "tests are in `H¹₀`").
* **(H0)** `0` is not a Dirichlet eigenvalue: a solution in `H¹₀(B)` is `0`.
* **Data error** (`MagDataErrLe P₁ P₂ δ`), in the weak pairing form of #1394's
  `HasWeakDtNDistLe` (no DN map on `H^{1/2}` is defined): for every solution `u₁` for `P₁` there is
  a solution `v₂` for `P₂` with the same trace (`u₁ − v₂ ∈ H¹₀(B)`), and for every `w ∈ H¹(B)`
  `|Q₁(u₁, w) − Q₂(v₂, w)| ≤ δ ‖u₁‖_{H¹(B)} ‖w‖_{H¹(B)}`. This is
  `⟨(Λ₁ − Λ₂)(u₁|∂B), w|∂B⟩`, so `‖Λ₁ − Λ₂‖_{H^{1/2} → H^{-1/2}} ≤ δ / C_tr²` implies it (`C_tr` the
  trace constant of `B`; `v₂` exists by (H0) for `P₂` and the Fredholm alternative).
* **Conclusion norms**, by Mathlib's Fourier transform `𝓕` (kernel `e^{−2πi⟨x,k⟩}`):
  `‖curl H‖²_{Ḣ^{-1}} = ∫ |k × Ĥ(k)|² / |k|² dk` (`curlHm1Sq`; equals `‖H_sol‖²_{L²}`), and
  `‖q‖²_{H^{-1}} = ∫ |q̂(k)|² / (1 + 4π²|k|²) dk` with `q̂ = ĝ₀ + ∑ⱼ 2πi kⱼ ĝⱼ` (`qHm1Sq`). Both are
  in `ℝ≥0∞`, so a non-integrable integrand cannot make a bound hold by a junk value.
* **Rate.** `0 < δ ≤ δ₀ < 1`, so `log (1/δ) > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal FourierTransform

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## Definitions -/

/-- The domain `B = ball 0 1`, as a restricted measure. -/
abbrev μB : Measure R3 := volume.restrict (ball (0 : R3) 1)

instance isFiniteMeasure_μB : IsFiniteMeasure μB :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

/-- A magnetic–electric potential: `A` **real**, `q = g₀ + ∑ⱼ ∂ⱼ gⱼ` by densities. -/
structure MagPot where
  /-- The real magnetic potential `A : ℝ³ → ℝ³`. -/
  A : Fin 3 → R3 → ℝ
  /-- The density `g₀` of `q`. -/
  g0 : R3 → ℂ
  /-- The densities `gⱼ` of `q` (`q = g₀ + ∑ⱼ ∂ⱼ gⱼ`). -/
  g : Fin 3 → R3 → ℂ

/-- `(A, q) ↦ (−A, q)`: the transposed operator `L_{A,q}ᵀ = L_{−A,q}`. -/
def MagPot.negA (P : MagPot) : MagPot := ⟨fun j x => -P.A j x, P.g0, P.g⟩

/-- `q` as a distribution: `⟨q, φ⟩ = ∫ g₀ φ − ∑ⱼ ∫ gⱼ ∂ⱼφ`. -/
def qDist (P : MagPot) (φ : R3 → ℂ) : ℂ :=
  (∫ x, P.g0 x * φ x) - ∑ j, ∫ x, P.g j x * pd j φ x

/-- Sobolev–Slobodeckij norm of `W^{s,3}(ℝ³)` (`= B^s_{3,3}` up to constants for `0 < s < 1`). -/
def slobNorm (s : ℝ) (f : R3 → ℂ) : ℝ≥0∞ :=
  eLpNorm f 3 volume +
    (∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ)

/-- `u ∈ H¹(B)`, with weak gradient `G`, and `u ∈ L⁶(B)` (automatic by Sobolev). -/
def IsH1B (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop :=
  HasWeakGradIn 1 u G ∧ MemLp u 6 μB

/-- `w ∈ H¹₀(B)`: `w ∈ H¹(ℝ³) ∩ L⁶(ℝ³)` with weak gradient `G`, and `w = 0` a.e. off `B`. -/
def IsH10B (w : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop :=
  MemLp w 2 volume ∧ MemLp w 6 volume ∧ (∀ j, MemLp (G j) 2 volume) ∧
    (∀ φ, IsTest φ → ∀ j, ∫ x, w x * pd j φ x = -∫ x, G j x * φ x) ∧
    ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → w x = 0

/-- The integrand of the bilinear form `Q_{A,q}(u, w)`:
`∑ⱼ (∂ⱼu + iAⱼu)(∂ⱼw − iAⱼw) + g₀ u w − ∑ⱼ gⱼ (∂ⱼu w + u ∂ⱼw)`. -/
def magIntegrand (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Gw : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, (G j x + Complex.I * (P.A j x : ℂ) * u x) * (Gw j x - Complex.I * (P.A j x : ℂ) * w x)) +
    P.g0 x * u x * w x - ∑ j, P.g j x * (G j x * w x + u x * Gw j x)

/-- The bilinear form `Q_{A,q}(u, w) = ∫_B magIntegrand`. -/
def magForm (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Gw : Fin 3 → R3 → ℂ) : ℂ :=
  ∫ x, magIntegrand P u G w Gw x ∂μB

/-- Weak `H¹(B)` solutions of `L_{A,q} u = 0` (Lax–Milgram sense: tested on `H¹₀(B)`). -/
def IsMagSolB (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop :=
  IsH1B u G ∧ ∀ w Gw, IsH10B w Gw → magForm P u G w Gw = 0

/-- `‖u‖_{H¹(B)}`. -/
def h1NormB (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : ℝ :=
  Real.sqrt ((eLpNorm u 2 μB).toReal ^ 2 + ∑ j, (eLpNorm (G j) 2 μB).toReal ^ 2)

/-- `u₁` and `v₂` have the same trace on `∂B`: `u₁ − v₂ ∈ H¹₀(B)` (with gradients). -/
def SameTraceB (u₁ : R3 → ℂ) (G₁ : Fin 3 → R3 → ℂ) (v₂ : R3 → ℂ) (G₂ : Fin 3 → R3 → ℂ) : Prop :=
  ∃ w Gw, IsH10B w Gw ∧ (∀ᵐ x ∂μB, w x = u₁ x - v₂ x) ∧ ∀ j, ∀ᵐ x ∂μB, Gw j x = G₁ j x - G₂ j x

/-- **Data error `δ`** in the weak pairing form: `|⟨(Λ₁ − Λ₂) f, h⟩| ≤ δ ‖u₁‖_{H¹(B)} ‖w‖_{H¹(B)}`
for `f = u₁|∂B`, `h = w|∂B`, with `⟨Λ₁ f, h⟩ = Q₁(u₁, w)` and `⟨Λ₂ f, h⟩ = Q₂(v₂, w)`.
The operator-norm bound `‖Λ₁ − Λ₂‖ ≤ δ / C_tr²` (`C_tr` the trace constant of `H¹(B)`) implies
this form; the converse is false in general (its factor is the solution-operator norm, which is not
uniform over the class), so this weak form is the WEAKER hypothesis and the theorem the stronger. -/
def MagDataErrLe (P₁ P₂ : MagPot) (δ : ℝ) : Prop :=
  ∀ u₁ G₁, IsMagSolB P₁ u₁ G₁ → ∃ v₂ G₂, IsMagSolB P₂ v₂ G₂ ∧ SameTraceB u₁ G₁ v₂ G₂ ∧
    ∀ w Gw, IsH1B w Gw →
      ‖magForm P₁ u₁ G₁ w Gw - magForm P₂ v₂ G₂ w Gw‖ ≤ δ * h1NormB u₁ G₁ * h1NormB w Gw

/-- **Haberman's class, real `A`, modulus `t` on `q`** (`𝒜(ε₀, s, t, M)` of PAPER_STEP §2). -/
def HabMagClass (ε₀ s t M : ℝ) (P : MagPot) : Prop :=
  (∀ j, MemLp (P.A j) 3 volume) ∧
  (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (1 / 2) → P.A j x = 0) ∧
  ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
  MemLp P.g0 3 volume ∧ (∀ j, MemLp (P.g j) 3 volume) ∧
  (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g0 x = 0) ∧
  (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → P.g j x = 0) ∧
  slobNorm t P.g0 + ∑ j, slobNorm t (P.g j) ≤ ENNReal.ofReal M ∧
  (∀ φ, IsTest φ → Disjoint (tsupport φ) (closedBall (0 : R3) (1 / 2)) → qDist P φ = 0) ∧
  ∀ u Gu, IsH10B u Gu → IsMagSolB P u Gu → u =ᵐ[volume] 0

/-- `‖curl H‖²_{Ḣ^{-1}(ℝ³)} = ∫ |k × Ĥ(k)|² / |k|² dk` (`= ‖H_sol‖²_{L²}`), `H` real. -/
def curlHm1Sq (H : Fin 3 → R3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ k, (‖(k 1 : ℂ) * 𝓕 (fun x => (H 2 x : ℂ)) k - (k 2 : ℂ) * 𝓕 (fun x => (H 1 x : ℂ)) k‖ₑ ^ 2 +
      ‖(k 2 : ℂ) * 𝓕 (fun x => (H 0 x : ℂ)) k - (k 0 : ℂ) * 𝓕 (fun x => (H 2 x : ℂ)) k‖ₑ ^ 2 +
      ‖(k 0 : ℂ) * 𝓕 (fun x => (H 1 x : ℂ)) k - (k 1 : ℂ) * 𝓕 (fun x => (H 0 x : ℂ)) k‖ₑ ^ 2) /
    ‖k‖ₑ ^ 2

/-- `‖q‖²_{H^{-1}(ℝ³)} = ∫ |q̂(k)|² / (1 + 4π²|k|²) dk`, `q̂ = ĝ₀ + ∑ⱼ 2πi kⱼ ĝⱼ`.
It depends on `q` only, not on the representation `(g₀, g)`: `q̂` is the Fourier transform of the
distribution `q = g₀ + ∑ⱼ ∂ⱼgⱼ`. -/
def qHm1Sq (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ k, ‖𝓕 g0 k + ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * 𝓕 (g j) k‖ₑ ^ 2 /
    ENNReal.ofReal (1 + 4 * Real.pi ^ 2 * ‖k‖ ^ 2)

/-- **Theorem A (PAPER_STEP §2), statement only.** For `1/3 < s < 1` there is `ε₀ = ε₀(s) > 0`,
and for each `t ∈ (0,1)`, `M ≥ 1` there are `C, δ₀, θ₁, θ₂ > 0` (depending only on `s, t, M`)
such that for `(A_j, q_j)` in the class, real `A_j`, and data error `δ ∈ (0, δ₀]`:
`‖curl(A₁ − A₂)‖_{Ḣ^{-1}} ≤ C (log 1/δ)^{-θ₁}` and `‖q₁ − q₂‖_{H^{-1}} ≤ C (log 1/δ)^{-θ₂}`. -/
def UnboundedMagStabThmA : Prop :=
  ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ t M : ℝ, 0 < t → t < 1 → 1 ≤ M → ∃ C δ₀ θ₁ θ₂ : ℝ,
    0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
    ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → MagDataErrLe P₁ P₂ δ →
      curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₁)) ∧
        qHm1Sq (fun x => P₁.g0 x - P₂.g0 x) (fun j x => P₁.g j x - P₂.g j x) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₂))

/-! ## Sanity: the hypotheses are satisfiable -/

theorem isH10B_zero : IsH10B 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun _ => MemLp.zero, fun _ _ _ => by simp,
    Filter.Eventually.of_forall fun _ _ => rfl⟩

/-- Every test function supported in `B` is in `H¹₀(B)` (with its classical gradient). -/
theorem isH10B_of_isTestIn {φ : R3 → ℂ} (hφ : IsTestIn 1 φ) :
    IsH10B φ (fun j => pd j φ) := by
  obtain ⟨hs, hc, hsub⟩ := hφ
  have hcont : Continuous φ := hs.continuous
  have hpdc : ∀ j, Continuous (pd j φ) := fun j =>
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hpds : ∀ j, HasCompactSupport (pd j φ) := fun j =>
    hc.fderiv_apply (𝕜 := ℝ) _
  refine ⟨hcont.memLp_of_hasCompactSupport hc, hcont.memLp_of_hasCompactSupport hc,
    fun j => (hpdc j).memLp_of_hasCompactSupport (hpds j), fun ψ hψ j => ?_,
    Filter.Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => hx (hsub h))⟩
  -- integration by parts for two smooth compactly supported functions
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hs.differentiable (by simp)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := φ) (g := ψ) (v := EuclideanSpace.single j (1 : ℝ))
    (((hpdc j).mul hψ.1.continuous).integrable_of_hasCompactSupport (hpds j).mul_right)
    ((hcont.mul ((hψ.1.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.mul_right)
    ((hcont.mul hψ.1.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hφd x) (fun x _ => hψd x)
  simpa [pd] using this

theorem h1NormB_nonneg (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : 0 ≤ h1NormB u G := Real.sqrt_nonneg _

theorem IsH10B.isH1B {w : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (h : IsH10B w G) : IsH1B w G :=
  ⟨⟨h.1.restrict _, fun j => (h.2.2.1 j).restrict _, fun φ hφ j =>
    h.2.2.2.1 φ ⟨hφ.1, hφ.2.1⟩ j⟩, h.2.1.restrict _⟩

/-- The data relation holds with `δ = 0` for equal potentials. -/
theorem magDataErrLe_refl (P : MagPot) : MagDataErrLe P P 0 := by
  intro u G hu
  refine ⟨u, G, hu, ⟨0, 0, isH10B_zero, ?_, fun j => ?_⟩, fun w Gw _ => by simp⟩
  · exact Filter.Eventually.of_forall fun x => by simp
  · exact Filter.Eventually.of_forall fun x => by simp

/-- Data errors can be enlarged. -/
theorem MagDataErrLe.mono {P₁ P₂ : MagPot} {δ δ' : ℝ} (h : MagDataErrLe P₁ P₂ δ) (hδ : δ ≤ δ') :
    MagDataErrLe P₁ P₂ δ' := by
  intro u G hu
  obtain ⟨v, Gv, hv, htr, hb⟩ := h u G hu
  refine ⟨v, Gv, hv, htr, fun w Gw hw => (hb w Gw hw).trans ?_⟩
  have h1 := h1NormB_nonneg u G
  have h2 := h1NormB_nonneg w Gw
  gcongr

/-! ## Algebra of the integrand -/

/-- `Q_{A,q}(v, u) = Q_{−A,q}(u, v)` pointwise. -/
theorem magIntegrand_swap (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (v : R3 → ℂ)
    (Gv : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand P v Gv u G x = magIntegrand P.negA u G v Gv x := by
  simp only [magIntegrand, MagPot.negA, Complex.ofReal_neg, Fin.sum_univ_three]
  ring

/-- The integrand is linear in its first argument. -/
theorem magIntegrand_sub_left (P : MagPot) (u v : R3 → ℂ) (G Gv : Fin 3 → R3 → ℂ)
    (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand P (fun y => u y - v y) (fun j y => G j y - Gv j y) w Gw x =
      magIntegrand P u G w Gw x - magIntegrand P v Gv w Gw x := by
  simp only [magIntegrand, Fin.sum_univ_three]
  ring

/-- **The Step 0 integrand** (PAPER_STEP §3 Step 0), `H = A₁ − A₂`:
`∑ⱼ iHⱼ(u₁∂ⱼu₂ − u₂∂ⱼu₁) + ∑ⱼ (A₁ⱼ² − A₂ⱼ²)u₁u₂ + (q₁ − q₂)u₁u₂`, the last term in density form
`(g₀₁ − g₀₂) u₁u₂ − ∑ⱼ (g₁ⱼ − g₂ⱼ)(∂ⱼu₁ u₂ + u₁ ∂ⱼu₂)`. -/
def stepZeroIntegrand (P₁ P₂ : MagPot) (u₁ : R3 → ℂ) (G₁ : Fin 3 → R3 → ℂ) (u₂ : R3 → ℂ)
    (G₂ : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, Complex.I * ((P₁.A j x : ℂ) - P₂.A j x) * (u₁ x * G₂ j x - u₂ x * G₁ j x)) +
    (∑ j, ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) * u₁ x * u₂ x) +
    (P₁.g0 x - P₂.g0 x) * u₁ x * u₂ x -
    ∑ j, (P₁.g j x - P₂.g j x) * (G₁ j x * u₂ x + u₁ x * G₂ j x)

theorem magIntegrand_sub_pot (P₁ P₂ : MagPot) (u₁ : R3 → ℂ) (G₁ : Fin 3 → R3 → ℂ) (u₂ : R3 → ℂ)
    (G₂ : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand P₁ u₁ G₁ u₂ G₂ x - magIntegrand P₂ u₁ G₁ u₂ G₂ x =
      stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x := by
  simp only [magIntegrand, stepZeroIntegrand, Fin.sum_univ_three]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## Integrability (Hölder: `L³ · L⁶ ⊂ L²`, `L² · L² ⊂ L¹`) -/

instance holder362 : ENNReal.HolderTriple 3 6 2 := ⟨by
  have h3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h6 : (6 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 6) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h3, h6, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

section Integrable

variable {μ : Measure R3} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem integrable_mul_two {a b : R3 → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => a x * b x) μ := by
  have : MemLp (a * b) 1 μ := ha.mul hb
  exact memLp_one_iff_integrable.mp this

omit [IsFiniteMeasure μ] in
theorem memLp_mul_three_six {a b : R3 → ℂ} (ha : MemLp a 3 μ) (hb : MemLp b 6 μ) :
    MemLp (fun x => a x * b x) 2 μ := ha.mul hb

theorem memLp_two_of_six {b : R3 → ℂ} (hb : MemLp b 6 μ) : MemLp b 2 μ :=
  hb.mono_exponent (by norm_num)

/-- The integrand of `Q_{A,q}` is integrable on a finite measure for `A, g ∈ L³`, `u, w ∈ L⁶`,
`∇u, ∇w ∈ L²`. -/
theorem integrable_magIntegrand (P : MagPot) (hA : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 μ)
    (hg0 : MemLp P.g0 3 μ) (hg : ∀ j, MemLp (P.g j) 3 μ) {u w : R3 → ℂ}
    {G Gw : Fin 3 → R3 → ℂ} (hu : MemLp u 6 μ) (hw : MemLp w 6 μ) (hG : ∀ j, MemLp (G j) 2 μ)
    (hGw : ∀ j, MemLp (Gw j) 2 μ) : Integrable (magIntegrand P u G w Gw) μ := by
  have hAu : ∀ j, MemLp (fun x => Complex.I * (P.A j x : ℂ) * u x) 2 μ := fun j => by
    simpa [mul_assoc] using (memLp_mul_three_six (hA j) hu).const_mul Complex.I
  have hAw : ∀ j, MemLp (fun x => Complex.I * (P.A j x : ℂ) * w x) 2 μ := fun j => by
    simpa [mul_assoc] using (memLp_mul_three_six (hA j) hw).const_mul Complex.I
  have hterm : ∀ j, Integrable (fun x => (G j x + Complex.I * (P.A j x : ℂ) * u x) *
      (Gw j x - Complex.I * (P.A j x : ℂ) * w x)) μ := fun j =>
    integrable_mul_two ((hG j).add (hAu j)) ((hGw j).sub (hAw j))
  have h0 : Integrable (fun x => P.g0 x * u x * w x) μ :=
    integrable_mul_two (memLp_mul_three_six hg0 hu) (memLp_two_of_six hw)
  have hq : ∀ j, Integrable (fun x => P.g j x * (G j x * w x + u x * Gw j x)) μ := fun j => by
    have e : (fun x => P.g j x * (G j x * w x + u x * Gw j x)) =
        fun x => G j x * (P.g j x * w x) + (P.g j x * u x) * Gw j x := by
      ext x; ring
    rw [e]
    exact (integrable_mul_two (hG j) (memLp_mul_three_six (hg j) hw)).add
      (integrable_mul_two (memLp_mul_three_six (hg j) hu) (hGw j))
  unfold magIntegrand
  exact ((integrable_finsetSum _ fun j _ => hterm j).add h0).sub
    (integrable_finsetSum _ fun j _ => hq j)

end Integrable

/-! ## Step 0: the integral identity with data error -/

/-- **Step 0 (PAPER_STEP §3), with data error.** Let `A₁, A₂` (real), `g₀ᵢ, gᵢⱼ` be in `L³(B)`
(no `L^∞` bound, no smallness), and let the data error of `(P₁, P₂)` be `≤ δ`. For every weak
solution `u₁` of `L_{A₁,q₁} u₁ = 0` and every weak solution `u₂` of `L_{−A₂,q₂} u₂ = 0` in `B`:
`‖∫_B [iH·(u₁∇u₂ − u₂∇u₁) + (A₁² − A₂²)u₁u₂ + (q₁ − q₂)u₁u₂]‖ ≤ δ ‖u₁‖_{H¹(B)} ‖u₂‖_{H¹(B)}`. -/
theorem norm_stepZero_le {P₁ P₂ : MagPot} {δ : ℝ}
    (hA₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    (hδ : MagDataErrLe P₁ P₂ δ) {u₁ u₂ : R3 → ℂ} {G₁ G₂ : Fin 3 → R3 → ℂ}
    (hu₁ : IsMagSolB P₁ u₁ G₁) (hu₂ : IsMagSolB P₂.negA u₂ G₂) :
    ‖∫ x, stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x ∂μB‖ ≤ δ * h1NormB u₁ G₁ * h1NormB u₂ G₂ := by
  obtain ⟨v₂, Gv, hv₂, ⟨w, Gw, hw, hwu, hGw⟩, hb⟩ := hδ u₁ G₁ hu₁
  have hb' := hb u₂ G₂ hu₂.1
  -- integrability of every form involved
  have hu₁6 := hu₁.1.2
  have hu₂6 := hu₂.1.2
  have hv6 := hv₂.1.2
  have hG₁ := hu₁.1.1.2.1
  have hG₂ := hu₂.1.1.2.1
  have hGv := hv₂.1.1.2.1
  have I₁ : Integrable (magIntegrand P₁ u₁ G₁ u₂ G₂) μB :=
    integrable_magIntegrand P₁ hA₁ hg0₁ hg₁ hu₁6 hu₂6 hG₁ hG₂
  have I₂ : Integrable (magIntegrand P₂ u₁ G₁ u₂ G₂) μB :=
    integrable_magIntegrand P₂ hA₂ hg0₂ hg₂ hu₁6 hu₂6 hG₁ hG₂
  have I₃ : Integrable (magIntegrand P₂ v₂ Gv u₂ G₂) μB :=
    integrable_magIntegrand P₂ hA₂ hg0₂ hg₂ hv6 hu₂6 hGv hG₂
  -- `Q₂(u₁ − v₂, u₂) = Q₂(w, u₂) = Q_{−A₂,q₂}(u₂, w) = 0`
  have hzero : magForm P₂ u₁ G₁ u₂ G₂ - magForm P₂ v₂ Gv u₂ G₂ = 0 := by
    unfold magForm
    rw [← integral_sub I₂ I₃]
    have hcongr : (fun x => magIntegrand P₂ u₁ G₁ u₂ G₂ x - magIntegrand P₂ v₂ Gv u₂ G₂ x) =ᵐ[μB]
        fun x => magIntegrand P₂.negA u₂ G₂ w Gw x := by
      have hG' : ∀ᵐ x ∂μB, ∀ j, Gw j x = G₁ j x - Gv j x := ae_all_iff.mpr hGw
      filter_upwards [hwu, hG'] with x hx hGx
      rw [← magIntegrand_sub_left, magIntegrand_swap P₂ u₂ G₂]
      simp only [magIntegrand, hx, hGx]
    rw [integral_congr_ae hcongr]
    exact hu₂.2 w Gw hw
  have hdiff : ∫ x, stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x ∂μB =
      magForm P₁ u₁ G₁ u₂ G₂ - magForm P₂ v₂ Gv u₂ G₂ := by
    have : ∫ x, stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x ∂μB =
        magForm P₁ u₁ G₁ u₂ G₂ - magForm P₂ u₁ G₁ u₂ G₂ := by
      unfold magForm
      rw [← integral_sub I₁ I₂]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        (magIntegrand_sub_pot P₁ P₂ u₁ G₁ u₂ G₂ x).symm)
    rw [this]
    linear_combination -hzero
  rw [hdiff]
  exact hb'

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
