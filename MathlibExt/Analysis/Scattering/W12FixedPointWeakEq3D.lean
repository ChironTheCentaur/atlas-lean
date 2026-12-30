/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RealiseSol3D

/-!
# The fixed-point equation as a weak equation on `ℝ³` (RC1 rung 1c, part 3b-i)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7. Part 1 and 2 turned the
partial-inverse equation `𝒯 z = 𝒞 g` into the abstract identity (`opT_eq_opSrc_iff`)

  `-⟪v, σ ψ⟫ + R(v, ψ) = S(v, g)` for all `v ∈ Ẋ^{1/2}_ζ`, `ψ = 𝒜 z`.

This file evaluates it at the tests `v = ι(conj χ)` (`χ` smooth, compactly supported, complex;
`ι = habEmbedDot`), where every term becomes an explicit integral over `ℝ³` of the realised
function `Φ ψ` (an `H¹_loc` function, `HabRealise6`) and of the plane-wave superposition
`φ_g = planeFun (circleFreq τ F e₃) circleMeasure g`:

* `neg_inner_phase_test` (**the flat part**): `-⟪ι(conj χ), σψ⟫ = flatInt χ (Φψ) (∇Φψ)`, with
  `flatInt χ u du = ∑ₘ ∫ (∂ₘχ - ζₘχ)(∂ₘu + ζₘu)`. This is `∫ ∇(e^{x·ζ}u)·∇(e^{-x·ζ}χ)`, the
  conjugated Laplacian; the proof is Haberman's identity S (`habS_identity`), one integration by
  parts (`HabRealise6`, clause 5) and `ζ·ζ = 0`.
* `formR_test`, `formRSrc_test` (**the perturbation part**): `R(ι(conj χ), ψ)` and
  `S(ι(conj χ), g)` are `rInt χ (Φψ) (∇Φψ)` and `rInt χ φ_g ∇φ_g`, with
  `rInt χ u du = ∑ₘ ∫ η̄(∂ₘχ - ζₘχ) r η(∂ₘu + ζₘu) - ∑ₘ ∫ (η̄χ Gₘ η∂ₘu + η̄∂ₘχ Gₘ η u)
  + ∫ η̄χ V η u` (`η` the realisation cut-off).
* `weakEq_of_opT_eq_opSrc` (**the weak equation**): if `𝒯 z = 𝒞 g` then for every test `χ`,
  `flatInt χ (Φψ) + rInt χ (Φψ) = rInt χ φ_g`.
* `flatInt_planeFun_eq_zero` (**free plane waves**): if every frequency `k(θ)` has `p_ζ(k) = 0`
  then `flatInt χ φ_g = 0` (Fubini, one integration by parts per plane wave, and
  `∑ₘ (i kₘ + ζₘ)² = p_ζ(k)`); `habSym_circleFreq`: the circle frequencies `τ(b(θ) + e₂)` do,
  for a unit `e₃ ⊥ e₁, e₂`.
* `weakEq_free_of_opT_eq_opSrc`: so the full conjugated form takes the same value on `Φ(𝒜 z)`
  and on `φ_g`.

Conventions as in parts 1-3: Haberman's frame (`ζ = habZeta τ F`, plane wave `e^{x·ζ}`), the
realisation `Φ, DΦ` of `HabRealise6` with directions `unitE m`, the test slot conjugate-linear.

## Status

PARTIAL (RC1 rung 1c, part 3b-i/ii). Not yet done (see `HANDOFF.md` of RC1): linearity
(the form of `φ_g - Φ(𝒜 z)` is zero), the conjugation back to the physical equation
`∫ γ ∇(χ w)·∇e = 0` for box tests, the real and imaginary parts as `H1Box3` solutions
(`IsConjSol`), and the pairing hypothesis `hpair` of `W12CompressionAlgebra.compression_eq`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D

open MeasureTheory Real Filter SchwartzMap LineDeriv
open scoped ENNReal InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the explicit integrals -/

section Ints

/-- The conjugated flat form `∑ₘ ∫ (∂ₘχ - ζₘχ)(∂ₘu + ζₘu)` (`= ∫ ∇(e^{x·ζ}u)·∇(e^{-x·ζ}χ)`). -/
def flatInt (ζ : Fin 3 → ℂ) (χ u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) : ℂ :=
  ∑ m, ∫ x, (fderiv ℝ χ x (unitE m) - ζ m * χ x) * (du m x + ζ m * u x)

/-- The perturbation form (2.5) at the test `χ`, with realisation cut-off `η`:
`∑ₘ ∫ η̄(∂ₘχ - ζₘχ) r η(∂ₘu + ζₘu) - ∑ₘ ∫ (η̄χ Gₘ η∂ₘu + η̄∂ₘχ Gₘ η u) + ∫ η̄χ V η u`. -/
def rInt (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (η χ u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) : ℂ :=
  (∑ m, ∫ x, conj (η x) * (fderiv ℝ χ x (unitE m) - ζ m * χ x) *
      (r x * (η x * (du m x + ζ m * u x))))
    - (∑ m, ((∫ x, conj (η x) * χ x * (G m x * (η x * du m x))) +
      ∫ x, conj (η x) * fderiv ℝ χ x (unitE m) * (G m x * (η x * u x))))
    + ∫ x, conj (η x) * χ x * (V x * (η x * u x))

end Ints

/-! ## Section 2: the realisation maps on a Schwartz test -/

section Test

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- `L(ι u) = η u` a.e. for a cut-off realisation map `L ψ = η Φψ`. -/
theorem realise_embed_ae (hR : HabRealise6 τ F Φ DΦ) {η : R3 → ℂ}
    {L : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, (L ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (u : 𝓢(R3, ℂ)) : (L (habEmbedDot τ F u) : R3 → ℂ) =ᵐ[volume] fun x => η x * u x := by
  filter_upwards [hL (habEmbedDot τ F u), hR.1 u] with x h1 h2
  rw [h1, h2]

/-- `L(ι u) = η ∂ᵥu` a.e. for a cut-off derivative map `L ψ = η DΦᵥψ`. -/
theorem realiseD_embed_ae (hR : HabRealise6 τ F Φ DΦ) {η : R3 → ℂ} {v : R3}
    {L : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, (L ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ v ψ x)
    (u : 𝓢(R3, ℂ)) :
    (L (habEmbedDot τ F u) : R3 → ℂ) =ᵐ[volume] fun x => η x * fderiv ℝ u x v := by
  filter_upwards [hL (habEmbedDot τ F u), hR.2.1 v u] with x h1 h2
  rw [h1, h2, lineDerivOp_apply_eq_fderiv]

/-- The derivative of the test `conj χ`. -/
theorem fderiv_conjTest {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (x v : R3) :
    fderiv ℝ (conjTest hχ hχc) x v = conj (fderiv ℝ χ x v) := by
  have e : (conjTest hχ hχc : R3 → ℂ) = fun y => star (χ y) := funext fun y => rfl
  rw [e]
  exact congrArg (fun L : R3 →L[ℝ] ℂ => L v) (Complex.conjCLE.comp_fderiv (f := χ) (x := x))

end Test

/-! ## Section 3: the flat part -/

section Flat

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **The flat part.** `-⟪ι(conj χ), σψ⟫ = ∑ₘ ∫ (∂ₘχ - ζₘχ)(∂ₘΦψ + ζₘΦψ)`: the `d(D)` part of
the conjugated operator is the conjugated Laplacian `∫ ∇(e^{x·ζ}Φψ)·∇(e^{-x·ζ}χ)`. -/
theorem neg_inner_phase_test (hR : HabRealise6 τ F Φ DΦ) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (ψ : HabXDotSp τ F) :
    -⟪habEmbedDot τ F (conjTest hχ hχc), habPhaseDot τ F ψ⟫_ℂ =
      flatInt (habZeta τ F) χ (Φ ψ) (fun m => DΦ (unitE m) ψ) := by
  have hS := habS_identity hR hχ hχc ψ
  rw [inner_conj_symm] at hS
  rw [hS, flatInt]
  have hdχ := fun m : Fin 3 => continuous_fderiv_apply hχ (unitE m)
  have hdχc := fun m : Fin 3 => hasCompactSupport_fderiv_apply hχc (unitE m)
  -- integrability of the four pieces
  have iA : ∀ m : Fin 3, Integrable fun x => fderiv ℝ χ x (unitE m) * DΦ (unitE m) ψ x :=
    fun m => intD hR ψ (unitE m) (hdχ m) (hdχc m)
  have iB : ∀ m : Fin 3, Integrable fun x => χ x * DΦ (unitE m) ψ x :=
    fun m => intD hR ψ (unitE m) hχ.continuous hχc
  have iC : ∀ m : Fin 3, Integrable fun x => fderiv ℝ χ x (unitE m) * Φ ψ x :=
    fun m => intF hR ψ (hdχ m) (hdχc m)
  have iD : Integrable fun x => χ x * Φ ψ x := intF hR ψ hχ.continuous hχc
  -- the integration by parts, clause 5
  have hibp : ∀ m : Fin 3, ∫ x, fderiv ℝ χ x (unitE m) * Φ ψ x =
      -∫ x, χ x * DΦ (unitE m) ψ x := by
    intro m
    have h := hR.2.2.2.2.1 ψ (unitE m) χ hχ hχc
    calc ∫ x, fderiv ℝ χ x (unitE m) * Φ ψ x = ∫ x, Φ ψ x * fderiv ℝ χ x (unitE m) :=
          integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      _ = -∫ x, DΦ (unitE m) ψ x * χ x := h
      _ = -∫ x, χ x * DΦ (unitE m) ψ x := by
          rw [integral_congr_ae (Eventually.of_forall fun x => mul_comm (DΦ (unitE m) ψ x) (χ x))]
  have hm : ∀ m : Fin 3,
      ∫ x, (fderiv ℝ χ x (unitE m) - habZeta τ F m * χ x) * (DΦ (unitE m) ψ x + habZeta τ F m * Φ ψ x) =
        (∫ x, fderiv ℝ χ x (unitE m) * DΦ (unitE m) ψ x)
          - 2 * habZeta τ F m * (∫ x, χ x * DΦ (unitE m) ψ x)
          - habZeta τ F m ^ 2 * ∫ x, χ x * Φ ψ x := by
    intro m
    have e : (fun x => (fderiv ℝ χ x (unitE m) - habZeta τ F m * χ x) * (DΦ (unitE m) ψ x + habZeta τ F m * Φ ψ x)) =
        fun x => (fderiv ℝ χ x (unitE m) * DΦ (unitE m) ψ x
          + habZeta τ F m * (fderiv ℝ χ x (unitE m) * Φ ψ x))
          - (habZeta τ F m * (χ x * DΦ (unitE m) ψ x) + habZeta τ F m ^ 2 * (χ x * Φ ψ x)) := by
      funext x; ring
    have j1 : Integrable fun x => fderiv ℝ χ x (unitE m) * DΦ (unitE m) ψ x
        + habZeta τ F m * (fderiv ℝ χ x (unitE m) * Φ ψ x) := (iA m).add ((iC m).const_mul _)
    have j2 : Integrable fun x => habZeta τ F m * (χ x * DΦ (unitE m) ψ x)
        + habZeta τ F m ^ 2 * (χ x * Φ ψ x) := ((iB m).const_mul _).add (iD.const_mul _)
    rw [e, integral_sub j1 j2, integral_add (iA m) ((iC m).const_mul _),
      integral_add ((iB m).const_mul _) (iD.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hibp m]
    ring
  have hsum : ∑ m : Fin 3, habZeta τ F m ^ 2 * ∫ x, χ x * Φ ψ x = 0 := by
    rw [← Finset.sum_mul, sum_habZeta_sq, zero_mul]
  have hr : ∀ m : Fin 3, ∫ x, (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x =
      2 * habZeta τ F m * (∫ x, χ x * DΦ (unitE m) ψ x) - ∫ x, fderiv ℝ χ x (unitE m) * DΦ (unitE m) ψ x := by
    intro m
    have e : (fun x => (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x) =
        fun x => 2 * habZeta τ F m * (χ x * DΦ (unitE m) ψ x) - fderiv ℝ χ x (unitE m) * DΦ (unitE m) ψ x := by
      funext x; ring
    rw [e, integral_sub, integral_const_mul]
    · exact (iB m).const_mul _
    · exact iA m
  simp_rw [hm, hr]
  simp only [Finset.sum_sub_distrib]
  rw [hsum]
  ring

end Flat

/-! ## Section 4: the perturbation forms at a test -/

section Pert

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- `(L₁ + c • L₂) y = f₁ + c f₂` a.e. -/
theorem add_smul_ae {L₁ L₂ : Y →L[ℂ] L2} {y : Y} {f₁ f₂ : R3 → ℂ} (c : ℂ)
    (h₁ : (L₁ y : R3 → ℂ) =ᵐ[volume] f₁) (h₂ : (L₂ y : R3 → ℂ) =ᵐ[volume] f₂) :
    ((L₁ + c • L₂) y : R3 → ℂ) =ᵐ[volume] fun x => f₁ x + c * f₂ x := by
  rw [add_apply, smul_apply]
  filter_upwards [Lp.coeFn_add (L₁ y) (c • L₂ y), Lp.coeFn_smul c (L₂ y), h₁, h₂]
    with x e1 e2 e3 e4
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul]

omit [CompleteSpace Y] in
/-- `(L₁ - c • L₂) y = f₁ - c f₂` a.e. -/
theorem sub_smul_ae {L₁ L₂ : Y →L[ℂ] L2} {y : Y} {f₁ f₂ : R3 → ℂ} (c : ℂ)
    (h₁ : (L₁ y : R3 → ℂ) =ᵐ[volume] f₁) (h₂ : (L₂ y : R3 → ℂ) =ᵐ[volume] f₂) :
    ((L₁ - c • L₂) y : R3 → ℂ) =ᵐ[volume] fun x => f₁ x - c * f₂ x := by
  rw [sub_apply, smul_apply]
  filter_upwards [Lp.coeFn_sub (L₁ y) (c • L₂ y), Lp.coeFn_smul c (L₂ y), h₁, h₂]
    with x e1 e2 e3 e4
  rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul]

/-- The conjugated test slot: `conj(η (conj ∂χ - conj ζ conj χ)) = η̄ (∂χ - ζχ)`. -/
theorem conj_test_slot (η a b c : ℂ) :
    conj (η * (conj a - conj c * conj b)) = conj η * (a - c * b) := by
  simp [map_mul, map_sub]

omit [CompleteSpace Y] in
/-- **`S(ι(conj χ), g)` explicitly**, for any input maps `Mφ = η u`, `Md m = η ∂ₘu`. -/
theorem formRSrc_test (hR : HabRealise6 τ F Φ DΦ) (ζ : Fin 3 → ℂ)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {η : R3 → ℂ} {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    {Mφ : Y →L[ℂ] L2} {Md : Fin 3 → Y →L[ℂ] L2} {g : Y} {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hMφ : (Mφ g : R3 → ℂ) =ᵐ[volume] fun x => η x * u x)
    (hMd : ∀ m, (Md m g : R3 → ℂ) =ᵐ[volume] fun x => η x * du m x)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    formRSrc ζ r V G Lφ Ld Mφ Md (habEmbedDot τ F (conjTest hχ hχc)) g =
      rInt ζ r V G η χ u du := by
  set v := habEmbedDot τ F (conjTest hχ hχc)
  have hφv : (Lφ v : R3 → ℂ) =ᵐ[volume] fun x => η x * conj (χ x) :=
    realise_embed_ae hR hLφ _
  have hdv : ∀ m, (Ld m v : R3 → ℂ) =ᵐ[volume] fun x => η x * conj (fderiv ℝ χ x (unitE m)) := by
    intro m
    filter_upwards [realiseD_embed_ae hR (hLd m) (conjTest hχ hχc)] with x hx
    rw [hx, fderiv_conjTest]
  unfold formRSrc rInt
  simp only [add_apply, sub_apply,
    FunLike.coe_sum, Finset.sum_apply]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [coefForm₂_eq_integral_of_ae r _ _ (add_smul_ae (ζ m) (hMd m) hMφ)
      (sub_smul_ae (conj (ζ m)) (hdv m) hφv)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [show η x * conj (fderiv ℝ χ x (unitE m)) - conj (ζ m) * (η x * conj (χ x)) =
      η x * (conj (fderiv ℝ χ x (unitE m)) - conj (ζ m) * conj (χ x)) by ring,
      conj_test_slot]
    ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [coefForm₂_eq_integral_of_ae (G m) _ _ (hMd m) hφv,
      coefForm₂_eq_integral_of_ae (G m) _ _ hMφ (hdv m)]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [map_mul, Complex.conj_conj]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [map_mul, Complex.conj_conj]
  · rw [coefForm₂_eq_integral_of_ae V _ _ hMφ hφv]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_conj]

/-- **`R(ι(conj χ), ψ)` explicitly**: the form (2.5) at a test is `rInt χ (Φψ) (∇Φψ)`. -/
theorem formR_test (hR : HabRealise6 τ F Φ DΦ) (ζ : Fin 3 → ℂ)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {η : R3 → ℂ} {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (ψ : HabXDotSp τ F) :
    formR ζ r V G Lφ Ld (habEmbedDot τ F (conjTest hχ hχc)) ψ =
      rInt ζ r V G η χ (Φ ψ) (fun m => DΦ (unitE m) ψ) := by
  rw [← formRSrc_self]
  exact formRSrc_test hR ζ r V G hLφ hLd (hLφ ψ) (fun m => hLd m ψ) hχ hχc

end Pert

/-! ## Section 5: the fixed point solves the weak equation -/

section Weak

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **The partial-inverse equation is the weak conjugated equation on `ℝ³`.** If
`𝒯 z = 𝒞 g` (`opT` with the form (2.5), `opSrc` with the plane-wave input `η φ_g`, `η ∇φ_g`),
then `ψ = 𝒜 z` satisfies, for every smooth compactly supported test `χ`,

  `flatInt χ (Φψ) (∇Φψ) + rInt χ (Φψ) (∇Φψ) = rInt χ φ_g ∇φ_g`. -/
theorem weakEq_of_opT_eq_opSrc (hτ : τ ≠ 0) (hR : HabRealise6 τ F Φ DΦ)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    {e3 : R3} (he3 : ‖e3‖ = 1) (z : L2) (g : Weights)
    (hfix : opT hτ F (formR (habZeta τ F) r V G Lφ Ld) z =
      opSrc hτ F (formRSrc (habZeta τ F) r V G Lφ Ld (extOp hη hηc τ F e3)
        (fun m => extDOp hη hηc τ F he3 (unitE m))) g)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    flatInt (habZeta τ F) χ (Φ (opA hτ F z)) (fun m => DΦ (unitE m) (opA hτ F z)) +
        rInt (habZeta τ F) r V G η χ (Φ (opA hτ F z)) (fun m => DΦ (unitE m) (opA hτ F z)) =
      rInt (habZeta τ F) r V G η χ (planeFun (circleFreq τ F e3) circleMeasure g)
        (fun m x => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m)) := by
  have h := (opT_eq_opSrc_iff hτ F _ _ z g).1 hfix (habEmbedDot τ F (conjTest hχ hχc))
  rw [neg_inner_phase_test hR hχ hχc, formR_test hR _ r V G hLφ hLd hχ hχc,
    formRSrc_test hR _ r V G hLφ hLd (coeFn_extOp_eq hη hηc τ F e3 g)
      (fun m => coeFn_extDOp_eq hη hηc τ F he3 (unitE m) g) hχ hχc] at h
  exact h

end Weak

/-! ## Section 6: superpositions of plane waves on `p_ζ = 0` are free -/

section Free

variable {τ : ℝ} {F : HabFrame}

/-- The plane wave `e^{i⟪k, x⟫}`. -/
def pw (k : R3) (x : R3) : ℂ := Complex.exp (Complex.I * (inner ℝ k x : ℝ))

theorem norm_pw (k x : R3) : ‖pw k x‖ = 1 := by
  rw [pw, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem continuous_pw_uncurry {k : ℝ → R3} (hk : Continuous k) :
    Continuous fun p : R3 × ℝ => pw (k p.2) p.1 := by
  unfold pw
  fun_prop

theorem continuous_pw (k : R3) : Continuous (pw k) := by
  unfold pw
  fun_prop

theorem fderiv_pw (k x v : R3) :
    fderiv ℝ (pw k) x v = Complex.I * (inner ℝ k v : ℝ) * pw k x := by
  have h := hasFDerivAt_plane_single k 1 x
  simp only [mul_one] at h
  have e : pw k = fun y : R3 => Complex.exp (Complex.I * (inner ℝ k y : ℝ)) := rfl
  rw [e, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

/-- **One plane wave, integration by parts**: `∫ ∂ᵥχ e^{i⟪k,x⟫} = -i⟪k,v⟫ ∫ χ e^{i⟪k,x⟫}`. -/
theorem integral_fderiv_mul_pw {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (k v : R3) :
    ∫ x, fderiv ℝ χ x v * pw k x = -(Complex.I * (inner ℝ k v : ℝ)) * ∫ x, χ x * pw k x := by
  have i1 : Integrable fun x => fderiv ℝ χ x v * pw k x :=
    ((continuous_fderiv_apply hχ v).mul (continuous_pw k)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hχc v).mul_right
  have i2 : Integrable fun x => χ x * fderiv ℝ (pw k) x v := by
    simp only [fderiv_pw]
    exact (hχ.continuous.mul (continuous_const.mul (continuous_pw k))).integrable_of_hasCompactSupport
      hχc.mul_right
  have i3 : Integrable fun x => χ x * pw k x :=
    (hχ.continuous.mul (continuous_pw k)).integrable_of_hasCompactSupport hχc.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
    (fun x _ => hχ.differentiable (by simp) x)
    (fun x _ => (hasFDerivAt_plane_single k 1 x).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [pw]))
  simp only [fderiv_pw] at h
  have e : (∫ x, χ x * (Complex.I * (inner ℝ k v : ℝ) * pw k x)) =
      Complex.I * (inner ℝ k v : ℝ) * ∫ x, χ x * pw k x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e] at h
  linear_combination h

theorem inner_unitE (k : R3) (m : Fin 3) : inner ℝ k (unitE m) = k m := by
  rw [unitE, EuclideanSpace.inner_single_right]; simp

/-- `∑ₘ (i kₘ + ζₘ)² = p_ζ(k)`. -/
theorem sum_sq_eq_habSym (k : R3) :
    ∑ m, (Complex.I * (inner ℝ k (unitE m) : ℝ) + habZeta τ F m) ^ 2 = habSym τ F k := by
  have hz := sum_habZeta_sq τ F
  rw [habSym_eq_dot, norm_sq_eq_sum]
  simp only [inner_unitE]
  simp only [Fin.sum_univ_three] at hz ⊢
  push_cast
  linear_combination hz + (Complex.I_sq) * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2)

/-- **The circle frequencies lie on `p_ζ = 0`** when `e₃ ⊥ e₁, e₂` is a unit vector. -/
theorem habSym_circleFreq {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0)
    (h23 : inner ℝ F.e2 e3 = 0) (θ : ℝ) : habSym τ F (circleFreq τ F e3 θ) = 0 := by
  have h12 : inner ℝ F.e1 F.e2 = 0 := F.inner_e1_e2
  have h22 : inner ℝ F.e2 F.e2 = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e2]; norm_num
  have h33 : inner ℝ e3 e3 = 1 := by rw [real_inner_self_eq_norm_sq, he3]; norm_num
  have h32 : inner ℝ e3 F.e2 = 0 := by rw [real_inner_comm]; exact h23
  have h21 : inner ℝ F.e2 F.e1 = 0 := by rw [real_inner_comm]; exact h12
  have h31 : inner ℝ e3 F.e1 = 0 := by rw [real_inner_comm]; exact h13
  have hn : ‖circleFreq τ F e3 θ‖ ^ 2 = τ ^ 2 * (2 + 2 * Real.cos θ) := by
    rw [← real_inner_self_eq_norm_sq, circleFreq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h22, h33,
      h32, h23, RCLike.conj_to_real]
    have := Real.cos_sq_add_sin_sq θ
    nlinarith [this]
  have hr : -‖circleFreq τ F e3 θ‖ ^ 2 + 2 * τ * inner ℝ F.e2 (circleFreq τ F e3 θ) = 0 := by
    rw [hn, circleFreq]
    simp only [inner_add_right, inner_smul_right, h22, h23]
    ring
  have hi : 2 * τ * inner ℝ F.e1 (circleFreq τ F e3 θ) = 0 := by
    rw [circleFreq]
    simp only [inner_add_right, inner_smul_right, h12, h13]
    ring
  unfold habSym
  rw [hr, hi]
  simp

theorem norm_unitE (m : Fin 3) : ‖unitE m‖ = 1 := by
  simp [unitE]

/-- `∂ₘφ_g + ζₘφ_g = ∫ (i⟪k, eₘ⟫ + ζₘ) e^{i⟪k,x⟫} g`. -/
theorem planeFun_shift {k : ℝ → R3} (hk : Continuous k) {Kb : ℝ} (hKb : ∀ θ, ‖k θ‖ ≤ Kb)
    (g : Weights) (m : Fin 3) (x : R3) :
    fderiv ℝ (planeFun k circleMeasure g) x (unitE m) +
        habZeta τ F m * planeFun k circleMeasure g x =
      ∫ θ, (Complex.I * (inner ℝ (k θ) (unitE m) : ℝ) + habZeta τ F m) * pw (k θ) x * g θ
        ∂circleMeasure := by
  rw [fderiv_planeFun_apply hk.measurable hKb g x (unitE m), planeFun, ← integral_const_mul,
    ← integral_add]
  · exact integral_congr_ae (Eventually.of_forall fun θ => by simp only [pw]; ring)
  · have hi := (integrable_planeDerInt hk.measurable hKb g x).apply_continuousLinearMap (unitE m)
    refine hi.congr (Eventually.of_forall fun θ => ?_)
    simp only [planeDerInt, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  · exact (integrable_plane hk.measurable g x).const_mul _

/-- **Free plane waves.** If every frequency `k(θ)` lies on `p_ζ = 0`, the superposition
`φ_g = ∫ e^{i⟪k(θ),x⟫} g dσ` solves the conjugated flat equation: `flatInt χ φ_g ∇φ_g = 0`
for every smooth compactly supported test `χ` (Fubini, one integration by parts per plane wave,
`∑ₘ (i kₘ + ζₘ)² = p_ζ(k) = 0`). -/
theorem flatInt_planeFun_eq_zero {k : ℝ → R3} (hk : Continuous k) {Kb : ℝ}
    (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (hp : ∀ θ, habSym τ F (k θ) = 0) (g : Weights) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    flatInt (habZeta τ F) χ (planeFun k circleMeasure g)
      (fun m x => fderiv ℝ (planeFun k circleMeasure g) x (unitE m)) = 0 := by
  set ν := circleMeasure
  set c : Fin 3 → R3 → ℂ := fun m x => fderiv ℝ χ x (unitE m) - habZeta τ F m * χ x with hc
  set q : Fin 3 → ℝ → ℂ := fun m θ => Complex.I * (inner ℝ (k θ) (unitE m) : ℝ) + habZeta τ F m
    with hq
  have hcc : ∀ m, Continuous (c m) := fun m =>
    (continuous_fderiv_apply hχ (unitE m)).sub (continuous_const.mul hχ.continuous)
  have hcs : ∀ m, HasCompactSupport (c m) := fun m =>
    (hasCompactSupport_fderiv_apply hχc (unitE m)).sub hχc.mul_left
  have hci : ∀ m, Integrable (c m) := fun m => (hcc m).integrable_of_hasCompactSupport (hcs m)
  have hqc : ∀ m, Continuous (q m) := fun m => by
    simp only [hq]; fun_prop
  have hqb : ∀ m θ, ‖q m θ‖ ≤ Kb + ‖habZeta τ F m‖ := fun m θ => by
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [norm_unitE, mul_one]; exact hKb θ)
  -- the product integrand
  set Fm : Fin 3 → R3 → ℝ → ℂ := fun m x θ => c m x * (q m θ * pw (k θ) x * g θ) with hFm
  have hint : ∀ m, Integrable (Function.uncurry (Fm m)) ((volume : Measure R3).prod ν) := by
    intro m
    have h0 := (hci m).mul_prod (integrable_of_L2 g)
    have hb := h0.bdd_mul (f := fun p : R3 × ℝ => q m p.2 * pw (k p.2) p.1)
      (c := Kb + ‖habZeta τ F m‖)
      (((hqc m).comp continuous_snd).mul (continuous_pw_uncurry hk)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [norm_mul, norm_pw, mul_one]; exact hqb m p.2)
    refine hb.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hFm]
    ring
  have hx : ∀ m x, c m x * (fderiv ℝ (planeFun k ν g) x (unitE m) +
      habZeta τ F m * planeFun k ν g x) = ∫ θ, Fm m x θ ∂ν := by
    intro m x
    rw [planeFun_shift hk hKb g m x, ← integral_const_mul]
  have hθ : ∀ m θ, ∫ x, Fm m x θ = -(q m θ ^ 2 * g θ * ∫ x, χ x * pw (k θ) x) := by
    intro m θ
    have i1 : Integrable fun x => fderiv ℝ χ x (unitE m) * pw (k θ) x :=
      ((continuous_fderiv_apply hχ _).mul (continuous_pw _)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hχc _).mul_right
    have i2 : Integrable fun x => χ x * pw (k θ) x :=
      (hχ.continuous.mul (continuous_pw _)).integrable_of_hasCompactSupport hχc.mul_right
    have e : (fun x => Fm m x θ) = fun x => q m θ * g θ *
        (fderiv ℝ χ x (unitE m) * pw (k θ) x - habZeta τ F m * (χ x * pw (k θ) x)) := by
      funext x; simp only [hFm, hc]; ring
    rw [e, integral_const_mul, integral_sub i1 (i2.const_mul _), integral_const_mul,
      integral_fderiv_mul_pw hχ hχc]
    simp only [hq]
    ring
  unfold flatInt
  calc ∑ m, ∫ x, (fderiv ℝ χ x (unitE m) - habZeta τ F m * χ x) *
          (fderiv ℝ (planeFun k ν g) x (unitE m) + habZeta τ F m * planeFun k ν g x)
      = ∑ m, ∫ x, ∫ θ, Fm m x θ ∂ν := by
        refine Finset.sum_congr rfl fun m _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact hx m x
    _ = ∑ m, ∫ θ, (∫ x, Fm m x θ) ∂ν := by
        refine Finset.sum_congr rfl fun m _ => integral_integral_swap (hint m)
    _ = ∫ θ, (∑ m, ∫ x, Fm m x θ) ∂ν := by
        exact (integral_finsetSum _ fun m _ => (hint m).integral_prod_right).symm
    _ = ∫ θ, (0 : ℂ) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        simp only [hθ, Finset.sum_neg_distrib, ← Finset.sum_mul]
        rw [show ∑ m, q m θ ^ 2 = habSym τ F (k θ) from sum_sq_eq_habSym (k θ), hp θ]
        simp
    _ = 0 := integral_zero _ _

end Free

/-! ## Section 7: the weak equation with a free plane-wave part -/

section Full

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **Proposition 2.7, realisation step, weak form on `ℝ³`.** For a fixed point `𝒯 z = 𝒞 g`
with the circle frequencies (`e₃` a unit vector orthogonal to `e₁, e₂`), the full conjugated form
`flatInt + rInt` takes the same value on the realised `Φ(𝒜 z)` and on the plane-wave
superposition `φ_g`, against every smooth compactly supported test. So `φ_g - Φ(𝒜 z)` solves the
conjugated equation weakly (linearity is the next step). -/
theorem weakEq_free_of_opT_eq_opSrc (hτ : τ ≠ 0) (hR : HabRealise6 τ F Φ DΦ)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    (z : L2) (g : Weights)
    (hfix : opT hτ F (formR (habZeta τ F) r V G Lφ Ld) z =
      opSrc hτ F (formRSrc (habZeta τ F) r V G Lφ Ld (extOp hη hηc τ F e3)
        (fun m => extDOp hη hηc τ F he3 (unitE m))) g)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    flatInt (habZeta τ F) χ (Φ (opA hτ F z)) (fun m => DΦ (unitE m) (opA hτ F z)) +
        rInt (habZeta τ F) r V G η χ (Φ (opA hτ F z)) (fun m => DΦ (unitE m) (opA hτ F z)) =
      flatInt (habZeta τ F) χ (planeFun (circleFreq τ F e3) circleMeasure g)
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m)) +
        rInt (habZeta τ F) r V G η χ (planeFun (circleFreq τ F e3) circleMeasure g)
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m)) := by
  rw [flatInt_planeFun_eq_zero (continuous_circleFreq τ F e3) (norm_circleFreq_le τ F he3)
    (habSym_circleFreq he3 h13 h23) g hχ hχc, zero_add]
  exact weakEq_of_opT_eq_opSrc hτ hR r V G hη hηc hLφ hLd he3 z g hfix hχ hχc

end Full

end MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D
