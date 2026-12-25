/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12BoxConjSol3D

/-!
# The realised solutions as `IsConjSol` (RC1 rung 1c, part 3b-iv(b))

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7. Part 3b-iv(a)
(`W12BoxConjSol3D`) gave the box equation `∫_{Q_L} γ ⟪ℓ∇(χ_c W), ∇e⟫ = 0` for
`W = e^{x·ζ}(φ_g - Φ(𝒜 z))`. This file builds the `H¹(Q_L)` elements and concludes `IsConjSol`.

* `CWeakGrad u du`: the complex weak gradient on `ℝ³` in coordinates; `cweakGrad_realise`
  (the realisation `Φψ`, `HabRealise6`), `cweakGrad_of_C1` (classical), `cweakGrad_sub`,
  `cweakGrad_mul` (product with a smooth function).
* `CL2Loc u`: complex `L²_loc`; the same closure lemmas.
* `hasWeakGrad_part`, `memL2Loc_part`, `memL2LocV_part`: the real part `ℓ v` (any real
  functional `ℓ`) has weak gradient `ℓ ∇v` and both are in `L²_loc`.
* `expPartH1`, `cutPartH1`: the `H1Box3` elements of `ℓ(e^{x·ζ}u)` and `ℓ(χ_c e^{x·ζ}u)`;
  `cutH1_expPartH1`: the first, cut off by `χ_c` (`cutH1`), is the second.
* `isConjSol_expPartH1`: a complex `H¹_loc` pair whose physical form vanishes against every
  `χ_c Θ` gives `IsConjSol` (closure step `isWeakHarmonicMeas_toH1Box3`).
* `isConjSol_of_opT_eq_opSrc` (**rung 1c part 3b**): if `𝒯 z = 𝒞 g` with the Definition 2.2
  coefficients, `ℓ(e^{x·ζ}(φ_g - Φ(𝒜 z)))` is a conjugated solution for `γ`, for `ℓ = Re, Im`.

## Status

Rung 1c part 3b is closed by `isConjSol_of_opT_eq_opSrc`. Hypotheses carried: `γ` bounded
measurable and `isoMat3 γ` elliptic on `Q_L`, `χ_c` smooth, nowhere zero, `IsCut`, the
realisation cut-off `η` unimodular wherever a coefficient is nonzero. Not yet done (`HANDOFF.md`
of RC1): the pairing hypothesis `hpair` (part 3c).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12ConjSolBox3D

open MeasureTheory Real Filter
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.W12PhysicalWeakEq3D
open MathlibExt.Analysis.Scattering.W12BoxConjSol3D
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: complex weak gradients -/

section CWG

/-- The complex weak gradient on `ℝ³`, in coordinates: `∫ u ∂ₘθ = -∫ duₘ θ` for smooth compactly
supported complex `θ`. -/
def CWeakGrad (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) : Prop :=
  ∀ θ : R3 → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ → HasCompactSupport θ → ∀ m : Fin 3,
    ∫ x, u x * fderiv ℝ θ x (unitE m) = -∫ x, du m x * θ x

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

theorem cweakGrad_realise (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) :
    CWeakGrad (Φ ψ) (fun m => DΦ (unitE m) ψ) :=
  fun θ hθ hθc m => hR.2.2.2.2.1 ψ (unitE m) θ hθ hθc

/-- A `C¹` function has its classical gradient as complex weak gradient. -/
theorem cweakGrad_of_C1 {u : R3 → ℂ} (hu : ContDiff ℝ 1 u) :
    CWeakGrad u (fun m x => fderiv ℝ u x (unitE m)) := by
  intro θ hθ hθc m
  have hdu : Continuous fun x => fderiv ℝ u x (unitE m) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => (hu.differentiable one_ne_zero) x)
    (fun x _ => (hθ.differentiable (by simp)) x)
  · exact (hdu.mul hθ.continuous).integrable_of_hasCompactSupport hθc.mul_left
  · exact (hu.continuous.mul (continuous_fderiv_apply hθ _)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hθc _).mul_left
  · exact (hu.continuous.mul hθ.continuous).integrable_of_hasCompactSupport hθc.mul_left

theorem cweakGrad_sub {u₁ u₂ : R3 → ℂ} {du₁ du₂ : Fin 3 → R3 → ℂ}
    (hu₁ : LocallyIntegrable u₁ volume) (hdu₁ : ∀ m, LocallyIntegrable (du₁ m) volume)
    (hu₂ : LocallyIntegrable u₂ volume) (hdu₂ : ∀ m, LocallyIntegrable (du₂ m) volume)
    (h₁ : CWeakGrad u₁ du₁) (h₂ : CWeakGrad u₂ du₂) :
    CWeakGrad (fun x => u₁ x - u₂ x) (fun m x => du₁ m x - du₂ m x) := by
  intro θ hθ hθc m
  have hk := continuous_fderiv_apply hθ (unitE m)
  have hkc := hasCompactSupport_fderiv_apply hθc (unitE m)
  have i1 := (integrable_cont_mul hk hkc hu₁).congr (ae_of_all _ fun x => mul_comm _ _)
  have i2 := (integrable_cont_mul hk hkc hu₂).congr (ae_of_all _ fun x => mul_comm _ _)
  have j1 := (integrable_cont_mul hθ.continuous hθc (hdu₁ m)).congr
    (ae_of_all _ fun x => mul_comm _ _)
  have j2 := (integrable_cont_mul hθ.continuous hθc (hdu₂ m)).congr
    (ae_of_all _ fun x => mul_comm _ _)
  simp only [sub_mul]
  rw [integral_sub i1 i2, integral_sub j1 j2, h₁ θ hθ hθc m, h₂ θ hθ hθc m]
  ring

/-- **Product rule.** `∇(a u) = (∇a) u + a ∇u` weakly, for smooth `a`. -/
theorem cweakGrad_mul {a u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hu : LocallyIntegrable u volume) (hdu : ∀ m, LocallyIntegrable (du m) volume)
    (hw : CWeakGrad u du) :
    CWeakGrad (fun x => a x * u x) (fun m x => fderiv ℝ a x (unitE m) * u x + a x * du m x) := by
  intro θ hθ hθc m
  have haθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => a y * θ y := ha.mul hθ
  have haθc : HasCompactSupport fun y => a y * θ y := hθc.mul_left
  have key := hw _ haθ haθc m
  have hfd : ∀ x, fderiv ℝ (fun y => a y * θ y) x (unitE m) =
      fderiv ℝ a x (unitE m) * θ x + a x * fderiv ℝ θ x (unitE m) := fun x => by
    rw [fderiv_fun_mul ((ha.differentiable (by simp)) x) ((hθ.differentiable (by simp)) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hda := continuous_fderiv_apply ha (unitE m)
  have i1 := integrable_cont_mul (continuous_fderiv_apply haθ (unitE m))
    (hasCompactSupport_fderiv_apply haθc (unitE m)) hu
  have i2 : Integrable (fun x => fderiv ℝ a x (unitE m) * θ x * u x) volume :=
    integrable_cont_mul (hda.mul hθ.continuous) hθc.mul_left hu
  have i3 : Integrable (fun x => a x * θ x * du m x) volume :=
    integrable_cont_mul (ha.continuous.mul hθ.continuous) haθc (hdu m)
  calc ∫ x, a x * u x * fderiv ℝ θ x (unitE m)
      = ∫ x, (fderiv ℝ (fun y => a y * θ y) x (unitE m) * u x -
          fderiv ℝ a x (unitE m) * θ x * u x) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hfd]; ring
    _ = (∫ x, fderiv ℝ (fun y => a y * θ y) x (unitE m) * u x) -
          ∫ x, fderiv ℝ a x (unitE m) * θ x * u x := integral_sub i1 i2
    _ = -(∫ x, a x * θ x * du m x) - ∫ x, fderiv ℝ a x (unitE m) * θ x * u x := by
        rw [show (∫ x, fderiv ℝ (fun y => a y * θ y) x (unitE m) * u x) =
            ∫ x, u x * fderiv ℝ (fun y => a y * θ y) x (unitE m) from
          integral_congr_ae (ae_of_all _ fun x => mul_comm _ _), key]
        congr 2
        exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    _ = -∫ x, (fderiv ℝ a x (unitE m) * u x + a x * du m x) * θ x := by
        rw [show (∫ x, (fderiv ℝ a x (unitE m) * u x + a x * du m x) * θ x) =
            ∫ x, (fderiv ℝ a x (unitE m) * θ x * u x + a x * θ x * du m x) from
          integral_congr_ae (ae_of_all _ fun x => by simp only; ring), integral_add i2 i3]
        ring

end CWG

/-! ## Section 2: complex `L²_loc` -/

section L2

/-- Complex `L²_loc`: `c u ∈ L²` for continuous compactly supported complex `c`. -/
def CL2Loc (u : R3 → ℂ) : Prop :=
  ∀ c : R3 → ℂ, Continuous c → HasCompactSupport c → MemLp (fun x => c x * u x) 2 volume

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

theorem cl2Loc_realise (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) : CL2Loc (Φ ψ) :=
  fun c hc hcs => by
    obtain ⟨L, hL⟩ := hR.2.2.1 c hc hcs
    exact (Lp.memLp (L ψ)).ae_eq (hL ψ)

theorem cl2Loc_realiseD (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) (n : R3) :
    CL2Loc (DΦ n ψ) :=
  fun c hc hcs => by
    obtain ⟨L, hL⟩ := hR.2.2.2.1 n c hc hcs
    exact (Lp.memLp (L ψ)).ae_eq (hL ψ)

theorem cl2Loc_of_continuous {u : R3 → ℂ} (hu : Continuous u) : CL2Loc u :=
  fun _ hc hcs => (hc.mul hu).memLp_of_hasCompactSupport hcs.mul_right

theorem CL2Loc.add {u v : R3 → ℂ} (hu : CL2Loc u) (hv : CL2Loc v) :
    CL2Loc fun x => u x + v x := fun c hc hcs => by
  have h := (hu c hc hcs).add (hv c hc hcs)
  exact h.ae_eq (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)

theorem CL2Loc.sub {u v : R3 → ℂ} (hu : CL2Loc u) (hv : CL2Loc v) :
    CL2Loc fun x => u x - v x := fun c hc hcs => by
  have h := (hu c hc hcs).sub (hv c hc hcs)
  exact h.ae_eq (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)

theorem CL2Loc.mul {a u : R3 → ℂ} (ha : Continuous a) (hu : CL2Loc u) :
    CL2Loc fun x => a x * u x := fun c hc hcs => by
  have h := hu _ (hc.mul ha) hcs.mul_right
  exact h.ae_eq (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)

theorem CL2Loc.locInt {u : R3 → ℂ} (hu : CL2Loc u) : LocallyIntegrable u volume :=
  locInt_of_cut fun χ hχ hχc K hK h1 => by
    have h2 := hu _ (Complex.continuous_ofReal.comp hχ) (hχc.comp_left Complex.ofReal_zero)
    have hKf : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have hI : IntegrableOn (fun x => ((χ x : ℝ) : ℂ) * u x) K volume :=
      (h2.restrict K).integrable (by norm_num)
    exact hI.congr_fun (fun x hx => by simp [h1 x hx]) hK.measurableSet

end L2

/-! ## Section 3: real parts -/

section Part

variable (ℓ : ℂ →L[ℝ] ℝ)

/-- `ℓ ∇v` as a vector of `ℝ³`. -/
def partGrad (dv : Fin 3 → R3 → ℂ) (x : R3) : R3 := WithLp.toLp 2 fun m => ℓ (dv m x)

theorem partGrad_apply (dv : Fin 3 → R3 → ℂ) (x : R3) (m : Fin 3) :
    partGrad ℓ dv x m = ℓ (dv m x) := rfl

/-- **Real parts of complex weak gradients.** -/
theorem hasWeakGrad_part {v : R3 → ℂ} {dv : Fin 3 → R3 → ℂ} (hv : LocallyIntegrable v volume)
    (hdv : ∀ m, LocallyIntegrable (dv m) volume) (hw : CWeakGrad v dv) :
    HasWeakGrad (fun x => ℓ (v x)) (partGrad ℓ dv) := by
  intro g hg hgc w
  set φ : R3 → ℂ := fun y => (g y : ℂ) with hφdef
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := Complex.ofRealCLM.contDiff.comp hg
  have hφc : HasCompactSupport φ := hgc.comp_left Complex.ofReal_zero
  have hdφ : ∀ m x, fderiv ℝ φ x (unitE m) = ((fderiv ℝ g x (unitE m) : ℝ) : ℂ) := fun m x => by
    rw [hφdef, fderiv_ofReal_comp (hg.differentiable (by simp) x)]; rfl
  have hc : ∀ m : Fin 3,
      Integrable (fun x => ℓ (v x) * fderiv ℝ g x (unitE m)) volume ∧
      Integrable (fun x => ℓ (dv m x) * g x) volume ∧
      ∫ x, ℓ (v x) * fderiv ℝ g x (unitE m) = -∫ x, ℓ (dv m x) * g x := fun m => by
    have i1 := (integrable_cont_mul (continuous_fderiv_apply hφ (unitE m))
      (hasCompactSupport_fderiv_apply hφc (unitE m)) hv).congr
      (ae_of_all _ fun x => mul_comm _ _)
    have i2 := (integrable_cont_mul hφ.continuous hφc (hdv m)).congr
      (ae_of_all _ fun x => mul_comm _ _)
    have e1 : ∀ x, ℓ (v x) * fderiv ℝ g x (unitE m) =
        ℓ (v x * fderiv ℝ φ x (unitE m)) := fun x => by
      rw [hdφ, mul_comm (v x), part_real_mul', mul_comm]
    have e2 : ∀ x, ℓ (dv m x) * g x = ℓ (dv m x * φ x) := fun x => by
      rw [mul_comm (dv m x), part_real_mul', mul_comm]
    refine ⟨(ℓ.integrable_comp i1).congr (ae_of_all _ fun x => (e1 x).symm),
      (ℓ.integrable_comp i2).congr (ae_of_all _ fun x => (e2 x).symm), ?_⟩
    rw [integral_congr_ae (ae_of_all _ e1), integral_congr_ae (ae_of_all _ e2),
      ℓ.integral_comp_comm i1, ℓ.integral_comp_comm i2, hw φ hφ hφc m, map_neg]
  have eL : ∀ x, ℓ (v x) * fderiv ℝ g x w =
      ∑ m, w m * (ℓ (v x) * fderiv ℝ g x (unitE m)) := fun x => by
    rw [real_clm_apply_eq_sum (fderiv ℝ g x) w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have eR : ∀ x, inner ℝ (partGrad ℓ dv x) w * g x = ∑ m, w m * (ℓ (dv m x) * g x) :=
    fun x => by
      rw [real_inner_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by rw [partGrad_apply]; ring
  rw [integral_congr_ae (ae_of_all _ eL), integral_congr_ae (ae_of_all _ eR),
    integral_finsetSum _ fun m _ => (hc m).1.const_mul _,
    integral_finsetSum _ fun m _ => (hc m).2.1.const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_const_mul, (hc m).2.2, mul_neg]

theorem memL2Loc_part {v : R3 → ℂ} (hv : CL2Loc v) : MemL2Loc fun x => ℓ (v x) := by
  intro ψ hψ hψc
  have h := memLp_part ℓ (hv _ (Complex.continuous_ofReal.comp hψ)
    (hψc.comp_left Complex.ofReal_zero))
  exact h.ae_eq (ae_of_all _ fun x => by
    simp only [Function.comp_apply]; rw [part_real_mul', mul_comm])

theorem memL2LocV_part {dv : Fin 3 → R3 → ℂ} (hdv : ∀ m, CL2Loc (dv m)) :
    MemL2LocV (partGrad ℓ dv) := by
  intro ψ hψ hψc
  refine memLp_vec fun m => ?_
  have h := memLp_part ℓ (hdv m _ (Complex.continuous_ofReal.comp hψ)
    (hψc.comp_left Complex.ofReal_zero))
  exact h.ae_eq (ae_of_all _ fun x => by
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, partGrad_apply]
    rw [part_real_mul'])

theorem aestronglyMeasurable_partGrad {dv : Fin 3 → R3 → ℂ}
    (hdv : ∀ m, AEStronglyMeasurable (dv m) volume) :
    AEStronglyMeasurable (partGrad ℓ dv) volume := by
  have h : AEMeasurable (fun x => fun m => ℓ (dv m x)) volume :=
    AEMeasurable.of_eval fun m =>
      (ℓ.continuous.comp_aestronglyMeasurable (hdv m)).aemeasurable
  exact ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable h).aestronglyMeasurable

end Part

/-! ## Section 4: the `H¹(Q_L)` elements and `IsConjSol` -/

section Assembly

variable {τ : ℝ} {F : HabFrame} (ℓ : ℂ →L[ℝ] ℝ)

/-- `∂ₘ(e^{x·ζ} u) = e^{x·ζ}(∂ₘu + ζₘu)`. -/
def expGrad (τ : ℝ) (F : HabFrame) (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) (m : Fin 3)
    (x : R3) : ℂ :=
  habCGOExp τ F x * (du m x + habZeta τ F m * u x)

theorem cweakGrad_exp {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ} (hu : LocallyIntegrable u volume)
    (hdu : ∀ m, LocallyIntegrable (du m) volume) (hw : CWeakGrad u du) :
    CWeakGrad (fun x => habCGOExp τ F x * u x) (expGrad τ F u du) := by
  have h := cweakGrad_mul (contDiff_habCGOExp τ F) hu hdu hw
  intro θ hθ hθc m
  rw [h θ hθ hθc m]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [expGrad, fderiv_habCGOExp_unitE]
  ring

theorem cl2Loc_exp {u : R3 → ℂ} (hu : CL2Loc u) : CL2Loc fun x => habCGOExp τ F x * u x :=
  hu.mul (contDiff_habCGOExp τ F).continuous

theorem cl2Loc_expGrad {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ} (hu : CL2Loc u)
    (hdu : ∀ m, CL2Loc (du m)) (m : Fin 3) : CL2Loc (expGrad τ F u du m) :=
  ((hdu m).add (hu.mul continuous_const)).mul (contDiff_habCGOExp τ F).continuous

/-- The `H¹(Q_L)` element of `ℓ(e^{x·ζ} u)`, the function whose cut-off is `IsConjSol`. -/
def expPartH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ} (hu : CL2Loc u)
    (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du) : H1Box3 L :=
  toH1Box3 L hL (memL2Loc_part ℓ (cl2Loc_exp (τ := τ) (F := F) hu))
    (memL2LocV_part ℓ (cl2Loc_expGrad hu hdu))
    (hasWeakGrad_part ℓ (cl2Loc_exp hu).locInt (fun m => (cl2Loc_expGrad hu hdu m).locInt)
      (cweakGrad_exp hu.locInt (fun m => (hdu m).locInt) hw))
    (ℓ.continuous.comp_aestronglyMeasurable (cl2Loc_exp hu).locInt.aestronglyMeasurable)
    (aestronglyMeasurable_partGrad ℓ fun m => (cl2Loc_expGrad hu hdu m).locInt.aestronglyMeasurable)

/-- The cut-off `χ_c e^{x·ζ}` as a smooth complex function. -/
theorem cweakGrad_cut {χc : R3 → ℝ} (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc)
    {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ} (hu : LocallyIntegrable u volume)
    (hdu : ∀ m, LocallyIntegrable (du m) volume) (hw : CWeakGrad u du) :
    CWeakGrad (fun x => (χc x : ℂ) * (habCGOExp τ F x * u x))
      (fun m x => physGrad τ F χc u du x m) := by
  have hχ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => ((χc y : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hχc
  have h := cweakGrad_mul (contDiff_exp_mul (τ := τ) (F := F) hχ') hu hdu hw
  intro θ hθ hθc m
  have e1 : ∀ x, (χc x : ℂ) * (habCGOExp τ F x * u x) = habCGOExp τ F x * (χc x : ℂ) * u x :=
    fun x => by ring
  simp only [e1]
  rw [h θ hθ hθc m]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hd : fderiv ℝ (fun y => ((χc y : ℝ) : ℂ)) x (unitE m) =
      ((fderiv ℝ χc x (unitE m) : ℝ) : ℂ) := by
    rw [fderiv_ofReal_comp ((hχc.differentiable (by simp)) x)]; rfl
  simp only [physGrad, fderiv_exp_mul τ F (hχ'.differentiable (by simp)) x m, hd]
  ring

theorem cl2Loc_physGrad {χc : R3 → ℝ} (hχc : ContDiff ℝ 1 χc) {u : R3 → ℂ}
    {du : Fin 3 → R3 → ℂ} (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (m : Fin 3) :
    CL2Loc fun x => physGrad τ F χc u du x m := by
  have hd : Continuous fun x => ((fderiv ℝ χc x (unitE m) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((hχc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hc : Continuous fun x => ((χc x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hχc.continuous
  exact ((cl2Loc_exp hu).mul hd).add ((cl2Loc_expGrad hu hdu m).mul hc)

theorem cl2Loc_cut {χc : R3 → ℝ} (hχc : Continuous χc) {u : R3 → ℂ} (hu : CL2Loc u) :
    CL2Loc fun x => (χc x : ℂ) * (habCGOExp τ F x * u x) :=
  (cl2Loc_exp hu).mul (Complex.continuous_ofReal.comp hχc)

/-- The `H¹(Q_L)` element of `ℓ(χ_c e^{x·ζ} u)`. -/
def cutPartH1 {L : ℝ} (hL : 0 < L) {χc : R3 → ℝ}
    (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc) {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du) : H1Box3 L :=
  toH1Box3 L hL (memL2Loc_part ℓ (cl2Loc_cut (τ := τ) (F := F) hχc.continuous hu))
    (memL2LocV_part ℓ (cl2Loc_physGrad (hχc.of_le (by simp)) hu hdu))
    (hasWeakGrad_part ℓ (cl2Loc_cut hχc.continuous hu).locInt
      (fun m => (cl2Loc_physGrad (hχc.of_le (by simp)) hu hdu m).locInt)
      (cweakGrad_cut hχc hu.locInt (fun m => (hdu m).locInt) hw))
    (ℓ.continuous.comp_aestronglyMeasurable
      (cl2Loc_cut hχc.continuous hu).locInt.aestronglyMeasurable)
    (aestronglyMeasurable_partGrad ℓ fun m =>
      (cl2Loc_physGrad (hχc.of_le (by simp)) hu hdu m).locInt.aestronglyMeasurable)

/-- **The cut-off of the `H¹` element is the `H¹` element of the cut-off.** -/
theorem cutH1_expPartH1 {L : ℝ} (hL : 0 < L) {χc : R3 → ℝ}
    (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc) {M : ℝ} (hc : IsCut χc M)
    {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du) :
    cutH1 hc (expPartH1 (τ := τ) (F := F) ℓ hL hu hdu hw) =
      cutPartH1 (τ := τ) (F := F) ℓ hL hχc hu hdu hw := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [cutH1_ae hc (expPartH1 (τ := τ) (F := F) ℓ hL hu hdu hw),
    toH1Box3_ae hL _ _ _ _ _, toH1Box3_ae hL _ _ _ _ _] with x h1 h2 h3
  rw [h1]
  unfold expPartH1 cutPartH1 at *
  rw [h2, h3]
  refine PiLp.ext fun k => ?_
  cases k using Fin.cases with
  | zero =>
    simp only [cutVec_zero, jetW]
    simp only [Fin.cases_zero]
    rw [part_real_mul']
  | succ j =>
    simp only [cutVec_succ, jetW]
    simp only [Fin.cases_succ, Fin.cases_zero, partGrad_apply, physGrad, expGrad, gradVec]
    rw [map_add, part_real_mul', part_real_mul',
      show (EuclideanSpace.single j 1 : R3) = unitE j from rfl]
    ring

/-- **`IsConjSol` from the physical equation.** If `(u, ∂u)` is a complex `H¹_loc` pair whose
physical form vanishes against every `χ_c Θ`, then `ℓ(e^{x·ζ}u)` is a conjugated solution for
`γ`: its `χ_c` cut-off is weakly `γ`-harmonic in `Q_L`. -/
theorem isConjSol_expPartH1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ χc : R3 → ℝ} (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ))
    (hγ : AEStronglyMeasurable γ volume) {Cγ : ℝ} (hCγ : ∀ x, |γ x| ≤ Cγ)
    (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc) (hne : ∀ x, χc x ≠ 0)
    {M : ℝ} (hc : IsCut χc M)
    {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du)
    (h0 : ∀ Θ : R3 → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ → HasCompactSupport Θ →
      ∫ x, physInt τ F γ χc Θ u du x = 0) :
    IsConjSol hL (isoMat3 γ) hc (expPartH1 (τ := τ) (F := F) ℓ hL hu hdu hw) := by
  unfold IsConjSol
  rw [cutH1_expPartH1 ℓ hL hχc hc hu hdu hw]
  have hdU := memL2LocV_part ℓ (cl2Loc_physGrad (τ := τ) (F := F) (hχc.of_le (by simp)) hu hdu)
  have hA : MemL2LocV fun x => γ x • physGradR ℓ τ F χc u du x := by
    intro ψ hψ hψc
    have h := hdU ψ hψ hψc
    refine h.of_le_mul (c := Cγ) ?_ (ae_of_all _ fun x => ?_)
    · have hm := hγ.smul h.aestronglyMeasurable
      refine hm.congr (ae_of_all _ fun x => ?_)
      exact smul_comm (γ x) (ψ x) (physGradR ℓ τ F χc u du x)
    · rw [smul_comm (ψ x) (γ x), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hCγ x) (norm_nonneg _)
  exact isWeakHarmonicMeas_toH1Box3 hL hc_min hE _ _ _ _ _ fun e he hb =>
    integral_box_physGradR_eq_zero hL hγ hCγ hχc hne hu.locInt (fun m => (hdu m).locInt) h0 ℓ
      hA he hb

end Assembly

/-! ## Section 5: the realised fixed point -/

section Fixed

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- The pieces of `u = φ_g - Φ(𝒜 z)`: complex `L²_loc` and complex weak gradient. -/
theorem fixed_pieces (hτ : τ ≠ 0) (hR : HabRealise6 τ F Φ DΦ) {e3 : R3} (he3 : ‖e3‖ = 1)
    (z : L2) (g : Weights) :
    CL2Loc (fun y => planeFun (circleFreq τ F e3) circleMeasure g y - Φ (opA hτ F z) y) ∧
    (∀ m : Fin 3, CL2Loc fun y =>
      fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) y (unitE m) -
        DΦ (unitE m) (opA hτ F z) y) ∧
    CWeakGrad (fun y => planeFun (circleFreq τ F e3) circleMeasure g y - Φ (opA hτ F z) y)
      (fun m y => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) y (unitE m) -
        DΦ (unitE m) (opA hτ F z) y) := by
  have hk := continuous_circleFreq τ F e3
  have hKb := norm_circleFreq_le τ F he3
  have hdiff : Differentiable ℝ (planeFun (circleFreq τ F e3) circleMeasure g) :=
    fun x => (hasFDerivAt_planeFun hk.measurable hKb g x).differentiableAt
  have hdc := continuous_fderiv_planeFun hk.measurable hKb g
  have hC1 : ContDiff ℝ 1 (planeFun (circleFreq τ F e3) circleMeasure g) :=
    contDiff_one_iff_fderiv.2 ⟨hdiff, hdc⟩
  have hdm : ∀ m : Fin 3,
      Continuous fun y => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) y (unitE m) :=
    fun m => hdc.clm_apply continuous_const
  refine ⟨(cl2Loc_of_continuous hdiff.continuous).sub (cl2Loc_realise hR _),
    fun m => (cl2Loc_of_continuous (hdm m)).sub (cl2Loc_realiseD hR _ _), ?_⟩
  exact cweakGrad_sub hdiff.continuous.locallyIntegrable
    (fun m => (hdm m).locallyIntegrable) (locInt_realise hR _)
    (fun m => locInt_realiseD hR _ _) (cweakGrad_of_C1 hC1) (cweakGrad_realise hR _)

/-- **Rung 1c part 3b: the realised solution is a conjugated solution.** If `𝒯 z = 𝒞 g` with
the Definition 2.2 coefficients of `γ, χ_c`, then for every real functional `ℓ` (real or imaginary
part), `w = ℓ(e^{x·ζ}(φ_g - Φ(𝒜 z)))` satisfies `IsConjSol`: `χ_c w` is weakly `γ`-harmonic in
`Q_L`. -/
theorem isConjSol_of_opT_eq_opSrc (hτ : τ ≠ 0) (hR : HabRealise6 τ F Φ DΦ)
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
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ χc : R3 → ℝ} (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ))
    (hγ : AEStronglyMeasurable γ volume) {Cγ : ℝ} (hCγ : ∀ x, |γ x| ≤ Cγ)
    (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc) (hne : ∀ x, χc x ≠ 0)
    {M : ℝ} (hc : IsCut χc M)
    (hcoef : ∀ᵐ x ∂(volume : Measure R3),
      r x = ((γ x * χc x ^ 2 - 1 : ℝ) : ℂ) ∧
      V x = ((γ x * ∑ m, (fderiv ℝ χc x (unitE m)) ^ 2 : ℝ) : ℂ) ∧
      ∀ m, G m x = ((-(γ x * χc x * fderiv ℝ χc x (unitE m)) : ℝ) : ℂ))
    (hηr : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0))
    (ℓ : ℂ →L[ℝ] ℝ) :
    IsConjSol hL (isoMat3 γ) hc (expPartH1 (τ := τ) (F := F) ℓ hL
      (fixed_pieces hτ hR he3 z g).1 (fixed_pieces hτ hR he3 z g).2.1
      (fixed_pieces hτ hR he3 z g).2.2) :=
  isConjSol_expPartH1 ℓ hL hc_min hE hγ hCγ hχc hne hc _ _ _ fun Θ hΘ hΘc =>
    physical_zero_of_opT_eq_opSrc hτ hR r V G hη hηc hLφ hLd he3 h13 h23 z g hfix hγ hCγ
      (hχc.of_le (by simp)) hcoef hηr hΘ hΘc

end Fixed

end MathlibExt.Analysis.Scattering.W12ConjSolBox3D
