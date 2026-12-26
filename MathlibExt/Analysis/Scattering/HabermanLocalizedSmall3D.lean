/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLocalization3D
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Localized smallness on `Ẋ^{1/2}_ζ` (Haberman's Lemma 6.2) on `ℝ³` (AH93, CGO rung 2b)

B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded gradient*,
Forum Math. Sigma **3** (2015) e2, arXiv:1410.2201, Lemma 6.2: for a compactly supported
potential, smallness of `q` in `X^{-1/2}_ζ` (and of `m_q : X^{1/2}_ζ → X^{-1/2}_{ζ}`) gives the
same smallness on the homogeneous space `Ẋ^{1/2}_ζ`, with a constant depending only on the
support, uniformly in `τ ≥ 1` and in the frame. The proof is Lemma 6.1 (`habermanLemma61`)
applied to a Schwartz bump `φ ≡ 1` near `supp a`: `⟨q, u⟩ = ⟨q, φu⟩`.

## Main results

* `exists_schwartz_bump`: a Schwartz `φ` equal to `1` on an open set containing `tsupport a`.
* `habPotForm_eq_of_eqOn`: `⟨q_a, w⟩` only sees `w` on a neighbourhood of `tsupport a`.
* `habPotSmall_dot`, `habMulSmall_dot`: Haberman's Lemma 6.2, as squared bounds on `Ẋ^{1/2}`.
* `habPotLin`, `habPotBilin`: `u ↦ ⟨q_a, u⟩` and `(u, v) ↦ ⟨q_a, uv⟩` as (bi)linear maps on
  Schwartz space (for `a, |a|² ∈ L¹`).
* `exists_habBilin_ext`: a bilinear form bounded on `Ẋ_F × Ẋ_G` extends to the completions.
* `exists_habPotDual_dot`, `exists_habPotBilin_dot`: the `ℓ ∈ (Ẋ^{1/2}_F)*` and
  `B : Ẋ^{1/2}_F × Ẋ^{1/2}_{-F} → ℂ` of `HabermanCGOSolutions`, with `‖ℓ‖, ‖B‖ ≤ C ε`.
* `exists_habRealise`: `u ↦ φu` extends to a bounded `R_φ : Ẋ^{1/2}_ζ → L²(ℝ³)`, uniformly in
  `τ ≥ 1` and frame (the first step of realising a CGO fixed point as a function).
* `habSym_tildeFrame₂`, `habTildeShift`: `p_{ζ̃₂}(l) = p_{-ζ̃₁}(l + 2r e₃)`, so translation by
  `(r/π) e₃` is a linear isometry `Ẋ^{1/2}_{-ζ̃₁} → Ẋ^{1/2}_{ζ̃₂}` (the plane-wave shift).

## Status

PARTIAL for the CGO rung. Not yet done: compatibility of the `R_φ ψ` for different bumps (one
`L²_loc` function `ψ`), its `H¹_loc` regularity and weak equation (`HabWeakSolR` for
`e^{x·ζ}(1+ψ)`), and the gap expansion (`HabermanCGOSolutions`). For the gap, the multiplier
`B` here pairs `Ẋ_F` with `Ẋ_{F.neg}`; `habTildeShift` transports it to `Ẋ_{F̃₁} × Ẋ_{F̃₂}`, and
the matching identity on Schwartz functions (`𝓕(e_{s} u) = 𝓕u(· + s)`) is still to be written.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D

open MeasureTheory Real Set SchwartzMap FourierTransform
open scoped ENNReal SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalization3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the bump and localization of the weak form -/

section Bump

/-- A Schwartz bump `φ` with `φ = 1` on an open set containing the support of `a`. -/
theorem exists_schwartz_bump {a : R3 → R3} (ha : HasCompactSupport a) :
    ∃ φ : 𝓢(R3, ℂ), ∃ U : Set R3, IsOpen U ∧ tsupport a ⊆ U ∧ ∀ x ∈ U, φ x = 1 := by
  obtain ⟨R, hR⟩ := ha.isCompact.isBounded.subset_closedBall (0 : R3)
  set R' := max R 0 + 1
  have hR'0 : 0 < R' := by positivity
  let b : ContDiffBump (0 : R3) := ⟨R', R' + 1, hR'0, by linarith⟩
  set f : R3 → ℂ := fun x => ((b x : ℝ) : ℂ) with hf
  have hfc : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hfd : ContDiff ℝ (↑(⊤ : ℕ∞)) f := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hfc.toSchwartzMap hfd, Metric.ball 0 R', Metric.isOpen_ball, ?_, fun x hx => ?_⟩
  · refine hR.trans (Metric.closedBall_subset_ball ?_)
    simp only [R']
    linarith [le_max_left R 0]
  · change f x = 1
    simp only [hf]
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), Complex.ofReal_one]

/-- `⟨q_a, w⟩` only depends on `w` near `tsupport a`. -/
theorem habPotForm_eq_of_eqOn {a : R3 → R3} {U : Set R3} (hU : IsOpen U)
    (hsub : tsupport a ⊆ U) {w w' : R3 → ℂ} (h : ∀ x ∈ U, w x = w' x) :
    habPotForm a w = habPotForm a w' := by
  unfold habPotForm
  congr 1
  funext x
  by_cases hx : x ∈ U
  · have hev : w =ᶠ[nhds x] w' := Filter.eventually_of_mem (hU.mem_nhds hx) h
    rw [h x hx, hev.fderiv_eq]
  · have : a x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hsub h')
    simp [this]

end Bump

/-! ## Section 2: Haberman's Lemma 6.2 (squared bounds on `Ẋ^{1/2}`) -/

section Lemma62

/-- The product `φ u` as a Schwartz function. -/
def schwartzMul (φ u : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) := smulLeftCLM ℂ (⇑φ) u

theorem schwartzMul_apply (φ u : 𝓢(R3, ℂ)) (x : R3) : schwartzMul φ u x = φ x * u x := by
  rw [schwartzMul, smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul]

/-- **Haberman's Lemma 6.2, functional part.** For compactly supported `a` there is `C`
(depending only on `a`) with `|⟨q_a, u⟩|² ≤ C ε ‖u‖²_{Ẋ^{1/2}_ζ}` whenever
`|⟨q_a, u⟩|² ≤ ε ‖u‖²_{X^{1/2}_ζ}`, for every `τ ≥ 1` and frame. -/
theorem habPotSmall_dot {a : R3 → R3} (ha : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ≥0∞), HabPotSmall τ F a ε →
      ∀ u : 𝓢(R3, ℂ), ‖habPotForm a u‖ₑ ^ 2 ≤ ε * ENNReal.ofReal C * habXdot τ F (1 / 2) u := by
  obtain ⟨φ, U, hU, hsub, hφ⟩ := exists_schwartz_bump ha
  obtain ⟨C, hC0, hC⟩ := habermanLemma61 φ
  refine ⟨C, hC0, fun τ hτ F ε hs u => ?_⟩
  have heq : habPotForm a u = habPotForm a (schwartzMul φ u) :=
    habPotForm_eq_of_eqOn hU hsub fun x hx => by rw [schwartzMul_apply, hφ x hx, one_mul]
  rw [heq, mul_assoc]
  exact (hs _).trans (mul_le_mul_right (hC τ hτ F u _ (schwartzMul_apply φ u)) ε)

/-- **Haberman's Lemma 6.2, multiplier part.** For compactly supported `a` there is `C` with
`|⟨q_a, uv⟩|² ≤ C ε ‖u‖²_{Ẋ^{1/2}_ζ} ‖v‖²_{Ẋ^{1/2}_{-ζ}}` whenever the same holds with `X^{1/2}`
norms and constant `ε`, for every `τ ≥ 1` and frame. -/
theorem habMulSmall_dot {a : R3 → R3} (ha : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ≥0∞), HabMulSmall τ F a ε →
      ∀ u v : 𝓢(R3, ℂ), ‖habPotForm a (fun x => u x * v x)‖ₑ ^ 2 ≤
        ε * ENNReal.ofReal C * habXdot τ F (1 / 2) u * habXdot τ F.neg (1 / 2) v := by
  obtain ⟨φ, U, hU, hsub, hφ⟩ := exists_schwartz_bump ha
  obtain ⟨C, hC0, hC⟩ := habermanLemma61 φ
  refine ⟨C * C, mul_nonneg hC0 hC0, fun τ hτ F ε hs u v => ?_⟩
  have heq : habPotForm a (fun x => u x * v x) =
      habPotForm a (fun x => schwartzMul φ u x * schwartzMul φ v x) :=
    habPotForm_eq_of_eqOn hU hsub fun x hx => by
      rw [schwartzMul_apply, schwartzMul_apply, hφ x hx, one_mul, one_mul]
  rw [heq]
  refine (hs _ _).trans ?_
  have h1 := hC τ hτ F u _ (schwartzMul_apply φ u)
  have h2 := hC τ hτ F.neg v _ (schwartzMul_apply φ v)
  rw [ENNReal.ofReal_mul hC0]
  calc ε * habX τ F (1 / 2) (schwartzMul φ u) * habX τ F.neg (1 / 2) (schwartzMul φ v)
      ≤ ε * (ENNReal.ofReal C * habXdot τ F (1 / 2) u) *
          (ENNReal.ofReal C * habXdot τ F.neg (1 / 2) v) := by gcongr
    _ = _ := by ring

end Lemma62

/-! ## Section 3: the weak form as a (bi)linear map on Schwartz space -/

section Linear

variable {a : R3 → R3}

theorem integrable_habPot_sq (ha2 : Integrable fun x => ‖a x‖ ^ 2) (u : 𝓢(R3, ℂ)) :
    Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * u x :=
  ha2.ofReal.mul_bdd u.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_le_seminorm ℝ u x)

theorem integrable_habPot_grad (ha : Integrable a) (u : 𝓢(R3, ℂ)) :
    Integrable fun x => fderivCLM ℂ R3 ℂ u x (a x) := by
  set g := fderivCLM ℂ R3 ℂ u
  refine (ha.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 g)).mono' ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (g.continuous.aestronglyMeasurable.prodMk ha.aestronglyMeasurable)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_seminorm ℝ g x) (norm_nonneg _))

theorem habPotForm_schwartz (ha : Integrable a) (ha2 : Integrable fun x => ‖a x‖ ^ 2)
    (u : 𝓢(R3, ℂ)) :
    habPotForm a u = (∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * u x) - ∫ x, fderivCLM ℂ R3 ℂ u x (a x) := by
  rw [← integral_sub (integrable_habPot_sq ha2 u) (integrable_habPot_grad ha u)]
  rfl

/-- `u ↦ ⟨q_a, u⟩` as a linear functional on Schwartz space (`a, |a|² ∈ L¹`). -/
def habPotLin (ha : Integrable a) (ha2 : Integrable fun x => ‖a x‖ ^ 2) :
    𝓢(R3, ℂ) →ₗ[ℂ] ℂ where
  toFun u := habPotForm a u
  map_add' u v := by
    rw [habPotForm_schwartz ha ha2, habPotForm_schwartz ha ha2, habPotForm_schwartz ha ha2]
    have e1 : (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (u + v) x) =
        fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * u x + ((‖a x‖ ^ 2 : ℝ) : ℂ) * v x := by
      funext x; rw [add_apply, mul_add]
    have e2 : (fun x => fderivCLM ℂ R3 ℂ (u + v) x (a x)) =
        fun x => fderivCLM ℂ R3 ℂ u x (a x) + fderivCLM ℂ R3 ℂ v x (a x) := by
      funext x; rw [map_add, add_apply, add_apply]
    rw [e1, e2, integral_add (integrable_habPot_sq ha2 u) (integrable_habPot_sq ha2 v),
      integral_add (integrable_habPot_grad ha u) (integrable_habPot_grad ha v)]
    ring
  map_smul' c u := by
    rw [habPotForm_schwartz ha ha2, habPotForm_schwartz ha ha2, RingHom.id_apply, smul_eq_mul]
    have e1 : (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (c • u) x) =
        fun x => c * (((‖a x‖ ^ 2 : ℝ) : ℂ) * u x) := by
      funext x; rw [smul_apply, smul_eq_mul]; ring
    have e2 : (fun x => fderivCLM ℂ R3 ℂ (c • u) x (a x)) =
        fun x => c * fderivCLM ℂ R3 ℂ u x (a x) := by
      funext x; rw [map_smul, smul_apply, smul_apply, smul_eq_mul]
    rw [e1, e2, integral_const_mul, integral_const_mul]
    ring

theorem habPotLin_apply (ha : Integrable a) (ha2 : Integrable fun x => ‖a x‖ ^ 2)
    (u : 𝓢(R3, ℂ)) : habPotLin ha ha2 u = habPotForm a u := rfl

/-- `(u, v) ↦ ⟨q_a, uv⟩` as a bilinear form on Schwartz space (`a, |a|² ∈ L¹`). -/
def habPotBilin (ha : Integrable a) (ha2 : Integrable fun x => ‖a x‖ ^ 2) :
    𝓢(R3, ℂ) →ₗ[ℂ] 𝓢(R3, ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u v => habPotLin ha ha2 (schwartzMul u v))
    (fun u u' v => by
      rw [← map_add]; congr 1; ext x
      simp only [schwartzMul_apply, add_apply, add_mul])
    (fun c u v => by
      rw [← map_smul]; congr 1; ext x
      simp only [schwartzMul_apply, smul_apply, smul_eq_mul, mul_assoc])
    (fun u v v' => by
      rw [← map_add]; congr 1; ext x
      simp only [schwartzMul_apply, add_apply, mul_add])
    (fun c u v => by
      rw [← map_smul]; congr 1; ext x
      simp only [schwartzMul_apply, smul_apply, smul_eq_mul]; ring)

theorem habPotBilin_apply (ha : Integrable a) (ha2 : Integrable fun x => ‖a x‖ ^ 2)
    (u v : 𝓢(R3, ℂ)) :
    habPotBilin ha ha2 u v = habPotForm a (fun x => u x * v x) := by
  change habPotForm a (schwartzMul u v) = _
  congr 1; funext x; exact schwartzMul_apply u v x

end Linear

/-! ## Section 4: `ℓ` and `B` on the completions -/

section Completion

/-- **Bilinear forms, two spaces.** A bilinear form on Schwartz functions bounded by
`c ‖u‖_{Ẋ^{1/2}_F} ‖w‖_{Ẋ^{1/2}_G}` extends to `B : Ẋ^{1/2}_F → Ẋ^{1/2}_G → ℂ` with `‖B‖ ≤ c`. -/
theorem exists_habBilin_ext (τ : ℝ) (F G : HabFrame) (b : 𝓢(R3, ℂ) →ₗ[ℂ] 𝓢(R3, ℂ) →ₗ[ℂ] ℂ)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ u w, ‖b u w‖ ≤ c * ‖habEmbedDot τ F u‖ * ‖habEmbedDot τ G w‖) :
    ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ G →L[ℂ] ℂ, ‖B‖ ≤ c ∧
      ∀ u w, B (habEmbedDot τ F u) (habEmbedDot τ G w) = b u w := by
  set ι := habEmbedDotL τ F
  set κ := habEmbedDotL τ G
  have hd := denseRange_habEmbedDotL τ F
  have hd' := denseRange_habEmbedDotL τ G
  have hbu : ∀ u w, ‖b u w‖ ≤ (c * ‖ι u‖) * ‖κ w‖ := fun u w => hb u w
  let ext1 : 𝓢(R3, ℂ) → StrongDual ℂ (HabXDotSp τ G) := fun u => (b u).extendOfNorm κ
  have ext1_eq : ∀ u w, ext1 u (κ w) = b u w := fun u w =>
    LinearMap.extendOfNorm_eq hd' ⟨_, hbu u⟩ w
  have ext1_norm : ∀ u, ‖ext1 u‖ ≤ c * ‖ι u‖ := fun u =>
    LinearMap.opNorm_extendOfNorm_le hd' (by positivity) (hbu u)
  have ext1_ext : ∀ u (g : StrongDual ℂ (HabXDotSp τ G)), (∀ w, g (κ w) = b u w) →
      ext1 u = g := by
    intro u g hg
    refine DFunLike.coe_injective (hd'.equalizer (ext1 u).continuous g.continuous
      (funext fun w => ?_))
    exact (ext1_eq u w).trans (hg w).symm
  let e1 : 𝓢(R3, ℂ) →ₗ[ℂ] StrongDual ℂ (HabXDotSp τ G) :=
    { toFun := ext1
      map_add' := fun u v => (ext1_ext (u + v) _ fun w => by
        rw [add_apply, ext1_eq, ext1_eq, map_add, LinearMap.add_apply])
      map_smul' := fun a u => (ext1_ext (a • u) _ fun w => by
        rw [smul_apply, ext1_eq, map_smul, LinearMap.smul_apply,
          RingHom.id_apply]) }
  have e1_norm : ∀ u, ‖e1 u‖ ≤ c * ‖ι u‖ := ext1_norm
  refine ⟨e1.extendOfNorm ι, LinearMap.opNorm_extendOfNorm_le hd hc e1_norm, fun u w => ?_⟩
  have h1 := LinearMap.extendOfNorm_eq (f := e1) hd ⟨c, e1_norm⟩ u
  change (e1.extendOfNorm ι) (ι u) (κ w) = b u w
  rw [h1]
  exact ext1_eq u w

theorem habXdot_half_eq (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    habXdot τ F (1 / 2) u = ENNReal.ofReal (‖habEmbedDot τ F u‖ ^ 2) := by
  rw [sq_norm_habEmbedDot, ENNReal.ofReal_toReal (habXdot_half_lt_top τ F u).ne]

theorem norm_le_of_enorm_sq_le {z : ℂ} {y : ℝ} (hy : 0 ≤ y)
    (h : ‖z‖ₑ ^ 2 ≤ ENNReal.ofReal (y ^ 2)) : ‖z‖ ≤ y := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hy two_ne_zero).mp h

/-- **`ℓ` of the CGO equation.** For `a` compactly supported with `a, |a|² ∈ L¹`, there is
`C` such that `ε`-smallness of `q_a` in `X^{-1/2}_ζ` (`HabPotSmall` with `ε²`) gives
`ℓ ∈ (Ẋ^{1/2}_ζ)*` extending `u ↦ ⟨q_a, u⟩` with `‖ℓ‖ ≤ C ε`, for all `τ ≥ 1` and frames. -/
theorem exists_habPotDual_dot {a : R3 → R3} (hac : HasCompactSupport a) (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabPotSmall τ F a (ENNReal.ofReal (ε ^ 2)) →
      ∃ ℓ : StrongDual ℂ (HabXDotSp τ F), ‖ℓ‖ ≤ C * ε ∧
        ∀ u, ℓ (habEmbedDot τ F u) = habPotForm a u := by
  obtain ⟨C, hC0, hC⟩ := habPotSmall_dot hac
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun τ hτ F ε hε hs => ?_⟩
  refine exists_habDual_ext τ F (habPotLin ha ha2) (by positivity) fun u => ?_
  rw [habPotLin_apply]
  refine norm_le_of_enorm_sq_le (by positivity) ((hC τ hτ F _ hs u).trans_eq ?_)
  rw [habXdot_half_eq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, mul_pow, Real.sq_sqrt hC0]
  ring

/-- **`B` of the CGO equation.** For `a` compactly supported with `a, |a|² ∈ L¹`, there is
`C` such that `ε`-smallness of `m_{q_a}` (`HabMulSmall` with `ε²`) gives a bounded bilinear
`B : Ẋ^{1/2}_ζ × Ẋ^{1/2}_{-ζ} → ℂ` extending `(u, v) ↦ ⟨q_a, uv⟩` with `‖B‖ ≤ C ε`, for all
`τ ≥ 1` and frames. -/
theorem exists_habPotBilin_dot {a : R3 → R3} (hac : HasCompactSupport a) (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabMulSmall τ F a (ENNReal.ofReal (ε ^ 2)) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          habPotForm a (fun x => u x * v x) := by
  obtain ⟨C, hC0, hC⟩ := habMulSmall_dot hac
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun τ hτ F ε hε hs => ?_⟩
  have hb : ∀ u v, ‖habPotBilin ha ha2 u v‖ ≤
      Real.sqrt C * ε * ‖habEmbedDot τ F u‖ * ‖habEmbedDot τ F.neg v‖ := by
    intro u v
    rw [habPotBilin_apply, mul_assoc]
    refine norm_le_of_enorm_sq_le (by positivity) ((hC τ hτ F _ hs u v).trans_eq ?_)
    rw [habXdot_half_eq, habXdot_half_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC0]
    ring
  obtain ⟨B, hB, hBe⟩ := exists_habBilin_ext τ F F.neg (habPotBilin ha ha2) (by positivity) hb
  exact ⟨B, hB, fun u v => (hBe u v).trans (habPotBilin_apply ha ha2 u v)⟩

end Completion

/-! ## Section 5: localized realisation `Ẋ^{1/2}_ζ → L²` (first step of the `H¹_loc` rung) -/

section Realise

/-- The squared `L²` norm of a Schwartz function. -/
theorem sq_norm_toLp_volume (g : 𝓢(R3, ℂ)) :
    ‖g.toLp 2 (volume : Measure R3)‖ ^ 2 = (∫⁻ ξ, ‖g ξ‖ₑ ^ 2).toReal := by
  rw [SchwartzMap.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top g.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

/-- `‖v‖²_{L²} ≤ ‖v‖²_{X^{1/2}_ζ}` for `τ ≥ 1` (Plancherel; the weight is `≥ τ ≥ 1`). -/
theorem lintegral_fourier_sq_le_habX {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) (v : 𝓢(R3, ℂ)) :
    ∫⁻ ξ, ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 ≤ habX τ F (1 / 2) v := by
  rw [habX, habXHat_half]
  refine lintegral_mono fun ξ => ?_
  calc ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 = 1 * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 := (one_mul _).symm
    _ ≤ _ := by
      gcongr
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal τ := ENNReal.ofReal_le_ofReal hτ
        _ ≤ _ := le_add_self

/-- **Localized realisation.** For a Schwartz `φ` there is `C` such that for every `τ ≥ 1` and
frame, `u ↦ φ u ∈ L²(ℝ³)` extends from Schwartz functions to a bounded map
`R_φ : Ẋ^{1/2}_ζ → L²(ℝ³)` with `‖R_φ‖ ≤ C`. For `ψ` in the completion, `R_φ ψ` is the function
`φψ`; Lemma 6.1 is what makes it a function at all (`|p_ζ|` vanishes on a circle). -/
theorem exists_habRealise (φ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ F : HabFrame,
      ∃ R : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3), ‖R‖ ≤ C ∧
        ∀ u, R (habEmbedDot τ F u) = (schwartzMul φ u).toLp 2 := by
  obtain ⟨C, hC0, hC⟩ := habermanLemma61 φ
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun τ hτ F => ?_⟩
  set l : 𝓢(R3, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure R3) :=
    ((toLpCLM ℂ ℂ 2 (volume : Measure R3)).comp (smulLeftCLM ℂ (⇑φ))).toLinearMap with hl
  have hlu : ∀ u, l u = (schwartzMul φ u).toLp 2 := fun u => rfl
  have hb : ∀ u, ‖l u‖ ≤ Real.sqrt C * ‖habEmbedDotL τ F u‖ := by
    intro u
    rw [hlu, habEmbedDotL_apply]
    set v := schwartzMul φ u
    have hfin := (habX_half_lt_top (by linarith : (0 : ℝ) ≤ τ) F v).ne
    have h1 : ‖v.toLp 2 (volume : Measure R3)‖ ^ 2 ≤ C * ‖habEmbedDot τ F u‖ ^ 2 := by
      rw [← Lp.norm_fourier_eq, SchwartzMap.toLp_fourier_eq, sq_norm_toLp_volume,
        sq_norm_habEmbedDot]
      have h2 := hC τ hτ F u v (schwartzMul_apply φ u)
      have hfin2 : ENNReal.ofReal C * habXdot τ F (1 / 2) u ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (habXdot_half_lt_top τ F u).ne
      calc (∫⁻ ξ, ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2).toReal ≤ (habX τ F (1 / 2) v).toReal :=
            ENNReal.toReal_mono hfin (lintegral_fourier_sq_le_habX hτ F v)
        _ ≤ (ENNReal.ofReal C * habXdot τ F (1 / 2) u).toReal := ENNReal.toReal_mono hfin2 h2
        _ = C * (habXdot τ F (1 / 2) u).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]
    have h3 : ‖v.toLp 2 (volume : Measure R3)‖ ^ 2 ≤
        (Real.sqrt C * ‖habEmbedDot τ F u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC0]; exact h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
  refine ⟨l.extendOfNorm (habEmbedDotL τ F),
    LinearMap.opNorm_extendOfNorm_le (denseRange_habEmbedDotL τ F) (Real.sqrt_nonneg C) hb,
    fun u => ?_⟩
  exact LinearMap.extendOfNorm_eq (denseRange_habEmbedDotL τ F) ⟨_, hb⟩ u

end Realise

/-! ## Section 6: the plane-wave shift between the tilde frames -/

section Shift

variable (T : HabTriple) {τ r : ℝ}

/-- `ζ̃₂ = -ζ̃₁ + 2ir e₃` on the symbol side: `p_{ζ̃₂}(l) = p_{-ζ̃₁}(l + 2r e₃)` (`k` units). -/
theorem habSym_tildeFrame₂ (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (l : R3) :
    habSym τ (tildeFrame₂ T hτ hr hr0) l =
      habSym τ (tildeFrame₁ T hτ hr hr0).neg (l + (2 * r) • T.e3) := by
  have h13 := T.inner_e1_e3
  have h23 := T.inner_e2_e3
  have h33 : inner ℝ T.e3 T.e3 = 1 := by rw [real_inner_self_eq_norm_sq, T.norm_e3]; norm_num
  have hn : ‖l + (2 * r) • T.e3‖ ^ 2 = ‖l‖ ^ 2 + 2 * (2 * r) * inner ℝ T.e3 l + (2 * r) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, T.norm_e3, inner_smul_right, real_inner_comm]
    simp only [Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hτ' : τ ≠ 0 := hτ.ne'
  simp only [habSym, tildeFrame₁, tildeFrame₂, HabFrame.neg, hn]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h13, h23, h33]
  congr 2
  · field_simp
    ring
  · congr 1
    ring


/-- The same identity for the `Ẋ` weights in `ξ` units: shift by `(r/π) e₃`. -/
theorem habWDot_tildeFrame₂ (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (ξ : R3) :
    habWDot τ (tildeFrame₂ T hτ hr hr0) ξ =
      habWDot τ (tildeFrame₁ T hτ hr hr0).neg (ξ + (r / π) • T.e3) := by
  rw [habWDot, habWDot, habSym_tildeFrame₂]
  congr 3
  simp only [freq, smul_add, smul_smul]
  congr 2
  field_simp

/-- Translation `ξ ↦ ξ + s` carries `W dξ` to `W' dξ` when `W = W' (· + s)`. -/
theorem measurePreserving_add_habWMeasure {W W' : R3 → ℝ} (s : R3)
    (h : ∀ ξ, W ξ = W' (ξ + s)) :
    MeasurePreserving (fun ξ => ξ + s) (habWMeasure W) (habWMeasure W') := by
  refine ⟨measurable_add_const s, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_add_const s) hA, habWMeasure, habWMeasure,
    withDensity_apply _ (measurable_add_const s hA), withDensity_apply _ hA,
    ← lintegral_indicator hA, ← lintegral_indicator (measurable_add_const s hA)]
  conv_rhs => rw [← lintegral_add_right_eq_self _ s]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ + s ∈ A
  · rw [indicator_of_mem hξ, indicator_of_mem (show ξ ∈ (fun ξ => ξ + s) ⁻¹' A from hξ), h]
  · rw [indicator_of_notMem hξ,
      indicator_of_notMem (show ξ ∉ (fun ξ => ξ + s) ⁻¹' A from hξ)]

/-- **The plane-wave shift.** Translation by `(r/π) e₃` on the Fourier side is a linear isometry
`Ẋ^{1/2}_{-ζ̃₁} → Ẋ^{1/2}_{ζ̃₂}` (on the `x` side: multiplication by `e^{-2ir⟨x,e₃⟩}`); with
`exists_habPotBilin_dot` at `F̃₁` it gives the multiplier pairing `Ẋ_{F̃₁} × Ẋ_{F̃₂}`. -/
def habTildeShift (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) :
    HabXDotSp τ (tildeFrame₁ T hτ hr hr0).neg →ₗᵢ[ℂ] HabXDotSp τ (tildeFrame₂ T hτ hr hr0) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun ξ => ξ + (r / π) • T.e3)
    (measurePreserving_add_habWMeasure _
      (habWDot_tildeFrame₂ T hτ hr hr0))

theorem coeFn_habTildeShift (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r)
    (g : HabXDotSp τ (tildeFrame₁ T hτ hr hr0).neg) :
    habTildeShift T hτ hr hr0 g =ᵐ[habMuDot τ (tildeFrame₂ T hτ hr hr0)]
      fun ξ => g (ξ + (r / π) • T.e3) :=
  Lp.coeFn_compMeasurePreserving _ _

end Shift

end MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
