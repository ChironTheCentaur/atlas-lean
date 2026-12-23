/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanTestDensity3D
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Haberman `W^{1,3}` Calderón (AH93), Brown step: weak product and quotient rules on `ℝ³`

Brown's identity (Haberman 2015 Lemma 7.1) rewrites the CGO solutions `v_i` of the
Schrödinger form as `u_i = γ_i^{-1/2} v_i`, solutions of the conductivity equation. For a
`W^{1,3}` conductivity `γ_i^{1/2} = g_i` has an unbounded gradient, so `u_i` has a weak gradient
only through a weak product rule and a weak chain rule for `g ↦ g⁻¹`. Both are proved here, for
`g = c₀ + g₀` with `g₀, ∇g₀ ∈ L²` (the shape of `γ^{1/2}` when `γ = 1` off a ball) and `v` in
`L²_loc` with weak gradient in `L²_loc`.

Both proofs mollify `g₀` (`ρₙ ⋆ g₀`, the #1060 mollifier `bumpSeq`), apply the known identity to
the smooth approximant, and pass to the limit in `L²`.

## Main results (0 hypotheses)

* `tendsto_lintegral_molT_sub`: the scalar `L²(ℝ³)` approximate identity `ρₙ ⋆ g₀ → g₀`.
* `tendsto_integral_mul_of_L2`: `Fₙ → f` in `L²`, `Hₙ → h` a.e. with `|Hₙ| ≤ B ∈ L²` gives
  `∫ Fₙ Hₙ → ∫ f h`.
* `hasWeakGrad_mul` (**P1**): `∇(g₀ v) = g₀ ∇v + v ∇g₀` weakly.
* `hasWeakGrad_const_add_mul`: the same for `g = c₀ + g₀`.
* `hasWeakGrad_inv` (**P2**): `∇(g⁻¹) = -g⁻² ∇g` weakly, for `g = c₀ + g₀ ≥ c > 0`.
* `hasWeakGrad_inv_mul`: `∇(g⁻¹ v) = g⁻¹ ∇v - v g⁻² ∇g` weakly (P1 + P2 combined).
* `HasWeakGrad.apply_C1` (**P3a**): a weak gradient may be tested against `C¹` compactly
  supported functions (the box tests of `H1Box3` are only `C²`, not smooth).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanBrownProduct3D

open MeasureTheory Filter Topology Metric
open scoped ENNReal Convolution

open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open Pointwise

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: `L²` limits -/

section L2Limits

open ContinuousLinearMap

/-- The unit vector `e₀`. -/
def e0 : R3 := EuclideanSpace.single 0 1

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

/-- Mollifying `g • e₀` is mollifying `g`, times `e₀`. -/
theorem molG_smul_e0 (φ : ContDiffBump (0 : R3)) (g : R3 → ℝ) (x : R3) :
    molG φ (fun y => g y • e0) x = molT φ g x • e0 := by
  simp only [molG, molT, convolution_def, lsmul_apply, smul_eq_mul, smul_smul]
  exact integral_smul_const _ _

/-- **Scalar `L²(ℝ³)` approximate identity:** `∫ |ρₙ ⋆ g - g|² → 0` for `g ∈ L²`. -/
theorem tendsto_lintegral_molT_sub {g : R3 → ℝ} (hg : MemLp g 2 volume) :
    Tendsto (fun n => ∫⁻ x, ‖molT (bumpSeq n) g x - g x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
  have hm : MemLp (fun y => g y • e0) 2 volume :=
    hg.of_le_mul (c := 1) (hg.aestronglyMeasurable.smul_const e0)
      (Eventually.of_forall fun y => by rw [norm_smul, norm_e0]; simp)
  have h := tendsto_lintegral_molG_sub (dw := fun y => g y • e0) hm
  refine h.congr fun n => lintegral_congr fun x => ?_
  rw [molG_smul_e0, ← sub_smul, eNorm_smul]
  have : ‖e0‖ₑ = 1 := by rw [← ofReal_norm, norm_e0, ENNReal.ofReal_one]
  rw [this, mul_one]

/-- The product of two `L²` functions is integrable. -/
theorem integrable_mul_of_memLp_two {f h : R3 → ℝ} (hf : MemLp f 2 volume)
    (hh : MemLp h 2 volume) : Integrable (fun x => f x * h x) volume := by
  have : MemLp (f * h) 1 volume := hf.mul hh
  exact memLp_one_iff_integrable.1 this

/-- A function with finite `∫ |f|²` is in `L²` (scalar). -/
theorem memLp_two_of_lintegral' {f : R3 → ℝ} (hm : AEStronglyMeasurable f volume)
    (h : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≠ ∞) : MemLp f 2 volume := by
  have hlt : eLpNorm f 2 volume < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h
  exact memLp_iff.2 hlt

theorem lintegral_sq_lt_top_of_memLp' {f : R3 → ℝ} (hf : MemLp f 2 volume) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≠ ∞ := by
  have h := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable] at h
  simp only [ENNReal.toReal_ofNat] at h
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl _ h

/-- **`L²`-times-dominated limit.** If `Fₙ → f` in `L²` and `Hₙ → h` a.e. with `|Hₙ| ≤ B ∈ L²`,
then `∫ Fₙ Hₙ → ∫ f h`. -/
theorem tendsto_integral_mul_of_L2 {F H : ℕ → R3 → ℝ} {f h B : R3 → ℝ}
    (hFm : ∀ n, AEStronglyMeasurable (F n) volume) (hf : MemLp f 2 volume)
    (hFl : Tendsto (fun n => ∫⁻ x, ‖F n x - f x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0))
    (hHm : ∀ n, AEStronglyMeasurable (H n) volume) (hB : MemLp B 2 volume)
    (hHB : ∀ n, ∀ᵐ x ∂volume, |H n x| ≤ B x)
    (hHl : ∀ᵐ x ∂volume, Tendsto (fun n => H n x) atTop (𝓝 (h x))) :
    Tendsto (fun n => ∫ x, F n x * H n x) atTop (𝓝 (∫ x, f x * h x)) := by
  -- `H n, h ∈ L²`
  have hHL : ∀ n, MemLp (H n) 2 volume := fun n =>
    hB.of_le_mul (c := 1) (hHm n) ((hHB n).mono fun x hx => by
      rw [Real.norm_eq_abs, one_mul]; exact hx.trans (le_abs_self _) |>.trans_eq
        (Real.norm_eq_abs _).symm)
  have hhm : AEStronglyMeasurable h volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hHm hHl
  have hhB : ∀ᵐ x ∂volume, |h x| ≤ B x := by
    have hall : ∀ᵐ x ∂volume, ∀ n, |H n x| ≤ B x := ae_all_iff.2 hHB
    filter_upwards [hall, hHl] with x hx hl
    exact le_of_tendsto' (hl.abs) hx
  have hhL : MemLp h 2 volume :=
    hB.of_le_mul (c := 1) hhm (hhB.mono fun x hx => by
      rw [Real.norm_eq_abs, one_mul]; exact hx.trans (le_abs_self _) |>.trans_eq
        (Real.norm_eq_abs _).symm)
  -- the second half: `∫ f Hₙ → ∫ f h` by dominated convergence
  have h2 : Tendsto (fun n => ∫ x, f x * H n x) atTop (𝓝 (∫ x, f x * h x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x| * B x)
      (fun n => hf.aestronglyMeasurable.mul (hHm n)) ?_ (fun n => ?_) ?_
    · have := integrable_mul_of_memLp_two hf.abs hB
      simpa using this
    · filter_upwards [hHB n] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · filter_upwards [hHl] with x hx
      exact hx.const_mul _
  -- the first half: `∫ (Fₙ - f) Hₙ → 0` by Cauchy–Schwarz
  set A := ∫⁻ x, ‖B x‖ₑ ^ (2 : ℝ)
  have hA : A ≠ ∞ := lintegral_sq_lt_top_of_memLp' hB
  have hG : ∀ n, AEStronglyMeasurable (fun x => F n x - f x) volume := fun n =>
    (hFm n).sub hf.aestronglyMeasurable
  have hfin : ∀ᶠ n in atTop, ∫⁻ x, ‖F n x - f x‖ₑ ^ (2 : ℝ) ≠ ∞ :=
    hFl.eventually (gt_mem_nhds zero_lt_one) |>.mono fun n hn => (hn.trans ENNReal.one_lt_top).ne
  have h1 : Tendsto (fun n => ∫ x, (F n x - f x) * H n x) atTop (𝓝 0) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hbound : ∀ᶠ n in atTop, edist (∫ x, (F n x - f x) * H n x) 0 ≤
        (∫⁻ x, ‖F n x - f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * A ^ (1 / (2 : ℝ)) := by
      refine Eventually.of_forall fun n => ?_
      rw [edist_zero_right]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine (lintegral_mono_ae ((hHB n).mono fun x hx => ?_)).trans
        (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
          (hG n).aemeasurable.eNorm hB.aestronglyMeasurable.aemeasurable.eNorm)
      rw [eNorm_mul, Pi.mul_apply]
      gcongr
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _))
    have hlim : Tendsto (fun n => (∫⁻ x, ‖F n x - f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        A ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (∫⁻ x, ‖F n x - f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))
          atTop (𝓝 0) := by
        have := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hFl
        rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
      have := ENNReal.Tendsto.mul_const h1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) hA))
      rwa [zero_mul] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) hbound
  -- combine
  have := h1.add h2
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hfin] with n hn
  have hmem := memLp_two_of_lintegral' (hG n) hn
  rw [← integral_add (integrable_mul_of_memLp_two hmem (hHL n))
    (integrable_mul_of_memLp_two hf (hHL n))]
  congr 1; funext x; ring

/-- A function `L²`-close to an `L²` function is eventually in `L²`. -/
theorem eventually_memLp_of_L2 {F : ℕ → R3 → ℝ} {f : R3 → ℝ}
    (hFm : ∀ n, AEStronglyMeasurable (F n) volume) (hf : MemLp f 2 volume)
    (hFl : Tendsto (fun n => ∫⁻ x, ‖F n x - f x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, MemLp (F n) 2 volume := by
  filter_upwards [hFl.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hmem := memLp_two_of_lintegral' ((hFm n).sub hf.aestronglyMeasurable)
    (hn.trans ENNReal.one_lt_top).ne
  have := hmem.add hf
  refine this.ae_eq (Eventually.of_forall fun x => ?_)
  simp

/-- Components of the mollified gradient converge in `L²`. -/
theorem tendsto_lintegral_inner_molG_sub {dg : R3 → R3} (hdg : MemLp dg 2 volume) (e : R3) :
    Tendsto (fun n => ∫⁻ x, ‖inner ℝ (molG (bumpSeq n) dg x) e - inner ℝ (dg x) e‖ₑ ^ (2 : ℝ))
      atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (tendsto_lintegral_molG_sub hdg)
    (a := ‖e‖ₑ ^ (2 : ℝ)) (Or.inr (by simp))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  rw [← inner_sub_left, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_comm]
  gcongr
  exact eNorm_inner_le_eNorm _ _

/-- A component of an `L²` vector field is in `L²`. -/
theorem memLp_inner_const {dg : R3 → R3} (hdg : MemLp dg 2 volume) (e : R3) :
    MemLp (fun x => inner ℝ (dg x) e) 2 volume :=
  hdg.of_le_mul (c := ‖e‖) (hdg.aestronglyMeasurable.inner aestronglyMeasurable_const)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm _ _)

theorem continuous_molG {dg : R3 → R3} (hdg : LocallyIntegrable dg volume) (n : ℕ) :
    Continuous (molG (bumpSeq n) dg) :=
  (bumpSeq n).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
    (bumpSeq n).continuous_normed hdg

end L2Limits

/-! ## Section 2: `L²_loc` and the weak product rule (P1) -/

section Product

/-- `f ∈ L²_loc`: every product with a continuous compactly supported cutoff is in `L²`. -/
def MemL2Loc (f : R3 → ℝ) : Prop :=
  ∀ ψ : R3 → ℝ, Continuous ψ → HasCompactSupport ψ → MemLp (fun x => f x * ψ x) 2 volume

/-- A global `L²` function is in `L²_loc`. -/
theorem MemLp.memL2Loc {f : R3 → ℝ} (hf : MemLp f 2 volume) : MemL2Loc f := by
  intro ψ hψ hψc
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  refine hf.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- `L²_loc` times a continuous compactly supported cutoff is integrable. -/
theorem MemL2Loc.integrable {f : R3 → ℝ} (hf : MemL2Loc f) {ψ : R3 → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : Integrable (fun x => f x * ψ x) volume := by
  have hK : IsCompact (tsupport ψ) := hψc
  have : IsFiniteMeasure (volume.restrict (tsupport ψ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h1 : IntegrableOn (fun x => f x * ψ x) (tsupport ψ) volume :=
    ((hf ψ hψ hψc).restrict (tsupport ψ)).integrable (by norm_num)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  exact (Function.support_mul_subset_right _ _).trans (subset_tsupport ψ)

theorem continuous_fderiv_apply {φ : R3 → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (e : R3) : Continuous fun x => fderiv ℝ φ x e :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_fderiv_apply {φ : R3 → ℝ} (hφc : HasCompactSupport φ) (e : R3) :
    HasCompactSupport fun x => fderiv ℝ φ x e :=
  hφc.fderiv_apply (𝕜 := ℝ) e

/-- **P1, the weak product rule.** For `g, ∇g ∈ L²` and `v, ∇v ∈ L²_loc`,
`∇(g v) = g ∇v + v ∇g` weakly. -/
theorem hasWeakGrad_mul {g v : R3 → ℝ} {dg dv : R3 → R3}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume) (hgw : HasWeakGrad g dg)
    (hv : MemL2Loc v) (hdv : ∀ e, MemL2Loc fun x => inner ℝ (dv x) e)
    (hvw : HasWeakGrad v dv) :
    HasWeakGrad (fun x => g x * v x) (fun x => g x • dv x + v x • dg x) := by
  intro φ hφ hφc e
  set m : ℕ → R3 → ℝ := fun n => molT (bumpSeq n) g with hm_def
  set G : ℕ → R3 → R3 := fun n => molG (bumpSeq n) dg with hG_def
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  have hdgl : LocallyIntegrable dg volume := hdg.locallyIntegrable (by norm_num)
  have hmc : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m n) := fun n => contDiff_molT _ hgl
  have hmd : ∀ n x, fderiv ℝ (m n) x e = inner ℝ (G n x) e := fun n x =>
    fderiv_molT_apply _ hgl hdgl hgw x e
  have hφ1 := continuous_fderiv_apply hφ e
  have hφ1c := hasCompactSupport_fderiv_apply hφc e
  -- the three `L²` partners
  have hH1 : MemLp (fun x => v x * φ x) 2 volume := hv φ hφ.continuous hφc
  have hH2 : MemLp (fun x => v x * fderiv ℝ φ x e) 2 volume := hv _ hφ1 hφ1c
  have hH3 : MemLp (fun x => inner ℝ (dv x) e * φ x) 2 volume := hdv e φ hφ.continuous hφc
  -- the mollified identity
  have hid : ∀ n, ∫ x, v x * (φ x * inner ℝ (G n x) e + m n x * fderiv ℝ φ x e) =
      -∫ x, m n x * (inner ℝ (dv x) e * φ x) := by
    intro n
    have h := hvw (fun x => φ x * m n x) (hφ.mul (hmc n)) hφc.mul_right e
    have hfd : ∀ x, fderiv ℝ (fun y => φ y * m n y) x e =
        φ x * inner ℝ (G n x) e + m n x * fderiv ℝ φ x e := by
      intro x
      rw [fderiv_fun_mul (hφ.differentiable (by simp) x) ((hmc n).differentiable (by simp) x)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hmd]
    simp only [hfd] at h
    rw [h]
    congr 2; funext x; ring
  -- the three limits
  have hGm : ∀ n, AEStronglyMeasurable (fun x => inner ℝ (G n x) e) volume := fun n =>
    ((continuous_molG hdgl n).inner continuous_const).aestronglyMeasurable
  have hmm : ∀ n, AEStronglyMeasurable (m n) volume := fun n =>
    (hmc n).continuous.aestronglyMeasurable
  have hGl := tendsto_lintegral_inner_molG_sub hdg e
  have hml := tendsto_lintegral_molT_sub hg
  have hdgL := memLp_inner_const hdg e
  have hA := tendsto_integral_mul_of_L2 hGm hdgL hGl (fun _ => hH1.aestronglyMeasurable)
    hH1.abs (fun _ => Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ =>
      tendsto_const_nhds)
  have hB := tendsto_integral_mul_of_L2 hmm hg hml (fun _ => hH2.aestronglyMeasurable)
    hH2.abs (fun _ => Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ =>
      tendsto_const_nhds)
  have hC := tendsto_integral_mul_of_L2 hmm hg hml (fun _ => hH3.aestronglyMeasurable)
    hH3.abs (fun _ => Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ =>
      tendsto_const_nhds)
  -- the identity in the limit
  have hlim : (∫ x, inner ℝ (dg x) e * (v x * φ x)) + ∫ x, g x * (v x * fderiv ℝ φ x e) =
      -∫ x, g x * (inner ℝ (dv x) e * φ x) := by
    refine tendsto_nhds_unique (hA.add hB) (hC.neg.congr' ?_)
    filter_upwards [eventually_memLp_of_L2 hGm hdgL hGl, eventually_memLp_of_L2 hmm hg hml]
      with n hGn hmn
    rw [← hid n, ← integral_add (integrable_mul_of_memLp_two hGn hH1)
      (integrable_mul_of_memLp_two hmn hH2)]
    congr 1; funext x; ring
  -- conclude
  have hI1 : Integrable (fun x => g x * (inner ℝ (dv x) e * φ x)) volume :=
    integrable_mul_of_memLp_two hg hH3
  have hI2 : Integrable (fun x => inner ℝ (dg x) e * (v x * φ x)) volume :=
    integrable_mul_of_memLp_two hdgL hH1
  have hR : ∫ x, inner ℝ (g x • dv x + v x • dg x) e * φ x =
      (∫ x, g x * (inner ℝ (dv x) e * φ x)) + ∫ x, inner ℝ (dg x) e * (v x * φ x) := by
    rw [← integral_add hI1 hI2]
    congr 1; funext x
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hL : ∫ x, g x * v x * fderiv ℝ φ x e = ∫ x, g x * (v x * fderiv ℝ φ x e) := by
    congr 1; funext x; ring
  rw [hL, hR]
  linarith

end Product

/-! ## Section 3: the weak quotient rule (P2) -/

section Inverse

open ContinuousLinearMap

/-- Mollification of `g` along `bumpSeq` converges a.e. -/
theorem ae_tendsto_molT {g : R3 → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n => molT (bumpSeq n) g x) atTop (𝓝 (g x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := bumpSeq) (K := 2) tendsto_bumpSeq_rOut
    (Eventually.of_forall fun n => by simp [bumpSeq]; ring_nf; rfl) hg

/-- A pointwise lower bound passes to the mollification. -/
theorem le_molT {g : R3 → ℝ} (hg : LocallyIntegrable g volume) {b : ℝ} (hb : ∀ x, b ≤ g x)
    (φ : ContDiffBump (0 : R3)) (x : R3) : b ≤ molT φ g x := by
  have hex := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
    φ.continuous_normed hg x
  have hint : Integrable (fun t => φ.normed volume t * g (x - t)) volume := by
    simpa [lsmul_apply] using hex.integrable
  rw [molT, convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  calc b = ∫ t, φ.normed volume t * b := by rw [integral_mul_const, φ.integral_normed, one_mul]
    _ ≤ ∫ t, φ.normed volume t * g (x - t) :=
      integral_mono (φ.integrable_normed.mul_const b) hint fun t =>
        mul_le_mul_of_nonneg_left (hb _) (φ.nonneg_normed t)

/-- **P2, the weak quotient rule.** For `g = c₀ + g₀` with `g₀, ∇g₀ ∈ L²` and `g ≥ c > 0`,
`∇(g⁻¹) = -g⁻² ∇g₀` weakly. -/
theorem hasWeakGrad_inv {c₀ c : ℝ} {g : R3 → ℝ} {dg : R3 → R3} (hc : 0 < c)
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume) (hgw : HasWeakGrad g dg)
    (hlow : ∀ x, c ≤ c₀ + g x) :
    HasWeakGrad (fun x => (c₀ + g x)⁻¹) (fun x => (-((c₀ + g x) ^ 2)⁻¹) • dg x) := by
  intro φ hφ hφc e
  set m : ℕ → R3 → ℝ := fun n => molT (bumpSeq n) g with hm_def
  set G : ℕ → R3 → R3 := fun n => molG (bumpSeq n) dg with hG_def
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  have hdgl : LocallyIntegrable dg volume := hdg.locallyIntegrable (by norm_num)
  have hmc : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m n) := fun n => contDiff_molT _ hgl
  have hmd : ∀ n x, fderiv ℝ (m n) x e = inner ℝ (G n x) e := fun n x =>
    fderiv_molT_apply _ hgl hdgl hgw x e
  have hmlow : ∀ n x, c ≤ c₀ + m n x := fun n x => by
    have := le_molT hgl (b := c - c₀) (fun y => by linarith [hlow y]) (bumpSeq n) x
    simp only [hm_def]; linarith
  have hpos : ∀ n x, 0 < c₀ + m n x := fun n x => hc.trans_le (hmlow n x)
  set h : ℕ → R3 → ℝ := fun n x => (c₀ + m n x)⁻¹ with hh_def
  have hhc : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h n) := fun n =>
    (contDiff_const.add (hmc n)).inv fun x => (hpos n x).ne'
  have hhd : ∀ n x, fderiv ℝ (h n) x e = -((c₀ + m n x) ^ 2)⁻¹ * inner ℝ (G n x) e := by
    intro n x
    have h1 : HasFDerivAt (fun y => c₀ + m n y) (fderiv ℝ (m n) x) x :=
      (((hmc n).differentiable (by simp) x).hasFDerivAt).const_add c₀
    have h2 : HasFDerivAt (h n) ((-((c₀ + m n x) ^ 2)⁻¹) • fderiv ℝ (m n) x) x :=
      (hasDerivAt_inv (hpos n x).ne').comp_hasFDerivAt x h1
    rw [h2.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, hmd]
  have hφ1 := continuous_fderiv_apply hφ e
  have hφ1c := hasCompactSupport_fderiv_apply hφc e
  -- integration by parts for the smooth `h n`
  have hid : ∀ n, ∫ x, h n x * fderiv ℝ φ x e =
      ∫ x, inner ℝ (G n x) e * (((c₀ + m n x) ^ 2)⁻¹ * φ x) := by
    intro n
    have hdc : Continuous fun x => fderiv ℝ (h n) x e := continuous_fderiv_apply (hhc n) e
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hdc.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (((hhc n).continuous.mul hφ1).integrable_of_hasCompactSupport hφ1c.mul_left)
      (((hhc n).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (hhc n).differentiable (by simp) x)
      (fun x _ => hφ.differentiable (by simp) x), ← integral_neg]
    congr 1; funext x; rw [hhd]; ring
  -- the left limit: dominated convergence
  have hae := ae_tendsto_molT hgl
  have hL : Tendsto (fun n => ∫ x, h n x * fderiv ℝ φ x e) atTop
      (𝓝 (∫ x, (c₀ + g x)⁻¹ * fderiv ℝ φ x e)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => c⁻¹ * |fderiv ℝ φ x e|)
      (fun n => ((hhc n).continuous.mul hφ1).aestronglyMeasurable) ?_ (fun n => ?_) ?_
    · have hc1 : HasCompactSupport fun x => |fderiv ℝ φ x e| :=
        hφ1c.comp_left (g := fun t : ℝ => |t|) abs_zero
      exact (hφ1.abs.const_mul _).integrable_of_hasCompactSupport hc1.mul_left
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos n x))]
      gcongr
      exact hmlow n x
    · filter_upwards [hae] with x hx
      have hx' : Tendsto (fun n => m n x) atTop (𝓝 (g x)) := hx
      have := ((tendsto_const_nhds (x := c₀)).add hx').inv₀ (hc.trans_le (hlow x)).ne'
      exact this.mul_const (fderiv ℝ φ x e)
  -- the right limit: `L²` times dominated
  have hφL : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hR := tendsto_integral_mul_of_L2
    (F := fun n x => inner ℝ (G n x) e) (f := fun x => inner ℝ (dg x) e)
    (H := fun n x => ((c₀ + m n x) ^ 2)⁻¹ * φ x) (h := fun x => ((c₀ + g x) ^ 2)⁻¹ * φ x)
    (B := fun x => (c ^ 2)⁻¹ * |φ x|)
    (fun n => ((continuous_molG hdgl n).inner continuous_const).aestronglyMeasurable)
    (memLp_inner_const hdg e) (tendsto_lintegral_inner_molG_sub hdg e)
    (fun n => (((continuous_const.add (hmc n).continuous).pow 2).inv₀
      (fun x => (pow_pos (hpos n x) 2).ne') |>.mul hφ.continuous).aestronglyMeasurable)
    (hφL.abs.const_mul _)
    (fun n => Eventually.of_forall fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.2 (pow_pos (hpos n x) 2))]
      gcongr
      exact hmlow n x)
    (by
      filter_upwards [hae] with x hx
      exact (((tendsto_const_nhds.add hx).pow 2).inv₀
        (pow_pos (hc.trans_le (hlow x)) 2).ne').mul_const _)
  have hlim := tendsto_nhds_unique hL (hR.congr fun n => (hid n).symm)
  rw [hlim, ← integral_neg]
  congr 1; funext x
  rw [real_inner_smul_left]; ring

end Inverse

/-! ## Section 4: combined rules for `g = c₀ + g₀` -/

section Combined

/-- `∫ ∂_e φ = 0` for a test function `φ`. -/
theorem integral_fderiv_apply_eq_zero {φ : R3 → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (e : R3) : ∫ x, fderiv ℝ φ x e = 0 := by
  have hφ1 := continuous_fderiv_apply hφ e
  have hφ1c := hasCompactSupport_fderiv_apply hφc e
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : R3 => (1 : ℝ)) (g := φ) (v := e)
    (by simp) (by simpa using hφ1.integrable_of_hasCompactSupport hφ1c)
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hφc)
    (fun x _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
  simpa using h

/-- P1 for `g = c₀ + g₀`: `∇((c₀ + g₀) v) = (c₀ + g₀) ∇v + v ∇g₀` weakly. -/
theorem hasWeakGrad_const_add_mul (c₀ : ℝ) {g v : R3 → ℝ} {dg dv : R3 → R3}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume) (hgw : HasWeakGrad g dg)
    (hv : MemL2Loc v) (hdv : ∀ e, MemL2Loc fun x => inner ℝ (dv x) e)
    (hvw : HasWeakGrad v dv) :
    HasWeakGrad (fun x => (c₀ + g x) * v x) (fun x => (c₀ + g x) • dv x + v x • dg x) := by
  intro φ hφ hφc e
  have h1 := hasWeakGrad_mul hg hdg hgw hv hdv hvw φ hφ hφc e
  have h2 := hvw φ hφ hφc e
  have hφ1 := continuous_fderiv_apply hφ e
  have hφ1c := hasCompactSupport_fderiv_apply hφc e
  have I1 : Integrable (fun x => v x * fderiv ℝ φ x e) volume := hv.integrable hφ1 hφ1c
  have I2 : Integrable (fun x => g x * v x * fderiv ℝ φ x e) volume := by
    have := integrable_mul_of_memLp_two hg (hv _ hφ1 hφ1c)
    refine this.congr (Eventually.of_forall fun x => ?_); simp only; ring
  have I3 : Integrable (fun x => inner ℝ (dv x) e * φ x) volume :=
    (hdv e).integrable hφ.continuous hφc
  have I4 : Integrable (fun x => inner ℝ (g x • dv x + v x • dg x) e * φ x) volume := by
    have := (integrable_mul_of_memLp_two hg (hdv e φ hφ.continuous hφc)).add
      (integrable_mul_of_memLp_two (memLp_inner_const hdg e) (hv φ hφ.continuous hφc))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, inner_add_left, real_inner_smul_left]; ring
  have hL : ∫ x, (c₀ + g x) * v x * fderiv ℝ φ x e =
      c₀ * (∫ x, v x * fderiv ℝ φ x e) + ∫ x, g x * v x * fderiv ℝ φ x e := by
    rw [← integral_const_mul, ← integral_add (I1.const_mul c₀) I2]
    congr 1; funext x; ring
  have hR : ∫ x, inner ℝ ((c₀ + g x) • dv x + v x • dg x) e * φ x =
      c₀ * (∫ x, inner ℝ (dv x) e * φ x) +
        ∫ x, inner ℝ (g x • dv x + v x • dg x) e * φ x := by
    rw [← integral_const_mul, ← integral_add (I3.const_mul c₀) I4]
    congr 1; funext x
    simp only [inner_add_left, real_inner_smul_left]; ring
  rw [hL, hR, h1, h2]
  ring

/-- The bounded factor `g⁻¹ - c₀⁻¹` of `(c₀ + g)⁻¹` is in `L²` (`c₀ ≠ 0`, `c₀ + g ≥ c > 0`). -/
theorem memLp_inv_sub {c₀ c : ℝ} {g : R3 → ℝ} (hc₀ : c₀ ≠ 0) (hc : 0 < c)
    (hg : MemLp g 2 volume) (hlow : ∀ x, c ≤ c₀ + g x) :
    MemLp (fun x => (c₀ + g x)⁻¹ - c₀⁻¹) 2 volume := by
  refine hg.of_le_mul (c := (|c₀| * c)⁻¹)
    (((aestronglyMeasurable_const.add hg.aestronglyMeasurable).inv₀).sub
      aestronglyMeasurable_const) (Eventually.of_forall fun x => ?_)
  have hp : 0 < c₀ + g x := hc.trans_le (hlow x)
  have heq : (c₀ + g x)⁻¹ - c₀⁻¹ = -g x / (c₀ * (c₀ + g x)) := by
    field_simp; ring
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos hp,
    div_eq_inv_mul, mul_comm (|c₀| * c)⁻¹]
  rw [mul_comm]
  gcongr
  exact hlow x

/-- **P1 + P2.** For `g = c₀ + g₀` (`g₀, ∇g₀ ∈ L²`, `c₀ ≠ 0`, `g ≥ c > 0`) and `v, ∇v ∈ L²_loc`:
`∇(g⁻¹ v) = g⁻¹ ∇v - v g⁻² ∇g₀` weakly. This is the regularity of Brown's `u = γ^{-1/2} v`. -/
theorem hasWeakGrad_inv_mul {c₀ c : ℝ} {g v : R3 → ℝ} {dg dv : R3 → R3} (hc₀ : c₀ ≠ 0)
    (hc : 0 < c) (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume) (hgw : HasWeakGrad g dg)
    (hlow : ∀ x, c ≤ c₀ + g x)
    (hv : MemL2Loc v) (hdv : ∀ e, MemL2Loc fun x => inner ℝ (dv x) e)
    (hvw : HasWeakGrad v dv) :
    HasWeakGrad (fun x => (c₀ + g x)⁻¹ * v x)
      (fun x => (c₀ + g x)⁻¹ • dv x - (v x * ((c₀ + g x) ^ 2)⁻¹) • dg x) := by
  set k : R3 → ℝ := fun x => (c₀ + g x)⁻¹ - c₀⁻¹ with hk_def
  set dk : R3 → R3 := fun x => (-((c₀ + g x) ^ 2)⁻¹) • dg x with hdk_def
  have hkL : MemLp k 2 volume := memLp_inv_sub hc₀ hc hg hlow
  have hdkL : MemLp dk 2 volume := by
    refine hdg.of_le_mul (c := (c ^ 2)⁻¹)
      (((((aestronglyMeasurable_const.add hg.aestronglyMeasurable).pow 2).inv₀).neg).smul
        hdg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    have hp : 0 < c₀ + g x := hc.trans_le (hlow x)
    rw [hdk_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    gcongr
    exact hlow x
  have hkw : HasWeakGrad k dk := by
    intro φ hφ hφc e
    have h := hasWeakGrad_inv hc hg hdg hgw hlow φ hφ hφc e
    have hφ1 := continuous_fderiv_apply hφ e
    have hφ1c := hasCompactSupport_fderiv_apply hφc e
    have hI : Integrable (fun x => (c₀ + g x)⁻¹ * fderiv ℝ φ x e) volume := by
      refine (hφ1.integrable_of_hasCompactSupport hφ1c).bdd_mul (c := c⁻¹)
        (aestronglyMeasurable_const.add hg.aestronglyMeasurable).inv₀
        (Eventually.of_forall fun x => ?_)
      have hp : 0 < c₀ + g x := hc.trans_le (hlow x)
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
      exact inv_anti₀ hc (hlow x)
    have hJ : Integrable (fun x => c₀⁻¹ * fderiv ℝ φ x e) volume :=
      (hφ1.integrable_of_hasCompactSupport hφ1c).const_mul _
    have : ∫ x, k x * fderiv ℝ φ x e =
        (∫ x, (c₀ + g x)⁻¹ * fderiv ℝ φ x e) - ∫ x, c₀⁻¹ * fderiv ℝ φ x e := by
      rw [← integral_sub hI hJ]; congr 1; funext x; simp only [hk_def]; ring
    rw [this, integral_const_mul, integral_fderiv_apply_eq_zero hφ hφc e, mul_zero, sub_zero, h]
  have hmain := hasWeakGrad_const_add_mul c₀⁻¹ hkL hdkL hkw hv hdv hvw
  have hf : (fun x => (c₀⁻¹ + k x) * v x) = fun x => (c₀ + g x)⁻¹ * v x := by
    funext x; simp only [hk_def]; ring
  have hd : (fun x => (c₀⁻¹ + k x) • dv x + v x • dk x) =
      fun x => (c₀ + g x)⁻¹ • dv x - (v x * ((c₀ + g x) ^ 2)⁻¹) • dg x := by
    funext x; simp only [hk_def, hdk_def, smul_smul]
    rw [mul_neg, neg_smul, ← sub_eq_add_neg]; congr 2; ring
  rw [hf, hd] at hmain
  exact hmain

end Combined

/-! ## Section 5: weak gradients tested against `C¹` compactly supported functions (P3a) -/

section C1Tests

open ContinuousLinearMap

theorem norm_molG_le {w : R3 → R3} {M : ℝ} (hM : ∀ y, ‖w y‖ ≤ M) (φ : ContDiffBump (0 : R3))
    (x : R3) : ‖molG φ w x‖ ≤ M := by
  rw [molG, convolution_def]
  refine (norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const M)
    (Eventually.of_forall fun t => ?_)).trans ?_
  · simp only [lsmul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hM _) (φ.nonneg_normed t)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

theorem abs_molT_le {w : R3 → ℝ} {M : ℝ} (hM : ∀ y, |w y| ≤ M) (φ : ContDiffBump (0 : R3))
    (x : R3) : |molT φ w x| ≤ M := by
  rw [← Real.norm_eq_abs, molT, convolution_def]
  refine (norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const M)
    (Eventually.of_forall fun t => ?_)).trans ?_
  · simp only [lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (φ.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hM _) (φ.nonneg_normed t)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

theorem bumpSeq_rOut_le_one (n : ℕ) : (bumpSeq n).rOut ≤ 1 := by
  show 2 / ((n : ℝ) + 2) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

theorem support_molT_subset (w : R3 → ℝ) (n : ℕ) :
    Function.support (molT (bumpSeq n) w) ⊆ closedBall (0 : R3) 1 + tsupport w := by
  unfold molT
  refine (support_convolution_subset (lsmul ℝ ℝ)).trans ?_
  rw [ContDiffBump.support_normed_eq]
  exact Set.add_subset_add (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (bumpSeq_rOut_le_one n))) (subset_tsupport w)

/-- A `C¹` compactly supported function has its gradient as weak gradient. -/
theorem hasWeakGrad_of_C1 {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    HasWeakGrad φ (gradient φ) := by
  intro g hg hgc v
  have hd : ∀ x, fderiv ℝ φ x v = inner ℝ (gradient φ x) v := fun x =>
    InnerProductSpace.toDual_symm_apply.symm
  have hφ1 : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg1 := continuous_fderiv_apply hg v
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    ((hφ1.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    ((hφ.continuous.mul hg1).integrable_of_hasCompactSupport hφc.mul_right)
    ((hφ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (fun x _ => hφ.differentiable one_ne_zero x) (fun x _ => hg.differentiable (by simp) x)]
  simp only [hd]

/-- **P3a.** A weak gradient may be tested against `C¹` compactly supported functions. -/
theorem HasWeakGrad.apply_C1 {f : R3 → ℝ} {a : R3 → R3} (hf : LocallyIntegrable f volume)
    (h : HasWeakGrad f a) (ha : LocallyIntegrable a volume) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (e : R3) :
    ∫ x, f x * fderiv ℝ φ x e = -∫ x, inner ℝ (a x) e * φ x := by
  set φn : ℕ → R3 → ℝ := fun n => molT (bumpSeq n) φ with hφn
  have hφl : LocallyIntegrable φ volume := hφ.continuous.locallyIntegrable (μ := volume)
  have hdφ : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hw := hasWeakGrad_of_C1 hφ hφc
  have hsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φn n) := fun n => contDiff_molT _ hφl
  have hfd : ∀ n x, fderiv ℝ (φn n) x e = inner ℝ (molG (bumpSeq n) (gradient φ) x) e :=
    fun n x => fderiv_molT_apply _ hφl hdφ.locallyIntegrable hw x e
  set K : Set R3 := closedBall (0 : R3) 1 + tsupport φ with hK_def
  have hK : IsCompact K := (isCompact_closedBall 0 1).add hφc
  have hts : ∀ n, tsupport (φn n) ⊆ K := fun n =>
    closure_minimal (support_molT_subset φ n) hK.isClosed
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hgc : HasCompactSupport (gradient φ) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ R3).symm) (map_zero _)
  obtain ⟨Cd, hCd⟩ := hdφ.bounded_above_of_compact_support hgc
  have hfK : IntegrableOn f K volume := hf.integrableOn_isCompact hK
  have haK : IntegrableOn (fun x => inner ℝ (a x) e) K volume :=
    (ha.integrableOn_isCompact hK).inner_const e
  -- left side
  have hL : Tendsto (fun n => ∫ x, f x * fderiv ℝ (φn n) x e) atTop
      (𝓝 (∫ x, f x * fderiv ℝ φ x e)) := by
    refine tendsto_integral_of_dominated_convergence
      (K.indicator fun x => ‖f x‖ * (Cd * ‖e‖)) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact hf.aestronglyMeasurable.mul (continuous_fderiv_apply (hsm n) e).aestronglyMeasurable
    · exact (show IntegrableOn (fun x => ‖f x‖ * (Cd * ‖e‖)) K volume from
        hfK.norm.mul_const _).integrable_indicator hK.measurableSet
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, norm_mul, hfd]
        gcongr
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_molG_le hCd _ _) (norm_nonneg _))
      · have h0 : fderiv ℝ (φn n) x = 0 := by
          by_contra hne
          exact hx (hts n (support_fderiv_subset ℝ hne))
        simp [Set.indicator_of_notMem hx, h0]
    · refine Eventually.of_forall fun x => ?_
      have hc := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
        tendsto_bumpSeq_rOut hdφ x
      have h2 := hc.inner (𝕜 := ℝ) (tendsto_const_nhds (x := e))
      have hgx : inner ℝ (gradient φ x) e = fderiv ℝ φ x e :=
        InnerProductSpace.toDual_symm_apply
      rw [hgx] at h2
      have : Tendsto (fun n => fderiv ℝ (φn n) x e) atTop (𝓝 (fderiv ℝ φ x e)) := by
        simp only [hfd]; exact h2
      exact this.const_mul _
  -- right side
  have hR : Tendsto (fun n => ∫ x, inner ℝ (a x) e * φn n x) atTop
      (𝓝 (∫ x, inner ℝ (a x) e * φ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (K.indicator fun x => ‖inner ℝ (a x) e‖ * Cφ) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (ha.aestronglyMeasurable.inner aestronglyMeasurable_const).mul
        (hsm n).continuous.aestronglyMeasurable
    · exact (show IntegrableOn (fun x => ‖inner ℝ (a x) e‖ * Cφ) K volume from
        haK.norm.mul_const _).integrable_indicator hK.measurableSet
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, norm_mul]
        gcongr
        rw [Real.norm_eq_abs]
        exact abs_molT_le (fun y => by rw [← Real.norm_eq_abs]; exact hCφ y) _ _
      · have h0 : φn n x = 0 := by
          by_contra hne
          exact hx (support_molT_subset φ n hne)
        simp [Set.indicator_of_notMem hx, h0]
    · refine Eventually.of_forall fun x => ?_
      exact (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
        tendsto_bumpSeq_rOut hφ.continuous x).const_mul _
  have hid : ∀ n, ∫ x, f x * fderiv ℝ (φn n) x e = -∫ x, inner ℝ (a x) e * φn n x := fun n =>
    h (φn n) (hsm n) (hasCompactSupport_molT _ hφc) e
  exact tendsto_nhds_unique hL (hR.neg.congr fun n => (hid n).symm)

end C1Tests

/-! ## Section 6: the `L²_loc` Brown interface and weak tests of the equation (P3b) -/

section WeakTests

open ContinuousLinearMap
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open Real

/-- A vector field in `L²_loc`. -/
def MemL2LocV (w : R3 → R3) : Prop :=
  ∀ ψ : R3 → ℝ, Continuous ψ → HasCompactSupport ψ → MemLp (fun x => ψ x • w x) 2 volume

/-- A real weak solution of `Δv = q_a v` with `v, ∇v, v a ∈ L²_loc`. Haberman's CGO solutions
have this from `H¹ ⊂ L⁶` and `a ∈ L³`. -/
def HabWeakSolL2 (a : R3 → R3) (v : R3 → ℝ) (dv : R3 → R3) : Prop :=
  HabWeakSolR a v dv ∧ MemL2Loc v ∧ MemL2LocV dv ∧ MemL2LocV fun x => v x • a x

/-- `HabBrownPair` with both solutions in `HabWeakSolL2`. -/
def HabBrownPairL2 (a₁ a₂ : R3 → R3) (v₁ : R3 → ℝ) (dv₁ : R3 → R3) (v₂ : R3 → ℝ)
    (dv₂ : R3 → R3) : Prop :=
  HabBrownPair a₁ a₂ v₁ dv₁ v₂ dv₂ ∧ HabWeakSolL2 a₁ v₁ dv₁ ∧ HabWeakSolL2 a₂ v₂ dv₂

/-- **Brown's identity on `L²_loc` solution pairs** (the form the box data can prove). -/
def HabermanBrownIdentityL2 (a₁ a₂ : R3 → R3) : Prop :=
  ∀ v₁ dv₁ v₂ dv₂, HabBrownPairL2 a₁ a₂ v₁ dv₁ v₂ dv₂ → habBrownGap a₁ a₂ v₁ dv₁ v₂ dv₂ = 0

/-- The `#1060` identity implies the `L²_loc` one. -/
theorem habermanBrownIdentityL2_of_R {a₁ a₂ : R3 → R3} (h : HabermanBrownIdentityR a₁ a₂) :
    HabermanBrownIdentityL2 a₁ a₂ := fun _ _ _ _ hp => h _ _ _ _ hp.1

theorem support_molG_subset (w : R3 → R3) (n : ℕ) :
    Function.support (molG (bumpSeq n) w) ⊆ closedBall (0 : R3) 1 + tsupport w := by
  unfold molG
  refine (support_convolution_subset (lsmul ℝ ℝ)).trans ?_
  rw [ContDiffBump.support_normed_eq]
  exact Set.add_subset_add (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (bumpSeq_rOut_le_one n))) (subset_tsupport w)

theorem tsupport_subset_closedBall_add (s : Set R3) : s ⊆ closedBall (0 : R3) 1 + s :=
  fun x hx => by
    have := Set.add_mem_add (mem_closedBall_self (x := (0 : R3)) zero_le_one) hx
    simpa using this

/-- A continuous compactly supported cutoff equal to `1` on a compact set. -/
theorem exists_cutoff {K : Set R3} (hK : IsCompact K) :
    ∃ χ : R3 → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : R3)
  let b : ContDiffBump (0 : R3) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  refine ⟨b, b.continuous, b.hasCompactSupport, fun x hx => b.one_of_mem_closedBall ?_⟩
  exact closedBall_subset_closedBall (le_max_left _ _) (hR hx)

/-- Dominated convergence for `∫ F (ρₙ ⋆ φ)`, `F ∈ L¹_loc`, `φ` bounded compactly supported. -/
theorem tendsto_integral_mul_molT {F φ : R3 → ℝ} (hF : LocallyIntegrable F volume)
    (hφi : Integrable φ volume) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (hφc : HasCompactSupport φ) :
    (∀ n, Integrable (fun x => F x * molT (bumpSeq n) φ x) volume) ∧
      Integrable (fun x => F x * φ x) volume ∧
      Tendsto (fun n => ∫ x, F x * molT (bumpSeq n) φ x) atTop (𝓝 (∫ x, F x * φ x)) := by
  set K : Set R3 := closedBall (0 : R3) 1 + tsupport φ
  have hK : IsCompact K := (isCompact_closedBall 0 1).add hφc
  have hbd : Integrable (K.indicator fun x => ‖F x‖ * M) volume :=
    (show IntegrableOn (fun x => ‖F x‖ * M) K volume from
      (hF.integrableOn_isCompact hK).norm.mul_const _).integrable_indicator hK.measurableSet
  have hφl : LocallyIntegrable φ volume := hφi.locallyIntegrable
  have hle : ∀ n x, ‖F x * molT (bumpSeq n) φ x‖ ≤ K.indicator (fun x => ‖F x‖ * M) x := by
    intro n x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_eq_abs (molT _ _ _)]
      exact mul_le_mul_of_nonneg_left (abs_molT_le hM _ _) (norm_nonneg _)
    · have h0 : molT (bumpSeq n) φ x = 0 := by
        by_contra hne; exact hx (support_molT_subset φ n hne)
      simp [Set.indicator_of_notMem hx, h0]
  have hle0 : ∀ x, ‖F x * φ x‖ ≤ K.indicator (fun x => ‖F x‖ * M) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_eq_abs (φ x)]
      exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (tsupport_subset_closedBall_add _ h)
      simp [Set.indicator_of_notMem hx, h0]
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => F x * molT (bumpSeq n) φ x) volume :=
    fun n => hF.aestronglyMeasurable.mul (contDiff_molT _ hφl).continuous.aestronglyMeasurable
  refine ⟨fun n => hbd.mono' (hmeas n) (Eventually.of_forall (hle n)),
    hbd.mono' (hF.aestronglyMeasurable.mul hφi.aestronglyMeasurable)
      (Eventually.of_forall hle0), ?_⟩
  refine tendsto_integral_of_dominated_convergence _ hmeas hbd
    (fun n => Eventually.of_forall (hle n)) ?_
  filter_upwards [ae_tendsto_molT hφl] with x hx
  exact hx.const_mul _

theorem gradient_molT {φ : R3 → ℝ} {dφ : R3 → R3} (hφl : LocallyIntegrable φ volume)
    (hdφl : LocallyIntegrable dφ volume) (hw : HasWeakGrad φ dφ) (n : ℕ) (x : R3) :
    gradient (molT (bumpSeq n) φ) x = molG (bumpSeq n) dφ x := by
  refine ext_inner_right ℝ fun e => ?_
  rw [show inner ℝ (gradient (molT (bumpSeq n) φ) x) e = fderiv ℝ (molT (bumpSeq n) φ) x e from
    InnerProductSpace.toDual_symm_apply]
  exact fderiv_molT_apply _ hφl hdφl hw x e

/-- **P3b.** The weak equation of `HabWeakSolR` holds for every bounded, integrable, compactly
supported test `φ` with a compactly supported weak gradient `dφ ∈ L²`, once `∇v, v a ∈ L²_loc`. -/
theorem HabWeakSolR.apply_weak {a : R3 → R3} {v : R3 → ℝ} {dv : R3 → R3}
    (hs : HabWeakSolR a v dv) (hdv2 : MemL2LocV dv) (hva : MemL2LocV fun x => v x • a x)
    {φ : R3 → ℝ} {dφ : R3 → R3} (hφi : Integrable φ volume) {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (hφc : HasCompactSupport φ) (hdφ : MemLp dφ 2 volume) (hdφc : HasCompactSupport dφ)
    (hw : HasWeakGrad φ dφ) :
    ∫ x, (inner ℝ (dv x) (dφ x) +
      (‖a x‖ ^ 2 * (v x * φ x) - inner ℝ (φ x • dv x + v x • dφ x) (a x))) = 0 := by
  obtain ⟨-, -, -, -, haa, hdva, -, -, heq⟩ := hs
  have hφl : LocallyIntegrable φ volume := hφi.locallyIntegrable
  have hdφl : LocallyIntegrable dφ volume := hdφ.locallyIntegrable (by norm_num)
  set K : Set R3 := closedBall (0 : R3) 1 + tsupport dφ with hK_def
  have hK : IsCompact K := (isCompact_closedBall 0 1).add hdφc
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff hK
  set A : R3 → R3 := fun x => χ x • dv x
  set B : R3 → R3 := fun x => χ x • (v x • a x)
  have hA : MemLp A 2 volume := hdv2 χ hχ hχc
  have hB : MemLp B 2 volume := hva χ hχ hχc
  -- the vector pieces see only `K`
  have hGK : ∀ n x, x ∉ K → molG (bumpSeq n) dφ x = 0 := fun n x hx => by
    by_contra hne; exact hx (support_molG_subset dφ n hne)
  have hdK : ∀ x, x ∉ K → dφ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_subset_closedBall_add _ h)
  have hptA : ∀ (w : R3 → R3), (∀ x, x ∉ K → w x = 0) → ∀ x,
      inner ℝ (dv x) (w x) = inner ℝ (w x) (A x) := by
    intro w hw0 x
    by_cases hx : x ∈ K
    · simp only [A, hχK x hx, one_smul]; exact real_inner_comm _ _
    · simp [hw0 x hx]
  have hptB : ∀ (w : R3 → R3), (∀ x, x ∉ K → w x = 0) → ∀ x,
      inner ℝ (v x • w x) (a x) = inner ℝ (w x) (B x) := by
    intro w hw0 x
    by_cases hx : x ∈ K
    · simp only [B, hχK x hx, one_smul, real_inner_smul_left, real_inner_smul_right]
    · simp [hw0 x hx]
  have hsplit : ∀ (ψ : R3 → ℝ) (w : R3 → R3), (∀ x, x ∉ K → w x = 0) →
      Integrable (fun x => inner ℝ (w x) (A x)) volume →
      Integrable (fun x => ‖a x‖ ^ 2 * v x * ψ x) volume →
      Integrable (fun x => inner ℝ (dv x) (a x) * ψ x) volume →
      Integrable (fun x => inner ℝ (w x) (B x)) volume →
      ∫ x, (inner ℝ (dv x) (w x) +
        (‖a x‖ ^ 2 * (v x * ψ x) - inner ℝ (ψ x • dv x + v x • w x) (a x))) =
      (∫ x, inner ℝ (w x) (A x)) + (∫ x, ‖a x‖ ^ 2 * v x * ψ x) -
        (∫ x, inner ℝ (dv x) (a x) * ψ x) - ∫ x, inner ℝ (w x) (B x) := by
    intro ψ w hw0 h1 h2 h3 h4
    calc ∫ x, (inner ℝ (dv x) (w x) +
          (‖a x‖ ^ 2 * (v x * ψ x) - inner ℝ (ψ x • dv x + v x • w x) (a x)))
        = ∫ x, (inner ℝ (w x) (A x) + ‖a x‖ ^ 2 * v x * ψ x -
            inner ℝ (dv x) (a x) * ψ x - inner ℝ (w x) (B x)) := by
          congr 1; funext x
          rw [inner_add_left, hptB w hw0 x, ← hptA w hw0 x, real_inner_smul_left]; ring
      _ = _ := by
          have h12 : Integrable (fun x => inner ℝ (w x) (A x) + ‖a x‖ ^ 2 * v x * ψ x) volume :=
            h1.add h2
          have h123 : Integrable (fun x => inner ℝ (w x) (A x) + ‖a x‖ ^ 2 * v x * ψ x -
              inner ℝ (dv x) (a x) * ψ x) volume := h12.sub h3
          rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2]
  -- the scalar limits
  obtain ⟨hI2n, hI2, hL2⟩ := tendsto_integral_mul_molT haa hφi hM hφc
  obtain ⟨hI3n, hI3, hL3⟩ := tendsto_integral_mul_molT hdva hφi hM hφc
  have hL1 := tendsto_integral_inner_molG hA hdφ
  have hL4 := tendsto_integral_inner_molG hB hdφ
  -- the identity for the mollified tests
  have hid : ∀ᶠ n in atTop, (∫ x, inner ℝ (molG (bumpSeq n) dφ x) (A x)) +
      (∫ x, ‖a x‖ ^ 2 * v x * molT (bumpSeq n) φ x) -
      (∫ x, inner ℝ (dv x) (a x) * molT (bumpSeq n) φ x) -
      (∫ x, inner ℝ (molG (bumpSeq n) dφ x) (B x)) = 0 := by
    filter_upwards [eventually_memLp_molG hdφ] with n hn
    have h := heq (molT (bumpSeq n) φ) (contDiff_molT _ hφl) (hasCompactSupport_molT _ hφc)
    simp only [gradient_molT hφl hdφl hw n] at h
    rw [hsplit _ _ (hGK n) (integrable_inner_of_memLp hn hA)
      ((hI2n n).congr (Eventually.of_forall fun x => by ring)) (hI3n n)
      (integrable_inner_of_memLp hn hB)] at h
    rw [← h]
  have hlim := (((hL1.add hL2).sub hL3).sub hL4)
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hid.mono fun n hn => hn.symm))
  rw [hsplit φ dφ hdK (integrable_inner_of_memLp hdφ hA)
    (hI2.congr (Eventually.of_forall fun x => by ring)) hI3
    (integrable_inner_of_memLp hdφ hB)]
  rw [← h0]

/-- Complex form of the `L²_loc` Brown identity (as `habBrownGapC_eq_zero`). -/
theorem habBrownGapC_eq_zero_L2 {a₁ a₂ : R3 → R3} (hB : HabermanBrownIdentityL2 a₁ a₂)
    {v₁r v₁i v₂r v₂i : R3 → ℝ} {dv₁r dv₁i dv₂r dv₂i : R3 → R3}
    (h₁ : HabBrownPairL2 a₁ a₂ v₁r dv₁r v₂r dv₂r) (h₂ : HabBrownPairL2 a₁ a₂ v₁i dv₁i v₂i dv₂i)
    (h₃ : HabBrownPairL2 a₁ a₂ v₁r dv₁r v₂i dv₂i) (h₄ : HabBrownPairL2 a₁ a₂ v₁i dv₁i v₂r dv₂r) :
    habBrownGapC a₁ a₂ v₁r dv₁r v₁i dv₁i v₂r dv₂r v₂i dv₂i = 0 := by
  simp [habBrownGapC, hB _ _ _ _ h₁, hB _ _ _ _ h₂, hB _ _ _ _ h₃, hB _ _ _ _ h₄]

/-- **The CGO piece on `L²_loc` solutions** (target of the CGO thread): `HabermanCGOSolutions`
with every real solution pair in `HabBrownPairL2`. -/
structure HabermanCGOSolutionsL2 (a₁ a₂ : R3 → R3) : Prop where
  sol : ∀ ρ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ r ε : ℝ) (T : HabTriple) (hτ : 1 ≤ τ) (hr0 : 0 ≤ r)
    (hr : r ≤ τ), r ≤ ρ → 0 < ε →
    HabSmallAt τ (tildeFrame₁ T (by linarith) hr hr0) a₁ a₂ ε →
    HabSmallAt τ (tildeFrame₂ T (by linarith) hr hr0) a₁ a₂ ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (T₁ T₂ : E →L[ℂ] E) (f₁ f₂ : E) (L₁ L₂ : E →L[ℂ] ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ),
      ‖T₁‖ ≤ C * ε ∧ ‖T₂‖ ≤ C * ε ∧ ‖f₁‖ ≤ C * ε ∧ ‖f₂‖ ≤ C * ε ∧
      ‖L₁‖ ≤ C * ε ∧ ‖L₂‖ ≤ C * ε ∧ ‖B‖ ≤ C * ε ∧
      ∀ ψ₁ ψ₂ : E, ψ₁ = f₁ + T₁ ψ₁ → ψ₂ = f₂ + T₂ ψ₂ →
        ∃ (v₁r v₁i v₂r v₂i : R3 → ℝ) (dv₁r dv₁i dv₂r dv₂i : R3 → R3),
          HabBrownPairL2 a₁ a₂ v₁r dv₁r v₂r dv₂r ∧ HabBrownPairL2 a₁ a₂ v₁i dv₁i v₂i dv₂i ∧
          HabBrownPairL2 a₁ a₂ v₁r dv₁r v₂i dv₂i ∧ HabBrownPairL2 a₁ a₂ v₁i dv₁i v₂r dv₂r ∧
          habBrownGapC a₁ a₂ v₁r dv₁r v₁i dv₁i v₂r dv₂r v₂i dv₂i =
            habPotHat a₁ (-(r / π) • T.e3) - habPotHat a₂ (-(r / π) • T.e3) +
              L₁ ψ₁ + L₂ ψ₂ + B ψ₁ ψ₂

/-- `HabermanCGOModel` from the `L²_loc` Brown identity and the `L²_loc` CGO piece (proof as
`habermanCGOModel_of_brown`). -/
theorem habermanCGOModel_of_brownL2 {a₁ a₂ : R3 → R3} (hS : HabermanCGOSolutionsL2 a₁ a₂)
    (hB : HabermanBrownIdentityL2 a₁ a₂) : HabermanCGOModel a₁ a₂ := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨C, hC, hsol⟩ := hS.sol (π * ρ)
  -- the loss from Lemma 6.3 is `1 + 20 π ρ`
  refine ⟨C * (1 + 10 * (2 * (π * |ρ|))), by positivity,
    fun τ F k ε hε hk hτρ hk1 hk2 hsmall => ?_⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg k).trans hk
  have hτ1 : 1 ≤ τ := by linarith
  obtain ⟨T, hTF, hkT⟩ := exists_habTriple_of_perp F hk1 hk2
  subst hTF
  set r := π * ‖k‖ with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hrρ : r ≤ π * ρ := by
    simp only [hr_def]; exact mul_le_mul_of_nonneg_left hk Real.pi_pos.le
  have hπ4 : π * ρ ≤ 4 * ρ := by nlinarith [Real.pi_le_four]
  have hrτ : r ≤ τ := by linarith
  obtain ⟨hs₁, hs₂⟩ := habSmallAt_tilde T hτ1 hrτ hr0 hsmall
  set ε' := ε * (1 + 10 * (2 * r))
  have hε' : 0 < ε' := by positivity
  obtain ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4', h5, h6, h7, hid⟩ :=
    hsol τ r ε' T hτ1 hr0 hrτ hrρ hε' hs₁ hs₂
  have hCε : C * ε' ≤ C * (1 + 10 * (2 * (π * |ρ|))) * ε := by
    rw [abs_of_nonneg hρ0]
    have : ε' ≤ ε * (1 + 10 * (2 * (π * ρ))) := by
      simp only [ε']; nlinarith [hrρ, hε]
    nlinarith
  refine ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1.trans hCε, h2.trans hCε, h3.trans hCε,
    h4'.trans hCε, h5.trans hCε, h6.trans hCε, h7.trans hCε, fun ψ₁ ψ₂ hψ₁ hψ₂ => ?_⟩
  obtain ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁, p₂, p₃, p₄, hgap⟩ := hid ψ₁ ψ₂ hψ₁ hψ₂
  rw [habBrownGapC_eq_zero_L2 hB p₁ p₂ p₃ p₄, ← hkT] at hgap
  exact hgap.symm

/-- The `L²_loc` CGO piece gives the `#1060` one. -/
theorem habermanCGOSolutions_of_L2 {a₁ a₂ : R3 → R3} (hS : HabermanCGOSolutionsL2 a₁ a₂) :
    HabermanCGOSolutions a₁ a₂ := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨C, hC, hsol⟩ := hS.sol ρ
  refine ⟨C, hC, fun τ r ε T hτ hr0 hr hrρ hε hs₁ hs₂ => ?_⟩
  obtain ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4, h5, h6, h7, hid⟩ :=
    hsol τ r ε T hτ hr0 hr hrρ hε hs₁ hs₂
  refine ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4, h5, h6, h7,
    fun ψ₁ ψ₂ hψ₁ hψ₂ => ?_⟩
  obtain ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁, p₂, p₃, p₄, hgap⟩ := hid ψ₁ ψ₂ hψ₁ hψ₂
  exact ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁.1, p₂.1, p₃.1, p₄.1, hgap⟩

end WeakTests

end MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
