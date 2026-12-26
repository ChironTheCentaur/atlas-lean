/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D

/-!
# Gradient (variational) form of the Helmholtz equation for the torus CGO wave (3D)

Rung R1d of the k-explicit Helmholtz stability line (plan: `helmholtz-incr-stab-3d/PLAN.md` §5).

`HelmholtzCGOWeakBox3D` (R1c) shows that Hähner's periodic CGO wave `w = cgoWaveR` satisfies
`∫ w (Δφ + (k² + q) φ) = 0` for `C²` tests `φ` supported in the box `Q_L(b)`, with `q = k² 1_X η`.
`HelmholtzCGOWeakGradient3D` (R1a) gives `w` weak derivatives `∂_{b j} w ∈ L²(Q_L(b))`.
Here the two are combined into the **gradient form** used by a variational (trace-free) DtN map:

  `∑ⱼ ∫ ∂_{b j} w · ∂_{b j} φ = ∫ w (k² + q) φ`,

i.e. `B_q(w, φ) := ∫ ∇w·∇φ − (k² + q) w φ = 0` (bilinear, no conjugate), for every `C²` test `φ`
with compact support in the box. The gradient is taken in the box frame `b`; since `b` is
orthonormal, `∑ⱼ ∂_{b j} w ∂_{b j} φ` is the Euclidean `∇w · ∇φ`.

## Main results

* `integrable_cgoWaveR_mul`: `w ψ` is integrable for continuous compactly supported `ψ` in the box.
* `cgoWaveR_gradientForm`: the gradient form above, with
  `∂_{b j} w = cgoWaveRDeriv … (cgoGradField …)`.

Scope: this is a step toward log stability explicit in `k`; it says nothing about increasing
stability.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzCGOGradientForm3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D

variable {X : Set R3}

/-- `w ψ` is integrable for the CGO wave `w` and a continuous compactly supported `ψ` in the box. -/
theorem integrable_cgoWaveR_mul (ζ : ComplexVec3) {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}
    (hL : 0 < L) (r : L2Torus3) {ψ : R3 → ℂ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hψb : tsupport ψ ⊆ boxSet b L) :
    Integrable (fun x => cgoWaveR ζ b L r x * ψ x) := by
  have hEψc : Continuous fun x => cgoPlaneWave ζ x * ψ x := (continuous_cgoPlaneWave ζ).mul hψc
  have hEψcs : HasCompactSupport fun x => cgoPlaneWave ζ x * ψ x := hψcs.mul_left
  have hEψb : tsupport (fun x => cgoPlaneWave ζ x * ψ x) ⊆ boxSet b L :=
    (tsupport_mul_subset_right (f := cgoPlaneWave ζ) (g := ψ)).trans hψb
  have i1 : Integrable fun x => cgoPlaneWave ζ x * ψ x := hEψc.integrable_of_hasCompactSupport hEψcs
  have i2 := integrable_halfPhase_comp_mul hL r hEψc hEψcs hEψb
  refine (i1.add i2).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, cgoWaveR]
  ring

/-- **Gradient form of the equation (R1d).** For the torus CGO wave `w` (with remainder
`cgoRemainderG`) and every `C²` test `φ` with compact support in the box `Q_L(b)`,
`∑ⱼ ∫ ∂_{b j} w · ∂_{b j} φ = ∫ w (k² + q) φ`, where `∂_{b j} w` is the `L²(Q_L(b))` weak
derivative of R1a and `q = cgoPotential k X η = k² 1_X η`. Equivalently `B_q(w, φ) = 0`. -/
theorem cgoWaveR_gradientForm {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {k β c : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L) (η : LInfR3 X)
    (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφb : tsupport φ ⊆ boxSet b L) :
    ∑ j : Fin 3, ∫ x, cgoWaveRDeriv ζ b L (cgoRemainderG ζ b k hX η h hL)
        (cgoGradField hζ him h hL hX η j) j x * fderiv ℝ φ x (b j) =
      ∫ x, cgoWaveR ζ b L (cgoRemainderG ζ b k hX η h hL) x *
        (((k : ℂ) ^ 2 + cgoPotential k X η x) * φ x) := by
  set w := cgoWaveR ζ b L (cgoRemainderG ζ b k hX η h hL) with hw
  have htsd : ∀ {g : R3 → ℂ} (v : R3), tsupport (fun x => fderiv ℝ g x v) ⊆ tsupport g :=
    fun {g} v => closure_minimal (fun x hx => support_fderiv_subset ℝ (fun h => hx (by
      simp [h]))) (isClosed_tsupport g)
  -- each `∂_{b j} φ` is a C¹ test supported in the box
  have hstep : ∀ j : Fin 3,
      ∫ x, cgoWaveRDeriv ζ b L (cgoRemainderG ζ b k hX η h hL)
        (cgoGradField hζ him h hL hX η j) j x * fderiv ℝ φ x (b j) =
        -∫ x, w x * dirDeriv2 b j φ x := by
    intro j
    have hd1 : ContDiff ℝ 1 (dirDeriv b j φ) := by
      unfold dirDeriv
      exact (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hdc : HasCompactSupport (dirDeriv b j φ) := hasCompactSupport_dirDeriv b j hφc
    have hdb : tsupport (dirDeriv b j φ) ⊆ boxSet b L := (htsd (b j)).trans hφb
    have hwk := (cgoWaveR_hasWeakDeriv_box hζ him h hL hX η hc_big j).1 hd1 hdc hdb
    have hfd : ∀ x, fderiv ℝ (dirDeriv b j φ) x (b j) = dirDeriv2 b j φ x :=
      fun x => fderiv_dirDeriv_apply b j hφ x
    simp only [hfd] at hwk
    rw [← hw] at hwk
    rw [hwk]
    simp only [dirDeriv, neg_neg]
  have hint2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => w x * dirDeriv2 b j φ x) := fun j _ =>
    integrable_cgoWaveR_mul ζ hL _ (continuous_dirDeriv2 b j hφ)
      (hasCompactSupport_dirDeriv2 b j hφc)
      ((show tsupport (dirDeriv2 b j φ) ⊆ tsupport φ from
        closure_minimal (fun x hx => by
          by_contra hn
          apply hx
          have h0 : iteratedFDeriv ℝ 2 φ x = 0 :=
            Function.notMem_support.mp (fun h' => hn (support_iteratedFDeriv_subset 2 h'))
          simp [dirDeriv2, h0]) (isClosed_tsupport φ)).trans hφb)
  have hlap : ∫ x, w x * Δ φ x = ∑ j : Fin 3, ∫ x, w x * dirDeriv2 b j φ x := by
    rw [← integral_finsetSum _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [laplacian_eq_sum_dirDeriv2 b φ x, Finset.mul_sum]
  -- R1c in split form
  have hR1c := cgoWaveR_distributional_potential hX hXsub η hζ h hL hRL hc_big hφ hφc hφb
  rw [← hw] at hR1c
  have iΔ : Integrable (fun x => w x * Δ φ x) :=
    integrable_cgoWaveR_mul ζ hL _ (continuous_laplacian hφ) (hasCompactSupport_laplacian hφc)
      ((closure_minimal (fun x hx => by
          by_contra hn
          exact hx (laplacian_eq_zero_of_notMem_tsupport hn)) (isClosed_tsupport φ)).trans hφb)
  have iq : Integrable (fun x => w x * (((k : ℂ) ^ 2 + cgoPotential k X η x) * φ x)) := by
    have i1 : Integrable (fun x => w x * ((k : ℂ) ^ 2 * φ x)) :=
      integrable_cgoWaveR_mul ζ hL _ (continuous_const.mul hφ.continuous)
        (hφc.mul_left (f := fun _ => (k : ℂ) ^ 2))
        ((tsupport_mul_subset_right (f := fun _ => (k : ℂ) ^ 2) (g := φ)).trans hφb)
    have i2 := integrable_cgoWaveR_mul_potential_mul (k := k) (b := b) hX hXsub η ζ hL hRL
      (cgoRemainderG ζ b k hX η h hL) hφ.continuous hφc
    rw [← hw] at i2
    refine (i1.add i2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hsplit : (∫ x, w x * Δ φ x) +
      ∫ x, w x * (((k : ℂ) ^ 2 + cgoPotential k X η x) * φ x) = 0 := by
    rw [← integral_add iΔ iq, ← hR1c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_neg_distrib, ← hlap]
  exact neg_eq_of_add_eq_zero_right hsplit

end MathlibExt.Analysis.Scattering.HelmholtzCGOGradientForm3D
