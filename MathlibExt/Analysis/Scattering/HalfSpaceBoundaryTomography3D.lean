/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Half-Space Boundary Tomography in 3D: Image Green Kernels, Subsurface Born Data, Depth Attenuation

Rung H1 (Track H): scattering in the half-space `{x₃ > 0}` bounded by a flat reflecting
interface `{x₃ = 0}`, modelled by the method of images on top of the outgoing kernel
`G_k(z) = e^{ik‖z‖} / (4π‖z‖)` of `HelmholtzVolumeScattering`.

The interface type is explicit: `Interface.dirichlet` (sound-soft, `u = 0`) has image sign
`σ = -1`, `Interface.neumann` (sound-hard, `∂ₓ₃ u = 0`) has `σ = +1`; every result below states
which sign it uses.

## Main results

1. **Mirror geometry** (`mirror`, `mirrorLIE`, `norm_sub_mirror_sq`): `x* = (x₁, x₂, -x₃)` is a
   self-adjoint linear isometric involution, `‖x - y*‖² = ‖x - y‖² + 4 x₃ y₃`, and Lebesgue
   measure is mirror invariant (`integral_comp_mirror`).
2. **Image Green kernel** `G^bc_k(x, y) = G_k(x - y) + σ G_k(x - y*)` (`halfSpaceGreen`):
   reciprocity, mirror parity `G^bc(x*, y) = σ G^bc(x, y)`, the Dirichlet trace
   `G^D(x, y) = 0` on `x₃ = 0`, the Neumann condition `∂ₜ G^N(x + t e₃, y)|_{t=0} = 0`, the
   Helmholtz equation `(Δₓ + k²) G^bc(·, y) = 0` off `{y, y*}`, the pointwise bound
   `‖G^bc(x, y)‖ ≤ 1 / (2π‖x - y‖)` on the closed upper half-space, and the image-term depth bound
   `‖G_k(x - y*)‖ ≤ 1 / (4π(x₃ + y₃))`.
3. **Incident field and far field**: `u⁰_θ = e^{ik⟨·,θ⟩} + σ e^{ik⟨·,θ*⟩}` solves Helmholtz,
   satisfies the interface condition and the parity `u⁰_θ(x*) = σ u⁰_θ(x)`; the image kernel has
   the explicit far field `G^bc(rω, y) = (e^{ikr}/4πr)(e^{-ik⟨y,ω⟩} + σ e^{-ik⟨y*,ω⟩}) + O(r⁻²)`
   with the constant `2(2R + |k|R²)/(4π)` for `‖y‖ ≤ R`, `r ≥ 2R`.
4. **Subsurface Born data by the method of images** (`halfSpaceBornFarField_eq`): for integrable
   `η`, the half-space Born far field equals
   `(k²/4π)(F_e(k(ω - θ)) + σ F_e(k(ω - θ*)))`, where `F_e` is the Fourier transform of the
   mirror-even extension `η_e = η + η ∘ mirror`, which returns `η` on `{y₃ > 0}`
   (`evenExt_eq_of_upper`). Consequences: grazing incidence on a Neumann interface gives the
   single Ewald sphere `2 F_e(k(ω - θ))`; grazing incidence on a Dirichlet interface gives
   identically zero data (no-go); the specular direction `ω = θ*` gives the vertical Fourier line.
5. **Depth-attenuation stability** (`subsurface_depth_attenuation_stability`): sensors in the
   strip `0 ≤ x₃ ≤ h`, profile `η₀` at depth `≥ h + d`, Born surface datum
   `d^bc(x, s) = k² ∫ G^bc(x, y) η(y) G^bc(y, s) dy`. Then `‖d^bc‖ ≤ k²‖η‖₁ / (4π²d²)`; the
   strength `c` of `η = c η₀` is recovered by `d_obs / a₀` within `ε / ‖a₀‖`; and no estimator can
   beat `2π²d²ε / (k²‖η₀‖₁)` (two-point bound), so the error must grow at least like `d²`.
   A Dirichlet interface forces zero surface data (`surfaceBornData_dirichlet_eq_zero`).
   Non-vacuity: `subsurface_profile_nonvacuous` (Neumann, ball profile, every depth `d > 0`).

## Scope (honest)

* Born (linearized) level only: no multiple-scattering remainder for the half-space operator.
* `F_e` determines `η` (on `{y₃ > 0}`), but recovering `F_e` itself from the two-term data
  `F_e(k(ω - θ)) + σ F_e(k(ω - θ*))` is proved only in the grazing Neumann and specular
  configurations; Fourier/analytic-continuation uniqueness and an `L²` stability estimate for the
  full data set are not claimed.
* Depth attenuation is the algebraic `d⁻²` decay of the lossless kernels; an absorbing
  (complex-`k`) subsurface would add `e^{-2 Im k · d}`, which is not formalized here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D

open MeasureTheory Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-! ### Section 1: The mirror `x ↦ (x₁, x₂, -x₃)` in the interface plane `x₃ = 0` -/

section Mirror

/-- Unit normal `e₃` of the interface plane `{x₃ = 0}` (coordinate index `2 : Fin 3`). -/
def e3 : R3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Mirror image in the interface plane: `x* = x - 2 x₃ e₃`. -/
def mirror (x : R3) : R3 := x - (2 * x 2) • e3

theorem inner_e3 (x : R3) : ⟪x, e3⟫ = x 2 := by
  simp [e3, EuclideanSpace.inner_single_right]

theorem e3_inner (x : R3) : ⟪e3, x⟫ = x 2 := by
  rw [real_inner_comm, inner_e3]

theorem norm_e3 : ‖e3‖ = 1 := by
  simp [e3]

theorem mirror_apply_two (x : R3) : mirror x 2 = -x 2 := by
  simp [mirror, e3]; ring

theorem mirror_apply_of_ne (x : R3) {i : Fin 3} (hi : i ≠ 2) : mirror x i = x i := by
  simp [mirror, e3, hi]

theorem mirror_mirror (x : R3) : mirror (mirror x) = x := by
  rw [mirror, mirror_apply_two, mirror]
  module

theorem mirror_add (x y : R3) : mirror (x + y) = mirror x + mirror y := by
  simp only [mirror, PiLp.add_apply]; module

theorem mirror_sub (x y : R3) : mirror (x - y) = mirror x - mirror y := by
  simp only [mirror, PiLp.sub_apply]; module

theorem mirror_smul (c : ℝ) (x : R3) : mirror (c • x) = c • mirror x := by
  simp only [mirror, PiLp.smul_apply, smul_eq_mul]; module

theorem mirror_e3 : mirror e3 = -e3 := by
  have h : e3 2 = 1 := by simp [e3]
  rw [mirror, h]; module

theorem mirror_eq_self_iff (x : R3) : mirror x = x ↔ x 2 = 0 := by
  constructor
  · intro h
    have := congrArg (fun z : R3 => z 2) h
    simp only [mirror_apply_two] at this
    linarith
  · intro h; simp [mirror, h]

/-- The mirror is self-adjoint: `⟪x*, y⟫ = ⟪x, y*⟫`. -/
theorem inner_mirror_left (x y : R3) : ⟪mirror x, y⟫ = ⟪x, mirror y⟫ := by
  simp only [mirror, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_e3, e3_inner, RCLike.conj_to_real]
  ring

theorem inner_mirror_mirror (x y : R3) : ⟪mirror x, mirror y⟫ = ⟪x, y⟫ := by
  rw [inner_mirror_left, mirror_mirror]

theorem norm_mirror (x : R3) : ‖mirror x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, inner_mirror_mirror, ← norm_eq_sqrt_real_inner]

/-- **Image distance identity:** `‖x - y*‖² = ‖x - y‖² + 4 x₃ y₃`. -/
theorem norm_sub_mirror_sq (x y : R3) : ‖x - mirror y‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * x 2 * y 2 := by
  have h : x - mirror y = (x - y) + (2 * y 2) • e3 := by rw [mirror]; abel
  rw [h, norm_add_sq_real, norm_smul, norm_e3, inner_smul_right, inner_e3]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, mul_one, abs_mul, abs_two]
  rw [mul_pow, sq_abs]
  ring

/-- On the closed upper half-space (`x₃ y₃ ≥ 0`) the image point is never closer than the source. -/
theorem norm_sub_le_norm_sub_mirror {x y : R3} (hxy : 0 ≤ x 2 * y 2) :
    ‖x - y‖ ≤ ‖x - mirror y‖ := by
  have h := norm_sub_mirror_sq x y
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - mirror y)]

theorem norm_mirror_sub_comm (x y : R3) : ‖mirror x - y‖ = ‖x - mirror y‖ := by
  rw [← norm_mirror (mirror x - y), mirror_sub, mirror_mirror]

theorem norm_sub_mirror_comm (x y : R3) : ‖x - mirror y‖ = ‖y - mirror x‖ := by
  rw [← norm_mirror_sub_comm, norm_sub_rev]

/-- The mirror as a linear isometry equivalence of `ℝ³` (an involution). -/
def mirrorLIE : R3 ≃ₗᵢ[ℝ] R3 where
  toFun := mirror
  invFun := mirror
  map_add' := mirror_add
  map_smul' := mirror_smul
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  norm_map' := norm_mirror

theorem mirrorLIE_apply (x : R3) : mirrorLIE x = mirror x := rfl

/-- Change of variables under the mirror (Lebesgue measure is mirror invariant). -/
theorem integral_comp_mirror (f : R3 → ℂ) : ∫ y, f (mirror y) = ∫ y, f y := by
  have h := (mirrorLIE.measurePreserving).integral_comp' (f := mirrorLIE.toMeasurableEquiv) f
  simpa [mirrorLIE_apply] using h

theorem abs_apply_two_le (z : R3) : |z 2| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2

end Mirror
/-! ### Section 2: Image Green kernels for a Dirichlet or Neumann interface -/

section ImageGreen

/-- Boundary condition on the flat interface `{x₃ = 0}`: sound-soft (Dirichlet, `u = 0`) or
sound-hard (Neumann, `∂ₓ₃ u = 0`). -/
inductive Interface
  | dirichlet
  | neumann
  deriving DecidableEq

/-- Sign of the image source: `-1` for a Dirichlet interface, `+1` for a Neumann interface. -/
def Interface.sign : Interface → ℂ
  | .dirichlet => -1
  | .neumann => 1

theorem Interface.sign_mul_sign (bc : Interface) : bc.sign * bc.sign = 1 := by
  cases bc <;> norm_num [Interface.sign]

theorem Interface.norm_sign (bc : Interface) : ‖bc.sign‖ = 1 := by
  cases bc <;> simp [Interface.sign]

/-- `G_k` depends on its argument only through the norm. -/
theorem helmholtzGreen3D_congr_norm (k : ℝ) {z w : R3} (h : ‖z‖ = ‖w‖) :
    helmholtzGreen3D k z = helmholtzGreen3D k w := by
  unfold helmholtzGreen3D; rw [h]

/-- **Half-space image Green kernel:** `G^bc_k(x, y) = G_k(x - y) + σ G_k(x - y*)`,
with `σ = -1` (Dirichlet) or `σ = +1` (Neumann). -/
def halfSpaceGreen (bc : Interface) (k : ℝ) (x y : R3) : ℂ :=
  helmholtzGreen3D k (x - y) + bc.sign * helmholtzGreen3D k (x - mirror y)

/-- **Reciprocity:** `G^bc_k(x, y) = G^bc_k(y, x)`. -/
theorem halfSpaceGreen_symm (bc : Interface) (k : ℝ) (x y : R3) :
    halfSpaceGreen bc k x y = halfSpaceGreen bc k y x := by
  unfold halfSpaceGreen
  rw [helmholtzGreen3D_congr_norm k (norm_sub_rev x y),
    helmholtzGreen3D_congr_norm k (norm_sub_mirror_comm x y)]

/-- **Mirror parity:** `G^bc_k(x*, y) = σ G^bc_k(x, y)` (odd for Dirichlet, even for Neumann). -/
theorem halfSpaceGreen_mirror_left (bc : Interface) (k : ℝ) (x y : R3) :
    halfSpaceGreen bc k (mirror x) y = bc.sign * halfSpaceGreen bc k x y := by
  unfold halfSpaceGreen
  have h1 : helmholtzGreen3D k (mirror x - y) = helmholtzGreen3D k (x - mirror y) :=
    helmholtzGreen3D_congr_norm k (norm_mirror_sub_comm x y)
  have h2 : helmholtzGreen3D k (mirror x - mirror y) = helmholtzGreen3D k (x - y) :=
    helmholtzGreen3D_congr_norm k (by rw [← mirror_sub, norm_mirror])
  rw [h1, h2]
  linear_combination (-helmholtzGreen3D k (x - mirror y)) * bc.sign_mul_sign

/-- **Dirichlet trace:** the sound-soft image kernel vanishes on the interface `x₃ = 0`. -/
theorem halfSpaceGreen_dirichlet_eq_zero (k : ℝ) {x : R3} (hx : x 2 = 0) (y : R3) :
    halfSpaceGreen .dirichlet k x y = 0 := by
  have h := halfSpaceGreen_mirror_left .dirichlet k x y
  rw [(mirror_eq_self_iff x).2 hx] at h
  simp only [Interface.sign] at h
  linear_combination h / 2

/-- **Neumann trace:** on the interface the sound-hard kernel is twice the free kernel. -/
theorem halfSpaceGreen_neumann_trace (k : ℝ) {x : R3} (hx : x 2 = 0) (y : R3) :
    halfSpaceGreen .neumann k x y = 2 * helmholtzGreen3D k (x - y) := by
  unfold halfSpaceGreen
  rw [helmholtzGreen3D_congr_norm k (show ‖x - mirror y‖ = ‖x - y‖ by
    rw [← norm_mirror_sub_comm, (mirror_eq_self_iff x).2 hx])]
  simp [Interface.sign]; ring

/-- Explicit modulus: `‖G^bc_k(x, y)‖ ≤ ‖G_k(x - y)‖ + ‖G_k(x - y*)‖`. -/
theorem norm_halfSpaceGreen_le (bc : Interface) (k : ℝ) (x y : R3) :
    ‖halfSpaceGreen bc k x y‖ ≤
      (4 * Real.pi * ‖x - y‖)⁻¹ + (4 * Real.pi * ‖x - mirror y‖)⁻¹ := by
  unfold halfSpaceGreen
  calc _ ≤ ‖helmholtzGreen3D k (x - y)‖ + ‖bc.sign * helmholtzGreen3D k (x - mirror y)‖ :=
        norm_add_le _ _
    _ = _ := by rw [norm_mul, bc.norm_sign, one_mul, norm_helmholtzGreen3D,
        norm_helmholtzGreen3D]

/-- **Image-term depth bound:** whenever `x₃ + y₃ > 0` the image interaction decays like the
inverse of the total depth, `‖G_k(x - y*)‖ ≤ 1 / (4π (x₃ + y₃))`. -/
theorem norm_helmholtzGreen3D_sub_mirror_le (k : ℝ) {x y : R3}
    (hpos : 0 < x 2 + y 2) :
    ‖helmholtzGreen3D k (x - mirror y)‖ ≤ (4 * Real.pi * (x 2 + y 2))⁻¹ := by
  rw [norm_helmholtzGreen3D]
  have h2 : x 2 + y 2 ≤ ‖x - mirror y‖ := by
    have := abs_apply_two_le (x - mirror y)
    simp only [PiLp.sub_apply, mirror_apply_two] at this
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])

/-- **Pointwise bound in the closed upper half-space:** for `x₃, y₃ ≥ 0` and `x ≠ y`,
`‖G^bc_k(x, y)‖ ≤ 1 / (2π ‖x - y‖)`. -/
theorem norm_halfSpaceGreen_le_of_upper (bc : Interface) (k : ℝ) {x y : R3} (hx : 0 ≤ x 2)
    (hy : 0 ≤ y 2) (hxy : 0 < ‖x - y‖) :
    ‖halfSpaceGreen bc k x y‖ ≤ (2 * Real.pi * ‖x - y‖)⁻¹ := by
  have hle := norm_sub_le_norm_sub_mirror (x := x) (y := y) (mul_nonneg hx hy)
  have h1 : (4 * Real.pi * ‖x - mirror y‖)⁻¹ ≤ (4 * Real.pi * ‖x - y‖)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
  calc _ ≤ (4 * Real.pi * ‖x - y‖)⁻¹ + (4 * Real.pi * ‖x - mirror y‖)⁻¹ :=
        norm_halfSpaceGreen_le bc k x y
    _ ≤ (4 * Real.pi * ‖x - y‖)⁻¹ + (4 * Real.pi * ‖x - y‖)⁻¹ := by gcongr
    _ = (2 * Real.pi * ‖x - y‖)⁻¹ := by
        have : 0 < Real.pi * ‖x - y‖ := by positivity
        field_simp; ring

end ImageGreen

/-! ### Section 3: Helmholtz PDE, interface conditions, incident field and far field -/

section PDEFarField

private theorem hasFDerivAt_green_sub (k : ℝ) {c z : R3} (hz : z ≠ c) :
    HasFDerivAt (fun w : R3 => helmholtzGreen3D k (w - c)) (greenFDeriv1 k (z - c)) z := by
  have h := (hasFDerivAt_helmholtzGreen3D k (sub_ne_zero.2 hz)).comp z
    ((hasFDerivAt_id z).sub_const c)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

private theorem hasFDerivAt_greenFDeriv1_sub (k : ℝ) {c z : R3} (hz : z ≠ c) :
    HasFDerivAt (fun w : R3 => greenFDeriv1 k (w - c)) (greenFDeriv2 k (z - c)) z := by
  have h := (hasFDerivAt_greenFDeriv1 k (sub_ne_zero.2 hz)).comp z
    ((hasFDerivAt_id z).sub_const c)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

theorem hasFDerivAt_halfSpaceGreen (bc : Interface) (k : ℝ) {x y : R3} (h1 : x ≠ y)
    (h2 : x ≠ mirror y) :
    HasFDerivAt (fun z => halfSpaceGreen bc k z y)
      (greenFDeriv1 k (x - y) + bc.sign • greenFDeriv1 k (x - mirror y)) x :=
  (hasFDerivAt_green_sub k h1).add ((hasFDerivAt_green_sub k h2).const_mul bc.sign)

/-- **Helmholtz equation for the image kernel:** `(Δₓ + k²) G^bc_k(·, y) = 0` at every `x` that is
neither the source `y` nor its image `y*`. -/
theorem helmholtz_halfSpaceGreen (bc : Interface) (k : ℝ) {x y : R3} (h1 : x ≠ y)
    (h2 : x ≠ mirror y) :
    Δ (fun z => halfSpaceGreen bc k z y) x + (k : ℂ) ^ 2 * halfSpaceGreen bc k x y = 0 := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hU : {z : R3 | z ≠ y ∧ z ≠ mirror y} ∈ 𝓝 x :=
    (isOpen_ne.inter isOpen_ne).mem_nhds ⟨h1, h2⟩
  have hfd : fderiv ℝ (fun z => halfSpaceGreen bc k z y) =ᶠ[𝓝 x]
      fun z => greenFDeriv1 k (z - y) + bc.sign • greenFDeriv1 k (z - mirror y) := by
    filter_upwards [hU] with z hz
    exact (hasFDerivAt_halfSpaceGreen bc k hz.1 hz.2).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (fun z => halfSpaceGreen bc k z y)) x =
      greenFDeriv2 k (x - y) + bc.sign • greenFDeriv2 k (x - mirror y) := by
    rw [hfd.fderiv_eq]
    exact ((hasFDerivAt_greenFDeriv1_sub k h1).add
      ((hasFDerivAt_greenFDeriv1_sub k h2).const_smul bc.sign)).fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2,
    add_apply, smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [trace_greenFDeriv2 k b (sub_ne_zero.2 h1), trace_greenFDeriv2 k b (sub_ne_zero.2 h2)]
  unfold halfSpaceGreen
  ring

/-- Helmholtz equation on the closed upper half-space for a source strictly above the interface. -/
theorem helmholtz_halfSpaceGreen_upper (bc : Interface) (k : ℝ) {x y : R3} (hx : 0 ≤ x 2)
    (hy : 0 < y 2) (hxy : x ≠ y) :
    Δ (fun z => halfSpaceGreen bc k z y) x + (k : ℂ) ^ 2 * halfSpaceGreen bc k x y = 0 := by
  refine helmholtz_halfSpaceGreen bc k hxy fun h => ?_
  have := congrArg (fun z : R3 => z 2) h
  simp only [mirror_apply_two] at this
  linarith

/-- **Neumann condition:** the sound-hard kernel has zero normal derivative on the interface,
`∂ₜ G^N_k(x + t e₃, y)|_{t=0} = 0` for `x₃ = 0`, `y₃ ≠ 0`. -/
theorem hasDerivAt_halfSpaceGreen_neumann_normal (k : ℝ) {x y : R3} (hx : x 2 = 0)
    (hy : y 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => halfSpaceGreen .neumann k (x + t • e3) y) 0 0 := by
  set f : ℝ → ℂ := fun t => halfSpaceGreen .neumann k (x + t • e3) y with hf_def
  have hne1 : x ≠ y := fun h => hy (by rw [← h, hx])
  have hne2 : x ≠ mirror y := fun h => hy (by
    have := congrArg (fun z : R3 => z 2) h
    simp only [mirror_apply_two, hx] at this
    linarith)
  have hpath : HasDerivAt (fun t : ℝ => x + t • e3) e3 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e3).const_add x
  have hG := hasFDerivAt_halfSpaceGreen .neumann k hne1 hne2
  have hD : HasDerivAt f
      ((greenFDeriv1 k (x - y) + Interface.neumann.sign • greenFDeriv1 k (x - mirror y)) e3) 0 :=
    hG.comp_hasDerivAt_of_eq (0 : ℝ) hpath (by simp)
  have heven : (fun t : ℝ => f (-t)) = f := by
    funext t
    have hm : mirror (x + t • e3) = x + (-t) • e3 := by
      rw [mirror_add, (mirror_eq_self_iff x).2 hx, mirror_smul, mirror_e3, smul_neg, neg_smul]
    simp only [hf_def]
    rw [← hm, halfSpaceGreen_mirror_left]
    simp [Interface.sign]
  have hderiv : deriv f 0 = -deriv f 0 := by
    have h := deriv_comp_neg (f := f) (x := (0 : ℝ))
    rw [heven, neg_zero] at h
    exact h
  have hzero : deriv f 0 = 0 := by
    have : (2 : ℂ) * deriv f 0 = 0 := by linear_combination hderiv
    simpa using this
  rw [hD.deriv] at hzero
  rw [hzero] at hD
  exact hD

/-- Incident field in front of the interface: the plane wave plus its mirror-reflected partner,
`u⁰_θ(x) = e^{ik⟨x,θ⟩} + σ e^{ik⟨x,θ*⟩}`. -/
def halfSpaceIncident (bc : Interface) (k : ℝ) (θ x : R3) : ℂ :=
  planeWaveFun k θ x + bc.sign * planeWaveFun k (mirror θ) x

theorem planeWaveFun_mirror (k : ℝ) (θ x : R3) :
    planeWaveFun k θ (mirror x) = planeWaveFun k (mirror θ) x := by
  unfold planeWaveFun; rw [inner_mirror_left]

/-- **Mirror parity of the incident field:** `u⁰_θ(x*) = σ u⁰_θ(x)`. -/
theorem halfSpaceIncident_mirror (bc : Interface) (k : ℝ) (θ x : R3) :
    halfSpaceIncident bc k θ (mirror x) = bc.sign * halfSpaceIncident bc k θ x := by
  unfold halfSpaceIncident
  rw [planeWaveFun_mirror, planeWaveFun_mirror, mirror_mirror]
  linear_combination (-planeWaveFun k (mirror θ) x) * bc.sign_mul_sign

/-- The sound-soft incident field satisfies the Dirichlet condition on the interface. -/
theorem halfSpaceIncident_dirichlet_eq_zero (k : ℝ) (θ : R3) {x : R3} (hx : x 2 = 0) :
    halfSpaceIncident .dirichlet k θ x = 0 := by
  have h := halfSpaceIncident_mirror .dirichlet k θ x
  rw [(mirror_eq_self_iff x).2 hx] at h
  simp only [Interface.sign] at h
  linear_combination h / 2

/-- Reciprocity of illumination: `u⁰_{θ*} = σ u⁰_θ`. -/
theorem halfSpaceIncident_mirror_dir (bc : Interface) (k : ℝ) (θ x : R3) :
    halfSpaceIncident bc k (mirror θ) x = bc.sign * halfSpaceIncident bc k θ x := by
  unfold halfSpaceIncident
  rw [mirror_mirror]
  linear_combination (-planeWaveFun k (mirror θ) x) * bc.sign_mul_sign

theorem contDiff_planeWaveFun (k : ℝ) (θ : R3) : ContDiff ℝ 2 (planeWaveFun k θ) := by
  have h : ContDiff ℝ 2 (fun x : R3 => ((⟪x, θ⟫ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)
  exact Complex.contDiff_exp.comp (contDiff_const.mul h)

/-- **Helmholtz equation for the incident field** (`‖θ‖ = 1`), on all of `ℝ³`. -/
theorem helmholtz_halfSpaceIncident (bc : Interface) (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (x : R3) :
    Δ (halfSpaceIncident bc k θ) x + (k : ℂ) ^ 2 * halfSpaceIncident bc k θ x = 0 := by
  have hfun : halfSpaceIncident bc k θ =
      planeWaveFun k θ + bc.sign • planeWaveFun k (mirror θ) := by
    funext z; simp [halfSpaceIncident, smul_eq_mul]
  have h1 := (contDiff_planeWaveFun k θ).contDiffAt (x := x)
  have h2 := (contDiff_planeWaveFun k (mirror θ)).contDiffAt (x := x)
  have h2' : ContDiffAt ℝ 2 (bc.sign • planeWaveFun k (mirror θ)) x := h2.const_smul bc.sign
  rw [hfun, h1.laplacian_add h2', laplacian_smul _ h2]
  have e1 := helmholtz_planeWaveFun k hθ x
  have e2 := helmholtz_planeWaveFun k (θ := mirror θ) (by rw [norm_mirror, hθ]) x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination e1 + bc.sign * e2

/-- Far-field kernel of the image Green function: `e^{-ik⟨y,ω⟩} + σ e^{-ik⟨y*,ω⟩}`. -/
def halfSpaceFarKernel (bc : Interface) (k : ℝ) (ω y : R3) : ℂ :=
  Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) +
    bc.sign * Complex.exp (-(Complex.I * (k : ℂ) * (⟪mirror y, ω⟫ : ℂ)))

/-- **Quantitative far field of the image kernel:** for `‖ω‖ = 1`, `‖y‖ ≤ R` and `r ≥ 2R`,
`‖G^bc_k(rω, y) - (e^{ikr}/(4πr)) K^bc(ω, y)‖ ≤ 2 (2R + |k| R²) / (4π r²)`. -/
theorem norm_halfSpaceGreen_sub_farField_le (bc : Interface) (k : ℝ) {ω y : R3} {R r : ℝ}
    (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖halfSpaceGreen bc k (r • ω) y -
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) *
          halfSpaceFarKernel bc k ω y‖ ≤
      2 * ((2 * R + |k| * R ^ 2) / (4 * Real.pi * r ^ 2)) := by
  set A := Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ)
  have h1 := norm_helmholtzGreen3D_sub_asymptotic_le k hω hy hR hr
  have h2 := norm_helmholtzGreen3D_sub_asymptotic_le k (y := mirror y) hω
    (by rwa [norm_mirror]) hR hr
  have hsplit : halfSpaceGreen bc k (r • ω) y - A * halfSpaceFarKernel bc k ω y =
      (helmholtzGreen3D k (r • ω - y) -
          A * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) +
        bc.sign * (helmholtzGreen3D k (r • ω - mirror y) -
          A * Complex.exp (-(Complex.I * (k : ℂ) * (⟪mirror y, ω⟫ : ℂ)))) := by
    unfold halfSpaceGreen halfSpaceFarKernel; ring
  rw [hsplit]
  calc _ ≤ ‖helmholtzGreen3D k (r • ω - y) -
          A * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ +
        ‖bc.sign * (helmholtzGreen3D k (r • ω - mirror y) -
          A * Complex.exp (-(Complex.I * (k : ℂ) * (⟪mirror y, ω⟫ : ℂ))))‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, bc.norm_sign, one_mul]
      linarith

end PDEFarField

/-! ### Section 4: Subsurface Born data and the method of images -/

section BornImages

/-- Unnormalized Fourier phase `e^{-i⟨y, ξ⟩}`. -/
def fourierPhase (y ξ : R3) : ℂ := Complex.exp (-(Complex.I * (⟪y, ξ⟫ : ℂ)))

theorem norm_fourierPhase (y ξ : R3) : ‖fourierPhase y ξ‖ = 1 := by
  unfold fourierPhase
  have h : -(Complex.I * (⟪y, ξ⟫ : ℂ)) = ((-⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem continuous_fourierPhase (ξ : R3) : Continuous fun y => fourierPhase y ξ := by
  unfold fourierPhase; fun_prop

theorem fourierPhase_mirror (y ξ : R3) : fourierPhase (mirror y) ξ = fourierPhase y (mirror ξ) := by
  unfold fourierPhase; rw [inner_mirror_left]

/-- Mirror-even extension of a contrast supported in the upper half-space:
`η_e(y) = η(y) + η(y*)`. -/
def evenExt (η : R3 → ℂ) (y : R3) : ℂ := η y + η (mirror y)

theorem evenExt_mirror (η : R3 → ℂ) (y : R3) : evenExt η (mirror y) = evenExt η y := by
  unfold evenExt; rw [mirror_mirror, add_comm]

/-- The even extension determines the subsurface contrast: `η = η_e` on `{y₃ > 0}`. -/
theorem evenExt_eq_of_upper {η : R3 → ℂ} (hsupp : ∀ y : R3, y 2 ≤ 0 → η y = 0) {y : R3}
    (hy : 0 < y 2) : evenExt η y = η y := by
  unfold evenExt
  rw [hsupp (mirror y) (by rw [mirror_apply_two]; linarith), add_zero]

/-- Unnormalized Fourier transform of the even extension: `F_e(ξ) = ∫ e^{-i⟨y,ξ⟩} η_e(y) dy`. -/
def fourierExt (η : R3 → ℂ) (ξ : R3) : ℂ := ∫ y, fourierPhase y ξ * evenExt η y

/-- `F_e` is mirror-even: `F_e(ξ*) = F_e(ξ)`. -/
theorem fourierExt_mirror (η : R3 → ℂ) (ξ : R3) : fourierExt η (mirror ξ) = fourierExt η ξ := by
  unfold fourierExt
  rw [← integral_comp_mirror]
  congr 1; funext y
  rw [evenExt_mirror, fourierPhase_mirror, mirror_mirror]

/-- **Half-space Born far-field data** for incident direction `θ` and observation direction `ω`:
`A^bc(ω, θ) = (k²/4π) ∫ K^bc(ω, y) η(y) u⁰_θ(y) dy`. -/
def halfSpaceBornFarField (bc : Interface) (k : ℝ) (η : R3 → ℂ) (ω θ : R3) : ℂ :=
  (k : ℂ) ^ 2 / (4 * Real.pi) *
    ∫ y, halfSpaceFarKernel bc k ω y * η y * halfSpaceIncident bc k θ y

theorem integrable_fourierPhase_mul {η : R3 → ℂ} (hη : Integrable η) (ξ : R3) :
    Integrable fun y => fourierPhase y ξ * η y :=
  hη.norm.mono' ((continuous_fourierPhase ξ).aestronglyMeasurable.mul hη.1)
    (Eventually.of_forall fun y => by rw [norm_mul, norm_fourierPhase, one_mul])

theorem integrable_comp_mirror {η : R3 → ℂ} (hη : Integrable η) :
    Integrable fun y => η (mirror y) :=
  (mirrorLIE.measurePreserving.integrable_comp_emb
    mirrorLIE.toMeasurableEquiv.measurableEmbedding).2 hη

/-- **Method of images for Born data:** the half-space Born far field is the two-term free-space
Born combination of the mirror-even extension,
`A^bc(ω, θ) = (k²/4π) (F_e(k(ω - θ)) + σ F_e(k(ω - θ*)))`. -/
theorem halfSpaceBornFarField_eq (bc : Interface) (k : ℝ) {η : R3 → ℂ} (hη : Integrable η)
    (ω θ : R3) :
    halfSpaceBornFarField bc k η ω θ = (k : ℂ) ^ 2 / (4 * Real.pi) *
      (fourierExt η (k • (ω - θ)) + bc.sign * fourierExt η (k • (ω - mirror θ))) := by
  set a := k • (ω - θ)
  set b := k • (ω - mirror θ)
  have hpt : ∀ y : R3, halfSpaceFarKernel bc k ω y * η y * halfSpaceIncident bc k θ y =
      (fourierPhase y a * η y + fourierPhase (mirror y) a * η y) +
        bc.sign * (fourierPhase y b * η y + fourierPhase (mirror y) b * η y) := by
    intro y
    set E1 := Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))
    set E2 := Complex.exp (-(Complex.I * (k : ℂ) * (⟪mirror y, ω⟫ : ℂ)))
    set P1 := Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))
    set P2 := Complex.exp (Complex.I * (k : ℂ) * (⟪y, mirror θ⟫ : ℂ))
    have t1 : fourierPhase y a = E1 * P1 := by
      unfold fourierPhase; rw [← Complex.exp_add]; congr 1
      simp only [a, inner_smul_right, inner_sub_right]; push_cast; ring
    have t2 : fourierPhase y b = E1 * P2 := by
      unfold fourierPhase; rw [← Complex.exp_add]; congr 1
      simp only [b, inner_smul_right, inner_sub_right]; push_cast; ring
    have t3 : fourierPhase (mirror y) b = E2 * P1 := by
      unfold fourierPhase; rw [← Complex.exp_add]; congr 1
      simp only [b, inner_smul_right, inner_sub_right, inner_mirror_mirror]; push_cast; ring
    have t4 : fourierPhase (mirror y) a = E2 * P2 := by
      unfold fourierPhase; rw [← Complex.exp_add]; congr 1
      simp only [a, inner_smul_right, inner_sub_right, inner_mirror_left y θ]; push_cast; ring
    unfold halfSpaceFarKernel halfSpaceIncident planeWaveFun
    rw [t1, t2, t3, t4]
    linear_combination (E2 * P2 * η y) * bc.sign_mul_sign
  have hi := fun ξ => integrable_fourierPhase_mul hη ξ
  have him : ∀ ξ, Integrable fun y => fourierPhase (mirror y) ξ * η y := fun ξ => by
    simpa only [fourierPhase_mirror] using integrable_fourierPhase_mul hη (mirror ξ)
  have hswap : ∀ ξ, ∫ y, fourierPhase y ξ * η (mirror y) =
      ∫ y, fourierPhase (mirror y) ξ * η y := fun ξ => by
    rw [← integral_comp_mirror (fun y => fourierPhase (mirror y) ξ * η y)]
    simp only [mirror_mirror]
  have hext : ∀ ξ, fourierExt η ξ =
      (∫ y, fourierPhase y ξ * η y) + ∫ y, fourierPhase (mirror y) ξ * η y := fun ξ => by
    unfold fourierExt evenExt
    simp only [mul_add]
    rw [integral_add (hi ξ), hswap]
    simpa only [fourierPhase_mirror, mirror_mirror] using
      (integrable_fourierPhase_mul (integrable_comp_mirror hη) ξ)
  unfold halfSpaceBornFarField
  simp_rw [hpt]
  have hA : Integrable fun y => fourierPhase y a * η y + fourierPhase (mirror y) a * η y :=
    (hi a).add (him a)
  have hB : Integrable fun y =>
      bc.sign * (fourierPhase y b * η y + fourierPhase (mirror y) b * η y) :=
    ((hi b).add (him b)).const_mul bc.sign
  rw [integral_add hA hB, integral_const_mul, integral_add (hi a) (him a),
    integral_add (hi b) (him b), hext, hext]

/-- **Grazing incidence, Neumann interface:** for horizontal `θ` (`θ₃ = 0`) the data see the even
extension through a single Ewald sphere, `A^N(ω, θ) = (k²/4π) · 2 F_e(k(ω - θ))`. -/
theorem halfSpaceBornFarField_neumann_grazing (k : ℝ) {η : R3 → ℂ} (hη : Integrable η)
    (ω : R3) {θ : R3} (hθ : θ 2 = 0) :
    halfSpaceBornFarField .neumann k η ω θ =
      (k : ℂ) ^ 2 / (4 * Real.pi) * (2 * fourierExt η (k • (ω - θ))) := by
  rw [halfSpaceBornFarField_eq .neumann k hη, (mirror_eq_self_iff θ).2 hθ]
  simp only [Interface.sign, one_mul]; ring

/-- **Grazing incidence, Dirichlet interface (no-go):** a horizontal plane wave is annihilated by
its sound-soft image, so the Born data vanish identically for every contrast. -/
theorem halfSpaceBornFarField_dirichlet_grazing (k : ℝ) (η : R3 → ℂ) (ω : R3) {θ : R3}
    (hθ : θ 2 = 0) : halfSpaceBornFarField .dirichlet k η ω θ = 0 := by
  have h0 : ∀ y, halfSpaceIncident .dirichlet k θ y = 0 := fun y => by
    simp [halfSpaceIncident, (mirror_eq_self_iff θ).2 hθ, Interface.sign]
  simp [halfSpaceBornFarField, h0]

/-- **Specular geometry:** observing in the reflected direction `ω = θ*` gives the vertical
Fourier line, `A^bc(θ*, θ) = (k²/4π) (F_e(-2kθ₃ e₃) + σ F_e(0))`. -/
theorem halfSpaceBornFarField_specular (bc : Interface) (k : ℝ) {η : R3 → ℂ}
    (hη : Integrable η) (θ : R3) :
    halfSpaceBornFarField bc k η (mirror θ) θ = (k : ℂ) ^ 2 / (4 * Real.pi) *
      (fourierExt η ((-2 * k * θ 2) • e3) + bc.sign * fourierExt η 0) := by
  rw [halfSpaceBornFarField_eq bc k hη, sub_self, smul_zero]
  congr 3
  rw [mirror]
  module

end BornImages

/-! ### Section 5: Surface data, depth attenuation and strength recovery -/

section DepthAttenuation

/-- **Born data on the surface strip:** source at `s`, receiver at `x`,
`d^bc(x, s) = k² ∫ G^bc_k(x, y) η(y) G^bc_k(y, s) dy`. -/
def surfaceBornData (bc : Interface) (k : ℝ) (η : R3 → ℂ) (x s : R3) : ℂ :=
  (k : ℂ) ^ 2 * ∫ y, halfSpaceGreen bc k x y * η y * halfSpaceGreen bc k y s

/-- **Dirichlet surface no-go:** a sound-soft interface forces the field (hence the Born data
recorded on the interface) to vanish, whatever the contrast. -/
theorem surfaceBornData_dirichlet_eq_zero (k : ℝ) (η : R3 → ℂ) {x : R3} (hx : x 2 = 0)
    (s : R3) : surfaceBornData .dirichlet k η x s = 0 := by
  simp [surfaceBornData, halfSpaceGreen_dirichlet_eq_zero k hx]

theorem surfaceBornData_smul (bc : Interface) (k : ℝ) (c : ℂ) (η : R3 → ℂ) (x s : R3) :
    surfaceBornData bc k (c • η) x s = c * surfaceBornData bc k η x s := by
  unfold surfaceBornData
  have h : (fun y => halfSpaceGreen bc k x y * (c • η) y * halfSpaceGreen bc k y s) =
      fun y => c * (halfSpaceGreen bc k x y * η y * halfSpaceGreen bc k y s) := by
    funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h, integral_const_mul]; ring

theorem le_norm_sub_of_depth {x y : R3} {h d : ℝ} (hd : 0 ≤ d) (hxh : x 2 ≤ h) (hy : h + d ≤ y 2) :
    d ≤ ‖x - y‖ := by
  have := abs_apply_two_le (x - y)
  simp only [PiLp.sub_apply] at this
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at this
  linarith

/-- **Depth attenuation of subsurface Born data:** receivers and sources in the strip
`0 ≤ x₃, s₃ ≤ h`, contrast supported at depth `y₃ ≥ h + d`: `‖d^bc(x, s)‖ ≤ k² ‖η‖₁ / (4π² d²)`. -/
theorem norm_surfaceBornData_le (bc : Interface) (k : ℝ) {η : R3 → ℂ} (hη : Integrable η)
    {h d : ℝ} (hh : 0 ≤ h) (hd : 0 < d) (hsupp : ∀ y : R3, y 2 < h + d → η y = 0)
    {x s : R3} (hx0 : 0 ≤ x 2) (hxh : x 2 ≤ h) (hs0 : 0 ≤ s 2) (hsh : s 2 ≤ h) :
    ‖surfaceBornData bc k η x s‖ ≤ k ^ 2 * (∫ y, ‖η y‖) / (4 * Real.pi ^ 2 * d ^ 2) := by
  set C := (2 * Real.pi * d)⁻¹
  have hC : 0 ≤ C := by positivity
  have hpt : ∀ y, ‖halfSpaceGreen bc k x y * η y * halfSpaceGreen bc k y s‖ ≤ C * C * ‖η y‖ := by
    intro y
    by_cases hy : y 2 < h + d
    · simp [hsupp y hy]
    replace hy := not_lt.1 hy
    have hy0 : 0 ≤ y 2 := by linarith
    have hd1 : d ≤ ‖x - y‖ := le_norm_sub_of_depth hd.le hxh hy
    have hd2 : d ≤ ‖s - y‖ := le_norm_sub_of_depth hd.le hsh hy
    have g1 : ‖halfSpaceGreen bc k x y‖ ≤ C :=
      (norm_halfSpaceGreen_le_of_upper bc k hx0 hy0 (by linarith)).trans
        (inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos]))
    have g2 : ‖halfSpaceGreen bc k y s‖ ≤ C := by
      rw [halfSpaceGreen_symm]
      exact (norm_halfSpaceGreen_le_of_upper bc k hs0 hy0 (by linarith)).trans
        (inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos]))
    rw [norm_mul, norm_mul]
    calc _ ≤ C * ‖η y‖ * C := by gcongr
      _ = C * C * ‖η y‖ := by ring
  have hint := norm_integral_le_of_norm_le (hη.norm.const_mul (C * C))
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at hint
  unfold surfaceBornData
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc _ ≤ k ^ 2 * (C * C * ∫ y, ‖η y‖) := by gcongr
    _ = _ := by
        have : 0 < Real.pi * d := by positivity
        simp only [C]; field_simp; ring

/-- **Strength recovery (upper bound):** for `η = c η₀` with known profile `η₀` and noisy data
`‖d_obs - c a₀‖ ≤ ε`, `a₀ ≠ 0`, the estimate `d_obs / a₀` has error at most `ε / ‖a₀‖`. -/
theorem strength_recovery_error_le {a₀ c dobs : ℂ} {ε : ℝ} (ha : a₀ ≠ 0)
    (hd : ‖dobs - c * a₀‖ ≤ ε) : ‖dobs / a₀ - c‖ ≤ ε / ‖a₀‖ := by
  have : dobs / a₀ - c = (dobs - c * a₀) / a₀ := by field_simp
  rw [this, norm_div]
  exact div_le_div_of_nonneg_right hd (norm_nonneg _)

/-- **Strength recovery (two-point lower bound):** no estimator `E` beats `ε / (2‖a₀‖)`: for every
`c` one of `c, c + ε/a₀` has data within `ε/2` of an observation on which `E` errs by that much. -/
theorem strength_two_point_lower_bound {a₀ : ℂ} (ha : a₀ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (E : ℂ → ℂ) (c : ℂ) :
    ∃ c' ∈ ({c, c + ε / a₀} : Set ℂ), ∃ dobs : ℂ,
      ‖dobs - c' * a₀‖ ≤ ε / 2 ∧ ε / (2 * ‖a₀‖) ≤ ‖E dobs - c'‖ := by
  set dobs : ℂ := c * a₀ + ((ε / 2 : ℝ) : ℂ)
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h1 : ‖dobs - c * a₀‖ = ε / 2 := by simp only [dobs, add_sub_cancel_left, hn]
  have h2 : ‖dobs - (c + ε / a₀) * a₀‖ = ε / 2 := by
    have : dobs - (c + ε / a₀) * a₀ = -((ε / 2 : ℝ) : ℂ) := by
      simp only [dobs]; field_simp; push_cast; ring
    rw [this, norm_neg, hn]
  have hsep : ‖(c + ε / a₀) - c‖ = ε / ‖a₀‖ := by
    rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
  have htri : ε / ‖a₀‖ ≤ ‖E dobs - c‖ + ‖E dobs - (c + ε / a₀)‖ := by
    rw [← hsep]
    calc ‖(c + ε / a₀) - c‖ = ‖(E dobs - c) - (E dobs - (c + ε / a₀))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have hpos : 0 < ‖a₀‖ := norm_pos_iff.2 ha
  have hhalf : ε / (2 * ‖a₀‖) = (ε / ‖a₀‖) / 2 := by field_simp
  by_cases hc : ε / (2 * ‖a₀‖) ≤ ‖E dobs - c‖
  · exact ⟨c, by simp, dobs, h1.le, hc⟩
  · refine ⟨c + ε / a₀, by simp, dobs, h2.le, ?_⟩
    replace hc := not_le.1 hc
    linarith

/-- **Subsurface depth-attenuation stability (Born level).** Profile `η₀` buried at depth `≥ h + d`
below a strip of sensors, unknown strength `c`, data `d_obs` within `ε` of `c a₀`
(`a₀ = d^bc[η₀](x, s) ≠ 0`):
1. the estimate `d_obs / a₀` recovers `c` to within `ε / ‖a₀‖`;
2. no estimator does better than `2π² d² ε / (k² ‖η₀‖₁)` in the worst case: the error necessarily
grows at least quadratically with depth. -/
theorem subsurface_depth_attenuation_stability (bc : Interface) (k : ℝ) {η₀ : R3 → ℂ}
    (hη : Integrable η₀) {h d : ℝ} (hh : 0 ≤ h) (hd : 0 < d)
    (hsupp : ∀ y : R3, y 2 < h + d → η₀ y = 0) {x s : R3} (hx0 : 0 ≤ x 2) (hxh : x 2 ≤ h)
    (hs0 : 0 ≤ s 2) (hsh : s 2 ≤ h) (ha : surfaceBornData bc k η₀ x s ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (∀ c dobs : ℂ, ‖dobs - surfaceBornData bc k (c • η₀) x s‖ ≤ ε →
        ‖dobs / surfaceBornData bc k η₀ x s - c‖ ≤ ε / ‖surfaceBornData bc k η₀ x s‖) ∧
      ∀ (E : ℂ → ℂ) (c : ℂ), ∃ c' ∈ ({c, c + ε / surfaceBornData bc k η₀ x s} : Set ℂ),
        ∃ dobs : ℂ, ‖dobs - surfaceBornData bc k (c' • η₀) x s‖ ≤ ε / 2 ∧
          2 * Real.pi ^ 2 * d ^ 2 * ε / (k ^ 2 * ∫ y, ‖η₀ y‖) ≤ ‖E dobs - c'‖ := by
  set a₀ := surfaceBornData bc k η₀ x s
  refine ⟨fun c dobs hdat => ?_, fun E c => ?_⟩
  · rw [surfaceBornData_smul] at hdat
    exact strength_recovery_error_le ha hdat
  · obtain ⟨c', hc', dobs, hdat, herr⟩ := strength_two_point_lower_bound ha hε E c
    refine ⟨c', hc', dobs, by rwa [surfaceBornData_smul], le_trans ?_ herr⟩
    have hbound := norm_surfaceBornData_le bc k hη hh hd hsupp hx0 hxh hs0 hsh
    have hpos : 0 < ‖a₀‖ := norm_pos_iff.2 ha
    have hM : 0 < k ^ 2 * ∫ y, ‖η₀ y‖ := by
      have : 0 < k ^ 2 * (∫ y, ‖η₀ y‖) / (4 * Real.pi ^ 2 * d ^ 2) := lt_of_lt_of_le hpos hbound
      have hden : 0 < 4 * Real.pi ^ 2 * d ^ 2 := by positivity
      exact (div_pos_iff_of_pos_right hden).1 this
    calc 2 * Real.pi ^ 2 * d ^ 2 * ε / (k ^ 2 * ∫ y, ‖η₀ y‖)
        = ε / (2 * (k ^ 2 * (∫ y, ‖η₀ y‖) / (4 * Real.pi ^ 2 * d ^ 2))) := by
          field_simp; ring
      _ ≤ ε / (2 * ‖a₀‖) := by
          apply div_le_div_of_nonneg_left hε (by positivity)
          linarith

/-- Neumann kernel between the surface origin and a point: `G^N_k(y, 0) = 2 G_k(y)`. -/
theorem halfSpaceGreen_neumann_origin (k : ℝ) (y : R3) :
    halfSpaceGreen .neumann k y 0 = 2 * helmholtzGreen3D k y := by
  have h0 : mirror (0 : R3) = 0 := by simp [mirror]
  simp [halfSpaceGreen, h0, Interface.sign]; ring

theorem re_helmholtzGreen3D_sq (k : ℝ) (y : R3) :
    (helmholtzGreen3D k y ^ 2).re = Real.cos (2 * k * ‖y‖) / (4 * Real.pi * ‖y‖) ^ 2 := by
  unfold helmholtzGreen3D
  have h : Complex.exp (Complex.I * (k : ℂ) * (‖y‖ : ℂ)) ^ 2 =
      Complex.exp (((2 * k * ‖y‖ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [div_pow, h, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

/-- **Non-vacuity:** for every depth `d > 0` there is a wavenumber `k > 0` and an integrable profile
`η₀ = 1_{B((d+1)e₃, 1)}` buried at depth `≥ d` whose Neumann surface datum at the origin is
nonzero, so `subsurface_depth_attenuation_stability` applies with `h = 0`, `x = s = 0`. -/
theorem subsurface_profile_nonvacuous {d : ℝ} (hd : 0 < d) :
    ∃ k : ℝ, 0 < k ∧ ∃ η₀ : R3 → ℂ, Integrable η₀ ∧ (∀ y : R3, y 2 < 0 + d → η₀ y = 0) ∧
      surfaceBornData .neumann k η₀ 0 0 ≠ 0 := by
  set c : R3 := (d + 1) • e3
  set B := closedBall c 1
  set k : ℝ := (2 * (d + 2))⁻¹
  have hk : 0 < k := by positivity
  set η₀ : R3 → ℂ := B.indicator fun _ => (1 : ℂ)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hBfin : volume B ≠ ∞ := measure_closedBall_lt_top.ne
  have hdepth : ∀ y ∈ B, d ≤ y 2 := by
    intro y hy
    have h1 := abs_apply_two_le (y - c)
    have h2 : ‖y - c‖ ≤ 1 := by simpa [B, dist_eq_norm] using hy
    have h3 : (y - c) 2 = y 2 - (d + 1) := by simp [c, e3]
    rw [h3] at h1
    linarith [neg_abs_le (y 2 - (d + 1))]
  have hnorm : ∀ y ∈ B, ‖y‖ ≤ d + 2 := by
    intro y hy
    have h2 : ‖y - c‖ ≤ 1 := by simpa [B, dist_eq_norm] using hy
    have hc : ‖c‖ = d + 1 := by
      simp only [c, norm_smul, norm_e3, Real.norm_eq_abs, mul_one]; rw [abs_of_pos (by linarith)]
    calc ‖y‖ = ‖(y - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ d + 2 := by rw [hc]; linarith
  have hη : Integrable η₀ := (integrableOn_const hBfin).integrable_indicator hB
  refine ⟨k, hk, η₀, hη, fun y hy => ?_, ?_⟩
  · have : y ∉ B := fun hyB => by linarith [hdepth y hyB]
    simp [η₀, this]
  -- integrand is `1_B · 4 G_k(y)²`
  set f : R3 → ℂ := fun y => 4 * helmholtzGreen3D k y ^ 2
  have hfun : (fun y => halfSpaceGreen .neumann k 0 y * η₀ y * halfSpaceGreen .neumann k y 0) =
      B.indicator f := by
    funext y
    rw [halfSpaceGreen_symm, halfSpaceGreen_neumann_origin]
    by_cases hy : y ∈ B
    · simp [η₀, f, hy]; ring
    · simp [η₀, f, hy]
  have hfint : IntegrableOn f B := by
    have hmeas : AEStronglyMeasurable f (volume.restrict B) :=
      ((measurable_helmholtzGreen3D k).pow_const 2 |>.const_mul 4).aestronglyMeasurable
    have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBfin
    refine ⟨hmeas, HasFiniteIntegral.of_bounded (C := 4 * (4 * Real.pi * d)⁻¹ ^ 2) ?_⟩
    filter_upwards [ae_restrict_mem hB] with y hy
    have hyd : d ≤ ‖y‖ := (hdepth y hy).trans (by
      have := abs_apply_two_le y; linarith [le_abs_self (y 2)])
    simp only [f, norm_mul, norm_pow, norm_helmholtzGreen3D, RCLike.norm_ofNat]
    gcongr
  have hre_le : ∀ y ∈ B, 4 * ((1 / 2) / (4 * Real.pi * (d + 2)) ^ 2) ≤ (f y).re := by
    intro y hy
    have hyd : d ≤ ‖y‖ := (hdepth y hy).trans (by
      have := abs_apply_two_le y; linarith [le_abs_self (y 2)])
    have hy2 := hnorm y hy
    have hcos : 1 / 2 ≤ Real.cos (2 * k * ‖y‖) := by
      have hx : 2 * k * ‖y‖ ≤ 1 := by
        simp only [k]; rw [mul_comm 2, mul_assoc, inv_mul_le_iff₀ (by positivity)]; linarith
      have hx0 : 0 ≤ 2 * k * ‖y‖ := by positivity
      have := Real.one_sub_sq_div_two_le_cos (x := 2 * k * ‖y‖)
      nlinarith
    have hre : (f y).re = 4 * (Real.cos (2 * k * ‖y‖) / (4 * Real.pi * ‖y‖) ^ 2) := by
      simp only [f]
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, re_helmholtzGreen3D_sq]
    rw [hre]
    have : 0 < ‖y‖ := lt_of_lt_of_le hd hyd
    gcongr
  have hvol : 0 < volume.real B := by
    rw [Measure.real, volume_closedBall_R3 c zero_le_one]
    simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 4 * Real.pi / 3 * 1 ^ 3)]
    positivity
  have hpos : 0 < (∫ y in B, f y).re := by
    rw [← RCLike.re_to_complex, ← integral_re hfint]
    have := setIntegral_ge_of_const_le_real hB hBfin hre_le (hfint.re)
    have hm : 0 < 4 * ((1 / 2) / (4 * Real.pi * (d + 2)) ^ 2) := by positivity
    simp only [RCLike.re_to_complex]
    nlinarith
  unfold surfaceBornData
  rw [hfun, integral_indicator hB]
  intro h0
  have hk2 : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hk.ne')
  have := (mul_eq_zero.1 h0).resolve_left hk2
  rw [this, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end DepthAttenuation

end MathlibExt.Analysis.Scattering.HalfSpaceBoundaryTomography3D
