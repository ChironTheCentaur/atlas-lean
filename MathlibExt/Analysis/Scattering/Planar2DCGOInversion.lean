/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-!
# Planar (`d = 2`) CGO Wavevectors, the `∂̄` Link, the 2D Obstruction, and Born-Level
  Fixed-Energy Inversion

Track F rung F2. The planar complex null shell `{ζ ∈ ℂ² : ζ · ζ = k²}` is one complex dimension,
parametrized by `z ∈ ℂ \ {0}` through `ζ(z) = (k/2)(z + z⁻¹, i(z − z⁻¹))`.

1. **Null shell, PDE, `∂̄` link** (`cdotND_planarZeta_self`, `helmholtz_planarCGO`,
   `evalRND_planarZeta`, `differentiableAt_planarCGO`, `tendsto_planarCGO_zeroEnergy`):
   `ζ(z) · ζ(z) = k²`, `(Δ + k²) e^{i ζ(z)·x} = 0`, `ζ(z)·x = (k/2)(z w + z⁻¹ w̄)` with
   `w = x₀ + i x₁`, so `z ↦ e^{i ζ(z)·x}` is holomorphic on `ℂ \ {0}` (`∂̄_z = 0`), and at
   `z = 2κ/k` it tends, as `k → 0`, to the zero-energy CGO `e^{i κ w}` of the Beltrami / Nachman
   `∂̄` method (`BeltramiCGOInversion`).
2. **Growth and the unit circle** (`norm_sq_planarZeta_im`, `norm_sq_planarZeta_re`,
   `tendsto_norm_planarZeta_im`, `planarZeta_im_eq_zero_iff`):
   `‖Im ζ(z)‖ = (|k|/2) | |z| − |z|⁻¹ | → ∞` as `|z| → ∞`; `ζ(z)` is real iff `|z| = 1`.
3. **2D obstruction** (`planar_cgo_obstruction`, `planar_cgo_growth_bounded`): two shell vectors
   with REAL nonzero difference `ξ` have `Im ζ₁ = 0` or `‖Im ζ₁‖² = ‖ξ‖²/4 − k²`. The `d ≥ 3`
   route of `FaddeevCGOInversionND` (fixed `ξ`, `‖Im ζ‖ → ∞`) does not exist in the plane.
4. **Fixed-energy coverage** (`planarZeta_planarPartner`, `exists_planarZeta_two_re`,
   `exists_physical_pair`, `exists_unimodular_pair`): with the partner `z⋆ = −1/z̄`,
   `Re ζ(z⋆) = −Re ζ(z)`, `Im ζ(z⋆) = Im ζ(z)`; CGO pairs `(z, z⋆)` reach `|ξ| ≥ 2k` and
   physical unit-circle pairs reach `|ξ| ≤ 2k`, so unimodular pairs cover all of `ℝ²`.
5. **Born-level transform, `|z| → ∞`, uniqueness, stability** (`planarBornTransform_eq_fourier`,
   `planarBornTransform_partner`, `tendsto_planarBornTransform_partner`,
   `planar_born_global_uniqueness`, `planar_born_L2_holder_stability`,
   `planar_born_exact_data_meets_noise`): on unimodular pairs the Born transform is exactly a
   Fourier coefficient; along `|z| → ∞` the pair `(z, z⋆)` reads ever higher frequencies and the
   transform tends to `0` (Riemann–Lebesgue), so "recovery as `|z| → ∞`" holds only in this moving
   frequency sense; fixed-energy data on all unimodular pairs determines `η`, with
   `O(δ^{2α/(2α+2)})` `L²(ℝ²)` Hölder stability.

**Scope (honest).** Sections 5–6 are the Born (linearized) transform. The NONLINEAR 2D CGO
transform (Nachman / Novikov `∂̄` equation in `z`, Bukhgeim fixed-energy uniqueness) is not
formalized here: it needs a planar Faddeev Green function bound, which by item 3 cannot come from
the `d ≥ 3` fixed-`ξ` limit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.Planar2DCGOInversion

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace
open scoped ComplexConjugate ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/-! ### Section 1: planar CGO wavevectors `ζ(z)`, the null shell, and the Helmholtz PDE -/

section PlanarZeta

/-- The plane `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
abbrev R2 := Rd 2

theorem inner_R2 (x y : R2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_sq_R2 (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_R2]; ring

/-- The complex wavevector in `ℂ²` with complex components `(a, b)`. -/
def ofComps (a b : ℂ) : ComplexVec 2 :=
  ⟨!₂[a.re, b.re], !₂[a.im, b.im]⟩

theorem cdotND_ofComps (a b c e : ℂ) :
    cdotND (ofComps a b) (ofComps c e) = a * c + b * e := by
  apply Complex.ext <;>
    simp [cdotND, ofComps, inner_R2, Complex.mul_re, Complex.mul_im] <;> ring

theorem evalRND_ofComps (a b : ℂ) (x : R2) :
    evalRND (ofComps a b) x = a * (x 0 : ℂ) + b * (x 1 : ℂ) := by
  apply Complex.ext <;>
    simp [evalRND, ofComps, inner_R2, Complex.mul_re, Complex.mul_im]

/-- First complex component `ζ₀(z) = (k/2)(z + z⁻¹)`. -/
def zeta0 (k : ℝ) (z : ℂ) : ℂ := ((k : ℂ) / 2) * (z + z⁻¹)

/-- Second complex component `ζ₁(z) = (k/2) i (z − z⁻¹)`. -/
def zeta1 (k : ℝ) (z : ℂ) : ℂ := ((k : ℂ) / 2) * (Complex.I * (z - z⁻¹))

/-- **Planar CGO wavevector** `ζ(z) = (k/2)(z + z⁻¹, i(z − z⁻¹)) ∈ ℂ²`, `z ∈ ℂ \ {0}`. -/
def planarZeta (k : ℝ) (z : ℂ) : ComplexVec 2 :=
  ofComps (zeta0 k z) (zeta1 k z)

/-- **Null shell:** `ζ(z) · ζ(z) = k²` for every `z ≠ 0`. -/
theorem cdotND_planarZeta_self (k : ℝ) {z : ℂ} (hz : z ≠ 0) :
    cdotND (planarZeta k z) (planarZeta k z) = (k : ℂ) ^ 2 := by
  have h : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  rw [planarZeta, cdotND_ofComps, zeta0, zeta1]
  linear_combination ((k : ℂ) ^ 2) * h + (((k : ℂ) / 2) ^ 2 * (z - z⁻¹) ^ 2) * Complex.I_sq

/-- **Classical 2D Helmholtz PDE** `(Δ + k²) e^{i ζ(z)·x} = 0` on `ℝ²`, every `z ≠ 0`. -/
theorem helmholtz_planarCGO (k : ℝ) {z : ℂ} (hz : z ≠ 0) (x : R2) :
    Laplacian.laplacian (cgoPlaneWaveND (planarZeta k z)) x +
      (k : ℂ) ^ 2 * cgoPlaneWaveND (planarZeta k z) x = 0 := by
  simpa [cdotND_planarZeta_self k hz] using laplacian_cgoPlaneWaveND (planarZeta k z) x

/-- Complex coordinate `w = x₀ + i x₁` of `x ∈ ℝ²`. -/
def toC (x : R2) : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)

/-- Its conjugate `w̄ = x₀ − i x₁`. -/
def toCbar (x : R2) : ℂ := (x 0 : ℂ) - Complex.I * (x 1 : ℂ)

theorem toCbar_eq_conj (x : R2) : toCbar x = conj (toC x) := by
  apply Complex.ext <;> simp [toC, toCbar]

/-- **Complex-coordinate phase:** `ζ(z) · x = (k/2)(z w + z⁻¹ w̄)` with `w = x₀ + i x₁`. -/
theorem evalRND_planarZeta (k : ℝ) (z : ℂ) (x : R2) :
    evalRND (planarZeta k z) x = ((k : ℂ) / 2) * (z * toC x + z⁻¹ * toCbar x) := by
  rw [planarZeta, evalRND_ofComps, zeta0, zeta1, toC, toCbar]
  ring

theorem cgoPlaneWaveND_planarZeta (k : ℝ) (z : ℂ) (x : R2) :
    cgoPlaneWaveND (planarZeta k z) x =
      Complex.exp (Complex.I * (((k : ℂ) / 2) * (z * toC x + z⁻¹ * toCbar x))) := by
  rw [cgoPlaneWaveND, evalRND_planarZeta]

/-- **The `∂̄` link:** for fixed `x ∈ ℝ²`, the CGO `z ↦ e^{i ζ(z)·x}` is holomorphic on
`ℂ \ {0}` (`∂̄_z e^{i ζ(z)·x} = 0`), the structural fact behind the 2D `∂̄` method. -/
theorem differentiableAt_planarCGO (k : ℝ) (x : R2) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => cgoPlaneWaveND (planarZeta k z) x) z := by
  simp_rw [cgoPlaneWaveND_planarZeta]
  have hinv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) z := differentiableAt_inv hz
  exact (((differentiableAt_id.mul_const (toC x)).add (hinv.mul_const (toCbar x))).const_mul
    ((k : ℂ) / 2) |>.const_mul Complex.I).cexp

/-- Zero-energy rescaling: at `z = 2κ/k` the phase is `κ w + (k²/(4κ)) w̄`. -/
theorem evalRND_planarZeta_rescaled {k : ℝ} (hk : k ≠ 0) {κ : ℂ} (hκ : κ ≠ 0) (x : R2) :
    evalRND (planarZeta k (2 * κ / k)) x = κ * toC x + ((k : ℂ) ^ 2 / (4 * κ)) * toCbar x := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [evalRND_planarZeta]
  field_simp
  ring

/-- **Zero-energy (Beltrami / Nachman `∂̄`) limit:** with `z = 2κ/k`, the fixed-energy planar CGO
`e^{i ζ(z)·x}` tends to the zero-energy CGO `e^{i κ w}` (`w = x₀ + i x₁`) as `k → 0`. -/
theorem tendsto_planarCGO_zeroEnergy {κ : ℂ} (hκ : κ ≠ 0) (x : R2) :
    Tendsto (fun k : ℝ => cgoPlaneWaveND (planarZeta k (2 * κ / k)) x) (𝓝[≠] 0)
      (𝓝 (Complex.exp (Complex.I * (κ * toC x)))) := by
  let f : ℝ → ℂ := fun k =>
    Complex.exp (Complex.I * (κ * toC x + ((k : ℂ) ^ 2 / (4 * κ)) * toCbar x))
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = Complex.exp (Complex.I * (κ * toC x)) := by simp [f]
  have hlim : Tendsto f (𝓝[≠] 0) (𝓝 (Complex.exp (Complex.I * (κ * toC x)))) := by
    rw [← hf0]; exact (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  simp only [f, cgoPlaneWaveND, evalRND_planarZeta_rescaled hk hκ x]

end PlanarZeta

/-! ### Section 2: real and imaginary parts of `ζ(z)`, growth as `|z| → ∞`, and the unit circle -/

section PlanarZetaParts

theorem planarZeta_re_apply0 (k : ℝ) (z : ℂ) :
    (planarZeta k z).re 0 = k / 2 * (z.re + z.re / Complex.normSq z) := by
  simp [planarZeta, ofComps, zeta0, Complex.mul_re, Complex.inv_re]

theorem planarZeta_re_apply1 (k : ℝ) (z : ℂ) :
    (planarZeta k z).re 1 = -(k / 2 * (z.im + z.im / Complex.normSq z)) := by
  simp [planarZeta, ofComps, zeta1, Complex.mul_re, Complex.mul_im, Complex.inv_im]; ring

theorem planarZeta_im_apply0 (k : ℝ) (z : ℂ) :
    (planarZeta k z).im 0 = k / 2 * (z.im - z.im / Complex.normSq z) := by
  simp [planarZeta, ofComps, zeta0, Complex.mul_im, Complex.inv_im, sub_eq_add_neg, neg_div]

theorem planarZeta_im_apply1 (k : ℝ) (z : ℂ) :
    (planarZeta k z).im 1 = k / 2 * (z.re - z.re / Complex.normSq z) := by
  simp [planarZeta, ofComps, zeta1, Complex.mul_re, Complex.mul_im, Complex.inv_re]

/-- **Imaginary growth:** `‖Im ζ(z)‖² = (k²/4)(|z| − |z|⁻¹)²` for `z ≠ 0`. -/
theorem norm_sq_planarZeta_im (k : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖(planarZeta k z).im‖ ^ 2 = k ^ 2 / 4 * (‖z‖ - ‖z‖⁻¹) ^ 2 := by
  have hN : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← hN, Complex.normSq_apply]; ring
  rw [norm_sq_R2, planarZeta_im_apply0, planarZeta_im_apply1, hN]
  field_simp
  linear_combination (4 * k ^ 2 * (‖z‖ ^ 2 - 1) ^ 2) * hre

/-- **Real growth:** `‖Re ζ(z)‖² = (k²/4)(|z| + |z|⁻¹)²` for `z ≠ 0`. -/
theorem norm_sq_planarZeta_re (k : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖(planarZeta k z).re‖ ^ 2 = k ^ 2 / 4 * (‖z‖ + ‖z‖⁻¹) ^ 2 := by
  have hN : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← hN, Complex.normSq_apply]; ring
  rw [norm_sq_R2, planarZeta_re_apply0, planarZeta_re_apply1, hN]
  field_simp
  linear_combination (4 * k ^ 2) * hre

theorem norm_planarZeta_im (k : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖(planarZeta k z).im‖ = |k| / 2 * |‖z‖ - ‖z‖⁻¹| := by
  have h := norm_sq_planarZeta_im k hz
  have h2 : (|k| / 2 * |‖z‖ - ‖z‖⁻¹|) ^ 2 = k ^ 2 / 4 * (‖z‖ - ‖z‖⁻¹) ^ 2 := by
    rw [mul_pow, div_pow, sq_abs, sq_abs]; ring
  rw [← h2] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- **CGO growth as `|z| → ∞`:** `‖Im ζ(z)‖ → ∞` along the cobounded filter, for `k ≠ 0`. -/
theorem tendsto_norm_planarZeta_im {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun z : ℂ => ‖(planarZeta k z).im‖) (Bornology.cobounded ℂ) atTop := by
  have hk' : 0 < |k| / 2 := by positivity
  have hlow : Tendsto (fun z : ℂ => |k| / 2 * (‖z‖ - 1)) (Bornology.cobounded ℂ) atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cobounded_atTop |>.const_mul_atTop hk')
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz1
  have hz : z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [norm_planarZeta_im k hz]
  have hinv : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
  have hnn : 0 ≤ ‖z‖ - ‖z‖⁻¹ := by linarith
  rw [abs_of_nonneg hnn]
  gcongr

/-- **Physical (real) wavevectors are exactly the unit circle:** for `k ≠ 0`, `z ≠ 0`,
`Im ζ(z) = 0 ↔ |z| = 1`. -/
theorem planarZeta_im_eq_zero_iff {k : ℝ} (hk : k ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (planarZeta k z).im = 0 ↔ ‖z‖ = 1 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [← norm_eq_zero, norm_planarZeta_im k hz]
  have hk2 : 0 < |k| / 2 := by positivity
  rw [mul_eq_zero, abs_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · have : ‖z‖ * ‖z‖ = 1 := by
        calc ‖z‖ * ‖z‖ = ‖z‖ * ‖z‖⁻¹ := by rw [← h]
          _ = 1 := mul_inv_cancel₀ hr.ne'
      nlinarith
  · intro h; right; rw [h, inv_one]

end PlanarZetaParts

/-! ### Section 3: the 2D obstruction to the `d ≥ 3` Sylvester–Uhlmann limit -/

section Obstruction

theorem shell_parts {k : ℝ} {ζ : ComplexVec 2} (h : cdotND ζ ζ = (k : ℂ) ^ 2) :
    ‖ζ.re‖ ^ 2 - ‖ζ.im‖ ^ 2 = k ^ 2 ∧ ⟪ζ.re, ζ.im⟫ = 0 := by
  rw [cdotND_self] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add] at him
  refine ⟨?_, ?_⟩
  · rw [hre]; norm_cast
  · have : (k : ℂ) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by norm_cast
    rw [this, Complex.ofReal_im] at him
    linarith

/-- **2D obstruction (why `d = 2` is harder than `d ≥ 3`):** if `ζ₁, ζ₂ ∈ ℂ²` both lie on the
null shell `ζ · ζ = k²` and `ζ₁ − ζ₂ = ξ` is a nonzero REAL vector, then either `Im ζ₁ = 0` or
`‖Im ζ₁‖² = ‖ξ‖²/4 − k²`. So at fixed `ξ` the CGO growth `‖Im ζ₁‖` is pinned, and the `s → ∞`
Sylvester–Uhlmann limit used by `FaddeevCGOInversionND` (which needs a third, transverse
direction) has no planar analogue. -/
theorem planar_cgo_obstruction {k : ℝ} (ζ₁ ζ₂ : ComplexVec 2)
    (h₁ : cdotND ζ₁ ζ₁ = (k : ℂ) ^ 2) (h₂ : cdotND ζ₂ ζ₂ = (k : ℂ) ^ 2) {ξ : R2} (hξ : ξ ≠ 0)
    (hre : ζ₁.re - ζ₂.re = ξ) (him : ζ₁.im = ζ₂.im) :
    ζ₁.im = 0 ∨ ‖ζ₁.im‖ ^ 2 = ‖ξ‖ ^ 2 / 4 - k ^ 2 := by
  obtain ⟨n₁, o₁⟩ := shell_parts h₁
  obtain ⟨n₂, o₂⟩ := shell_parts h₂
  rw [← him] at n₂ o₂
  by_cases hv : ζ₁.im = 0
  · exact Or.inl hv
  right
  rw [norm_sq_R2, norm_sq_R2] at n₁ n₂
  rw [inner_R2] at o₁ o₂
  rw [norm_sq_R2, norm_sq_R2]
  have h0 : ξ 0 = ζ₁.re 0 - ζ₂.re 0 := by rw [← hre]; rfl
  have h1 : ξ 1 = ζ₁.re 1 - ζ₂.re 1 := by rw [← hre]; rfl
  rw [h0, h1]
  set p0 := ζ₁.re 0; set p1 := ζ₁.re 1; set q0 := ζ₂.re 0; set q1 := ζ₂.re 1
  set v0 := ζ₁.im 0; set v1 := ζ₁.im 1
  have hξ' : (p0 - q0) ^ 2 + (p1 - q1) ^ 2 ≠ 0 := by
    intro h
    apply hξ
    have := norm_sq_R2 ξ
    rw [h0, h1, h] at this
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hv' : v0 ≠ 0 ∨ v1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hv
    ext i; fin_cases i
    · exact hc.1
    · exact hc.2
  -- `e = p − q` and `2a = p + q` are both orthogonal to `v`, and `⟨a, e⟩ = 0`.
  have hcross : (p0 + q0) * (p1 - q1) - (p1 + q1) * (p0 - q0) = 0 := by
    rcases hv' with hv0 | hv1
    · apply mul_left_cancel₀ hv0
      linear_combination 2 * p1 * o₂ - 2 * q1 * o₁
    · apply mul_left_cancel₀ hv1
      linear_combination 2 * q0 * o₁ - 2 * p0 * o₂
  have hdot : (p0 + q0) * (p0 - q0) + (p1 + q1) * (p1 - q1) = 0 := by linear_combination n₁ - n₂
  have hprod : ((p0 + q0) ^ 2 + (p1 + q1) ^ 2) * ((p0 - q0) ^ 2 + (p1 - q1) ^ 2) = 0 := by
    linear_combination ((p0 + q0) * (p0 - q0) + (p1 + q1) * (p1 - q1)) * hdot +
      ((p0 + q0) * (p1 - q1) - (p1 + q1) * (p0 - q0)) * hcross
  have ha : (p0 + q0) ^ 2 + (p1 + q1) ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_right hξ'
  have ha0 : p0 + q0 = 0 := by nlinarith
  have ha1 : p1 + q1 = 0 := by nlinarith
  have hq0 : q0 = -p0 := by linarith
  have hq1 : q1 = -p1 := by linarith
  rw [hq0, hq1]
  linear_combination -n₁

/-- Corollary: at a fixed nonzero real frequency, planar shell pairs have bounded growth,
`‖Im ζ₁‖² ≤ max (‖ξ‖²/4 − k²) 0`. -/
theorem planar_cgo_growth_bounded {k : ℝ} (ζ₁ ζ₂ : ComplexVec 2)
    (h₁ : cdotND ζ₁ ζ₁ = (k : ℂ) ^ 2) (h₂ : cdotND ζ₂ ζ₂ = (k : ℂ) ^ 2) {ξ : R2} (hξ : ξ ≠ 0)
    (hre : ζ₁.re - ζ₂.re = ξ) (him : ζ₁.im = ζ₂.im) :
    ‖ζ₁.im‖ ^ 2 ≤ max (‖ξ‖ ^ 2 / 4 - k ^ 2) 0 := by
  rcases planar_cgo_obstruction ζ₁ ζ₂ h₁ h₂ hξ hre him with h | h
  · rw [h, norm_zero]; simp
  · rw [h]; exact le_max_left _ _

end Obstruction

/-! ### Section 4: unimodular planar pairs, the partner `−1/z̄`, and fixed-energy coverage -/

section UnimodularPairs

/-- The CGO partner `z⋆ = −z / |z|² = −1/z̄` of `z`. -/
def planarPartner (z : ℂ) : ℂ := ⟨-z.re / Complex.normSq z, -z.im / Complex.normSq z⟩

theorem normSq_planarPartner {z : ℂ} (hz : z ≠ 0) :
    Complex.normSq (planarPartner z) = (Complex.normSq z)⁻¹ := by
  have hN : Complex.normSq z ≠ 0 := Complex.normSq_eq_zero.not.mpr hz
  rw [Complex.normSq_apply, planarPartner]
  simp only
  rw [Complex.normSq_apply] at hN ⊢
  field_simp

theorem planarPartner_ne_zero {z : ℂ} (hz : z ≠ 0) : planarPartner z ≠ 0 := by
  intro h
  have := normSq_planarPartner hz
  rw [h, map_zero] at this
  exact (inv_ne_zero (Complex.normSq_eq_zero.not.mpr hz)) this.symm

/-- **Partner identity:** `Re ζ(z⋆) = −Re ζ(z)` and `Im ζ(z⋆) = Im ζ(z)`. -/
theorem planarZeta_planarPartner (k : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (planarZeta k (planarPartner z)).re = -(planarZeta k z).re ∧
      (planarZeta k (planarPartner z)).im = (planarZeta k z).im := by
  have hN : Complex.normSq z ≠ 0 := Complex.normSq_eq_zero.not.mpr hz
  have hP := normSq_planarPartner hz
  have hre : (planarPartner z).re = -z.re / Complex.normSq z := rfl
  have him : (planarPartner z).im = -z.im / Complex.normSq z := rfl
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.neg_apply, planarZeta_re_apply0,
      planarZeta_re_apply1, planarZeta_im_apply0, planarZeta_im_apply1, hP, hre, him] <;>
    field_simp <;> ring

/-- On the unit circle `ζ(z)` is real: `Re ζ(z) = k (Re z, −Im z)`, `Im ζ(z) = 0`. -/
theorem planarZeta_of_norm_eq_one (k : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (planarZeta k z).re = !₂[k * z.re, -(k * z.im)] ∧ (planarZeta k z).im = 0 := by
  have hN : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [planarZeta_re_apply0, planarZeta_re_apply1, planarZeta_im_apply0,
      planarZeta_im_apply1, hN] <;> ring

/-- **CGO coverage** (`|ξ| ≥ 2k`): the pair `(z, z⋆)` has `Re ζ(z) − Re ζ(z⋆) = 2 Re ζ(z) = ξ`. -/
theorem exists_planarZeta_two_re {k : ℝ} (hk : 0 < k) {ξ : R2} (hξ : 2 * k ≤ ‖ξ‖) :
    ∃ z : ℂ, z ≠ 0 ∧ (2 : ℝ) • (planarZeta k z).re = ξ := by
  obtain ⟨n, hn, hn0, hkn⟩ : ∃ n : ℝ, n = ‖ξ‖ ∧ 0 < n ∧ 2 * k ≤ n := ⟨‖ξ‖, rfl, by linarith, hξ⟩
  have hξn : ξ 0 ^ 2 + ξ 1 ^ 2 = n ^ 2 := by rw [hn, norm_sq_R2]
  -- a root `r > 0` of `k r² − n r + k = 0`
  obtain ⟨r, hr0, hkr⟩ : ∃ r : ℝ, 0 < r ∧ k * (r ^ 2 + 1) = n * r := by
    have hdisc : 0 ≤ n ^ 2 - 4 * k ^ 2 := by nlinarith
    obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ ^ 2 = n ^ 2 - 4 * k ^ 2 :=
      ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt hdisc⟩
    refine ⟨(n + σ) / (2 * k), by positivity, ?_⟩
    field_simp
    linear_combination hσ
  have hN : Complex.normSq (⟨r * ξ 0 / n, -(r * ξ 1) / n⟩ : ℂ) = r ^ 2 := by
    rw [Complex.normSq_apply]
    simp only
    field_simp
    linear_combination hξn
  refine ⟨⟨r * ξ 0 / n, -(r * ξ 1) / n⟩, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at hN
    nlinarith
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, planarZeta_re_apply0, hN]
      field_simp
      linear_combination ξ 0 * hkr
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, planarZeta_re_apply1, hN]
      field_simp
      linear_combination ξ 1 * hkr

/-- **Physical coverage** (`|ξ| ≤ 2k`): two unit-circle (real, propagating) wavevectors with
`Re ζ(z₁) − Re ζ(z₂) = ξ`. -/
theorem exists_physical_pair {k : ℝ} (hk : 0 < k) {ξ : R2} (hξ : ‖ξ‖ ≤ 2 * k) :
    ∃ z₁ z₂ : ℂ, ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 ∧ (planarZeta k z₁).re - (planarZeta k z₂).re = ξ := by
  by_cases h0 : ξ = 0
  · exact ⟨1, 1, by simp, by simp, by rw [sub_self, h0]⟩
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
  have hξn : ξ 0 ^ 2 + ξ 1 ^ 2 = ‖ξ‖ ^ 2 := (norm_sq_R2 ξ).symm
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (1 + s ^ 2) * ‖ξ‖ ^ 2 = 4 * k ^ 2 := by
    have hd : 0 ≤ 4 * k ^ 2 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
    refine ⟨Real.sqrt (4 * k ^ 2 - ‖ξ‖ ^ 2) / ‖ξ‖, ?_⟩
    rw [div_pow, Real.sq_sqrt hd]
    field_simp
    ring
  let z₁ : ℂ := ⟨(ξ 0 + s * ξ 1) / (2 * k), (s * ξ 0 - ξ 1) / (2 * k)⟩
  let z₂ : ℂ := ⟨(-ξ 0 + s * ξ 1) / (2 * k), (s * ξ 0 + ξ 1) / (2 * k)⟩
  have hunit : ∀ z : ℂ, Complex.normSq z = 1 → ‖z‖ = 1 := fun z hz => by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz] at h
    nlinarith [norm_nonneg z]
  have h₁ : ‖z₁‖ = 1 := hunit _ (by
    rw [Complex.normSq_apply]; simp only [z₁]; field_simp
    linear_combination (1 + s ^ 2) * hξn + hs)
  have h₂ : ‖z₂‖ = 1 := hunit _ (by
    rw [Complex.normSq_apply]; simp only [z₂]; field_simp
    linear_combination (1 + s ^ 2) * hξn + hs)
  refine ⟨z₁, z₂, h₁, h₂, ?_⟩
  rw [(planarZeta_of_norm_eq_one k h₁).1, (planarZeta_of_norm_eq_one k h₂).1]
  ext i; fin_cases i
  · simp only [z₁, z₂]; simp; field_simp; ring
  · simp only [z₁, z₂]; simp; field_simp; ring

/-- **Fixed-energy coverage of the whole frequency plane by unimodular planar pairs:** for every
`ξ ∈ ℝ²` there are `z₁, z₂ ≠ 0` with `Im ζ(z₁) = Im ζ(z₂)` and `Re ζ(z₁) − Re ζ(z₂) = ξ`
(CGO pairs `(z, z⋆)` for `|ξ| ≥ 2k`, physical pairs on the unit circle for `|ξ| ≤ 2k`). -/
theorem exists_unimodular_pair {k : ℝ} (hk : 0 < k) (ξ : R2) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ (planarZeta k z₁).im = (planarZeta k z₂).im ∧
      (planarZeta k z₁).re - (planarZeta k z₂).re = ξ := by
  rcases le_total (2 * k) ‖ξ‖ with h | h
  · obtain ⟨z, hz, hre⟩ := exists_planarZeta_two_re hk h
    obtain ⟨hPre, hPim⟩ := planarZeta_planarPartner k hz
    refine ⟨z, planarPartner z, hz, planarPartner_ne_zero hz, hPim.symm, ?_⟩
    rw [hPre, sub_neg_eq_add, ← two_smul ℝ, hre]
  · obtain ⟨z₁, z₂, h₁, h₂, hre⟩ := exists_physical_pair hk h
    refine ⟨z₁, z₂, norm_ne_zero_iff.mp (by rw [h₁]; norm_num),
      norm_ne_zero_iff.mp (by rw [h₂]; norm_num), ?_, hre⟩
    rw [(planarZeta_of_norm_eq_one k h₁).2, (planarZeta_of_norm_eq_one k h₂).2]

end UnimodularPairs

/-! ### Section 5: the Born-level planar CGO transform, `|z| → ∞`, uniqueness and stability -/

section BornTransform

/-- **Born-level planar CGO scattering transform** of `f` on the pair `(z₁, z₂)`:
`t(z₁, z₂) = ∫ e^{i ζ(z₁)·x} f(x) e^{−i ζ(z₂)·x} dx`. -/
def planarBornTransform (k : ℝ) (f : R2 → ℂ) (z₁ z₂ : ℂ) : ℂ :=
  ∫ x, cgoPlaneWaveND (planarZeta k z₁) x *
    Complex.exp (-(Complex.I * evalRND (planarZeta k z₂) x)) * f x

/-- **Exact Fourier identity on unimodular pairs:** if `Im ζ(z₁) = Im ζ(z₂)` then
`t(z₁, z₂) = 𝓕 f (−(2π)⁻¹ • (Re ζ(z₁) − Re ζ(z₂)))`. -/
theorem planarBornTransform_eq_fourier (k : ℝ) (f : R2 → ℂ) {z₁ z₂ : ℂ}
    (him : (planarZeta k z₁).im = (planarZeta k z₂).im) :
    planarBornTransform k f z₁ z₂ =
      𝓕 f ((-(2 * Real.pi)⁻¹) • ((planarZeta k z₁).re - (planarZeta k z₂).re)) := by
  rw [Real.fourier_eq, planarBornTransform]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [cgoPlaneWaveND, ← Complex.exp_add]
  congr 2
  simp only [evalRND, him, inner_smul_right, inner_sub_right, real_inner_comm x]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **The CGO pair `(z, z⋆)` reads the Fourier transform at `ξ(z) = −π⁻¹ Re ζ(z)`.** -/
theorem planarBornTransform_partner (k : ℝ) (f : R2 → ℂ) {z : ℂ} (hz : z ≠ 0) :
    planarBornTransform k f z (planarPartner z) =
      𝓕 f ((-(Real.pi)⁻¹) • (planarZeta k z).re) := by
  obtain ⟨hPre, hPim⟩ := planarZeta_planarPartner k hz
  rw [planarBornTransform_eq_fourier k f hPim.symm, hPre, sub_neg_eq_add, ← two_smul ℝ,
    smul_smul]
  field_simp

/-- **Honest `|z| → ∞` statement:** along `|z| → ∞` the CGO pair `(z, z⋆)` reads `𝓕 f` at
frequencies `‖ξ(z)‖ = (k/2π)(|z| + |z|⁻¹) → ∞`, so by Riemann–Lebesgue the transform tends to `0`.
There is no fixed-frequency limit to recover (compare `planar_cgo_obstruction`). -/
theorem tendsto_planarBornTransform_partner {k : ℝ} (hk : 0 < k) (f : R2 → ℂ) :
    Tendsto (fun z : ℂ => planarBornTransform k f z (planarPartner z))
      (Bornology.cobounded ℂ) (𝓝 0) := by
  have hfreq : Tendsto (fun z : ℂ => (-(Real.pi)⁻¹) • (planarZeta k z).re)
      (Bornology.cobounded ℂ) (cocompact R2) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hlow : Tendsto (fun z : ℂ => k / (2 * Real.pi) * ‖z‖) (Bornology.cobounded ℂ) atTop :=
      tendsto_norm_cobounded_atTop.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz0
    have hz : z ≠ 0 := norm_pos_iff.mp hz0
    have hre := norm_sq_planarZeta_re k hz
    have hre' : ‖(planarZeta k z).re‖ = k / 2 * (‖z‖ + ‖z‖⁻¹) := by
      have h2 : (k / 2 * (‖z‖ + ‖z‖⁻¹)) ^ 2 = k ^ 2 / 4 * (‖z‖ + ‖z‖⁻¹) ^ 2 := by ring
      rw [← h2] at hre
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hre
    rw [norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg Real.pi_pos.le, hre']
    have hsplit : Real.pi⁻¹ * (k / 2 * (‖z‖ + ‖z‖⁻¹)) =
        k / (2 * Real.pi) * ‖z‖ + k / (2 * Real.pi) * ‖z‖⁻¹ := by
      field_simp
    rw [hsplit]
    exact le_add_of_nonneg_right (by positivity)
  have hRL := tendsto_integral_exp_inner_smul_cocompact f
  refine (hRL.comp hfreq).congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz0
  rw [Function.comp_apply, planarBornTransform_partner k f (norm_pos_iff.mp hz0),
    Real.fourier_eq]

/-- Every Fourier coefficient is read by some unimodular planar pair. -/
theorem exists_pair_reading_fourier {k : ℝ} (hk : 0 < k) (f : R2 → ℂ) (w : R2) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ (planarZeta k z₁).im = (planarZeta k z₂).im ∧
      planarBornTransform k f z₁ z₂ = 𝓕 f w := by
  obtain ⟨z₁, z₂, h₁, h₂, him, hre⟩ := exists_unimodular_pair hk ((-(2 * Real.pi)) • w)
  refine ⟨z₁, z₂, h₁, h₂, him, ?_⟩
  rw [planarBornTransform_eq_fourier k f him, hre, smul_smul]
  rw [show -(2 * Real.pi)⁻¹ * -(2 * Real.pi) = 1 by field_simp, one_smul]

end BornTransform

/-! ### Section 6: fixed-energy 2D global uniqueness and Hölder `L²(ℝ²)` stability (Born level) -/

section UniquenessStability

/-- **Fixed-energy 2D global uniqueness (Born level):** for `k > 0`, a bounded measurable
scatterer `X ⊆ closedBall 0 R` and two contrasts `η₁, η₂ ∈ L^∞(X)`, if their planar CGO Born
transforms agree on every unimodular pair `(z₁, z₂)` (`z₁, z₂ ≠ 0`, `Im ζ(z₁) = Im ζ(z₂)`), then
`η₁ = η₂`. -/
theorem planar_born_global_uniqueness {X : Set R2} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R2) R) {k : ℝ} (hk : 0 < k) {η₁ η₂ : LInfRd 2 X}
    (hdata : ∀ z₁ z₂ : ℂ, z₁ ≠ 0 → z₂ ≠ 0 → (planarZeta k z₁).im = (planarZeta k z₂).im →
      planarBornTransform k (contrastExtND X η₁) z₁ z₂ =
        planarBornTransform k (contrastExtND X η₂) z₁ z₂) :
    η₁ = η₂ := by
  have hF_eq : ∀ w : R2, 𝓕 (contrastExtND X η₁) w = 𝓕 (contrastExtND X η₂) w := by
    intro w
    obtain ⟨z₁, z₂, h₁, h₂, him, hre⟩ := exists_unimodular_pair hk ((-(2 * Real.pi)) • w)
    have hw : (-(2 * Real.pi)⁻¹) • ((planarZeta k z₁).re - (planarZeta k z₂).re) = w := by
      rw [hre, smul_smul, show -(2 * Real.pi)⁻¹ * -(2 * Real.pi) = 1 by field_simp, one_smul]
    rw [← hw, ← planarBornTransform_eq_fourier k _ him, ← planarBornTransform_eq_fourier k _ him]
    exact hdata z₁ z₂ h₁ h₂ him
  have h1_int := integrable_contrastExtND hX hR hXsub η₁
  have h2_int := integrable_contrastExtND hX hR hXsub η₂
  have h1_L2 := memLp_two_contrastExtND hX hR hXsub η₁
  have h2_L2 := memLp_two_contrastExtND hX hR hXsub η₂
  have hLp_fourier_eq : (𝓕 (h1_L2.toLp (contrastExtND X η₁)) : L2R 2) =
      𝓕 (h2_L2.toLp (contrastExtND X η₂)) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd h1_int h1_L2, fourier_ae_eq_L2_Rd h2_int h2_L2]
      with ζ h1 h2
    rw [← h1, ← h2, hF_eq ζ]
  have hLp_eq : h1_L2.toLp (contrastExtND X η₁) = h2_L2.toLp (contrastExtND X η₂) :=
    (Lp.fourierTransformₗᵢ (Rd 2) ℂ).injective hLp_fourier_eq
  have hae_vol : contrastExtND X η₁ =ᵐ[volume] contrastExtND X η₂ := by
    filter_upwards [h1_L2.coeFn_toLp, h2_L2.coeFn_toLp, (Lp.ext_iff.mp hLp_eq)]
      with x hx1 hx2 hxeq
    rw [← hx1, ← hx2, hxeq]
  apply Lp.ext
  have hae_res : contrastExtND X η₁ =ᵐ[(volume : Measure R2).restrict X] contrastExtND X η₂ :=
    ae_restrict_of_ae hae_vol
  filter_upwards [hae_res, ae_restrict_mem hX] with x hx hxX
  simpa only [contrastExtND, Set.indicator_of_mem hxX] using hx

/-- **Fixed-energy 2D Hölder `L²(ℝ²)` stability (Born level), rate `δ^{2α/(2α+2)}`:**
let the instrument record, for each frequency label `w` with `‖w‖ ≤ ρ = δ^{-2/(2α+2)}`, a value
`F(w)` within `δ` of the planar CGO Born transform of `η` on SOME unimodular pair that reads
frequency `w` (`Re ζ(z₁) − Re ζ(z₂) = −2π w`). If `η ∈ H^α` with `∫ ‖ζ‖^{2α} |𝓕η|² ≤ S_H²`, the
bandlimited reconstruction from `F` is within `(√ω₂ + S_H) δ^{2α/(2α+2)}` of `η` in `L²(ℝ²)`. -/
theorem planar_born_L2_holder_stability {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R2) R) {k : ℝ} (η : LInfRd 2 X)
    {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) {δ : ℝ} (hδ0 : 0 < δ)
    (hsob_int : Integrable (fun ζ : R2 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R2, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {F : R2 → ℂ} (hF_meas : AEStronglyMeasurable F volume)
    (hnoise : ∀ w ∈ Metric.closedBall (0 : R2) (δ ^ (-(2 / (2 * α + ((2 : ℕ) : ℝ))))),
      ∃ z₁ z₂ : ℂ, (planarZeta k z₁).im = (planarZeta k z₂).im ∧
        (planarZeta k z₁).re - (planarZeta k z₂).re = (-(2 * Real.pi)) • w ∧
        ‖F w - planarBornTransform k (contrastExtND X η) z₁ z₂‖ ≤ δ) :
    let ρ := δ ^ (-(2 / (2 * α + ((2 : ℕ) : ℝ))))
    let η_L2 : L2R 2 := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : R2) ρ).indicator F) 2 (volume : Measure R2),
      ‖cgoBandlimitedReconND ρ F hmem - η_L2‖ ≤
        (Real.sqrt (unitBallVol 2) + S_H) * δ ^ (2 * α / (2 * α + ((2 : ℕ) : ℝ))) := by
  dsimp only
  set ρ : ℝ := δ ^ (-(2 / (2 * α + ((2 : ℕ) : ℝ)))) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hδ0 _
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : R2) ρ,
      ‖F ζ - 𝓕 (contrastExtND X η) ζ‖ ≤ δ := by
    intro ζ hζ
    obtain ⟨z₁, z₂, him, hre, hle⟩ := hnoise ζ hζ
    have hw : (-(2 * Real.pi)⁻¹) • ((planarZeta k z₁).re - (planarZeta k z₂).re) = ζ := by
      rw [hre, smul_smul, show -(2 * Real.pi)⁻¹ * -(2 * Real.pi) = 1 by field_simp, one_smul]
    rwa [planarBornTransform_eq_fourier k _ him, hw] at hle
  let hmem := memLp_indicator_closedBall_of_sub_bound_ND hX hR hXsub η hρ hδ0.le hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let hball := isClosed_closedBall (x := (0 : R2)) (ε := ρ) |>.measurableSet
  let η_L2 : L2R 2 := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
  let Pη : L2R 2 := spectralProj (Metric.closedBall (0 : R2) ρ) hball η_L2
  have hsplit : cgoBandlimitedReconND ρ F hmem - η_L2 =
      (cgoBandlimitedReconND ρ F hmem - Pη) - (η_L2 - Pη) := by abel
  rw [hsplit]
  have hband := norm_cgoBandlimitedReconND_sub_spectralProj_le hX hR hXsub η hρ hδ0.le hF_meas
    hF_err
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η hα hSH hρ
    hsob_int hsob_le
  have hbal := optimal_cutoff_balance_ND 2 (A := Real.sqrt (unitBallVol 2)) (B := S_H) hα hδ0
  calc ‖(cgoBandlimitedReconND ρ F hmem - Pη) - (η_L2 - Pη)‖
      ≤ ‖cgoBandlimitedReconND ρ F hmem - Pη‖ + ‖η_L2 - Pη‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (unitBallVol 2) * δ * ρ ^ (((2 : ℕ) : ℝ) / 2) + S_H / ρ ^ α :=
        add_le_add hband htail
    _ = (Real.sqrt (unitBallVol 2) + S_H) * δ ^ (2 * α / (2 * α + ((2 : ℕ) : ℝ))) := hbal

/-- **Non-vacuity of the stability hypothesis:** exact data `F = 𝓕 η` meets `hnoise` of
`planar_born_L2_holder_stability` for every `δ ≥ 0` and every radius, at any energy `k > 0`. -/
theorem planar_born_exact_data_meets_noise {X : Set R2} {k : ℝ} (hk : 0 < k) (η : LInfRd 2 X)
    {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ) :
    ∀ w ∈ Metric.closedBall (0 : R2) ρ,
      ∃ z₁ z₂ : ℂ, (planarZeta k z₁).im = (planarZeta k z₂).im ∧
        (planarZeta k z₁).re - (planarZeta k z₂).re = (-(2 * Real.pi)) • w ∧
        ‖𝓕 (contrastExtND X η) w - planarBornTransform k (contrastExtND X η) z₁ z₂‖ ≤ δ := by
  intro w _
  obtain ⟨z₁, z₂, _, _, him, hre⟩ := exists_unimodular_pair hk ((-(2 * Real.pi)) • w)
  refine ⟨z₁, z₂, him, hre, ?_⟩
  rw [planarBornTransform_eq_fourier k _ him, hre, smul_smul,
    show -(2 * Real.pi)⁻¹ * -(2 * Real.pi) = 1 by field_simp, one_smul, sub_self, norm_zero]
  exact hδ

end UniquenessStability

end MathlibExt.Analysis.Scattering.Planar2DCGOInversion
