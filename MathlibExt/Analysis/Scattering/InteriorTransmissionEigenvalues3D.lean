/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN

/-!
# Interior Transmission Eigenvalues on the Box `Q_L(b)`

# Interior Transmission Eigenvalues on the Box `Q_L(b)`

Rung G5 of the closed-form scattering programme. Builds on the exact box Green's identities of
`BoxGreensAlessandriniDtN` (`d = m + 1`, box `Q_L(b) = {x | ∀ j, ⟨b j, x⟩ ∈ (-L/2, L/2]}`).

## Main definitions

* `IsTransmissionEigenpair b L k η w v`: `C²` fields with `Δw + k²(1 + η) w = 0`, `Δv + k² v = 0`
  on `Q_L(b)`, equal Cauchy data `w = v`, `∂_ν w = ∂_ν v` on every face of `∂Q_L(b)`, and
  `(w, v) ≢ 0` on `Q_L(b)`.
* `IsInteriorTransmissionEigenvalue b L η k`: an eigenpair exists.

## Main results

* `wirtinger_dirichlet`: sharp `(π/L)² ∫‖f‖² ≤ ∫‖f'‖²` for `f(±L/2) = 0` (tangent substitution).
* `box_poincare`: `d (π/L)² ∫_{Q_L} ‖u‖² ≤ ∫_{Q_L} ∑_j ‖∂_j u‖²` when `u = 0` on `∂Q_L(b)`;
  `d π²/L²` is the first Dirichlet eigenvalue of the box.
* `transmission_energy_bound`: for `0 ≤ η ≤ η*`, `u = w - v` obeys
  `d (π/L)² ‖u‖² ≤ ‖∇u‖² ≤ k²(1 + η*) ‖u‖²`.
* `faberKrahn_transmissionEigenvalue` (and `_3D`): for `0 < η ≤ η*` on `Q_L(b)`, every real
  eigenvalue `k ≠ 0` has `k² ≥ d π² / (L² (1 + η*))`, i.e. `k² ≥ λ₁(Q_L) / sup n`.
* `isTransmissionEigenpair_of_nonScattering`, `nonScattering_cauchy_data`: a wavenumber at which
  an incident wave `v ≢ 0` is not scattered (`w = v` off `Q_L(b)`) is a transmission eigenvalue.
* `nonScattering_eq_zero_below_threshold` (and `_3D`): below `d π² / (L² (1 + η*))` every
  non-scattering incident wave vanishes on `Q_L(b)`.
* `isInteriorTransmissionEigenvalue_zero`: `k = 0` is a degenerate eigenvalue for every `η`, so
  `k ≠ 0` is needed.

## Scope

The contrast need not be measurable or continuous: every integral is of continuous functions
(`η w` enters only through `-(Δw + k² w)/k²`). Sign-definiteness is used as `0 < η ≤ η*`; the
negative-contrast case `-1 < η < 0` and existence/discreteness of eigenvalues are not treated.
The converse "eigenvalue ⟹ non-scattering" is false in general and is not claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D

open MeasureTheory Metric Set Filter Topology Laplacian
open scoped ComplexConjugate RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN

/-! ### Section 1: the sharp one-dimensional Dirichlet Poincaré (Wirtinger) inequality -/

section Wirtinger

/-- Tangent-substitution identity behind the sharp Wirtinger inequality: for `0 < c` with
`c L < π`, a `C¹` function vanishing at `±L/2` satisfies
`∫ ‖f'‖² - c² ∫ ‖f‖² = ∫ ‖f' + c tan(c t) f‖² ≥ 0`. -/
theorem wirtinger_aux {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (hcL : c * L < Real.pi)
    {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (h₁ : f (-L / 2) = 0) (h₂ : f (L / 2) = 0) :
    c ^ 2 * ∫ t in (-L / 2)..(L / 2), ‖f t‖ ^ 2 ≤ ∫ t in (-L / 2)..(L / 2), ‖f' t‖ ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hle : -L / 2 ≤ L / 2 := by linarith
  have hcos : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), 0 < Real.cos (c * t) := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [ht.1, ht.2]
  set ψ : ℝ → ℝ := fun t => c * Real.tan (c * t) with hψ
  set g : ℝ → ℝ := fun t => ψ t * ‖f t‖ ^ 2 with hg
  set g' : ℝ → ℝ := fun t =>
    (c ^ 2 + ψ t ^ 2) * ‖f t‖ ^ 2 + ψ t * (2 * ⟪f t, f' t⟫) with hg'
  have hψderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt ψ (c ^ 2 + ψ t ^ 2) t := by
    intro t ht
    have hc0 : Real.cos (c * t) ≠ 0 := (hcos t ht).ne'
    have h1 : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    have h2 := (Real.hasDerivAt_tan hc0).comp t h1
    have h3 : HasDerivAt ψ (c * (1 / Real.cos (c * t) ^ 2 * c)) t := h2.const_mul c
    refine h3.congr_deriv ?_
    have hcs := Real.sin_sq_add_cos_sq (c * t)
    simp only [hψ, Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination -hcs
  have hgderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := (hψderiv t ht).mul (hf t).norm_sq
    convert h1 using 1
  have hψcont : ContinuousOn ψ (Set.uIcc (-L / 2) (L / 2)) := fun t ht =>
    (hψderiv t ht).continuousAt.continuousWithinAt
  have hg'cont : ContinuousOn g' (Set.uIcc (-L / 2) (L / 2)) := by
    have hn : Continuous fun t => ‖f t‖ ^ 2 := (hfc.norm).pow 2
    have hi : Continuous fun t => ⟪f t, f' t⟫ := hfc.inner hf'
    exact ((continuousOn_const.add (hψcont.pow 2)).mul hn.continuousOn).add
      (hψcont.mul (continuous_const.mul hi).continuousOn)
  have hFTC : ∫ t in (-L / 2)..(L / 2), g' t = g (L / 2) - g (-L / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hgderiv (hg'cont.intervalIntegrable)
  have hg0 : g (L / 2) - g (-L / 2) = 0 := by simp [hg, h₁, h₂]
  -- pointwise identity `‖f' + ψ f‖² = ‖f'‖² - c² ‖f‖² + g'`
  have hpt : ∀ t, ‖f' t + ψ t • f t‖ ^ 2 = ‖f' t‖ ^ 2 - c ^ 2 * ‖f t‖ ^ 2 + g' t := by
    intro t
    rw [@norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    simp only [hg']
    ring
  have hnn : 0 ≤ ∫ t in (-L / 2)..(L / 2), ‖f' t + ψ t • f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hle fun t _ => by positivity
  have hI1 : IntervalIntegrable (fun t => ‖f' t‖ ^ 2) volume (-L / 2) (L / 2) :=
    ((hf'.norm).pow 2).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun t => c ^ 2 * ‖f t‖ ^ 2) volume (-L / 2) (L / 2) :=
    (continuous_const.mul ((hfc.norm).pow 2)).intervalIntegrable _ _
  have hI3 : IntervalIntegrable g' volume (-L / 2) (L / 2) := hg'cont.intervalIntegrable
  have heq : ∫ t in (-L / 2)..(L / 2), ‖f' t + ψ t • f t‖ ^ 2 =
      (∫ t in (-L / 2)..(L / 2), ‖f' t‖ ^ 2) - c ^ 2 * ∫ t in (-L / 2)..(L / 2), ‖f t‖ ^ 2 := by
    rw [intervalIntegral.integral_congr (fun t _ => hpt t),
      intervalIntegral.integral_add (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2,
      hFTC, hg0, intervalIntegral.integral_const_mul]
    ring
  linarith

/-- **Sharp one-dimensional Dirichlet Poincaré (Wirtinger) inequality** on `[-L/2, L/2]`:
for `f ∈ C¹` with `f(±L/2) = 0`, `(π/L)² ∫ ‖f‖² ≤ ∫ ‖f'‖²`. The constant `(π/L)²` is the first
Dirichlet eigenvalue of `-d²/dt²` on an interval of length `L`. -/
theorem wirtinger_dirichlet {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (h₁ : f (-L / 2) = 0) (h₂ : f (L / 2) = 0) :
    (Real.pi / L) ^ 2 * ∫ t in (-L / 2)..(L / 2), ‖f t‖ ^ 2 ≤
      ∫ t in (-L / 2)..(L / 2), ‖f' t‖ ^ 2 := by
  have hpos : 0 < Real.pi / L := div_pos Real.pi_pos hL
  have hlim : Tendsto (fun c : ℝ => c ^ 2 * ∫ t in (-L / 2)..(L / 2), ‖f t‖ ^ 2)
      (𝓝[<] (Real.pi / L)) (𝓝 ((Real.pi / L) ^ 2 * ∫ t in (-L / 2)..(L / 2), ‖f t‖ ^ 2)) :=
    ((continuous_pow 2).mul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hpos] with c hc
  refine wirtinger_aux hL hc.1 ?_ hf hf' h₁ h₂
  have := hc.2
  rwa [lt_div_iff₀ hL] at this

end Wirtinger

/-! ### Section 2: box Poincaré inequality with the Dirichlet eigenvalue `d π² / L²` -/

section BoxPoincare

theorem integrableOn_boxSetND_real {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ)
    {g : Rd d → ℝ} (hg : Continuous g) : IntegrableOn g (boxSetND b L) volume := by
  have h := (integrableOn_boxSetND_of_continuous b L (Complex.continuous_ofReal.comp hg)).re
  simpa using h

theorem integrableOn_boxCube_real (m : ℕ) (L : ℝ) {g : (Fin m → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn g (boxCube m L) volume := by
  have hsub : boxCube m L ⊆ Set.univ.pi fun _ : Fin m => Set.Icc (-L / 2) (L / 2) :=
    fun y hy j _ => Set.Ioc_subset_Icc_self (hy j (Set.mem_univ j))
  exact (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub

theorem continuous_boxPoint_uncurry {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (j : Fin (m + 1)) : Continuous (fun p : (Fin m → ℝ) × ℝ => boxPoint b j p.2 p.1) := by
  have h : (fun p : (Fin m → ℝ) × ℝ => boxPoint b j p.2 p.1) =
      fun p => boxPoint b j 0 p.1 + p.2 • b j := funext fun p => boxPoint_eq_add_smul b j p.2 p.1
  rw [h]
  exact ((continuous_boxPoint b j 0).comp continuous_fst).add (continuous_snd.smul continuous_const)

/-- Real-valued form of the axis Fubini decomposition `integral_boxSetND_eq_iterated`. -/
theorem integral_boxSetND_eq_iterated_real {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L) (j : Fin (m + 1))
    {g : Rd (m + 1) → ℝ} (hg : Continuous g) :
    ∫ x in boxSetND b L, g x =
      ∫ y in boxCube m L, ∫ t in (-L / 2)..(L / 2), g (boxPoint b j t y) := by
  have h := integral_boxSetND_eq_iterated b hL j (f := fun x => (g x : ℂ))
    (Complex.continuous_ofReal.comp hg)
  simp only [intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-- **Box Poincaré inequality along one axis:** if `u ∈ C²` vanishes on the two faces of `∂Q_L(b)`
normal to `b j`, then `(π/L)² ∫_{Q_L} ‖u‖² ≤ ∫_{Q_L} ‖∂_j u‖²`. -/
theorem box_poincare_axis {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} (hL : 0 < L) (j : Fin (m + 1)) {u : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u)
    (hD : ∀ y ∈ boxCube m L, u (boxPoint b j (L / 2) y) = 0 ∧ u (boxPoint b j (-L / 2) y) = 0) :
    (Real.pi / L) ^ 2 * ∫ x in boxSetND b L, ‖u x‖ ^ 2 ≤
      ∫ x in boxSetND b L, ‖dirDeriv b j u x‖ ^ 2 := by
  have hc1 : Continuous fun x => ‖u x‖ ^ 2 := hu.continuous.norm.pow 2
  have hc2 : Continuous fun x => ‖dirDeriv b j u x‖ ^ 2 :=
    (continuous_dirDeriv b j hu).norm.pow 2
  rw [integral_boxSetND_eq_iterated_real b hL j hc1,
    integral_boxSetND_eq_iterated_real b hL j hc2, ← integral_const_mul]
  have hP := continuous_boxPoint_uncurry b j
  refine setIntegral_mono_on ?_ ?_ (measurableSet_boxCube m L) fun y hy => ?_
  · refine integrableOn_boxCube_real m L (continuous_const.mul ?_)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => ‖u (boxPoint b j t y)‖ ^ 2) (hc1.comp hP) _ _
  · refine integrableOn_boxCube_real m L ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => ‖dirDeriv b j u (boxPoint b j t y)‖ ^ 2) (hc2.comp hP) _ _
  · have hbt : Continuous fun t : ℝ => boxPoint b j t y :=
      hP.comp (continuous_const.prodMk continuous_id)
    exact wirtinger_dirichlet hL (f := fun t => u (boxPoint b j t y))
      (fun t => hasDerivAt_comp_boxPoint b j hu y t) ((continuous_dirDeriv b j hu).comp hbt)
      (hD y hy).2 (hD y hy).1

/-- **Box Poincaré inequality with the sharp Dirichlet constant** `λ₁(Q_L) = d π² / L²`
(`d = m + 1`): if `u ∈ C²` vanishes on all `2d` faces of `∂Q_L(b)`, then
`d (π/L)² ∫_{Q_L} ‖u‖² ≤ ∫_{Q_L} ∑_j ‖∂_j u‖²`. -/
theorem box_poincare {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} (hL : 0 < L) {u : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u)
    (hD : ∀ (j : Fin (m + 1)), ∀ y ∈ boxCube m L,
      u (boxPoint b j (L / 2) y) = 0 ∧ u (boxPoint b j (-L / 2) y) = 0) :
    ((m : ℝ) + 1) * (Real.pi / L) ^ 2 * ∫ x in boxSetND b L, ‖u x‖ ^ 2 ≤
      ∫ x in boxSetND b L, ∑ j : Fin (m + 1), ‖dirDeriv b j u x‖ ^ 2 := by
  rw [integral_finsetSum _ fun j _ => integrableOn_boxSetND_real b L
    (g := fun x => ‖dirDeriv b j u x‖ ^ 2) ((continuous_dirDeriv b j hu).norm.pow 2)]
  calc ((m : ℝ) + 1) * (Real.pi / L) ^ 2 * ∫ x in boxSetND b L, ‖u x‖ ^ 2
      = ∑ _j : Fin (m + 1), (Real.pi / L) ^ 2 * ∫ x in boxSetND b L, ‖u x‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ∑ j : Fin (m + 1), ∫ x in boxSetND b L, ‖dirDeriv b j u x‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => box_poincare_axis b hL j hu (hD j)

end BoxPoincare

/-! ### Section 3: complex conjugation of `C²` fields -/

section Conj

/-- Pointwise complex conjugate `x ↦ conj (u x)` of a field. -/
def conjField {d : ℕ} (u : Rd d → ℂ) : Rd d → ℂ := fun x => conj (u x)

theorem conjField_eq_comp {d : ℕ} (u : Rd d → ℂ) :
    conjField u = (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) ∘ u := by
  funext x; simp [conjField]

theorem contDiff_conjField {d : ℕ} {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (conjField u) := by
  rw [conjField_eq_comp]
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp hu

theorem dirDeriv_conjField {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u) (x : Rd d) :
    dirDeriv b j (conjField u) x = conj (dirDeriv b j u x) := by
  unfold dirDeriv
  rw [conjField_eq_comp, ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp x
    ((hu.differentiable (by norm_num)) x).hasFDerivAt).fderiv]
  simp

theorem laplacian_conjField {d : ℕ} {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u) (x : Rd d) :
    laplacian (conjField u) x = conj (laplacian u x) := by
  rw [conjField_eq_comp, hu.contDiffAt.laplacian_CLM_comp_left]
  simp

theorem continuous_laplacian_of_contDiff {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u) : Continuous (laplacian u) := by
  have h : laplacian u = fun x => ∑ j : Fin d, dirDeriv2 b j u x :=
    funext fun x => laplacian_eq_sum_dirDeriv2 b u x
  rw [h]
  exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b j hu

end Conj

/-! ### Section 4: the interior transmission eigenvalue problem on `Q_L(b)` -/

section ITE

/-- An **interior transmission eigenpair** `(w, v)` on the box `Q_L(b)` (`d = m + 1`) for the
contrast `η` (refractive index `n = 1 + η`) at wavenumber `k`: both fields are `C²`,
`Δw + k²(1 + η) w = 0` and `Δv + k² v = 0` on `Q_L(b)`, the Cauchy data agree on every face of
`∂Q_L(b)` (`w = v` and `∂_ν w = ∂_ν v`), and the pair does not vanish identically on `Q_L(b)`. -/
structure IsTransmissionEigenpair {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (L k : ℝ) (η : Rd (m + 1) → ℝ) (w v : Rd (m + 1) → ℂ) : Prop where
  contDiff_w : ContDiff ℝ 2 w
  contDiff_v : ContDiff ℝ 2 v
  helmholtz_w : ∀ x ∈ boxSetND b L, laplacian w x + (k : ℂ) ^ 2 * (1 + (η x : ℂ)) * w x = 0
  helmholtz_v : ∀ x ∈ boxSetND b L, laplacian v x + (k : ℂ) ^ 2 * v x = 0
  dirichlet : ∀ (j : Fin (m + 1)), ∀ y ∈ boxCube m L,
    w (boxPoint b j (L / 2) y) = v (boxPoint b j (L / 2) y) ∧
      w (boxPoint b j (-L / 2) y) = v (boxPoint b j (-L / 2) y)
  neumann : ∀ (j : Fin (m + 1)), ∀ y ∈ boxCube m L,
    dirDeriv b j w (boxPoint b j (L / 2) y) = dirDeriv b j v (boxPoint b j (L / 2) y) ∧
      dirDeriv b j w (boxPoint b j (-L / 2) y) = dirDeriv b j v (boxPoint b j (-L / 2) y)
  nontrivial : ∃ x ∈ boxSetND b L, w x ≠ 0 ∨ v x ≠ 0

/-- `k` is an **interior transmission eigenvalue** of `(Q_L(b), η)` if an eigenpair exists. -/
def IsInteriorTransmissionEigenvalue {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (L : ℝ) (η : Rd (m + 1) → ℝ) (k : ℝ) : Prop :=
  ∃ w v : Rd (m + 1) → ℂ, IsTransmissionEigenpair b L k η w v

theorem zero_mem_boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ} (hL : 0 < L) :
    (0 : Rd d) ∈ boxSetND b L := fun j => by
  rw [inner_zero_right]; constructor <;> linarith

/-- `k = 0` is a degenerate eigenvalue for every contrast (`w = v = 1`): the bound below needs
`k ≠ 0`, as in the classical theory. -/
theorem isInteriorTransmissionEigenvalue_zero {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    (η : Rd (m + 1) → ℝ) : IsInteriorTransmissionEigenvalue b L η 0 := by
  refine ⟨fun _ => 1, fun _ => 1, contDiff_const, contDiff_const, fun x _ => by simp,
    fun x _ => by simp, fun j y _ => ⟨rfl, rfl⟩, fun j y _ => ⟨rfl, rfl⟩,
    ⟨0, zero_mem_boxSetND b hL, Or.inl one_ne_zero⟩⟩

/-- **Energy inequality for transmission eigenpairs.** If `0 ≤ η ≤ η*` on `Q_L(b)`, every
eigenpair satisfies, with `u = w - v ∈ C²` (zero Cauchy data on `∂Q_L(b)`),
`d (π/L)² ∫ ‖u‖² ≤ ∫ ∑ ‖∂_j u‖² ≤ k² (1 + η*) ∫ ‖u‖²`. -/
theorem transmission_energy_bound {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} (hL : 0 < L) {k ηmax : ℝ} {η : Rd (m + 1) → ℝ} {w v : Rd (m + 1) → ℂ}
    (h : IsTransmissionEigenpair b L k η w v)
    (hη : ∀ x ∈ boxSetND b L, 0 ≤ η x ∧ η x ≤ ηmax) :
    ((m : ℝ) + 1) * (Real.pi / L) ^ 2 * ∫ x in boxSetND b L, ‖w x - v x‖ ^ 2 ≤
      k ^ 2 * (1 + ηmax) * ∫ x in boxSetND b L, ‖w x - v x‖ ^ 2 := by
  obtain ⟨hw, hv, hpw, hpv, hD, hN, -⟩ := h
  have hQ := measurableSet_boxSetND b L
  have hI : ∀ g : Rd (m + 1) → ℝ, Continuous g → IntegrableOn g (boxSetND b L) volume :=
    fun g hg => integrableOn_boxSetND_real b L hg
  have hIc : ∀ g : Rd (m + 1) → ℂ, Continuous g → IntegrableOn g (boxSetND b L) volume :=
    fun g hg => integrableOn_boxSetND_of_continuous b L hg
  set τ : ℝ := k ^ 2 with hτ
  have hτ0 : 0 ≤ τ := sq_nonneg k
  have hτc : ((τ : ℝ) : ℂ) = (k : ℂ) ^ 2 := by rw [hτ]; push_cast; ring
  have hηmax0 : 0 ≤ ηmax :=
    (hη 0 (zero_mem_boxSetND b hL)).1.trans (hη 0 (zero_mem_boxSetND b hL)).2
  set u : Rd (m + 1) → ℂ := w - v with hu_def
  have hu : ContDiff ℝ 2 u := hw.sub hv
  set F : Rd (m + 1) → ℂ := fun x => laplacian w x + (τ : ℂ) * w x with hF_def
  have hFc : Continuous F :=
    (continuous_laplacian_of_contDiff b hw).add (continuous_const.mul hw.continuous)
  have hΔv : ∀ x ∈ boxSetND b L, laplacian v x = -(τ : ℂ) * v x := fun x hx => by
    have := hpv x hx; rw [hτc]; linear_combination this
  have hF : ∀ x ∈ boxSetND b L, F x = -((τ * η x : ℝ) : ℂ) * w x := fun x hx => by
    have := hpw x hx; simp only [hF_def]; push_cast; rw [hτc]; linear_combination this
  have hΔu : ∀ x, laplacian u x = laplacian w x - laplacian v x := fun x =>
    hw.contDiffAt.laplacian_sub hv.contDiffAt
  have huD : ∀ (j : Fin (m + 1)), ∀ y ∈ boxCube m L,
      u (boxPoint b j (L / 2) y) = 0 ∧ u (boxPoint b j (-L / 2) y) = 0 := fun j y hy => by
    simp [hu_def, (hD j y hy).1, (hD j y hy).2]
  -- (a) Green's first identity for `(ū, u)`: `∫ (ū F - τ ‖u‖² + ∑ ‖∂_j u‖²) = 0`
  have hG1 := box_greens_first_identity_ND b hL (contDiff_conjField hu) hu
  have hflux0 : boxOutwardFluxND b L (conjField u) u = 0 := by
    unfold boxOutwardFluxND
    refine Finset.sum_eq_zero fun j _ => setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    simp [conjField, (huD j y hy).1, (huD j y hy).2]
  rw [hflux0] at hG1
  have hA : ∫ x in boxSetND b L, (conjField u x * F x +
      ((-τ * ‖u x‖ ^ 2 + ∑ j : Fin (m + 1), ‖dirDeriv b j u x‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    rw [← hG1]
    refine setIntegral_congr_fun hQ fun x hx => ?_
    have hs : ∑ j : Fin (m + 1), dirDeriv b j (conjField u) x * dirDeriv b j u x =
        ((∑ j : Fin (m + 1), ‖dirDeriv b j u x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun j _ => by
        rw [dirDeriv_conjField b j hu]; exact Complex.conj_mul' _
    rw [hs, hΔu, hΔv x hx]
    have hc := Complex.conj_mul' (u x)
    simp only [conjField, hF_def, hu_def, Pi.sub_apply] at hc ⊢
    push_cast
    linear_combination (τ : ℂ) * hc
  have hAre : ∫ x in boxSetND b L, ((conjField u x * F x).re +
      (-τ * ‖u x‖ ^ 2 + ∑ j : Fin (m + 1), ‖dirDeriv b j u x‖ ^ 2)) = 0 := by
    have hcA : Continuous fun x => conjField u x * F x +
        ((-τ * ‖u x‖ ^ 2 + ∑ j : Fin (m + 1), ‖dirDeriv b j u x‖ ^ 2 : ℝ) : ℂ) :=
      ((contDiff_conjField hu).continuous.mul hFc).add
        (Complex.continuous_ofReal.comp ((continuous_const.mul (hu.continuous.norm.pow 2)).add
          (continuous_finsetSum _ fun j _ => (continuous_dirDeriv b j hu).norm.pow 2)))
    have h1 := integral_re (hIc _ hcA)
    rw [hA] at h1
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h1
    exact h1
  -- (b) matching Cauchy data: `∫ v̄ F = 0`
  have hG2w := box_greens_second_identity_ND b hL (contDiff_conjField hv) hw
  have hG2v := box_greens_second_identity_ND b hL (contDiff_conjField hv) hv
  have hfl : boxBoundaryFluxND b L (conjField v) w = boxBoundaryFluxND b L (conjField v) v :=
    boxBoundaryFluxND_eq_of_matching_cauchy_data b L (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩) hD hN
  have hv0 : ∫ x in boxSetND b L,
      (conjField v x * laplacian v x - laplacian (conjField v) x * v x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [laplacian_conjField hv, hΔv x hx]; simp [conjField]; ring
  have hB : ∫ x in boxSetND b L, conjField v x * F x = 0 := by
    rw [← hv0, hG2v, ← hfl, ← hG2w]
    refine setIntegral_congr_fun hQ fun x hx => ?_
    rw [laplacian_conjField hv, hΔv x hx]; simp [conjField, hF_def]; ring
  have hBre : ∫ x in boxSetND b L, (conjField v x * F x).re = 0 := by
    have cvF : Continuous fun x => conjField v x * F x := (contDiff_conjField hv).continuous.mul hFc
    have h1 := integral_re (hIc _ cvF)
    rw [hB] at h1
    simp only [RCLike.re_to_complex, Complex.zero_re] at h1
    exact h1
  -- the four real integrals
  set s2 := ∫ x in boxSetND b L, ‖u x‖ ^ 2 with hs2
  set G := ∫ x in boxSetND b L, ∑ j : Fin (m + 1), ‖dirDeriv b j u x‖ ^ 2 with hGd
  set X2 := ∫ x in boxSetND b L, ‖F x‖ ^ 2 with hX2
  set A := ∫ x in boxSetND b L, (-(conjField u x * F x)).re with hAd
  have cU : Continuous fun x => ‖u x‖ ^ 2 := hu.continuous.norm.pow 2
  have cG : Continuous fun x => ∑ j : Fin (m + 1), ‖dirDeriv b j u x‖ ^ 2 :=
    continuous_finsetSum _ fun j _ => (continuous_dirDeriv b j hu).norm.pow 2
  have cX : Continuous fun x => ‖F x‖ ^ 2 := hFc.norm.pow 2
  have cA : Continuous fun x => (-(conjField u x * F x)).re :=
    Complex.continuous_re.comp ((contDiff_conjField hu).continuous.mul hFc).neg
  have cE : Continuous fun x => (-(conjField w x * F x)).re :=
    Complex.continuous_re.comp ((contDiff_conjField hw).continuous.mul hFc).neg
  have cB : Continuous fun x => (conjField v x * F x).re :=
    Complex.continuous_re.comp ((contDiff_conjField hv).continuous.mul hFc)
  have hs2nn : 0 ≤ s2 := setIntegral_nonneg hQ fun x _ => by positivity
  -- (a') `G = τ s2 + A`
  have hGA : G = τ * s2 + A := by
    have e := hAre
    have cR : Continuous fun x => (conjField u x * F x).re :=
      Complex.continuous_re.comp ((contDiff_conjField hu).continuous.mul hFc)
    have cτU : Continuous fun x => -τ * ‖u x‖ ^ 2 := continuous_const.mul cU
    have cT : Continuous fun x => -τ * ‖u x‖ ^ 2 + ∑ j : Fin (m + 1), ‖dirDeriv b j u x‖ ^ 2 :=
      cτU.add cG
    rw [integral_add (hI _ cR) (hI _ cT), integral_add (hI _ cτU) (hI _ cG),
      integral_const_mul] at e
    have eA : A = -∫ x in boxSetND b L, (conjField u x * F x).re := by
      rw [hAd, ← integral_neg]; simp only [Complex.neg_re]
    linarith
  -- (b') `A = E := ∫ re(-w̄ F)`
  have hAE : A = ∫ x in boxSetND b L, (-(conjField w x * F x)).re := by
    have hpt : ∀ x, (-(conjField u x * F x)).re =
        (-(conjField w x * F x)).re + (conjField v x * F x).re := fun x => by
      simp only [conjField, hu_def, Pi.sub_apply, map_sub]; simp only [Complex.neg_re,
        Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
    rw [hAd, integral_congr_ae (Eventually.of_forall hpt), integral_add (hI _ cE) (hI _ cB),
      hBre, add_zero]
  -- (c) `X2 ≤ τ η* A`
  have hXA : X2 ≤ τ * ηmax * A := by
    rw [hAE, ← integral_const_mul]
    refine setIntegral_mono_on (hI _ cX) (hI _ (continuous_const.mul cE)) hQ fun x hx => ?_
    rw [hF x hx]
    have e1 : -(conjField w x * (-((τ * η x : ℝ) : ℂ) * w x)) =
        ((τ * η x * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
      have hc := Complex.conj_mul' (w x)
      simp only [conjField]; push_cast; linear_combination ((τ : ℂ) * (η x : ℂ)) * hc
    rw [e1, Complex.ofReal_re, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have h1 : 0 ≤ τ * η x := mul_nonneg hτ0 (hη x hx).1
    have h2 : τ * η x ≤ τ * ηmax := mul_le_mul_of_nonneg_left (hη x hx).2 hτ0
    have h3 : 0 ≤ ‖w x‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg h1 h3)]
  -- (d) AM-GM: `2 A ≤ t s2 + X2 / t` for every `t > 0`
  have hAM : ∀ t : ℝ, 0 < t → 2 * A ≤ t * s2 + X2 / t := by
    intro t ht
    have cA2 : Continuous fun x => 2 * (-(conjField u x * F x)).re := continuous_const.mul cA
    have cR2 : Continuous fun x => t * ‖u x‖ ^ 2 + ‖F x‖ ^ 2 / t :=
      (continuous_const.mul cU).add (cX.div_const t)
    have e1 : 2 * A = ∫ x in boxSetND b L, 2 * (-(conjField u x * F x)).re := by
      rw [hAd, integral_const_mul]
    have e2 : t * s2 + X2 / t = ∫ x in boxSetND b L, (t * ‖u x‖ ^ 2 + ‖F x‖ ^ 2 / t) := by
      have cT1 : Continuous fun x => t * ‖u x‖ ^ 2 := continuous_const.mul cU
      have cT2 : Continuous fun x => ‖F x‖ ^ 2 / t := cX.div_const t
      rw [integral_add (hI _ cT1) (hI _ cT2), integral_const_mul, integral_div]
    rw [e1, e2]
    refine setIntegral_mono_on (hI _ cA2) (hI _ cR2) hQ fun x _ => ?_
    have hre : (-(conjField u x * F x)).re ≤ ‖u x‖ * ‖F x‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_neg, norm_mul]; simp [conjField]
    have key : t * ‖u x‖ ^ 2 + ‖F x‖ ^ 2 / t - 2 * (‖u x‖ * ‖F x‖) =
        (t * ‖u x‖ - ‖F x‖) ^ 2 / t := by field_simp; ring
    have : 0 ≤ (t * ‖u x‖ - ‖F x‖) ^ 2 / t := by positivity
    nlinarith
  -- Poincaré and the final algebra
  have hP := box_poincare b hL hu huD
  have hfin : A ≤ τ * ηmax * s2 := by
    rcases le_or_gt A 0 with hA0 | hA0
    · exact hA0.trans (by positivity)
    rcases hs2nn.lt_or_eq with hs | hs
    · have h1 := hAM (A / s2) (div_pos hA0 hs)
      have h2 : X2 / (A / s2) ≤ τ * ηmax * s2 := by
        rw [div_div_eq_mul_div, div_le_iff₀ hA0]; nlinarith
      have h3 : A / s2 * s2 = A := div_mul_cancel₀ A hs.ne'
      linarith
    · exfalso
      have h1 := hAM (τ * ηmax + 1) (by positivity)
      rw [← hs, mul_zero, zero_add, le_div_iff₀ (by positivity)] at h1
      nlinarith [mul_nonneg (mul_nonneg hτ0 hηmax0) hA0.le]
  have hfinal : G ≤ τ * (1 + ηmax) * s2 := by rw [hGA]; nlinarith
  simp only [hu_def, Pi.sub_apply] at hP hfinal hs2 hGd
  rw [← hs2] at hP ⊢
  linarith

end ITE

/-! ### Section 5: nontriviality, the Faber–Krahn-type bound, and non-scattering waves -/

section FaberKrahn

/-- Open box `{x | ∀ j, ⟨b j, x⟩ ∈ (-L/2, L/2)}` inside `Q_L(b)`. -/
def openBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioo (-L / 2) (L / 2)}

theorem openBoxND_subset {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) :
    openBoxND b L ⊆ boxSetND b L := fun _ hx j => Set.Ioo_subset_Ioc_self (hx j)

theorem isOpen_openBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) :
    IsOpen (openBoxND b L) := by
  have h : openBoxND b L =
      ⋂ j : Fin d, (fun x : Rd d => ⟪b j, x⟫) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by
    ext x; simp [openBoxND]
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_const.inner continuous_id)

theorem boxSetND_subset_closure_openBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {L : ℝ} (hL : 0 < L) : boxSetND b L ⊆ closure (openBoxND b L) := by
  intro x hx
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
    have h : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t htt j
  rw [inner_smul_right]
  obtain ⟨h1, h2⟩ := hx j
  constructor <;> nlinarith [htt.1, htt.2]

/-- An eigenpair for a contrast with `η ≠ 0` on `Q_L(b)` at `k ≠ 0` has `w - v ≢ 0` in
`L²(Q_L(b))`. -/
theorem integral_norm_sub_sq_pos {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} (hL : 0 < L) {k : ℝ} (hk : k ≠ 0) {η : Rd (m + 1) → ℝ} {w v : Rd (m + 1) → ℂ}
    (h : IsTransmissionEigenpair b L k η w v) (hη : ∀ x ∈ boxSetND b L, η x ≠ 0) :
    0 < ∫ x in boxSetND b L, ‖w x - v x‖ ^ 2 := by
  obtain ⟨hw, hv, hpw, hpv, -, -, ⟨x₀, hx₀, hne⟩⟩ := h
  have hc : Continuous fun x => ‖w x - v x‖ ^ 2 := (hw.continuous.sub hv.continuous).norm.pow 2
  by_contra hcon
  push Not at hcon
  have h0 : ∫ x in boxSetND b L, ‖w x - v x‖ ^ 2 = 0 :=
    le_antisymm hcon (setIntegral_nonneg (measurableSet_boxSetND b L) fun x _ => by positivity)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (integrableOn_boxSetND_real b L hc)).1 h0
  have haeO : (fun x => ‖w x - v x‖ ^ 2) =ᵐ[volume.restrict (openBoxND b L)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (openBoxND_subset b L) hae
  have hEq := Measure.eqOn_open_of_ae_eq haeO (isOpen_openBoxND b L) hc.continuousOn
    continuousOn_const
  have huO : ∀ x ∈ openBoxND b L, w x = v x := fun x hx => by
    have := hEq hx
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      norm_eq_zero] at this
    exact sub_eq_zero.1 this
  have hzero : ∀ x ∈ openBoxND b L, w x = 0 ∧ v x = 0 := fun x hx => by
    have hev : (w - v) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_openBoxND b L).mem_nhds hx] with y hy
      simp [huO y hy]
    have hΔ0 : laplacian (w - v) x = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]; simp
    rw [hw.contDiffAt.laplacian_sub hv.contDiffAt] at hΔ0
    have e1 := hpw x (openBoxND_subset b L hx)
    have e2 := hpv x (openBoxND_subset b L hx)
    rw [huO x hx] at e1
    have e3 : (k : ℂ) ^ 2 * (η x : ℂ) * v x = 0 := by linear_combination e1 - e2 - hΔ0
    have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hk)
    have hη' : (η x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hη x (openBoxND_subset b L hx))
    have hv0 : v x = 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact absurd h (mul_ne_zero hk2 hη')
      · exact h
    exact ⟨(huO x hx).trans hv0, hv0⟩
  have hwO : EqOn w (fun _ => 0) (openBoxND b L) := fun x hx => (hzero x hx).1
  have hvO : EqOn v (fun _ => 0) (openBoxND b L) := fun x hx => (hzero x hx).2
  have hwc := hwO.closure hw.continuous continuous_const
  have hvc := hvO.closure hv.continuous continuous_const
  have hx₀' := boxSetND_subset_closure_openBoxND b hL hx₀
  rcases hne with h | h
  · exact h (hwc hx₀')
  · exact h (hvc hx₀')

/-- **Faber–Krahn-type lower bound for interior transmission eigenvalues on the box**
(`d = m + 1`). If the contrast is sign-definite and bounded, `0 < η ≤ η*` on `Q_L(b)`, then every
real interior transmission eigenvalue `k ≠ 0` satisfies
`k² ≥ λ₁(Q_L) / (1 + η*) = d π² / (L² (1 + η*))`, where `λ₁(Q_L) = d π² / L²` is the first
Dirichlet eigenvalue of `-Δ` on the box and `1 + η* = sup n`. -/
theorem faberKrahn_transmissionEigenvalue {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {η : Rd (m + 1) → ℝ} {ηmax k : ℝ} (hη : ∀ x ∈ boxSetND b L, 0 < η x ∧ η x ≤ ηmax)
    (hk : k ≠ 0) (hITE : IsInteriorTransmissionEigenvalue b L η k) :
    ((m : ℝ) + 1) * (Real.pi / L) ^ 2 / (1 + ηmax) ≤ k ^ 2 := by
  obtain ⟨w, v, h⟩ := hITE
  have hpos := integral_norm_sub_sq_pos b hL hk h fun x hx => (hη x hx).1.ne'
  have hE := transmission_energy_bound b hL h fun x hx => ⟨(hη x hx).1.le, (hη x hx).2⟩
  have hηmax : 0 < 1 + ηmax := by
    have := hη 0 (zero_mem_boxSetND b hL); linarith [this.1, this.2]
  rw [div_le_iff₀ hηmax]
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- **No transmission eigenvalues below the threshold:** for `0 < η ≤ η*` on `Q_L(b)`, no
`k ≠ 0` with `k² < d π² / (L² (1 + η*))` is an interior transmission eigenvalue. -/
theorem not_transmissionEigenvalue_below_threshold {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {η : Rd (m + 1) → ℝ} {ηmax k : ℝ} (hη : ∀ x ∈ boxSetND b L, 0 < η x ∧ η x ≤ ηmax)
    (hk : k ≠ 0) (hlow : k ^ 2 < ((m : ℝ) + 1) * (Real.pi / L) ^ 2 / (1 + ηmax)) :
    ¬ IsInteriorTransmissionEigenvalue b L η k := fun h =>
  absurd (faberKrahn_transmissionEigenvalue b hL hη hk h) (not_le.2 hlow)

/-- A `C²` field vanishing on an open set `U` has zero value and zero `∂_j`-derivative on the
closure of `U`. -/
theorem eq_zero_and_dirDeriv_eq_zero_of_mem_closure {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d) {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u)
    {U : Set (Rd d)} (hU : IsOpen U) (hU0 : ∀ x ∈ U, u x = 0) {p : Rd d} (hp : p ∈ closure U) :
    u p = 0 ∧ dirDeriv b j u p = 0 := by
  have h1 : EqOn u (fun _ => 0) U := hU0
  have h2 : EqOn (dirDeriv b j u) (fun _ => 0) U := fun x hx => by
    have hev : u =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hU.mem_nhds hx] with y hy using hU0 y hy
    simp [dirDeriv, hev.fderiv_eq]
  exact ⟨h1.closure hu.continuous continuous_const hp,
    h2.closure (continuous_dirDeriv b j hu) continuous_const hp⟩

/-- **Non-scattering ⟹ matching Cauchy data.** If the total field `w` coincides with the incident
field `v` outside `Q_L(b)` (no scattered field), both `C²`, then `w = v` and `∂_ν w = ∂_ν v` on
every face of `∂Q_L(b)`. -/
theorem nonScattering_cauchy_data {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} {w v : Rd (m + 1) → ℂ} (hw : ContDiff ℝ 2 w) (hv : ContDiff ℝ 2 v)
    (hout : ∀ x ∉ boxSetND b L, w x = v x) :
    (∀ (j : Fin (m + 1)), ∀ y ∈ boxCube m L,
      w (boxPoint b j (L / 2) y) = v (boxPoint b j (L / 2) y) ∧
        w (boxPoint b j (-L / 2) y) = v (boxPoint b j (-L / 2) y)) ∧
    (∀ (j : Fin (m + 1)), ∀ y ∈ boxCube m L,
      dirDeriv b j w (boxPoint b j (L / 2) y) = dirDeriv b j v (boxPoint b j (L / 2) y) ∧
        dirDeriv b j w (boxPoint b j (-L / 2) y) = dirDeriv b j v (boxPoint b j (-L / 2) y)) := by
  have hu : ContDiff ℝ 2 (w - v) := hw.sub hv
  have hdd : ∀ (j : Fin (m + 1)) (p : Rd (m + 1)),
      dirDeriv b j (w - v) p = dirDeriv b j w p - dirDeriv b j v p := fun j p => by
    unfold dirDeriv
    rw [fderiv_sub ((hw.differentiable (by norm_num)) p) ((hv.differentiable (by norm_num)) p)]
    rfl
  have hb1 : ∀ j : Fin (m + 1), ⟪b j, b j⟫ = 1 := fun j => by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  -- the two exterior half-spaces at axis `j`
  have key : ∀ (j : Fin (m + 1)) (p : Rd (m + 1)) (σ : ℝ), σ = 1 ∨ σ = -1 →
      ⟪b j, p⟫ = σ * (L / 2) → (w - v) p = 0 ∧ dirDeriv b j (w - v) p = 0 := by
    intro j p σ hσ hp
    set U : Set (Rd (m + 1)) := {x | L / 2 < σ * ⟪b j, x⟫} with hU
    have hUo : IsOpen U := isOpen_lt continuous_const
      (continuous_const.mul (continuous_const.inner continuous_id))
    have hU0 : ∀ x ∈ U, (w - v) x = 0 := fun x hx => by
      refine sub_eq_zero.2 (hout x fun hxQ => ?_)
      obtain ⟨h1, h2⟩ := hxQ j
      have hx' : L / 2 < σ * ⟪b j, x⟫ := hx
      rcases hσ with rfl | rfl <;> linarith
    have hpU : p ∈ closure U := by
      have ht : Tendsto (fun s : ℝ => p + (s * σ) • b j) (𝓝[>] 0) (𝓝 p) := by
        have h : Tendsto (fun s : ℝ => p + (s * σ) • b j) (𝓝 0) (𝓝 (p + ((0 : ℝ) * σ) • b j)) :=
          (continuous_const.add ((continuous_id.mul continuous_const).smul
            continuous_const)).tendsto 0
        simp only [zero_mul, zero_smul, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp only [hU, Set.mem_ofPred_eq]
      rw [inner_add_right, inner_smul_right, hb1, hp]
      rcases hσ with rfl | rfl <;> nlinarith
    exact eq_zero_and_dirDeriv_eq_zero_of_mem_closure b j hu hUo hU0 hpU
  have hp1 : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ),
      ⟪b j, boxPoint b j (L / 2) y⟫ = 1 * (L / 2) := fun j y => by
    rw [boxPoint_inner_same, one_mul]
  have hp2 : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ),
      ⟪b j, boxPoint b j (-L / 2) y⟫ = -1 * (L / 2) := fun j y => by
    rw [boxPoint_inner_same]; ring
  refine ⟨fun j y _ => ⟨?_, ?_⟩, fun j y _ => ⟨?_, ?_⟩⟩
  · exact sub_eq_zero.1 (key j _ 1 (Or.inl rfl) (hp1 j y)).1
  · exact sub_eq_zero.1 (key j _ (-1) (Or.inr rfl) (hp2 j y)).1
  · have := (key j _ 1 (Or.inl rfl) (hp1 j y)).2
    rw [hdd] at this; exact sub_eq_zero.1 this
  · have := (key j _ (-1) (Or.inr rfl) (hp2 j y)).2
    rw [hdd] at this; exact sub_eq_zero.1 this

/-- **Non-scattering wavenumbers are interior transmission eigenvalues.** If an incident field
`v` (`Δv + k² v = 0` on `Q_L(b)`) produces a total field `w` (`Δw + k²(1+η)w = 0` on `Q_L(b)`)
with zero scattered field outside `Q_L(b)`, and `v ≢ 0` on `Q_L(b)`, then `(w, v)` is an
interior transmission eigenpair. -/
theorem isTransmissionEigenpair_of_nonScattering {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L k : ℝ} {η : Rd (m + 1) → ℝ}
    {w v : Rd (m + 1) → ℂ} (hw : ContDiff ℝ 2 w) (hv : ContDiff ℝ 2 v)
    (hpw : ∀ x ∈ boxSetND b L, laplacian w x + (k : ℂ) ^ 2 * (1 + (η x : ℂ)) * w x = 0)
    (hpv : ∀ x ∈ boxSetND b L, laplacian v x + (k : ℂ) ^ 2 * v x = 0)
    (hout : ∀ x ∉ boxSetND b L, w x = v x) (hne : ∃ x ∈ boxSetND b L, v x ≠ 0) :
    IsTransmissionEigenpair b L k η w v := by
  obtain ⟨hD, hN⟩ := nonScattering_cauchy_data b hw hv hout
  obtain ⟨x, hx, hvx⟩ := hne
  exact ⟨hw, hv, hpw, hpv, hD, hN, ⟨x, hx, Or.inr hvx⟩⟩

/-- **No non-scattering incident waves below the threshold.** For `0 < η ≤ η*` on `Q_L(b)` and
`0 < k² < d π² / (L² (1 + η*))`: if an incident field `v` and total field `w` as above have zero
scattered field outside `Q_L(b)`, then `v ≡ 0` on `Q_L(b)` (and so `w ≡ 0` there too). -/
theorem nonScattering_eq_zero_below_threshold {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {η : Rd (m + 1) → ℝ} {ηmax k : ℝ} (hη : ∀ x ∈ boxSetND b L, 0 < η x ∧ η x ≤ ηmax)
    (hk : k ≠ 0) (hlow : k ^ 2 < ((m : ℝ) + 1) * (Real.pi / L) ^ 2 / (1 + ηmax))
    {w v : Rd (m + 1) → ℂ} (hw : ContDiff ℝ 2 w) (hv : ContDiff ℝ 2 v)
    (hpw : ∀ x ∈ boxSetND b L, laplacian w x + (k : ℂ) ^ 2 * (1 + (η x : ℂ)) * w x = 0)
    (hpv : ∀ x ∈ boxSetND b L, laplacian v x + (k : ℂ) ^ 2 * v x = 0)
    (hout : ∀ x ∉ boxSetND b L, w x = v x) :
    ∀ x ∈ boxSetND b L, v x = 0 ∧ w x = 0 := by
  have hv0 : ∀ x ∈ boxSetND b L, v x = 0 := by
    by_contra hcon
    push Not at hcon
    exact not_transmissionEigenvalue_below_threshold b hL hη hk hlow
      ⟨w, v, isTransmissionEigenpair_of_nonScattering b hw hv hpw hpv hout hcon⟩
  intro x hx
  refine ⟨hv0 x hx, ?_⟩
  by_contra hwx
  obtain ⟨hD, hN⟩ := nonScattering_cauchy_data b hw hv hout
  exact not_transmissionEigenvalue_below_threshold b hL hη hk hlow
    ⟨w, v, hw, hv, hpw, hpv, hD, hN, ⟨x, hx, Or.inl hwx⟩⟩

end FaberKrahn

/-! ### Section 6: the three-dimensional statements -/

section ThreeD

/-- **3D Faber–Krahn-type bound:** on the cube `Q_L(b) ⊂ ℝ³` with `0 < η ≤ η*`, every real
interior transmission eigenvalue `k ≠ 0` has `k² ≥ 3π² / (L² (1 + η*))`. -/
theorem faberKrahn_transmissionEigenvalue_3D (b : OrthonormalBasis (Fin 3) ℝ (Rd 3)) {L : ℝ}
    (hL : 0 < L) {η : Rd 3 → ℝ} {ηmax k : ℝ} (hη : ∀ x ∈ boxSetND b L, 0 < η x ∧ η x ≤ ηmax)
    (hk : k ≠ 0) (hITE : IsInteriorTransmissionEigenvalue (m := 2) b L η k) :
    3 * Real.pi ^ 2 / (L ^ 2 * (1 + ηmax)) ≤ k ^ 2 := by
  have h := faberKrahn_transmissionEigenvalue (m := 2) b hL hη hk hITE
  have e : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [e, div_pow, mul_div_assoc', div_div] at h
  exact h

/-- **3D: no non-scattering incident waves below the threshold** `3π² / (L² (1 + η*))`. -/
theorem nonScattering_eq_zero_below_threshold_3D (b : OrthonormalBasis (Fin 3) ℝ (Rd 3))
    {L : ℝ} (hL : 0 < L) {η : Rd 3 → ℝ} {ηmax k : ℝ}
    (hη : ∀ x ∈ boxSetND b L, 0 < η x ∧ η x ≤ ηmax) (hk : k ≠ 0)
    (hlow : k ^ 2 < 3 * Real.pi ^ 2 / (L ^ 2 * (1 + ηmax)))
    {w v : Rd 3 → ℂ} (hw : ContDiff ℝ 2 w) (hv : ContDiff ℝ 2 v)
    (hpw : ∀ x ∈ boxSetND b L, laplacian w x + (k : ℂ) ^ 2 * (1 + (η x : ℂ)) * w x = 0)
    (hpv : ∀ x ∈ boxSetND b L, laplacian v x + (k : ℂ) ^ 2 * v x = 0)
    (hout : ∀ x ∉ boxSetND b L, w x = v x) :
    ∀ x ∈ boxSetND b L, v x = 0 ∧ w x = 0 := by
  refine nonScattering_eq_zero_below_threshold (m := 2) b hL hη hk ?_ hw hv hpw hpv hout
  have e : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [e, div_pow, mul_div_assoc', div_div]
  exact hlow

end ThreeD

end MathlibExt.Analysis.Scattering.InteriorTransmissionEigenvalues3D
