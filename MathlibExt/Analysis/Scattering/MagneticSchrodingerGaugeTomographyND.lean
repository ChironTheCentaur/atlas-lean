/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-!
# Magnetic Schrödinger Gauge Tomography in `d ≥ 3`

Board rung J1 (Track J). For `d ≥ 3`, real `C¹` compactly supported vector potentials `A` and
continuous compactly supported `q`, we study the magnetic Schrödinger operator
`H_{A,q} u = ∑ⱼ (-i∂ⱼ + Aⱼ)² u + q u` on `ℝᵈ = EuclideanSpace ℝ (Fin d)`.

1. **Exact gauge structure of the full operator (`magSchrod_gauge`, `extData_gaugeShift`,
   `curl_gaugeShift`):** `H_{A+∇φ,q}(e^{-iφ}u) = e^{-iφ} H_{A,q} u` for `C²` functions `u`; the
   exterior solution data `{u|_U : H_{A,q} u = λu}` on any region `U` where the `C²` gauge `φ`
   vanishes is unchanged by `(A, q) ↦ (A + ∇φ, q)`; and `curl A = dA` is gauge invariant.
2. **Linearization (`magSchrod_eq`):** `H_{A,q} u = -Δu + L_{A,q} u + |A|² u` with
   `L_{A,q} u = -2i A·∇u - i (div A) u + q u`.
3. **CGO phase encoding of the linearized data (`bornData_eq`, `bornData_gaugeShift`):**
   for complex `ζ₁, ζ₂ ∈ ℂᵈ`, `D_{A,q}(ζ₁,ζ₂) = ∫ e^{iζ₂·x} L_{A,q}(e^{iζ₁·x})` equals
   `∑ⱼ (ζ₁ - ζ₂)ⱼ Âⱼ(ζ₁+ζ₂) + q̂(ζ₁+ζ₂)` and is gauge invariant whenever `ζ₁·ζ₁ = ζ₂·ζ₂`.
4. **`d ≥ 3` closed-form inversion and uniqueness (`cgo_closed_form_inversion`,
   `magnetic_born_uniqueness`):** for every real `ξ` and energy `k`, the four shell pairs
   `ζ = ξ/2 ± (±α e₁ ± iβ e₂)` (`e₁, e₂ ⊥ ξ` orthonormal, `α² - β² = k² - |ξ|²/4`) give
   `q̂(ξ)`, `e₁·Â(ξ)`, `e₂·Â(ξ)` in closed form, hence equal linearized data on the shell
   `ζ·ζ = k²` force `q = q'` and `curl A = curl A'`.
5. **Gauge witness (`magnetic_gauge_witness`):** `A = ∇φ ≠ 0` for a smooth bump `φ` has zero
   magnetic field, the linearized data of `A = 0` and the exterior data of `A = 0` off `B̄(0,2)`.

**Scope (honest):** recovery in item 4 is for the linearized (Born-level) data. The nonlinear
Nakamura–Sun–Uhlmann recovery of `(curl A, q)` from the full operator's boundary data needs magnetic
CGO solutions with a `∂̄`-type phase correction and is not proved here; neither is identifying the
gauge class from `curl A` (Poincaré lemma on `ℝᵈ`), nor any stability estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory FourierTransform Set Filter Topology
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-! ### Section 1: the magnetic Schrödinger operator and exact gauge conjugation -/

section Operator

variable {d : ℕ}

/-- The `j`-th coordinate unit vector of `ℝᵈ`. -/
abbrev ev (j : Fin d) : Rd d := EuclideanSpace.single j 1

/-- Complex partial derivative `∂ⱼ u(x) = Du(x) eⱼ`. -/
def pd (j : Fin d) (u : Rd d → ℂ) (x : Rd d) : ℂ := fderiv ℝ u x (ev j)

/-- Real partial derivative `∂ⱼ φ(x) = Dφ(x) eⱼ`. -/
def pdR (j : Fin d) (φ : Rd d → ℝ) (x : Rd d) : ℝ := fderiv ℝ φ x (ev j)

/-- The magnetic covariant derivative `Dⱼ u = -i ∂ⱼ u + Aⱼ u` for a real vector potential `A`. -/
def magCov (A : Fin d → Rd d → ℝ) (j : Fin d) (u : Rd d → ℂ) : Rd d → ℂ :=
  fun x => -Complex.I * pd j u x + (A j x : ℂ) * u x

/-- The magnetic Schrödinger operator `H_{A,q} u = ∑ⱼ (-i∂ⱼ + Aⱼ)² u + q u`. -/
def magSchrod (A : Fin d → Rd d → ℝ) (q : Rd d → ℂ) (u : Rd d → ℂ) : Rd d → ℂ :=
  fun x => ∑ j, magCov A j (magCov A j u) x + q x * u x

/-- The gauge-transformed potential `A + ∇φ`. -/
def gaugeShift (A : Fin d → Rd d → ℝ) (φ : Rd d → ℝ) : Fin d → Rd d → ℝ :=
  fun j x => A j x + pdR j φ x

/-- The gauge transformation of a wave function, `u ↦ e^{-iφ} u`. -/
def gauge (φ : Rd d → ℝ) (u : Rd d → ℂ) : Rd d → ℂ :=
  fun x => Complex.exp (-Complex.I * (φ x : ℂ)) * u x

/-- The magnetic field `(curl A)ⱼₗ = ∂ⱼ Aₗ - ∂ₗ Aⱼ` (the 2-form `dA`). -/
def curl (A : Fin d → Rd d → ℝ) (j l : Fin d) (x : Rd d) : ℝ :=
  pdR j (A l) x - pdR l (A j) x

theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Rd d → F} {x : Rd d} (hu : DifferentiableAt ℝ u x) (v : Rd d) :
    HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hu' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • v) := by
    simpa using hu.hasFDerivAt
  exact hu'.comp_hasDerivAt (0 : ℝ) hl

theorem fderiv_eq_of_hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Rd d → F} {x : Rd d} (hu : DifferentiableAt ℝ u x) (v : Rd d) {c : F}
    (hc : HasDerivAt (fun t : ℝ => u (x + t • v)) c 0) : fderiv ℝ u x v = c :=
  (hasDerivAt_line hu v).unique hc

theorem pd_gauge {φ : Rd d → ℝ} {w : Rd d → ℂ} {x : Rd d} (hφ : DifferentiableAt ℝ φ x)
    (hw : DifferentiableAt ℝ w x) (j : Fin d) :
    pd j (gauge φ w) x =
      Complex.exp (-Complex.I * (φ x : ℂ)) * (-Complex.I * (pdR j φ x : ℂ) * w x + pd j w x) := by
  have hφl := (hasDerivAt_line hφ (ev j)).ofReal_comp
  have hwl := hasDerivAt_line hw (ev j)
  have he := (hφl.const_mul (-Complex.I)).cexp
  have hprod : HasDerivAt (fun t : ℝ => gauge φ w (x + t • ev j))
      (Complex.exp (-Complex.I * (φ x : ℂ)) * (-Complex.I * (pdR j φ x : ℂ)) * w x +
        Complex.exp (-Complex.I * (φ x : ℂ)) * pd j w x) 0 := by
    have h := he.mul hwl
    simp only [zero_smul, add_zero] at h
    exact h
  have hdiff : DifferentiableAt ℝ (gauge φ w) x := by
    unfold gauge
    exact (((Complex.ofRealCLM.differentiableAt.comp x hφ).const_mul
      (-Complex.I)).cexp).mul hw
  rw [pd, fderiv_eq_of_hasDerivAt_line hdiff (ev j) hprod]
  ring

/-- **First-order gauge covariance:** `Dⱼ^{A+∇φ} (e^{-iφ} w) = e^{-iφ} Dⱼ^{A} w`. -/
theorem magCov_gauge (A : Fin d → Rd d → ℝ) {φ : Rd d → ℝ} {w : Rd d → ℂ} {x : Rd d}
    (hφ : DifferentiableAt ℝ φ x) (hw : DifferentiableAt ℝ w x) (j : Fin d) :
    magCov (gaugeShift A φ) j (gauge φ w) x = gauge φ (magCov A j w) x := by
  simp only [magCov, gaugeShift, gauge, pd_gauge hφ hw j, Complex.ofReal_add]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (Complex.exp (-Complex.I * (φ x : ℂ)) * (pdR j φ x : ℂ) * w x) * hI

theorem differentiable_pd {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u) (j : Fin d) :
    Differentiable ℝ (pd j u) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (h1.differentiable (by norm_num)).clm_apply (differentiable_const _)

theorem differentiable_pdR {φ : Rd d → ℝ} (hφ : ContDiff ℝ 2 φ) (j : Fin d) :
    Differentiable ℝ (pdR j φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  exact (h1.differentiable (by norm_num)).clm_apply (differentiable_const _)

theorem differentiable_magCov {A : Fin d → Rd d → ℝ} (hA : ∀ j, Differentiable ℝ (A j))
    {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u) (j : Fin d) : Differentiable ℝ (magCov A j u) := by
  unfold magCov
  exact ((differentiable_pd hu j).const_mul _).add
    ((Complex.ofRealCLM.differentiable.comp (hA j)).mul (hu.differentiable (by norm_num)))

theorem differentiable_gaugeShift {A : Fin d → Rd d → ℝ} (hA : ∀ j, Differentiable ℝ (A j))
    {φ : Rd d → ℝ} (hφ : ContDiff ℝ 2 φ) (j : Fin d) : Differentiable ℝ (gaugeShift A φ j) :=
  (hA j).add (differentiable_pdR hφ j)

theorem contDiff_gauge {φ : Rd d → ℝ} {u : Rd d → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (gauge φ u) := by
  unfold gauge
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).cexp.mul hu

/-- **Exact gauge conjugation of the full magnetic Schrödinger operator:**
`H_{A+∇φ,q} (e^{-iφ} u) = e^{-iφ} H_{A,q} u` for `C²` wave functions `u`. -/
theorem magSchrod_gauge (A : Fin d → Rd d → ℝ) (q : Rd d → ℂ) {φ : Rd d → ℝ} {u : Rd d → ℂ}
    (hφ : Differentiable ℝ φ) (hA : ∀ j, Differentiable ℝ (A j)) (hu : ContDiff ℝ 2 u) :
    magSchrod (gaugeShift A φ) q (gauge φ u) = gauge φ (magSchrod A q u) := by
  funext x
  have h1 : ∀ j, magCov (gaugeShift A φ) j (gauge φ u) = gauge φ (magCov A j u) := fun j =>
    funext fun y => magCov_gauge A (hφ y) ((hu.differentiable (by norm_num)) y) j
  have h2 : ∀ j, magCov (gaugeShift A φ) j (gauge φ (magCov A j u)) x =
      gauge φ (magCov A j (magCov A j u)) x := fun j =>
    magCov_gauge A (hφ x) (differentiable_magCov hA hu j x) j
  simp only [magSchrod, h1, h2, gauge]
  rw [mul_add, Finset.mul_sum]
  ring

theorem pdR_neg (φ : Rd d → ℝ) (j : Fin d) (x : Rd d) :
    pdR j (fun y => -φ y) x = -pdR j φ x := by
  simp [pdR]

theorem gaugeShift_gaugeShift_neg (A : Fin d → Rd d → ℝ) (φ : Rd d → ℝ) :
    gaugeShift (gaugeShift A φ) (fun y => -φ y) = A := by
  funext j x
  simp only [gaugeShift, pdR_neg]
  ring

/-- Solutions `u ∈ C²(ℝᵈ)` of `H_{A,q} u = λ u`. -/
def solSet (A : Fin d → Rd d → ℝ) (q : Rd d → ℂ) (lam : ℂ) : Set (Rd d → ℂ) :=
  {u | ContDiff ℝ 2 u ∧ ∀ x, magSchrod A q u x = lam * u x}

/-- Exterior solution data on a measurement region `U`: all restrictions `u|_U` of global solutions.
Every boundary or scattering measurement taken in `U` is a function of this set. -/
def extData (A : Fin d → Rd d → ℝ) (q : Rd d → ℂ) (lam : ℂ) (U : Set (Rd d)) : Set (U → ℂ) :=
  (fun u (x : U) => u x) '' solSet A q lam

theorem gauge_mem_solSet {A : Fin d → Rd d → ℝ} {q : Rd d → ℂ} {lam : ℂ} {φ : Rd d → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA : ∀ j, Differentiable ℝ (A j)) {u : Rd d → ℂ}
    (hu : u ∈ solSet A q lam) : gauge φ u ∈ solSet (gaugeShift A φ) q lam := by
  refine ⟨contDiff_gauge hφ hu.1, fun x => ?_⟩
  rw [magSchrod_gauge A q (hφ.differentiable (by norm_num)) hA hu.1]
  simp only [gauge, hu.2 x]
  ring

/-- **Gauge invariance of the data:** if `φ ∈ C²` vanishes on the measurement region `U`, then
`(A + ∇φ, q)` and `(A, q)` have identical exterior solution data on `U`. -/
theorem extData_gaugeShift {A : Fin d → Rd d → ℝ} (q : Rd d → ℂ) (lam : ℂ) {U : Set (Rd d)}
    {φ : Rd d → ℝ} (hφ : ContDiff ℝ 2 φ) (hA : ∀ j, Differentiable ℝ (A j))
    (hU : ∀ x ∈ U, φ x = 0) : extData (gaugeShift A φ) q lam U = extData A q lam U := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨gauge (fun y => -φ y) v, ?_, ?_⟩
    · have h := gauge_mem_solSet (φ := fun y => -φ y) hφ.neg (differentiable_gaugeShift hA hφ) hv
      rwa [gaugeShift_gaugeShift_neg] at h
    · funext x
      simp [gauge, hU x x.2]
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨gauge φ u, gauge_mem_solSet hφ hA hu, by funext x; simp [gauge, hU x x.2]⟩

theorem pdR_pdR_comm {φ : Rd d → ℝ} (hφ : ContDiff ℝ 2 φ) (j l : Fin d) (x : Rd d) :
    pdR j (pdR l φ) x = pdR l (pdR j φ) x := by
  have hs := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  change fderiv ℝ (fun y => fderiv ℝ φ y (ev l)) x (ev j) =
    fderiv ℝ (fun y => fderiv ℝ φ y (ev j)) x (ev l)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hs (ev j) (ev l)

/-- **The magnetic field is gauge invariant:** `curl (A + ∇φ) = curl A` for `φ ∈ C²`. -/
theorem curl_gaugeShift {A : Fin d → Rd d → ℝ} (hA : ∀ j, Differentiable ℝ (A j))
    {φ : Rd d → ℝ} (hφ : ContDiff ℝ 2 φ) : curl (gaugeShift A φ) = curl A := by
  funext j l x
  have hadd : ∀ a b : Fin d, pdR a (gaugeShift A φ b) x = pdR a (A b) x + pdR a (pdR b φ) x :=
    fun a b => by
      change fderiv ℝ (fun y => A b y + pdR b φ y) x (ev a) = _
      rw [fderiv_fun_add (hA b x) (differentiable_pdR hφ b x)]
      rfl
  simp only [curl, hadd, pdR_pdR_comm hφ j l]
  ring

/-- Laplacian `Δu = ∑ⱼ ∂ⱼ² u`. -/
def lap (u : Rd d → ℂ) (x : Rd d) : ℂ := ∑ j, pd j (pd j u) x

/-- Divergence `div A = ∑ⱼ ∂ⱼ Aⱼ`. -/
def divA (A : Fin d → Rd d → ℝ) (x : Rd d) : ℂ := ∑ j, (pdR j (A j) x : ℂ)

/-- The part of `H_{A,q} + Δ` that is linear in `(A, q)`:
`L_{A,q} u = -2i A·∇u - i (div A) u + q u`. -/
def linOp (A : Fin d → Rd d → ℝ) (q : Rd d → ℂ) (u : Rd d → ℂ) (x : Rd d) : ℂ :=
  -2 * Complex.I * ∑ j, (A j x : ℂ) * pd j u x - Complex.I * divA A x * u x + q x * u x

theorem pd_magCov {A : Fin d → Rd d → ℝ} (hA : ∀ j, Differentiable ℝ (A j)) {u : Rd d → ℂ}
    (hu : ContDiff ℝ 2 u) (j : Fin d) (x : Rd d) :
    pd j (magCov A j u) x = -Complex.I * pd j (pd j u) x + (pdR j (A j) x : ℂ) * u x +
      (A j x : ℂ) * pd j u x := by
  have h1 := hasDerivAt_line (differentiable_pd hu j x) (ev j)
  have h2 := (hasDerivAt_line (hA j x) (ev j)).ofReal_comp
  have h3 := hasDerivAt_line ((hu.differentiable (by norm_num)) x) (ev j)
  have h : HasDerivAt (fun t : ℝ => magCov A j u (x + t • ev j))
      (-Complex.I * fderiv ℝ (pd j u) x (ev j) +
        ((fderiv ℝ (A j) x (ev j) : ℂ) * u x + (A j x : ℂ) * fderiv ℝ u x (ev j))) 0 := by
    have h' := (h1.const_mul (-Complex.I)).add (h2.mul h3)
    simp only [zero_smul, add_zero] at h'
    exact h'
  have e := fderiv_eq_of_hasDerivAt_line (differentiable_magCov hA hu j x) (ev j) h
  simp only [pd, pdR] at e ⊢
  rw [e]
  ring

/-- **Expansion of the magnetic Schrödinger operator:**
`H_{A,q} u = -Δu + L_{A,q} u + |A|² u`, so `L_{A,q}` is its linearization in `(A, q)` at `0`. -/
theorem magSchrod_eq {A : Fin d → Rd d → ℝ} (hA : ∀ j, Differentiable ℝ (A j)) (q : Rd d → ℂ)
    {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u) (x : Rd d) :
    magSchrod A q u x = -lap u x + linOp A q u x + (∑ j, (A j x : ℂ) ^ 2) * u x := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hj : ∀ j, magCov A j (magCov A j u) x = -pd j (pd j u) x -
      Complex.I * (pdR j (A j) x : ℂ) * u x - 2 * Complex.I * ((A j x : ℂ) * pd j u x) +
      (A j x : ℂ) ^ 2 * u x := by
    intro j
    rw [show magCov A j (magCov A j u) x =
      -Complex.I * pd j (magCov A j u) x + (A j x : ℂ) * magCov A j u x from rfl, pd_magCov hA hu]
    simp only [magCov]
    linear_combination (pd j (pd j u) x) * hI
  simp only [magSchrod, lap, linOp, divA]
  rw [Finset.sum_congr rfl (fun j _ => hj j)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end Operator

/-! ### Section 2: complex exponentials and the linearized (Born) CGO data -/

section Born

variable {d : ℕ}

/-- Bilinear (non-Hermitian) dot product on `ℂᵈ`. -/
def cdotC (ζ w : Fin d → ℂ) : ℂ := ∑ j, ζ j * w j

/-- `ζ · x` for complex `ζ ∈ ℂᵈ` and real `x ∈ ℝᵈ`. -/
def cdotX (ζ : Fin d → ℂ) (x : Rd d) : ℂ := ∑ j, ζ j * (x j : ℂ)

/-- The complex exponential `e^{i ζ·x}` (a CGO-type phase when `Im ζ ≠ 0`). -/
def expo (ζ : Fin d → ℂ) (x : Rd d) : ℂ := Complex.exp (Complex.I * cdotX ζ x)

/-- The (complexified) Fourier-type transform `F f (η) = ∫ e^{i η·x} f(x) dx`. -/
def Fz (f : Rd d → ℂ) (η : Fin d → ℂ) : ℂ := ∫ x, expo η x * f x

/-- A real function viewed as a complex one. -/
def ofRe (f : Rd d → ℝ) : Rd d → ℂ := fun x => (f x : ℂ)

/-- The real vector `ξ ∈ ℝᵈ` as a complex vector. -/
def cv (ξ : Rd d) : Fin d → ℂ := fun j => (ξ j : ℂ)

/-- **Linearized magnetic CGO data:** `D_{A,q}(ζ₁, ζ₂) = ∫ e^{iζ₂·x} L_{A,q}(e^{iζ₁·x}) dx`. -/
def bornData (A : Fin d → Rd d → ℝ) (q : Rd d → ℂ) (ζ₁ ζ₂ : Fin d → ℂ) : ℂ :=
  ∫ x, expo ζ₂ x * linOp A q (expo ζ₁) x

theorem cdotX_line (ζ : Fin d → ℂ) (x : Rd d) (j : Fin d) (t : ℝ) :
    cdotX ζ (x + t • ev j) = cdotX ζ x + t * ζ j := by
  have h : ∀ m, ζ m * (((x + t • ev j) m : ℝ) : ℂ) =
      ζ m * (x m : ℂ) + if m = j then (t : ℂ) * ζ j else 0 := by
    intro m
    by_cases hm : m = j
    · subst hm; simp; ring
    · simp [hm]
  simp only [cdotX]
  rw [Finset.sum_congr rfl (fun m _ => h m), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem differentiable_cdotX (ζ : Fin d → ℂ) : Differentiable ℝ (cdotX ζ) := by
  have h : ∀ j, Differentiable ℝ (fun x : Rd d => ζ j * ((x j : ℝ) : ℂ)) := fun j =>
    (Complex.ofRealCLM.differentiable.comp
      (EuclideanSpace.proj j : Rd d →L[ℝ] ℝ).differentiable).const_mul _
  unfold cdotX
  exact Differentiable.fun_sum fun j _ => h j

theorem differentiable_expo (ζ : Fin d → ℂ) : Differentiable ℝ (expo ζ) :=
  ((differentiable_cdotX ζ).const_mul _).cexp

theorem continuous_expo (ζ : Fin d → ℂ) : Continuous (expo ζ) :=
  (differentiable_expo ζ).continuous

theorem pd_expo (ζ : Fin d → ℂ) (j : Fin d) (x : Rd d) :
    pd j (expo ζ) x = Complex.I * ζ j * expo ζ x := by
  have h0 : HasDerivAt (fun t : ℝ => Complex.I * (cdotX ζ x + (t : ℂ) * ζ j))
      (Complex.I * (1 * ζ j)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (ζ j)).const_add _).const_mul _
  have h : HasDerivAt (fun t : ℝ => expo ζ (x + t • ev j)) (Complex.I * ζ j * expo ζ x) 0 := by
    simp only [expo, cdotX_line]
    convert h0.cexp using 1
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    ring
  exact fderiv_eq_of_hasDerivAt_line (differentiable_expo ζ x) _ h

theorem expo_mul (ζ₁ ζ₂ : Fin d → ℂ) (x : Rd d) : expo ζ₁ x * expo ζ₂ x = expo (ζ₁ + ζ₂) x := by
  simp only [expo, ← Complex.exp_add, cdotX, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring_nf

theorem integrable_expo_mul {f : Rd d → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (η : Fin d → ℂ) : Integrable (fun x => expo η x * f x) :=
  ((continuous_expo η).mul hf).integrable_of_hasCompactSupport (hfc.mul_left)

theorem pd_ofRe {a : Rd d → ℝ} {x : Rd d} (ha : DifferentiableAt ℝ a x) (j : Fin d) :
    pd j (ofRe a) x = (pdR j a x : ℂ) :=
  fderiv_eq_of_hasDerivAt_line (Complex.ofRealCLM.differentiableAt.comp x ha) _
    (hasDerivAt_line ha (ev j)).ofReal_comp

theorem continuous_pdR {a : Rd d → ℝ} (ha : ContDiff ℝ 1 a) (j : Fin d) :
    Continuous (pdR j a) :=
  (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_pdR {a : Rd d → ℝ} (hac : HasCompactSupport a) (j : Fin d) :
    HasCompactSupport (pdR j a) :=
  hac.fderiv_apply (𝕜 := ℝ) (ev j)

theorem continuous_ofRe {a : Rd d → ℝ} (ha : Continuous a) : Continuous (ofRe a) :=
  Complex.continuous_ofReal.comp ha

theorem hasCompactSupport_ofRe {a : Rd d → ℝ} (hac : HasCompactSupport a) :
    HasCompactSupport (ofRe a) :=
  hac.comp_left Complex.ofReal_zero

/-- **Integration by parts against a CGO exponential:** `F(∂ⱼ a)(η) = -i ηⱼ F a (η)`. -/
theorem Fz_pdR {a : Rd d → ℝ} (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a)
    (η : Fin d → ℂ) (j : Fin d) :
    Fz (ofRe (pdR j a)) η = -(Complex.I * η j) * Fz (ofRe a) η := by
  have hda : Differentiable ℝ a := ha.differentiable one_ne_zero
  have hdg : Differentiable ℝ (ofRe a) := Complex.ofRealCLM.differentiable.comp hda
  have hd : ∀ x, fderiv ℝ (ofRe a) x (ev j) = (pdR j a x : ℂ) := fun x => pd_ofRe (hda x) j
  have he : ∀ x, fderiv ℝ (expo η) x (ev j) = Complex.I * η j * expo η x := pd_expo η j
  have hc := continuous_ofRe ha.continuous
  have hcs := hasCompactSupport_ofRe hac
  have hcd := continuous_ofRe (continuous_pdR ha j)
  have hcds := hasCompactSupport_ofRe (hasCompactSupport_pdR hac j)
  have i1 : Integrable (fun x => fderiv ℝ (expo η) x (ev j) * ofRe a x) := by
    simp_rw [he, mul_assoc]
    exact ((integrable_expo_mul hc hcs η).const_mul (η j)).const_mul Complex.I
  have i2 : Integrable (fun x => expo η x * fderiv ℝ (ofRe a) x (ev j)) := by
    simp_rw [hd]
    exact integrable_expo_mul hcd hcds η
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) i1 i2
    (integrable_expo_mul hc hcs η) (fun x _ => differentiable_expo η x) (fun x _ => hdg x)
  simp_rw [hd, he, mul_assoc] at ibp
  rw [integral_const_mul] at ibp
  simp only [Fz, ofRe] at ibp ⊢
  rw [ibp]
  simp only [integral_const_mul]
  ring

theorem Fz_add {f g : Rd d → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (η : Fin d → ℂ) :
    Fz (fun x => f x + g x) η = Fz f η + Fz g η := by
  simp only [Fz, mul_add]
  exact integral_add (integrable_expo_mul hf hfc η) (integrable_expo_mul hg hgc η)

theorem Fz_sub {f g : Rd d → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (η : Fin d → ℂ) :
    Fz (fun x => f x - g x) η = Fz f η - Fz g η := by
  simp only [Fz, mul_sub]
  exact integral_sub (integrable_expo_mul hf hfc η) (integrable_expo_mul hg hgc η)

/-- Admissible magnetic data: `C¹` compactly supported real `A`, continuous compactly supported
complex `q`. -/
structure Admissible (A : Fin d → Rd d → ℝ) (q : Rd d → ℂ) : Prop where
  contDiff_A : ∀ j, ContDiff ℝ 1 (A j)
  compact_A : ∀ j, HasCompactSupport (A j)
  continuous_q : Continuous q
  compact_q : HasCompactSupport q

/-- **Closed form of the linearized CGO data (phase encoding):**
`D_{A,q}(ζ₁, ζ₂) = ∑ⱼ (ζ₁ - ζ₂)ⱼ F Aⱼ (ζ₁ + ζ₂) + F q (ζ₁ + ζ₂)`. -/
theorem bornData_eq {A : Fin d → Rd d → ℝ} {q : Rd d → ℂ} (h : Admissible A q)
    (ζ₁ ζ₂ : Fin d → ℂ) :
    bornData A q ζ₁ ζ₂ =
      ∑ j, (ζ₁ j - ζ₂ j) * Fz (ofRe (A j)) (ζ₁ + ζ₂) + Fz q (ζ₁ + ζ₂) := by
  set η := ζ₁ + ζ₂ with hη
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hpt : ∀ x, expo ζ₂ x * linOp A q (expo ζ₁) x =
      (∑ j, (2 * ζ₁ j) * (expo η x * ofRe (A j) x) +
        (-Complex.I) * ∑ j, expo η x * ofRe (pdR j (A j)) x) + expo η x * q x := by
    intro x
    have e1 : (-2 * Complex.I) * (∑ j, (A j x : ℂ) * (Complex.I * ζ₁ j * expo ζ₁ x)) *
        expo ζ₂ x = ∑ j, (2 * ζ₁ j) * (expo η x * ofRe (A j) x) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hη, ← expo_mul]
      simp only [ofRe]
      linear_combination (-2 * (A j x : ℂ) * ζ₁ j * expo ζ₁ x * expo ζ₂ x) * hI
    have e2 : ∑ j, expo η x * ofRe (pdR j (A j)) x = expo η x * divA A x := by
      rw [divA, Finset.mul_sum]
      rfl
    simp only [linOp, pd_expo]
    rw [e2, hη, ← expo_mul] at *
    rw [← e1]
    ring
  have hcA : ∀ j, Continuous (ofRe (A j)) := fun j => continuous_ofRe (h.contDiff_A j).continuous
  have hsA : ∀ j, HasCompactSupport (ofRe (A j)) := fun j => hasCompactSupport_ofRe (h.compact_A j)
  have hcD : ∀ j, Continuous (ofRe (pdR j (A j))) := fun j =>
    continuous_ofRe (continuous_pdR (h.contDiff_A j) j)
  have hsD : ∀ j, HasCompactSupport (ofRe (pdR j (A j))) := fun j =>
    hasCompactSupport_ofRe (hasCompactSupport_pdR (h.compact_A j) j)
  have i1 : Integrable (fun x => ∑ j, (2 * ζ₁ j) * (expo η x * ofRe (A j) x)) :=
    integrable_finsetSum _ fun j _ => (integrable_expo_mul (hcA j) (hsA j) η).const_mul _
  have i2 : Integrable (fun x => (-Complex.I) * ∑ j, expo η x * ofRe (pdR j (A j)) x) :=
    (integrable_finsetSum _ fun j _ => integrable_expo_mul (hcD j) (hsD j) η).const_mul _
  have i3 := integrable_expo_mul h.continuous_q h.compact_q η
  have i12 : Integrable (fun x => (∑ j, (2 * ζ₁ j) * (expo η x * ofRe (A j) x)) +
      (-Complex.I) * ∑ j, expo η x * ofRe (pdR j (A j)) x) := i1.add i2
  rw [bornData, integral_congr_ae (Eventually.of_forall hpt), integral_add i12 i3,
    integral_add i1 i2, integral_const_mul, integral_finsetSum _ fun j _ =>
      (integrable_expo_mul (hcA j) (hsA j) η).const_mul _,
    integral_finsetSum _ fun j _ => integrable_expo_mul (hcD j) (hsD j) η]
  have hF : ∀ j, ∫ x, expo η x * ofRe (pdR j (A j)) x =
      -(Complex.I * η j) * Fz (ofRe (A j)) η := fun j =>
    Fz_pdR (h.contDiff_A j) (h.compact_A j) η j
  simp only [integral_const_mul, hF]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fz, hη, Pi.add_apply]
  linear_combination (ζ₁ j + ζ₂ j) * (∫ x, expo (ζ₁ + ζ₂) x * ofRe (A j) x) * hI

theorem contDiff_pdR {φ : Rd d → ℝ} (hφ : ContDiff ℝ 2 φ) (j : Fin d) :
    ContDiff ℝ 1 (pdR j φ) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Gauge shifts by `C²` compactly supported `φ` preserve admissibility. -/
theorem Admissible.gaugeShift {A : Fin d → Rd d → ℝ} {q : Rd d → ℂ} (h : Admissible A q)
    {φ : Rd d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    Admissible (gaugeShift A φ) q where
  contDiff_A j := (h.contDiff_A j).add (contDiff_pdR hφ j)
  compact_A j := (h.compact_A j).add (hasCompactSupport_pdR hφc j)
  continuous_q := h.continuous_q
  compact_q := h.compact_q

/-- **Gauge invariance of the linearized CGO data on an energy shell:** if
`ζ₁·ζ₁ = ζ₂·ζ₂` then `D_{A+∇φ,q}(ζ₁,ζ₂) = D_{A,q}(ζ₁,ζ₂)`. -/
theorem bornData_gaugeShift {A : Fin d → Rd d → ℝ} {q : Rd d → ℂ} (h : Admissible A q)
    {φ : Rd d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {ζ₁ ζ₂ : Fin d → ℂ}
    (hshell : cdotC ζ₁ ζ₁ = cdotC ζ₂ ζ₂) :
    bornData (gaugeShift A φ) q ζ₁ ζ₂ = bornData A q ζ₁ ζ₂ := by
  rw [bornData_eq (h.gaugeShift hφ hφc), bornData_eq h]
  have hsplit : ∀ j, Fz (ofRe (gaugeShift A φ j)) (ζ₁ + ζ₂) =
      Fz (ofRe (A j)) (ζ₁ + ζ₂) - Complex.I * (ζ₁ j + ζ₂ j) * Fz (ofRe φ) (ζ₁ + ζ₂) := by
    intro j
    have e : ofRe (gaugeShift A φ j) = fun x => ofRe (A j) x + ofRe (pdR j φ) x := by
      funext x; simp [ofRe, gaugeShift]
    rw [e, Fz_add (continuous_ofRe (h.contDiff_A j).continuous)
      (hasCompactSupport_ofRe (h.compact_A j))
      (continuous_ofRe (continuous_pdR (hφ.of_le (by norm_num)) j))
      (hasCompactSupport_ofRe (hasCompactSupport_pdR hφc j)),
      Fz_pdR (hφ.of_le (by norm_num)) hφc]
    simp only [Pi.add_apply]
    ring
  simp only [hsplit, mul_sub, Finset.sum_sub_distrib]
  have hz : ∑ j, (ζ₁ j - ζ₂ j) * (Complex.I * (ζ₁ j + ζ₂ j) * Fz (ofRe φ) (ζ₁ + ζ₂)) =
      Complex.I * Fz (ofRe φ) (ζ₁ + ζ₂) * (cdotC ζ₁ ζ₁ - cdotC ζ₂ ζ₂) := by
    simp only [cdotC, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hz, hshell, sub_self, mul_zero, sub_zero]

end Born

/-! ### Section 3: `d ≥ 3` energy-shell CGO pairs, closed-form inversion and uniqueness -/

section Recovery

variable {d : ℕ}

theorem sum_ofReal_mul (x y : Rd d) :
    ∑ j, ((x j : ℝ) : ℂ) * (y j : ℂ) = ((⟪x, y⟫ : ℝ) : ℂ) := by
  simp [PiLp.inner_apply, mul_comm]

/-- The pairing `⟨e, X⟩ = ∑ⱼ eⱼ Xⱼ` of a real direction with a complex vector. -/
def tpair (e : Rd d) (X : Fin d → ℂ) : ℂ := ∑ j, (e j : ℂ) * X j

/-- The vector `Â(ξ) = (F Aⱼ (ξ))ⱼ` of Fourier transforms of the potential at real `ξ`. -/
def hatA (A : Fin d → Rd d → ℝ) (ξ : Rd d) : Fin d → ℂ := fun j => Fz (ofRe (A j)) (cv ξ)

/-- First vector of the CGO pair: `ζ₁ = ξ/2 + w`. -/
def pairPlus (ξ : Rd d) (w : Fin d → ℂ) : Fin d → ℂ := fun j => (ξ j : ℂ) / 2 + w j

/-- Second vector of the CGO pair: `ζ₂ = ξ/2 - w`. -/
def pairMinus (ξ : Rd d) (w : Fin d → ℂ) : Fin d → ℂ := fun j => (ξ j : ℂ) / 2 - w j

/-- The complex transverse vector `w = α e₁ + i β e₂`. -/
def wvec (α β : ℝ) (e₁ e₂ : Rd d) : Fin d → ℂ :=
  fun j => ((α * e₁ j : ℝ) : ℂ) + Complex.I * ((β * e₂ j : ℝ) : ℂ)

theorem tpair_cv (e ξ : Rd d) : tpair e (cv ξ) = ((⟪e, ξ⟫ : ℝ) : ℂ) := by
  simp only [tpair, cv]
  exact sum_ofReal_mul e ξ

theorem sum_wvec_mul (α β : ℝ) (e₁ e₂ : Rd d) (X : Fin d → ℂ) :
    ∑ j, wvec α β e₁ e₂ j * X j = α * tpair e₁ X + Complex.I * β * tpair e₂ X := by
  simp only [wvec, tpair, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> push_cast <;> ring

theorem tpair_wvec (e : Rd d) (α β : ℝ) (e₁ e₂ : Rd d) :
    tpair e (wvec α β e₁ e₂) = α * ((⟪e, e₁⟫ : ℝ) : ℂ) + Complex.I * β * ((⟪e, e₂⟫ : ℝ) : ℂ) := by
  rw [← sum_ofReal_mul, ← sum_ofReal_mul]
  simp only [tpair, wvec, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> push_cast <;> ring

theorem bornData_pair {A : Fin d → Rd d → ℝ} {q : Rd d → ℂ} (h : Admissible A q) (ξ : Rd d)
    (w : Fin d → ℂ) :
    bornData A q (pairPlus ξ w) (pairMinus ξ w) = 2 * ∑ j, w j * hatA A ξ j + Fz q (cv ξ) := by
  rw [bornData_eq h]
  have hs : pairPlus ξ w + pairMinus ξ w = cv ξ := by
    funext j; simp only [Pi.add_apply, pairPlus, pairMinus, cv]; ring
  rw [hs, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pairPlus, pairMinus, hatA]
  ring

theorem sum_cv_sq (ξ : Rd d) : ∑ j, cv ξ j * cv ξ j = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← real_inner_self_eq_norm_sq, ← sum_ofReal_mul]
  rfl

theorem cdotC_pairPlus (ξ : Rd d) (w : Fin d → ℂ) :
    cdotC (pairPlus ξ w) (pairPlus ξ w) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) / 4 + ∑ j, w j * cv ξ j + cdotC w w := by
  have e : ∀ j, pairPlus ξ w j * pairPlus ξ w j =
      cv ξ j * cv ξ j / 4 + w j * cv ξ j + w j * w j := fun j => by
    simp only [pairPlus, cv]; ring
  simp only [cdotC, e, Finset.sum_add_distrib, ← Finset.sum_div, sum_cv_sq]

theorem cdotC_pairMinus (ξ : Rd d) (w : Fin d → ℂ) :
    cdotC (pairMinus ξ w) (pairMinus ξ w) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) / 4 - ∑ j, w j * cv ξ j + cdotC w w := by
  have e : ∀ j, pairMinus ξ w j * pairMinus ξ w j =
      cv ξ j * cv ξ j / 4 - w j * cv ξ j + w j * w j := fun j => by
    simp only [pairMinus, cv]; ring
  simp only [cdotC, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_cv_sq]

/-- A transverse frame for `ξ`: unit `e₁ ⊥ e₂`, both orthogonal to `ξ`. -/
structure TransverseFrame (ξ e₁ e₂ : Rd d) : Prop where
  norm_e₁ : ‖e₁‖ = 1
  norm_e₂ : ‖e₂‖ = 1
  inner_e₁_e₂ : ⟪e₁, e₂⟫ = 0
  inner_ξ_e₁ : ⟪ξ, e₁⟫ = 0
  inner_ξ_e₂ : ⟪ξ, e₂⟫ = 0

/-- **Energy of the CGO pair:** on a transverse frame,
`ζ₁·ζ₁ = ζ₂·ζ₂ = |ξ|²/4 + α² - β²` for `w = α e₁ + iβ e₂`. -/
theorem cdotC_pair_wvec {ξ e₁ e₂ : Rd d} (hF : TransverseFrame ξ e₁ e₂) (α β : ℝ) :
    cdotC (pairPlus ξ (wvec α β e₁ e₂)) (pairPlus ξ (wvec α β e₁ e₂)) =
      ((‖ξ‖ ^ 2 / 4 + α ^ 2 - β ^ 2 : ℝ) : ℂ) ∧
    cdotC (pairMinus ξ (wvec α β e₁ e₂)) (pairMinus ξ (wvec α β e₁ e₂)) =
      ((‖ξ‖ ^ 2 / 4 + α ^ 2 - β ^ 2 : ℝ) : ℂ) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h1 : ∑ j, wvec α β e₁ e₂ j * cv ξ j = 0 := by
    rw [sum_wvec_mul, tpair_cv, tpair_cv, real_inner_comm, hF.inner_ξ_e₁, real_inner_comm,
      hF.inner_ξ_e₂]
    simp
  have h2 : cdotC (wvec α β e₁ e₂) (wvec α β e₁ e₂) = ((α ^ 2 - β ^ 2 : ℝ) : ℂ) := by
    rw [cdotC, sum_wvec_mul, tpair_wvec, tpair_wvec, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hF.norm_e₁, hF.norm_e₂, hF.inner_e₁_e₂, real_inner_comm,
      hF.inner_e₁_e₂]
    push_cast
    linear_combination (β ^ 2 : ℂ) * hI
  rw [cdotC_pairPlus, cdotC_pairMinus, h1, h2]
  constructor <;> push_cast <;> ring

/-- The shell constant `c = k² - |ξ|²/4`. -/
def shellC (k : ℝ) (ξ : Rd d) : ℝ := k ^ 2 - ‖ξ‖ ^ 2 / 4

/-- Real amplitude `α = √(c + |c| + 1) > 0` of the CGO direction `e₁`. -/
def cgoAlpha (k : ℝ) (ξ : Rd d) : ℝ := Real.sqrt (shellC k ξ + |shellC k ξ| + 1)

/-- Imaginary amplitude `β = √(|c| + 1) > 0` of the CGO direction `e₂`. -/
def cgoBeta (k : ℝ) (ξ : Rd d) : ℝ := Real.sqrt (|shellC k ξ| + 1)

theorem cgoAlpha_pos (k : ℝ) (ξ : Rd d) : 0 < cgoAlpha k ξ :=
  Real.sqrt_pos.mpr (by linarith [le_abs_self (shellC k ξ), neg_abs_le (shellC k ξ)])

theorem cgoBeta_pos (k : ℝ) (ξ : Rd d) : 0 < cgoBeta k ξ :=
  Real.sqrt_pos.mpr (by linarith [abs_nonneg (shellC k ξ)])

theorem cgoAlpha_sq_sub_cgoBeta_sq (k : ℝ) (ξ : Rd d) :
    cgoAlpha k ξ ^ 2 - cgoBeta k ξ ^ 2 = shellC k ξ := by
  rw [cgoAlpha, cgoBeta, Real.sq_sqrt (by linarith [neg_abs_le (shellC k ξ)]),
    Real.sq_sqrt (by linarith [abs_nonneg (shellC k ξ)])]
  ring

/-- The measured linearized CGO datum for sign choice `(s₁, s₂)`:
`D(s₁,s₂) = D_{A,q}(ξ/2 + w, ξ/2 - w)`, `w = s₁ α e₁ + i s₂ β e₂`. -/
def cgoDatum (A : Fin d → Rd d → ℝ) (q : Rd d → ℂ) (k : ℝ) (ξ e₁ e₂ : Rd d) (s₁ s₂ : ℝ) : ℂ :=
  bornData A q (pairPlus ξ (wvec (s₁ * cgoAlpha k ξ) (s₂ * cgoBeta k ξ) e₁ e₂))
    (pairMinus ξ (wvec (s₁ * cgoAlpha k ξ) (s₂ * cgoBeta k ξ) e₁ e₂))

/-- Every sign choice gives a CGO pair on the energy shell `ζ·ζ = k²`. -/
theorem cgoDatum_on_shell {ξ e₁ e₂ : Rd d} (hF : TransverseFrame ξ e₁ e₂) (k : ℝ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    cdotC (pairPlus ξ (wvec (s₁ * cgoAlpha k ξ) (s₂ * cgoBeta k ξ) e₁ e₂))
        (pairPlus ξ (wvec (s₁ * cgoAlpha k ξ) (s₂ * cgoBeta k ξ) e₁ e₂)) = ((k ^ 2 : ℝ) : ℂ) ∧
      cdotC (pairMinus ξ (wvec (s₁ * cgoAlpha k ξ) (s₂ * cgoBeta k ξ) e₁ e₂))
        (pairMinus ξ (wvec (s₁ * cgoAlpha k ξ) (s₂ * cgoBeta k ξ) e₁ e₂)) = ((k ^ 2 : ℝ) : ℂ) := by
  have hc : ‖ξ‖ ^ 2 / 4 + (s₁ * cgoAlpha k ξ) ^ 2 - (s₂ * cgoBeta k ξ) ^ 2 = k ^ 2 := by
    have := cgoAlpha_sq_sub_cgoBeta_sq k ξ
    simp only [shellC] at this
    nlinarith
  rw [← hc]
  exact cdotC_pair_wvec hF _ _

theorem cgoDatum_eq {A : Fin d → Rd d → ℝ} {q : Rd d → ℂ} (h : Admissible A q) (k : ℝ)
    (ξ e₁ e₂ : Rd d) (s₁ s₂ : ℝ) :
    cgoDatum A q k ξ e₁ e₂ s₁ s₂ = 2 * (s₁ * cgoAlpha k ξ) * tpair e₁ (hatA A ξ) +
      2 * Complex.I * (s₂ * cgoBeta k ξ) * tpair e₂ (hatA A ξ) + Fz q (cv ξ) := by
  rw [cgoDatum, bornData_pair h, sum_wvec_mul]
  push_cast
  ring

/-- **Closed-form `d ≥ 3` CGO inversion of the linearized data:** on a transverse frame, four
energy-shell CGO pairs give `q̂(ξ)` and the transverse components `e₁·Â(ξ)`, `e₂·Â(ξ)`. -/
theorem cgo_closed_form_inversion {A : Fin d → Rd d → ℝ} {q : Rd d → ℂ} (h : Admissible A q)
    (k : ℝ) (ξ e₁ e₂ : Rd d) :
    Fz q (cv ξ) = (cgoDatum A q k ξ e₁ e₂ 1 1 + cgoDatum A q k ξ e₁ e₂ (-1) (-1)) / 2 ∧
    tpair e₁ (hatA A ξ) = (cgoDatum A q k ξ e₁ e₂ 1 1 - cgoDatum A q k ξ e₁ e₂ (-1) 1) /
      (4 * cgoAlpha k ξ) ∧
    tpair e₂ (hatA A ξ) = (cgoDatum A q k ξ e₁ e₂ 1 1 - cgoDatum A q k ξ e₁ e₂ 1 (-1)) /
      (4 * Complex.I * cgoBeta k ξ) := by
  have ha : (cgoAlpha k ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cgoAlpha_pos k ξ).ne'
  have hb : (cgoBeta k ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cgoBeta_pos k ξ).ne'
  simp only [cgoDatum_eq h]
  push_cast
  refine ⟨by ring, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- In `d ≥ 3`, any two vectors have a common unit normal. -/
theorem exists_unit_orth (hd : 3 ≤ d) (u v : Rd d) :
    ∃ e : Rd d, ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 ∧ ⟪v, e⟫ = 0 := by
  set K : Submodule ℝ (Rd d) := Submodule.span ℝ (Set.range ![u, v])
  have hK : Module.finrank ℝ K ≤ 2 := calc
    Module.finrank ℝ K = Set.finrank ℝ (Set.range ![u, v]) := rfl
    _ ≤ Fintype.card (Fin 2) := finrank_range_le_card _
    _ = 2 := by simp
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace_fin] at hsum
  have hne : Kᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    omega
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
  · rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal
      (show u ∈ K from Submodule.subset_span ⟨0, rfl⟩) hwK, mul_zero]
  · rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal
      (show v ∈ K from Submodule.subset_span ⟨1, rfl⟩) hwK, mul_zero]

theorem fourier_eq_Fz (f : Rd d → ℂ) (w : Rd d) :
    𝓕 f w = Fz f (cv (-(2 * Real.pi) • w)) := by
  rw [Real.fourier_eq']
  simp only [Fz, expo, cdotX, cv, smul_eq_mul]
  congr 1
  funext v
  congr 2
  rw [sum_ofReal_mul, real_inner_smul_left, real_inner_comm]
  push_cast
  ring

/-- **Injectivity of the transform on `C_c(ℝᵈ)`:** if `F f (ξ) = 0` for every real `ξ`, `f = 0`. -/
theorem eq_zero_of_Fz_eq_zero {f : Rd d → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (h : ∀ ξ : Rd d, Fz f (cv ξ) = 0) : f = 0 := by
  have hF : ∀ w, 𝓕 f w = 0 := fun w => by rw [fourier_eq_Fz]; exact h _
  have h1 : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  have h2 : MemLp f 2 volume := hf.memLp_of_hasCompactSupport hfc
  have hL : (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Rd d))) = 0 := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd h1 h2,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d))] with w hw h0
    rw [← hw, hF w, h0]
    rfl
  have hT : h2.toLp f = 0 :=
    (Lp.fourierTransformₗᵢ (Rd d) ℂ).injective (hL.trans (map_zero _).symm)
  have hae : f =ᵐ[volume] 0 := by
    filter_upwards [h2.coeFn_toLp, Lp.ext_iff.mp hT,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d))] with x h1' h2' h3'
    rw [← h1', h2', h3']
  exact (Continuous.ae_eq_iff_eq volume hf continuous_const).mp hae

theorem tpair_smul (r : ℝ) (e : Rd d) (X : Fin d → ℂ) : tpair (r • e) X = r * tpair e X := by
  simp only [tpair, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]

theorem tpair_sub (e e' : Rd d) (X : Fin d → ℂ) : tpair (e - e') X = tpair e X - tpair e' X := by
  simp only [tpair, PiLp.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]

theorem tpair_ev (l : Fin d) (X : Fin d → ℂ) : tpair (ev l) X = X l := by
  rw [tpair, Finset.sum_eq_single l]
  · simp [ev]
  · intro b _ hb
    simp [ev, hb]
  · simp

/-- Equal linearized data on the shell force equal `q̂(ξ)` and equal transverse `Â(ξ)`. -/
theorem fourier_eq_of_bornData_eq (hd : 3 ≤ d) (k : ℝ) {A A' : Fin d → Rd d → ℝ}
    {q q' : Rd d → ℂ} (h : Admissible A q) (h' : Admissible A' q')
    (hdata : ∀ ζ₁ ζ₂ : Fin d → ℂ, cdotC ζ₁ ζ₁ = ((k ^ 2 : ℝ) : ℂ) →
      cdotC ζ₂ ζ₂ = ((k ^ 2 : ℝ) : ℂ) → bornData A q ζ₁ ζ₂ = bornData A' q' ζ₁ ζ₂)
    (ξ : Rd d) :
    Fz q (cv ξ) = Fz q' (cv ξ) ∧
      ∀ e : Rd d, ⟪ξ, e⟫ = 0 → tpair e (hatA A ξ) = tpair e (hatA A' ξ) := by
  have hframe : ∀ e₁ : Rd d, ‖e₁‖ = 1 → ⟪ξ, e₁⟫ = 0 →
      Fz q (cv ξ) = Fz q' (cv ξ) ∧ tpair e₁ (hatA A ξ) = tpair e₁ (hatA A' ξ) := by
    intro e₁ hn hξ
    obtain ⟨e₂, hn₂, hξ₂, h12⟩ := exists_unit_orth hd ξ e₁
    have hF : TransverseFrame ξ e₁ e₂ := ⟨hn, hn₂, h12, hξ, hξ₂⟩
    have hD : ∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
        cgoDatum A q k ξ e₁ e₂ s₁ s₂ = cgoDatum A' q' k ξ e₁ e₂ s₁ s₂ := fun s₁ s₂ h₁ h₂ =>
      hdata _ _ (cgoDatum_on_shell hF k h₁ h₂).1 (cgoDatum_on_shell hF k h₁ h₂).2
    obtain ⟨hq1, hA1, -⟩ := cgo_closed_form_inversion h k ξ e₁ e₂
    obtain ⟨hq2, hA2, -⟩ := cgo_closed_form_inversion h' k ξ e₁ e₂
    refine ⟨?_, ?_⟩
    · rw [hq1, hq2, hD 1 1 (by norm_num) (by norm_num), hD (-1) (-1) (by norm_num) (by norm_num)]
    · rw [hA1, hA2, hD 1 1 (by norm_num) (by norm_num), hD (-1) 1 (by norm_num) (by norm_num)]
  obtain ⟨e₀, hn₀, hξ₀, -⟩ := exists_unit_orth hd ξ ξ
  refine ⟨(hframe e₀ hn₀ hξ₀).1, fun e he => ?_⟩
  by_cases h0 : e = 0
  · subst h0; simp [tpair]
  have hpos : 0 < ‖e‖ := norm_pos_iff.mpr h0
  have hunit := (hframe (‖e‖⁻¹ • e) (by rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hpos.ne']) (by rw [real_inner_smul_right, he, mul_zero])).2
  rw [tpair_smul, tpair_smul] at hunit
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')) hunit

theorem continuous_curl {A : Fin d → Rd d → ℝ} (hA : ∀ j, ContDiff ℝ 1 (A j)) (j l : Fin d) :
    Continuous (curl A j l) :=
  (continuous_pdR (hA l) j).sub (continuous_pdR (hA j) l)

theorem hasCompactSupport_curl {A : Fin d → Rd d → ℝ} (hA : ∀ j, HasCompactSupport (A j))
    (j l : Fin d) : HasCompactSupport (curl A j l) :=
  (hasCompactSupport_pdR (hA l) j).sub (hasCompactSupport_pdR (hA j) l)

/-- **The transform of the magnetic field:** `F(curl A)ⱼₗ(ξ) = -i (ξⱼ Âₗ(ξ) - ξₗ Âⱼ(ξ))`,
the transverse pairing of `Â(ξ)` with `ξⱼ eₗ - ξₗ eⱼ ⊥ ξ`. -/
theorem Fz_curl {A : Fin d → Rd d → ℝ} (hA : ∀ j, ContDiff ℝ 1 (A j))
    (hAc : ∀ j, HasCompactSupport (A j)) (j l : Fin d) (ξ : Rd d) :
    Fz (ofRe (curl A j l)) (cv ξ) =
      -Complex.I * tpair (ξ j • ev l - ξ l • ev j) (hatA A ξ) := by
  have e : ofRe (curl A j l) = fun x => ofRe (pdR j (A l)) x - ofRe (pdR l (A j)) x := by
    funext x; simp [ofRe, curl]
  rw [e, Fz_sub (continuous_ofRe (continuous_pdR (hA l) j))
    (hasCompactSupport_ofRe (hasCompactSupport_pdR (hAc l) j))
    (continuous_ofRe (continuous_pdR (hA j) l))
    (hasCompactSupport_ofRe (hasCompactSupport_pdR (hAc j) l)),
    Fz_pdR (hA l) (hAc l), Fz_pdR (hA j) (hAc j)]
  rw [tpair_sub, tpair_smul, tpair_smul, tpair_ev, tpair_ev]
  simp only [hatA, cv]
  ring

theorem inner_curlVec (ξ : Rd d) (j l : Fin d) : ⟪ξ, ξ j • ev l - ξ l • ev j⟫ = 0 := by
  simp only [inner_sub_right, real_inner_smul_right, ev, EuclideanSpace.inner_single_right]
  simp
  ring

/-- **Linearized `d ≥ 3` magnetic tomography (Born level):** if two admissible pairs `(A, q)`,
`(A', q')` have equal linearized CGO data on the energy shell `ζ·ζ = k²`, then `q = q'` and
`curl A = curl A'`. Together with `bornData_gaugeShift` this says the data determine exactly the
gauge-invariant pair `(curl A, q)`. -/
theorem magnetic_born_uniqueness (hd : 3 ≤ d) (k : ℝ) {A A' : Fin d → Rd d → ℝ}
    {q q' : Rd d → ℂ} (h : Admissible A q) (h' : Admissible A' q')
    (hdata : ∀ ζ₁ ζ₂ : Fin d → ℂ, cdotC ζ₁ ζ₁ = ((k ^ 2 : ℝ) : ℂ) →
      cdotC ζ₂ ζ₂ = ((k ^ 2 : ℝ) : ℂ) → bornData A q ζ₁ ζ₂ = bornData A' q' ζ₁ ζ₂) :
    q = q' ∧ curl A = curl A' := by
  have hF := fourier_eq_of_bornData_eq hd k h h' hdata
  constructor
  · have hz := eq_zero_of_Fz_eq_zero (f := fun x => q x - q' x)
      (h.continuous_q.sub h'.continuous_q) (h.compact_q.sub h'.compact_q) (fun ξ => by
        rw [Fz_sub h.continuous_q h.compact_q h'.continuous_q h'.compact_q, (hF ξ).1, sub_self])
    funext x
    exact sub_eq_zero.mp (congrFun hz x)
  · funext j l x
    have hz := eq_zero_of_Fz_eq_zero (f := fun x => ofRe (curl A j l) x - ofRe (curl A' j l) x)
      ((continuous_ofRe (continuous_curl h.contDiff_A j l)).sub
        (continuous_ofRe (continuous_curl h'.contDiff_A j l)))
      ((hasCompactSupport_ofRe (hasCompactSupport_curl h.compact_A j l)).sub
        (hasCompactSupport_ofRe (hasCompactSupport_curl h'.compact_A j l))) (fun ξ => by
        rw [Fz_sub (continuous_ofRe (continuous_curl h.contDiff_A j l))
          (hasCompactSupport_ofRe (hasCompactSupport_curl h.compact_A j l))
          (continuous_ofRe (continuous_curl h'.contDiff_A j l))
          (hasCompactSupport_ofRe (hasCompactSupport_curl h'.compact_A j l)),
          Fz_curl h.contDiff_A h.compact_A, Fz_curl h'.contDiff_A h'.compact_A,
          (hF ξ).2 _ (inner_curlVec ξ j l), sub_self])
    have := sub_eq_zero.mp (congrFun hz x)
    simpa [ofRe] using this

end Recovery

/-! ### Section 4: gauge witness (non-uniqueness of `A` itself) -/

section Witness

variable {d : ℕ}

/-- The bump `= 1` on `B̄(0,1)`, `= 0` off `B(0,2)`, used as the witness gauge. -/
def witnessBump (d : ℕ) : ContDiffBump (0 : Rd d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The witness gauge function `φ = witnessBump`. -/
def witnessPhi (d : ℕ) : Rd d → ℝ := witnessBump d

/-- The zero vector potential. -/
def zeroA : Fin d → Rd d → ℝ := fun _ _ => 0

theorem contDiff_witnessPhi : ContDiff ℝ 2 (witnessPhi d) :=
  (witnessBump d).contDiff

theorem hasCompactSupport_witnessPhi : HasCompactSupport (witnessPhi d) :=
  (witnessBump d).hasCompactSupport

theorem witnessPhi_eq_zero {x : Rd d} (hx : x ∉ Metric.closedBall (0 : Rd d) 2) :
    witnessPhi d x = 0 :=
  (witnessBump d).zero_of_le_dist (by
    simp only [Metric.mem_closedBall, not_le] at hx
    exact hx.le)

theorem admissible_zeroA {q : Rd d → ℂ} (hq : Continuous q) (hqc : HasCompactSupport q) :
    Admissible zeroA q :=
  ⟨fun _ => contDiff_const, fun _ => HasCompactSupport.zero, hq, hqc⟩

/-- The witness potential `∇φ` is not zero. -/
theorem gaugeShift_witness_ne (hd : 1 ≤ d) : gaugeShift zeroA (witnessPhi d) ≠ zeroA := by
  intro hzero
  have hpd : ∀ j x, pdR j (witnessPhi d) x = 0 := fun j x => by
    have := congrFun (congrFun hzero j) x
    simpa [gaugeShift, zeroA] using this
  have hfd : ∀ x, fderiv ℝ (witnessPhi d) x = 0 := by
    intro x
    apply ContinuousLinearMap.coe_injective
    refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun j => ?_
    simpa [EuclideanSpace.basisFun_apply, pdR, ev] using hpd j x
  have hdiff : Differentiable ℝ (witnessPhi d) :=
    contDiff_witnessPhi.differentiable (by norm_num)
  have h0 : witnessPhi d 0 = 1 :=
    (witnessBump d).one_of_mem_closedBall (by simp [witnessBump])
  set y : Rd d := (3 : ℝ) • ev ⟨0, hd⟩
  have hy : witnessPhi d y = 0 := witnessPhi_eq_zero (by
    simp only [Metric.mem_closedBall, dist_zero_right, y, norm_smul, ev,
      PiLp.norm_single]
    norm_num)
  have := is_const_of_fderiv_eq_zero hdiff hfd 0 y
  rw [h0, hy] at this
  exact one_ne_zero this

/-- **Gauge witness:** for `A = ∇φ ≠ 0` (`φ` a smooth bump), the pair `(A, q)` and `(0, q)` have
the same magnetic field (`curl A = 0`), the same linearized CGO data on every energy shell, and the
same exterior solution data off `B̄(0,2)`, at every energy. So only `(curl A, q)` is recoverable. -/
theorem magnetic_gauge_witness (hd : 3 ≤ d) (k : ℝ) {q : Rd d → ℂ} (hq : Continuous q)
    (hqc : HasCompactSupport q) (lam : ℂ) :
    gaugeShift zeroA (witnessPhi d) ≠ zeroA ∧
    curl (gaugeShift zeroA (witnessPhi d)) = curl zeroA ∧
    (∀ ζ₁ ζ₂ : Fin d → ℂ, cdotC ζ₁ ζ₁ = ((k ^ 2 : ℝ) : ℂ) → cdotC ζ₂ ζ₂ = ((k ^ 2 : ℝ) : ℂ) →
      bornData (gaugeShift zeroA (witnessPhi d)) q ζ₁ ζ₂ = bornData zeroA q ζ₁ ζ₂) ∧
    extData (gaugeShift zeroA (witnessPhi d)) q lam (Metric.closedBall (0 : Rd d) 2)ᶜ =
      extData zeroA q lam (Metric.closedBall (0 : Rd d) 2)ᶜ := by
  have hA : ∀ j, Differentiable ℝ ((zeroA : Fin d → Rd d → ℝ) j) := fun _ => differentiable_const _
  refine ⟨gaugeShift_witness_ne (by omega), curl_gaugeShift hA contDiff_witnessPhi,
    fun ζ₁ ζ₂ h₁ h₂ => bornData_gaugeShift (admissible_zeroA hq hqc) contDiff_witnessPhi
      hasCompactSupport_witnessPhi (h₁.trans h₂.symm),
    extData_gaugeShift q lam contDiff_witnessPhi hA fun x hx => witnessPhi_eq_zero hx⟩

end Witness

end MathlibExt.Analysis.Scattering.MagneticSchrodingerGaugeTomographyND
