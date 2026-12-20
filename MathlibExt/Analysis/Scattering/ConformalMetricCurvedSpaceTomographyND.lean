/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Conformal-Metric Curved-Space Tomography in `d` Dimensions

Track Q, rung Q5. A conformally flat metric `g = c(x)² g_eucl` on `ℝᵈ` with a positive `C²`
conformal factor `c` (the refractive index of the medium). This file proves, with all derivatives
taken as genuine Fréchet partial derivatives on `EuclideanSpace ℝ (Fin d)`:

1. **Laplace–Beltrami operator.** `lapBeltrami d c u` is the coordinate formula
   `|g|^{-1/2} ∂ᵢ(|g|^{1/2} gⁱʲ ∂ⱼ u)` with `|g|^{1/2} = cᵈ`, `gⁱʲ = c⁻² δⁱʲ`, and
   `lapBeltrami_eq_expanded` gives `Δ_g u = c⁻² (Δu + (d - 2) c⁻¹ ∇c · ∇u)`.
2. **Liouville identity and gauge.** `div (a² ∇(v / a)) = a Δv - v Δa`
   (`liouville_identity`); with the gauge factor `a = c^{(d-2)/2}`,
   `Δ_g (v / a) = c⁻² a⁻¹ (Δv - q v)` where `q = Δa / a` (`lapBeltrami_gauge`). This is the
   conformal covariance of the Laplacian; `q` is the Liouville (Yamabe) potential of `c`.
3. **Helmholtz to Schrödinger.** `Δ_g u + k² u = 0 ⟺ -Δv + V_k v = k² v` for `u = v / a`, with the
   energy-dependent potential `V_k = q + k² (1 - c²)` (`curvedHelmholtz_iff_schrodinger`).
   If `c = 1` outside the ball of radius `R` then `V_k = 0` there (`schrodingerPotential_eq_zero`).
4. **Conformal-factor recovery from the potential at two energies.** `V_{k₁} - V_{k₂}` is the
   multiplication function `(k₁² - k₂²)(1 - c²)`, so `c` is the explicit pointwise square root
   (`conformalFactor_recovery`), unique (`conformalFactor_unique_two_energies`) and Lipschitz-stable
   in the potential data (`conformalFactor_stability`).
5. **Zero-energy uniqueness (the Yamabe-type PDE).** If `d ≥ 3`, `c₁, c₂ > 0` are `C²`, equal to `1`
   outside a ball and have the same Liouville potential `q`, then `c₁ = c₂`
   (`conformalFactor_unique_zero_energy`). Proof: `w = a₂ / a₁` solves `div(a₁² ∇w) = 0`, `w - 1`
   has compact support, integration by parts gives `∫ a₁² |∇w|² = 0`.
6. **`d = 2` obstruction.** In two dimensions the gauge factor is `1` and `q ≡ 0` for every `c`
   (`liouvillePotential_two`), so zero-energy data carry no information on `c`.

## Scope (honest)

The scattering step data ↦ `V_k` (Born / CGO recovery of a Schrödinger potential) is not redone
here; items 4–5 start from the potential. Riemannian geometry is not built: `Δ_g` is the
coordinate formula above, and the identification of `q` with a multiple of the scalar curvature is
not proved. Stability of the zero-energy (PDE) recovery is not attacked.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND

open MeasureTheory Filter Topology

/-- Euclidean `d`-space. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Partial derivative `∂ᵢ f (x)` (Fréchet derivative applied to the `i`-th basis vector). -/
def pd (i : Fin d) (f : Rd d → ℝ) (x : Rd d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Euclidean Laplacian `Δ f = ∑ᵢ ∂ᵢ∂ᵢ f`. -/
def lap (f : Rd d → ℝ) (x : Rd d) : ℝ :=
  ∑ i, pd i (pd i f) x

/-- Euclidean gradient pairing `∇f · ∇g`. -/
def gradDot (f g : Rd d → ℝ) (x : Rd d) : ℝ :=
  ∑ i, pd i f x * pd i g x

/-- Laplace–Beltrami operator of `g = c² g_eucl` in coordinates,
`|g|^{-1/2} ∂ᵢ(|g|^{1/2} gⁱʲ ∂ⱼ u)` with `|g|^{1/2} = cᵈ` and `gⁱʲ = c⁻² δⁱʲ`. -/
def lapBeltrami (d : ℕ) (c u : Rd d → ℝ) (x : Rd d) : ℝ :=
  (c x ^ d)⁻¹ * ∑ i, pd i (fun y => c y ^ d * (c y ^ 2)⁻¹ * pd i u y) x

/-- Curved-space Helmholtz operator `Δ_g u + k² u`. -/
def curvedHelmholtz (d : ℕ) (c : Rd d → ℝ) (k : ℝ) (u : Rd d → ℝ) (x : Rd d) : ℝ :=
  lapBeltrami d c u x + k ^ 2 * u x

/-- Liouville gauge factor `a = c^{(d-2)/2}`. -/
def gaugeFactor (d : ℕ) (c : Rd d → ℝ) (x : Rd d) : ℝ :=
  c x ^ (((d : ℝ) - 2) / 2)

/-- Liouville (Yamabe) potential `q = Δa / a` of the conformal factor, `a = c^{(d-2)/2}`. -/
def liouvillePotential (d : ℕ) (c : Rd d → ℝ) (x : Rd d) : ℝ :=
  lap (gaugeFactor d c) x / gaugeFactor d c x

/-- Energy-dependent Schrödinger potential `V_k = q + k² (1 - c²)`. -/
def schrodingerPotential (d : ℕ) (c : Rd d → ℝ) (k : ℝ) (x : Rd d) : ℝ :=
  liouvillePotential d c x + k ^ 2 * (1 - c x ^ 2)

/-- Pointwise reconstruction of `c` from the potentials at two energies `k₁² ≠ k₂²`. -/
def recoverConformalFactor (V₁ V₂ : ℝ) (k₁ k₂ : ℝ) : ℝ :=
  Real.sqrt (1 - (V₁ - V₂) / (k₁ ^ 2 - k₂ ^ 2))

/-! ## Section 1. Calculus of partial derivatives -/

theorem pd_mul {f g : Rd d → ℝ} {x : Rd d} (i : Fin d) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = f x * pd i g x + g x * pd i f x := by
  unfold pd
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp [smul_eq_mul]

theorem pd_sub {f g : Rd d → ℝ} {x : Rd d} (i : Fin d) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  unfold pd
  rw [fderiv_fun_sub hf hg]
  simp

theorem pd_rpow {f : Rd d → ℝ} {x : Rd d} (i : Fin d) (p : ℝ) (hf : DifferentiableAt ℝ f x)
    (hx : f x ≠ 0) :
    pd i (fun y => f y ^ p) x = p * f x ^ (p - 1) * pd i f x := by
  unfold pd
  rw [(hf.hasFDerivAt.rpow_const (Or.inl hx)).fderiv]
  simp [smul_eq_mul]

theorem contDiff_pd {f : Rd d → ℝ} (i : Fin d) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (pd i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem differentiable_pd {f : Rd d → ℝ} (i : Fin d) (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (pd i f) :=
  (contDiff_pd i hf).differentiable one_ne_zero

theorem contDiff_gaugeFactor {c : Rd d → ℝ} (hc : ContDiff ℝ 2 c) (hpos : ∀ x, 0 < c x) :
    ContDiff ℝ 2 (gaugeFactor d c) :=
  hc.rpow_const_of_ne fun x => (hpos x).ne'

theorem gaugeFactor_pos {c : Rd d → ℝ} (hpos : ∀ x, 0 < c x) (x : Rd d) :
    0 < gaugeFactor d c x :=
  Real.rpow_pos_of_pos (hpos x) _

/-- `a² = cᵈ c⁻²`: the gauge factor squared is `|g|^{1/2} g^{ii}`. -/
theorem gaugeFactor_sq {t : ℝ} (ht : 0 < t) :
    (t ^ (((d : ℝ) - 2) / 2)) ^ 2 = t ^ d * (t ^ 2)⁻¹ := by
  rw [← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht.le]
  have : ((d : ℝ) - 2) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) - 2 := by push_cast; ring
  rw [this, Real.rpow_sub ht, Real.rpow_natCast, Real.rpow_two, div_eq_mul_inv]


theorem pd_eq_zero_of_eventuallyEq_const {f : Rd d → ℝ} {x : Rd d} {t : ℝ} (i : Fin d)
    (h : f =ᶠ[𝓝 x] fun _ => t) : pd i f x = 0 := by
  unfold pd
  rw [h.fderiv_eq]
  simp

/-! ## Section 2. Laplace–Beltrami operator, Liouville identity and gauge -/

/-- `a² ∂ᵢ(v / a) = a ∂ᵢv - v ∂ᵢa` for `a ≠ 0`. -/
theorem sq_mul_pd_div {a v : Rd d → ℝ} {y : Rd d} (i : Fin d) (ha : DifferentiableAt ℝ a y)
    (hv : DifferentiableAt ℝ v y) (hy : a y ≠ 0) :
    a y ^ 2 * pd i (fun z => v z / a z) y = a y * pd i v y - v y * pd i a y := by
  have hq : DifferentiableAt ℝ (fun z => v z / a z) y := by fun_prop (disch := exact hy)
  have hev : v =ᶠ[𝓝 y] fun z => a z * (v z / a z) := by
    filter_upwards [ha.continuousAt.eventually_ne hy] with z hz
    field_simp
  have h1 : pd i v y = pd i (fun z => a z * (v z / a z)) y := by
    unfold pd; rw [hev.fderiv_eq]
  rw [pd_mul i ha hq] at h1
  rw [h1]
  field_simp
  ring

/-- **Liouville identity**: `div (a² ∇(v / a)) = a Δv - v Δa` for `C²` functions, `a > 0`. -/
theorem liouville_identity {a v : Rd d → ℝ} (ha : ContDiff ℝ 2 a) (hpos : ∀ x, 0 < a x)
    (hv : ContDiff ℝ 2 v) (x : Rd d) :
    ∑ i, pd i (fun y => a y ^ 2 * pd i (fun z => v z / a z) y) x =
      a x * lap v x - v x * lap a x := by
  have ha1 : Differentiable ℝ a := ha.differentiable (by simp)
  have hv1 : Differentiable ℝ v := hv.differentiable (by simp)
  have hfun : ∀ i : Fin d, (fun y => a y ^ 2 * pd i (fun z => v z / a z) y) =
      fun y => a y * pd i v y - v y * pd i a y := fun i => by
    funext y; exact sq_mul_pd_div i (ha1 y) (hv1 y) (hpos y).ne'
  simp_rw [hfun]
  unfold lap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sub (f := fun y => a y * pd i v y) (g := fun y => v y * pd i a y) i
      ((ha1 x).fun_mul (differentiable_pd i hv x)) ((hv1 x).fun_mul (differentiable_pd i ha x)),
    pd_mul i (ha1 x) (differentiable_pd i hv x), pd_mul i (hv1 x) (differentiable_pd i ha x)]
  ring

/-- **Laplace–Beltrami operator, expanded**: `Δ_g u = c⁻² (Δu + (d - 2) c⁻¹ ∇c · ∇u)`. -/
theorem lapBeltrami_eq_expanded {c u : Rd d → ℝ} (hc : ContDiff ℝ 2 c) (hpos : ∀ x, 0 < c x)
    (hu : ContDiff ℝ 2 u) (x : Rd d) :
    lapBeltrami d c u x =
      (c x ^ 2)⁻¹ * (lap u x + ((d : ℝ) - 2) * (c x)⁻¹ * gradDot c u x) := by
  have hc1 : Differentiable ℝ c := hc.differentiable (by simp)
  have hfun : ∀ i : Fin d, (fun y => c y ^ d * (c y ^ 2)⁻¹ * pd i u y) =
      fun y => c y ^ ((d : ℝ) - 2) * pd i u y := fun i => by
    funext y
    rw [Real.rpow_sub (hpos y), Real.rpow_natCast, Real.rpow_two, div_eq_mul_inv]
  unfold lapBeltrami
  simp_rw [hfun]
  have hB : ∀ i : Fin d, pd i (fun y => c y ^ ((d : ℝ) - 2) * pd i u y) x =
      c x ^ ((d : ℝ) - 2) * pd i (pd i u) x +
        pd i u x * (((d : ℝ) - 2) * c x ^ ((d : ℝ) - 2 - 1) * pd i c x) := fun i => by
    rw [pd_mul i ((hc1 x).rpow_const (Or.inl (hpos x).ne')) (differentiable_pd i hu x),
      pd_rpow i _ (hc1 x) (hpos x).ne']
  simp_rw [hB]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ i, pd i u x * (((d : ℝ) - 2) * c x ^ ((d : ℝ) - 2 - 1) * pd i c x) =
      ((d : ℝ) - 2) * c x ^ ((d : ℝ) - 2 - 1) * gradDot c u x := by
    unfold gradDot; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, Real.rpow_sub_one (hpos x).ne', Real.rpow_sub (hpos x), Real.rpow_natCast,
    Real.rpow_two]
  unfold lap
  have := (hpos x).ne'
  field_simp

/-- **Conformal covariance (Liouville gauge)**: with `a = c^{(d-2)/2}` and `q = Δa / a`,
`Δ_g (v / a) = c⁻² a⁻¹ (Δv - q v)`. -/
theorem lapBeltrami_gauge {c v : Rd d → ℝ} (hc : ContDiff ℝ 2 c) (hpos : ∀ x, 0 < c x)
    (hv : ContDiff ℝ 2 v) (x : Rd d) :
    lapBeltrami d c (fun y => v y / gaugeFactor d c y) x =
      (c x ^ 2)⁻¹ * (gaugeFactor d c x)⁻¹ * (lap v x - liouvillePotential d c x * v x) := by
  have hfun : ∀ i : Fin d,
      (fun y => c y ^ d * (c y ^ 2)⁻¹ * pd i (fun z => v z / gaugeFactor d c z) y) =
      fun y => gaugeFactor d c y ^ 2 * pd i (fun z => v z / gaugeFactor d c z) y := fun i => by
    funext y; unfold gaugeFactor; rw [gaugeFactor_sq (hpos y)]
  unfold lapBeltrami
  simp_rw [hfun]
  rw [liouville_identity (contDiff_gaugeFactor hc hpos) (gaugeFactor_pos hpos) hv]
  have hsq := gaugeFactor_sq (d := d) (hpos x)
  have ha := (gaugeFactor_pos (d := d) hpos x).ne'
  have hcx := (hpos x).ne'
  unfold liouvillePotential
  rw [show (c x ^ d)⁻¹ = (c x ^ 2)⁻¹ * ((gaugeFactor d c x) ^ 2)⁻¹ by
    unfold gaugeFactor; rw [hsq]; field_simp]
  field_simp

/-! ## Section 3. Curved Helmholtz ⟺ Schrödinger -/

/-- **Helmholtz on `(ℝᵈ, c² g_eucl)` is a Schrödinger equation**: for `u = v / a`,
`Δ_g u + k² u = 0 ⟺ -Δv + V_k v = k² v`, `V_k = q + k² (1 - c²)`. -/
theorem curvedHelmholtz_iff_schrodinger {c v : Rd d → ℝ} (hc : ContDiff ℝ 2 c)
    (hpos : ∀ x, 0 < c x) (hv : ContDiff ℝ 2 v) (k : ℝ) (x : Rd d) :
    curvedHelmholtz d c k (fun y => v y / gaugeFactor d c y) x = 0 ↔
      -lap v x + schrodingerPotential d c k x * v x = k ^ 2 * v x := by
  have ha := (gaugeFactor_pos (d := d) hpos x).ne'
  have hcx := (hpos x).ne'
  have key : curvedHelmholtz d c k (fun y => v y / gaugeFactor d c y) x =
      (c x ^ 2)⁻¹ * (gaugeFactor d c x)⁻¹ *
        (lap v x - schrodingerPotential d c k x * v x + k ^ 2 * v x) := by
    unfold curvedHelmholtz schrodingerPotential
    rw [lapBeltrami_gauge hc hpos hv]
    field_simp
    ring
  rw [key]
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_left (by positivity)
    linarith
  · intro h
    rw [show lap v x - schrodingerPotential d c k x * v x + k ^ 2 * v x = 0 by linarith]
    simp

/-- The same equivalence for an arbitrary `C²` field `u`, with `v = a u`. -/
theorem curvedHelmholtz_iff_schrodinger_mul {c u : Rd d → ℝ} (hc : ContDiff ℝ 2 c)
    (hpos : ∀ x, 0 < c x) (hu : ContDiff ℝ 2 u) (k : ℝ) (x : Rd d) :
    curvedHelmholtz d c k u x = 0 ↔
      -lap (fun y => gaugeFactor d c y * u y) x +
        schrodingerPotential d c k x * (gaugeFactor d c x * u x) =
        k ^ 2 * (gaugeFactor d c x * u x) := by
  have hu' : u = fun y => gaugeFactor d c y * u y / gaugeFactor d c y := by
    funext y; field_simp [(gaugeFactor_pos (d := d) hpos y).ne']
  conv_lhs => rw [hu']
  exact curvedHelmholtz_iff_schrodinger hc hpos ((contDiff_gaugeFactor hc hpos).mul hu) k x

/-- If `c = 1` outside the ball of radius `R`, the potential `V_k` vanishes there. -/
theorem schrodingerPotential_eq_zero {c : Rd d → ℝ} {R : ℝ} (hc1 : ∀ y, R < ‖y‖ → c y = 1)
    (k : ℝ) {x : Rd d} (hx : R < ‖x‖) : schrodingerPotential d c k x = 0 := by
  have hU : IsOpen {y : Rd d | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : ∀ y : Rd d, R < ‖y‖ → gaugeFactor d c =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    intro y hy
    filter_upwards [hU.mem_nhds hy] with z hz
    simp [gaugeFactor, hc1 z hz]
  have hpd : ∀ i : Fin d, pd i (gaugeFactor d c) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    intro i
    filter_upwards [hU.mem_nhds hx] with z hz
    exact pd_eq_zero_of_eventuallyEq_const i (hev z hz)
  have hlap : lap (gaugeFactor d c) x = 0 := by
    unfold lap
    exact Finset.sum_eq_zero fun i _ => pd_eq_zero_of_eventuallyEq_const i (hpd i)
  simp [schrodingerPotential, liouvillePotential, hlap, hc1 x hx]

/-- In dimension `2` the gauge is trivial and the Liouville potential vanishes for every `c`:
zero-energy data carry no information on the conformal factor. -/
theorem liouvillePotential_two (c : Rd 2 → ℝ) (x : Rd 2) : liouvillePotential 2 c x = 0 := by
  have h : gaugeFactor 2 c = fun _ => (1 : ℝ) := by
    funext y; simp [gaugeFactor]
  have h0 : ∀ (t : ℝ) (i : Fin 2), pd i (fun _ : Rd 2 => t) = fun _ => 0 := by
    intro t i; funext z; simp [pd]
  simp [liouvillePotential, h, lap, h0]

/-! ## Section 4. Conformal factor from the potential at two energies -/

/-- The energy dependence of `V_k` is the multiplication function `1 - c²`. -/
theorem schrodingerPotential_sub (c : Rd d → ℝ) (k₁ k₂ : ℝ) (x : Rd d) :
    schrodingerPotential d c k₁ x - schrodingerPotential d c k₂ x =
      (k₁ ^ 2 - k₂ ^ 2) * (1 - c x ^ 2) := by
  unfold schrodingerPotential; ring

/-- **Exact pointwise recovery** of the conformal factor from `V_{k₁}` and `V_{k₂}`. -/
theorem conformalFactor_recovery {c : Rd d → ℝ} (hpos : ∀ x, 0 < c x) {k₁ k₂ : ℝ}
    (hk : k₁ ^ 2 ≠ k₂ ^ 2) (x : Rd d) :
    recoverConformalFactor (schrodingerPotential d c k₁ x) (schrodingerPotential d c k₂ x)
      k₁ k₂ = c x := by
  unfold recoverConformalFactor
  rw [schrodingerPotential_sub, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hk), sub_sub_cancel,
    Real.sqrt_sq (hpos x).le]

/-- **Uniqueness from two energies**: equal potentials at `k₁² ≠ k₂²` force equal `c`. -/
theorem conformalFactor_unique_two_energies {c₁ c₂ : Rd d → ℝ} (hpos₁ : ∀ x, 0 < c₁ x)
    (hpos₂ : ∀ x, 0 < c₂ x) {k₁ k₂ : ℝ} (hk : k₁ ^ 2 ≠ k₂ ^ 2)
    (h₁ : ∀ x, schrodingerPotential d c₁ k₁ x = schrodingerPotential d c₂ k₁ x)
    (h₂ : ∀ x, schrodingerPotential d c₁ k₂ x = schrodingerPotential d c₂ k₂ x) :
    c₁ = c₂ := by
  funext x
  rw [← conformalFactor_recovery hpos₁ hk x, ← conformalFactor_recovery hpos₂ hk x, h₁, h₂]

/-- **Lipschitz stability** of the conformal factor in the two-energy potential data. -/
theorem conformalFactor_stability {c₁ c₂ : Rd d → ℝ} (hpos₁ : ∀ x, 0 < c₁ x)
    (hpos₂ : ∀ x, 0 < c₂ x) {k₁ k₂ : ℝ} (hk : k₁ ^ 2 ≠ k₂ ^ 2) (x : Rd d) :
    |c₁ x - c₂ x| ≤
      (|schrodingerPotential d c₁ k₁ x - schrodingerPotential d c₂ k₁ x| +
        |schrodingerPotential d c₁ k₂ x - schrodingerPotential d c₂ k₂ x|) /
        (|k₁ ^ 2 - k₂ ^ 2| * (c₁ x + c₂ x)) := by
  have hs : 0 < c₁ x + c₂ x := add_pos (hpos₁ x) (hpos₂ x)
  have hK : 0 < |k₁ ^ 2 - k₂ ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hk)
  have key : (k₁ ^ 2 - k₂ ^ 2) * ((c₂ x - c₁ x) * (c₁ x + c₂ x)) =
      (schrodingerPotential d c₁ k₁ x - schrodingerPotential d c₂ k₁ x) -
        (schrodingerPotential d c₁ k₂ x - schrodingerPotential d c₂ k₂ x) := by
    have e₁ := schrodingerPotential_sub c₁ k₁ k₂ x
    have e₂ := schrodingerPotential_sub c₂ k₁ k₂ x
    linear_combination e₂ - e₁
  rw [le_div_iff₀ (mul_pos hK hs)]
  calc |c₁ x - c₂ x| * (|k₁ ^ 2 - k₂ ^ 2| * (c₁ x + c₂ x))
      = |(k₁ ^ 2 - k₂ ^ 2) * ((c₂ x - c₁ x) * (c₁ x + c₂ x))| := by
        rw [abs_mul, abs_mul, abs_sub_comm (c₂ x), abs_of_pos hs]; ring
    _ ≤ _ := by rw [key]; exact abs_sub _ _

/-- `|√s - √t| √t ≤ |s - t|` for `t > 0` and every real `s`. -/
theorem abs_sqrt_sub_mul_sqrt_le (s : ℝ) {t : ℝ} (ht : 0 < t) :
    |Real.sqrt s - Real.sqrt t| * Real.sqrt t ≤ |s - t| := by
  have hst := Real.sqrt_pos.mpr ht
  rcases le_or_gt 0 s with hs | hs
  · have hsum : Real.sqrt t ≤ Real.sqrt s + Real.sqrt t := by
      linarith [Real.sqrt_nonneg s]
    calc |Real.sqrt s - Real.sqrt t| * Real.sqrt t
        ≤ |Real.sqrt s - Real.sqrt t| * (Real.sqrt s + Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |s - t| := by
          rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg t)), ← abs_mul,
            show (Real.sqrt s - Real.sqrt t) * (Real.sqrt s + Real.sqrt t) =
              Real.sqrt s ^ 2 - Real.sqrt t ^ 2 by ring,
            Real.sq_sqrt hs, Real.sq_sqrt ht.le]
  · rw [Real.sqrt_eq_zero_of_nonpos hs.le, zero_sub, abs_neg, abs_of_pos hst,
      ← Real.sqrt_mul_self ht.le, Real.sqrt_mul_self ht.le, Real.mul_self_sqrt ht.le,
      abs_of_neg (by linarith)]
    linarith

/-- **Noisy two-energy reconstruction**: data `W₁, W₂` within `δ` of `V_{k₁}(x), V_{k₂}(x)` give
`|recover(W₁, W₂) - c(x)| ≤ 2δ / (|k₁² - k₂²| c(x))`. -/
theorem conformalFactor_noisy {c : Rd d → ℝ} (hpos : ∀ x, 0 < c x) {k₁ k₂ : ℝ}
    (hk : k₁ ^ 2 ≠ k₂ ^ 2) {x : Rd d} {W₁ W₂ δ : ℝ}
    (hW₁ : |W₁ - schrodingerPotential d c k₁ x| ≤ δ)
    (hW₂ : |W₂ - schrodingerPotential d c k₂ x| ≤ δ) :
    |recoverConformalFactor W₁ W₂ k₁ k₂ - c x| ≤ 2 * δ / (|k₁ ^ 2 - k₂ ^ 2| * c x) := by
  have hc := hpos x
  have hK : 0 < |k₁ ^ 2 - k₂ ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hk)
  have hK0 : k₁ ^ 2 - k₂ ^ 2 ≠ 0 := sub_ne_zero.mpr hk
  have hsq : Real.sqrt (c x ^ 2) = c x := Real.sqrt_sq hc.le
  have hmain := abs_sqrt_sub_mul_sqrt_le (1 - (W₁ - W₂) / (k₁ ^ 2 - k₂ ^ 2)) (pow_pos hc 2)
  rw [hsq] at hmain
  have hdiff : 1 - (W₁ - W₂) / (k₁ ^ 2 - k₂ ^ 2) - c x ^ 2 =
      -((W₁ - schrodingerPotential d c k₁ x) - (W₂ - schrodingerPotential d c k₂ x)) /
        (k₁ ^ 2 - k₂ ^ 2) := by
    have h1c : 1 - c x ^ 2 =
        (schrodingerPotential d c k₁ x - schrodingerPotential d c k₂ x) / (k₁ ^ 2 - k₂ ^ 2) := by
      rw [schrodingerPotential_sub, mul_div_cancel_left₀ _ hK0]
    calc 1 - (W₁ - W₂) / (k₁ ^ 2 - k₂ ^ 2) - c x ^ 2
        = (1 - c x ^ 2) - (W₁ - W₂) / (k₁ ^ 2 - k₂ ^ 2) := by ring
      _ = _ := by rw [h1c]; ring
  rw [hdiff, abs_div, abs_neg] at hmain
  have hnum : |(W₁ - schrodingerPotential d c k₁ x) - (W₂ - schrodingerPotential d c k₂ x)| ≤
      2 * δ := by
    calc _ ≤ |W₁ - schrodingerPotential d c k₁ x| + |W₂ - schrodingerPotential d c k₂ x| :=
          abs_sub _ _
      _ ≤ 2 * δ := by linarith
  unfold recoverConformalFactor
  rw [le_div_iff₀ (mul_pos hK hc)]
  calc |Real.sqrt (1 - (W₁ - W₂) / (k₁ ^ 2 - k₂ ^ 2)) - c x| * (|k₁ ^ 2 - k₂ ^ 2| * c x)
      = (|Real.sqrt (1 - (W₁ - W₂) / (k₁ ^ 2 - k₂ ^ 2)) - c x| * c x) *
          |k₁ ^ 2 - k₂ ^ 2| := by ring
    _ ≤ (|(W₁ - schrodingerPotential d c k₁ x) - (W₂ - schrodingerPotential d c k₂ x)| /
          |k₁ ^ 2 - k₂ ^ 2|) * |k₁ ^ 2 - k₂ ^ 2| :=
        mul_le_mul_of_nonneg_right hmain hK.le
    _ ≤ 2 * δ := by rw [div_mul_cancel₀ _ hK.ne']; exact hnum

/-! ## Section 5. Zero-energy uniqueness (the Yamabe-type PDE) -/

theorem continuous_pd {f : Rd d → ℝ} (i : Fin d) (hf : ContDiff ℝ 1 f) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- A function all of whose partial derivatives vanish everywhere is constant. -/
theorem eq_of_pd_eq_zero {f : Rd d → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ i y, pd i f y = 0) (x y : Rd d) : f x = f y := by
  refine is_const_of_fderiv_eq_zero hf (fun z => ?_) x y
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => ?_
  simpa [pd] using h i z

/-- **Energy identity**: if `div (A ∇w) = 0` with `A, w` of class `C²`, `w - 1` compactly supported,
then `∫ ∑ᵢ A (∂ᵢw)² = 0`. -/
theorem integral_energy_eq_zero {A w : Rd d → ℝ} (hA : ContDiff ℝ 2 A) (hw : ContDiff ℝ 2 w)
    (hsupp : HasCompactSupport fun y => w y - 1)
    (hdiv : ∀ x, ∑ i, pd i (fun y => A y * pd i w y) x = 0) :
    ∫ y, ∑ i, A y * pd i w y ^ 2 = 0 := by
  set φ : Rd d → ℝ := fun y => w y - 1 with hφ
  have hw1 : Differentiable ℝ w := hw.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hw1.sub_const 1
  have hφc : Continuous φ := hφd.continuous
  have hpdφ : ∀ i y, pd i φ y = pd i w y := fun i y => by
    unfold pd; rw [hφ, fderiv_sub_const]
  have hF : ∀ i : Fin d, ContDiff ℝ 1 fun y => A y * pd i w y := fun i =>
    (hA.of_le (by norm_num)).mul (contDiff_pd i hw)
  have hFc : ∀ i : Fin d, Continuous fun y => A y * pd i w y := fun i => (hF i).continuous
  have hFd : ∀ i : Fin d, Differentiable ℝ fun y => A y * pd i w y := fun i =>
    (hF i).differentiable one_ne_zero
  have hsuppd : ∀ i : Fin d, HasCompactSupport (pd i φ) := fun i =>
    hsupp.fderiv_apply (𝕜 := ℝ) _
  have ibp : ∀ i : Fin d,
      ∫ y, φ y * pd i (fun z => A z * pd i w z) y = -∫ y, pd i φ y * (A y * pd i w y) := by
    intro i
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun y _ => hφd y) (fun y _ => hFd i y)
    · exact ((continuous_pd i ((hw.sub contDiff_const).of_le (by norm_num))).mul
        (hFc i)).integrable_of_hasCompactSupport (hsuppd i).mul_right
    · exact (hφc.mul (continuous_pd i (hF i))).integrable_of_hasCompactSupport hsupp.mul_right
    · exact (hφc.mul (hFc i)).integrable_of_hasCompactSupport hsupp.mul_right
  have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable fun y => φ y * pd i (fun z => A z * pd i w z) y := fun i _ =>
    (hφc.mul (continuous_pd i (hF i))).integrable_of_hasCompactSupport hsupp.mul_right
  have hint2 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable fun y => pd i φ y * (A y * pd i w y) := fun i _ =>
    ((continuous_pd i ((hw.sub contDiff_const).of_le (by norm_num))).mul
      (hFc i)).integrable_of_hasCompactSupport (hsuppd i).mul_right
  have hsum0 : ∑ i, ∫ y, φ y * pd i (fun z => A z * pd i w z) y = 0 := by
    rw [← integral_finsetSum _ hint1]
    simp_rw [← Finset.mul_sum, hdiv, mul_zero, integral_zero]
  have hsum : ∫ y, ∑ i, pd i φ y * (A y * pd i w y) = 0 := by
    rw [integral_finsetSum _ hint2]
    calc ∑ i, ∫ y, pd i φ y * (A y * pd i w y)
        = ∑ i, -∫ y, φ y * pd i (fun z => A z * pd i w z) y :=
          Finset.sum_congr rfl fun i _ => by rw [ibp i, neg_neg]
      _ = 0 := by rw [Finset.sum_neg_distrib, hsum0, neg_zero]
  rw [← hsum]
  congr 1
  funext y
  exact Finset.sum_congr rfl fun i _ => by rw [hpdφ]; ring

/-- **Zero-energy uniqueness of the conformal factor** (`d ≥ 3`): two positive `C²` conformal
factors equal to `1` outside a ball with the same Liouville potential `q = Δa / a` coincide. -/
theorem conformalFactor_unique_zero_energy (hd : 3 ≤ d) {c₁ c₂ : Rd d → ℝ}
    (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂) (hpos₁ : ∀ x, 0 < c₁ x)
    (hpos₂ : ∀ x, 0 < c₂ x) {R : ℝ} (h₁ : ∀ y, R < ‖y‖ → c₁ y = 1)
    (h₂ : ∀ y, R < ‖y‖ → c₂ y = 1)
    (hq : ∀ x, liouvillePotential d c₁ x = liouvillePotential d c₂ x) : c₁ = c₂ := by
  have ha := contDiff_gaugeFactor hc₁ hpos₁
  have hb := contDiff_gaugeFactor hc₂ hpos₂
  have hapos := gaugeFactor_pos (d := d) hpos₁
  have hbpos := gaugeFactor_pos (d := d) hpos₂
  set a := gaugeFactor d c₁ with ha_def
  set b := gaugeFactor d c₂ with hb_def
  set w : Rd d → ℝ := fun y => b y / a y with hw_def
  have hw : ContDiff ℝ 2 w := hb.div ha fun y => (hapos y).ne'
  have hA : ContDiff ℝ 2 fun y => a y ^ 2 := ha.pow 2
  have hU : IsOpen {y : Rd d | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hone : ∀ y, R < ‖y‖ → w y = 1 := by
    intro y hy
    simp [w, a, b, gaugeFactor, h₁ y hy, h₂ y hy]
  have hfar : ∀ y : Rd d, y ∉ Metric.closedBall 0 R → R < ‖y‖ := fun y hy => by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
  have hsupp : HasCompactSupport fun y => w y - 1 :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun y hy => by
      rw [hone y (hfar y hy), sub_self]
  have hdiv : ∀ x, ∑ i, pd i (fun y => a y ^ 2 * pd i w y) x = 0 := by
    intro x
    rw [liouville_identity ha hapos hb x]
    have h := hq x
    unfold liouvillePotential at h
    rw [div_eq_div_iff (hapos x).ne' (hbpos x).ne'] at h
    linarith
  have hE := integral_energy_eq_zero (A := fun y => a y ^ 2) hA hw hsupp hdiv
  set G : Rd d → ℝ := fun y => ∑ i, a y ^ 2 * pd i w y ^ 2 with hG_def
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hGc : Continuous G :=
    continuous_finsetSum _ fun i _ => hA.continuous.mul ((continuous_pd i hw1).pow 2)
  have hpdfar : ∀ i y, R < ‖y‖ → pd i w y = 0 := fun i y hy =>
    pd_eq_zero_of_eventuallyEq_const i (by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hone z hz)
  have hGs : HasCompactSupport G :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun y hy => by
      simp [G, hpdfar _ y (hfar y hy)]
  have hGnn : 0 ≤ G := fun y => Finset.sum_nonneg fun i _ => by positivity
  have hG0 : G = 0 :=
    (hGc.ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg hGnn (hGc.integrable_of_hasCompactSupport hGs)).mp hE)
  have hpdw : ∀ i y, pd i w y = 0 := by
    intro i y
    have hy : G y = 0 := congrFun hG0 y
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp hy i
      (Finset.mem_univ i)
    have ha2 : a y ^ 2 ≠ 0 := pow_ne_zero 2 (hapos y).ne'
    exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp hterm).resolve_left ha2)
  have hconst := eq_of_pd_eq_zero (hw.differentiable (by simp)) hpdw
  set y₀ : Rd d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (|R| + 1)
  have hy₀ : R < ‖y₀‖ := by
    have : ‖y₀‖ = |R| + 1 := by
      simp [y₀, abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)]
    rw [this]; linarith [le_abs_self R]
  have hp : ((d : ℝ) - 2) / 2 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    intro h; linarith [show ((d : ℝ) - 2) / 2 = 0 from h]
  funext x
  have hwx : w x = 1 := (hconst x y₀).trans (hone y₀ hy₀)
  have hab : b x = a x := by
    simpa [w, div_eq_one_iff_eq (hapos x).ne'] using hwx
  have := congrArg (fun t => t ^ (((d : ℝ) - 2) / 2)⁻¹) hab
  simp only [a, b, gaugeFactor] at this
  rw [Real.rpow_rpow_inv (hpos₁ x).le hp, Real.rpow_rpow_inv (hpos₂ x).le hp] at this
  exact this.symm

/-! ## Section 6. Capstone -/

/-- **Conformal-metric curved-space tomography** (`d ≥ 3`, `g = c² g_eucl`, `c = 1` outside the
ball of radius `R`): (i) the Liouville gauge `u = v / c^{(d-2)/2}` turns `Δ_g u + k² u = 0` into
`-Δv + V_k v = k² v`; (ii) `V_k` vanishes outside the ball; (iii) `c` is the explicit pointwise
function of `(V_{k₁}, V_{k₂})`; (iv) the zero-energy potential `q` alone determines `c`. -/
theorem conformalMetricCurvedSpaceTomography (hd : 3 ≤ d) {c : Rd d → ℝ} (hc : ContDiff ℝ 2 c)
    (hpos : ∀ x, 0 < c x) {R : ℝ} (hc1 : ∀ y, R < ‖y‖ → c y = 1) {k₁ k₂ : ℝ}
    (hk : k₁ ^ 2 ≠ k₂ ^ 2) :
    (∀ (k : ℝ) (v : Rd d → ℝ), ContDiff ℝ 2 v → ∀ x,
        curvedHelmholtz d c k (fun y => v y / gaugeFactor d c y) x = 0 ↔
          -lap v x + schrodingerPotential d c k x * v x = k ^ 2 * v x) ∧
      (∀ (k : ℝ) (x : Rd d), R < ‖x‖ → schrodingerPotential d c k x = 0) ∧
      (∀ x, recoverConformalFactor (schrodingerPotential d c k₁ x)
          (schrodingerPotential d c k₂ x) k₁ k₂ = c x) ∧
      (∀ c' : Rd d → ℝ, ContDiff ℝ 2 c' → (∀ x, 0 < c' x) → (∀ y, R < ‖y‖ → c' y = 1) →
          (∀ x, liouvillePotential d c' x = liouvillePotential d c x) → c' = c) :=
  ⟨fun k _ hv x => curvedHelmholtz_iff_schrodinger hc hpos hv k x,
    fun k _ hx => schrodingerPotential_eq_zero hc1 k hx,
    conformalFactor_recovery hpos hk,
    fun _ hc' hpos' hc1' hq =>
      conformalFactor_unique_zero_energy hd hc' hc hpos' hpos hc1' hc1 hq⟩

end MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND
