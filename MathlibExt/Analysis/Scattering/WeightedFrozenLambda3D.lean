/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D
public import MathlibExt.Analysis.Scattering.ChirpVanDerCorput1D

/-!
# The frozen normal kernel with a launch-speed weight (nonlinear rigidity W3c-3a)

W3c-3 (`br-nl/w3/NOTE_W3C3.md`, planner RULINGS 30 and 32) needs the frozen symbol of the weighted
normal operator when the own-point weight depends on the launch direction `ω` AND on the launch
normal speed `λ` at the output point. In the frozen kernel `λ = u - κ r` (`u = Δ₀ / r`,
`r = |Δ_⊥|`), so the weighted kernel is `lamKernel h = h(ω, u - κ r) · frozenNormalKernel`.

* `inner_kernel_fourier_1d_lam`: per angle, the shift `u = 2 κ s + κ r` of
  `inner_kernel_fourier_1d` (at `lam = 0`; the unweighted integrand is `lam`-free after that
  shift, review repair A1) puts the weight on the `s`-factor only, as `h(2 κ s)`:
  the `(r, u)`-integral is `conj(Ψ_i^h) · Φ_j`, `Φ_j` the exact Gaussian factor of `rayVec`.
* `fourier_lamKernel`: the Fourier transform of `lamKernel h` is `lamSym`, the angular integral of
  `chiMoment · conj(Ψ_i^h) · Φ_j`, for a bounded continuous weight even in `(ω, λ)` jointly.

Credit: the route is that of `ScatteringTensorFrozenKernel3D.fourier_frozenNormalKernel` and
`WeightedFrozenSymbol3D.fourier_dirKernel`; method of Stefanov–Uhlmann–Vasy, Ann. of Math. 194
(2021). No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D

open Real MeasureTheory Set Filter FourierTransform
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.WeightedFrozenSymbol3D

/-- The weight `h(ω, λ)` read at `ω = Δ_⊥ / |Δ_⊥|` and the launch normal speed
`λ = Δ₀ / r - κ(ω) r` of the frozen parabola, and `0` on the axis `Δ_⊥ = 0`. -/
def lamFactor (a₁ a₂ b : ℝ) (h : ℝ → ℝ → ℝ → ℝ) (Δ : E3) : ℝ :=
  if Δ 1 ^ 2 + Δ 2 ^ 2 = 0 then 0
  else
    h (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
      (Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) -
        bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
          (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) * Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))

/-- **The launch-speed-weighted frozen kernel** `h(ω, u - κ r) · K_{ij}(Δ)`. -/
def lamKernel (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ) (i j : Fin 6) (Δ : E3) : ℝ :=
  lamFactor a₁ a₂ b h Δ * frozenNormalKernel F a₁ a₂ b S χ i j Δ

/-- The weighted `s`-factor `Ψ_i^h(θ) = ∫ h(2 κ s) p_i(s) e^{-z κ s² + i q s} ds`. -/
def lamRayFactor (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (hθ : ℝ → ℝ) (i : Fin 6) : ℂ :=
  ∫ s : ℝ, ((hθ (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * s) : ℝ) : ℂ) *
    (parabolicTensorVec a₁ a₂ b 0 θ s i *
      parabolicGaussKernel F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
        (e₁ * Real.cos θ + e₂ * Real.sin θ) 0 s)

/-- The exact (unweighted) `t`-factor `Φ_j(θ) = Gaussian factor · rayVec_j`. -/
def rayFactor (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (j : Fin 6) : ℂ :=
  parabolicGaussFactor F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
    (e₁ * Real.cos θ + e₂ * Real.sin θ) 0 * rayVec F a₁ a₂ b ξ e₁ e₂ θ j

/-- **The frozen symbol with a launch-speed weight**:
`∫₀^{2π} M_χ(κ(θ)) · conj(Ψ_i^h(θ)) · Φ_j(θ) dθ`. -/
def lamSym (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (ξ e₁ e₂ : ℝ) (h : ℝ → ℝ → ℝ → ℝ) (i j : Fin 6) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      (starRingEnd ℂ (lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ (h (Real.cos θ) (Real.sin θ)) i) *
        rayFactor F a₁ a₂ b ξ e₁ e₂ θ j)

/-- **W3c-3a step 2: the weighted per-angle identity.** With a bounded continuous weight `hθ` of
the launch normal speed `u - κ r`, the `(r, u)`-integral of the polar integrand is
`conj(Ψ_i^h) · Φ_j`: the weight lands on the `s`-factor only, as `hθ(2 κ s)`. -/
theorem inner_kernel_fourier_1d_lam {F a₁ a₂ b ξ e₁ e₂ θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {hθ : ℝ → ℝ} {M : ℝ} (hc : Continuous hθ) (hb : ∀ x, |hθ x| ≤ M) (i j : Fin 6) :
    ((1 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      ∫ r : ℝ, ∫ u : ℝ,
        ((hθ (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) *
          Real.exp (-F * (u ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) +
            bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r ^ 2 / 2)) *
          kernelTensorVec (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
            (Real.cos θ) (Real.sin θ) i *
          kernelTensorVec (u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
            (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((ξ * (r * u) + (e₁ * Real.cos θ + e₂ * Real.sin θ) * r : ℝ) : ℂ)) =
      starRingEnd ℂ (lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ hθ i) *
        rayFactor F a₁ a₂ b ξ e₁ e₂ θ j := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  set gs : ℝ → ℂ := fun s =>
    starRingEnd ℂ (((hθ (2 * κ * s) : ℝ) : ℂ) *
      (parabolicTensorVec a₁ a₂ b 0 θ s i * parabolicGaussKernel F κ ξ q 0 s))
  set gt : ℝ → ℂ := fun t =>
    parabolicTensorVec a₁ a₂ b 0 θ t j * parabolicGaussKernel F κ ξ q 0 t
  have hbase_i := integrable_parabolicTensorVec_mul_gauss (e₁ := e₁) (e₂ := e₂) (lam := 0)
    (ξ := ξ) hF hκ i
  have hw_i : Integrable (fun s : ℝ => ((hθ (2 * κ * s) : ℝ) : ℂ) *
      (parabolicTensorVec a₁ a₂ b 0 θ s i * parabolicGaussKernel F κ ξ q 0 s)) :=
    hbase_i.bdd_mul (c := M)
      ((Complex.continuous_ofReal.comp (hc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (.of_forall fun s => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb _)
  have hgs_int : Integrable gs := Complex.conjCLE.integrable_comp_iff.2 hw_i
  have hgt_int : Integrable gt :=
    integrable_parabolicTensorVec_mul_gauss (e₁ := e₁) (e₂ := e₂) (lam := 0) (ξ := ξ) hF hκ j
  -- Step 1 (review A1): the shift `u = 2 κ s + κ r` of `inner_kernel_fourier_1d` at `lam = 0`;
  -- the launch normal speed `u - κ r` becomes `2 κ s`, the `s`-end only.
  have hinner_eq : ∀ r : ℝ,
      ((1 / (2 * κ) : ℝ) : ℂ) * ∫ u : ℝ,
        ((hθ (u - κ * r) * Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
          kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
          kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ)) =
      ∫ s : ℝ, gs s * gt (s + r) := by
    intro r
    set H : ℝ → ℂ := fun u =>
      ((hθ (u - κ * r) * Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
        kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
        kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ))
    have hshift : ∫ s : ℝ, H (2 * κ * s + κ * r) =
        (|(2 * κ)⁻¹| : ℝ) • ∫ u : ℝ, H u := by
      have h2 := integral_add_right_eq_self (μ := (volume : Measure ℝ)) H (κ * r)
      have h3 := Measure.integral_comp_mul_left (fun y : ℝ => H (y + κ * r)) (2 * κ)
      rw [h3, h2]
    rw [abs_of_pos (inv_pos.2 (mul_pos two_pos hκ))] at hshift
    have hsmul : ((1 / (2 * κ) : ℝ) : ℂ) * ∫ u : ℝ, H u = ((2 * κ)⁻¹ : ℝ) • ∫ u : ℝ, H u := by
      rw [Complex.real_smul, one_div]
    rw [hsmul, ← hshift]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only [H, gs, gt]
    rw [map_mul, map_mul, parabolicTensorVec_eq_kernelTensorVec,
      parabolicTensorVec_eq_kernelTensorVec, Complex.conj_ofReal, Complex.conj_ofReal]
    simp only [zero_add]
    have e1 : 2 * κ * s + κ * r - κ * r = 2 * κ * s := by ring
    have e2 : 2 * κ * s + κ * r + κ * r = 2 * κ * (s + r) := by ring
    rw [e1, e2, show bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) = κ from rfl]
    have hexp_comb :
        ((Real.exp (-F * ((2 * κ * s + κ * r) ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ξ * (r * (2 * κ * s + κ * r)) + q * r : ℝ) : ℂ)) =
        starRingEnd ℂ (parabolicGaussKernel F κ ξ q 0 s) *
          parabolicGaussKernel F κ ξ q 0 (s + r) := by
      unfold parabolicGaussKernel
      rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.conj_re, zParam]
        field_simp [hκ.ne']
        ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.conj_im, zParam]
        ring
    have hpull :
        ((hθ (2 * κ * s) * Real.exp (-F * ((2 * κ * s + κ * r) ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
            kernelTensorVec (2 * κ * s) (Real.cos θ) (Real.sin θ) i *
            kernelTensorVec (2 * κ * (s + r)) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ξ * (r * (2 * κ * s + κ * r)) + q * r : ℝ) : ℂ)) =
        ((hθ (2 * κ * s) : ℝ) : ℂ) *
          ((kernelTensorVec (2 * κ * s) (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
          ((kernelTensorVec (2 * κ * (s + r)) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
          (((Real.exp (-F * ((2 * κ * s + κ * r) ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ((ξ * (r * (2 * κ * s + κ * r)) + q * r : ℝ) : ℂ))) := by
      push_cast; ring
    rw [hpull, hexp_comb]
    ring
  rw [← integral_const_mul]
  simp_rw [hinner_eq]
  -- Step 2: Fubini swap `∫ r, ∫ s, gs s * gt (s + r) = (∫ s, gs s) * (∫ t, gt t)`
  have hprod_int : Integrable (fun p : ℝ × ℝ => gs p.2 * gt (p.2 + p.1)) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.2 + p.1)) volume volume := by
      simpa only [Measure.volume_eq_prod] using
        measurePreserving_prod_add_swap (volume : Measure ℝ) (volume : Measure ℝ)
    have hbase : Integrable (fun q : ℝ × ℝ => gs q.1 * gt q.2) := hgs_int.mul_prod hgt_int
    exact hmp.integrable_comp_of_integrable hbase
  rw [integral_integral_swap hprod_int]
  have hshift_r : ∀ s : ℝ, ∫ r : ℝ, gs s * gt (s + r) = gs s * ∫ t : ℝ, gt t := by
    intro s
    rw [integral_const_mul, integral_add_left_eq_self gt s]
  simp_rw [hshift_r]
  rw [integral_mul_const]
  -- Step 3: the `t`-side is the exact Gaussian moment; the `s`-side is `conj Ψ_i^h`.
  have hs_eval : ∫ s : ℝ, gs s = starRingEnd ℂ (lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ hθ i) := by
    dsimp only [gs]
    rw [integral_conj]
    rfl
  have ht_eval : ∫ t : ℝ, gt t = rayFactor F a₁ a₂ b ξ e₁ e₂ θ j :=
    integral_parabolicTensorVec_mul_gauss (e₁ := e₁) (e₂ := e₂) hF hκ j
  rw [hs_eval, ht_eval]

end MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D
