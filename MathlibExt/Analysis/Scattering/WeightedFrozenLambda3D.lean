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
open MathlibExt.Analysis.Scattering.ChirpVanDerCorput1D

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
      ((Complex.continuous_ofReal.comp
        (hc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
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

theorem measurable_lamFactor {a₁ a₂ b : ℝ} {h : ℝ → ℝ → ℝ → ℝ}
    (hhc : Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) :
    Measurable (lamFactor a₁ a₂ b h) := by
  unfold lamFactor
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const ?_
  have hm : Measurable fun Δ : E3 =>
      (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2), Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2),
        Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) -
          bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
            (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) * Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) := by
    unfold bendForm; fun_prop
  exact hhc.measurable.comp hm

theorem abs_lamFactor_le {a₁ a₂ b : ℝ} {h : ℝ → ℝ → ℝ → ℝ} {Mh : ℝ} (hMh : 0 ≤ Mh)
    (hhb : ∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ Mh) (Δ : E3) : |lamFactor a₁ a₂ b h Δ| ≤ Mh := by
  unfold lamFactor
  split_ifs
  · simpa using hMh
  · exact hhb _ _ _

theorem integrable_lamKernel {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) {h : ℝ → ℝ → ℝ → ℝ} {Mh : ℝ}
    (hhc : Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) (hMh : 0 ≤ Mh)
    (hhb : ∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ Mh) (i j : Fin 6) :
    Integrable (lamKernel F a₁ a₂ b S χ h i j) := by
  have hK := integrable_frozenNormalKernel hF hκmin hS hbend hχ_cont i j
  refine (hK.norm.const_mul Mh).mono'
    ((measurable_lamFactor hhc).aestronglyMeasurable.mul hK.aestronglyMeasurable)
    (.of_forall fun Δ => ?_)
  simp only [lamKernel, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_lamFactor_le hMh hhb Δ) (abs_nonneg _)

/-- **W3c-3a step 3: the Fourier transform of the launch-speed-weighted frozen kernel.** For a
bounded, jointly continuous weight `h(ω, λ)`, even in `(ω, λ)` jointly (the sheet average is,
RULING 30), `∫ h(ω, u - κ r) K_{ij}(Δ) e^{2π i ⟨Δ, ν⟩} dΔ = lamSym h`. -/
theorem fourier_lamKernel
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) {h : ℝ → ℝ → ℝ → ℝ} {Mh : ℝ}
    (hhc : Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) (hMh : 0 ≤ Mh)
    (hhb : ∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ Mh)
    (hhe : ∀ w₁ w₂ l : ℝ, h (-w₁) (-w₂) (-l) = h w₁ w₂ l) (i j : Fin 6) (ν : E3) :
    ∫ Δ : E3,
      ((lamKernel F a₁ a₂ b S χ h i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      lamSym F a₁ a₂ b S χ (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) h i j := by
  set ξ : ℝ := 2 * Real.pi * ν 0
  set e₁ : ℝ := 2 * Real.pi * ν 1
  set e₂ : ℝ := 2 * Real.pi * ν 2
  have hK_int := integrable_lamKernel hF hκmin hS hbend hχ_cont hhc hMh hhb i j
  have hchar_cont : Continuous (fun Δ : E3 => (Real.fourierChar (inner ℝ Δ ν) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)))
  have hfull_int : Integrable (fun Δ : E3 =>
      ((lamKernel F a₁ a₂ b S χ h i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ)) := by
    refine (hK_int.norm).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable).mul
        hchar_cont.aestronglyMeasurable) (.of_forall fun Δ => ?_)
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
  -- Step 1: Map `E3 ≃ᵐ ℝ × (ℝ × ℝ)` and Fubini to put `ℝ × ℝ` outside
  have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      ((lamKernel F a₁ a₂ b S χ h i j (e3ToProd.symm q) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (e3ToProd.symm q) ν) : ℂ)) :=
    volume_preserving_e3ToProd.symm.integrable_comp_of_integrable hfull_int
  have hstep1 : ∫ Δ : E3,
      ((lamKernel F a₁ a₂ b S χ h i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      ∫ p : ℝ × ℝ, ∫ d₀ : ℝ,
        ((lamKernel F a₁ a₂ b S χ h i j (e3ToProd.symm (d₀, p)) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, p)) ν) : ℂ) := by
    rw [← volume_preserving_e3ToProd.symm.integral_comp e3ToProd.symm.measurableEmbedding]
    exact integral_prod_symm _ hprod_int
  -- Step 2: 2D polar coordinates on `ℝ × ℝ` (`integral_comp_polarCoord_symm`)
  rw [hstep1, ← integral_comp_polarCoord_symm]
  -- Simplify integrand on `polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π` via `d₀ = r * u`
  set G : ℝ → ℝ → ℝ → ℂ := fun θ r u =>
    (h (Real.cos θ) (Real.sin θ) (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) : ℂ) *
      polarG F a₁ a₂ b S ξ e₁ e₂ χ i j θ r u
  have hpolar_eq : ∀ p ∈ polarCoord.target,
      p.1 • ∫ d₀ : ℝ,
        ((lamKernel F a₁ a₂ b S χ h i j (e3ToProd.symm (d₀, polarCoord.symm p)) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm p)) ν) : ℂ) =
      ∫ u : ℝ, G p.2 p.1 u := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    dsimp only at hr ⊢
    set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
    set q := e₁ * Real.cos θ + e₂ * Real.sin θ
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; linear_combination r ^ 2 * this
    have hsqrt : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
      rw [hsq, Real.sqrt_sq hr.le]
    have hmul := Measure.integral_comp_mul_left (fun d₀ : ℝ =>
      ((lamKernel F a₁ a₂ b S χ h i j
          (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ)) r
    rw [abs_of_pos (inv_pos.2 hr)] at hmul
    have hr_cancel : r • ∫ d₀ : ℝ,
        ((lamKernel F a₁ a₂ b S χ h i j
            (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ) =
        r ^ 2 • ∫ u : ℝ,
          ((lamKernel F a₁ a₂ b S χ h i j
              (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν) : ℂ) := by
      rw [hmul, smul_smul]
      congr 1; field_simp [hr.ne']
    rw [hr_cancel, ← integral_smul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    have he := e3ToProd_symm_apply (r * u) (polarCoord.symm (r, θ))
    have he1 : (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) 1 = r * Real.cos θ := by
      rw [he.2.1, polarCoord_symm_apply]
    have he2 : (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) 2 = r * Real.sin θ := by
      rw [he.2.2, polarCoord_symm_apply]
    have hinner_val : inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν =
        (r * u) * ν 0 + (r * Real.cos θ) * ν 1 + (r * Real.sin θ) * ν 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, he.1, he1, he2]
      ring
    have hchar_eq : (Real.fourierChar
        (inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν) : ℂ) =
        Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ)) := by
      rw [hinner_val, Real.fourierChar_apply]
      congr 1; dsimp only [ξ, e₁, e₂, q]; push_cast; ring
    have hK_val : lamKernel F a₁ a₂ b S χ h i j
        (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) =
        h (Real.cos θ) (Real.sin θ) (u - κ * r) * ((chiMoment F S χ κ / (κ * r ^ 2)) *
          Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
          kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
          kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j) := by
      unfold lamKernel lamFactor frozenNormalKernel
      simp only [he.1, he1, he2, hsq, Real.sqrt_sq hr.le,
        (pow_pos hr 2).ne', ↓reduceIte, mul_div_cancel_left₀ _ hr.ne']
      rfl
    dsimp only
    rw [hK_val, hchar_eq, Complex.real_smul]
    dsimp only [G, polarG]
    rw [← mul_assoc, ← Complex.ofReal_mul,
      ← mul_assoc (h (Real.cos θ) (Real.sin θ) (u - κ * r) : ℂ), ← Complex.ofReal_mul]
    congr 1
    congr 1
    dsimp only [κ]
    field_simp [hr.ne']
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq,
    polarCoord_target]
  -- Integrability and joint continuity of `G` via extracted helpers
  obtain ⟨hG0_int_θ, M0, a_r_min, a_u_min, hM0_nn, har_min, hau_min, hG0_bound⟩ :=
    polarG_int_and_unif_bound (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF hκmin hS hbend hχ_cont i j
  set M_unif : ℝ := Mh * M0
  have hMunif_nn : 0 ≤ M_unif := mul_nonneg hMh hM0_nn
  have hG_int_θ : ∀ θ : ℝ, Integrable (fun p : ℝ × ℝ => G θ p.1 p.2) := fun θ =>
    (hG0_int_θ θ).bdd_mul (c := Mh)
      ((Complex.continuous_ofReal.comp (hhc.comp (by unfold bendForm; fun_prop :
        Continuous fun p : ℝ × ℝ => (Real.cos θ, Real.sin θ,
          p.2 - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.1)))).aestronglyMeasurable)
      (.of_forall fun p => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hhb _ _ _)
  have hG_bound_unif : ∀ θ r u : ℝ, ‖G θ r u‖ ≤
      M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) := by
    intro θ r u
    dsimp only [G, M_unif]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hhb _ _ _) (hG0_bound θ r u) (norm_nonneg _) hMh
  have hG_joint_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => G q.1.2 q.1.1 q.2) :=
    (Complex.continuous_ofReal.comp (hhc.comp (by unfold bendForm; fun_prop :
      Continuous fun q : (ℝ × ℝ) × ℝ => (Real.cos q.1.2, Real.sin q.1.2,
        q.2 - bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1)))).mul
      (polarG_joint_cont (F := F) (S := S) (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hκmin hbend hχ_cont i j)
  have hG_u_int : ∀ θ r : ℝ, Integrable (fun u : ℝ => ‖G θ r u‖) volume := by
    intro θ r
    have hslice : Continuous (fun u : ℝ => ((r, θ), u)) :=
      continuous_const.prodMk continuous_id
    have hcont_u := hG_joint_cont.comp hslice
    dsimp only [Function.comp_def] at hcont_u
    have hdom_u : Integrable (fun u : ℝ =>
        M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2))) volume :=
      ((integrable_exp_neg_mul_sq hau_min).const_mul (Real.exp (-a_r_min * r ^ 2))).const_mul M_unif
    refine hdom_u.mono' hcont_u.norm.aestronglyMeasurable (.of_forall fun u => ?_)
    rw [norm_norm]
    exact hG_bound_unif θ r u
  have hF_polar_int : IntegrableOn (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u) :=
      hG_joint_cont.stronglyMeasurable.integral_prod_right
    have hI_u : 0 ≤ ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hdom : IntegrableOn (fun p : ℝ × ℝ =>
        (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * p.1 ^ 2))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      have hr_int : IntegrableOn (fun r : ℝ =>
          (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2))
          (Ioi (0 : ℝ)) volume :=
        ((integrable_exp_neg_mul_sq har_min).const_mul _).integrableOn
      have hθ_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa only [mul_one] using hr_int.mul_prod hθ_int
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ⟨r, θ⟩ => ?_)
    calc ‖∫ u : ℝ, G θ r u‖
        ≤ ∫ u : ℝ, ‖G θ r u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) :=
          integral_mono (hG_u_int θ r)
            (((integrable_exp_neg_mul_sq hau_min).const_mul _).const_mul _) (hG_bound_unif θ r)
      _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2) := by
          rw [integral_const_mul, integral_const_mul]; ring
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
  -- Step 4: Convert `θ ∈ Ioo (-π) π` to `0..(2π)` by `2π`-periodicity & fold `r < 0` via `θ + π`
  set fθ : ℝ → ℂ := fun θ => ∫ r in Ioi (0 : ℝ), ∫ u : ℝ, G θ r u
  have hfθ_per : Function.Periodic fθ (2 * Real.pi) := by
    intro θ; dsimp only [fθ, G, polarG]
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hfθ_pi : ∀ θ : ℝ, fθ (θ + Real.pi) = ∫ r in Iic (0 : ℝ), ∫ u : ℝ, G θ r u := by
    intro θ
    dsimp only [fθ]
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun r : ℝ => ∫ u : ℝ, G θ r u)
    rw [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [← integral_neg_eq_self (f := fun u : ℝ => G θ (-r) u)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only [G, polarG]
    rw [Real.cos_add_pi, Real.sin_add_pi]
    have hκ : bendForm a₁ a₂ b (-Real.cos θ) (-Real.sin θ) =
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
    rw [hκ, neg_sq, neg_sq]
    have hv1 : -u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * (-r) =
        -(u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) := by ring
    have hv2 : -u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * (-r) =
        -(u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) := by ring
    have hneg1 : kernelTensorVec (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) i =
        kernelTensorVec (-(u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r))
        (Real.cos θ) (Real.sin θ) i := by
      have := kernelTensorVec_neg (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) i
      simpa [neg_neg] using this.symm
    have hneg2 : kernelTensorVec (u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) j =
        kernelTensorVec (-(u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r))
        (Real.cos θ) (Real.sin θ) j := by
      have := kernelTensorVec_neg (u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) j
      simpa [neg_neg] using this.symm
    rw [hv1, hv2, ← hneg1, ← hneg2, ← hhe (Real.cos θ) (Real.sin θ), neg_neg]
    congr 3; push_cast; ring
  have hθ_to_02pi : ∫ θ in Ioo (-Real.pi) Real.pi, fθ θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
    have h1 := hfθ_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    exact h1
  have hfθ_int : IntervalIntegrable fθ volume 0 (2 * Real.pi) := by
    have hsm : StronglyMeasurable fθ := by
      have hG_sm : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.1.2 q.2) := by
        have hswap : Continuous (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.1.1), q.2)) := by fun_prop
        exact (hG_joint_cont.comp hswap).stronglyMeasurable
      exact hG_sm.integral_prod_right.integral_prod_right
    have hbd_c : ∀ θ : ℝ, ‖fθ θ‖ ≤
        (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2) := by
      intro θ
      calc ‖∫ r in Ioi (0 : ℝ), ∫ u : ℝ, G θ r u‖
          ≤ ∫ r in Ioi (0 : ℝ), ‖∫ u : ℝ, G θ r u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioi (0 : ℝ),
              (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2) := by
            refine setIntegral_mono_on (hG_int_θ θ).integral_prod_left.norm.integrableOn
              (((integrable_exp_neg_mul_sq har_min).const_mul _).integrableOn) measurableSet_Ioi
              fun r _ => ?_
            calc ‖∫ u : ℝ, G θ r u‖
                ≤ ∫ u : ℝ, ‖G θ r u‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) :=
                  integral_mono (hG_u_int θ r)
                    (((integrable_exp_neg_mul_sq hau_min).const_mul _).const_mul _)
                    (hG_bound_unif θ r)
              _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
                    Real.exp (-a_r_min * r ^ 2) := by
                  rw [integral_const_mul, integral_const_mul]; ring
        _ ≤ ∫ r : ℝ, (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              Real.exp (-a_r_min * r ^ 2) :=
            setIntegral_le_integral ((integrable_exp_neg_mul_sq har_min).const_mul _)
              (.of_forall fun _ => mul_nonneg (mul_nonneg hMunif_nn
                (integral_nonneg fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
        _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2) :=
            integral_const_mul _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hsm.aestronglyMeasurable (.of_forall hbd_c)
  have hfold : ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℂ) * ∫ r : ℝ, ∫ u : ℝ, G θ r u := by
    have hshift_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ (θ + Real.pi) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
      have h1 := intervalIntegral.integral_comp_add_right fθ Real.pi (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) Real.pi] at h1
      rw [h1, hfθ_per.intervalIntegral_add_eq Real.pi 0, zero_add]
    have hfθ_int_pi : IntervalIntegrable (fun θ => fθ (θ + Real.pi)) volume 0 (2 * Real.pi) := by
      have hsm : StronglyMeasurable (fun θ => fθ (θ + Real.pi)) := by
        have hG_sm : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => G (q.1.1 + Real.pi) q.1.2 q.2) := by
          have hswap : Continuous (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.1.1 + Real.pi), q.2)) := by
            fun_prop
          exact (hG_joint_cont.comp hswap).stronglyMeasurable
        exact hG_sm.integral_prod_right.integral_prod_right
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine (integrableOn_const
        (C := (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
          ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        hsm.aestronglyMeasurable (.of_forall fun θ => ?_)
      calc ‖fθ (θ + Real.pi)‖
          ≤ ∫ r in Ioi (0 : ℝ), ‖∫ u : ℝ, G (θ + Real.pi) r u‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioi (0 : ℝ),
              (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2) := by
            refine setIntegral_mono_on (hG_int_θ (θ + Real.pi)).integral_prod_left.norm.integrableOn
              (((integrable_exp_neg_mul_sq har_min).const_mul _).integrableOn) measurableSet_Ioi
              fun r _ => ?_
            calc ‖∫ u : ℝ, G (θ + Real.pi) r u‖
                ≤ ∫ u : ℝ, ‖G (θ + Real.pi) r u‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) :=
                  integral_mono (hG_u_int (θ + Real.pi) r)
                    (((integrable_exp_neg_mul_sq hau_min).const_mul _).const_mul _)
                    (hG_bound_unif (θ + Real.pi) r)
              _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
                    Real.exp (-a_r_min * r ^ 2) := by
                  rw [integral_const_mul, integral_const_mul]; ring
        _ ≤ ∫ r : ℝ, (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              Real.exp (-a_r_min * r ^ 2) :=
            setIntegral_le_integral ((integrable_exp_neg_mul_sq har_min).const_mul _)
              (.of_forall fun _ => mul_nonneg (mul_nonneg hMunif_nn
                (integral_nonneg fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
        _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2) :=
            integral_const_mul _ _
    have hadd : ∫ θ in (0 : ℝ)..(2 * Real.pi), (fθ (θ + Real.pi) + fθ θ) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
      rw [intervalIntegral.integral_add hfθ_int_pi hfθ_int, hshift_pi]; ring
    have hhalf : ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ =
        (1 / 2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (fθ (θ + Real.pi) + fθ θ) := by
      rw [hadd]; ring
    rw [hhalf, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1
    rw [hfθ_pi θ]
    dsimp only [fθ]
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hG_int_θ θ).integral_prod_left.integrableOn
      (hG_int_θ θ).integral_prod_left.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  change ∫ θ in Ioo (-Real.pi) Real.pi, fθ θ = _
  rw [hθ_to_02pi, hfold]
  -- Step 5: per angle, pull `chiMoment` out and evaluate by `inner_kernel_fourier_1d_lam`.
  unfold lamSym
  refine intervalIntegral.integral_congr fun θ _ => ?_
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
  set G0 : ℝ → ℝ → ℂ := fun r u =>
    ((h (Real.cos θ) (Real.sin θ) (u - κ * r) *
      Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
      kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
      kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ))
  have hfactor_G : (1 / 2 : ℂ) * ∫ r : ℝ, ∫ u : ℝ, G θ r u =
      ((chiMoment F S χ κ : ℝ) : ℂ) *
        (((1 / (2 * κ) : ℝ) : ℂ) * ∫ r : ℝ, ∫ u : ℝ, G0 r u) := by
    have h1 : ∀ r : ℝ, ∫ u : ℝ, G θ r u =
        ((chiMoment F S χ κ / κ : ℝ) : ℂ) * ∫ u : ℝ, G0 r u := by
      intro r
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u => ?_)
      dsimp only [G, polarG, G0, κ, q]
      push_cast
      ring
    simp_rw [h1]
    rw [integral_const_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    push_cast; field_simp
  rw [hfactor_G]
  have hcθ : Continuous (h (Real.cos θ) (Real.sin θ)) :=
    hhc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  rw [inner_kernel_fourier_1d_lam hF hκp hcθ (hhb _ _) i j]

/-! ## W3c-3a step 4: the weighted factor by van der Corput, and the order `-1` entry bound -/

/-- The `v`-derivative of `kernelTensorVec v w₁ w₂`. -/
def kernelTensorVecD (v w₁ w₂ : ℝ) : Fin 6 → ℝ :=
  fun i => match i with
    | 0 => 2 * v
    | 1 => 0
    | 2 => 0
    | 3 => Real.sqrt 2 * w₁
    | 4 => Real.sqrt 2 * w₂
    | 5 => 0

theorem hasDerivAt_kernelTensorVec (v w₁ w₂ : ℝ) (i : Fin 6) :
    HasDerivAt (fun x => kernelTensorVec x w₁ w₂ i) (kernelTensorVecD v w₁ w₂ i) v := by
  fin_cases i <;> simp only [kernelTensorVec, kernelTensorVecD, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · simpa using hasDerivAt_pow 2 v
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simpa using ((hasDerivAt_id v).mul_const w₁).const_mul (Real.sqrt 2)
  · simpa using ((hasDerivAt_id v).mul_const w₂).const_mul (Real.sqrt 2)
  · exact hasDerivAt_const _ _

theorem abs_kernelTensorVecD_le {v w₁ w₂ : ℝ} (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1) (i : Fin 6) :
    |kernelTensorVecD v w₁ w₂ i| ≤ 2 * (1 + v ^ 2) := by
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hv : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
  fin_cases i <;> simp only [kernelTensorVecD]
  · rw [abs_mul, abs_two]; nlinarith
  · rw [abs_zero]; positivity
  · rw [abs_zero]; positivity
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    nlinarith [Real.sqrt_nonneg 2, abs_nonneg w₁, sq_nonneg v]
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    nlinarith [Real.sqrt_nonneg 2, abs_nonneg w₂, sq_nonneg v]
  · rw [abs_zero]; positivity

/-- `(1 + s²)² e^{-a s²} ≤ (1 + 4/a)² e^{-(a/2) s²}`. -/
theorem poly_gauss_le {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (1 + s ^ 2) ^ 2 * Real.exp (-a * s ^ 2) ≤ (1 + 4 / a) ^ 2 * Real.exp (-(a / 2) * s ^ 2) := by
  have hp := pow_le_exp_mul 1 (by positivity : 0 < a / 4) (sq_nonneg s)
  simp only [pow_one, Nat.cast_one] at hp
  have he1 : 1 ≤ Real.exp (a / 4 * s ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 + s ^ 2 ≤ (1 + 4 / a) * Real.exp (a / 4 * s ^ 2) := by
    have : 1 / (a / 4) = 4 / a := by field_simp
    rw [this] at hp
    nlinarith
  have h2 : (1 + s ^ 2) ^ 2 ≤ (1 + 4 / a) ^ 2 * Real.exp (a / 2 * s ^ 2) := by
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    have : Real.exp (a / 4 * s ^ 2) ^ 2 = Real.exp (a / 2 * s ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, this] at hsq
    exact hsq
  calc (1 + s ^ 2) ^ 2 * Real.exp (-a * s ^ 2)
      ≤ (1 + 4 / a) ^ 2 * Real.exp (a / 2 * s ^ 2) * Real.exp (-a * s ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (1 + 4 / a) ^ 2 * Real.exp (-(a / 2) * s ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The real amplitude `β(s) = h(2 κ s) p_i(s) e^{-F κ s²}` of the weighted factor. -/
def lamAmp (F κ w₁ w₂ : ℝ) (hθ : ℝ → ℝ) (i : Fin 6) (s : ℝ) : ℝ :=
  hθ (2 * κ * s) * kernelTensorVec (2 * κ * s) w₁ w₂ i * Real.exp (-(F * κ) * s ^ 2)

/-- Its derivative. -/
def lamAmpD (F κ w₁ w₂ : ℝ) (hθ hθ' : ℝ → ℝ) (i : Fin 6) (s : ℝ) : ℝ :=
  (hθ' (2 * κ * s) * (2 * κ) * kernelTensorVec (2 * κ * s) w₁ w₂ i +
      hθ (2 * κ * s) * (kernelTensorVecD (2 * κ * s) w₁ w₂ i * (2 * κ))) *
      Real.exp (-(F * κ) * s ^ 2) +
    hθ (2 * κ * s) * kernelTensorVec (2 * κ * s) w₁ w₂ i *
      (Real.exp (-(F * κ) * s ^ 2) * (-(F * κ) * (2 * s)))

theorem hasDerivAt_lamAmp (F κ w₁ w₂ : ℝ) {hθ hθ' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt hθ (hθ' x) x) (i : Fin 6) (s : ℝ) :
    HasDerivAt (lamAmp F κ w₁ w₂ hθ i) (lamAmpD F κ w₁ w₂ hθ hθ' i s) s := by
  have hl : HasDerivAt (fun x : ℝ => 2 * κ * x) (2 * κ) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * κ)
  have h1 : HasDerivAt (fun x => hθ (2 * κ * x)) (hθ' (2 * κ * s) * (2 * κ)) s :=
    (hd _).comp s hl
  have h2 : HasDerivAt (fun x => kernelTensorVec (2 * κ * x) w₁ w₂ i)
      (kernelTensorVecD (2 * κ * s) w₁ w₂ i * (2 * κ)) s :=
    (hasDerivAt_kernelTensorVec (2 * κ * s) w₁ w₂ i).comp s hl
  have h3 : HasDerivAt (fun x : ℝ => Real.exp (-(F * κ) * x ^ 2))
      (Real.exp (-(F * κ) * s ^ 2) * (-(F * κ) * (2 * s))) s := by
    have := ((hasDerivAt_pow 2 s).const_mul (-(F * κ))).exp
    simpa using this
  exact (h1.mul h2).mul h3

/-- The weighted factor as a damped chirp: `Ψ_i^h = ∫ β(s) e^{i(ξ κ s² + q s)} ds`. -/
theorem lamRayFactor_eq (F a₁ a₂ b ξ e₁ e₂ θ : ℝ) (hθ : ℝ → ℝ) (i : Fin 6) :
    lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ hθ i =
      ∫ s : ℝ, ((lamAmp F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (Real.cos θ)
          (Real.sin θ) hθ i s : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((ξ * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * s ^ 2 +
          (e₁ * Real.cos θ + e₂ * Real.sin θ) * s : ℝ) : ℂ)) := by
  unfold lamRayFactor
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only
  rw [parabolicTensorVec_eq_kernelTensorVec, zero_add]
  unfold lamAmp parabolicGaussKernel
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc, ← Complex.exp_add]
  congr 3
  apply Complex.ext <;> simp [zParam, Complex.mul_re, Complex.mul_im] <;> ring

private theorem one_add_v_sq_le {κ κ_max s : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ κ_max) :
    1 + (2 * κ * s) ^ 2 ≤ (1 + 4 * κ_max ^ 2) * (1 + s ^ 2) := by
  have h1 : κ ^ 2 ≤ κ_max ^ 2 := pow_le_pow_left₀ hκ0 hκ 2
  nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_right h1 (sq_nonneg s)]

/-- The amplitude is a Gaussian times `ε`. -/
theorem abs_lamAmp_le {F κ κ_min κ_max w₁ w₂ : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max) (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1)
    {hθ : ℝ → ℝ} {ε : ℝ} {s : ℝ} (hb : |hθ (2 * κ * s)| ≤ ε) (i : Fin 6) :
    |lamAmp F κ w₁ w₂ hθ i s| ≤
      ε * (2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2) *
        Real.exp (-(F * κ_min / 2) * s ^ 2) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hb
  have hκ0 : 0 ≤ κ := hκmin.le.trans hκlo
  have hK := abs_kernelTensorVec_le (v := 2 * κ * s) hw1 hw2 i
  have hv := one_add_v_sq_le (s := s) hκ0 hκhi
  have hE : Real.exp (-(F * κ) * s ^ 2) ≤ Real.exp (-(F * κ_min) * s ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_left hκlo hF.le])
  have hpg := poly_gauss_le (by positivity : 0 < F * κ_min) s
  have h1s : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s]
  unfold lamAmp
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |hθ (2 * κ * s)| * |kernelTensorVec (2 * κ * s) w₁ w₂ i| * Real.exp (-(F * κ) * s ^ 2)
      ≤ ε * (2 * ((1 + 4 * κ_max ^ 2) * (1 + s ^ 2) ^ 2)) * Real.exp (-(F * κ_min) * s ^ 2) := by
        gcongr
        exact hK.trans (by nlinarith)
    _ = ε * (2 * (1 + 4 * κ_max ^ 2)) *
          ((1 + s ^ 2) ^ 2 * Real.exp (-(F * κ_min) * s ^ 2)) := by ring
    _ ≤ ε * (2 * (1 + 4 * κ_max ^ 2)) *
          ((1 + 4 / (F * κ_min)) ^ 2 * Real.exp (-(F * κ_min / 2) * s ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- The amplitude's derivative is a Gaussian times `ε`. -/
theorem abs_lamAmpD_le {F κ κ_min κ_max w₁ w₂ : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max) (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1)
    {hθ hθ' : ℝ → ℝ} {ε : ℝ} {s : ℝ} (hb : |hθ (2 * κ * s)| ≤ ε)
    (hb' : |hθ' (2 * κ * s)| ≤ ε) (i : Fin 6) :
    |lamAmpD F κ w₁ w₂ hθ hθ' i s| ≤
      ε * (4 * κ_max * (1 + 4 * κ_max ^ 2) * (2 + F) * (1 + 4 / (F * κ_min)) ^ 2) *
        Real.exp (-(F * κ_min / 2) * s ^ 2) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hb
  have hκ0 : 0 ≤ κ := hκmin.le.trans hκlo
  have hκmax : 0 ≤ κ_max := hκ0.trans hκhi
  have hK := abs_kernelTensorVec_le (v := 2 * κ * s) hw1 hw2 i
  have hKD := abs_kernelTensorVecD_le (v := 2 * κ * s) hw1 hw2 i
  have hv := one_add_v_sq_le (s := s) hκ0 hκhi
  set E := Real.exp (-(F * κ) * s ^ 2)
  have hE0 : 0 < E := Real.exp_pos _
  have hE : E ≤ Real.exp (-(F * κ_min) * s ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_left hκlo hF.le])
  set P := 1 + (2 * κ * s) ^ 2
  have hs : |s| ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg (|s| - 1), sq_abs s]
  have hpg := poly_gauss_le (by positivity : 0 < F * κ_min) s
  have hstep : |lamAmpD F κ w₁ w₂ hθ hθ' i s| ≤ 4 * κ * ε * P * (2 + F * |s|) * E := by
    unfold lamAmpD
    have ha := hb
    have ha' := hb'
    have t1 : |hθ' (2 * κ * s) * (2 * κ) * kernelTensorVec (2 * κ * s) w₁ w₂ i +
        hθ (2 * κ * s) * (kernelTensorVecD (2 * κ * s) w₁ w₂ i * (2 * κ))| ≤
        8 * κ * ε * P := by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_two, abs_of_nonneg hκ0]
      have h1 := mul_le_mul ha' hK (abs_nonneg _) hε
      have h2 := mul_le_mul ha hKD (abs_nonneg _) hε
      nlinarith
    have t3 : |hθ (2 * κ * s) * kernelTensorVec (2 * κ * s) w₁ w₂ i * (E * (-(F * κ) * (2 * s)))|
        ≤ ε * (2 * P) * (E * (2 * F * κ * |s|)) := by
      simp only [abs_mul, abs_neg, abs_two, abs_of_pos hF, abs_of_nonneg hκ0, abs_of_pos hE0]
      have h1 := mul_le_mul ha hK (abs_nonneg _) hε
      have h3 : 0 ≤ E * (F * κ * (2 * |s|)) := by positivity
      nlinarith
    have t0 : |(hθ' (2 * κ * s) * (2 * κ) * kernelTensorVec (2 * κ * s) w₁ w₂ i +
        hθ (2 * κ * s) * (kernelTensorVecD (2 * κ * s) w₁ w₂ i * (2 * κ))) * E| ≤
        8 * κ * ε * P * E := by
      rw [abs_mul, abs_of_pos hE0]; exact mul_le_mul_of_nonneg_right t1 hE0.le
    refine (abs_add_le _ _).trans ?_
    nlinarith
  refine hstep.trans ?_
  have hFs : 2 + F * |s| ≤ (2 + F) * (1 + s ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hs hF.le]
  calc 4 * κ * ε * P * (2 + F * |s|) * E
      ≤ 4 * κ_max * ε * ((1 + 4 * κ_max ^ 2) * (1 + s ^ 2)) * ((2 + F) * (1 + s ^ 2)) *
          Real.exp (-(F * κ_min) * s ^ 2) := by
        gcongr
    _ = ε * (4 * κ_max * (1 + 4 * κ_max ^ 2) * (2 + F)) *
          ((1 + s ^ 2) ^ 2 * Real.exp (-(F * κ_min) * s ^ 2)) := by ring
    _ ≤ ε * (4 * κ_max * (1 + 4 * κ_max ^ 2) * (2 + F)) *
          ((1 + 4 / (F * κ_min)) ^ 2 * Real.exp (-(F * κ_min / 2) * s ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- `(1 + s²)ⁿ e^{-a s²} ≤ (1 + 2(n+1)/a)ⁿ e^{-(a/2) s²}`. -/
theorem poly_gauss_le_pow {a : ℝ} (ha : 0 < a) (n : ℕ) (s : ℝ) :
    (1 + s ^ 2) ^ n * Real.exp (-a * s ^ 2) ≤
      (1 + 2 * (n + 1) / a) ^ n * Real.exp (-(a / 2) * s ^ 2) := by
  set b : ℝ := a / (2 * (n + 1)) with hb_def
  have hb : 0 < b := by positivity
  have hp := pow_le_exp_mul 1 hb (sq_nonneg s)
  simp only [pow_one, Nat.cast_one] at hp
  have hbinv : 1 / b = 2 * (n + 1) / a := by rw [hb_def]; field_simp
  rw [hbinv] at hp
  have he1 : 1 ≤ Real.exp (b * s ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 + s ^ 2 ≤ (1 + 2 * (n + 1) / a) * Real.exp (b * s ^ 2) := by
    have : 0 ≤ 2 * (n + 1) / a := by positivity
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 n
  rw [mul_pow, ← Real.exp_nat_mul] at h2
  have hnb : (n : ℝ) * b ≤ a / 2 := by
    rw [hb_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : (n : ℝ) * (b * s ^ 2) + -a * s ^ 2 ≤ -(a / 2) * s ^ 2 := by
    nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_right hnb (sq_nonneg s)]
  calc (1 + s ^ 2) ^ n * Real.exp (-a * s ^ 2)
      ≤ (1 + 2 * (n + 1) / a) ^ n * Real.exp (n * (b * s ^ 2)) * Real.exp (-a * s ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (1 + 2 * (n + 1) / a) ^ n * Real.exp (n * (b * s ^ 2) + -a * s ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by gcongr

/-- The amplitude bound for a polynomially growing weight `|h(x)| ≤ ε (1 + x²)^p`. -/
theorem abs_lamAmp_le_pow {F κ κ_min κ_max w₁ w₂ : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max) (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1)
    {hθ : ℝ → ℝ} {ε : ℝ} {p : ℕ} (hb : ∀ x, |hθ x| ≤ ε * (1 + x ^ 2) ^ p) (i : Fin 6)
    (s : ℝ) :
    |lamAmp F κ w₁ w₂ hθ i s| ≤
      ε * (2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2 *
        ((1 + 4 * κ_max ^ 2) ^ p * (1 + 2 * (p + 1) / (F * κ_min / 2)) ^ p)) *
        Real.exp (-(F * κ_min / 2 / 2) * s ^ 2) := by
  have hε : 0 ≤ ε := by simpa using (abs_nonneg _).trans (hb 0)
  have hκ0 : 0 ≤ κ := hκmin.le.trans hκlo
  have hA := abs_lamAmp_le hF hκmin hκlo hκhi hw1 hw2 (hb (2 * κ * s)) i
  have hQ : (1 + (2 * κ * s) ^ 2) ^ p ≤ (1 + 4 * κ_max ^ 2) ^ p * (1 + s ^ 2) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (one_add_v_sq_le hκ0 hκhi) p
  have hpg := poly_gauss_le_pow (by positivity : 0 < F * κ_min / 2) p s
  refine hA.trans ?_
  calc ε * (1 + (2 * κ * s) ^ 2) ^ p * (2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2) *
        Real.exp (-(F * κ_min / 2) * s ^ 2)
      ≤ ε * ((1 + 4 * κ_max ^ 2) ^ p * (1 + s ^ 2) ^ p) *
          (2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2) *
          Real.exp (-(F * κ_min / 2) * s ^ 2) := by gcongr
    _ = ε * (2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2 * (1 + 4 * κ_max ^ 2) ^ p) *
          ((1 + s ^ 2) ^ p * Real.exp (-(F * κ_min / 2) * s ^ 2)) := by ring
    _ ≤ ε * (2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2 * (1 + 4 * κ_max ^ 2) ^ p) *
          ((1 + 2 * (p + 1) / (F * κ_min / 2)) ^ p *
            Real.exp (-(F * κ_min / 2 / 2) * s ^ 2)) := by gcongr
    _ = _ := by ring

/-- The amplitude-derivative bound for a polynomially growing weight. -/
theorem abs_lamAmpD_le_pow {F κ κ_min κ_max w₁ w₂ : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max) (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1)
    {hθ hθ' : ℝ → ℝ} {ε : ℝ} {p : ℕ} (hb : ∀ x, |hθ x| ≤ ε * (1 + x ^ 2) ^ p)
    (hb' : ∀ x, |hθ' x| ≤ ε * (1 + x ^ 2) ^ p) (i : Fin 6) (s : ℝ) :
    |lamAmpD F κ w₁ w₂ hθ hθ' i s| ≤
      ε * (4 * κ_max * (1 + 4 * κ_max ^ 2) * (2 + F) * (1 + 4 / (F * κ_min)) ^ 2 *
        ((1 + 4 * κ_max ^ 2) ^ p * (1 + 2 * (p + 1) / (F * κ_min / 2)) ^ p)) *
        Real.exp (-(F * κ_min / 2 / 2) * s ^ 2) := by
  have hε : 0 ≤ ε := by simpa using (abs_nonneg _).trans (hb 0)
  have hκ0 : 0 ≤ κ := hκmin.le.trans hκlo
  have hκmax : 0 ≤ κ_max := hκ0.trans hκhi
  have hA := abs_lamAmpD_le hF hκmin hκlo hκhi hw1 hw2 (hb (2 * κ * s)) (hb' (2 * κ * s)) i
  have hQ : (1 + (2 * κ * s) ^ 2) ^ p ≤ (1 + 4 * κ_max ^ 2) ^ p * (1 + s ^ 2) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (one_add_v_sq_le hκ0 hκhi) p
  have hpg := poly_gauss_le_pow (by positivity : 0 < F * κ_min / 2) p s
  refine hA.trans ?_
  set K := 4 * κ_max * (1 + 4 * κ_max ^ 2) * (2 + F) * (1 + 4 / (F * κ_min)) ^ 2
  have hK : 0 ≤ K := by positivity
  calc ε * (1 + (2 * κ * s) ^ 2) ^ p * K * Real.exp (-(F * κ_min / 2) * s ^ 2)
      ≤ ε * ((1 + 4 * κ_max ^ 2) ^ p * (1 + s ^ 2) ^ p) * K *
          Real.exp (-(F * κ_min / 2) * s ^ 2) := by gcongr
    _ = ε * (K * (1 + 4 * κ_max ^ 2) ^ p) *
          ((1 + s ^ 2) ^ p * Real.exp (-(F * κ_min / 2) * s ^ 2)) := by ring
    _ ≤ ε * (K * (1 + 4 * κ_max ^ 2) ^ p) *
          ((1 + 2 * (p + 1) / (F * κ_min / 2)) ^ p *
            Real.exp (-(F * κ_min / 2 / 2) * s ^ 2)) := by gcongr
    _ = _ := by ring

/-- **W3c-3a step 4, polynomially growing weight**: the weighted factor is `O(ε |z|^{-1/2})`
also when `|h(λ)|, |∂_λ h(λ)| ≤ ε (1 + λ²)^p` (W5b-4's request: the true-minus-frozen deviation
grows polynomially in the launch slope on `ζ`'s support). Van der Corput
(`norm_integral_mul_chirp_le`, phase `ξ κ s²`) for `|ξ| > F`, and the Gaussian `L¹` bound for
`|ξ| ≤ F` (review repair B1); only `|h| ≤ ε` and `|∂_λ h| ≤ ε` are used. The constant depends on
`F`, `κ_min`, `κ_max` and `p` only. -/
theorem norm_lamRayFactor_le_pow {F κ_min κ_max : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (p : ℕ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ θ : ℝ),
      κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) →
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max →
      ∀ {hθ hθ' : ℝ → ℝ} {ε : ℝ}, (∀ x, HasDerivAt hθ (hθ' x) x) →
        (∀ x, |hθ x| ≤ ε * (1 + x ^ 2) ^ p) → (∀ x, |hθ' x| ≤ ε * (1 + x ^ 2) ^ p) →
        ∀ i : Fin 6,
        ‖lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ hθ i‖ ≤ C * ε / Real.sqrt ‖zParam F ξ‖ := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  set c : ℝ := F * κ_min / 2 / 2 with hc_def
  have hc : 0 < c := by positivity
  set IG : ℝ := ∫ s : ℝ, Real.exp (-c * s ^ 2)
  have hIG : 0 < IG := by
    simp only [IG]; rw [integral_gaussian]; positivity
  set Kp : ℝ := (1 + 4 * κ_max ^ 2) ^ p * (1 + 2 * (p + 1) / (F * κ_min / 2)) ^ p
  set K₀ : ℝ := 2 * (1 + 4 * κ_max ^ 2) * (1 + 4 / (F * κ_min)) ^ 2 * Kp
  set K₁ : ℝ := 4 * κ_max * (1 + 4 * κ_max ^ 2) * (2 + F) * (1 + 4 / (F * κ_min)) ^ 2 * Kp
  have hK₀ : 0 < K₀ := by positivity
  have hK₁ : 0 < K₁ := by positivity
  set C : ℝ := K₀ * IG * Real.sqrt (2 * F) + 3 * K₁ * IG * Real.sqrt 2 / Real.sqrt κ_min
  have hC1 : K₀ * IG * Real.sqrt (2 * F) ≤ C := by
    simp only [C]; have : 0 ≤ 3 * K₁ * IG * Real.sqrt 2 / Real.sqrt κ_min := by positivity
    linarith
  have hC2 : 3 * K₁ * IG * Real.sqrt 2 / Real.sqrt κ_min ≤ C := by
    simp only [C]; have : 0 ≤ K₀ * IG * Real.sqrt (2 * F) := by positivity
    linarith
  refine ⟨C, by positivity, fun a₁ a₂ b ξ e₁ e₂ θ hlo hhi hθ hθ' ε hd hb hb' i => ?_⟩
  have hε : 0 ≤ ε := by simpa using (abs_nonneg _).trans (hb 0)
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hlo
  have hw1 := Real.abs_cos_le_one θ
  have hw2 := Real.abs_sin_le_one θ
  set β : ℝ → ℝ := lamAmp F κ (Real.cos θ) (Real.sin θ) hθ i
  set β' : ℝ → ℝ := lamAmpD F κ (Real.cos θ) (Real.sin θ) hθ hθ' i
  have hβd : ∀ s, HasDerivAt β (β' s) s := hasDerivAt_lamAmp F κ _ _ hd i
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun s => (hβd s).continuousAt
  have hβ'm : AEStronglyMeasurable β' := by
    have : β' = deriv β := funext fun s => (hβd s).deriv.symm
    rw [this]; exact (measurable_deriv β).aestronglyMeasurable
  have hGi : Integrable (fun s : ℝ => Real.exp (-c * s ^ 2)) := integrable_exp_neg_mul_sq hc
  have hβb : ∀ s, |β s| ≤ ε * K₀ * Real.exp (-c * s ^ 2) := fun s => by
    have := abs_lamAmp_le_pow hF hκmin hlo hhi hw1 hw2 hb i s
    simpa [c, K₀, Kp, mul_assoc] using this
  have hβ'b : ∀ s, |β' s| ≤ ε * K₁ * Real.exp (-c * s ^ 2) := fun s => by
    have := abs_lamAmpD_le_pow hF hκmin hlo hhi hw1 hw2 hb hb' i s
    simpa [c, K₁, Kp, mul_assoc] using this
  have hβi : Integrable (fun s => ((β s : ℝ) : ℂ)) :=
    (hGi.const_mul (ε * K₀)).mono'
      (Complex.continuous_ofReal.comp hβc).aestronglyMeasurable
      (.of_forall fun s => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hβb s)
  have hβ'i : Integrable (fun s => ((β' s : ℝ) : ℂ)) :=
    (hGi.const_mul (ε * K₁)).mono'
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hβ'm)
      (.of_forall fun s => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hβ'b s)
  have hz : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hZ : 0 < Real.sqrt ‖zParam F ξ‖ := Real.sqrt_pos.2 hz
  have hz2 : ‖zParam F ξ‖ ^ 2 = F ^ 2 + ξ ^ 2 := norm_sq_zParam F ξ
  rw [lamRayFactor_eq, le_div_iff₀ hZ]
  -- the trivial (Gaussian `L¹`) bound
  have htriv : ‖∫ s : ℝ, ((β s : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((ξ * κ) * s ^ 2 + q * s : ℝ) : ℂ))‖ ≤ ε * K₀ * IG := by
    calc _ ≤ ∫ s : ℝ, ε * K₀ * Real.exp (-c * s ^ 2) := by
          refine norm_integral_le_of_norm_le (hGi.const_mul _) (.of_forall fun s => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (ε * K₀)]
          rw [show Complex.I * (((ξ * κ) * s ^ 2 + q * s : ℝ) : ℂ) =
            (((ξ * κ) * s ^ 2 + q * s : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [mul_comm]; exact hβb s
      _ = ε * K₀ * IG := integral_const_mul _ _
  rcases le_or_gt |ξ| F with hξ | hξ
  · have hzle : ‖zParam F ξ‖ ≤ 2 * F := by
      nlinarith [sq_abs ξ, abs_nonneg ξ, norm_nonneg (zParam F ξ)]
    have hZle : Real.sqrt ‖zParam F ξ‖ ≤ Real.sqrt (2 * F) := Real.sqrt_le_sqrt hzle
    calc _ ≤ ε * K₀ * IG * Real.sqrt (2 * F) :=
          mul_le_mul htriv hZle hZ.le (by positivity)
      _ = ε * (K₀ * IG * Real.sqrt (2 * F)) := by ring
      _ ≤ ε * C := mul_le_mul_of_nonneg_left hC1 hε
      _ = C * ε := by ring
  · have hξ0 : ξ ≠ 0 := fun h => by rw [h, abs_zero] at hξ; linarith
    have ha : ξ * κ ≠ 0 := mul_ne_zero hξ0 hκp.ne'
    have hvdc := norm_integral_mul_chirp_le ha q (b := fun s => ((β s : ℝ) : ℂ))
      (b' := fun s => ((β' s : ℝ) : ℂ)) (fun s => (hβd s).ofReal_comp) hβi hβ'i
    have hI' : ∫ s, ‖((β' s : ℝ) : ℂ)‖ ≤ ε * K₁ * IG := by
      calc _ ≤ ∫ s : ℝ, ε * K₁ * Real.exp (-c * s ^ 2) :=
            integral_mono hβ'i.norm (hGi.const_mul _) fun s => by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact hβ'b s
        _ = ε * K₁ * IG := integral_const_mul _ _
    have hξp : 0 < |ξ| := abs_pos.2 hξ0
    have hsq : Real.sqrt |ξ * κ| = Real.sqrt |ξ| * Real.sqrt κ := by
      rw [abs_mul, abs_of_pos hκp, Real.sqrt_mul (abs_nonneg _)]
    have hsκ : Real.sqrt κ_min ≤ Real.sqrt κ := Real.sqrt_le_sqrt hlo
    have hsκm : 0 < Real.sqrt κ_min := Real.sqrt_pos.2 hκmin
    have hzle : ‖zParam F ξ‖ ≤ 2 * |ξ| := by
      nlinarith [sq_abs ξ, abs_nonneg ξ, norm_nonneg (zParam F ξ)]
    have hZle : Real.sqrt ‖zParam F ξ‖ ≤ Real.sqrt 2 * Real.sqrt |ξ| := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hzle
    have hsξ : 0 < Real.sqrt |ξ| := Real.sqrt_pos.2 hξp
    have hN : ‖∫ s : ℝ, ((β s : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((ξ * κ) * s ^ 2 + q * s : ℝ) : ℂ))‖ ≤
        3 / (Real.sqrt |ξ| * Real.sqrt κ_min) * (ε * K₁ * IG) := by
      refine hvdc.trans ?_
      rw [hsq]
      gcongr
    calc _ ≤ 3 / (Real.sqrt |ξ| * Real.sqrt κ_min) * (ε * K₁ * IG) *
          (Real.sqrt 2 * Real.sqrt |ξ|) := mul_le_mul hN hZle hZ.le (by positivity)
      _ = ε * (3 * K₁ * IG * Real.sqrt 2 / Real.sqrt κ_min) := by
          field_simp
      _ ≤ ε * C := mul_le_mul_of_nonneg_left hC2 hε
      _ = C * ε := by ring

/-- **W3c-3a step 4: the weighted factor is `O(ε |z|^{-1/2})`** (bounded weight, `p = 0` of
`norm_lamRayFactor_le_pow`). Only `|h| ≤ ε` and `|∂_λ h| ≤ ε` are used. -/
theorem norm_lamRayFactor_le {F κ_min κ_max : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ θ : ℝ),
      κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) →
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max →
      ∀ {hθ hθ' : ℝ → ℝ} {ε : ℝ}, (∀ x, HasDerivAt hθ (hθ' x) x) →
        (∀ x, |hθ x| ≤ ε) → (∀ x, |hθ' x| ≤ ε) → ∀ i : Fin 6,
        ‖lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ hθ i‖ ≤ C * ε / Real.sqrt ‖zParam F ξ‖ := by
  obtain ⟨C, hC, h⟩ := norm_lamRayFactor_le_pow hF hκmin hκle 0
  exact ⟨C, hC, fun a₁ a₂ b ξ e₁ e₂ θ hlo hhi hθ hθ' ε hd hb hb' i =>
    h a₁ a₂ b ξ e₁ e₂ θ hlo hhi hd (fun x => by simpa using hb x) (fun x => by simpa using hb' x)
      i⟩

private theorem one_add_sq_mul_exp_le {a t : ℝ} (ha : 0 < a) :
    (1 + t ^ 2) * Real.exp (-(2 * a) * t ^ 2) ≤ (1 + 1 / a) * Real.exp (-a * t ^ 2) := by
  have hp := pow_le_exp_mul 1 ha (sq_nonneg t)
  simp only [pow_one, Nat.cast_one] at hp
  have he1 : 1 ≤ Real.exp (a * t ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 + t ^ 2 ≤ (1 + 1 / a) * Real.exp (a * t ^ 2) := by nlinarith
  calc (1 + t ^ 2) * Real.exp (-(2 * a) * t ^ 2)
      ≤ (1 + 1 / a) * Real.exp (a * t ^ 2) * Real.exp (-(2 * a) * t ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (1 + 1 / a) * Real.exp (-a * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The exact factor `Φ_j` with its Gaussian kept:
`‖Φ_j‖ ≤ √(π/(κ_min |z|)) √K (1 + t²) e^{-F t²/(4κ_max)}`, `t = q / |z|`. -/
theorem norm_rayFactor_le {F κ_min κ_max a₁ a₂ b ξ e₁ e₂ θ : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hlo : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (hhi : bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) (j : Fin 6) :
    ‖rayFactor F a₁ a₂ b ξ e₁ e₂ θ j‖ ≤
      Real.sqrt (Real.pi / (κ_min * ‖zParam F ξ‖)) *
        Real.sqrt (4 + 8 * (κ_max / F) ^ 2 + 6) *
        ((1 + ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2) *
          Real.exp (-(F / (4 * κ_max)) *
            ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2)) := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  set zN := ‖zParam F ξ‖
  set tt := q / zN
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hlo
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκp hhi
  have hz : 0 < zN := norm_zParam_pos hF ξ
  unfold rayFactor
  rw [norm_mul]
  -- the Gaussian factor
  have hg2 := norm_sq_parabolicGaussFactor hF hκp ξ q 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, mul_one] at hg2
  have hX : ‖parabolicGaussFactor F κ ξ q 0‖ ≤
      Real.sqrt (Real.pi / (κ_min * zN)) * Real.exp (-(F / (4 * κ_max)) * tt ^ 2) := by
    have hX0 : 0 ≤ Real.sqrt (Real.pi / (κ_min * zN)) * Real.exp (-(F / (4 * κ_max)) * tt ^ 2) :=
      by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hX0 two_ne_zero).1 ?_
    rw [hg2, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have h1 : Real.pi / (κ * zN) ≤ Real.pi / (κ_min * zN) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith)
    have h2 : -(F * q ^ 2) / (2 * κ * zN ^ 2) ≤ ((2 : ℕ) : ℝ) * (-(F / (4 * κ_max)) * tt ^ 2) := by
      have htt : tt ^ 2 = q ^ 2 / zN ^ 2 := by simp only [tt]; rw [div_pow]
      rw [htt]
      have hq : 0 ≤ q ^ 2 / zN ^ 2 := by positivity
      have : F * q ^ 2 / (2 * κ * zN ^ 2) = F / (2 * κ) * (q ^ 2 / zN ^ 2) := by
        field_simp
      rw [neg_div, this]
      have hk : F / (2 * κ_max) ≤ F / (2 * κ) :=
        div_le_div_of_nonneg_left hF.le (by positivity) (by linarith)
      push_cast
      have h24 : 2 * (F / (4 * κ_max)) = F / (2 * κ_max) := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_right hk hq]
    exact mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by positivity)
  -- the ray vector
  have hR : ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ j‖ ≤
      Real.sqrt (4 + 8 * (κ_max / F) ^ 2 + 6) * (1 + tt ^ 2) := by
    have hn := normSq6_rayVec_le (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF hκmax ⟨hκp.le, hhi⟩
    have hj := norm_sq_apply_le_normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) j
    have hY0 : 0 ≤ Real.sqrt (4 + 8 * (κ_max / F) ^ 2 + 6) * (1 + tt ^ 2) := by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hY0 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine hj.trans (hn.trans ?_)
    gcongr
    nlinarith [sq_nonneg tt]
  calc ‖parabolicGaussFactor F κ ξ q 0‖ * ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ j‖
      ≤ (Real.sqrt (Real.pi / (κ_min * zN)) * Real.exp (-(F / (4 * κ_max)) * tt ^ 2)) *
          (Real.sqrt (4 + 8 * (κ_max / F) ^ 2 + 6) * (1 + tt ^ 2)) :=
        mul_le_mul hX hR (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **W3c-3a: the uniform order `-1` bound for the launch-speed-weighted frozen symbol,
polynomially growing weight.** For a weight `h(ω, λ)` with `|h|, |∂_λ h| ≤ ε (1 + λ²)^p`,
every entry of `lamSym h` is at most
`C ε / ⟨ζ⟩`, `⟨ζ⟩ = √(F² + ξ² + |η|²)`, with `C` uniform over the admissible bends
(it depends on `F`, `κ_min`, `κ_max`, `S`, `χ`, as the unweighted bound
`scatNormalOpSym_upper_bound` does). With `fourier_lamKernel` this is the symbol of
`lamKernel h`. Planner RULING 32: this uniform entry form is what W5 consumes for COLUMN 0;
columns 1-2 need the column-weighted form (W3c-3b). -/
theorem norm_lamSym_le_pow {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) (p : ℕ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ {h h' : ℝ → ℝ → ℝ → ℝ} {ε : ℝ},
        (∀ w₁ w₂ l : ℝ, HasDerivAt (h w₁ w₂) (h' w₁ w₂ l) l) →
        (∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        (∀ w₁ w₂ l : ℝ, |h' w₁ w₂ l| ≤ ε * (1 + l ^ 2) ^ p) →
        ∀ i j : Fin 6,
          ‖lamSym F a₁ a₂ b S χ ξ e₁ e₂ h i j‖ ≤
            C * ε / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  obtain ⟨C₁, hC₁, hΨ⟩ := norm_lamRayFactor_le_pow hF hκmin hκle p
  set Mχ : ℝ := Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1
  have hMχ : 0 < Mχ := by
    have : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    positivity
  set Kr : ℝ := 4 + 8 * (κ_max / F) ^ 2 + 6
  set a : ℝ := F / (4 * (2 * κ_max))
  have ha : 0 < a := by positivity
  set Cθ : ℝ := 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a)
  set K : ℝ := Mχ * C₁ * Real.sqrt (Real.pi / κ_min) * Real.sqrt Kr * (1 + 1 / a)
  have hK : 0 < K := by positivity
  refine ⟨K * Cθ, by positivity, fun a₁ a₂ b ξ e₁ e₂ hbend h h' ε hd hb hb' i j => ?_⟩
  have hε : 0 ≤ ε := by simpa using (abs_nonneg _).trans (hb 0 0 0)
  set zN := ‖zParam F ξ‖
  have hz : 0 < zN := norm_zParam_pos hF ξ
  set g : ℝ → ℝ := fun θ => K * ε * ((1 / zN) *
    Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2))
  have hgc : Continuous g := by simp only [g]; fun_prop
  have hpt : ∀ θ : ℝ, ‖((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      (starRingEnd ℂ (lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ (h (Real.cos θ) (Real.sin θ)) i) *
        rayFactor F a₁ a₂ b ξ e₁ e₂ θ j)‖ ≤ g θ := by
    intro θ
    set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
    set tt := (e₁ * Real.cos θ + e₂ * Real.sin θ) / zN
    obtain ⟨hlo, hhi⟩ := hbend θ
    have hchi := chiMoment_bounds hF hκmin hS hlo hhi hχ
    have hchi' : ‖((chiMoment F S χ κ : ℝ) : ℂ)‖ ≤ Mχ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hchi.1]; linarith [hchi.2]
    have hP := hΨ a₁ a₂ b ξ e₁ e₂ θ hlo hhi (hθ := h (Real.cos θ) (Real.sin θ))
      (hθ' := h' (Real.cos θ) (Real.sin θ)) (fun x => hd _ _ x) (fun x => hb _ _ x)
      (fun x => hb' _ _ x) i
    have hR := norm_rayFactor_le (ξ := ξ) (e₁ := e₁) (e₂ := e₂) (j := j) hF hκmin hlo hhi
    have hE := one_add_sq_mul_exp_le (t := tt) ha
    have h2a : -(F / (4 * κ_max)) = -(2 * a) := by simp only [a]; field_simp
    rw [h2a] at hR
    have hsq : Real.sqrt (Real.pi / (κ_min * zN)) = Real.sqrt (Real.pi / κ_min) / Real.sqrt zN := by
      rw [← Real.sqrt_div' _ hz.le, div_div]
    rw [hsq] at hR
    have hZ : 0 < Real.sqrt zN := Real.sqrt_pos.2 hz
    have hzz : Real.sqrt zN * Real.sqrt zN = zN := Real.mul_self_sqrt hz.le
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖((chiMoment F S χ κ : ℝ) : ℂ)‖ *
          (‖lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ (h (Real.cos θ) (Real.sin θ)) i‖ *
            ‖rayFactor F a₁ a₂ b ξ e₁ e₂ θ j‖)
        ≤ Mχ * (C₁ * ε / Real.sqrt zN *
            (Real.sqrt (Real.pi / κ_min) / Real.sqrt zN * Real.sqrt Kr *
              ((1 + tt ^ 2) * Real.exp (-(2 * a) * tt ^ 2)))) := by
          gcongr
      _ ≤ Mχ * (C₁ * ε / Real.sqrt zN *
            (Real.sqrt (Real.pi / κ_min) / Real.sqrt zN * Real.sqrt Kr *
              ((1 + 1 / a) * Real.exp (-a * tt ^ 2)))) := by
          gcongr
      _ = g θ := by
          simp only [g, K, tt]
          field_simp
          rw [show Real.sqrt zN ^ 2 = zN by rw [sq, hzz]]
          ring
  have hθ := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun θ => ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      (starRingEnd ℂ (lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ (h (Real.cos θ) (Real.sin θ)) i) *
        rayFactor F a₁ a₂ b ξ e₁ e₂ θ j))
    (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (.of_forall fun θ _ => hpt θ)
    (hgc.intervalIntegrable (μ := volume) _ _)
  unfold lamSym
  refine hθ.trans ?_
  have hint := integral_exp_neg_linear_sq_le (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF
    (by positivity : 0 < 2 * κ_max)
  simp only [g]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  calc K * ε * (1 / zN * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2))
      ≤ K * ε * (Cθ / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) := by
        gcongr
    _ = K * Cθ * ε / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by ring

/-- **W3c-3a: the uniform order `-1` bound** for a bounded weight (`p = 0` of
`norm_lamSym_le_pow`): `|h|, |∂_λ h| ≤ ε` give `‖lamSym h‖ ≤ C ε / ⟨ζ⟩`. -/
theorem norm_lamSym_le {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hκle : κ_min ≤ κ_max) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ {h h' : ℝ → ℝ → ℝ → ℝ} {ε : ℝ},
        (∀ w₁ w₂ l : ℝ, HasDerivAt (h w₁ w₂) (h' w₁ w₂ l) l) →
        (∀ w₁ w₂ l : ℝ, |h w₁ w₂ l| ≤ ε) → (∀ w₁ w₂ l : ℝ, |h' w₁ w₂ l| ≤ ε) →
        ∀ i j : Fin 6,
          ‖lamSym F a₁ a₂ b S χ ξ e₁ e₂ h i j‖ ≤
            C * ε / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  obtain ⟨C, hC, H⟩ := norm_lamSym_le_pow hF hκmin hκle hS hχ 0
  exact ⟨C, hC, fun a₁ a₂ b ξ e₁ e₂ hbend h h' ε hd hb hb' i j =>
    H a₁ a₂ b ξ e₁ e₂ hbend hd (fun w₁ w₂ l => by simpa using hb w₁ w₂ l)
      (fun w₁ w₂ l => by simpa using hb' w₁ w₂ l) i j⟩

/-- **Consistency (`h ≡ 1`)**: the weighted factor with the unit weight is the exact factor. -/
theorem lamRayFactor_one {F a₁ a₂ b ξ e₁ e₂ θ : ℝ} (hF : 0 < F)
    (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (i : Fin 6) :
    lamRayFactor F a₁ a₂ b ξ e₁ e₂ θ (fun _ => 1) i = rayFactor F a₁ a₂ b ξ e₁ e₂ θ i := by
  unfold lamRayFactor rayFactor
  simp only [Complex.ofReal_one, one_mul]
  exact integral_parabolicTensorVec_mul_gauss (e₁ := e₁) (e₂ := e₂) hF hκ i

end MathlibExt.Analysis.Scattering.WeightedFrozenLambda3D





