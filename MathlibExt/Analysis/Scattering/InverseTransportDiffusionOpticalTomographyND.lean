/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Diffusion optical tomography in `ℝⁿ`: Liouville reduction and Arridge–Lionheart

Classical (`C²`) diffusion model on `ℝⁿ`, coordinate derivatives `pd`, `lap`:
`-∇·(D ∇Φ) + μ_a Φ = q`, frequency domain `μ_a ↦ μ_a + iω/c`.

## Main results

* `diffOp_eq_mul_schOp`: Liouville reduction. With `D = S²`, `u = S Φ`,
  `-∇·(D∇Φ) + MΦ = S (-Δu + Q u)`, `Q = ΔS/S + M/S²` (any `RCLike` field).
* `diffOp_transfer`, `exterior_data_eq`: Arridge–Lionheart transfer. Equal `Q`, sources where
  `S₁ = S₂` ⇒ `(S₁/S₂) Φ₁` solves the second model, with the same values and fluxes `D ∂ᵢΦ` on any
  open set where `S₁ = S₂`.
* `exists_alPair`, `dc_nonidentifiability`: DC non-identifiability. Around `(1, μ)` (`μ > 0`)
  and any ball there is `(S², μ₂)`, `S` a bump perturbation (`S ≥ 1`, `S(c) ≠ 1`, `S = 1` off the
  ball), `μ₂ ≥ 0`, with the same `Q` and identical exterior data for all sources off the ball.
* `freq_diffOp_eq`, `freq_separation`, `inv_D_eq`, `mu_eq`, `inv_D_eq_two_freq`: at any single
  `ω ≠ 0` the complex potential `Q_ω` determines `(D, μ_a)` with explicit formulas.
* `inv_D_logStability`: `|1/D₁ - 1/D₂| ≤ (|c|/|ω|) C (log(1/δ))^(-α)` from the NAMED
  hypothesis `LogStablePot` (log stability of `Q_ω`, not proved here).
* `inverseTransportDiffusionOpticalTomographyND`: assembly.

## Scope

Not proved here: uniqueness of `Q` from the boundary Dirichlet-to-Neumann map (Sylvester–Uhlmann),
the log-stability estimate itself (taken as `LogStablePot`), bounded domains / weak solutions /
boundary traces (measurements are fields and fluxes on an open exterior set), transport (RTE) to
diffusion limit, stability of `μ_a` (needs `C²` control of `D`).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND

open Complex

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Coordinate partial derivative `∂ᵢ f`. -/
def pd (i : Fin n) (f : E n → 𝕜) (x : E n) : 𝕜 :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Coordinate Laplacian `Δ f = ∑ᵢ ∂ᵢ∂ᵢ f`. -/
def lap (f : E n → 𝕜) (x : E n) : 𝕜 := ∑ i, pd i (pd i f) x

/-- Diffusion operator `-∇·(D ∇Φ) + M Φ`. -/
def diffOp (D M Φ : E n → 𝕜) (x : E n) : 𝕜 :=
  -∑ i, pd i (fun y => D y * pd i Φ y) x + M x * Φ x

/-- Schrödinger operator `-Δ u + Q u`. -/
def schOp (Q u : E n → 𝕜) (x : E n) : 𝕜 := -lap u x + Q x * u x

/-- Liouville potential `Q = Δ S / S + M / S²` (with `D = S²`). -/
def liouvillePot (S M : E n → 𝕜) (x : E n) : 𝕜 := lap S x / S x + M x / S x ^ 2

theorem pd_mul {f g : E n → 𝕜} {x : E n} (i : Fin n) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = f x * pd i g x + g x * pd i f x := by
  simp only [pd, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]

theorem pd_sub {f g : E n → 𝕜} {x : E n} (i : Fin n) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp only [pd, fderiv_fun_sub hf hg, sub_apply]

theorem contDiff_pd {f : E n → 𝕜} {k : ℕ} (i : Fin n) (hf : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (pd i f) :=
  (hf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const

theorem differentiable_of_contDiff_two {f : E n → 𝕜} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f :=
  hf.differentiable (by norm_num)

theorem differentiable_pd {f : E n → 𝕜} (i : Fin n) (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (pd i f) :=
  (contDiff_pd (k := 1) i (hf.of_le (by norm_num))).differentiable (by norm_num)

/-- **Liouville reduction.** With `D = S²`, `u = S Φ` and `Q = Δ S / S + M / S²`,
`-∇·(D ∇Φ) + M Φ = S · (-Δ u + Q u)` pointwise. -/
theorem diffOp_eq_mul_schOp {S M Φ : E n → 𝕜} (hS : ContDiff ℝ 2 S) (hΦ : ContDiff ℝ 2 Φ)
    (hS0 : ∀ x, S x ≠ 0) (x : E n) :
    diffOp (fun y => S y ^ 2) M Φ x =
      S x * schOp (liouvillePot S M) (fun y => S y * Φ y) x := by
  have hu : ContDiff ℝ 2 (fun y => S y * Φ y) := hS.mul hΦ
  have dS := differentiable_of_contDiff_two hS
  have dΦ := differentiable_of_contDiff_two hΦ
  have du := differentiable_of_contDiff_two hu
  have key : ∀ i, pd i (fun y => S y ^ 2 * pd i Φ y) x =
      S x * pd i (pd i (fun y => S y * Φ y)) x - S x * Φ x * pd i (pd i S) x := by
    intro i
    have h1 : (fun y => S y ^ 2 * pd i Φ y) = fun y =>
        S y * pd i (fun y => S y * Φ y) y - S y * Φ y * pd i S y := by
      funext y
      rw [pd_mul i (dS y) (dΦ y)]
      ring
    have a : DifferentiableAt ℝ (fun y => S y * pd i (fun y => S y * Φ y) y) x :=
      (dS x).mul (differentiable_pd i hu x)
    have b : DifferentiableAt ℝ (fun y => S y * Φ y * pd i S y) x :=
      ((dS x).mul (dΦ x)).mul (differentiable_pd i hS x)
    rw [h1, pd_sub i a b, pd_mul i (dS x) (differentiable_pd i hu x),
      pd_mul (f := fun y => S y * Φ y) i ((dS x).mul (dΦ x)) (differentiable_pd i hS x)]
    have h2 : pd i (fun y => S y * Φ y) x = S x * pd i Φ x + Φ x * pd i S x :=
      pd_mul i (dS x) (dΦ x)
    rw [h2]
    ring
  simp only [diffOp, schOp, liouvillePot, lap, key, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have := hS0 x
  field_simp
  ring

/-- **Arridge–Lionheart transfer.** If two diffusion models share the Liouville potential `Q`
and the source `q` vanishes wherever `S₁ ≠ S₂`, then `Φ₂ = (S₁ / S₂) Φ₁` solves the second
model with the same source. -/
theorem diffOp_transfer {S₁ S₂ M₁ M₂ q Φ₁ : E n → 𝕜} (hS₁ : ContDiff ℝ 2 S₁)
    (hS₂ : ContDiff ℝ 2 S₂) (h₁ : ∀ x, S₁ x ≠ 0) (h₂ : ∀ x, S₂ x ≠ 0)
    (hΦ : ContDiff ℝ 2 Φ₁) (hQ : liouvillePot S₁ M₁ = liouvillePot S₂ M₂)
    (hq : ∀ x, S₁ x ≠ S₂ x → q x = 0)
    (hsol : ∀ x, diffOp (fun y => S₁ y ^ 2) M₁ Φ₁ x = q x) (x : E n) :
    diffOp (fun y => S₂ y ^ 2) M₂ (fun y => S₁ y / S₂ y * Φ₁ y) x = q x := by
  have hΦ₂ : ContDiff ℝ 2 (fun y => S₁ y / S₂ y * Φ₁ y) := by
    simp_rw [div_eq_mul_inv]
    exact (hS₁.mul (hS₂.inv h₂)).mul hΦ
  have hu : (fun y => S₂ y * (S₁ y / S₂ y * Φ₁ y)) = fun y => S₁ y * Φ₁ y := by
    funext y
    have := h₂ y
    field_simp
  rw [diffOp_eq_mul_schOp hS₂ hΦ₂ h₂, hu, ← hQ]
  have e := hsol x
  rw [diffOp_eq_mul_schOp hS₁ hΦ h₁] at e
  by_cases h : S₁ x = S₂ x
  · rw [← h, e]
  · rw [hq x h] at e ⊢
    rcases mul_eq_zero.1 e with h' | h'
    · exact absurd h' (h₁ x)
    · rw [h', mul_zero]

/-- On an open set where `S₁ = S₂`, the transferred field has the same value and the same
flux `D ∂ᵢ Φ`: exterior measurements cannot tell the two models apart. -/
theorem exterior_data_eq {S₁ S₂ Φ₁ : E n → 𝕜} {U : Set (E n)} (hU : IsOpen U)
    (hS : ∀ y ∈ U, S₁ y = S₂ y) (h₂ : ∀ x, S₂ x ≠ 0) {x : E n} (hx : x ∈ U) (i : Fin n) :
    S₁ x / S₂ x * Φ₁ x = Φ₁ x ∧
      S₂ x ^ 2 * pd i (fun y => S₁ y / S₂ y * Φ₁ y) x = S₁ x ^ 2 * pd i Φ₁ x := by
  have hev : (fun y => S₁ y / S₂ y * Φ₁ y) =ᶠ[nhds x] Φ₁ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hS y hy, div_self (h₂ y), one_mul]
  refine ⟨by rw [hS x hx, div_self (h₂ x), one_mul], ?_⟩
  simp only [pd, hev.fderiv_eq, hS x hx]

/-! ### The DC obstruction: an explicit Arridge–Lionheart pair -/

/-- Arridge–Lionheart absorption `μ₂ = S² μ - S ΔS`, which keeps `Q = μ`. -/
def alAbsorption (S : E n → ℝ) (μ : ℝ) (x : E n) : ℝ := S x ^ 2 * μ - S x * lap S x

theorem liouvillePot_alAbsorption {S : E n → ℝ} (μ : ℝ) (hS0 : ∀ x, S x ≠ 0) :
    liouvillePot S (alAbsorption S μ) = fun _ => μ := by
  funext x
  have := hS0 x
  simp only [liouvillePot, alAbsorption]
  field_simp
  ring

theorem pd_const (i : Fin n) (a : 𝕜) : pd i (fun _ : E n => a) = fun _ => 0 := by
  funext x
  simp [pd]

theorem liouvillePot_one (μ : ℝ) :
    liouvillePot (fun _ : E n => (1 : ℝ)) (fun _ => μ) = fun _ => μ := by
  funext x
  simp [liouvillePot, lap, pd_const]

theorem pd_const_add_mul {ψ : E n → 𝕜} (hψ : Differentiable ℝ ψ) (i : Fin n) (a ε : 𝕜) :
    pd i (fun y => a + ε * ψ y) = fun y => ε * pd i ψ y := by
  funext y
  simp only [pd, fderiv_const_add, fderiv_const_mul (hψ y), smul_apply, smul_eq_mul]

theorem lap_const_add_mul {ψ : E n → 𝕜} (hψ : ContDiff ℝ 2 ψ) (a ε : 𝕜) (x : E n) :
    lap (fun y => a + ε * ψ y) x = ε * lap ψ x := by
  simp only [lap, pd_const_add_mul (differentiable_of_contDiff_two hψ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using congrFun (pd_const_add_mul (differentiable_pd i hψ) i 0 ε) x

theorem continuous_lap {ψ : E n → 𝕜} (hψ : ContDiff ℝ 2 ψ) : Continuous (lap ψ) := by
  have h : ∀ i : Fin n, Continuous (pd i (pd i ψ)) := fun i =>
    (contDiff_pd (k := 0) i ((contDiff_pd (k := 1) i (hψ.of_le (by norm_num))).of_le
      (by norm_num))).continuous
  have e : lap ψ = fun x => ∑ i, pd i (pd i ψ) x := rfl
  rw [e]
  exact continuous_finsetSum Finset.univ fun i _ => h i

theorem lap_eq_zero_of_notMem_tsupport {ψ : E n → 𝕜} {x : E n} (hx : x ∉ tsupport ψ) :
    lap ψ x = 0 := by
  refine Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport fun h => hx ?_
  exact tsupport_fderiv_apply_subset ℝ _ (tsupport_fderiv_apply_subset ℝ _ h)

/-- **Arridge–Lionheart non-identifiability at DC.** For the homogeneous background
`(D, μ_a) = (1, μ)` and any ball `B(c, r)`, there is `D₂ = S²` with `S ≥ 1`, `S(c) ≠ 1`,
`S = 1` off `B(c, r)`, and absorption `μ₂ = alAbsorption S μ ≥ 0` (equal to `μ` off the closed
ball) with the SAME Liouville potential `Q = μ`. -/
theorem exists_alPair (μ : ℝ) (hμ : 0 < μ) (c : E n) {r : ℝ} (hr : 0 < r) :
    ∃ S : E n → ℝ, ContDiff ℝ 2 S ∧ (∀ x, 1 ≤ S x) ∧ S c ≠ 1 ∧
      (∀ x, r ≤ dist x c → S x = 1) ∧ (∀ x, 0 ≤ alAbsorption S μ x) ∧
      (∀ x, r < dist x c → alAbsorption S μ x = μ) ∧
      liouvillePot S (alAbsorption S μ) = liouvillePot (fun _ => 1) (fun _ => μ) := by
  let ψ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  have hψ : ContDiff ℝ 2 ψ := ψ.contDiff
  have hsupp : tsupport ψ = Metric.closedBall c r := ψ.tsupport_eq
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    (continuous_lap hψ).continuousOn
  set C := max C₀ 0
  have hC : ∀ y, |lap (⇑ψ) y| ≤ C := by
    intro y
    by_cases hy : y ∈ Metric.closedBall c r
    · exact (Real.norm_eq_abs _ ▸ hC₀ y hy).trans (le_max_left _ _)
    · rw [lap_eq_zero_of_notMem_tsupport (hsupp ▸ hy), abs_zero]
      exact le_max_right _ _
  have hC0 : 0 ≤ C := le_max_right _ _
  set ε := μ / (C + 1)
  have hε : 0 < ε := by positivity
  have hεC : ε * C ≤ μ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hlap : ∀ y, lap (fun y => 1 + ε * ψ y) y = ε * lap (⇑ψ) y :=
    fun y => lap_const_add_mul hψ 1 ε y
  have hS1 : ∀ y, 1 ≤ 1 + ε * ψ y := fun y => by nlinarith [ψ.nonneg' y]
  refine ⟨fun y => 1 + ε * ψ y, contDiff_const.add (contDiff_const.mul hψ), hS1, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), mul_one]
    linarith
  · intro x hx
    simp [ψ.zero_of_le_dist hx]
  · intro x
    simp only [alAbsorption, hlap]
    have h1 := hS1 x
    have h2 : ε * lap (⇑ψ) x ≤ ε * C :=
      mul_le_mul_of_nonneg_left (le_of_abs_le (hC x)) hε.le
    have h3 : 0 ≤ (1 + ε * ψ x) * μ - ε * lap (⇑ψ) x := by nlinarith
    have e : (1 + ε * ψ x) ^ 2 * μ - (1 + ε * ψ x) * (ε * lap (⇑ψ) x) =
        (1 + ε * ψ x) * ((1 + ε * ψ x) * μ - ε * lap (⇑ψ) x) := by ring
    rw [e]
    exact mul_nonneg (by linarith) h3
  · intro x hx
    have h0 : ψ x = 0 := ψ.zero_of_le_dist hx.le
    have hl : lap (⇑ψ) x = 0 := lap_eq_zero_of_notMem_tsupport (by
      rw [hsupp, Metric.mem_closedBall, not_le]; exact hx)
    simp [alAbsorption, hlap, h0, hl]
  · rw [liouvillePot_alAbsorption μ fun x => (by linarith [hS1 x]), liouvillePot_one]

/-- The DC pair is indistinguishable: every DC field `Φ` of the background `(1, μ)` with source
`q` vanishing in `B(c, r)` gives a field `Φ / S` of `(S², alAbsorption S μ)` with the same source,
and outside the closed ball the two fields and their fluxes coincide. -/
theorem dc_nonidentifiability (μ : ℝ) (hμ : 0 < μ) (c : E n) {r : ℝ} (hr : 0 < r) :
    ∃ S : E n → ℝ, ContDiff ℝ 2 S ∧ (∀ x, 1 ≤ S x) ∧ S c ≠ 1 ∧
      (∀ x, r ≤ dist x c → S x = 1) ∧ (∀ x, 0 ≤ alAbsorption S μ x) ∧
      ∀ q Φ : E n → ℝ, ContDiff ℝ 2 Φ → (∀ y, dist y c < r → q y = 0) →
        (∀ x, diffOp (fun _ => 1) (fun _ => μ) Φ x = q x) →
        (∀ x, diffOp (fun y => S y ^ 2) (alAbsorption S μ) (fun y => Φ y / S y) x = q x) ∧
        ∀ x, r < dist x c → Φ x / S x = Φ x ∧
          ∀ i, S x ^ 2 * pd i (fun y => Φ y / S y) x = pd i Φ x := by
  obtain ⟨S, hS, hS1, hSc, hSout, hμ₂, -, hQ⟩ := exists_alPair μ hμ c hr
  have hS0 : ∀ x, S x ≠ 0 := fun x => by linarith [hS1 x]
  refine ⟨S, hS, hS1, hSc, hSout, hμ₂, fun q Φ hΦ hq hsol => ⟨fun x => ?_, fun x hx => ?_⟩⟩
  · have e := diffOp_transfer (S₁ := fun _ => (1 : ℝ)) (M₁ := fun _ => μ) contDiff_const hS
      (fun _ => one_ne_zero) hS0 hΦ hQ.symm (fun y hy => hq y (by
        by_contra h
        exact hy (hSout y (not_lt.1 h)).symm)) (fun y => by simpa using hsol y) x
    have hf : (fun y => Φ y / S y) = fun y => (1 : ℝ) / S y * Φ y := by funext y; ring
    rw [hf]
    exact e
  · have hU : IsOpen {y : E n | r < dist y c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hS' : ∀ y ∈ {y : E n | r < dist y c}, (fun _ => (1 : ℝ)) y = S y :=
      fun y hy => (hSout y (le_of_lt hy)).symm
    have h := fun i => exterior_data_eq (Φ₁ := Φ) hU hS' hS0 (x := x) hx i
    have hf : (fun y => Φ y / S y) = fun y => (1 : ℝ) / S y * Φ y := by funext y; ring
    refine ⟨by simp [hSout x hx.le], fun i => ?_⟩
    rw [hf]
    simpa using (h i).2

/-! ### Frequency domain: separation of `(D, μ_a)` -/

theorem pd_ofReal {f : E n → ℝ} {x : E n} (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => (f y : ℂ)) x = ((pd i f x : ℝ) : ℂ) := by
  have h := (ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [pd]
  rw [show (fun y => (f y : ℂ)) = ofRealCLM ∘ f from rfl, h]
  rfl

theorem lap_ofReal {f : E n → ℝ} (hf : ContDiff ℝ 2 f) (x : E n) :
    lap (fun y => (f y : ℂ)) x = ((lap f x : ℝ) : ℂ) := by
  have h1 : ∀ i, pd i (fun y => (f y : ℂ)) = fun y => ((pd i f y : ℝ) : ℂ) := fun i =>
    funext fun y => pd_ofReal i (differentiable_of_contDiff_two hf y)
  simp only [lap, h1, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => pd_ofReal i (differentiable_pd i hf x)

/-- Frequency-domain Liouville potential for real `D > 0` and `μ_a`, modulation frequency `ω`
and light speed `c`: `Q_ω = Δ√D / √D + μ_a / D + i ω / (c D)`. -/
def freqPot (ω c : ℝ) (D μ : E n → ℝ) (x : E n) : ℂ :=
  Complex.ofReal (lap (fun y => √(D y)) x / √(D x) + μ x / D x) +
    I * Complex.ofReal (ω / (c * D x))

/-- **Frequency-domain Liouville reduction.** For `-∇·(D∇Φ) + (μ_a + iω/c)Φ`, with
`u = √D Φ` the operator equals `√D · (-Δu + Q_ω u)`. -/
theorem freq_diffOp_eq {D μ : E n → ℝ} {Φ : E n → ℂ} (ω c : ℝ) (hD : ContDiff ℝ 2 D)
    (hD0 : ∀ x, 0 < D x) (hΦ : ContDiff ℝ 2 Φ) (x : E n) :
    diffOp (fun y => (D y : ℂ)) (fun y => (μ y : ℂ) + I * (ω / c)) Φ x =
      (√(D x) : ℂ) * schOp (freqPot ω c D μ) (fun y => (√(D y) : ℂ) * Φ y) x := by
  have hs : ContDiff ℝ 2 (fun y => √(D y)) := hD.sqrt fun y => (hD0 y).ne'
  have hS : ContDiff ℝ 2 (fun y => (√(D y) : ℂ)) := ofRealCLM.contDiff.comp hs
  have hS0 : ∀ y, (√(D y) : ℂ) ≠ 0 := fun y =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hD0 y)).ne'
  have hsq : (fun y => (D y : ℂ)) = fun y => (√(D y) : ℂ) ^ 2 := by
    funext y
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hD0 y).le]
  have hQ : liouvillePot (fun y => (√(D y) : ℂ)) (fun y => (μ y : ℂ) + I * (ω / c)) =
      freqPot ω c D μ := by
    funext y
    have h1 := (Real.sqrt_pos.2 (hD0 y)).ne'
    have h2 := (hD0 y).ne'
    have h3 : (√(D y) : ℂ) ^ 2 = (D y : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hD0 y).le]
    simp only [liouvillePot, freqPot, lap_ofReal hs y, h3]
    simp only [add_div, mul_div_assoc, div_div, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_mul]
    ring
  rw [hsq, diffOp_eq_mul_schOp hS hΦ hS0, hQ]

theorem freqPot_im {ω c : ℝ} {D μ : E n → ℝ} (x : E n) :
    (freqPot ω c D μ x).im = ω / (c * D x) := by
  simp only [freqPot, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re]
  ring

theorem freqPot_re {ω c : ℝ} {D μ : E n → ℝ} (x : E n) :
    (freqPot ω c D μ x).re = lap (fun y => √(D y)) x / √(D x) + μ x / D x := by
  simp only [freqPot, Complex.add_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re]
  ring

/-- **Explicit reconstruction from one frequency `ω ≠ 0`:** `1/D = c · Im Q_ω / ω`. -/
theorem inv_D_eq {ω c : ℝ} (hω : ω ≠ 0) (hc : c ≠ 0) {D μ : E n → ℝ} (hD0 : ∀ x, 0 < D x)
    (x : E n) :
    (D x)⁻¹ = c * (freqPot ω c D μ x).im / ω := by
  rw [freqPot_im]
  have := (hD0 x).ne'
  field_simp

/-- **Explicit reconstruction of the absorption:** `μ_a = D (Re Q_ω - Δ√D / √D)`. -/
theorem mu_eq {ω c : ℝ} {D μ : E n → ℝ} (hD0 : ∀ x, 0 < D x) (x : E n) :
    μ x = D x * ((freqPot ω c D μ x).re - lap (fun y => √(D y)) x / √(D x)) := by
  rw [freqPot_re]
  have := (hD0 x).ne'
  field_simp
  ring

/-- **Frequency-domain separation.** At any single modulation frequency `ω ≠ 0`, the complex
Liouville potential `Q_ω` determines both `D` and `μ_a` (real coefficients): the DC obstruction
disappears. -/
theorem freq_separation {ω c : ℝ} (hω : ω ≠ 0) (hc : c ≠ 0) {D₁ D₂ μ₁ μ₂ : E n → ℝ}
    (hD₁ : ∀ x, 0 < D₁ x) (hD₂ : ∀ x, 0 < D₂ x)
    (h : freqPot ω c D₁ μ₁ = freqPot ω c D₂ μ₂) : D₁ = D₂ ∧ μ₁ = μ₂ := by
  have hD : D₁ = D₂ := by
    funext x
    have e₁ := inv_D_eq hω hc (μ := μ₁) hD₁ x
    have e₂ := inv_D_eq hω hc (μ := μ₂) hD₂ x
    rw [h] at e₁
    exact inv_injective (e₁.trans e₂.symm)
  subst hD
  refine ⟨rfl, funext fun x => ?_⟩
  rw [mu_eq (ω := ω) (c := c) (μ := μ₁) hD₁ x,
    mu_eq (ω := ω) (c := c) (μ := μ₂) hD₁ x, h]

/-- Two-frequency differencing (no realness needed): `1/D = c (Q_{ω₁} - Q_{ω₂}) / (i(ω₁-ω₂))`. -/
theorem inv_D_eq_two_freq {ω₁ ω₂ c : ℝ} (hω : ω₁ ≠ ω₂) (hc : c ≠ 0) {D μ : E n → ℝ}
    (hD0 : ∀ x, 0 < D x) (x : E n) :
    ((D x)⁻¹ : ℂ) = c * (freqPot ω₁ c D μ x - freqPot ω₂ c D μ x) / (I * (ω₁ - ω₂)) := by
  have h1 : (D x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hD0 x).ne'
  have h2 : ((ω₁ : ℂ) - ω₂) ≠ 0 := sub_ne_zero.2 (Complex.ofReal_injective.ne hω)
  have h3 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  simp only [freqPot]
  push_cast
  field_simp
  ring_nf

/-! ### Logarithmic stability from a named hypothesis -/

/-- **Named hypothesis (not proved here):** logarithmic stability of the Schrödinger potential,
`‖Q₁ - Q₂‖_∞ ≤ C (log (1/δ))^(-α)` for boundary data at distance `δ` (Alessandrini type). -/
def LogStablePot (Q₁ Q₂ : E n → ℂ) (C α δ : ℝ) : Prop :=
  ∀ x, ‖Q₁ x - Q₂ x‖ ≤ C * Real.log (1 / δ) ^ (-α)

/-- **Log stability of the diffusion coefficient** at one frequency `ω ≠ 0`, from the named
hypothesis `LogStablePot`: `|1/D₁ - 1/D₂| ≤ (|c| / |ω|) C (log (1/δ))^(-α)`. -/
theorem inv_D_logStability {ω c C α δ : ℝ} (hω : ω ≠ 0) (hc : c ≠ 0) {D₁ D₂ μ₁ μ₂ : E n → ℝ}
    (hD₁ : ∀ x, 0 < D₁ x) (hD₂ : ∀ x, 0 < D₂ x)
    (h : LogStablePot (freqPot ω c D₁ μ₁) (freqPot ω c D₂ μ₂) C α δ) (x : E n) :
    |(D₁ x)⁻¹ - (D₂ x)⁻¹| ≤ |c| / |ω| * (C * Real.log (1 / δ) ^ (-α)) := by
  rw [inv_D_eq hω hc (μ := μ₁) hD₁ x, inv_D_eq hω hc (μ := μ₂) hD₂ x, mul_div_assoc,
    mul_div_assoc, ← mul_sub, ← sub_div, abs_mul, abs_div, mul_div_assoc']
  rw [div_mul_eq_mul_div, mul_comm |c| _]
  rw [div_le_div_iff_of_pos_right (abs_pos.2 hω)]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (h x)

/-! ### Assembly -/

/-- **Diffusion optical tomography in `ℝⁿ` (honest scope).**
1. DC (`ω = 0`) is non-identifiable: around the background `(1, μ)` there is a different
   `(S², μ₂)`, equal to the background off any prescribed ball, with `μ₂ ≥ 0`, the same `Q`, and
   identical exterior fields and fluxes for every source supported off the ball.
2. At any single frequency `ω ≠ 0`, `Q_ω` determines `(D, μ_a)`, and in particular separates
   that DC pair. -/
theorem inverseTransportDiffusionOpticalTomographyND (μ : ℝ) (hμ : 0 < μ) (c₀ : E n) {r : ℝ}
    (hr : 0 < r) :
    (∃ S : E n → ℝ, ContDiff ℝ 2 S ∧ (∀ x, 1 ≤ S x) ∧ S c₀ ≠ 1 ∧
      (∀ x, r ≤ dist x c₀ → S x = 1) ∧ (∀ x, 0 ≤ alAbsorption S μ x) ∧
      (∀ q Φ : E n → ℝ, ContDiff ℝ 2 Φ → (∀ y, dist y c₀ < r → q y = 0) →
        (∀ x, diffOp (fun _ => 1) (fun _ => μ) Φ x = q x) →
        (∀ x, diffOp (fun y => S y ^ 2) (alAbsorption S μ) (fun y => Φ y / S y) x = q x) ∧
        ∀ x, r < dist x c₀ → Φ x / S x = Φ x ∧
          ∀ i, S x ^ 2 * pd i (fun y => Φ y / S y) x = pd i Φ x) ∧
      ∀ ω c : ℝ, ω ≠ 0 → c ≠ 0 →
        freqPot ω c (fun y => S y ^ 2) (alAbsorption S μ) ≠
          freqPot ω c (fun _ => 1) (fun _ => μ)) ∧
    (∀ ω c : ℝ, ω ≠ 0 → c ≠ 0 → ∀ D₁ D₂ μ₁ μ₂ : E n → ℝ, (∀ x, 0 < D₁ x) →
      (∀ x, 0 < D₂ x) → freqPot ω c D₁ μ₁ = freqPot ω c D₂ μ₂ → D₁ = D₂ ∧ μ₁ = μ₂) := by
  refine ⟨?_, fun ω c hω hc D₁ D₂ μ₁ μ₂ h₁ h₂ h => freq_separation hω hc h₁ h₂ h⟩
  obtain ⟨S, hS, hS1, hSc, hSout, hμ₂, hdc⟩ := dc_nonidentifiability μ hμ c₀ hr
  refine ⟨S, hS, hS1, hSc, hSout, hμ₂, hdc, fun ω c hω hc h => hSc ?_⟩
  have hD := congrFun (freq_separation hω hc (fun x => by nlinarith [hS1 x])
    (fun _ => one_pos) h).1 c₀
  nlinarith [hS1 c₀]

end MathlibExt.Analysis.Scattering.InverseTransportDiffusionOpticalTomographyND
