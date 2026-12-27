/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D

/-!
# Gauge-Free Diffeomorphism-Quotient 3D Disjoint-Patch Boundary Rigidity & Saint-Venant Stability

Rung 3 of `BDRY-RIGIDITY-3D-PARTIAL`: removes the solenoidal gauge-fixing hypothesis
(`IsDivFreeAniso3D`) from Rung 2 (`DisjointPatchBoundaryRigidityStability3D`) via the 4th-order
**solenoidal Saint-Venant / linearized curvature compatibility operator** `saintVenantSol3D`:

$$(D_{\mathrm{SV}} h)_{ij}
  := \Delta^2 h_{ij}
   - \partial_i \Delta (\operatorname{div} h)_j
   - \partial_j \Delta (\operatorname{div} h)_i
   + \partial_i \partial_j (\operatorname{div}\operatorname{div} h).$$

1. **Exact Fourier Symbol, Automatic Solenoidality & Transverse Slice Identity (`Section 1`):**
   - `svFourierProj3D_isSymm` & `svFourierProj3D_solenoidal`: proves `svFourierProj3D ζ M` is
     symmetric whenever `M` is symmetric and satisfies `∑_j svFourierProj3D ζ M i j * ζ_j = 0`
     **identically** for every matrix `M` (zero gauge assumption!).
   - `quadFormC_svFourierProj3D_orth`: proves that whenever `⟪ζ, θ⟫ = 0`, all three longitudinal
     terms vanish, leaving `quadFormC (svFourierProj3D ζ M) θ θ = (‖ζ‖⁴ : ℂ) * quadFormC M θ θ`!
   - `fourier_saintVenantSol3D_eq`: proves `𝓕 (saintVenantSol3D h · i j) ζ = (2π)⁴ ·
     svFourierProj3D ζ (𝓕 h ζ) i j` for every `C⁴` tensor `h` supported in `closedBall 0 R_0`.
2. **Pointwise Diffeomorphism Gauge Annihilation & Gauge-Quotient Decomposition (`Section 2`):**
   - `symGrad3D`: linearized diffeomorphism gauge `(d^s v)_{ij} = (1/2)(∂_i v_j + ∂_j v_i)`.
   - `saintVenantSol3D_symGrad3D_eq_zero`: proves `saintVenantSol3D (symGrad3D v) z = 0`
     **pointwise on all of `ℝ³`** for every `C⁵` vector field `v : R3 → R3` (even without compact
     support)!
   - `fourier_gauge_quotient_characterization_3D` & `saintVenantSol3D_eq_biharmonic_of_divFree`:
     proves the exact Helmholtz–Sharafutdinov Fourier decomposition
     `M_{ij} = (ζ_i W_j + ζ_j W_i) + ‖ζ‖⁻⁴ svFourierProj3D ζ M i j` (`ζ ≠ 0`), and `D_SV h = Δ² h`
     when `IsDivFreeAniso3D h`.
3. **Un-Gauged Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) Quantitative Logarithmic `L²`
   Stability & Quotient Uniqueness (`Section 3`):**
   - `ungauged_disjoint_patch_saintVenant_two_scale_3D`,
     `ungauged_disjoint_patch_saintVenant_log_stability_3D`, and
     `ungauged_disjoint_patch_rayTransform2_quotient_uniqueness_3D`.
4. **Non-Vacuous Pure-Gauge Invisibility vs Curvature Visibility Dichotomy Witness (`Section 4`):**
   - `concrete_gauge_vs_curvature_dichotomy_witness_3D`: constructs both a non-zero compactly
     supported `C^∞` pure-gauge perturbation `h_gauge = symGrad3D v` with
     `saintVenantSol3D h_gauge = 0` and `rayTransform2 h_gauge = 0`, AND a non-zero compactly
     supported `C^∞` curvature perturbation `h_curv` with `saintVenantSol3D h_curv 0 ≠ 0`!
-/

@[expose] public section

open MeasureTheory Metric Set Filter Real Matrix FourierTransform
open scoped Topology BigOperators RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
open MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D

namespace MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D

/-! ## Section 1: 4th-Order Solenoidal Saint-Venant Operator, Fourier Symbol & Transverse Slice -/

/-- Row divergence `(div h)_j(z) = ∑_k ∂_k h_{jk}(z)` of a tensor `h : AnisoMatR 3`. -/
noncomputable def divAniso3D (h : AnisoMatR 3) (z : R3) (j : Fin 3) : ℝ :=
  ∑ k : Fin 3, dR3 k (fun y => h y j k) z

/-- Scalar double divergence `(div div h)(z) = ∑_{k, l} ∂_k ∂_l h_{kl}(z)` of `h : AnisoMatR 3`. -/
noncomputable def doubleDivAniso3D (h : AnisoMatR 3) (z : R3) : ℝ :=
  ∑ k : Fin 3, ∑ l : Fin 3, dR3 k (dR3 l (fun y => h y k l)) z

/-- Real scalar Laplacian `Δ g(z) = ∑_k ∂_k (∂_k g)(z)` on `ℝ³`. -/
noncomputable def lapAnisoScalar3D (g : R3 → ℝ) (z : R3) : ℝ :=
  ∑ k : Fin 3, dR3 k (dR3 k g) z

/-- **4th-Order Solenoidal Saint-Venant Compatibility Tensor `saintVenantSol3D h`:**
`(D_SV h)_{ij} = Δ² h_{ij} - ∂_i Δ (div h)_j - ∂_j Δ (div h)_i + ∂_i ∂_j (div div h)`. -/
noncomputable def saintVenantSol3D (h : AnisoMatR 3) (z : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z -
      dR3 i (lapAnisoScalar3D (fun y => divAniso3D h y j)) z -
      dR3 j (lapAnisoScalar3D (fun y => divAniso3D h y i)) z +
      dR3 i (dR3 j (doubleDivAniso3D h)) z

/-- Algebraic degree-4 homogeneous Fourier symbol of `(2π)⁻⁴ saintVenantSol3D`:
`P(ζ, M)_{ij} = ‖ζ‖⁴ M_{ij} - ‖ζ‖² (ζ_i (M ζ)_j + ζ_j (M ζ)_i) + (ζᵀ M ζ) ζ_i ζ_j`. -/
noncomputable def svFourierProj3D (ζ : R3) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j =>
    let S : ℂ := ((‖ζ‖ ^ 2 : ℝ) : ℂ)
    let wi : ℂ := ∑ k : Fin 3, M i k * (ζ k : ℂ)
    let wj : ℂ := ∑ k : Fin 3, M j k * (ζ k : ℂ)
    let Q : ℂ := ∑ k : Fin 3, ∑ l : Fin 3, M k l * (ζ k : ℂ) * (ζ l : ℂ)
    S ^ 2 * M i j - S * (ζ i : ℂ) * wj - S * (ζ j : ℂ) * wi + Q * (ζ i : ℂ) * (ζ j : ℂ)

lemma svFourierProj3D_isSymm (ζ : R3) {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsSymm) :
    (svFourierProj3D ζ M).IsSymm := by
  ext i j
  have hij : M j i = M i j := congrFun (congrFun hM.eq i) j
  change svFourierProj3D ζ M j i = svFourierProj3D ζ M i j
  unfold svFourierProj3D
  dsimp only
  rw [hij]
  ring

/-- **Automatic Algebraic Solenoidality of `svFourierProj3D` (`∑_j P(ζ, M)_{ij} ζ_j = 0`):**
Holds for **every** matrix `M` and **every** `ζ ∈ R3`! -/
theorem svFourierProj3D_solenoidal (ζ : R3) (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    ∑ j : Fin 3, svFourierProj3D ζ M i j * (ζ j : ℂ) = 0 := by
  have hS : ((‖ζ‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin 3, (ζ j : ℂ) ^ 2 := by
    rw [norm_sq_R3_eq_sum]
    push_cast
    rfl
  unfold svFourierProj3D
  dsimp only
  simp_rw [hS, Fin.sum_univ_three]
  ring

/-- **Transverse X-Ray Quadratic Form Identity (`quadFormC (P(ζ, M)) θ θ = ‖ζ‖⁴ quadFormC M θ θ`):**
Whenever `⟪ζ, θ⟫ = 0`, all three longitudinal gauge-subtraction terms in `svFourierProj3D ζ M`
vanish identically against `θ ⊗ θ`! -/
theorem quadFormC_svFourierProj3D_orth {ζ θ : R3} (horth : ⟪ζ, θ⟫ = 0)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    quadFormC (svFourierProj3D ζ M) θ θ = (((‖ζ‖ ^ 4 : ℝ) : ℂ)) * quadFormC M θ θ := by
  have hsum0 : ∑ k : Fin 3, (ζ k : ℂ) * (θ k : ℂ) = 0 := by
    have h1 : ⟪ζ, θ⟫ = ∑ k : Fin 3, ζ k * θ k := inner_R3_eq_sum ζ θ
    rw [horth] at h1
    have h2 := congrArg (fun x : ℝ => (x : ℂ)) h1.symm
    simpa using h2
  let Zθ : ℂ := ∑ k : Fin 3, (ζ k : ℂ) * (θ k : ℂ)
  have hZθ : Zθ = 0 := hsum0
  set S : ℂ := ((‖ζ‖ ^ 2 : ℝ) : ℂ)
  set Q : ℂ := ∑ k : Fin 3, ∑ l : Fin 3, M k l * (ζ k : ℂ) * (ζ l : ℂ)
  set Wθ : ℂ := ∑ r : Fin 3, (∑ k : Fin 3, M r k * (ζ k : ℂ)) * (θ r : ℂ)
  have hS4 : (((‖ζ‖ ^ 4 : ℝ) : ℂ)) = S ^ 2 := by
    dsimp only [S]; push_cast; ring
  have hsplit : quadFormC (svFourierProj3D ζ M) θ θ =
      S ^ 2 * quadFormC M θ θ - S * Zθ * Wθ - S * Zθ * Wθ + Q * Zθ * Zθ := by
    unfold quadFormC svFourierProj3D
    dsimp only [S, Q, Wθ, Zθ]
    simp only [Fin.sum_univ_three]
    ring
  rw [hsplit, hZθ, hS4]
  ring

/-- Single-step real Fourier derivative identity `𝓕 (dR3 k g) ζ = (2π i ζ_k) * 𝓕 g ζ` for any `C¹`
function `g : R3 → ℝ` vanishing outside `closedBall 0 R_0`. -/
lemma fourier_dR3_ofReal {R_0 : ℝ} {g : R3 → ℝ}
    (hg_cd : ContDiff ℝ (1 : ℕ∞) g) (hsupp : ∀ z : R3, R_0 < ‖z‖ → g z = 0)
    (k : Fin 3) (ζ : R3) :
    𝓕 (fun z => ((dR3 k g z : ℝ) : ℂ)) ζ =
      (2 * Real.pi * Complex.I * (ζ k : ℂ)) * 𝓕 (fun z => (g z : ℂ)) ζ := by
  let fc : R3 → ℂ := fun z => (g z : ℂ)
  have hfc_cd : ContDiff ℝ (1 : ℕ∞) fc := Complex.ofRealCLM.contDiff.comp hg_cd
  have hfc_cs : HasCompactSupport fc :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      exact hz (by simp [fc, hsupp z (not_le.mp hgt)])
  have hfc_int : Integrable fc volume := hfc_cd.continuous.integrable_of_hasCompactSupport hfc_cs
  have hfd_int : Integrable (fderiv ℝ fc) volume :=
    (hfc_cd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hfc_cs.fderiv ℝ)
  have hfun_eq : (fun z => ((dR3 k g z : ℝ) : ℂ)) = dirDeriv e3 k fc :=
    funext fun z => (dirDeriv_ofReal_eq_dR3 (hg_cd.differentiable one_ne_zero) k z).symm
  rw [hfun_eq]
  let evalCLM : (R3 →L[ℝ] ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun L => L (e3 k)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ‖e3 k‖ (fun L => (L.le_opNorm (e3 k)).trans_eq (mul_comm _ _))
  have hcomm : 𝓕 (dirDeriv e3 k fc) ζ = (𝓕 (fderiv ℝ fc) ζ) (e3 k) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hint_char : Integrable (fun x => Real.fourierChar (-⟪x, ζ⟫) • fderiv ℝ fc x) volume := by
      refine hfd_int.norm.mono' ?_ ?_
      · exact ((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
          hfd_int.aestronglyMeasurable
      · exact Eventually.of_forall fun x => by
          change ‖(Real.fourierChar (-⟪x, ζ⟫) : ℂ) • fderiv ℝ fc x‖ ≤ _
          rw [norm_smul, Circle.norm_coe, one_mul]
    have hc := evalCLM.integral_comp_comm hint_char
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hc
    change Real.fourierChar (-⟪x, ζ⟫) • (evalCLM (fderiv ℝ fc x)) =
      evalCLM (Real.fourierChar (-⟪x, ζ⟫) • fderiv ℝ fc x)
    exact (evalCLM.map_smul (Real.fourierChar (-⟪x, ζ⟫) : ℂ) (fderiv ℝ fc x)).symm
  rw [hcomm, Real.fourier_fderiv hfc_int (hfc_cd.differentiable one_ne_zero) hfd_int]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_neg]
  rw [innerSL_apply_apply, inner_e3_left]
  ring

lemma dR3_eq_zero_of_outside {R_0 : ℝ} {g : R3 → ℝ}
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → g z = 0) (k : Fin 3) {z : R3} (hz : R_0 < ‖z‖) :
    dR3 k g z = 0 := by
  let U : Set R3 := {w : R3 | R_0 < ‖w‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hev : g =ᶠ[𝓝 z] (fun _ : R3 => (0 : ℝ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => hsupp w hw
  change fderiv ℝ g z (e3 k) = 0
  rw [hev.fderiv_eq]; simp

lemma fourier_ofReal_add {R_0 : ℝ} {g₁ g₂ : R3 → ℝ}
    (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hs₁ : ∀ z : R3, R_0 < ‖z‖ → g₁ z = 0) (hs₂ : ∀ z : R3, R_0 < ‖z‖ → g₂ z = 0) (ζ : R3) :
    𝓕 (fun z => ((g₁ z + g₂ z : ℝ) : ℂ)) ζ =
      𝓕 (fun z => (g₁ z : ℂ)) ζ + 𝓕 (fun z => (g₂ z : ℂ)) ζ := by
  have hint : ∀ {g : R3 → ℝ}, Continuous g → (∀ z : R3, R_0 < ‖z‖ → g z = 0) →
      Integrable (fun x : R3 => Real.fourierChar (-⟪x, ζ⟫) • (g x : ℂ)) volume :=
    fun {g} hc hs => by
      have hcs : HasCompactSupport (fun x : R3 => (g x : ℂ)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hgt; exact hz (by simp [hs z (not_le.mp hgt)])
      have h1 : Integrable (fun x : R3 => (g x : ℂ)) volume :=
        (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport hcs
      refine h1.norm.mono' ?_ ?_
      · exact ((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
          h1.aestronglyMeasurable
      · exact Eventually.of_forall fun x => by
          change ‖(Real.fourierChar (-⟪x, ζ⟫) : ℂ) • (g x : ℂ)‖ ≤ _
          rw [norm_smul, Circle.norm_coe, one_mul]
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
    ← integral_add (hint hc₁ hs₁) (hint hc₂ hs₂)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.ofReal_add, smul_add]

lemma fourier_ofReal_sub {R_0 : ℝ} {g₁ g₂ : R3 → ℝ}
    (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hs₁ : ∀ z : R3, R_0 < ‖z‖ → g₁ z = 0) (hs₂ : ∀ z : R3, R_0 < ‖z‖ → g₂ z = 0) (ζ : R3) :
    𝓕 (fun z => ((g₁ z - g₂ z : ℝ) : ℂ)) ζ =
      𝓕 (fun z => (g₁ z : ℂ)) ζ - 𝓕 (fun z => (g₂ z : ℂ)) ζ := by
  have hneg : 𝓕 (fun z => ((-g₂ z : ℝ) : ℂ)) ζ = -𝓕 (fun z => (g₂ z : ℂ)) ζ := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have heq : (fun x : R3 => Real.fourierChar (-⟪x, ζ⟫) • ((-g₂ x : ℝ) : ℂ)) =
        fun x => -(Real.fourierChar (-⟪x, ζ⟫) • (g₂ x : ℂ)) :=
      funext fun x => by simp [Complex.ofReal_neg, smul_neg]
    rw [heq, integral_neg]
  have hsub : (fun z => ((g₁ z - g₂ z : ℝ) : ℂ)) = fun z => ((g₁ z + (-g₂ z) : ℝ) : ℂ) :=
    funext fun z => by rw [sub_eq_add_neg]
  rw [hsub, fourier_ofReal_add (g₁ := g₁) (g₂ := fun z => -g₂ z) hc₁ hc₂.neg hs₁
    (fun z hz => by simp [hs₂ z hz]), hneg, sub_eq_add_neg]

lemma fourier_ofReal_finsetSum {ι : Type*} (s : Finset ι) {R_0 : ℝ} {g : ι → R3 → ℝ}
    (hc : ∀ a ∈ s, Continuous (g a))
    (hs : ∀ a ∈ s, ∀ z : R3, R_0 < ‖z‖ → g a z = 0) (ζ : R3) :
    𝓕 (fun z => ((∑ a ∈ s, g a z : ℝ) : ℂ)) ζ =
      ∑ a ∈ s, 𝓕 (fun z => (g a z : ℂ)) ζ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Complex.ofReal_zero]
    rw [Real.fourier_eq]
    simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [fourier_ofReal_add (hc a (Finset.mem_insert_self a t))
      (continuous_finsetSum3D t fun b hb => hc b (Finset.mem_insert_of_mem hb))
      (hs a (Finset.mem_insert_self a t))
      (fun z hz => Finset.sum_eq_zero fun b hb => hs b (Finset.mem_insert_of_mem hb) z hz),
      ih (fun b hb => hc b (Finset.mem_insert_of_mem hb))
        (fun b hb => hs b (Finset.mem_insert_of_mem hb))]

lemma contDiff_lapAnisoScalar3D {m : ℕ} {g : R3 → ℝ}
    (hg : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) g) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (lapAnisoScalar3D g) := by
  unfold lapAnisoScalar3D
  exact contDiff_finsetSum3D Finset.univ fun k _ =>
    contDiff_nat_dR3 (m := m) k (contDiff_nat_dR3 (m := m + 1) k hg)

lemma lapAnisoScalar3D_eq_zero_of_outside {R_0 : ℝ} {g : R3 → ℝ}
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → g z = 0) {z : R3} (hz : R_0 < ‖z‖) :
    lapAnisoScalar3D g z = 0 := by
  unfold lapAnisoScalar3D
  refine Finset.sum_eq_zero fun k _ => ?_
  exact dR3_eq_zero_of_outside (fun w hw => dR3_eq_zero_of_outside hsupp k hw) k hz

lemma fourier_lapAnisoScalar3D {R_0 : ℝ} {g : R3 → ℝ}
    (hg : ContDiff ℝ (2 : ℕ∞) g) (hsupp : ∀ z : R3, R_0 < ‖z‖ → g z = 0) (ζ : R3) :
    𝓕 (fun z => ((lapAnisoScalar3D g z : ℝ) : ℂ)) ζ =
      (-(2 * Real.pi) ^ 2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) * 𝓕 (fun z => (g z : ℂ)) ζ := by
  unfold lapAnisoScalar3D
  have hdk1 : ∀ k : Fin 3, ContDiff ℝ ((1 : ℕ) : ℕ∞) (dR3 k g) := fun k =>
    contDiff_nat_dR3 (m := 1) k (hg : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) g)
  have hdk0 : ∀ k : Fin 3, Continuous (dR3 k (dR3 k g)) := fun k =>
    (contDiff_nat_dR3 (m := 0) k (hdk1 k : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hdk_s : ∀ (k : Fin 3) (z : R3), R_0 < ‖z‖ → dR3 k g z = 0 :=
    fun k z hz => dR3_eq_zero_of_outside hsupp k hz
  have hdk2_s : ∀ (k : Fin 3) (z : R3), R_0 < ‖z‖ → dR3 k (dR3 k g) z = 0 :=
    fun k z hz => dR3_eq_zero_of_outside (hdk_s k) k hz
  rw [fourier_ofReal_finsetSum Finset.univ (fun k _ => hdk0 k) (fun k _ => hdk2_s k)]
  have hper : ∀ k : Fin 3,
      𝓕 (fun z => ((dR3 k (dR3 k g) z : ℝ) : ℂ)) ζ =
        (-(2 * Real.pi) ^ 2 * (ζ k : ℂ) ^ 2) * 𝓕 (fun z => (g z : ℂ)) ζ := fun k => by
    rw [fourier_dR3_ofReal (hdk1 k) (hdk_s k) k ζ,
      fourier_dR3_ofReal (hg.of_le (by norm_num)) hsupp k ζ]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ζ k : ℂ) ^ 2 * 𝓕 (fun z => (g z : ℂ)) ζ) * hI2
  simp_rw [hper, ← Finset.sum_mul]
  congr 1
  rw [norm_sq_R3_eq_sum]
  push_cast
  simp only [Fin.sum_univ_three]
  ring

/-- **Exact Fourier Symbol Theorem for `saintVenantSol3D`:**
For any `C⁴` tensor `h : AnisoMatR 3` supported in `closedBall 0 R_0`,
`𝓕 (saintVenantSol3D h · i j) ζ = (2π)⁴ * svFourierProj3D ζ (𝓕 h ζ) i j`! -/
theorem fourier_saintVenantSol3D_eq {R_0 : ℝ} {h : AnisoMatR 3}
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => h z i j))
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → h z = 0) (ζ : R3) (i j : Fin 3) :
    𝓕 (fun z => ((saintVenantSol3D h z i j : ℝ) : ℂ)) ζ =
      ((2 * Real.pi : ℂ) ^ 4) *
        svFourierProj3D ζ (fun r s => 𝓕 (fun z => ((h z r s : ℝ) : ℂ)) ζ) i j := by
  have h_s : ∀ (r s : Fin 3) (z : R3), R_0 < ‖z‖ → h z r s = 0 :=
    fun r s z hz => by simp [hsupp z hz]
  have hh2 : ∀ r s : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => h z r s) :=
    fun r s => (hh_cd r s).of_le (by norm_num)
  have hh1 : ∀ r s : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z r s) :=
    fun r s => (hh_cd r s).of_le (by norm_num)
  have hlap1_cd : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D (fun y => h y i j)) :=
    contDiff_lapAnisoScalar3D (m := 2) (hh_cd i j : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)
  have hlap1_s : ∀ z : R3, R_0 < ‖z‖ → lapAnisoScalar3D (fun y => h y i j) z = 0 :=
    fun z hz => lapAnisoScalar3D_eq_zero_of_outside (h_s i j) hz
  let T1 : R3 → ℝ := lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j))
  have hT1_c : Continuous T1 :=
    (contDiff_lapAnisoScalar3D (m := 0) (hlap1_cd : ContDiff ℝ ((0 + 2 : ℕ) : ℕ∞) _)).continuous
  have hT1_s : ∀ z : R3, R_0 < ‖z‖ → T1 z = 0 :=
    fun z hz => lapAnisoScalar3D_eq_zero_of_outside hlap1_s hz
  have hdiv_cd : ∀ r : Fin 3, ContDiff ℝ (3 : ℕ∞) (fun y => divAniso3D h y r) := fun r =>
    contDiff_finsetSum3D Finset.univ fun k _ =>
      contDiff_nat_dR3 (m := 3) k (hh_cd r k : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
  have hdiv_s : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ → divAniso3D h z r = 0 := fun r z hz => by
    unfold divAniso3D
    exact Finset.sum_eq_zero fun k _ => dR3_eq_zero_of_outside (h_s r k) k hz
  have hlap_div_cd : ∀ r : Fin 3,
      ContDiff ℝ (1 : ℕ∞) (lapAnisoScalar3D (fun y => divAniso3D h y r)) := fun r =>
    contDiff_lapAnisoScalar3D (m := 1) (hdiv_cd r : ContDiff ℝ ((1 + 2 : ℕ) : ℕ∞) _)
  have hlap_div_s : ∀ (r : Fin 3) (z : R3), R_0 < ‖z‖ →
      lapAnisoScalar3D (fun y => divAniso3D h y r) z = 0 :=
    fun r z hz => lapAnisoScalar3D_eq_zero_of_outside (hdiv_s r) hz
  let T2 : R3 → ℝ := dR3 i (lapAnisoScalar3D (fun y => divAniso3D h y j))
  have hT2_c : Continuous T2 :=
    (contDiff_nat_dR3 (m := 0) i (hlap_div_cd j : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hT2_s : ∀ z : R3, R_0 < ‖z‖ → T2 z = 0 :=
    fun z hz => dR3_eq_zero_of_outside (hlap_div_s j) i hz
  let T3 : R3 → ℝ := dR3 j (lapAnisoScalar3D (fun y => divAniso3D h y i))
  have hT3_c : Continuous T3 :=
    (contDiff_nat_dR3 (m := 0) j (hlap_div_cd i : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hT3_s : ∀ z : R3, R_0 < ‖z‖ → T3 z = 0 :=
    fun z hz => dR3_eq_zero_of_outside (hlap_div_s i) j hz
  have hdd_cd : ContDiff ℝ (2 : ℕ∞) (doubleDivAniso3D h) :=
    contDiff_finsetSum3D Finset.univ fun k _ =>
      contDiff_finsetSum3D Finset.univ fun l _ =>
        contDiff_nat_dR3 (m := 2) k
          (contDiff_nat_dR3 (m := 3) l (hh_cd k l : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _))
  have hdd_s : ∀ z : R3, R_0 < ‖z‖ → doubleDivAniso3D h z = 0 := fun z hz => by
    unfold doubleDivAniso3D
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
      dR3_eq_zero_of_outside (fun w hw => dR3_eq_zero_of_outside (h_s k l) l hw) k hz
  have hd_dd_cd : ContDiff ℝ (1 : ℕ∞) (dR3 j (doubleDivAniso3D h)) :=
    contDiff_nat_dR3 (m := 1) j (hdd_cd : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
  have hd_dd_s : ∀ z : R3, R_0 < ‖z‖ → dR3 j (doubleDivAniso3D h) z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hdd_s j hz
  let T4 : R3 → ℝ := dR3 i (dR3 j (doubleDivAniso3D h))
  have hT4_c : Continuous T4 :=
    (contDiff_nat_dR3 (m := 0) i (hd_dd_cd : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
  have hT4_s : ∀ z : R3, R_0 < ‖z‖ → T4 z = 0 :=
    fun z hz => dR3_eq_zero_of_outside hd_dd_s i hz
  have hSV_decomp : (fun z => ((saintVenantSol3D h z i j : ℝ) : ℂ)) =
      fun z => (((T1 z - T2 z - T3 z + T4 z) : ℝ) : ℂ) := rfl
  rw [hSV_decomp,
    fourier_ofReal_add (g₁ := fun z => T1 z - T2 z - T3 z) (g₂ := T4)
      ((hT1_c.sub hT2_c).sub hT3_c) hT4_c
      (fun z hz => by simp [hT1_s z hz, hT2_s z hz, hT3_s z hz]) hT4_s,
    fourier_ofReal_sub (g₁ := fun z => T1 z - T2 z) (g₂ := T3)
      (hT1_c.sub hT2_c) hT3_c
      (fun z hz => by simp [hT1_s z hz, hT2_s z hz]) hT3_s,
    fourier_ofReal_sub (g₁ := T1) (g₂ := T2) hT1_c hT2_c hT1_s hT2_s]
  have hF1 : 𝓕 (fun z => ((lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z : ℝ) : ℂ)) ζ =
      ((2 * Real.pi : ℂ) ^ 4 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) ^ 2) *
        𝓕 (fun z => ((h z i j : ℝ) : ℂ)) ζ := by
    rw [fourier_lapAnisoScalar3D hlap1_cd hlap1_s ζ,
      fourier_lapAnisoScalar3D (hh2 i j) (h_s i j) ζ]
    ring
  have hF_div : ∀ r : Fin 3,
      𝓕 (fun z => ((divAniso3D h z r : ℝ) : ℂ)) ζ =
        (2 * Real.pi * Complex.I) *
          ∑ k : Fin 3, 𝓕 (fun z => ((h z r k : ℝ) : ℂ)) ζ * (ζ k : ℂ) := fun r => by
    unfold divAniso3D
    rw [fourier_ofReal_finsetSum Finset.univ
      (fun k _ => (contDiff_nat_dR3 (m := 0) k
        (hh1 r k : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous)
      (fun k _ z hz => dR3_eq_zero_of_outside (h_s r k) k hz)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fourier_dR3_ofReal (hh1 r k) (h_s r k) k ζ]
    ring
  have hF2 : 𝓕 (fun z => ((dR3 i (lapAnisoScalar3D (fun y => divAniso3D h y j)) z : ℝ) : ℂ)) ζ =
      ((2 * Real.pi : ℂ) ^ 4 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (ζ i : ℂ)) *
        ∑ k : Fin 3, 𝓕 (fun z => ((h z j k : ℝ) : ℂ)) ζ * (ζ k : ℂ) := by
    rw [fourier_dR3_ofReal (hlap_div_cd j) (hlap_div_s j) i ζ,
      fourier_lapAnisoScalar3D ((hdiv_cd j).of_le (by norm_num)) (hdiv_s j) ζ,
      hF_div j]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (-(2 * (Real.pi : ℂ)) ^ 4 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (ζ i : ℂ) *
        ∑ k : Fin 3, 𝓕 (fun z => ((h z j k : ℝ) : ℂ)) ζ * (ζ k : ℂ)) * hI2
  have hF3 : 𝓕 (fun z => ((dR3 j (lapAnisoScalar3D (fun y => divAniso3D h y i)) z : ℝ) : ℂ)) ζ =
      ((2 * Real.pi : ℂ) ^ 4 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (ζ j : ℂ)) *
        ∑ k : Fin 3, 𝓕 (fun z => ((h z i k : ℝ) : ℂ)) ζ * (ζ k : ℂ) := by
    rw [fourier_dR3_ofReal (hlap_div_cd i) (hlap_div_s i) j ζ,
      fourier_lapAnisoScalar3D ((hdiv_cd i).of_le (by norm_num)) (hdiv_s i) ζ,
      hF_div i]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (-(2 * (Real.pi : ℂ)) ^ 4 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (ζ j : ℂ) *
        ∑ k : Fin 3, 𝓕 (fun z => ((h z i k : ℝ) : ℂ)) ζ * (ζ k : ℂ)) * hI2
  have hF_dd : 𝓕 (fun z => ((doubleDivAniso3D h z : ℝ) : ℂ)) ζ =
      (-(2 * Real.pi : ℂ) ^ 2) *
        ∑ k : Fin 3, ∑ l : Fin 3,
          𝓕 (fun z => ((h z k l : ℝ) : ℂ)) ζ * (ζ k : ℂ) * (ζ l : ℂ) := by
    unfold doubleDivAniso3D
    rw [fourier_ofReal_finsetSum Finset.univ
      (fun k _ => continuous_finsetSum3D Finset.univ fun l _ =>
        (contDiff_nat_dR3 (m := 0) k
          (contDiff_nat_dR3 (m := 1) l (hh2 k l : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _))).continuous)
      (fun k _ z hz => Finset.sum_eq_zero fun l _ =>
        dR3_eq_zero_of_outside (fun w hw => dR3_eq_zero_of_outside (h_s k l) l hw) k hz)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fourier_ofReal_finsetSum Finset.univ
      (fun l _ => (contDiff_nat_dR3 (m := 0) k
        (contDiff_nat_dR3 (m := 1) l (hh2 k l : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _))).continuous)
      (fun l _ z hz => dR3_eq_zero_of_outside
        (fun w hw => dR3_eq_zero_of_outside (h_s k l) l hw) k hz)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hdl1 : ContDiff ℝ (1 : ℕ∞) (dR3 l (fun y => h y k l)) :=
      contDiff_nat_dR3 (m := 1) l (hh2 k l : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)
    rw [fourier_dR3_ofReal hdl1 (fun w hw => dR3_eq_zero_of_outside (h_s k l) l hw) k ζ,
      fourier_dR3_ofReal (hh1 k l) (h_s k l) l ζ]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      ((2 * (Real.pi : ℂ)) ^ 2 * 𝓕 (fun z => ((h z k l : ℝ) : ℂ)) ζ *
        (ζ k : ℂ) * (ζ l : ℂ)) * hI2
  have hF4 : 𝓕 (fun z => ((dR3 i (dR3 j (doubleDivAniso3D h)) z : ℝ) : ℂ)) ζ =
      ((2 * Real.pi : ℂ) ^ 4 * (ζ i : ℂ) * (ζ j : ℂ)) *
        ∑ k : Fin 3, ∑ l : Fin 3,
          𝓕 (fun z => ((h z k l : ℝ) : ℂ)) ζ * (ζ k : ℂ) * (ζ l : ℂ) := by
    rw [fourier_dR3_ofReal hd_dd_cd hd_dd_s i ζ,
      fourier_dR3_ofReal (hdd_cd.of_le (by norm_num)) hdd_s j ζ,
      hF_dd]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (-(2 * (Real.pi : ℂ)) ^ 4 * (ζ i : ℂ) * (ζ j : ℂ) *
        ∑ k : Fin 3, ∑ l : Fin 3,
          𝓕 (fun z => ((h z k l : ℝ) : ℂ)) ζ * (ζ k : ℂ) * (ζ l : ℂ)) * hI2
  dsimp only [T1, T2, T3, T4]
  rw [hF1, hF2, hF3, hF4]
  unfold svFourierProj3D
  dsimp only
  ring

/-! ## Section 2: Pointwise Diffeomorphism Gauge Annihilation & Gauge-Quotient Decomposition -/

/-- Infinitesimal diffeomorphism gauge (symmetric gradient)
`(symGrad3D v z)_{ij} = (1 / 2) * (∂_i v_j(z) + ∂_j v_i(z))` of a vector field `v : R3 → R3`. -/
noncomputable def symGrad3D (v : R3 → R3) (z : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (1 / 2 : ℝ) * (dR3 i (fun y => v y j) z + dR3 j (fun y => v y i) z)

lemma symGrad3D_isSymm (v : R3 → R3) (z : R3) : (symGrad3D v z).IsSymm := by
  ext i j
  change symGrad3D v z j i = symGrad3D v z i j
  unfold symGrad3D; ring

lemma dR3_add_apply {f₁ f₂ : R3 → ℝ} (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (k : Fin 3) (z : R3) :
    dR3 k (fun y => f₁ y + f₂ y) z = dR3 k f₁ z + dR3 k f₂ z := by
  unfold dR3
  change fderiv ℝ (f₁ + f₂) z (e3 k) = _
  rw [fderiv_add (hf₁ z) (hf₂ z), add_apply]

lemma dR3_sub_apply {f₁ f₂ : R3 → ℝ} (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (k : Fin 3) (z : R3) :
    dR3 k (fun y => f₁ y - f₂ y) z = dR3 k f₁ z - dR3 k f₂ z := by
  unfold dR3
  change fderiv ℝ (f₁ - f₂) z (e3 k) = _
  rw [fderiv_sub (hf₁ z) (hf₂ z), sub_apply]

lemma dR3_const_mul_apply (c : ℝ) {f : R3 → ℝ} (hf : Differentiable ℝ f)
    (k : Fin 3) (z : R3) :
    dR3 k (fun y => c * f y) z = c * dR3 k f z := by
  unfold dR3
  rw [fderiv_const_mul (hf z), smul_apply, smul_eq_mul]

lemma dR3_finsetSum_apply {ι : Type*} (s : Finset ι) {f : ι → R3 → ℝ}
    (hf : ∀ a ∈ s, Differentiable ℝ (f a)) (k : Fin 3) (z : R3) :
    dR3 k (fun y => ∑ a ∈ s, f a y) z = ∑ a ∈ s, dR3 k (f a) z := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold dR3; simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_d : Differentiable ℝ (fun y => ∑ b ∈ t, f b y) := fun y =>
      DifferentiableAt.fun_sum fun b hb => hf b (Finset.mem_insert_of_mem hb) y
    rw [dR3_add_apply (hf a (Finset.mem_insert_self a t)) hsum_d,
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

lemma doubleDivAniso3D_eq_sum_dR3_div {H : AnisoMatR 3}
    (hH : ∀ k l : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => H z k l)) (y : R3) :
    doubleDivAniso3D H y = ∑ k : Fin 3, dR3 k (fun x => divAniso3D H x k) y := by
  unfold doubleDivAniso3D divAniso3D
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (dR3_finsetSum_apply Finset.univ
    (fun l _ => (contDiff_nat_dR3 (m := 1) l
      (hH k l : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) k y).symm

lemma lapAnisoScalar3D_add {f₁ f₂ : R3 → ℝ}
    (hf₁ : ContDiff ℝ (2 : ℕ∞) f₁) (hf₂ : ContDiff ℝ (2 : ℕ∞) f₂) (z : R3) :
    lapAnisoScalar3D (fun y => f₁ y + f₂ y) z =
      lapAnisoScalar3D f₁ z + lapAnisoScalar3D f₂ z := by
  unfold lapAnisoScalar3D
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd1 : Differentiable ℝ (dR3 k f₁) :=
    (contDiff_nat_dR3 (m := 1) k (hf₁ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f₁)).differentiable
      one_ne_zero
  have hd2 : Differentiable ℝ (dR3 k f₂) :=
    (contDiff_nat_dR3 (m := 1) k (hf₂ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f₂)).differentiable
      one_ne_zero
  have hfun : dR3 k (fun y => f₁ y + f₂ y) = fun y => dR3 k f₁ y + dR3 k f₂ y :=
    funext fun y => dR3_add_apply (hf₁.differentiable (by norm_num))
      (hf₂.differentiable (by norm_num)) k y
  rw [hfun, dR3_add_apply hd1 hd2]

lemma lapAnisoScalar3D_sub {f₁ f₂ : R3 → ℝ}
    (hf₁ : ContDiff ℝ (2 : ℕ∞) f₁) (hf₂ : ContDiff ℝ (2 : ℕ∞) f₂) (z : R3) :
    lapAnisoScalar3D (fun y => f₁ y - f₂ y) z =
      lapAnisoScalar3D f₁ z - lapAnisoScalar3D f₂ z := by
  unfold lapAnisoScalar3D
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd1 : Differentiable ℝ (dR3 k f₁) :=
    (contDiff_nat_dR3 (m := 1) k (hf₁ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f₁)).differentiable
      one_ne_zero
  have hd2 : Differentiable ℝ (dR3 k f₂) :=
    (contDiff_nat_dR3 (m := 1) k (hf₂ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f₂)).differentiable
      one_ne_zero
  have hfun : dR3 k (fun y => f₁ y - f₂ y) = fun y => dR3 k f₁ y - dR3 k f₂ y :=
    funext fun y => dR3_sub_apply (hf₁.differentiable (by norm_num))
      (hf₂.differentiable (by norm_num)) k y
  rw [hfun, dR3_sub_apply hd1 hd2]

lemma lapAnisoScalar3D_const_mul (c : ℝ) {f : R3 → ℝ}
    (hf : ContDiff ℝ (2 : ℕ∞) f) (z : R3) :
    lapAnisoScalar3D (fun y => c * f y) z = c * lapAnisoScalar3D f z := by
  unfold lapAnisoScalar3D
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd : Differentiable ℝ (dR3 k f) :=
    (contDiff_nat_dR3 (m := 1) k (hf : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) f)).differentiable
      one_ne_zero
  have hfun : dR3 k (fun y => c * f y) = fun y => c * dR3 k f y :=
    funext fun y => dR3_const_mul_apply c (hf.differentiable (by norm_num)) k y
  rw [hfun, dR3_const_mul_apply c hd]

/-- `dR3 j` commutes with `lapAnisoScalar3D` for every `C³` scalar function `f : R3 → ℝ`. -/
lemma dR3_lapAnisoScalar3D_comm {f : R3 → ℝ} (hf : ContDiff ℝ (3 : ℕ∞) f)
    (j : Fin 3) (z : R3) :
    dR3 j (lapAnisoScalar3D f) z = lapAnisoScalar3D (dR3 j f) z := by
  unfold lapAnisoScalar3D
  have hkk_d : ∀ k : Fin 3, Differentiable ℝ (dR3 k (dR3 k f)) := fun k =>
    (contDiff_nat_dR3 (m := 1) k
      (contDiff_nat_dR3 (m := 2) k
        (hf : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) f))).differentiable one_ne_zero
  rw [dR3_finsetSum_apply Finset.univ (fun k _ => hkk_d k) j z]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdk2 : ContDiff ℝ (2 : ℕ∞) (dR3 k f) :=
    contDiff_nat_dR3 (m := 2) k (hf : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) f)
  have hf2 : ContDiff ℝ (2 : ℕ∞) f := hf.of_le (by norm_num)
  rw [dR3_comm_of_contDiff_two hdk2 j k z]
  have hfun : dR3 j (dR3 k f) = dR3 k (dR3 j f) :=
    funext fun y => dR3_comm_of_contDiff_two hf2 j k y
  rw [hfun]

/-- **Exact Pointwise Diffeomorphism Gauge Annihilation
(`saintVenantSol3D (symGrad3D v) z = 0` Everywhere on `ℝ³`):**
Every `C⁵` vector field `v : R3 → R3` (even without compact support!) has its linearized
diffeomorphism metric perturbation `symGrad3D v` identically annihilated by `saintVenantSol3D`! -/
theorem saintVenantSol3D_symGrad3D_eq_zero {v : R3 → R3}
    (hv : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun y => v y k)) (z : R3) :
    saintVenantSol3D (symGrad3D v) z = 0 := by
  have hv3 : ∀ k : Fin 3, ContDiff ℝ (3 : ℕ∞) (fun y => v y k) :=
    fun k => (hv k).of_le (by norm_num)
  have hv2 : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun y => v y k) :=
    fun k => (hv k).of_le (by norm_num)
  let D : R3 → ℝ := fun y => ∑ k : Fin 3, dR3 k (fun x => v x k) y
  have hD_cd4 : ContDiff ℝ (4 : ℕ∞) D :=
    contDiff_finsetSum3D Finset.univ fun k _ =>
      contDiff_nat_dR3 (m := 4) k (hv k : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)
  have hD_cd3 : ContDiff ℝ (3 : ℕ∞) D := hD_cd4.of_le (by norm_num)
  have hD_cd2 : ContDiff ℝ (2 : ℕ∞) D := hD_cd4.of_le (by norm_num)
  have hsym_cd2 : ∀ k l : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun y => symGrad3D v y k l) :=
    fun k l => by
      unfold symGrad3D
      exact contDiff_const.mul
        ((contDiff_nat_dR3 (m := 2) k (hv3 l : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)).add
          (contDiff_nat_dR3 (m := 2) l (hv3 k : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _)))
  have hdiv_eq : ∀ r : Fin 3,
      (fun y => divAniso3D (symGrad3D v) y r) =
        fun y => (1 / 2 : ℝ) * (dR3 r D y + lapAnisoScalar3D (fun x => v x r) y) := fun r => by
    funext y
    unfold divAniso3D symGrad3D
    have hterm : ∀ k : Fin 3,
        dR3 k (fun x => (1 / 2 : ℝ) * (dR3 r (fun w => v w k) x + dR3 k (fun w => v w r) x)) y =
          (1 / 2 : ℝ) * (dR3 r (dR3 k (fun w => v w k)) y +
            dR3 k (dR3 k (fun w => v w r)) y) := fun k => by
      have hd_rk : Differentiable ℝ (dR3 r (fun w => v w k)) :=
        (contDiff_nat_dR3 (m := 1) r
          (hv2 k : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero
      have hd_kr : Differentiable ℝ (dR3 k (fun w => v w r)) :=
        (contDiff_nat_dR3 (m := 1) k
          (hv2 r : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero
      rw [dR3_const_mul_apply (1 / 2)
          (f := fun x => dR3 r (fun w => v w k) x + dR3 k (fun w => v w r) x) (hd_rk.add hd_kr),
        dR3_add_apply hd_rk hd_kr,
        dR3_comm_of_contDiff_two (hv2 k) k r y]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hdD : dR3 r D y = ∑ k : Fin 3, dR3 r (dR3 k (fun w => v w k)) y :=
      dR3_finsetSum_apply Finset.univ
        (fun k _ => (contDiff_nat_dR3 (m := 1) k
          (hv2 k : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) r y
    rw [hdD]; rfl
  have hdd_eq : doubleDivAniso3D (symGrad3D v) = lapAnisoScalar3D D := by
    funext y
    rw [doubleDivAniso3D_eq_sum_dR3_div hsym_cd2 y]
    simp_rw [hdiv_eq]
    have hper : ∀ k : Fin 3,
        dR3 k (fun x => (1 / 2 : ℝ) * (dR3 k D x + lapAnisoScalar3D (fun w => v w k) x)) y =
          (1 / 2 : ℝ) * (dR3 k (dR3 k D) y +
            lapAnisoScalar3D (dR3 k (fun w => v w k)) y) := fun k => by
      have hd1 : Differentiable ℝ (dR3 k D) :=
        (contDiff_nat_dR3 (m := 1) k
          (hD_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) D)).differentiable one_ne_zero
      have hd2 : Differentiable ℝ (lapAnisoScalar3D (fun w => v w k)) :=
        (contDiff_lapAnisoScalar3D (m := 1)
          (hv3 k : ContDiff ℝ ((1 + 2 : ℕ) : ℕ∞) _)).differentiable one_ne_zero
      rw [dR3_const_mul_apply (1 / 2)
          (f := fun x => dR3 k D x + lapAnisoScalar3D (fun w => v w k) x) (hd1.add hd2),
        dR3_add_apply hd1 hd2,
        dR3_lapAnisoScalar3D_comm (hv3 k) k y]
    simp_rw [hper, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hlapD_sum : ∑ k : Fin 3, lapAnisoScalar3D (dR3 k (fun w => v w k)) y =
        lapAnisoScalar3D D y := by
      unfold lapAnisoScalar3D
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hdD_l : dR3 l D = fun x => ∑ k : Fin 3, dR3 l (dR3 k (fun w => v w k)) x :=
        funext fun x => dR3_finsetSum_apply Finset.univ
          (fun k _ => (contDiff_nat_dR3 (m := 1) k
            (hv2 k : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) l x
      rw [hdD_l, dR3_finsetSum_apply Finset.univ
        (fun k _ => (contDiff_nat_dR3 (m := 1) l
          (contDiff_nat_dR3 (m := 2) k
            (hv3 k : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞) _))).differentiable one_ne_zero) l y]
    rw [hlapD_sum]
    unfold lapAnisoScalar3D; ring
  ext i j
  change saintVenantSol3D (symGrad3D v) z i j = 0
  unfold saintVenantSol3D
  rw [hdiv_eq j, hdiv_eq i, hdd_eq]
  have hvi_d : ContDiff ℝ (4 : ℕ∞) (dR3 i (fun w => v w j)) :=
    contDiff_nat_dR3 (m := 4) i (hv j : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)
  have hvj_d : ContDiff ℝ (4 : ℕ∞) (dR3 j (fun w => v w i)) :=
    contDiff_nat_dR3 (m := 4) j (hv i : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)
  have hlap1 : lapAnisoScalar3D (fun y => symGrad3D v y i j) =
      fun y => (1 / 2 : ℝ) * (lapAnisoScalar3D (dR3 i (fun w => v w j)) y +
        lapAnisoScalar3D (dR3 j (fun w => v w i)) y) := by
    funext y
    unfold symGrad3D
    rw [lapAnisoScalar3D_const_mul (1 / 2)
      ((hvi_d.of_le (by norm_num)).add (hvj_d.of_le (by norm_num))),
      lapAnisoScalar3D_add (hvi_d.of_le (by norm_num)) (hvj_d.of_le (by norm_num))]
  have hlap2 : lapAnisoScalar3D (lapAnisoScalar3D (fun y => symGrad3D v y i j)) z =
      (1 / 2 : ℝ) * (dR3 i (lapAnisoScalar3D (lapAnisoScalar3D (fun w => v w j))) z +
        dR3 j (lapAnisoScalar3D (lapAnisoScalar3D (fun w => v w i))) z) := by
    have hli : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D (dR3 i (fun w => v w j))) :=
      contDiff_lapAnisoScalar3D (m := 2) (hvi_d : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)
    have hlj : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D (dR3 j (fun w => v w i))) :=
      contDiff_lapAnisoScalar3D (m := 2) (hvj_d : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)
    rw [hlap1, lapAnisoScalar3D_const_mul (1 / 2) (hli.add hlj), lapAnisoScalar3D_add hli hlj]
    have hci : lapAnisoScalar3D (lapAnisoScalar3D (dR3 i (fun w => v w j))) z =
        dR3 i (lapAnisoScalar3D (lapAnisoScalar3D (fun w => v w j))) z := by
      have h1 : lapAnisoScalar3D (dR3 i (fun w => v w j)) =
          dR3 i (lapAnisoScalar3D (fun w => v w j)) :=
        funext fun y => (dR3_lapAnisoScalar3D_comm (hv3 j) i y).symm
      rw [h1]
      have hlv3 : ContDiff ℝ (3 : ℕ∞) (lapAnisoScalar3D (fun w => v w j)) :=
        contDiff_lapAnisoScalar3D (m := 3) (hv j : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) _)
      exact (dR3_lapAnisoScalar3D_comm hlv3 i z).symm
    have hcj : lapAnisoScalar3D (lapAnisoScalar3D (dR3 j (fun w => v w i))) z =
        dR3 j (lapAnisoScalar3D (lapAnisoScalar3D (fun w => v w i))) z := by
      have h1 : lapAnisoScalar3D (dR3 j (fun w => v w i)) =
          dR3 j (lapAnisoScalar3D (fun w => v w i)) :=
        funext fun y => (dR3_lapAnisoScalar3D_comm (hv3 i) j y).symm
      rw [h1]
      have hlv3 : ContDiff ℝ (3 : ℕ∞) (lapAnisoScalar3D (fun w => v w i)) :=
        contDiff_lapAnisoScalar3D (m := 3) (hv i : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) _)
      exact (dR3_lapAnisoScalar3D_comm hlv3 j z).symm
    rw [hci, hcj]
  have hmid : ∀ (a b : Fin 3),
      dR3 a (lapAnisoScalar3D
        (fun y => (1 / 2 : ℝ) * (dR3 b D y + lapAnisoScalar3D (fun x => v x b) y))) z =
        (1 / 2 : ℝ) * (dR3 a (dR3 b (lapAnisoScalar3D D)) z +
          dR3 a (lapAnisoScalar3D (lapAnisoScalar3D (fun x => v x b))) z) := fun a b => by
    have hdD_b : ContDiff ℝ (3 : ℕ∞) (dR3 b D) :=
      contDiff_nat_dR3 (m := 3) b (hD_cd4 : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) D)
    have hlv_b : ContDiff ℝ (3 : ℕ∞) (lapAnisoScalar3D (fun x => v x b)) :=
      contDiff_lapAnisoScalar3D (m := 3) (hv b : ContDiff ℝ ((3 + 2 : ℕ) : ℕ∞) _)
    have hfun : lapAnisoScalar3D
        (fun y => (1 / 2 : ℝ) * (dR3 b D y + lapAnisoScalar3D (fun x => v x b) y)) =
        fun y => (1 / 2 : ℝ) * (dR3 b (lapAnisoScalar3D D) y +
          lapAnisoScalar3D (lapAnisoScalar3D (fun x => v x b)) y) := by
      funext y
      rw [lapAnisoScalar3D_const_mul (1 / 2)
        ((hdD_b.of_le (by norm_num)).add (hlv_b.of_le (by norm_num))),
        lapAnisoScalar3D_add (hdD_b.of_le (by norm_num)) (hlv_b.of_le (by norm_num)),
        ← dR3_lapAnisoScalar3D_comm hD_cd3 b y]
    have hlapD2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D D) :=
      contDiff_lapAnisoScalar3D (m := 2) (hD_cd4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) D)
    have hd1 : Differentiable ℝ (dR3 b (lapAnisoScalar3D D)) :=
      (contDiff_nat_dR3 (m := 1) b
        (hlapD2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero
    have hd2 : Differentiable ℝ (lapAnisoScalar3D (lapAnisoScalar3D (fun x => v x b))) :=
      (contDiff_lapAnisoScalar3D (m := 1)
        (hlv_b : ContDiff ℝ ((1 + 2 : ℕ) : ℕ∞) _)).differentiable one_ne_zero
    rw [hfun,
      dR3_const_mul_apply (1 / 2)
        (f := fun y => dR3 b (lapAnisoScalar3D D) y +
          lapAnisoScalar3D (lapAnisoScalar3D (fun x => v x b)) y) (hd1.add hd2),
      dR3_add_apply hd1 hd2]
  have hlapD2 : ContDiff ℝ (2 : ℕ∞) (lapAnisoScalar3D D) :=
    contDiff_lapAnisoScalar3D (m := 2) (hD_cd4 : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) D)
  rw [hlap2, hmid i j, hmid j i, dR3_comm_of_contDiff_two hlapD2 j i z]
  ring

/-- **Exact Helmholtz–Sharafutdinov Fourier Gauge-Quotient Decomposition (`ζ ≠ 0`):**
For EVERY symmetric complex matrix `M` and EVERY nonzero frequency `ζ ≠ 0`,
`svFourierProj3D ζ M = 0` **if and only if**
`∃ W : Fin 3 → ℂ, ∀ i j, M i j = (ζ i : ℂ) * W j + (ζ j : ℂ) * W i`! -/
theorem fourier_gauge_quotient_characterization_3D {ζ : R3} (hζ : ζ ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) ℂ} (_hM : M.IsSymm) :
    (svFourierProj3D ζ M = 0) ↔
      ∃ W : Fin 3 → ℂ, ∀ i j : Fin 3, M i j = (ζ i : ℂ) * W j + (ζ j : ℂ) * W i := by
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hS_ne : ((‖ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hζ_pos.ne')
  have hS_sum : ((‖ζ‖ ^ 2 : ℝ) : ℂ) = ∑ k : Fin 3, (ζ k : ℂ) ^ 2 := by
    rw [norm_sq_R3_eq_sum]; push_cast; rfl
  constructor
  · intro h0
    let S : ℂ := ((‖ζ‖ ^ 2 : ℝ) : ℂ)
    let Q : ℂ := ∑ k : Fin 3, ∑ l : Fin 3, M k l * (ζ k : ℂ) * (ζ l : ℂ)
    let W : Fin 3 → ℂ := fun r =>
      (2 * S * (∑ k : Fin 3, M r k * (ζ k : ℂ)) - Q * (ζ r : ℂ)) / (2 * S ^ 2)
    refine ⟨W, fun i j => ?_⟩
    have hij : svFourierProj3D ζ M i j = 0 := by rw [h0]; rfl
    unfold svFourierProj3D at hij
    dsimp only at hij
    have h2S2_ne : 2 * S ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hS_ne)
    have hmul : (2 * S ^ 2) * (M i j - ((ζ i : ℂ) * W j + (ζ j : ℂ) * W i)) = 0 := by
      dsimp only [W, Q, S]
      rw [mul_sub, mul_add]
      have hwj : (2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) ^ 2) *
          ((ζ i : ℂ) * ((2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (∑ k : Fin 3, M j k * (ζ k : ℂ)) -
            (∑ k : Fin 3, ∑ l : Fin 3, M k l * (ζ k : ℂ) * (ζ l : ℂ)) * (ζ j : ℂ)) /
              (2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) ^ 2))) =
          (ζ i : ℂ) * (2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (∑ k : Fin 3, M j k * (ζ k : ℂ)) -
            (∑ k : Fin 3, ∑ l : Fin 3, M k l * (ζ k : ℂ) * (ζ l : ℂ)) * (ζ j : ℂ)) := by
        rw [← mul_div_assoc, mul_div_cancel₀ _ h2S2_ne]
      have hwi : (2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) ^ 2) *
          ((ζ j : ℂ) * ((2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (∑ k : Fin 3, M i k * (ζ k : ℂ)) -
            (∑ k : Fin 3, ∑ l : Fin 3, M k l * (ζ k : ℂ) * (ζ l : ℂ)) * (ζ i : ℂ)) /
              (2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) ^ 2))) =
          (ζ j : ℂ) * (2 * ((‖ζ‖ ^ 2 : ℝ) : ℂ) * (∑ k : Fin 3, M i k * (ζ k : ℂ)) -
            (∑ k : Fin 3, ∑ l : Fin 3, M k l * (ζ k : ℂ) * (ζ l : ℂ)) * (ζ i : ℂ)) := by
        rw [← mul_div_assoc, mul_div_cancel₀ _ h2S2_ne]
      rw [hwj, hwi]
      linear_combination 2 * hij
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2S2_ne)
  · rintro ⟨W, hW⟩
    ext i j
    change svFourierProj3D ζ M i j = 0
    unfold svFourierProj3D
    dsimp only
    simp_rw [hW, hS_sum, Fin.sum_univ_three]
    ring

/-- When `IsDivFreeAniso3D h` holds for a `C²` tensor `h`, `saintVenantSol3D h` collapses
pointwise to the pure biharmonic operator `Δ² h`! -/
theorem saintVenantSol3D_eq_biharmonic_of_divFree {h : AnisoMatR 3}
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => h z i j))
    (hdiv : IsDivFreeAniso3D h) (z : R3) (i j : Fin 3) :
    saintVenantSol3D h z i j =
      lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z := by
  have hdiv0 : ∀ r : Fin 3, (fun y => divAniso3D h y r) = fun _ => 0 := fun r =>
    funext fun y => hdiv y r
  have hdd0 : doubleDivAniso3D h = fun _ => 0 := by
    funext y
    unfold doubleDivAniso3D
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := (dR3_finsetSum_apply Finset.univ
      (fun l _ => (contDiff_nat_dR3 (m := 1) l
        (hh_cd k l : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) k y).symm
    rw [h1]
    have h0 : (fun x => ∑ l : Fin 3, dR3 l (fun w => h w k l) x) = fun _ => 0 :=
      funext fun x => hdiv x k
    rw [h0]; unfold dR3; simp
  have hlap0 : lapAnisoScalar3D (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by
    funext y; unfold lapAnisoScalar3D dR3; simp
  unfold saintVenantSol3D
  rw [hdiv0 j, hdiv0 i, hdd0, hlap0]
  unfold dR3; simp

/-! ## Section 3: Un-Gauged Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) Quantitative Logarithmic
    `L²` Stability & Quotient Uniqueness of `saintVenantSol3D` -/

lemma contDiff_saintVenantSol3D {m : ℕ} {h : AnisoMatR 3}
    (hh : ∀ i j : Fin 3, ContDiff ℝ ((m + 4 : ℕ) : ℕ∞) (fun z => h z i j))
    (i j : Fin 3) :
    ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => saintVenantSol3D h z i j) := by
  have hlap1 : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) (lapAnisoScalar3D (fun y => h y i j)) :=
    contDiff_lapAnisoScalar3D (m := m + 2) (hh i j)
  have hT1 : ContDiff ℝ ((m : ℕ) : ℕ∞)
      (lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j))) :=
    contDiff_lapAnisoScalar3D (m := m) hlap1
  have hdiv : ∀ r : Fin 3, ContDiff ℝ ((m + 3 : ℕ) : ℕ∞) (fun y => divAniso3D h y r) := fun r =>
    contDiff_finsetSum3D Finset.univ fun k _ =>
      contDiff_nat_dR3 (m := m + 3) k (hh r k : ContDiff ℝ (((m + 3) + 1 : ℕ) : ℕ∞) _)
  have hT2 : ContDiff ℝ ((m : ℕ) : ℕ∞)
      (dR3 i (lapAnisoScalar3D (fun y => divAniso3D h y j))) :=
    contDiff_nat_dR3 (m := m) i
      (contDiff_lapAnisoScalar3D (m := m + 1) (hdiv j : ContDiff ℝ (((m + 1) + 2 : ℕ) : ℕ∞) _))
  have hT3 : ContDiff ℝ ((m : ℕ) : ℕ∞)
      (dR3 j (lapAnisoScalar3D (fun y => divAniso3D h y i))) :=
    contDiff_nat_dR3 (m := m) j
      (contDiff_lapAnisoScalar3D (m := m + 1) (hdiv i : ContDiff ℝ (((m + 1) + 2 : ℕ) : ℕ∞) _))
  have hdd : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) (doubleDivAniso3D h) :=
    contDiff_finsetSum3D Finset.univ fun k _ =>
      contDiff_finsetSum3D Finset.univ fun l _ =>
        contDiff_nat_dR3 (m := m + 2) k
          (contDiff_nat_dR3 (m := m + 3) l (hh k l : ContDiff ℝ (((m + 3) + 1 : ℕ) : ℕ∞) _))
  have hT4 : ContDiff ℝ ((m : ℕ) : ℕ∞) (dR3 i (dR3 j (doubleDivAniso3D h))) :=
    contDiff_nat_dR3 (m := m) i
      (contDiff_nat_dR3 (m := m + 1) j (hdd : ContDiff ℝ (((m + 1) + 1 : ℕ) : ℕ∞) _))
  exact ((hT1.sub hT2).sub hT3).add hT4

lemma saintVenantSol3D_eq_zero_of_outside {R_0 : ℝ} {h : AnisoMatR 3}
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → h z = 0) {z : R3} (hz : R_0 < ‖z‖) :
    saintVenantSol3D h z = 0 := by
  have h_s : ∀ (r s : Fin 3) (w : R3), R_0 < ‖w‖ → h w r s = 0 :=
    fun r s w hw => by simp [hsupp w hw]
  ext i j
  change saintVenantSol3D h z i j = 0
  unfold saintVenantSol3D
  have h1 : lapAnisoScalar3D (lapAnisoScalar3D (fun y => h y i j)) z = 0 :=
    lapAnisoScalar3D_eq_zero_of_outside
      (fun w hw => lapAnisoScalar3D_eq_zero_of_outside (h_s i j) hw) hz
  have hdiv_s : ∀ (r : Fin 3) (w : R3), R_0 < ‖w‖ → divAniso3D h w r = 0 := fun r w hw => by
    unfold divAniso3D
    exact Finset.sum_eq_zero fun k _ => dR3_eq_zero_of_outside (h_s r k) k hw
  have h2 : dR3 i (lapAnisoScalar3D (fun y => divAniso3D h y j)) z = 0 :=
    dR3_eq_zero_of_outside (fun w hw => lapAnisoScalar3D_eq_zero_of_outside (hdiv_s j) hw) i hz
  have h3 : dR3 j (lapAnisoScalar3D (fun y => divAniso3D h y i)) z = 0 :=
    dR3_eq_zero_of_outside (fun w hw => lapAnisoScalar3D_eq_zero_of_outside (hdiv_s i) hw) j hz
  have hdd_s : ∀ w : R3, R_0 < ‖w‖ → doubleDivAniso3D h w = 0 := fun w hw => by
    unfold doubleDivAniso3D
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
      dR3_eq_zero_of_outside (fun u hu => dR3_eq_zero_of_outside (h_s k l) l hu) k hw
  have h4 : dR3 i (dR3 j (doubleDivAniso3D h)) z = 0 :=
    dR3_eq_zero_of_outside (fun w hw => dR3_eq_zero_of_outside hdd_s j hw) i hz
  rw [h1, h2, h3, h4]; ring

lemma saintVenantSol3D_isSymm {h : AnisoMatR 3}
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => h z i j))
    (hh_symm : ∀ z : R3, (h z).IsSymm) (z : R3) :
    (saintVenantSol3D h z).IsSymm := by
  ext i j
  change saintVenantSol3D h z j i = saintVenantSol3D h z i j
  have hij : (fun y => h y j i) = fun y => h y i j :=
    funext fun y => congrFun (congrFun (hh_symm y).eq i) j
  have hdd_cd : ContDiff ℝ (2 : ℕ∞) (doubleDivAniso3D h) :=
    contDiff_finsetSum3D Finset.univ fun k _ =>
      contDiff_finsetSum3D Finset.univ fun l _ =>
        contDiff_nat_dR3 (m := 2) k
          (contDiff_nat_dR3 (m := 3) l (hh_cd k l : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _))
  unfold saintVenantSol3D
  rw [hij, dR3_comm_of_contDiff_two hdd_cd j i z]
  ring

lemma saintVenantSol3D_sub {h₁ h₂ : AnisoMatR 3}
    (hh₁ : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => h₁ z i j))
    (hh₂ : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => h₂ z i j)) (z : R3) :
    saintVenantSol3D (fun y => h₁ y - h₂ y) z =
      saintVenantSol3D h₁ z - saintVenantSol3D h₂ z := by
  ext i j
  change saintVenantSol3D (fun y => h₁ y - h₂ y) z i j =
    saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j
  have hdiv_sub : ∀ r : Fin 3,
      (fun y => divAniso3D (fun x => h₁ x - h₂ x) y r) =
        fun y => divAniso3D h₁ y r - divAniso3D h₂ y r := fun r => by
    funext y
    unfold divAniso3D
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact dR3_sub_apply ((hh₁ r k).differentiable (by norm_num))
      ((hh₂ r k).differentiable (by norm_num)) k y
  have hdd_sub : doubleDivAniso3D (fun x => h₁ x - h₂ x) =
      fun y => doubleDivAniso3D h₁ y - doubleDivAniso3D h₂ y := by
    funext y
    have hsub_cd2 : ∀ k l : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => (h₁ z - h₂ z) k l) :=
      fun k l => ((hh₁ k l).sub (hh₂ k l)).of_le (by norm_num)
    rw [doubleDivAniso3D_eq_sum_dR3_div hsub_cd2 y,
      doubleDivAniso3D_eq_sum_dR3_div (fun k l => (hh₁ k l).of_le (by norm_num)) y,
      doubleDivAniso3D_eq_sum_dR3_div (fun k l => (hh₂ k l).of_le (by norm_num)) y]
    simp_rw [hdiv_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd1 : Differentiable ℝ (fun x => divAniso3D h₁ x k) :=
      (contDiff_finsetSum3D Finset.univ fun l _ =>
        contDiff_nat_dR3 (m := 3) l
          (hh₁ k l : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)).differentiable (by norm_num)
    have hd2 : Differentiable ℝ (fun x => divAniso3D h₂ x k) :=
      (contDiff_finsetSum3D Finset.univ fun l _ =>
        contDiff_nat_dR3 (m := 3) l
          (hh₂ k l : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)).differentiable (by norm_num)
    exact dR3_sub_apply hd1 hd2 k y
  unfold saintVenantSol3D
  have h1 : lapAnisoScalar3D (lapAnisoScalar3D (fun y => h₁ y i j - h₂ y i j)) z =
      lapAnisoScalar3D (lapAnisoScalar3D (fun y => h₁ y i j)) z -
        lapAnisoScalar3D (lapAnisoScalar3D (fun y => h₂ y i j)) z := by
    have hfun : lapAnisoScalar3D (fun y => h₁ y i j - h₂ y i j) =
        fun y => lapAnisoScalar3D (fun x => h₁ x i j) y -
          lapAnisoScalar3D (fun x => h₂ x i j) y :=
      funext fun y => lapAnisoScalar3D_sub ((hh₁ i j).of_le (by norm_num))
        ((hh₂ i j).of_le (by norm_num)) y
    rw [hfun]
    exact lapAnisoScalar3D_sub
      (contDiff_lapAnisoScalar3D (m := 2) (hh₁ i j : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _))
      (contDiff_lapAnisoScalar3D (m := 2) (hh₂ i j : ContDiff ℝ ((2 + 2 : ℕ) : ℕ∞) _)) z
  have h23 : ∀ (a b : Fin 3),
      dR3 a (lapAnisoScalar3D (fun y => divAniso3D (fun x => h₁ x - h₂ x) y b)) z =
        dR3 a (lapAnisoScalar3D (fun y => divAniso3D h₁ y b)) z -
          dR3 a (lapAnisoScalar3D (fun y => divAniso3D h₂ y b)) z := fun a b => by
    have hdv1 : ContDiff ℝ (3 : ℕ∞) (fun y => divAniso3D h₁ y b) :=
      contDiff_finsetSum3D Finset.univ fun l _ =>
        contDiff_nat_dR3 (m := 3) l (hh₁ b l : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
    have hdv2 : ContDiff ℝ (3 : ℕ∞) (fun y => divAniso3D h₂ y b) :=
      contDiff_finsetSum3D Finset.univ fun l _ =>
        contDiff_nat_dR3 (m := 3) l (hh₂ b l : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
    have hfun : lapAnisoScalar3D (fun y => divAniso3D (fun x => h₁ x - h₂ x) y b) =
        fun y => lapAnisoScalar3D (fun x => divAniso3D h₁ x b) y -
          lapAnisoScalar3D (fun x => divAniso3D h₂ x b) y := by
      funext y
      rw [hdiv_sub b]
      exact lapAnisoScalar3D_sub (hdv1.of_le (by norm_num)) (hdv2.of_le (by norm_num)) y
    rw [hfun]
    exact dR3_sub_apply
      ((contDiff_lapAnisoScalar3D (m := 1)
        (hdv1 : ContDiff ℝ ((1 + 2 : ℕ) : ℕ∞) _)).differentiable one_ne_zero)
      ((contDiff_lapAnisoScalar3D (m := 1)
        (hdv2 : ContDiff ℝ ((1 + 2 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) a z
  have h4 : dR3 i (dR3 j (doubleDivAniso3D (fun x => h₁ x - h₂ x))) z =
      dR3 i (dR3 j (doubleDivAniso3D h₁)) z - dR3 i (dR3 j (doubleDivAniso3D h₂)) z := by
    have hdd1 : ContDiff ℝ (2 : ℕ∞) (doubleDivAniso3D h₁) :=
      contDiff_finsetSum3D Finset.univ fun k _ =>
        contDiff_finsetSum3D Finset.univ fun l _ =>
          contDiff_nat_dR3 (m := 2) k
            (contDiff_nat_dR3 (m := 3) l (hh₁ k l : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _))
    have hdd2 : ContDiff ℝ (2 : ℕ∞) (doubleDivAniso3D h₂) :=
      contDiff_finsetSum3D Finset.univ fun k _ =>
        contDiff_finsetSum3D Finset.univ fun l _ =>
          contDiff_nat_dR3 (m := 2) k
            (contDiff_nat_dR3 (m := 3) l (hh₂ k l : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _))
    have hfun : dR3 j (doubleDivAniso3D (fun x => h₁ x - h₂ x)) =
        fun y => dR3 j (doubleDivAniso3D h₁) y - dR3 j (doubleDivAniso3D h₂) y := by
      funext y
      rw [hdd_sub]
      exact dR3_sub_apply (hdd1.differentiable (by norm_num))
        (hdd2.differentiable (by norm_num)) j y
    rw [hfun]
    exact dR3_sub_apply
      ((contDiff_nat_dR3 (m := 1) j
        (hdd1 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero)
      ((contDiff_nat_dR3 (m := 1) j
        (hdd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) _)).differentiable one_ne_zero) i z
  have hmat : (fun y => (h₁ y - h₂ y) i j) = fun y => h₁ y i j - h₂ y i j := rfl
  rw [hmat, h1, h23 i j, h23 j i, h4]
  ring

/-- Existence of an orthonormal basis `b` aligned with `ζ ≠ 0` (`ζ = ‖ζ‖ • b 2`) whose 3
great-circle probe directions `b 0`, `cos α • b 0 ± sin α • b 1` all lie strictly inside
the open cap `‖θ - θ₀‖ < η_dir` whenever `|⟪ζ, θ₀⟫| ≤ α * ‖ζ‖` (`α = min (1/2) (η_dir / 4)`). -/
lemma belt_orthonormalBasis_three_probes_3D {η_dir : ℝ} (hη_pos : 0 < η_dir)
    {θ₀ ζ : R3} (hθ₀ : ‖θ₀‖ = 1) (hζ0 : ζ ≠ 0)
    (hbelt : |⟪ζ, θ₀⟫| ≤ min (1 / 2 : ℝ) (η_dir / 4) * ‖ζ‖) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3,
      ζ = ‖ζ‖ • b 2 ∧
      ‖b 0 - θ₀‖ < η_dir ∧
      ‖Real.cos α • b 0 + Real.sin α • b 1 - θ₀‖ = ‖Real.cos α • b 0 + Real.sin α • b 1 - θ₀‖ ∧
      ‖(Real.cos α • b 0 + Real.sin α • b 1) - θ₀‖ < η_dir ∧
      ‖(Real.cos α • b 0 - Real.sin α • b 1) - θ₀‖ < η_dir ∧
      ‖Real.cos α • b 0 + Real.sin α • b 1‖ = 1 ∧
      ‖Real.cos α • b 0 - Real.sin α • b 1‖ = 1 := by
  intro α
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_le_η : α ≤ η_dir / 4 := min_le_right _ _
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  set u₂ : R3 := (‖ζ‖⁻¹ : ℝ) • ζ
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hζ_pos), inv_mul_cancel₀ hζ_pos.ne']
  set β : ℝ := ⟪u₂, θ₀⟫
  have hβ_abs : |β| ≤ α := by
    dsimp only [β, u₂]
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hζ_pos)]
    exact (inv_mul_le_iff₀ hζ_pos).mpr (by linarith [hbelt])
  have hβ_sq_le : β ^ 2 ≤ α ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg β) hβ_abs 2
  have hα_sq_le : α ^ 2 ≤ 1 / 4 := by
    calc α ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_le_half 2
      _ = 1 / 4 := by norm_num
  set w : R3 := θ₀ - β • u₂
  have hw_orth : ⟪u₂, w⟫ = 0 := by
    dsimp only [w]
    have hu₂_sq : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂_norm, one_pow]
    rw [inner_sub_right, real_inner_smul_right, hu₂_sq, mul_one]
    dsimp only [β]; ring
  have hw_sq : ‖w‖ ^ 2 = 1 - β ^ 2 := by
    have hθ_eq : θ₀ = w + β • u₂ := by dsimp only [w]; abel
    have h1 : ‖θ₀‖ ^ 2 = ‖w‖ ^ 2 + β ^ 2 := by
      conv_lhs => rw [hθ_eq]
      exact norm_add_smul_orth_sq hu₂_norm hw_orth β
    rw [hθ₀, one_pow] at h1
    linarith
  have hw_pos : 0 < ‖w‖ := by
    have h1 : (0 : ℝ) < ‖w‖ ^ 2 := by linarith
    nlinarith only [norm_nonneg w, h1]
  set u₀ : R3 := (‖w‖⁻¹ : ℝ) • w
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hu₀_orth : ⟪u₂, u₀⟫ = 0 := by
    dsimp only [u₀]; rw [real_inner_smul_right, hw_orth, mul_zero]
  have hu₀_dist : ‖u₀ - θ₀‖ ≤ (3 / 2 : ℝ) * α := by
    have h_inn : ⟪u₀, θ₀⟫ = ‖w‖ := by
      have hθ_eq : θ₀ = w + β • u₂ := by dsimp only [w]; abel
      rw [hθ_eq, inner_add_right, real_inner_smul_right, real_inner_comm u₂ u₀, hu₀_orth,
        mul_zero, add_zero]
      dsimp only [u₀]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', one_mul]
    have hdist_sq : ‖u₀ - θ₀‖ ^ 2 = 2 * (1 - ‖w‖) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₀_norm, hθ₀,
        real_inner_comm u₀ θ₀, h_inn]
      ring
    have h1mw : 1 - ‖w‖ ≤ β ^ 2 := by
      have hprod : (1 - ‖w‖) * (1 + ‖w‖) = β ^ 2 := by nlinarith only [hw_sq]
      have hnn : 0 ≤ 1 - ‖w‖ := by nlinarith only [hw_sq, sq_nonneg β, norm_nonneg w]
      nlinarith only [hprod, hnn, norm_nonneg w]
    have hsq_le : ‖u₀ - θ₀‖ ^ 2 ≤ ((3 / 2 : ℝ) * α) ^ 2 := by
      calc ‖u₀ - θ₀‖ ^ 2 = 2 * (1 - ‖w‖) := hdist_sq
        _ ≤ 2 * β ^ 2 := mul_le_mul_of_nonneg_left h1mw (by norm_num)
        _ ≤ 2 * α ^ 2 := mul_le_mul_of_nonneg_left hβ_sq_le (by norm_num)
        _ ≤ ((3 / 2 : ℝ) * α) ^ 2 := by nlinarith only [sq_nonneg α]
    nlinarith only [norm_nonneg (u₀ - θ₀), hα_pos, hsq_le]
  let v_pair : Fin 3 → R3 := fun k => if k = 0 then u₀ else u₂
  have hv_orth : Orthonormal ℝ (({(0 : Fin 3), (2 : Fin 3)} : Set (Fin 3)).domRestrict v_pair) := by
    refine ⟨fun ⟨a, ha⟩ => ?_, fun {x y} hxy => ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · simpa [v_pair] using hu₀_norm
      · simpa [v_pair] using hu₂_norm
    · rcases x with ⟨a, ha⟩
      rcases y with ⟨c, hc⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hc
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · exfalso; exact hxy rfl
      · change ⟪u₀, u₂⟫ = 0; rw [real_inner_comm u₂ u₀, hu₀_orth]
      · change ⟪u₂, u₀⟫ = 0; exact hu₀_orth
      · exfalso; exact hxy rfl
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = u₀ := by simpa [v_pair] using hb 0 (by simp)
  have hb2 : b 2 = u₂ := by simpa [v_pair] using hb 2 (by simp)
  set θ_p : R3 := Real.cos α • b 0 + Real.sin α • b 1
  set θ_m : R3 := Real.cos α • b 0 - Real.sin α • b 1
  have hb10 : ⟪b 1, Real.cos α • b 0⟫ = 0 := by
    rw [real_inner_smul_right, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
  have hθp_norm : ‖θ_p‖ = 1 := by
    have hsq : ‖θ_p‖ ^ 2 = 1 := by
      dsimp only [θ_p]
      rw [norm_add_smul_orth_sq (b.orthonormal.1 1) hb10 (Real.sin α), norm_smul,
        Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith only [norm_nonneg θ_p, hsq]
  have hθm_norm : ‖θ_m‖ = 1 := by
    have hsq : ‖θ_m‖ ^ 2 = 1 := by
      have hsub : θ_m = Real.cos α • b 0 + (-Real.sin α) • b 1 := by
        dsimp only [θ_m]; rw [sub_eq_add_neg, neg_smul]
      rw [hsub, norm_add_smul_orth_sq (b.orthonormal.1 1) hb10 (-Real.sin α), norm_smul,
        Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs, neg_sq, Real.cos_sq_add_sin_sq]
    nlinarith only [norm_nonneg θ_m, hsq]
  have hθp_b0 : ‖θ_p - b 0‖ ≤ α := by
    have hrew : θ_p - b 0 = (Real.cos α - 1) • b 0 + Real.sin α • b 1 := by
      dsimp only [θ_p]; ext k; simp; ring
    have hb10' : ⟪b 1, (Real.cos α - 1) • b 0⟫ = 0 := by
      rw [real_inner_smul_right, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
    have hsq : ‖θ_p - b 0‖ ^ 2 ≤ α ^ 2 := by
      rw [hrew, norm_add_smul_orth_sq (b.orthonormal.1 1) hb10' (Real.sin α), norm_smul,
        Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs]
      have hexp : (Real.cos α - 1) ^ 2 + Real.sin α ^ 2 =
          (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 - 2 * Real.cos α := by ring
      have hsc := Real.cos_sq_add_sin_sq α
      have hcos : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
      rw [hexp, hsc]; linarith
    nlinarith only [norm_nonneg (θ_p - b 0), hα_pos, hsq]
  have hθm_b0 : ‖θ_m - b 0‖ ≤ α := by
    have hrew : θ_m - b 0 = (Real.cos α - 1) • b 0 + (-Real.sin α) • b 1 := by
      dsimp only [θ_m]; ext k; simp; ring
    have hb10' : ⟪b 1, (Real.cos α - 1) • b 0⟫ = 0 := by
      rw [real_inner_smul_right, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
    have hsq : ‖θ_m - b 0‖ ^ 2 ≤ α ^ 2 := by
      rw [hrew, norm_add_smul_orth_sq (b.orthonormal.1 1) hb10' (-Real.sin α), norm_smul,
        Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs, neg_sq]
      have hexp : (Real.cos α - 1) ^ 2 + Real.sin α ^ 2 =
          (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 - 2 * Real.cos α := by ring
      have hsc := Real.cos_sq_add_sin_sq α
      have hcos : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
      rw [hexp, hsc]; linarith
    nlinarith only [norm_nonneg (θ_m - b 0), hα_pos, hsq]
  refine ⟨b, ?_, ?_, rfl, ?_, ?_, hθp_norm, hθm_norm⟩
  · rw [hb2]; dsimp only [u₂]; rw [smul_smul, mul_inv_cancel₀ hζ_pos.ne', one_smul]
  · rw [hb0]; linarith
  · calc ‖θ_p - θ₀‖ ≤ ‖θ_p - b 0‖ + ‖b 0 - θ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ α + (3 / 2 : ℝ) * α := add_le_add hθp_b0 (by rwa [hb0])
      _ < η_dir := by linarith
  · calc ‖θ_m - θ₀‖ ≤ ‖θ_m - b 0‖ + ‖b 0 - θ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ α + (3 / 2 : ℝ) * α := add_le_add hθm_b0 (by rwa [hb0])
      _ < η_dir := by linarith

/-- **Un-Gauged Equatorial Belt Fourier Bound for `saintVenantSol3D h`:**
For ANY un-gauged `C⁴` symmetric tensor `h : AnisoMatR 3` supported in `closedBall 0 R_0`,
direction-cap `rayTransform2` control `‖rayTransform2 h x θ‖ ≤ δ_ray` on `‖θ - θ₀‖ < η_dir` bounds
`‖𝓕 (saintVenantSol3D h · i j) ζ‖ ≤ (128 * R_0² / α²) * (2π ‖ζ‖)⁴ * δ_ray` on the entire visible
equatorial belt `|⟪ζ, θ₀⟫| ≤ α * ‖ζ‖`! -/
theorem ungauged_equatorial_belt_saintVenant_bound_3D {R_0 η_dir δ_ray : ℝ}
    (hR0 : 0 < R_0) (hη_pos : 0 < η_dir) (hδ_nn : 0 ≤ δ_ray)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h : AnisoMatR 3} (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => h z i j))
    (hhsym : ∀ z : R3, (h z).IsSymm)
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → h z = 0)
    (hcap_ray : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 h) x θ‖ ≤ δ_ray)
    {ζ : R3} (hζ0 : ζ ≠ 0)
    (hbelt : |⟪ζ, θ₀⟫| ≤ min (1 / 2 : ℝ) (η_dir / 4) * ‖ζ‖) (i j : Fin 3) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    ‖𝓕 (fun z => ((saintVenantSol3D h z i j : ℝ) : ℂ)) ζ‖ ≤
      (128 * R_0 ^ 2 / α ^ 2) * (2 * Real.pi * ‖ζ‖) ^ 4 * δ_ray := by
  intro α
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  obtain ⟨b, hζ_eq, hcap0, -, hcapp, hcapm, hθp_norm, hθm_norm⟩ :=
    belt_orthonormalBasis_three_probes_3D hη_pos hθ₀ hζ0 hbelt
  set θ_p : R3 := Real.cos α • b 0 + Real.sin α • b 1
  set θ_m : R3 := Real.cos α • b 0 - Real.sin α • b 1
  have hζ_b0 : ⟪ζ, b 0⟫ = 0 := by
    rw [hζ_eq, real_inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero]
  have hζ_b1 : ⟪ζ, b 1⟫ = 0 := by
    rw [hζ_eq, real_inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1), mul_zero]
  have hζ_θp : ⟪ζ, θ_p⟫ = 0 := by
    dsimp only [θ_p]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hζ_b0, hζ_b1]; ring
  have hζ_θm : ⟪ζ, θ_m⟫ = 0 := by
    dsimp only [θ_m]; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hζ_b0, hζ_b1]; ring
  let fh : SymTensor2 3 := realAnisoToSymTensor2 h
  have hfh_c : ∀ r s : Fin 3, Continuous (fun z => fh z r s) := fun r s =>
    Complex.continuous_ofReal.comp (hh_cd r s).continuous
  have hfh_supp : ∀ z : R3, R_0 < ‖z‖ → fh z = 0 := fun z hz => by
    ext r s; simp [fh, realAnisoToSymTensor2, hsupp z hz]
  let Mh : Matrix (Fin 3) (Fin 3) ℂ := fun r s => 𝓕 (fun z => fh z r s) ζ
  have hMh_sym : Mh.IsSymm := by
    ext r s
    have hrs : (fun z : R3 => ((h z s r : ℝ) : ℂ)) = fun z => ((h z r s : ℝ) : ℂ) :=
      funext fun z => congrArg Complex.ofReal (congrFun (congrFun (hhsym z).eq r) s)
    change 𝓕 (fun z => ((h z s r : ℝ) : ℂ)) ζ = 𝓕 (fun z => ((h z r s : ℝ) : ℂ)) ζ
    rw [hrs]
  let P : Matrix (Fin 3) (Fin 3) ℂ := svFourierProj3D ζ Mh
  have hP_sym : P.IsSymm := svFourierProj3D_isSymm ζ hMh_sym
  have hP_sol : ∀ r : Fin 3, ∑ s : Fin 3, P r s * (b 2 s : ℂ) = 0 := fun r => by
    have hb2_eq : b 2 = (‖ζ‖⁻¹ : ℝ) • ζ := by
      have h1 := congrArg (fun v : R3 => (‖ζ‖⁻¹ : ℝ) • v) hζ_eq
      rw [smul_smul, inv_mul_cancel₀ hζ_pos.ne', one_smul] at h1
      exact h1.symm
    rw [hb2_eq]
    have h1 : ∑ s : Fin 3, P r s * (((‖ζ‖⁻¹ : ℝ) • ζ) s : ℂ) =
        ((‖ζ‖⁻¹ : ℝ) : ℂ) * ∑ s : Fin 3, P r s * (ζ s : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
    rw [h1, svFourierProj3D_solenoidal ζ Mh r, mul_zero]
  -- Bound quadFormC P θ θ at b 0, θ_p, θ_m via quadFormC_svFourierProj3D_orth:
  have hQ_bound : ∀ {θ : R3}, ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪ζ, θ⟫ = 0 →
      ‖quadFormC P θ θ‖ ≤ ‖ζ‖ ^ 4 * (4 * R_0 ^ 2 * δ_ray) :=
    fun {θ} hθ hdir horth => by
      have hslice := fourier_slice_quadFormC_le_of_rayTransform2_le hR0 hδ_nn hfh_c hfh_supp
        hθ horth (fun x hx => hcap_ray θ x hθ hdir hx)
      dsimp only [P]
      rw [quadFormC_svFourierProj3D_orth horth Mh, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hslice (by positivity)
  have hentry := solenoidal_three_angle_entry_bound_3D hP_sym b hP_sol hα_pos hα_le
    (by positivity)
    (hQ_bound (b.orthonormal.1 0) hcap0 hζ_b0)
    (hQ_bound hθp_norm hcapp hζ_θp)
    (hQ_bound hθm_norm hcapm hζ_θm) i j
  rw [fourier_saintVenantSol3D_eq hh_cd hsupp ζ i j, norm_mul]
  have h2pi4 : ‖((2 * Real.pi : ℂ) ^ 4)‖ = (2 * Real.pi) ^ 4 := by
    have hcast : ((2 * Real.pi : ℂ) ^ 4) = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2pi4]
  calc (2 * Real.pi) ^ 4 * ‖P i j‖
      ≤ (2 * Real.pi) ^ 4 * ((32 / α ^ 2) * (‖ζ‖ ^ 4 * (4 * R_0 ^ 2 * δ_ray))) :=
        mul_le_mul_of_nonneg_left hentry (by positivity)
    _ = (128 * R_0 ^ 2 / α ^ 2) * (2 * Real.pi * ‖ζ‖) ^ 4 * δ_ray := by ring

/-- **Un-Gauged Two-Scale Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) Saint-Venant Boundary
Rigidity Estimate:**
Without ANY solenoidal gauge assumption on `h₁, h₂`, travel-time discrepancy
`|riemDist Ω (I + h₁) p q - riemDist Ω (I + h₂) p q| ≤ δ` across disjoint antipodal caps
`Γ_- × Γ_+` controls `∑_{i, j} ∫ (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j)²`! -/
theorem ungauged_disjoint_patch_saintVenant_two_scale_3D
    {R_0 R_Ω η_dir η_cap ε L_grad M_SV0 M_SV1 δ R' : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (_hMSV1_nn : 0 ≤ M_SV1) (hR'_pos : 0 < R')
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) p q| ≤ δ) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let L := 3 * R_0
    let δ_ray := 2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2
    let η_SV := (2048 * R_0 ^ 2 / α ^ 2) * R' ^ 4 * δ_ray
    let ε_R' := η_SV ^ ((1 / (2 : ℝ)) ^ N) *
      ((2 * M_SV0 + 1) * L ^ 3 * Real.exp (L * R')) ^ (1 - (1 / (2 : ℝ)) ^ N)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 ≤
      9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) := by
  intro α N L δ_ray η_SV ε_R'
  have hh₁_c1 : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j) :=
    fun i j => (hh₁_cd i j).of_le (by norm_num)
  have hh₂_c1 : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j) :=
    fun i j => (hh₂_cd i j).of_le (by norm_num)
  obtain ⟨hdisj, hcap_ray⟩ := disjoint_patch_riemDist_to_rayTransform2_cap_3D
    hR0_pos hR0_core hcap_ap hcap_le hδ_nn hε_nn hε_le hLg_nn hMw_le hθ₀
    hh₁_c1 hh₂_c1 hh₁_symm hh₂_symm hsupp₁ hsupp₂ hh₁_op hh₂_op hQ₁_lip hQ₂_lip hpatch_data
  refine ⟨hdisj, ?_⟩
  have hR_pos : 0 < R_Ω := by linarith
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  have hδray_nn : 0 ≤ δ_ray := by dsimp only [δ_ray]; positivity
  have hηSV_nn : 0 ≤ η_SV := by dsimp only [η_SV]; positivity
  let hd : AnisoMatR 3 := fun z => h₁ z - h₂ z
  have hhd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hd z i j) := fun i j =>
    (hh₁_cd i j).sub (hh₂_cd i j)
  have hhd_cd4 : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => hd z i j) := fun i j =>
    (hhd_cd5 i j).of_le (by norm_num)
  have hhd_symm : ∀ z : R3, (hd z).IsSymm := fun z => by
    ext r s
    have h1 : h₁ z s r = h₁ z r s := congrFun (congrFun (hh₁_symm z).eq r) s
    have h2 : h₂ z s r = h₂ z r s := congrFun (congrFun (hh₂_symm z).eq r) s
    change h₁ z s r - h₂ z s r = h₁ z r s - h₂ z r s
    rw [h1, h2]
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 := fun z hz => by
    simp [hd, hsupp₁ z hz, hsupp₂ z hz]
  have hSV_sub : ∀ z : R3, saintVenantSol3D hd z =
      saintVenantSol3D h₁ z - saintVenantSol3D h₂ z :=
    saintVenantSol3D_sub
      (fun i j => (hh₁_cd i j).of_le (by norm_num))
      (fun i j => (hh₂_cd i j).of_le (by norm_num))
  obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hθ₀
  set M_g : ℝ := 2 * M_SV0 + 1
  have hMg_nn : 0 ≤ M_g := by dsimp only [M_g]; linarith
  have hcomp : ∀ i j : Fin 3,
      ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 ≤
        (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2 := fun i j => by
    let g : R3 → ℂ := fun z => ((saintVenantSol3D hd z i j : ℝ) : ℂ)
    have hSV_c1 : ContDiff ℝ ((1 : ℕ) : ℕ∞) (fun z => saintVenantSol3D hd z i j) :=
      contDiff_saintVenantSol3D (m := 1)
        (fun r s => (hhd_cd5 r s : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
    have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hSV_c1
    have hg_box_supp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 := fun x hx => by
      have hgt := norm_gt_of_notMem_three_box_3D hR0_pos hx
      simp [g, saintVenantSol3D_eq_zero_of_outside hhd_supp hgt]
    have hg_bd : ∀ x ∈ boxSetND e3 L, ‖g x‖ ≤ M_g := fun x _ => by
      dsimp only [g]
      rw [Complex.norm_real, Real.norm_eq_abs, hSV_sub x]
      change |saintVenantSol3D h₁ x i j - saintVenantSol3D h₂ x i j| ≤ M_g
      have htri := abs_sub (saintVenantSol3D h₁ x i j) (saintVenantSol3D h₂ x i j)
      have h1 := hSV₁_bd x i j
      have h2 := hSV₂_bd x i j
      dsimp only [M_g]; linarith
    set M_exp : ℝ := M_g * L ^ 3 * Real.exp (L * R')
    set δ_belt : ℝ := min η_SV M_exp
    have hδb_nn : 0 ≤ δ_belt := le_min hηSV_nn (by dsimp only [M_exp]; positivity)
    have hδb_le : δ_belt ≤ M_exp := min_le_right _ _
    have hball : ∀ ξ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
        ‖boxFourier3D L g ξ‖ ≤ δ_belt := fun ξ hξ => by
      refine le_min ?_ ?_
      · obtain ⟨hξ_ne, hξ_belt⟩ :=
          equatorial_ball_subset_belt_3D hR'_pos hα_pos hα_le hθ₀ he_norm he_orth hξ
        rw [boxFourier3D_eq_fourier_rescaled hg_box_supp ξ]
        set c_pi : ℝ := -(2 * Real.pi)⁻¹
        have hc_abs : |c_pi| = (2 * Real.pi)⁻¹ := by
          dsimp only [c_pi]; rw [abs_neg, abs_of_pos (by positivity)]
        have hc_ne : c_pi ≠ 0 :=
          neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
        have hζ_ne : c_pi • ξ ≠ 0 := smul_ne_zero hc_ne hξ_ne
        have hζ_belt : |⟪c_pi • ξ, θ₀⟫| ≤ α * ‖c_pi • ξ‖ := by
          rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, hc_abs]
          calc (2 * Real.pi)⁻¹ * |⟪ξ, θ₀⟫|
              ≤ (2 * Real.pi)⁻¹ * (α * ‖ξ‖) :=
                mul_le_mul_of_nonneg_left hξ_belt (by positivity)
            _ = α * ((2 * Real.pi)⁻¹ * ‖ξ‖) := by ring
        have hbelt_bd := ungauged_equatorial_belt_saintVenant_bound_3D hR0_pos hη_dir_pos
          hδray_nn hθ₀ hhd_cd4 hhd_symm hhd_supp hcap_ray hζ_ne hζ_belt i j
        have h2pi_norm : 2 * Real.pi * ‖c_pi • ξ‖ = ‖ξ‖ := by
          rw [norm_smul, Real.norm_eq_abs, hc_abs, ← mul_assoc,
            mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
        have hξ_le_2R : ‖ξ‖ ≤ 2 * R' := by
          have hd : ‖ξ - R' • e_perp‖ ≤ (α / 2) * R' := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
          have hc_norm : ‖R' • e_perp‖ = R' := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR'_pos, he_norm, mul_one]
          have htri := norm_le_norm_add_norm_sub' ξ (R' • e_perp)
          rw [hc_norm] at htri
          nlinarith only [htri, hd, hα_le, hR'_pos]
        have hξ4 : ‖ξ‖ ^ 4 ≤ 16 * R' ^ 4 := by
          calc ‖ξ‖ ^ 4 ≤ (2 * R') ^ 4 := pow_le_pow_left₀ (norm_nonneg ξ) hξ_le_2R 4
            _ = 16 * R' ^ 4 := by ring
        rw [h2pi_norm] at hbelt_bd
        calc ‖𝓕 g (c_pi • ξ)‖
            ≤ (128 * R_0 ^ 2 / α ^ 2) * ‖ξ‖ ^ 4 * δ_ray := hbelt_bd
          _ ≤ (128 * R_0 ^ 2 / α ^ 2) * (16 * R' ^ 4) * δ_ray :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hξ4 (by positivity)) hδray_nn
          _ = η_SV := by dsimp only [η_SV]; ring
      · calc ‖boxFourier3D L g ξ‖
            ≤ M_g * L ^ 3 := norm_boxFourier3D_le_vol hL_pos hMg_nn hg_cd.continuous hg_bd ξ
          _ ≤ M_g * L ^ 3 * Real.exp (L * R') :=
              le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    have hprop := equatorial_hadamard_boxFourier_propagation_3D hL_pos hMg_nn hR'_pos
      hα_pos hα_le hδb_nn hδb_le he_norm hg_cd.continuous hg_bd hball
    have hεR_nn : 0 ≤ ε_R' := by dsimp only [ε_R']; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R' → ‖boxFourier3D L g ξ‖ ≤ ε_R' := fun ξ hξ => by
      have h1 := hprop ξ hξ
      have hrpow : δ_belt ^ ((1 / (2 : ℝ)) ^ N) ≤ η_SV ^ ((1 / (2 : ℝ)) ^ N) :=
        Real.rpow_le_rpow hδb_nn (min_le_left _ _) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right hrpow (by positivity))
    have hplan := plancherel_box_fourier_split_3D hL_pos hR'_pos hεR_nn hg_cd hg_box_supp hlow
    have hint_eq : (∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2) =
        ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 := by
      have hpt : ∀ z : R3,
          (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 = ‖g z‖ ^ 2 := fun z => by
        dsimp only [g]
        rw [hSV_sub z]
        change (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 =
          ‖((saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j : ℝ) : ℂ)‖ ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hpt]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hg_box_supp x hx, norm_zero, zero_pow two_ne_zero]).symm
    have htail : ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤
        12 * L ^ 3 * M_SV1 ^ 2 := by
      have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
        have hmp := measurePreserving_boxCoordEquiv e3
        have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
          rw [← preimage_boxCoordEquiv_boxSetND e3 L]
          exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
        rw [hpre, volume_boxCube 3 hL_pos.le, ENNReal.toReal_ofReal (by positivity)]
      have hper_k : ∀ k : Fin 3,
          ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤ 4 * L ^ 3 * M_SV1 ^ 2 := fun k => by
        have hdj_c : Continuous (fun x : R3 => ‖dirDeriv e3 k g x‖ ^ 2) :=
          (((ContinuousLinearMap.apply ℝ ℂ (e3 k)).continuous.comp
            (hg_cd.continuous_fderiv one_ne_zero)).norm).pow 2
        have hconst : ∫ _x in boxSetND e3 L, (4 * M_SV1 ^ 2) = 4 * L ^ 3 * M_SV1 ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_boxSet3DR_3D L hdj_c)
          (integrableOn_boxSet3DR_3D L continuous_const) (measurableSet_boxSetND e3 L) fun x _ => ?_
        have hSV1_c1 := contDiff_saintVenantSol3D (m := 1)
          (fun r s => (hh₁_cd r s : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
        have hSV2_c1 := contDiff_saintVenantSol3D (m := 1)
          (fun r s => (hh₂_cd r s : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
        have hd_eq : dirDeriv e3 k g x =
            ((dR3 k (fun y => saintVenantSol3D h₁ y i j) x -
              dR3 k (fun y => saintVenantSol3D h₂ y i j) x : ℝ) : ℂ) := by
          have h1 := dirDeriv_ofReal_eq_dR3 (hSV_c1.differentiable one_ne_zero) k x
          have hfun_sub : (fun y => saintVenantSol3D hd y i j) =
              fun y => saintVenantSol3D h₁ y i j - saintVenantSol3D h₂ y i j :=
            funext fun y => by rw [hSV_sub y]; rfl
          dsimp only [g]
          rw [h1, hfun_sub, dR3_sub_apply (hSV1_c1.differentiable one_ne_zero)
            (hSV2_c1.differentiable one_ne_zero) k x]
        rw [hd_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have habs : |dR3 k (fun y => saintVenantSol3D h₁ y i j) x -
            dR3 k (fun y => saintVenantSol3D h₂ y i j) x| ≤ 2 * M_SV1 := by
          calc _ ≤ |dR3 k (fun y => saintVenantSol3D h₁ y i j) x| +
                |dR3 k (fun y => saintVenantSol3D h₂ y i j) x| := abs_sub _ _
            _ ≤ M_SV1 + M_SV1 := add_le_add (hSV₁_d x i j k) (hSV₂_d x i j k)
            _ = 2 * M_SV1 := by ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        linarith [show (2 * M_SV1) ^ 2 = 4 * M_SV1 ^ 2 by ring]
      calc ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2
          ≤ ∑ _k : Fin 3, (4 * L ^ 3 * M_SV1 ^ 2) := Finset.sum_le_sum fun k _ => hper_k k
        _ = 12 * L ^ 3 * M_SV1 ^ 2 := by simp; ring
    rw [hint_eq]
    calc ∫ x in boxSetND e3 L, ‖g x‖ ^ 2
        ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 +
            (1 / R' ^ 2) * ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 := hplan
      _ ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (1 / R' ^ 2) * (12 * L ^ 3 * M_SV1 ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by positivity))
      _ = (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2 := by ring
  calc ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2
      ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
          ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcomp i j
    _ = 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) := by
        simp; ring

/-- General polynomial-exponential domination `s^m exp(-c s) ≤ ((m + 2) / c)^(m + 2) / s²` for all
`m : ℕ` and `s, c > 0`! -/
lemma pow_mul_exp_neg_le_inv_sq (m : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    s ^ m * Real.exp (-c * s) ≤ (((m + 2 : ℕ) : ℝ) / c) ^ (m + 2) / s ^ 2 := by
  have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  set u : ℝ := (c / ((m + 2 : ℕ) : ℝ)) * s
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_le : u ≤ Real.exp u := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
  have hpow : u ^ (m + 2) ≤ Real.exp (c * s) := by
    calc u ^ (m + 2) ≤ (Real.exp u) ^ (m + 2) := pow_le_pow_left₀ hu_pos.le hu_le (m + 2)
      _ = Real.exp (((m + 2 : ℕ) : ℝ) * u) := (Real.exp_nat_mul u (m + 2)).symm
      _ = Real.exp (c * s) := by
          congr 1; dsimp only [u]; field_simp [hm_pos.ne']
  have hprod : u ^ (m + 2) * Real.exp (-c * s) ≤ 1 := by
    calc u ^ (m + 2) * Real.exp (-c * s)
        ≤ Real.exp (c * s) * Real.exp (-c * s) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp (c * s + (-c * s)) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  rw [le_div_iff₀ (by positivity)]
  have hrew : (s ^ m * Real.exp (-c * s)) * s ^ 2 =
      ((((m + 2 : ℕ) : ℝ) / c) ^ (m + 2)) * (u ^ (m + 2) * Real.exp (-c * s)) := by
    dsimp only [u]
    have h1 : (((m + 2 : ℕ) : ℝ) / c) ^ (m + 2) * ((c / ((m + 2 : ℕ) : ℝ)) * s) ^ (m + 2) =
        s ^ (m + 2) := by
      rw [← mul_pow]
      have hbase : (((m + 2 : ℕ) : ℝ) / c) * ((c / ((m + 2 : ℕ) : ℝ)) * s) = s := by
        field_simp [hc.ne', hm_pos.ne']
      rw [hbase]
    calc (s ^ m * Real.exp (-c * s)) * s ^ 2
        = (s ^ m * s ^ 2) * Real.exp (-c * s) := by ring
      _ = s ^ (m + 2) * Real.exp (-c * s) := by rw [pow_add]
      _ = (((((m + 2 : ℕ) : ℝ) / c) ^ (m + 2)) *
            (((c / ((m + 2 : ℕ) : ℝ)) * s) ^ (m + 2))) * Real.exp (-c * s) := by rw [h1]
      _ = ((((m + 2 : ℕ) : ℝ) / c) ^ (m + 2)) *
            ((((c / ((m + 2 : ℕ) : ℝ)) * s) ^ (m + 2)) * Real.exp (-c * s)) := by ring
  rw [hrew]
  exact mul_le_of_le_one_right (by positivity) hprod

/-- **Headline Gauge-Free Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) 3D Near-Flat Boundary
Rigidity Quantitative Logarithmic `L²` Stability Theorem:**
For **arbitrary un-gauged** `C⁵` near-flat metrics `g₁ = I + h₁`, `g₂ = I + h₂` supported in
`closedBall 0 R_0`, choosing `R' = (θ_α / (4 L)) * log(1 / η_0)` proves that travel-time discrepancy
`|riemDist Ω (I + h₁) p q - riemDist Ω (I + h₂) p q| ≤ δ` across strictly disjoint antipodal
boundary patches `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`) satisfies the closed-form logarithmic `L²(ℝ³)`
stability bound on the gauge-invariant Saint-Venant tensor:
`∑_{i, j} ∫ (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j)² ≤ C_SV / (log(1 / η_0))²`! -/
theorem ungauged_disjoint_patch_saintVenant_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_grad M_SV0 M_SV1 δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLg_nn : 0 ≤ L_grad) (hMw_le : (R_Ω * L_grad) * ε ≤ 1 / 2)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hpatch_data : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) p q| ≤ δ)
    (hη_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2))
    (hη_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2) < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_0 := (2048 * R_0 ^ 2 / α ^ 2) *
      (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 ≤
      C_SV / (Real.log (1 / η_0)) ^ 2 := by
  intro α N θ_α L η_0 A_base C_SV
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hθ_pos : 0 < θ_α := by dsimp only [θ_α]; positivity
  have hθ_le1 : θ_α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set s : ℝ := Real.log (1 / η_0)
  have hs_pos : 0 < s := Real.log_pos (one_lt_one_div hη_pos hη_lt1)
  set R' : ℝ := (θ_α / (4 * L)) * s
  have hR'_pos : 0 < R' := by dsimp only [R']; positivity
  obtain ⟨hdisj, htwo⟩ := ungauged_disjoint_patch_saintVenant_two_scale_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδ_nn hε_nn hε_le hLg_nn hMw_le
    hMSV0_nn hMSV1_nn hR'_pos hθ₀ hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp₁ hsupp₂
    hh₁_op hh₂_op hQ₁_lip hQ₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d hpatch_data
  refine ⟨hdisj, ?_⟩
  set M_g : ℝ := 2 * M_SV0 + 1
  set ε_R' : ℝ := (R' ^ 4 * η_0) ^ θ_α * (M_g * L ^ 3 * Real.exp (L * R')) ^ (1 - θ_α)
  have htwo' : ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2 ≤
      9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) := by
    have hbase_eq :
        (2048 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4) ^ 2) * R' ^ 4 *
          (2 * δ + 12 * R_Ω * (5 + 9 * (R_Ω * L_grad) ^ 2) * ε ^ 2) =
        R' ^ 4 * η_0 := by
      dsimp only [η_0, α]; ring
    exact htwo.trans_eq (by dsimp only [ε_R', M_g, θ_α, L, α, N]; rw [hbase_eq])
  have hLR' : L * R' = (θ_α / 4) * s := by dsimp only [R']; field_simp [hL_pos.ne']
  have hη_eq : η_0 = Real.exp (-s) := by
    dsimp only [s]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη_pos]
  -- Bound (R'^4)^θ_α ≤ (1 + (θ_α / (4 L))^4) * (1 + s^4):
  have hR4_rpow : (R' ^ 4) ^ θ_α ≤ (1 + (θ_α / (4 * L)) ^ 4) * (1 + s ^ 4) := by
    have h1 : (R' ^ 4) ^ θ_α ≤ (1 + R' ^ 4) ^ θ_α :=
      Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) hθ_pos.le
    have h2 : (1 + R' ^ 4) ^ θ_α ≤ (1 + R' ^ 4) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) < R' ^ 4 by positivity]) hθ_le1
    rw [Real.rpow_one] at h2
    have h3 : 1 + R' ^ 4 ≤ (1 + (θ_α / (4 * L)) ^ 4) * (1 + s ^ 4) := by
      dsimp only [R']; rw [mul_pow]
      have hnn1 : 0 ≤ (θ_α / (4 * L)) ^ 4 := by positivity
      have hnn2 : 0 ≤ s ^ 4 := by positivity
      nlinarith only [hnn1, hnn2]
    exact (h1.trans h2).trans h3
  have hMgL_rpow : (M_g * L ^ 3) ^ (1 - θ_α) ≤ 1 + M_g * L ^ 3 := by
    have h1 : (M_g * L ^ 3) ^ (1 - θ_α) ≤ (1 + M_g * L ^ 3) ^ (1 - θ_α) :=
      Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) (by linarith)
    have h2 : (1 + M_g * L ^ 3) ^ (1 - θ_α) ≤ (1 + M_g * L ^ 3) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le
        (by linarith [show (0 : ℝ) ≤ M_g * L ^ 3 by positivity]) (by linarith)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have hexp_rpow : (Real.exp (L * R')) ^ (1 - θ_α) ≤ Real.exp ((θ_α / 4) * s) := by
    calc (Real.exp (L * R')) ^ (1 - θ_α)
        ≤ (Real.exp (L * R')) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity)) (by linarith)
      _ = Real.exp ((θ_α / 4) * s) := by rw [Real.rpow_one, hLR']
  have hε_le : ε_R' ≤ A_base * (1 + s ^ 4) * Real.exp (-(3 * θ_α / 4) * s) := by
    dsimp only [ε_R']
    rw [Real.mul_rpow (by positivity) hη_pos.le, Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    have hη_pow : η_0 ^ θ_α = Real.exp (-θ_α * s) := by
      rw [hη_eq, ← Real.exp_mul]; congr 1; ring
    rw [hη_pow]
    calc ((R' ^ 4) ^ θ_α * Real.exp (-θ_α * s)) *
            ((M_g * L ^ 3) ^ (1 - θ_α) * (Real.exp (L * R')) ^ (1 - θ_α))
        ≤ (((1 + (θ_α / (4 * L)) ^ 4) * (1 + s ^ 4)) * Real.exp (-θ_α * s)) *
            ((1 + M_g * L ^ 3) * Real.exp ((θ_α / 4) * s)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hR4_rpow (Real.exp_pos _).le)
            (mul_le_mul hMgL_rpow hexp_rpow (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = A_base * (1 + s ^ 4) * (Real.exp (-θ_α * s) * Real.exp ((θ_α / 4) * s)) := by
          dsimp only [A_base, M_g]; ring
      _ = A_base * (1 + s ^ 4) * Real.exp (-(3 * θ_α / 4) * s) := by
          rw [← Real.exp_add]; congr 2; ring
  have h1s4_sq : (1 + s ^ 4) ^ 2 ≤ 2 + 2 * s ^ 8 := by
    nlinarith only [sq_nonneg (1 - s ^ 4)]
  have hε2_le : ε_R' ^ 2 ≤ A_base ^ 2 * (2 + 2 * s ^ 8) * Real.exp (-(3 * θ_α / 2) * s) := by
    have h1 := pow_le_pow_left₀ (by dsimp only [ε_R']; positivity) hε_le 2
    have hexp2 : (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 = Real.exp (-(3 * θ_α / 2) * s) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc ε_R' ^ 2 ≤ (A_base * (1 + s ^ 4) * Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := h1
      _ = A_base ^ 2 * (1 + s ^ 4) ^ 2 * (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := by ring
      _ = A_base ^ 2 * (1 + s ^ 4) ^ 2 * Real.exp (-(3 * θ_α / 2) * s) := by rw [hexp2]
      _ ≤ A_base ^ 2 * (2 + 2 * s ^ 8) * Real.exp (-(3 * θ_α / 2) * s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1s4_sq (sq_nonneg A_base)) (Real.exp_pos _).le
  have hdom3 := pow_mul_exp_neg_le_inv_sq 3 hs_pos (c := 3 * θ_α / 2) (by positivity)
  have hdom11 := pow_mul_exp_neg_le_inv_sq 11 hs_pos (c := 3 * θ_α / 2) (by positivity)
  have h5c : ((3 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 10 / (3 * θ_α) := by
    push_cast; field_simp [hθ_pos.ne']; ring
  have h13c : ((11 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 26 / (3 * θ_α) := by
    push_cast; field_simp [hθ_pos.ne']; ring
  rw [h5c] at hdom3
  rw [h13c] at hdom11
  have hlow_term : (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 ≤
      (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
        (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13)) / s ^ 2 := by
    have hR3 : R' ^ 3 / Real.pi ^ 3 = (θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3 := by
      dsimp only [R']; field_simp [hL_pos.ne', Real.pi_ne_zero]; ring
    calc (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2
        ≤ ((θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3) *
            (A_base ^ 2 * (2 + 2 * s ^ 8) * Real.exp (-(3 * θ_α / 2) * s)) := by
          rw [hR3]; exact mul_le_mul_of_nonneg_left hε2_le (by positivity)
      _ = ((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * (s ^ 3 * Real.exp (-(3 * θ_α / 2) * s)) +
              2 * (s ^ 11 * Real.exp (-(3 * θ_α / 2) * s))) := by ring
      _ ≤ ((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * ((10 / (3 * θ_α)) ^ 5 / s ^ 2) +
              2 * ((26 / (3 * θ_α)) ^ 13 / s ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hdom3 (by norm_num))
              (mul_le_mul_of_nonneg_left hdom11 (by norm_num)))
            (by positivity)
      _ = (((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13)) / s ^ 2 := by ring
  have hhigh_term : (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2 =
      ((192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2) / s ^ 2 := by
    dsimp only [R']; field_simp [hL_pos.ne', hθ_pos.ne', hs_pos.ne']; ring
  calc ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : R3, (saintVenantSol3D h₁ z i j - saintVenantSol3D h₂ z i j) ^ 2
      ≤ 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) := htwo'
    _ ≤ 9 * ((((A_base ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
          (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13)) / s ^ 2 +
          ((192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2) / s ^ 2) := by
        rw [hhigh_term]
        exact mul_le_mul_of_nonneg_left (add_le_add hlow_term le_rfl) (by norm_num)
    _ = C_SV / s ^ 2 := by dsimp only [C_SV]; ring

/-- **Un-Gauged Direction-Cap Diffeomorphism-Quotient Uniqueness:**
If two **arbitrary un-gauged** `C⁵` symmetric perturbations `h₁, h₂` supported in `closedBall 0 R_0`
have equal `rayTransform2` on ANY open direction cap `‖θ - θ₀‖ < η_dir` (`0 < η_dir`), then:
1. `saintVenantSol3D h₁ z = saintVenantSol3D h₂ z` **pointwise for every `z ∈ ℝ³`**; AND
2. At every nonzero frequency `ζ ≠ 0`, `𝓕 (h₁ - h₂) ζ` is pure longitudinal diffeomorphism gauge:
   `∃ W : Fin 3 → ℂ, ∀ i j, 𝓕 (h₁_{ij} - h₂_{ij}) ζ = ζ_i W_j + ζ_j W_i`! -/
theorem ungauged_disjoint_patch_rayTransform2_quotient_uniqueness_3D
    {R_0 η_dir : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {h₁ h₂ : AnisoMatR 3}
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0) (hsupp₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hcap_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 h₁) x θ =
        rayTransform2 (realAnisoToSymTensor2 h₂) x θ) :
    (∀ z : R3, saintVenantSol3D h₁ z = saintVenantSol3D h₂ z) ∧
    (∀ ζ : R3, ζ ≠ 0 →
      ∃ W : Fin 3 → ℂ, ∀ i j : Fin 3,
        𝓕 (fun z => ((h₁ z i j - h₂ z i j : ℝ) : ℂ)) ζ =
          (ζ i : ℂ) * W j + (ζ j : ℂ) * W i) := by
  set α : ℝ := min (1 / 2 : ℝ) (η_dir / 4)
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  let hd : AnisoMatR 3 := fun z => h₁ z - h₂ z
  have hhd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hd z i j) := fun i j =>
    (hh₁_cd i j).sub (hh₂_cd i j)
  have hhd_cd4 : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => hd z i j) := fun i j =>
    (hhd_cd5 i j).of_le (by norm_num)
  have hhd_symm : ∀ z : R3, (hd z).IsSymm := fun z => by
    ext r s
    have h1 : h₁ z s r = h₁ z r s := congrFun (congrFun (hh₁_symm z).eq r) s
    have h2 : h₂ z s r = h₂ z r s := congrFun (congrFun (hh₂_symm z).eq r) s
    change h₁ z s r - h₂ z s r = h₁ z r s - h₂ z r s; rw [h1, h2]
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 := fun z hz => by
    simp [hd, hsupp₁ z hz, hsupp₂ z hz]
  have hcap_ray0 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 hd) x θ‖ ≤ 0 := fun θ x hθ hdir hx => by
    have hh1_c1 : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j) :=
      fun i j => (hh₁_cd i j).of_le (by norm_num)
    have hh2_c1 : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j) :=
      fun i j => (hh₂_cd i j).of_le (by norm_num)
    have hint_ray : ∀ {m : AnisoMatR 3},
        (∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => m z i j)) →
        (∀ z : R3, R_0 < ‖z‖ → m z = 0) →
        Integrable (fun s : ℝ => rayDirQuad θ m (x + s • θ)) volume :=
      fun {m} hm_cd hm_s => by
        have hcs : HasCompactSupport (fun s : ℝ => rayDirQuad θ m (x + s • θ)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R_0) (b := R_0))
            fun s hs => by
              rw [Set.mem_Icc]; by_contra hout
              have hgt_s : R_0 < |s| := by
                simp only [not_and_or, not_le] at hout
                rcases hout with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              have hs2 : R_0 ^ 2 < s ^ 2 := by
                have htmp := pow_lt_pow_left₀ hgt_s hR0_pos.le two_ne_zero
                rwa [sq_abs] at htmp
              have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
                rw [norm_add_smul_orth_sq hθ hx s]; nlinarith [sq_nonneg ‖x‖]
              have hnorm : R_0 < ‖x + s • θ‖ := by
                nlinarith [norm_nonneg (x + s • θ), hR0_pos, hnsq]
              exact hs (by simp [rayDirQuad, hm_s _ hnorm])
        have hc : Continuous (fun s : ℝ => rayDirQuad θ m (x + s • θ)) :=
          (contDiff_rayDirQuad (θ := θ) hm_cd).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))
        exact hc.integrable_of_hasCompactSupport hcs
    have hdiff : rayTransform2 (realAnisoToSymTensor2 hd) x θ =
        rayTransform2 (realAnisoToSymTensor2 h₁) x θ -
          rayTransform2 (realAnisoToSymTensor2 h₂) x θ := by
      rw [rayTransform2_realAniso_eq, rayTransform2_realAniso_eq, rayTransform2_realAniso_eq]
      have hpt : (fun s : ℝ => rayDirQuad θ hd (x + s • θ)) =
          fun s => rayDirQuad θ h₁ (x + s • θ) - rayDirQuad θ h₂ (x + s • θ) :=
        funext fun s => by unfold rayDirQuad hd; simp [Matrix.sub_mulVec, dotProduct_sub]
      rw [hpt, integral_sub (hint_ray hh1_c1 hsupp₁) (hint_ray hh2_c1 hsupp₂),
        Complex.ofReal_sub]
    rw [hdiff, hcap_eq θ x hθ hdir hx, sub_self, norm_zero]
  obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hθ₀
  have hSV_zero : ∀ z : R3, saintVenantSol3D hd z = 0 := by
    have hentry0 : ∀ (i j : Fin 3) (z : R3), saintVenantSol3D hd z i j = 0 := fun i j => by
      let g : R3 → ℂ := fun z => ((saintVenantSol3D hd z i j : ℝ) : ℂ)
      have hSV_c1 := contDiff_saintVenantSol3D (m := 1)
        (fun r s => (hhd_cd5 r s : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
      have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hSV_c1
      have hg_box_supp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 := fun x hx => by
        simp [g, saintVenantSol3D_eq_zero_of_outside hhd_supp
          (norm_gt_of_notMem_three_box_3D hR0_pos hx)]
      obtain ⟨Mg_raw, hMg_raw⟩ :=
        (isCompact_closedBall (0 : R3) (Real.sqrt 3 * (L / 2))).exists_bound_of_continuousOn
          hg_cd.continuous.continuousOn
      set Mg : ℝ := max Mg_raw 0
      have hMg_nn : 0 ≤ Mg := le_max_right _ _
      have hg_bd : ∀ x ∈ boxSetND e3 L, ‖g x‖ ≤ Mg := fun x hx => by
        have hmem : x ∈ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L / 2)) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact norm_le_sqrt3_half_L_of_mem_3D hL_pos hx
        exact (hMg_raw x hmem).trans (le_max_left _ _)
      set C_tail : ℝ := ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2
      have hCtail_nn : 0 ≤ C_tail :=
        Finset.sum_nonneg fun k _ => setIntegral_nonneg (measurableSet_boxSetND e3 L)
          fun _ _ => sq_nonneg _
      have hfor_R' : ∀ R' : ℝ, 0 < R' →
          ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 ≤ (1 / R' ^ 2) * C_tail := fun R' hR' => by
        have hball0 : ∀ ξ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
            ‖boxFourier3D L g ξ‖ ≤ 0 := fun ξ hξ => by
          obtain ⟨hξ_ne, hξ_belt⟩ :=
            equatorial_ball_subset_belt_3D hR' hα_pos hα_le hθ₀ he_norm he_orth hξ
          rw [boxFourier3D_eq_fourier_rescaled hg_box_supp ξ]
          set c_pi : ℝ := -(2 * Real.pi)⁻¹
          have hc_abs : |c_pi| = (2 * Real.pi)⁻¹ := by
            dsimp only [c_pi]; rw [abs_neg, abs_of_pos (by positivity)]
          have hc_ne : c_pi ≠ 0 :=
            neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
          have hζ_belt : |⟪c_pi • ξ, θ₀⟫| ≤ α * ‖c_pi • ξ‖ := by
            rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, hc_abs]
            calc (2 * Real.pi)⁻¹ * |⟪ξ, θ₀⟫|
                ≤ (2 * Real.pi)⁻¹ * (α * ‖ξ‖) :=
                  mul_le_mul_of_nonneg_left hξ_belt (by positivity)
              _ = α * ((2 * Real.pi)⁻¹ * ‖ξ‖) := by ring
          have hb := ungauged_equatorial_belt_saintVenant_bound_3D hR0_pos hη_dir_pos le_rfl
            hθ₀ hhd_cd4 hhd_symm hhd_supp hcap_ray0 (smul_ne_zero hc_ne hξ_ne) hζ_belt i j
          simpa using hb
        have hprop0 := equatorial_hadamard_boxFourier_propagation_3D hL_pos hMg_nn hR'
          hα_pos hα_le le_rfl (by positivity) he_norm hg_cd.continuous hg_bd hball0
        have hlow0 : ∀ ξ : R3, ‖ξ‖ ≤ R' → ‖boxFourier3D L g ξ‖ ≤ 0 := fun ξ hξ => by
          have h1 := hprop0 ξ hξ
          have hθ_ne : ((1 / (2 : ℝ)) ^ Nat.ceil (32 / α)) ≠ 0 := by positivity
          rw [Real.zero_rpow hθ_ne, zero_mul] at h1
          exact h1
        simpa [C_tail] using
          plancherel_box_fourier_split_3D hL_pos hR' le_rfl hg_cd hg_box_supp hlow0
      have hint_zero : ∫ z : R3, ‖g z‖ ^ 2 = 0 := by
        have hbox_eq : ∫ z : R3, ‖g z‖ ^ 2 = ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [hg_box_supp x hx, norm_zero, zero_pow two_ne_zero]).symm
        rw [hbox_eq]
        set I := ∫ x in boxSetND e3 L, ‖g x‖ ^ 2
        have hI_nn : 0 ≤ I :=
          setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
        by_contra hne
        have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
        set R' : ℝ := Real.sqrt (C_tail / I) + 1
        have hbd := hfor_R' R' (by dsimp only [R']; positivity)
        have hR'2_gt : C_tail / I < R' ^ 2 := by
          have h1 : Real.sqrt (C_tail / I) < R' := by dsimp only [R']; linarith
          calc C_tail / I = (Real.sqrt (C_tail / I)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ < R' ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
        have hlt : (1 / R' ^ 2) * C_tail < I := by
          rw [one_div_mul_eq_div, div_lt_iff₀ (by dsimp only [R']; positivity)]
          have hmul := (div_lt_iff₀ hI_pos).mp hR'2_gt
          linarith [mul_comm I (R' ^ 2)]
        linarith
      have hg2_int : Integrable (fun z : R3 => ‖g z‖ ^ 2) volume := by
        have hcs : HasCompactSupport (fun z : R3 => ‖g z‖ ^ 2) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
            fun z hz => by
              rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
              exact hz (by simp [g, saintVenantSol3D_eq_zero_of_outside hhd_supp (not_le.mp hgt)])
        exact (hg_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun z => sq_nonneg ‖g z‖) hg2_int).mp hint_zero
      have hpt_eq : (fun z : R3 => ‖g z‖ ^ 2) = fun _ => (0 : ℝ) :=
        (hg_cd.continuous.norm.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
      intro z
      have hz0 : ‖((saintVenantSol3D hd z i j : ℝ) : ℂ)‖ ^ 2 = 0 := congrFun hpt_eq z
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hz0
      exact sq_eq_zero_iff.mp hz0
    intro z; ext i j; exact hentry0 i j z
  refine ⟨fun z => ?_, fun ζ hζ0 => ?_⟩
  · have hsub := saintVenantSol3D_sub
      (fun i j => (hh₁_cd i j).of_le (by norm_num))
      (fun i j => (hh₂_cd i j).of_le (by norm_num)) z
    exact sub_eq_zero.mp (hsub.symm.trans (hSV_zero z))
  · let M : Matrix (Fin 3) (Fin 3) ℂ :=
      fun r s => 𝓕 (fun z => ((h₁ z r s - h₂ z r s : ℝ) : ℂ)) ζ
    have hMsym : M.IsSymm := by
      ext r s
      have hrs : (fun z : R3 => ((h₁ z s r - h₂ z s r : ℝ) : ℂ)) =
          fun z => ((h₁ z r s - h₂ z r s : ℝ) : ℂ) :=
        funext fun z => congrArg Complex.ofReal (congrFun (congrFun (hhd_symm z).eq r) s)
      change 𝓕 (fun z => ((h₁ z s r - h₂ z s r : ℝ) : ℂ)) ζ =
        𝓕 (fun z => ((h₁ z r s - h₂ z r s : ℝ) : ℂ)) ζ
      rw [hrs]
    have hP0 : svFourierProj3D ζ M = 0 := by
      ext i j
      have hsym_eq := fourier_saintVenantSol3D_eq hhd_cd4 hhd_supp ζ i j
      have h0 : 𝓕 (fun z => ((saintVenantSol3D hd z i j : ℝ) : ℂ)) ζ = 0 := by
        have hfun0 : (fun z : R3 => ((saintVenantSol3D hd z i j : ℝ) : ℂ)) = fun _ => 0 :=
          funext fun z => by simp [hSV_zero z]
        rw [hfun0, Real.fourier_eq]; simp
      rw [h0] at hsym_eq
      have hne : ((2 * Real.pi : ℂ) ^ 4) ≠ 0 :=
        pow_ne_zero 4 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      exact (mul_eq_zero.mp hsym_eq.symm).resolve_left hne
    exact (fourier_gauge_quotient_characterization_3D hζ0 hMsym).mp hP0

/-! ## Section 4: Non-Vacuous Pure-Gauge Invisibility vs Curvature Visibility Dichotomy Witness -/

/-- Explicit `C^∞_c(B(0, R_0))` pure-gauge displacement field
`v_wit(z) = (z_0 * airyCutoff3D R_0 z) • e_0`. -/
noncomputable def gaugeDispField3D (R_0 : ℝ) (z : R3) : R3 :=
  (z 0 * airyCutoff3D R_0 z) • e3 0

/-- Degree-6 curvature Airy potential `Φ_curv(z) = z_1^6 * airyCutoff3D R_0 z`, whose Airy stress
tensor satisfies `(saintVenantSol3D (airyStressTensor3D Φ_curv)) 0 0 0 = 720 ≠ 0`! -/
noncomputable def curvAiryPotential3D (R_0 : ℝ) (z : R3) : ℝ :=
  (z 1) ^ 6 * airyCutoff3D R_0 z

/-- **Pure-Gauge Invisibility vs Curvature Visibility Dichotomy Theorem:**
For every core radius `0 < R_0`, there exist TWO explicit `C^∞` symmetric metric perturbations
`h_gauge, h_curv : AnisoMatR 3` supported strictly inside `closedBall 0 R_0` such that:
1. **Non-Zero Pure-Gauge Invisibility (`h_gauge = symGrad3D (gaugeDispField3D R_0)`):**
   - `h_gauge 0 0 0 = 1 ≠ 0`,
   - `∀ z, saintVenantSol3D h_gauge z = 0` (identically annihilated by Saint-Venant), AND
   - `∀ θ x, ‖θ‖ = 1 → ⟪θ, x⟫ = 0 → rayTransform2 (realAnisoToSymTensor2 h_gauge) x θ = 0`
     (100% invisible to linearized boundary travel times in EVERY direction!);
2. **Non-Zero Curvature Visibility (`h_curv = airyStressTensor3D (curvAiryPotential3D R_0)`):**
   - `IsDivFreeAniso3D h_curv`, AND
   - `saintVenantSol3D h_curv 0 0 0 = 720 ≠ 0`! -/
theorem concrete_gauge_vs_curvature_dichotomy_witness_3D {R_0 : ℝ} (hR0_pos : 0 < R_0) :
    let h_gauge := symGrad3D (gaugeDispField3D R_0)
    let h_curv := airyStressTensor3D (curvAiryPotential3D R_0)
    (∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_gauge z i j)) ∧
    (∀ z : R3, (h_gauge z).IsSymm) ∧
    (∀ z : R3, R_0 < ‖z‖ → h_gauge z = 0) ∧
    h_gauge 0 0 0 = 1 ∧
    (∀ z : R3, saintVenantSol3D h_gauge z = 0) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 h_gauge) x θ = 0) ∧
    (∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_curv z i j)) ∧
    (∀ z : R3, (h_curv z).IsSymm) ∧
    (∀ z : R3, R_0 < ‖z‖ → h_curv z = 0) ∧
    IsDivFreeAniso3D h_curv ∧
    saintVenantSol3D h_curv 0 0 0 = 720 := by
  intro h_gauge h_curv
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hcut_zero : ∀ w : R3, 3 * R_0 / 4 < ‖w‖ → airyCutoff3D R_0 w = 0 := fun w hw => by
    unfold airyCutoff3D
    apply Real.smoothTransition.zero_of_nonpos
    rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
    right
    refine ⟨?_, by positivity⟩
    have hsq := pow_lt_pow_left₀ hw (by positivity) two_ne_zero
    linarith
  have hcut_one : ∀ w : R3, ‖w‖ < R_0 / 4 → airyCutoff3D R_0 w = 1 := fun w hw => by
    unfold airyCutoff3D
    apply Real.smoothTransition.one_of_one_le
    rw [← norm_sq_R3_eq_sum, one_le_div (by positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hw.le 2
    linarith
  have hv_cd : ∀ (m : ℕ) (k : Fin 3),
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => gaugeDispField3D R_0 z k) := fun m k => by
    have hp0 : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z 0) :=
      (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
    have hmul : ContDiff ℝ ((m : ℕ) : ℕ∞)
        (fun z : R3 => (z 0 * airyCutoff3D R_0 z) * (e3 0 k)) :=
      (hp0.mul (hcut_cd m)).mul contDiff_const
    simpa [gaugeDispField3D] using hmul
  have hv_zero : ∀ w : R3, 3 * R_0 / 4 < ‖w‖ → gaugeDispField3D R_0 w = 0 := fun w hw => by
    simp [gaugeDispField3D, hcut_zero w hw]
  -- 1. Smoothness, symmetry, support, origin value, SV annihilation & ray invisibility of h_gauge:
  have hgauge_cd : ∀ (m : ℕ) (i j : Fin 3),
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_gauge z i j) := fun m i j => by
    dsimp only [h_gauge]; unfold symGrad3D
    exact contDiff_const.mul ((contDiff_nat_dR3 (m := m) i (hv_cd (m + 1) j)).add
      (contDiff_nat_dR3 (m := m) j (hv_cd (m + 1) i)))
  have hgauge_supp : ∀ z : R3, R_0 < ‖z‖ → h_gauge z = 0 := fun z hz => by
    let U : Set R3 := {w : R3 | 3 * R_0 / 4 < ‖w‖}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
    have hzU : z ∈ U := by change 3 * R_0 / 4 < ‖z‖; linarith
    have hd0 : ∀ (a b : Fin 3), dR3 a (fun y => gaugeDispField3D R_0 y b) z = 0 := fun a b => by
      have hev : (fun y => gaugeDispField3D R_0 y b) =ᶠ[𝓝 z] (fun _ : R3 => (0 : ℝ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hzU) fun w hw => by simp [hv_zero w hw]
      change fderiv ℝ (fun y => gaugeDispField3D R_0 y b) z (e3 a) = 0
      rw [hev.fderiv_eq]; simp
    ext i j; dsimp only [h_gauge]; unfold symGrad3D; simp [hd0]
  have hgauge_00 : h_gauge 0 0 0 = 1 := by
    dsimp only [h_gauge]; unfold symGrad3D
    let π₀ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
    have h0V : (0 : R3) ∈ Metric.ball (0 : R3) (R_0 / 4) := Metric.mem_ball_self (by positivity)
    have hev : (fun y => gaugeDispField3D R_0 y 0) =ᶠ[𝓝 (0 : R3)] π₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0V) fun w hw => by
        have hnw : ‖w‖ < R_0 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        simp [gaugeDispField3D, hcut_one w hnw, π₀, EuclideanSpace.proj, e3]
    have hd0 : dR3 0 (fun y => gaugeDispField3D R_0 y 0) 0 = 1 := by
      change fderiv ℝ (fun y => gaugeDispField3D R_0 y 0) 0 (e3 0) = 1
      rw [hev.fderiv_eq, π₀.fderiv]
      simp [π₀, EuclideanSpace.proj, e3]
    rw [hd0]; norm_num
  have hgauge_ray0 : ∀ (θ x : R3), ‖θ‖ = 1 → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 h_gauge) x θ = 0 := fun θ x hθ hx => by
    rw [rayTransform2_realAniso_eq]
    -- Along γ(s) = x + s • θ, rayDirQuad θ h_gauge (γ s) = deriv (s ↦ ⟪v_wit (γ s), θ⟫) s!
    let φ : ℝ → ℝ := fun s => ∑ i : Fin 3, (θ i) • gaugeDispField3D R_0 (x + s • θ) i
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (rayDirQuad θ h_gauge (x + s • θ)) s := fun s => by
      have hline : HasDerivAt (fun t : ℝ => x + t • θ) θ s := by
        simpa using ((hasDerivAt_id s).smul_const θ).const_add x
      have hper := fun i : Fin 3 => by
        have hfd := ((hv_cd 1 i).differentiable one_ne_zero (x + s • θ)).hasFDerivAt
        have h1d := hfd.comp_hasDerivAt s hline
        have hθ_decomp : θ = ∑ j : Fin 3, (θ j) • e3 j := by
          rw [Fin.sum_univ_three]; ext k; fin_cases k <;> simp [e3]
        have hval : fderiv ℝ (fun y => gaugeDispField3D R_0 y i) (x + s • θ) θ =
            ∑ j : Fin 3, dR3 j (fun y => gaugeDispField3D R_0 y i) (x + s • θ) * θ j := by
          have happ :=
            congrArg (fderiv ℝ (fun y => gaugeDispField3D R_0 y i) (x + s • θ)) hθ_decomp
          rw [happ, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rw [hval] at h1d
        exact h1d.const_smul (θ i)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hper i
      have hquad : (∑ i : Fin 3,
            (θ i) • (∑ j : Fin 3, dR3 j (fun y => gaugeDispField3D R_0 y i) (x + s • θ) * θ j)) =
          rayDirQuad θ h_gauge (x + s • θ) := by
        unfold rayDirQuad; dsimp only [h_gauge]; unfold symGrad3D
        simp only [dotProduct, Matrix.mulVec, smul_eq_mul, Fin.sum_univ_three]
        ring
      rwa [hquad] at hsum
    -- Integrate over [-2 R_0, 2 R_0] since integrand vanishes for |s| > R_0:
    have hint_eq : (∫ s : ℝ, rayDirQuad θ h_gauge (x + s • θ)) =
        ∫ s in (-2 * R_0)..(2 * R_0), rayDirQuad θ h_gauge (x + s • θ) := by
      have h1 : (∫ s : ℝ, rayDirQuad θ h_gauge (x + s • θ)) =
          ∫ s in Set.Ioc (-2 * R_0) (2 * R_0), rayDirQuad θ h_gauge (x + s • θ) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
        have hgt_s : R_0 < |s| := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
          rcases hs with hle | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hs2 : R_0 ^ 2 < s ^ 2 := by
          have htmp := pow_lt_pow_left₀ hgt_s hR0_pos.le two_ne_zero
          rwa [sq_abs] at htmp
        have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
          rw [norm_add_smul_orth_sq hθ hx s]; nlinarith [sq_nonneg ‖x‖]
        have hnorm : R_0 < ‖x + s • θ‖ := by
          nlinarith [norm_nonneg (x + s • θ), hR0_pos, hnsq]
        simp [rayDirQuad, hgauge_supp _ hnorm]
      rw [h1, ← intervalIntegral.integral_of_le (by linarith)]
    have hQ_cont : Continuous (fun s : ℝ => rayDirQuad θ h_gauge (x + s • θ)) :=
      (contDiff_rayDirQuad (θ := θ) (fun i j => hgauge_cd 1 i j)).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hφ_deriv s) (hQ_cont.intervalIntegrable (μ := volume) (-2 * R_0) (2 * R_0))
    have hend : ∀ s : ℝ, |s| = 2 * R_0 → φ s = 0 := fun s hs => by
      have hnsq : (2 * R_0) ^ 2 ≤ ‖x + s • θ‖ ^ 2 := by
        rw [norm_add_smul_orth_sq hθ hx s, ← sq_abs s, hs]
        nlinarith [sq_nonneg ‖x‖]
      have hnorm : 3 * R_0 / 4 < ‖x + s • θ‖ := by
        have hge : 2 * R_0 ≤ ‖x + s • θ‖ := by
          nlinarith [norm_nonneg (x + s • θ), hR0_pos, hnsq]
        linarith
      dsimp only [φ]; simp [hv_zero _ hnorm]
    rw [hint_eq, hftc, hend (2 * R_0) (abs_of_pos (by positivity)),
      hend (-2 * R_0) (by
        rw [show (-2 * R_0 : ℝ) = -(2 * R_0) by ring, abs_neg, abs_of_pos (by positivity)]),
      sub_self,
      Complex.ofReal_zero]
  -- 2. Smoothness, symmetry, support, solenoidality & SV(0)_{00} = 720 for h_curv:
  have hΦc_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (curvAiryPotential3D R_0) := fun m => by
    have hp1 : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z 1) :=
      (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
    unfold curvAiryPotential3D
    exact (hp1.pow 6).mul (hcut_cd m)
  have hcurv_cd : ∀ (m : ℕ) (i j : Fin 3),
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => h_curv z i j) := fun m i j => by
    have hΦ2 := hΦc_cd (m + 2)
    have hd0 := contDiff_nat_dR3 (m := m + 1) 0 hΦ2
    have hd1 := contDiff_nat_dR3 (m := m + 1) 1 hΦ2
    have hd11 := contDiff_nat_dR3 (m := m) 1 hd1
    have hd01 := contDiff_nat_dR3 (m := m) 0 hd1
    have hd00 := contDiff_nat_dR3 (m := m) 0 hd0
    fin_cases i <;> fin_cases j
    · simpa [h_curv, airyStressTensor3D] using hd11
    · simpa [h_curv, airyStressTensor3D] using hd01.neg
    · simpa [h_curv, airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))
    · simpa [h_curv, airyStressTensor3D] using hd01.neg
    · simpa [h_curv, airyStressTensor3D] using hd00
    · simpa [h_curv, airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))
    · simpa [h_curv, airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))
    · simpa [h_curv, airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))
    · simpa [h_curv, airyStressTensor3D] using (contDiff_const : ContDiff ℝ _ fun _ : R3 => (0 : ℝ))
  have hcurv_supp : ∀ z : R3, R_0 < ‖z‖ → h_curv z = 0 := fun z hz => by
    let U : Set R3 := {w : R3 | 3 * R_0 / 4 < ‖w‖}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
    have hΦ0 : ∀ w ∈ U, curvAiryPotential3D R_0 w = 0 := fun w hw => by
      simp [curvAiryPotential3D, hcut_zero w hw]
    have hd10 : ∀ (k : Fin 3), ∀ w ∈ U, dR3 k (curvAiryPotential3D R_0) w = 0 := fun k w hw => by
      have hev : curvAiryPotential3D R_0 =ᶠ[𝓝 w] (fun _ : R3 => (0 : ℝ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hw) hΦ0
      change fderiv ℝ (curvAiryPotential3D R_0) w (e3 k) = 0; rw [hev.fderiv_eq]; simp
    have hd20 : ∀ a b : Fin 3, dR3 a (dR3 b (curvAiryPotential3D R_0)) z = 0 := fun a b => by
      have hzU : z ∈ U := by change 3 * R_0 / 4 < ‖z‖; linarith
      have hev : dR3 b (curvAiryPotential3D R_0) =ᶠ[𝓝 z] (fun _ : R3 => (0 : ℝ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hzU) (hd10 b)
      change fderiv ℝ (dR3 b (curvAiryPotential3D R_0)) z (e3 a) = 0; rw [hev.fderiv_eq]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_curv, airyStressTensor3D, hd20]
  have hcurv_div : IsDivFreeAniso3D h_curv :=
    isDivFreeAniso3D_airyStressTensor3D (hΦc_cd 3)
  -- Compute saintVenantSol3D h_curv 0 0 0 = 720 via power-rule lemma on ball 0 (R_0 / 4):
  have hcurv_720 : saintVenantSol3D h_curv 0 0 0 = 720 := by
    rw [saintVenantSol3D_eq_biharmonic_of_divFree (fun i j => hcurv_cd 2 i j) hcurv_div 0 0 0]
    let π₁ : R3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
    have hπ1_e : ∀ k : Fin 3, π₁ (e3 k) = if k = 1 then 1 else 0 := fun k => by
      fin_cases k <;> simp [π₁, EuclideanSpace.proj, e3]
    -- Derivative of c * (π₁ y)^(n + 1) along e3 k:
    have hd_pow : ∀ (c : ℝ) (n : ℕ) (k : Fin 3) (w : R3),
        dR3 k (fun y : R3 => c * (π₁ y) ^ (n + 1)) w =
          (if k = 1 then c * ((n + 1 : ℕ) : ℝ) else 0) * (π₁ w) ^ n := fun c n k w => by
      have hp : HasFDerivAt (fun y : R3 => (π₁ y) ^ (n + 1))
          ((((n + 1 : ℕ) : ℝ) * (π₁ w) ^ n) • π₁) w := by
        simpa [Nat.add_sub_cancel] using (π₁.hasFDerivAt (x := w)).pow (n + 1)
      have hcp : HasFDerivAt (fun y : R3 => c * (π₁ y) ^ (n + 1))
          (c • ((((n + 1 : ℕ) : ℝ) * (π₁ w) ^ n) • π₁)) w := hp.const_smul c
      unfold dR3
      rw [hcp.fderiv]
      simp only [smul_apply, hπ1_e k, smul_eq_mul]
      split_ifs <;> ring
    let V : Set R3 := Metric.ball (0 : R3) (R_0 / 4)
    have hV : IsOpen V := Metric.isOpen_ball
    have hΦ_V : ∀ w ∈ V, curvAiryPotential3D R_0 w = 1 * (π₁ w) ^ 6 := fun w hw => by
      have hnw : ‖w‖ < R_0 / 4 := by simpa [V, Metric.mem_ball, dist_zero_right] using hw
      simp [curvAiryPotential3D, hcut_one w hnw, π₁, EuclideanSpace.proj]
    have hd1_V : ∀ w ∈ V, dR3 1 (curvAiryPotential3D R_0) w = 6 * (π₁ w) ^ 5 := fun w hw => by
      have hev : curvAiryPotential3D R_0 =ᶠ[𝓝 w] (fun y : R3 => 1 * (π₁ y) ^ 6) :=
        Filter.eventually_of_mem (hV.mem_nhds hw) hΦ_V
      change fderiv ℝ (curvAiryPotential3D R_0) w (e3 1) = _
      rw [hev.fderiv_eq]
      have hp := hd_pow 1 5 1 w
      unfold dR3 at hp
      simp only [↓reduceIte] at hp
      rw [hp]; ring
    have hh00_V : ∀ w ∈ V, h_curv w 0 0 = 30 * (π₁ w) ^ 4 := fun w hw => by
      have h00 : h_curv w 0 0 = dR3 1 (dR3 1 (curvAiryPotential3D R_0)) w := by
        simp [h_curv, airyStressTensor3D]
      rw [h00]
      have hev : dR3 1 (curvAiryPotential3D R_0) =ᶠ[𝓝 w] (fun y : R3 => 6 * (π₁ y) ^ 5) :=
        Filter.eventually_of_mem (hV.mem_nhds hw) hd1_V
      change fderiv ℝ (dR3 1 (curvAiryPotential3D R_0)) w (e3 1) = _
      rw [hev.fderiv_eq]
      have hp := hd_pow 6 4 1 w
      unfold dR3 at hp
      simp only [↓reduceIte] at hp
      rw [hp]; ring
    have hlap_pow_V : ∀ {F : R3 → ℝ} (c : ℝ) (n : ℕ),
        (∀ w ∈ V, F w = c * (π₁ w) ^ (n + 2)) →
        ∀ w ∈ V, lapAnisoScalar3D F w =
          (c * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * (π₁ w) ^ n :=
      fun {F} c n hFV w hw => by
        have hd1F : ∀ (k : Fin 3), ∀ u ∈ V, dR3 k F u =
            (if k = 1 then c * ((n + 2 : ℕ) : ℝ) else 0) * (π₁ u) ^ (n + 1) := fun k u hu => by
          have hev : F =ᶠ[𝓝 u] (fun y : R3 => c * (π₁ y) ^ (n + 2)) :=
            Filter.eventually_of_mem (hV.mem_nhds hu) hFV
          change fderiv ℝ F u (e3 k) = _
          rw [hev.fderiv_eq]; exact hd_pow c (n + 1) k u
        unfold lapAnisoScalar3D
        rw [Fin.sum_univ_three]
        have hk : ∀ k : Fin 3, dR3 k (dR3 k F) w =
            (if k = 1 then (if k = 1 then c * ((n + 2 : ℕ) : ℝ) else 0) * ((n + 1 : ℕ) : ℝ)
             else 0) * (π₁ w) ^ n := fun k => by
          have hev : dR3 k F =ᶠ[𝓝 w]
              (fun y : R3 =>
                (if k = 1 then c * ((n + 2 : ℕ) : ℝ) else 0) * (π₁ y) ^ (n + 1)) :=
            Filter.eventually_of_mem (hV.mem_nhds hw) (hd1F k)
          change fderiv ℝ (dR3 k F) w (e3 k) = _
          rw [hev.fderiv_eq]; exact hd_pow _ n k w
        rw [hk 0, hk 1, hk 2]
        simp
    have hlap1_V : ∀ w ∈ V, lapAnisoScalar3D (fun y => h_curv y 0 0) w = 360 * (π₁ w) ^ 2 :=
      fun w hw => by
        have h1 := hlap_pow_V 30 2 hh00_V w hw
        push_cast at h1
        linarith
    have h0V : (0 : R3) ∈ V := Metric.mem_ball_self (by positivity)
    have hlap2_0 := hlap_pow_V 360 0 hlap1_V 0 h0V
    simp only [pow_zero, mul_one] at hlap2_0
    push_cast at hlap2_0
    linarith
  exact ⟨hgauge_cd, symGrad3D_isSymm _, hgauge_supp, hgauge_00,
    fun z => saintVenantSol3D_symGrad3D_eq_zero (fun k => hv_cd 5 k) z, hgauge_ray0,
    hcurv_cd, airyStressTensor3D_isSymm _, hcurv_supp, hcurv_div, hcurv_720⟩

end MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D
