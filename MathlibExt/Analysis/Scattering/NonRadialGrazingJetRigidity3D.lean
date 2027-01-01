/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D

/-!
# Non-Radial 3D Grazing-Geodesic Layer-Stripping, All-Order Boundary Jet Determination
& Radially Analytic Outer-Shell 2-Tensor Rigidity (`NC-5`)

Using `NC-4`'s strict radial-foliation geodesic convexity on **non-radial, non-conformal** `C¹` SPD
3D metrics `(g, Dg)` satisfying `(3 / (2 * c₀)) * M_Dg * R < 1` on `outerShell3D r₀ R`, a bound on
the gradient of the metric that strongly curved metrics do not meet (with ZERO radial symmetry, ZERO
finite angular bandlimit, and ZERO assumption on any trapping core `‖z‖ < r₀`), this module
establishes:

1. **Exact 1D Grazing-Parabola Enclosure, Duration Scaling & Depth-Power Integral Bounds**
   (`grazing_parabola_enclosure_1D`, `grazing_duration_bounds_1D`,
   `grazing_depth_power_integral_bounds_1D`):
   for any `C²` radial profile `φ` on `[-τ, τ]` with `φ 0 = (1/2) r²`, `φ' 0 = 0`,
   `φ (±τ) = (1/2) R²`, and `0 < κ ≤ φ'' ≤ K_hi`, proves the exact parabolic enclosure,
   duration scaling `(R² - r²) / K_hi ≤ τ² ≤ (R² - r²) / κ`, and matching order-`m` depth-power
   bounds `c_m δ^m √δ ≤ ∫_{-τ}^τ (R - √(2 φ t))^m dt ≤ C_m δ^m √δ` (`δ = R - r`).
2. **Non-Radial 3D Grazing-Geodesic Drift Bounds & Quantitative `1/2`-Hölder Boundary Stability**
   (`IsNonRadialGrazingGeodesic3D`, `nonradial_grazing_geodesic_bounds_3D`,
   `nonradial_grazing_bdry_holder_stability_3D`, `nonradial_grazing_bdry_vanish_3D`):
   proves two-sided convexity `κ ≤ φ'' ≤ K_hi`, position/velocity drift `O(√δ)`, and explicit
   quantitative `1/2`-Hölder boundary stability `‖h z‖ ≤ C * (B^{1/2} (M_h + M_Dh)^{1/2} + B)`
   on `S²_R` for radial-gauged symmetric 2-tensors under noisy non-radial geodesic X-ray data.
3. **Inductive All-Order Normal-Jet Determination, Layer-Stripping Across Every Level Sphere `S²_r`
   & Radially Analytic Outer-Shell 2-Tensor Uniqueness** (`nonradial_grazing_order_m_jet_vanish_3D`,
   `nonradial_grazing_all_order_jets_vanish_3D`, `nonradial_shell_layer_stripping_jet_3D`,
   `nonradial_outer_shell_radial_analytic_rigidity_3D`):
   peels off every radial Taylor jet `J m = 0` (`∀ m : ℕ`) on `S²_R` (and across any interior level
   sphere `S²_r`, `r ∈ (r₀, R]`) from vanishing grazing geodesic X-ray data, forcing `h ≡ 0` on
   ALL of `outerShell3D r₀ R` for every radially real-analytic 2-tensor with ZERO radial symmetry
   on `g` and ZERO finite angular bandlimit on `h`.
4. **Concrete Non-Radial Anisotropic Curved 3D Instantiation**
   (`nonRadialAnisoCurvedMetric3D_grazing_rigidity_witness_3D`):
   certifies all grazing-convexity constants (`κ = 1 / 8`, `K_hi = 7 / 2`), `1/2`-Hölder boundary
   stability, all-order normal-jet vanishing, and radially analytic outer-shell rigidity on `NC-4`'s
   genuinely non-radial, off-diagonal anisotropic curved 3D metric `nonRadialAnisoCurvedMetric3D ε`
   (`|ε| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1`.
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D
open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D

namespace MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D

@[expose] public section

/-! ## Section 1: Exact 1D Grazing-Parabola Enclosure & Depth-Power Integral Bounds -/

/-- **Two-Sided Parabolic Enclosure for Strictly Convex Grazing Profiles:**
if `φ` is `C²` on `Icc (-τ) τ` (`0 < τ`) with `φ 0 = (1/2) r²`, `φ' 0 = 0`, and
`κ ≤ φ'' t ≤ K_hi` everywhere on `Icc (-τ) τ`, then
`(1/2) r² + (κ/2) t² ≤ φ t ≤ (1/2) r² + (K_hi/2) t²` for every `t ∈ Icc (-τ) τ`. -/
theorem grazing_parabola_enclosure_1D {τ r κ K_hi : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hτ : 0 < τ)
    (hφ_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ (φ' t) (Icc (-τ) τ) t)
    (hφ'_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ' (φ'' t) (Icc (-τ) τ) t)
    (hφ0 : φ 0 = (1 / 2) * r ^ 2) (hφ'0 : φ' 0 = 0)
    (hκ : ∀ t ∈ Icc (-τ) τ, κ ≤ φ'' t)
    (hKhi : ∀ t ∈ Icc (-τ) τ, φ'' t ≤ K_hi) :
    ∀ t ∈ Icc (-τ) τ,
      (1 / 2) * r ^ 2 + (κ / 2) * t ^ 2 ≤ φ t ∧
      φ t ≤ (1 / 2) * r ^ 2 + (K_hi / 2) * t ^ 2 := by
  have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ.le⟩
  have haux : ∀ (c : ℝ) (f f' f'' : ℝ → ℝ),
      (∀ t ∈ Icc (-τ) τ, HasDerivWithinAt f (f' t) (Icc (-τ) τ) t) →
      (∀ t ∈ Icc (-τ) τ, HasDerivWithinAt f' (f'' t) (Icc (-τ) τ) t) →
      f 0 = c → f' 0 = 0 →
      (∀ t ∈ Icc (-τ) τ, 0 ≤ f'' t) →
      ∀ t ∈ Icc (-τ) τ, c ≤ f t := by
    intro c f f' f'' hf_d hf'_d hf0 hf'0 hf''_nn t ht
    have hf'_mono : MonotoneOn f' (Icc (-τ) τ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (-τ) τ)
        (fun s hs => (hf'_d s hs).continuousWithinAt)
        (fun s hs => (hf'_d s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
        (fun s hs => by
          have hsI : s ∈ Icc (-τ) τ := interior_subset hs
          rw [interior_Icc] at hs
          rw [(hf'_d s hsI).hasDerivAt (Icc_mem_nhds hs.1 hs.2) |>.deriv]
          exact hf''_nn s hsI)
    rcases le_total 0 t with ht0 | ht0
    · have hf_mono : MonotoneOn f (Icc 0 τ) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
          (fun s hs => (hf_d s ⟨by linarith [hs.1], hs.2⟩).continuousWithinAt.mono
            (Icc_subset_Icc_left (by linarith)))
          (fun s hs => by
            have hsI : s ∈ Icc (-τ) τ :=
              ⟨by linarith [(interior_subset hs).1], (interior_subset hs).2⟩
            exact (hf_d s hsI).differentiableWithinAt.mono
              (interior_subset.trans (Icc_subset_Icc_left (by linarith))))
          (fun s hs => by
            have hs0 : s ∈ Icc (0 : ℝ) τ := interior_subset hs
            have hsI : s ∈ Icc (-τ) τ := ⟨by linarith [hs0.1], hs0.2⟩
            rw [interior_Icc] at hs
            rw [(hf_d s hsI).hasDerivAt (Icc_mem_nhds (by linarith [hs.1]) hs.2) |>.deriv]
            have := hf'_mono h0_mem hsI hs0.1
            linarith)
      rw [← hf0]
      exact hf_mono ⟨le_rfl, hτ.le⟩ ⟨ht0, ht.2⟩ ht0
    · have hf_anti : AntitoneOn f (Icc (-τ) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-τ) 0)
          (fun s hs => (hf_d s ⟨hs.1, hs.2.trans hτ.le⟩).continuousWithinAt.mono
            (Icc_subset_Icc_right hτ.le))
          (fun s hs => by
            have hsI : s ∈ Icc (-τ) τ :=
              ⟨(interior_subset hs).1, (interior_subset hs).2.trans hτ.le⟩
            exact (hf_d s hsI).differentiableWithinAt.mono
              (interior_subset.trans (Icc_subset_Icc_right hτ.le)))
          (fun s hs => by
            have hs0 : s ∈ Icc (-τ) 0 := interior_subset hs
            have hsI : s ∈ Icc (-τ) τ := ⟨hs0.1, hs0.2.trans hτ.le⟩
            rw [interior_Icc] at hs
            rw [(hf_d s hsI).hasDerivAt (Icc_mem_nhds hs.1 (by linarith [hs.2])) |>.deriv]
            have := hf'_mono hsI h0_mem hs0.2
            linarith)
      rw [← hf0]
      exact hf_anti ⟨ht.1, ht0⟩ ⟨by linarith, le_rfl⟩ ht0
  intro t ht
  constructor
  · let f : ℝ → ℝ := fun s => φ s - (κ / 2) * s ^ 2
    let f' : ℝ → ℝ := fun s => φ' s - κ * s
    let f'' : ℝ → ℝ := fun s => φ'' s - κ
    have hf_d : ∀ s ∈ Icc (-τ) τ, HasDerivWithinAt f (f' s) (Icc (-τ) τ) s := fun s hs => by
      have hq : HasDerivWithinAt (fun x : ℝ => (κ / 2) * x ^ 2) (κ * s) (Icc (-τ) τ) s := by
        have h1 := (((hasDerivAt_id s).pow 2).const_mul (κ / 2)).hasDerivWithinAt
          (s := Icc (-τ) τ)
        convert h1 using 1
        · funext x; simp
        · dsimp only [id]; ring
      exact (hφ_d s hs).sub hq
    have hf'_d : ∀ s ∈ Icc (-τ) τ, HasDerivWithinAt f' (f'' s) (Icc (-τ) τ) s := fun s hs => by
      have hl : HasDerivWithinAt (fun x : ℝ => κ * x) κ (Icc (-τ) τ) s := by
        have h1 := ((hasDerivAt_id s).const_mul κ).hasDerivWithinAt (s := Icc (-τ) τ)
        convert h1 using 1
        · funext x; simp
        · ring
      exact (hφ'_d s hs).sub hl
    have hge := haux ((1 / 2) * r ^ 2) f f' f'' hf_d hf'_d
      (by simp [f, hφ0]) (by simp [f', hφ'0]) (fun s hs => by dsimp only [f'']; linarith [hκ s hs])
      t ht
    dsimp only [f] at hge
    linarith
  · let g : ℝ → ℝ := fun s => (K_hi / 2) * s ^ 2 - φ s
    let g' : ℝ → ℝ := fun s => K_hi * s - φ' s
    let g'' : ℝ → ℝ := fun s => K_hi - φ'' s
    have hg_d : ∀ s ∈ Icc (-τ) τ, HasDerivWithinAt g (g' s) (Icc (-τ) τ) s := fun s hs => by
      have hq : HasDerivWithinAt (fun x : ℝ => (K_hi / 2) * x ^ 2) (K_hi * s) (Icc (-τ) τ) s := by
        have h1 := (((hasDerivAt_id s).pow 2).const_mul (K_hi / 2)).hasDerivWithinAt
          (s := Icc (-τ) τ)
        convert h1 using 1
        · funext x; simp
        · dsimp only [id]; ring
      exact hq.sub (hφ_d s hs)
    have hg'_d : ∀ s ∈ Icc (-τ) τ, HasDerivWithinAt g' (g'' s) (Icc (-τ) τ) s := fun s hs => by
      have hl : HasDerivWithinAt (fun x : ℝ => K_hi * x) K_hi (Icc (-τ) τ) s := by
        have h1 := ((hasDerivAt_id s).const_mul K_hi).hasDerivWithinAt (s := Icc (-τ) τ)
        convert h1 using 1
        · funext x; simp
        · ring
      exact hl.sub (hφ'_d s hs)
    have hge := haux (-((1 / 2) * r ^ 2)) g g' g'' hg_d hg'_d
      (by simp [g, hφ0]) (by simp [g', hφ'0])
      (fun s hs => by dsimp only [g'']; linarith [hKhi s hs]) t ht
    dsimp only [g] at hge
    linarith

/-- **Exact Grazing Duration Scaling `τ = Θ(√(R - r))`:**
under the hypotheses of `grazing_parabola_enclosure_1D` with `φ τ = (1 / 2) * R ^ 2`, `0 < κ`,
and `0 < K_hi`, we have
`√((R ^ 2 - r ^ 2) / K_hi) ≤ τ ∧ τ ≤ √((R ^ 2 - r ^ 2) / κ)`. -/
theorem grazing_duration_bounds_1D {τ r R κ K_hi : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hτ : 0 < τ) (hκ_pos : 0 < κ) (hKhi_pos : 0 < K_hi)
    (hφ_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ (φ' t) (Icc (-τ) τ) t)
    (hφ'_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ' (φ'' t) (Icc (-τ) τ) t)
    (hφ0 : φ 0 = (1 / 2) * r ^ 2) (hφ'0 : φ' 0 = 0)
    (hφτ : φ τ = (1 / 2) * R ^ 2)
    (hκ : ∀ t ∈ Icc (-τ) τ, κ ≤ φ'' t)
    (hKhi : ∀ t ∈ Icc (-τ) τ, φ'' t ≤ K_hi) :
    √((R ^ 2 - r ^ 2) / K_hi) ≤ τ ∧ τ ≤ √((R ^ 2 - r ^ 2) / κ) := by
  have henc := grazing_parabola_enclosure_1D hτ hφ_d hφ'_d hφ0 hφ'0 hκ hKhi τ ⟨by linarith, le_rfl⟩
  rw [hφτ] at henc
  have hlo_sq : (R ^ 2 - r ^ 2) / K_hi ≤ τ ^ 2 := by
    rw [div_le_iff₀ hKhi_pos]; linarith [henc.2]
  have hhi_sq : τ ^ 2 ≤ (R ^ 2 - r ^ 2) / κ := by
    rw [le_div_iff₀ hκ_pos]; linarith [henc.1]
  constructor
  · rw [← Real.sqrt_sq hτ.le]; exact Real.sqrt_le_sqrt hlo_sq
  · rw [← Real.sqrt_sq hτ.le]; exact Real.sqrt_le_sqrt hhi_sq

/-- **Matching Order-`m` Depth-Power Integral Bounds Along Convex Grazing Curves:**
setting `ρ(t) = √(2 * φ t)` on `Icc (-τ) τ` (`0 < r < R`, `δ = R - r`), for every `m : ℕ`:
1. `√(2 * R / K_hi) * (1 / 4) ^ m * δ ^ m * √δ ≤ ∫ t in (-τ)..τ, (R - ρ t) ^ m`,
2. `∫ t in (-τ)..τ, (R - ρ t) ^ m ≤ 2 * √(2 * R / κ) * δ ^ m * √δ`. -/
theorem grazing_depth_power_integral_bounds_1D {τ r R κ K_hi : ℝ} {φ φ' φ'' : ℝ → ℝ} (m : ℕ)
    (hτ : 0 < τ) (hr : 0 < r) (hrR : r < R) (hκ_pos : 0 < κ) (hKhi_pos : 0 < K_hi)
    (hφ_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ (φ' t) (Icc (-τ) τ) t)
    (hφ'_d : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ' (φ'' t) (Icc (-τ) τ) t)
    (hφ0 : φ 0 = (1 / 2) * r ^ 2) (hφ'0 : φ' 0 = 0)
    (hφτ : φ τ = (1 / 2) * R ^ 2)
    (hφ_le : ∀ t ∈ Icc (-τ) τ, φ t ≤ (1 / 2) * R ^ 2)
    (hκ : ∀ t ∈ Icc (-τ) τ, κ ≤ φ'' t)
    (hKhi : ∀ t ∈ Icc (-τ) τ, φ'' t ≤ K_hi) :
    let ρ : ℝ → ℝ := fun t => √(2 * φ t)
    let δ : ℝ := R - r
    √(2 * R / K_hi) * (1 / 4 : ℝ) ^ m * δ ^ m * √δ ≤ ∫ t in (-τ)..τ, (R - ρ t) ^ m ∧
    ∫ t in (-τ)..τ, (R - ρ t) ^ m ≤ 2 * √(2 * R / κ) * δ ^ m * √δ := by
  dsimp only
  set δ : ℝ := R - r
  have hδ_pos : 0 < δ := sub_pos.2 hrR
  have hR_pos : 0 < R := hr.trans hrR
  let ρ : ℝ → ℝ := fun t => √(2 * φ t)
  have hφ_c : ContinuousOn φ (Icc (-τ) τ) := fun t ht => (hφ_d t ht).continuousWithinAt
  have hρ_c : ContinuousOn ρ (Icc (-τ) τ) := (continuousOn_const.mul hφ_c).sqrt
  have hpow_c : ContinuousOn (fun t => (R - ρ t) ^ m) (Icc (-τ) τ) :=
    (continuousOn_const.sub hρ_c).pow m
  have henc := grazing_parabola_enclosure_1D hτ hφ_d hφ'_d hφ0 hφ'0 hκ hKhi
  have hdur := grazing_duration_bounds_1D hτ hκ_pos hKhi_pos hφ_d hφ'_d hφ0 hφ'0 hφτ hκ hKhi
  have hρ_in : ∀ t ∈ Icc (-τ) τ, r ≤ ρ t ∧ ρ t ≤ R := fun t ht => by
    constructor
    · rw [← Real.sqrt_sq hr.le]
      exact Real.sqrt_le_sqrt (by linarith [(henc t ht).1, mul_nonneg hκ_pos.le (sq_nonneg t)])
    · rw [← Real.sqrt_sq hR_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [hφ_le t ht])
  have hdiff_nn : ∀ t ∈ Icc (-τ) τ, 0 ≤ R - ρ t := fun t ht => by linarith [(hρ_in t ht).2]
  have hdiff_le : ∀ t ∈ Icc (-τ) τ, R - ρ t ≤ δ := fun t ht => by
    dsimp only [δ]; linarith [(hρ_in t ht).1]
  constructor
  · set τ_h : ℝ := √((R ^ 2 - r ^ 2) / (2 * K_hi))
    have hR2_sub : 0 < R ^ 2 - r ^ 2 := by nlinarith
    have hτh_pos : 0 < τ_h := Real.sqrt_pos.2 (div_pos hR2_sub (by positivity))
    have hτh_le : τ_h ≤ τ := by
      calc τ_h ≤ √((R ^ 2 - r ^ 2) / K_hi) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hR2_sub.le hKhi_pos (by linarith))
        _ ≤ τ := hdur.1
    have hsub_lb : ∀ t ∈ Icc (-τ_h) τ_h, δ / 4 ≤ R - ρ t := fun t ht => by
      have ht_all : t ∈ Icc (-τ) τ := ⟨by linarith [ht.1], ht.2.trans hτh_le⟩
      have ht_sq : t ^ 2 ≤ (R ^ 2 - r ^ 2) / (2 * K_hi) := by
        have habs : |t| ≤ τ_h := abs_le.2 ht
        have hsq := pow_le_pow_left₀ (abs_nonneg t) habs 2
        rw [sq_abs, Real.sq_sqrt (div_nonneg hR2_sub.le (by positivity))] at hsq
        exact hsq
      have h2φ_le : 2 * φ t ≤ r ^ 2 + (R ^ 2 - r ^ 2) / 2 := by
        have h1 := (henc t ht_all).2
        have h2 : K_hi * t ^ 2 ≤ (R ^ 2 - r ^ 2) / 2 := by
          have := mul_le_mul_of_nonneg_left ht_sq hKhi_pos.le
          have hrew : K_hi * ((R ^ 2 - r ^ 2) / (2 * K_hi)) = (R ^ 2 - r ^ 2) / 2 := by
            field_simp [hKhi_pos.ne']
          linarith
        linarith
      have hρ_sq : (ρ t) ^ 2 = 2 * φ t :=
        Real.sq_sqrt
          (by linarith [(henc t ht_all).1, sq_nonneg r, mul_nonneg hκ_pos.le (sq_nonneg t)])
      have hR_add : R + ρ t ≤ 2 * R := by linarith [(hρ_in t ht_all).2]
      have hR_add_pos : 0 < R + ρ t := by linarith [hR_pos, hr, (hρ_in t ht_all).1]
      have hnum : (R - ρ t) * (R + ρ t) ≥ (1 / 2) * R * δ := by
        have hid : (R - ρ t) * (R + ρ t) = R ^ 2 - (ρ t) ^ 2 := by ring
        rw [hid, hρ_sq]
        have hrr : R ^ 2 - r ^ 2 = (R + r) * δ := by dsimp only [δ]; ring
        nlinarith [hr, hδ_pos]
      have hle_mul : (δ / 4) * (2 * R) ≤ (R - ρ t) * (2 * R) := by
        have h1 : (R - ρ t) * (R + ρ t) ≤ (R - ρ t) * (2 * R) :=
          mul_le_mul_of_nonneg_left hR_add (hdiff_nn t ht_all)
        linarith
      nlinarith [hR_pos]
    have hi_sub : IntervalIntegrable (fun t => (R - ρ t) ^ m) volume (-τ_h) τ_h :=
      (hpow_c.mono (Icc_subset_Icc (by linarith) hτh_le)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith)
    have hm_sub : (2 * τ_h) * (δ / 4) ^ m ≤ ∫ t in (-τ_h)..τ_h, (R - ρ t) ^ m := by
      have hm := intervalIntegral.integral_mono_on (by linarith : -τ_h ≤ τ_h)
        (intervalIntegrable_const (μ := volume) (c := (δ / 4) ^ m)) hi_sub
        fun t ht => pow_le_pow_left₀ (by positivity) (hsub_lb t ht) m
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have hge_full : ∫ t in (-τ_h)..τ_h, (R - ρ t) ^ m ≤ ∫ t in (-τ)..τ, (R - ρ t) ^ m := by
      have h1 : 0 ≤ ∫ t in (-τ)..(-τ_h), (R - ρ t) ^ m :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht =>
          pow_nonneg (hdiff_nn t ⟨ht.1, ht.2.trans (by linarith)⟩) m
      have h2 : 0 ≤ ∫ t in τ_h..τ, (R - ρ t) ^ m :=
        intervalIntegral.integral_nonneg hτh_le fun t ht =>
          pow_nonneg (hdiff_nn t ⟨by linarith [ht.1], ht.2⟩) m
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        ((hpow_c.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
          (μ := volume) (by linarith : -τ ≤ -τ_h)) hi_sub
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        ((hpow_c.mono (Icc_subset_Icc le_rfl hτh_le)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith : -τ ≤ τ_h))
        ((hpow_c.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
          (μ := volume) hτh_le)
      linarith
    have h2τh_lb : √(2 * R / K_hi) * √δ ≤ 2 * τ_h := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 : ℝ) * τ_h = √(4 * ((R ^ 2 - r ^ 2) / (2 * K_hi))) by
          rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      refine Real.sqrt_le_sqrt ?_
      have hrr : R ^ 2 - r ^ 2 = (R + r) * δ := by dsimp only [δ]; ring
      rw [hrr, show 4 * ((R + r) * δ / (2 * K_hi)) = 2 * (R + r) / K_hi * δ by
        field_simp [hKhi_pos.ne']; ring]
      have h1 : 2 * R / K_hi ≤ 2 * (R + r) / K_hi :=
        div_le_div_of_nonneg_right (by linarith) hKhi_pos.le
      exact mul_le_mul_of_nonneg_right h1 hδ_pos.le
    have hpow_rew : (δ / 4) ^ m = (1 / 4 : ℝ) ^ m * δ ^ m := by
      rw [div_eq_mul_inv, mul_pow, mul_comm, one_div]
    calc √(2 * R / K_hi) * (1 / 4 : ℝ) ^ m * δ ^ m * √δ
        = (√(2 * R / K_hi) * √δ) * ((1 / 4 : ℝ) ^ m * δ ^ m) := by ring
      _ ≤ (2 * τ_h) * ((1 / 4 : ℝ) ^ m * δ ^ m) :=
          mul_le_mul_of_nonneg_right h2τh_lb (by positivity)
      _ = (2 * τ_h) * (δ / 4) ^ m := by rw [hpow_rew]
      _ ≤ ∫ t in (-τ_h)..τ_h, (R - ρ t) ^ m := hm_sub
      _ ≤ ∫ t in (-τ)..τ, (R - ρ t) ^ m := hge_full
  · have hm := intervalIntegral.integral_mono_on (by linarith : -τ ≤ τ)
      (hpow_c.intervalIntegrable_of_Icc (μ := volume) (by linarith))
      (intervalIntegrable_const (μ := volume) (c := δ ^ m))
      fun t ht => pow_le_pow_left₀ (hdiff_nn t ht) (hdiff_le t ht) m
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hτ_le : τ ≤ √(2 * R / κ) * √δ := by
      refine hdur.2.trans ?_
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hrr : R ^ 2 - r ^ 2 = (R + r) * δ := by dsimp only [δ]; ring
      rw [hrr, show (R + r) * δ / κ = (R + r) / κ * δ by ring]
      have h1 : (R + r) / κ ≤ 2 * R / κ := div_le_div_of_nonneg_right (by linarith) hκ_pos.le
      exact mul_le_mul_of_nonneg_right h1 hδ_pos.le
    calc ∫ t in (-τ)..τ, (R - ρ t) ^ m
        ≤ (τ - -τ) * δ ^ m := hm
      _ = 2 * τ * δ ^ m := by ring
      _ ≤ 2 * (√(2 * R / κ) * √δ) * δ ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le (by norm_num)) (by positivity)
      _ = 2 * √(2 * R / κ) * δ ^ m * √δ := by ring

/-! ## Section 2: Non-Radial 3D Grazing-Geodesic Drift Bounds & `1/2`-Hölder Boundary Stability -/

/-- A `C²` non-radial `g`-geodesic `γ` on `Icc (-τ) τ` (`0 < τ`) staying inside `outerShell3D r₀ R`,
tangent at `t = 0` to the sphere of radius `‖γ 0‖` (`inner ℝ (γ 0) (γ' 0) = 0`), and exiting the
outer sphere `S²_R` at `t = ±τ`. -/
structure IsNonRadialGrazingGeodesic3D
    (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)) (r₀ R τ : ℝ) : Prop where
  hτ : 0 < τ
  in_shell : ∀ t ∈ Icc (-τ) τ, γ t ∈ outerShell3D r₀ R
  hasDeriv_γ : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt γ (γ' t) (Icc (-τ) τ) t
  hasDeriv_γ' : ∀ t ∈ Icc (-τ) τ, HasDerivWithinAt γ' (γ'' t) (Icc (-τ) τ) t
  cont_γ' : ContinuousOn γ' (Icc (-τ) τ)
  cont_γ'' : ContinuousOn γ'' (Icc (-τ) τ)
  ode : ∀ t ∈ Icc (-τ) τ, ∀ w : EuclideanSpace ℝ (Fin 3),
    g (γ t) (γ'' t) w + koszulForm Dg (γ t) (γ' t) w = 0
  tan_zero : inner ℝ (γ 0) (γ' 0) = 0
  bdry_pos : ‖γ τ‖ = R
  bdry_neg : ‖γ (-τ)‖ = R

/-- Exact conservation of Riemannian speed along a non-radial grazing geodesic on `Icc (-τ) τ`. -/
theorem IsNonRadialGrazingGeodesic3D.speed_const {r₀ R τ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hgeo : IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ) :
    ∀ t ∈ Icc (-τ) τ, g (γ t) (γ' t) (γ' t) = g (γ 0) (γ' 0) (γ' 0) := by
  have hmaps : MapsTo γ (Icc (-τ) τ) (Metric.closedBall 0 R) := fun s hs => by
    simpa [Metric.mem_closedBall, dist_zero_right] using (hgeo.in_shell s hs).2
  have hderiv0 : ∀ t ∈ Icc (-τ) τ,
      HasDerivWithinAt (fun s => g (γ s) (γ' s) (γ' s)) 0 (Icc (-τ) τ) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s => g (γ s) (γ' t) (γ' t))
        (Dg (γ t) (γ' t) (γ' t) (γ' t)) (Icc (-τ) τ) t :=
      (hg_d (γ t) (hmaps ht) (γ' t) (γ' t)).comp_hasDerivWithinAt t (hgeo.hasDeriv_γ t ht) hmaps
    have hγ_cont : ContinuousWithinAt γ (Icc (-τ) τ) t := (hgeo.hasDeriv_γ t ht).continuousWithinAt
    have hg_cont : ContinuousWithinAt (fun s => g (γ s)) (Icc (-τ) τ) t :=
      (hg_c (γ t) (hmaps ht)).comp hγ_cont hmaps
    have hu_cont : ContinuousWithinAt γ' (Icc (-τ) τ) t :=
      (hgeo.hasDeriv_γ' t ht).continuousWithinAt
    have hsub_nhds : 𝓝[Icc (-τ) τ \ {t}] t ≤ 𝓝[Icc (-τ) τ] t :=
      nhdsWithin_mono t Set.sdiff_subset
    have h2 : Tendsto (fun s => (s - t)⁻¹ * g (γ s) (γ' s - γ' t) (γ' t))
        (𝓝[Icc (-τ) τ \ {t}] t) (𝓝 (g (γ t) (γ'' t) (γ' t))) := by
      have hgu : Tendsto (fun s => g (γ s) (slope γ' t s) (γ' t))
          (𝓝[Icc (-τ) τ \ {t}] t) (𝓝 (g (γ t) (γ'' t) (γ' t))) := by
        have hg_t := hg_cont.tendsto.mono_left hsub_nhds
        have hsl := hasDerivWithinAt_iff_tendsto_slope.1 (hgeo.hasDeriv_γ' t ht)
        have h1_t : Tendsto (fun s => g (γ s) (slope γ' t s))
            (𝓝[Icc (-τ) τ \ {t}] t) (𝓝 (g (γ t) (γ'' t))) :=
          ((isBoundedBilinearMap_apply (𝕜 := ℝ)
            (F := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).continuous.tendsto _).comp
            (hg_t.prodMk_nhds hsl)
        exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
          (h1_t.prodMk_nhds tendsto_const_nhds)
      refine hgu.congr fun s => ?_
      simp [slope_def_module, map_smul, smul_eq_mul]
    have h3 : Tendsto (fun s => (s - t)⁻¹ * g (γ s) (γ' s) (γ' s - γ' t))
        (𝓝[Icc (-τ) τ \ {t}] t) (𝓝 (g (γ t) (γ' t) (γ'' t))) := by
      have hgw : Tendsto (fun s => g (γ s) (γ' s) (slope γ' t s))
          (𝓝[Icc (-τ) τ \ {t}] t) (𝓝 (g (γ t) (γ' t) (γ'' t))) := by
        have hg_t := hg_cont.tendsto.mono_left hsub_nhds
        have hu_t := hu_cont.tendsto.mono_left hsub_nhds
        have hsl := hasDerivWithinAt_iff_tendsto_slope.1 (hgeo.hasDeriv_γ' t ht)
        have h1_t : Tendsto (fun s => g (γ s) (γ' s))
            (𝓝[Icc (-τ) τ \ {t}] t) (𝓝 (g (γ t) (γ' t))) :=
          ((isBoundedBilinearMap_apply (𝕜 := ℝ)
            (F := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).continuous.tendsto _).comp
            (hg_t.prodMk_nhds hu_t)
        exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
          (h1_t.prodMk_nhds hsl)
      refine hgw.congr fun s => ?_
      simp [slope_def_module, map_smul, smul_eq_mul]
    have h1' := hasDerivWithinAt_iff_tendsto_slope.1 h1
    have hd : HasDerivWithinAt (fun s => g (γ s) (γ' s) (γ' s))
        (Dg (γ t) (γ' t) (γ' t) (γ' t) + g (γ t) (γ'' t) (γ' t) + g (γ t) (γ' t) (γ'' t))
        (Icc (-τ) τ) t := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine ((h1'.add h2).add h3).congr fun s => ?_
      simp only [slope_def_field, map_sub, sub_apply]; ring
    have hode := hgeo.ode t ht (γ' t)
    have hzero : Dg (γ t) (γ' t) (γ' t) (γ' t) + g (γ t) (γ'' t) (γ' t) +
        g (γ t) (γ' t) (γ'' t) = 0 := by
      rw [hg_symm _ (hmaps ht) (γ' t) (γ'' t)]
      simp only [koszulForm] at hode
      linarith
    rwa [hzero] at hd
  intro t ht
  exact (convex_Icc (-τ) τ).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hderiv0 s hs).differentiableWithinAt)
    (fun s hs => by
      have hds := hderiv0 s hs
      have huniq : UniqueDiffWithinAt ℝ (Icc (-τ) τ) s :=
        uniqueDiffOn_Icc (by linarith [hgeo.hτ]) s hs
      have hfd := hds.hasFDerivWithinAt
      rw [hfd.fderivWithin huniq]
      ext; simp)
    ht ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩

/-- **Two-Sided Convexity & Position/Velocity Drift Bounds on Non-Radial Grazing Geodesics:**
for ANY non-radial `C¹` SPD 3D metric `(g, Dg)` on `outerShell3D r₀ R` with
`c₀ ‖w‖² ≤ g x w w ≤ C_g ‖w‖²`, `|Dg x u v w| ≤ M_Dg ‖u‖ ‖v‖ ‖w‖`, `(3 / (2 c₀)) M_Dg R < 1`,
and any unit-speed grazing `g`-geodesic `γ` (`g (γ 0) (γ' 0) (γ' 0) = 1`), we obtain:
1. Speed bounds: `1 / √C_g ≤ ‖γ' t‖ ≤ 1 / √c₀`.
2. Acceleration bound: `‖γ'' t‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg`.
3. Two-sided radial-foliation convexity on `φ(t) = (1/2) ‖γ t‖²`:
   `(1 - (3 / (2 * c₀)) * M_Dg * R) / C_g ≤ φ'' t ≤ (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀`.
4. Position and velocity drift:
   `‖γ t - γ 0‖ ≤ (1 / √c₀) * |t|` and `‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * |t|`. -/
theorem nonradial_grazing_geodesic_bounds_3D {r₀ R c₀ C_g M_Dg τ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hgeo : IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ)
    (hunit : g (γ 0) (γ' 0) (γ' 0) = 1) :
    let φ : ℝ → ℝ := fun t => (1 / 2) * ‖γ t‖ ^ 2
    let φ' : ℝ → ℝ := fun t => inner ℝ (γ t) (γ' t)
    let φ'' : ℝ → ℝ := fun t => ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)
    (∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ (φ' t) (Icc (-τ) τ) t) ∧
    (∀ t ∈ Icc (-τ) τ, HasDerivWithinAt φ' (φ'' t) (Icc (-τ) τ) t) ∧
    (∀ t ∈ Icc (-τ) τ, 1 / √C_g ≤ ‖γ' t‖ ∧ ‖γ' t‖ ≤ 1 / √c₀) ∧
    (∀ t ∈ Icc (-τ) τ, ‖γ'' t‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg) ∧
    (∀ t ∈ Icc (-τ) τ,
      (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g ≤ φ'' t ∧
      φ'' t ≤ (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀) ∧
    (∀ t ∈ Icc (-τ) τ,
      ‖γ t - γ 0‖ ≤ (1 / √c₀) * |t| ∧
      ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * |t|) := by
  dsimp only
  have hspeed := hgeo.speed_const hg_symm hg_c hg_d
  have hvel : ∀ t ∈ Icc (-τ) τ, 1 / √C_g ≤ ‖γ' t‖ ∧ ‖γ' t‖ ≤ 1 / √c₀ := fun t ht => by
    have hsp := hspeed t ht; rw [hunit] at hsp
    have hlo_t := hg_lo (γ t) (hgeo.in_shell t ht) (γ' t)
    have hhi_t := hg_hi (γ t) (hgeo.in_shell t ht) (γ' t)
    rw [hsp] at hlo_t hhi_t
    have hsq_lo : 1 / C_g ≤ ‖γ' t‖ ^ 2 := by rw [div_le_iff₀ hCg]; linarith
    have hsq_hi : ‖γ' t‖ ^ 2 ≤ 1 / c₀ := by rw [le_div_iff₀ hc₀]; linarith
    constructor
    · rw [← Real.sqrt_sq (norm_nonneg (γ' t)), ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt hsq_lo
    · rw [← Real.sqrt_sq (norm_nonneg (γ' t)), ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt hsq_hi
  have hacc_sq : ∀ t ∈ Icc (-τ) τ, ‖γ'' t‖ ≤ (3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2 := fun t ht => by
    by_cases h0 : ‖γ'' t‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖γ'' t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hode := hgeo.ode t ht (γ'' t)
      have hcoer := hg_lo (γ t) (hgeo.in_shell t ht) (γ'' t)
      have h1 := hDg_bd (γ t) (hgeo.in_shell t ht) (γ' t) (γ'' t) (γ' t)
      have h2 := hDg_bd (γ t) (hgeo.in_shell t ht) (γ' t) (γ' t) (γ'' t)
      have hK_le : |koszulForm Dg (γ t) (γ' t) (γ'' t)| ≤
          (3 / 2) * M_Dg * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by
        dsimp only [koszulForm]
        have htri : |Dg (γ t) (γ' t) (γ'' t) (γ' t) - (1 / 2) * Dg (γ t) (γ' t) (γ' t) (γ'' t)| ≤
            |Dg (γ t) (γ' t) (γ'' t) (γ' t)| + (1 / 2) * |Dg (γ t) (γ' t) (γ' t) (γ'' t)| := by
          calc |Dg (γ t) (γ' t) (γ'' t) (γ' t) - (1 / 2) * Dg (γ t) (γ' t) (γ' t) (γ'' t)|
              ≤ |Dg (γ t) (γ' t) (γ'' t) (γ' t)| +
                  |(1 / 2) * Dg (γ t) (γ' t) (γ' t) (γ'' t)| := abs_sub _ _
            _ = |Dg (γ t) (γ' t) (γ'' t) (γ' t)| +
                  (1 / 2) * |Dg (γ t) (γ' t) (γ' t) (γ'' t)| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        nlinarith [h1, h2, htri]
      have hsq : c₀ * ‖γ'' t‖ ^ 2 ≤ (3 / 2) * M_Dg * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by
        have hneg : g (γ t) (γ'' t) (γ'' t) = -koszulForm Dg (γ t) (γ' t) (γ'' t) := by linarith
        have hle := neg_le_abs (koszulForm Dg (γ t) (γ' t) (γ'' t))
        linarith
      have hdiv : c₀ * ‖γ'' t‖ ≤ (3 / 2) * M_Dg * ‖γ' t‖ ^ 2 := by nlinarith [hpos, hsq]
      rw [show (3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2 = ((3 / 2) * M_Dg * ‖γ' t‖ ^ 2) / c₀ by
        field_simp [hc₀.ne']]
      rwa [le_div_iff₀ hc₀, mul_comm]
  have hacc : ∀ t ∈ Icc (-τ) τ, ‖γ'' t‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg := fun t ht => by
    have hv2 : ‖γ' t‖ ^ 2 ≤ 1 / c₀ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hvel t ht).2 2
      rwa [div_pow, one_pow, Real.sq_sqrt hc₀.le] at h1
    calc ‖γ'' t‖ ≤ (3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2 := hacc_sq t ht
      _ ≤ (3 / (2 * c₀)) * M_Dg * (1 / c₀) := mul_le_mul_of_nonneg_left hv2 (by positivity)
      _ = (3 / (2 * c₀ ^ 2)) * M_Dg := by field_simp [hc₀.ne']
  have hφ_d : ∀ t ∈ Icc (-τ) τ,
      HasDerivWithinAt (fun s => (1 / 2) * ‖γ s‖ ^ 2) (inner ℝ (γ t) (γ' t)) (Icc (-τ) τ) t := by
    intro t ht
    have h1 : (fun s => (1 / 2) * ‖γ s‖ ^ 2) = fun s => (1 / 2) * inner ℝ (γ s) (γ s) :=
      funext fun s => by rw [real_inner_self_eq_norm_sq]
    rw [h1]
    have hd := ((hgeo.hasDeriv_γ t ht).inner ℝ (hgeo.hasDeriv_γ t ht)).const_mul (1 / 2 : ℝ)
    convert hd using 1
    rw [real_inner_comm (γ' t) (γ t)]; ring
  have hφ'_d : ∀ t ∈ Icc (-τ) τ,
      HasDerivWithinAt (fun s => inner ℝ (γ s) (γ' s))
        (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) (Icc (-τ) τ) t := by
    intro t ht
    have hd := (hgeo.hasDeriv_γ t ht).inner ℝ (hgeo.hasDeriv_γ' t ht)
    convert hd using 1
    rw [real_inner_self_eq_norm_sq]; ring
  have hφ''_bd : ∀ t ∈ Icc (-τ) τ,
      (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t) ∧
      ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t) ≤ (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀ := fun t ht => by
    have hcs : |inner ℝ (γ t) (γ'' t)| ≤ ‖γ t‖ * ‖γ'' t‖ := abs_real_inner_le_norm _ _
    have hR_le : ‖γ t‖ ≤ R := (hgeo.in_shell t ht).2
    have hprod : ‖γ t‖ * ‖γ'' t‖ ≤ R * ((3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2) :=
      mul_le_mul hR_le (hacc_sq t ht) (norm_nonneg _) (le_trans (norm_nonneg _) hR_le)
    have hlo_v : 1 / C_g ≤ ‖γ' t‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (hvel t ht).1 2
      rwa [div_pow, one_pow, Real.sq_sqrt hCg.le] at h1
    have hhi_v : ‖γ' t‖ ^ 2 ≤ 1 / c₀ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hvel t ht).2 2
      rwa [div_pow, one_pow, Real.sq_sqrt hc₀.le] at h1
    have habs_le : |inner ℝ (γ t) (γ'' t)| ≤ (3 / (2 * c₀)) * M_Dg * R * ‖γ' t‖ ^ 2 := by
      linarith [show R * ((3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2) =
        (3 / (2 * c₀)) * M_Dg * R * ‖γ' t‖ ^ 2 by ring]
    have h1 := neg_abs_le (inner ℝ (γ t) (γ'' t))
    have h2 := le_abs_self (inner ℝ (γ t) (γ'' t))
    constructor
    · have ha : (1 - (3 / (2 * c₀)) * M_Dg * R) * (1 / C_g) ≤
          (1 - (3 / (2 * c₀)) * M_Dg * R) * ‖γ' t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hlo_v (by linarith)
      linarith [show (1 - (3 / (2 * c₀)) * M_Dg * R) * (1 / C_g) =
        (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g by ring]
    · have hR_nn : 0 ≤ R := le_trans (norm_nonneg (γ t)) hR_le
      have hb : (1 + (3 / (2 * c₀)) * M_Dg * R) * ‖γ' t‖ ^ 2 ≤
          (1 + (3 / (2 * c₀)) * M_Dg * R) * (1 / c₀) :=
        mul_le_mul_of_nonneg_left hhi_v (by positivity)
      linarith [show (1 + (3 / (2 * c₀)) * M_Dg * R) * (1 / c₀) =
        (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀ by ring]
  have hdrift : ∀ t ∈ Icc (-τ) τ,
      ‖γ t - γ 0‖ ≤ (1 / √c₀) * |t| ∧ ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * |t| := by
    have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
    intro t ht
    constructor
    · have hmv := (convex_Icc (-τ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => hgeo.hasDeriv_γ s hs) (fun s hs => (hvel s hs).2) h0_mem ht
      simpa [Real.norm_eq_abs, sub_zero] using hmv
    · have hmv := (convex_Icc (-τ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => hgeo.hasDeriv_γ' s hs) (fun s hs => hacc s hs) h0_mem ht
      simpa [Real.norm_eq_abs, sub_zero] using hmv
  exact ⟨hφ_d, hφ'_d, hvel, hacc, hφ''_bd, hdrift⟩

/-- **Quantitative `1/2`-Hölder Boundary Stability on General Non-Radial 3D Outer Shells:**
for ANY non-radial `C¹` SPD 3D metric `(g, Dg)` on `outerShell3D r₀ R` with
`(3 / (2 c₀)) * M_Dg * R < 1`, there exists an explicit `C_bdry > 0` (depending ONLY on
`r₀, R, c₀, C_g, M_Dg`) such that for ANY continuous, symmetric, radial-gauged, `M_Dh`-Lipschitz
2-tensor `h` on `outerShell3D r₀ R` with `‖h x‖ ≤ M_h`, if at `z ∈ S²_R` every unit tangent
vector `v ⊥ z` admits shallow unit-speed grazing `g`-geodesics `γ` at depth `δ ∈ (0, R - r₀]` with
`|∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)| ≤ B`, then:
`‖h z‖ ≤ C_bdry * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B)`. -/
theorem nonradial_grazing_bdry_holder_stability_3D {r₀ R c₀ C_g M_Dg : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖) :
    ∃ C_bdry : ℝ, 0 < C_bdry ∧
      ∀ (z : EuclideanSpace ℝ (Fin 3))
        (h : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (M_h M_Dh B : ℝ),
        ‖z‖ = R → 0 ≤ M_h → 0 ≤ M_Dh → 0 ≤ B →
        ContinuousOn h (outerShell3D r₀ R) →
        (∀ x ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = h x w u) →
        (∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), h x x w = 0) →
        (∀ x ∈ outerShell3D r₀ R, ‖h x‖ ≤ M_h) →
        (∀ x₁ ∈ outerShell3D r₀ R, ∀ x₂ ∈ outerShell3D r₀ R, ‖h x₁ - h x₂‖ ≤ M_Dh * ‖x₁ - x₂‖) →
        (∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
          ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
          ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
            IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ ∧
            γ 0 = ((R - δ) / R) • z ∧
            γ' 0 = (1 / √(g (γ 0) v v)) • v ∧
            |∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)| ≤ B) →
        ‖h z‖ ≤ C_bdry * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B) := by
  have hR : 0 < R := hr₀.trans hr₀R
  have hd₀_pos : 0 < R - r₀ := sub_pos.2 hr₀R
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀
  have hκ_pos : 0 < κ := div_pos (by linarith) hCg
  have hKhi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  set C₁ : ℝ := C_g / (2 * √(R / K_hi))
  set C₂ : ℝ := C_g * ((1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
    (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)))
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  set C_bdry : ℝ := max (2 * √(C₁ * C₂)) (2 * C₁ / √(R - r₀))
  refine ⟨C_bdry, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro z h M_h M_Dh B hz hMh_nn hMDh_nn hB_nn hh_c hh_symm hh_rad hh_bd hh_lip hgraz
  have hz_mem : z ∈ outerShell3D r₀ R := ⟨by rw [hz]; exact hr₀R.le, by rw [hz]⟩
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  refine radial_gauge_sym2_opNorm_le_tan hz_ne (by positivity) (hh_symm z hz_mem) (hh_rad z hz_mem)
    fun v hv hvz => ?_
  have hstep : ∀ δ : ℝ, 0 < δ → δ ≤ R - r₀ →
      |h z v v| ≤ C₁ * B / √δ + C₂ * (M_h + M_Dh) * √δ := by
    intro δ hδ hδ_le
    obtain ⟨τ, γ, γ', γ'', hgeo, hγ0, hγ'0, hX_bd⟩ := hgraz v δ hv hvz hδ hδ_le
    have hγ0_mem : γ 0 ∈ outerShell3D r₀ R := hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
    have hgv_pos : 0 < g (γ 0) v v := by
      have h1 := hg_lo (γ 0) hγ0_mem v; rw [hv, one_pow, mul_one] at h1; linarith
    have hgv_le : g (γ 0) v v ≤ C_g := by
      have h1 := hg_hi (γ 0) hγ0_mem v; rwa [hv, one_pow, mul_one] at h1
    have hunit : g (γ 0) (γ' 0) (γ' 0) = 1 := by
      rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
      rw [Real.sq_sqrt hgv_pos.le]
    obtain ⟨hφ_d, hφ'_d, hvel, -, hφ''_bd, hdrift⟩ :=
      nonradial_grazing_geodesic_bounds_3D hc₀ hCg hMDg_nn hconv hg_symm hg_c hg_d hg_lo hg_hi
        hDg_bd hgeo hunit
    have hγ0_norm : ‖γ 0‖ = R - δ := by
      rw [hγ0, norm_smul, hz, Real.norm_of_nonneg (div_nonneg (by linarith) hR.le)]
      field_simp [hR.ne']
    have hdur := grazing_duration_bounds_1D hgeo.hτ hκ_pos hKhi_pos hφ_d hφ'_d
      (by rw [hγ0_norm]) hgeo.tan_zero (by rw [hgeo.bdry_pos])
      (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
    have hτ_lo : √(R / K_hi) * √δ ≤ τ := by
      refine le_trans ?_ hdur.1
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hrr : R ^ 2 - (R - δ) ^ 2 = (2 * R - δ) * δ := by ring
      rw [hrr, show (2 * R - δ) * δ / K_hi = (2 * R - δ) / K_hi * δ by ring]
      have h1 : R / K_hi ≤ (2 * R - δ) / K_hi :=
        div_le_div_of_nonneg_right (by linarith) hKhi_pos.le
      exact mul_le_mul_of_nonneg_right h1 hδ.le
    have hτ_hi : τ ≤ √(2 * R / κ) * √δ := by
      refine hdur.2.trans ?_
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hrr : R ^ 2 - (R - δ) ^ 2 = (2 * R - δ) * δ := by ring
      rw [hrr, show (2 * R - δ) * δ / κ = (2 * R - δ) / κ * δ by ring]
      have h1 : (2 * R - δ) / κ ≤ 2 * R / κ := div_le_div_of_nonneg_right (by linarith) hκ_pos.le
      exact mul_le_mul_of_nonneg_right h1 hδ.le
    have hγ0_z : ‖γ 0 - z‖ = δ := by
      have hsub : γ 0 - z = (-(δ / R)) • z := by
        rw [hγ0]
        calc ((R - δ) / R) • z - z = ((R - δ) / R) • z - (1 : ℝ) • z := by rw [one_smul]
          _ = ((R - δ) / R - 1) • z := (sub_smul _ _ _).symm
          _ = (-(δ / R)) • z := by congr 1; field_simp [hR.ne']; ring
      rw [hsub, norm_smul, hz, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ hR)]
      field_simp [hR.ne']
    have hpt_err : ∀ t ∈ Icc (-τ) τ,
        |h (γ t) (γ' t) (γ' t) - h z (γ' 0) (γ' 0)| ≤
          ((1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
            (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ))) *
            (M_h + M_Dh) * √δ := by
      intro t ht
      have ht_le : |t| ≤ τ := abs_le.2 ht
      have hγ_c_dist : ‖γ t - z‖ ≤ δ + (1 / √c₀) * τ := by
        calc ‖γ t - z‖ = ‖(γ t - γ 0) + (γ 0 - z)‖ := by congr 1; abel
          _ ≤ ‖γ t - γ 0‖ + ‖γ 0 - z‖ := norm_add_le _ _
          _ ≤ (1 / √c₀) * |t| + δ := add_le_add (hdrift t ht).1 (le_of_eq hγ0_z)
          _ ≤ (1 / √c₀) * τ + δ := by
              have := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ 1 / √c₀); linarith
          _ = δ + (1 / √c₀) * τ := add_comm _ _
      have hδ_le_rt : δ ≤ √(R - r₀) * √δ := by
        have h1 : √δ ≤ √(R - r₀) := Real.sqrt_le_sqrt hδ_le
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg δ)
        rwa [Real.mul_self_sqrt hδ.le] at h2
      have hγ_dist_rt : ‖γ t - z‖ ≤ (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * √δ := by
        have h1 := mul_le_mul_of_nonneg_left hτ_hi (by positivity : 0 ≤ 1 / √c₀)
        linarith
      have hvel_diff : ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ) * √δ := by
        calc ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * |t| := (hdrift t ht).2
          _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * τ := mul_le_mul_of_nonneg_left ht_le (by positivity)
          _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * (√(2 * R / κ) * √δ) :=
              mul_le_mul_of_nonneg_left hτ_hi (by positivity)
          _ = (3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ) * √δ := by ring
      have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
      have hdec : h (γ t) (γ' t) (γ' t) - h z (γ' 0) (γ' 0) =
          (h (γ t) - h z) (γ' t) (γ' t) + h z (γ' t - γ' 0) (γ' t + γ' 0) := by
        simp only [sub_apply, map_sub, map_add]
        rw [hh_symm z hz_mem (γ' t) (γ' 0)]; ring
      rw [hdec]
      have hA : |(h (γ t) - h z) (γ' t) (γ' t)| ≤
          (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * M_Dh * √δ := by
        have h1 := ContinuousLinearMap.le_opNorm₂ (h (γ t) - h z) (γ' t) (γ' t)
        rw [Real.norm_eq_abs] at h1
        have h2 := hh_lip (γ t) (hgeo.in_shell t ht) z hz_mem
        have hv2 : ‖γ' t‖ * ‖γ' t‖ ≤ 1 / c₀ := by
          have := mul_le_mul (hvel t ht).2 (hvel t ht).2 (norm_nonneg _) (by positivity)
          rwa [div_mul_div_comm, one_mul, Real.mul_self_sqrt hc₀.le] at this
        calc |(h (γ t) - h z) (γ' t) (γ' t)|
            ≤ ‖h (γ t) - h z‖ * ‖γ' t‖ * ‖γ' t‖ := h1
          _ = ‖h (γ t) - h z‖ * (‖γ' t‖ * ‖γ' t‖) := by ring
          _ ≤ (M_Dh * ((√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * √δ)) * (1 / c₀) :=
              mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hγ_dist_rt hMDh_nn)) hv2
                (by positivity) (by positivity)
          _ = (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * M_Dh * √δ := by ring
      have hB_t : |h z (γ' t - γ' 0) (γ' t + γ' 0)| ≤
          (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)) * M_h * √δ := by
        have h1 := ContinuousLinearMap.le_opNorm₂ (h z) (γ' t - γ' 0) (γ' t + γ' 0)
        rw [Real.norm_eq_abs] at h1
        have hsum : ‖γ' t + γ' 0‖ ≤ 2 / √c₀ := by
          calc ‖γ' t + γ' 0‖ ≤ ‖γ' t‖ + ‖γ' 0‖ := norm_add_le _ _
            _ ≤ 1 / √c₀ + 1 / √c₀ := add_le_add (hvel t ht).2 (hvel 0 h0_mem).2
            _ = 2 / √c₀ := by ring
        calc |h z (γ' t - γ' 0) (γ' t + γ' 0)|
            ≤ ‖h z‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖ := h1
          _ ≤ M_h * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ) * √δ) * (2 / √c₀) :=
              mul_le_mul (mul_le_mul (hh_bd z hz_mem) hvel_diff (norm_nonneg _) hMh_nn) hsum
                (norm_nonneg _) (by positivity)
          _ = (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)) * M_h * √δ := by ring
      refine (abs_add_le _ _).trans ?_
      have hMh_le : M_h ≤ M_h + M_Dh := by linarith
      have hMDh_le : M_Dh ≤ M_h + M_Dh := by linarith
      have hA' : (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * M_Dh * √δ ≤
          (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * (M_h + M_Dh) * √δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMDh_le (by positivity))
          (Real.sqrt_nonneg _)
      have hB' : (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)) * M_h * √δ ≤
          (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)) * (M_h + M_Dh) * √δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMh_le (by positivity))
          (Real.sqrt_nonneg _)
      linarith
    have hγ_c : ContinuousOn γ (Icc (-τ) τ) := fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
    have hhγ_c : ContinuousOn (fun t => h (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
      ((hh_c.comp hγ_c (fun t ht => hgeo.in_shell t ht)).clm_apply hgeo.cont_γ').clm_apply
        hgeo.cont_γ'
    set E_pt : ℝ := ((1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
      (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ))) * (M_h + M_Dh) * √δ
    have hdiff_int : |(∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)) -
        (2 * τ) * h z (γ' 0) (γ' 0)| ≤ (2 * τ) * E_pt := by
      have hconst : (2 * τ) * h z (γ' 0) (γ' 0) = ∫ _ in (-τ)..τ, h z (γ' 0) (γ' 0) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst, ← intervalIntegral.integral_sub
        (hhγ_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
        (intervalIntegrable_const (μ := volume) (c := h z (γ' 0) (γ' 0)))]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by linarith [hgeo.hτ])).trans ?_
      have hdiff_abs_c : ContinuousOn
          (fun t => |h (γ t) (γ' t) (γ' t) - h z (γ' 0) (γ' 0)|) (Icc (-τ) τ) :=
        (hhγ_c.sub continuousOn_const).abs
      have hm := intervalIntegral.integral_mono_on (by linarith [hgeo.hτ])
        (hdiff_abs_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
        (intervalIntegrable_const (μ := volume) (c := E_pt)) hpt_err
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have h2τ_h : (2 * τ) * |h z (γ' 0) (γ' 0)| ≤ B + (2 * τ) * E_pt := by
      have htri : |(2 * τ) * h z (γ' 0) (γ' 0)| ≤
          |∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)| +
            |(∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)) - (2 * τ) * h z (γ' 0) (γ' 0)| := by
        have h1 : (2 * τ) * h z (γ' 0) (γ' 0) =
            (∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)) -
              ((∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)) - (2 * τ) * h z (γ' 0) (γ' 0)) := by ring
        conv_lhs => rw [h1]
        exact abs_sub _ _
      rw [abs_mul, abs_of_pos (by linarith [hgeo.hτ] : (0 : ℝ) < 2 * τ)] at htri
      linarith
    have hγ'0_eq : |h z v v| = g (γ 0) v v * |h z (γ' 0) (γ' 0)| := by
      rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √(g (γ 0) v v))]
      have hsq : g (γ 0) v v * (1 / √(g (γ 0) v v) * (1 / √(g (γ 0) v v) * |h z v v|)) =
          |h z v v| := by
        field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
        rw [Real.sq_sqrt hgv_pos.le]
      linarith
    have hdiv_2τ : |h z (γ' 0) (γ' 0)| ≤ B / (2 * τ) + E_pt := by
      have h2τ_pos : 0 < 2 * τ := by linarith [hgeo.hτ]
      rw [← mul_le_mul_iff_right₀ h2τ_pos]
      have hrew : (B / (2 * τ) + E_pt) * (2 * τ) = B + (2 * τ) * E_pt := by
        field_simp [hgeo.hτ.ne']
      linarith
    have hB_div : B / (2 * τ) ≤ B / (2 * √(R / K_hi) * √δ) :=
      div_le_div_of_nonneg_left hB_nn (by positivity) (by linarith)
    calc |h z v v| = g (γ 0) v v * |h z (γ' 0) (γ' 0)| := hγ'0_eq
      _ ≤ C_g * (B / (2 * √(R / K_hi) * √δ) + E_pt) :=
          mul_le_mul hgv_le (hdiv_2τ.trans (by linarith)) (abs_nonneg _) hCg.le
      _ = C₁ * B / √δ + C₂ * (M_h + M_Dh) * √δ := by
          dsimp only [C₁, C₂, E_pt]
          field_simp [(Real.sqrt_pos.2 (div_pos hR hKhi_pos)).ne', (Real.sqrt_pos.2 hδ).ne']
  -- Balance `δ ∈ (0, R - r₀]` to obtain sharp `1/2`-Hölder boundary stability!
  by_cases hM0 : M_h + M_Dh = 0
  · have h1 := hstep (R - r₀) hd₀_pos le_rfl
    rw [hM0, mul_zero, zero_mul, add_zero] at h1
    have hle : C₁ * B / √(R - r₀) ≤ C_bdry * B := by
      have hc : C₁ / √(R - r₀) ≤ C_bdry :=
        (by
          have hnn : 0 ≤ C₁ / √(R - r₀) := by positivity
          linarith [show 2 * C₁ / √(R - r₀) = 2 * (C₁ / √(R - r₀)) by ring] :
          C₁ / √(R - r₀) ≤ 2 * C₁ / √(R - r₀)).trans (le_max_right _ _)
      have hm := mul_le_mul_of_nonneg_right hc hB_nn
      linarith [show C₁ / √(R - r₀) * B = C₁ * B / √(R - r₀) by ring]
    have hnn : 0 ≤ C_bdry * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ)) := by positivity
    linarith
  · have hM_pos : 0 < M_h + M_Dh := lt_of_le_of_ne (add_nonneg hMh_nn hMDh_nn) (Ne.symm hM0)
    by_cases hB0 : B = 0
    · by_contra hgt
      push Not at hgt
      have hx_pos : 0 < |h z v v| := lt_of_le_of_ne (abs_nonneg _) fun h0 => by
        rw [← h0, hB0] at hgt
        simp only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul, add_zero,
          mul_zero] at hgt
        linarith
      set δ_s : ℝ := min (R - r₀) ((|h z v v| / (2 * C₂ * (M_h + M_Dh))) ^ 2)
      have hδs_pos : 0 < δ_s := lt_min hd₀_pos (sq_pos_of_pos (div_pos hx_pos (by positivity)))
      have h1 := hstep δ_s hδs_pos (min_le_left _ _)
      rw [hB0, mul_zero, zero_div, zero_add] at h1
      have hrt : √δ_s ≤ |h z v v| / (2 * C₂ * (M_h + M_Dh)) := by
        calc √δ_s ≤ √((|h z v v| / (2 * C₂ * (M_h + M_Dh))) ^ 2) :=
              Real.sqrt_le_sqrt (min_le_right _ _)
          _ = |h z v v| / (2 * C₂ * (M_h + M_Dh)) := Real.sqrt_sq (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ C₂ * (M_h + M_Dh))
      have h3 : C₂ * (M_h + M_Dh) * (|h z v v| / (2 * C₂ * (M_h + M_Dh))) = |h z v v| / 2 := by
        field_simp [hC₂_pos.ne', hM_pos.ne']
      linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      set δ_opt : ℝ := (C₁ * B) / (C₂ * (M_h + M_Dh))
      have hδo_pos : 0 < δ_opt := div_pos (by positivity) (by positivity)
      rcases le_total δ_opt (R - r₀) with hle_d₀ | hgt_d₀
      · have h1 := hstep δ_opt hδo_pos hle_d₀
        have hsqrt_eq : C₁ * B / √δ_opt + C₂ * (M_h + M_Dh) * √δ_opt =
            2 * √(C₁ * C₂) * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ)) := by
          have hA : C₁ * B / √δ_opt = √(C₁ * C₂) * √(B * (M_h + M_Dh)) := by
            dsimp only [δ_opt]
            rw [Real.sqrt_div (by positivity), div_div_eq_mul_div,
              div_eq_iff (Real.sqrt_pos.2 (mul_pos hC₁_pos hB_pos)).ne']
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
            have hL : C₁ * B * √(C₂ * (M_h + M_Dh)) =
                √((C₁ * B) ^ 2 * (C₂ * (M_h + M_Dh))) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            rw [hL]; congr 1; ring
          have hB_eq : C₂ * (M_h + M_Dh) * √δ_opt = √(C₁ * C₂) * √(B * (M_h + M_Dh)) := by
            dsimp only [δ_opt]
            rw [Real.sqrt_div (by positivity), mul_div_assoc',
              div_eq_iff (Real.sqrt_pos.2 (mul_pos hC₂_pos hM_pos)).ne']
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
            have hL : C₂ * (M_h + M_Dh) * √(C₁ * B) =
                √((C₂ * (M_h + M_Dh)) ^ 2 * (C₁ * B)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            rw [hL]; congr 1; ring
          rw [hA, hB_eq, Real.sqrt_mul hB_pos.le (M_h + M_Dh),
            ← Real.sqrt_eq_rpow B, ← Real.sqrt_eq_rpow (M_h + M_Dh)]
          ring
        rw [hsqrt_eq] at h1
        have h2 := mul_le_mul_of_nonneg_right (le_max_left (2 * √(C₁ * C₂))
          (2 * C₁ / √(R - r₀)))
          (mul_nonneg (rpow_nonneg hB_nn (1 / 2 : ℝ)) (rpow_nonneg hM_pos.le (1 / 2 : ℝ)))
        have h3 : 0 ≤ C_bdry * B := by positivity
        linarith
      · have h1 := hstep (R - r₀) hd₀_pos le_rfl
        have hM_le_B : C₂ * (M_h + M_Dh) ≤ C₁ * B / (R - r₀) := by
          rw [le_div_iff₀ hd₀_pos]
          have h2 : (R - r₀) * (C₂ * (M_h + M_Dh)) ≤ C₁ * B := by
            dsimp only [δ_opt] at hgt_d₀
            rwa [le_div_iff₀ (by positivity : 0 < C₂ * (M_h + M_Dh))] at hgt_d₀
          linarith
        have h2 : C₂ * (M_h + M_Dh) * √(R - r₀) ≤ C₁ * B / √(R - r₀) := by
          have h3 := mul_le_mul_of_nonneg_right hM_le_B (Real.sqrt_nonneg (R - r₀))
          have hrew : C₁ * B / (R - r₀) * √(R - r₀) = C₁ * B / √(R - r₀) := by
            have hrt_pos : 0 < √(R - r₀) := Real.sqrt_pos.2 hd₀_pos
            rw [div_mul_eq_mul_div, div_eq_div_iff hd₀_pos.ne' hrt_pos.ne']
            calc C₁ * B * √(R - r₀) * √(R - r₀) = C₁ * B * (√(R - r₀) * √(R - r₀)) := by ring
              _ = C₁ * B * (R - r₀) := by rw [Real.mul_self_sqrt hd₀_pos.le]
          linarith
        have hsum_le : C₁ * B / √(R - r₀) + C₂ * (M_h + M_Dh) * √(R - r₀) ≤
            (2 * C₁ / √(R - r₀)) * B := by
          linarith [show (2 * C₁ / √(R - r₀)) * B = 2 * (C₁ * B / √(R - r₀)) by ring]
        have h3 := mul_le_mul_of_nonneg_right
          (le_max_right (2 * √(C₁ * C₂)) (2 * C₁ / √(R - r₀))) hB_nn
        have hnn : 0 ≤ C_bdry * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ)) := by positivity
        linarith


/-- **Exact Zero-Order Boundary Determination on General Non-Radial 3D Outer Shells:**
specializing `nonradial_grazing_bdry_holder_stability_3D` to `B = 0` gives `h z = 0` identically
on `S²_R` for any radial-gauged Lipschitz symmetric 2-tensor with vanishing shallow grazing
geodesic X-ray integrals — with ZERO radial symmetry and ZERO angular bandlimit! -/
theorem nonradial_grazing_bdry_vanish_3D {r₀ R c₀ C_g M_Dg M_h M_Dh : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hz : ‖z‖ = R) (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh)
    (hh_c : ContinuousOn h (outerShell3D r₀ R))
    (hh_symm : ∀ x ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = h x w u)
    (hh_rad : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), h x x w = 0)
    (hh_bd : ∀ x ∈ outerShell3D r₀ R, ‖h x‖ ≤ M_h)
    (hh_lip : ∀ x₁ ∈ outerShell3D r₀ R, ∀ x₂ ∈ outerShell3D r₀ R,
      ‖h x₁ - h x₂‖ ≤ M_Dh * ‖x₁ - x₂‖)
    (hgraz0 : ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
      ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ ∧
        γ 0 = ((R - δ) / R) • z ∧
        γ' 0 = (1 / √(g (γ 0) v v)) • v ∧
        ∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t) = 0) :
    h z = 0 := by
  obtain ⟨C_bdry, -, hstab⟩ := nonradial_grazing_bdry_holder_stability_3D hr₀ hr₀R hc₀ hCg hMDg_nn
    hconv hg_symm hg_c hg_d hg_lo hg_hi hDg_bd
  have hle := hstab z h M_h M_Dh 0 hz hMh_nn hMDh_nn le_rfl hh_c hh_symm hh_rad hh_bd hh_lip
    (fun v δ hv hvz hδ hδ_le => by
      obtain ⟨τ, γ, γ', γ'', hgeo, h0, h'0, hX0⟩ := hgraz0 v δ hv hvz hδ hδ_le
      exact ⟨τ, γ, γ', γ'', hgeo, h0, h'0, by rw [hX0, abs_zero]⟩)
  simp only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul, add_zero, mul_zero] at hle
  ext u w
  have h1 := ContinuousLinearMap.le_opNorm₂ (h z) u w
  rw [Real.norm_eq_abs] at h1
  have h2 : |h z u w| ≤ 0 := h1.trans (by
    calc ‖h z‖ * ‖u‖ * ‖w‖ ≤ 0 * ‖u‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (norm_nonneg u)) (norm_nonneg w)
      _ = 0 := by ring)
  simpa using abs_nonpos_iff.1 h2

/-! ## Section 3: Inductive All-Order Normal-Jet Determination, Layer-Stripping &
Radially Analytic Outer-Shell 2-Tensor Uniqueness on General Non-Radial 3D Metrics -/

/-- **Order-`m` Normal-Jet Peeling on General Non-Radial 3D Shells:**
for ANY `m : ℕ`, ANY non-radial `C¹` SPD 3D metric `(g, Dg)` with `(3 / (2 c₀)) * M_Dg * R < 1`,
and ANY symmetric radial-gauged tensor `h_m` at `z ∈ S²_R`, if `h` admits the order-`m` boundary
asymptotic `‖h x - (R - ‖x‖)^m • h_m‖ ≤ C_rem * ((R - ‖x‖)^(m+1) + (R - ‖x‖)^m * ‖x - z‖)` on
`outerShell3D r₀ R` and vanishes on shallow unit-speed grazing `g`-geodesics at `z`, then
`h_m = 0` identically! -/
theorem nonradial_grazing_order_m_jet_vanish_3D {r₀ R c₀ C_g M_Dg C_rem : ℝ} (m : ℕ)
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {h_m : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg)
    (hCrem_nn : 0 ≤ C_rem) (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hz : ‖z‖ = R)
    (hh_c : ContinuousOn h (outerShell3D r₀ R))
    (hhm_symm : ∀ u w : EuclideanSpace ℝ (Fin 3), h_m u w = h_m w u)
    (hhm_rad : ∀ w : EuclideanSpace ℝ (Fin 3), h_m z w = 0)
    (hasymp : ∀ x ∈ outerShell3D r₀ R,
      ‖h x - (R - ‖x‖) ^ m • h_m‖ ≤
        C_rem * ((R - ‖x‖) ^ (m + 1) + (R - ‖x‖) ^ m * ‖x - z‖))
    (hgraz0 : ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
      ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ ∧
        γ 0 = ((R - δ) / R) • z ∧
        γ' 0 = (1 / √(g (γ 0) v v)) • v ∧
        ∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t) = 0) :
    h_m = 0 := by
  have hR : 0 < R := hr₀.trans hr₀R
  have hd₀_pos : 0 < R - r₀ := sub_pos.2 hr₀R
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) / C_g
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg * R) / c₀
  have hκ_pos : 0 < κ := div_pos (by linarith) hCg
  have hKhi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  set c_sig : ℝ := (1 / C_g) * √(2 * R / K_hi) * (1 / 4 : ℝ) ^ m
  have hcsig_pos : 0 < c_sig := by positivity
  set C_err : ℝ := 2 * √(2 * R / κ) *
    ((1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
      (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)))
  have hCerr_nn : 0 ≤ C_err := by positivity
  have hnorm0 : ‖h_m‖ ≤ 0 := by
    refine radial_gauge_sym2_opNorm_le_tan hz_ne le_rfl hhm_symm hhm_rad fun v hv hvz => ?_
    by_contra hpos
    push Not at hpos
    set δ : ℝ := min (R - r₀) ((c_sig * |h_m v v| / (2 * (C_err + 1))) ^ 2)
    have hδ_pos : 0 < δ :=
      lt_min hd₀_pos (sq_pos_of_pos (div_pos (mul_pos hcsig_pos hpos) (by linarith)))
    have hδ_le : δ ≤ R - r₀ := min_le_left _ _
    have hr_pos : 0 < R - δ := by linarith
    obtain ⟨τ, γ, γ', γ'', hgeo, hγ0, hγ'0, hX0⟩ := hgraz0 v δ hv hvz hδ_pos hδ_le
    have hγ0_mem : γ 0 ∈ outerShell3D r₀ R := hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
    have hgv_pos : 0 < g (γ 0) v v := by
      have h1 := hg_lo (γ 0) hγ0_mem v; rw [hv, one_pow, mul_one] at h1; linarith
    have hgv_le : g (γ 0) v v ≤ C_g := by
      have h1 := hg_hi (γ 0) hγ0_mem v; rwa [hv, one_pow, mul_one] at h1
    have hunit : g (γ 0) (γ' 0) (γ' 0) = 1 := by
      rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
      rw [Real.sq_sqrt hgv_pos.le]
    obtain ⟨hφ_d, hφ'_d, hvel, -, hφ''_bd, hdrift⟩ :=
      nonradial_grazing_geodesic_bounds_3D hc₀ hCg hMDg_nn hconv hg_symm hg_c hg_d hg_lo hg_hi
        hDg_bd hgeo hunit
    have hγ0_norm : ‖γ 0‖ = R - δ := by
      rw [hγ0, norm_smul, hz, Real.norm_of_nonneg (div_nonneg hr_pos.le hR.le)]
      field_simp [hR.ne']
    have hdur := grazing_duration_bounds_1D hgeo.hτ hκ_pos hKhi_pos hφ_d hφ'_d
      (by rw [hγ0_norm]) hgeo.tan_zero (by rw [hgeo.bdry_pos])
      (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
    have hτ_hi : τ ≤ √(2 * R / κ) * √δ := by
      refine hdur.2.trans ?_
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hrr : R ^ 2 - (R - δ) ^ 2 = (2 * R - δ) * δ := by ring
      rw [hrr, show (2 * R - δ) * δ / κ = (2 * R - δ) / κ * δ by ring]
      have h1 : (2 * R - δ) / κ ≤ 2 * R / κ := div_le_div_of_nonneg_right (by linarith) hκ_pos.le
      exact mul_le_mul_of_nonneg_right h1 hδ_pos.le
    have hpow_int := grazing_depth_power_integral_bounds_1D (r := R - δ) (R := R) m hgeo.hτ
      hr_pos (by linarith)
      hκ_pos hKhi_pos hφ_d hφ'_d (by rw [hγ0_norm]) hgeo.tan_zero (by rw [hgeo.bdry_pos])
      (fun t ht => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hgeo.in_shell t ht).2 2; linarith)
      (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
    have hρ_eq : ∀ t : ℝ, √(2 * ((1 / 2 : ℝ) * ‖γ t‖ ^ 2)) = ‖γ t‖ := fun t => by
      rw [show (2 : ℝ) * ((1 / 2 : ℝ) * ‖γ t‖ ^ 2) = ‖γ t‖ ^ 2 by ring,
        Real.sqrt_sq (norm_nonneg _)]
    have hpow_lb : √(2 * R / K_hi) * (1 / 4 : ℝ) ^ m * δ ^ m * √δ ≤
        ∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m := by
      have h1 := hpow_int.1
      simp only [hρ_eq, sub_sub_cancel] at h1
      exact h1
    have hsig_lb : c_sig * |h_m v v| * δ ^ m * √δ ≤
        |∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)| := by
      rw [intervalIntegral.integral_mul_const, abs_mul,
        abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith [hgeo.hτ])
          fun t ht => pow_nonneg (by linarith [(hgeo.in_shell t ht).2]) m)]
      have hhm0 : |h_m (γ' 0) (γ' 0)| = |h_m v v| / g (γ 0) v v := by
        rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
          abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √(g (γ 0) v v))]
        field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
        rw [Real.sq_sqrt hgv_pos.le]
      have hhm0_lb : (1 / C_g) * |h_m v v| ≤ |h_m (γ' 0) (γ' 0)| := by
        rw [hhm0, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hgv_pos hgv_le
      have hint_nn : 0 ≤ ∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m := le_trans (by positivity) hpow_lb
      calc c_sig * |h_m v v| * δ ^ m * √δ
          = (√(2 * R / K_hi) * (1 / 4 : ℝ) ^ m * δ ^ m * √δ) * ((1 / C_g) * |h_m v v|) := by
            dsimp only [c_sig]; ring
        _ ≤ (∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m) * |h_m (γ' 0) (γ' 0)| :=
            mul_le_mul hpow_lb hhm0_lb (by positivity) hint_nn
    have hγ0_z : ‖γ 0 - z‖ = δ := by
      have hsub : γ 0 - z = (-(δ / R)) • z := by
        rw [hγ0]
        calc ((R - δ) / R) • z - z = ((R - δ) / R) • z - (1 : ℝ) • z := by rw [one_smul]
          _ = ((R - δ) / R - 1) • z := (sub_smul _ _ _).symm
          _ = (-(δ / R)) • z := by congr 1; field_simp [hR.ne']; ring
      rw [hsub, norm_smul, hz, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ_pos hR)]
      field_simp [hR.ne']
    have hδ_le_rt : δ ≤ √(R - r₀) * √δ := by
      have h1 : √δ ≤ √(R - r₀) := Real.sqrt_le_sqrt hδ_le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg δ)
      rwa [Real.mul_self_sqrt hδ_pos.le] at h2
    have hpt_diff : ∀ t ∈ Icc (-τ) τ,
        |h (γ t) (γ' t) (γ' t) - (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)| ≤
          ((1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
            (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ))) *
            δ ^ m * √δ := by
      intro t ht
      have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
      have henc := grazing_parabola_enclosure_1D hgeo.hτ hφ_d hφ'_d (by rw [hγ0_norm])
        hgeo.tan_zero (fun s hs => (hφ''_bd s hs).1) (fun s hs => (hφ''_bd s hs).2) t ht
      have hγ_ge_r : R - δ ≤ ‖γ t‖ := by
        have hsq : (R - δ) ^ 2 ≤ ‖γ t‖ ^ 2 := by
          linarith [henc.1, mul_nonneg hκ_pos.le (sq_nonneg t)]
        rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_sq (norm_nonneg (γ t))]
        exact Real.sqrt_le_sqrt hsq
      have hdep_nn : 0 ≤ R - ‖γ t‖ := by linarith [(hgeo.in_shell t ht).2]
      have hdep_le : R - ‖γ t‖ ≤ δ := by linarith
      have hdep_m : (R - ‖γ t‖) ^ m ≤ δ ^ m := pow_le_pow_left₀ hdep_nn hdep_le m
      have ht_le : |t| ≤ τ := abs_le.2 ht
      have hγ_dist : ‖γ t - z‖ ≤ (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * √δ := by
        have h1 : ‖γ t - z‖ ≤ δ + (1 / √c₀) * τ := by
          calc ‖γ t - z‖ = ‖(γ t - γ 0) + (γ 0 - z)‖ := by congr 1; abel
            _ ≤ ‖γ t - γ 0‖ + ‖γ 0 - z‖ := norm_add_le _ _
            _ ≤ (1 / √c₀) * |t| + δ := add_le_add (hdrift t ht).1 (le_of_eq hγ0_z)
            _ ≤ (1 / √c₀) * τ + δ := by
                have := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ 1 / √c₀); linarith
            _ = δ + (1 / √c₀) * τ := add_comm _ _
        have h2 := mul_le_mul_of_nonneg_left hτ_hi (by positivity : 0 ≤ 1 / √c₀)
        linarith
      have hvel_diff : ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ) * √δ := by
        calc ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * |t| := (hdrift t ht).2
          _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * τ := mul_le_mul_of_nonneg_left ht_le (by positivity)
          _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg * (√(2 * R / κ) * √δ) :=
              mul_le_mul_of_nonneg_left hτ_hi (by positivity)
          _ = (3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ) * √δ := by ring
      have hdec : h (γ t) (γ' t) (γ' t) - (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0) =
          (h (γ t) - (R - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t) +
          (R - ‖γ t‖) ^ m * h_m (γ' t - γ' 0) (γ' t + γ' 0) := by
        simp only [sub_apply, smul_apply, smul_eq_mul, map_sub, map_add]
        rw [hhm_symm (γ' t) (γ' 0)]; ring
      rw [hdec]
      have hT1 : |(h (γ t) - (R - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t)| ≤
          (1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * δ ^ m * √δ := by
        have h1 := ContinuousLinearMap.le_opNorm₂ (h (γ t) - (R - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t)
        rw [Real.norm_eq_abs] at h1
        have hv2 : ‖γ' t‖ * ‖γ' t‖ ≤ 1 / c₀ := by
          have := mul_le_mul (hvel t ht).2 (hvel t ht).2 (norm_nonneg _) (by positivity)
          rwa [div_mul_div_comm, one_mul, Real.mul_self_sqrt hc₀.le] at this
        have hrem := hasymp (γ t) (hgeo.in_shell t ht)
        have hbracket : (R - ‖γ t‖) ^ (m + 1) + (R - ‖γ t‖) ^ m * ‖γ t - z‖ ≤
            (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * δ ^ m * √δ := by
          have ha : (R - ‖γ t‖) ^ (m + 1) ≤ δ ^ m * (√(R - r₀) * √δ) := by
            rw [pow_succ]
            exact mul_le_mul hdep_m (hdep_le.trans hδ_le_rt) hdep_nn (by positivity)
          have hb : (R - ‖γ t‖) ^ m * ‖γ t - z‖ ≤
              δ ^ m * ((√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * √δ) :=
            mul_le_mul hdep_m hγ_dist (norm_nonneg _) (by positivity)
          linarith
        calc |(h (γ t) - (R - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t)|
            ≤ ‖h (γ t) - (R - ‖γ t‖) ^ m • h_m‖ * (‖γ' t‖ * ‖γ' t‖) := by linarith
          _ ≤ (C_rem * ((2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * δ ^ m * √δ)) * (1 / c₀) :=
              mul_le_mul (hrem.trans (mul_le_mul_of_nonneg_left hbracket hCrem_nn)) hv2
                (by positivity) (by positivity)
          _ = (1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * δ ^ m * √δ := by ring
      have hT2 : |(R - ‖γ t‖) ^ m * h_m (γ' t - γ' 0) (γ' t + γ' 0)| ≤
          (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)) * δ ^ m * √δ := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hdep_nn m)]
        have h1 := ContinuousLinearMap.le_opNorm₂ h_m (γ' t - γ' 0) (γ' t + γ' 0)
        rw [Real.norm_eq_abs] at h1
        have hsum : ‖γ' t + γ' 0‖ ≤ 2 / √c₀ := by
          calc ‖γ' t + γ' 0‖ ≤ ‖γ' t‖ + ‖γ' 0‖ := norm_add_le _ _
            _ ≤ 1 / √c₀ + 1 / √c₀ := add_le_add (hvel t ht).2 (hvel 0 h0_mem).2
            _ = 2 / √c₀ := by ring
        have h2 : |h_m (γ' t - γ' 0) (γ' t + γ' 0)| ≤
            (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)) * √δ := by
          calc |h_m (γ' t - γ' 0) (γ' t + γ' 0)|
              ≤ ‖h_m‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖ := h1
            _ ≤ ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ) * √δ) * (2 / √c₀) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hvel_diff (norm_nonneg h_m)) hsum
                  (norm_nonneg _) (by positivity)
            _ = (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)) * √δ := by ring
        have h3 := mul_le_mul hdep_m h2 (abs_nonneg _) (by positivity)
        linarith [show δ ^ m * ((2 / √c₀) * ‖h_m‖ *
            ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)) * √δ) =
          (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ)) * δ ^ m * √δ by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hγ_c : ContinuousOn γ (Icc (-τ) τ) := fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
    have hhγ_c : ContinuousOn (fun t => h (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
      ((hh_c.comp hγ_c (fun t ht => hgeo.in_shell t ht)).clm_apply hgeo.cont_γ').clm_apply
        hgeo.cont_γ'
    have hlead_c : ContinuousOn (fun t => (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) (Icc (-τ) τ) :=
      ((continuousOn_const.sub hγ_c.norm).pow m).mul continuousOn_const
    have herr_int : |∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)| ≤
        C_err * δ ^ m * δ := by
      have hneg_eq : -(∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) =
          ∫ t in (-τ)..τ, (h (γ t) (γ' t) (γ' t) - (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) := by
        rw [intervalIntegral.integral_sub
          (hhγ_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
          (hlead_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ])), hX0, zero_sub]
      rw [← abs_neg, hneg_eq]
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by linarith [hgeo.hτ])).trans ?_
      set M_pt : ℝ := ((1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
        (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ))) * δ ^ m * √δ
      have hdiff_abs_c : ContinuousOn
          (fun t => |h (γ t) (γ' t) (γ' t) - (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)|)
          (Icc (-τ) τ) := (hhγ_c.sub hlead_c).abs
      have hm := intervalIntegral.integral_mono_on (by linarith [hgeo.hτ])
        (hdiff_abs_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
        (intervalIntegrable_const (μ := volume) (c := M_pt)) hpt_diff
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2τ_le : τ - -τ ≤ 2 * √(2 * R / κ) * √δ := by linarith
      have hprod := mul_le_mul_of_nonneg_right h2τ_le (by positivity : 0 ≤ M_pt)
      have hrew : 2 * √(2 * R / κ) * √δ * M_pt = C_err * δ ^ m * δ := by
        dsimp only [C_err, M_pt]
        have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδ_pos.le
        calc 2 * √(2 * R / κ) * √δ * (((1 / c₀) * C_rem *
              (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
              (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ))) * δ ^ m * √δ)
            = 2 * √(2 * R / κ) * ((1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
              (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg * √(2 * R / κ))) * δ ^ m *
              (√δ * √δ) := by ring
          _ = _ := by rw [hsq]
      linarith
    have hcomb : c_sig * |h_m v v| * δ ^ m * √δ ≤ C_err * δ ^ m * δ := hsig_lb.trans herr_int
    have hcancel : c_sig * |h_m v v| ≤ C_err * √δ := by
      have hpos_f : 0 < δ ^ m * √δ := by positivity
      have hL : c_sig * |h_m v v| * δ ^ m * √δ = (c_sig * |h_m v v|) * (δ ^ m * √δ) := by ring
      have hR_eq : C_err * δ ^ m * δ = (C_err * √δ) * (δ ^ m * √δ) := by
        have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδ_pos.le
        calc C_err * δ ^ m * δ = C_err * δ ^ m * (√δ * √δ) := by rw [hsq]
          _ = (C_err * √δ) * (δ ^ m * √δ) := by ring
      rw [hL, hR_eq] at hcomb
      exact le_of_mul_le_mul_right hcomb hpos_f
    have hrt_le : √δ ≤ c_sig * |h_m v v| / (2 * (C_err + 1)) := by
      calc √δ ≤ √((c_sig * |h_m v v| / (2 * (C_err + 1))) ^ 2) :=
            Real.sqrt_le_sqrt (min_le_right _ _)
        _ = c_sig * |h_m v v| / (2 * (C_err + 1)) :=
            Real.sqrt_sq (div_nonneg (mul_nonneg hcsig_pos.le (abs_nonneg _)) (by linarith))
    have h2 : C_err * √δ ≤ (C_err + 1) * (c_sig * |h_m v v| / (2 * (C_err + 1))) := by
      have ha : C_err * √δ ≤ (C_err + 1) * √δ :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg δ)
      exact ha.trans (mul_le_mul_of_nonneg_left hrt_le (by linarith))
    have h3 : (C_err + 1) * (c_sig * |h_m v v| / (2 * (C_err + 1))) = c_sig * |h_m v v| / 2 := by
      have hne : C_err + 1 ≠ 0 := by linarith
      field_simp [hne]
    linarith [mul_pos hcsig_pos hpos]
  ext u w
  have h1 := ContinuousLinearMap.le_opNorm₂ h_m u w
  rw [Real.norm_eq_abs] at h1
  have h2 : |h_m u w| ≤ 0 := h1.trans (by
    calc ‖h_m‖ * ‖u‖ * ‖w‖ ≤ 0 * ‖u‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm0 (norm_nonneg u)) (norm_nonneg w)
      _ = 0 := by ring)
  simpa using abs_nonpos_iff.1 h2

/-- **Inductive All-Order Boundary Normal-Jet Determination (`∀ m : ℕ, J m = 0`):**
for ANY non-radial `C¹` SPD 3D metric `(g, Dg)` with `(3 / (2 c₀)) * M_Dg * R < 1`, if a continuous
tensor `h` on `outerShell3D r₀ R` admits a radial Taylor expansion at `z ∈ S²_R` of every order `N`
with symmetric radial-gauged jets `J : ℕ → ...` and vanishes on shallow grazing `g`-geodesics at
`z`, then **EVERY normal jet `J m` vanishes identically (`∀ m : ℕ, J m = 0`)**! -/
theorem nonradial_grazing_all_order_jets_vanish_3D {r₀ R c₀ C_g M_Dg : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {J : ℕ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hz : ‖z‖ = R)
    (hh_c : ContinuousOn h (outerShell3D r₀ R))
    (hJ_symm : ∀ m : ℕ, ∀ u w : EuclideanSpace ℝ (Fin 3), J m u w = J m w u)
    (hJ_rad : ∀ m : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3), J m z w = 0)
    (htaylor : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x ∈ outerShell3D r₀ R,
      ‖h x - ∑ k ∈ Finset.range N, (R - ‖x‖) ^ k • J k‖ ≤
        C_N * ((R - ‖x‖) ^ N + (R - ‖x‖) ^ (N - 1) * ‖x - z‖))
    (hgraz0 : ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
      ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ ∧
        γ 0 = ((R - δ) / R) • z ∧
        γ' 0 = (1 / √(g (γ 0) v v)) • v ∧
        ∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t) = 0) :
    ∀ m : ℕ, J m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨C_rem, hCrem_nn, hrem⟩ := htaylor (m + 1)
    refine nonradial_grazing_order_m_jet_vanish_3D m hr₀ hr₀R hc₀ hCg hMDg_nn hCrem_nn hconv
      hg_symm hg_c hg_d hg_lo hg_hi hDg_bd hz hh_c (hJ_symm m) (hJ_rad m) (fun x hx => ?_) hgraz0
    have hsum_eq : ∑ k ∈ Finset.range (m + 1), (R - ‖x‖) ^ k • J k = (R - ‖x‖) ^ m • J m := by
      rw [Finset.sum_range_succ]
      have hprev : ∑ k ∈ Finset.range m, (R - ‖x‖) ^ k • J k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [ih k (Finset.mem_range.1 hk)]
          ext u w; simp
      rw [hprev]
      ext u w; simp only [add_apply, zero_apply]; exact zero_add _
    have h1 := hrem x hx
    rw [hsum_eq, Nat.add_sub_cancel] at h1
    exact h1

/-- **Radially Real-Analytic Outer-Shell 2-Tensor Uniqueness on General Non-Radial 3D Metrics:**
for ANY non-radial `C¹` SPD 3D metric `(g, Dg)` on `outerShell3D r₀ R` with
`(3 / (2 c₀)) * M_Dg * R < 1`, if a continuous symmetric 2-tensor `h` on `outerShell3D r₀ R` has a
convergent radial power series `h x = ∑' m, (R - ‖x‖)^m • J (R/‖x‖ • x) m` at every boundary ray
(with ZERO finite angular bandlimit on `h`, ZERO radial symmetry on `g`, and ZERO assumption on
any trapping core `‖x‖ < r₀`), and vanishes on shallow grazing `g`-geodesics near `S²_R`, then
`h x = 0` IDENTICALLY on ALL of `outerShell3D r₀ R`! -/
theorem nonradial_outer_shell_radial_analytic_rigidity_3D {r₀ R c₀ C_g M_Dg : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {J : EuclideanSpace ℝ (Fin 3) → ℕ →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hh_c : ContinuousOn h (outerShell3D r₀ R))
    (hJ_symm : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ m : ℕ, ∀ u w : EuclideanSpace ℝ (Fin 3), J z m u w = J z m w u)
    (hJ_rad : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ m : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3), J z m z w = 0)
    (htaylor : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x ∈ outerShell3D r₀ R,
        ‖h x - ∑ k ∈ Finset.range N, (R - ‖x‖) ^ k • J z k‖ ≤
          C_N * ((R - ‖x‖) ^ N + (R - ‖x‖) ^ (N - 1) * ‖x - z‖))
    (hseries : ∀ x ∈ outerShell3D r₀ R,
      h x = ∑' m : ℕ, (R - ‖x‖) ^ m • J ((R / ‖x‖) • x) m)
    (hgraz0 : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
        ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ ∧
          γ 0 = ((R - δ) / R) • z ∧
          γ' 0 = (1 / √(g (γ 0) v v)) • v ∧
          ∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t) = 0) :
    ∀ x ∈ outerShell3D r₀ R, h x = 0 := by
  have hR : 0 < R := hr₀.trans hr₀R
  intro x hx
  have hx_pos : 0 < ‖x‖ := hr₀.trans_le hx.1
  set z : EuclideanSpace ℝ (Fin 3) := (R / ‖x‖) • x
  have hz_norm : ‖z‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hx_pos.le)]
    field_simp [hx_pos.ne']
  have hz_mem : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz_norm
  have hJ0 : ∀ m : ℕ, J z m = 0 :=
    nonradial_grazing_all_order_jets_vanish_3D hr₀ hr₀R hc₀ hCg hMDg_nn hconv hg_symm hg_c hg_d
      hg_lo hg_hi hDg_bd hz_norm hh_c (hJ_symm z hz_mem) (hJ_rad z hz_mem) (htaylor z hz_mem)
      (hgraz0 z hz_mem)
  rw [hseries x hx]
  have hzero : (fun m : ℕ => (R - ‖x‖) ^ m • J z m) = fun _ => 0 :=
    funext fun m => by rw [hJ0 m]; ext u w; simp
  rw [hzero, tsum_zero]

/-! ## Section 4: Concrete Non-Radial, Non-Conformal, Curved 3D Witness Instantiation -/

/-- **Concrete Non-Radial Anisotropic Curved 3D Grazing-Jet Rigidity Witness:**
instantiating `NC-5` on `NC-4`'s genuinely non-radial, off-diagonal anisotropic curved 3D metric
`g_ε = nonRadialAnisoCurvedMetric3D ε` (`|ε| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1` certifies:
1. Quantitative `1/2`-Hölder boundary stability on `S²_1` with explicit `C_bdry > 0`;
2. Inductive all-order normal-jet vanishing `∀ m : ℕ, J m = 0` at every `z ∈ S²_1`;
3. Complete radial-analytic outer-shell 2-tensor uniqueness `h ≡ 0` on ALL of `outerShell3D (1/2) 1`
   ("radial-analytic" is the hypothesis `hseries : h x = ∑' m, …`; since `tsum` is `0` where the
   series diverges, it also admits `h` that vanish there, so the theorem is slightly stronger than
   its name)
   with ZERO radial symmetry, ZERO finite bandlimit, and ZERO assumption on `‖x‖ < 1 / 2`! -/
theorem nonRadialAnisoCurvedMetric3D_grazing_rigidity_witness_3D {ε : ℝ} (hε : |ε| ≤ 1 / 10) :
    let g := nonRadialAnisoCurvedMetric3D ε
    let Dg := nonRadialAnisoCurvedMetric3DDeriv ε
    (∃ C_bdry : ℝ, 0 < C_bdry ∧
      ∀ (z : EuclideanSpace ℝ (Fin 3))
        (h : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (M_h M_Dh B : ℝ),
        ‖z‖ = 1 → 0 ≤ M_h → 0 ≤ M_Dh → 0 ≤ B →
        ContinuousOn h (outerShell3D (1 / 2) 1) →
        (∀ x ∈ outerShell3D (1 / 2) 1, ∀ u w : EuclideanSpace ℝ (Fin 3), h x u w = h x w u) →
        (∀ x ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3), h x x w = 0) →
        (∀ x ∈ outerShell3D (1 / 2) 1, ‖h x‖ ≤ M_h) →
        (∀ x₁ ∈ outerShell3D (1 / 2) 1, ∀ x₂ ∈ outerShell3D (1 / 2) 1,
          ‖h x₁ - h x₂‖ ≤ M_Dh * ‖x₁ - x₂‖) →
        (∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
          ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ 1 - 1 / 2 →
          ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
            IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' (1 / 2) 1 τ ∧
            γ 0 = ((1 - δ) / 1) • z ∧
            γ' 0 = (1 / √(g (γ 0) v v)) • v ∧
            |∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)| ≤ B) →
        ‖h z‖ ≤ C_bdry * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B)) ∧
    (∀ (h : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
       (J : EuclideanSpace ℝ (Fin 3) → ℕ →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      ContinuousOn h (outerShell3D (1 / 2) 1) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ m : ℕ, ∀ u w : EuclideanSpace ℝ (Fin 3), J z m u w = J z m w u) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ m : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3), J z m z w = 0) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x ∈ outerShell3D (1 / 2) 1,
          ‖h x - ∑ k ∈ Finset.range N, (1 - ‖x‖) ^ k • J z k‖ ≤
            C_N * ((1 - ‖x‖) ^ N + (1 - ‖x‖) ^ (N - 1) * ‖x - z‖)) →
      (∀ x ∈ outerShell3D (1 / 2) 1,
        h x = ∑' m : ℕ, (1 - ‖x‖) ^ m • J ((1 / ‖x‖) • x) m) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
          ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ 1 - 1 / 2 →
          ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
            IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' (1 / 2) 1 τ ∧
            γ 0 = ((1 - δ) / 1) • z ∧
            γ' 0 = (1 / √(g (γ 0) v v)) • v ∧
            ∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t) = 0) →
      ∀ x ∈ outerShell3D (1 / 2) 1, h x = 0) := by
  dsimp only
  obtain ⟨hsymm, hcont, hderiv, hlo, hhi, hDg, hconv, -, -⟩ :=
    quadIndex_nonradial_aniso_convex_foliation_witness_3D hε
  refine ⟨nonradial_grazing_bdry_holder_stability_3D (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hconv hsymm hcont hderiv hlo hhi hDg, ?_⟩
  intro h J hh_c hJ_symm hJ_rad htaylor hseries hgraz0
  exact nonradial_outer_shell_radial_analytic_rigidity_3D (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hconv hsymm hcont hderiv hlo hhi hDg hh_c hJ_symm hJ_rad htaylor
    hseries hgraz0

end

end MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
