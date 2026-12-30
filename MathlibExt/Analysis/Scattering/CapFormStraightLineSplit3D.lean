/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordCapFormKernel3D

/-!
# The curved cap form as a straight-line kernel plus a diagonal remainder (`BR-11a-7`, piece S1)

`ChordCapFormKernel3D` (`#1576`) writes `#1541`'s cap form on a small ball as a two-sheet spatial
kernel integral, `∫ e^{2D/h} F(z) Σ_± ∫_{exp_z(B_{3ρ'})} K^±(z, y) F(y) dy dz`, where
`K^± = curvedKernel g φ (launchWeight g W^±_h) ψ`. `#1546` splits a curved kernel as
`W(z, u, 0) |y - z|⁻² + c_diag(z, y) |y - z|⁻²`, `u = (y - z) / |y - z|`, with `c_diag` vanishing
to first order on the diagonal and `C¹` off it. This file composes the two:

* `sheetW`: the sheet weights as functions on `E3 × E3 × ℝ` that are smooth near the sphere,
  `√(g z ŵ ŵ) W_d(z, ±ŵ)` with `ŵ = w / ‖w‖`; `curvedKernel_fwd_eq`, `curvedKernel_bwd_eq`: they
  give the same kernels as `#1576`'s `fwdWeight`, `bwdWeight` (which use the non-smooth `dirOf`);
* `contDiffAt_sheetW`: they are `C²` near `(z₀, ω, 0)`, as `#1546` needs;
* `exists_capForm_eq_straight_add_diag` (headline): with one inverse `ψ` of `exp` for both sheets,
  `capForm = ∫ e^{2D/h} F(z) Σ_± ∫ (b^±(z, u) + c^±_diag(z, y)) |y - z|⁻² F(y) dy dz`, where
  `b^±(z, u) = √(g z u u) W_d(z, ±u)` is the straight-line amplitude with the speed frozen at `z`,
  and `c^±_diag` satisfy `#1546`'s bounds `|c_diag| ≤ C₀ |y - z|`, `‖D c_diag‖ ≤ C₁`, which is the
  shape of `#1550`'s `OffDiagAmplitude` (not imported here).

## Scope

This is the cheapest piece of `BR-11a-7` (open check in this pull request's description). It
is for one fixed weight `W_d`: the constants `C₀, C₁` are existential and depend on the `C²` norm
of `W_d`. For the UV weight `W_h(z, ω) = χ(⟪z + d x₀, ω⟫ / √h)` that norm grows like `h⁻¹`, so
nothing here is uniform in `h`. Not here (released): explicit `h`-dependence of `C₀, C₁`; the
comparison of the straight-line term with `launchOp` on an `M √h` box off the Euclidean case; the
remainder in `#1575`'s form. Catch for the spec: in the conjugated variable `u = e^{D/h} F` the
amplitude carries `e^{(D(z) - D(y))/h}`, whose `z`-derivative is `∇D(z)/h`, so `#1550`'s isotropic
constant is `O(M²)` on an `M √h` box, not `O(M √h)`; an `h`-uniform bound needs scaled coordinates.
Second catch (`BR-11d-2` open check): this split is not the one to rescale. In the coordinates
`(√h Y, h X)` a geodesic bends by its curvature at order one (`κ (√h τ)² / 2 = h κ τ² / 2`), so the
curved and straight kernels differ by an `O(1)` change of bend, which `c_diag` carries at relative
size `O(M)`. The frozen operator to compare with is `launchOp` at the curved bend; `c_diag ≡ 0` in
the flat case.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120, doi:10.1007/s00222-015-0631-7.
* P. Stefanov, G. Uhlmann, *Stability estimates for the X-ray transform of tensor fields and
  boundary rigidity*, Duke Math. J. 123 (2004), no. 3, 445-467,
  doi:10.1215/S0012-7094-04-12332-2.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology Pointwise
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- The sheet weight with the speed frozen at the base point: `√(g z ŵ ŵ) W_d(z, σ ŵ)`,
`ŵ = w / ‖w‖`, with `σ = 1` for the forward sheet and `σ = -1` for the backward one. -/
noncomputable def sheetW (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Wd : E3 → E3 → ℝ) (σ : ℝ)
    (x : E3 × E3 × ℝ) : ℝ :=
  √(g x.1 (‖x.2.1‖⁻¹ • x.2.1) (‖x.2.1‖⁻¹ • x.2.1)) * Wd x.1 (σ • (‖x.2.1‖⁻¹ • x.2.1))

lemma dirOf_of_norm {u : E3} (hu : ‖u‖ = 1) : (dirOf u : E3) = u := by
  have : u ∈ sphere (0 : E3) 1 := by simpa using hu
  unfold dirOf; split_ifs; rfl

lemma curvedKernel_fwd_eq {Wh : E3 → sphere (0 : E3) 1 → ℝ} {Wd : E3 → E3 → ℝ}
    (hW : ∀ z (ω : sphere (0 : E3) 1), Wh z ω = Wd z ω) (ψ : E3 × E3 → E3) (p : E3 × E3) :
    curvedKernel g φ (launchWeight g (fwdWeight Wh)) ψ p =
      curvedKernel g φ (sheetW g Wd 1) ψ p := by
  by_cases h0 : ψ p = 0
  · simp [curvedKernel, h0]
  have hu : ‖‖ψ p‖⁻¹ • ψ p‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  simp only [curvedKernel, launchWeight, sheetW, fwdWeight, hu, inv_one, one_smul, hW,
    dirOf_of_norm hu]

lemma curvedKernel_bwd_eq {Wh : E3 → sphere (0 : E3) 1 → ℝ} {Wd : E3 → E3 → ℝ}
    (hW : ∀ z (ω : sphere (0 : E3) 1), Wh z ω = Wd z ω) (ψ : E3 × E3 → E3) (p : E3 × E3) :
    curvedKernel g φ (launchWeight g (bwdWeight Wh)) ψ p =
      curvedKernel g φ (sheetW g Wd (-1)) ψ p := by
  by_cases h0 : ψ p = 0
  · simp [curvedKernel, h0]
  have hu : ‖‖ψ p‖⁻¹ • ψ p‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hu' : ‖-(‖ψ p‖⁻¹ • ψ p)‖ = 1 := by rw [norm_neg, hu]
  simp only [curvedKernel, launchWeight, sheetW, bwdWeight, hu, inv_one, one_smul, hW,
    dirOf_of_norm hu', neg_one_smul]

lemma contDiffAt_normalize {ω : E3} (hω : ω ≠ 0) :
    ContDiffAt ℝ 2 (fun w : E3 => ‖w‖⁻¹ • w) ω :=
  ((contDiffAt_norm ℝ hω).inv (norm_ne_zero_iff.2 hω)).smul contDiffAt_id

/-- The sheet weights are `C²` near `(z₀, ω, 0)` when `g` and `W_d` are. -/
lemma contDiffAt_sheetW {Wd : E3 → E3 → ℝ} {z₀ ω : E3} {σ : ℝ} (hω : ‖ω‖ = 1)
    (hg : ContDiffAt ℝ 2 g z₀) (hc : IsCoercive (g z₀))
    (hWd : ContDiffAt ℝ 2 (fun x : E3 × E3 => Wd x.1 x.2) (z₀, σ • ω)) :
    ContDiffAt ℝ 2 (sheetW g Wd σ) (z₀, ω, 0) := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hn : ContDiffAt ℝ 2 (fun x : E3 × E3 × ℝ => ‖x.2.1‖⁻¹ • x.2.1) (z₀, ω, 0) := by
    have h1 : ContDiffAt ℝ 2 (fun x : E3 × E3 × ℝ => x.2.1) (z₀, ω, 0) := by fun_prop
    exact ContDiffAt.comp (g := fun w : E3 => ‖w‖⁻¹ • w) (f := fun x : E3 × E3 × ℝ => x.2.1)
      (z₀, ω, (0 : ℝ)) (contDiffAt_normalize hω0) h1
  have hnω : ‖ω‖⁻¹ • ω = ω := by rw [hω, inv_one, one_smul]
  have hgx : ContDiffAt ℝ 2 (fun x : E3 × E3 × ℝ => g x.1) (z₀, ω, 0) :=
    hg.comp _ contDiffAt_fst
  have hq : ContDiffAt ℝ 2 (fun x : E3 × E3 × ℝ =>
      g x.1 (‖x.2.1‖⁻¹ • x.2.1) (‖x.2.1‖⁻¹ • x.2.1)) (z₀, ω, 0) :=
    (hgx.clm_apply hn).clm_apply hn
  have hpos : g z₀ ω ω ≠ 0 := by
    obtain ⟨c, hc0, hcb⟩ := hc
    have := hcb ω
    rw [hω] at this
    exact (lt_of_lt_of_le (by simpa using hc0) this).ne'
  have hsq : ContDiffAt ℝ 2 (fun x : E3 × E3 × ℝ =>
      √(g x.1 (‖x.2.1‖⁻¹ • x.2.1) (‖x.2.1‖⁻¹ • x.2.1))) (z₀, ω, 0) :=
    hq.sqrt (by simpa [hnω] using hpos)
  have hw : ContDiffAt ℝ 2 (fun x : E3 × E3 × ℝ => Wd x.1 (σ • (‖x.2.1‖⁻¹ • x.2.1)))
      (z₀, ω, 0) := by
    have h2 : ContDiffAt ℝ 2 (fun x : E3 × E3 × ℝ => (x.1, σ • (‖x.2.1‖⁻¹ • x.2.1)))
        (z₀, ω, 0) := contDiffAt_fst.prodMk (hn.const_smul σ)
    have h3 : ContDiffAt ℝ 2 (fun x : E3 × E3 => Wd x.1 x.2)
        ((fun x : E3 × E3 × ℝ => (x.1, σ • (‖x.2.1‖⁻¹ • x.2.1))) (z₀, ω, 0)) := by
      simpa [hnω] using hWd
    exact ContDiffAt.comp (g := fun x : E3 × E3 => Wd x.1 x.2)
      (f := fun x : E3 × E3 × ℝ => (x.1, σ • (‖x.2.1‖⁻¹ • x.2.1))) (z₀, ω, (0 : ℝ)) h3 h2
  exact hsq.mul hw

lemma norm_sigma_smul {σ : ℝ} (hσ : σ ∈ ({1, -1} : Set ℝ)) {ω : E3} (hω : ‖ω‖ = 1) :
    ‖σ • ω‖ = 1 := by
  rcases hσ with rfl | rfl <;> simp [hω]

/-- **The curved cap form is the straight-line kernel form plus a diagonal remainder**
(`BR-11a-7`, piece S1). For the geodesic family of a `C³` coercive metric and a launch weight
`W_d(z, ω)` that is `C²` near `(z₀, ω)`, there are `ψ`, constants `C₀, C₁` and `ρ > 0` such that
both sheet remainders `c^±_diag = cDiag g φ (sheetW g W_d (±1)) ψ` satisfy #1546's bounds
`|c_diag(z, y)| ≤ C₀ |y - z|`, `c_diag` is `C¹` with `‖D c_diag‖ ≤ C₁`, at `y = exp_z(w)`,
`z ∈ B(z₀, ρ)`, `w ∈ B_ρ`, `y ≠ z`; and, under the hypotheses of `exists_capForm_eq_kernel` with
`W_h(z, ω) = W_d(z, ω)`, `#1541`'s cap form is
`∫_{B(z₀,ρ')} e^{2D/h} F(z) Σ_± ∫_{exp_z(B_{3ρ'})} (b^±(z, u) + c^±_diag(z, y)) |y - z|⁻² F(y)`,
`u = (y - z)/|y - z|`, with the straight-line amplitude `b^±(z, u) = √(g z u u) W_d(z, ±u)`.
The constants depend on `W_d` (through its `C²` norm), hence on `h` when `W_d = W_h`. -/
theorem exists_capForm_eq_straight_add_diag (hF : IsGeodesicFamily g W C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) {Wd : E3 → E3 → ℝ}
    (hWd : ∀ ω : E3, ‖ω‖ = 1 → ContDiffAt ℝ 2 (fun x : E3 × E3 => Wd x.1 x.2) (z₀, ω)) :
    ∃ ψ : E3 × E3 → E3, ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∃ ρ > 0,
      (∀ σ ∈ ({1, -1} : Set ℝ), ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball (0 : E3) ρ,
        z ≠ expMap g φ (z, w) →
        |cDiag g φ (sheetW g Wd σ) ψ (z, expMap g φ (z, w))| ≤
            C₀ * ‖expMap g φ (z, w) - z‖ ∧
          ContDiffAt ℝ 1 (cDiag g φ (sheetW g Wd σ) ψ) (z, expMap g φ (z, w)) ∧
          ‖fderiv ℝ (cDiag g φ (sheetW g Wd σ) ψ) (z, expMap g φ (z, w))‖ ≤ C₁) ∧
      ∀ ρ' ∈ Ioc 0 (ρ / 3),
      ∀ {r₀ R c₀ C' M K : ℝ}, 0 < R → 0 < c₀ → 0 < C' → 0 ≤ M → 0 ≤ K →
      3 / (2 * c₀) * M * R < 1 → CollarMetricBounds g (metricDeriv g) r₀ R c₀ C' M →
      DerivLipschitz (metricDeriv g) R K → outerShell3D r₀ R ⊆ W →
      ∀ (x₀ : E3) (d r η h : ℝ) (Wc : ℝ → E3 → sphere (0 : E3) 1 → ℝ) (B : ℝ),
      (∀ z (ω : sphere (0 : E3) 1), Wc h z ω = Wd z ω) →
      (∀ z, Measurable (Wc h z)) → (∀ z ω, |Wc h z ω| ≤ B) →
      ∀ (F : E3 → ℝ) (m : ℝ), Measurable F → (∀ y, |F y| ≤ m) →
      (∀ y ∉ ball z₀ ρ', F y = 0) →
      (∀ z ∈ ball z₀ ρ', F z ≠ 0 → NoReturnChords g r₀ R (Wc h) F z (3 * ρ')) →
        capForm g (metricDeriv g) r₀ R x₀ d r η Wc h F =
          ∫ z in ball z₀ ρ', Real.exp (2 * capDepth x₀ d r η z / h) * F z *
            ((∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) (3 * ρ'),
              (sheetW g Wd 1 (z, ‖y - z‖⁻¹ • (y - z), 0) + cDiag g φ (sheetW g Wd 1) ψ (z, y)) *
                (‖y - z‖ ^ 2)⁻¹ * F y) +
            ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) (3 * ρ'),
              (sheetW g Wd (-1) (z, ‖y - z‖⁻¹ • (y - z), 0) +
                cDiag g φ (sheetW g Wd (-1)) ψ (z, y)) * (‖y - z‖ ^ 2)⁻¹ * F y) := by
  obtain ⟨V₁, hV₁, ψ, Cq, -, hψ, hψV, U₁, hU₁, hinv⟩ := hF.exists_expInv hz
  have hψ0 : ∀ z : E3, (z, z) ∈ V₁ → ψ (z, z) = 0 := fun z hzV => by
    simpa using (hψV _ hzV).2.2.1
  have hz0 : ψ (z₀, z₀) = 0 := hψ0 _ (mem_of_mem_nhds hV₁)
  have hψc : ContDiffAt ℝ 2 ψ (z₀, z₀) := hψ.contDiffAt hV₁
  have hj : ContDiffAt ℝ 1 (fun p : E3 × E3 => expJac g φ (p.1, ψ p)) (z₀, z₀) := by
    refine ContDiffAt.comp (g := expJac g φ) (z₀, z₀) ?_
      (contDiffAt_fst.prodMk (hψc.of_le (by norm_num)))
    simpa only [hz0] using contDiffAt_expJac hF hz
  have hdiag : Tendsto (fun z : E3 => (z, z)) (𝓝 z₀) (𝓝 (z₀, z₀)) :=
    (continuous_id.prodMk continuous_id).tendsto' _ _ rfl
  have hj1 : ∀ᶠ z in 𝓝 z₀, expJac g φ (z, ψ (z, z)) = 1 := by
    filter_upwards [hdiag hV₁] with z hzV
    have h0 := hψ0 z hzV
    have hP := (hψV _ hzV).1
    simp only [h0] at hP ⊢
    exact expJac_zero hF hP
  have hzW : z₀ ∈ W := by
    have h := hF.C_subset (hF.mem_C hz hF.zero_mem)
    rw [hF.init _ hz] at h
    exact h.1
  have hg : ContDiffAt ℝ 2 g z₀ :=
    (hF.contDiffOn_g.contDiffAt (hF.isOpen_W.mem_nhds hzW)).of_le (by norm_num)
  have hW : ∀ σ ∈ ({1, -1} : Set ℝ), ∀ ω : E3, ‖ω‖ = 1 →
      ContDiffAt ℝ 2 (sheetW g Wd σ) (z₀, ω, 0) :=
    fun σ hσ ω hω => contDiffAt_sheetW hω hg (hF.coercive _ hzW) (hWd _ (norm_sigma_smul hσ hω))
  have hψq : ∀ᶠ p in 𝓝 (z₀, z₀), ‖ψ p - (p.2 - p.1)‖ ≤ Cq * ‖p.2 - p.1‖ ^ 2 :=
    eventually_of_mem hV₁ fun p hp => (hψV p hp).2.2.1
  obtain ⟨A₀, A₁, hA₀, hA₁, hevA⟩ := exists_diagPart_bounds hψc hψq hj hj1 (hW 1 (by simp))
  obtain ⟨B₀, B₁, hB₀, hB₁, hevB⟩ := exists_diagPart_bounds hψc hψq hj hj1 (hW (-1) (by simp))
  have hc : Tendsto (expPair g φ) (𝓝 (z₀, 0)) (𝓝 (z₀, z₀)) := by
    simpa only [hF.expPair_zero hz] using (hF.contDiffAt_expPair hz).continuousAt.tendsto
  have hpos : ∀ᶠ p in 𝓝 (z₀, (0 : E3)), 0 < expJac g φ p := by
    have h := (contDiffAt_expJac hF hz).continuousAt
    exact h.eventually (lt_mem_nhds (by rw [expJac_zero hF hz]; exact one_pos))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hU₁ ((hpos.and (hF.isOpen_P.mem_nhds hz)).and
      ((hc.eventually hevA).and (hc.eventually hevB))))
  refine ⟨ψ, max A₀ B₀, max A₁ B₁, le_max_of_le_left hA₀, le_max_of_le_left hA₁, ρ, hρ,
    fun σ hσ z hz' w hw hne => ?_, fun ρ' hρ' r₀ R c₀ C' M K hR hc₀ hC hM hK0 hconv hgb hK hshell
    x₀ d r η h Wc B hWc hWm hWb F m hFm hFb hFs hNR => ?_⟩
  · have hm : (z, w) ∈ ball (z₀, (0 : E3)) ρ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨mem_ball.1 hz', by simpa using mem_ball_zero_iff.1 hw⟩
    obtain ⟨-, -, hA, hB⟩ := hball hm
    rcases hσ with rfl | rfl
    · obtain ⟨-, -, h1, h2, h3⟩ := hA hne
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), h2,
        h3.trans (le_max_left _ _)⟩
    · obtain ⟨-, -, h1, h2, h3⟩ := hB hne
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), h2,
        h3.trans (le_max_right _ _)⟩
  -- the cap form identity, as in `exists_capForm_eq_kernel` but with this `ψ`
  have hne : ∀ z : E3, ∀ᵐ y ∂(volume : Measure E3), y ≠ z := fun z => by
    simpa using (measure_eq_zero_iff_ae_notMem.1 (measure_singleton z) :
      ∀ᵐ y ∂(volume : Measure E3), y ∉ ({z} : Set E3))
  have hsheet : ∀ (z : E3) (s : Set E3) (σ : ℝ) (K : E3 × E3 → ℝ),
      (∀ y, y ≠ z → K (z, y) = curvedKernel g φ (sheetW g Wd σ) ψ (z, y)) →
      ∫ y in s, K (z, y) * F y = ∫ y in s, (sheetW g Wd σ (z, ‖y - z‖⁻¹ • (y - z), 0) +
        cDiag g φ (sheetW g Wd σ) ψ (z, y)) * (‖y - z‖ ^ 2)⁻¹ * F y := fun z s σ K hK => by
    refine integral_congr_ae (ae_restrict_of_ae ((hne z).mono fun y hy => ?_))
    simp only
    rw [hK y hy, curvedKernel_eq _ ψ (p := (z, y)) (Ne.symm hy), ← add_mul]
  rw [capForm, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz' : z ∈ ball z₀ ρ'
  · rw [indicator_of_mem hz']
    by_cases hF0 : F z = 0
    · simp [hF0]
    simp only
    congr 1
    rw [inner_capForm_eq_kernel hF (by linarith [hρ'.1]) (fun w hw => ?_) hR hc₀ hC hM hK0
      hconv hgb hK hshell (hWm z) hWb hFm hFb (hNR z hz' hF0)]
    · rw [hsheet z _ 1 _ (fun y _ => curvedKernel_fwd_eq hWc ψ (z, y)),
        hsheet z _ (-1) _ (fun y _ => curvedKernel_bwd_eq hWc ψ (z, y))]
    have hm : (z, w) ∈ ball (z₀, (0 : E3)) ρ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_ball.1 hz').trans_le (by linarith [hρ'.2, hρ'.1]),
        by simpa using (mem_ball_zero_iff.1 hw).trans_le (by linarith [hρ'.2])⟩
    exact ⟨(hball hm).2.1.2, (hball hm).2.1.1, (hinv _ (hball hm).1).2⟩
  · rw [indicator_of_notMem hz']
    simp [hFs z hz']

end MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D
