/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D
public import MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D

/-!
# #1586's straight-line split with constants uniform over a compact set (BR-11a-8, piece U6)

PARTIAL.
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

open MathlibExt.Analysis.Scattering.CapFormStraightLineSplit3D
open MathlibExt.Analysis.Scattering.UniformCurvedCapConstants3D

namespace MathlibExt.Analysis.Scattering.UniformCapFormSplit3D

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- `#1586`'s cap-form identity on the ball `B(x, ρ')` with a given inverse `ψ` of `exp`: for
every `F` supported in `B(x, ρ')` with no-return chords, `capForm` is the straight-line kernel
plus the diagonal remainder, on both sheets. -/
def CapFormSplitOn (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (W : Set E3) (φ : E3 × E3 → ℝ → E3 × E3)
    (Wd : E3 → E3 → ℝ) (ψ : E3 × E3 → E3) (x : E3) (ρ' : ℝ) : Prop :=
  ∀ {r₀ R c₀ C' M K : ℝ}, 0 < R → 0 < c₀ → 0 < C' → 0 ≤ M → 0 ≤ K →
      3 / (2 * c₀) * M * R < 1 → CollarMetricBounds g (metricDeriv g) r₀ R c₀ C' M →
      DerivLipschitz (metricDeriv g) R K → outerShell3D r₀ R ⊆ W →
      ∀ (x₀ : E3) (d r η h : ℝ) (Wc : ℝ → E3 → sphere (0 : E3) 1 → ℝ) (B : ℝ),
      (∀ z (ω : sphere (0 : E3) 1), Wc h z ω = Wd z ω) →
      (∀ z, Measurable (Wc h z)) → (∀ z ω, |Wc h z ω| ≤ B) →
      ∀ (F : E3 → ℝ) (m : ℝ), Measurable F → (∀ y, |F y| ≤ m) →
      (∀ y ∉ ball x ρ', F y = 0) →
      (∀ z ∈ ball x ρ', F z ≠ 0 → NoReturnChords g r₀ R (Wc h) F z (2 * ρ')) →
        capForm g (metricDeriv g) r₀ R x₀ d r η Wc h F =
          ∫ z in ball x ρ', Real.exp (2 * capDepth x₀ d r η z / h) * F z *
            ((∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) (2 * ρ'),
              (sheetW g Wd 1 (z, ‖y - z‖⁻¹ • (y - z), 0) + cDiag g φ (sheetW g Wd 1) ψ (z, y)) *
                (‖y - z‖ ^ 2)⁻¹ * F y) +
            ∫ y in (fun w => expMap g φ (z, w)) '' ball (0 : E3) (2 * ρ'),
              (sheetW g Wd (-1) (z, ‖y - z‖⁻¹ • (y - z), 0) +
                cDiag g φ (sheetW g Wd (-1)) ψ (z, y)) * (‖y - z‖ ^ 2)⁻¹ * F y)

/-- `#1586`'s diagonal-remainder bounds on `B(x, r) × B_r` with constant `Cd` for both sheets. -/
def DiagBoundsOn (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3) (Wd : E3 → E3 → ℝ)
    (ψ : E3 × E3 → E3) (x : E3) (r Cd : ℝ) : Prop :=
  ∀ σ ∈ ({1, -1} : Set ℝ), ∀ z ∈ ball x r, ∀ w ∈ ball (0 : E3) r,
    z ≠ expMap g φ (z, w) →
    |cDiag g φ (sheetW g Wd σ) ψ (z, expMap g φ (z, w))| ≤ Cd * ‖expMap g φ (z, w) - z‖ ∧
      ContDiffAt ℝ 1 (cDiag g φ (sheetW g Wd σ) ψ) (z, expMap g φ (z, w)) ∧
      ‖fderiv ℝ (cDiag g φ (sheetW g Wd σ) ψ) (z, expMap g φ (z, w))‖ ≤ Cd

/-- **`#1586`'s split at a moving centre.** As `exists_capForm_eq_straight_add_diag`, but the
identity holds on `B(x, ρ')` for every centre `x ∈ B(z₀, ρ/2)` and `ρ' ≤ ρ/4`, with the same `ψ`,
`C₀`, `C₁`, `ρ`. -/
theorem exists_capForm_split_moving (hF : IsGeodesicFamily g W C S δ T φ P) {z₀ : E3}
    (hz : (z₀, (0 : E3)) ∈ P) {Wd : E3 → E3 → ℝ}
    (hWd : ∀ ω : E3, ‖ω‖ = 1 → ContDiffAt ℝ 2 (fun x : E3 × E3 => Wd x.1 x.2) (z₀, ω)) :
    ∃ ψ : E3 × E3 → E3, ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∃ ρ > 0,
      (∀ σ ∈ ({1, -1} : Set ℝ), ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball (0 : E3) ρ,
        z ≠ expMap g φ (z, w) →
        |cDiag g φ (sheetW g Wd σ) ψ (z, expMap g φ (z, w))| ≤
            C₀ * ‖expMap g φ (z, w) - z‖ ∧
          ContDiffAt ℝ 1 (cDiag g φ (sheetW g Wd σ) ψ) (z, expMap g φ (z, w)) ∧
          ‖fderiv ℝ (cDiag g φ (sheetW g Wd σ) ψ) (z, expMap g φ (z, w))‖ ≤ C₁) ∧
      ∀ x ∈ ball z₀ (ρ / 2), ∀ ρ' ∈ Ioc 0 (ρ / 4), CapFormSplitOn g W φ Wd ψ x ρ' := by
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
    fun σ hσ z hz' w hw hne => ?_, fun x hx ρ' hρ' r₀ R c₀ C' M K hR hc₀ hC hM hK0 hconv hgb hK hshell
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
  by_cases hz' : z ∈ ball x ρ'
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
      have hzx : dist z x < ρ' := mem_ball.1 hz'
      have hxz : dist x z₀ < ρ / 2 := mem_ball.1 hx
      refine ⟨(dist_triangle z x z₀).trans_lt (by linarith [hρ'.2]), ?_⟩
      simpa using (mem_ball_zero_iff.1 hw).trans_le (by linarith [hρ'.2])
    exact ⟨(hball hm).2.1.2, (hball hm).2.1.1, (hinv _ (hball hm).1).2⟩
  · rw [indicator_of_notMem hz']
    simp [hFs z hz']


theorem DiagBoundsOn.mono {Wd : E3 → E3 → ℝ} {ψ : E3 × E3 → E3} {x : E3} {r r' Cd Cd' : ℝ}
    (h : DiagBoundsOn g φ Wd ψ x r Cd) (hr : r' ≤ r) (hC : Cd ≤ Cd') :
    DiagBoundsOn g φ Wd ψ x r' Cd' := fun σ hσ z hz w hw hne => by
  obtain ⟨h1, h2, h3⟩ := h σ hσ z (ball_subset_ball hr hz) w (ball_subset_ball hr hw) hne
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)), h2, h3.trans hC⟩

/-- The split around `x` with radius `r` and constant `Cd`: one inverse `ψ`, the diagonal bounds
on `B(x, r) × B_r`, and the cap-form identity on `B(x, ρ')` for every `ρ' ≤ r`. -/
def SplitOn (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (W : Set E3) (φ : E3 × E3 → ℝ → E3 × E3)
    (Wd : E3 → E3 → ℝ) (x : E3) (r Cd : ℝ) : Prop :=
  0 ≤ Cd ∧ ∃ ψ : E3 × E3 → E3, DiagBoundsOn g φ Wd ψ x r Cd ∧
    ∀ ρ' ∈ Ioc 0 r, CapFormSplitOn g W φ Wd ψ x ρ'

/-- **`#1586`'s split with uniform constants.** Over a compact set `K` of centres with zero
launches in `P`, and a launch weight `W_d` that is `C²` near every `(z₀, ω)`, `z₀ ∈ K`, one radius
`ρ > 0` and one constant `Cd` serve every `z₀ ∈ K`: there is an inverse `ψ` of `exp` with
`|c^±_diag(z, y)| ≤ Cd |y - z|` and `‖D c^±_diag‖ ≤ Cd` at `y = exp_z w`, `z ∈ B(z₀, ρ)`,
`w ∈ B_ρ`, and `#1586`'s identity on `B(z₀, ρ')` for every `ρ' ≤ ρ`. -/
theorem exists_uniform_capForm_split (hF : IsGeodesicFamily g W C S δ T φ P) {K : Set E3}
    (hK : IsCompact K) (hKP : ∀ z ∈ K, (z, (0 : E3)) ∈ P) {Wd : E3 → E3 → ℝ}
    (hWd : ∀ z₀ ∈ K, ∀ ω : E3, ‖ω‖ = 1 →
      ContDiffAt ℝ 2 (fun x : E3 × E3 => Wd x.1 x.2) (z₀, ω)) :
    ∃ ρ > 0, ∃ Cd : ℝ, ∀ z₀ ∈ K, SplitOn g W φ Wd z₀ ρ Cd := by
  refine exists_uniform_of_local hK (SplitOn g W φ Wd)
    (fun x r r' Cd Cd' _ hr hC ⟨h0, ψ, hb, hi⟩ => ⟨h0.trans hC, ψ, hb.mono hr hC,
      fun ρ' hρ' => hi ρ' ⟨hρ'.1, hρ'.2.trans hr⟩⟩) fun k hk => ?_
  obtain ⟨ψ, C₀, C₁, hC₀, hC₁, ρ, hρ, hb, hi⟩ :=
    exists_capForm_split_moving hF (hKP k hk) (hWd k hk)
  refine ⟨ρ / 4, by positivity, max C₀ C₁, fun x hx => ⟨le_max_of_le_left hC₀, ψ, ?_, ?_⟩⟩
  · intro σ hσ z hz w hw hne
    have hxk : dist x k < ρ / 4 := hx
    have hzx : dist z x < ρ / 4 := hz
    have hzk : z ∈ ball k ρ := by
      rw [mem_ball]; exact (dist_triangle z x k).trans_lt (by linarith)
    have hw' : w ∈ ball (0 : E3) ρ := ball_subset_ball (by linarith) hw
    obtain ⟨h1, h2, h3⟩ := hb σ hσ z hzk w hw' hne
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), h2,
      h3.trans (le_max_right _ _)⟩
  · intro ρ' hρ'
    have hxk : dist x k < ρ / 4 := hx
    have hxm : x ∈ ball k (ρ / 2) := by rw [mem_ball]; linarith
    have hρ'' : ρ' ∈ Ioc 0 (ρ / 4) := hρ'
    exact @hi x hxm ρ' hρ''

end MathlibExt.Analysis.Scattering.UniformCapFormSplit3D
