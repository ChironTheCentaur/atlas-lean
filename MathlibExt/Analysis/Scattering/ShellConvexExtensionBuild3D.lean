/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D
public import MathlibExt.Analysis.Scattering.ShellConvexProfiles3D

/-!
# A metric with strictly convex spheres up to one sphere extends with every sphere convex

NOTE_CONVEX_EXTENSION §2 with the 22:30Z radii (REVIEW_CONVEX_EXTENSION F1/F2/F3). For `g` `C⁴`,
symmetric and coercive near the closed ball `R₀ + 3ε`, with every sphere `S_τ`,
`τlo ≤ τ ≤ R₀ + ε`, strictly `g`-convex:

`G = e^{2Φ(‖z‖²)} · ((1 - r) g + r δ)` with `r = ramp s1 s2` (the blend on
`[R₀+ε, R₀+3ε/2]`), `Φ = K · pumpInt · tail` (the pump `Φ' = K` on `[R₀+3ε/4, R₀+7ε/4]`, then the
Herglotz tail on a logarithmic scale). Then (`exists_convex_extension`):

* `G` is a `SmoothMetric`, `C⁴`, `G = g` on `‖z‖ < R₀ + ε/2`, `G = δ` on `‖z‖ ≥ R - 1`;
* every sphere `S_τ`, `τ ≥ τlo`, is strictly `G`-convex, with a uniform
  `κ ‖v‖² ≤ sphereForm G z v` on tangent vectors.

No mathematical novelty is claimed. Construction: NOTE_CONVEX_EXTENSION (Herglotz radial
condition; SUV's strictly convex foliation).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D

open Set Filter Topology Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (e chr chrL dg gmat Form3D
  isUnit_det_gmat)
open MathlibExt.Analysis.Scattering.ShellGlobalChart3D (chrBil chrBil_apply contDiff_chrBil
  metric_pos)
open MathlibExt.Analysis.Scattering.ShellConvexExtension3D
open MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D (chr_congr)
open MathlibExt.Analysis.Scattering.ShellConvexProfiles3D
open MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D (MetricNearShell)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Small facts about `chrBil` and `sphereForm` -/

lemma chrBil_congr {G g : Form3D} {z : E3} (h : G =ᶠ[𝓝 z] g) : chrBil G z = chrBil g z := by
  simp only [chrBil, chr_congr h]

lemma euclid3D_apply (z u v : E3) : euclid3D z u v = inner ℝ u v := by
  rw [euclid3D, innerSL_apply_apply]

lemma chr_euclid3D (z : E3) : chr euclid3D z = 0 := by
  funext m i j
  have hd : fderiv ℝ euclid3D z = 0 := by
    change fderiv ℝ (fun _ : E3 => innerSL ℝ (E := E3)) z = 0
    exact fderiv_const_apply _
  simp [chr, chrL, dg, hd]

lemma chrBil_of_eq_euclid {G : Form3D} {z : E3} (h : G =ᶠ[𝓝 z] euclid3D) :
    chrBil G z = 0 := by
  rw [chrBil_congr h]
  ext u v k
  simp [chrBil_apply, chr_euclid3D]

lemma sphereForm_smul (G : Form3D) (z v : E3) (t : ℝ) :
    sphereForm G z (t • v) = t ^ 2 * sphereForm G z v := by
  simp only [sphereForm, map_smul, ContinuousLinearMap.smul_apply, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma continuous_sphereForm {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G) :
    Continuous fun p : E3 × E3 => sphereForm G p.1 p.2 := by
  have hc : Continuous (chrBil G) := (contDiff_chrBil hG).continuous
  unfold sphereForm
  refine (continuous_snd.norm.pow 2).sub (continuous_fst.inner ?_)
  exact ((hc.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd

/-! ## The conformal factor `exp (2 Φ (‖z‖²))` -/

/-- `a(z) = exp (2 Φ (‖z‖²))`. -/
def radialFactor (Φ : ℝ → ℝ) (z : E3) : ℝ := Real.exp (2 * Φ (‖z‖ ^ 2))

lemma hasFDerivAt_radialFactor {Φ : ℝ → ℝ} {z : E3} (hΦ : DifferentiableAt ℝ Φ (‖z‖ ^ 2)) :
    HasFDerivAt (radialFactor Φ)
      (radialFactor Φ z • (2 : ℝ) • deriv Φ (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z := by
  have hn : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h1 := (hΦ.hasDerivAt.comp_hasFDerivAt z hn).const_mul 2
  have h2 := h1.exp
  exact h2

lemma fderiv_radialFactor_apply {Φ : ℝ → ℝ} {z : E3} (hΦ : DifferentiableAt ℝ Φ (‖z‖ ^ 2))
    (x : E3) : fderiv ℝ (radialFactor Φ) z x =
      radialFactor Φ z * (4 * deriv Φ (‖z‖ ^ 2) * inner ℝ z x) := by
  rw [(hasFDerivAt_radialFactor hΦ).fderiv]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

lemma radialFactor_pos (Φ : ℝ → ℝ) (z : E3) : 0 < radialFactor Φ z := Real.exp_pos _

/-- **`sphereForm` under a radial conformal change**, on tangent vectors:
`sphereForm (a H) z v = sphereForm H z v + 2 Φ'(‖z‖²) ⟪z, w⟫ H(v, v)` (`H(w, ·) = ⟪z, ·⟫`). -/
theorem sphereForm_radialConf {Φ : ℝ → ℝ} {H : Form3D} (hsym : ∀ z x y, H z x y = H z y x)
    (hpos : ∀ z (x : E3), x ≠ 0 → 0 < H z x x)
    (hposG : ∀ z (x : E3), x ≠ 0 → 0 < confMetric (radialFactor Φ) H z x x)
    {z : E3} (hΦ : DifferentiableAt ℝ Φ (‖z‖ ^ 2)) (hH : DifferentiableAt ℝ H z)
    {w : E3} (hw : ∀ x, H z w x = inner ℝ z x) {v : E3} (hv : inner ℝ z v = 0) :
    sphereForm (confMetric (radialFactor Φ) H) z v =
      sphereForm H z v + 2 * deriv Φ (‖z‖ ^ 2) * inner ℝ z w * H z v v := by
  have hda : DifferentiableAt ℝ (radialFactor Φ) z := (hasFDerivAt_radialFactor hΦ).differentiableAt
  have h := inner_chrBil_conf hsym hda hH (radialFactor_pos Φ z).ne' (isUnit_det_gmat hpos z)
    (isUnit_det_gmat hposG z) hw v
  simp only [sphereForm]
  rw [h, fderiv_radialFactor_apply hΦ, fderiv_radialFactor_apply hΦ, hv]
  have ha := (radialFactor_pos Φ z).ne'
  field_simp
  ring

/-! ## The blend -/

/-- `(1 - r) g + r δ` with `r = ramp s1 s2 (‖z‖²)`. -/
def blendC (s1 s2 : ℝ) (g : Form3D) : Form3D :=
  confMetric (fun z => 1 - ramp s1 s2 (‖z‖ ^ 2)) g + confMetric (fun z => ramp s1 s2 (‖z‖ ^ 2))
    euclid3D

lemma blendC_apply (s1 s2 : ℝ) (g : Form3D) (z u v : E3) :
    blendC s1 s2 g z u v =
      (1 - ramp s1 s2 (‖z‖ ^ 2)) * g z u v + ramp s1 s2 (‖z‖ ^ 2) * inner ℝ u v := by
  simp [blendC, confMetric_apply, euclid3D_apply]

lemma contDiff_rampNorm (s1 s2 : ℝ) {n : ℕ∞} : ContDiff ℝ n fun z : E3 => ramp s1 s2 (‖z‖ ^ 2) :=
  (contDiff_ramp s1 s2).comp (contDiff_norm_sq ℝ)


lemma blendC_symm {g : Form3D} (hsym : ∀ x u w, g x u w = g x w u) (s1 s2 : ℝ) (z u v : E3) :
    blendC s1 s2 g z u v = blendC s1 s2 g z v u := by
  rw [blendC_apply, blendC_apply, hsym z u v, real_inner_comm]

lemma blendC_eventuallyEq_g {g : Form3D} {s1 s2 : ℝ} (h12 : s1 < s2) {z : E3}
    (hz : ‖z‖ ^ 2 < s1) : blendC s1 s2 g =ᶠ[𝓝 z] g := by
  filter_upwards [((continuous_norm.pow 2).isOpen_preimage _ isOpen_Iio).mem_nhds
    (show z ∈ (fun y : E3 => ‖y‖ ^ 2) ⁻¹' Iio s1 from hz)] with y hy
  have hy' : ‖y‖ ^ 2 < s1 := hy
  ext u v
  rw [blendC_apply, ramp_of_le h12 (le_of_lt hy')]
  ring

lemma blendC_eventuallyEq_euclid {g : Form3D} {s1 s2 : ℝ} (h12 : s1 < s2) {z : E3}
    (hz : s2 < ‖z‖ ^ 2) : blendC s1 s2 g =ᶠ[𝓝 z] euclid3D := by
  filter_upwards [((continuous_norm.pow 2).isOpen_preimage _ isOpen_Ioi).mem_nhds
    (show z ∈ (fun y : E3 => ‖y‖ ^ 2) ⁻¹' Ioi s2 from hz)] with y hy
  have hy' : s2 < ‖y‖ ^ 2 := hy
  ext u v
  rw [blendC_apply, ramp_of_ge h12 (le_of_lt hy'), euclid3D_apply]
  ring

lemma contDiff_blendC {g : Form3D} {s1 s2 : ℝ} (h12 : s1 < s2) {U : Set E3} (hU : IsOpen U)
    (hgU : ContDiffOn ℝ 4 g U) (hout : ∀ z ∉ U, s2 < ‖z‖ ^ 2) :
    ContDiff ℝ 4 (blendC s1 s2 g) := by
  have hr : ContDiff ℝ 4 fun z : E3 => ramp s1 s2 (‖z‖ ^ 2) := contDiff_rampNorm (n := 4) s1 s2
  refine ContDiff.add ?_ (contDiff_confMetric hr contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact (hgU.contDiffAt (hU.mem_nhds hz)).clm_comp
      ((contDiffAt_const.sub hr.contDiffAt).smul contDiffAt_const)
  · have hev : confMetric (fun z : E3 => 1 - ramp s1 s2 (‖z‖ ^ 2)) g =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [((continuous_norm.pow 2).isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show z ∈ (fun y : E3 => ‖y‖ ^ 2) ⁻¹' Ioi s2 from hout z hz)] with y hy
      have hy' : s2 < ‖y‖ ^ 2 := hy
      ext u v
      rw [confMetric_apply, ramp_of_ge h12 (le_of_lt hy')]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma blendC_lower {g : Form3D} {s1 s2 c : ℝ} (h12 : s1 < s2) (hc : 0 < c) {U : Set E3}
    (hlow : ∀ x ∈ U, ∀ w, c * ‖w‖ ^ 2 ≤ g x w w) (hout : ∀ z ∉ U, s2 < ‖z‖ ^ 2) (z v : E3) :
    min c 1 * ‖v‖ ^ 2 ≤ blendC s1 s2 g z v v := by
  rw [blendC_apply, real_inner_self_eq_norm_sq]
  have h0 := ramp_nonneg s1 s2 (‖z‖ ^ 2)
  have h1 := ramp_le_one s1 s2 (‖z‖ ^ 2)
  have hm1 : min c 1 ≤ 1 := min_le_right _ _
  have hmc : min c 1 ≤ c := min_le_left _ _
  have hw := sq_nonneg ‖v‖
  by_cases hz : z ∈ U
  · have hl := hlow z hz v
    nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hmc)) hw,
      mul_nonneg (mul_nonneg h0 (sub_nonneg.2 hm1)) hw]
  · rw [ramp_of_ge h12 (hout z hz).le]
    nlinarith

/-! ## The radial profile `Φ = K · pumpInt · tail` -/

/-- `Φ = K · pumpInt · tail`. -/
def phiF (K s0 sA sB s3 ℓ L : ℝ) (s : ℝ) : ℝ := K * pumpInt s0 sA sB s3 s * tail ℓ L s

lemma contDiffAt_phiF (K s0 sA sB s3 ℓ L : ℝ) {s : ℝ} (hs : -1 < s) {n : ℕ∞} :
    ContDiffAt ℝ n (phiF K s0 sA sB s3 ℓ L) s :=
  (contDiffAt_const.mul ((contDiff_pumpInt s0 sA sB s3).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top))).mul (contDiffAt_tail hs)

lemma deriv_phiF (K s0 sA sB s3 ℓ L : ℝ) {s : ℝ} (hs : -1 < s) :
    deriv (phiF K s0 sA sB s3 ℓ L) s = K * (pumpRate s0 sA sB s3 s * tail ℓ L s +
      pumpInt s0 sA sB s3 s * deriv (tail ℓ L) s) := by
  have ht : DifferentiableAt ℝ (tail ℓ L) s :=
    (contDiffAt_tail (n := 1) hs).differentiableAt one_ne_zero
  have h := ((hasDerivAt_pumpInt s0 sA sB s3 s).const_mul K).mul ht.hasDerivAt
  rw [show phiF K s0 sA sB s3 ℓ L = (fun y => K * pumpInt s0 sA sB s3 y) * tail ℓ L from rfl,
    h.deriv]
  ring

lemma contDiff_radialFactor_phiF (K s0 sA sB s3 ℓ L : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (radialFactor (phiF K s0 sA sB s3 ℓ L)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hz : -1 < ‖z‖ ^ 2 := by have := sq_nonneg ‖z‖; linarith
  exact Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul
    ((contDiffAt_phiF K s0 sA sB s3 ℓ L hz).comp z (contDiff_norm_sq ℝ).contDiffAt))

end MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D
