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

/-! ## The extension -/

lemma sphereForm_zero (G : Form3D) (z : E3) : sphereForm G z 0 = 0 := by simp [sphereForm]

/-- A continuous family of bilinear maps is uniformly bounded on a compact set (in the
coordinate form, avoiding the operator norm of the two-level map space). -/
lemma exists_bound_bilin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E3 → E3 →L[ℝ] E3 →L[ℝ] F} (hB : Continuous B) {Kc : Set E3} (hK : IsCompact Kc) :
    ∃ Λ ≥ 0, ∀ z ∈ Kc, ∀ u v : E3, ‖B z u v‖ ≤ Λ * ‖u‖ * ‖v‖ := by
  have hb : ∀ i j : Fin 3, ∃ M, ∀ z ∈ Kc, ‖B z (e i) (e j)‖ ≤ M := fun i j =>
    hK.exists_bound_of_continuousOn
      ((hB.clm_apply continuous_const).clm_apply continuous_const).continuousOn
  choose M hM using hb
  refine ⟨∑ i, ∑ j, max (M j i) 0, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    le_max_right _ _, fun z hz u v => ?_⟩
  have hexp : B z u v = ∑ i, ∑ j, (v i * u j) • B z (e j) (e i) := by
    conv_lhs => rw [← ShellGlobalChart3D.sum_smul_e u, ← ShellGlobalChart3D.sum_smul_e v]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [hexp]
  calc ‖∑ i, ∑ j, (v i * u j) • B z (e j) (e i)‖
      ≤ ∑ i, ∑ j, ‖(v i * u j) • B z (e j) (e i)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖v‖ * ‖u‖ * max (M j i) 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, norm_mul]
        have h1 : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
        have h2 : ‖u j‖ ≤ ‖u‖ := PiLp.norm_apply_le u j
        have h3 : ‖B z (e j) (e i)‖ ≤ max (M j i) 0 := (hM j i z hz).trans (le_max_left _ _)
        have := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        exact mul_le_mul this h3 (norm_nonneg _) (by positivity)
    _ = (∑ i, ∑ j, max (M j i) 0) * ‖u‖ * ‖v‖ := by
        simp only [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 2000000 in
/-- **The convex extension** (NOTE_CONVEX_EXTENSION §2 with the 22:30Z radii). -/
theorem exists_convex_extension {g : Form3D} {R₀ ε c τlo : ℝ} (hτ : 0 < τlo) (hR : τlo ≤ R₀)
    (hε : 0 < ε) (hc : 0 < c) (hsym : ∀ x u w, g x u w = g x w u)
    (hg : MetricNearShell g 0 (R₀ + 3 * ε) c 4) (hconv : SpheresConvexOn g τlo (R₀ + ε)) :
    ∃ R > R₀ + 3 * ε, ∃ G : Form3D, ThinCapDefs3D.SmoothMetric G ∧ ContDiff ℝ 4 G ∧
      (∀ z : E3, ‖z‖ < R₀ + ε / 2 → G z = g z) ∧ (∀ z : E3, R - 1 ≤ ‖z‖ → G z = euclid3D z) ∧
      SpheresConvexFrom G τlo ∧
      ∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ∀ v : E3, inner ℝ z v = 0 → κ * ‖v‖ ^ 2 ≤ sphereForm G z v := by
  obtain ⟨U, hU, hKU, hgU, hlow⟩ := hg
  have hR₀ : 0 < R₀ := lt_of_lt_of_le hτ hR
  have hout : ∀ z ∉ U, (R₀ + 3 * ε / 2) ^ 2 < ‖z‖ ^ 2 := by
    intro z hz
    have : ¬ (0 ≤ ‖z‖ ∧ ‖z‖ ≤ R₀ + 3 * ε) := fun h' => hz (hKU h')
    have h1 : R₀ + 3 * ε < ‖z‖ := by
      by_contra h'; push_neg at h'; exact this ⟨norm_nonneg _, h'⟩
    nlinarith
  -- radii (in `s = ‖z‖²`)
  set s0 := (R₀ + ε / 2) ^ 2
  set sA := (R₀ + 3 * ε / 4) ^ 2
  set sP := (R₀ + 7 * ε / 8) ^ 2
  set s1 := (R₀ + ε) ^ 2
  set s2 := (R₀ + 3 * ε / 2) ^ 2
  set sB := (R₀ + 7 * ε / 4) ^ 2
  set s3 := (R₀ + 2 * ε) ^ 2
  have h0A : s0 < sA := by simp only [s0, sA]; nlinarith
  have hAP : sA ≤ sP := by simp only [sA, sP]; nlinarith
  have hP1 : sP < s1 := by simp only [sP, s1]; nlinarith
  have h12 : s1 < s2 := by simp only [s1, s2]; nlinarith
  have h2B : s2 ≤ sB := by simp only [s2, sB]; nlinarith
  have hB3 : sB < s3 := by simp only [sB, s3]; nlinarith
  have hs0 : 0 ≤ s0 := sq_nonneg _
  -- the blend
  set Gt := blendC s1 s2 g
  have hGt4 : ContDiff ℝ 4 Gt := contDiff_blendC h12 hU hgU hout
  have hGtsym : ∀ z u v, Gt z u v = Gt z v u := blendC_symm hsym s1 s2
  set c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  have hGtlow : ∀ z v, c' * ‖v‖ ^ 2 ≤ Gt z v v := blendC_lower h12 hc hlow hout
  have hGtpos : ∀ z (x : E3), x ≠ 0 → 0 < Gt z x x := fun z x hx =>
    lt_of_lt_of_le (by have := norm_pos_iff.2 hx; positivity) (hGtlow z x)
  have hGtS : ThinCapDefs3D.SmoothMetric Gt :=
    { smooth := hGt4.of_le (by norm_num)
      symm := hGtsym
      coercive := fun z => ⟨c', hc', fun u => by have := hGtlow z u; nlinarith⟩ }
  -- compactness constants on the closed ball `R₀ + 3ε/2`
  set ρ := R₀ + 3 * ε / 2
  obtain ⟨Λ₀, -, hΛ₀⟩ := exists_bound_bilin hGt4.continuous (isCompact_closedBall (0 : E3) ρ)
  obtain ⟨Cb₀, -, hCb₀⟩ := exists_bound_bilin (contDiff_chrBil hGtS).continuous
    (isCompact_closedBall (0 : E3) ρ)
  set Λ := max Λ₀ 1
  set Cb := max Cb₀ 0
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCb : 0 ≤ Cb := le_max_right _ _
  -- the pump constant
  set K := (ρ * Cb + 1) * Λ ^ 2 / (2 * c' ^ 2 * sP) + 1
  have hsP : 0 < sP := by simp only [sP]; positivity
  have hK0 : 0 ≤ K := by simp only [K]; positivity
  have hK : (ρ * Cb + 1) ≤ 2 * (K - 1) * c' ^ 2 * sP / Λ ^ 2 := by
    have hc2 : c' ^ 2 ≠ 0 := by positivity
    have hL2 : Λ ^ 2 ≠ 0 := by positivity
    have : 2 * (K - 1) * c' ^ 2 * sP / Λ ^ 2 = ρ * Cb + 1 := by
      simp only [K]; field_simp; ring
    exact this.ge
  -- the tail constants
  obtain ⟨Bd, hBd0, hBd⟩ := exists_bound_deriv_smoothTransition
  set m := pumpInt s0 sA sB s3 s3
  have hm : 0 ≤ m := pumpInt_nonneg _ _ _ _ (sq_nonneg _)
  set ℓ := Real.log (1 + s3)
  set L := 4 * K * m * Bd + 1
  have hL : 0 < L := by simp only [L]; positivity
  set Φ := phiF K s0 sA sB s3 ℓ L
  set a := radialFactor Φ
  set G := confMetric a Gt
  -- facts about `Φ`
  have hΦd : ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ Φ s := fun s hs =>
    (contDiffAt_phiF (n := 1) K s0 sA sB s3 ℓ L (by linarith)).differentiableAt one_ne_zero
  have hΦnn : ∀ s : ℝ, 0 ≤ s → 0 ≤ Φ s := fun s hs =>
    mul_nonneg (mul_nonneg hK0 (pumpInt_nonneg _ _ _ _ hs)) (tail_nonneg _ _ _)
  have hΦ0 : ∀ s : ℝ, 0 ≤ s → s ≤ s0 → Φ s = 0 := fun s hs h => by
    simp [Φ, phiF, pumpInt_of_le h0A hs h]
  have hlogs : ∀ s : ℝ, 0 ≤ s → s < s3 → Real.log (1 + s) < ℓ := fun s hs h =>
    Real.log_lt_log (by linarith) (by linarith)
  have hdΦ : ∀ s : ℝ, 0 ≤ s → deriv Φ s = K * (pumpRate s0 sA sB s3 s * tail ℓ L s +
      pumpInt s0 sA sB s3 s * deriv (tail ℓ L) s) := fun s hs =>
    deriv_phiF K s0 sA sB s3 ℓ L (by linarith)
  have hdΦnn : ∀ s : ℝ, 0 ≤ s → s < s3 → 0 ≤ deriv Φ s := fun s hs h => by
    rw [hdΦ s hs, deriv_tail_of_log_lt hL (by linarith) (hlogs s hs h)]
    simp only [mul_zero, add_zero]
    exact mul_nonneg hK0 (mul_nonneg (pumpRate_nonneg _ _ _ _ _) (tail_nonneg _ _ _))
  have hdΦK : ∀ s : ℝ, sA ≤ s → s ≤ sB → deriv Φ s = K := fun s h1 h2 => by
    have hs : 0 ≤ s := le_trans (sq_nonneg _) h1
    have h3 : s < s3 := lt_of_le_of_lt h2 hB3
    rw [hdΦ s hs, deriv_tail_of_log_lt hL (by linarith) (hlogs s hs h3),
      pumpRate_eq_one h0A hB3 h1 h2, tail_of_log_le hL (hlogs s hs h3).le]
    ring
  have hherg : ∀ s : ℝ, 0 ≤ s → -(1 / 2 : ℝ) ≤ 2 * s * deriv Φ s := fun s hs => by
    rw [hdΦ s hs]
    have hpi0 := pumpInt_nonneg s0 sA sB s3 hs
    have hpim : pumpInt s0 sA sB s3 s ≤ m := pumpInt_le hB3 s
    have hdt := abs_deriv_tail_le (ℓ := ℓ) hL (by linarith : (-1 : ℝ) < s) hBd
    have hdt' : -(Bd / (L * (1 + s))) ≤ deriv (tail ℓ L) s := neg_le_of_abs_le hdt
    have h1s : 0 < 1 + s := by linarith
    have hpos1 : 0 ≤ pumpRate s0 sA sB s3 s * tail ℓ L s :=
      mul_nonneg (pumpRate_nonneg _ _ _ _ _) (tail_nonneg _ _ _)
    have hq : 0 ≤ Bd / (L * (1 + s)) := by positivity
    have hlow1 : -(m * (Bd / (L * (1 + s)))) ≤ pumpInt s0 sA sB s3 s * deriv (tail ℓ L) s := by
      have h' : pumpInt s0 sA sB s3 s * (-(Bd / (L * (1 + s)))) ≤
          pumpInt s0 sA sB s3 s * deriv (tail ℓ L) s := mul_le_mul_of_nonneg_left hdt' hpi0
      nlinarith [mul_le_mul_of_nonneg_right hpim hq]
    have hfrac : s * (Bd / (L * (1 + s))) ≤ Bd / L := by
      rw [mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) hL]
      nlinarith
    have hKm : 2 * K * m * (Bd / L) ≤ 1 / 2 := by
      have : 2 * K * m * (Bd / L) = (2 * K * m * Bd) / L := by ring
      rw [this, div_le_iff₀ hL]
      simp only [L]; nlinarith [mul_nonneg (mul_nonneg hK0 hm) hBd0]
    nlinarith [mul_nonneg hK0 hpos1, mul_le_mul_of_nonneg_left hlow1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hs hK0)),
      mul_le_mul_of_nonneg_left hfrac (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK0) hm)]
  -- facts about `a` and `G`
  have ha1 : ∀ z : E3, 1 ≤ a z := fun z => Real.one_le_exp (by
    have := hΦnn (‖z‖ ^ 2) (sq_nonneg _); linarith)
  have ha4 : ContDiff ℝ 4 a := contDiff_radialFactor_phiF K s0 sA sB s3 ℓ L
  have hG4 : ContDiff ℝ 4 G := contDiff_confMetric ha4 hGt4
  have hGlow : ∀ z v, c' * ‖v‖ ^ 2 ≤ G z v v := fun z v => by
    rw [confMetric_apply]
    have := hGtlow z v
    have h0 : 0 ≤ Gt z v v := le_trans (by positivity) this
    nlinarith [ha1 z]
  have hGpos : ∀ z (x : E3), x ≠ 0 → 0 < G z x x := fun z x hx =>
    lt_of_lt_of_le (by have := norm_pos_iff.2 hx; positivity) (hGlow z x)
  have hGS : ThinCapDefs3D.SmoothMetric G :=
    { smooth := hG4.of_le (by norm_num)
      symm := fun z u v => by rw [confMetric_apply, confMetric_apply, hGtsym]
      coercive := fun z => ⟨c', hc', fun u => by have := hGlow z u; nlinarith⟩ }
  -- the sphere form of `G`
  have hform : ∀ z : E3, ∀ v : E3, inner ℝ z v = 0 → ∃ w : E3, (∀ x, Gt z w x = inner ℝ z x) ∧
      sphereForm G z v = sphereForm Gt z v + 2 * deriv Φ (‖z‖ ^ 2) * inner ℝ z w * Gt z v v := by
    intro z v hv
    obtain ⟨w, hw⟩ := exists_dual (hGtpos z)
    exact ⟨w, hw, sphereForm_radialConf hGtsym hGtpos hGpos (hΦd _ (sq_nonneg _))
      (hGt4.differentiable (by norm_num) z) hw hv⟩
  -- region A: compactness
  set S : Set (E3 × E3) := {p | τlo ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ R₀ + 7 * ε / 8 ∧ ‖p.2‖ = 1 ∧
    inner ℝ p.1 p.2 = 0}
  have hScpt : IsCompact S := by
    refine (isCompact_closedBall (0 : E3) (R₀ + 7 * ε / 8)).prod (isCompact_closedBall (0 : E3) 1)
      |>.of_isClosed_subset ?_ ?_
    · refine ((isClosed_le continuous_const (continuous_fst.norm)).inter
        ((isClosed_le (continuous_fst.norm) continuous_const).inter
        ((isClosed_eq (continuous_snd.norm) continuous_const).inter
        (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))))
    · intro p hp
      exact ⟨by simpa [Metric.mem_closedBall] using hp.2.1, by
        simp [Metric.mem_closedBall, hp.2.2.1]⟩
  have hSpos : ∀ p ∈ S, 0 < sphereForm Gt p.1 p.2 := by
    intro p hp
    have hlt : ‖p.1‖ ^ 2 < s1 := by
      have := hp.2.1; simp only [s1]; nlinarith [norm_nonneg p.1]
    have hev : Gt =ᶠ[𝓝 p.1] g := blendC_eventuallyEq_g h12 hlt
    have hcongr : sphereForm Gt p.1 p.2 = sphereForm g p.1 p.2 := by
      simp only [sphereForm, chrBil_congr hev]
    rw [hcongr]
    refine hconv p.1 hp.1 (by linarith [hp.2.1]) p.2 ?_ hp.2.2.2
    intro h0; have := hp.2.2.1; rw [h0, norm_zero] at this; exact zero_ne_one this
  obtain ⟨κA, hκA, hκAS⟩ : ∃ κA > 0, ∀ p ∈ S, κA ≤ sphereForm Gt p.1 p.2 := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, fun p hp => by rw [hS] at hp; exact absurd hp (Set.notMem_empty _)⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hScpt.exists_isMinOn hS (continuous_sphereForm hGtS).continuousOn
      exact ⟨_, hSpos p₀ hp₀, fun p hp => hmin hp⟩
  -- the uniform bound
  set κ := min κA (1 / 2)
  have hκ : 0 < κ := lt_min hκA (by norm_num)
  have hunif : ∀ z : E3, τlo ≤ ‖z‖ → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v := by
    intro z hz v hv
    have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hτ hz
    obtain ⟨w, hw, hfz⟩ := hform z v hv
    have hzw : 0 ≤ inner ℝ z w := by
      rw [← hw w]; exact le_trans (by positivity) (hGtlow z w)
    have hvv : c' * ‖v‖ ^ 2 ≤ Gt z v v := hGtlow z v
    have hvv0 : 0 ≤ Gt z v v := le_trans (by positivity) hvv
    rw [hfz]
    rcases lt_or_ge ‖z‖ (R₀ + 7 * ε / 8) with h1 | h1
    · -- region A: `G̃ = g` and the pump is nonnegative
      have hs3 : ‖z‖ ^ 2 < s3 := by simp only [s3]; nlinarith
      have hd := hdΦnn _ (sq_nonneg _) hs3
      have hP : 0 ≤ 2 * deriv Φ (‖z‖ ^ 2) * inner ℝ z w * Gt z v v := by positivity
      rcases eq_or_ne v 0 with h0 | h0
      · subst h0; simp [sphereForm_zero]
      have hvn : 0 < ‖v‖ := norm_pos_iff.2 h0
      have hu : (z, ‖v‖⁻¹ • v) ∈ S := ⟨hz, h1.le, by rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hvn.ne'], by rw [inner_smul_right, hv, mul_zero]⟩
      have hA := hκAS _ hu
      have hsc : sphereForm Gt z v = ‖v‖ ^ 2 * sphereForm Gt z (‖v‖⁻¹ • v) := by
        rw [sphereForm_smul]
        field_simp
      have : κ * ‖v‖ ^ 2 ≤ κA * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg ‖v‖)]
    rcases le_or_gt ‖z‖ ρ with h2 | h2
    · -- region B: the pump beats the blend
      have hsA : sA ≤ ‖z‖ ^ 2 := by simp only [sA]; nlinarith
      have hsB : ‖z‖ ^ 2 ≤ sB := by simp only [sB, ρ] at *; nlinarith
      rw [hdΦK _ hsA hsB]
      have hzb : z ∈ Metric.closedBall (0 : E3) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact h2
      have hΛz : ∀ u x, ‖Gt z u x‖ ≤ Λ * ‖u‖ * ‖x‖ := fun u x =>
        (hΛ₀ z hzb u x).trans (by gcongr; exact le_max_left _ _)
      have hCz : ∀ u x, ‖chrBil Gt z u x‖ ≤ Cb * ‖u‖ * ‖x‖ := fun u x =>
        (hCb₀ z hzb u x).trans (by gcongr; exact le_max_left _ _)
      -- `‖z‖ ≤ Λ ‖w‖`
      have hzz : ‖z‖ ^ 2 ≤ Λ * ‖w‖ * ‖z‖ := by
        have h' : Gt z w z = ‖z‖ ^ 2 := by rw [hw, real_inner_self_eq_norm_sq]
        rw [← h']
        calc Gt z w z ≤ ‖Gt z w z‖ := le_abs_self _
          _ ≤ Λ * ‖w‖ * ‖z‖ := hΛz w z
      have hzw' : ‖z‖ ≤ Λ * ‖w‖ := by
        have := hzz; rw [sq] at this
        exact le_of_mul_le_mul_right (by linarith) hz0
      have hww : c' * ‖w‖ ^ 2 ≤ inner ℝ z w := by rw [← hw w]; exact hGtlow z w
      have hzw2 : c' * ‖z‖ ^ 2 / Λ ^ 2 ≤ inner ℝ z w := by
        have h' : ‖z‖ ^ 2 ≤ Λ ^ 2 * ‖w‖ ^ 2 := by
          have := mul_self_le_mul_self hz0.le hzw'; nlinarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h' hc'.le]
      -- the blend term
      have hchr : |inner ℝ z (chrBil Gt z v v)| ≤ ρ * Cb * ‖v‖ ^ 2 := by
        calc |inner ℝ z (chrBil Gt z v v)| ≤ ‖z‖ * ‖chrBil Gt z v v‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖z‖ * (Cb * ‖v‖ * ‖v‖) := by gcongr; exact hCz v v
          _ ≤ ρ * (Cb * ‖v‖ * ‖v‖) := by gcongr
          _ = ρ * Cb * ‖v‖ ^ 2 := by ring
      have hSF : ‖v‖ ^ 2 - ρ * Cb * ‖v‖ ^ 2 ≤ sphereForm Gt z v := by
        simp only [sphereForm]; linarith [le_abs_self (inner ℝ z (chrBil Gt z v v))]
      -- the pump term
      have hsPz : sP ≤ ‖z‖ ^ 2 := by simp only [sP]; nlinarith
      have hpump : (ρ * Cb + 1) * ‖v‖ ^ 2 ≤ 2 * K * inner ℝ z w * Gt z v v := by
        have h1' : 2 * (K - 1) * c' ^ 2 * sP / Λ ^ 2 * ‖v‖ ^ 2 ≤
            2 * K * inner ℝ z w * Gt z v v := by
          have hq : c' * sP / Λ ^ 2 ≤ inner ℝ z w := le_trans (by gcongr) hzw2
          have hq0 : 0 ≤ c' * sP / Λ ^ 2 := by positivity
          calc 2 * (K - 1) * c' ^ 2 * sP / Λ ^ 2 * ‖v‖ ^ 2
              ≤ 2 * K * (c' * sP / Λ ^ 2) * (c' * ‖v‖ ^ 2) := by
                have : 2 * (K - 1) * c' ^ 2 * sP / Λ ^ 2 * ‖v‖ ^ 2 =
                    2 * (K - 1) * (c' * sP / Λ ^ 2) * (c' * ‖v‖ ^ 2) := by ring
                rw [this]; gcongr; linarith
            _ ≤ 2 * K * inner ℝ z w * Gt z v v := by gcongr
        exact le_trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _)) h1'
      have : κ ≤ 1 / 2 := min_le_right _ _
      nlinarith [sq_nonneg ‖v‖]
    · -- region C: Euclidean blend, Herglotz tail
      have hs2 : s2 < ‖z‖ ^ 2 := by simp only [s2, ρ] at *; nlinarith
      have hev : Gt =ᶠ[𝓝 z] euclid3D := blendC_eventuallyEq_euclid h12 hs2
      have hGtz : ∀ u x, Gt z u x = inner ℝ u x := fun u x => by
        rw [hev.eq_of_nhds, euclid3D_apply]
      have hwz : w = z := by
        refine ext_inner_right ℝ fun x => ?_
        rw [← hGtz, hw]
      have hSF : sphereForm Gt z v = ‖v‖ ^ 2 := by
        simp [sphereForm, chrBil_of_eq_euclid hev]
      rw [hSF, hwz, hGtz, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hh := hherg (‖z‖ ^ 2) (sq_nonneg _)
      have : κ ≤ 1 / 2 := min_le_right _ _
      nlinarith [sq_nonneg ‖v‖, mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)]
  refine ⟨Real.sqrt (Real.exp (ℓ + L)) + (R₀ + 3 * ε) + 1, by
    have := Real.sqrt_nonneg (Real.exp (ℓ + L)); linarith, G, hGS, hG4, ?_, ?_, ?_, κ, hκ, hunif⟩
  · -- `G = g` inside
    intro z hz
    have hs : ‖z‖ ^ 2 ≤ s0 := by simp only [s0]; nlinarith [norm_nonneg z]
    have hs1 : ‖z‖ ^ 2 < s1 := by linarith
    have haz : a z = 1 := by
      simp [a, radialFactor, hΦ0 _ (sq_nonneg _) hs]
    have hev : Gt =ᶠ[𝓝 z] g := blendC_eventuallyEq_g h12 hs1
    ext u v
    rw [confMetric_apply, haz, one_mul, hev.eq_of_nhds]
  · -- `G = δ` outside
    intro z hz
    have hzR : Real.sqrt (Real.exp (ℓ + L)) + (R₀ + 3 * ε) ≤ ‖z‖ := by linarith
    have hsq : Real.exp (ℓ + L) ≤ ‖z‖ ^ 2 := by
      have h1 : Real.sqrt (Real.exp (ℓ + L)) ≤ ‖z‖ := by nlinarith
      calc Real.exp (ℓ + L) = Real.sqrt (Real.exp (ℓ + L)) ^ 2 :=
            (Real.sq_sqrt (Real.exp_pos _).le).symm
        _ ≤ ‖z‖ ^ 2 := by gcongr
    have hlog : ℓ + L ≤ Real.log (1 + ‖z‖ ^ 2) := by
      rw [← Real.log_exp (ℓ + L)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hΦz : Φ (‖z‖ ^ 2) = 0 := by simp [Φ, phiF, tail_of_ge_log hL hlog]
    have haz : a z = 1 := by simp [a, radialFactor, hΦz]
    have hs2 : s2 < ‖z‖ ^ 2 := by
      have : (R₀ + 3 * ε / 2) < ‖z‖ := by
        have := Real.sqrt_nonneg (Real.exp (ℓ + L)); linarith
      simp only [s2]; nlinarith
    have hev : Gt =ᶠ[𝓝 z] euclid3D := blendC_eventuallyEq_euclid h12 hs2
    ext u v
    rw [confMetric_apply, haz, one_mul, hev.eq_of_nhds]
  · intro z hz v hv0 hv
    exact lt_of_lt_of_le (by have := norm_pos_iff.2 hv0; positivity) (hunif z hz v hv)

/-! ## The full-vector form (for the chord-window exit lemma) -/

/-- Tangent convexity `κ‖v‖² ≤ sphereForm` on `τlo ≤ ‖z‖` upgrades, on a bounded range, to the
full-vector form `κ'‖v‖² - C₁⟪z,v⟫² ≤ sphereForm G z v` for every `v`. -/
theorem sphereForm_full_of_tangent {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G)
    {τlo ρ κ : ℝ} (hτ : 0 < τlo) (hκ : 0 < κ)
    (htan : ∀ z : E3, τlo ≤ ‖z‖ → ∀ v : E3, inner ℝ z v = 0 → κ * ‖v‖ ^ 2 ≤ sphereForm G z v) :
    ∃ κ' > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ ρ → ∀ v : E3,
      κ' * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_bilin (contDiff_chrBil hG).continuous
    (isCompact_closedBall (0 : E3) ρ)
  set ρ' := max ρ 0
  have hρ' : 0 ≤ ρ' := le_max_right _ _
  set D := 2 * ρ' ^ 2 * C ^ 2 / κ + ρ' * C + κ / 2
  have hD : 0 ≤ D := by positivity
  refine ⟨κ / 2, by positivity, D / τlo ^ 2, by positivity, fun z hz hzρ v => ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hτ hz
  have hzz : (0 : ℝ) < ‖z‖ ^ 2 := by positivity
  have hzb : z ∈ Metric.closedBall (0 : E3) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hzρ
  have hzρ' : ‖z‖ ≤ ρ' := hzρ.trans (le_max_left _ _)
  have hI : ∀ a b : E3, |inner ℝ z (chrBil G z a b)| ≤ ρ' * C * ‖a‖ * ‖b‖ := fun a b => by
    calc |inner ℝ z (chrBil G z a b)| ≤ ‖z‖ * ‖chrBil G z a b‖ := abs_real_inner_le_norm _ _
      _ ≤ ρ' * (C * ‖a‖ * ‖b‖) := mul_le_mul hzρ' (hC z hzb a b) (norm_nonneg _) hρ'
      _ = ρ' * C * ‖a‖ * ‖b‖ := by ring
  set β := inner ℝ z v / ‖z‖ ^ 2
  set t := v - β • z
  have hzself : inner ℝ z z = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
  have ht : inner ℝ z t = 0 := by
    simp only [t, inner_sub_right, inner_smul_right, hzself, β]; field_simp; ring
  have hvt : v = t + β • z := by simp [t]
  have hnorm : ‖v‖ ^ 2 = ‖t‖ ^ 2 + β ^ 2 * ‖z‖ ^ 2 := by
    rw [hvt, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_comm t z, ht, RCLike.conj_to_real, hzself]
    have ht' : inner ℝ t z = 0 := by rw [real_inner_comm]; exact ht
    rw [ht']; ring
  have hexp : inner ℝ z (chrBil G z v v) = inner ℝ z (chrBil G z t t) +
      β * (inner ℝ z (chrBil G z t z) + inner ℝ z (chrBil G z z t)) +
      β ^ 2 * inner ℝ z (chrBil G z z z) := by
    rw [hvt]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      inner_add_right, inner_smul_right]
    ring
  have hsf : sphereForm G z v = (‖t‖ ^ 2 - inner ℝ z (chrBil G z t t)) + β ^ 2 * ‖z‖ ^ 2 -
      β * (inner ℝ z (chrBil G z t z) + inner ℝ z (chrBil G z z t)) -
      β ^ 2 * inner ℝ z (chrBil G z z z) := by
    simp only [sphereForm]; rw [hexp, hnorm]; ring
  have htf : κ * ‖t‖ ^ 2 ≤ ‖t‖ ^ 2 - inner ℝ z (chrBil G z t t) := htan z hz t ht
  have hY : |β * (inner ℝ z (chrBil G z t z) + inner ℝ z (chrBil G z z t))| ≤
      2 * ρ' * C * ‖t‖ * (|β| * ‖z‖) := by
    rw [abs_mul]
    have h1 := hI t z
    have h2 := hI z t
    have : |inner ℝ z (chrBil G z t z) + inner ℝ z (chrBil G z z t)| ≤
        2 * ρ' * C * ‖t‖ * ‖z‖ := by
      calc _ ≤ |inner ℝ z (chrBil G z t z)| + |inner ℝ z (chrBil G z z t)| := abs_add_le _ _
        _ ≤ _ := by linarith
    calc |β| * |inner ℝ z (chrBil G z t z) + inner ℝ z (chrBil G z z t)|
        ≤ |β| * (2 * ρ' * C * ‖t‖ * ‖z‖) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have hZ : β ^ 2 * inner ℝ z (chrBil G z z z) ≤ ρ' * C * (|β| * ‖z‖) ^ 2 := by
    have h := hI z z
    have : inner ℝ z (chrBil G z z z) ≤ ρ' * C * ‖z‖ * ‖z‖ := (le_abs_self _).trans h
    calc β ^ 2 * inner ℝ z (chrBil G z z z) ≤ β ^ 2 * (ρ' * C * ‖z‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by rw [mul_pow, sq_abs]; ring
  set b := |β| * ‖z‖
  have hb2 : b ^ 2 = β ^ 2 * ‖z‖ ^ 2 := by simp only [b]; rw [mul_pow, sq_abs]
  -- AM-GM on the cross term
  have hamgm : 2 * ρ' * C * ‖t‖ * b ≤ κ / 2 * ‖t‖ ^ 2 + 2 * ρ' ^ 2 * C ^ 2 / κ * b ^ 2 := by
    have : 0 ≤ (κ / 2) * (‖t‖ - 2 * ρ' * C / κ * b) ^ 2 := by positivity
    have e : (κ / 2) * (‖t‖ - 2 * ρ' * C / κ * b) ^ 2 =
        κ / 2 * ‖t‖ ^ 2 + 2 * ρ' ^ 2 * C ^ 2 / κ * b ^ 2 - 2 * ρ' * C * ‖t‖ * b := by
      field_simp; ring
    linarith
  have hmain : κ / 2 * ‖v‖ ^ 2 - D * b ^ 2 ≤ sphereForm G z v := by
    rw [hsf, hnorm, ← hb2]
    have := le_abs_self (β * (inner ℝ z (chrBil G z t z) + inner ℝ z (chrBil G z z t)))
    simp only [D]
    linarith [htf, hY, hZ, hamgm, sq_nonneg b]
  -- `b² = ⟪z,v⟫² / ‖z‖² ≤ ⟪z,v⟫² / τlo²`
  have hbz : b ^ 2 = inner ℝ z v ^ 2 / ‖z‖ ^ 2 := by
    rw [hb2]; simp only [β]; field_simp
  have hτz : τlo ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
  have hbτ : D * b ^ 2 ≤ D / τlo ^ 2 * inner ℝ z v ^ 2 := by
    rw [hbz]
    have h' : inner ℝ z v ^ 2 / ‖z‖ ^ 2 ≤ inner ℝ z v ^ 2 / τlo ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hτz
    calc D * (inner ℝ z v ^ 2 / ‖z‖ ^ 2) ≤ D * (inner ℝ z v ^ 2 / τlo ^ 2) :=
          mul_le_mul_of_nonneg_left h' hD
      _ = D / τlo ^ 2 * inner ℝ z v ^ 2 := by ring
  linarith

/-- **The convex extension, full-vector form** (the interface agreed with the chord-window
exit lemma): as `exists_convex_extension`, with the convexity also stated for every vector on
`τlo ≤ ‖z‖ ≤ R + 1`. -/
theorem exists_convex_extension_full {g : Form3D} {R₀ ε c τlo : ℝ} (hτ : 0 < τlo)
    (hR : τlo ≤ R₀) (hε : 0 < ε) (hc : 0 < c) (hsym : ∀ x u w, g x u w = g x w u)
    (hg : MetricNearShell g 0 (R₀ + 3 * ε) c 4) (hconv : SpheresConvexOn g τlo (R₀ + ε)) :
    ∃ R > R₀ + 3 * ε, ∃ G : Form3D, ThinCapDefs3D.SmoothMetric G ∧ ContDiff ℝ 4 G ∧
      (∀ z : E3, ‖z‖ < R₀ + ε / 2 → G z = g z) ∧ (∀ z : E3, R - 1 ≤ ‖z‖ → G z = euclid3D z) ∧
      SpheresConvexFrom G τlo ∧
      (∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ∀ v : E3, inner ℝ z v = 0 →
        κ * ‖v‖ ^ 2 ≤ sphereForm G z v) ∧
      ∃ κ > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R + 1 → ∀ v : E3,
        κ * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v := by
  obtain ⟨R, hR', G, hGS, hG4, hin, hout, hcv, κ, hκ, htan⟩ :=
    exists_convex_extension hτ hR hε hc hsym hg hconv
  exact ⟨R, hR', G, hGS, hG4, hin, hout, hcv, ⟨κ, hκ, htan⟩,
    sphereForm_full_of_tangent (ρ := R + 1) hGS hτ hκ htan⟩

end MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D
