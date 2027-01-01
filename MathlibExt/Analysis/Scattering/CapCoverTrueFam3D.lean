/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AmbientGeoUnit3D
public import MathlibExt.Analysis.Scattering.CapConfineDip3D
public import MathlibExt.Analysis.Scattering.BendPositivity3D
public import MathlibExt.Analysis.Scattering.UnitFamShallow3D
public import MathlibExt.Analysis.Scattering.ShellRestCurved3D

/-!
# Launch-pinned true geodesic families for every curved `C⁴` convex shell metric (`CapSplit.fam`)

Discharges the `ηfam`, `ηfam_pos`, `fam`, and `fam_true` obligations of
`GlobalTensorRigidity3D.CapSplit` for every smooth curved `C⁴` convex metric `G` satisfying the
hypotheses of `GlobalTensorRigidityMetric3D.global_tensor_rigidity_metric`, without assuming
anything about the chart's auxiliary defining function `c.xt` or collar `c.Ucol`.

* `riccati_escape`: a non-negative `C²` function `f` satisfying `f'' + (C₁/2) (f')² ≥ c₀ > 0` on
  `[0, ∞)` is unbounded above (via the integrating factor `g = exp (((C₁ + 1)/2) f)`).
* `dip_lower_geo`: closed-set `sInf` bootstrap of `CapConfineDip3D.dip_lower` along an ambient
  `G`-geodesic, eliminating the `q + p ≠ 0` singularity premise automatically.
* `half_exit_fwd`: unified forward half-exit lemma covering both interior starts (`‖q 0‖ < ρ`) and
  all three boundary-sphere regimes (`‖q 0‖ = ρ`, outward/tangent/inward) via `dip_lower_geo`,
  `riccati_escape`, and `CapConfineDip3D.no_return`.
* `MetricTrueFamData.exists_hasClamp` / `exists_trueFam`: proves `GeneralFamily3D.HasClamp` (and
  hence `LocalInjectivity3D.TrueFam` via `famOfClamp` / `GeneralFamily3D.famG`) on every `ChartAt K`
  of height `c.η ≤ ηfam` for any `ChartClass K` whose metric `K.G` is a `UnitMetric` with convex
  spheres on `[τlo, R₁]`.
* `metricTrueFamData_K₁'`: instantiates `MetricTrueFamData` for the flat witness class
  `TensorChartClassWitness3D.K₁'` (handling non-room margin vectors `m`).
* `capHasClamp_of_curved` / `capTrueFam_of_curved`: produces a class family `Kof` with all exports
  of `ShellRestCurved3D.exists_kof` together with global `UnitMetric` data, `ηfam > 0`, explicit
  `HasClamp` for `ambientGeo`, and `fam` satisfying `CapSplit.fam_true` for every `m : Fin 4 → ℝ`
  and every chart `c : ChartAt (Kof m)`.

No mathematical novelty is claimed; this formalizes the geodesic cap-confinement and exit-time step
of Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology Real
open scoped InnerProductSpace

noncomputable section

local instance instNACGBilCTF :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

local instance instNSBilCTF :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

local instance instNACGTriCTF :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

local instance instNSTriCTF :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

namespace MathlibExt.Analysis.Scattering.CapCoverTrueFam3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 CurveFamily)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D Ψ Φ xc ρc s₀ x₀ uhat region)
open MathlibExt.Analysis.Scattering.CapToEuclid3D (capH isOpen_capH isInvPair_cap Ψ_mem_capH
  chrMap chrMap_apply)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt TrueFam)
open MathlibExt.Analysis.Scattering.GeneralFamily3D (AmbientGeo ExitTimes HasClamp gl gv uvec good
  hasDerivAt_gl continuous_gl hasClamp_of_exits famG trueFam_famG mem_capH_of_height)
open MathlibExt.Analysis.Scattering.UnitFamChr3D (UnitMetric)
open MathlibExt.Analysis.Scattering.AmbientGeoUnit3D (ambientGeo)
open MathlibExt.Analysis.Scattering.CapConfineDip3D (dip_lower quad_ge_of_small_fun no_return)
open MathlibExt.Analysis.Scattering.HessPullback3D (gammaV)
open MathlibExt.Analysis.Scattering.BendPositivity3D (hessG_X hess_compare cap_bounds
  abs_chr_G_le norm_gammaV_le margin ceilGap etaCh etaY lat_le_one)
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)
open MathlibExt.Analysis.Scattering.ShellConvexExtension3D (sphereForm)
open MathlibExt.Analysis.Scattering.UnitFamShallow3D (inner_n_fderiv_launch norm_tan_launch_ge)
open MathlibExt.Analysis.Scattering.ShellLaunchSlopeCap3D (qc qc_pos)

/-! ## Riccati-exponential finite escape -/

section Riccati

/-- **Riccati finite escape.** A non-negative `C²` function `f` on `[0, ∞)` satisfying
`f'' + (C₁ / 2) (f')² ≥ c₀ > 0` (`C₁ ≥ 0`) exceeds any bound `M` at some `T ≥ 0`. -/
theorem riccati_escape {f f' f'' : ℝ → ℝ} {C₁ c₀ M : ℝ} (hC : 0 ≤ C₁) (hc : 0 < c₀)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t, 0 ≤ t → HasDerivAt f' (f'' t) t)
    (hric : ∀ t, 0 ≤ t → c₀ ≤ f'' t + C₁ / 2 * f' t ^ 2) :
    ∃ T, 0 ≤ T ∧ M < f T := by
  set k := (C₁ + 1) / 2 with hk_def
  have hk : 0 < k := by positivity
  set g : ℝ → ℝ := fun t => rexp (k * f t)
  set g' : ℝ → ℝ := fun t => k * f' t * rexp (k * f t)
  have hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => k * f s) (k * f' t) t := (hf t ht).const_mul k
    have h2 := h1.exp
    refine h2.congr_deriv ?_
    simp only [g']; ring
  have hg' : ∀ t, 0 ≤ t →
      HasDerivAt g' (k * (f'' t + k * f' t ^ 2) * rexp (k * f t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => k * f' s) (k * f'' t) t := (hf' t ht).const_mul k
    have h2 : HasDerivAt g (g' t) t := hg t ht
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    simp only [g, g']; ring
  -- `h'(t) := g'(t) - g'(0) - k c₀ t` is nondecreasing on `[0, ∞)` with `h'(0) = 0`
  set h' : ℝ → ℝ := fun t => g' t - g' 0 - k * c₀ * t
  have hh'_deriv : ∀ t, 0 ≤ t →
      HasDerivAt h' (k * (f'' t + k * f' t ^ 2) * rexp (k * f t) - k * c₀) t := by
    intro t ht
    have h1 := ((hg' t ht).sub_const (g' 0)).sub ((hasDerivAt_id t).const_mul (k * c₀))
    refine h1.congr_deriv ?_; ring
  have hh'_nn : ∀ t, 0 ≤ t → 0 ≤ h' t := by
    have hmono : MonotoneOn h' (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun t ht => (hh'_deriv t ht).continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hh'_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        rw [(hh'_deriv t (le_of_lt ht)).deriv]
        have hfk : 1 ≤ rexp (k * f t) := one_le_exp (mul_nonneg hk.le (hf0 t (le_of_lt ht)))
        have h1 : c₀ ≤ f'' t + k * f' t ^ 2 := by
          have := hric t (le_of_lt ht)
          have hle : C₁ / 2 ≤ k := by rw [hk_def]; linarith
          nlinarith [sq_nonneg (f' t)]
        have h2 : c₀ ≤ (f'' t + k * f' t ^ 2) * rexp (k * f t) := by nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 hk.le
        linarith
    intro t ht
    have h0 : h' 0 = 0 := by simp [h']
    rw [← h0]
    exact hmono (le_refl 0) ht ht
  -- `h(t) := g(t) - g(0) - g'(0) t - (k c₀ / 2) t²` is nondecreasing on `[0, ∞)` with `h(0) = 0`
  set h : ℝ → ℝ := fun t => g t - g 0 - g' 0 * t - k * c₀ / 2 * t ^ 2
  have hh_deriv : ∀ t, 0 ≤ t → HasDerivAt h (h' t) t := by
    intro t ht
    have h1 := (((hg t ht).sub_const (g 0)).sub
      ((hasDerivAt_id t).const_mul (g' 0))).sub ((hasDerivAt_pow 2 t).const_mul (k * c₀ / 2))
    refine h1.congr_deriv ?_
    simp only [h']; ring
  have hh_nn : ∀ t, 0 ≤ t → 0 ≤ h t := by
    have hmono : MonotoneOn h (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hh_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        rw [(hh_deriv t (le_of_lt ht)).deriv]
        exact hh'_nn t (le_of_lt ht)
    intro t ht
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hmono (le_refl 0) ht ht
  -- Pick `T ≥ 1` large enough that `g 0 + g' 0 * T + (k c₀ / 2) * T² > exp (k * max M 0)`
  set B := rexp (k * max M 0) + |g' 0| + 1
  set T := max 1 (2 * B / (k * c₀))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := by linarith
  have hTB : 2 * B / (k * c₀) ≤ T := le_max_right _ _
  have hkc : 0 < k * c₀ := mul_pos hk hc
  have hquad : B ≤ k * c₀ / 2 * T := by
    have h1 := (div_le_iff₀ hkc).1 hTB
    linarith
  have hlin : rexp (k * max M 0) + 1 ≤ k * c₀ / 2 * T + g' 0 := by
    have hg'le : -|g' 0| ≤ g' 0 := neg_abs_le _
    linarith [hquad]
  have hmul : rexp (k * max M 0) + 1 ≤ T * (k * c₀ / 2 * T + g' 0) := by
    have hpos : 0 < rexp (k * max M 0) + 1 := by positivity
    nlinarith
  have hgT : rexp (k * max M 0) < rexp (k * f T) := by
    have h0 := hh_nn T hT0
    have hg0 : 0 < g 0 := exp_pos _
    have hrew : g T = h T + g 0 + T * (k * c₀ / 2 * T + g' 0) := by simp only [h]; ring
    change rexp (k * max M 0) < g T
    linarith
  have hklt : k * max M 0 < k * f T := exp_lt_exp.1 hgT
  have hfT : max M 0 < f T := lt_of_mul_lt_mul_left hklt hk.le
  exact ⟨T, hT0, (le_max_left M 0).trans_lt hfT⟩

end Riccati

/-! ## Geodesic derivatives of `X = ‖q + p‖ - s₀` and safe-bootstrap dip lemma -/

section GeoDip

lemma chrMap_eq_gammaV (G : Form3D) (z a b : E3) : chrMap G z a b = gammaV G z a b := by
  rw [chrMap_apply, gammaV]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_smul]

lemma hasDerivAt_norm_shift_geo {q : ℝ → E3} {v : E3} {p : E3} {t : ℝ}
    (hq : HasDerivAt q v t) (hne : q t + p ≠ 0) :
    HasDerivAt (fun s => ‖q s + p‖) (inner ℝ (q t + p) v / ‖q t + p‖) t := by
  have h1 : HasDerivAt (fun s => ‖q s + p‖ ^ 2) (2 * inner ℝ (q t + p) v) t :=
    (hq.add_const p).norm_sq
  have hpos : 0 < ‖q t + p‖ ^ 2 := by positivity
  have h2 := h1.sqrt hpos.ne'
  have hfun : (fun s => ‖q s + p‖) = fun s => √(‖q s + p‖ ^ 2) := by
    funext s; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  refine h2.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  field_simp

lemma hasDerivAt_X_geo {q : ℝ → E3} {v : E3} {p : E3} {s₀ t : ℝ}
    (hq : HasDerivAt q v t) (hne : q t + p ≠ 0) :
    HasDerivAt (fun s => ‖q s + p‖ - s₀) (inner ℝ (q t + p) v / ‖q t + p‖) t :=
  (hasDerivAt_norm_shift_geo hq hne).sub_const s₀

lemma hasDerivAt_X'_geo {G : Form3D} {q v : ℝ → E3} {p : E3} {s₀ t : ℝ}
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-chrMap G (q t) (v t) (v t)) t) (hne : q t + p ≠ 0) :
    HasDerivAt (fun s => inner ℝ (q s + p) (v s) / ‖q s + p‖)
      (hessG G (fun x => ‖x + p‖ - s₀) (q t) (v t) (v t)) t := by
  have hn : 0 < ‖q t + p‖ := norm_pos_iff.2 hne
  have hnum : HasDerivAt (fun s => inner ℝ (q s + p) (v s))
      (inner ℝ (v t) (v t) + inner ℝ (q t + p) (-chrMap G (q t) (v t) (v t))) t := by
    have h := (hq.add_const p).inner ℝ hv
    simpa [add_comm] using h
  have hden := hasDerivAt_norm_shift_geo hq hne
  have hdiv := hnum.div hden hn.ne'
  refine hdiv.congr_deriv ?_
  rw [hessG_X G p s₀ hne, ← chrMap_eq_gammaV, inner_neg_right]
  field_simp
  ring

/-- **Safe-bootstrap dip lemma along an ambient `G`-geodesic.** Eliminates the `q s + p ≠ 0`
singularity premise on `[0, T]` via a closed-set `sInf` argument. -/
theorem dip_lower_geo {G : Form3D} {q v : ℝ → E3} {p : E3} {s₀ T m δ Xmax : ℝ}
    (hs₀ : 0 < s₀) (hm : 0 < m) (hδ0 : 0 < δ)
    (hq : ∀ s, HasDerivAt q (v s) s)
    (hv : ∀ s, HasDerivAt v (-chrMap G (q s) (v s) (v s)) s)
    (hX0 : 0 < ‖q 0 + p‖ - s₀)
    (hS : (inner ℝ (q 0 + p) (v 0) / ‖q 0 + p‖) ^ 2 < 2 * m * (‖q 0 + p‖ - s₀))
    (hmax : ∀ s ∈ Icc 0 T, ‖q s + p‖ - s₀ ≤ Xmax)
    (hδ : 2 * m * Xmax ≤ δ ^ 2)
    (hbend : ∀ s ∈ Icc 0 T, 0 < ‖q s + p‖ - s₀ →
      -δ < inner ℝ (q s + p) (v s) / ‖q s + p‖ →
      inner ℝ (q s + p) (v s) / ‖q s + p‖ < 0 →
      m ≤ hessG G (fun x => ‖x + p‖ - s₀) (q s) (v s) (v s)) :
    ∀ s ∈ Icc 0 T,
      (‖q 0 + p‖ - s₀) - (inner ℝ (q 0 + p) (v 0) / ‖q 0 + p‖) ^ 2 / (2 * m) ≤
        ‖q s + p‖ - s₀ := by
  set X : ℝ → ℝ := fun s => ‖q s + p‖ - s₀
  set X' : ℝ → ℝ := fun s => inner ℝ (q s + p) (v s) / ‖q s + p‖
  set X'' : ℝ → ℝ := fun s => hessG G (fun x => ‖x + p‖ - s₀) (q s) (v s) (v s)
  set L := X 0 - X' 0 ^ 2 / (2 * m) with hL_def
  have hL : 0 < L := by
    simp only [hL_def, X, X']
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  have hcX : Continuous X :=
    ((continuous_iff_continuousAt.2 fun s => (hq s).continuousAt).add continuous_const).norm.sub
      continuous_const
  -- First show `L / 2 < X s` on `[0, T]`, guaranteeing `q s + p ≠ 0` everywhere on `[0, T]`
  have hsafe : ∀ s ∈ Icc 0 T, q s + p ≠ 0 := by
    by_contra hbad
    push Not at hbad
    set S := Icc 0 T ∩ {s | X s ≤ L / 2}
    have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le hcX continuous_const)
    have hSn : S.Nonempty := by
      obtain ⟨s, hs, h0⟩ := hbad
      refine ⟨s, hs, ?_⟩
      change X s ≤ L / 2
      simp only [X, h0, norm_zero, zero_sub]
      linarith
    have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set t₀ := sInf S
    have ht₀S : t₀ ∈ S := hSc.csInf_mem hSn hSb
    have ht₀le : X t₀ ≤ L / 2 := ht₀S.2
    have hX0L : L ≤ X 0 := by
      have : 0 ≤ X' 0 ^ 2 / (2 * m) := by positivity
      linarith [hL_def]
    have ht₀0 : 0 < t₀ := lt_of_le_of_ne ht₀S.1.1 fun h => by
      rw [← h] at ht₀le; linarith
    have hgt : ∀ s ∈ Ico 0 t₀, L / 2 < X s := by
      intro s hs
      by_contra hle
      push Not at hle
      exact (not_le.2 hs.2) (csInf_le hSb ⟨⟨hs.1, hs.2.le.trans ht₀S.1.2⟩, hle⟩)
    have hge : ∀ s ∈ Icc 0 t₀, L / 2 ≤ X s := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ge_of_tendsto (hcX.continuousAt.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsLT ht₀0] with u hu; exact (hgt u ⟨hu.1.le, hu.2⟩).le)
      · exact (hgt s ⟨hs.1, hlt⟩).le
    have hne : ∀ s ∈ Icc 0 t₀, q s + p ≠ 0 := by
      intro s hs
      have h1 : 0 < ‖q s + p‖ := by have := hge s hs; simp only [X] at this; linarith
      exact norm_pos_iff.1 h1
    have hdip := dip_lower (X := X) (X' := X') (X'' := X'') (T := t₀) hm hδ0
      (fun s hs => hasDerivAt_X_geo (hq s) (hne s hs))
      (fun s hs => hasDerivAt_X'_geo (hq s) (hv s) (hne s hs))
      rfl rfl hS
      (fun s hs => hmax s ⟨hs.1, hs.2.trans ht₀S.1.2⟩) hδ
      (fun s hs => hbend s ⟨hs.1, hs.2.trans ht₀S.1.2⟩)
    have hcontr := hdip t₀ ⟨ht₀0.le, le_rfl⟩
    linarith [ht₀le, hL_def]
  exact dip_lower (X := X) (X' := X') (X'' := X'') (T := T) hm hδ0
    (fun s hs => hasDerivAt_X_geo (hq s) (hsafe s hs))
    (fun s hs => hasDerivAt_X'_geo (hq s) (hv s) (hsafe s hs))
    rfl rfl hS hmax hδ hbend

end GeoDip

/-! ## Unified forward half-exit lemma -/

section HalfExit

/-- **Unified forward half-exit lemma.** For any `G`-geodesic `(q, v)` starting at `‖q 0‖ ≤ ρ`
above the cap floor (`0 < ‖q 0 + p‖ - s₀`), under dip confinement inside `‖y‖ ≤ ρ` and strict
sphere convexity `hfull` on `τlo ≤ ‖y‖ ≤ R₁`, there exist `b ≥ 0` and `ε > 0` such that
`q` stays in `{‖y‖ ≤ ρ, ‖y + p‖ > s₀}` on `[0, b]` and satisfies `ρ ≤ ‖q t‖` on `[b, b + ε]`. -/
theorem half_exit_fwd {G : Form3D} {q v : ℝ → E3} {p : E3} {s₀ ρ R₁ τlo m δ Xmax κf C₁ v₀ : ℝ}
    (hs₀ : 0 < s₀) (hm : 0 < m) (hδ0 : 0 < δ) (hκf : 0 < κf) (hC₁ : 0 ≤ C₁) (hv₀ : 0 < v₀)
    (hρR : ρ < R₁) (hτs : τlo ≤ s₀ - ‖p‖) (hτρ : τlo ≤ ρ)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt v (-chrMap G (q t) (v t) (v t)) t)
    (hspd : ∀ t, v₀ ≤ ‖v t‖)
    (hq0 : ‖q 0‖ ≤ ρ) (hX0 : 0 < ‖q 0 + p‖ - s₀)
    (hS : (inner ℝ (q 0 + p) (v 0) / ‖q 0 + p‖) ^ 2 < 2 * m * (‖q 0 + p‖ - s₀))
    (hmax : ∀ t, ‖q t‖ ≤ ρ → ‖q t + p‖ - s₀ ≤ Xmax)
    (hδ : 2 * m * Xmax ≤ δ ^ 2)
    (hbend : ∀ t, ‖q t‖ ≤ ρ → 0 < ‖q t + p‖ - s₀ →
      -δ < inner ℝ (q t + p) (v t) / ‖q t + p‖ →
      inner ℝ (q t + p) (v t) / ‖q t + p‖ < 0 →
      m ≤ hessG G (fun x => ‖x + p‖ - s₀) (q t) (v t) (v t))
    (hfull : ∀ z, τlo ≤ ‖z‖ → ‖z‖ ≤ R₁ → ∀ w,
      κf * ‖w‖ ^ 2 - C₁ * inner ℝ z w ^ 2 ≤ sphereForm G z w) :
    ∃ b ≥ 0, ∃ ε > 0,
      (∀ t ∈ Icc 0 b, ‖q t‖ ≤ ρ ∧ 0 < ‖q t + p‖ - s₀) ∧
      (∀ t ∈ Icc b (b + ε), ρ ≤ ‖q t‖) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hq0
  have hcqn : Continuous fun t => ‖q t‖ :=
    (continuous_iff_continuousAt.2 fun t => (hq t).continuousAt).norm
  set f : ℝ → ℝ := fun t => ‖q t‖ ^ 2
  set f' : ℝ → ℝ := fun t => 2 * inner ℝ (q t) (v t)
  set f'' : ℝ → ℝ := fun t => 2 * sphereForm G (q t) (v t)
  have hf : ∀ t, HasDerivAt f (f' t) t := fun t => (hq t).norm_sq
  have hf' : ∀ t, HasDerivAt f' (f'' t) t := by
    intro t
    have h1 := ((hq t).inner ℝ (hv t)).const_mul 2
    refine h1.congr_deriv ?_
    simp only [f'', sphereForm, real_inner_self_eq_norm_sq, inner_neg_right]
    have : chrMap G (q t) (v t) (v t) = ShellGlobalChart3D.chrBil G (q t) (v t) (v t) := rfl
    rw [this]; ring
  have hric_pt : ∀ t, τlo ≤ ‖q t‖ → ‖q t‖ ≤ R₁ →
      2 * κf * v₀ ^ 2 ≤ f'' t + C₁ / 2 * f' t ^ 2 := by
    intro t h1 h2
    have hsf := hfull (q t) h1 h2 (v t)
    have hv2 : v₀ ^ 2 ≤ ‖v t‖ ^ 2 := pow_le_pow_left₀ hv₀.le (hspd t) 2
    simp only [f'', f']
    nlinarith
  -- Case 1: started on the sphere `‖q 0‖ = ρ` pointing outward or tangent (`0 ≤ f' 0`)
  by_cases hbdry : ‖q 0‖ = ρ ∧ 0 ≤ inner ℝ (q 0) (v 0)
  · rcases eq_or_lt_of_le hbdry.2 with htan | hout
    · -- Tangent (`f' 0 = 0`, `f'' 0 > 0`): `f' > 0` on `(0, ε]` so `f` increases on `[0, ε]`
      have hf'0 : f' 0 = 0 := by simp [f', ← htan]
      have hf''0 : 0 < f'' 0 := by
        have h1 := hric_pt 0 (by linarith [hbdry.1]) (by linarith [hbdry.1])
        rw [hf'0] at h1
        nlinarith [mul_pos hκf (sq_pos_of_pos hv₀)]
      have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f' t := by
        have hlim : Tendsto (slope f' 0) (𝓝[>] 0) (𝓝 (f'' 0)) :=
          (hasDerivAt_iff_tendsto_slope.1 (hf' 0)).mono_left (nhdsGT_le_nhdsNE 0)
        filter_upwards [hlim.eventually (Ioi_mem_nhds hf''0), self_mem_nhdsWithin] with t ht ht0
        rw [slope_def_field, hf'0, sub_zero, sub_zero, div_pos_iff_of_pos_right ht0] at ht
        exact ht
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hpos
      obtain ⟨ε, hε, hεp⟩ := hpos
      refine ⟨0, le_rfl, ε / 2, by positivity, ?_, ?_⟩
      · intro t ht
        obtain rfl : t = 0 := le_antisymm ht.2 ht.1
        exact ⟨hq0, hX0⟩
      · have hmono : MonotoneOn f (Icc 0 (ε / 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun t _ => (hf t).continuousAt.continuousWithinAt)
            (fun t _ => (hf t).differentiableAt.differentiableWithinAt) ?_
          rw [interior_Icc]
          intro t ht
          rw [(hf t).deriv]
          have hdt : t ∈ Metric.ball (0 : ℝ) ε := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
          exact (hεp ⟨hdt, ht.1⟩).le
        intro t ht
        have hfge : ρ ^ 2 ≤ ‖q t‖ ^ 2 := by
          have := hmono ⟨le_rfl, by linarith⟩ ⟨ht.1, by linarith [ht.2]⟩ ht.1
          simpa [f, hbdry.1] using this
        nlinarith [norm_nonneg (q t)]
    · -- Strictly outward (`f' 0 > 0`): `f > ρ²` on `(0, ε]`
      have hf'0 : 0 < f' 0 := by simp only [f']; linarith
      have hlim : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 (f' 0)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hf 0)).mono_left (nhdsGT_le_nhdsNE 0)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
        filter_upwards [hlim.eventually (Ioi_mem_nhds hf'0), self_mem_nhdsWithin] with t ht ht0
        rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right ht0] at ht
        linarith
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨ε, hε, hεp⟩ := hev
      refine ⟨0, le_rfl, ε / 2, by positivity, ?_, ?_⟩
      · intro t ht
        obtain rfl : t = 0 := le_antisymm ht.2 ht.1
        exact ⟨hq0, hX0⟩
      · intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · exact hbdry.1.ge
        · have hdt : t ∈ Metric.ball (0 : ℝ) ε := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith [ht.2]
          have hlt : f 0 < f t := hεp ⟨hdt, ht0⟩
          simp only [f, hbdry.1] at hlt
          nlinarith [norm_nonneg (q t)]
  -- Case 2: enters the open ball `‖q t‖ < ρ` on some `(0, s_in]`
  have hin : ∃ s_in > 0, ∀ t ∈ Ioc 0 s_in, ‖q t‖ < ρ := by
    rcases eq_or_lt_of_le hq0 with heq | hlt
    · have hneg : f' 0 < 0 := by
        have : inner ℝ (q 0) (v 0) < 0 := by
          by_contra h; exact hbdry ⟨heq, not_lt.1 h⟩
        simp only [f']; linarith
      have hlim : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 (f' 0)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hf 0)).mono_left (nhdsGT_le_nhdsNE 0)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
        filter_upwards [hlim.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with t ht ht0
        rw [slope_def_field, sub_zero, div_neg_iff] at ht
        rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith [Set.mem_Ioi.1 ht0]
        · linarith
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨s, hs, hsp⟩ := hev
      refine ⟨s / 2, by positivity, fun t ht => ?_⟩
      have hdt : t ∈ Metric.ball (0 : ℝ) s := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
      have hft : f t < f 0 := hsp ⟨hdt, ht.1⟩
      simp only [f, heq] at hft
      nlinarith [norm_nonneg (q t)]
    · have hmem : {t | ‖q t‖ < ρ} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_lt hcqn continuous_const).mem_nhds hlt
      rw [Metric.mem_nhds_iff] at hmem
      obtain ⟨s, hs, hsp⟩ := hmem
      refine ⟨s / 2, by positivity, fun t ht => hsp ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
  obtain ⟨s_in, hs_in, hlt_in⟩ := hin
  set Z := Ici s_in ∩ {t | ρ ≤ ‖q t‖}
  have hZc : IsClosed Z := isClosed_Ici.inter (isClosed_le continuous_const hcqn)
  have hZb : BddBelow Z := ⟨s_in, fun t ht => ht.1⟩
  have hL : 0 < (‖q 0 + p‖ - s₀) - (inner ℝ (q 0 + p) (v 0) / ‖q 0 + p‖) ^ 2 / (2 * m) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hZn : Z.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ t, 0 ≤ t → ‖q t‖ ≤ ρ := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | ht0
      · exact hq0
      · rcases le_or_gt t s_in with hle | hgt
        · exact (hlt_in t ⟨ht0, hle⟩).le
        · by_contra hge
          have : t ∈ Z := ⟨hgt.le, not_le.1 hge |>.le⟩
          rw [hemp] at this; exact this
    have hlow : ∀ t, 0 ≤ t → τlo ≤ ‖q t‖ := by
      intro t ht
      have hdip := dip_lower_geo hs₀ hm hδ0 hq hv hX0 hS
        (fun s hs => hmax s (hall s hs.1)) hδ
        (fun s hs => hbend s (hall s hs.1)) t ⟨ht, le_rfl⟩
      have htri : ‖q t + p‖ ≤ ‖q t‖ + ‖p‖ := norm_add_le _ _
      linarith
    obtain ⟨T, hT0, hTlt⟩ := riccati_escape (f := f) (f' := f') (f'' := f'') hC₁
      (show 0 < 2 * κf * v₀ ^ 2 by positivity)
      (fun t _ => sq_nonneg _) (fun t _ => hf t) (fun t _ => hf' t)
      (fun t ht => hric_pt t (hlow t ht) ((hall t ht).trans hρR.le)) (M := ρ ^ 2)
    have := hall T hT0
    nlinarith [norm_nonneg (q T)]
  set b := sInf Z
  have hbZ : b ∈ Z := hZc.csInf_mem hZn hZb
  have hb0 : 0 < b := hs_in.trans_le hbZ.1
  have hbefore : ∀ t ∈ Ioo 0 b, ‖q t‖ < ρ := by
    intro t ht
    rcases le_or_gt t s_in with hle | hgt
    · exact hlt_in t ⟨ht.1, hle⟩
    · by_contra hge
      exact (not_le.2 ht.2) (csInf_le hZb ⟨hgt.le, not_lt.1 hge⟩)
  have hbρ : ‖q b‖ = ρ := by
    refine le_antisymm ?_ hbZ.2
    exact le_of_tendsto (hcqn.continuousAt.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT hb0] with t ht; exact (hbefore t ht).le)
  have hleρ : ∀ t ∈ Icc 0 b, ‖q t‖ ≤ ρ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hq0
    · rcases eq_or_lt_of_le ht.2 with rfl | htb
      · exact hbρ.le
      · exact (hbefore t ⟨ht0, htb⟩).le
  have hdipb := dip_lower_geo hs₀ hm hδ0 hq hv hX0 hS
    (fun s hs => hmax s (hleρ s hs)) hδ (fun s hs => hbend s (hleρ s hs))
  -- Choose `ε > 0` so `‖q t‖ ≤ R₁` on `[b, b + ε]`, then `no_return` keeps `ρ ≤ ‖q t‖` there
  have hRmem : {t | ‖q t‖ < R₁} ∈ 𝓝 b :=
    (isOpen_lt hcqn continuous_const).mem_nhds (show ‖q b‖ < R₁ by rwa [hbρ])
  rw [Metric.mem_nhds_iff] at hRmem
  obtain ⟨ε, hε, hεR⟩ := hRmem
  have hno : ∀ t ∈ Icc b (b + ε / 2), ρ ^ 2 ≤ f t := by
    refine no_return (f := f) (f' := f') (f'' := f'') (a := 0) (b := b) (T := b + ε / 2)
      (c := ρ ^ 2) (fun t _ => hf t) (fun t _ => hf' t) ?_ hb0
      (fun t ht => by
        simp only [f]
        exact pow_lt_pow_left₀ (hbefore t ht) (norm_nonneg _) two_ne_zero)
      (by simp only [f, hbρ, le_rfl])
    intro t ht hft hf't
    have hdt : dist t b < ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2]
    have htR : ‖q t‖ ≤ R₁ := (hεR hdt).le
    have htρ : ρ ≤ ‖q t‖ := by
      simp only [f, hbρ] at hft; nlinarith [norm_nonneg (q t)]
    have h1 := hric_pt t (hτρ.trans htρ) htR
    rw [hf't] at h1
    nlinarith [mul_pos hκf (sq_pos_of_pos hv₀)]
  refine ⟨b, hb0.le, ε / 2, by positivity, fun t ht => ⟨hleρ t ht, by linarith [hdipb t ht]⟩,
    fun t ht => ?_⟩
  have := hno t ht
  simp only [f] at this
  nlinarith [norm_nonneg (q t)]

end HalfExit

/-! ## `MetricTrueFamData`: `TrueFam` for every class chart below `ηfam` -/

section MetricClass

/-- Global metric and sphere-convexity data for a `LocalInjectivity3D.ChartClass` `K` (independent
of any chart's auxiliary `c.xt` or `c.Ucol`). -/
structure MetricTrueFamData (K : ChartClass) where
  Rrest : ℝ
  cG : ℝ
  hUM : UnitMetric K.G Rrest cG
  hG4 : ContDiff ℝ 4 K.G
  τlo : ℝ
  R₁ : ℝ
  κh : ℝ
  κf : ℝ
  C₁ : ℝ
  hτlo : 0 < τlo
  hτrlo : τlo < K.rlo
  hrhiR₁ : K.rhi < R₁
  hκh : 0 < κh
  hκf : 0 < κf
  hC₁ : 0 ≤ C₁
  hceil : K.dhi / ((1 + K.dhi) * K.rlo) < κh
  hhess : ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R₁ → ∀ v : E3, inner ℝ z v = 0 →
    κh * ‖v‖ ^ 2 ≤ hessG K.G (fun y => ‖y‖) z v v
  hfull : ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R₁ → ∀ v : E3,
    κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm K.G z v

lemma exists_global_upper_and_chr {G : Form3D} {Rrest cG : ℝ} (hUM : UnitMetric G Rrest cG)
    (hG4 : ContDiff ℝ 4 G) :
    ∃ B > 0, ∃ CΓ ≥ 0,
      (∀ z v, G z v v ≤ B * ‖v‖ ^ 2) ∧
      (∀ z a b, ‖gammaV G z a b‖ ≤ CΓ * ‖a‖ * ‖b‖) := by
  set R₂ := max Rrest 0 + 1
  obtain ⟨B₀, hB₀_pos, hB₀⟩ :=
    ShellClassBridge3D.exists_c4_bound hG4 (isCompact_closedBall (0 : E3) R₂)
  set B := max B₀ 1 + 1
  have hB : 0 < B := by positivity
  set CΓ := 243 / 2 * (B / cG)
  have hCΓ : 0 ≤ CΓ := by have := hUM.cG_pos; positivity
  refine ⟨B, hB, CΓ, hCΓ, ?_, ?_⟩
  · intro z v
    by_cases hz : ‖z‖ ≤ R₂
    · have h0 : ‖G z‖ ≤ B₀ := by
        have := hB₀ z (by simpa using hz) 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero] at this
      calc G z v v ≤ ‖G z v v‖ := Real.le_norm_self _
        _ ≤ ‖G z v‖ * ‖v‖ := (G z v).le_opNorm v
        _ ≤ ‖G z‖ * ‖v‖ * ‖v‖ := by gcongr; exact (G z).le_opNorm v
        _ ≤ B * ‖v‖ ^ 2 := by
            have : B₀ ≤ B := by simp only [B]; linarith [le_max_left B₀ 1]
            nlinarith [sq_nonneg ‖v‖]
    · have hrest : Rrest ≤ ‖z‖ := by
        have := not_le.1 hz; linarith [le_max_left Rrest 0]
      rw [hUM.rest z hrest, real_inner_self_eq_norm_sq]
      have : 1 ≤ B := by simp only [B]; linarith [le_max_right B₀ 1]
      nlinarith [sq_nonneg ‖v‖]
  · intro z a b
    by_cases hz : ‖z‖ ≤ R₂
    · have h1 : ‖fderiv ℝ G z‖ ≤ B₀ := by
        have := hB₀ z (by simpa using hz) 1 (by norm_num)
        rwa [norm_iteratedFDeriv_one] at this
      have hG1 : ∀ v x y, |fderiv ℝ G z v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖ := by
        intro v x y
        rw [← Real.norm_eq_abs]
        have hB₀B : B₀ ≤ B := by simp only [B]; linarith [le_max_left B₀ 1]
        calc ‖fderiv ℝ G z v x y‖ ≤ ‖fderiv ℝ G z v x‖ * ‖y‖ := (fderiv ℝ G z v x).le_opNorm y
          _ ≤ ‖fderiv ℝ G z v‖ * ‖x‖ * ‖y‖ := by gcongr; exact (fderiv ℝ G z v).le_opNorm x
          _ ≤ ‖fderiv ℝ G z‖ * ‖v‖ * ‖x‖ * ‖y‖ := by gcongr; exact (fderiv ℝ G z).le_opNorm v
          _ ≤ B * ‖v‖ * ‖x‖ * ‖y‖ := by gcongr; exact h1.trans hB₀B
      have h := norm_gammaV_le (abs_chr_G_le hUM.cG_pos hB.le hG1 (hUM.coercive z)) a b
      have heq : 27 * (3 * (cG⁻¹ * (3 / 2 * B))) = CΓ := by simp only [CΓ]; field_simp; ring
      rwa [heq] at h
    · have hrest : Rrest + 1 ≤ ‖z‖ := by
        have := not_le.1 hz; linarith [le_max_left Rrest 0]
      have h0 : UnitFamChr3D.chrB G z = 0 := hUM.chrB_eq_zero hrest
      have hg0 : gammaV G z a b = 0 := by
        rw [← chrMap_eq_gammaV]
        change UnitFamChr3D.chrB G z a b = 0
        rw [h0]; simp
      rw [hg0, norm_zero]
      positivity

lemma norm_ge_sub_proj {n v : E3} (hn : ‖n‖ = 1) : ‖v - inner ℝ n v • n‖ ≤ ‖v‖ := by
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hsq : ‖v - inner ℝ n v • n‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ n v ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right, real_inner_comm]
    ring
  have : ‖v - inner ℝ n v • n‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [hsq]; nlinarith [sq_nonneg (inner ℝ n v)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma ambientGeo_energy_const {G : Form3D} {Rrest cG : ℝ} (hUM : UnitMetric G Rrest cG)
    (p u : E3) (t : ℝ) :
    G ((ambientGeo hUM).Y p u t) ((ambientGeo hUM).Yd p u t) ((ambientGeo hUM).Yd p u t) =
      G p u u := by
  by_cases hu : u = 0
  · simp [ambientGeo, hu]
  · simp only [ambientGeo, hu, ↓reduceIte, map_smul, smul_apply, smul_eq_mul]
    rw [hUM.energy_const]
    have hE : 0 < G p u u := hUM.pos p u hu
    have hs : 0 < AmbientGeoUnit3D.spd (G := G) p u := AmbientGeoUnit3D.spd_pos hUM hu
    simp only [AmbientGeoUnit3D.unitLaunch, map_smul, smul_apply, smul_eq_mul]
    have : AmbientGeoUnit3D.spd (G := G) p u * (AmbientGeoUnit3D.spd (G := G) p u)⁻¹ = 1 :=
      mul_inv_cancel₀ hs.ne'
    calc AmbientGeoUnit3D.spd (G := G) p u *
          (AmbientGeoUnit3D.spd (G := G) p u *
            ((AmbientGeoUnit3D.spd (G := G) p u)⁻¹ *
              ((AmbientGeoUnit3D.spd (G := G) p u)⁻¹ * G p u u)))
        = (AmbientGeoUnit3D.spd (G := G) p u * (AmbientGeoUnit3D.spd (G := G) p u)⁻¹) ^ 2 *
            G p u u := by ring
      _ = G p u u := by rw [this]; ring

lemma xc_Φ_eq {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ} (hs : 0 < s₀ r d η) {q : E3}
    (hq : q ∈ capH O r d) :
    xc r d η (Φ O r d η q) = ‖q + d • x₀ O r‖ - s₀ r d η := by
  have h1 := PolarCapScatChart3D.xc_eq (O := O) hs (Φ O r d η q)
  rw [(isInvPair_cap hs).right q hq] at h1
  simp only [s₀] at h1 ⊢
  linarith

lemma hessG_X_le {G : Form3D} {p : E3} {s CΓ smin : ℝ} (hs : 0 < smin)
    {z : E3} (hzp : smin ≤ ‖z + p‖) (hΓ : ∀ a b, ‖gammaV G z a b‖ ≤ CΓ * ‖a‖ * ‖b‖) (a b : E3) :
    |hessG G (fun x => ‖x + p‖ - s) z a b| ≤ (2 / smin + CΓ) * ‖a‖ * ‖b‖ := by
  have hne : z + p ≠ 0 := norm_pos_iff.1 (hs.trans_le hzp)
  have hpos : 0 < ‖z + p‖ := hs.trans_le hzp
  rw [hessG_X G p s hne]
  have h1 : |inner ℝ a b| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
  have h2 : |inner ℝ (z + p) a * inner ℝ (z + p) b / ‖z + p‖ ^ 2| ≤ ‖a‖ * ‖b‖ := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖z + p‖)]
    have ha := abs_real_inner_le_norm (z + p) a
    have hb := abs_real_inner_le_norm (z + p) b
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    calc |inner ℝ (z + p) a| * |inner ℝ (z + p) b|
        ≤ (‖z + p‖ * ‖a‖) * (‖z + p‖ * ‖b‖) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = ‖a‖ * ‖b‖ * ‖z + p‖ ^ 2 := by ring
  have h3 : |inner ℝ (z + p) (gammaV G z a b) / ‖z + p‖| ≤ CΓ * ‖a‖ * ‖b‖ := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |inner ℝ (z + p) (gammaV G z a b)|
        ≤ ‖z + p‖ * ‖gammaV G z a b‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z + p‖ * (CΓ * ‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left (hΓ a b) hpos.le
      _ = CΓ * ‖a‖ * ‖b‖ * ‖z + p‖ := by ring
  have h4 : |(inner ℝ a b - inner ℝ (z + p) a * inner ℝ (z + p) b / ‖z + p‖ ^ 2) / ‖z + p‖| ≤
      2 / smin * ‖a‖ * ‖b‖ := by
    rw [abs_div, abs_of_pos hpos]
    have hnum : |inner ℝ a b - inner ℝ (z + p) a * inner ℝ (z + p) b / ‖z + p‖ ^ 2| ≤
        2 * (‖a‖ * ‖b‖) := by
      have := abs_sub (inner ℝ a b) (inner ℝ (z + p) a * inner ℝ (z + p) b / ‖z + p‖ ^ 2)
      linarith
    calc _ ≤ 2 * (‖a‖ * ‖b‖) / ‖z + p‖ := div_le_div_of_nonneg_right hnum hpos.le
      _ ≤ 2 * (‖a‖ * ‖b‖) / smin := div_le_div_of_nonneg_left (by positivity) hs hzp
      _ = 2 / smin * ‖a‖ * ‖b‖ := by ring
  have := abs_sub ((inner ℝ a b - inner ℝ (z + p) a * inner ℝ (z + p) b / ‖z + p‖ ^ 2) / ‖z + p‖)
    (inner ℝ (z + p) (gammaV G z a b) / ‖z + p‖)
  linarith

lemma hessG_X_exp (G : Form3D) (p : E3) (s : ℝ) {z : E3} (hz : z + p ≠ 0) (n v : E3) (α : ℝ) :
    hessG G (fun x => ‖x + p‖ - s) z (v + α • n) (v + α • n) =
      hessG G (fun x => ‖x + p‖ - s) z v v +
      α * hessG G (fun x => ‖x + p‖ - s) z v n +
      α * hessG G (fun x => ‖x + p‖ - s) z n v +
      α ^ 2 * hessG G (fun x => ‖x + p‖ - s) z n n := by
  simp only [hessG_X G p s hz, ← chrMap_eq_gammaV, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, map_add, map_smul, add_apply, smul_apply,
    RCLike.conj_to_real]
  ring

private lemma exitTimes_of_lt_zero {K : ChartClass} (c : ChartAt K) (A : AmbientGeo c.G)
    {z : E3} {lam θ : ℝ} (hxneg : xc c.rr c.d c.η z < 0) : ExitTimes c A z lam θ := by
  set p := c.d • x₀ c.O c.rr
  set s0 := s₀ c.rr c.d c.η
  have hs0 : 0 < s0 := c.s₀_pos
  have hq0 : gl c A z lam θ 0 = Ψ c.O c.rr c.d c.η z := A.Y_zero _ _
  have hq0_capH : gl c A z lam θ 0 ∈ capH c.O c.rr c.d := by
    rw [hq0]; exact Ψ_mem_capH hs0 z
  have hq0_good : gl c A z lam θ 0 ∈ good c := by
    refine ⟨hq0_capH, ?_⟩
    rw [hq0, (isInvPair_cap hs0).left]; exact hxneg.ne
  have hopen : IsOpen (gl c A z lam θ ⁻¹' (capH c.O c.rr c.d ∩ {y | ‖y + p‖ - s0 < 0})) :=
    (isOpen_capH.inter (isOpen_lt
      ((continuous_id.add continuous_const).norm.sub continuous_const)
      continuous_const)).preimage (continuous_gl z lam θ)
  have h0mem : (0 : ℝ) ∈ gl c A z lam θ ⁻¹' (capH c.O c.rr c.d ∩ {y | ‖y + p‖ - s0 < 0}) := by
    refine ⟨hq0_capH, ?_⟩
    change ‖gl c A z lam θ 0 + p‖ - s0 < 0
    rw [hq0, ← xc_Φ_eq hs0 (Ψ_mem_capH hs0 z), (isInvPair_cap hs0).left]
    exact hxneg
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hopen.mem_nhds h0mem)
  refine ⟨0, 0, ε / 2, le_rfl, le_rfl, by positivity, ?_, ?_⟩
  · intro s hs; obtain rfl : s = 0 := le_antisymm hs.2 hs.1; exact hq0_good
  · intro s hs _ hreg
    have hds : s ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hmem := hεs hds
    have hxlt : xc c.rr c.d c.η (Φ c.O c.rr c.d c.η (gl c A z lam θ s)) < 0 := by
      rw [xc_Φ_eq hs0 hmem.1]; exact hmem.2
    linarith [hreg.1]

private lemma exitTimes_of_far {K : ChartClass} (c : ChartAt K) (A : AmbientGeo c.G)
    {z : E3} {lam θ : ℝ} (hxpos : 0 < xc c.rr c.d c.η z)
    (hfar : c.rr + K.l₂ * c.η < ‖Ψ c.O c.rr c.d c.η z‖) : ExitTimes c A z lam θ := by
  set ρ := c.rr + K.l₂ * c.η
  have hs0 : 0 < s₀ c.rr c.d c.η := c.s₀_pos
  have hq0 : gl c A z lam θ 0 = Ψ c.O c.rr c.d c.η z := A.Y_zero _ _
  have hq0_capH : gl c A z lam θ 0 ∈ capH c.O c.rr c.d := by
    rw [hq0]; exact Ψ_mem_capH hs0 z
  have hq0_good : gl c A z lam θ 0 ∈ good c := by
    refine ⟨hq0_capH, ?_⟩
    rw [hq0, (isInvPair_cap hs0).left]; exact hxpos.ne'
  have hopen : IsOpen (gl c A z lam θ ⁻¹' (capH c.O c.rr c.d ∩ {y | ρ < ‖y‖})) :=
    (isOpen_capH.inter (isOpen_lt continuous_const continuous_norm)).preimage
      (continuous_gl z lam θ)
  have h0mem : (0 : ℝ) ∈ gl c A z lam θ ⁻¹' (capH c.O c.rr c.d ∩ {y | ρ < ‖y‖}) :=
    ⟨hq0_capH, by change ρ < ‖gl c A z lam θ 0‖; rw [hq0]; exact hfar⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hopen.mem_nhds h0mem)
  refine ⟨0, 0, ε / 2, le_rfl, le_rfl, by positivity, ?_, ?_⟩
  · intro s hs; obtain rfl : s = 0 := le_antisymm hs.2 hs.1; exact hq0_good
  · intro s hs _ hreg
    have hds : s ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hmem := hεs hds
    have hnorm : ‖Ψ c.O c.rr c.d c.η (Φ c.O c.rr c.d c.η (gl c A z lam θ s))‖ < ρ := hreg.2
    rw [(isInvPair_cap hs0).right _ hmem.1] at hnorm
    have hgt : ρ < ‖gl c A z lam θ s‖ := hmem.2
    linarith

private lemma hessG_X_lower_of_cap {K : ChartClass} (D : MetricTrueFamData K) (c : ChartAt K)
    {B CΓ v₀ v₁ : ℝ} (hB : 0 < B) (hCΓ : 0 ≤ CΓ) (hv₀ : 0 < v₀)
    (hΓ : ∀ z a b, ‖gammaV K.G z a b‖ ≤ CΓ * ‖a‖ * ‖b‖)
    (hv_rel : v₁ = √(B / D.cG) * v₀)
    (hη1a : c.η ≤ (K.rlo - D.τlo) / 2)
    (hη1b : c.η ≤ (D.R₁ - K.rhi) / (2 * (K.l₂ + 1)))
    (hηCh : c.η ≤ etaCh D.κh CΓ K.rlo K.dhi K.l₂)
    (hηr2 : c.η ≤ K.rlo / 2)
    {y w : E3} (hyρ : ‖y‖ ≤ c.rr + K.l₂ * c.η) (hyX : 0 < ‖y + c.d • x₀ c.O c.rr‖ - s₀ c.rr c.d c.η)
    (hwlo : v₀ ≤ ‖w‖) (hwhi : ‖w‖ ≤ v₁)
    (hα : |inner ℝ (y + c.d • x₀ c.O c.rr) w / ‖y + c.d • x₀ c.O c.rr‖| ≤
      min 1 (ceilGap D.κh K.rlo K.dhi / 2 / (4 * (ceilGap D.κh K.rlo K.dhi / 2 +
        (2 / (K.rlo / 2) + CΓ) + 2 * (2 / (K.rlo / 2) + CΓ) * √(B / D.cG)))) * v₀) :
    ceilGap D.κh K.rlo K.dhi / 2 * v₀ ^ 2 / 2 ≤
      hessG c.G (fun x => ‖x + c.d • x₀ c.O c.rr‖ - s₀ c.rr c.d c.η) y w w := by
  set p := c.d • x₀ c.O c.rr
  set s0 := s₀ c.rr c.d c.η
  set m₀ := ceilGap D.κh K.rlo K.dhi / 2
  set H₀ := 2 / (K.rlo / 2) + CΓ
  set rB := √(B / D.cG)
  set cδ := min 1 (m₀ / (4 * (m₀ + H₀ + 2 * H₀ * rB)))
  set δ := cδ * v₀
  have hrlo : 0 < K.rlo := K.rlo_pos
  have hl₂ : 0 < K.l₂ := K.l₂_pos
  have hd_pos : 0 < c.d := K.dlo_pos.trans_le c.mem.d_mem.1
  have hr_pos : 0 < c.rr := hrlo.trans_le c.mem.rr_mem.1
  have hm₀ : 0 < m₀ := half_pos (sub_pos.2 D.hceil)
  have hH₀ : 0 ≤ H₀ := by positivity
  have hrB : 0 < rB := Real.sqrt_pos.2 (div_pos hB D.hUM.cG_pos)
  have hcδ : 0 < cδ := lt_min one_pos (by positivity)
  have hp_norm : ‖p‖ = c.d * c.rr := by
    simp only [p, norm_smul, PolarCapScatChart3D.norm_x₀ hr_pos.le, Real.norm_of_nonneg hd_pos.le]
  have hs0_half : K.rlo / 2 ≤ s0 := by
    simp only [s0, s₀]; nlinarith only [c.mem.rr_mem.1, hηr2, mul_nonneg hd_pos.le hr_pos.le]
  have hzp_ge : s0 ≤ ‖y + p‖ := by linarith only [hyX]
  have hzp_pos : 0 < ‖y + p‖ := c.s₀_pos.trans_le hzp_ge
  have hzp_ne : y + p ≠ 0 := norm_pos_iff.1 hzp_pos
  have hcb := cap_bounds (z := y) (p := p) hd_pos (by linarith only [c.mem.rr_mem.1, hηr2, hrlo])
    c.η_pos.le (mul_nonneg hl₂.le c.η_pos.le) hp_norm hzp_ge hyρ
  have hy_lo : D.τlo ≤ ‖y‖ := by linarith only [hcb.2.2.1, c.mem.rr_mem.1, hη1a, D.hτrlo]
  have hy_hi : ‖y‖ ≤ D.R₁ := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K.l₂ + 1))).1 hη1b
    have h2 : K.l₂ * c.η ≤ (K.l₂ + 1) * c.η := by nlinarith only [c.η_pos]
    linarith only [hyρ, c.mem.rr_mem.2, D.hrhiR₁, h1, h2]
  have hmarg := BendPositivity3D.margin_ge_of_le_etaCh D.hκh hCΓ hrlo c.mem.rr_mem.1 hd_pos.le
    c.mem.d_mem.2 hl₂.le D.hceil c.η_pos.le hηCh
  have htan_y : ∀ u : E3, inner ℝ (y + p) u = 0 →
      m₀ * ‖u‖ ^ 2 ≤ hessG c.G (fun x => ‖x + p‖ - s0) y u u := by
    intro u hu
    have hcmp := hess_compare c.G p s0 hcb.1 hcb.2.1 hu D.hκh.le hCΓ
      (fun a ha => by have := D.hhess y hy_lo hy_hi a ha; rwa [← c.metric_eq] at this)
      (fun a b => by have := hΓ y a b; rwa [← c.metric_eq] at this)
    have h1 : BendPositivity3D.margin D.κh CΓ c.rr c.d c.η (K.l₂ * c.η) ≤
        D.κh * (1 - BendPositivity3D.theta y p ^ 2) - (1 / ‖y‖ - 1 / ‖y + p‖) -
          3 * CΓ * BendPositivity3D.theta y p := by
      unfold BendPositivity3D.margin BendPositivity3D.capT2 BendPositivity3D.capGap
      have ht2 := hcb.2.2.2.1
      have hth : BendPositivity3D.theta y p ≤
          √(2 * c.d * c.rr * (c.η + K.l₂ * c.η) /
            ((c.rr - c.η) * ((1 + c.d) * c.rr - c.η))) := by
        have h0 : 0 ≤ BendPositivity3D.theta y p := norm_nonneg _
        rw [← Real.sqrt_sq h0]; exact Real.sqrt_le_sqrt ht2
      nlinarith only [hcb.2.2.2.2, mul_le_mul_of_nonneg_left ht2 D.hκh.le,
        mul_le_mul_of_nonneg_left hth (by positivity : (0 : ℝ) ≤ 3 * CΓ)]
    have h2 : m₀ ≤ D.κh * (1 - BendPositivity3D.theta y p ^ 2) - (1 / ‖y‖ - 1 / ‖y + p‖) -
        3 * CΓ * BendPositivity3D.theta y p := hmarg.trans h1
    calc m₀ * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 * _ := by nlinarith only [h2, sq_nonneg ‖u‖]
      _ ≤ hessG c.G (fun x => ‖x + p‖ - s0) y u u := hcmp
  set n := ‖y + p‖⁻¹ • (y + p)
  have hn1 : ‖n‖ = 1 := by
    simp only [n, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzp_pos.ne']
  have hαn : |inner ℝ n w| ≤ δ := by
    rw [show inner ℝ n w = inner ℝ (y + p) w / ‖y + p‖ by
      simp only [n, inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul]]
    exact hα
  have hQ : ∀ a b, |hessG c.G (fun x => ‖x + p‖ - s0) y a b| ≤ H₀ * ‖a‖ * ‖b‖ := fun a b =>
    hessG_X_le (by positivity) (hs0_half.trans hzp_ge)
      (fun x₁ x₂ => by have := hΓ y x₁ x₂; rwa [← c.metric_eq] at this) a b
  have hδ_quad : (m₀ + H₀) * δ ^ 2 + 2 * H₀ * δ * v₁ ≤ 1 / 2 * m₀ * v₀ ^ 2 := by
    have hcδ1 : cδ ≤ 1 := min_le_left _ _
    have hcδ2 : cδ ≤ m₀ / (4 * (m₀ + H₀ + 2 * H₀ * rB)) := min_le_right _ _
    have hden : 0 < 4 * (m₀ + H₀ + 2 * H₀ * rB) := by positivity
    have hmul := (le_div_iff₀ hden).1 hcδ2
    have hcδsq : cδ ^ 2 ≤ cδ := by nlinarith only [hcδ, hcδ1]
    have hcoef : (m₀ + H₀) * cδ ^ 2 + 2 * H₀ * cδ * rB ≤ m₀ / 2 := by
      nlinarith only [hm₀, hH₀, hrB, hcδ, hcδsq, hmul]
    have hsc : ((m₀ + H₀) * cδ ^ 2 + 2 * H₀ * cδ * rB) * v₀ ^ 2 ≤ (m₀ / 2) * v₀ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg v₀)
    have hlhs : (m₀ + H₀) * δ ^ 2 + 2 * H₀ * δ * v₁ =
        ((m₀ + H₀) * cδ ^ 2 + 2 * H₀ * cδ * rB) * v₀ ^ 2 := by
      rw [hv_rel]; simp only [δ]; ring
    have hrhs : (m₀ / 2) * v₀ ^ 2 = 1 / 2 * m₀ * v₀ ^ 2 := by ring
    linarith only [hsc, hlhs, hrhs]
  have hqgs := quad_ge_of_small_fun (fun a b => hessG c.G (fun x => ‖x + p‖ - s0) y a b)
    hn1 hm₀.le hH₀ (hessG_X_exp c.G p s0 hzp_ne n)
    (fun u hu => htan_y u (by
      have h0 : ‖y + p‖⁻¹ * inner ℝ (y + p) u = 0 := by
        rwa [show inner ℝ n u = ‖y + p‖⁻¹ * inner ℝ (y + p) u by
          simp only [n, inner_smul_left, RCLike.conj_to_real]] at hu
      exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hzp_pos.ne')))
    hQ hwlo hwhi hv₀.le hαn hδ_quad
  have heq : (1 - 1 / 2) * m₀ * v₀ ^ 2 = m₀ * v₀ ^ 2 / 2 := by ring
  rwa [heq] at hqgs

private lemma exitTimes_of_cap {K : ChartClass} (D : MetricTrueFamData K) (c : ChartAt K)
    {B CΓ : ℝ} (hB : 0 < B) (hCΓ : 0 ≤ CΓ)
    (hGup : ∀ z v, K.G z v v ≤ B * ‖v‖ ^ 2)
    (hΓ : ∀ z a b, ‖gammaV K.G z a b‖ ≤ CΓ * ‖a‖ * ‖b‖)
    (hη1a : c.η ≤ (K.rlo - D.τlo) / 2)
    (hη1b : c.η ≤ (D.R₁ - K.rhi) / (2 * (K.l₂ + 1)))
    (hηCh : c.η ≤ etaCh D.κh CΓ K.rlo K.dhi K.l₂)
    (hηY : c.η ≤ etaY K.rlo K.dlo (K.l₂ + 1))
    (hηcap : c.η ≤ K.dlo * K.rlo / (4 + 2 * K.l₂ + K.l₂ ^ 2))
    (hηδ : c.η ≤ (min 1 (ceilGap D.κh K.rlo K.dhi / 2 / (4 * (ceilGap D.κh K.rlo K.dhi / 2 +
      (2 / (K.rlo / 2) + CΓ) + 2 * (2 / (K.rlo / 2) + CΓ) * √(B / D.cG))))) ^ 2 /
      (ceilGap D.κh K.rlo K.dhi / 2 * (1 + K.l₂)))
    (hηS : c.η ≤ ceilGap D.κh K.rlo K.dhi / 2 * (√(D.cG / B) * (K.rlo / 4)) ^ 2 /
      (2 * (1 + K.l₂) * (K.Λχ ^ 2 + 1)))
    (hηr2 : c.η ≤ K.rlo / 2)
    {z : E3} {lam θ : ℝ} (hxpos : 0 < xc c.rr c.d c.η z)
    (hleρ : ‖Ψ c.O c.rr c.d c.η z‖ ≤ c.rr + K.l₂ * c.η)
    (hlam : lam ∈ Function.support K.χ) :
    ExitTimes c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) z lam θ := by
  have hUMc : UnitMetric c.G D.Rrest D.cG := c.metric_eq.symm ▸ D.hUM
  set A : AmbientGeo c.G := ambientGeo hUMc
  set ρ := c.rr + K.l₂ * c.η
  set p := c.d • x₀ c.O c.rr
  set s0 := s₀ c.rr c.d c.η
  set m₀ := ceilGap D.κh K.rlo K.dhi / 2
  set H₀ := 2 / (K.rlo / 2) + CΓ
  set rB := √(B / D.cG)
  set cδ := min 1 (m₀ / (4 * (m₀ + H₀ + 2 * H₀ * rB)))
  set cv := √(D.cG / B) * (K.rlo / 4)
  have hcG : 0 < D.cG := D.hUM.cG_pos
  have hrlo : 0 < K.rlo := K.rlo_pos
  have hdlo : 0 < K.dlo := K.dlo_pos
  have hl₂ : 0 < K.l₂ := K.l₂_pos
  have hm₀ : 0 < m₀ := half_pos (sub_pos.2 D.hceil)
  have hH₀ : 0 ≤ H₀ := by positivity
  have hrB : 0 < rB := Real.sqrt_pos.2 (div_pos hB hcG)
  have hcδ : 0 < cδ := lt_min one_pos (by positivity)
  have hcv : 0 < cv := by positivity
  have hr_lo : K.rlo ≤ c.rr := c.mem.rr_mem.1
  have hd_lo : K.dlo ≤ c.d := c.mem.d_mem.1
  have hd_pos : 0 < c.d := hdlo.trans_le hd_lo
  have hd_le1 : c.d ≤ 1 := c.mem.d_mem.2.trans K.dhi_le_one
  have hr_pos : 0 < c.rr := hrlo.trans_le hr_lo
  have hs0_pos : 0 < s0 := c.s₀_pos
  have hq0_eq : gl c A z lam θ 0 = Ψ c.O c.rr c.d c.η z := A.Y_zero _ _
  have hq0_le : ‖gl c A z lam θ 0‖ ≤ ρ := by rw [hq0_eq]; exact hleρ
  have hρR : ρ < D.R₁ := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K.l₂ + 1))).1 hη1b
    have h2 : K.l₂ * c.η ≤ (K.l₂ + 1) * c.η := by nlinarith only [c.η_pos]
    simp only [ρ]
    linarith only [c.mem.rr_mem.2, D.hrhiR₁, h1, h2]
  have hp_norm : ‖p‖ = c.d * c.rr := by
    simp only [p, norm_smul, PolarCapScatChart3D.norm_x₀ hr_pos.le, Real.norm_of_nonneg hd_pos.le]
  have hτs : D.τlo ≤ s0 - ‖p‖ := by
    rw [hp_norm]; simp only [s0, s₀]; linarith only [D.hτrlo, hr_lo, hη1a]
  have hτρ : D.τlo ≤ ρ := by
    simp only [ρ]; linarith only [D.hτrlo, hr_lo, mul_pos hl₂ c.η_pos]
  have hs0_half : K.rlo / 2 ≤ s0 := by
    simp only [s0, s₀]; nlinarith only [hr_lo, hηr2, mul_nonneg hd_pos.le hr_pos.le]
  -- Launch speed lower bound `‖uvec‖ ≥ (K.rlo / 4) * xc z`
  have hlat : z 1 ^ 2 + z 2 ^ 2 ≤ 1 := by
    have hzreg : z ∈ region c.O c.rr c.d c.η ((K.l₂ + 1) * c.η) :=
      ⟨hxpos, by linarith only [hleρ, c.η_pos]⟩
    exact lat_le_one hrlo hr_lo hdlo hd_lo hd_le1 (by positivity) c.η_pos.le hηY hzreg
  have hqc2 : (1 / 2 : ℝ) ≤ qc z ^ 2 := by
    simp only [qc, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + z 1 ^ 2 + z 2 ^ 2)]
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith only [hlat])
  have huvec_ge : K.rlo / 4 * xc c.rr c.d c.η z ≤ ‖uvec c z lam θ‖ := by
    have htan := norm_tan_launch_ge (O := c.O) hs0_pos z lam θ
    have hn1 : ‖c.O (uhat z)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, PolarCapScatChart3D.norm_uhat]
    have hproj : ‖uvec c z lam θ - inner ℝ (c.O (uhat z)) (uvec c z lam θ) • c.O (uhat z)‖ ≤
        ‖uvec c z lam θ‖ := norm_ge_sub_proj hn1
    have hρz : K.rlo / 2 ≤ ρc c.rr c.d c.η z := by
      have hre := PolarCapScatChart3D.ρc_eq (r := c.rr) (d := c.d) (η := c.η) z
      linarith only [hs0_half, hre, hxpos]
    have hprod : K.rlo / 4 ≤ ρc c.rr c.d c.η z * qc z ^ 2 := by
      have hmul : K.rlo / 2 * (1 / 2) ≤ ρc c.rr c.d c.η z * qc z ^ 2 :=
        mul_le_mul hρz hqc2 (by norm_num) (by linarith only [hrlo, hρz])
      linarith only [hmul]
    calc K.rlo / 4 * xc c.rr c.d c.η z
        ≤ ρc c.rr c.d c.η z * qc z ^ 2 * xc c.rr c.d c.η z :=
          mul_le_mul_of_nonneg_right hprod hxpos.le
      _ ≤ _ := htan
      _ ≤ ‖uvec c z lam θ‖ := hproj
  -- Energy conservation gives uniform speed bounds `v₀ ≤ ‖gv t‖ ≤ v₁`
  set E₀ := c.G (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) (uvec c z lam θ)
  have hE₀_lo : D.cG * ‖uvec c z lam θ‖ ^ 2 ≤ E₀ := hUMc.coercive _ _
  have hE₀_pos : 0 < E₀ := by
    have hu_pos : 0 < ‖uvec c z lam θ‖ := lt_of_lt_of_le (by positivity) huvec_ge
    nlinarith only [hE₀_lo, mul_pos hcG (sq_pos_of_pos hu_pos)]
  set v₀ := √(E₀ / B)
  set v₁ := √(E₀ / D.cG)
  have hv₀_pos : 0 < v₀ := Real.sqrt_pos.2 (div_pos hE₀_pos hB)
  have hv_rel : v₁ = rB * v₀ := by
    simp only [v₁, v₀, rB]
    rw [← Real.sqrt_mul (div_pos hB hcG).le]; congr 1; field_simp
  have hv₀_ge : cv * xc c.rr c.d c.η z ≤ v₀ := by
    have hsq : (K.rlo / 4 * xc c.rr c.d c.η z) ^ 2 ≤ ‖uvec c z lam θ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) huvec_ge 2
    have h1 : D.cG / B * (K.rlo / 4 * xc c.rr c.d c.η z) ^ 2 ≤ E₀ / B := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hsq hcG.le).trans hE₀_lo) hB.le
    calc cv * xc c.rr c.d c.η z
        = √(D.cG / B) * (K.rlo / 4 * xc c.rr c.d c.η z) := by simp only [cv]; ring
      _ = √(D.cG / B * (K.rlo / 4 * xc c.rr c.d c.η z) ^ 2) := by
          rw [Real.sqrt_mul (div_pos hcG hB).le, Real.sqrt_sq (by positivity)]
      _ ≤ √(E₀ / B) := Real.sqrt_le_sqrt h1
  have hspd_lo : ∀ t, v₀ ≤ ‖gv c A z lam θ t‖ := by
    intro t
    have hE := ambientGeo_energy_const hUMc (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) t
    change c.G (gl c A z lam θ t) (gv c A z lam θ t) (gv c A z lam θ t) = E₀ at hE
    have hup : c.G (gl c A z lam θ t) (gv c A z lam θ t) (gv c A z lam θ t) ≤
        B * ‖gv c A z lam θ t‖ ^ 2 := by
      have := hGup (gl c A z lam θ t) (gv c A z lam θ t); rwa [← c.metric_eq] at this
    have hdiv : E₀ / B ≤ ‖gv c A z lam θ t‖ ^ 2 := by
      rw [div_le_iff₀ hB]; linarith only [hE, hup]
    calc v₀ = √(E₀ / B) := rfl
      _ ≤ √(‖gv c A z lam θ t‖ ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = ‖gv c A z lam θ t‖ := Real.sqrt_sq (norm_nonneg _)
  have hspd_hi : ∀ t, ‖gv c A z lam θ t‖ ≤ v₁ := by
    intro t
    have hE := ambientGeo_energy_const hUMc (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) t
    change c.G (gl c A z lam θ t) (gv c A z lam θ t) (gv c A z lam θ t) = E₀ at hE
    have hlo := hUMc.coercive (gl c A z lam θ t) (gv c A z lam θ t)
    have hdiv : ‖gv c A z lam θ t‖ ^ 2 ≤ E₀ / D.cG := by
      rw [le_div_iff₀ hcG]; linarith only [hE, hlo]
    calc ‖gv c A z lam θ t‖ = √(‖gv c A z lam θ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(E₀ / D.cG) := Real.sqrt_le_sqrt hdiv
  set m := m₀ * v₀ ^ 2 / 2
  have hm_pos : 0 < m := by positivity
  set δ := cδ * v₀
  have hδ_pos : 0 < δ := mul_pos hcδ hv₀_pos
  set Xmax := (1 + K.l₂) * c.η
  have hmax_pt : ∀ y : E3, ‖y‖ ≤ ρ → ‖y + p‖ - s0 ≤ Xmax := by
    intro y hy
    have h1 : ‖y + p‖ ≤ ‖y‖ + ‖p‖ := norm_add_le _ _
    rw [hp_norm] at h1; simp only [s0, s₀, ρ, Xmax] at hy h1 ⊢; linarith only [hy, h1]
  have hδ_cond : 2 * m * Xmax ≤ δ ^ 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < m₀ * (1 + K.l₂))).1 hηδ
    have h2 : c.η * (m₀ * (1 + K.l₂)) * v₀ ^ 2 ≤ cδ ^ 2 * v₀ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg v₀)
    have h3 : 2 * m * Xmax = c.η * (m₀ * (1 + K.l₂)) * v₀ ^ 2 := by simp only [m, Xmax]; ring
    have h4 : δ ^ 2 = cδ ^ 2 * v₀ ^ 2 := by simp only [δ]; ring
    linarith only [h2, h3, h4]
  have hX0_eq : ‖gl c A z lam θ 0 + p‖ - s0 = xc c.rr c.d c.η z := by
    rw [hq0_eq, PolarCapScatChart3D.norm_Ψ_add hs0_pos,
      PolarCapScatChart3D.ρc_eq (r := c.rr) (d := c.d) (η := c.η) z]
    ring
  have hX0_pos : 0 < ‖gl c A z lam θ 0 + p‖ - s0 := by rw [hX0_eq]; exact hxpos
  have hX'0_eq : inner ℝ (gl c A z lam θ 0 + p) (gv c A z lam θ 0) / ‖gl c A z lam θ 0 + p‖ =
      xc c.rr c.d c.η z ^ 2 * lam := by
    rw [hq0_eq, gv, A.Yd_zero, PolarCapScatChart3D.norm_Ψ_add hs0_pos, PolarCapScatChart3D.Ψ_add,
      inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hρp : 0 < ρc c.rr c.d c.η z := PolarCapScatChart3D.ρc_pos hs0_pos z
    rw [mul_div_cancel_left₀ _ hρp.ne']
    exact inner_n_fderiv_launch hs0_pos z lam θ
  have hS_cond : (inner ℝ (gl c A z lam θ 0 + p) (gv c A z lam θ 0) /
      ‖gl c A z lam θ 0 + p‖) ^ 2 < 2 * m * (‖gl c A z lam θ 0 + p‖ - s0) := by
    rw [hX0_eq, hX'0_eq]
    have hlam2 : lam ^ 2 ≤ K.Λχ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg lam) (K.χ_supp lam hlam) 2
    have hxle : xc c.rr c.d c.η z ≤ (1 + K.l₂) * c.η := by
      rw [← hX0_eq]; exact hmax_pt _ hq0_le
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + K.l₂) * (K.Λχ ^ 2 + 1))).1 hηS
    have hcv2 : cv ^ 2 * xc c.rr c.d c.η z ^ 2 ≤ v₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hv₀_ge 2
      have heq : (cv * xc c.rr c.d c.η z) ^ 2 = cv ^ 2 * xc c.rr c.d c.η z ^ 2 := by ring
      linarith only [hsq, heq]
    have hx3 : 0 < xc c.rr c.d c.η z ^ 3 := pow_pos hxpos 3
    have hcoef : (1 + K.l₂) * c.η * K.Λχ ^ 2 < m₀ * cv ^ 2 := by
      have hpos1 : 0 < (1 + K.l₂) * c.η := mul_pos (by linarith only [hl₂]) c.η_pos
      have hle1 : (1 + K.l₂) * c.η * K.Λχ ^ 2 ≤ (1 + K.l₂) * c.η * (K.Λχ ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only []) hpos1.le
      have hmcv : 0 < m₀ * cv ^ 2 := mul_pos hm₀ (sq_pos_of_pos hcv)
      have h1' : 2 * ((1 + K.l₂) * c.η * (K.Λχ ^ 2 + 1)) ≤ m₀ * cv ^ 2 := by
        have heq : c.η * (2 * (1 + K.l₂) * (K.Λχ ^ 2 + 1)) =
            2 * ((1 + K.l₂) * c.η * (K.Λχ ^ 2 + 1)) := by ring
        linarith only [h1, heq]
      linarith only [hle1, h1', hmcv]
    calc (xc c.rr c.d c.η z ^ 2 * lam) ^ 2
        = xc c.rr c.d c.η z ^ 3 * (xc c.rr c.d c.η z * lam ^ 2) := by ring
      _ ≤ xc c.rr c.d c.η z ^ 3 * ((1 + K.l₂) * c.η * K.Λχ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hxle hlam2 (sq_nonneg _) (mul_nonneg (by linarith only [hl₂]) c.η_pos.le))
            hx3.le
      _ < xc c.rr c.d c.η z ^ 3 * (m₀ * cv ^ 2) := mul_lt_mul_of_pos_left hcoef hx3
      _ = m₀ * (cv ^ 2 * xc c.rr c.d c.η z ^ 2) * xc c.rr c.d c.η z := by ring
      _ ≤ m₀ * v₀ ^ 2 * xc c.rr c.d c.η z := by
          have := mul_le_mul_of_nonneg_left hcv2 hm₀.le
          exact mul_le_mul_of_nonneg_right this hxpos.le
      _ = 2 * m * xc c.rr c.d c.η z := by simp only [m]; ring
  have hfullc : ∀ y, D.τlo ≤ ‖y‖ → ‖y‖ ≤ D.R₁ → ∀ w,
      D.κf * ‖w‖ ^ 2 - D.C₁ * inner ℝ y w ^ 2 ≤ sphereForm c.G y w := by
    intro y h1 h2 w; have := D.hfull y h1 h2 w; rwa [← c.metric_eq] at this
  have hbend_call : ∀ y w : E3, ‖y‖ ≤ ρ → 0 < ‖y + p‖ - s0 →
      v₀ ≤ ‖w‖ → ‖w‖ ≤ v₁ → |inner ℝ (y + p) w / ‖y + p‖| ≤ δ →
      m ≤ hessG c.G (fun x => ‖x + p‖ - s0) y w w := fun y w hy hyX hlo hhi hα =>
    hessG_X_lower_of_cap D c hB hCΓ hv₀_pos hΓ hv_rel hη1a hη1b hηCh hηr2 hy hyX hlo hhi hα
  obtain ⟨b, hb0, εp, hεp, hbfwd, hbex⟩ :=
    half_exit_fwd hs0_pos hm_pos hδ_pos D.hκf D.hC₁ hv₀_pos hρR hτs hτρ
      (fun t => A.hasDerivAt_Y _ _ t) (fun t => A.hasDerivAt_Yd _ _ t) hspd_lo
      hq0_le hX0_pos hS_cond (fun t ht => hmax_pt _ ht) hδ_cond
      (fun t ht hX h1 h2 => hbend_call _ _ ht hX (hspd_lo t) (hspd_hi t)
        (abs_le.2 ⟨h1.le, by linarith only [h2, hδ_pos]⟩)) hfullc
  have hq_rev : ∀ t, HasDerivAt (fun s => gl c A z lam θ (-s)) (-gv c A z lam θ (-t)) t := by
    intro t
    exact ((A.hasDerivAt_Y (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) (-t)).scomp t
      (hasDerivAt_neg t)).congr_deriv (by simp only [gv, neg_smul, one_smul])
  have hv_rev : ∀ t, HasDerivAt (fun s => -gv c A z lam θ (-s))
      (-chrMap c.G (gl c A z lam θ (-t)) (-gv c A z lam θ (-t)) (-gv c A z lam θ (-t))) t := by
    intro t
    have h1 := ((A.hasDerivAt_Yd (Ψ c.O c.rr c.d c.η z) (uvec c z lam θ) (-t)).scomp t
      (hasDerivAt_neg t)).neg
    refine h1.congr_deriv ?_
    simp only [map_neg, neg_apply, neg_neg, smul_neg, one_smul, neg_smul, gl, gv]
  obtain ⟨apos, hapos, εm, hεm, habwd, haex⟩ :=
    half_exit_fwd (q := fun s => gl c A z lam θ (-s)) (v := fun s => -gv c A z lam θ (-s))
      hs0_pos hm_pos hδ_pos D.hκf D.hC₁ hv₀_pos hρR hτs hτρ
      hq_rev hv_rev (fun t => by simpa using hspd_lo (-t))
      (by simpa using hq0_le) (by simpa using hX0_pos)
      (by simpa [inner_neg_right, neg_div] using hS_cond)
      (fun t ht => hmax_pt _ ht) hδ_cond
      (fun t ht hX h1 h2 => hbend_call _ _ ht hX (by simpa using hspd_lo (-t))
        (by simpa using hspd_hi (-t)) (abs_le.2 ⟨h1.le, by linarith only [h2, hδ_pos]⟩)) hfullc
  have hρ_cap : ρ ^ 2 < s0 ^ 2 + c.d ^ 2 * c.rr ^ 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 + 2 * K.l₂ + K.l₂ ^ 2)).1 hηcap
    have h2 : K.l₂ ^ 2 * c.η ^ 2 ≤ K.l₂ ^ 2 * c.rr * c.η := by
      have hηr : c.η ≤ c.rr := by linarith only [hηr2, hr_lo, hrlo]
      have hmul := mul_le_mul_of_nonneg_left hηr (mul_nonneg (sq_nonneg K.l₂) c.η_pos.le)
      linarith only [hmul]
    have h3 : (4 + 2 * K.l₂ + K.l₂ ^ 2) * c.η ≤ c.d * c.rr := by
      have h3' := h1.trans (mul_le_mul hd_lo hr_lo hrlo.le hd_pos.le)
      linarith only [h3']
    have h5 : (4 + 2 * K.l₂ + K.l₂ ^ 2) * c.rr * c.η ≤ c.d * c.rr ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h3 hr_pos.le
      linarith only [hmul]
    have h4 : 2 * (1 + c.d + K.l₂) * c.rr * c.η + K.l₂ ^ 2 * c.η ^ 2 ≤
        (4 + 2 * K.l₂ + K.l₂ ^ 2) * c.rr * c.η := by
      have hle : 2 * (1 + c.d + K.l₂) ≤ 4 + 2 * K.l₂ := by linarith only [hd_le1]
      have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg hr_pos.le c.η_pos.le)
      linarith only [hmul, h2]
    have h6 : 0 < c.d * c.rr ^ 2 := by positivity
    have hexp : s0 ^ 2 + c.d ^ 2 * c.rr ^ 2 - ρ ^ 2 =
        2 * c.d * c.rr ^ 2 + 2 * c.d ^ 2 * c.rr ^ 2 + c.η ^ 2 -
        (2 * (1 + c.d + K.l₂) * c.rr * c.η + K.l₂ ^ 2 * c.η ^ 2) := by
      simp only [ρ, s0, s₀]; ring
    have hsq1 : 0 ≤ 2 * c.d ^ 2 * c.rr ^ 2 := by positivity
    have hsq2 : 0 ≤ c.η ^ 2 := sq_nonneg c.η
    linarith only [hexp, h4, h5, h6, hsq1, hsq2]
  have hgood_all : ∀ s ∈ Icc (-apos) b, gl c A z lam θ s ∈ good c := by
    intro s hs
    have hpair : ‖gl c A z lam θ s‖ ≤ ρ ∧ 0 < ‖gl c A z lam θ s + p‖ - s0 := by
      rcases le_or_gt 0 s with h0s | hs0
      · exact hbfwd s ⟨h0s, hs.2⟩
      · simpa using habwd (-s) ⟨by linarith only [hs0], by linarith only [hs.1]⟩
    set ρ' := √(s0 ^ 2 + c.d ^ 2 * c.rr ^ 2)
    have hρ'sq : ρ' ^ 2 = s0 ^ 2 + c.d ^ 2 * c.rr ^ 2 := Real.sq_sqrt (by positivity)
    have hρlt : ρ < ρ' := by
      have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith only [hr_pos, mul_pos hl₂ c.η_pos]
      rw [← Real.sqrt_sq hρ0]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hρ_cap
    have hcapH : gl c A z lam θ s ∈ capH c.O c.rr c.d :=
      mem_capH_of_height hr_pos.le hd_pos.le hs0_pos.le hρ'sq.le
        (hpair.1.trans_lt hρlt) (by linarith only [hpair.2])
    exact ⟨hcapH, by rw [xc_Φ_eq hs0_pos hcapH]; exact hpair.2.ne'⟩
  have hU : IsOpen (gl c A z lam θ ⁻¹' capH c.O c.rr c.d) :=
    isOpen_capH.preimage (continuous_gl z lam θ)
  obtain ⟨δc, hδc, hth⟩ := (isCompact_Icc (a := -apos) (b := b)).exists_thickening_subset_open hU
    (fun s hs => (hgood_all s hs).1)
  set ε := min (δc / 2) (min εp εm)
  have hε : 0 < ε := lt_min (by positivity) (lt_min hεp hεm)
  refine ⟨-apos, b, ε, by linarith only [hapos], hb0, hε, hgood_all, fun s hs hnot hreg => ?_⟩
  have hcapS : gl c A z lam θ s ∈ capH c.O c.rr c.d := by
    apply hth
    rw [Metric.mem_thickening_iff]
    refine ⟨max (-apos) (min s b),
      ⟨le_max_left _ _, max_le (by linarith only [hapos, hb0]) (min_le_right _ _)⟩, ?_⟩
    have hε1 : ε ≤ δc / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    rcases le_total s b with hsb | hbs
    · rw [min_eq_left hsb]
      rcases le_total (-apos) s with has | hsa
      · rw [max_eq_right has]; constructor <;> linarith only [hδc]
      · rw [max_eq_left hsa]; constructor <;> linarith only [hs.1, hsa, hε1, hδc]
    · rw [min_eq_right hbs, max_eq_right (by linarith only [hapos, hb0])]
      constructor <;> linarith only [hs.2, hbs, hε1, hδc]
  have hρle : ρ ≤ ‖gl c A z lam θ s‖ := by
    rcases le_or_gt s (-apos) with hsa | has
    · have hεm' : ε ≤ εm := (min_le_right _ _).trans (min_le_right _ _)
      simpa using haex (-s) ⟨by linarith only [hsa], by linarith only [hs.1, hεm']⟩
    · have hbs : b ≤ s := by by_contra hlt; exact hnot ⟨has, not_le.1 hlt⟩
      have hεp' : ε ≤ εp := (min_le_right _ _).trans (min_le_left _ _)
      exact hbex s ⟨hbs, by linarith only [hs.2, hεp']⟩
  have hlt : ‖Ψ c.O c.rr c.d c.η (Φ c.O c.rr c.d c.η (gl c A z lam θ s))‖ < ρ := hreg.2
  rw [(isInvPair_cap hs0_pos).right _ hcapS] at hlt
  linarith only [hρle, hlt]

/-- **Main clamp theorem**: any `ChartClass K` carrying `MetricTrueFamData K` has an explicit
positive height `ηfam` below which every chart `c : ChartAt K` satisfies
`GeneralFamily3D.HasClamp c (ambientGeo (c.metric_eq.symm ▸ D.hUM))`. -/
theorem MetricTrueFamData.exists_hasClamp {K : ChartClass} (D : MetricTrueFamData K) :
    ∃ ηfam > 0, ∀ c : ChartAt K, c.η ≤ ηfam →
      HasClamp c (ambientGeo (c.metric_eq.symm ▸ D.hUM)) := by
  obtain ⟨B, hB, CΓ, hCΓ, hGup, hΓ⟩ := exists_global_upper_and_chr D.hUM D.hG4
  have hcG : 0 < D.cG := D.hUM.cG_pos
  have hrlo : 0 < K.rlo := K.rlo_pos
  have hdlo : 0 < K.dlo := K.dlo_pos
  have hl₂ : 0 < K.l₂ := K.l₂_pos
  set m₀ := ceilGap D.κh K.rlo K.dhi / 2
  have hm₀ : 0 < m₀ := half_pos (sub_pos.2 D.hceil)
  set H₀ := 2 / (K.rlo / 2) + CΓ
  have hH₀ : 0 ≤ H₀ := by positivity
  set rB := √(B / D.cG)
  have hrB : 0 < rB := Real.sqrt_pos.2 (div_pos hB hcG)
  set cδ := min 1 (m₀ / (4 * (m₀ + H₀ + 2 * H₀ * rB)))
  have hcδ : 0 < cδ := lt_min one_pos (by positivity)
  set cv := √(D.cG / B) * (K.rlo / 4)
  have hcv : 0 < cv := by positivity
  set η₁ := min ((K.rlo - D.τlo) / 2) ((D.R₁ - K.rhi) / (2 * (K.l₂ + 1)))
  set η₂ := min (etaCh D.κh CΓ K.rlo K.dhi K.l₂) (etaY K.rlo K.dlo (K.l₂ + 1))
  set η₃ := min (K.dlo * K.rlo / (4 + 2 * K.l₂ + K.l₂ ^ 2))
    (min (cδ ^ 2 / (m₀ * (1 + K.l₂)))
      (m₀ * cv ^ 2 / (2 * (1 + K.l₂) * (K.Λχ ^ 2 + 1))))
  set ηfam := min η₁ (min η₂ (min η₃ (K.rlo / 2)))
  have hη₁ : 0 < η₁ := lt_min (by linarith [D.hτrlo]) (by have := D.hrhiR₁; positivity)
  have hη₂ : 0 < η₂ := lt_min
    (BendPositivity3D.etaCh_pos D.hκh hCΓ hrlo hl₂.le D.hceil)
    (BendPositivity3D.etaY_pos hrlo hdlo (by positivity))
  have hη₃ : 0 < η₃ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηfam : 0 < ηfam := lt_min hη₁ (lt_min hη₂ (lt_min hη₃ (by positivity)))
  refine ⟨ηfam, hηfam, fun c hcη => ?_⟩
  have hη1a : c.η ≤ (K.rlo - D.τlo) / 2 :=
    hcη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη1b : c.η ≤ (D.R₁ - K.rhi) / (2 * (K.l₂ + 1)) :=
    hcη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηCh : c.η ≤ etaCh D.κh CΓ K.rlo K.dhi K.l₂ :=
    hcη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hηY : c.η ≤ etaY K.rlo K.dlo (K.l₂ + 1) :=
    hcη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hηcap : c.η ≤ K.dlo * K.rlo / (4 + 2 * K.l₂ + K.l₂ ^ 2) :=
    hcη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _))))
  have hηδ : c.η ≤ cδ ^ 2 / (m₀ * (1 + K.l₂)) :=
    hcη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hηS : c.η ≤ m₀ * cv ^ 2 / (2 * (1 + K.l₂) * (K.Λχ ^ 2 + 1)) :=
    hcη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hηr2 : c.η ≤ K.rlo / 2 :=
    hcη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine hasClamp_of_exits (A := ambientGeo (c.metric_eq.symm ▸ D.hUM)) fun z lam θ hxz hlam => ?_
  rcases lt_or_gt_of_ne hxz with hxneg | hxpos
  · exact exitTimes_of_lt_zero c _ hxneg
  · by_cases hfar : c.rr + K.l₂ * c.η < ‖Ψ c.O c.rr c.d c.η z‖
    · exact exitTimes_of_far c _ hxpos hfar
    · exact exitTimes_of_cap D c hB hCΓ hGup hΓ hη1a hη1b hηCh hηY hηcap hηδ hηS hηr2
        hxpos (not_lt.1 hfar) hlam

/-- The concrete `CurveFamily` built from a height-threshold `HasClamp` proof: equals
`GeneralFamily3D.famG (hC c h)` whenever `c.η ≤ ηfam`, and the constant family otherwise. -/
def famOfClamp {K : ChartClass} {Rrest cG : ℝ} (hUM : UnitMetric K.G Rrest cG) (ηfam : ℝ)
    (hC : ∀ c : ChartAt K, c.η ≤ ηfam → HasClamp c (ambientGeo (c.metric_eq.symm ▸ hUM)))
    (c : ChartAt K) : CurveFamily c.ch :=
  if h : c.η ≤ ηfam then famG (hC c h)
  else
    { γ := fun z _ _ _ => z
      vel := fun _ _ _ _ => 0
      χ := K.χ
      start := fun _ _ _ => rfl
      hasDerivAt_γ := fun z _ _ t => by simpa using hasDerivAt_const t z }

lemma famOfClamp_eq_famG {K : ChartClass} {Rrest cG : ℝ} (hUM : UnitMetric K.G Rrest cG)
    {ηfam : ℝ}
    (hC : ∀ c : ChartAt K, c.η ≤ ηfam → HasClamp c (ambientGeo (c.metric_eq.symm ▸ hUM)))
    {c : ChartAt K} (h : c.η ≤ ηfam) :
    famOfClamp hUM ηfam hC c = famG (hC c h) :=
  dite_eq_left h

theorem trueFam_famOfClamp {K : ChartClass} {Rrest cG : ℝ} (hUM : UnitMetric K.G Rrest cG)
    {ηfam : ℝ}
    (hC : ∀ c : ChartAt K, c.η ≤ ηfam → HasClamp c (ambientGeo (c.metric_eq.symm ▸ hUM)))
    {c : ChartAt K} (h : c.η ≤ ηfam) :
    TrueFam K (famOfClamp hUM ηfam hC c) := by
  rw [famOfClamp_eq_famG hUM hC h]
  exact trueFam_famG (hC c h)

/-- **Main class theorem**: any `ChartClass K` carrying `MetricTrueFamData K` has an explicit
positive height `ηfam` and a family `fam` on every chart that is `TrueFam K` whenever
`c.η ≤ ηfam`. -/
theorem MetricTrueFamData.exists_trueFam {K : ChartClass} (D : MetricTrueFamData K) :
    ∃ ηfam > 0, ∃ fam : ∀ c : ChartAt K, CurveFamily c.ch,
      ∀ c : ChartAt K, c.η ≤ ηfam → TrueFam K (fam c) := by
  obtain ⟨ηfam, hηfam, hC⟩ := D.exists_hasClamp
  exact ⟨ηfam, hηfam, famOfClamp D.hUM ηfam hC, fun _ hc => trueFam_famOfClamp D.hUM hC hc⟩

end MetricClass

/-! ## Instantiation on the flat witness class `K₁'` and on curved convex shell metrics -/

section Instances

open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (K₁ K₁' G₁)
open MathlibExt.Analysis.Scattering.ShellRestCurved3D (annC isCompact_annC exists_upper
  hconv_of_sphereForm hessG_norm_tangent fderiv_norm_eq_zero_iff liftClass shellAnn_subset_annC)
open MathlibExt.Analysis.Scattering.ShellClassBridge3D (ShellScalings exists_coercive
  shell_classBridge_of_consts shellCollar)
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)
open MathlibExt.Analysis.Scattering.UCOnTau3D (shellXt)

lemma sphereForm_G₁ (z v : E3) : sphereForm G₁ z v = ‖v‖ ^ 2 := by
  have hchr : ∀ k i j, PolarCapScatChart3D.chr G₁ z k i j = 0 := fun k i j => by
    simp [PolarCapScatChart3D.chr, PolarCapScatChart3D.chrL, PolarCapScatChart3D.dg,
      TensorChartClassWitness3D.fderiv_G₁]
  have hbil : ShellGlobalChart3D.chrBil G₁ z v v = 0 := by
    rw [ShellGlobalChart3D.chrBil_apply]
    simp [hchr]
  simp [sphereForm, hbil]

/-- `MetricTrueFamData` for the flat Euclidean witness class `K₁'` (used for non-room `m`). -/
def metricTrueFamData_K₁' : MetricTrueFamData K₁' where
  Rrest := 0
  cG := 1
  hUM :=
    { smooth := contDiff_const
      symm := fun _ u w => real_inner_comm w u
      cG_pos := one_pos
      cG_le_one := le_rfl
      coercive := fun _ v => by
        change 1 * ‖v‖ ^ 2 ≤ inner ℝ v v
        rw [real_inner_self_eq_norm_sq, one_mul]
      rest := fun _ _ _ _ => rfl }
  hG4 := contDiff_const
  τlo := 1 / 2
  R₁ := 2
  κh := 1 / 2
  κf := 1
  C₁ := 0
  hτlo := by norm_num
  hτrlo := by change (1 / 2 : ℝ) < 1; norm_num
  hrhiR₁ := by change (1 : ℝ) < 2; norm_num
  hκh := by norm_num
  hκf := one_pos
  hC₁ := le_rfl
  hceil := by change (1 / 5 : ℝ) / ((1 + 1 / 5) * 1) < 1 / 2; norm_num
  hhess := fun z hz1 hz2 v hv => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ hessG G₁ (fun y => ‖y‖) z v v
    rw [hessG_norm_tangent hz0 hv, sphereForm_G₁]
    have hinv : (1 / 2 : ℝ) ≤ ‖z‖⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (by linarith)]; exact hz2
    nlinarith [sq_nonneg ‖v‖]
  hfull := fun z _ _ v => by
    change 1 * ‖v‖ ^ 2 - 0 * inner ℝ z v ^ 2 ≤ sphereForm G₁ z v
    rw [sphereForm_G₁]; ring_nf; exact le_rfl

/-- **`CapSplit.ηfam` and explicit `HasClamp` for every curved `C⁴` convex shell metric `G`.**
Constructs a class family `Kof` carrying all 11 exports of `ShellRestCurved3D.exists_kof`
together with per-margin `UnitMetric` data `hUM m`, `ηfam m > 0`, and `HasClamp` proofs for
`ambientGeo (c.metric_eq.symm ▸ hUM m)` for EVERY `m : Fin 4 → ℝ` and EVERY chart
`c : ChartAt (Kof m)` with `c.η ≤ ηfam m`. -/
theorem capHasClamp_of_curved (sc : ShellScalings) {G : Form3D}
    (hGm : ThinCapDefs3D.SmoothMetric G) (hG4 : ContDiff ℝ 4 G) {τlo r₁ R : ℝ}
    (hτ : 0 < τlo) (hτ₁ : τlo ≤ r₁) (hR : 0 < R)
    (hfar : ∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z)
    (htan : ∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v)
    (hfull : ∃ κf > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v) :
    ∃ d > 0, d ≤ 1 ∧ ∃ κ' > 0, ∃ cG > 0, ∃ Kof : (Fin 4 → ℝ) → ChartClass,
      (∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
        (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
        (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
        (Kof m).l₂ = sc.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
        ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
          (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R)) ∧
      ∃ (Rrest cGum : (Fin 4 → ℝ) → ℝ)
        (hUM : ∀ m, UnitMetric (Kof m).G (Rrest m) (cGum m))
        (ηfam : (Fin 4 → ℝ) → ℝ), (∀ m, 0 < ηfam m) ∧
        ∀ m (c : ChartAt (Kof m)), c.η ≤ ηfam m →
          HasClamp c (ambientGeo (c.metric_eq.symm ▸ hUM m)) := by
  classical
  obtain ⟨κ, hκ0, hκv⟩ := htan
  obtain ⟨κf, hκf0, C₁, hC₁0, hfullv⟩ := hfull
  obtain ⟨cG_um, hUM⟩ := UnitMetric.of_isCoercive (R₀ := R - 1) (hG4.of_le (by norm_num))
    (fun x u w => hGm.symm x u w) (fun x => hGm.coercive x)
    (fun x hx u w => by rw [hfar x hx]; rfl)
  obtain ⟨cG, hcG, hcoer⟩ := exists_coercive hGm (isCompact_annC τlo R)
  obtain ⟨C, hC, hup⟩ := exists_upper hG4 (isCompact_annC τlo R)
  set κ' := κ / (R * C)
  have hκ'0 : 0 < κ' := by positivity
  set d := min 1 (κ' * cG * r₁ / 2)
  have hd0 : 0 < d := lt_min one_pos (by have := hτ.trans_le hτ₁; positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdc : d ≤ κ' * cG * r₁ / 2 := min_le_right _ _
  have hconvκ := hconv_of_sphereForm hτ hκ0 hC hκv hup
  have hhess_ann : ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      (κ' * cG) * ‖v‖ ^ 2 ≤ hessG G (fun y => ‖y‖) z v v := by
    intro z hz1 hz2 v hv
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hτ.trans_le hz1)
    have h1 := hconvκ z ⟨hz1, hz2⟩ v ((fderiv_norm_eq_zero_iff hz0 v).2 hv)
    rw [ShellClassBridge3D.norm_fderiv_norm hz0, mul_one] at h1
    have h2 := hcoer z ⟨hz1, hz2⟩ v
    calc (κ' * cG) * ‖v‖ ^ 2 = κ' * (cG * ‖v‖ ^ 2) := by ring
      _ ≤ κ' * G z v v := mul_le_mul_of_nonneg_left h2 hκ'0.le
      _ ≤ hessG G (fun y => ‖y‖) z v v := h1
  have hsub_ann : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
      ShellClassBridge3D.shellAnn r₁ R m ⊆ annC τlo R :=
    fun m hm z hz => ⟨by linarith [hz.1, hm 2], by linarith [hz.2, hm 3]⟩
  have hexK : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
      ∃ K : TensorChartClass3D.ChartClass, K.rlo = r₁ + m 2 ∧ K.rhi = R - m 3 ∧ K.dlo = d ∧
        K.dhi = d ∧ K.l₂ = sc.l₂ ∧ K.m₄ = m 1 ∧ K.ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
        K.κmin = κ' ∧ K.cG = cG ∧
        ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
          K.Mem O r d G (shellCollar r₁ R m) (shellXt R) := by
    intro m hm hle
    have hceil : d / ((1 + d) * (r₁ + m 2)) < κ' * cG := by
      have hpos : 0 < (1 + d) * (r₁ + m 2) := by have := hm 2; have := hτ.trans_le hτ₁; positivity
      have hge : r₁ ≤ (1 + d) * (r₁ + m 2) := by nlinarith [hm 2, hτ.trans_le hτ₁]
      rw [div_lt_iff₀ hpos]
      have : κ' * cG * r₁ ≤ κ' * cG * ((1 + d) * (r₁ + m 2)) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      nlinarith [mul_pos hκ'0 hcG]
    exact shell_classBridge_of_consts sc hd0 hd1 (hτ.le.trans hτ₁) hG4 hGm hm hle hκ'0 hcG
      (fun z hz u => hcoer z (hsub_ann m hm hz) u)
      (fun z hz u hu => hconvκ z (hsub_ann m hm hz) u hu) hceil
  let Kof : (Fin 4 → ℝ) → ChartClass := fun m =>
    if h : (∀ i, 0 < m i) ∧ r₁ + m 2 ≤ R - m 3 then liftClass G hG4 hGm (hexK m h.1 h.2).choose
    else K₁'
  have hKof_spec : ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
      (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
      (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
      (Kof m).l₂ = sc.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
        (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R) := by
    intro m hm hle
    have h : (∀ i, 0 < m i) ∧ r₁ + m 2 ≤ R - m 3 := ⟨hm, hle⟩
    dsimp only [Kof]
    rw [dite_eq_left h]
    obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10⟩ := (hexK m hm hle).choose_spec
    exact ⟨rfl, h8, h9, h1, h2, h3, h4, rfl, h5, h7, h10⟩
  -- Build `MetricTrueFamData (Kof m)` for EVERY `m : Fin 4 → ℝ`
  have hdata : ∀ m : Fin 4 → ℝ, Nonempty (MetricTrueFamData (Kof m)) := by
    intro m
    by_cases h : (∀ i, 0 < m i) ∧ r₁ + m 2 ≤ R - m 3
    · obtain ⟨_, _, _, hrlo, hrhi, _, hdhi, hKG, _, _, _⟩ := hKof_spec m h.1 h.2
      have hceil : (Kof m).dhi / ((1 + (Kof m).dhi) * (Kof m).rlo) < κ' * cG := by
        rw [hdhi, hrlo]
        have hpos : 0 < (1 + d) * (r₁ + m 2) := by
          have := h.1 2; have := hτ.trans_le hτ₁; positivity
        have hge : r₁ ≤ (1 + d) * (r₁ + m 2) := by nlinarith [h.1 2, hτ.trans_le hτ₁]
        rw [div_lt_iff₀ hpos]
        have : κ' * cG * r₁ ≤ κ' * cG * ((1 + d) * (r₁ + m 2)) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
        nlinarith [mul_pos hκ'0 hcG]
      refine ⟨{
        Rrest := R - 1
        cG := cG_um
        hUM := hKG.symm ▸ hUM
        hG4 := hKG.symm ▸ hG4
        τlo := τlo
        R₁ := R
        κh := κ' * cG
        κf := κf
        C₁ := C₁
        hτlo := hτ
        hτrlo := by rw [hrlo]; linarith [h.1 2]
        hrhiR₁ := by rw [hrhi]; linarith [h.1 3]
        hκh := mul_pos hκ'0 hcG
        hκf := hκf0
        hC₁ := hC₁0
        hceil := hceil
        hhess := fun z hz1 hz2 v hv => by
          have := hhess_ann z hz1 hz2 v hv; rwa [← hKG] at this
        hfull := fun z hz1 hz2 v => by
          have := hfullv z hz1 hz2 v; rwa [← hKG] at this }⟩
    · have hKeq : Kof m = K₁' := by dsimp only [Kof]; rw [dite_eq_right h]
      exact ⟨hKeq.symm ▸ metricTrueFamData_K₁'⟩
  let Dof : ∀ m, MetricTrueFamData (Kof m) := fun m => (hdata m).some
  have hcl : ∀ m, ∃ ηfam > 0, ∀ c : ChartAt (Kof m), c.η ≤ ηfam →
      HasClamp c (ambientGeo (c.metric_eq.symm ▸ (Dof m).hUM)) :=
    fun m => (Dof m).exists_hasClamp
  refine ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof_spec,
    fun m => (Dof m).Rrest, fun m => (Dof m).cG, fun m => (Dof m).hUM,
    fun m => (hcl m).choose, fun m => (hcl m).choose_spec.1,
    fun m => (hcl m).choose_spec.2⟩

/-- **`CapSplit.ηfam`, `fam`, and `fam_true` for every curved `C⁴` convex shell metric `G`.**
Constructs a class family `Kof` carrying all 11 exports of `ShellRestCurved3D.exists_kof`
together with `ηfam m > 0` and `fam m c` satisfying `TrueFam (Kof m) (fam m c)` for EVERY
`m : Fin 4 → ℝ` and EVERY chart `c : ChartAt (Kof m)` with `c.η ≤ ηfam m`. -/
theorem capTrueFam_of_curved (sc : ShellScalings) {G : Form3D}
    (hGm : ThinCapDefs3D.SmoothMetric G) (hG4 : ContDiff ℝ 4 G) {τlo r₁ R : ℝ}
    (hτ : 0 < τlo) (hτ₁ : τlo ≤ r₁) (hR : 0 < R)
    (hfar : ∀ z : E3, R - 1 ≤ ‖z‖ → G z = OuterShellBoundaryRigidityConditional3D.euclid3D z)
    (htan : ∃ κ > 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3, inner ℝ z v = 0 →
      κ * ‖v‖ ^ 2 ≤ sphereForm G z v)
    (hfull : ∃ κf > 0, ∃ C₁ ≥ 0, ∀ z : E3, τlo ≤ ‖z‖ → ‖z‖ ≤ R → ∀ v : E3,
      κf * ‖v‖ ^ 2 - C₁ * inner ℝ z v ^ 2 ≤ sphereForm G z v) :
    ∃ d > 0, d ≤ 1 ∧ ∃ κ' > 0, ∃ cG > 0, ∃ Kof : (Fin 4 → ℝ) → ChartClass,
      (∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → r₁ + m 2 ≤ R - m 3 →
        (Kof m).r = 0 ∧ (Kof m).κmin = κ' ∧ (Kof m).cG = cG ∧ (Kof m).rlo = r₁ + m 2 ∧
        (Kof m).rhi = R - m 3 ∧ (Kof m).dlo = d ∧ (Kof m).dhi = d ∧ (Kof m).G = G ∧
        (Kof m).l₂ = sc.l₂ ∧ (Kof m).ηbar = min (m 2 / 2) (m 3 / (2 * sc.l₂)) ∧
        ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₁ R) m →
          (Kof m).Mem O r d G (shellCollar r₁ R m) (shellXt R)) ∧
      ∃ ηfam : (Fin 4 → ℝ) → ℝ, (∀ m, 0 < ηfam m) ∧
        ∃ fam : ∀ m (c : ChartAt (Kof m)), CurveFamily c.ch,
          ∀ m (c : ChartAt (Kof m)), c.η ≤ ηfam m → TrueFam (Kof m) (fam m c) := by
  obtain ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof, _, _, hUM, ηfam, hηfam, hClamp⟩ :=
    capHasClamp_of_curved sc hGm hG4 hτ hτ₁ hR hfar htan hfull
  exact ⟨d, hd0, hd1, κ', hκ'0, cG, hcG, Kof, hKof, ηfam, hηfam,
    fun m => famOfClamp (hUM m) (ηfam m) (hClamp m),
    fun m _ hc => trueFam_famOfClamp (hUM m) (hClamp m) hc⟩

end Instances

end MathlibExt.Analysis.Scattering.CapCoverTrueFam3D

