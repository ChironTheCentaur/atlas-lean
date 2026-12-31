/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UCOnTau3D
public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/-!
# The global `d^s_g` and `I_g` on the shell, in Euclidean coordinates (tensor rigidity A9)

The end theorem's `X`, `ds` and `nullF` stay abstract until the global objects exist. This file
builds them on `ℝ³` in Euclidean coordinates, for a `C³` metric `G` (`ThinCapDefs3D.SmoothMetric`):

* `shellChart R G hG`: the chart with `x = R² - ‖z‖²`, region the ball `‖z‖ < R`, the constant
  standard frame `eᵢ`, the coordinate Christoffel symbols `Γ = chr G` and metric `G`. It is the
  chart that `UCOnTau3D.ucOnTau_shell` is instantiated with (`F = 0`), with coframe `shellCoframe`
  (`isCoframe_shellChart`).
* `dsG = (shellChart R G hG).dsF 0`, the symmetric `g`-gradient of a one-form;
  `dsG_apply`: `(dsG v)_{ij} = (∂ᵢvⱼ + ∂ⱼvᵢ)/2 - Σₖ Γᵏᵢⱼ vₖ`. The weak form is
  `UCOnTau3D.wds (shellChart R G hG) 0`.
* `IsGGeodesic G γ γ'`: `γ' = γ̇` and `γ̈ᵏ = -Σ Γᵏᵢⱼ γ̇ⁱ γ̇ʲ`; `IgRay R f γ γ'`, the ray integral
  of `f` along `γ`, with `f` extended by `0` beyond `∂M` (the indicator of the ball);
  `NullG R G f`: `I_g f = 0` on every `g`-geodesic.
* `isGGeodesic_of_family`, `nullG_family`: every curve of a geodesic `CurveFamily` of `shellChart`
  is a `g`-geodesic, and its ray integral (the integrand of `LocalInjectivity3D.rayI`, also
  `BF 0`) vanishes when `NullG` holds.

Frame components `f(Vᵢ, Vⱼ)` on the cap charts (the pointwise frame change to `wdsF`, row A5) are
not here.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Amer.
Math. Soc. 29 (2016); arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellGlobalChart3D

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (e chr contDiff_chr Form3D)
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D

/-! ## The chart -/

/-- The defining function of the ball of radius `R`: `R² - ‖z‖²`. -/
def shellX (R : ℝ) (z : E3) : ℝ := R ^ 2 - ‖z‖ ^ 2

lemma contDiff_shellX (R : ℝ) : ContDiff ℝ ⊤ (shellX R) :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

lemma shellX_pos {R : ℝ} {z : E3} (hz : z ∈ Metric.ball (0 : E3) R) : 0 < shellX R z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  simp only [shellX]; nlinarith

lemma metric_pos {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G) (z a : E3) (ha : a ≠ 0) :
    0 < G z a a := by
  obtain ⟨C, hC, hCa⟩ := hG.coercive z
  have := hCa a
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  exact lt_of_lt_of_le (by positivity) this

lemma norm_iteratedFDeriv_const_le (c : E3) (z : E3) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun _ : E3 => c) z‖ ≤ ‖c‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [iteratedFDeriv_const_of_ne hm.ne']; simp

/-- **The global Euclidean chart of the shell.** `x = R² - ‖z‖²` on the ball `‖z‖ < R`, the
standard frame, `Γ` the coordinate Christoffel symbols of `G`, metric `G`. -/
def shellChart (R : ℝ) (G : Form3D) (hG : ThinCapDefs3D.SmoothMetric G) : ScatChart where
  x := shellX R
  region := Metric.ball 0 R
  frame _ i := e i
  Γ z k i j := chr G z k i j
  g := G
  frameC2 := 1
  isOpen_region := Metric.isOpen_ball
  contDiffOn_x := ((contDiff_shellX R).of_le le_top).contDiffOn
  x_pos _ hz := shellX_pos hz
  contDiff_frame _ := contDiff_const
  frame_bound z _ i m _ := (norm_iteratedFDeriv_const_le (e i) z m).trans (by simp [e])
  contDiff_Γ k i j := contDiff_chr (n := 1) (hG.smooth.of_le (by norm_num)) (metric_pos hG) k i j
  contDiff_g := hG.smooth
  g_symm := hG.symm
  g_pos := metric_pos hG

variable {R : ℝ} {G : Form3D} {hG : ThinCapDefs3D.SmoothMetric G}

@[simp] lemma shellChart_frame (z : E3) (i : Fin 3) : (shellChart R G hG).frame z i = e i := rfl
@[simp] lemma shellChart_region : (shellChart R G hG).region = Metric.ball 0 R := rfl
@[simp] lemma shellChart_Γ (z : E3) (k i j : Fin 3) :
    (shellChart R G hG).Γ z k i j = chr G z k i j := rfl

/-- The coframe of the standard frame: the coordinate projections. -/
def shellCoframe (_ : E3) (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The standard frame is a basis everywhere, with coframe the coordinate projections. -/
theorem isCoframe_shellChart (U : Set E3) : IsCoframe (shellChart R G hG) shellCoframe U where
  dual z _ i j := by
    by_cases h : i = j
    · subst h; simp [shellCoframe, e]
    · simp [shellCoframe, e, h]
  span z _ a := by
    ext l
    simp [shellCoframe, e, Pi.single_apply]

lemma continuous_shellCoframe (i : Fin 3) : Continuous fun z : E3 => shellCoframe z i :=
  continuous_const

/-! ## The symmetric `g`-gradient -/

/-- **The global symmetric gradient** `d^s_g v` of a one-form (Euclidean components). -/
def dsG (R : ℝ) (G : Form3D) (hG : ThinCapDefs3D.SmoothMetric G) (v : E3 → Vec3C) :
    E3 → Sym6 :=
  (shellChart R G hG).dsF 0 v

/-- `d^s_g` in coordinates: `(∂ᵢvⱼ + ∂ⱼvᵢ)/2 - Σₖ Γᵏᵢⱼ vₖ`. -/
theorem dsG_apply (v : E3 → Vec3C) (z : E3) :
    dsG R G hG v z = toSym6 fun i j =>
      (fderiv ℝ (fun y => v y j) z (e i) + fderiv ℝ (fun y => v y i) z (e j)) / 2 -
        ∑ k, ((chr G z k i j + chr G z k j i) / 2 : ℝ) * v z k := by
  simp only [dsG, ScatChart.dsF, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_smul]
  rfl

/-! ## Geodesics and the ray transform -/

/-- `γ` is a `g`-geodesic with velocity `γ'`, in coordinates: `γ̇ = γ'`,
`γ̈ᵏ = -Σᵢⱼ Γᵏᵢⱼ γ'ⁱ γ'ʲ`. -/
def IsGGeodesic (G : Form3D) (γ γ' : ℝ → E3) : Prop :=
  ∀ t, HasDerivAt γ (γ' t) t ∧ HasDerivAt γ'
    (WithLp.toLp 2 fun k => -∑ i, ∑ j, chr G (γ t) k i j * γ' t i * γ' t j) t

/-- **The ray integral** `I_g f` along `γ`: `∫ 1_M(γ t) ⟪γ' ⊗ γ', f(γ t)⟫ dt`, with `f` extended
by `0` beyond `∂M` (`M` the ball `‖z‖ < R`). -/
def IgRay (R : ℝ) (f : E3 → Sym6) (γ γ' : ℝ → E3) : ℂ :=
  ∫ t : ℝ, (Metric.ball (0 : E3) R).indicator (fun _ => (1 : ℂ)) (γ t) *
    ⟪symPair (γ' t), f (γ t)⟫_ℂ

/-- **`I_g f = 0`**: the ray integral of `f` vanishes along every `g`-geodesic. -/
def NullG (R : ℝ) (G : Form3D) (f : E3 → Sym6) : Prop :=
  ∀ γ γ' : ℝ → E3, IsGGeodesic G γ γ' → IgRay R f γ γ' = 0

/-- In the standard frame, frame components of a velocity are its coordinates. -/
lemma sum_smul_e (a : E3) : ∑ i, a i • e i = a := by
  ext l; simp [e, Pi.single_apply]

/-- **Every curve of a geodesic family of `shellChart` is a `g`-geodesic**, with velocity the
family's `vel`. -/
theorem isGGeodesic_of_family (fam : CurveFamily (shellChart R G hG)) (hg : fam.IsGeodesic)
    (z : E3) (lam θ : ℝ) : IsGGeodesic G (fam.γ z lam θ) (fam.vel z lam θ) := fun t => by
  refine ⟨?_, hg z lam θ t⟩
  have h := fam.hasDerivAt_γ z lam θ t
  simp only [shellChart_frame, sum_smul_e] at h
  exact h

/-- **`NullG` kills every curve integral of a geodesic family of `shellChart`**: the integrand of
`LocalInjectivity3D.rayI` (`∫ 1_Ω(γ t) ⟪γ̇ ⊗ γ̇, f(γ t)⟫`). -/
theorem nullG_family {f : E3 → Sym6} (hf : NullG R G f) (fam : CurveFamily (shellChart R G hG))
    (hg : fam.IsGeodesic) (z : E3) (lam θ : ℝ) :
    ∫ t : ℝ, (shellChart R G hG).region.indicator (fun _ => (1 : ℂ)) (fam.γ z lam θ t) *
      ⟪symPair (fam.vel z lam θ t), f (fam.γ z lam θ t)⟫_ℂ = 0 :=
  hf _ _ (isGGeodesic_of_family fam hg z lam θ)

/-- The same for `BF` at `F = 0`. -/
theorem nullG_BF_zero {f : E3 → Sym6} (hf : NullG R G f) (fam : CurveFamily (shellChart R G hG))
    (hg : fam.IsGeodesic) (z : E3) (lam θ : ℝ) : fam.BF 0 f z lam θ = 0 := by
  have h := nullG_family hf fam hg z lam θ
  simpa [CurveFamily.BF] using h

end MathlibExt.Analysis.Scattering.ShellGlobalChart3D
