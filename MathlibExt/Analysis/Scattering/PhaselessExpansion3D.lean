/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessReciprocity3D

/-!
# The intensity as a far field of three sources

Write `F[s](ω) = ∫ e^{-ik⟨y,ω⟩} s(y) dy` (`farFieldInt`). For a source `g ∈ L¹ ∩ L²` and a
point `x`, with `e = e^{-ik⟨x,ω⟩}`,

  `|e + F[g](ω)|² - 1 = F[a](ω) + F[b](ω) + F[c](ω)`,

`a(z) = g(z + x)`, `b(z) = conj g(x - z)`, `c(z) = ∫ g(z + y) conj g(y) dy` (the
autocorrelation). If `g = 0` off `closedBall 0 ρ`, then `a = 0` off `closedBall (-x) ρ`,
`b = 0` off `closedBall x ρ` and `c = 0` off `closedBall 0 (2ρ)`: three balls with centres
`-x, x, 0` on one line, which is the geometry of the three-ball separation lemma.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set Function
open scoped RealInnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.PhaselessSeparation3D

/-- The far-field kernel `e^{-ik⟨y,ω⟩}`. -/
def ffKernel (k : ℝ) (ω y : R3) : ℂ := Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))

theorem farFieldInt_eq (k : ℝ) (s : R3 → ℂ) (ω : R3) :
    farFieldInt k s ω = ∫ y, ffKernel k ω y * s y := rfl

theorem ffKernel_add (k : ℝ) (ω a b : R3) :
    ffKernel k ω (a + b) = ffKernel k ω a * ffKernel k ω b := by
  unfold ffKernel
  rw [← Complex.exp_add, inner_add_left]
  push_cast; ring_nf

theorem conj_ffKernel (k : ℝ) (ω a : R3) : conj (ffKernel k ω a) = ffKernel k ω (-a) := by
  unfold ffKernel
  rw [← Complex.exp_conj, inner_neg_left]
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring_nf

theorem norm_ffKernel (k : ℝ) (ω a : R3) : ‖ffKernel k ω a‖ = 1 := by
  unfold ffKernel
  rw [show -(Complex.I * (k : ℂ) * (⟪a, ω⟫ : ℂ)) = ((-(k * ⟪a, ω⟫) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem ffKernel_mul_conj (k : ℝ) (ω a : R3) : ffKernel k ω a * conj (ffKernel k ω a) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ffKernel]; simp

theorem continuous_ffKernel (k : ℝ) (ω : R3) : Continuous (ffKernel k ω) := by
  unfold ffKernel; fun_prop

theorem planeWaveFun_neg (k : ℝ) (ω x : R3) : planeWaveFun k (-ω) x = ffKernel k ω x := by
  unfold planeWaveFun ffKernel
  rw [inner_neg_right]; push_cast; ring_nf

theorem integrable_conj {g : R3 → ℂ} (hg : Integrable g) : Integrable fun y => conj (g y) :=
  hg.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg.1)
    (Eventually.of_forall fun y => by simp)

theorem memLp_conj {g : R3 → ℂ} (hg : MemLp g 2) : MemLp (fun y => conj (g y)) 2 :=
  hg.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun y => by simp)

/-- The autocorrelation `c(z) = ∫ g(z + y) conj g(y) dy`. -/
def autoCorr (g : R3 → ℂ) (z : R3) : ℂ := ∫ y, g (z + y) * conj (g y)

theorem integrable_autoCorr_prod {g : R3 → ℂ} (hg : Integrable g) :
    Integrable (fun p : R3 × R3 => g (p.1 + p.2) * conj (g p.2))
      ((volume : Measure R3).prod volume) := by
  have hH : Integrable (fun p : R3 × R3 => g p.1 * conj (g p.2))
      ((volume : Measure R3).prod volume) := hg.mul_prod (integrable_conj hg)
  exact (measurePreserving_add_prod volume volume).integrable_comp_of_integrable hH

theorem integrable_autoCorr {g : R3 → ℂ} (hg : Integrable g) : Integrable (autoCorr g) :=
  (integrable_autoCorr_prod hg).integral_prod_left

theorem norm_autoCorr_le {g : R3 → ℂ} (hg2 : MemLp g 2) (z : R3) :
    ‖autoCorr g z‖ ≤ ∫ y, ‖g y‖ ^ 2 := by
  have hsq : Integrable fun y => ‖g y‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).1 hg2
  have hsq' : Integrable fun y => ‖g (z + y)‖ ^ 2 := hsq.comp_add_left z
  have hb : Integrable fun y => (‖g (z + y)‖ ^ 2 + ‖g y‖ ^ 2) / 2 := (hsq'.add hsq).div_const 2
  refine (norm_integral_le_of_norm_le hb (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖g (z + y)‖ - ‖g y‖)]
  · rw [integral_div, integral_add hsq' hsq,
      integral_add_left_eq_self (fun y => ‖g y‖ ^ 2) z]
    ring

theorem memLp_autoCorr {g : R3 → ℂ} (hg : Integrable g) (hg2 : MemLp g 2) :
    MemLp (autoCorr g) 2 := by
  have hac := integrable_autoCorr hg
  rw [memLp_two_iff_integrable_sq_norm hac.1]
  refine (hac.norm.const_mul (∫ y, ‖g y‖ ^ 2)).mono' (hac.1.norm.pow 2) ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (norm_autoCorr_le hg2 z) (norm_nonneg _)

theorem autoCorr_eq_zero {g : R3 → ℂ} {ρ : ℝ} (hsupp : ∀ y : R3, ρ < ‖y‖ → g y = 0) {z : R3}
    (hz : 2 * ρ < ‖z‖) : autoCorr g z = 0 := by
  unfold autoCorr
  rw [← integral_zero R3 ℂ]
  congr 1; funext y
  by_cases hy : ρ < ‖y‖
  · rw [hsupp y hy]; simp
  · have : ρ < ‖z + y‖ := by
      have := norm_sub_norm_le z (-y)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith [not_lt.1 hy]
    rw [hsupp _ this]; simp

/-- `conj(e) · F[g] = F[g(· + x)]`. -/
theorem conj_mul_farFieldInt (k : ℝ) (g : R3 → ℂ) (x ω : R3) :
    conj (ffKernel k ω x) * farFieldInt k g ω = farFieldInt k (fun z => g (z + x)) ω := by
  rw [farFieldInt_eq, farFieldInt_eq, ← integral_const_mul,
    ← integral_add_right_eq_self (fun y => conj (ffKernel k ω x) * (ffKernel k ω y * g y)) x]
  congr 1; funext z
  rw [ffKernel_add]
  linear_combination (ffKernel k ω z * g (z + x)) * ffKernel_mul_conj k ω x

/-- `conj(conj(e) · F[g]) = F[conj g(x - ·)]`. -/
theorem conj_conj_mul_farFieldInt (k : ℝ) (g : R3 → ℂ) (x ω : R3) :
    conj (conj (ffKernel k ω x) * farFieldInt k g ω) =
      farFieldInt k (fun z => conj (g (x - z))) ω := by
  rw [conj_mul_farFieldInt, farFieldInt_eq, farFieldInt_eq, ← integral_conj,
    ← integral_neg_eq_self (fun w => ffKernel k ω w * conj (g (x - w)))]
  congr 1; funext z
  rw [map_mul, conj_ffKernel, sub_neg_eq_add, add_comm x z]

/-- `F[g] · conj F[g] = F[autoCorr g]` (Fubini). -/
theorem farFieldInt_mul_conj (k : ℝ) {g : R3 → ℂ} (hg : Integrable g) (ω : R3) :
    farFieldInt k g ω * conj (farFieldInt k g ω) = farFieldInt k (autoCorr g) ω := by
  have hF2 : Integrable (uncurry fun z y : R3 => ffKernel k ω z * (g (z + y) * conj (g y)))
      ((volume : Measure R3).prod volume) :=
    (integrable_autoCorr_prod hg).bdd_mul (c := 1)
      ((continuous_ffKernel k ω).comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => (norm_ffKernel k ω p.1).le)
  rw [farFieldInt_eq, farFieldInt_eq, ← integral_conj, ← integral_const_mul]
  calc ∫ y, (∫ y, ffKernel k ω y * g y) * conj (ffKernel k ω y * g y)
      = ∫ y, ∫ z, ffKernel k ω z * (g (z + y) * conj (g y)) := by
        congr 1; funext y
        rw [← integral_mul_const,
          ← integral_add_right_eq_self (fun w => ffKernel k ω w * g w *
            conj (ffKernel k ω y * g y)) y]
        congr 1; funext z
        rw [ffKernel_add, map_mul]
        linear_combination (ffKernel k ω z * g (z + y) * conj (g y)) * ffKernel_mul_conj k ω y
    _ = ∫ z, ∫ y, ffKernel k ω z * (g (z + y) * conj (g y)) :=
        (integral_integral_swap hF2).symm
    _ = ∫ z, ffKernel k ω z * autoCorr g z := by
        congr 1; funext z
        rw [integral_const_mul]; rfl

/-- **The intensity expansion.** `|e + F[g]|² - 1 = F[a] + F[b] + F[c]`. -/
theorem norm_sq_sub_one_eq (k : ℝ) {g : R3 → ℂ} (hg : Integrable g) (x ω : R3) :
    ((‖ffKernel k ω x + farFieldInt k g ω‖ ^ 2 : ℝ) : ℂ) - 1 =
      farFieldInt k (fun z => g (z + x)) ω + farFieldInt k (fun z => conj (g (x - z))) ω +
        farFieldInt k (autoCorr g) ω := by
  set e := ffKernel k ω x
  set s := farFieldInt k g ω
  have h1 : ((‖e + s‖ ^ 2 : ℝ) : ℂ) = conj (e + s) * (e + s) := by
    rw [Complex.conj_mul']; push_cast; rfl
  have hee : conj e * e = 1 := by rw [mul_comm]; exact ffKernel_mul_conj k ω x
  rw [h1, ← conj_mul_farFieldInt, ← conj_conj_mul_farFieldInt, ← farFieldInt_mul_conj k hg]
  simp only [map_add, map_mul, Complex.conj_conj]
  linear_combination hee

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
