/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D
public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: the conjugated weak form (rung M3, part 1)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)) build complex geometric optics
solutions `u = e^{-x·ζ}(a + r)` of `L_{A,q} u = 0`, `L_{A,q} = ∑ⱼ (Dⱼ + Aⱼ)² + q`, `D = -i∇`, from
a Carleman estimate for the conjugated operator `e^{x·ζ} L_{A,q} e^{-x·ζ}`. Rung M2
(`BoundedMagneticCalderonCarleman3D.kuCarleman`) proves that estimate for the pairing
`⟨L_ζ u, v⟩ + magQ (-iA) (iA) (A·A + q + 2i A·ζ) u v`, `L_ζ = -Δ + 2ζ·∇`. This file proves that
this pairing **is** the weak form of the conjugated operator, in the exact form the statement
file (`IsMagSol`, rung M0) uses, for `H¹` functions `u` (not only Schwartz ones), and that the
adjoint problem lies in the same class, so that the M2 estimate is the one Hahn–Banach needs.
This is published mathematics; the file is a formalization.

## Main results

* `ez ζ x = e^{x·ζ}`, `pd_ez`, `ez_neg_mul`.
* `hasWeakGradIn_ez_mul`: `u ∈ H¹(ball)` with gradient `G` ⇒ `e^{x·ζ} u` has gradient
  `e^{x·ζ}(G + ζ u)`.
* `kuWeak ζ A q u G ψ`: the weak form
  `∫ ∑ⱼ (Gⱼ ∂ⱼψ + 2ζⱼ Gⱼ ψ - i Aⱼ Gⱼ ψ + i Aⱼ u ∂ⱼψ) + kuZero u ψ`
  (bilinear in `u` and the test `ψ`).
* `magSolForm_conj` (**the identification**): for `ζ·ζ = 0`, the `IsMagSol` form of
  `w = e^{-x·ζ} u` (gradient `e^{-x·ζ}(G - ζu)`) against `φ = e^{x·ζ} ψ` equals
  `kuWeak ζ A q u G ψ`.
* `isMagSol_of_kuWeak`: `kuWeak … ψ = 0` for every test `ψ` in the ball ⇒ `IsMagSol R' A q w`.
* `magCarleman_adjoint`: the adjoint estimate (`L_ζ* = L_{-ζ̄}`, `magQ*` in the same class),
  with the same constants, from `HasMagCarlemanEst`.
* `kuWeak_schwartz`: for `u, v ∈ 𝓢`, `kuWeak ζ A q u ∂u v̄ = crPair (crZetaOp ζ u) v +
  magQ (kuDrift A) (kuDrift' A) (kuZero A q ζ) u v` (the M2 pairing).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D

open MeasureTheory Metric ComplexConjugate SchwartzMap LineDeriv
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (pd_mul integrable_ball_mul_test continuous_pd hasCompactSupport_pd
    pd_eq_zero_of_notMem_tsupport)
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract (crPair crZetaOp ej)

/-! ## Section 1: the exponential weight `e^{x·ζ}` -/

/-- The real-linear form `x ↦ x·ζ = ∑ⱼ ζⱼ xⱼ`. -/
def linZ (ζ : Fin 3 → ℂ) : R3 →L[ℝ] ℂ :=
  ∑ j, ζ j • (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ))

theorem linZ_apply (ζ : Fin 3 → ℂ) (x : R3) : linZ ζ x = ∑ j, ζ j * (x j : ℂ) := by
  simp [linZ]

/-- `e^{x·ζ}`. -/
def ez (ζ : Fin 3 → ℂ) (x : R3) : ℂ := Complex.exp (linZ ζ x)

theorem contDiff_ez (ζ : Fin 3 → ℂ) : ContDiff ℝ (⊤ : ℕ∞) (ez ζ) :=
  Complex.contDiff_exp.comp (linZ ζ).contDiff

theorem pd_ez (ζ : Fin 3 → ℂ) (j : Fin 3) (x : R3) : pd j (ez ζ) x = ζ j * ez ζ x := by
  have h : HasFDerivAt (ez ζ) (Complex.exp (linZ ζ x) • linZ ζ) x :=
    (Complex.hasDerivAt_exp (linZ ζ x)).comp_hasFDerivAt x (linZ ζ).hasFDerivAt
  have hl : linZ ζ (EuclideanSpace.single j 1) = ζ j := by
    rw [linZ_apply]; simp [apply_ite (fun r : ℝ => (r : ℂ))]
  rw [pd, h.fderiv, FunLike.coe_smul, Pi.smul_apply, hl, smul_eq_mul, ez, mul_comm]

theorem ez_neg_mul (ζ : Fin 3 → ℂ) (x : R3) : ez (-ζ) x * ez ζ x = 1 := by
  rw [ez, ez, ← Complex.exp_add, linZ_apply, linZ_apply, ← Finset.sum_add_distrib]
  simp

theorem norm_ez_le (ζ : Fin 3 → ℂ) (x : R3) : ‖ez ζ x‖ ≤ Real.exp (‖linZ ζ‖ * ‖x‖) :=
  (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((linZ ζ).le_opNorm x))

theorem memLp_ez_ball (ζ : Fin 3 → ℂ) (R' : ℝ) :
    MemLp (ez ζ) ⊤ (volume.restrict (ball (0 : R3) R')) := by
  refine memLp_top_of_bound (contDiff_ez ζ).continuous.aestronglyMeasurable
    (Real.exp (‖linZ ζ‖ * R')) ?_
  rw [ae_restrict_iff' measurableSet_ball]
  refine Filter.Eventually.of_forall fun x hx => (norm_ez_le ζ x).trans ?_
  rw [mem_ball_zero_iff] at hx
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _))

/-! ## Section 2: test functions and integrability bookkeeping -/

/-- Continuous, compactly supported, zero off `ball 0 R'`: the multipliers that make
`L²(ball)` functions integrable. -/
def IsTB (R' : ℝ) (b : R3 → ℂ) : Prop :=
  Continuous b ∧ HasCompactSupport b ∧ ∀ x, x ∉ ball (0 : R3) R' → b x = 0

theorem IsTB.of_test {R' : ℝ} {φ : R3 → ℂ} (h : IsTestIn R' φ) : IsTB R' φ :=
  ⟨h.1.continuous, h.2.1, fun _ hx => image_eq_zero_of_notMem_tsupport fun h' => hx (h.2.2 h')⟩

theorem IsTB.of_test_pd {R' : ℝ} {φ : R3 → ℂ} (h : IsTestIn R' φ) (j : Fin 3) :
    IsTB R' (pd j φ) :=
  ⟨continuous_pd h.1 j, hasCompactSupport_pd h.2.1 j,
    fun _ hx => pd_eq_zero_of_notMem_tsupport (fun h' => hx (h.2.2 h')) j⟩

theorem IsTB.mul_left {R' : ℝ} {b c : R3 → ℂ} (hb : IsTB R' b) (hc : Continuous c) :
    IsTB R' (fun x => c x * b x) :=
  ⟨hc.mul hb.1, hb.2.1.mul_left, fun x hx => by simp [hb.2.2 x hx]⟩

theorem IsTB.integrable {R' : ℝ} {P b : R3 → ℂ} (hb : IsTB R' b)
    (hP : MemLp P 2 (volume.restrict (ball (0 : R3) R'))) :
    Integrable (fun x => P x * b x) volume :=
  integrable_ball_mul_test hP hb.1 hb.2.1 hb.2.2

theorem isTestIn_ez_mul {R' : ℝ} (ζ : Fin 3 → ℂ) {φ : R3 → ℂ} (h : IsTestIn R' φ) :
    IsTestIn R' (fun x => ez ζ x * φ x) :=
  ⟨(contDiff_ez ζ).mul h.1, h.2.1.mul_left,
    (tsupport_mul_subset_right (f := ez ζ) (g := φ)).trans h.2.2⟩

/-- `L^∞ × L²(ball) ⊆ L²(ball)`. -/
theorem memLp_ball_top_mul {R' : ℝ} {a P : R3 → ℂ} (ha : MemLp a ⊤ volume)
    (hP : MemLp P 2 (volume.restrict (ball (0 : R3) R'))) :
    MemLp (fun x => a x * P x) 2 (volume.restrict (ball (0 : R3) R')) :=
  ha.restrict _ |>.mul (r := 2) hP

/-! ## Section 3: the weak gradient of `e^{x·ζ} u` -/

/-- `u ∈ H¹(ball)` with gradient `G` ⇒ `e^{x·ζ} u ∈ H¹(ball)` with gradient `e^{x·ζ}(G + ζ u)`. -/
theorem hasWeakGradIn_ez_mul {R' : ℝ} {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (ζ : Fin 3 → ℂ)
    (h : HasWeakGradIn R' u G) :
    HasWeakGradIn R' (fun x => ez ζ x * u x) (fun j x => ez ζ x * (G j x + ζ j * u x)) := by
  obtain ⟨hu, hG, hw⟩ := h
  have hE := memLp_ez_ball ζ R'
  refine ⟨hE.mul (r := 2) hu, fun j => hE.mul (r := 2) ((hG j).add (hu.const_mul (ζ j))),
    fun φ hφ j => ?_⟩
  have h1 := hw _ (isTestIn_ez_mul ζ hφ) j
  have hpd : ∀ x, pd j (fun y => ez ζ y * φ y) x = ez ζ x * pd j φ x + ζ j * (ez ζ x * φ x) :=
    fun x => by rw [pd_mul (contDiff_ez ζ) hφ.1, pd_ez]; ring
  simp_rw [hpd] at h1
  have tb1 := (IsTB.of_test_pd hφ j).mul_left (contDiff_ez ζ).continuous
  have tb2 := (IsTB.of_test hφ).mul_left (contDiff_ez ζ).continuous
  have i1 := tb1.integrable hu
  have i2 := (tb2.integrable hu).const_mul (ζ j)
  have i3 := tb2.integrable (hG j)
  have e1 : ∫ x, u x * (ez ζ x * pd j φ x + ζ j * (ez ζ x * φ x)) =
      (∫ x, u x * (ez ζ x * pd j φ x)) + ζ j * ∫ x, u x * (ez ζ x * φ x) := by
    rw [← integral_const_mul, ← integral_add i1 i2]
    congr 1; funext x; ring
  have e2 : ∫ x, ez ζ x * (G j x + ζ j * u x) * φ x =
      (∫ x, G j x * (ez ζ x * φ x)) + ζ j * ∫ x, u x * (ez ζ x * φ x) := by
    rw [← integral_const_mul, ← integral_add i3 i2]
    congr 1; funext x; ring
  have e3 : ∫ x, ez ζ x * u x * pd j φ x = ∫ x, u x * (ez ζ x * pd j φ x) := by
    congr 1; funext x; ring
  rw [e3, e2]
  rw [e1] at h1
  linear_combination h1

/-! ## Section 4: the conjugated weak form and the identification -/

/-- The `IsMagSol` form of `w` (weak gradient `Gw`) against the test `φ`:
`∑ⱼ ∫ (-i Gwⱼ + Aⱼ w)(i ∂ⱼφ + Aⱼ φ) + ∫ q w φ`. `IsMagSol R' A q w` says exactly that it vanishes
for every test `φ` in the ball (`isMagSol_iff`). -/
def magSolForm (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ)
    (φ : R3 → ℂ) : ℂ :=
  (∑ j, ∫ x, (-Complex.I * Gw j x + A j x * w x) * (Complex.I * pd j φ x + A j x * φ x)) +
    ∫ x, q x * w x * φ x

theorem isMagSol_iff (R' : ℝ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (w : R3 → ℂ) :
    IsMagSol R' A q w ↔
      ∃ Gw : Fin 3 → R3 → ℂ, HasWeakGradIn R' w Gw ∧ ∀ φ, IsTestIn R' φ →
        magSolForm A q w Gw φ = 0 :=
  Iff.rfl

/-- The integrand of the conjugated weak form,
`∑ⱼ (Gⱼ ∂ⱼψ + 2ζⱼ Gⱼ ψ - i Aⱼ Gⱼ ψ + i Aⱼ u ∂ⱼψ) + (A·A + q + 2i A·ζ) u ψ`. -/
def kuWeakDens (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (u : R3 → ℂ)
    (G : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, (G j x * pd j ψ x + 2 * ζ j * G j x * ψ x + -Complex.I * A j x * G j x * ψ x +
    Complex.I * A j x * u x * pd j ψ x)) + kuZero A q ζ x * u x * ψ x

/-- The weak form of `e^{x·ζ} L_{A,q} e^{-x·ζ}` on `u` (weak gradient `G`), tested against `ψ`
(bilinear). For Schwartz `u` and `ψ = v̄` it is M2's pairing (`kuWeak_schwartz`). -/
def kuWeak (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (u : R3 → ℂ)
    (G : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ) : ℂ :=
  ∫ x, kuWeakDens ζ A q u G ψ x

section Identification

variable {R' : ℝ} {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ} {u : R3 → ℂ}
  {G : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}

/-- **The conjugated weak form is the weak form of `L_{A,q}`** (`ζ·ζ = 0`): the `IsMagSol` form
of `w = e^{-x·ζ} u`, with gradient `e^{-x·ζ}(G - ζu)`, against `φ = e^{x·ζ} ψ` equals
`kuWeak ζ A q u G ψ`. -/
theorem magSolForm_conj (hζ : ∑ j, ζ j ^ 2 = 0) (h : HasWeakGradIn R' u G)
    (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (hψ : IsTestIn R' ψ) :
    magSolForm A q (fun x => ez (-ζ) x * u x) (fun j x => ez (-ζ) x * (G j x + (-ζ) j * u x))
        (fun x => ez ζ x * ψ x) = kuWeak ζ A q u G ψ := by
  obtain ⟨hu, hG, hw⟩ := h
  have tψ := IsTB.of_test hψ
  have tp := IsTB.of_test_pd hψ
  have hpd : ∀ j x, pd j (fun y => ez ζ y * ψ y) x = ez ζ x * pd j ψ x + ζ j * ez ζ x * ψ x :=
    fun j x => by rw [pd_mul (contDiff_ez ζ) hψ.1, pd_ez]
  -- the pieces
  set Y : Fin 3 → R3 → ℂ := fun j x => G j x + Complex.I * (A j x * u x) with hY
  set X : Fin 3 → R3 → ℂ := fun j x => 2 * ζ j * G j x + -Complex.I * (A j x * G j x) +
    A j x * (A j x * u x) + 2 * Complex.I * ζ j * (A j x * u x) with hX
  have hAu : ∀ j, MemLp (fun x => A j x * u x) 2 (volume.restrict (ball (0 : R3) R')) :=
    fun j => memLp_ball_top_mul (hA j) hu
  have hAG : ∀ j, MemLp (fun x => A j x * G j x) 2 (volume.restrict (ball (0 : R3) R')) :=
    fun j => memLp_ball_top_mul (hA j) (hG j)
  have hYm : ∀ j, MemLp (Y j) 2 (volume.restrict (ball (0 : R3) R')) :=
    fun j => (hG j).add ((hAu j).const_mul Complex.I)
  have hXm : ∀ j, MemLp (X j) 2 (volume.restrict (ball (0 : R3) R')) := fun j =>
    ((((hG j).const_mul (2 * ζ j)).add ((hAG j).const_mul (-Complex.I))).add
      (memLp_ball_top_mul (hA j) (hAu j))).add ((hAu j).const_mul (2 * Complex.I * ζ j))
  have hqu : MemLp (fun x => q x * u x) 2 (volume.restrict (ball (0 : R3) R')) :=
    memLp_ball_top_mul hq hu
  -- each `j`-term of the `IsMagSol` form
  have hj : ∀ j, ∫ x, (-Complex.I * (ez (-ζ) x * (G j x + (-ζ) j * u x)) +
      A j x * (ez (-ζ) x * u x)) *
      (Complex.I * pd j (fun y => ez ζ y * ψ y) x + A j x * (ez ζ x * ψ x)) =
      (∫ x, Y j x * pd j ψ x) + (∫ x, X j x * ψ x) - ζ j ^ 2 * ∫ x, u x * ψ x := by
    intro j
    have hw' := hw ψ hψ j
    have e0 : ∀ x, (-Complex.I * (ez (-ζ) x * (G j x + (-ζ) j * u x)) +
        A j x * (ez (-ζ) x * u x)) *
        (Complex.I * pd j (fun y => ez ζ y * ψ y) x + A j x * (ez ζ x * ψ x)) =
        (Y j x * pd j ψ x - ζ j * (u x * pd j ψ x)) +
          ((X j x * ψ x - ζ j * (G j x * ψ x)) - ζ j ^ 2 * (u x * ψ x)) := fun x => by
      rw [hpd]
      have hE := ez_neg_mul ζ x
      simp only [hY, hX, Pi.neg_apply]
      linear_combination ((-Complex.I * (G j x - ζ j * u x) + A j x * u x) *
        (Complex.I * pd j ψ x + Complex.I * ζ j * ψ x + A j x * ψ x)) * hE +
        (-(G j x * ζ j * ψ x) - G j x * pd j ψ x + ζ j * u x * pd j ψ x +
          ζ j ^ 2 * u x * ψ x) * Complex.I_sq
    simp_rw [e0]
    have iY := tp j |>.integrable (hYm j)
    have iu' := tp j |>.integrable hu
    have iX := tψ.integrable (hXm j)
    have iG := tψ.integrable (hG j)
    have iu := tψ.integrable hu
    have i1 : Integrable (fun x => Y j x * pd j ψ x - ζ j * (u x * pd j ψ x)) :=
      iY.sub (iu'.const_mul _)
    have i2 : Integrable (fun x => X j x * ψ x - ζ j * (G j x * ψ x)) := iX.sub (iG.const_mul _)
    have i3 : Integrable (fun x => X j x * ψ x - ζ j * (G j x * ψ x) - ζ j ^ 2 * (u x * ψ x)) :=
      i2.sub (iu.const_mul _)
    rw [integral_add i1 i3, integral_sub iY (iu'.const_mul _), integral_sub i2 (iu.const_mul _),
      integral_sub iX (iG.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
      hw']
    ring
  have hg : ∫ x, q x * (ez (-ζ) x * u x) * (ez ζ x * ψ x) = ∫ x, (q x * u x) * ψ x := by
    congr 1; funext x
    have hE := ez_neg_mul ζ x
    linear_combination (q x * u x * ψ x) * hE
  -- the conjugated weak form, regrouped
  have hR : ∀ x, kuWeakDens ζ A q u G ψ x =
      (∑ j, (Y j x * pd j ψ x + X j x * ψ x)) + (q x * u x) * ψ x := fun x => by
    simp only [kuWeakDens, kuZero, hY, hX, Fin.sum_univ_three]
    ring
  have iYX : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => Y j x * pd j ψ x + X j x * ψ x) volume := fun j _ =>
    ((tp j).integrable (hYm j)).add (tψ.integrable (hXm j))
  unfold magSolForm kuWeak
  simp_rw [hj, hg, hR]
  rw [integral_add (integrable_finsetSum _ iYX) (tψ.integrable hqu),
    integral_finsetSum _ iYX]
  simp_rw [fun j => integral_add ((tp j).integrable (hYm j)) (tψ.integrable (hXm j))]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hζ, zero_mul, sub_zero]

/-- **Solutions from the conjugated weak form**: if `u ∈ H¹(ball)` (gradient `G`) satisfies
`kuWeak ζ A q u G ψ = 0` for every test `ψ` in the ball and `ζ·ζ = 0`, then
`e^{-x·ζ} u` is a weak solution of `L_{A,q} w = 0` in the sense of the statement file. -/
theorem isMagSol_of_kuWeak (hζ : ∑ j, ζ j ^ 2 = 0) (h : HasWeakGradIn R' u G)
    (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume)
    (hsol : ∀ ψ, IsTestIn R' ψ → kuWeak ζ A q u G ψ = 0) :
    IsMagSol R' A q (fun x => ez (-ζ) x * u x) := by
  refine ⟨_, hasWeakGradIn_ez_mul (-ζ) h, fun φ hφ => ?_⟩
  have hψ := isTestIn_ez_mul (-ζ) hφ
  have e : (fun x => ez ζ x * (ez (-ζ) x * φ x)) = φ := by
    funext x; rw [← mul_assoc, mul_comm (ez ζ x), ez_neg_mul, one_mul]
  have := magSolForm_conj hζ h hA hq hψ
  rw [e] at this
  rw [← hsol _ hψ, ← this]
  rfl

end Identification

/-! ## Section 5: on Schwartz functions it is M2's pairing -/

section Schwartz

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D (integrable_mul_of_memLp)
open scoped Laplacian

variable {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ}

theorem pd_schwartz (f : 𝓢(R3, ℂ)) (j : Fin 3) (x : R3) : pd j f x = ∂_{ej j} f x := by
  rw [lineDerivOp_apply_eq_fderiv]; rfl

theorem pd_conj_schwartz (f : 𝓢(R3, ℂ)) (j : Fin 3) (x : R3) :
    pd j (fun y => conj (f y)) x = conj (∂_{ej j} f x) := by
  have h : HasFDerivAt (fun y => conj (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      ((f.differentiableAt (x := x)).hasFDerivAt)
  rw [pd, h.fderiv, lineDerivOp_apply_eq_fderiv]; rfl

theorem memLp_top_conj (f : 𝓢(R3, ℂ)) : MemLp (fun x => conj (f x)) ⊤ volume :=
  (f.memLp ⊤ volume).star

theorem integrable_mul_conj (f g : 𝓢(R3, ℂ)) : Integrable (fun x => f x * conj (g x)) volume :=
  integrable_mul_of_memLp (p := 1) (p' := ⊤) (f.memLp 1 volume) (memLp_top_conj g)

theorem integrable_top_mul_mul_conj {a : R3 → ℂ} (ha : MemLp a ⊤ volume) (f g : 𝓢(R3, ℂ)) :
    Integrable (fun x => a x * (f x * conj (g x))) volume :=
  integrable_mul_of_memLp (p := ⊤) (p' := 1) ha
    (memLp_one_iff_integrable.2 (integrable_mul_conj f g))

/-- `ℝ`-bilinear `(a, b) ↦ a b̄`. -/
def mulConj : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (ContinuousLinearMap.id ℝ ℂ)
    Complex.conjCLE.toContinuousLinearMap

theorem mulConj_apply (a b : ℂ) : mulConj a b = a * conj b := rfl

/-- `⟨-Δu, v⟩ = ∑ⱼ ∫ ∂ⱼu ∂ⱼv̄`. -/
theorem crPair_neg_laplacian (u v : 𝓢(R3, ℂ)) :
    crPair (-(Δ u)) v = ∑ j, ∫ x, ∂_{ej j} u x * conj (∂_{ej j} v x) := by
  have hb : ∀ i, EuclideanSpace.basisFun (Fin 3) ℝ i = ej i := fun i => by
    simp [ej]
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) u]
  simp_rw [hb]
  unfold crPair
  have hi : ∀ i, Integrable (fun x => ∂_{ej i} (∂_{ej i} u) x * conj (v x)) volume :=
    fun i => integrable_mul_conj _ _
  have e : ∀ x, (-(∑ i, ∂_{ej i} (∂_{ej i} u))) x * conj (v x) =
      -∑ i, ∂_{ej i} (∂_{ej i} u) x * conj (v x) := fun x => by
    rw [neg_apply, sum_apply, neg_mul, Finset.sum_mul]
  simp_rw [e]
  rw [integral_neg, integral_finsetSum _ fun i _ => hi i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) (∂_{ej i} u) v mulConj
    (ej i)
  simp only [mulConj_apply] at this
  rw [this]

/-- **The Schwartz case is M2's pairing**: `kuWeak ζ A q u ∂u v̄ =
⟨L_ζ u, v⟩ + magQ (-iA) (iA) (A·A + q + 2i A·ζ) u v`. -/
theorem kuWeak_schwartz (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume)
    (u v : 𝓢(R3, ℂ)) :
    kuWeak ζ A q u (fun j x => ∂_{ej j} u x) (fun x => conj (v x)) =
      crPair (crZetaOp ζ u) v + magQ (kuDrift A) (kuDrift' A) (kuZero A q ζ) u v := by
  have intT : ∀ {a f : R3 → ℂ}, MemLp a ⊤ volume → Integrable f volume →
      Integrable (fun x => a x * f x) volume := fun ha hf =>
    integrable_mul_of_memLp (p := ⊤) (p' := 1) ha (memLp_one_iff_integrable.2 hf)
  -- the magnetic part is integrable
  have hmd : Integrable (magDens (kuDrift A) (kuDrift' A) (kuZero A q ζ) u v) volume := by
    have e : magDens (kuDrift A) (kuDrift' A) (kuZero A q ζ) u v = fun x =>
        (∑ j, -Complex.I * (A j x * (∂_{ej j} u x * conj (v x)))) +
          (∑ j, Complex.I * (A j x * (u x * conj (∂_{ej j} v x)))) +
          ((∑ j, A j x * (A j x * (u x * conj (v x)))) + q x * (u x * conj (v x)) +
            2 * Complex.I * ∑ j, ζ j * (A j x * (u x * conj (v x)))) := by
      funext x
      simp only [magDens, kuDrift, kuDrift', kuZero, Fin.sum_univ_three]
      ring
    rw [e]
    refine ((integrable_finsetSum _ fun j _ => ?_).add (integrable_finsetSum _ fun j _ => ?_)).add
      (((integrable_finsetSum _ fun j _ => ?_).add ?_).add
        ((integrable_finsetSum _ fun j _ => ?_).const_mul _))
    · exact (intT (hA j) (integrable_mul_conj _ _)).const_mul _
    · exact (intT (hA j) (integrable_mul_conj _ _)).const_mul _
    · exact intT (hA j) (intT (hA j) (integrable_mul_conj _ _))
    · exact intT hq (integrable_mul_conj _ _)
    · exact (intT (hA j) (integrable_mul_conj _ _)).const_mul _
  -- the principal part
  have hS : ∀ j ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun x =>
      ∂_{ej j} u x * conj (∂_{ej j} v x) + 2 * ζ j * (∂_{ej j} u x * conj (v x))) volume :=
    fun j _ => (integrable_mul_conj _ _).add ((integrable_mul_conj _ _).const_mul _)
  have e1 : ∀ x, kuWeakDens ζ A q u (fun j x => ∂_{ej j} u x) (fun x => conj (v x)) x =
      (∑ j, (∂_{ej j} u x * conj (∂_{ej j} v x) + 2 * ζ j * (∂_{ej j} u x * conj (v x)))) +
        magDens (kuDrift A) (kuDrift' A) (kuZero A q ζ) u v x := fun x => by
    simp only [kuWeakDens, pd_conj_schwartz, magDens, kuDrift, kuDrift', Fin.sum_univ_three]
    ring
  have e2 : crPair (crZetaOp ζ u) v =
      crPair (-(Δ u)) v + ∑ j, 2 * ζ j * ∫ x, ∂_{ej j} u x * conj (v x) := by
    unfold crZetaOp crPair
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, add_mul, Finset.sum_mul]
    have hi : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun x => 2 * ζ j * ∂_{ej j} u x * conj (v x)) volume := fun j _ => by
      simpa [mul_assoc] using (integrable_mul_conj (∂_{ej j} u) v).const_mul (2 * ζ j)
    rw [integral_add (integrable_mul_conj _ _) (integrable_finsetSum _ hi),
      integral_finsetSum _ hi]
    simp_rw [mul_assoc, integral_const_mul]
  unfold kuWeak magQ
  simp_rw [e1]
  rw [integral_add (integrable_finsetSum _ hS) hmd, integral_finsetSum _ hS, e2,
    crPair_neg_laplacian]
  simp_rw [fun j => integral_add (integrable_mul_conj (∂_{ej j} u) (∂_{ej j} v))
    ((integrable_mul_conj (∂_{ej j} u) v).const_mul (2 * ζ j)), integral_const_mul]
  rw [Finset.sum_add_distrib]

end Schwartz

/-! ## Section 6: the adjoint problem is in the same class -/

section Adjoint

open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract (IsCRZeta crX crXWeight crZetaSym)
open scoped Laplacian

/-- `ζ ↦ -ζ̄`: `L_ζ* = L_{-ζ̄}`. -/
def adjZ (ζ : Fin 3 → ℂ) : Fin 3 → ℂ := fun j => -conj (ζ j)

theorem isCRZeta_adjZ {ζ : Fin 3 → ℂ} {s : ℝ} (h : IsCRZeta ζ s) : IsCRZeta (adjZ ζ) s := by
  obtain ⟨hs, h1, h2, h3⟩ := h
  refine ⟨hs, ?_, ?_, ?_⟩
  · simpa [adjZ] using h1
  · simpa [adjZ] using h2
  · simp only [adjZ, Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im, neg_neg,
      neg_mul, Finset.sum_neg_distrib, h3, neg_zero]

theorem crZetaSym_adjZ (ζ : Fin 3 → ℂ) (ξ : R3) :
    crZetaSym (adjZ ζ) ξ = conj (crZetaSym ζ ξ) := by
  simp only [crZetaSym, adjZ, map_add, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- The Bourgain norms of `ζ` and `-ζ̄` agree (`|p_{-ζ̄}| = |p_ζ|` on real frequencies). -/
theorem crX_adjZ (ζ : Fin 3 → ℂ) (s b : ℝ) (u : 𝓢(R3, ℂ)) :
    crX (adjZ ζ) s b u = crX ζ s b u := by
  unfold crX crXWeight
  simp_rw [crZetaSym_adjZ, Complex.normSq_conj]

/-- `⟨L_ζ u, v⟩ = ∑ⱼ ∫ ∂ⱼu ∂ⱼv̄ + 2 ∑ⱼ ζⱼ ∫ ∂ⱼu v̄`. -/
theorem crPair_crZetaOp_expand (ζ : Fin 3 → ℂ) (u v : 𝓢(R3, ℂ)) :
    crPair (crZetaOp ζ u) v = (∑ j, ∫ x, ∂_{ej j} u x * conj (∂_{ej j} v x)) +
      ∑ j, 2 * ζ j * ∫ x, ∂_{ej j} u x * conj (v x) := by
  have e2 : crPair (crZetaOp ζ u) v =
      crPair (-(Δ u)) v + ∑ j, 2 * ζ j * ∫ x, ∂_{ej j} u x * conj (v x) := by
    unfold crZetaOp crPair
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, add_mul, Finset.sum_mul]
    have hi : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun x => 2 * ζ j * ∂_{ej j} u x * conj (v x)) volume := fun j _ => by
      simpa [mul_assoc] using (integrable_mul_conj (∂_{ej j} u) v).const_mul (2 * ζ j)
    rw [integral_add (integrable_mul_conj _ _) (integrable_finsetSum _ hi),
      integral_finsetSum _ hi]
    simp_rw [mul_assoc, integral_const_mul]
  rw [e2, crPair_neg_laplacian]

/-- `⟨L_ζ u, v⟩ = conj ⟨L_{-ζ̄} v, u⟩`. -/
theorem crPair_crZetaOp_adj (ζ : Fin 3 → ℂ) (u v : 𝓢(R3, ℂ)) :
    crPair (crZetaOp ζ u) v = conj (crPair (crZetaOp (adjZ ζ) v) u) := by
  rw [crPair_crZetaOp_expand, crPair_crZetaOp_expand]
  simp only [map_add, map_sum, map_mul, ← integral_conj, Complex.conj_conj, adjZ, map_neg,
    map_ofNat]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; funext x; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) u v mulConj (ej j)
    simp only [mulConj_apply] at this
    have e : ∫ x, conj (∂_{ej j} v x) * u x = ∫ x, u x * conj (∂_{ej j} v x) := by
      congr 1; funext x; ring
    rw [e, this]
    ring

/-- `conj (magQ d d' c u v) = magQ (d̄') (d̄) (c̄) v u`: the class is closed under adjoints. -/
theorem magQ_adj (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (u v : 𝓢(R3, ℂ)) :
    conj (magQ d d' c u v) =
      magQ (fun j x => conj (d' j x)) (fun j x => conj (d j x)) (fun x => conj (c x)) v u := by
  unfold magQ
  rw [← integral_conj]
  congr 1; funext x
  simp only [magDens, map_add, map_mul, Complex.conj_conj, Fin.sum_univ_three]
  ring

/-- **The adjoint Carleman estimate** (what Hahn–Banach consumes): under `HasMagCarlemanEst`,
for `v ∈ 𝓢` supported in `{‖x‖ ≤ R}` and `N` with
`|⟨L_ζ u, v⟩ + magQ d d' c u v| ≤ N ‖u‖_{X^{1/2}_ζ}` for **all** `u ∈ 𝓢`,
`‖v‖_{X^{1/2}_ζ} ≤ C N`. Same constants. -/
theorem magCarleman_adjoint {R B C₀ C₁ C S : ℝ} (h : HasMagCarlemanEst R B C₀ C₁ C S)
    (ζ : Fin 3 → ℂ) (s : ℝ) (hs : S ≤ s) (hζ : IsCRZeta ζ s)
    (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (hd : ∀ j x, ‖d j x‖ ≤ B) (hd' : ∀ j x, ‖d' j x‖ ≤ B)
    (hc : ∀ x, ‖c x‖ ≤ C₀ + C₁ * s) (v : 𝓢(R3, ℂ)) (hv : ∀ x : R3, R < ‖x‖ → v x = 0)
    (N : ℝ) (hN : ∀ u : 𝓢(R3, ℂ),
      ‖crPair (crZetaOp ζ u) v + magQ d d' c u v‖ ≤ N * crX ζ s (1 / 2) u) :
    crX ζ s (1 / 2) v ≤ C * N := by
  rw [← crX_adjZ]
  refine h.2 (adjZ ζ) s hs (isCRZeta_adjZ hζ) (fun j x => conj (d' j x)) (fun j x => conj (d j x))
    (fun x => conj (c x)) (fun j x => by rw [Complex.norm_conj]; exact hd' j x)
    (fun j x => by rw [Complex.norm_conj]; exact hd j x)
    (fun x => by rw [Complex.norm_conj]; exact hc x) v hv N fun u => ?_
  have e : crPair (crZetaOp (adjZ ζ) v) u +
      magQ (fun j x => conj (d' j x)) (fun j x => conj (d j x)) (fun x => conj (c x)) v u =
      conj (crPair (crZetaOp ζ u) v + magQ d d' c u v) := by
    rw [map_add, magQ_adj, crPair_crZetaOp_adj ζ u v, Complex.conj_conj]
  rw [e, Complex.norm_conj, crX_adjZ]
  exact hN u

end Adjoint

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D
