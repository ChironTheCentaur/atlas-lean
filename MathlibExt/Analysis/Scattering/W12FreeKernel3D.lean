/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PairingOps3D

/-!
# The kernel of the free response `freeQ` (RC1, link rung 1 ↔ rung 2)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Definition 2.4 / (2.7). Rung 1 (`W12PairingOps3D`) built
the free response on weights as a bounded operator `freeQ` with
`⟪k, Q g⟫ = ∫ pert(φ_g, φ'_{conj k})` (`inner_freeQ_eq`). Rung 2 (`W12WindowLemma3D`) bounds
operators by their kernels, written with `planeFT s ξ = ∫ s x e^{i⟪ξ, x⟫} dx`.

This file proves the link (statement agreed between the two threads, RC1 `HANDOFF.md`,
"AGREED 12-24 23:35Z"):

* `inner_freeQ_kernel`: `⟪k, Q g⟫ = ∫_{θ'} ∫_θ conj(k θ') K(θ', θ) g θ dσ dσ` with
  `K(θ', θ) = ∑ₘ aₘ(θ) bₘ(θ') ŝ_r(ξ) - ∑ₘ (bₘ(θ') + aₘ(θ)) ŝ_{Gₘ}(ξ) + ŝ_V(ξ)`,
  `ξ = κ(θ) + κ'(θ')`, `κ = circleFreq τ F e3`, `κ' = circleFreq τ F.neg e3`,
  `aₘ = i⟪κ, eₘ⟫ + ζₘ`, `bₘ = i⟪κ', eₘ⟫ - ζₘ`, `ŝ_c = pairFT c` (= rung 2's `planeFT c`);
* `norm_symR_le`, `norm_symG_le`: `|∑ₘ aₘ bₘ| ≤ 75 (1 + |τ|)²`, `|bₘ + aₘ| ≤ 10 (1 + |τ|)`
  (and the `V` coefficient is `1`).

The coefficients `r, V, Gₘ` are assumed integrable (they vanish off the box `Q_L`).

## Status

DONE (link lemma). `pairFT` is defined here with the same body as rung 2's
`W12WindowLemma3D.planeFT` (that file is on a sibling branch); the two agree by `rfl`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12FreeKernel3D

open MeasureTheory Filter
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: definitions -/

/-- The Fourier-type transform `ŝ(ξ) = ∫ s x e^{i⟪ξ, x⟫} dx` (same body as rung 2's
`W12WindowLemma3D.planeFT`). -/
def pairFT (s : R3 → ℂ) (ξ : R3) : ℂ :=
  ∫ x, s x * Complex.exp (Complex.I * (inner ℝ ξ x : ℝ))

/-- A weighted plane-wave superposition `∫ a(θ) e^{i⟪k(θ), x⟫} g(θ) dσ`. -/
def modeInt (a : ℝ → ℂ) (k : ℝ → R3) (g : ℝ → ℂ) (x : R3) : ℂ :=
  ∫ θ, a θ * pw (k θ) x * g θ ∂circleMeasure

/-- `aₘ(θ) = i⟪k(θ), eₘ⟫ + ζₘ` (symbol of `∂ₘ + ζₘ` on `e^{i⟪k(θ), x⟫}`). -/
def modeA (ζ : Fin 3 → ℂ) (k : ℝ → R3) (m : Fin 3) (θ : ℝ) : ℂ :=
  Complex.I * (inner ℝ (k θ) (unitE m) : ℝ) + ζ m

/-- `bₘ(θ) = i⟪k(θ), eₘ⟫ - ζₘ` (symbol of `∂ₘ - ζₘ`). -/
def modeB (ζ : Fin 3 → ℂ) (k : ℝ → R3) (m : Fin 3) (θ : ℝ) : ℂ :=
  Complex.I * (inner ℝ (k θ) (unitE m) : ℝ) - ζ m

/-- **The kernel** of the bilinear pairing `∫ pert(φ_g, φ'_h)` of two plane-wave superpositions
with frequencies `k₁` (input `θ`) and `k₂` (output `θ'`). -/
def pairKer (ζ : Fin 3 → ℂ) (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (k₁ k₂ : ℝ → R3)
    (θ' θ : ℝ) : ℂ :=
  (∑ m, modeA ζ k₁ m θ * modeB ζ k₂ m θ' * pairFT r (k₁ θ + k₂ θ'))
    - (∑ m, (modeB ζ k₂ m θ' + modeA ζ k₁ m θ) * pairFT (G m) (k₁ θ + k₂ θ'))
    + pairFT V (k₁ θ + k₂ θ')

/-- The kernel of `freeQ`: output `θ'`, input `θ`. -/
def freeKerQ (τ : ℝ) (F : HabFrame) (e3 : R3) (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ)
    (θ' θ : ℝ) : ℂ :=
  pairKer (habZeta τ F) r V G (circleFreq τ F e3) (circleFreq τ F.neg e3) θ' θ

/-- The agreed form: `K = ∑ⱼ Pⱼ · ŝ_{cⱼ}(κ(θ) + κ'(θ'))`. -/
theorem freeKerQ_eq (τ : ℝ) (F : HabFrame) (e3 : R3) (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ)
    (θ' θ : ℝ) :
    freeKerQ τ F e3 r V G θ' θ =
      (∑ m, modeA (habZeta τ F) (circleFreq τ F e3) m θ *
          modeB (habZeta τ F) (circleFreq τ F.neg e3) m θ') *
          pairFT r (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ')
        - ∑ m, (modeB (habZeta τ F) (circleFreq τ F.neg e3) m θ' +
            modeA (habZeta τ F) (circleFreq τ F e3) m θ) *
            pairFT (G m) (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ')
        + pairFT V (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ') := by
  rw [freeKerQ, pairKer, Finset.sum_mul]

/-! ## Section 2: matched integrals -/

section Matched

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- `f` and `g` are integrable with the same integral. -/
def Matched (μ : Measure α) (ν : Measure β) (f : α → ℂ) (g : β → ℂ) : Prop :=
  Integrable f μ ∧ Integrable g ν ∧ ∫ x, f x ∂μ = ∫ y, g y ∂ν

variable {μ : Measure α} {ν : Measure β}

theorem Matched.add {f f' : α → ℂ} {g g' : β → ℂ} (h : Matched μ ν f g) (h' : Matched μ ν f' g') :
    Matched μ ν (fun x => f x + f' x) (fun y => g y + g' y) :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, by
    rw [integral_add h.1 h'.1, integral_add h.2.1 h'.2.1, h.2.2, h'.2.2]⟩

theorem Matched.sub {f f' : α → ℂ} {g g' : β → ℂ} (h : Matched μ ν f g) (h' : Matched μ ν f' g') :
    Matched μ ν (fun x => f x - f' x) (fun y => g y - g' y) :=
  ⟨h.1.sub h'.1, h.2.1.sub h'.2.1, by
    rw [integral_sub h.1 h'.1, integral_sub h.2.1 h'.2.1, h.2.2, h'.2.2]⟩

theorem Matched.sum {ι : Type*} (s : Finset ι) {f : ι → α → ℂ} {g : ι → β → ℂ}
    (h : ∀ i, Matched μ ν (f i) (g i)) :
    Matched μ ν (fun x => ∑ i ∈ s, f i x) (fun y => ∑ i ∈ s, g i y) :=
  ⟨integrable_finsetSum s fun i _ => (h i).1, integrable_finsetSum s fun i _ => (h i).2.1, by
    rw [integral_finsetSum s fun i _ => (h i).1, integral_finsetSum s fun i _ => (h i).2.1]
    exact Finset.sum_congr rfl fun i _ => (h i).2.2⟩

theorem Matched.congr {f f' : α → ℂ} {g g' : β → ℂ} (h : Matched μ ν f g) (hf : ∀ x, f x = f' x)
    (hg : ∀ y, g y = g' y) : Matched μ ν f' g' := by
  have ef : f = f' := funext hf
  have eg : g = g' := funext hg
  subst ef eg
  exact h

end Matched

/-! ## Section 3: one term by Fubini -/

section Term

variable {a b : ℝ → ℂ} {k₁ k₂ : ℝ → R3} {Ma Mb : ℝ}

/-- The joint integrand on `R³ × (circle × circle)`; the pair is `(θ', θ)`. -/
def triF (c : R3 → ℂ) (a b : ℝ → ℂ) (k₁ k₂ : ℝ → R3) (g h : ℝ → ℂ) (p : R3 × (ℝ × ℝ)) : ℂ :=
  c p.1 * ((b p.2.1 * h p.2.1) * (a p.2.2 * g p.2.2)) * pw (k₁ p.2.2 + k₂ p.2.1) p.1

theorem continuous_triF_phase (hk₁ : Continuous k₁) (hk₂ : Continuous k₂) :
    Continuous fun p : R3 × (ℝ × ℝ) => pw (k₁ p.2.2 + k₂ p.2.1) p.1 := by
  unfold pw
  fun_prop

theorem integrable_triF {c : R3 → ℂ} (hc : Integrable c) (ha : Continuous a)
    (hMa : ∀ θ, ‖a θ‖ ≤ Ma) (hb : Continuous b) (hMb : ∀ θ, ‖b θ‖ ≤ Mb)
    (hk₁ : Continuous k₁) (hk₂ : Continuous k₂) (g h : Weights) :
    Integrable (triF c a b k₁ k₂ g h)
      ((volume : Measure R3).prod (circleMeasure.prod circleMeasure)) := by
  have hdom : Integrable (fun p : R3 × (ℝ × ℝ) =>
      ‖c p.1‖ * ((Mb * ‖h p.2.1‖) * (Ma * ‖g p.2.2‖)))
      ((volume : Measure R3).prod (circleMeasure.prod circleMeasure)) :=
    hc.norm.mul_prod (((integrable_of_L2 h).norm.const_mul Mb).mul_prod
      ((integrable_of_L2 g).norm.const_mul Ma))
  have hm1 : AEStronglyMeasurable (fun z : ℝ × ℝ => (b z.1 * h z.1) * (a z.2 * g z.2))
      (circleMeasure.prod circleMeasure) :=
    (hb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h)).comp_fst.mul
      (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)).comp_snd
  have hm : AEStronglyMeasurable (triF c a b k₁ k₂ g h)
      ((volume : Measure R3).prod (circleMeasure.prod circleMeasure)) :=
    (hc.aestronglyMeasurable.comp_fst.mul hm1.comp_snd).mul
      (continuous_triF_phase hk₁ hk₂).aestronglyMeasurable
  refine hdom.mono' hm (Eventually.of_forall fun p => ?_)
  simp only [triF, norm_mul, norm_pw, mul_one]
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0)
  gcongr
  all_goals first
    | exact hMb _
    | exact hMa _

/-- **One term by Fubini**: `∫ c (∫ a e g)(∫ b e' h) = ∫∫ b h · a g · ŝ_c(k₁ θ + k₂ θ')`. -/
theorem matched_term {c : R3 → ℂ} (hc : Integrable c) (ha : Continuous a)
    (hMa : ∀ θ, ‖a θ‖ ≤ Ma) (hb : Continuous b) (hMb : ∀ θ, ‖b θ‖ ≤ Mb)
    (hk₁ : Continuous k₁) (hk₂ : Continuous k₂) (g h : Weights) :
    Matched (volume : Measure R3) (circleMeasure.prod circleMeasure)
      (fun x => c x * (modeInt a k₁ g x * modeInt b k₂ h x))
      (fun z => b z.1 * h z.1 * (a z.2 * g z.2) * pairFT c (k₁ z.2 + k₂ z.1)) := by
  have hF := integrable_triF hc ha hMa hb hMb hk₁ hk₂ g h
  have hx : ∀ x, c x * (modeInt a k₁ g x * modeInt b k₂ h x) =
      ∫ z, triF c a b k₁ k₂ g h (x, z) ∂(circleMeasure.prod circleMeasure) := by
    intro x
    rw [mul_comm (modeInt a k₁ g x), modeInt, modeInt,
      ← integral_prod_mul (μ := circleMeasure) (ν := circleMeasure)
        (fun θ' => b θ' * pw (k₂ θ') x * h θ') (fun θ => a θ * pw (k₁ θ) x * g θ),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [triF, pw, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  have hz : ∀ z : ℝ × ℝ, ∫ x : R3, triF c a b k₁ k₂ g h (x, z) =
      b z.1 * h z.1 * (a z.2 * g z.2) * pairFT c (k₁ z.2 + k₂ z.1) := by
    intro z
    rw [pairFT, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [triF, pw]
    ring
  refine ⟨hF.integral_prod_left.congr (Eventually.of_forall fun x => (hx x).symm),
    hF.integral_prod_right.congr (Eventually.of_forall hz), ?_⟩
  calc ∫ x, c x * (modeInt a k₁ g x * modeInt b k₂ h x)
      = ∫ x : R3, ∫ z, triF c a b k₁ k₂ g h (x, z) ∂(circleMeasure.prod circleMeasure) :=
        integral_congr_ae (Eventually.of_forall hx)
    _ = ∫ z, (∫ x : R3, triF c a b k₁ k₂ g h (x, z)) ∂(circleMeasure.prod circleMeasure) :=
        integral_integral_swap (f := fun x z => triF c a b k₁ k₂ g h (x, z)) hF
    _ = _ := integral_congr_ae (Eventually.of_forall hz)

end Term

/-! ## Section 4: the plane-wave superpositions as mode integrals -/

section Modes

variable {k : ℝ → R3} {Kb : ℝ}

theorem planeFun_eq_modeInt (g : Weights) (x : R3) :
    planeFun k circleMeasure g x = modeInt (fun _ => 1) k g x := by
  simp only [planeFun, modeInt, pw, one_mul]

/-- `∂ₘφ_g + c φ_g = ∫ (i⟪k, eₘ⟫ + c) e^{i⟪k,x⟫} g`. -/
theorem planeFun_shift_const (hk : Continuous k) (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (g : Weights)
    (c : ℂ) (m : Fin 3) (x : R3) :
    fderiv ℝ (planeFun k circleMeasure g) x (unitE m) + c * planeFun k circleMeasure g x =
      modeInt (fun θ => Complex.I * (inner ℝ (k θ) (unitE m) : ℝ) + c) k g x := by
  rw [fderiv_planeFun_apply hk.measurable hKb g x (unitE m), planeFun, ← integral_const_mul,
    ← integral_add, modeInt]
  · exact integral_congr_ae (Eventually.of_forall fun θ => by simp only [pw]; ring)
  · have hi := (integrable_planeDerInt hk.measurable hKb g x).apply_continuousLinearMap (unitE m)
    refine hi.congr (Eventually.of_forall fun θ => ?_)
    simp only [planeDerInt, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  · exact (integrable_plane hk.measurable g x).const_mul _

theorem shift_plus (hk : Continuous k) (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (g : Weights) (ζ : Fin 3 → ℂ)
    (m : Fin 3) (x : R3) :
    fderiv ℝ (planeFun k circleMeasure g) x (unitE m) + ζ m * modeInt (fun _ => 1) k g x =
      modeInt (modeA ζ k m) k g x := by
  rw [← planeFun_eq_modeInt, planeFun_shift_const hk hKb g (ζ m) m x]
  rfl

theorem shift_minus (hk : Continuous k) (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (g : Weights) (ζ : Fin 3 → ℂ)
    (m : Fin 3) (x : R3) :
    fderiv ℝ (planeFun k circleMeasure g) x (unitE m) - ζ m * modeInt (fun _ => 1) k g x =
      modeInt (modeB ζ k m) k g x := by
  rw [← planeFun_eq_modeInt, sub_eq_add_neg, ← neg_mul,
    planeFun_shift_const hk hKb g (-ζ m) m x]
  simp only [modeInt, modeB, sub_eq_add_neg]

theorem continuous_modeA (hk : Continuous k) (ζ : Fin 3 → ℂ) (m : Fin 3) :
    Continuous (modeA ζ k m) := by
  unfold modeA
  fun_prop

theorem continuous_modeB (hk : Continuous k) (ζ : Fin 3 → ℂ) (m : Fin 3) :
    Continuous (modeB ζ k m) := by
  unfold modeB
  fun_prop

theorem norm_I_inner_le (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (m : Fin 3) (θ : ℝ) :
    ‖Complex.I * ((inner ℝ (k θ) (unitE m) : ℝ) : ℂ)‖ ≤ Kb := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_unitE, mul_one]; exact hKb θ)

theorem norm_modeA_le (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (ζ : Fin 3 → ℂ) (m : Fin 3) (θ : ℝ) :
    ‖modeA ζ k m θ‖ ≤ Kb + ‖ζ m‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_I_inner_le hKb m θ) _)

theorem norm_modeB_le (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (ζ : Fin 3 → ℂ) (m : Fin 3) (θ : ℝ) :
    ‖modeB ζ k m θ‖ ≤ Kb + ‖ζ m‖ :=
  (norm_sub_le _ _).trans (add_le_add_left (norm_I_inner_le hKb m θ) _)

end Modes

/-! ## Section 5: the pairing of two superpositions -/

section Pairing

variable {ζ : Fin 3 → ℂ} {r V : R3 → ℂ} {G : Fin 3 → R3 → ℂ} {k₁ k₂ : ℝ → R3} {Kb : ℝ}

/-- **The kernel of the pairing**: `∫ pert(φ_g, φ'_h) = ∫∫ h(θ') K(θ', θ) g(θ)`
(on the product measure, both sides integrable). -/
theorem matched_pertPair_planes (hr : Integrable r) (hV : Integrable V)
    (hG : ∀ m, Integrable (G m)) (hk₁ : Continuous k₁) (hk₂ : Continuous k₂)
    (hK₁ : ∀ θ, ‖k₁ θ‖ ≤ Kb) (hK₂ : ∀ θ, ‖k₂ θ‖ ≤ Kb) (g h : Weights) :
    Matched (volume : Measure R3) (circleMeasure.prod circleMeasure)
      (pertPair ζ r V G (planeFun k₁ circleMeasure g)
        (fun m x => fderiv ℝ (planeFun k₁ circleMeasure g) x (unitE m))
        (planeFun k₂ circleMeasure h)
        (fun m x => fderiv ℝ (planeFun k₂ circleMeasure h) x (unitE m)))
      (fun z => h z.1 * pairKer ζ r V G k₁ k₂ z.1 z.2 * g z.2) := by
  set one : ℝ → ℂ := fun _ => 1 with hone
  have h1c : Continuous one := continuous_const
  have h1b : ∀ θ, ‖one θ‖ ≤ 1 := fun θ => by simp [hone]
  have hAc := continuous_modeA hk₁ ζ
  have hBc := continuous_modeB hk₂ ζ
  have hAb := norm_modeA_le hK₁ ζ
  have hBb := norm_modeB_le hK₂ ζ
  -- the three families of terms
  have hR := Matched.sum Finset.univ fun m =>
    matched_term (hr) (hAc m) (hAb m) (hBc m) (hBb m) hk₁ hk₂ g h
  have hG1 := Matched.sum Finset.univ fun m =>
    (matched_term (hG m) h1c h1b (hBc m) (hBb m) hk₁ hk₂ g h).add
      (matched_term (hG m) (hAc m) (hAb m) h1c h1b hk₁ hk₂ g h)
  have hVt := matched_term hV h1c h1b h1c h1b hk₁ hk₂ g h
  refine ((hR.sub hG1).add hVt).congr (fun x => ?_) (fun z => ?_)
  · have hu : planeFun k₁ circleMeasure g x = modeInt one k₁ g x := planeFun_eq_modeInt g x
    have hu' : planeFun k₂ circleMeasure h x = modeInt one k₂ h x := planeFun_eq_modeInt h x
    have hA : ∀ m, fderiv ℝ (planeFun k₁ circleMeasure g) x (unitE m) +
        ζ m * modeInt one k₁ g x = modeInt (modeA ζ k₁ m) k₁ g x :=
      fun m => shift_plus hk₁ hK₁ g ζ m x
    have hB : ∀ m, fderiv ℝ (planeFun k₂ circleMeasure h) x (unitE m) -
        ζ m * modeInt one k₂ h x = modeInt (modeB ζ k₂ m) k₂ h x :=
      fun m => shift_minus hk₂ hK₂ h ζ m x
    simp only [pertPair, hu, hu', hA, hB]
    simp only [Fin.sum_univ_three]
    ring
  · simp only [pairKer, hone, Fin.sum_univ_three]
    ring

end Pairing

/-! ## Section 6: the kernel of `freeQ` -/

section FreeQ

variable {τ : ℝ} (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))

/-- **The linking lemma.** `⟪k, Q g⟫ = ∫_{θ'} ∫_θ conj(k θ') K(θ', θ) g(θ) dσ(θ) dσ(θ')`, with
`K = freeKerQ` (see `freeKerQ_eq` for the explicit `∑ⱼ Pⱼ ŝ_{cⱼ}` form). -/
theorem inner_freeQ_kernel
    (hηr : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0))
    (hr : Integrable (fun x => r x)) (hV : Integrable (fun x => V x))
    (hG : ∀ m, Integrable (fun x => G m x)) (k g : Weights) :
    ⟪k, freeQ (τ := τ) F hη hηc he3 r V G g⟫_ℂ =
      ∫ θ', ∫ θ, conj (k θ') *
          freeKerQ τ F e3 (fun x => r x) (fun x => V x) (fun m x => G m x) θ' θ * g θ
          ∂circleMeasure ∂circleMeasure := by
  have hM := matched_pertPair_planes (ζ := habZeta τ F) hr hV hG (continuous_circleFreq τ F e3)
    (continuous_circleFreq τ F.neg e3) (norm_circleFreq_le τ F he3)
    (norm_circleFreq_le τ F.neg he3) g (star k)
  rw [(inner_freeQ_eq F hη hηc he3 r V G hηr k g).1, hM.2.2, integral_prod _ hM.2.1]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star k] with θ' hθ'
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [freeKerQ, hθ', Pi.star_apply, Complex.star_def]

end FreeQ

/-! ## Section 7: the multiplier bounds -/

section Bounds

theorem norm_habZeta_le (τ : ℝ) (F : HabFrame) (m : Fin 3) : ‖habZeta τ F m‖ ≤ 2 * |τ| := by
  have h1 : |F.e1 m| ≤ 1 := by
    simpa only [Real.norm_eq_abs, F.norm_e1] using PiLp.norm_apply_le F.e1 m
  have h2 : |F.e2 m| ≤ 1 := by
    simpa only [Real.norm_eq_abs, F.norm_e2] using PiLp.norm_apply_le F.e2 m
  rw [habZeta]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  nlinarith [abs_nonneg τ]

variable {τ : ℝ} (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)

include he3 in
theorem norm_modeA_free_le (m : Fin 3) (θ : ℝ) :
    ‖modeA (habZeta τ F) (circleFreq τ F e3) m θ‖ ≤ 5 * |τ| := by
  have := norm_modeA_le (norm_circleFreq_le τ F he3) (habZeta τ F) m θ
  linarith [norm_habZeta_le τ F m]

include he3 in
theorem norm_modeB_free_le (m : Fin 3) (θ' : ℝ) :
    ‖modeB (habZeta τ F) (circleFreq τ F.neg e3) m θ'‖ ≤ 5 * |τ| := by
  have := norm_modeB_le (norm_circleFreq_le τ F.neg he3) (habZeta τ F) m θ'
  linarith [norm_habZeta_le τ F m]

include he3 in
/-- `|P_r| = |∑ₘ aₘ(θ) bₘ(θ')| ≤ 75 (1 + |τ|)²`. -/
theorem norm_symR_le (θ' θ : ℝ) :
    ‖∑ m, modeA (habZeta τ F) (circleFreq τ F e3) m θ *
        modeB (habZeta τ F) (circleFreq τ F.neg e3) m θ'‖ ≤ 75 * (1 + |τ|) ^ 2 := by
  have hm : ∀ m, ‖modeA (habZeta τ F) (circleFreq τ F e3) m θ *
      modeB (habZeta τ F) (circleFreq τ F.neg e3) m θ'‖ ≤ 25 * (1 + |τ|) ^ 2 := by
    intro m
    rw [norm_mul]
    have ha := norm_modeA_free_le (τ := τ) F he3 m θ
    have hb := norm_modeB_free_le (τ := τ) F he3 m θ'
    have h0 : (5 * |τ|) * (5 * |τ|) ≤ 25 * (1 + |τ|) ^ 2 := by nlinarith [abs_nonneg τ]
    exact (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans h0
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m, ‖modeA (habZeta τ F) (circleFreq τ F e3) m θ *
        modeB (habZeta τ F) (circleFreq τ F.neg e3) m θ'‖
      ≤ ∑ _m : Fin 3, 25 * (1 + |τ|) ^ 2 := Finset.sum_le_sum fun m _ => hm m
    _ = 75 * (1 + |τ|) ^ 2 := by simp; ring

include he3 in
/-- `|P_{Gₘ}| = |bₘ(θ') + aₘ(θ)| ≤ 10 (1 + |τ|)`. -/
theorem norm_symG_le (m : Fin 3) (θ' θ : ℝ) :
    ‖modeB (habZeta τ F) (circleFreq τ F.neg e3) m θ' +
        modeA (habZeta τ F) (circleFreq τ F e3) m θ‖ ≤ 10 * (1 + |τ|) := by
  have ha := norm_modeA_free_le (τ := τ) F he3 m θ
  have hb := norm_modeB_free_le (τ := τ) F he3 m θ'
  refine (norm_add_le _ _).trans ?_
  linarith [abs_nonneg τ]

end Bounds

end MathlibExt.Analysis.Scattering.W12FreeKernel3D
