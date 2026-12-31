/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# Korn's inequality on a scattering box (rung 3c)

For a field `v` with frame components, supported in a box `S` of the region of a `ScatChart`,
`∫ ρ |∇_V v|² ≤ C (∫ ρ |dsF v|² + ∫ ρ |v|²)` with `ρ = x^{2r-4}` the `L2F` weight and
`(∇_V v)ᵢⱼ = Vᵢ vⱼ` the frame gradient (the scattering gradient `scatGrad` in the scattering frame).
This is SUV Lemma 4.5 (Stefanov, Uhlmann, Vasy) in box form.

Main results:
* `symbol_bound`: `|ζ ⊙ v|² ≥ ½ |ζ|² |v|²` for complex `ζ, v ∈ ℂ³`, from the identity
  `frob_symProd`: `|ζ ⊙ v|² = ½(|ζ|²|v|² + |⟨ζ, v⟩|²)`. `symbol_bound_sharp`: the `½` is
  attained, so `σ_min / |ζ| = 1/√2 ≥ 0.50`. Control `traceSymb_no_bound`: the trace part of the
  symbol alone has no such bound.
* `frozen_korn`: for any constant vectors `a₀, a₁, a₂` and `C²`, compactly supported `u`,
  `∫ |∂_a u|² ≤ 2 ∫ |sym ∂_a u|²`. The cross term is `∫ |div_a u|² ≥ 0` after two integrations
  by parts (`integral_swap`), which is the symbol identity on the physical side; no Plancherel
  is needed.
* `frob_freeze_err`: freezing the frame at `a` costs `|∇_V v − ∂_a v|² ≤ 9 ε² Θ² |∂_a v|²` when
  `‖Vᵢ − aᵢ‖ ≤ ε` on `S` and `a` has a coframe of norm `≤ Θ`.
* `dsF_eq`: `dsF v = toSym6 (sym ∇_V v + M v)` with the lower-order term `M v` of
  `lowerM` (from the conjugation and `Γs`), `|M v|² ≤ 9 (Φ + 3G)² |v|²`.
* `scat_korn` (headline): if `9 ε² Θ² ≤ 1/8`, `|Vᵢ(F/x)| ≤ Φ`, `|Γs| ≤ G` and
  `ρmin ≤ ρ ≤ ρmax` on `S`, then
  `∫ ρ |∇_V v|² ≤ 36 (ρmax/ρmin) (∫ ρ |dsF v|² + 9 (Φ + 3G)² ∫ ρ |v|²)`.
* `modelChart_frame_hyps`: the frame hypotheses hold on the model chart with `ε = 0`, `Θ = 1`.

Deviations from the dispatch: the frozen step is proved by integration by parts rather than
Plancherel (same identity; the symbol bound is still proved as a lemma), and the box step freezes
the frame directly (Lipschitz on the box), so neither 4a's partition nor 4d1a's
`freezing_assembly_entries` is needed for a single box. The two integrability hypotheses on the
right-hand side only say that the right-hand side is finite.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145), Lemma 4.5, and G. Uhlmann, A. Vasy (Invent. Math. 205
(2016))
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

namespace MathlibExt.Analysis.Scattering.ScatKorn3D

/-! ### The symbol bound -/

/-- The symmetric product `(ζ ⊙ v)ᵢⱼ = (ζᵢ vⱼ + ζⱼ vᵢ) / 2`. -/
def symProd (ζ v : Fin 3 → ℂ) (i j : Fin 3) : ℂ := (ζ i * v j + ζ j * v i) / 2

/-- The squared Frobenius norm of a `3 × 3` complex matrix. -/
def frob (T : Fin 3 → Fin 3 → ℂ) : ℝ := ∑ i, ∑ j, ‖T i j‖ ^ 2

/-- The squared norm of a vector of `ℂ³`. -/
def nsq (v : Fin 3 → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- `|ζ ⊙ v|² = ½ (|ζ|² |v|² + |⟨ζ, v⟩|²)` for complex `ζ`. -/
theorem frob_symProd (ζ v : Fin 3 → ℂ) :
    frob (symProd ζ v) = (nsq ζ * nsq v + Complex.normSq (∑ i, ζ i * conj (v i))) / 2 := by
  simp only [frob, nsq, symProd, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

/-- **The symbol bound** `|ζ ⊙ v|² ≥ ½ |ζ|² |v|²`, for complex `ζ`. -/
theorem symbol_bound (ζ v : Fin 3 → ℂ) : nsq ζ * nsq v / 2 ≤ frob (symProd ζ v) := by
  rw [frob_symProd]
  have := Complex.normSq_nonneg (∑ i, ζ i * conj (v i))
  linarith

/-- The constant `½` is attained (`ζ ⊥ v`), so `σ_min / |ζ| = 1/√2 ≥ 0.50`. -/
theorem symbol_bound_sharp :
    frob (symProd ![1, 0, 0] ![0, 1, 0]) = nsq ![1, 0, 0] * nsq ![0, 1, 0] / 2 := by
  simp [frob, symProd, nsq, Fin.sum_univ_three]; norm_num

/-- The trace part of the symbol, `(ζ · v) / 3 · I`. -/
def traceSymb (ζ v : Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  if i = j then (∑ k, ζ k * v k) / 3 else 0

/-- **Control.** The trace part alone has no lower bound: it vanishes at `ζ = e₀`, `v = e₁`. -/
theorem traceSymb_no_bound :
    ¬ ∀ ζ v : Fin 3 → ℂ, nsq ζ * nsq v / 2 ≤ frob (traceSymb ζ v) := by
  intro h
  have := h ![1, 0, 0] ![0, 1, 0]
  simp [frob, traceSymb, nsq, Fin.sum_univ_three] at this
  norm_num at this

/-! ### The frozen Korn inequality -/

/-- The pointwise identity behind Korn: `|sym D|² = ½ |D|² + ½ Re Σ Dᵢⱼ conj Dⱼᵢ`. -/
theorem frob_sym (D : Fin 3 → Fin 3 → ℂ) :
    frob (fun i j => (D i j + D j i) / 2) =
      frob D / 2 + (∑ i, ∑ j, D i j * conj (D j i)).re / 2 := by
  simp only [frob, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.div_re,
    Complex.div_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

/-- `∂_b` of `∂_a g`, as the second derivative. -/
theorem hasFDerivAt_dir {g : E3 → ℂ} (hg : ContDiff ℝ 2 g) (z b : E3) :
    HasFDerivAt (fun y => fderiv ℝ g y b) ((fderiv ℝ (fderiv ℝ g) z).flip b) z := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have := h2.hasFDerivAt.clm_apply (hasFDerivAt_const b z)
  simpa using this

theorem integrable_of_cpt {h : E3 → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Integrable h := hc.integrable_of_hasCompactSupport hs

/-- One integration by parts: `∫ ∂_a f · conj ∂_b g = -∫ f · conj ∂_a ∂_b g`. -/
theorem integral_ibp_conj {f g : E3 → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (a b : E3) :
    ∫ z, fderiv ℝ f z a * conj (fderiv ℝ g z b) =
      -∫ z, f z * conj (fderiv ℝ (fderiv ℝ g) z a b) := by
  set G : E3 → ℂ := fun z => conj (fderiv ℝ g z b)
  have hG : ∀ z, HasFDerivAt G
      ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp
        ((fderiv ℝ (fderiv ℝ g) z).flip b)) z := fun z =>
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp z (hasFDerivAt_dir hg z b)
  have hGa : ∀ z, fderiv ℝ G z a = conj (fderiv ℝ (fderiv ℝ g) z a b) := fun z => by
    rw [(hG z).fderiv]; rfl
  have hf1 : Continuous f := hf.continuous
  have hdf : Continuous fun z => fderiv ℝ f z a :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hd2 : Continuous fun z => fderiv ℝ (fderiv ℝ g) z a b :=
    ((((hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))).clm_apply
      continuous_const).clm_apply
      continuous_const
  have hdg : Continuous fun z => fderiv ℝ g z b :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hGc : Continuous G := Complex.continuous_conj.comp hdg
  have hfa : HasCompactSupport fun z => fderiv ℝ f z a := by
    have := (hfc.fderiv (𝕜 := ℝ))
    exact this.comp_left (g := fun L : E3 →L[ℝ] ℂ => L a) (by simp)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := G)
    (v := a)
    (integrable_of_cpt (hdf.mul hGc) (hfa.mul_right))
    (integrable_of_cpt (hf1.mul (by
        simpa [hGa, Function.comp_def] using Complex.continuous_conj.comp hd2)) hfc.mul_right)
    (integrable_of_cpt (hf1.mul hGc) hfc.mul_right)
    (fun z _ => (hf.differentiable (by norm_num)) z) (fun z _ => (hG z).differentiableAt)
  simp only [hGa] at key
  rw [key, neg_neg]

/-- Two integrations by parts and Schwarz: `∫ ∂_a f conj ∂_b g = ∫ ∂_b f conj ∂_a g`. -/
theorem integral_swap {f g : E3 → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (a b : E3) :
    ∫ z, fderiv ℝ f z a * conj (fderiv ℝ g z b) =
      ∫ z, fderiv ℝ f z b * conj (fderiv ℝ g z a) := by
  rw [integral_ibp_conj hf hg hfc a b, integral_ibp_conj hf hg hfc b a]
  congr 2
  funext z
  have hS : IsSymmSndFDerivAt ℝ g z := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hS a b]

/-- The frozen frame gradient `Dᵢⱼ = ∂_{aᵢ} uⱼ` for constant vectors `aᵢ`. -/
def frozenD (u : Fin 3 → E3 → ℂ) (a : Fin 3 → E3) (z : E3) (i j : Fin 3) : ℂ :=
  fderiv ℝ (u j) z (a i)

/-- Its symmetric part. -/
def symD (D : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) : ℂ := (D i j + D j i) / 2

section Frozen

variable {u : Fin 3 → E3 → ℂ} (hu : ∀ j, ContDiff ℝ 2 (u j))
  (huc : ∀ j, HasCompactSupport (u j)) (a : Fin 3 → E3)
include hu huc

omit huc in
theorem continuous_frozenD (i j : Fin 3) : Continuous fun z => frozenD u a z i j :=
  ((hu j).continuous_fderiv (by norm_num)).clm_apply continuous_const

omit hu in
theorem hasCompactSupport_frozenD (i j : Fin 3) : HasCompactSupport fun z => frozenD u a z i j :=
  ((huc j).fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (a i)) (by simp)

theorem integrable_frozenD_mul (i j k l : Fin 3) :
    Integrable fun z => frozenD u a z i j * conj (frozenD u a z k l) :=
  integrable_of_cpt ((continuous_frozenD hu a i j).mul
    (Complex.continuous_conj.comp (continuous_frozenD hu a k l)))
    (hasCompactSupport_frozenD huc a i j).mul_right

theorem integrable_frob_frozenD : Integrable fun z => frob (frozenD u a z) := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hc : Continuous fun z => ‖frozenD u a z i j‖ ^ 2 := (continuous_frozenD hu a i j).norm.pow 2
  exact hc.integrable_of_hasCompactSupport
    ((hasCompactSupport_frozenD huc a i j).comp_left (g := fun c : ℂ => ‖c‖ ^ 2) (by simp))

/-- The cross term integrates to `∫ |div_a u|² ≥ 0`. -/
theorem integral_cross_nonneg :
    0 ≤ ∫ z, (∑ i, ∑ j, frozenD u a z i j * conj (frozenD u a z j i)).re := by
  have hI : ∀ i j, ∫ z, frozenD u a z i j * conj (frozenD u a z j i) =
      ∫ z, frozenD u a z j j * conj (frozenD u a z i i) := fun i j =>
    integral_swap (hu j) (hu i) (huc j) (a i) (a j)
  have hint : Integrable fun z => ∑ i, ∑ j, frozenD u a z i j * conj (frozenD u a z j i) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_frozenD_mul hu huc a i j j i
  have hint' : Integrable fun z => ∑ i, ∑ j, frozenD u a z j j * conj (frozenD u a z i i) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_frozenD_mul hu huc a j j i i
  have e1 : ∫ z, ∑ i, ∑ j, frozenD u a z i j * conj (frozenD u a z j i) =
      ∫ z, ∑ i, ∑ j, frozenD u a z j j * conj (frozenD u a z i i) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_frozenD_mul hu huc a i j j i,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_frozenD_mul hu huc a j j i i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_frozenD_mul hu huc a i j j i,
      integral_finsetSum _ fun j _ => integrable_frozenD_mul hu huc a j j i i]
    exact Finset.sum_congr rfl fun j _ => hI i j
  have hpt : ∀ z, (∑ i, ∑ j, frozenD u a z j j * conj (frozenD u a z i i)) =
      ((Complex.normSq (∑ j, frozenD u a z j j) : ℝ) : ℂ) := fun z => by
    rw [← Complex.mul_conj, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  have r1 := integral_re hint
  have r2 := integral_re hint'
  simp only [RCLike.re_to_complex] at r1 r2
  rw [r1, e1, ← r2]
  exact integral_nonneg fun z => by
    simp only [hpt z, Complex.ofReal_re]; exact Complex.normSq_nonneg _

/-- **Frozen Korn inequality** (constant frame `a`, no invertibility needed):
`∫ |∂_a u|² ≤ 2 ∫ |sym ∂_a u|²`. -/
theorem frozen_korn :
    ∫ z, frob (frozenD u a z) ≤ 2 * ∫ z, frob (symD (frozenD u a z)) := by
  have hpt : ∀ z, frob (symD (frozenD u a z)) = frob (frozenD u a z) / 2 +
      (∑ i, ∑ j, frozenD u a z i j * conj (frozenD u a z j i)).re / 2 := fun z =>
    frob_sym (frozenD u a z)
  have hre : Integrable fun z => (∑ i, ∑ j, frozenD u a z i j * conj (frozenD u a z j i)).re := by
    have := (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ
      fun j _ => integrable_frozenD_mul hu huc a i j j i).re
    simpa [RCLike.re_to_complex] using this
  simp only [hpt]
  rw [integral_add ((integrable_frob_frozenD hu huc a).div_const 2) (hre.div_const 2),
    integral_div, integral_div]
  have := integral_cross_nonneg hu huc a
  linarith

end Frozen

/-! ### Matrix norm inequalities -/

theorem sq_norm_add_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h0 := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem frob_nonneg (T : Fin 3 → Fin 3 → ℂ) : 0 ≤ frob T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frob_add_le (A B : Fin 3 → Fin 3 → ℂ) :
    frob (fun i j => A i j + B i j) ≤ 2 * frob A + 2 * frob B := by
  simp only [frob, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sq_norm_add_le _ _

theorem frob_symD_le (B : Fin 3 → Fin 3 → ℂ) : frob (symD B) ≤ frob B := by
  have h : ∀ i j, ‖symD B i j‖ ^ 2 ≤ (‖B i j‖ ^ 2 + ‖B j i‖ ^ 2) / 2 := fun i j => by
    have := sq_norm_add_le (B i j) (B j i)
    simp only [symD, norm_div, Complex.norm_ofNat, div_pow]
    linarith
  calc frob (symD B) ≤ ∑ i, ∑ j, (‖B i j‖ ^ 2 + ‖B j i‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = frob B := by
        simp only [add_div, Finset.sum_add_distrib, frob, ← Finset.sum_div]
        rw [Finset.sum_comm (f := fun i j => ‖B j i‖ ^ 2)]
        ring

/-- A covector is bounded by its values on a frame that has a bounded coframe. -/
theorem norm_clm_le_frame {a : Fin 3 → E3} {θ : Fin 3 → (E3 →L[ℝ] ℝ)} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hspan : ∀ b, b = ∑ i, θ i b • a i) (hθ : ∀ i, ‖θ i‖ ≤ Θ) (L : E3 →L[ℝ] ℂ) :
    ‖L‖ ≤ Θ * ∑ i, ‖L (a i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  conv_lhs => rw [hspan b]
  simp only [map_sum, map_smul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : |θ i b| ≤ Θ * ‖b‖ := by
    have := (θ i).le_opNorm b
    rw [Real.norm_eq_abs] at this
    nlinarith [hθ i, norm_nonneg b]
  have := norm_nonneg (L (a i))
  nlinarith

/-! ### The box step -/

section Box

variable (ch : ScatChart)

/-- The lower-order part of `dsF`: `(Mv)ᵢⱼ = ½(φᵢvⱼ + φⱼvᵢ) − Σₖ Γsᵏᵢⱼ vₖ`, `φᵢ = Vᵢ(F/x)`. -/
def lowerM (F : ℝ) (v : E3 → Vec3C) (z : E3) (i j : Fin 3) : ℂ :=
  ((fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i) : ℝ) * v z j +
      (fderiv ℝ (fun y => F / ch.x y) z (ch.frame z j) : ℝ) * v z i) / 2 -
    ∑ k, (ch.Γs z k i j : ℂ) * v z k

/-- The product rule for the conjugation, in the frame. -/
theorem frameD_conj (F : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) {z : E3}
    (hz : z ∈ ch.region) (i j : Fin 3) :
    ch.frameD (fun y => (rexp (F / ch.x y) : ℂ) • v y) z i j =
      (rexp (F / ch.x z) : ℂ) * (ch.frameD v z i j +
        (fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i) : ℝ) * v z j) := by
  have hq : DifferentiableAt ℝ (fun y => F / ch.x y) z :=
    ((ch.contDiffOn_div_x F).differentiableOn (by norm_num)).differentiableAt
      (ch.isOpen_region.mem_nhds hz)
  have he := (Complex.ofRealCLM.hasFDerivAt (x := rexp (F / ch.x z))).comp z hq.hasFDerivAt.exp
  have hvj : DifferentiableAt ℝ (fun y => v y j) z :=
    (((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hv
      |>.differentiable one_ne_zero) z
  have hprod := he.mul hvj.hasFDerivAt
  have hfun : (fun y => ((rexp (F / ch.x y) : ℂ) • v y : Vec3C) j) =
      (Complex.ofRealCLM ∘ fun y => rexp (F / ch.x y)) * fun y => v y j := by
    funext y; simp
  simp only [ScatChart.frameD]
  rw [hfun, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- `dsF v = toSym6 (sym(frame gradient of v) + M v)`: the conjugation only adds the
lower-order term. -/
theorem dsF_eq (F : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) {z : E3} (hz : z ∈ ch.region) :
    ch.dsF F v z = toSym6 fun i j => symD (ch.frameD v z) i j + lowerM ch F v z i j := by
  have hd : ch.dsym (fun y => (rexp (F / ch.x y) : ℂ) • v y) z = fun i j =>
      (rexp (F / ch.x z) : ℂ) * (symD (ch.frameD v z) i j + lowerM ch F v z i j) := by
    funext i j
    simp only [ScatChart.dsym, frameD_conj ch F hv hz, symD, lowerM, PiLp.smul_apply,
      smul_eq_mul]
    ring_nf
    rw [Finset.mul_sum]
    ring_nf
  have h1 : (rexp (-F / ch.x z) : ℂ) * (rexp (F / ch.x z) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  simp only [ScatChart.dsF, hd]
  ext k
  simp only [toSym6, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
  linear_combination (↑(symCoef k) * (symD (ch.frameD v z) (symIdx k).1 (symIdx k).2 +
    lowerM ch F v z (symIdx k).1 (symIdx k).2)) * h1

/-- `‖toSym6 T‖² = |T|²_F` for a symmetric `T`. -/
theorem norm_toSym6_sq {T : Fin 3 → Fin 3 → ℂ} (hT : ∀ i j, T i j = T j i) :
    ‖toSym6 T‖ ^ 2 = frob T := by
  rw [PiLp.norm_sq_eq_of_L2]
  have h2 : ‖((√2 : ℝ) : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  simp only [toSym6, PiLp.toLp_apply, norm_mul, mul_pow, frob, Fin.sum_univ_succ,
    Fin.sum_univ_zero, symIdx, symCoef]
  simp [hT 1 0, hT 2 0, hT 2 1]
  ring

theorem lowerM_symm (F : ℝ) (v : E3 → Vec3C) (z : E3) (i j : Fin 3) :
    lowerM ch F v z i j = lowerM ch F v z j i := by
  simp only [lowerM, ScatChart.Γs]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by rw [add_comm (ch.Γ z k i j)]

theorem norm_lowerM_le (F : ℝ) (v : E3 → Vec3C) (z : E3) {Φ G : ℝ}
    (hφ : ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ k i j, |ch.Γs z k i j| ≤ G) (i j : Fin 3) :
    ‖lowerM ch F v z i j‖ ≤ (Φ + 3 * G) * ‖v z‖ := by
  have hv : ∀ k, ‖v z k‖ ≤ ‖v z‖ := fun k => PiLp.norm_apply_le (v z) k
  have hn := norm_nonneg (v z)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 0 0)
  have t1 : ‖((fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i) : ℝ) : ℂ) * v z j‖ ≤
      Φ * ‖v z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hφ i) (hv j) (norm_nonneg _) ((abs_nonneg _).trans (hφ i))
  have t2 : ‖((fderiv ℝ (fun y => F / ch.x y) z (ch.frame z j) : ℝ) : ℂ) * v z i‖ ≤
      Φ * ‖v z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hφ j) (hv i) (norm_nonneg _) ((abs_nonneg _).trans (hφ j))
  have t3 : ‖∑ k, (ch.Γs z k i j : ℂ) * v z k‖ ≤ 3 * G * ‖v z‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖(ch.Γs z k i j : ℂ) * v z k‖ ≤ ∑ _k : Fin 3, G * ‖v z‖ :=
          Finset.sum_le_sum fun k _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hG k i j) (hv k) (norm_nonneg _) hG0
      _ = 3 * G * ‖v z‖ := by simp; ring
  have := norm_add_le (((fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i) : ℝ) : ℂ) * v z j)
    (((fderiv ℝ (fun y => F / ch.x y) z (ch.frame z j) : ℝ) : ℂ) * v z i)
  calc ‖lowerM ch F v z i j‖ ≤ ‖(((fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i) : ℝ) : ℂ) *
        v z j + ((fderiv ℝ (fun y => F / ch.x y) z (ch.frame z j) : ℝ) : ℂ) * v z i) / 2‖ +
        ‖∑ k, (ch.Γs z k i j : ℂ) * v z k‖ := norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_div, Complex.norm_ofNat]
        linarith

theorem frob_lowerM_le (F : ℝ) (v : E3 → Vec3C) (z : E3) {Φ G : ℝ}
    (hφ : ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ k i j, |ch.Γs z k i j| ≤ G) :
    frob (lowerM ch F v z) ≤ 9 * (Φ + 3 * G) ^ 2 * ‖v z‖ ^ 2 := by
  have h : ∀ i j, ‖lowerM ch F v z i j‖ ^ 2 ≤ ((Φ + 3 * G) * ‖v z‖) ^ 2 := fun i j =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_lowerM_le ch F v z hφ hG i j) 2
  calc frob (lowerM ch F v z) ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ((Φ + 3 * G) * ‖v z‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp; ring

/-- `(b₀ + b₁ + b₂)² ≤ 3 (b₀² + b₁² + b₂²)`. -/
theorem sq_sum_three_le (b : Fin 3 → ℝ) : (∑ i, b i) ^ 2 ≤ 3 * ∑ i, b i ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (b 0 - b 1), sq_nonneg (b 0 - b 2), sq_nonneg (b 1 - b 2)]

/-- The components of `v`. -/
def comps (v : E3 → Vec3C) (j : Fin 3) : E3 → ℂ := fun y => v y j

theorem contDiff_comps {n : WithTop ℕ∞} {v : E3 → Vec3C} (hv : ContDiff ℝ n v) (j : Fin 3) :
    ContDiff ℝ n (comps v j) :=
  ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hv

theorem hasCompactSupport_comps {v : E3 → Vec3C} (hvc : HasCompactSupport v) (j : Fin 3) :
    HasCompactSupport (comps v j) :=
  hvc.comp_left (g := fun w : Vec3C => w j) (by simp)

theorem fderiv_comps_eq_zero {v : E3 → Vec3C} {z : E3} (hz : z ∉ tsupport v) (j : Fin 3) :
    fderiv ℝ (comps v j) z = 0 := by
  have : comps v j =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
    simp [comps, hy]
  rw [this.fderiv_eq]; simp

section BoxBounds

variable {a : Fin 3 → E3} {θ : Fin 3 → (E3 →L[ℝ] ℝ)} {Θ ε κ : ℝ}

/-- The absolute freezing hypothesis gives the relative one with `κ = Θ ε`. -/
theorem rel_of_abs (hΘ : 0 ≤ Θ) (hθ : ∀ i, ‖θ i‖ ≤ Θ) {z : E3}
    (hz : ∀ i, ‖ch.frame z i - a i‖ ≤ ε) (i l : Fin 3) :
    |θ l (ch.frame z i - a i)| ≤ Θ * ε := by
  have := (θ l).le_opNorm (ch.frame z i - a i)
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul (hθ l) (hz i) (norm_nonneg _) hΘ)

/-- **Freezing the frame, relative form.** If `|θₗ(Vᵢ(z) − aᵢ)| ≤ κ` for the coframe `θ` of
`a`, the frame gradient differs from the frozen one by `|E|² ≤ 9 κ² |D_a v|²`. -/
theorem frob_freeze_err_rel {κ : ℝ} (hspan : ∀ b, b = ∑ i, θ i b • a i)
    (v : E3 → Vec3C) {z : E3} (hz : ∀ i l, |θ l (ch.frame z i - a i)| ≤ κ) :
    frob (fun i j => ch.frameD v z i j - frozenD (comps v) a z i j) ≤
      9 * κ ^ 2 * frob (frozenD (comps v) a z) := by
  set Fz := frozenD (comps v) a z
  have hent : ∀ i j, ‖ch.frameD v z i j - Fz i j‖ ^ 2 ≤ 3 * κ ^ 2 * ∑ i', ‖Fz i' j‖ ^ 2 := by
    intro i j
    have e : ch.frameD v z i j - Fz i j = fderiv ℝ (comps v j) z (ch.frame z i - a i) := by
      simp only [ScatChart.frameD, Fz, frozenD, map_sub]; rfl
    have h1 : ‖fderiv ℝ (comps v j) z (ch.frame z i - a i)‖ ≤ κ * ∑ i', ‖Fz i' j‖ := by
      conv_lhs => rw [hspan (ch.frame z i - a i)]
      simp only [map_sum, map_smul]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hz i l) (norm_nonneg _)
    have h3 := sq_sum_three_le fun i' => ‖Fz i' j‖
    rw [e]
    calc _ ≤ (κ * ∑ i', ‖Fz i' j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = κ ^ 2 * (∑ i', ‖Fz i' j‖) ^ 2 := by ring
      _ ≤ κ ^ 2 * (3 * ∑ i', ‖Fz i' j‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  calc frob (fun i j => ch.frameD v z i j - Fz i j)
      ≤ ∑ _i : Fin 3, ∑ j, 3 * κ ^ 2 * ∑ i', ‖Fz i' j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
    _ = 9 * κ ^ 2 * frob Fz := by
        simp only [frob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        rw [Finset.sum_comm]
        ring

/-- **Freezing the frame.** If `‖Vᵢ(z) − aᵢ‖ ≤ ε` and `a` has a coframe bounded by `Θ`, the
frame gradient differs from the frozen one by `|E|² ≤ 9 ε² Θ² |D_a v|²`. -/
theorem frob_freeze_err (hΘ : 0 ≤ Θ) (hε : 0 ≤ ε) (hspan : ∀ b, b = ∑ i, θ i b • a i)
    (hθ : ∀ i, ‖θ i‖ ≤ Θ) (v : E3 → Vec3C) {z : E3} (hz : ∀ i, ‖ch.frame z i - a i‖ ≤ ε) :
    frob (fun i j => ch.frameD v z i j - frozenD (comps v) a z i j) ≤
      9 * ε ^ 2 * Θ ^ 2 * frob (frozenD (comps v) a z) := by
  set Fz := frozenD (comps v) a z
  have hent : ∀ i j, ‖ch.frameD v z i j - Fz i j‖ ^ 2 ≤
      3 * ε ^ 2 * Θ ^ 2 * ∑ i', ‖Fz i' j‖ ^ 2 := by
    intro i j
    have e : ch.frameD v z i j - Fz i j = fderiv ℝ (comps v j) z (ch.frame z i - a i) := by
      simp only [ScatChart.frameD, Fz, frozenD, map_sub]; rfl
    have h1 : ‖fderiv ℝ (comps v j) z (ch.frame z i - a i)‖ ≤ ‖fderiv ℝ (comps v j) z‖ * ε :=
      ((fderiv ℝ (comps v j) z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _))
    have h2 : ‖fderiv ℝ (comps v j) z‖ ≤ Θ * ∑ i', ‖Fz i' j‖ :=
      norm_clm_le_frame hΘ hspan hθ _
    have h3 := sq_sum_three_le fun i' => ‖Fz i' j‖
    have hs : 0 ≤ ∑ i', ‖Fz i' j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [e]
    calc _ ≤ (‖fderiv ℝ (comps v j) z‖ * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (Θ * (∑ i', ‖Fz i' j‖) * ε) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 hε) 2
      _ = ε ^ 2 * Θ ^ 2 * (∑ i', ‖Fz i' j‖) ^ 2 := by ring
      _ ≤ ε ^ 2 * Θ ^ 2 * (3 * ∑ i', ‖Fz i' j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  calc frob (fun i j => ch.frameD v z i j - Fz i j)
      ≤ ∑ _i : Fin 3, ∑ j, 3 * ε ^ 2 * Θ ^ 2 * ∑ i', ‖Fz i' j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
    _ = 9 * ε ^ 2 * Θ ^ 2 * frob Fz := by
        simp only [frob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        rw [Finset.sum_comm]
        ring

theorem frob_neg (A : Fin 3 → Fin 3 → ℂ) : frob (fun i j => -A i j) = frob A := by
  simp [frob]

/-- (a) the frame gradient by the frozen one. -/
theorem frob_frameD_le (hspan : ∀ b, b = ∑ i, θ i b • a i)
    (v : E3 → Vec3C) {z : E3} (hz : ∀ i l, |θ l (ch.frame z i - a i)| ≤ κ) :
    frob (ch.frameD v z) ≤ (2 + 18 * κ ^ 2) * frob (frozenD (comps v) a z) := by
  have h := frob_add_le (frozenD (comps v) a z)
    (fun i j => ch.frameD v z i j - frozenD (comps v) a z i j)
  have he := frob_freeze_err_rel ch hspan v hz
  have eq : (fun i j => frozenD (comps v) a z i j +
      (ch.frameD v z i j - frozenD (comps v) a z i j)) = ch.frameD v z := by
    funext i j; ring
  rw [eq] at h
  linarith

/-- (b) the symmetric frozen gradient by the symmetric frame gradient. -/
theorem frob_symD_frozen_le (hspan : ∀ b, b = ∑ i, θ i b • a i)
    (v : E3 → Vec3C) {z : E3} (hz : ∀ i l, |θ l (ch.frame z i - a i)| ≤ κ) :
    frob (symD (frozenD (comps v) a z)) ≤
      2 * frob (symD (ch.frameD v z)) + 18 * κ ^ 2 * frob (frozenD (comps v) a z) := by
  set E := fun i j => ch.frameD v z i j - frozenD (comps v) a z i j
  have h := frob_add_le (symD (ch.frameD v z)) (symD fun i j => -E i j)
  have h2 := frob_symD_le fun i j => -E i j
  have he := frob_freeze_err_rel ch hspan v hz
  rw [frob_neg] at h2
  have eq : (fun i j => symD (ch.frameD v z) i j + symD (fun i j => -E i j) i j) =
      symD (frozenD (comps v) a z) := by
    funext i j; simp only [symD, E]; ring
  rw [eq] at h
  linarith

/-- (c) the symmetric frame gradient by `dsF` and `v`. -/
theorem frob_symD_frameD_le (F : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v) {z : E3}
    (hz : z ∈ ch.region) {Φ G : ℝ}
    (hφ : ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ k i j, |ch.Γs z k i j| ≤ G) :
    frob (symD (ch.frameD v z)) ≤
      2 * ‖ch.dsF F v z‖ ^ 2 + 18 * (Φ + 3 * G) ^ 2 * ‖v z‖ ^ 2 := by
  set T := fun i j => symD (ch.frameD v z) i j + lowerM ch F v z i j
  have hT : ∀ i j, T i j = T j i := fun i j => by
    simp only [T, symD, lowerM_symm ch F v z i j]; ring
  have hn : ‖ch.dsF F v z‖ ^ 2 = frob T := by rw [dsF_eq ch F hv hz, norm_toSym6_sq hT]
  have h := frob_add_le T fun i j => -lowerM ch F v z i j
  have hM := frob_lowerM_le ch F v z hφ hG
  rw [frob_neg] at h
  have eq : (fun i j => T i j + -lowerM ch F v z i j) = symD (ch.frameD v z) := by
    funext i j; simp only [T]; ring
  rw [eq] at h
  linarith

end BoxBounds

/-- **Korn's inequality on a scattering box, relative freezing.** As `scat_korn`, with the
frame-freezing hypothesis in the coframe of `a`: `|θₗ(Vᵢ(z) − aᵢ)| ≤ κ` on `S` and `9 κ² ≤ 1/8`.
For a diagonal frame `Vᵢ = λᵢ aᵢ` this is `|λᵢ − 1| ≤ κ`, the relative variation of the frame. -/
theorem scat_korn_rel {a : Fin 3 → E3} {θ : Fin 3 → (E3 →L[ℝ] ℝ)} {κ Φ G ρmin ρmax F r : ℝ}
    {S : Set E3} (hSr : S ⊆ ch.region)
    (hspan : ∀ b, b = ∑ i, θ i b • a i)
    (hfr : ∀ z ∈ S, ∀ i l, |θ l (ch.frame z i - a i)| ≤ κ) (hη : 9 * κ ^ 2 ≤ 1 / 8)
    (hφ : ∀ z ∈ S, ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ z ∈ S, ∀ k i j, |ch.Γs z k i j| ≤ G)
    (hρ0 : 0 < ρmin) (hρ : ∀ z ∈ S, ρmin ≤ ch.weight r z ∧ ch.weight r z ≤ ρmax)
    {v : E3 → Vec3C} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (hvS : tsupport v ⊆ S)
    (hD : Integrable fun z => ch.weight r z * ‖ch.dsF F v z‖ ^ 2)
    (hN : Integrable fun z => ch.weight r z * ‖v z‖ ^ 2) :
    ∫ z, ch.weight r z * frob (ch.frameD v z) ≤
      36 * (ρmax / ρmin) * ((∫ z, ch.weight r z * ‖ch.dsF F v z‖ ^ 2) +
        9 * (Φ + 3 * G) ^ 2 * ∫ z, ch.weight r z * ‖v z‖ ^ 2) := by
  set ρ := ch.weight r
  set K := 9 * (Φ + 3 * G) ^ 2
  set η := 9 * κ ^ 2
  set Fz := fun z => frozenD (comps v) a z
  have hu := contDiff_comps hv
  have huc := hasCompactSupport_comps hvc
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  have hK0 : 0 ≤ K := by positivity
  -- off the support everything vanishes
  have hoff : ∀ z, z ∉ tsupport v → ch.frameD v z = 0 ∧ Fz z = 0 ∧ ch.dsF F v z = 0 ∧
      v z = 0 := by
    intro z hz
    refine ⟨?_, ?_, ch.dsF_eq_zero_of_notMem F hz, image_eq_zero_of_notMem_tsupport hz⟩
    · funext i j
      have := fderiv_comps_eq_zero hz j
      simp only [ScatChart.frameD]
      change fderiv ℝ (comps v j) z (ch.frame z i) = 0
      rw [this]; rfl
    · funext i j
      simp only [Fz, frozenD, fderiv_comps_eq_zero hz j]; rfl
  have hFint : Integrable fun z => frob (Fz z) := integrable_frob_frozenD hu huc a
  have hP0 : 0 ≤ ∫ z, frob (Fz z) := integral_nonneg fun z => frob_nonneg _
  have hD0 : 0 ≤ ∫ z, ρ z * ‖ch.dsF F v z‖ ^ 2 := integral_nonneg fun z => by
    by_cases hz : z ∈ tsupport v
    · exact mul_nonneg (hρ0.le.trans (hρ z (hvS hz)).1) (sq_nonneg _)
    · simp [(hoff z hz).2.2.1]
  have hN0 : 0 ≤ ∫ z, ρ z * ‖v z‖ ^ 2 := integral_nonneg fun z => by
    by_cases hz : z ∈ tsupport v
    · exact mul_nonneg (hρ0.le.trans (hρ z (hvS hz)).1) (sq_nonneg _)
    · simp [(hoff z hz).2.2.2]
  -- step 1: the symmetric frozen gradient
  have hR : Integrable fun z => (4 / ρmin) * (ρ z * ‖ch.dsF F v z‖ ^ 2 +
      K * (ρ z * ‖v z‖ ^ 2)) + 2 * η * frob (Fz z) :=
    ((hD.add (hN.const_mul K)).const_mul _).add (hFint.const_mul _)
  have step1 : ∫ z, frob (symD (Fz z)) ≤ ∫ z, ((4 / ρmin) * (ρ z * ‖ch.dsF F v z‖ ^ 2 +
      K * (ρ z * ‖v z‖ ^ 2)) + 2 * η * frob (Fz z)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => frob_nonneg _) hR
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport v
    · have hzS := hvS hz
      have hb := frob_symD_frozen_le ch hspan v (hfr z hzS)
      have hc := frob_symD_frameD_le ch F hv1 (hSr hzS) (hφ z hzS) (hG z hzS) (v := v)
      obtain ⟨h1, -⟩ := hρ z hzS
      have hd1 : ‖ch.dsF F v z‖ ^ 2 ≤ ρ z * ‖ch.dsF F v z‖ ^ 2 / ρmin := by
        rw [le_div_iff₀ hρ0]; nlinarith [sq_nonneg ‖ch.dsF F v z‖]
      have hd2 : ‖v z‖ ^ 2 ≤ ρ z * ‖v z‖ ^ 2 / ρmin := by
        rw [le_div_iff₀ hρ0]; nlinarith [sq_nonneg ‖v z‖]
      have e : (4 / ρmin) * (ρ z * ‖ch.dsF F v z‖ ^ 2 + K * (ρ z * ‖v z‖ ^ 2)) =
          4 * (ρ z * ‖ch.dsF F v z‖ ^ 2 / ρmin) + 4 * K * (ρ z * ‖v z‖ ^ 2 / ρmin) := by
        field_simp
      simp only [Fz] at hb ⊢
      rw [e]
      have : 18 * κ ^ 2 = 2 * η := by simp only [η]; ring
      rw [this] at hb
      have hK' : 18 * (Φ + 3 * G) ^ 2 = 2 * K := by simp only [K]; ring
      rw [hK'] at hc
      nlinarith [mul_le_mul_of_nonneg_left hd2 hK0]
    · obtain ⟨-, h2, h3, h4⟩ := hoff z hz
      simp only [h2, h3, h4]
      simp [frob, symD]
  -- step 2: Korn and absorption
  have hkorn := frozen_korn hu huc a
  have hA : Integrable fun z => (4 / ρmin) * (ρ z * ‖ch.dsF F v z‖ ^ 2 +
      K * (ρ z * ‖v z‖ ^ 2)) := (hD.add (hN.const_mul K)).const_mul _
  have hint : ∫ z, ((4 / ρmin) * (ρ z * ‖ch.dsF F v z‖ ^ 2 + K * (ρ z * ‖v z‖ ^ 2)) +
      2 * η * frob (Fz z)) = (4 / ρmin) * ((∫ z, ρ z * ‖ch.dsF F v z‖ ^ 2) +
        K * ∫ z, ρ z * ‖v z‖ ^ 2) + 2 * η * ∫ z, frob (Fz z) := by
    calc _ = (∫ z, (4 / ρmin) * (ρ z * ‖ch.dsF F v z‖ ^ 2 + K * (ρ z * ‖v z‖ ^ 2))) +
          ∫ z, 2 * η * frob (Fz z) := integral_add hA (hFint.const_mul _)
      _ = (4 / ρmin) * (∫ z, (ρ z * ‖ch.dsF F v z‖ ^ 2 + K * (ρ z * ‖v z‖ ^ 2))) +
          2 * η * ∫ z, frob (Fz z) := by rw [integral_const_mul, integral_const_mul]
      _ = _ := by
          have e : (∫ z, (ρ z * ‖ch.dsF F v z‖ ^ 2 + K * (ρ z * ‖v z‖ ^ 2))) =
              (∫ z, ρ z * ‖ch.dsF F v z‖ ^ 2) + K * ∫ z, ρ z * ‖v z‖ ^ 2 :=
            (integral_add hD (hN.const_mul K)).trans (by rw [integral_const_mul])
          rw [e]
  rw [hint] at step1
  set P := ∫ z, frob (Fz z)
  set R := (∫ z, ρ z * ‖ch.dsF F v z‖ ^ 2) + K * ∫ z, ρ z * ‖v z‖ ^ 2
  have hR0 : 0 ≤ R := add_nonneg hD0 (mul_nonneg hK0 hN0)
  have hPle : P ≤ 16 * R / ρmin := by
    have h1 : P ≤ 2 * ((4 / ρmin) * R + 2 * η * P) := hkorn.trans (by linarith)
    have h2 : 4 * η * P ≤ P / 2 := by nlinarith
    have e : 2 * ((4 / ρmin) * R + 2 * η * P) = 8 * R / ρmin + 4 * η * P := by ring
    have h4 : P / 2 ≤ 8 * R / ρmin := by linarith
    have e2 : 16 * R / ρmin = 2 * (8 * R / ρmin) := by ring
    linarith
  -- step 3: back to the frame gradient and the weight
  have step3 : ∫ z, ρ z * frob (ch.frameD v z) ≤
      ∫ z, ρmax * (2 + 18 * κ ^ 2) * frob (Fz z) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hFint.const_mul _)
      (Eventually.of_forall fun z => ?_)
    · by_cases hz : z ∈ tsupport v
      · exact mul_nonneg (hρ0.le.trans (hρ z (hvS hz)).1) (frob_nonneg _)
      · simp [(hoff z hz).1, frob]
    · by_cases hz : z ∈ tsupport v
      · have hzS := hvS hz
        have ha := frob_frameD_le ch hspan v (hfr z hzS)
        obtain ⟨h1, h2⟩ := hρ z hzS
        have hρz : 0 ≤ ρ z := hρ0.le.trans h1
        have hf0 := frob_nonneg (ch.frameD v z)
        have hF0 := frob_nonneg (Fz z)
        simp only [Fz] at ha hF0 ⊢
        calc ρ z * frob (ch.frameD v z) ≤ ρ z * ((2 + 18 * κ ^ 2) *
              frob (frozenD (comps v) a z)) := mul_le_mul_of_nonneg_left ha hρz
          _ ≤ ρmax * ((2 + 18 * κ ^ 2) * frob (frozenD (comps v) a z)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      · simp [(hoff z hz).1, (hoff z hz).2.1, frob]
  rw [integral_const_mul] at step3
  by_cases hne : (tsupport v).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hρmax : ρmin ≤ ρmax := (hρ z (hvS hz)).1.trans (hρ z (hvS hz)).2
    have hρmax0 : 0 ≤ ρmax := hρ0.le.trans hρmax
    have hc : 2 + 18 * κ ^ 2 ≤ 9 / 4 := by linarith
    calc _ ≤ ρmax * (2 + 18 * κ ^ 2) * P := step3
      _ ≤ ρmax * (9 / 4) * (16 * R / ρmin) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hc hρmax0) hPle hP0 (by positivity)
      _ = 36 * (ρmax / ρmin) * R := by field_simp; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ z, z ∉ tsupport v := fun z => by simp [hne]
    have hL : ∫ z, ρ z * frob (ch.frameD v z) = 0 := by
      simp [(hoff _ (h0 _)).1, frob]
    have hR' : R = 0 := by
      simp [R, (hoff _ (h0 _)).2.2.1, (hoff _ (h0 _)).2.2.2]
    rw [hL, hR']; simp


/-- **Korn's inequality on a scattering box** (SUV Lemma 4.5 in the box form). -/
theorem scat_korn {a : Fin 3 → E3} {θ : Fin 3 → (E3 →L[ℝ] ℝ)} {Θ ε Φ G ρmin ρmax F r : ℝ}
    {S : Set E3} (hSr : S ⊆ ch.region) (hΘ : 0 ≤ Θ) (_hε : 0 ≤ ε)
    (hspan : ∀ b, b = ∑ i, θ i b • a i) (hθ : ∀ i, ‖θ i‖ ≤ Θ)
    (hfr : ∀ z ∈ S, ∀ i, ‖ch.frame z i - a i‖ ≤ ε) (hη : 9 * ε ^ 2 * Θ ^ 2 ≤ 1 / 8)
    (hφ : ∀ z ∈ S, ∀ i, |fderiv ℝ (fun y => F / ch.x y) z (ch.frame z i)| ≤ Φ)
    (hG : ∀ z ∈ S, ∀ k i j, |ch.Γs z k i j| ≤ G)
    (hρ0 : 0 < ρmin) (hρ : ∀ z ∈ S, ρmin ≤ ch.weight r z ∧ ch.weight r z ≤ ρmax)
    {v : E3 → Vec3C} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (hvS : tsupport v ⊆ S)
    (hD : Integrable fun z => ch.weight r z * ‖ch.dsF F v z‖ ^ 2)
    (hN : Integrable fun z => ch.weight r z * ‖v z‖ ^ 2) :
    ∫ z, ch.weight r z * frob (ch.frameD v z) ≤
      36 * (ρmax / ρmin) * ((∫ z, ch.weight r z * ‖ch.dsF F v z‖ ^ 2) +
        9 * (Φ + 3 * G) ^ 2 * ∫ z, ch.weight r z * ‖v z‖ ^ 2) :=
  scat_korn_rel ch hSr hspan (fun z hz i l => rel_of_abs ch hΘ hθ (hfr z hz) i l)
    (by nlinarith) hφ hG hρ0 hρ hv hvc hvS hD hN

/-! ### Non-vacuity: the frame hypotheses on the model chart -/

/-- On the model chart the frame is the standard basis, frozen with `ε = 0`, with the coordinate
coframe of norm `≤ 1` (`Θ = 1`), so the smallness condition `9 ε² Θ² ≤ 1/8` holds. -/
theorem modelChart_frame_hyps (a₁ a₂ b : ℝ) :
    (∀ c : E3, c = ∑ i, (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) c • EuclideanSpace.single i 1) ∧
    (∀ i, ‖(EuclideanSpace.proj i : E3 →L[ℝ] ℝ)‖ ≤ 1) ∧
    (∀ z i, ‖(modelChart a₁ a₂ b).frame z i - EuclideanSpace.single i 1‖ ≤ 0) ∧
    9 * (0 : ℝ) ^ 2 * 1 ^ 2 ≤ 1 / 8 := by
  refine ⟨fun c => ?_, fun i => ?_, fun z i => by simp [modelChart], by norm_num⟩
  · conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr c]
    simp [EuclideanSpace.basisFun_apply]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    simpa using PiLp.norm_apply_le c i

end Box

end MathlibExt.Analysis.Scattering.ScatKorn3D
