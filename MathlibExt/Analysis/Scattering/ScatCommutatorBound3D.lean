/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D
public import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
public import MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D
public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# Commutator of a frozen kernel with a box cut-off (tensor rigidity rung 4b′)

`scat_commutator_bound`: for each box `j` of rung 4a's partition at scale `R` (#1679,
`ScatBoxPartition3D.phiOf`), and every operator `T` whose kernel in box `j`'s chart lies in the
frozen class `FrozenKernel` (`|K| ≤ A e^{-c d} d⁻²`, `|∇ₓK| ≤ A e^{-c d} d⁻³`, the SCAT-2 bounds,
taken as a hypothesis), the commutator `[φ_j, T] u = φ_j (T u) - T (φ_j u)` maps `L²` to `H¹` with
norm `≤ C(c) A / R`: explicitly `2 (4π/c²) (2 C_g A / R)` on `L²`, `2 (4π/c) (2 C_g A / R) ‖v‖` for
`∂ᵥ` in weak form, and `h1Const c (2 C_g A / R)` for `∫ (1 + π²|ξ|²) |𝓕(·)|²`, `C_g` absolute.

* `schur_op_commutator`: the kernel `(φ x - φ y) G(x, y)` is the kernel of `[φ, T_G]` (by
  inner products against every `v ∈ L²`).
* `FrozenKernel.commK_cexp`: the commutator kernel is in rung 4c's class (`CExpKernel`, #1678)
  with constant `2 G A` when `‖dφ‖ ≤ G`: `|φ x - φ y| |K| ≤ G |Δ| A e^{-c|Δ|}|Δ|⁻²` and
  `|∇ₓ((φ x - φ y) K)| ≤ G A e^{-c|Δ|}|Δ|⁻² + G |Δ| A e^{-c|Δ|}|Δ|⁻³`. So no `p = 0` variant of
  rung 4c is needed.
* `FrozenKernel.commK_op_eq`, `norm_commutator_le`, `weak_commutator_le`, `h1_commutator_le`.
* `boxMap`, the box chart `(X, Y) ↦ (x_j + x_j² X, y_j + x_j Y)`; `cutOff_boxMap`: in it
  `‖d(φ ∘ Ψ)‖ ≤ ‖∇ˢᶜφ‖` (4a's scattering gradient, `≤ C_g / R`); `exists_cutOff_phiOf`.
* `dsc_boxMap_le`: on the half band `x ≥ x_j / 2`, 4g's scattering distance (#1679,
  `WhitneyBoxSchur3D.dsc`) satisfies `dsc(Ψ Z, Ψ Z') ≤ 4 |ΔX| + 2 |ΔY| ≤ 5 ‖Z - Z'‖`. The bound used
  is the gradient one, which also controls the `∇φ · K` term; `phiOf_sub_le` with this comparison
  gives the same Lipschitz constant up to a factor.
* Follow-ups from the review of #1678: `cexp_h1_bound` (the `H¹` norm itself, through
  `WeakDerivToFourierH1_3D.wSq_le_of_weak`) and `sum_sq_matrix_le` (`6 × 6` kernels acting on
  `ℂ⁶`-valued fields, constant `6 B`). Note on rung 4c's hypothesis: `decayProf c 1 0 = 0` (Lean's
  `0 ^ (-1) = 0`), so `CExpKernel.le` forces `K(x, x) = 0`; a caller sets its kernel to `0` on the
  diagonal (a null set). `commK` vanishes there by construction.

Scope: everything is in box `j`'s chart, on `L²(ℝ³; ℂ)` with Lebesgue measure, componentwise for
`Sym6`-valued fields. Moving `AF` (#1683, stated for abstract bounded `B`, `D`, `M`) and its
weighted space `L2F` into the chart, and proving the frozen kernel bounds for `AF`, are NOT done
here: they are the hypothesis `FrozenKernel`. Constants are not sharp.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatCommutatorBound3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (mulOp mulOp_ae inner_mulOp)
open Set MeasureTheory Real Filter
open scoped ComplexInnerProductSpace ComplexConjugate

local notation "L2" => Lp (α := E3) ℂ 2

/-! ## The commutator of a Schur kernel with a multiplication -/

section Commutator

variable {G : E3 → E3 → ℝ} {k kc : E3 → ℝ} {φ : E3 → ℝ} {M : ℝ}

/-- **Commutator identity**: the kernel `(φ x - φ y) G(x, y)` is the kernel of `[φ, T_G]`. -/
theorem schur_op_commutator (hG : SchurKernel G k)
    (hGc : SchurKernel (fun x y => (φ x - φ y) * G x y) kc) (hm : Measurable φ)
    (hb : ∀ z, |φ z| ≤ M) (u : L2) :
    hGc.op u = mulOp hm hb (hG.op u) - hG.op (mulOp hm hb u) := by
  refine ext_inner_right ℂ fun v => ?_
  rw [inner_sub_left, inner_mulOp, hGc.inner_op, hG.inner_op, hG.inner_op,
    ← integral_sub (hG.form_bound u _).1 (hG.form_bound _ v).1]
  refine integral_congr_ae ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (mulOp_ae hm hb v),
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (mulOp_ae hm hb u)]
    with p h1 h2
  simp only [formFun, h1, h2, map_mul, Complex.conj_ofReal]
  push_cast; ring

theorem schur_op_congr {G G' : E3 → E3 → ℝ} {k k' : E3 → ℝ} (h : SchurKernel G k)
    (h' : SchurKernel G' k') (e : G = G') (ek : k = k') : h.op = h'.op := by
  subst e; subst ek; rfl

/-! ## The frozen kernel class and its commutator with a cut-off -/

/-- `‖z‖ e^{-c‖z‖}‖z‖⁻³ = e^{-c‖z‖}‖z‖⁻²` away from `0`. -/
theorem norm_mul_decayProf_three {c : ℝ} {z : E3} (hz : z ≠ 0) :
    ‖z‖ * decayProf c 3 z = decayProf c 2 z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp only [decayProf]
  rw [rpow_neg hr.le, rpow_neg hr.le, rpow_two, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]
  field_simp

/-- **The frozen kernel class** (the SCAT-2 bounds, taken as a hypothesis): in box coordinates
`|K(x, y)| ≤ A e^{-c|x-y|} |x - y|⁻²` and, off the diagonal, an `x`-derivative `K'` with
`‖K'(x, y)‖ ≤ A e^{-c|x-y|} |x - y|⁻³`. -/
structure FrozenKernel (K : E3 → E3 → ℂ) (K' : E3 → E3 → (E3 →L[ℝ] ℂ)) (A c : ℝ) : Prop where
  c_pos : 0 < c
  A_nonneg : 0 ≤ A
  meas : Measurable fun p : E3 × E3 => K p.1 p.2
  meas' : ∀ v, Measurable fun p : E3 × E3 => K' p.1 p.2 v
  deriv : ∀ x y, x ≠ y → HasFDerivAt (fun x => K x y) (K' x y) x
  le : ∀ x y, ‖K x y‖ ≤ A * decayProf c 2 (x - y)
  le' : ∀ x y, x ≠ y → ‖K' x y‖ ≤ A * decayProf c 3 (x - y)

/-- **A cut-off**: differentiable, `|φ| ≤ M` and `‖dφ‖ ≤ G` everywhere. -/
structure CutOff (φ : E3 → ℝ) (M G : ℝ) : Prop where
  diff : Differentiable ℝ φ
  bound : ∀ z, |φ z| ≤ M
  grad : ∀ z, ‖fderiv ℝ φ z‖ ≤ G

namespace CutOff

variable {φ : E3 → ℝ} {M G : ℝ}

theorem G_nonneg (h : CutOff φ M G) : 0 ≤ G := (norm_nonneg _).trans (h.grad 0)

theorem measurable (h : CutOff φ M G) : Measurable φ := h.diff.continuous.measurable

/-- The mean value bound `|φ x - φ y| ≤ G ‖x - y‖`. -/
theorem lipschitz (h : CutOff φ M G) (x y : E3) : |φ x - φ y| ≤ G * ‖x - y‖ := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (s := univ)
    (fun z _ => h.diff z) (fun z _ => h.grad z) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

end CutOff

/-- The commutator kernel `(φ x - φ y) K(x, y)`. -/
def commK (φ : E3 → ℝ) (K : E3 → E3 → ℂ) (x y : E3) : ℂ := ((φ x - φ y : ℝ) : ℂ) * K x y

/-- Its `x`-derivative off the diagonal. -/
def commK' (φ : E3 → ℝ) (K : E3 → E3 → ℂ) (K' : E3 → E3 → (E3 →L[ℝ] ℂ)) (x y : E3) :
    E3 →L[ℝ] ℂ :=
  ((φ x - φ y : ℝ) : ℂ) • K' x y + K x y • (Complex.ofRealCLM.comp (fderiv ℝ φ x))

namespace FrozenKernel

variable {K : E3 → E3 → ℂ} {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ}

/-- The real part as a Schur kernel. -/
theorem schurRe (h : FrozenKernel K K' A c) :
    SchurKernel (fun x y => (K x y).re) (fun z => A * decayProf c 2 z) where
  meas := Complex.measurable_re.comp h.meas
  int := ((integrable_decayProf_iff h.c_pos).2 (by norm_num)).const_mul A
  le x y := (Complex.abs_re_le_norm _).trans (h.le x y)

/-- The imaginary part as a Schur kernel. -/
theorem schurIm (h : FrozenKernel K K' A c) :
    SchurKernel (fun x y => (K x y).im) (fun z => A * decayProf c 2 z) where
  meas := Complex.measurable_im.comp h.meas
  int := ((integrable_decayProf_iff h.c_pos).2 (by norm_num)).const_mul A
  le x y := (Complex.abs_im_le_norm _).trans (h.le x y)

/-- The bounded operator `T = T_re + i T_im` of the frozen kernel. -/
def op (h : FrozenKernel K K' A c) : L2 →L[ℂ] L2 := h.schurRe.op + Complex.I • h.schurIm.op

/-- **The commutator kernel is in rung 4c's class**, with constant `2 G A`. -/
theorem commK_cexp (h : FrozenKernel K K' A c) {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G) :
    CExpKernel (commK φ K) (commK' φ K K') (2 * G * A) c where
  c_pos := h.c_pos
  A_nonneg := by have := hφ.G_nonneg; have := h.A_nonneg; positivity
  meas := by
    unfold commK
    refine (Complex.measurable_ofReal.comp ?_).mul h.meas
    exact (hφ.measurable.comp measurable_fst).sub (hφ.measurable.comp measurable_snd)
  meas' v := by
    simp only [commK', add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    refine ((Complex.measurable_ofReal.comp ?_).mul (h.meas' v)).add (h.meas.mul ?_)
    · exact (hφ.measurable.comp measurable_fst).sub (hφ.measurable.comp measurable_snd)
    · exact Complex.measurable_ofReal.comp ((measurable_fderiv_apply_const ℝ φ v).comp
        measurable_fst)
  deriv x y hxy := by
    have h1 : HasFDerivAt (fun x => ((φ x - φ y : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x := by
      have := ((hφ.diff x).hasFDerivAt.sub_const (φ y))
      exact Complex.ofRealCLM.hasFDerivAt.comp x this
    exact h1.mul (h.deriv x y hxy)
  le x y := by
    have hG := hφ.G_nonneg
    have hA := h.A_nonneg
    unfold commK
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |φ x - φ y| * ‖K x y‖ ≤ G * ‖x - y‖ * (A * decayProf c 2 (x - y)) :=
          mul_le_mul (hφ.lipschitz x y) (h.le x y) (norm_nonneg _) (by positivity)
      _ = G * A * decayProf c 1 (x - y) := by rw [decayProf_one_eq]; ring
      _ ≤ 2 * G * A * decayProf c 1 (x - y) := by
          have := mul_nonneg (mul_nonneg hG hA) (decayProf_nonneg c 1 (x - y)); linarith
  le' x y hxy := by
    have hG := hφ.G_nonneg
    have hA := h.A_nonneg
    have hd : x - y ≠ 0 := sub_ne_zero.2 hxy
    unfold commK'
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hc : ‖Complex.ofRealCLM.comp (fderiv ℝ φ x)‖ ≤ G :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [Complex.ofRealCLM_norm, one_mul]; exact hφ.grad x)
    calc |φ x - φ y| * ‖K' x y‖ + ‖K x y‖ * ‖Complex.ofRealCLM.comp (fderiv ℝ φ x)‖
        ≤ G * ‖x - y‖ * (A * decayProf c 3 (x - y)) + A * decayProf c 2 (x - y) * G :=
          add_le_add (mul_le_mul (hφ.lipschitz x y) (h.le' x y hxy) (norm_nonneg _)
            (by positivity))
            (mul_le_mul (h.le x y) hc (norm_nonneg _) (by
              have := decayProf_nonneg c 2 (x - y); positivity))
      _ = 2 * G * A * decayProf c 2 (x - y) := by
          rw [← norm_mul_decayProf_three hd]; ring

/-- **Commutator identity**: `T_{commK} u = φ (T u) - T (φ u)`. -/
theorem commK_op_eq (h : FrozenKernel K K' A c) {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G)
    (u : L2) :
    (h.commK_cexp hφ).op u = mulOp hφ.measurable hφ.bound (h.op u) -
      h.op (mulOp hφ.measurable hφ.bound u) := by
  have eRe : (fun x y => (commK φ K x y).re) = fun x y => (φ x - φ y) * (K x y).re := by
    funext x y; simp [commK]
  have eIm : (fun x y => (commK φ K x y).im) = fun x y => (φ x - φ y) * (K x y).im := by
    funext x y; simp [commK]
  have sRe : SchurKernel (fun x y => (φ x - φ y) * (K x y).re)
      (fun z => 2 * G * A * decayProf c 1 z) := eRe ▸ (h.commK_cexp hφ).re.schur
  have sIm : SchurKernel (fun x y => (φ x - φ y) * (K x y).im)
      (fun z => 2 * G * A * decayProf c 1 z) := eIm ▸ (h.commK_cexp hφ).im.schur
  have r1 : (h.commK_cexp hφ).re.op = sRe.op := schur_op_congr _ _ eRe rfl
  have r2 : (h.commK_cexp hφ).im.op = sIm.op := schur_op_congr _ _ eIm rfl
  have c1 := schur_op_commutator h.schurRe sRe hφ.measurable hφ.bound u
  have c2 := schur_op_commutator h.schurIm sIm hφ.measurable hφ.bound u
  have e : (h.commK_cexp hφ).op u = sRe.op u + Complex.I • sIm.op u := by
    simp only [CExpKernel.op, ExpKernel.op, add_apply,
      smul_apply]
    rw [← r1, ← r2]; rfl
  rw [e, c1, c2]
  simp only [op, add_apply, smul_apply, map_add,
    map_smul, smul_sub]
  abel

end FrozenKernel

end Commutator

/-! ## The bounds -/

section Bounds

open SchwartzMap LineDeriv
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)

local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-- The `H¹` constant `(2 C₀ B)² + 3 (2 C₁ B)² / 4`, `C₀ = 4π / c²`, `C₁ = 4π / c`. -/
def h1Const (c B : ℝ) : ℝ := (2 * (4 * π / c ^ 2) * B) ^ 2 + 3 * (2 * (4 * π / c) * B) ^ 2 / 4

/-- **The `H¹` norm itself** (review item S1 of #1678): for a kernel of rung 4c's class,
`∫ (1 + π² |ξ|²) |𝓕(T u)|² ≤ ((2 C₀ A)² + 3 (2 C₁ A)² / 4) ‖u‖²` with `C₀ = 4π / c²` and
`C₁ = 4π / c`. -/
theorem cexp_h1_bound {K : E3 → E3 → ℂ} {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ}
    (h : CExpKernel K K' A c) (u : L2) :
    WInt (halfWeight 1) (𝓕₂ (h.op u)) ∧ wSq (halfWeight 1) (𝓕₂ (h.op u)) ≤
      ((2 * (4 * π / c ^ 2) * A) ^ 2 + 3 * (2 * (4 * π / c) * A) ^ 2 / 4) * ‖u‖ ^ 2 := by
  have hc := h.c_pos
  have hA := h.A_nonneg
  have hC1 : 0 ≤ 2 * (4 * π / c) * A * ‖u‖ := by positivity
  have hW := wSq_le_of_weak zero_le_one (h.op u) (C := fun _ => 2 * (4 * π / c) * A * ‖u‖)
    (fun _ => hC1) fun j ψ => (h.weak_bound (ej j) u ψ).trans_eq (by
      rw [show ‖ej j‖ = 1 by simp [ej]]; ring)
  refine ⟨hW.1, hW.2.trans ?_⟩
  have h0 := h.norm_op_le u
  have h0' : ‖h.op u‖ ^ 2 ≤ (2 * (4 * π / c ^ 2) * A * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h0 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

/-- **Six by six kernels on `ℂ⁶`-valued fields** (review item S2 of #1678): if every entry
operator is bounded by `B`, then `(T u)_i = Σ_j T_ij u_j` has
`Σ_i ‖(T u)_i‖² ≤ (6 B)² Σ_j ‖u_j‖²`. -/
theorem sum_sq_matrix_le (T : Fin 6 → Fin 6 → (L2 →L[ℂ] L2)) {B : ℝ}
    (hT : ∀ i j u, ‖T i j u‖ ≤ B * ‖u‖) (u : Fin 6 → L2) :
    ∑ i, ‖∑ j, T i j (u j)‖ ^ 2 ≤ (6 * B) ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  have hrow : ∀ i, ‖∑ j, T i j (u j)‖ ^ 2 ≤ B ^ 2 * (6 * ∑ j, ‖u j‖ ^ 2) := by
    intro i
    have h1 : ‖∑ j, T i j (u j)‖ ≤ B * ∑ j, ‖u j‖ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hT i j (u j)).trans_eq
        (Finset.mul_sum _ _ _).symm)
    have h2 : (∑ j, ‖u j‖) ^ 2 ≤ 6 * ∑ j, ‖u j‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin 6 => ‖u j‖)
      simpa using this
    calc _ ≤ (B * ∑ j, ‖u j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = B ^ 2 * (∑ j, ‖u j‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  calc _ ≤ ∑ _i : Fin 6, B ^ 2 * (6 * ∑ j, ‖u j‖ ^ 2) := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp; ring

namespace FrozenKernel

variable {K : E3 → E3 → ℂ} {K' : E3 → E3 → (E3 →L[ℝ] ℂ)} {A c : ℝ}

/-- The commutator `[φ, T] u = φ (T u) - T (φ u)`. -/
def comm (h : FrozenKernel K K' A c) {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G) (u : L2) : L2 :=
  mulOp hφ.measurable hφ.bound (h.op u) - h.op (mulOp hφ.measurable hφ.bound u)

/-- **`L²` bound for the commutator**: `‖φ T u - T (φ u)‖ ≤ 2 (4π / c²) (2 G A) ‖u‖`. -/
theorem norm_commutator_le (h : FrozenKernel K K' A c) {φ : E3 → ℝ} {M G : ℝ}
    (hφ : CutOff φ M G) (u : L2) :
    ‖h.comm hφ u‖ ≤
      2 * (4 * π / c ^ 2) * (2 * G * A) * ‖u‖ := by
  rw [comm, ← h.commK_op_eq hφ]; exact (h.commK_cexp hφ).norm_op_le u

/-- **Weak `H¹` bound for the commutator**:
`|⟨∂ᵥ ψ, φ T u - T (φ u)⟩| ≤ 2 (4π / c) (2 G A) ‖v‖ ‖u‖ ‖ψ‖`. -/
theorem weak_commutator_le (h : FrozenKernel K K' A c) {φ : E3 → ℝ} {M G : ℝ}
    (hφ : CutOff φ M G) (v : E3) (u : L2) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{v} ψ).toLp 2,
        h.comm hφ u⟫‖ ≤
      2 * (4 * π / c) * (2 * G * A) * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖ := by
  rw [comm, ← h.commK_op_eq hφ]; exact (h.commK_cexp hφ).weak_bound v u ψ

/-- **`H¹` bound for the commutator**. -/
theorem h1_commutator_le (h : FrozenKernel K K' A c) {φ : E3 → ℝ} {M G : ℝ}
    (hφ : CutOff φ M G) (u : L2) :
    WInt (halfWeight 1)
        (𝓕₂ (h.comm hφ u)) ∧
      wSq (halfWeight 1)
        (𝓕₂ (h.comm hφ u)) ≤
      ((2 * (4 * π / c ^ 2) * (2 * G * A)) ^ 2 + 3 * (2 * (4 * π / c) * (2 * G * A)) ^ 2 / 4) *
        ‖u‖ ^ 2 := by
  rw [comm, ← h.commK_op_eq hφ]; exact cexp_h1_bound (h.commK_cexp hφ) u

end FrozenKernel

end Bounds

/-! ## Box coordinates -/

section Box

open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (scatGrad scatBox exists_scatBoxPartition)
open MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D (dsc)

/-- The linear part of the box chart: `(X, Y) ↦ (x_j² X, x_j Y)`. -/
def boxLin (b : ℝ × (Fin 2 → ℝ)) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![b.1 ^ 2 * Z 0, b.1 * Z 1, b.1 * Z 2]
      map_add' := fun Z W => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a Z => by ext i; fin_cases i <;> simp <;> ring }

/-- **The box chart** of box `b = (x_j, y_j)`: `Z = (X, Y) ↦ (x_j + x_j² X, y_j + x_j Y)`. -/
def boxMap (b : ℝ × (Fin 2 → ℝ)) (Z : E3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![b.1, b.2 0, b.2 1] + boxLin b Z

theorem boxMap_zero (b : ℝ × (Fin 2 → ℝ)) (Z : E3) : boxMap b Z 0 = b.1 + b.1 ^ 2 * Z 0 := by
  simp [boxMap, boxLin]

theorem boxMap_one (b : ℝ × (Fin 2 → ℝ)) (Z : E3) : boxMap b Z 1 = b.2 0 + b.1 * Z 1 := by
  simp [boxMap, boxLin]

theorem boxMap_two (b : ℝ × (Fin 2 → ℝ)) (Z : E3) : boxMap b Z 2 = b.2 1 + b.1 * Z 2 := by
  simp [boxMap, boxLin]

theorem hasFDerivAt_boxMap (b : ℝ × (Fin 2 → ℝ)) (Z : E3) :
    HasFDerivAt (boxMap b) (boxLin b) Z :=
  (boxLin b).hasFDerivAt.const_add _

theorem norm_sq_E3' (W : E3) : ‖W‖ ^ 2 = W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

/-- **Scattering distance against box distance** (4g's `dsc`): on the half band
`x ≥ x_j / 2`, `dsc(Ψ Z, Ψ Z') ≤ 4 |ΔX| + 2 |ΔY| ≤ 5 ‖Z - Z'‖`. -/
theorem dsc_boxMap_le {b : ℝ × (Fin 2 → ℝ)} (hb : 0 < b.1) {Z Z' : E3}
    (hZ : b.1 / 2 ≤ boxMap b Z 0) (hZ' : b.1 / 2 ≤ boxMap b Z' 0) :
    dsc (boxMap b Z) (boxMap b Z') ≤ 5 * ‖Z - Z'‖ := by
  set x := boxMap b Z 0
  set x' := boxMap b Z' 0
  have hx : 0 < x := by linarith
  have hx' : 0 < x' := by linarith
  have e0 : x' - x = b.1 ^ 2 * (Z' 0 - Z 0) := by
    simp only [x, x', boxMap_zero]; ring
  have h1 : |1 / x - 1 / x'| ≤ 4 * |Z 0 - Z' 0| := by
    rw [div_sub_div _ _ hx.ne' hx'.ne', one_mul, mul_one, e0, abs_div, abs_mul,
      abs_of_pos (mul_pos hx hx'), abs_of_pos (by positivity : 0 < b.1 ^ 2), abs_sub_comm,
      div_le_iff₀ (mul_pos hx hx')]
    have : b.1 ^ 2 / 4 ≤ x * x' := by nlinarith
    nlinarith [abs_nonneg (Z 0 - Z' 0)]
  have hm : b.1 / 2 ≤ max x x' := le_max_of_le_left hZ
  have h2 : (|boxMap b Z 1 - boxMap b Z' 1| + |boxMap b Z 2 - boxMap b Z' 2|) / max x x' ≤
      2 * (|Z 1 - Z' 1| + |Z 2 - Z' 2|) := by
    rw [boxMap_one, boxMap_one, boxMap_two, boxMap_two,
      show b.2 0 + b.1 * Z 1 - (b.2 0 + b.1 * Z' 1) = b.1 * (Z 1 - Z' 1) by ring,
      show b.2 1 + b.1 * Z 2 - (b.2 1 + b.1 * Z' 2) = b.1 * (Z 2 - Z' 2) by ring,
      abs_mul, abs_mul, abs_of_pos hb, div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (Z 1 - Z' 1), abs_nonneg (Z 2 - Z' 2)]
  have hW := norm_sq_E3' (Z - Z')
  simp only [PiLp.sub_apply] at hW
  have hN := norm_nonneg (Z - Z')
  have key : 4 * |Z 0 - Z' 0| + 2 * (|Z 1 - Z' 1| + |Z 2 - Z' 2|) ≤ 5 * ‖Z - Z'‖ := by
    set a := |Z 0 - Z' 0|; set c₁ := |Z 1 - Z' 1|; set c₂ := |Z 2 - Z' 2|
    have ha : a ^ 2 = (Z 0 - Z' 0) ^ 2 := sq_abs _
    have hc₁ : c₁ ^ 2 = (Z 1 - Z' 1) ^ 2 := sq_abs _
    have hc₂ : c₂ ^ 2 = (Z 2 - Z' 2) ^ 2 := sq_abs _
    have hS2 : (4 * a + 2 * (c₁ + c₂)) ^ 2 ≤ (5 * ‖Z - Z'‖) ^ 2 := by
      rw [mul_pow, hW, ← ha, ← hc₁, ← hc₂]
      nlinarith [sq_nonneg (9 * a - 8 * (c₁ + c₂)), sq_nonneg (c₁ - c₂)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hS2
  unfold dsc
  linarith

/-- The derivative of `φ ∘ Ψ` is the scattering gradient: `dφ(Ψ Z)(S v) = ⟨v, ∇ˢᶜφ⟩`. -/
theorem fderiv_boxLin_apply (b : ℝ × (Fin 2 → ℝ)) (f : E3 →L[ℝ] ℝ) (v : E3) :
    f (boxLin b v) = v 0 * (b.1 ^ 2 * f (EuclideanSpace.single 0 1)) +
      v 1 * (b.1 * f (EuclideanSpace.single 1 1)) +
      v 2 * (b.1 * f (EuclideanSpace.single 2 1)) := by
  have e : boxLin b v = (b.1 ^ 2 * v 0) • EuclideanSpace.single 0 1 +
      (b.1 * v 1) • EuclideanSpace.single 1 1 + (b.1 * v 2) • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [boxLin]
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **A cut-off in box coordinates**: a `C¹` function with `|φ| ≤ M` and scattering gradient
`≤ G` (4a's bound `C / R`) becomes, in the box chart, a cut-off with `‖d(φ ∘ Ψ)‖ ≤ G`. -/
theorem cutOff_boxMap {φ : E3 → ℝ} {M G : ℝ} (b : ℝ × (Fin 2 → ℝ)) (hd : Differentiable ℝ φ)
    (hM : ∀ z, |φ z| ≤ M) (hG : ∀ z, ‖scatGrad b φ z‖ ≤ G) : CutOff (φ ∘ boxMap b) M G where
  diff Z := (hd _).comp Z (hasFDerivAt_boxMap b Z).differentiableAt
  bound Z := hM _
  grad Z := by
    rw [((hd _).hasFDerivAt.comp Z (hasFDerivAt_boxMap b Z)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hG 0)) fun v => ?_
    rw [ContinuousLinearMap.comp_apply, fderiv_boxLin_apply, Real.norm_eq_abs]
    set g := scatGrad b φ (boxMap b Z)
    have hg : v 0 * (b.1 ^ 2 * fderiv ℝ φ (boxMap b Z) (EuclideanSpace.single 0 1)) +
        v 1 * (b.1 * fderiv ℝ φ (boxMap b Z) (EuclideanSpace.single 1 1)) +
        v 2 * (b.1 * fderiv ℝ φ (boxMap b Z) (EuclideanSpace.single 2 1)) = inner ℝ v g := by
      simp [g, scatGrad, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [hg]
    calc |inner ℝ v g| ≤ ‖v‖ * ‖g‖ := abs_real_inner_le_norm v g
      _ ≤ ‖v‖ * G := mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)
      _ = G * ‖v‖ := mul_comm _ _

end Box

/-! ## Rung 4b′ -/

section Headline

open SchwartzMap LineDeriv
open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (Idx phiOf baseOf boxFun abs_xf_le
  abs_yf_le contDiff_boxFun three_le_idx norm_scatGrad_boxFun_le exists_deriv_bump_le)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight)

local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

theorem abs_phiOf_le (L : ℝ) (j : Idx) (z : E3) : |phiOf L j z| ≤ 1 := by
  simp only [phiOf, boxFun, abs_mul]
  have h1 := abs_xf_le L ((j.1 : ℝ) + 3) (z 0)
  have h2 := abs_yf_le (ScatBoxPartition3D.wk L ((j.1 : ℝ) + 3)) j.2.1 (z 1)
  have h3 := abs_yf_le (ScatBoxPartition3D.wk L ((j.1 : ℝ) + 3)) j.2.2 (z 2)
  exact (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _)
    (by norm_num)).trans_eq (by norm_num)

/-- **4a's box functions are cut-offs in their box charts**: at scale `R > 0` (4a's `L = 4R/3`),
`φ_j ∘ Ψ_j` has `|φ_j ∘ Ψ_j| ≤ 1` and `‖d(φ_j ∘ Ψ_j)‖ ≤ C_g / R`, `C_g` absolute. -/
theorem exists_cutOff_phiOf : ∃ Cg : ℝ, 0 < Cg ∧ ∀ R : ℝ, 0 < R → ∀ j : Idx,
    CutOff (phiOf (4 * R / 3) j ∘ boxMap (baseOf (4 * R / 3) j)) 1 (Cg / R) := by
  obtain ⟨Cb, hCb, hC⟩ := exists_deriv_bump_le
  refine ⟨7 / 3 * Cb, by positivity, fun R hR j => ?_⟩
  have hL : 0 < 4 * R / 3 := by positivity
  refine cutOff_boxMap _ ((contDiff_boxFun hL (three_le_idx j) _ _).differentiable
    two_ne_zero) (abs_phiOf_le _ j) fun z => ?_
  refine (norm_scatGrad_boxFun_le hL (three_le_idx j) hC _ _ z).trans (le_of_eq ?_)
  field_simp; ring

/-- **Rung 4b′ (`ScatCommutatorBound3D`).** There is an absolute `C_g` such that, at every scale
`R > 0` and for every box `j` of 4a's family, the commutator of any operator `T` whose kernel in
box `j`'s chart is in the frozen class (`|K| ≤ A e^{-c d} d⁻²`, `|∇K| ≤ A e^{-c d} d⁻³`) with
multiplication by `φ_j` satisfies, with `G = C_g / R`:
* `‖[φ_j, T] u‖ ≤ 2 (4π / c²) (2 G A) ‖u‖`;
* `|⟨∂ᵥ ψ, [φ_j, T] u⟩| ≤ 2 (4π / c) (2 G A) ‖v‖ ‖u‖ ‖ψ‖` for Schwartz `ψ`;
* `∫ (1 + π² |ξ|²) |𝓕([φ_j, T] u)|² ≤ ((2 (4π/c²) 2GA)² + 3 (2 (4π/c) 2GA)² / 4) ‖u‖²`.
So `‖[φ_j, T]‖_{L² → H¹} ≤ C(c) A / R`. -/
theorem scat_commutator_bound : ∃ Cg : ℝ, 0 < Cg ∧ ∀ R : ℝ, 0 < R → ∀ j : Idx,
    ∃ hφ : CutOff (phiOf (4 * R / 3) j ∘ boxMap (baseOf (4 * R / 3) j)) 1 (Cg / R),
    ∀ (K : E3 → E3 → ℂ) (K' : E3 → E3 → (E3 →L[ℝ] ℂ)) (A c : ℝ) (h : FrozenKernel K K' A c)
      (u : L2),
      ‖h.comm hφ u‖ ≤
        2 * (4 * π / c ^ 2) * (2 * (Cg / R) * A) * ‖u‖ ∧
      (∀ (v : E3) (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{v} ψ).toLp 2,
          h.comm hφ u⟫‖ ≤
        2 * (4 * π / c) * (2 * (Cg / R) * A) * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖) ∧
      wSq (halfWeight 1) (𝓕₂ (h.comm hφ u)) ≤ h1Const c (2 * (Cg / R) * A) * ‖u‖ ^ 2 := by
  obtain ⟨Cg, hCg, hcut⟩ := exists_cutOff_phiOf
  refine ⟨Cg, hCg, fun R hR j => ⟨hcut R hR j, fun K K' A c h u => ⟨?_, ?_, ?_⟩⟩⟩
  · exact h.norm_commutator_le _ u
  · exact fun v ψ => h.weak_commutator_le _ v u ψ
  · exact (h.h1_commutator_le _ u).2.trans_eq (by rw [h1Const])

end Headline

end MathlibExt.Analysis.Scattering.ScatCommutatorBound3D
