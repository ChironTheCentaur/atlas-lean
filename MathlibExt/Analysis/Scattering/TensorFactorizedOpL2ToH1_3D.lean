/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
public import MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D

/-!
# Matrix-valued kernel and factorized operators on `L²(ℝ³; ℂⁿ)` (BR-10h)

BR-10e (`TensorHalfSobolevAbsorption3D`, #1568) proves the half-Sobolev absorption bound on
`L²(ℝ³; F)` for a symmetric `R` with `‖R u‖ ≤ C₀ ‖u‖` and weak coordinate derivatives
`‖⟨∂ⱼψ, R u⟩‖ ≤ C₁ ‖u‖ ‖ψ‖` against `F`-valued Schwartz `u, ψ`; for symmetric 2-tensors it takes
`F = ℂ⁶` (`symVec`). This file produces those three hypotheses, on `L²(ℝ³; ℂⁿ)` for any `n`, for
the two scalar operator families of the BR-11b track lifted to matrices:

* `comp`, `embed`, `inner_eq_sum`, `norm_sq_eq_sum`, `sc`, `comp_toLp`, `sc_lineDeriv`: the
  components of `L²(ℝ³; ℂⁿ)` and of `ℂⁿ`-valued Schwartz functions;
* `matOp M`, `(M u)ᵢ = Σⱼ Mᵢⱼ uⱼ`, for scalar operators `Mᵢⱼ` on `L²(ℝ³; ℂ)`, with `norm_matOp_le`
  (`‖M u‖ ≤ ‖A‖_F ‖u‖`), `weak_matOp` (the weak bound with `‖B‖_F`), `inner_matOp` (adjoint
  `M'` when `⟨Mᵢⱼ a, b⟩ = ⟨a, M'ⱼᵢ b⟩`), and the symmetrization `symEntry` with
  `inner_matOp_symEntry_self` (its form is the real part of the form of `M`);
* `kerMat`, `kerMatT`, `kerSym`: the matrix kernel `C(x, y) |x - y|⁻²` whose entries are #1550's
  `OffDiagAmplitude`s (`C¹` off the diagonal only), its adjoint `C(y, x)ᵀ`, and the symmetric part;
  headline `kerSym_halfSobolev_hyps`, constants `n · 4πD²C₀` and `n · 4πD(C₁ + 2C₀)`, plus
  `norm_kerMat_le`, `weak_kerMat` for the kernel itself;
* `factMat`, `factAdjMat`, `factSymMat`: `T h(x) = Σ_k C_k(x) (K_{φ_k} h)(x)` with matrix
  coefficients `C_k(x)` whose entries are as in #1542 (anisotropic family, real symbols), its
  adjoint `T* h = Σ_k K_{φ_k}* (C_kᵀ h)` (`inner_factMat`), and the symmetric part; headline
  `factSymMat_halfSobolev_hyps`, constants `n Σ_k B_k ‖W_k‖₁` and `n · weakConst` (#1562), plus the
  norm and weak bounds of `T` and `T*` separately.

The entry bounds are uniform, so the Frobenius constants are `n α` (`frob_const`); for the
six components of `Sym²(ℝ³)` the constants are six times those of one entry.

## Scope

* #1568 is on another branch and is **not** imported: the hypotheses are stated in exactly its
  form, so composing is one application once both land.
* No tensor remainder of the BR-10 track is shown to be such a kernel or factorized operator.
* The kernel headline assumes both `C(x, y)` and the transposed `C(y, x)ᵀ` have #1550 entries
  (`hT`); the latter is regularity of `C` in `y`.
* BR-10e's headline also needs `0 ≤ C₁`: `kerWeak_nonneg` and #1562's `weakConst_nonneg` supply it.
  The coefficient bounds are uniform over the entries; constants are not sharp.
* Mathematics classical (componentwise Cauchy–Schwarz); first formalization here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (ej)
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace ComplexConjugate

/-! ## Components of `L²(ℝ³; ℂⁿ)` -/

section Components

variable {n : ℕ}

local notation "Cn" => EuclideanSpace ℂ (Fin n)
local notation "LV" => Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2
local notation "L2" => Lp (α := E3) ℂ 2

/-- The `i`-th component `u ↦ uᵢ`, from `L²(ℝ³; ℂⁿ)` to `L²(ℝ³; ℂ)`. -/
def comp (i : Fin n) : LV →L[ℂ] L2 :=
  (EuclideanSpace.proj i : Cn →L[ℂ] ℂ).compLpL 2 volume

/-- The embedding `a ↦ a eᵢ`, from `L²(ℝ³; ℂ)` to `L²(ℝ³; ℂⁿ)`. -/
def embed (i : Fin n) : L2 →L[ℂ] LV :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))).compLpL 2 volume

theorem comp_ae (i : Fin n) (u : LV) : comp i u =ᵐ[volume] fun x => u x i := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume)
    (EuclideanSpace.proj i : Cn →L[ℂ] ℂ) u] with x hx
  rw [comp, hx]
  rfl

theorem embed_ae (i : Fin n) (a : L2) :
    embed i a =ᵐ[volume] fun x => EuclideanSpace.single i (a x) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume)
    ((1 : ℂ →L[ℂ] ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))) a] with x hx
  rw [embed, hx]
  ext k
  simp [PiLp.single_apply]

theorem comp_embed (i j : Fin n) (a : L2) : comp i (embed j a) = if i = j then a else 0 := by
  apply Lp.ext
  filter_upwards [comp_ae i (embed j a), embed_ae j a, Lp.coeFn_zero ℂ 2 (volume : Measure E3)]
    with x h1 h2 h3
  rw [h1, h2]
  split_ifs with h
  · subst h; simp
  · rw [h3]; simp [h]

/-- `⟨u, w⟩ = Σᵢ ⟨uᵢ, wᵢ⟩`. -/
theorem inner_eq_sum (u w : LV) : ⟪u, w⟫ = ∑ i, ⟪comp i u, comp i w⟫ := by
  rw [L2.inner_def]
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ fun i _ => L2.integrable_inner (comp i u) (comp i w)]
  refine integral_congr_ae ?_
  have hu : ∀ᵐ x ∂(volume : Measure E3), ∀ i, comp i u x = u x i :=
    ae_all_iff.mpr fun i => comp_ae i u
  have hw : ∀ᵐ x ∂(volume : Measure E3), ∀ i, comp i w x = w x i :=
    ae_all_iff.mpr fun i => comp_ae i w
  filter_upwards [hu, hw] with x h1 h2
  simp only [h1, h2, PiLp.inner_apply]

theorem norm_sq_eq_sum (u : LV) : ‖u‖ ^ 2 = ∑ i, ‖comp i u‖ ^ 2 := by
  have h := congrArg Complex.re (inner_eq_sum u u)
  rw [Complex.re_sum] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h

/-- The `i`-th component of a `ℂⁿ`-valued Schwartz function. -/
def sc (i : Fin n) (ψ : 𝓢(E3, Cn)) : 𝓢(E3, ℂ) :=
  SchwartzMap.postcompCLM (EuclideanSpace.proj i : Cn →L[ℂ] ℂ) ψ

theorem sc_apply (i : Fin n) (ψ : 𝓢(E3, Cn)) (x : E3) : sc i ψ x = ψ x i := rfl

theorem comp_toLp (i : Fin n) (ψ : 𝓢(E3, Cn)) : comp i (ψ.toLp 2) = (sc i ψ).toLp 2 := by
  apply Lp.ext
  filter_upwards [comp_ae i (ψ.toLp 2), ψ.coeFn_toLp 2 volume, (sc i ψ).coeFn_toLp 2 volume]
    with x h1 h2 h3
  rw [h1, h2, h3, sc_apply]

theorem sc_lineDeriv (i : Fin n) (v : E3) (ψ : 𝓢(E3, Cn)) : sc i (∂_{v} ψ) = ∂_{v} (sc i ψ) := by
  ext x
  rw [sc_apply, lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv]
  have h := ((EuclideanSpace.proj i : Cn →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp x
    (ψ.hasFDerivAt x)
  rw [show (⇑(sc i ψ)) = ((EuclideanSpace.proj i : Cn →L[ℂ] ℂ).restrictScalars ℝ) ∘ ψ
    from rfl, h.fderiv]
  rfl

end Components

/-! ## Matrices of scalar operators -/

section Matrix

variable {n : ℕ}

local notation "LV" => Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2
local notation "L2" => Lp (α := E3) ℂ 2

/-- The Frobenius norm `(Σᵢⱼ Aᵢⱼ²)^{1/2}` of a real matrix. -/
def frob (A : Fin n → Fin n → ℝ) : ℝ := √(∑ i, ∑ j, A i j ^ 2)

theorem frob_nonneg (A : Fin n → Fin n → ℝ) : 0 ≤ frob A := Real.sqrt_nonneg _

/-- Row by row Cauchy–Schwarz: `Σᵢ (Σⱼ Aᵢⱼ aⱼ)² ≤ (Σᵢⱼ Aᵢⱼ²) Σⱼ aⱼ²`. -/
theorem sum_sq_mulVec_le (A : Fin n → Fin n → ℝ) (a : Fin n → ℝ) :
    ∑ i, (∑ j, A i j * a j) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ∑ j, a j ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The operator on `L²(ℝ³; ℂⁿ)` with entries `Mᵢⱼ`: `(M u)ᵢ = Σⱼ Mᵢⱼ uⱼ`. -/
def matOp (M : Fin n → Fin n → (L2 →ₗ[ℂ] L2)) : LV →ₗ[ℂ] LV :=
  ∑ i, ∑ j, (embed i).toLinearMap ∘ₗ M i j ∘ₗ (comp j).toLinearMap

theorem comp_matOp (M : Fin n → Fin n → (L2 →ₗ[ℂ] L2)) (k : Fin n) (u : LV) :
    comp k (matOp M u) = ∑ j, M k j (comp j u) := by
  simp only [matOp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    ContinuousLinearMap.coe_coe, comp_embed]
  simp

theorem norm_comp_le (k : Fin n) (u : LV) : ‖comp k u‖ ≤ ‖u‖ := by
  have h := norm_sq_eq_sum u
  have h2 : ‖comp k u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [h]; exact Finset.single_le_sum (f := fun i => ‖comp i u‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ k)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem sqrt_sum_norm_comp_sq (u : LV) : √(∑ j, ‖comp j u‖ ^ 2) = ‖u‖ := by
  rw [← norm_sq_eq_sum, Real.sqrt_sq (norm_nonneg _)]

/-- `‖M u‖ ≤ ‖A‖_F ‖u‖` when every entry satisfies `‖Mᵢⱼ a‖ ≤ Aᵢⱼ ‖a‖`. -/
theorem norm_matOp_le (M : Fin n → Fin n → (L2 →ₗ[ℂ] L2)) {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j a, ‖M i j a‖ ≤ A i j * ‖a‖) (u : LV) : ‖matOp M u‖ ≤ frob A * ‖u‖ := by
  have hrow : ∀ i, ‖comp i (matOp M u)‖ ≤ ∑ j, A i j * ‖comp j u‖ := fun i => by
    rw [comp_matOp]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hA i j _)
  have hsq : ‖matOp M u‖ ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ‖u‖ ^ 2 := by
    rw [norm_sq_eq_sum (matOp M u), norm_sq_eq_sum u]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_sq_mulVec_le A _)
    exact pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
  rw [frob, ← Real.sqrt_sq (norm_nonneg (matOp M u)), ← Real.sqrt_sq (norm_nonneg u),
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- `⟨M u, w⟩ = ⟨u, M' w⟩` when `⟨Mᵢⱼ a, b⟩ = ⟨a, M'ⱼᵢ b⟩` for every entry. -/
theorem inner_matOp (M M' : Fin n → Fin n → (L2 →ₗ[ℂ] L2))
    (hM : ∀ i j a b, ⟪M i j a, b⟫ = ⟪a, M' j i b⟫) (u w : LV) :
    ⟪matOp M u, w⟫ = ⟪u, matOp M' w⟫ := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [comp_matOp, sum_inner, inner_sum, hM]
  exact Finset.sum_comm

/-- The symmetrized entries `(Mᵢⱼ + M'ᵢⱼ) / 2`. -/
def symEntry (M M' : Fin n → Fin n → (L2 →ₗ[ℂ] L2)) (i j : Fin n) : L2 →ₗ[ℂ] L2 :=
  (1 / 2 : ℂ) • (M i j + M' i j)

theorem inner_symEntry (M M' : Fin n → Fin n → (L2 →ₗ[ℂ] L2))
    (hM : ∀ i j a b, ⟪M i j a, b⟫ = ⟪a, M' j i b⟫) (i j : Fin n) (a b : L2) :
    ⟪symEntry M M' i j a, b⟫ = ⟪a, symEntry M M' j i b⟫ := by
  have hM' : ⟪M' i j a, b⟫ = ⟪a, M j i b⟫ := by
    rw [← inner_conj_symm, ← hM, inner_conj_symm]
  simp only [symEntry, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, hM i j, hM']
  simp only [map_div₀, map_one, map_ofNat]
  ring

theorem norm_symEntry_le (M M' : Fin n → Fin n → (L2 →ₗ[ℂ] L2)) {A A' : Fin n → Fin n → ℝ}
    (hA : ∀ i j a, ‖M i j a‖ ≤ A i j * ‖a‖) (hA' : ∀ i j a, ‖M' i j a‖ ≤ A' i j * ‖a‖)
    (i j : Fin n) (a : L2) :
    ‖symEntry M M' i j a‖ ≤ (A i j + A' i j) / 2 * ‖a‖ := by
  simp only [symEntry, LinearMap.smul_apply, LinearMap.add_apply, norm_smul]
  have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e]
  have := norm_add_le (M i j a) (M' i j a)
  nlinarith [hA i j a, hA' i j a]

/-- The weak coordinate-derivative bound of `M`, from those of its entries, in the form taken by
the vector-valued half-Sobolev absorption (BR-10e): constant `‖B‖_F`. -/
theorem weak_matOp (M : Fin n → Fin n → (L2 →ₗ[ℂ] L2)) {B : Fin n → Fin n → ℝ}
    (hW : ∀ i j (k : Fin 3) (u ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej k} ψ).toLp 2, M i j (u.toLp 2)⟫‖ ≤ B i j * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin n))) :
    ‖⟪(∂_{ej k} ψ).toLp 2, matOp M (u.toLp 2)⟫‖ ≤ frob B * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  set a : Fin n → ℝ := fun j => ‖comp j (u.toLp 2)‖
  set b : Fin n → ℝ := fun i => ‖comp i (ψ.toLp 2)‖
  have hrow : ∀ i, ‖⟪comp i ((∂_{ej k} ψ).toLp 2), comp i (matOp M (u.toLp 2))⟫‖ ≤
      b i * ∑ j, B i j * a j := fun i => by
    rw [comp_matOp, inner_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [comp_toLp, comp_toLp, sc_lineDeriv]
    refine (hW i j k (sc j u) (sc i ψ)).trans_eq ?_
    simp only [a, b, comp_toLp]
    ring
  rw [inner_eq_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hrow i).trans ?_)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have hb : √(∑ i, b i ^ 2) = ‖ψ.toLp 2‖ := sqrt_sum_norm_comp_sq _
  have ha : √(∑ j, a j ^ 2) = ‖u.toLp 2‖ := sqrt_sum_norm_comp_sq _
  rw [hb]
  have h2 : √(∑ i, (∑ j, B i j * a j) ^ 2) ≤ frob B * ‖u.toLp 2‖ := by
    rw [frob, ← ha, ← Real.sqrt_mul
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt (sum_sq_mulVec_le B a)
  nlinarith [norm_nonneg (ψ.toLp 2)]

theorem frob_const (α : ℝ) : frob (fun _ _ : Fin n => α) = n * |α| := by
  rw [frob]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (n : ℝ) * (n * α ^ 2) = (n * |α|) ^ 2 by rw [mul_pow, sq_abs]; ring,
    Real.sqrt_sq (by positivity)]

theorem weak_symEntry (M M' : Fin n → Fin n → (L2 →ₗ[ℂ] L2)) {B B' : Fin n → Fin n → ℝ}
    (hW : ∀ i j (k : Fin 3) (u ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej k} ψ).toLp 2, M i j (u.toLp 2)⟫‖ ≤ B i j * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (hW' : ∀ i j (k : Fin 3) (u ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej k} ψ).toLp 2, M' i j (u.toLp 2)⟫‖ ≤ B' i j * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (i j : Fin n) (k : Fin 3) (u ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej k} ψ).toLp 2, symEntry M M' i j (u.toLp 2)⟫‖ ≤
      (B i j + B' i j) / 2 * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  simp only [symEntry, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
    inner_add_right, norm_mul]
  have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e]
  have := norm_add_le (⟪(∂_{ej k} ψ).toLp 2, M i j (u.toLp 2)⟫)
    (⟪(∂_{ej k} ψ).toLp 2, M' i j (u.toLp 2)⟫)
  nlinarith [hW i j k u ψ, hW' i j k u ψ]

/-- The form of the symmetrized matrix is the real part of the form of `M`. -/
theorem inner_matOp_symEntry_self (M M' : Fin n → Fin n → (L2 →ₗ[ℂ] L2))
    (hM : ∀ i j a b, ⟪M i j a, b⟫ = ⟪a, M' j i b⟫) (u : LV) :
    ⟪matOp (symEntry M M') u, u⟫ = ((⟪matOp M u, u⟫).re : ℂ) := by
  have hadd : ⟪matOp (symEntry M M') u, u⟫ = (⟪matOp M u, u⟫ + ⟪matOp M' u, u⟫) / 2 := by
    rw [inner_eq_sum, inner_eq_sum, inner_eq_sum (matOp M' u), ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [comp_matOp, symEntry, LinearMap.smul_apply, LinearMap.add_apply, sum_inner,
      inner_smul_left, inner_add_left, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_div₀, map_one, map_ofNat]
    ring
  have hc : ⟪matOp M' u, u⟫ = conj ⟪matOp M u, u⟫ := by
    rw [← inner_conj_symm, ← inner_matOp M M' hM]
  rw [hadd, hc, Complex.add_conj]
  push_cast; ring

end Matrix

/-! ## Matrix kernels `C(x, y) |x - y|⁻²`, `C` only `C¹` off the diagonal (from #1550) -/

section Kernel

open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D

variable {n : ℕ} {c : Fin n → Fin n → E3 → E3 → ℝ} {c' cT' : Fin n → Fin n → E3 → E3 → (E3 →L[ℝ] ℝ)}
  {C₀ C₁ D : ℝ} (h : ∀ i j, OffDiagAmplitude (c i j) (c' i j) C₀ C₁ D)
  (hT : ∀ i j, OffDiagAmplitude (fun x y => c j i y x) (cT' i j) C₀ C₁ D)

local notation "LV" => Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2

/-- The matrix kernel operator `(R u)ᵢ(x) = Σⱼ ∫ cᵢⱼ(x, y) |x - y|⁻² uⱼ(y) dy`. -/
def kerMat : LV →ₗ[ℂ] LV := matOp fun i j => ((h i j).op : _ →ₗ[ℂ] _)

/-- Its adjoint: the kernel `cⱼᵢ(y, x)`. -/
def kerMatT : LV →ₗ[ℂ] LV := matOp fun i j => ((hT i j).op : _ →ₗ[ℂ] _)

/-- The symmetric part `(R + R*) / 2`. -/
def kerSym : LV →ₗ[ℂ] LV :=
  matOp (symEntry (fun i j => ((h i j).op : _ →ₗ[ℂ] _)) fun i j => ((hT i j).op : _ →ₗ[ℂ] _))

theorem inner_kerEntry (i j : Fin n) (a b : Lp (α := E3) ℂ 2) :
    ⟪((h i j).op : _ →ₗ[ℂ] _) a, b⟫ = ⟪a, ((hT j i).op : _ →ₗ[ℂ] _) b⟫ :=
  (h i j).inner_op_transpose (hT j i) a b

theorem inner_kerMat (u w : LV) : ⟪kerMat h u, w⟫ = ⟪u, kerMatT hT w⟫ :=
  inner_matOp _ _ (inner_kerEntry h hT) u w

theorem inner_kerSym (u w : LV) : ⟪kerSym h hT u, w⟫ = ⟪u, kerSym h hT w⟫ :=
  inner_matOp _ _ (inner_symEntry _ _ (inner_kerEntry h hT)) u w

theorem inner_kerSym_self (u : LV) : ⟪kerSym h hT u, u⟫ = ((⟪kerMat h u, u⟫).re : ℂ) :=
  inner_matOp_symEntry_self _ _ (inner_kerEntry h hT) u

theorem norm_kerSym_le (hn : 0 < n) (u : LV) :
    ‖kerSym h hT u‖ ≤ n * (4 * π * D ^ 2 * C₀) * ‖u‖ := by
  have hC : 0 ≤ 4 * π * D ^ 2 * C₀ := by
    have := (h ⟨0, hn⟩ ⟨0, hn⟩).C₀_nonneg; positivity
  have hA := norm_symEntry_le (fun i j => ((h i j).op : _ →ₗ[ℂ] _))
    (fun i j => ((hT i j).op : _ →ₗ[ℂ] _)) (A := fun _ _ => 4 * π * D ^ 2 * C₀)
    (A' := fun _ _ => 4 * π * D ^ 2 * C₀) (fun i j a => (h i j).norm_op_le a)
    (fun i j a => (hT i j).norm_op_le a)
  refine (norm_matOp_le _ hA u).trans_eq ?_
  rw [frob_const, add_self_div_two, abs_of_nonneg hC]

theorem weak_op_ej {a : E3 → E3 → ℝ} {a' : E3 → E3 → (E3 →L[ℝ] ℝ)}
    (ha : OffDiagAmplitude a a' C₀ C₁ D) (k : Fin 3) (u ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej k} ψ).toLp 2, (ha.op : _ →ₗ[ℂ] _) (u.toLp 2)⟫‖ ≤
      4 * π * D * (C₁ + 2 * C₀) * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  have he : ‖ej k‖ = 1 := by simp
  have := ha.weak_bound (ej k) (u.toLp 2) ψ
  rw [he, mul_one] at this
  exact this

/-- The weak coordinate-derivative bound of the symmetric part. -/
theorem weak_kerSym (hn : 0 < n) (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin n))) :
    ‖⟪(∂_{ej k} ψ).toLp 2, kerSym h hT (u.toLp 2)⟫‖ ≤
      n * (4 * π * D * (C₁ + 2 * C₀)) * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  have h0 := h ⟨0, hn⟩ ⟨0, hn⟩
  have hw : 0 ≤ 4 * π * D * (C₁ + 2 * C₀) := by
    have := h0.D_pos.le; have := h0.C₀_nonneg; have := h0.C₁_nonneg; positivity
  have hB := weak_symEntry (fun i j => ((h i j).op : _ →ₗ[ℂ] _))
    (fun i j => ((hT i j).op : _ →ₗ[ℂ] _)) (B := fun _ _ => 4 * π * D * (C₁ + 2 * C₀))
    (B' := fun _ _ => 4 * π * D * (C₁ + 2 * C₀))
    (fun i j k u ψ => weak_op_ej (h i j) k u ψ) (fun i j k u ψ => weak_op_ej (hT i j) k u ψ)
  have := weak_matOp _ hB k u ψ
  rw [frob_const, add_self_div_two, abs_of_nonneg hw] at this
  exact this

theorem norm_kerMat_le (hn : 0 < n) (u : LV) :
    ‖kerMat h u‖ ≤ n * (4 * π * D ^ 2 * C₀) * ‖u‖ := by
  have hC : 0 ≤ 4 * π * D ^ 2 * C₀ := by
    have := (h ⟨0, hn⟩ ⟨0, hn⟩).C₀_nonneg; positivity
  have := norm_matOp_le _ (A := fun _ _ => 4 * π * D ^ 2 * C₀) (fun i j a => (h i j).norm_op_le a) u
  rwa [frob_const, abs_of_nonneg hC] at this

/-- The weak coordinate-derivative (`L² → H¹`) bound of the matrix kernel operator itself. -/
theorem weak_kerMat (hn : 0 < n) (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin n))) :
    ‖⟪(∂_{ej k} ψ).toLp 2, kerMat h (u.toLp 2)⟫‖ ≤
      n * (4 * π * D * (C₁ + 2 * C₀)) * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  have h0 := h ⟨0, hn⟩ ⟨0, hn⟩
  have hw : 0 ≤ 4 * π * D * (C₁ + 2 * C₀) := by
    have := h0.D_pos.le; have := h0.C₀_nonneg; have := h0.C₁_nonneg; positivity
  have := weak_matOp _ (B := fun _ _ => 4 * π * D * (C₁ + 2 * C₀))
    (fun i j k u ψ => weak_op_ej (h i j) k u ψ) k u ψ
  rwa [frob_const, abs_of_nonneg hw] at this

include h in
/-- The weak constant of the kernel headline is nonnegative (BR-10e asks for `0 ≤ C₁`). -/
theorem kerWeak_nonneg (hn : 0 < n) : 0 ≤ n * (4 * π * D * (C₁ + 2 * C₀)) := by
  have h0 := h ⟨0, hn⟩ ⟨0, hn⟩
  have := h0.D_pos.le; have := h0.C₀_nonneg; have := h0.C₁_nonneg
  positivity

/-- **Kernel headline, in the form BR-10e takes.** The symmetric part of a matrix kernel
`C(x, y) |x - y|⁻²` whose entries (and those of the transpose `C(y, x)ᵀ`) are #1550 amplitudes is
symmetric on `L²(ℝ³; ℂⁿ)`, bounded by `n · 4πD²C₀`, and has weak coordinate derivatives bounded by
`n · 4πD(C₁ + 2C₀)`. -/
theorem kerSym_halfSobolev_hyps (hn : 0 < n) :
    (∀ u w : LV, ⟪kerSym h hT u, w⟫ = ⟪u, kerSym h hT w⟫) ∧
      (∀ u : LV, ‖kerSym h hT u‖ ≤ n * (4 * π * D ^ 2 * C₀) * ‖u‖) ∧
      ∀ (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin n))),
        ‖⟪(∂_{ej k} ψ).toLp 2, kerSym h hT (u.toLp 2)⟫‖ ≤
          n * (4 * π * D * (C₁ + 2 * C₀)) * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ :=
  ⟨inner_kerSym h hT, norm_kerSym_le h hT hn, weak_kerSym h hT hn⟩

end Kernel

/-! ## Matrix factorized line operators `T h = Σ_k C_k(x) K_{φ_k} h` (from #1542 / #1562) -/

section Factorized

open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

variable {n : ℕ} {ι : Type*} (S : Finset ι) {lam κm K : ℝ} {κ χ : ℝ → ℝ}
  (h : AnisoAdm lam κm K κ χ) {c : ι → Fin n → Fin n → E3 → ℝ} {φ : ι → ℝ → ℝ → ℝ} {B : ι → ℝ}
  (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2) (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1)
  (hc : ∀ k i j, (c k i j).HasTemperateGrowth) (hB : ∀ k i j x, |c k i j x| ≤ B k)
  (A : Matrix (Fin 2) (Fin 2) ℝ)

local notation "LV" => Lp (α := E3) (EuclideanSpace ℂ (Fin n)) 2

/-- The entries `Tᵢⱼ = Σ_k (C_k)ᵢⱼ K_{φ_k}` of `T`. -/
def factEntry (i j : Fin n) : Lp (α := E3) ℂ 2 →ₗ[ℂ] Lp (α := E3) ℂ 2 :=
  factL2 S h hφc hφ1 (fun k => hc k i j) (fun k => hB k i j) A

/-- The entries `(T*)ᵢⱼ = Σ_k K_{φ_k} ((C_k)ⱼᵢ ·)` of the adjoint. -/
def factAdjEntry (i j : Fin n) : Lp (α := E3) ℂ 2 →ₗ[ℂ] Lp (α := E3) ℂ 2 :=
  factAdjL2 S h hφc hφ1 (fun k => hc k j i) (fun k => hB k j i) A

/-- The matrix factorized operator `T h(x) = Σ_k C_k(x) (K_{φ_k} h)(x)` on `L²(ℝ³; ℂⁿ)`. -/
def factMat : LV →ₗ[ℂ] LV := matOp (factEntry S h hφc hφ1 hc hB A)

/-- Its adjoint `T* h = Σ_k K_{φ_k}* (C_kᵀ h)` (`K_{φ_k}` is self-adjoint for real symbols). -/
def factAdjMat : LV →ₗ[ℂ] LV := matOp (factAdjEntry S h hφc hφ1 hc hB A)

/-- The symmetric part `(T + T*) / 2`. -/
def factSymMat : LV →ₗ[ℂ] LV :=
  matOp (symEntry (factEntry S h hφc hφ1 hc hB A) (factAdjEntry S h hφc hφ1 hc hB A))

theorem inner_factEntry (i j : Fin n) (a b : Lp (α := E3) ℂ 2) :
    ⟪factEntry S h hφc hφ1 hc hB A i j a, b⟫ = ⟪a, factAdjEntry S h hφc hφ1 hc hB A j i b⟫ := by
  unfold factEntry factAdjEntry factL2 factAdjL2
  exact inner_TL2 S _ _ _ _ _ a b

theorem inner_factMat (u w : LV) :
    ⟪factMat S h hφc hφ1 hc hB A u, w⟫ = ⟪u, factAdjMat S h hφc hφ1 hc hB A w⟫ :=
  inner_matOp _ _ (inner_factEntry S h hφc hφ1 hc hB A) u w

theorem inner_factSymMat (u w : LV) :
    ⟪factSymMat S h hφc hφ1 hc hB A u, w⟫ = ⟪u, factSymMat S h hφc hφ1 hc hB A w⟫ :=
  inner_matOp _ _ (inner_symEntry _ _ (inner_factEntry S h hφc hφ1 hc hB A)) u w

theorem inner_factSymMat_self (u : LV) :
    ⟪factSymMat S h hφc hφ1 hc hB A u, u⟫ = ((⟪factMat S h hφc hφ1 hc hB A u, u⟫).re : ℂ) :=
  inner_matOp_symEntry_self _ _ (inner_factEntry S h hφc hφ1 hc hB A) u

theorem norm_factEntry_le (i j : Fin n) (a : Lp (α := E3) ℂ 2) :
    ‖factEntry S h hφc hφ1 hc hB A i j a‖ ≤
      (∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k))) * ‖a‖ := by
  unfold factEntry factL2
  exact norm_TL2_le S _ _ _ _ _ a

theorem norm_factAdjEntry_le (i j : Fin n) (a : Lp (α := E3) ℂ 2) :
    ‖factAdjEntry S h hφc hφ1 hc hB A i j a‖ ≤
      (∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k))) * ‖a‖ := by
  unfold factAdjEntry factAdjL2
  exact norm_TadjL2_le S _ _ _ _ _ a

include hB in
theorem B_nonneg (hn : 0 < n) (k : ι) : 0 ≤ B k :=
  (abs_nonneg _).trans (hB k ⟨0, hn⟩ ⟨0, hn⟩ 0)

theorem norm_factSymMat_le (hn : 0 < n) (u : LV) :
    ‖factSymMat S h hφc hφ1 hc hB A u‖ ≤
      n * (∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k))) * ‖u‖ := by
  have hN : 0 ≤ ∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (B_nonneg hB hn k)
      (integral_nonneg fun _ => norm_nonneg _)
  have hA := norm_symEntry_le (factEntry S h hφc hφ1 hc hB A) (factAdjEntry S h hφc hφ1 hc hB A)
    (A := fun _ _ => ∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k)))
    (A' := fun _ _ => ∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k)))
    (norm_factEntry_le S h hφc hφ1 hc hB A) (norm_factAdjEntry_le S h hφc hφ1 hc hB A)
  refine (norm_matOp_le _ hA u).trans_eq ?_
  rw [frob_const, add_self_div_two, abs_of_nonneg hN]

theorem norm_factMat_le (hn : 0 < n) (u : LV) :
    ‖factMat S h hφc hφ1 hc hB A u‖ ≤
      n * (∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k))) * ‖u‖ := by
  have hN : 0 ≤ ∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (B_nonneg hB hn k)
      (integral_nonneg fun _ => norm_nonneg _)
  have := norm_matOp_le _ (norm_factEntry_le S h hφc hφ1 hc hB A) u
  rwa [frob_const, abs_of_nonneg hN] at this

theorem norm_factAdjMat_le (hn : 0 < n) (u : LV) :
    ‖factAdjMat S h hφc hφ1 hc hB A u‖ ≤
      n * (∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k))) * ‖u‖ := by
  have hN : 0 ≤ ∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (B_nonneg hB hn k)
      (integral_nonneg fun _ => norm_nonneg _)
  have := norm_matOp_le _ (norm_factAdjEntry_le S h hφc hφ1 hc hB A) u
  rwa [frob_const, abs_of_nonneg hN] at this

variable {B' : ι → ℝ} (hB' : ∀ k i j x w, |fderiv ℝ (c k i j) x w| ≤ B' k * ‖w‖) {C₁ : ℝ}
  (hC₁ : 0 ≤ C₁) (hgrad : ∀ i j v x p, |gradAmp S (fun k => c k i j) φ v x p| ≤ C₁ * ‖v‖)
  {a₀ : ℝ} (ha₀ : 0 < a₀) (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)

include hB' hC₁ hgrad ha₀ hA in
theorem weak_factEntry (i j : Fin n) (k : Fin 3) (u ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej k} ψ).toLp 2, factEntry S h hφc hφ1 hc hB A i j (u.toLp 2)⟫‖ ≤
      (6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ∑ k ∈ S, B k +
        C₁ * (3 * π ^ 2 / √(lam * κm))) * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  rw [factEntry, inner_factL2]
  have h1 := AnisoAdm.weak_lineDeriv_factOp_le h S hφc hφ1 (fun k => hc k i j)
    (fun k => hB k i j) (fun k => hB' k i j) (ej k) hC₁ (hgrad i j (ej k)) A ha₀ hA u ψ
  rw [← norm_toLp_eq, ← norm_toLp_eq] at h1
  have he : ‖ej k‖ = 1 := by simp
  rw [he, mul_one] at h1
  refine h1.trans_eq ?_
  ring

include ha₀ hA in
theorem weak_factAdjEntry (i j : Fin n) (k : Fin 3) (u ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{ej k} ψ).toLp 2, factAdjEntry S h hφc hφ1 hc hB A i j (u.toLp 2)⟫‖ ≤
      6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * (∑ k ∈ S, B k) * ‖u.toLp 2‖ *
        ‖ψ.toLp 2‖ := by
  rw [factAdjEntry, inner_factAdjL2]
  have h2 := AnisoAdm.weak_lineDeriv_factAdj_le h S hφc hφ1 (fun k => hc k j i)
    (fun k => hB k j i) A ha₀ hA u ψ (ej k)
  rw [← norm_toLp_eq, ← norm_toLp_eq] at h2
  have he : ‖ej k‖ = 1 := by simp
  rw [he, mul_one] at h2
  refine h2.trans_eq ?_
  ring

include hB' hC₁ hgrad ha₀ hA in
/-- The weak coordinate-derivative bound of the symmetric part, with #1562's `weakConst`. -/
theorem weak_factSymMat (hn : 0 < n) (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin n))) :
    ‖⟪(∂_{ej k} ψ).toLp 2, factSymMat S h hφc hφ1 hc hB A (u.toLp 2)⟫‖ ≤
      n * weakConst lam κm K a₀ C₁ S B * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  have hW := weak_symEntry (factEntry S h hφc hφ1 hc hB A) (factAdjEntry S h hφc hφ1 hc hB A)
    (B := fun _ _ => 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ∑ k ∈ S, B k +
        C₁ * (3 * π ^ 2 / √(lam * κm)))
    (B' := fun _ _ => 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * (∑ k ∈ S, B k))
    (weak_factEntry S h hφc hφ1 hc hB A hB' hC₁ hgrad ha₀ hA)
    (weak_factAdjEntry S h hφc hφ1 hc hB A ha₀ hA)
  have := weak_matOp _ hW k u ψ
  have hK := weakConst_nonneg (lam := lam) (κm := κm) (K := K) (a₀ := a₀) S hC₁
    (B_nonneg hB hn)
  have e : (6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ∑ k ∈ S, B k +
        C₁ * (3 * π ^ 2 / √(lam * κm)) +
      6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * (∑ k ∈ S, B k)) / 2 =
      weakConst lam κm K a₀ C₁ S B := by rw [weakConst]; ring
  rw [frob_const, e, abs_of_nonneg hK] at this
  exact this

include hB' hC₁ hgrad ha₀ hA in
/-- The weak coordinate-derivative (`L² → H¹`) bound of `T` itself. -/
theorem weak_factMat (hn : 0 < n) (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin n))) :
    ‖⟪(∂_{ej k} ψ).toLp 2, factMat S h hφc hφ1 hc hB A (u.toLp 2)⟫‖ ≤
      n * (6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ∑ k ∈ S, B k +
        C₁ * (3 * π ^ 2 / √(lam * κm))) * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
  have hw : 0 ≤ 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ∑ k ∈ S, B k +
      C₁ * (3 * π ^ 2 / √(lam * κm)) := by
    have := Finset.sum_nonneg fun k (_ : k ∈ S) => B_nonneg hB hn k
    positivity
  have := weak_matOp _ (weak_factEntry S h hφc hφ1 hc hB A hB' hC₁ hgrad ha₀ hA) k u ψ
  rwa [frob_const, abs_of_nonneg hw] at this

include ha₀ hA in
/-- The weak coordinate-derivative (`L² → H¹`) bound of the adjoint `T*`. -/
theorem weak_factAdjMat (hn : 0 < n) (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin n))) :
    ‖⟪(∂_{ej k} ψ).toLp 2, factAdjMat S h hφc hφ1 hc hB A (u.toLp 2)⟫‖ ≤
      n * (6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * (∑ k ∈ S, B k)) * ‖u.toLp 2‖ *
        ‖ψ.toLp 2‖ := by
  have hw : 0 ≤ 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * (∑ k ∈ S, B k) := by
    have := Finset.sum_nonneg fun k (_ : k ∈ S) => B_nonneg hB hn k
    positivity
  have := weak_matOp _ (weak_factAdjEntry S h hφc hφ1 hc hB A ha₀ hA) k u ψ
  rwa [frob_const, abs_of_nonneg hw] at this

include hB' hC₁ hgrad ha₀ hA in
/-- **Factorized headline, in the form BR-10e takes.** For matrix coefficients `C_k(x)` with
entries as in #1542, the symmetric part of `T h = Σ_k C_k(x) K_{φ_k} h` is symmetric on
`L²(ℝ³; ℂⁿ)`, bounded by `n Σ_k B_k ‖W_k‖₁`, with weak coordinate derivatives bounded by
`n · weakConst`. -/
theorem factSymMat_halfSobolev_hyps (hn : 0 < n) :
    (∀ u w : LV, ⟪factSymMat S h hφc hφ1 hc hB A u, w⟫ =
        ⟪u, factSymMat S h hφc hφ1 hc hB A w⟫) ∧
      (∀ u : LV, ‖factSymMat S h hφc hφ1 hc hB A u‖ ≤
        n * (∑ k ∈ S, B k * wNorm (phiWeight lam κ χ (φ k))) * ‖u‖) ∧
      ∀ (k : Fin 3) (u ψ : 𝓢(E3, EuclideanSpace ℂ (Fin n))),
        ‖⟪(∂_{ej k} ψ).toLp 2, factSymMat S h hφc hφ1 hc hB A (u.toLp 2)⟫‖ ≤
          n * weakConst lam κm K a₀ C₁ S B * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ :=
  ⟨inner_factSymMat S h hφc hφ1 hc hB A, norm_factSymMat_le S h hφc hφ1 hc hB A hn,
    weak_factSymMat S h hφc hφ1 hc hB A hB' hC₁ hgrad ha₀ hA hn⟩

end Factorized

end MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D
