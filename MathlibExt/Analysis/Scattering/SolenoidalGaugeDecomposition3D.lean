/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Solenoidal gauge decomposition of symmetric 2-tensors in 3D

For a vector field `v : ℝ³ → ℝ³` write `Dv = (∂ⱼ vᵢ)` for its Jacobian matrix,
`dˢv = ½ (Dv + Dvᵀ)` for its symmetric gradient and `div v = tr Dv`. This file proves, for
compactly supported fields and an arbitrary open set `Ω ⊆ ℝ³`:

* `korn_identity` (**Korn's identity**): for `v` of class `C²` with compact support,
  `∫ |dˢv|² = ½ ∫ |Dv|² + ½ ∫ (div v)²`, hence `korn_inequality`: `½ ∫ |Dv|² ≤ ∫ |dˢv|²`.
  The cross term `∫ Dv : Dvᵀ = ∫ (div v)²` is two integrations by parts plus symmetry of second
  derivatives.
* `exists_solenoidal_potential_split` (**solenoidal–potential decomposition**): every matrix
  field `h ∈ L²(Ω)` splits as `h = hˢ + dˢD`, where `D` lies in `h10Jac Ω`, the `L²(Ω)`-closure of
  the Jacobians of test fields (smooth, compactly supported in `Ω`), so `D` is the weak Jacobian
  of an `H¹₀(Ω; ℝ³)` field, and `hˢ` is weakly solenoidal: `∫_Ω hˢ : dˢw = 0` for every test field
  `w` (that is, `δˢhˢ = 0` weakly). The bounds `‖D‖ ≤ 2 ‖h‖` and `‖dˢD‖ ≤ ‖h‖` hold, the pieces
  `D` and `hˢ` are unique (`solenoidal_potential_split_unique`), and `hˢ` is a.e. symmetric when
  `h` is (`ae_symm_of_split`).
* `potClosure_eq_range` (**closed range**): the `L²(Ω)`-closure of the potential tensors `dˢw`
  is exactly `dˢ(h10Jac Ω)`. This is where Korn's inequality enters, and it is what turns the
  Hilbert projection onto the closure into an honest potential `dˢD` (the Lax–Milgram step).
* `integral_symGrad_curve` and `rayTransform_add_symGrad` (**gauge invariance of the ray
  transform**): along any `C²` curve `γ`,
  `∫ₐᵇ ⟨dˢv(γ), γ' ⊗ γ'⟩ = ⟨v(γ b), γ' b⟩ - ⟨v(γ a), γ' a⟩ - ∫ₐᵇ ⟨v(γ), γ''⟩`, so on every
  straight chord whose endpoints lie outside `Ω` the ray transform of `dˢv` vanishes for a test
  field `v`, and adding `dˢv` to a tensor field does not change its chord data.

* `integral_sq_le_poincare` (**Poincaré**): `∫ φ² ≤ 4R² ∫ (∂₀φ)²` for `C¹` `φ` supported in the
  ball of radius `R`. With it, `exists_solenoidal_h10_split`: on bounded `Ω` the potential is a
  genuine field `u ∈ H¹₀(Ω; ℝ³)` (`MemH10On` for each component, from `PoissonDirichlet`) whose
  weak Jacobian is `D`, so `h = hˢ + dˢu`.

The ray statements are for test fields and the Euclidean metric (straight lines). Passing them
to `H¹₀` fields needs only `L²` boundedness of the ray transform on bounded `Ω` (not built here);
the curved version needs covariant derivatives. The gauge here is the unweighted `L²` one: a weak,
Euclidean, `L²` form of the decomposition. The higher-regularity (`Hᵏ`) and weighted versions in the
literature are not covered.

## References

* V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, VSP, Utrecht, 1994, Theorem 3.3.2
  (decomposition of a symmetric tensor field into solenoidal and potential parts).
* P. Stefanov, G. Uhlmann, A. Vasy, *Inverting the local geodesic X-ray transform on tensors*,
  J. Anal. Math. 136 (2018), arXiv:1410.5145, §3 (solenoidal gauge `δˢh = 0`, potential part
  `dˢv` with `v` vanishing on the boundary); used for the outer-shell problem in P. Stefanov,
  G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray transform in the
  normal gauge*, Ann. of Math. 194 (2021), arXiv:1702.03638.
* The integration-by-parts route to Korn's identity for `H¹₀` fields is the classical one, e.g.
  G. Duvaut, J.-L. Lions, *Inequalities in Mechanics and Physics*, Springer, 1976, Ch. III, §3.3.
-/

set_option autoImplicit false

open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D

open MeasureTheory Filter Topology Matrix

/-! ### Fields, Jacobians and symmetric gradients -/

/-- Euclidean `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Real `3 × 3` matrices. -/
abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- The Frobenius pairing `A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
def frob (A B : M3) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- The Jacobian matrix `(Dv)ᵢⱼ = ∂ⱼ vᵢ`. -/
def jac (v : R3 → R3) (x : R3) : M3 :=
  Matrix.of fun i j => fderiv ℝ (fun z => v z i) x (EuclideanSpace.single j 1)

/-- The symmetric part `½ (D + Dᵀ)` of a matrix. -/
def symPart (D : M3) : M3 := (1 / 2 : ℝ) • (D + Dᵀ)

/-- The symmetric gradient `dˢv = ½ (Dv + Dvᵀ)`. -/
def symGrad (v : R3 → R3) (x : R3) : M3 := symPart (jac v x)

/-- The divergence `div v = tr Dv`. -/
def divergence (v : R3 → R3) (x : R3) : ℝ := (jac v x).trace

/-- A **test field** on `Ω`: smooth, compactly supported, with support inside `Ω`. -/
def IsTestField (Ω : Set R3) (v : R3 → R3) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω

theorem frob_symPart_self (D : M3) :
    frob (symPart D) (symPart D) = (1 / 2) * frob D D + (1 / 2) * frob D Dᵀ := by
  simp only [frob, symPart, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

theorem frob_self_nonneg (D : M3) : 0 ≤ frob D D :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem symPart_transpose (D : M3) : (symPart D)ᵀ = symPart D := by
  ext i j
  simp only [symPart, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

section Components

variable {v w : R3 → R3}

theorem component_eq (v : R3 → R3) (i : Fin 3) :
    (fun z => v z i) = (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) ∘ v := by
  funext z; simp

theorem contDiff_component {n : WithTop ℕ∞} (hv : ContDiff ℝ n v) (i : Fin 3) :
    ContDiff ℝ n (fun z => v z i) := by
  rw [component_eq]
  exact (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp hv

theorem hasCompactSupport_component (hc : HasCompactSupport v) (i : Fin 3) :
    HasCompactSupport (fun z => v z i) := by
  rw [component_eq]
  exact hc.comp_left (by simp)

theorem jac_apply_eq {x : R3} (hv : DifferentiableAt ℝ v x) (i j : Fin 3) :
    jac v x i j = fderiv ℝ v x (EuclideanSpace.single j 1) i := by
  have h := ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  simp only [jac, Matrix.of_apply]
  rw [component_eq, h]
  simp

theorem differentiable_component {n : WithTop ℕ∞} (hv : ContDiff ℝ n v) (hn : n ≠ 0)
    (i : Fin 3) : Differentiable ℝ (fun z => v z i) :=
  (contDiff_component hv i).differentiable hn

theorem continuous_jac_apply {n : WithTop ℕ∞} (hv : ContDiff ℝ n v) (hn : n ≠ 0) (i j : Fin 3) :
    Continuous fun x => jac v x i j :=
  ((contDiff_component hv i).continuous_fderiv hn).clm_apply continuous_const

theorem jac_eq_zero_of_notMem_tsupport {x : R3} (hx : x ∉ tsupport v) : jac v x = 0 := by
  ext i j
  have hev : (fun z => v z i) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
    simp [hz]
  simp [jac, hev.fderiv_eq]

theorem hasCompactSupport_jac_apply (hc : HasCompactSupport v) (i j : Fin 3) :
    HasCompactSupport fun x => jac v x i j :=
  HasCompactSupport.intro hc fun x hx => by
    rw [jac_eq_zero_of_notMem_tsupport hx]
    rfl

end Components

/-! ### Korn's identity -/

theorem fderiv_fderiv_apply_const {h : R3 → ℝ} (hd : Differentiable ℝ (fderiv ℝ h)) (a b x : R3) :
    fderiv ℝ (fun y => fderiv ℝ h y a) x b = fderiv ℝ (fderiv ℝ h) x b a := by
  rw [fderiv_clm_apply (hd x) (differentiableAt_const a)]
  simp

/-- **Swapping derivatives under the integral.** For `C²` functions with `h₂` compactly
supported, `∫ ∂ᵤh₁ ∂_w h₂ = ∫ ∂_w h₁ ∂ᵤh₂` (integrate by parts twice and use the symmetry of the
second derivative of `h₁`). -/
theorem integral_fderiv_mul_fderiv_swap {h₁ h₂ : R3 → ℝ} (h1 : ContDiff ℝ 2 h₁)
    (h2 : ContDiff ℝ 2 h₂) (hc₂ : HasCompactSupport h₂) (u w : R3) :
    ∫ x, fderiv ℝ h₁ x u * fderiv ℝ h₂ x w = ∫ x, fderiv ℝ h₁ x w * fderiv ℝ h₂ x u := by
  have hD1 : ContDiff ℝ 1 (fderiv ℝ h₁) := h1.fderiv_right (by norm_num)
  have hDd : Differentiable ℝ (fderiv ℝ h₁) := hD1.differentiable (by norm_num)
  have hD2c : Continuous (fderiv ℝ h₂) := h2.continuous_fderiv (by norm_num)
  have key : ∀ a b : R3, ∫ x, fderiv ℝ h₁ x a * fderiv ℝ h₂ x b =
      - ∫ x, fderiv ℝ (fderiv ℝ h₁) x b a * h₂ x := by
    intro a b
    have hfa : ContDiff ℝ 1 (fun y => fderiv ℝ h₁ y a) := hD1.clm_apply contDiff_const
    have hfc : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ h₁ y a) x b :=
      (hfa.continuous_fderiv (by norm_num)).clm_apply continuous_const
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun y => fderiv ℝ h₁ y a)
      (g := h₂) (v := b)]
    · simp only [fderiv_fderiv_apply_const hDd]
    · exact (hfc.mul h2.continuous).integrable_of_hasCompactSupport hc₂.mul_left
    · exact (hfa.continuous.mul (hD2c.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hc₂.fderiv_apply (𝕜 := ℝ) b).mul_left
    · exact (hfa.continuous.mul h2.continuous).integrable_of_hasCompactSupport hc₂.mul_left
    · exact fun x _ => (hfa.differentiable (by norm_num)) x
    · exact fun x _ => (h2.differentiable (by norm_num)) x
  rw [key u w, key w u]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hsym := (h1.contDiffAt : ContDiffAt ℝ 2 h₁ x).isSymmSndFDerivAt (by simp)
  simp only
  rw [hsym w u]

section Korn

variable {v : R3 → R3}

theorem integrable_jac_mul (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) (a b c d : Fin 3) :
    Integrable (fun x => jac v x a b * jac v x c d) :=
  ((continuous_jac_apply hv (by norm_num) a b).mul
    (continuous_jac_apply hv (by norm_num) c d)).integrable_of_hasCompactSupport
    (hasCompactSupport_jac_apply hc c d).mul_left

theorem integrable_frob_jac (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    Integrable (fun x => frob (jac v x) (jac v x)) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_jac_mul hv hc i j i j

theorem integrable_frob_jac_transpose (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    Integrable (fun x => frob (jac v x) (jac v x)ᵀ) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
    simpa using integrable_jac_mul hv hc i j j i

theorem integrable_divergence_sq (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    Integrable (fun x => divergence v x ^ 2) := by
  simp only [divergence, Matrix.trace, Matrix.diag, sq, Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_jac_mul hv hc i i j j

/-- The cross term: `∫ Dv : Dvᵀ = ∫ (div v)²`. -/
theorem integral_frob_jac_transpose (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    ∫ x, frob (jac v x) (jac v x)ᵀ = ∫ x, divergence v x ^ 2 := by
  have hfrob : (fun x => frob (jac v x) (jac v x)ᵀ) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, jac v x i j * jac v x j i := by
    funext x; simp [frob]
  have htr : (fun x => divergence v x ^ 2) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, jac v x i i * jac v x j j := by
    funext x
    simp only [divergence, Matrix.trace, Matrix.diag, sq, Finset.sum_mul_sum]
  rw [hfrob, htr, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_jac_mul hv hc _ _ _ _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_jac_mul hv hc _ _ _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_jac_mul hv hc _ _ _ _,
    integral_finsetSum _ fun j _ => integrable_jac_mul hv hc _ _ _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [jac, Matrix.of_apply]
  exact integral_fderiv_mul_fderiv_swap (contDiff_component hv i) (contDiff_component hv j)
    (hasCompactSupport_component hc j) _ _

/-- **Korn's identity.** For a `C²` field `v : ℝ³ → ℝ³` with compact support,
`∫ |dˢv|² = ½ ∫ |Dv|² + ½ ∫ (div v)²`. -/
theorem korn_identity (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    ∫ x, frob (symGrad v x) (symGrad v x) =
      (1 / 2) * (∫ x, frob (jac v x) (jac v x)) + (1 / 2) * ∫ x, divergence v x ^ 2 := by
  simp only [symGrad, frob_symPart_self]
  rw [integral_add ((integrable_frob_jac hv hc).const_mul _)
      ((integrable_frob_jac_transpose hv hc).const_mul _),
    integral_const_mul, integral_const_mul, integral_frob_jac_transpose hv hc]

/-- **Korn's inequality.** `½ ∫ |Dv|² ≤ ∫ |dˢv|²` for a `C²` field with compact support. -/
theorem korn_inequality (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) :
    (1 / 2) * ∫ x, frob (jac v x) (jac v x) ≤ ∫ x, frob (symGrad v x) (symGrad v x) := by
  rw [korn_identity hv hc]
  have : 0 ≤ ∫ x, divergence v x ^ 2 := integral_nonneg fun x => sq_nonneg _
  linarith

end Korn

/-! ### Test fields form a vector space -/

section TestFields

variable {Ω : Set R3} {v w : R3 → R3}

theorem IsTestField.contDiff_two (hv : IsTestField Ω v) : ContDiff ℝ 2 v :=
  hv.1.of_le (by simp)

theorem IsTestField.differentiable (hv : IsTestField Ω v) : Differentiable ℝ v :=
  hv.1.differentiable (by simp)

theorem IsTestField.eq_zero_of_notMem {x : R3} (hv : IsTestField Ω v) (hx : x ∉ Ω) : v x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hv.2.2 h)

theorem isTestField_zero (Ω : Set R3) : IsTestField Ω (fun _ => 0) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

theorem IsTestField.add (hv : IsTestField Ω v) (hw : IsTestField Ω w) :
    IsTestField Ω (fun z => v z + w z) :=
  ⟨hv.1.add hw.1, hv.2.1.add hw.2.1,
    (tsupport_add v w).trans (Set.union_subset hv.2.2 hw.2.2)⟩

theorem IsTestField.const_smul (c : ℝ) (hv : IsTestField Ω v) :
    IsTestField Ω (fun z => c • v z) :=
  ⟨hv.1.const_smul c, hv.2.1.smul_left (f := fun _ => c),
    (closure_mono (Function.support_const_smul_subset c v)).trans hv.2.2⟩

theorem differentiableAt_component {x : R3} (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    DifferentiableAt ℝ (fun z => v z i) x := by
  rw [component_eq]
  exact (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).differentiableAt.comp x hv

theorem jac_add (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) (x : R3) :
    jac (fun z => v z + w z) x = jac v x + jac w x := by
  ext i j
  have he : (fun z => (v z + w z) i) = fun z => v z i + w z i := by funext z; simp
  simp only [jac, Matrix.of_apply, Matrix.add_apply]
  rw [he, fderiv_fun_add (differentiableAt_component (hv x) i)
    (differentiableAt_component (hw x) i)]
  simp

theorem jac_const_smul (hv : Differentiable ℝ v) (c : ℝ) (x : R3) :
    jac (fun z => c • v z) x = c • jac v x := by
  ext i j
  have he : (fun z => (c • v z) i) = fun z => c • v z i := by funext z; simp
  simp only [jac, Matrix.of_apply, Matrix.smul_apply]
  rw [he, fderiv_fun_const_smul (differentiableAt_component (hv x) i)]
  simp

theorem jac_zero (x : R3) : jac (fun _ => (0 : R3)) x = 0 := by
  ext i j
  simp [jac]

end TestFields

/-! ### `L²(Ω)` matrix fields -/

/-- `3 × 3` real matrices with the Frobenius inner product. -/
abbrev E9 : Type := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- A matrix as an element of `E9`. -/
def toE9 (A : M3) : E9 := WithLp.toLp 2 (fun p => A p.1 p.2)

/-- An element of `E9` as a matrix. -/
def ofE9 (u : E9) : M3 := Matrix.of fun i j => u (i, j)

@[simp] theorem toE9_apply (A : M3) (p : Fin 3 × Fin 3) : toE9 A p = A p.1 p.2 := rfl

@[simp] theorem ofE9_apply (u : E9) (i j : Fin 3) : ofE9 u i j = u (i, j) := rfl

theorem ofE9_toE9 (A : M3) : ofE9 (toE9 A) = A := by
  ext i j; rfl

theorem inner_toE9_left (A : M3) (u : E9) : ⟪toE9 A, u⟫_ℝ = frob A (ofE9 u) := by
  simp [PiLp.inner_apply, frob, Fintype.sum_prod_type, mul_comm]

theorem inner_toE9 (A B : M3) : ⟪toE9 A, toE9 B⟫_ℝ = frob A B := by
  rw [inner_toE9_left, ofE9_toE9]

/-- Matrix fields in `L²(Ω)`. -/
abbrev L2M (Ω : Set R3) : Type := Lp E9 2 (volume.restrict Ω)

theorem continuous_toE9 {f : R3 → M3} (hf : ∀ i j, Continuous fun x => f x i j) :
    Continuous fun x => toE9 (f x) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => hf p.1 p.2)

/-- A continuous compactly supported matrix field is in `L²(Ω)`. -/
theorem memLp_toE9 (Ω : Set R3) {f : R3 → M3} (hf : ∀ i j, Continuous fun x => f x i j)
    (hc : HasCompactSupport fun x => toE9 (f x)) :
    MemLp (fun x => toE9 (f x)) 2 (volume.restrict Ω) :=
  ((continuous_toE9 hf).memLp_of_hasCompactSupport hc).restrict Ω

theorem norm_sq_eq_setIntegral_frob {Ω : Set R3} {d : L2M Ω} {f : R3 → M3}
    (hd : (d : R3 → E9) =ᵐ[volume.restrict Ω] fun x => toE9 (f x)) :
    ‖d‖ ^ 2 = ∫ x in Ω, frob (f x) (f x) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hd] with x hx
  rw [hx, inner_toE9]

section TestL2

variable {Ω : Set R3} {v : R3 → R3}

theorem IsTestField.hasCompactSupport_toE9_jac (hv : IsTestField Ω v) :
    HasCompactSupport fun x => toE9 (jac v x) :=
  HasCompactSupport.intro hv.2.1 fun x hx => by
    rw [jac_eq_zero_of_notMem_tsupport hx]; ext p; simp

theorem IsTestField.hasCompactSupport_toE9_symGrad (hv : IsTestField Ω v) :
    HasCompactSupport fun x => toE9 (symGrad v x) :=
  HasCompactSupport.intro hv.2.1 fun x hx => by
    rw [symGrad, jac_eq_zero_of_notMem_tsupport hx]; ext p; simp [symPart]

theorem IsTestField.memLp_jac (hv : IsTestField Ω v) :
    MemLp (fun x => toE9 (jac v x)) 2 (volume.restrict Ω) :=
  memLp_toE9 Ω (fun i j => continuous_jac_apply hv.1 (by simp) i j) hv.hasCompactSupport_toE9_jac

theorem IsTestField.memLp_symGrad (hv : IsTestField Ω v) :
    MemLp (fun x => toE9 (symGrad v x)) 2 (volume.restrict Ω) :=
  memLp_toE9 Ω (fun i j => by
      simp only [symGrad, symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul]
      exact continuous_const.mul ((continuous_jac_apply hv.1 (by simp) i j).add
        (continuous_jac_apply hv.1 (by simp) j i)))
    hv.hasCompactSupport_toE9_symGrad

/-- An integral over `Ω` of a quantity that vanishes off `tsupport v` is the integral over `ℝ³`. -/
theorem IsTestField.setIntegral_eq (hv : IsTestField Ω v) {f : R3 → ℝ}
    (hf : ∀ x, x ∉ tsupport v → f x = 0) : ∫ x in Ω, f x = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x fun h => hx (hv.2.2 h)

end TestL2

/-! ### `H¹₀` Jacobians and the potential tensors -/

/-- The Jacobians `Dv` of test fields on `Ω`, as a subspace of `L²(Ω)`. -/
def jacSub (Ω : Set R3) : Submodule ℝ (L2M Ω) where
  carrier := {d | ∃ v : R3 → R3, IsTestField Ω v ∧
    (d : R3 → E9) =ᵐ[volume.restrict Ω] fun x => toE9 (jac v x)}
  zero_mem' := ⟨_, isTestField_zero Ω, by
    filter_upwards [Lp.coeFn_zero E9 2 (volume.restrict Ω)] with x hx
    rw [hx, jac_zero]; ext p; simp⟩
  add_mem' := by
    rintro a b ⟨v, hv, ha⟩ ⟨w, hw, hb⟩
    refine ⟨_, hv.add hw, ?_⟩
    filter_upwards [Lp.coeFn_add a b, ha, hb] with x hx hax hbx
    rw [hx, Pi.add_apply, hax, hbx, jac_add hv.differentiable hw.differentiable]
    ext p; simp
  smul_mem' := by
    rintro c a ⟨v, hv, ha⟩
    refine ⟨_, hv.const_smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c a, ha] with x hx hax
    rw [hx, Pi.smul_apply, hax, jac_const_smul hv.differentiable]
    ext p; simp

/-- **Weak Jacobians of `H¹₀(Ω; ℝ³)` fields**: the `L²(Ω)`-closure of the Jacobians of test
fields. (`H¹₀` is the closure of the test fields in the `H¹` norm; this is the space of their
Jacobians, so density of the test fields holds by definition.) -/
def h10Jac (Ω : Set R3) : Submodule ℝ (L2M Ω) := (jacSub Ω).topologicalClosure

instance (Ω : Set R3) : CompleteSpace (h10Jac Ω) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The potential tensors `dˢw` of test fields on `Ω`, in `L²(Ω)`. -/
def potSet (Ω : Set R3) : Set (L2M Ω) :=
  {g | ∃ w : R3 → R3, IsTestField Ω w ∧
    (g : R3 → E9) =ᵐ[volume.restrict Ω] fun x => toE9 (symGrad w x)}

/-- The `L²(Ω)`-closure of the potential tensors `dˢw`. -/
def potClosure (Ω : Set R3) : Submodule ℝ (L2M Ω) :=
  (Submodule.span ℝ (potSet Ω)).topologicalClosure

instance (Ω : Set R3) : CompleteSpace (potClosure Ω) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- `symPart` acting on `E9`. -/
def symPartE9 : E9 →ₗ[ℝ] E9 where
  toFun u := toE9 (symPart (ofE9 u))
  map_add' a b := by
    ext p
    simp [symPart]
    ring
  map_smul' c a := by
    ext p
    simp [symPart]
    ring

/-- The symmetric part `D ↦ ½ (D + Dᵀ)`, acting pointwise on `L²(Ω)`. -/
def symL2 (Ω : Set R3) : L2M Ω →L[ℝ] L2M Ω :=
  ContinuousLinearMap.compLpL 2 (volume.restrict Ω) (LinearMap.toContinuousLinearMap symPartE9)

theorem coeFn_symL2 {Ω : Set R3} (d : L2M Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), symL2 Ω d x = toE9 (symPart (ofE9 (d x))) :=
  ContinuousLinearMap.coeFn_compLp _ d

/-- **Korn on test Jacobians.** `‖Dv‖² ≤ 2 ‖dˢv‖²` in `L²(Ω)`. -/
theorem norm_sq_le_two_mul_of_mem_jacSub {Ω : Set R3} {d : L2M Ω} (hd : d ∈ jacSub Ω) :
    ‖d‖ ^ 2 ≤ 2 * ‖symL2 Ω d‖ ^ 2 := by
  obtain ⟨v, hv, had⟩ := hd
  have hS : (symL2 Ω d : R3 → E9) =ᵐ[volume.restrict Ω] fun x => toE9 (symGrad v x) := by
    filter_upwards [coeFn_symL2 d, had] with x hx hdx
    rw [hx, hdx, ofE9_toE9, symGrad]
  rw [norm_sq_eq_setIntegral_frob had, norm_sq_eq_setIntegral_frob hS,
    hv.setIntegral_eq (f := fun x => frob (jac v x) (jac v x))
      (fun x hx => by simp [frob, jac_eq_zero_of_notMem_tsupport hx]),
    hv.setIntegral_eq (f := fun x => frob (symGrad v x) (symGrad v x))
      (fun x hx => by simp [frob, symGrad, symPart, jac_eq_zero_of_notMem_tsupport hx])]
  have h := korn_inequality hv.contDiff_two hv.2.1
  linarith

/-- **Korn on `H¹₀` Jacobians.** `‖D‖² ≤ 2 ‖dˢD‖²` for `D ∈ h10Jac Ω`. -/
theorem norm_sq_le_two_mul_symL2 {Ω : Set R3} {d : L2M Ω} (hd : d ∈ h10Jac Ω) :
    ‖d‖ ^ 2 ≤ 2 * ‖symL2 Ω d‖ ^ 2 := by
  have hclosed : IsClosed {d : L2M Ω | ‖d‖ ^ 2 ≤ 2 * ‖symL2 Ω d‖ ^ 2} :=
    isClosed_le (continuous_norm.pow 2)
      (continuous_const.mul (((symL2 Ω).continuous.norm).pow 2))
  exact (hclosed.closure_subset_iff.2 fun d hd => norm_sq_le_two_mul_of_mem_jacSub hd) hd

theorem norm_le_two_mul_symL2 {Ω : Set R3} {d : L2M Ω} (hd : d ∈ h10Jac Ω) :
    ‖d‖ ≤ 2 * ‖symL2 Ω d‖ := by
  have h := norm_sq_le_two_mul_symL2 hd
  have h0 := norm_nonneg (symL2 Ω d)
  nlinarith [norm_nonneg d]

/-- `dˢ` restricted to `H¹₀` Jacobians. -/
def symH10 (Ω : Set R3) : h10Jac Ω →L[ℝ] L2M Ω := (symL2 Ω).comp (h10Jac Ω).subtypeL

theorem isClosed_range_symH10 (Ω : Set R3) : IsClosed (Set.range (symH10 Ω)) := by
  have hb : ∀ x : h10Jac Ω, ‖x‖ ≤ (2 : NNReal) * ‖symH10 Ω x‖ := fun x => by
    simpa [symH10] using norm_le_two_mul_symL2 x.2
  exact ((symH10 Ω).antilipschitz_of_bound hb).isClosed_range (symH10 Ω).uniformContinuous

theorem symL2_mem_potClosure_of_mem_jacSub {Ω : Set R3} {d : L2M Ω} (hd : d ∈ jacSub Ω) :
    symL2 Ω d ∈ potClosure Ω := by
  obtain ⟨v, hv, had⟩ := hd
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, ?_⟩)
  filter_upwards [coeFn_symL2 d, had] with x hx hdx
  rw [hx, hdx, ofE9_toE9, symGrad]

/-- **Closed range.** The `L²(Ω)`-closure of the potential tensors `dˢw` is exactly `dˢ` of
the `H¹₀` Jacobians. -/
theorem potClosure_eq_range (Ω : Set R3) :
    potClosure Ω = LinearMap.range (symH10 Ω : h10Jac Ω →ₗ[ℝ] L2M Ω) := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_range_symH10 Ω)
    rw [Submodule.span_le]
    rintro g ⟨w, hw, hg⟩
    have hm := hw.memLp_jac
    have hmem : hm.toLp _ ∈ h10Jac Ω :=
      Submodule.le_topologicalClosure _ ⟨w, hw, hm.coeFn_toLp⟩
    refine ⟨⟨hm.toLp _, hmem⟩, ?_⟩
    refine Lp.ext_iff.2 ?_
    simp only [ContinuousLinearMap.coe_coe, symH10, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    filter_upwards [coeFn_symL2 (hm.toLp _), hm.coeFn_toLp, hg] with x hx hdx hgx
    rw [hx, hdx, hgx, ofE9_toE9, symGrad]
  · rintro _ ⟨⟨d, hd⟩, rfl⟩
    have hsub : (jacSub Ω : Set (L2M Ω)) ⊆ symL2 Ω ⁻¹' (potClosure Ω : Set (L2M Ω)) :=
      fun d hd => symL2_mem_potClosure_of_mem_jacSub hd
    have hcl : IsClosed (symL2 Ω ⁻¹' (potClosure Ω : Set (L2M Ω))) :=
      (Submodule.isClosed_topologicalClosure _).preimage (symL2 Ω).continuous
    exact hcl.closure_subset_iff.2 hsub hd

/-! ### The solenoidal–potential split -/

/-- **Weakly solenoidal** (`δˢs = 0` weakly): `∫_Ω s : dˢw = 0` for every test field `w`. -/
def IsWeaklySolenoidal (Ω : Set R3) (s : L2M Ω) : Prop :=
  ∀ w : R3 → R3, IsTestField Ω w → ∫ x in Ω, frob (ofE9 (s x)) (symGrad w x) = 0

theorem isWeaklySolenoidal_iff_mem_orthogonal {Ω : Set R3} (s : L2M Ω) :
    IsWeaklySolenoidal Ω s ↔ s ∈ (potClosure Ω)ᗮ := by
  have hpair : ∀ (w : R3 → R3) (hw : IsTestField Ω w),
      ⟪hw.memLp_symGrad.toLp _, s⟫_ℝ = ∫ x in Ω, frob (ofE9 (s x)) (symGrad w x) := by
    intro w hw
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.memLp_symGrad.coeFn_toLp] with x hx
    rw [hx, inner_toE9_left]
    simp only [frob]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · intro hs
    rw [Submodule.mem_orthogonal']
    have hker : potClosure Ω ≤ LinearMap.ker ((innerSL ℝ s : L2M Ω →L[ℝ] ℝ) : L2M Ω →ₗ[ℝ] ℝ) := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (ContinuousLinearMap.isClosed_ker (innerSL ℝ s))
      rw [Submodule.span_le]
      rintro g ⟨w, hw, hg⟩
      have hgeq : g = hw.memLp_symGrad.toLp _ :=
        Lp.ext_iff.2 (hg.trans hw.memLp_symGrad.coeFn_toLp.symm)
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
      rw [hgeq, real_inner_comm, hpair w hw]
      exact hs w hw
    intro g hg
    have := hker hg
    simpa [real_inner_comm] using this
  · intro hs w hw
    rw [← hpair w hw]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.le_topologicalClosure _ (Submodule.subset_span
        (show hw.memLp_symGrad.toLp _ ∈ potSet Ω from ⟨w, hw, hw.memLp_symGrad.coeFn_toLp⟩))) hs

/-- **Solenoidal–potential decomposition.** Every `h ∈ L²(Ω)` splits as `h = hˢ + dˢD` with `D`
the weak Jacobian of an `H¹₀(Ω; ℝ³)` field (`D ∈ h10Jac Ω`) and `hˢ` weakly solenoidal
(`∫_Ω hˢ : dˢw = 0` for every test field `w`). The potential obeys `‖dˢD‖ ≤ ‖h‖` and
`‖D‖ ≤ 2 ‖h‖`. -/
theorem exists_solenoidal_potential_split {Ω : Set R3} (h : L2M Ω) :
    ∃ D ∈ h10Jac Ω, IsWeaklySolenoidal Ω (h - symL2 Ω D) ∧
      ‖symL2 Ω D‖ ≤ ‖h‖ ∧ ‖D‖ ≤ 2 * ‖h‖ := by
  obtain ⟨G, hG, Z, hZ, hsum⟩ := (potClosure Ω).exists_add_mem_mem_orthogonal h
  have hG' := hG
  rw [potClosure_eq_range] at hG'
  obtain ⟨⟨D, hD⟩, hDG⟩ := hG'
  simp only [ContinuousLinearMap.coe_coe, symH10, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] at hDG
  subst hDG
  have hZeq : h - symL2 Ω D = Z := by rw [hsum]; abel
  have horth : ⟪symL2 Ω D, Z⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hG hZ
  have hpy : ‖h‖ * ‖h‖ = ‖symL2 Ω D‖ * ‖symL2 Ω D‖ + ‖Z‖ * ‖Z‖ := by
    rw [hsum]; exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hle : ‖symL2 Ω D‖ ≤ ‖h‖ := by
    nlinarith [norm_nonneg h, norm_nonneg (symL2 Ω D), norm_nonneg Z, mul_self_nonneg ‖Z‖]
  refine ⟨D, hD, ?_, hle, (norm_le_two_mul_symL2 hD).trans (by linarith)⟩
  rw [hZeq, isWeaklySolenoidal_iff_mem_orthogonal]
  exact hZ

/-- **Uniqueness of the split.** If `h = s₁ + dˢD₁ = s₂ + dˢD₂` with `Dₖ ∈ h10Jac Ω` and `sₖ`
weakly solenoidal, then `D₁ = D₂` and `s₁ = s₂`. -/
theorem solenoidal_potential_split_unique {Ω : Set R3} {s₁ s₂ D₁ D₂ : L2M Ω}
    (hD₁ : D₁ ∈ h10Jac Ω) (hD₂ : D₂ ∈ h10Jac Ω) (hs₁ : IsWeaklySolenoidal Ω s₁)
    (hs₂ : IsWeaklySolenoidal Ω s₂) (heq : s₁ + symL2 Ω D₁ = s₂ + symL2 Ω D₂) :
    D₁ = D₂ ∧ s₁ = s₂ := by
  rw [isWeaklySolenoidal_iff_mem_orthogonal] at hs₁ hs₂
  have hmem : symL2 Ω (D₁ - D₂) ∈ potClosure Ω := by
    rw [potClosure_eq_range]
    exact ⟨⟨D₁ - D₂, Submodule.sub_mem _ hD₁ hD₂⟩, rfl⟩
  have hperp : symL2 Ω (D₁ - D₂) ∈ (potClosure Ω)ᗮ := by
    have : symL2 Ω (D₁ - D₂) = s₂ - s₁ := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm]
      exact heq
    rw [this]
    exact Submodule.sub_mem _ hs₂ hs₁
  have hzero : symL2 Ω (D₁ - D₂) = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hmem hperp)
  have hD : D₁ - D₂ = 0 := by
    have h := norm_le_two_mul_symL2 (Submodule.sub_mem _ hD₁ hD₂)
    rw [hzero, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hD' : D₁ = D₂ := sub_eq_zero.1 hD
  refine ⟨hD', ?_⟩
  subst hD'
  exact add_right_cancel heq

/-- **Sanity instance.** For a test field `w`, the split of the potential tensor `dˢw` is the
trivial one: its potential is `Dw` and its solenoidal part is `0`. -/
theorem split_of_symGrad {Ω : Set R3} {w : R3 → R3} (hw : IsTestField Ω w) {s D : L2M Ω}
    (hD : D ∈ h10Jac Ω) (hs : IsWeaklySolenoidal Ω s)
    (heq : symL2 Ω (hw.memLp_jac.toLp _) = s + symL2 Ω D) :
    D = hw.memLp_jac.toLp _ ∧ s = 0 := by
  have hJ : hw.memLp_jac.toLp _ ∈ h10Jac Ω :=
    Submodule.le_topologicalClosure _ ⟨w, hw, hw.memLp_jac.coeFn_toLp⟩
  have h0 : IsWeaklySolenoidal Ω 0 :=
    (isWeaklySolenoidal_iff_mem_orthogonal 0).2 (Submodule.zero_mem _)
  exact solenoidal_potential_split_unique hD hJ hs h0 (by rw [← heq, zero_add])

/-- **The solenoidal part of a symmetric tensor is symmetric.** If `h` is a.e. symmetric, so is
`h - dˢD`. -/
theorem ae_symm_of_split {Ω : Set R3} {h : L2M Ω} (D : L2M Ω)
    (hh : ∀ᵐ x ∂(volume.restrict Ω), (ofE9 (h x))ᵀ = ofE9 (h x)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      (ofE9 ((h - symL2 Ω D) x))ᵀ = ofE9 ((h - symL2 Ω D) x) := by
  filter_upwards [hh, Lp.coeFn_sub h (symL2 Ω D), coeFn_symL2 D] with x hx hsub hS
  have hmat : ofE9 ((h - symL2 Ω D) x) = ofE9 (h x) - symPart (ofE9 (D x)) := by
    rw [hsub, Pi.sub_apply, hS]
    ext i j; simp
  rw [hmat, Matrix.transpose_sub, hx, symPart_transpose]

/-! ### Gauge invariance of the ray transform -/

/-- The quadratic form of a matrix on a direction, `⟨A, w ⊗ w⟩ = ∑ᵢⱼ Aᵢⱼ wᵢ wⱼ`. -/
def quadForm (A : M3) (w : R3) : ℝ := ∑ i, ∑ j, A i j * w i * w j

theorem quadForm_add (A B : M3) (w : R3) : quadForm (A + B) w = quadForm A w + quadForm B w := by
  simp only [quadForm, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem quadForm_symPart (D : M3) (w : R3) : quadForm (symPart D) w = quadForm D w := by
  simp only [quadForm, symPart, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

/-- `⟨dˢv(x), w ⊗ w⟩ = ⟨Dv(x) w, w⟩`. -/
theorem quadForm_symGrad {v : R3 → R3} {x : R3} (hv : DifferentiableAt ℝ v x) (w : R3) :
    quadForm (symGrad v x) w = ⟪fderiv ℝ v x w, w⟫_ℝ := by
  rw [symGrad, quadForm_symPart]
  have hw : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
    simp
  have hD : fderiv ℝ v x w = ∑ j, w j • fderiv ℝ v x (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hw]
    simp [map_sum, map_smul]
  have hcomp : ∀ i, (fderiv ℝ v x w) i = ∑ j, jac v x i j * w j := by
    intro i
    rw [hD]
    simp [WithLp.ofLp_sum, jac_apply_eq hv, mul_comm]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, hcomp, quadForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The ray integral of a potential tensor along a curve.** For `v` of class `C¹` and a curve
`γ` with velocity `γ'` and acceleration `γ''` (continuous),
`∫ₐᵇ ⟨dˢv(γ), γ' ⊗ γ'⟩ = ⟨v(γ b), γ' b⟩ - ⟨v(γ a), γ' a⟩ - ∫ₐᵇ ⟨v(γ), γ''⟩`. -/
theorem integral_symGrad_curve {v : R3 → R3} (hv : ContDiff ℝ 1 v) {γ γ' γ'' : ℝ → R3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t)
    (hγ'' : Continuous γ'') (a b : ℝ) :
    ∫ t in a..b, quadForm (symGrad v (γ t)) (γ' t) =
      ⟪v (γ b), γ' b⟫_ℝ - ⟪v (γ a), γ' a⟫_ℝ - ∫ t in a..b, ⟪v (γ t), γ'' t⟫_ℝ := by
  have hvd : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hγ'c : Continuous γ' := continuous_iff_continuousAt.2 fun t => (hγ' t).continuousAt
  have hDc : Continuous fun t => fderiv ℝ v (γ t) (γ' t) :=
    ((hv.continuous_fderiv one_ne_zero).comp hγc).clm_apply hγ'c
  have hderiv : ∀ t, HasDerivAt (fun s => ⟪v (γ s), γ' s⟫_ℝ)
      (⟪fderiv ℝ v (γ t) (γ' t), γ' t⟫_ℝ + ⟪v (γ t), γ'' t⟫_ℝ) t := by
    intro t
    have h1 : HasDerivAt (fun s => v (γ s)) (fderiv ℝ v (γ t) (γ' t)) t :=
      (hvd (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have := h1.inner (𝕜 := ℝ) (hγ' t)
    simpa [add_comm] using this
  have hc1 : Continuous fun t => ⟪fderiv ℝ v (γ t) (γ' t), γ' t⟫_ℝ := hDc.inner hγ'c
  have hc2 : Continuous fun t => ⟪v (γ t), γ'' t⟫_ℝ := (hv.continuous.comp hγc).inner hγ''
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((hc1.add hc2).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)]
    at hFTC
  have hq : (fun t => quadForm (symGrad v (γ t)) (γ' t)) =
      fun t => ⟪fderiv ℝ v (γ t) (γ' t), γ' t⟫_ℝ := by
    funext t; exact quadForm_symGrad (hvd (γ t)) (γ' t)
  rw [hq]
  linarith

/-- **Chords: the ray transform of `dˢv` is zero.** For a `C¹` field `v` that vanishes at both
endpoints `x + a w` and `x + b w` of a straight chord, `∫ₐᵇ ⟨dˢv(x + t w), w ⊗ w⟩ dt = 0`. -/
theorem integral_symGrad_line_eq_zero {v : R3 → R3} (hv : ContDiff ℝ 1 v) (x w : R3) {a b : ℝ}
    (ha : v (x + a • w) = 0) (hb : v (x + b • w) = 0) :
    ∫ t in a..b, quadForm (symGrad v (x + t • w)) w = 0 := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have h := integral_symGrad_curve hv hγ (fun t => hasDerivAt_const t w) continuous_const a b
  simp only [inner_zero_right, intervalIntegral.integral_zero, ha, hb, inner_zero_left,
    sub_zero] at h
  exact h

/-- For a test field on `Ω`, the ray transform of `dˢv` vanishes on every straight chord whose
endpoints lie outside `Ω` (in particular, on every chord with endpoints on `∂Ω` when `Ω` is
open). -/
theorem IsTestField.integral_symGrad_chord_eq_zero {Ω : Set R3} {v : R3 → R3}
    (hv : IsTestField Ω v) (x w : R3) {a b : ℝ} (ha : x + a • w ∉ Ω) (hb : x + b • w ∉ Ω) :
    ∫ t in a..b, quadForm (symGrad v (x + t • w)) w = 0 :=
  integral_symGrad_line_eq_zero (hv.1.of_le (by simp)) x w (hv.eq_zero_of_notMem ha)
    (hv.eq_zero_of_notMem hb)

/-- **Gauge invariance of the chord data.** Adding the potential tensor `dˢv` of a test field
does not change the ray transform of a tensor field `h` on chords with endpoints outside `Ω`. -/
theorem IsTestField.rayTransform_add_symGrad {Ω : Set R3} {v : R3 → R3} (hv : IsTestField Ω v)
    {h : R3 → M3} (x w : R3) {a b : ℝ}
    (hh : IntervalIntegrable (fun t => quadForm (h (x + t • w)) w) volume a b)
    (ha : x + a • w ∉ Ω) (hb : x + b • w ∉ Ω) :
    ∫ t in a..b, quadForm (h (x + t • w) + symGrad v (x + t • w)) w =
      ∫ t in a..b, quadForm (h (x + t • w)) w := by
  have hc : Continuous fun t : ℝ => quadForm (symGrad v (x + t • w)) w := by
    simp only [quadForm, symGrad, symPart, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hl : Continuous fun t : ℝ => x + t • w := continuous_const.add
      (continuous_id.smul continuous_const)
    exact ((continuous_const.mul (((continuous_jac_apply hv.1 (by simp) i j).comp hl).add
      ((continuous_jac_apply hv.1 (by simp) j i).comp hl))).mul continuous_const).mul
      continuous_const
  simp only [quadForm_add]
  rw [intervalIntegral.integral_add hh (hc.intervalIntegrable a b),
    hv.integral_symGrad_chord_eq_zero x w ha hb, add_zero]

/-! ### Poincaré's inequality for test functions -/

/-- **Poincaré's inequality in one direction.** For a `C¹` compactly supported `φ : ℝ³ → ℝ` whose
support lies in the ball of radius `R`, `∫ φ² ≤ 4 R² ∫ (∂₀ φ)²`. The proof integrates `φ²` by
parts against the coordinate `x₀` and absorbs the cross term by `2ab ≤ ½ a² + 2 b²`. -/
theorem integral_sq_le_poincare {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {R : ℝ} (hR : ∀ x ∈ tsupport φ, ‖x‖ ≤ R) :
    ∫ x, φ x ^ 2 ≤ 4 * R ^ 2 * ∫ x, fderiv ℝ φ x (EuclideanSpace.single 0 1) ^ 2 := by
  set e : R3 := EuclideanSpace.single 0 1
  let coord : R3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcoord : coord e = 1 := by simp [coord, e]
  set d : R3 → ℝ := fun x => fderiv ℝ φ x e
  have hd : Continuous d := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport d := hc.fderiv_apply (𝕜 := ℝ) e
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hderiv (x : R3) : fderiv ℝ (fun y => φ y * φ y) x e = 2 * (φ x * d x) := by
    rw [fderiv_fun_mul (hφd x) (hφd x)]
    simp only [add_apply, smul_apply, smul_eq_mul, d]
    ring
  have hsq : Integrable (fun x => φ x * φ x) :=
    (hφ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_right
  have hcd : Integrable (fun x => coord x * (φ x * d x)) :=
    (coord.continuous.mul (hφ.continuous.mul hd)).integrable_of_hasCompactSupport
      (hc.mul_right).mul_left
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure R3)) (f := coord) (g := fun x => φ x * φ x) (v := e)
    (by simpa [coord.fderiv, hcoord] using hsq)
    (by simpa only [hderiv, mul_left_comm (coord _) 2] using hcd.const_mul 2)
    ((coord.continuous.mul (hφ.continuous.mul hφ.continuous)).integrable_of_hasCompactSupport
      (hc.mul_right).mul_left)
    (fun x _ => coord.differentiableAt) (fun x _ => (hφd x).mul (hφd x))
  simp only [hderiv, coord.fderiv, hcoord, one_mul] at hIBP
  -- hIBP : ∫ coord x * (2 * (φ x * d x)) = -∫ φ x * φ x
  have hcsq : HasCompactSupport fun x => φ x ^ 2 :=
    hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hdcsq : HasCompactSupport fun x => d x ^ 2 :=
    hdc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hφsq : Integrable fun x => φ x ^ 2 :=
    (hφ.continuous.pow 2).integrable_of_hasCompactSupport hcsq
  have hdsq : Integrable fun x => d x ^ 2 := (hd.pow 2).integrable_of_hasCompactSupport hdcsq
  have hpt : ∀ x, -(coord x * (2 * (φ x * d x))) ≤ (1 / 2) * φ x ^ 2 + 2 * R ^ 2 * d x ^ 2 := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hcx : |coord x| ≤ R := by
        have h1 : |coord x| ≤ ‖x‖ := by
          simpa [coord, Real.norm_eq_abs] using PiLp.norm_apply_le x 0
        exact h1.trans (hR x hx)
      have hc2 : coord x ^ 2 ≤ R ^ 2 := by
        have := sq_le_sq' (abs_le.1 hcx).1 (abs_le.1 hcx).2
        simpa using this
      nlinarith [sq_nonneg (φ x + 2 * coord x * d x), sq_nonneg (d x),
        mul_le_mul_of_nonneg_right hc2 (sq_nonneg (d x))]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [h0, zero_mul, mul_zero, neg_zero]
      positivity
  have hrhs : Integrable fun x => (1 / 2) * φ x ^ 2 + 2 * R ^ 2 * d x ^ 2 :=
    (hφsq.const_mul _).add (hdsq.const_mul _)
  have hint := integral_mono ((hcd.const_mul 2).neg.congr (Eventually.of_forall fun x => by
      simp only [Pi.neg_apply]; ring)) hrhs hpt
  rw [integral_neg, hIBP, integral_add (hφsq.const_mul _) (hdsq.const_mul _), integral_const_mul,
    integral_const_mul] at hint
  have hsq' : ∫ x, φ x * φ x = ∫ x, φ x ^ 2 := by simp [sq]
  rw [hsq', neg_neg] at hint
  linarith

/-! ### The potential is an `H¹₀` field -/

/-- Scalar `L²(Ω)`. -/
abbrev L2R (Ω : Set R3) : Type := Lp ℝ 2 (volume.restrict Ω)

section H10Field

variable {Ω : Set R3} {v w : R3 → R3}

theorem IsTestField.memLp_component (hv : IsTestField Ω v) (i : Fin 3) :
    MemLp (fun z => v z i) 2 (volume.restrict Ω) :=
  (((contDiff_component hv.1 i).continuous).memLp_of_hasCompactSupport
    (hasCompactSupport_component hv.2.1 i)).restrict Ω

theorem IsTestField.tsupport_component_subset (hv : IsTestField Ω v) (i : Fin 3) :
    tsupport (fun z => v z i) ⊆ Ω := by
  rw [component_eq]
  exact (tsupport_comp_subset (by simp) v).trans hv.2.2

theorem IsTestField.diff (hv : IsTestField Ω v) (hw : IsTestField Ω w) :
    IsTestField Ω (fun z => v z + (-1 : ℝ) • w z) :=
  hv.add (hw.const_smul (-1))

theorem jac_diff (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) (x : R3) :
    jac (fun z => v z + (-1 : ℝ) • w z) x = jac v x - jac w x := by
  rw [jac_add (w := fun z => (-1 : ℝ) • w z) hv (fun y => (hw y).const_smul (-1 : ℝ)),
    jac_const_smul hw]
  simp [sub_eq_add_neg]

/-- `∫_Ω` of the square of one entry is at most `‖·‖²` in `L²(Ω)`. -/
theorem setIntegral_entry_sq_le {d : L2M Ω} {f : R3 → M3}
    (hd : (d : R3 → E9) =ᵐ[volume.restrict Ω] fun x => toE9 (f x))
    (hf : Integrable (fun x => frob (f x) (f x)) (volume.restrict Ω)) (i j : Fin 3) :
    ∫ x in Ω, f x i j ^ 2 ≤ ‖d‖ ^ 2 := by
  rw [norm_sq_eq_setIntegral_frob hd]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hf
    (Eventually.of_forall fun x => ?_)
  have h1 : f x i j ^ 2 ≤ ∑ j', f x i j' * f x i j' := by
    rw [sq]
    exact Finset.single_le_sum (f := fun j' => f x i j' * f x i j')
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', f x i j' * f x i j' ≤ frob (f x) (f x) :=
    Finset.single_le_sum (f := fun i' => ∑ j', f x i' j' * f x i' j')
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

/-- **Poincaré for test fields.** If `Ω` lies in the closed ball of radius `R`, then
`‖vᵢ‖²_{L²(Ω)} ≤ 4 R² ‖Dv‖²_{L²(Ω)}`. -/
theorem IsTestField.norm_sq_component_le {R : ℝ} (hR : ∀ x ∈ Ω, ‖x‖ ≤ R) (hv : IsTestField Ω v)
    (i : Fin 3) :
    ‖(hv.memLp_component i).toLp _‖ ^ 2 ≤ 4 * R ^ 2 * ‖hv.memLp_jac.toLp _‖ ^ 2 := by
  have hφ := contDiff_component (hv.1.of_le (by simp) : ContDiff ℝ 1 v) i
  have hP := integral_sq_le_poincare hφ (hasCompactSupport_component hv.2.1 i)
    (R := R) fun x hx => hR x (hv.tsupport_component_subset i hx)
  have hL : ‖(hv.memLp_component i).toLp _‖ ^ 2 = ∫ x in Ω, v x i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hv.memLp_component i).coeFn_toLp] with x hx
    rw [hx]; simp [sq]
  have hint : Integrable (fun x => frob (jac v x) (jac v x)) (volume.restrict Ω) :=
    (integrable_frob_jac hv.contDiff_two hv.2.1).restrict
  have hE := setIntegral_entry_sq_le (Ω := Ω) hv.memLp_jac.coeFn_toLp hint i 0
  rw [hL, hv.setIntegral_eq (f := fun x => v x i ^ 2) fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]]
  rw [hv.setIntegral_eq (f := fun x => jac v x i 0 ^ 2) fun x hx => by
    simp [jac_eq_zero_of_notMem_tsupport hx]] at hE
  calc ∫ x, v x i ^ 2 ≤ 4 * R ^ 2 * ∫ x, jac v x i 0 ^ 2 := hP
    _ ≤ 4 * R ^ 2 * ‖hv.memLp_jac.toLp _‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hE (by positivity)

open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)

theorem IsTestField.isTestFunctionOn_component (hv : IsTestField Ω v) (i : Fin 3) :
    IsTestFunctionOn Ω (fun z => v z i) :=
  ⟨contDiff_component hv.1 i, hasCompactSupport_component hv.2.1 i,
    hv.tsupport_component_subset i⟩

/-- **The weak potential is an `H¹₀` field.** If `Ω` lies in the closed ball of radius `R` and
`D ∈ h10Jac Ω`, there are `u : Fin 3 → ℝ³ → ℝ` in `L²(Ω)` and test fields `φₖ` on `Ω` with
`φₖ → u` and `Dφₖ → D` in `L²(Ω)`, and `D` is the weak Jacobian of `u`:
`D(i, j) = ∂ⱼ uᵢ` weakly on `Ω`. -/
theorem exists_h10_field_of_mem_h10Jac {R : ℝ} (hR : ∀ x ∈ Ω, ‖x‖ ≤ R) {D : L2M Ω}
    (hD : D ∈ h10Jac Ω) :
    ∃ (u : Fin 3 → R3 → ℝ) (φ : ℕ → R3 → R3), (∀ k, IsTestField Ω (φ k)) ∧
      (∀ i, MemLp (u i) 2 (volume.restrict Ω)) ∧
      (∀ i, Tendsto (fun k => eLpNorm (fun x => φ k x i - u i x) 2 (volume.restrict Ω)) atTop
        (𝓝 0)) ∧
      (∀ i j, Tendsto (fun k => eLpNorm (fun x => jac (φ k) x i j - D x (i, j)) 2
        (volume.restrict Ω)) atTop (𝓝 0)) ∧
      ∀ i j, IsWeakPartialDerivOn Ω j (u i) (fun x => D x (i, j)) := by
  have hcl : (D : L2M Ω) ∈ closure (jacSub Ω : Set (L2M Ω)) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨d, hdmem, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose V hV hVae using hdmem
  have he : ∀ k, d k = (hV k).memLp_jac.toLp _ := fun k =>
    Lp.ext_iff.2 ((hVae k).trans (hV k).memLp_jac.coeFn_toLp.symm)
  set c : ℕ → Fin 3 → L2R Ω := fun k i => ((hV k).memLp_component i).toLp _ with hc_def
  have hcauchy : ∀ i, CauchySeq fun k => c k i := by
    intro i
    have hdc : CauchySeq d := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hdc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdc (ε / (2 * |R| + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hb := hN m hm n hn
    have hdiff := (hV m).diff (hV n)
    have hk : c m i - c n i = (hdiff.memLp_component i).toLp _ := by
      refine Lp.ext_iff.2 ?_
      filter_upwards [Lp.coeFn_sub (c m i) (c n i), ((hV m).memLp_component i).coeFn_toLp,
        ((hV n).memLp_component i).coeFn_toLp, (hdiff.memLp_component i).coeFn_toLp]
        with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, hc_def, h2, h3, h4]
      simp [sub_eq_add_neg]
    have hj : d m - d n = hdiff.memLp_jac.toLp _ := by
      rw [he m, he n]
      refine Lp.ext_iff.2 ?_
      filter_upwards [Lp.coeFn_sub ((hV m).memLp_jac.toLp _) ((hV n).memLp_jac.toLp _),
        (hV m).memLp_jac.coeFn_toLp, (hV n).memLp_jac.coeFn_toLp, hdiff.memLp_jac.coeFn_toLp]
        with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, jac_diff (hV m).differentiable (hV n).differentiable]
      ext p; simp
    have hP := hdiff.norm_sq_component_le hR i
    rw [← hk, ← hj] at hP
    rw [dist_eq_norm] at hb ⊢
    have hle : ‖c m i - c n i‖ ≤ 2 * |R| * ‖d m - d n‖ := by
      have h4 : 4 * R ^ 2 * ‖d m - d n‖ ^ 2 = (2 * |R| * ‖d m - d n‖) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rw [h4] at hP
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hP
    have hpos : 0 < 2 * |R| + 1 := by positivity
    calc ‖c m i - c n i‖ ≤ 2 * |R| * ‖d m - d n‖ := hle
      _ ≤ (2 * |R| + 1) * ‖d m - d n‖ := by nlinarith [norm_nonneg (d m - d n)]
      _ < (2 * |R| + 1) * (ε / (2 * |R| + 1)) := by gcongr
      _ = ε := by field_simp
  choose U hU using fun i => cauchySeq_tendsto_of_complete (hcauchy i)
  refine ⟨fun i => U i, V, hV, fun i => Lp.memLp (U i), ?_, ?_, ?_⟩
  · intro i
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hU i)
    refine h.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [((hV k).memLp_component i).coeFn_toLp] with x hx
    simp only [Pi.sub_apply, hc_def, hx]
  · intro i j
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun k => ?_
    have hmeas : AEStronglyMeasurable (fun x => (d k x - D x) (i, j)) (volume.restrict Ω) :=
      (EuclideanSpace.proj (i, j) : E9 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (d k)).sub (Lp.aestronglyMeasurable D))
    rw [eLpNorm_congr_ae (g := fun x => (d k x - D x) (i, j)) (by
      filter_upwards [hVae k] with x hx
      simp [hx])]
    exact eLpNorm_mono_ae hmeas (Eventually.of_forall fun x => PiLp.norm_apply_le _ _)
  · intro i j ψ hψ
    set e : R3 := EuclideanSpace.single j 1
    set g : R3 → ℝ := fun x => fderiv ℝ ψ x e
    have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
    have hgc : Continuous g := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgcs : HasCompactSupport g := hψ.2.1.fderiv_apply (𝕜 := ℝ) e
    have hgm : MemLp g 2 (volume.restrict Ω) := (hgc.memLp_of_hasCompactSupport hgcs).restrict Ω
    set G : L2R Ω := hgm.toLp _
    set p : Fin 3 × Fin 3 := (i, j)
    have hΨc : Continuous fun x => ψ x • EuclideanSpace.single p (1 : ℝ) :=
      hψ.1.continuous.smul continuous_const
    have hΨm : MemLp (fun x => ψ x • EuclideanSpace.single p (1 : ℝ)) 2 (volume.restrict Ω) :=
      (hΨc.memLp_of_hasCompactSupport (hψ.2.1.smul_right)).restrict Ω
    set Ψ : L2M Ω := hΨm.toLp _
    have hinnerU : ∀ F : L2R Ω, ⟪F, G⟫_ℝ = ∫ x in Ω, F x * g x := fun F => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgm.coeFn_toLp] with x hx
      rw [hx]; simp [mul_comm]
    have hinnerD : ∀ F : L2M Ω, ⟪F, Ψ⟫_ℝ = ∫ x in Ω, F x (i, j) * ψ x := fun F => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΨm.coeFn_toLp] with x hx
      rw [hx, inner_smul_right, EuclideanSpace.inner_single_right]
      simp [p, mul_comm]
    have hψ0 : ∀ x, x ∉ Ω → ψ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h)
    have hk : ∀ k, ⟪c k i, G⟫_ℝ = -⟪d k, Ψ⟫_ℝ := by
      intro k
      have hvi : ∀ x, x ∉ Ω → V k x i = 0 := fun x hx => by
        simp [(hV k).eq_zero_of_notMem hx]
      have hfi := contDiff_component (hV k).1 i
      have hfic := hasCompactSupport_component (hV k).2.1 i
      have hfd : Differentiable ℝ (fun z => V k z i) := hfi.differentiable (by simp)
      have hA : ∫ x in Ω, c k i x * g x = ∫ x, V k x i * g x := by
        rw [show (∫ x, V k x i * g x) = ∫ x in Ω, V k x i * g x from
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hvi x hx]).symm]
        refine integral_congr_ae ?_
        filter_upwards [((hV k).memLp_component i).coeFn_toLp] with x hx
        simp only [hc_def, hx]
      have hC : ∫ x in Ω, d k x (i, j) * ψ x = ∫ x, jac (V k) x i j * ψ x := by
        rw [show (∫ x, jac (V k) x i j * ψ x) = ∫ x in Ω, jac (V k) x i j * ψ x from
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hψ0 x hx]).symm]
        refine integral_congr_ae ?_
        filter_upwards [hVae k] with x hx
        simp [hx]
      have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := (volume : Measure R3)) (f := fun z => V k z i) (g := ψ) (v := e)
        ((((hfi.continuous_fderiv (by simp)).clm_apply continuous_const).mul
          hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
        ((hfi.continuous.mul hgc).integrable_of_hasCompactSupport hgcs.mul_left)
        ((hfi.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
        (fun x _ => hfd x) (fun x _ => hψd x)
      rw [hinnerU, hinnerD, hA, hC]
      exact hIBP
    have hL : Tendsto (fun k => ⟪c k i, G⟫_ℝ) atTop (𝓝 ⟪U i, G⟫_ℝ) :=
      (hU i).inner tendsto_const_nhds
    have hR' : Tendsto (fun k => -⟪d k, Ψ⟫_ℝ) atTop (𝓝 (-⟪D, Ψ⟫_ℝ)) :=
      (hlim.inner tendsto_const_nhds).neg
    have heq := tendsto_nhds_unique (hL.congr hk) hR'
    rw [hinnerU, hinnerD] at heq
    exact heq

/-- Each potential component is in `H¹₀(Ω)` (in the sense of `MemH10On`). -/
theorem memH10On_of_mem_h10Jac {R : ℝ} (hR : ∀ x ∈ Ω, ‖x‖ ≤ R) {D : L2M Ω}
    (hD : D ∈ h10Jac Ω) :
    ∃ u : Fin 3 → R3 → ℝ, (∀ i, MemH10On Ω (u i)) ∧
      ∀ i j, IsWeakPartialDerivOn Ω j (u i) (fun x => D x (i, j)) := by
  obtain ⟨u, φ, hφ, hu, hconv, hjconv, hweak⟩ := exists_h10_field_of_mem_h10Jac hR hD
  refine ⟨u, fun i => ⟨hu i, fun j x => D x (i, j), fun j => ⟨?_, hweak i j⟩,
    fun k x => φ k x i, fun k => (hφ k).isTestFunctionOn_component i, hconv i, fun j => hjconv i j⟩,
    hweak⟩
  have hm := (EuclideanSpace.proj (i, j) : E9 →L[ℝ] ℝ).comp_memLp' (Lp.memLp D)
  exact hm

/-- **Solenoidal–potential split with an `H¹₀` potential field.** On a bounded `Ω`, every
`h ∈ L²(Ω)` is `hˢ + dˢu` with `hˢ` weakly solenoidal and `u ∈ H¹₀(Ω; ℝ³)`: the matrix `D`
in the split is the weak Jacobian of `u`, and `‖D‖ ≤ 2 ‖h‖`. -/
theorem exists_solenoidal_h10_split {R : ℝ} (hR : ∀ x ∈ Ω, ‖x‖ ≤ R) (h : L2M Ω) :
    ∃ D ∈ h10Jac Ω, ∃ u : Fin 3 → R3 → ℝ, (∀ i, MemH10On Ω (u i)) ∧
      (∀ i j, IsWeakPartialDerivOn Ω j (u i) (fun x => D x (i, j))) ∧
      IsWeaklySolenoidal Ω (h - symL2 Ω D) ∧ ‖D‖ ≤ 2 * ‖h‖ := by
  obtain ⟨D, hD, hsol, -, hle⟩ := exists_solenoidal_potential_split h
  obtain ⟨u, hu, hweak⟩ := memH10On_of_mem_h10Jac hR hD
  exact ⟨D, hD, u, hu, hweak, hsol, hle⟩

end H10Field

end MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D
