/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawJ
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContractionRule

/-!
# The Two-Centre Contraction Rule of Eq. `(two)` (Qiu `sec:two`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`, "Here is the precise contraction rule". The real-axis identity
`TruncatedEvenLawReal.TwoSepIdentity` asks that the four-index sums
`Σ_{i,j,p,q} 𝓑(D(B_{-,i+p}) W⁻_i, K_{p,q} D(B_{+,j+q}) W⁺_j)` of the blocks, integrated over `v`
and summed over the dyadic scales, give `Q_g(α + x)`.

* `torusCoeff_trilinear` (T1): **Fourier coefficients of a product on the `2 + 2` torus**: for a
  continuous trilinear `τ`, the `(a, b)` coefficient of `x ↦ τ(f(x₁), Φ(x), g(x₂))` is
  `Σ_{i,j} τ(f̂_i, Φ̂_{(a-i, b-j)}, ĝ_j)`. With `f(A) = D(B_{-,a})(χ W⁻)(A)` and
  `g(B) = D(B_{+,b})(χ W⁺)(B)` (Qiu: "Lemma slab permits Fourier integration of the outer
  representatives in ordinary `L⁴` before applying these insertions") this is the step
  "the bilinear pairing gives `i + p = a` and `j + q = b`".

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open Complex Set Filter Topology MeasureTheory
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open StatMech.Ising.Scaling.ContractionRule
open scoped Real

/-! ## Halves of a point of `ℝ⁴` -/

/-- The first offset `A = (x₀, x₁)` of a point of `ℝ⁴`. -/
def fstHalf (x : Fin 4 → ℝ) : Fin 2 → ℝ := fun k => x (Fin.castAdd 2 k)

/-- The second offset `B = (x₂, x₃)` of a point of `ℝ⁴`. -/
def sndHalf (x : Fin 4 → ℝ) : Fin 2 → ℝ := fun k => x (Fin.natAdd 2 k)

theorem continuous_fstHalf : Continuous fstHalf :=
  continuous_pi fun k => continuous_apply (Fin.castAdd 2 k)

theorem continuous_sndHalf : Continuous sndHalf :=
  continuous_pi fun k => continuous_apply (Fin.natAdd 2 k)

theorem fstHalf_mem {c : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ cBox 4 c) : fstHalf x ∈ cBox 2 c :=
  ⟨fun k => hx.1 (Fin.castAdd 2 k), fun k => hx.2 (Fin.castAdd 2 k)⟩

theorem sndHalf_mem {c : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ cBox 4 c) : sndHalf x ∈ cBox 2 c :=
  ⟨fun k => hx.1 (Fin.natAdd 2 k), fun k => hx.2 (Fin.natAdd 2 k)⟩

theorem abs_lt_two_of_mem_cBox {k : ℕ} {c : ℝ} (hc : c < 2) {x : Fin k → ℝ} (hx : x ∈ cBox k c) :
    ∀ i, |x i| < 2 := fun i => by
  have h1 := hx.1 i; have h2 := hx.2 i
  simp only at h1 h2
  rw [abs_lt]; constructor <;> linarith

/-! ## Characters -/

theorem torusChar_mul {k : ℕ} (m m' : Fin k → ℤ) (x : Fin k → ℝ) :
    torusChar m x * torusChar m' x = torusChar (m + m') x := by
  unfold torusChar
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  push_cast
  ring

theorem torusChar_append (i j : Fin 2 → ℤ) (x : Fin 4 → ℝ) :
    torusChar i (fstHalf x) * torusChar j (sndHalf x) = torusChar (Fin.append i j) x := by
  unfold torusChar
  rw [← Complex.exp_add]
  congr 1
  rw [← mul_add]
  congr 1
  push_cast
  rw [Fin.sum_univ_add (fun k : Fin (2 + 2) => ((Fin.append i j k : ℤ) : ℂ) * (x k : ℂ))]
  simp only [Fin.append_left, Fin.append_right, fstHalf, sndHalf]

theorem append_sub (a b i j : Fin 2 → ℤ) :
    Fin.append a b + Fin.append (-i) (-j) = Fin.append (a - i) (b - j) := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Pi.add_apply, Fin.append_left, Pi.sub_apply, Pi.neg_apply]; ring
  · simp only [Pi.add_apply, Fin.append_right, Pi.sub_apply, Pi.neg_apply]; ring

theorem torusChar_split (a b i j : Fin 2 → ℤ) (x : Fin 4 → ℝ) :
    torusChar (Fin.append (a - i) (b - j)) x =
      torusChar (Fin.append a b) x * (torusChar (-i) (fstHalf x) * torusChar (-j) (sndHalf x)) := by
  rw [torusChar_append (-i) (-j), torusChar_mul, append_sub]

/-! ## T1: Fourier coefficients of a trilinear product -/

section Trilinear

variable {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

omit [NormedSpace ℂ G] [CompleteSpace G] in
theorem integrable_of_support_cBox {k : ℕ} {F : (Fin k → ℝ) → G} (hF : Continuous F) {c : ℝ}
    (hs : Function.support F ⊆ cBox k c) : Integrable F :=
  hF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs)

/-- The product, as a function on `ℝ⁴`. -/
noncomputable def triProd (τ : E →L[ℂ] G →L[ℂ] E' →L[ℂ] ℂ) (f : (Fin 2 → ℝ) → E)
    (Φ : (Fin 4 → ℝ) → G) (g : (Fin 2 → ℝ) → E') (x : Fin 4 → ℝ) : ℂ :=
  τ (f (fstHalf x)) (Φ x) (g (sndHalf x))

set_option maxSynthPendingDepth 3 in
/-- **T1: the Fourier coefficients of a product on the `2 + 2` torus.** For continuous `f, g`
on `ℝ²` and `Φ` on `ℝ⁴`, supported in the boxes `[-c, c]` (`c < 2`), with absolutely summable
coefficients of `f` and `g`, the `(a, b)` coefficient of `x ↦ τ(f(x₁), Φ(x), g(x₂))` is the sum
over `(i, j)` of `τ(f̂_i, Φ̂_{(a-i, b-j)}, ĝ_j)`. -/
theorem hasSum_torusCoeff_triProd (τ : E →L[ℂ] G →L[ℂ] E' →L[ℂ] ℂ)
    {f : (Fin 2 → ℝ) → E} {g : (Fin 2 → ℝ) → E'} {Φ : (Fin 4 → ℝ) → G}
    (hf : Continuous f) (hg : Continuous g) (hΦ : Continuous Φ) {c : ℝ} (hc : c < 2)
    (hfs : Function.support f ⊆ cBox 2 c) (hgs : Function.support g ⊆ cBox 2 c)
    (hΦs : Function.support Φ ⊆ cBox 4 c)
    (hfsum : Summable fun i => ‖torusCoeff f i‖) (hgsum : Summable fun j => ‖torusCoeff g j‖)
    (a b : Fin 2 → ℤ) :
    HasSum (fun ij : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
        τ (torusCoeff f ij.1) (torusCoeff Φ (Fin.append (a - ij.1) (b - ij.2)))
          (torusCoeff g ij.2))
      (torusCoeff (triProd τ f Φ g) (Fin.append a b)) := by
  set n : Fin 4 → ℤ := Fin.append a b with hn
  -- the summands of the expanded integrand
  set T : (Fin 2 → ℤ) × (Fin 2 → ℤ) → (Fin 4 → ℝ) → ℂ := fun ij x =>
    torusChar (Fin.append (a - ij.1) (b - ij.2)) x *
      τ (torusCoeff f ij.1) (Φ x) (torusCoeff g ij.2) with hT
  -- pointwise expansion
  have hpt : ∀ x, HasSum (fun ij => T ij x) (torusChar n x * triProd τ f Φ g x) := by
    intro x
    by_cases hx : x ∈ cBox 4 c
    · have h1 := hasSum_torusCoeff hf hc hfs hfsum (abs_lt_two_of_mem_cBox hc (fstHalf_mem hx))
      have h2 := hasSum_torusCoeff hg hc hgs hgsum (abs_lt_two_of_mem_cBox hc (sndHalf_mem hx))
      set β : E →L[ℂ] E' →L[ℂ] ℂ := τ.flip (Φ x)
      set e : (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℂ := fun ij =>
        β (torusChar (-ij.1) (fstHalf x) • torusCoeff f ij.1)
          (torusChar (-ij.2) (sndHalf x) • torusCoeff g ij.2) with he
      have hnorm : ∀ ij, ‖e ij‖ ≤ ‖β‖ * (‖torusCoeff f ij.1‖ * ‖torusCoeff g ij.2‖) := by
        intro ij
        refine (β.le_opNorm₂ _ _).trans_eq ?_
        simp only [norm_smul, norm_torusChar, one_mul]; ring
      have hsum : Summable e :=
        Summable.of_norm_bounded ((hfsum.mul_of_nonneg hgsum (fun _ => norm_nonneg _)
          (fun _ => norm_nonneg _)).mul_left ‖β‖) hnorm
      have hfib : ∀ i, HasSum (fun j => e (i, j))
          (β (torusChar (-i) (fstHalf x) • torusCoeff f i) (g (sndHalf x))) :=
        fun i => (β (torusChar (-i) (fstHalf x) • torusCoeff f i)).hasSum h2
      have hval : HasSum (fun i => β (torusChar (-i) (fstHalf x) • torusCoeff f i)
          (g (sndHalf x))) (β (f (fstHalf x)) (g (sndHalf x))) :=
        (β.flip (g (sndHalf x))).hasSum h1
      have hE : HasSum e (β (f (fstHalf x)) (g (sndHalf x))) := by
        have := hsum.hasSum.prod_fiberwise hfib
        rw [hval.unique this]
        exact hsum.hasSum
      have hE' := hE.mul_left (torusChar n x)
      convert hE' using 1
      · funext ij
        simp only [hT, he, β, map_smul, ContinuousLinearMap.flip_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [torusChar_split]
        ring
      · rfl
    · have hΦ0 : Φ x = 0 := by by_contra h; exact hx (hΦs h)
      simp only [hT, triProd, hΦ0, map_zero, zero_apply, mul_zero]
      exact hasSum_zero
  -- integrability of the summands and of their norms
  have hTc : ∀ ij, Continuous (T ij) := fun ij =>
    (continuous_torusChar _).mul ((τ (torusCoeff f ij.1)).continuous.comp hΦ |>.clm_apply
      continuous_const)
  have hTs : ∀ ij, Function.support (T ij) ⊆ cBox 4 c := by
    intro ij x hx
    by_contra h
    apply hx
    have hΦ0 : Φ x = 0 := by by_contra h'; exact h (hΦs h')
    simp only [hT, hΦ0, map_zero, zero_apply, mul_zero]
  have hTi : ∀ ij, Integrable (T ij) := fun ij => integrable_of_support_cBox (hTc ij) (hTs ij)
  have hΦi : Integrable (fun x => ‖Φ x‖) :=
    (integrable_of_support_cBox hΦ hΦs).norm
  have hTn : ∀ ij, ∫ x, ‖T ij x‖ ≤
      ‖τ‖ * (‖torusCoeff f ij.1‖ * ‖torusCoeff g ij.2‖) * ∫ x, ‖Φ x‖ := by
    intro ij
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
      (hΦi.const_mul _) (Eventually.of_forall fun x => ?_)
    simp only [hT, norm_mul, norm_torusChar, one_mul]
    calc ‖τ (torusCoeff f ij.1) (Φ x) (torusCoeff g ij.2)‖
        ≤ ‖τ (torusCoeff f ij.1) (Φ x)‖ * ‖torusCoeff g ij.2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖τ (torusCoeff f ij.1)‖ * ‖Φ x‖ * ‖torusCoeff g ij.2‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖τ‖ * ‖torusCoeff f ij.1‖ * ‖Φ x‖ * ‖torusCoeff g ij.2‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring
  have hsumint : Summable fun ij => ∫ x, ‖T ij x‖ :=
    Summable.of_nonneg_of_le (fun ij => integral_nonneg fun x => norm_nonneg _) hTn
      (((hfsum.mul_of_nonneg hgsum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left
        ‖τ‖).mul_right _)
  have hmain := hasSum_integral_of_summable_integral_norm hTi hsumint
  have hlim : ∫ x, ∑' ij, T ij x = ∫ x, torusChar n x • triProd τ f Φ g x :=
    integral_congr_ae (Eventually.of_forall fun x => (hpt x).tsum_eq)
  rw [hlim] at hmain
  have hfin := hmain.const_smul (((4 : ℝ) ^ 4)⁻¹ : ℝ)
  rw [← torusCoeff] at hfin
  convert hfin using 1
  funext ij
  -- one summand: the CLM `Φ ↦ τ f̂_i Φ ĝ_j` passes through the integral
  set γ : G →L[ℂ] ℂ := (τ (torusCoeff f ij.1)).flip (torusCoeff g ij.2)
  set m : Fin 4 → ℤ := Fin.append (a - ij.1) (b - ij.2)
  have hi : Integrable fun x => torusChar m x • Φ x :=
    integrable_of_support_cBox ((continuous_torusChar m).smul hΦ) (fun x hx => hΦs (by
      intro h0; apply hx; simp [h0]))
  have hγ : ∫ x, T ij x = γ (∫ x, torusChar m x • Φ x) := by
    rw [← γ.integral_comp_comm hi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hT, γ, map_smul, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rfl
  rw [hγ, ← ContinuousLinearMap.map_smul_of_tower γ]
  rfl

end Trilinear

/-! ## T2: the four-index block sum at fixed `v` is a diagonal integral -/

section Contraction

open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.KernelSum
open StatMech.Ising.Scaling.TruncatedEvenLawReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The trilinear form across the two slabs, `(w, T, w') ↦ 𝓑(w, T (U w'))`: `T` is the offset
kernel and `U` the tangential shift `U(v)` of Qiu's eq. `(kernel)`. -/
noncomputable def slabForm (B : E →L[ℂ] E →L[ℂ] ℂ) (U : E →L[ℂ] E) :
    E →L[ℂ] (E →L[ℂ] E) →L[ℂ] E →L[ℂ] ℂ :=
  (ContinuousLinearMap.compL ℂ (E →L[ℂ] E) (E →L[ℂ] ℂ) (E →L[ℂ] ℂ)
    ((ContinuousLinearMap.compL ℂ E E ℂ).flip U)).comp ((ContinuousLinearMap.compL ℂ E E ℂ).comp B)

omit [CompleteSpace E] in
theorem slabForm_apply (B : E →L[ℂ] E →L[ℂ] ℂ) (U : E →L[ℂ] E) (w : E) (T : E →L[ℂ] E)
    (w' : E) : slabForm B U w T w' = B w (T (U w')) := rfl

/-- **Qiu's pairing at offsets** `H_{a,b}(A, B) = 𝓑(E⁻_a(A), F(A, B) U E⁺_b(B))`, where
`E⁻_a(A)` is the slab action of the block `B_{-,a}` on the cut-off left edge vector at offset `A`
(and `E⁺_b` the same on the right), and `F` the offset kernel function. -/
noncomputable def pairFn (B : E →L[ℂ] E →L[ℂ] ℂ) (U : E →L[ℂ] E)
    (Em Ep : (Fin 2 → ℤ) → (Fin 2 → ℝ) → E) (F : (Fin 4 → ℝ) → E →L[ℂ] E)
    (a b : Fin 2 → ℤ) : (Fin 4 → ℝ) → ℂ :=
  triProd (slabForm B U) (Em a) F (Ep b)

/-- Reindexing `((a, b), (i, j)) ↦ ((i, j), (a - i, b - j))` of the four-index sum. -/
def resumEquiv : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) × ((Fin 2 → ℤ) × (Fin 2 → ℤ)) ≃ Idx where
  toFun x := ((x.2.1, x.2.2), (x.1.1 - x.2.1, x.1.2 - x.2.2))
  invFun y := ((y.1.1 + y.2.1, y.1.2 + y.2.2), (y.1.1, y.1.2))
  left_inv x := by simp
  right_inv y := by simp

/-- **T2a: the four-index block sum, regrouped by block indices.** If the edge vectors are the
Fourier coefficients of the slab actions on the cut-off edge vectors,
`a_{ip} = (E⁻_{i+p})^_i`, `b_{jq} = (E⁺_{j+q})^_j`, and the kernel coefficients are those of
`F` followed by `U`, then the absolutely summable four-index sum at fixed `(z, v)` is the sum over
block indices `(a, b)` of the `(a, b)` coefficient of Qiu's pairing `H_{a,b}`. -/
theorem hasSum_torusCoeff_pairFn (B : E →L[ℂ] E →L[ℂ] ℂ) (U : E →L[ℂ] E)
    {Em Ep : (Fin 2 → ℤ) → (Fin 2 → ℝ) → E} {F : (Fin 4 → ℝ) → E →L[ℂ] E}
    (hEm : ∀ a, Continuous (Em a)) (hEp : ∀ b, Continuous (Ep b)) (hF : Continuous F)
    {c : ℝ} (hc : c < 2) (hEms : ∀ a, Function.support (Em a) ⊆ cBox 2 c)
    (hEps : ∀ b, Function.support (Ep b) ⊆ cBox 2 c) (hFs : Function.support F ⊆ cBox 4 c)
    (hEmsum : ∀ a, Summable fun i => ‖torusCoeff (Em a) i‖)
    (hEpsum : ∀ b, Summable fun j => ‖torusCoeff (Ep b) j‖)
    {ea eb : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E}
    (hea : ∀ i p, ea i p = torusCoeff (Em (i + p)) i)
    (heb : ∀ j q, eb j q = torusCoeff (Ep (j + q)) j)
    {K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E} {z : ℂ} {v : ℝ}
    (hK : ∀ n, K n z v = (torusCoeff F n).comp U)
    (hsum : Summable fun x : Idx => term B (constEdge ea) (constEdge eb) K x z v) :
    HasSum (fun ab : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
        torusCoeff (pairFn B U Em Ep F ab.1 ab.2) (Fin.append ab.1 ab.2))
      (∑' x : Idx, term B (constEdge ea) (constEdge eb) K x z v) := by
  have hs : Summable ((fun x : Idx => term B (constEdge ea) (constEdge eb) K x z v) ∘
      resumEquiv) := (resumEquiv.summable_iff).2 hsum
  rw [← resumEquiv.tsum_eq]
  refine hs.hasSum.prod_fiberwise fun ab => ?_
  have h := hasSum_torusCoeff_triProd (slabForm B U) (hEm ab.1) (hEp ab.2) hF hc (hEms ab.1)
    (hEps ab.2) hFs (hEmsum ab.1) (hEpsum ab.2) ab.1 ab.2
  convert h using 1
  · funext ij
    simp only [Function.comp_apply, resumEquiv, Equiv.coe_fn_mk, term, constEdge, hK, hea, heb,
      add_sub_cancel, ContinuousLinearMap.comp_apply, slabForm_apply]
  · rfl

/-- **T2: the contraction rule at fixed `v`** (Qiu: "Fourier inversion in the first two
variables thus converges absolutely and uniformly, including on the diagonal. It gives
`∫ S(A',B',A',B') dν dν = Σ_{a,b} T̂_{a,b}(a,b)`"). If moreover Qiu's pairing is the smeared
two-centre function, `H_{a,b}(x) = ∫ ρ(y) e_{a,b}(y) S(x, y) dy` (the middle labels smeared
with the phases `e_{a,b}` of the blocks, eq. `(block)`), with `S` jointly continuous, supported
in the box in `x`, with uniformly summable coefficients, then the four-index sum is the diagonal
integral `∫ ρ(y) S(y, y) dy`. -/
theorem tsum_term_eq_diag (B : E →L[ℂ] E →L[ℂ] ℂ) (U : E →L[ℂ] E)
    {Em Ep : (Fin 2 → ℤ) → (Fin 2 → ℝ) → E} {F : (Fin 4 → ℝ) → E →L[ℂ] E}
    (hEm : ∀ a, Continuous (Em a)) (hEp : ∀ b, Continuous (Ep b)) (hF : Continuous F)
    {c : ℝ} (hc : c < 2) (hEms : ∀ a, Function.support (Em a) ⊆ cBox 2 c)
    (hEps : ∀ b, Function.support (Ep b) ⊆ cBox 2 c) (hFs : Function.support F ⊆ cBox 4 c)
    (hEmsum : ∀ a, Summable fun i => ‖torusCoeff (Em a) i‖)
    (hEpsum : ∀ b, Summable fun j => ‖torusCoeff (Ep b) j‖)
    {ea eb : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E}
    (hea : ∀ i p, ea i p = torusCoeff (Em (i + p)) i)
    (heb : ∀ j q, eb j q = torusCoeff (Ep (j + q)) j)
    {K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E} {z : ℂ} {v : ℝ}
    (hK : ∀ n, K n z v = (torusCoeff F n).comp U)
    (hsum : Summable fun x : Idx => term B (constEdge ea) (constEdge eb) K x z v)
    {ρ : (Fin 4 → ℝ) → ℂ} (hρ : Continuous ρ) (hρs : Function.support ρ ⊆ cBox 4 c)
    {S : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ} (hS : Continuous (Function.uncurry S))
    (hSs : ∀ y, Function.support (fun x => S x y) ⊆ cBox 4 c)
    {w : (Fin 4 → ℤ) → ℝ} (hw : Summable w)
    (hbound : ∀ y n, ‖torusCoeff (fun x => S x y) n‖ ≤ w n)
    (hrep : ∀ a b x, pairFn B U Em Ep F a b x =
      ∫ y, (ρ y * torusChar (-(Fin.append a b)) y) • S x y) :
    ∑' x : Idx, term B (constEdge ea) (constEdge eb) K x z v = ∫ y, ρ y • S y y := by
  have h1 := hasSum_torusCoeff_pairFn B U hEm hEp hF hc hEms hEps hFs hEmsum hEpsum hea heb hK
    hsum
  have h2 := diag_hasSum hS hc hSs hρ hρs hw hbound
  have h3 := ((Fin.appendEquiv 2 2).hasSum_iff).2 h2
  refine h1.unique ?_
  convert h3 using 1
  funext ab
  simp only [Function.comp_apply]
  congr 1
  funext x
  exact hrep ab.1 ab.2 x

end Contraction

/-! ## T3: the `v`-integral and the offset change of variables -/

section Shift

/-- **T3: the `v`-integral of the diagonal integrals** (Qiu: "change variables by
`u = v + h(B_y - A_y)` ... Thus the real expression is an average of common translations of the
desired configuration with `du = dv`. Only `R/4 < v < 3R` occurs"). If on the support of the
probability density `ρ` of the offsets the diagonal value at `v` is a profile `φ` read at the
shifted variable `u = v + sh(y)`, with `|sh| ≤ R/4` there and `φ` supported in `[R/2, 2R]`, then
`∫_{R/4}^{3R} ∫ ρ(y) D(v, y) dy dv = ∫ φ(u) du`. -/
theorem setIntegral_diag_eq {R : ℝ} (hR : 0 < R) {ρ : (Fin 4 → ℝ) → ℂ} (hρ : Continuous ρ)
    {c : ℝ} (hρs : Function.support ρ ⊆ cBox 4 c) (hρ1 : ∫ y, ρ y = 1)
    {sh : (Fin 4 → ℝ) → ℝ} (hsh : Continuous sh) (hshb : ∀ y, ρ y ≠ 0 → |sh y| ≤ R / 4)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφs : Function.support φ ⊆ Icc (R / 2) (2 * R))
    {D : ℝ → (Fin 4 → ℝ) → ℂ}
    (hD : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y, ρ y ≠ 0 → D v y = φ (v + sh y)) :
    ∫ v in Icc (R / 4) (3 * R), ∫ y, ρ y * D v y = ∫ u, φ u := by
  set f : ℝ × (Fin 4 → ℝ) → ℂ := fun p => ρ p.2 * φ (p.1 + sh p.2) with hf
  have hfc : Continuous f :=
    (hρ.comp continuous_snd).mul (hφ.comp (continuous_fst.add (hsh.comp continuous_snd)))
  have hfs : Function.support f ⊆ Icc (-(3 * R)) (3 * R) ×ˢ cBox 4 c := by
    intro p hp
    have h1 : ρ p.2 ≠ 0 := fun h => hp (by simp [hf, h])
    have h2 : φ (p.1 + sh p.2) ≠ 0 := fun h => hp (by simp [hf, h])
    obtain ⟨hl, hu⟩ := hφs h2
    have hb := abs_le.1 (hshb _ h1)
    exact ⟨⟨by linarith, by linarith⟩, hρs h1⟩
  have hfi : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc) hfs)
  -- replace the diagonal values by the profile
  have e1 : ∫ v in Icc (R / 4) (3 * R), ∫ y, ρ y * D v y =
      ∫ v in Icc (R / 4) (3 * R), ∫ y, f (v, y) := by
    refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases h : ρ y = 0
    · simp [hf, h]
    · simp only [hf]; rw [hD v hv y h]
  -- Fubini
  have e2 : ∫ v in Icc (R / 4) (3 * R), ∫ y, f (v, y) =
      ∫ y, ∫ v in Icc (R / 4) (3 * R), f (v, y) :=
    integral_integral_swap (hfi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
  -- the inner `v`-integral covers the support of the translated profile
  have e3 : ∀ y, ∫ v in Icc (R / 4) (3 * R), f (v, y) = ρ y * ∫ u, φ u := by
    intro y
    by_cases h : ρ y = 0
    · simp [hf, h]
    have hb := abs_le.1 (hshb _ h)
    simp only [hf]
    rw [integral_const_mul]
    congr 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => ?_)]
    · exact integral_add_right_eq_self (fun u => φ u) (sh y)
    · by_contra h2
      obtain ⟨hl, hu⟩ := hφs h2
      exact hv ⟨by linarith, by linarith⟩
  rw [e1, e2, integral_congr_ae (Eventually.of_forall e3), integral_mul_const, hρ1, one_mul]

end Shift

/-! ## T4: the dyadic partition of unity -/

section Dyadic

/-- **T4: summing the dyadic blocks** (Qiu: "Take a smooth dyadic partition of unity
`Σ_{R ∈ 2^ℤ} η(u/R) = 1` on `u > 0`"). For a nonnegative continuous `η₀`, vanishing on
`t ≤ 0`, with `Σ_j η₀(u/2^j) = 1` for `u > 0`, and `ψ` integrable on `u > 0`, the integrals
`∫ η₀(u/2^j) ψ(u) du` sum to `∫_{u > 0} ψ`. -/
theorem hasSum_dyadic {η₀ : ℝ → ℝ} (hηc : Continuous η₀) (hη0 : ∀ t, 0 ≤ η₀ t)
    (hηs : ∀ t, η₀ t ≠ 0 → 0 < t) (hηpu : ∀ u, 0 < u → HasSum (fun j : ℤ => η₀ (u / 2 ^ j)) 1)
    {ψ : ℝ → ℂ} (hψ : IntegrableOn ψ (Ioi 0)) :
    HasSum (fun j : ℤ => ∫ u, (η₀ (u / 2 ^ j) : ℂ) * ψ u) (∫ u in Ioi 0, ψ u) := by
  set F : ℤ → ℝ → ℂ := fun j u => (η₀ (u / 2 ^ j) : ℂ) * ψ u with hF
  have hF0 : ∀ j u, u ≤ 0 → F j u = 0 := by
    intro j u hu
    have : η₀ (u / 2 ^ j) = 0 := by
      by_contra h
      have := hηs _ h
      have h2 : u / 2 ^ j ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu (zpow_pos two_pos j).le
      linarith
    simp [hF, this]
  have hη0' : ∀ (j : ℤ) u, u ≤ 0 → η₀ (u / 2 ^ j) = 0 := by
    intro j u hu
    by_contra h
    have := hηs _ h
    have h2 : u / 2 ^ j ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu (zpow_pos two_pos j).le
    linarith
  have hsum1 : ∀ (s : Finset ℤ) u, ∑ j ∈ s, η₀ (u / 2 ^ j) ≤ 1 := by
    intro s u
    by_cases hu : 0 < u
    · exact sum_le_hasSum s (fun j _ => hη0 _) (hηpu u hu)
    · rw [Finset.sum_eq_zero fun j _ => hη0' j u (not_lt.1 hu)]; norm_num
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hmeas : ∀ j, AEStronglyMeasurable (F j) μ := fun j =>
    ((Complex.continuous_ofReal.comp (hηc.comp (continuous_id.div_const _))).aestronglyMeasurable
      ).mul hψ.aestronglyMeasurable
  have hnF : ∀ j u, ‖F j u‖ = η₀ (u / 2 ^ j) * ‖ψ u‖ := by
    intro j u
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη0 _)]
  have hFi : ∀ j, Integrable (F j) μ := by
    intro j
    refine hψ.norm.mono' (hmeas j) (Eventually.of_forall fun u => ?_)
    rw [hnF]
    have := hsum1 {j} u
    simp only [Finset.sum_singleton] at this
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hsumint : Summable fun j => ∫ u, ‖F j u‖ ∂μ := by
    refine summable_of_sum_le (fun j => integral_nonneg fun u => norm_nonneg _) (c := ∫ u, ‖ψ u‖ ∂μ)
      fun s => ?_
    rw [← integral_finsetSum s fun j _ => (hFi j).norm]
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => Finset.sum_nonneg fun j _ =>
      norm_nonneg _) hψ.norm (Eventually.of_forall fun u => ?_)
    simp only [hnF, ← Finset.sum_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hsum1 s u)
  have hmain := hasSum_integral_of_summable_integral_norm hFi hsumint
  have hlim : ∫ u, ∑' j, F j u ∂μ = ∫ u in Ioi 0, ψ u := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := ((Complex.ofRealCLM.hasSum (hηpu u hu)).mul_right (ψ u))
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
    exact h.tsum_eq
  rw [hlim] at hmain
  convert hmain using 1
  funext j
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => hF0 j u (not_lt.1 hu))).symm

end Dyadic

/-! ## Qiu's kernel with the tangential shift -/

section QiuU

open StatMech.Ising.Scaling.KernelWiring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Qiu's kernel with the tangential shift** (eq. `(kernel)`, `TruncatedEvenLawJ.qiuKernelU`,
#1217): its coefficients are those of the offset kernel function followed by `U(v)`, the `hK`
shape of `tsum_term_eq_diag` and `blockFn_eq_integral` with `F v = qiuKernelFn … z v`. `U(v)` does
not depend on the offsets, so it factors out of the torus coefficients. -/
theorem qiuKernelU_eq (Φ : ℂ → H →L[ℂ] H) (χ : (Fin 4 → ℝ) → ℂ) (η : ℝ → ℂ) (σ m h R : ℝ)
    (U : ℝ → H →L[ℂ] H) (n : Fin 4 → ℤ) (z : ℂ) (v : ℝ) :
    TruncatedEvenLawJ.qiuKernelU Φ χ η σ m h R U n z v =
      (torusCoeff (qiuKernelFn Φ χ η σ m h R z v) n).comp (U v) := rfl

end QiuU

/-! ## Assembly: one dyadic block, then `TwoSepIdentity` -/

section Assembly

open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.KernelSum
open StatMech.Ising.Scaling.TruncatedEvenLawReal StatMech.Ising.Scaling.KernelWiring
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.ReflectionSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **One dyadic block on the real axis** (T2 at every `v`, then T3): the block of scale `R`
with the limit edges is `∫ φ(u) du`, where `φ` is the profile of the diagonal values. -/
theorem blockFn_eq_integral (B : E →L[ℂ] E →L[ℂ] ℂ) {R : ℝ} (hR : 0 < R) {x : ℝ}
    {U : ℝ → E →L[ℂ] E} {Em Ep : (Fin 2 → ℤ) → (Fin 2 → ℝ) → E}
    {F : ℝ → (Fin 4 → ℝ) → E →L[ℂ] E}
    (hEm : ∀ a, Continuous (Em a)) (hEp : ∀ b, Continuous (Ep b))
    (hF : ∀ v ∈ Icc (R / 4) (3 * R), Continuous (F v))
    {c : ℝ} (hc : c < 2) (hEms : ∀ a, Function.support (Em a) ⊆ cBox 2 c)
    (hEps : ∀ b, Function.support (Ep b) ⊆ cBox 2 c)
    (hFs : ∀ v ∈ Icc (R / 4) (3 * R), Function.support (F v) ⊆ cBox 4 c)
    (hEmsum : ∀ a, Summable fun i => ‖torusCoeff (Em a) i‖)
    (hEpsum : ∀ b, Summable fun j => ‖torusCoeff (Ep b) j‖)
    {ea eb : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E}
    (hea : ∀ i p, ea i p = torusCoeff (Em (i + p)) i)
    (heb : ∀ j q, eb j q = torusCoeff (Ep (j + q)) j)
    {K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E}
    (hK : ∀ v ∈ Icc (R / 4) (3 * R), ∀ n, K n x v = (torusCoeff (F v) n).comp (U v))
    (hsum : ∀ v ∈ Icc (R / 4) (3 * R),
      Summable fun y : Idx => term B (constEdge ea) (constEdge eb) K y x v)
    {ρ : (Fin 4 → ℝ) → ℂ} (hρ : Continuous ρ) (hρs : Function.support ρ ⊆ cBox 4 c)
    (hρ1 : ∫ y, ρ y = 1)
    {S : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ}
    (hS : ∀ v ∈ Icc (R / 4) (3 * R), Continuous (Function.uncurry (S v)))
    (hSs : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y, Function.support (fun x' => S v x' y) ⊆ cBox 4 c)
    {w : ℝ → (Fin 4 → ℤ) → ℝ} (hw : ∀ v ∈ Icc (R / 4) (3 * R), Summable (w v))
    (hbound : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y n, ‖torusCoeff (fun x' => S v x' y) n‖ ≤ w v n)
    (hrep : ∀ v ∈ Icc (R / 4) (3 * R), ∀ a b x', pairFn B (U v) Em Ep (F v) a b x' =
      ∫ y, (ρ y * torusChar (-(Fin.append a b)) y) • S v x' y)
    {sh : (Fin 4 → ℝ) → ℝ} (hsh : Continuous sh) (hshb : ∀ y, ρ y ≠ 0 → |sh y| ≤ R / 4)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφs : Function.support φ ⊆ Icc (R / 2) (2 * R))
    (hdiag : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y, ρ y ≠ 0 → S v y y = φ (v + sh y)) :
    blockFn B (constEdge ea) (constEdge eb) K R x = ∫ u, φ u := by
  unfold blockFn
  rw [setIntegral_congr_fun measurableSet_Icc fun v hv =>
    tsum_term_eq_diag B (U v) hEm hEp (hF v hv) hc hEms hEps (hFs v hv) hEmsum hEpsum hea heb
      (hK v hv) (hsum v hv) hρ hρs (hS v hv) (hSs v hv) (hw v hv) (hbound v hv) (hrep v hv)]
  simp only [smul_eq_mul]
  exact setIntegral_diag_eq hR hρ hρs hρ1 hsh hshb hφ hφs (D := fun v y => S v y y) hdiag

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- **`TwoSepIdentity` from the dyadic blocks** (T4): if the block of every dyadic scale `2^j`
is `∫ η₀(u/2^j) ψ(u) du` (`blockFn_eq_integral` with `φ = η₀(·/2^j) ψ`), the dyadic pieces
`η₀(·/2^j)` form a partition of unity on `u > 0`, and `Q(α + x) = ∫_{u > 0} ψ` (Qiu's eq. `(qg)`
after `u = r sin z`, `b_z(u) du = g(log u - log sin z) du/u`), then `TwoSepIdentity` holds. -/
theorem twoSepIdentity_of_blocks {Q : ℝ → ℂ} {α x : ℝ}
    {B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ} {Sm Sp : ℤ → TruncBlocks Θ hΘ V}
    {Wm Wp : ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V}
    {K : ℤ → (Fin 4 → ℤ) → ℂ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V}
    {η₀ : ℝ → ℝ} (hηc : Continuous η₀) (hη0 : ∀ t, 0 ≤ η₀ t)
    (hηs : ∀ t, η₀ t ≠ 0 → 0 < t) (hηpu : ∀ u, 0 < u → HasSum (fun j : ℤ => η₀ (u / 2 ^ j)) 1)
    {ψ : ℝ → ℂ} (hψ : IntegrableOn ψ (Ioi 0))
    (hblock : ∀ j : ℤ, blockFn B (constEdge (edgeLim (Sm j) (Wm j) x))
      (constEdge (edgeLim (Sp j) (Wp j) x)) (K j) ((2 : ℝ) ^ j) x =
        ∫ u, (η₀ (u / 2 ^ j) : ℂ) * ψ u)
    (hQ : Q (α + x) = ∫ u in Ioi 0, ψ u) :
    TwoSepIdentity Q α x B Sm Sp Wm Wp K := by
  unfold TwoSepIdentity
  simp_rw [hblock]
  rw [hQ]
  exact (hasSum_dyadic hηc hη0 hηs hηpu hψ).tsum_eq

end Assembly

end StatMech.Ising.Scaling.Law.TwoSep
