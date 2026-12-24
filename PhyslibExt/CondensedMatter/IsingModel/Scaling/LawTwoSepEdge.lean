/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSep
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawL4Rep

/-!
# The Edge Fourier Representation of `TwoSepIdentity` (rung TS2)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: "Lemma slab permits Fourier integration of the outer representatives in
ordinary `L⁴`". The limit edge vectors of eq. `(two)` are `a_{ip}(x) = D(B_{i+p}) W_i(x)` with the
untruncated slab action `D(B_n)` (`TruncatedEvenLawReal.edgeLim`). This file proves the input
`hea`/`heb` of `LawTwoSep.blockFn_eq_integral`: these edges are the torus Fourier coefficients of
one function per block,

  `edgeLim S Wc x i p = torusCoeff (Em (i + p)) i`,  `Em n y = [B_n · (χ u)(y) ∘ τ_n]`,

when the coefficients `Wc q x` are the offset coefficients of the classes of an `L⁴`-valued
continuous family `u` (the shape of `LawL4.exists_rep_offsetCoeff`) and the blocks are in `L⁴`.

* `ins4 b τ : L⁴ →L[ℂ] L²`, `f ↦ b · (f ∘ τ)` (Hölder `(4, 4, 2)`), and `ins4_mem` (it maps the
  `L⁴` part of a closed `V` into `V`, as the limit of the truncated insertions);
* `Dlim_coe_eq`: **the untruncated slab action on an `L⁴` vector is the class of the product**
  `D(B_n)[f] = [B_n · (f ∘ τ_n)]`;
* `edgeLim_eq_torusCoeff`: the representation `hea`, with `continuous_edgeFn`,
  `support_edgeFn_subset` and `summable_norm_torusCoeff_edgeFn` (the regularity hypotheses
  `hEm`, `hEms`, `hEmsum` of `blockFn_eq_integral`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open Filter Topology UniformSpace MeasureTheory ENNReal Complex Set
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.TruncatedLawCost
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.TruncatedEvenLawReal
open StatMech.Ising.Scaling.LawL4 StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.RealAxisPairing StatMech.Ising.Scaling.TruncatedEvenLawPolar
open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.KernelSum
open scoped Real

/-! ## The `L⁴` insertion -/

section Ins4

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

attribute [local instance] holderTriple_four_four_two

/-- The insertion `f ↦ b · (f ∘ τ)` from `L⁴` to `L²`, for `b ∈ L⁴` (Hölder `(4, 4, 2)`). -/
noncomputable def ins4 (b : Lp ℂ 4 μ) (τ : Ω → Ω) (hτ : MeasurePreserving τ μ μ) :
    Lp ℂ 4 μ →L[ℂ] Lp ℂ 2 μ :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL μ 4 4 2 b).comp
    (Lp.compMeasurePreservingₗᵢ ℂ τ hτ).toContinuousLinearMap

theorem coeFn_ins4 (b : Lp ℂ 4 μ) (τ : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (f : Lp ℂ 4 μ) : (ins4 b τ hτ f : Ω → ℂ) =ᵐ[μ] fun ω => b ω * f (τ ω) := by
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) b
    (Lp.compMeasurePreserving τ hτ f)
  have h2 := Lp.coeFn_compMeasurePreserving f hτ
  change (ContinuousLinearMap.mul ℂ ℂ).holder 2 b (Lp.compMeasurePreserving τ hτ f) =ᵐ[μ] _
  filter_upwards [h1, h2] with ω h1 h2
  rw [h1, h2]
  simp

end Ins4

/-! ## The untruncated slab action on `L⁴` vectors -/

section Dlim

theorem norm_sub_truncC_le {L : ℕ} (z : ℂ) :
    ‖z - truncC (lev L) z‖ ≤ ‖if lev L < ‖z‖ then z else 0‖ := by
  split_ifs with h
  · unfold truncC
    have hL := lev_pos L
    have hm : max (lev L) ‖z‖ = ‖z‖ := max_eq_right h.le
    rw [hm]
    have hz : 0 < ‖z‖ := hL.trans h
    have : z - z * ((lev L / ‖z‖ : ℝ) : ℂ) = z * ((1 - lev L / ‖z‖ : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 0 ≤ 1 - lev L / ‖z‖ := by
      rw [sub_nonneg, div_le_one hz]; exact h.le
    have h2 : 1 - lev L / ‖z‖ ≤ 1 := by
      have : 0 ≤ lev L / ‖z‖ := div_nonneg hL.le hz.le
      linarith
    rw [abs_of_nonneg h1]
    exact mul_le_of_le_one_right (norm_nonneg _) h2
  · rw [truncC_of_le (lev_pos L) (not_lt.1 h), sub_self, norm_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

omit [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)] in
/-- The truncated insertions of a block in `L⁴` converge in `L²` to the `L⁴` insertion. -/
theorem tendsto_insertion_trunc (S : TruncBlocks Θ hΘ V) (n : ℤ × ℤ) {b : Lp ℂ 4 μ}
    (hb : S.B n =ᵐ[μ] b) (f : Lp ℂ 4 μ) :
    Tendsto (fun L => insertion (truncLp (S.B n) (S.hB n) L) (S.τ n) (S.hτ n) (incl42 f))
      atTop (𝓝 (ins4 b (S.τ n) (S.hτ n) f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hf := (coeFn_incl42 f)
  have hfτ : (fun ω => (incl42 f : Ω → ℂ) (S.τ n ω)) =ᵐ[μ] fun ω => f (S.τ n ω) :=
    (S.hτ n).quasiMeasurePreserving.ae_eq_comp hf
  have hg : AEStronglyMeasurable (fun ω => (incl42 f : Ω → ℂ) (S.τ n ω)) μ :=
    (Lp.aestronglyMeasurable _).comp_measurePreserving (S.hτ n)
  have hbτ : (fun ω => S.B n ω * (incl42 f : Ω → ℂ) (S.τ n ω)) =ᵐ[μ]
      (ins4 b (S.τ n) (S.hτ n) f : Ω → ℂ) := by
    filter_upwards [hb, hfτ, coeFn_ins4 b (S.τ n) (S.hτ n) f] with ω h1 h2 h3
    rw [h1, h2, h3]
  have hBW : MemLp (fun ω => S.B n ω * (incl42 f : Ω → ℂ) (S.τ n ω)) 2 μ :=
    (Lp.memLp _).ae_eq hbτ.symm
  have ht := tendsto_eLpNorm_tail_mul (S.hB n) hg hBW
  have hfin : ∀ L, eLpNorm (fun ω => tail (S.B n) L ω * (incl42 f : Ω → ℂ) (S.τ n ω)) 2 μ ≠ ∞ := by
    intro L
    have hle : eLpNorm (fun ω => tail (S.B n) L ω * (incl42 f : Ω → ℂ) (S.τ n ω)) 2 μ ≤
        eLpNorm (fun ω => S.B n ω * (incl42 f : Ω → ℂ) (S.τ n ω)) 2 μ :=
      eLpNorm_mono ((aestronglyMeasurable_tail (S.hB n) L).mul hg) fun ω => by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_right (TruncatedEvenLawPolar.norm_tail_le (S.B n) L ω)
          (norm_nonneg _)
    exact (lt_of_le_of_lt hle hBW.eLpNorm_lt_top).ne
  refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_)
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht)
  rw [Lp.norm_def]
  refine ENNReal.toReal_mono (hfin L) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [Lp.coeFn_sub (insertion (truncLp (S.B n) (S.hB n) L) (S.τ n) (S.hτ n)
      (incl42 f)) (ins4 b (S.τ n) (S.hτ n) f),
    coeFn_insertion (truncLp (S.B n) (S.hB n) L) (S.τ n) (S.hτ n) (incl42 f),
    coeFn_truncLp (S.B n) (S.hB n) L, hbτ] with ω h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, ← h4, ← sub_mul, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_sub_rev]
  exact norm_sub_truncC_le (S.B n ω)

omit [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)] in
/-- **The `L⁴` insertion stays in `V`** (`V` closed): it is the `L²` limit of the truncated
insertions, which map `V` into `V`. -/
theorem ins4_mem (hV : IsClosed (V : Set (Lp ℂ 2 μ))) (S : TruncBlocks Θ hΘ V) (n : ℤ × ℤ)
    {b : Lp ℂ 4 μ} (hb : S.B n =ᵐ[μ] b) {f : Lp ℂ 4 μ} (hf : incl42 f ∈ V) :
    ins4 b (S.τ n) (S.hτ n) f ∈ V :=
  hV.mem_of_tendsto (tendsto_insertion_trunc S n hb f)
    (Eventually.of_forall fun L => S.hV n L _ hf)

/-- **The untruncated slab action on an `L⁴` vector is the class of the product**:
`D(B_n)[f] = [B_n · (f ∘ τ_n)]` for `B_n ∈ L⁴` and `f ∈ L⁴ ∩ V`. -/
theorem Dlim_coe_eq (hV : IsClosed (V : Set (Lp ℂ 2 μ))) (S : TruncBlocks Θ hΘ V) (n : ℤ × ℤ)
    {b : Lp ℂ 4 μ} (hb : S.B n =ᵐ[μ] b) {f : Lp ℂ 4 μ} (hf : incl42 f ∈ V) :
    S.Dlim n ((OSVec.mk (incl42 f) hf : OSVec (reflL2 Θ hΘ) V) :
        Completion (OSVec (reflL2 Θ hΘ) V)) =
      ((OSVec.mk (ins4 b (S.τ n) (S.hτ n) f) (ins4_mem hV S n hb hf) :
        OSVec (reflL2 Θ hΘ) V) : Completion (OSVec (reflL2 Θ hΘ) V)) := by
  have hT : Tendsto (fun L => S.D L n ((OSVec.mk (incl42 f) hf : OSVec (reflL2 Θ hΘ) V) :
      Completion (OSVec (reflL2 Θ hΘ) V))) atTop
      (𝓝 ((OSVec.mk (ins4 b (S.τ n) (S.hτ n) f) (ins4_mem hV S n hb hf) :
        OSVec (reflL2 Θ hΘ) V) : Completion (OSVec (reflL2 Θ hΘ) V))) := by
    simp_rw [S.D_coe]
    have hc := (clsL (R := reflL2 Θ hΘ) (V := V)).continuous.tendsto
      ⟨_, ins4_mem hV S n hb hf⟩
    exact hc.comp ((tendsto_subtype_rng (f := fun L =>
      (⟨insertion (truncLp (S.B n) (S.hB n) L) (S.τ n) (S.hτ n) (incl42 f), S.hV n L _ hf⟩ :
        V))).2 (tendsto_insertion_trunc S n hb f))
  exact hT.limUnder_eq

end Dlim

/-! ## The edge Fourier representation -/

section Edge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- **The edge function of a block** (Qiu: the slab action applied to the moved outer vector at
offset `y`, cut off by `χ`): `Em n y = χ(y) D(B_n) W(y, x)`, on `Fin 2 → ℝ` coordinates. -/
noncomputable def edgeFn (S : TruncBlocks Θ hΘ V) (χ : ℝ × ℝ → ℝ)
    (Wf : ℝ × ℝ → ℂ → RS Θ hΘ V) (x : ℝ) (m : Fin 2 → ℤ) (y : Fin 2 → ℝ) : RS Θ hΘ V :=
  (χ (RealAxisPairing.toPair y) : ℂ) •
    S.Dlim (BlockInputs.toPair m) (Wf (RealAxisPairing.toPair y) x)

/-- The standing hypotheses of the representation: `V` closed, blocks `B_n =ᵐ b_n ∈ L⁴`, the moved
outer vectors `W(A, x) = [u(A)]` for an `L⁴`-valued `u` with `χ u` continuous, `χ` supported in a
square of half-side `c < 2`. -/
structure EdgeData (S : TruncBlocks Θ hΘ V) (χ : ℝ × ℝ → ℝ) (Wf : ℝ × ℝ → ℂ → RS Θ hΘ V)
    (x : ℝ) where
  hV : IsClosed (V : Set (Lp ℂ 2 μ))
  b : ℤ × ℤ → Lp ℂ 4 μ
  hb : ∀ n, S.B n =ᵐ[μ] b n
  u : ℝ × ℝ → Lp ℂ 4 μ
  hcont : Continuous fun A => (χ A : ℂ) • u A
  hu : ∀ A, χ A ≠ 0 → incl42 (u A) ∈ V
  hW : ∀ A ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, ∀ h : χ A ≠ 0,
    Wf A x = ((OSVec.mk (R := reflL2 Θ hΘ) (incl42 (u A)) (hu A h) : OSVec (reflL2 Θ hΘ) V) :
      Completion (OSVec (reflL2 Θ hΘ) V))
  c : ℝ
  hc : c < 2
  hχs : Function.support χ ⊆ Icc (-c) c ×ˢ Icc (-c) c

namespace EdgeData

variable {S : TruncBlocks Θ hΘ V} {χ : ℝ × ℝ → ℝ} {Wf : ℝ × ℝ → ℂ → RS Θ hΘ V} {x : ℝ}
  (H : EdgeData S χ Wf x)

include H

theorem incl_mem (A : ℝ × ℝ) : incl42 ((χ A : ℂ) • H.u A) ∈ V := by
  by_cases h : χ A = 0
  · simp [h, V.zero_mem]
  · rw [map_smul]; exact V.smul_mem _ (H.hu A h)

/-- The cut-off product `ins4 b_n (χ(A) u(A)) ∈ V`. -/
noncomputable def g (n : ℤ × ℤ) (A : ℝ × ℝ) : V :=
  ⟨ins4 (H.b n) (S.τ n) (S.hτ n) ((χ A : ℂ) • H.u A), ins4_mem H.hV S n (H.hb n) (H.incl_mem A)⟩

theorem continuous_g (n : ℤ × ℤ) : Continuous (H.g n) :=
  ((ins4 (H.b n) (S.τ n) (S.hτ n)).continuous.comp H.hcont).subtype_mk _

theorem mem_square {A : ℝ × ℝ} (h : χ A ≠ 0) : A ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := H.hχs h
  have := H.hc
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- On every offset, `χ(A) D(B_n) W(A, x)` is the class of the cut-off product. -/
theorem smul_Dlim_eq (n : ℤ × ℤ) (A : ℝ × ℝ) :
    (χ A : ℂ) • S.Dlim n (Wf A x) = clsL (R := reflL2 Θ hΘ) (H.g n A) := by
  by_cases h : χ A = 0
  · have : H.g n A = 0 := by
      ext1; simp [g, h]
    rw [this, map_zero, h, Complex.ofReal_zero, zero_smul]; rfl
  · rw [H.hW A (H.mem_square h) h, Dlim_coe_eq H.hV S n (H.hb n) (H.hu A h)]
    have : H.g n A = (χ A : ℂ) • (⟨ins4 (H.b n) (S.τ n) (S.hτ n) (H.u A),
        ins4_mem H.hV S n (H.hb n) (H.hu A h)⟩ : V) := by
      ext1; simp only [g, map_smul, Submodule.coe_smul]
    rw [this, map_smul, clsL_apply]
    rfl

theorem edgeFn_eq (m : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    edgeFn S χ Wf x m y = clsL (R := reflL2 Θ hΘ) (H.g (BlockInputs.toPair m)
      (RealAxisPairing.toPair y)) :=
  H.smul_Dlim_eq _ _

theorem support_g_subset (n : ℤ × ℤ) :
    Function.support (fun A => ((1 : ℝ × ℝ → ℝ) A : ℂ) • clsL (R := reflL2 Θ hΘ) (H.g n A)) ⊆
      Icc (-H.c) H.c ×ˢ Icc (-H.c) H.c := by
  intro A hA
  refine H.hχs fun h => hA ?_
  have : H.g n A = 0 := by ext1; simp [g, h]
  simp [this]

theorem val_coeffE_g (n : ℤ × ℤ) (q : ℤ × ℤ) :
    ((coeffE 1 (H.g n) q : V) : Lp ℂ 2 μ) = ins4 (H.b n) (S.τ n) (S.hτ n) (coeffE χ H.u q) := by
  have : CompleteSpace V := H.hV.completeSpace_coe
  have hgc : Continuous fun A => ((1 : ℝ × ℝ → ℝ) A : ℂ) • H.g n A := by
    simpa using H.continuous_g n
  have h1 := coeffE_map V.subtypeL hgc q
  rw [Submodule.subtypeL_apply] at h1
  rw [← h1, ← coeffE_map _ H.hcont]
  unfold coeffE
  congr 2; ext1 A
  simp only [g, Pi.one_apply, Complex.ofReal_one, one_smul, map_smul]
  rfl

/-- **The torus coefficients of the edge function**: the `i`-th coefficient of `Em n` is the class
of `B_n · (coeffE χ u i ∘ τ_n)`. -/
theorem torusCoeff_edgeFn (m i : Fin 2 → ℤ) :
    ∃ h : ins4 (H.b (BlockInputs.toPair m)) (S.τ (BlockInputs.toPair m))
        (S.hτ (BlockInputs.toPair m)) (coeffE χ H.u (idxEquiv i)) ∈ V,
      torusCoeff (edgeFn S χ Wf x m) i = clsL (R := reflL2 Θ hΘ) ⟨_, h⟩ := by
  have : CompleteSpace V := H.hV.completeSpace_coe
  set n := BlockInputs.toPair m
  have E := H.val_coeffE_g n (idxEquiv i)
  refine ⟨E ▸ (coeffE 1 (H.g n) (idxEquiv i)).2, ?_⟩
  have hgc : Continuous fun A => ((1 : ℝ × ℝ → ℝ) A : ℂ) • H.g n A := by
    simpa using H.continuous_g n
  have hf : edgeFn S χ Wf x m = fun y => ((1 : ℝ × ℝ → ℝ) (RealAxisPairing.toPair y) : ℂ) •
      clsL (R := reflL2 Θ hΘ) (H.g n (RealAxisPairing.toPair y)) := by
    funext y; rw [H.edgeFn_eq]; simp; rfl
  rw [hf]
  refine (coeffE_eq_torusCoeff H.hc (H.support_g_subset n) i).symm.trans ?_
  rw [coeffE_map _ hgc]
  congr 1
  exact Subtype.ext E

omit [IsProbabilityMeasure μ] H in
theorem norm_clsL_le (a : V) : ‖clsL (R := reflL2 Θ hΘ) a‖ ≤ ‖(a : Lp ℂ 2 μ)‖ := by
  rw [clsL_apply, Completion.norm_coe]; exact OSVec.norm_le _

/-- **The edge Fourier representation** (input `hea`/`heb` of `blockFn_eq_integral`): when the
coefficients are the offset coefficients of the moved outer vectors, the limit edges are the torus
coefficients of the edge functions, `D(B_{i+p}) W_i(x) = (Em_{i+p})^_i`. -/
theorem edgeLim_eq_torusCoeff {Wc : ℤ × ℤ → ℂ → RS Θ hΘ V}
    (hWc : ∀ q, Wc q x = offsetCoeff χ Wf q x) (i p : Fin 2 → ℤ) :
    edgeLim S Wc x i p = torusCoeff (edgeFn S χ Wf x (i + p)) i := by
  obtain ⟨Wq, hcls, hae, -, -⟩ := exists_rep_offsetCoeff H.hV H.hcont H.hu H.hW (idxEquiv i)
  have hv : Wq.vec = incl42 (coeffE χ H.u (idxEquiv i)) :=
    Lp.ext (hae.trans (coeFn_incl42 _).symm)
  have hmem : incl42 (coeffE χ H.u (idxEquiv i)) ∈ V := hv ▸ Wq.vec_mem
  have hW : Wq = OSVec.mk _ hmem := OSVec.ext' hv
  obtain ⟨h, ht⟩ := H.torusCoeff_edgeFn (i + p) i
  unfold edgeLim
  rw [hWc]
  change S.Dlim _ (offsetCoeff χ Wf (idxEquiv i) x) = _
  erw [← hcls]
  rw [hW, Dlim_coe_eq H.hV S _ (H.hb _) hmem, ht, clsL_apply]

theorem continuous_edgeFn (m : Fin 2 → ℤ) : Continuous (edgeFn S χ Wf x m) := by
  have : edgeFn S χ Wf x m = fun y => clsL (R := reflL2 Θ hΘ)
      (H.g (BlockInputs.toPair m) (RealAxisPairing.toPair y)) := funext (H.edgeFn_eq m)
  rw [this]
  exact clsL.continuous.comp ((H.continuous_g _).comp
    ((continuous_apply 0).prodMk (continuous_apply 1)))

theorem support_edgeFn_subset (m : Fin 2 → ℤ) :
    Function.support (edgeFn S χ Wf x m) ⊆ cBox 2 H.c := by
  intro y hy
  have h : χ (RealAxisPairing.toPair y) ≠ 0 := fun h => hy (by simp [edgeFn, h])
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := H.hχs h
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> fin_cases j <;> assumption

/-- The coefficients of the edge functions are summable when the offset coefficients of `u` are
(`LawL4.summable_norm_coeffE` gives this from `OffsetDerivs`). -/
theorem summable_norm_torusCoeff_edgeFn (hsu : Summable fun q => ‖coeffE χ H.u q‖)
    (m : Fin 2 → ℤ) : Summable fun i => ‖torusCoeff (edgeFn S χ Wf x m) i‖ := by
  set n := BlockInputs.toPair m
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    ((hsu.comp_injective idxEquiv.injective).mul_left ‖ins4 (H.b n) (S.τ n) (S.hτ n)‖)
  obtain ⟨h, ht⟩ := H.torusCoeff_edgeFn m i
  rw [ht]
  exact (norm_clsL_le _).trans ((ins4 (H.b n) (S.τ n) (S.hτ n)).le_opNorm _)

end EdgeData

/-- **`blockFn_eq_integral` with the edge inputs discharged**: the representation `hea`/`heb` and
the regularity of the edge functions come from `EdgeData` on both sides (moved outer vectors with
`L⁴` representatives, blocks in `L⁴`); what remains is the kernel and the pairing representation. -/
theorem blockFn_eq_integral_of_edgeData {Sm Sp : TruncBlocks Θ hΘ V} {χm χp : ℝ × ℝ → ℝ}
    {Wfm Wfp : ℝ × ℝ → ℂ → RS Θ hΘ V} {x : ℝ} (Hm : EdgeData Sm χm Wfm x)
    (Hp : EdgeData Sp χp Wfp x) {Wm Wp : ℤ × ℤ → ℂ → RS Θ hΘ V}
    (hWm : ∀ q, Wm q x = offsetCoeff χm Wfm q x) (hWp : ∀ q, Wp q x = offsetCoeff χp Wfp q x)
    (hsum_m : Summable fun q => ‖coeffE χm Hm.u q‖) (hsum_p : Summable fun q => ‖coeffE χp Hp.u q‖)
    (B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ) {R : ℝ} (hR : 0 < R)
    {U : ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V} {F : ℝ → (Fin 4 → ℝ) → RS Θ hΘ V →L[ℂ] RS Θ hΘ V}
    (hF : ∀ v ∈ Icc (R / 4) (3 * R), Continuous (F v))
    {c : ℝ} (hc : c < 2) (hcm : Hm.c ≤ c) (hcp : Hp.c ≤ c)
    (hFs : ∀ v ∈ Icc (R / 4) (3 * R), Function.support (F v) ⊆ cBox 4 c)
    {K : (Fin 4 → ℤ) → ℂ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V}
    (hK : ∀ v ∈ Icc (R / 4) (3 * R), ∀ n, K n x v = (torusCoeff (F v) n).comp (U v))
    (hsum : ∀ v ∈ Icc (R / 4) (3 * R),
      Summable fun y : Idx => term B (constEdge (edgeLim Sm Wm x)) (constEdge (edgeLim Sp Wp x))
        K y x v)
    {ρ : (Fin 4 → ℝ) → ℂ} (hρ : Continuous ρ) (hρs : Function.support ρ ⊆ cBox 4 c)
    (hρ1 : ∫ y, ρ y = 1)
    {S : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ}
    (hS : ∀ v ∈ Icc (R / 4) (3 * R), Continuous (Function.uncurry (S v)))
    (hSs : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y, Function.support (fun x' => S v x' y) ⊆ cBox 4 c)
    {w : ℝ → (Fin 4 → ℤ) → ℝ} (hw : ∀ v ∈ Icc (R / 4) (3 * R), Summable (w v))
    (hbound : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y n, ‖torusCoeff (fun x' => S v x' y) n‖ ≤ w v n)
    (hrep : ∀ v ∈ Icc (R / 4) (3 * R), ∀ a b x', pairFn B (U v) (edgeFn Sm χm Wfm x)
      (edgeFn Sp χp Wfp x) (F v) a b x' = ∫ y, (ρ y * torusChar (-(Fin.append a b)) y) • S v x' y)
    {sh : (Fin 4 → ℝ) → ℝ} (hsh : Continuous sh) (hshb : ∀ y, ρ y ≠ 0 → |sh y| ≤ R / 4)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφs : Function.support φ ⊆ Icc (R / 2) (2 * R))
    (hdiag : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y, ρ y ≠ 0 → S v y y = φ (v + sh y)) :
    blockFn B (constEdge (edgeLim Sm Wm x)) (constEdge (edgeLim Sp Wp x)) K R x = ∫ u, φ u := by
  have hbox : ∀ {c₁ : ℝ}, c₁ ≤ c → cBox 2 c₁ ⊆ cBox 2 c := fun h y hy =>
    ⟨fun j => le_trans (neg_le_neg h) (hy.1 j), fun j => (hy.2 j).trans h⟩
  exact blockFn_eq_integral B hR Hm.continuous_edgeFn Hp.continuous_edgeFn hF hc
    (fun a => (Hm.support_edgeFn_subset a).trans (hbox hcm))
    (fun b => (Hp.support_edgeFn_subset b).trans (hbox hcp)) hFs
    (Hm.summable_norm_torusCoeff_edgeFn hsum_m) (Hp.summable_norm_torusCoeff_edgeFn hsum_p)
    (Hm.edgeLim_eq_torusCoeff hWm) (Hp.edgeLim_eq_torusCoeff hWp) hK hsum hρ hρs hρ1 hS hSs hw
    hbound hrep hsh hshb hφ hφs hdiag

end Edge

end StatMech.Ising.Scaling.Law.TwoSep
