/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedDeriv

/-!
# The Product Rule for Smeared Fields in `Lᵖ`

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: the offset derivatives of the moved outer vector `∏ X(G A i)` are sums of
products in which one factor carries a derivative test. This file proves that product rule in
every `Lᵖ`, then in the complex `L⁴` that carries the moved vector.

* `HasDerivAtAllLp a a' t`: `s ↦ a s` is differentiable at `t` into every `L^q`, `q ≥ 1`, with
  derivative `a'` (all `a s` and `a'` having every moment);
* `HasDerivAtAllLp.mul`: `d(a b) = a' b + a b'`, via Mathlib's Hölder bilinear map
  `L^{2q} × L^{2q} → L^q`;
* `hasDerivAtAllLp_prod`: `d ∏ᵢ aᵢ = ∑ⱼ ∏ᵢ (aᵢ with the j-th replaced by a'ⱼ)`;
* `HasDerivAtAllLp.hasDerivAt_ofReal`: the same derivative for the complex `L^q` class;
* `hasDerivAtAllLp_X`, `hasDerivAt_smearedProdL4`: for the smeared fields of admissible tests
  whose difference quotients converge uniformly on their cubes.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology MeasureTheory Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open scoped ENNReal

/-! ## Derivatives into every `Lᵖ` -/

section Generic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem AllLp.add {f g : α → ℝ} (hf : AllLp μ f) (hg : AllLp μ g) :
    AllLp μ fun x => f x + g x := fun q => (hf q).add (hg q)

theorem allLp_sum {m : ℕ} {f : Fin m → α → ℝ} (hf : ∀ i, AllLp μ (f i)) :
    AllLp μ fun x => ∑ i, f i x := fun q =>
  memLp_finsetSum (p := (q : ℝ≥0∞)) Finset.univ fun i _ => hf i q

variable (μ) in
/-- `s ↦ a s` is differentiable at `t` into every `L^q` (`q ≥ 1`) with derivative `a'`. -/
def HasDerivAtAllLp (a : ℝ → α → ℝ) (a' : α → ℝ) (t : ℝ) : Prop :=
  ∃ (ha : ∀ s, AllLp μ (a s)) (ha' : AllLp μ a'), ∀ (q : ℕ) [Fact (1 ≤ (q : ℝ≥0∞))],
    HasDerivAt (fun s => (ha s q).toLp (a s)) ((ha' q).toLp a') t

theorem HasDerivAtAllLp.allLp {a : ℝ → α → ℝ} {a' : α → ℝ} {t : ℝ}
    (h : HasDerivAtAllLp μ a a' t) (s : ℝ) : AllLp μ (a s) :=
  h.1 s

theorem HasDerivAtAllLp.allLp' {a : ℝ → α → ℝ} {a' : α → ℝ} {t : ℝ}
    (h : HasDerivAtAllLp μ a a' t) : AllLp μ a' :=
  h.2.1

theorem HasDerivAtAllLp.hasDerivAt {a : ℝ → α → ℝ} {a' : α → ℝ} {t : ℝ}
    (h : HasDerivAtAllLp μ a a' t) (ha : ∀ s, AllLp μ (a s)) (ha' : AllLp μ a') (q : ℕ)
    [Fact (1 ≤ (q : ℝ≥0∞))] :
    HasDerivAt (fun s => (ha s q).toLp (a s)) ((ha' q).toLp a') t :=
  h.2.2 q

/-- Changing the derivative on a null set changes nothing. -/
theorem HasDerivAtAllLp.congr_deriv {a : ℝ → α → ℝ} {a' b' : α → ℝ} {t : ℝ}
    (h : HasDerivAtAllLp μ a a' t) (hb : a' =ᵐ[μ] b') : HasDerivAtAllLp μ a b' t := by
  obtain ⟨ha, ha', hd⟩ := h
  have hb' : AllLp μ b' := fun q => (ha' q).ae_eq hb
  refine ⟨ha, hb', fun q _ => ?_⟩
  convert hd q using 1
  exact (MemLp.toLp_congr _ _ hb).symm

/-- **The product rule in every `Lᵖ`**: `d(a b) = a' b + a b'`. -/
theorem HasDerivAtAllLp.mul {a b : ℝ → α → ℝ} {a' b' : α → ℝ} {t : ℝ}
    (hA : HasDerivAtAllLp μ a a' t) (hB : HasDerivAtAllLp μ b b' t) :
    HasDerivAtAllLp μ (fun s x => a s x * b s x) (fun x => a' x * b t x + a t x * b' x) t := by
  obtain ⟨ha, ha', hda⟩ := hA
  obtain ⟨hb, hb', hdb⟩ := hB
  refine ⟨fun s => (ha s).mul (hb s), (ha'.mul (hb t)).add ((ha t).mul hb'), fun q _ => ?_⟩
  have hq : 1 ≤ q := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ q)
  have : Fact (1 ≤ ((2 * q : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ 2 * q)⟩
  have := holderTriple_two_mul q hq
  set H := (ContinuousLinearMap.mul ℝ ℝ).holderL μ ((2 * q : ℕ) : ℝ≥0∞) ((2 * q : ℕ) : ℝ≥0∞)
    (q : ℝ≥0∞)
  have h := H.hasDerivAt_of_bilinear (fun _ => hda (2 * q)) (fun _ => hdb (2 * q))
  convert h using 1
  · funext s
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (((ha s).mul (hb s)) q),
      ContinuousLinearMap.coeFn_holder (r := (q : ℝ≥0∞)) (ContinuousLinearMap.mul ℝ ℝ)
        ((ha s (2 * q)).toLp (a s)) ((hb s (2 * q)).toLp (b s)),
      MemLp.coeFn_toLp (ha s (2 * q)), MemLp.coeFn_toLp (hb s (2 * q))] with x h1 h2 h3 h4
    simp only [H, ContinuousLinearMap.holderL_apply_apply]
    rw [h1, h2, h3, h4]
    simp
  · refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (((ha'.mul (hb t)).add ((ha t).mul hb')) q),
      Lp.coeFn_add ((H ((ha t (2 * q)).toLp (a t))) ((hb' (2 * q)).toLp b'))
        ((H ((ha' (2 * q)).toLp a')) ((hb t (2 * q)).toLp (b t))),
      ContinuousLinearMap.coeFn_holder (r := (q : ℝ≥0∞)) (ContinuousLinearMap.mul ℝ ℝ)
        ((ha t (2 * q)).toLp (a t)) ((hb' (2 * q)).toLp b'),
      ContinuousLinearMap.coeFn_holder (r := (q : ℝ≥0∞)) (ContinuousLinearMap.mul ℝ ℝ)
        ((ha' (2 * q)).toLp a') ((hb t (2 * q)).toLp (b t)),
      MemLp.coeFn_toLp (ha t (2 * q)), MemLp.coeFn_toLp (hb t (2 * q)),
      MemLp.coeFn_toLp (ha' (2 * q)), MemLp.coeFn_toLp (hb' (2 * q))]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, h2, Pi.add_apply]
    simp only [H, ContinuousLinearMap.holderL_apply_apply]
    rw [h3, h4, h5, h6, h7, h8]
    simp only [ContinuousLinearMap.mul_apply']
    ring

/-- A constant family is differentiable with derivative `0`. -/
theorem hasDerivAtAllLp_const {f : α → ℝ} (hf : AllLp μ f) (t : ℝ) :
    HasDerivAtAllLp μ (fun _ => f) (fun _ => 0) t :=
  ⟨fun _ => hf, fun q => MemLp.zero, fun q _ => by
    convert hasDerivAt_const t ((hf q).toLp f) using 1
    exact MemLp.toLp_zero _⟩

/-- **The product rule for finitely many factors**:
`d ∏ᵢ aᵢ = ∑ⱼ ∏ᵢ (update a j a'ⱼ)ᵢ`. -/
theorem hasDerivAtAllLp_prod [IsFiniteMeasure μ] {t : ℝ} :
    ∀ {k : ℕ} {a : ℝ → Fin k → α → ℝ} {a' : Fin k → α → ℝ},
    (∀ i, HasDerivAtAllLp μ (fun s => a s i) (a' i) t) →
    HasDerivAtAllLp μ (fun s x => ∏ i, a s i x)
      (fun x => ∑ j, ∏ i, Function.update (a t) j (a' j) i x) t
  | 0, a, a', _ => by
    simpa using hasDerivAtAllLp_const (μ := μ) (allLp_one (μ := μ)) t
  | k + 1, a, a', h => by
    have ih := hasDerivAtAllLp_prod (k := k) (a := fun s i => a s i.succ) (a' := fun i => a' i.succ)
      fun i => h i.succ
    have hm := (h 0).mul ih
    simp only [Fin.prod_univ_succ]
    refine hm.congr_deriv (Eventually.of_forall fun x => ?_)
    simp only [Fin.sum_univ_succ, Function.update_self, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Function.update_apply, Fin.succ_inj]

/-- **The complex class**: the same derivative for `s ↦ [a s] ∈ Lᵠ(μ; ℂ)`. -/
theorem HasDerivAtAllLp.hasDerivAt_ofReal {a : ℝ → α → ℝ} {a' : α → ℝ} {t : ℝ}
    (h : HasDerivAtAllLp μ a a' t) (ha : ∀ s, AllLp μ (a s)) (ha' : AllLp μ a') (q : ℕ)
    [Fact (1 ≤ (q : ℝ≥0∞))] :
    HasDerivAt (fun s => ((ha s q).ofReal (K := ℂ)).toLp _) (((ha' q).ofReal (K := ℂ)).toLp _)
      t := by
  set L := Complex.ofRealCLM.compLpL (q : ℝ≥0∞) μ
  have hL := L.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt ha ha' q)
  convert hL using 1
  · funext s
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp ((ha s q).ofReal (K := ℂ)),
      Complex.ofRealCLM.coeFn_compLp ((ha s q).toLp (a s)), MemLp.coeFn_toLp (ha s q)]
      with x h1 h2 h3
    simp only [Function.comp_apply, L]
    erw [h1]
  · refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp ((ha' q).ofReal (K := ℂ)),
      Complex.ofRealCLM.coeFn_compLp ((ha' q).toLp a'), MemLp.coeFn_toLp (ha' q)]
      with x h1 h2 h3
    simp only [L]
    erw [h1]

end Generic

/-! ## Smeared fields -/

variable {d : ℕ} {T : TestFamily d} {hd : 2 < d} {Rs : SiteReflection d} {ρ : RealReflection Rs}

/-- Tests whose difference quotients converge uniformly on the cube give a smeared field
differentiable into every `Lᵖ`. -/
theorem hasDerivAtAllLp_X [MomentScales d]
    (hT : IsSuppDense T ρ) {A : ℕ} (hA : 1 ≤ A) {G : ℝ → BoxTest ρ A}
    {G' : BoxTest ρ A} {t : ℝ}
    (hG : ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ z ∈ Law.cube d A,
      |(G s).f z - (G t).f z - (s - t) * G'.f z| ≤ ε * |s - t|) :
    HasDerivAtAllLp (isingLaw T hd : Measure (ℕ → ℝ)) (fun s => (G s).X hT hA) (G'.X hT hA) t :=
  ⟨fun s => memLp_X hT hA (G s), memLp_X hT hA G', fun _ _ =>
    BoxTest.hasDerivAt_toLp (hd := hd) hT hA hG⟩

/-- **The product rule for products of smeared fields** in every `Lᵖ`: if every factor's tests
have uniformly convergent difference quotients, then
`d ∏ᵢ X(G s i) = ∑ⱼ ∏ᵢ X((update (G t) j (G' j)) i)`. -/
theorem hasDerivAtAllLp_prod_X [MomentScales d] (hT : IsSuppDense T ρ) {k : ℕ} {R : Fin k → ℕ}
    (hR : ∀ i, 1 ≤ R i) {G : ℝ → (i : Fin k) → BoxTest ρ (R i)} {G' : (i : Fin k) → BoxTest ρ (R i)}
    {t : ℝ}
    (hG : ∀ i, ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ z ∈ Law.cube d (R i),
      |(G s i).f z - (G t i).f z - (s - t) * (G' i).f z| ≤ ε * |s - t|) :
    HasDerivAtAllLp (isingLaw T hd : Measure (ℕ → ℝ)) (fun s x => ∏ i, (G s i).X hT (hR i) x)
      (fun x => ∑ j, ∏ i, (Function.update (G t) j (G' j) i).X hT (hR i) x) t := by
  have h := hasDerivAtAllLp_prod (μ := (isingLaw T hd : Measure (ℕ → ℝ)))
    (a := fun s i => (G s i).X hT (hR i)) (a' := fun i => (G' i).X hT (hR i))
    fun i => hasDerivAtAllLp_X hT (hR i) (hG i)
  refine h.congr_deriv (Eventually.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij]

/-- **The moved vector is differentiable in `L⁴`**: `s ↦ [∏ X(G s i)] ∈ L⁴(ℂ)` has derivative
`[∑ⱼ ∏ᵢ X((update (G t) j (G' j)) i)]`. -/
theorem hasDerivAt_smearedProdL4 [MomentScales d] (hT : IsSuppDense T ρ) {k : ℕ} {R : Fin k → ℕ}
    (hR : ∀ i, 1 ≤ R i) {G : ℝ → (i : Fin k) → BoxTest ρ (R i)} {G' : (i : Fin k) → BoxTest ρ (R i)}
    {t : ℝ}
    (hG : ∀ i, ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ z ∈ Law.cube d (R i),
      |(G s i).f z - (G t i).f z - (s - t) * (G' i).f z| ≤ ε * |s - t|) :
    HasDerivAt
      (fun s => smearedProdL4 (hd := hd) hT hR (fun i => (G s i).cont) (fun i => (G s i).half)
        (fun i => (G s i).supp))
      ((((allLp_sum fun j => allLp_prod fun i =>
          memLp_X (hd := hd) hT (hR i) (Function.update (G t) j (G' j) i)) 4).ofReal
            (K := ℂ)).toLp _) t := by
  have h := hasDerivAtAllLp_prod_X (hd := hd) hT hR hG
  have : Fact (1 ≤ ((4 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  exact h.hasDerivAt_ofReal h.allLp h.allLp' 4

end StatMech.Ising.Scaling.LawL4
