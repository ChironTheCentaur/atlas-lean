/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetTests
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OffsetDerivsMove

/-!
# Offset Derivatives of the Moved Vector (rung R3b-2)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd` step (ii): "each displacement derivative is `h` times the sum of the
corresponding derivatives on the original tests". For the moved vector `u A = [∏ᵢ X(G0 i (· +
φ(clamp A)))]` of `LawOffsetTests` this file builds `OffsetFourierDecay.OffsetDerivs` of
`χ(A) u(A)` for a product cutoff `χ(A) = c₁(A₁) c₂(A₂)` (`Cutoff1`, support `[-1, 1]²`), with a
bound uniform in everything the tests' sup bounds do not see.

* `exists_diffQuot`: a smooth compactly supported `g` has difference quotients converging
  uniformly: `|g(x + r w) - g x - r Dg(x) w| ≤ ε |r|` for `|r| < δ`, all `x`.
* `offProd m n A = ∑_{J : Fin m → Fin k} ∑_{L : Fin n → Fin k} ∏ᵢ X(D_b^{#L⁻¹i} D_a^{#J⁻¹i} G0 i
  (· + φ(clamp A)))`: the iterated product rule written over ordered derivative assignments.
* `hasDerivAtAllLp_offProd_snd`: `∂_{A₂} offProd m n = offProd m (n+1)` on the open box;
  `hasDerivAtAllLp_offProd_fst`: `∂_{A₁} offProd m 0 = offProd (m+1) 0` on the open box,
  in every `Lᵖ`.
* `offDer m n A ∈ L⁴(ℂ)`, `offDer 0 0 = offU` (`offDer_zero_zero`), continuous on `ℝ²`, bounded by
  `offN = (k+1)⁴ ∏ᵢ momK d (R i) (2^k · 4) · B` for `m, n ≤ 2` when `B` bounds every
  `|D_b^q D_a^p G0 i|` with `p, q ≤ 2` (`norm_offDer_le`).
* `BoxDerivs`, `offsetDerivs_cutoff_box`: the Leibniz rule of `OffsetDerivsMove` with the
  mixed derivatives needed only on the open box `(-3/2, 3/2)²` and only the outer order
  (`∂₁` on the `j = 0` row), the data `OffsetDerivs` of `χ u` with bound `16 K² N`.
* `offsetDerivs_offU`: **R3b-2**: `OffsetDerivs (fun A => (c₁ A₁ c₂ A₂ : ℂ) • offU A)` with
  bound `16 K² offN`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology MeasureTheory Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.OffsetFourierDecay StatMech.Ising.Scaling.OffsetDerivsMove
open scoped ENNReal ContDiff

variable {d : ℕ}

/-! ## Size of the derivative tests -/

/-- A directional derivative costs one order of `iteratedFDeriv` and a factor `‖v‖`. -/
theorem norm_iteratedFDeriv_dirD_le {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : Fin d → ℝ) (n : ℕ) (z : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ n (dirD v g) z‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) g z‖ := by
  have e : dirD v g = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ g := by
    funext z; rfl
  have hL : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
      (fun L => by simpa [mul_comm] using L.le_opNorm v)
  rw [e]
  calc ‖iteratedFDeriv ℝ n ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ g) z‖
      ≤ ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ g) z‖ :=
        (ContinuousLinearMap.apply ℝ ℝ v).norm_iteratedFDeriv_comp_left
          ((hg.fderiv_right (m := ∞) (by simp)).contDiffAt)
          (by exact_mod_cast le_top)
    _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) g z‖ := by
        rw [norm_iteratedFDeriv_fderiv]
        exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

theorem norm_iteratedFDeriv_iter_dirD_le (v : Fin d → ℝ) (z : Fin d → ℝ) :
    ∀ (p : ℕ) {g : (Fin d → ℝ) → ℝ} (_ : ContDiff ℝ ∞ g) (n : ℕ),
      ‖iteratedFDeriv ℝ n ((dirD v)^[p] g) z‖ ≤ ‖v‖ ^ p * ‖iteratedFDeriv ℝ (n + p) g z‖
  | 0, g, _, n => by simp
  | p + 1, g, hg, n => by
    rw [Function.iterate_succ_apply]
    calc ‖iteratedFDeriv ℝ n ((dirD v)^[p] (dirD v g)) z‖
        ≤ ‖v‖ ^ p * ‖iteratedFDeriv ℝ (n + p) (dirD v g) z‖ :=
          norm_iteratedFDeriv_iter_dirD_le v z p (contDiff_dirD hg v) n
      _ ≤ ‖v‖ ^ p * (‖v‖ * ‖iteratedFDeriv ℝ (n + p + 1) g z‖) :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_dirD_le hg v _ z) (by positivity)
      _ = ‖v‖ ^ (p + 1) * ‖iteratedFDeriv ℝ (n + (p + 1)) g z‖ := by
          rw [← add_assoc]; ring

/-- The uniform bound on the derivative tests: `|D_b^q D_a^p g| ≤ ‖a‖^p ‖b‖^q ‖D^{p+q} g‖`.
So a bound `B` in `offsetDerivs_offU` can be taken uniform over a family of direction vectors
of bounded length. -/
theorem abs_iterD_le {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (a b : Fin d → ℝ)
    (p q : ℕ) (z : Fin d → ℝ) :
    |iterD a b p q g z| ≤ ‖a‖ ^ p * ‖b‖ ^ q * ‖iteratedFDeriv ℝ (q + p) g z‖ := by
  have h1 := norm_iteratedFDeriv_iter_dirD_le b z q (contDiff_iterD_dirD hg a p) 0
  have h2 := norm_iteratedFDeriv_iter_dirD_le a z p hg q
  rw [norm_iteratedFDeriv_zero, zero_add] at h1
  rw [← Real.norm_eq_abs]
  calc ‖iterD a b p q g z‖ ≤ ‖b‖ ^ q * ‖iteratedFDeriv ℝ q ((dirD a)^[p] g) z‖ := h1
    _ ≤ ‖b‖ ^ q * (‖a‖ ^ p * ‖iteratedFDeriv ℝ (q + p) g z‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-! ## Uniform difference quotients -/

/-- **Uniform difference quotients** of a smooth compactly supported function. -/
theorem exists_diffQuot {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (w : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x (r : ℝ), |r| < δ → |g (x + r • w) - g x - r * dirD w g x| ≤ ε * |r| := by
  have hcf : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have huc := (hc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous hcf
  set ε' := ε / (‖w‖ + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀ε⟩ := Metric.uniformContinuous_iff.1 huc ε' hε'
  refine ⟨δ₀ / (‖w‖ + 1), by positivity, fun x r hr => ?_⟩
  have hrw : ‖r • w‖ < δ₀ := by
    rw [norm_smul, Real.norm_eq_abs]
    have : |r| * ‖w‖ ≤ |r| * (‖w‖ + 1) := by nlinarith [abs_nonneg r]
    calc |r| * ‖w‖ ≤ |r| * (‖w‖ + 1) := this
      _ < δ₀ / (‖w‖ + 1) * (‖w‖ + 1) := by
          exact mul_lt_mul_of_pos_right hr (by positivity)
      _ = δ₀ := by field_simp
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g)
    (f' := fderiv ℝ g) (φ := fderiv ℝ g x) (s := Metric.ball x δ₀) (C := ε') (x := x)
    (y := x + r • w)
    (fun y _ => ((hg.differentiable (by simp)) y).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy => by
      have := hδ₀ε (Metric.mem_ball.1 hy)
      rw [dist_eq_norm] at this
      exact this.le)
    (convex_ball x δ₀) (Metric.mem_ball_self hδ₀)
    (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hrw)
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, Real.norm_eq_abs] at hmv
  have hb : ε' * ‖r • w‖ ≤ ε * |r| := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ε' * ‖w‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
    nlinarith [abs_nonneg r]
  exact hmv.trans hb

/-! ## Derivatives into every `Lᵖ`: sums -/

section Generic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem allLp_finsetSum {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i, AllLp μ (f i)) :
    AllLp μ fun x => ∑ i ∈ s, f i x := fun q =>
  memLp_finsetSum (p := (q : ℝ≥0∞)) s fun i _ => hf i q

theorem HasDerivAtAllLp.add {a b : ℝ → α → ℝ} {a' b' : α → ℝ} {t : ℝ}
    (hA : HasDerivAtAllLp μ a a' t) (hB : HasDerivAtAllLp μ b b' t) :
    HasDerivAtAllLp μ (fun s x => a s x + b s x) (fun x => a' x + b' x) t := by
  obtain ⟨ha, ha', hda⟩ := hA
  obtain ⟨hb, hb', hdb⟩ := hB
  refine ⟨fun s => (ha s).add (hb s), ha'.add hb', fun q _ => ?_⟩
  have h := (hda q).add (hdb q)
  convert h using 1
  · funext s; exact MemLp.toLp_add (ha s q) (hb s q)
  · exact MemLp.toLp_add (ha' q) (hb' q)

theorem HasDerivAtAllLp.finsetSum [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι)
    {a : ι → ℝ → α → ℝ} {a' : ι → α → ℝ} {t : ℝ} (h : ∀ i, HasDerivAtAllLp μ (a i) (a' i) t) :
    HasDerivAtAllLp μ (fun r x => ∑ i ∈ s, a i r x) (fun x => ∑ i ∈ s, a' i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAtAllLp_const (fun _ => MemLp.zero) t
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end Generic

/-! ## Derivative counts -/

/-- How many entries of `J` equal `i`. -/
def cnt {m k : ℕ} (J : Fin m → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun r => J r = i).card

theorem cnt_cons {m k : ℕ} (j : Fin k) (J : Fin m → Fin k) (i : Fin k) :
    cnt (Fin.cons j J : Fin (m + 1) → Fin k) i = cnt J i + if j = i then 1 else 0 := by
  simp only [cnt, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem cnt_le {m k : ℕ} (J : Fin m → Fin k) (i : Fin k) : cnt J i ≤ m := by
  simpa [cnt] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) fun r => J r = i

theorem cnt_zero {k : ℕ} (J : Fin 0 → Fin k) (i : Fin k) : cnt J i = 0 := by
  simp [cnt]

/-- Sums over `Fin (n+1) → Fin k` split off the first entry. -/
theorem sum_fun_succ {M : Type*} [AddCommMonoid M] {n k : ℕ} (F : (Fin (n + 1) → Fin k) → M) :
    ∑ L', F L' = ∑ j, ∑ L : Fin n → Fin k, F (Fin.cons j L) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin k) _ _ fun _ => rfl).symm

/-! ## The product family -/

variable {Rs : SiteReflection d} {ρ : RealReflection Rs} {T : TestFamily d} {hd : 2 < d}
  {k : ℕ} {G0 : Fin k → (Fin d → ℝ) → ℝ} {c a b : Fin d → ℝ} {R : Fin k → ℕ}

section Family

variable (hT : IsSuppDense T ρ) (hR : ∀ i, 1 ≤ R i) (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
  (hGc : ∀ i, HasCompactSupport (G0 i)) (hB : OffsetBox ρ G0 c a b R)

/-- One term: factor `i` carries `P i` derivatives along `a` then `Q i` along `b`. -/
noncomputable def offTerm (P Q : Fin k → ℕ) (A : ℝ × ℝ) (x : ℕ → ℝ) : ℝ :=
  ∏ i, (offTest hG hB (P i) (Q i) i A).X hT (hR i) x

/-- **The `(m, n)` offset derivative of the moved vector**, as a real variable. -/
noncomputable def offProd (m n : ℕ) (A : ℝ × ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ J : Fin m → Fin k, ∑ L : Fin n → Fin k, offTerm hT hR hG hB (cnt J) (cnt L) A x

theorem allLp_offTerm [MomentScales d] (P Q : Fin k → ℕ) (A : ℝ × ℝ) :
    AllLp (isingLaw T hd : Measure (ℕ → ℝ)) (offTerm hT hR hG hB P Q A) :=
  allLp_prod fun i => memLp_X hT (hR i) _

theorem allLp_offProd [MomentScales d] (m n : ℕ) (A : ℝ × ℝ) :
    AllLp (isingLaw T hd : Measure (ℕ → ℝ)) (offProd hT hR hG hB m n A) :=
  allLp_finsetSum _ fun _ => allLp_finsetSum _ fun _ => allLp_offTerm hT hR hG hB _ _ A

include hGc in
/-- Uniform difference quotients of the clamped tests in `A₂`, inside the open box. -/
theorem offTest_diffQuot_snd {x y : ℝ} (hxy : (x, y) ∈ openBox) (p q : ℕ) (i : Fin k) :
    ∀ ε > 0, ∀ᶠ s in 𝓝 y, ∀ z ∈ Law.cube d (R i),
      |(offTest hG hB p q i (x, s)).f z - (offTest hG hB p q i (x, y)).f z -
        (s - y) * (offTest hG hB p (q + 1) i (x, y)).f z| ≤ ε * |s - y| := by
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := exists_diffQuot (contDiff_iterD (hG i) a b p q)
    (hasCompactSupport_iterD (hGc i) a b p q) b hε
  have hcl : ∀ᶠ s in 𝓝 y, clampBox (x, s) = (x, s) :=
    ((Continuous.prodMk_right x).tendsto y).eventually (eventually_clampBox_eq hxy)
  filter_upwards [hcl, Metric.ball_mem_nhds y hδ] with s hs hsd z _
  rw [offTest_f, offTest_f, offTest_f, hs, clampBox_of_le hxy.1.le hxy.2.le,
    iterD_succ_right]
  have e : offsetPt c a b (x, s) = offsetPt c a b (x, y) + (s - y) • b := by
    rw [← offsetPt_snd]; congr 2; ring
  rw [e, ← add_assoc]
  exact hq _ (s - y) (by rw [Metric.mem_ball, Real.dist_eq] at hsd; exact hsd)

include hGc in
/-- Uniform difference quotients of the clamped tests in `A₁` (no `b`-derivatives yet). -/
theorem offTest_diffQuot_fst {x y : ℝ} (hxy : (x, y) ∈ openBox) (p : ℕ) (i : Fin k) :
    ∀ ε > 0, ∀ᶠ s in 𝓝 x, ∀ z ∈ Law.cube d (R i),
      |(offTest hG hB p 0 i (s, y)).f z - (offTest hG hB p 0 i (x, y)).f z -
        (s - x) * (offTest hG hB (p + 1) 0 i (x, y)).f z| ≤ ε * |s - x| := by
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := exists_diffQuot (contDiff_iterD (hG i) a b p 0)
    (hasCompactSupport_iterD (hGc i) a b p 0) a hε
  have hcl : ∀ᶠ s in 𝓝 x, clampBox (s, y) = (s, y) :=
    ((Continuous.prodMk_left y).tendsto x).eventually (eventually_clampBox_eq hxy)
  filter_upwards [hcl, Metric.ball_mem_nhds x hδ] with s hs hsd z _
  rw [offTest_f, offTest_f, offTest_f, hs, clampBox_of_le hxy.1.le hxy.2.le,
    iterD_succ_left]
  have e : offsetPt c a b (s, y) = offsetPt c a b (x, y) + (s - x) • a := by
    rw [← offsetPt_fst]; congr 2; ring
  rw [e, ← add_assoc]
  exact hq _ (s - x) (by rw [Metric.mem_ball, Real.dist_eq] at hsd; exact hsd)

include hGc in
/-- One term differentiated in `A₂`: one more `b`-derivative on each factor in turn. -/
theorem hasDerivAtAllLp_offTerm_snd [MomentScales d] {x y : ℝ} (hxy : (x, y) ∈ openBox) {n : ℕ}
    (P : Fin k → ℕ) (L : Fin n → Fin k) :
    HasDerivAtAllLp (isingLaw T hd : Measure (ℕ → ℝ))
      (fun s => offTerm hT hR hG hB P (cnt L) (x, s))
      (fun o => ∑ j, offTerm hT hR hG hB P (cnt (Fin.cons j L : Fin (n + 1) → Fin k)) (x, y) o)
      y := by
  have h := hasDerivAtAllLp_prod_X (hd := hd) hT hR
    (G := fun s i => offTest hG hB (P i) (cnt L i) i (x, s))
    (G' := fun i => offTest hG hB (P i) (cnt L i + 1) i (x, y))
    fun i => offTest_diffQuot_snd hG hGc hB hxy (P i) (cnt L i) i
  refine h.congr_deriv (Eventually.of_forall fun o => ?_)
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    rw [offTest_congr hG hB (p' := P i) (q' := cnt (Fin.cons i L : Fin (n + 1) → Fin k) i) rfl
      (by simp [cnt_cons]) i (x, y)]
  · rw [Function.update_of_ne hij]
    rw [offTest_congr hG hB rfl (q' := cnt (Fin.cons j L : Fin (n + 1) → Fin k) i)
      (by simp [cnt_cons, Ne.symm hij]) i (x, y)]

include hGc in
/-- One term differentiated in `A₁`, before any `A₂`-derivative. -/
theorem hasDerivAtAllLp_offTerm_fst [MomentScales d] {x y : ℝ} (hxy : (x, y) ∈ openBox) {m : ℕ}
    (J : Fin m → Fin k) :
    HasDerivAtAllLp (isingLaw T hd : Measure (ℕ → ℝ))
      (fun s => offTerm hT hR hG hB (cnt J) (fun _ => 0) (s, y))
      (fun o => ∑ j, offTerm hT hR hG hB (cnt (Fin.cons j J : Fin (m + 1) → Fin k)) (fun _ => 0)
        (x, y) o) x := by
  have h := hasDerivAtAllLp_prod_X (hd := hd) hT hR
    (G := fun s i => offTest hG hB (cnt J i) 0 i (s, y))
    (G' := fun i => offTest hG hB (cnt J i + 1) 0 i (x, y))
    fun i => offTest_diffQuot_fst hG hGc hB hxy (cnt J i) i
  refine h.congr_deriv (Eventually.of_forall fun o => ?_)
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    rw [offTest_congr hG hB (p' := cnt (Fin.cons i J : Fin (m + 1) → Fin k) i)
      (by simp [cnt_cons]) rfl i (x, y)]
  · rw [Function.update_of_ne hij]
    rw [offTest_congr hG hB (p' := cnt (Fin.cons j J : Fin (m + 1) → Fin k) i)
      (by simp [cnt_cons, Ne.symm hij]) rfl i (x, y)]

include hGc in
/-- **`∂_{A₂} offProd m n = offProd m (n+1)`** in every `Lᵖ`, on the open box. -/
theorem hasDerivAtAllLp_offProd_snd [MomentScales d] {x y : ℝ} (hxy : (x, y) ∈ openBox) (m n : ℕ) :
    HasDerivAtAllLp (isingLaw T hd : Measure (ℕ → ℝ))
      (fun s => offProd hT hR hG hB m n (x, s)) (offProd hT hR hG hB m (n + 1) (x, y)) y := by
  have h := HasDerivAtAllLp.finsetSum Finset.univ fun J : Fin m → Fin k =>
    HasDerivAtAllLp.finsetSum Finset.univ fun L : Fin n → Fin k =>
      hasDerivAtAllLp_offTerm_snd (hd := hd) hT hR hG hGc hB hxy (cnt J) L
  refine h.congr_deriv (Eventually.of_forall fun o => ?_)
  simp only [offProd]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [sum_fun_succ (fun L' => offTerm hT hR hG hB (cnt J) (cnt L') (x, y) o), Finset.sum_comm]

include hGc in
/-- **`∂_{A₁} offProd m 0 = offProd (m+1) 0`** in every `Lᵖ`, on the open box. -/
theorem hasDerivAtAllLp_offProd_fst [MomentScales d] {x y : ℝ} (hxy : (x, y) ∈ openBox) (m : ℕ) :
    HasDerivAtAllLp (isingLaw T hd : Measure (ℕ → ℝ))
      (fun s => offProd hT hR hG hB m 0 (s, y)) (offProd hT hR hG hB (m + 1) 0 (x, y)) x := by
  have hL : ∀ L : Fin 0 → Fin k, cnt L = fun _ => 0 := fun L => funext (cnt_zero L)
  have h := HasDerivAtAllLp.finsetSum Finset.univ fun J : Fin m → Fin k =>
    hasDerivAtAllLp_offTerm_fst (hd := hd) hT hR hG hGc hB hxy J
  have e : ∀ m' (A : ℝ × ℝ) o, offProd hT hR hG hB m' 0 A o =
      ∑ J : Fin m' → Fin k, offTerm hT hR hG hB (cnt J) (fun _ => 0) A o := fun m' A o => by
    simp only [offProd, hL, Finset.univ_unique, Finset.sum_singleton]
  have e' : (fun s => offProd hT hR hG hB m 0 (s, y)) =
      fun s o => ∑ J : Fin m → Fin k, offTerm hT hR hG hB (cnt J) (fun _ => 0) (s, y) o := by
    funext s o; exact e m _ o
  rw [e']
  refine h.congr_deriv (Eventually.of_forall fun o => ?_)
  rw [e (m + 1), sum_fun_succ (fun J' => offTerm hT hR hG hB (cnt J') (fun _ => 0) (x, y) o),
    Finset.sum_comm]

end Family


/-! ## Hölder for finite products -/

section Holder

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Hölder for `k` factors**: `‖∏ᵢ fᵢ‖_r ≤ ∏ᵢ ‖fᵢ‖_{2^k r}` on a probability space. -/
theorem eLpNorm_prod_le [IsProbabilityMeasure μ] :
    ∀ {k : ℕ} (f : Fin k → α → ℝ), (∀ i, AEStronglyMeasurable (f i) μ) → ∀ (r : ℕ), 1 ≤ r →
      ∀ Bd : Fin k → ℝ≥0∞, (∀ i, eLpNorm (f i) ((2 ^ k * r : ℕ) : ℝ≥0∞) μ ≤ Bd i) →
      eLpNorm (fun x => ∏ i, f i x) r μ ≤ ∏ i, Bd i
  | 0, f, _, r, hr, Bd, _ => by
    have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [eLpNorm_const _ hr0 (IsProbabilityMeasure.ne_zero μ)]
    simp
  | k + 1, f, hf, r, hr, Bd, hB => by
    simp only [Fin.prod_univ_succ]
    refine (eLpNorm_mul_le_two μ hr (f 0) fun x => ∏ i : Fin k, f i.succ x).trans ?_
    have h2r : 2 * r ≤ 2 ^ (k + 1) * r := Nat.mul_le_mul_right r
      (by have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega)
    refine mul_le_mul' ((eLpNorm_le_eLpNorm_of_exponent_le (f := f 0) (μ := μ)
      (by exact_mod_cast h2r)).trans (hB 0)) ?_
    refine eLpNorm_prod_le (fun i => f i.succ) (fun i => hf i.succ) (2 * r) (by omega)
      (fun i => Bd i.succ) fun i => ?_
    have e : 2 ^ k * (2 * r) = 2 ^ (k + 1) * r := by rw [pow_succ]; ring
    rw [e]; exact hB i.succ

end Holder

/-! ## The `L⁴` family and its bound -/

section Family4

variable (hT : IsSuppDense T ρ) (hR : ∀ i, 1 ≤ R i) (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
  (hGc : ∀ i, HasCompactSupport (G0 i)) (hB : OffsetBox ρ G0 c a b R)

/-- **The `(m, n)` offset derivative of the moved vector in `L⁴(ℂ)`.** -/
noncomputable def offDer [MomentScales d]
    (m n : ℕ) (A : ℝ × ℝ) : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ)) :=
  (((allLp_offProd hT hR hG hB m n A) 4).ofReal (K := ℂ)).toLp _

include hGc in
theorem offDer_dy [MomentScales d] {x y : ℝ} (hxy : (x, y) ∈ openBox) (m n : ℕ) :
    HasDerivAt (fun t => offDer (hd := hd) hT hR hG hB m n (x, t))
      (offDer hT hR hG hB m (n + 1) (x, y)) y := by
  have : Fact (1 ≤ ((4 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  have h := hasDerivAtAllLp_offProd_snd (hd := hd) hT hR hG hGc hB hxy m n
  exact h.hasDerivAt_ofReal (fun s => allLp_offProd hT hR hG hB m n (x, s))
    (allLp_offProd hT hR hG hB m (n + 1) (x, y)) 4

include hGc in
theorem offDer_dx [MomentScales d] {x y : ℝ} (hxy : (x, y) ∈ openBox) (m : ℕ) :
    HasDerivAt (fun s => offDer (hd := hd) hT hR hG hB m 0 (s, y))
      (offDer hT hR hG hB (m + 1) 0 (x, y)) x := by
  have : Fact (1 ≤ ((4 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  have h := hasDerivAtAllLp_offProd_fst (hd := hd) hT hR hG hGc hB hxy m
  exact h.hasDerivAt_ofReal (fun s => allLp_offProd hT hR hG hB m 0 (s, y))
    (allLp_offProd hT hR hG hB (m + 1) 0 (x, y)) 4

/-- `offDer 0 0 = u`. -/
theorem offDer_zero_zero [MomentScales d] (A : ℝ × ℝ) :
    offDer (hd := hd) hT hR hG hB 0 0 A = offU hT hR hG hB A := by
  unfold offDer offU smearedProdL4
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun o => ?_)
  simp [offProd, offTerm, cnt_zero, smearedProd, BoxTest.X]

/-- A finite sum commutes with `toLp`. -/
theorem toLp_finsetSum {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) {f : ι → α → E} (hf : ∀ i, MemLp (f i) p μ)
    (hs : MemLp (fun x => ∑ i ∈ s, f i x) p μ) :
    hs.toLp _ = ∑ i ∈ s, (hf i).toLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.toLp_zero _
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hs' : MemLp (fun x => ∑ i ∈ s, f i x) p μ := memLp_finsetSum s fun i _ => hf i
    rw [← ih hs', ← MemLp.toLp_add]
    rfl

/-- `offDer` is a finite sum of `smearedProdL4` classes. -/
theorem offDer_eq_sum [MomentScales d] (m n : ℕ) (A : ℝ × ℝ) :
    offDer (hd := hd) hT hR hG hB m n A = ∑ J : Fin m → Fin k, ∑ L : Fin n → Fin k,
      smearedProdL4 hT hR (fun i => (offTest hG hB (cnt J i) (cnt L i) i A).cont)
        (fun i => (offTest hG hB (cnt J i) (cnt L i) i A).half)
        (fun i => (offTest hG hB (cnt J i) (cnt L i) i A).supp) := by
  have hm : ∀ (J : Fin m → Fin k) (L : Fin n → Fin k), MemLp (fun o =>
      (offTerm hT hR hG hB (cnt J) (cnt L) A o : ℂ)) 4 (isingLaw T hd : Measure (ℕ → ℝ)) :=
    fun J L => ((allLp_offTerm hT hR hG hB _ _ A) 4).ofReal
  have hm' : ∀ J : Fin m → Fin k, MemLp (fun o => ∑ L : Fin n → Fin k,
      (offTerm hT hR hG hB (cnt J) (cnt L) A o : ℂ)) 4 (isingLaw T hd : Measure (ℕ → ℝ)) :=
    fun J => memLp_finsetSum _ fun L _ => hm J L
  have hall : MemLp (fun o => ∑ J : Fin m → Fin k, ∑ L : Fin n → Fin k,
      (offTerm hT hR hG hB (cnt J) (cnt L) A o : ℂ)) 4 (isingLaw T hd : Measure (ℕ → ℝ)) :=
    memLp_finsetSum _ fun J _ => hm' J
  have e : offDer (hd := hd) hT hR hG hB m n A = hall.toLp _ := by
    unfold offDer
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun o => ?_)
    simp [offProd]
  rw [e, toLp_finsetSum _ hm' hall]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [toLp_finsetSum _ (hm J) (hm' J)]
  rfl

include hGc in
theorem continuous_offDer [MomentScales d]
    (m n : ℕ) : Continuous (offDer (hd := hd) hT hR hG hB m n) := by
  have e : offDer (hd := hd) hT hR hG hB m n = fun A => ∑ J : Fin m → Fin k,
      ∑ L : Fin n → Fin k,
      smearedProdL4 hT hR (fun i => (offTest hG hB (cnt J i) (cnt L i) i A).cont)
        (fun i => (offTest hG hB (cnt J i) (cnt L i) i A).half)
        (fun i => (offTest hG hB (cnt J i) (cnt L i) i A).supp) :=
    funext fun A => offDer_eq_sum hT hR hG hB m n A
  rw [e]
  refine continuous_finsetSum _ fun J _ => continuous_finsetSum _ fun L _ => ?_
  exact continuous_smearedProdL4 hT hR (fun A i => (offTest hG hB (cnt J i) (cnt L i) i A).cont)
    (fun A i => (offTest hG hB (cnt J i) (cnt L i) i A).half)
    (fun A i => (offTest hG hB (cnt J i) (cnt L i) i A).supp)
    (supCont_offTest hG hGc hB (cnt J) (cnt L))

/-- The uniform constant `(k+1)⁴ ∏ᵢ momK d (R i) (2^k·4) · B`. -/
noncomputable def offN (d : ℕ) {k : ℕ} (R : Fin k → ℕ) (B : ℝ) : ℝ :=
  ((k : ℝ) + 1) ^ 4 * ∏ i, (momK d (R i) ((2 ^ k * 4 : ℕ) : ℝ) * B)

theorem offN_nonneg (d : ℕ) {k : ℕ} (R : Fin k → ℕ) {B : ℝ} (hB0 : 0 ≤ B) : 0 ≤ offN d R B := by
  unfold offN
  exact mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ => mul_nonneg (momK_nonneg _ _ _) hB0)

/-- One term is bounded by `∏ᵢ momK d (R i) (2^k·4) · B` in `L⁴`. -/
theorem eLpNorm_offTerm_le [MomentScales d] {B : ℝ} (hB0 : 0 ≤ B)
    (hBd : ∀ p ≤ 2, ∀ q ≤ 2, ∀ i z, |iterD a b p q (G0 i) z| ≤ B) {P Q : Fin k → ℕ}
    (hP : ∀ i, P i ≤ 2) (hQ : ∀ i, Q i ≤ 2) (A : ℝ × ℝ) :
    eLpNorm (offTerm hT hR hG hB P Q A) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (∏ i, (momK d (R i) ((2 ^ k * 4 : ℕ) : ℝ) * B)) := by
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (momK_nonneg _ _ _) hB0]
  have hX : ∀ i, eLpNorm ((offTest hG hB (P i) (Q i) i A).X hT (hR i))
      ((2 ^ k * 4 : ℕ) : ℝ≥0∞) (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (momK d (R i) ((2 ^ k * 4 : ℕ) : ℝ) * B) := fun i => by
    have h := eLpNorm_sum_X_le (hd := hd) hT (hR i) (m := 1) (fun _ => 1)
      (fun _ => offTest hG hB (P i) (Q i) i A) hB0
      (fun z _ => by simpa [offTest_f] using hBd _ (hP i) _ (hQ i) i _)
      (p := 2 ^ k * 4) (by have := Nat.one_le_two_pow (n := k); omega)
    simpa using h
  exact eLpNorm_prod_le _ (fun i => aestronglyMeasurable_X hT (hR i) _) 4 (by norm_num) _ hX

/-- **The uniform bound** `‖offDer m n A‖ ≤ offN` for `m, n ≤ 2`. -/
theorem norm_offDer_le [MomentScales d] {B : ℝ} (hB0 : 0 ≤ B)
    (hBd : ∀ p ≤ 2, ∀ q ≤ 2, ∀ i z, |iterD a b p q (G0 i) z| ≤ B) {m n : ℕ} (hm : m ≤ 2)
    (hn : n ≤ 2) (A : ℝ × ℝ) : ‖offDer (hd := hd) hT hR hG hB m n A‖ ≤ offN d R B := by
  set P0 := ∏ i, (momK d (R i) ((2 ^ k * 4 : ℕ) : ℝ) * B)
  have hP0 : 0 ≤ P0 := Finset.prod_nonneg fun i _ => mul_nonneg (momK_nonneg _ _ _) hB0
  unfold offDer
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (offN_nonneg d R hB0) ?_
  refine (eLpNorm_congr_norm_ae
    ((allLp_offProd hT hR hG hB m n A 4).ofReal (K := ℂ)).aestronglyMeasurable
    (allLp_offProd hT hR hG hB m n A).aestronglyMeasurable
    (Eventually.of_forall fun o => by simp)).trans_le ?_
  rw [show ((4 : ℕ) : ℝ≥0∞) = 4 by norm_num]
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have e1 : offProd hT hR hG hB m n A = ∑ J : Fin m → Fin k,
      ∑ L : Fin n → Fin k, offTerm hT hR hG hB (cnt J) (cnt L) A := by
    funext o; simp [offProd, Finset.sum_apply]
  calc eLpNorm (offProd hT hR hG hB m n A) 4 (isingLaw T hd : Measure (ℕ → ℝ))
      ≤ ∑ J : Fin m → Fin k, eLpNorm (∑ L : Fin n → Fin k,
          offTerm hT hR hG hB (cnt J) (cnt L) A) 4 (isingLaw T hd : Measure (ℕ → ℝ)) := by
        rw [e1]; exact eLpNorm_sum_le h4
    _ ≤ ∑ J : Fin m → Fin k, ∑ L : Fin n → Fin k, ENNReal.ofReal P0 := by
        refine Finset.sum_le_sum fun J _ => (eLpNorm_sum_le h4).trans
          (Finset.sum_le_sum fun L _ => ?_)
        exact eLpNorm_offTerm_le hT hR hG hB hB0 hBd (fun i => (cnt_le J i).trans hm)
          (fun i => (cnt_le L i).trans hn) A
    _ = ENNReal.ofReal (((k : ℝ) ^ m * (k : ℝ) ^ n) * P0) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast]
        push_cast; ring
    _ ≤ ENNReal.ofReal (offN d R B) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold offN
        refine mul_le_mul_of_nonneg_right ?_ hP0
        have hk : (k : ℝ) ≤ k + 1 := by linarith
        have h1 : (1 : ℝ) ≤ k + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
        calc (k : ℝ) ^ m * (k : ℝ) ^ n ≤ ((k : ℝ) + 1) ^ m * ((k : ℝ) + 1) ^ n := by gcongr
          _ ≤ ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
              gcongr
          _ = ((k : ℝ) + 1) ^ 4 := by ring

end Family4

/-! ## The Leibniz rule on the box -/

section LeibnizBox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The mixed derivatives needed for `OffsetDerivs`, only on the open box `(-3/2, 3/2)²`:
`∂₁` along the outer row `j = 0`, `∂₂` everywhere, all `W i j` continuous. -/
structure BoxDerivs (W : ℕ → ℕ → ℝ × ℝ → E) : Prop where
  dx : ∀ i < 2, ∀ x y, (x, y) ∈ openBox →
    HasDerivAt (fun s => W i 0 (s, y)) (W (i + 1) 0 (x, y)) x
  dy : ∀ i ≤ 2, ∀ j < 2, ∀ x y, (x, y) ∈ openBox →
    HasDerivAt (fun t => W i j (x, t)) (W i (j + 1) (x, y)) y
  cont : ∀ i ≤ 2, ∀ j ≤ 2, Continuous (W i j)

variable {c₁ c₂ : ℕ → ℝ → ℝ} {W : ℕ → ℕ → ℝ × ℝ → E}

theorem leibQ_dx_box (hc : Cutoff1 c₁) (hW : BoxDerivs W) {m : ℕ} (hm : m < 2) {x y : ℝ}
    (hy : |y| < 3 / 2) :
    HasDerivAt (fun s => leibQ c₁ W m 0 (s, y)) (leibQ c₁ W (m + 1) 0 (x, y)) x := by
  by_cases hx : |x| < 3 / 2
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · have := (hc.deriv 0 (by norm_num) x).smul (hW.dx 0 (by norm_num) x y ⟨hx, hy⟩)
      refine this.congr_deriv ?_
      change _ = c₁ 1 x • W 0 0 (x, y) + c₁ 0 x • W 1 0 (x, y)
      abel
    · have := ((hc.deriv 1 (by norm_num) x).smul (hW.dx 0 (by norm_num) x y ⟨hx, hy⟩)).add
        ((hc.deriv 0 (by norm_num) x).smul (hW.dx 1 (by norm_num) x y ⟨hx, hy⟩))
      refine this.congr_deriv ?_
      change _ = c₁ 2 x • W 0 0 (x, y) + (2 * c₁ 1 x) • W 1 0 (x, y) + c₁ 0 x • W 2 0 (x, y)
      module
  · push Not at hx
    have hx1 : 1 < |x| := by linarith
    rw [leibQ_eq_zero hc (by omega) 0 (A := (x, y)) hx1]
    refine (hasDerivAt_const x (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_one_lt_abs.mem_nhds hx1] with s hs
    exact leibQ_eq_zero hc (by omega) 0 (A := (s, y)) hs

theorem leibQ_dy_box (hc : Cutoff1 c₁) (hW : BoxDerivs W) {m : ℕ} (hm : m ≤ 2) {j : ℕ}
    (hj : j < 2) {x y : ℝ} (hy : |y| < 3 / 2) :
    HasDerivAt (fun t => leibQ c₁ W m j (x, t)) (leibQ c₁ W m (j + 1) (x, y)) y := by
  by_cases hx : |x| < 3 / 2
  · rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · exact (hW.dy 0 (by norm_num) j hj x y ⟨hx, hy⟩).const_smul (c₁ 0 x)
    · exact ((hW.dy 0 (by norm_num) j hj x y ⟨hx, hy⟩).const_smul (c₁ 1 x)).add
        ((hW.dy 1 (by norm_num) j hj x y ⟨hx, hy⟩).const_smul (c₁ 0 x))
    · exact (((hW.dy 0 (by norm_num) j hj x y ⟨hx, hy⟩).const_smul (c₁ 2 x)).add
        ((hW.dy 1 (by norm_num) j hj x y ⟨hx, hy⟩).const_smul (2 * c₁ 1 x))).add
        ((hW.dy 2 (by norm_num) j hj x y ⟨hx, hy⟩).const_smul (c₁ 0 x))
  · push Not at hx
    have hx1 : 1 < |x| := by linarith
    rw [leibQ_eq_zero hc hm (j + 1) (A := (x, y)) hx1]
    have : (fun t => leibQ c₁ W m j (x, t)) = fun _ => 0 := by
      funext t; exact leibQ_eq_zero hc hm j (A := (x, t)) hx1
    rw [this]; exact hasDerivAt_const y 0

theorem leibQ_continuous_box (hc : Cutoff1 c₁) (hW : BoxDerivs W) {m : ℕ} (hm : m ≤ 2) {j : ℕ}
    (hj : j ≤ 2) : Continuous (leibQ c₁ W m j) := by
  have hc' : ∀ i ≤ 2, Continuous (fun B : ℝ × ℝ => c₁ i B.1) :=
    fun i hi => (hc.continuous hi).comp continuous_fst
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
  · exact (hc' 0 (by norm_num)).smul (hW.cont 0 (by norm_num) j hj)
  · exact ((hc' 1 (by norm_num)).smul (hW.cont 0 (by norm_num) j hj)).add
      ((hc' 0 (by norm_num)).smul (hW.cont 1 (by norm_num) j hj))
  · exact (((hc' 2 (by norm_num)).smul (hW.cont 0 (by norm_num) j hj)).add
      ((continuous_const.mul (hc' 1 (by norm_num))).smul (hW.cont 1 (by norm_num) j hj))).add
      ((hc' 0 (by norm_num)).smul (hW.cont 2 (by norm_num) j hj))

theorem leibP_dx_box (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) (hW : BoxDerivs W) {m : ℕ}
    (hm : m < 2) (x y : ℝ) :
    HasDerivAt (fun s => leibP c₁ c₂ W m 0 (s, y)) (leibP c₁ c₂ W (m + 1) 0 (x, y)) x := by
  by_cases hy : |y| < 3 / 2
  · exact (leibQ_dx_box hc₁ hW hm hy).const_smul (c₂ 0 y)
  · push Not at hy
    have h0 : c₂ 0 y = 0 := hc₂.eq_zero (i := 0) (by norm_num) (by linarith)
    simp only [leibP, h0, zero_smul]
    exact hasDerivAt_const x 0

theorem leibP_dy_box (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) (hW : BoxDerivs W) {m : ℕ}
    (hm : m ≤ 2) {n : ℕ} (hn : n < 2) (x y : ℝ) :
    HasDerivAt (fun t => leibP c₁ c₂ W m n (x, t)) (leibP c₁ c₂ W m (n + 1) (x, y)) y := by
  by_cases hy : |y| < 3 / 2
  · have hQ0 := leibQ_dy_box hc₁ hW hm (j := 0) (by norm_num) (x := x) hy
    have hQ1 := leibQ_dy_box hc₁ hW hm (j := 1) (by norm_num) (x := x) hy
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · have := (hc₂.deriv 0 (by norm_num) y).smul hQ0
      refine this.congr_deriv ?_
      change _ = c₂ 1 y • leibQ c₁ W m 0 (x, y) + c₂ 0 y • leibQ c₁ W m 1 (x, y)
      abel
    · have := ((hc₂.deriv 1 (by norm_num) y).smul hQ0).add
        ((hc₂.deriv 0 (by norm_num) y).smul hQ1)
      refine this.congr_deriv ?_
      change _ = c₂ 2 y • leibQ c₁ W m 0 (x, y) + (2 * c₂ 1 y) • leibQ c₁ W m 1 (x, y) +
        c₂ 0 y • leibQ c₁ W m 2 (x, y)
      module
  · push Not at hy
    have hy1 : 1 < |y| := by linarith
    rw [leibP_eq_zero_snd hc₂ m (by omega) (A := (x, y)) hy1]
    refine (hasDerivAt_const y (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_one_lt_abs.mem_nhds hy1] with t ht
    exact leibP_eq_zero_snd hc₂ m (by omega) (A := (x, t)) ht

theorem leibP_continuous_box (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) (hW : BoxDerivs W) {m : ℕ}
    (hm : m ≤ 2) {n : ℕ} (hn : n ≤ 2) : Continuous (leibP c₁ c₂ W m n) := by
  have hc : ∀ i ≤ 2, Continuous (fun B : ℝ × ℝ => c₂ i B.2) :=
    fun i hi => (hc₂.continuous hi).comp continuous_snd
  have hQ : ∀ j ≤ 2, Continuous (leibQ c₁ W m j) := fun j hj => leibQ_continuous_box hc₁ hW hm hj
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact (hc 0 (by norm_num)).smul (hQ 0 (by norm_num))
  · exact ((hc 1 (by norm_num)).smul (hQ 0 (by norm_num))).add
      ((hc 0 (by norm_num)).smul (hQ 1 (by norm_num)))
  · exact (((hc 2 (by norm_num)).smul (hQ 0 (by norm_num))).add
      ((continuous_const.mul (hc 1 (by norm_num))).smul (hQ 1 (by norm_num)))).add
      ((hc 0 (by norm_num)).smul (hQ 2 (by norm_num)))

/-- **Product rule with the cutoff, box version**: derivative data of `χ₁(A₁) χ₂(A₂) W₀₀(A)`
from `BoxDerivs W`, with bound `16 K² N`. -/
theorem offsetDerivs_cutoff_box (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) (hW : BoxDerivs W)
    {K N : ℝ} (hK0 : 0 ≤ K) (hN0 : 0 ≤ N) (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K)
    (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K) (hN : ∀ i ≤ 2, ∀ j ≤ 2, ∀ A : ℝ × ℝ, ‖W i j A‖ ≤ N) :
    ∃ d : OffsetDerivs (fun A => (((c₁ 0 A.1 * c₂ 0 A.2 : ℝ)) : ℂ) • W 0 0 A),
      d.Bound (16 * K ^ 2 * N) := by
  have hf : (fun A => (((c₁ 0 A.1 * c₂ 0 A.2 : ℝ)) : ℂ) • W 0 0 A) = leibP c₁ c₂ W 0 0 := by
    funext A
    rw [Complex.coe_smul]
    simp only [leibP, leibQ]
    rw [mul_comm, mul_smul]
  rw [hf]
  have hoff : ∀ A ∉ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2, 1 < |A.1| ∨ 1 < |A.2| := fun A hA => by
    by_contra hc
    push Not at hc
    exact hA ⟨⟨by linarith [neg_abs_le A.1], by linarith [le_abs_self A.1]⟩,
      ⟨by linarith [neg_abs_le A.2], by linarith [le_abs_self A.2]⟩⟩
  have hz : ∀ m ≤ 2, ∀ n ≤ 2, ∀ A ∉ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2,
      leibP c₁ c₂ W m n A = 0 := fun m hm n hn A hA => by
    rcases hoff A hA with h | h
    · exact leibP_eq_zero_fst hc₁ hm h
    · exact leibP_eq_zero_snd hc₂ m hn h
  have hN' : ∀ i ≤ 2, ∀ j ≤ 2, ∀ A : ℝ × ℝ, |A.1| ≤ 1 → ‖W i j A‖ ≤ N :=
    fun i hi j hj A _ => hN i hi j hj A
  refine ⟨{ f1 := leibP c₁ c₂ W 1 0, f11 := leibP c₁ c₂ W 2 0, f2 := leibP c₁ c₂ W 0 1,
            f22 := leibP c₁ c₂ W 0 2, f112 := leibP c₁ c₂ W 2 1, f1122 := leibP c₁ c₂ W 2 2,
            cont := leibP_continuous_box hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont1 := leibP_continuous_box hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont11 := leibP_continuous_box hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont2 := leibP_continuous_box hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont22 := leibP_continuous_box hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont112 := leibP_continuous_box hc₁ hc₂ hW (by norm_num) (by norm_num)
            cont1122 := leibP_continuous_box hc₁ hc₂ hW (by norm_num) (by norm_num)
            d1 := leibP_dx_box hc₁ hc₂ hW (m := 0) (by norm_num)
            d11 := leibP_dx_box hc₁ hc₂ hW (m := 1) (by norm_num)
            d2 := leibP_dy_box hc₁ hc₂ hW (m := 0) (by norm_num) (n := 0) (by norm_num)
            d22 := leibP_dy_box hc₁ hc₂ hW (m := 0) (by norm_num) (n := 1) (by norm_num)
            d112 := leibP_dy_box hc₁ hc₂ hW (m := 2) (by norm_num) (n := 0) (by norm_num)
            d1122 := leibP_dy_box hc₁ hc₂ hW (m := 2) (by norm_num) (n := 1) (by norm_num)
            vanish := fun A hA => ⟨hz 0 (by norm_num) 0 (by norm_num) A hA,
              hz 1 (by norm_num) 0 (by norm_num) A hA, hz 0 (by norm_num) 1 (by norm_num) A hA,
              hz 2 (by norm_num) 0 (by norm_num) A hA, hz 2 (by norm_num) 1 (by norm_num) A hA⟩ },
    fun A => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact leibP_norm_le hc₁ hK0 hN0 hK₁ hK₂ hN' (m := 0) (by norm_num) (n := 0) (by norm_num) A
  · exact leibP_norm_le hc₁ hK0 hN0 hK₁ hK₂ hN' (m := 2) (by norm_num) (n := 0) (by norm_num) A
  · exact leibP_norm_le hc₁ hK0 hN0 hK₁ hK₂ hN' (m := 0) (by norm_num) (n := 2) (by norm_num) A
  · exact leibP_norm_le hc₁ hK0 hN0 hK₁ hK₂ hN' (m := 2) (by norm_num) (n := 2) (by norm_num) A

end LeibnizBox

/-! ## R3b-2: offset derivatives of the moved vector -/

section Main

variable (hT : IsSuppDense T ρ) (hR : ∀ i, 1 ≤ R i) (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
  (hGc : ∀ i, HasCompactSupport (G0 i)) (hB : OffsetBox ρ G0 c a b R)

include hGc in
theorem boxDerivs_offDer [MomentScales d] : BoxDerivs (offDer (hd := hd) hT hR hG hB) where
  dx i _ _ _ hxy := offDer_dx hT hR hG hGc hB hxy i
  dy i _ j _ _ _ hxy := offDer_dy hT hR hG hGc hB hxy i j
  cont i _ j _ := continuous_offDer hT hR hG hGc hB i j

include hGc in
/-- **R3b-2: the offset derivatives of the moved vector, with a uniform bound.** For a product
cutoff `χ(A) = c₁(A₁) c₂(A₂)` (`Cutoff1`, derivatives bounded by `K`), smooth compactly supported
base tests `G0` whose shifted supports stay admissible on the box (`OffsetBox`), and `B` bounding
every `|D_b^q D_a^p G0 i|` with `p, q ≤ 2`, the map `A ↦ χ(A) u(A)` has `OffsetDerivs` with bound
`16 K² offN d R B`, `offN d R B = (k+1)⁴ ∏ᵢ momK d (R i) (2^k·4) · B`. The constant depends only on
`K`, `B`, the box radii `R`, `k` and `d`. -/
theorem offsetDerivs_offU [MomentScales d]
    {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) {K : ℝ}
    (hK0 : 0 ≤ K) (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    {B : ℝ} (hB0 : 0 ≤ B) (hBd : ∀ p ≤ 2, ∀ q ≤ 2, ∀ i z, |iterD a b p q (G0 i) z| ≤ B) :
    ∃ D : OffsetDerivs (fun A => (((c₁ 0 A.1 * c₂ 0 A.2 : ℝ)) : ℂ) •
        offU (hd := hd) hT hR hG hB A),
      D.Bound (16 * K ^ 2 * offN d R B) := by
  have e : offU (hd := hd) hT hR hG hB = offDer hT hR hG hB 0 0 :=
    funext fun A => (offDer_zero_zero hT hR hG hB A).symm
  rw [e]
  exact offsetDerivs_cutoff_box hc₁ hc₂ (boxDerivs_offDer hT hR hG hGc hB) hK0
    (offN_nonneg d R hB0) hK₁ hK₂ fun i hi j hj A => norm_offDer_le hT hR hG hB hB0 hBd hi hj A

end Main

end StatMech.Ising.Scaling.LawL4
