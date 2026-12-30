/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetRep

/-!
# Linearity and Test Derivatives of Smeared Fields (rung R3a of the strip-vector bounds)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: the offset derivatives of the outer vectors are computed by
differentiating the tests. On the limit law this rests on one estimate:

* `eLpNorm_sum_smeared_le`: **the sup-norm bound for combinations**: for admissible tests `g_i`
  of one box `A` (`BoxTest`), `‖∑ c_i X(g_i)‖_p ≤ K A p · sup_{[-A,A]^d} |∑ c_i g_i|`.

Consequences:

* `smeared_add_ae`, `smeared_smul_ae`: `X` is linear (a.e.);
* `BoxTest.toLp`, `hasDerivAt_toLp`: if the tests `G s` are differentiable in `s` in the sup norm
  on the cube, with derivative `G' t`, then `s ↦ X(G s)` is differentiable into every `Lᵖ`, with
  derivative `X(G' t)`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology MeasureTheory Set Asymptotics
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open scoped ENNReal

variable {d : ℕ} {T : TestFamily d} {hd : 2 < d} {Rs : SiteReflection d} {ρ : RealReflection Rs}

/-- An admissible test of box radius `A`: continuous, supported in the closed positive half and in
the cube `[-A, A]^d`. -/
structure BoxTest (ρ : RealReflection Rs) (A : ℕ) where
  /-- The test function. -/
  f : (Fin d → ℝ) → ℝ
  cont : Continuous f
  half : ∀ z, f z ≠ 0 → 0 ≤ ρ.L z
  supp : SupportedIn (A : ℝ) f

namespace BoxTest

variable {A : ℕ}

/-- The smeared field of an admissible test. -/
noncomputable def X (hT : IsSuppDense T ρ) (hA : 1 ≤ A) (g : BoxTest ρ A) (x : ℕ → ℝ) : ℝ :=
  smeared hT hA g.cont g.half g.supp x

/-- The sum of two admissible tests. -/
def add (g g' : BoxTest ρ A) : BoxTest ρ A where
  f z := g.f z + g'.f z
  cont := g.cont.add g'.cont
  half z hz := by
    by_cases h : g.f z = 0
    · exact g'.half z (by simpa [h] using hz)
    · exact g.half z h
  supp y hy := by
    by_cases h : g.f y = 0
    · exact g'.supp y (by simpa [h] using hy)
    · exact g.supp y h

/-- A real multiple of an admissible test. -/
def smul (c : ℝ) (g : BoxTest ρ A) : BoxTest ρ A where
  f z := c * g.f z
  cont := continuous_const.mul g.cont
  half z hz := g.half z (right_ne_zero_of_mul hz)
  supp y hy := g.supp y (right_ne_zero_of_mul hy)

end BoxTest

open BoxTest

variable {A : ℕ}

theorem aestronglyMeasurable_X [MomentScales d]
    (hT : IsSuppDense T ρ) (hA : 1 ≤ A) (g : BoxTest ρ A) :
    AEStronglyMeasurable (g.X hT hA) (isingLaw T hd : Measure (ℕ → ℝ)) :=
  aestronglyMeasurable_smeared hT hA g.cont g.half g.supp

theorem memLp_X [MomentScales d] (hT : IsSuppDense T ρ) (hA : 1 ≤ A) (g : BoxTest ρ A) (p : ℕ) :
    MemLp (g.X hT hA) p (isingLaw T hd : Measure (ℕ → ℝ)) :=
  memLp_smeared hT hA g.cont g.half g.supp p

/-- A positive `ε` with `ofReal (K ε S) + ofReal (K ε S) ≤ η`. -/
theorem exists_eps_double_le {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (K * (S * ε)) + ENNReal.ofReal (K * (S * ε)) ≤ η := by
  rcases eq_or_ne η ∞ with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · have hη0 := ENNReal.toReal_pos hη.ne' h
    refine ⟨η.toReal / (2 * (K * S + 1)), by positivity, ?_⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_le_iff_le_toReal h).2 ?_
    have h1 : K * (S * (η.toReal / (2 * (K * S + 1)))) ≤ η.toReal / 2 := by
      rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hK hS]
    linarith

/-- **The sup-norm bound for combinations of smeared fields**:
`‖∑ c_i X(g_i)‖_p ≤ K A p · δ` once `|∑ c_i g_i| ≤ δ` on the cube `[-A, A]^d`. -/
theorem eLpNorm_sum_X_le [MomentScales d]
    (hT : IsSuppDense T ρ) (hA : 1 ≤ A) {m : ℕ} (c : Fin m → ℝ)
    (g : Fin m → BoxTest ρ A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∀ z ∈ Law.cube d A, |∑ i, c i * (g i).f z| ≤ δ) {p : ℕ} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ i, c i * (g i).X hT hA x) p (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (momK d A p * δ) := by
  set μ := (isingLaw T hd : Measure (ℕ → ℝ))
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hK := momK_nonneg d A p
  set S : ℝ := ∑ i, |c i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hεη⟩ := exists_eps_double_le hK hS hη
  obtain ⟨n, hn⟩ : ∃ n, (1 / 2 : ℝ) ^ n ≤ ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  set a : Fin m → ℕ := fun i => fieldIdx hT hA (g i).cont (g i).half (g i).supp n
  have ha := fun i => fieldIdx_spec hT hA (g i).cont (g i).half (g i).supp n
  -- the family combination
  have hcombo : eLpNorm (fun x : ℕ → ℝ => ∑ i, c i * x (a i)) p μ ≤
      ENNReal.ofReal (momK d A p * (δ + S * ε)) := by
    refine eLpNorm_combo_le T hd c a (fun i => (ha i).1) (by positivity) (fun z hz => ?_) hp
    have hsplit : ∑ i, c i * T.f (a i) z =
        ∑ i, c i * (g i).f z + ∑ i, c i * (T.f (a i) z - (g i).f z) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add (hsmall z hz) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (((ha i).2.2 z hz).trans hn) (abs_nonneg _)
  -- each approximation error
  have herr : ∀ i, eLpNorm (fun x : ℕ → ℝ => c i * ((g i).X hT hA x - x (a i))) p μ ≤
      ENNReal.ofReal (momK d A p * (|c i| * ε)) := by
    intro i
    have h1 := eLpNorm_sub_smeared_le (hd := hd) hT hA (g i).cont (g i).half (g i).supp
      (ha i).1 hε.le (fun z hz => ((ha i).2.2 z hz).trans hn) hp
    have he : (fun x : ℕ → ℝ => c i * ((g i).X hT hA x - x (a i))) =
        (-c i) • fun x => x (a i) - smeared hT hA (g i).cont (g i).half (g i).supp x := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul, BoxTest.X]; ring
    rw [he, eLpNorm_const_smul]
    calc ‖-c i‖ₑ * eLpNorm (fun x => x (a i) - smeared hT hA (g i).cont (g i).half (g i).supp x) p μ
        ≤ ‖-c i‖ₑ * ENNReal.ofReal (momK d A p * ε) := mul_le_mul_right h1 _
      _ = ENNReal.ofReal (momK d A p * (|c i| * ε)) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_neg, ← ENNReal.ofReal_mul (abs_nonneg _)]
        ring_nf
  have hsum : eLpNorm (∑ i, fun x : ℕ → ℝ => c i * ((g i).X hT hA x - x (a i))) p μ ≤
      ENNReal.ofReal (momK d A p * (S * ε)) := by
    refine (eLpNorm_sum_le hp1).trans ?_
    refine (Finset.sum_le_sum fun i _ => herr i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsplit : (fun x => ∑ i, c i * (g i).X hT hA x) =
      (fun x : ℕ → ℝ => ∑ i, c i * x (a i)) +
        ∑ i, fun x : ℕ → ℝ => c i * ((g i).X hT hA x - x (a i)) := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  calc eLpNorm ((fun x : ℕ → ℝ => ∑ i, c i * x (a i)) +
        ∑ i, fun x : ℕ → ℝ => c i * ((g i).X hT hA x - x (a i))) p μ
      ≤ ENNReal.ofReal (momK d A p * (δ + S * ε)) + ENNReal.ofReal (momK d A p * (S * ε)) :=
        (eLpNorm_add_le hp1).trans (add_le_add hcombo hsum)
    _ = ENNReal.ofReal (momK d A p * δ) + (ENNReal.ofReal (momK d A p * (S * ε)) +
          ENNReal.ofReal (momK d A p * (S * ε))) := by
        rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity), add_assoc]
    _ ≤ ENNReal.ofReal (momK d A p * δ) + η := add_le_add le_rfl hεη

/-! ## Linearity -/

/-- Two smeared fields whose tests agree on the cube agree almost everywhere; more generally
`∑ c_i X(g_i) = 0` a.e. once `∑ c_i g_i = 0` on the cube. -/
theorem sum_X_ae_eq_zero [MomentScales d]
    (hT : IsSuppDense T ρ) (hA : 1 ≤ A) {m : ℕ} (c : Fin m → ℝ)
    (g : Fin m → BoxTest ρ A) (h0 : ∀ z ∈ Law.cube d A, ∑ i, c i * (g i).f z = 0) :
    (fun x => ∑ i, c i * (g i).X hT hA x) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] 0 := by
  have h := eLpNorm_sum_X_le (hd := hd) hT hA c g le_rfl (fun z hz => by rw [h0 z hz, abs_zero])
    le_rfl
  rw [mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
  exact (eLpNorm_eq_zero_iff one_ne_zero).1 (by simpa using h)

/-- **Linearity of the smeared field**: `X(g + c g') = X(g) + c X(g')` almost everywhere. -/
theorem X_add_smul_ae [MomentScales d]
    (hT : IsSuppDense T ρ) (hA : 1 ≤ A) (g g' : BoxTest ρ A) (c : ℝ) :
    (g.add (g'.smul c)).X hT hA =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
      fun x => g.X hT hA x + c * g'.X hT hA x := by
  have h := sum_X_ae_eq_zero (hd := hd) hT hA ![1, -1, -c] ![g.add (g'.smul c), g, g']
    (fun z _ => by simp [Fin.sum_univ_three, BoxTest.add, BoxTest.smul])
  filter_upwards [h] with x hx
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at hx
  linarith

/-! ## Derivatives in the tests -/

/-- The smeared field of an admissible test as an element of `Lᵖ`. -/
noncomputable def BoxTest.toLp [MomentScales d]
    (hT : IsSuppDense T ρ) (hA : 1 ≤ A) (p : ℕ) (g : BoxTest ρ A) :
    Lp ℝ p (isingLaw T hd : Measure (ℕ → ℝ)) :=
  (memLp_X hT hA g p).toLp _

theorem BoxTest.coeFn_toLp [MomentScales d]
    (hT : IsSuppDense T ρ) (hA : 1 ≤ A) (p : ℕ) (g : BoxTest ρ A) :
    (g.toLp (hd := hd) hT hA p : (ℕ → ℝ) → ℝ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
      g.X hT hA :=
  MemLp.coeFn_toLp _

/-- **Lipschitz bound in `Lᵖ`**: `‖X(g) - X(g')‖_p ≤ K A p · sup_{[-A,A]^d} |g - g'|`. -/
theorem BoxTest.norm_toLp_sub_le [MomentScales d] (hT : IsSuppDense T ρ) (hA : 1 ≤ A) {p : ℕ}
    [Fact (1 ≤ (p : ℝ≥0∞))] (g g' : BoxTest ρ A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgg : ∀ z ∈ Law.cube d A, |g.f z - g'.f z| ≤ δ) :
    ‖g.toLp (hd := hd) hT hA p - g'.toLp hT hA p‖ ≤ momK d A p * δ := by
  have hp : 1 ≤ p := by have := (Fact.out : (1 : ℝ≥0∞) ≤ p); exact_mod_cast this
  rw [Lp.norm_def]
  have hae : ((g.toLp (hd := hd) hT hA p - g'.toLp hT hA p : Lp ℝ p _) : (ℕ → ℝ) → ℝ)
      =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
      fun x => ∑ i, ![1, -1] i * (![g, g'] i).X hT hA x := by
    filter_upwards [Lp.coeFn_sub (g.toLp (hd := hd) hT hA p) (g'.toLp hT hA p),
      g.coeFn_toLp (hd := hd) hT hA p, g'.coeFn_toLp (hd := hd) hT hA p] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  rw [eLpNorm_congr_ae hae]
  refine ENNReal.toReal_le_of_le_ofReal (by have := momK_nonneg d A p; positivity) ?_
  exact eLpNorm_sum_X_le hT hA ![1, -1] ![g, g'] hδ
    (fun z hz => by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hgg z hz) hp

/-- **Differentiating the test**: if `G s` is differentiable at `t` in the sup norm on the cube,
with derivative `G' t`, then `s ↦ X(G s)` is differentiable at `t` in `Lᵖ`, with derivative
`X(G' t)`. -/
theorem BoxTest.hasDerivAt_toLp [MomentScales d] (hT : IsSuppDense T ρ) (hA : 1 ≤ A) {p : ℕ}
    [Fact (1 ≤ (p : ℝ≥0∞))] {G : ℝ → BoxTest ρ A} {G' : BoxTest ρ A} {t : ℝ}
    (hG : ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ z ∈ Law.cube d A,
      |(G s).f z - (G t).f z - (s - t) * G'.f z| ≤ ε * |s - t|) :
    HasDerivAt (fun s => (G s).toLp (hd := hd) hT hA p) (G'.toLp hT hA p) t := by
  have hp : 1 ≤ p := by have := (Fact.out : (1 : ℝ≥0∞) ≤ p); exact_mod_cast this
  have hK := momK_nonneg d A p
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff_forall_isBigOWith]
  intro c hc
  rw [isBigOWith_iff]
  filter_upwards [hG (c / (momK d A p + 1)) (by positivity)] with s hs
  rw [Lp.norm_def, Real.norm_eq_abs]
  have hae : (((G s).toLp (hd := hd) hT hA p - (G t).toLp hT hA p -
      (s - t) • G'.toLp hT hA p : Lp ℝ p _) : (ℕ → ℝ) → ℝ)
      =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
      fun x => ∑ i, ![1, -1, -(s - t)] i * (![G s, G t, G'] i).X hT hA x := by
    filter_upwards [Lp.coeFn_sub ((G s).toLp (hd := hd) hT hA p - (G t).toLp hT hA p)
        ((s - t) • G'.toLp (hd := hd) hT hA p),
      Lp.coeFn_sub ((G s).toLp (hd := hd) hT hA p) ((G t).toLp hT hA p),
      Lp.coeFn_smul (s - t) (G'.toLp (hd := hd) hT hA p),
      (G s).coeFn_toLp (hd := hd) hT hA p, (G t).coeFn_toLp (hd := hd) hT hA p,
      G'.coeFn_toLp (hd := hd) hT hA p] with x h1 h2 h3 h4 h5 h6
    simp only [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [eLpNorm_congr_ae hae]
  have hb := eLpNorm_sum_X_le (hd := hd) hT hA ![1, -1, -(s - t)] ![G s, G t, G']
    (δ := c / (momK d A p + 1) * |s - t|) (by positivity)
    (fun z hz => by
      have := hs z hz
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      convert this using 2; ring) hp
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hb).trans ?_
  have h1 : momK d A p * (c / (momK d A p + 1)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc momK d A p * (c / (momK d A p + 1) * |s - t|)
      = momK d A p * (c / (momK d A p + 1)) * |s - t| := by ring
    _ ≤ c * |s - t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

end StatMech.Ising.Scaling.LawL4
