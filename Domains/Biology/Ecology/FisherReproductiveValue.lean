/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fisher's reproductive value

Proves R. A. Fisher's normalization and balance ODE for reproductive value and the exact
exponential growth law `V(t) = e^{rt} V(0)` for total reproductive value under the continuous
McKendrick–von Foerster equation in characteristic form (R. A. Fisher, *The Genetical Theory of
Natural Selection*, Clarendon Press, 1930, ch. II, pp. 27–30).

## Proof overview
1. `reproductiveValue_zero_and_hasDerivAt`: `v(0) = 1` follows directly from `l(0) = 1` and the
   characteristic equation. For `x > 0`, choosing `M = max ω (x + 1)` replaces the improper
   integral `∫_u^∞` by `∫_u^M` on a neighborhood of `x`, allowing the fundamental theorem of
   calculus (`intervalIntegral.integral_hasDerivAt_left`) plus the product and quotient rules.
2. `totalReproductiveValue_eq`: along characteristics `s ↦ n(x₀ + s, t₀ + s) / l(x₀ + s)`, the
   right derivative vanishes, so `constant_of_has_deriv_right_zero` gives the exact characteristic
   solution. Splitting `V(t) = ∫_0^{ω+t} = ∫_0^t + ∫_t^{ω+t}` and applying Fubini's theorem
   (`intervalIntegral_intervalIntegral_swap`) cancels the birth-cohort and survivor-cohort double
   integrals identically, without differentiating `V(t)`.
-/

@[expose] public section

namespace Domains.Biology.Ecology.FisherReproductiveValue

open MeasureTheory Set Real Filter Topology

/-- Fisher's **reproductive value** at age `x`:
`v(x) = (e^{rx} / l(x)) ∫_x^∞ e^{-ry} l(y) b(y) dy`. -/
noncomputable def reproductiveValue (l b : ℝ → ℝ) (r x : ℝ) : ℝ :=
  exp (r * x) / l x * ∫ y in Ioi x, exp (-(r * y)) * l y * b y

/-- Standing hypotheses on a **continuous life table** with last reproductive age `ω > 0`. -/
structure IsLifeTable (l μ b : ℝ → ℝ) (ω r : ℝ) : Prop where
  pos_omega : 0 < ω
  l_zero : l 0 = 1
  l_pos : ∀ x, 0 ≤ x → 0 < l x
  continuousOn_mu : ContinuousOn μ (Ici 0)
  hasDerivWithinAt_l : ∀ x, 0 ≤ x → HasDerivWithinAt l (-(μ x * l x)) (Ici 0) x
  continuousOn_b : ContinuousOn b (Ici 0)
  b_nonneg : ∀ x, 0 ≤ x → 0 ≤ b x
  b_eq_zero : ∀ x, ω < x → b x = 0
  char_eq : ∫ x in Ioi 0, exp (-(r * x)) * l x * b x = 1

section Helpers

variable {l μ b : ℝ → ℝ} {ω r : ℝ}

private lemma continuousOn_l (h : IsLifeTable l μ b ω r) : ContinuousOn l (Ici 0) :=
  fun x hx => (h.hasDerivWithinAt_l x hx).continuousWithinAt

private lemma continuousOn_kernel (h : IsLifeTable l μ b ω r) :
    ContinuousOn (fun y => exp (-(r * y)) * l y * b y) (Ici 0) := by
  have hexp : ContinuousOn (fun y => exp (-(r * y))) (Ici 0) := by fun_prop
  exact (hexp.mul (continuousOn_l h)).mul h.continuousOn_b

private lemma kernel_eq_zero_of_gt (h : IsLifeTable l μ b ω r) {y : ℝ} (hy : ω < y) :
    exp (-(r * y)) * l y * b y = 0 := by
  rw [h.b_eq_zero y hy, mul_zero]

private lemma Icc_sub_Ici {a b : ℝ} (ha : 0 ≤ a) : Icc a b ⊆ Ici 0 :=
  fun _ hx => ha.trans hx.1

private lemma setIntegral_Ioi_kernel_eq_intervalIntegral (h : IsLifeTable l μ b ω r)
    {u M : ℝ} (hu : 0 ≤ u) (huM : u ≤ M) (hωM : ω ≤ M) :
    ∫ y in Ioi u, exp (-(r * y)) * l y * b y =
      ∫ y in u..M, exp (-(r * y)) * l y * b y := by
  let g : ℝ → ℝ := fun y => exp (-(r * y)) * l y * b y
  change ∫ y in Ioi u, g y = ∫ y in u..M, g y
  have hunion : Ioi u = Ioc u M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi huM).symm
  have hdisj : Disjoint (Ioc u M) (Ioi M) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact not_lt_of_ge hy1.2 hy2
  have hint1 : IntegrableOn g (Ioc u M) :=
    ((continuousOn_kernel h).mono (Icc_sub_Ici hu)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hzero : ∀ y ∈ Ioi M, g y = 0 := fun y hy =>
    kernel_eq_zero_of_gt h (lt_of_le_of_lt hωM hy)
  have hint2 : IntegrableOn g (Ioi M) :=
    (integrableOn_zero (s := Ioi M)).congr_fun (fun y hy => (hzero y hy).symm) measurableSet_Ioi
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
    setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero, intervalIntegral.integral_of_le huM]

private lemma reproductiveValue_eq_zero_of_gt (h : IsLifeTable l μ b ω r) {x : ℝ} (hx : ω < x) :
    reproductiveValue l b r x = 0 := by
  unfold reproductiveValue
  rw [setIntegral_eq_zero_of_forall_eq_zero
    (fun y hy => kernel_eq_zero_of_gt h (hx.trans hy)), mul_zero]

private lemma continuousOn_reproductiveValue (h : IsLifeTable l μ b ω r) :
    ContinuousOn (reproductiveValue l b r) (Ici 0) := by
  intro x hx
  let g : ℝ → ℝ := fun y => exp (-(r * y)) * l y * b y
  let M : ℝ := max ω (x + 1)
  have hωM : ω ≤ M := le_max_left _ _
  have h0M : 0 ≤ M := le_trans h.pos_omega.le hωM
  have hint : IntegrableOn g (uIcc 0 M) volume := by
    rw [uIcc_of_le h0M]
    exact ((continuousOn_kernel h).mono (Icc_sub_Ici le_rfl)).integrableOn_Icc
  have hprim : ContinuousOn (fun u => ∫ y in 0..u, g y) (Icc 0 M) := by
    have hp := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le h0M] at hp
  have htail : ContinuousOn (fun u => ∫ y in u..M, g y) (Icc 0 M) := by
    have heq : EqOn (fun u => ∫ y in u..M, g y)
        (fun u => (∫ y in 0..M, g y) - ∫ y in 0..u, g y) (Icc 0 M) := by
      intro u hu
      have h1 : IntervalIntegrable g volume 0 u :=
        ((continuousOn_kernel h).mono (Icc_sub_Ici le_rfl)).intervalIntegrable_of_Icc hu.1
      have h2 : IntervalIntegrable g volume u M :=
        ((continuousOn_kernel h).mono (Icc_sub_Ici hu.1)).intervalIntegrable_of_Icc hu.2
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    exact (continuousOn_const.sub hprim).congr heq
  have hIoi_eq : ∀ u ∈ Icc 0 M, ∫ y in Ioi u, g y = ∫ y in u..M, g y :=
    fun u hu => setIntegral_Ioi_kernel_eq_intervalIntegral h hu.1 hu.2 hωM
  have hIoi_cont : ContinuousWithinAt (fun u => ∫ y in Ioi u, g y) (Ici 0) x := by
    have hmem : Icc 0 M ∈ 𝓝[Ici 0] x := by
      have hsub : Ici 0 ∩ Iio (x + 1) ⊆ Icc 0 M := by
        intro u hu
        exact ⟨hu.1, le_trans (le_of_lt hu.2) (le_max_right _ _)⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0)
        (Iio_mem_nhds (by linarith))) hsub
    have hxM : x ∈ Icc 0 M := ⟨hx, le_trans (by linarith) (le_max_right _ _)⟩
    exact ((htail.congr hIoi_eq) x hxM).mono_of_mem_nhdsWithin hmem
  have hpre : ContinuousWithinAt (fun u => exp (r * u) / l u) (Ici 0) x := by
    have hexp : ContinuousWithinAt (fun u => exp (r * u)) (Ici 0) x := by fun_prop
    exact hexp.div (continuousOn_l h x hx) (h.l_pos x hx).ne'
  exact hpre.mul hIoi_cont

private lemma mul_l_reproductiveValue (h : IsLifeTable l μ b ω r) {u : ℝ} (hu : 0 ≤ u) :
    l u * reproductiveValue l b r u =
      exp (r * u) * (1 - ∫ z in 0..u, exp (-(r * z)) * l z * b z) := by
  let g : ℝ → ℝ := fun y => exp (-(r * y)) * l y * b y
  let M : ℝ := max ω u
  have h0M : 0 ≤ M := le_trans h.pos_omega.le (le_max_left _ _)
  have h1 : IntervalIntegrable g volume 0 u :=
    ((continuousOn_kernel h).mono (Icc_sub_Ici le_rfl)).intervalIntegrable_of_Icc hu
  have h2 : IntervalIntegrable g volume u M :=
    ((continuousOn_kernel h).mono (Icc_sub_Ici hu)).intervalIntegrable_of_Icc (le_max_right _ _)
  have hchar : ∫ y in 0..M, g y = 1 := by
    rw [← setIntegral_Ioi_kernel_eq_intervalIntegral h le_rfl h0M (le_max_left _ _)]
    exact h.char_eq
  have hsplit : (∫ y in 0..u, g y) + ∫ y in Ioi u, g y = 1 := by
    rw [setIntegral_Ioi_kernel_eq_intervalIntegral h hu (le_max_right _ _) (le_max_left _ _),
      intervalIntegral.integral_add_adjacent_intervals h1 h2, hchar]
  have htail : ∫ y in Ioi u, g y = 1 - ∫ z in 0..u, g z := by linarith
  unfold reproductiveValue
  change l u * (exp (r * u) / l u * ∫ y in Ioi u, g y) = _
  rw [htail]
  dsimp only [g]
  have hl : l u ≠ 0 := (h.l_pos u hu).ne'
  field_simp

private lemma shift_reproductiveValue (h : IsLifeTable l μ b ω r) {u t : ℝ}
    (hu : 0 ≤ u) (ht : 0 ≤ t) :
    l (u + t) / l u * reproductiveValue l b r (u + t) =
      exp (r * t) * reproductiveValue l b r u -
        ∫ s in 0..t, exp (r * (t - s)) * (l (u + s) / l u) * b (u + s) := by
  let g : ℝ → ℝ := fun y => exp (-(r * y)) * l y * b y
  let M : ℝ := max ω (u + t)
  have huut : u ≤ u + t := by linarith
  have h1 : IntervalIntegrable g volume u (u + t) :=
    ((continuousOn_kernel h).mono (Icc_sub_Ici hu)).intervalIntegrable_of_Icc huut
  have h2 : IntervalIntegrable g volume (u + t) M :=
    ((continuousOn_kernel h).mono (Icc_sub_Ici (by linarith))).intervalIntegrable_of_Icc
      (le_max_right _ _)
  have hsplit : ∫ y in Ioi u, g y = (∫ y in u..(u + t), g y) + ∫ y in Ioi (u + t), g y := by
    rw [setIntegral_Ioi_kernel_eq_intervalIntegral h hu (le_trans huut (le_max_right _ _))
        (le_max_left _ _),
      setIntegral_Ioi_kernel_eq_intervalIntegral h (by linarith) (le_max_right _ _)
        (le_max_left _ _),
      intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hshift : ∫ y in u..(u + t), g y = ∫ s in 0..t, g (u + s) := by
    rw [intervalIntegral.integral_comp_add_left g u (a := 0) (b := t), add_zero]
  have hmul_int :
      exp (r * (u + t)) / l u * ∫ s in 0..t, g (u + s) =
      ∫ s in 0..t, exp (r * (t - s)) * (l (u + s) / l u) * b (u + s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [g]
    have hexp : exp (r * (u + t)) * exp (-(r * (u + s))) = exp (r * (t - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hl : l u ≠ 0 := (h.l_pos u hu).ne'
    calc exp (r * (u + t)) / l u * (exp (-(r * (u + s))) * l (u + s) * b (u + s))
        = (exp (r * (u + t)) * exp (-(r * (u + s)))) * (l (u + s) / l u) * b (u + s) := by
          field_simp
      _ = exp (r * (t - s)) * (l (u + s) / l u) * b (u + s) := by rw [hexp]
  have hlu : l u ≠ 0 := (h.l_pos u hu).ne'
  have hlut : l (u + t) ≠ 0 := (h.l_pos (u + t) (by linarith)).ne'
  have hLHS :
      exp (r * (u + t)) / l u * ∫ y in Ioi u, g y = exp (r * t) * reproductiveValue l b r u := by
    unfold reproductiveValue
    change exp (r * (u + t)) / l u * ∫ y in Ioi u, g y =
      exp (r * t) * (exp (r * u) / l u * ∫ y in Ioi u, g y)
    have hexp : exp (r * (u + t)) = exp (r * t) * exp (r * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hRHS2 :
      exp (r * (u + t)) / l u * ∫ y in Ioi (u + t), g y =
      l (u + t) / l u * reproductiveValue l b r (u + t) := by
    unfold reproductiveValue
    change exp (r * (u + t)) / l u * ∫ y in Ioi (u + t), g y =
      l (u + t) / l u * (exp (r * (u + t)) / l (u + t) * ∫ y in Ioi (u + t), g y)
    field_simp
  have htot :
      exp (r * (u + t)) / l u * ∫ y in Ioi u, g y =
      exp (r * (u + t)) / l u * (∫ s in 0..t, g (u + s)) +
        exp (r * (u + t)) / l u * ∫ y in Ioi (u + t), g y := by
    rw [← mul_add, ← hshift, ← hsplit]
  rw [hmul_int, hLHS, hRHS2] at htot
  linarith

private lemma char_formula (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    {x₀ t₀ s : ℝ} (hx₀ : 0 ≤ x₀) (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s) :
    n (x₀ + s) (t₀ + s) = l (x₀ + s) / l x₀ * n x₀ t₀ := by
  let φ : ℝ → ℝ := fun u => n (x₀ + u) (t₀ + u) / l (x₀ + u)
  have hφ_cont : ContinuousOn φ (Icc 0 s) := by
    have hmap : ContinuousOn (fun u : ℝ => (x₀ + u, t₀ + u)) (Icc 0 s) := by fun_prop
    have hn_c : ContinuousOn (fun u => n (x₀ + u) (t₀ + u)) (Icc 0 s) :=
      hn.comp hmap (fun u hu => ⟨by change 0 ≤ x₀ + u; linarith [hu.1],
        by change 0 ≤ t₀ + u; linarith [hu.1]⟩)
    have hadd : ContinuousOn (fun u : ℝ => x₀ + u) (Icc 0 s) := by fun_prop
    have hl_c : ContinuousOn (fun u => l (x₀ + u)) (Icc 0 s) :=
      (continuousOn_l h).comp hadd (fun u hu => by change 0 ≤ x₀ + u; linarith [hu.1])
    exact hn_c.div hl_c (fun u hu => (h.l_pos (x₀ + u) (by linarith [hu.1])).ne')
  have hφ_deriv : ∀ u ∈ Ico 0 s, HasDerivWithinAt φ 0 (Ici u) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hxu : 0 ≤ x₀ + u := by linarith
    have htu : 0 ≤ t₀ + u := by linarith
    have hsub : HasDerivWithinAt (fun v : ℝ => v - u) 1 (Ici u) u :=
      ((hasDerivAt_id u).sub_const u).hasDerivWithinAt
    have hn_u : HasDerivWithinAt (fun v => n (x₀ + v) (t₀ + v))
        (-(μ (x₀ + u) * n (x₀ + u) (t₀ + u))) (Ici u) u := by
      have hcomp := HasDerivWithinAt.comp_of_eq (x := u)
        (hchar (x₀ + u) (t₀ + u) hxu htu) hsub
        (fun v hv => by change 0 ≤ v - u; linarith [mem_Ici.mp hv]) (sub_self u).symm
      simpa only [Function.comp_def, mul_one, add_assoc, add_sub_cancel] using hcomp
    have hadd : HasDerivWithinAt (fun v : ℝ => x₀ + v) 1 (Ici u) u :=
      ((hasDerivAt_id u).const_add x₀).hasDerivWithinAt
    have hl_u : HasDerivWithinAt (fun v => l (x₀ + v))
        (-(μ (x₀ + u) * l (x₀ + u))) (Ici u) u := by
      have hcomp := HasDerivWithinAt.comp_of_eq (x := u)
        (h.hasDerivWithinAt_l (x₀ + u) hxu) hadd
        (fun v hv => by change 0 ≤ x₀ + v; linarith [mem_Ici.mp hv]) rfl
      simpa only [Function.comp_def, mul_one] using hcomp
    have hdiv := hn_u.div hl_u (h.l_pos (x₀ + u) hxu).ne'
    have hzero : (-(μ (x₀ + u) * n (x₀ + u) (t₀ + u)) * l (x₀ + u) -
        n (x₀ + u) (t₀ + u) * -(μ (x₀ + u) * l (x₀ + u))) / l (x₀ + u) ^ 2 = 0 := by ring
    rwa [hzero] at hdiv
  have hconst := constant_of_has_deriv_right_zero hφ_cont hφ_deriv s ⟨hs, le_rfl⟩
  simp only [φ, add_zero] at hconst
  have hl_s : l (x₀ + s) ≠ 0 := (h.l_pos (x₀ + s) (by linarith)).ne'
  have hmul := congrArg (l (x₀ + s) * ·) hconst
  rw [mul_div_cancel₀ _ hl_s] at hmul
  rw [hmul]
  ring

private lemma n_eq_birth (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    n x t = l x * n 0 (t - x) := by
  have hc := char_formula h n hn hchar (x₀ := 0) (t₀ := t - x) (s := x) le_rfl (by linarith) hx
  rw [zero_add, sub_add_cancel, h.l_zero, div_one] at hc
  exact hc

private lemma intervalIntegral_indicator_Iic {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (f : ℝ → ℝ) :
    ∫ x in a..b, (Iic c).indicator f x = ∫ x in a..c, f x := by
  rw [intervalIntegral.integral_of_le (hac.trans hcb), intervalIntegral.integral_of_le hac]
  rw [setIntegral_indicator measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_Ioc, mem_Iic]
  constructor
  · rintro ⟨⟨hx1, _⟩, hx2⟩; exact ⟨hx1, hx2⟩
  · rintro ⟨hx1, hx2⟩; exact ⟨⟨hx1, hx2.trans hcb⟩, hx2⟩

private lemma intervalIntegral_indicator_Ici {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (f : ℝ → ℝ) :
    ∫ x in a..b, (Ici c).indicator f x = ∫ x in c..b, f x := by
  rw [intervalIntegral.integral_of_le (hac.trans hcb), intervalIntegral.integral_of_le hcb]
  rw [setIntegral_indicator measurableSet_Ici]
  rcases hac.eq_or_lt with rfl | hlt
  · have h1 : Ioc a b ∩ Ici a = Ioc a b := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici]
      exact ⟨fun h => h.1, fun h => ⟨h, h.1.le⟩⟩
    rw [h1]
  · have h1 : Ioc a b ∩ Ici c = Icc c b := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hlt.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [h1, integral_Icc_eq_integral_Ioc]

private lemma triangle_swap {t : ℝ} (ht : 0 ≤ t) (H : ℝ → ℝ → ℝ)
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 t ×ˢ Icc 0 t)) :
    ∫ u in 0..t, ∫ z in 0..(t - u), H u z =
      ∫ s in 0..t, ∫ z in 0..s, H (s - z) z := by
  have hsq : uIoc 0 t ×ˢ uIoc 0 t ⊆ Icc 0 t ×ˢ Icc 0 t := by
    rw [uIoc_of_le ht]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hcomp : IsCompact (Icc 0 t ×ˢ Icc 0 t) := isCompact_Icc.prod isCompact_Icc
  let S1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ t}
  have hS1_meas : MeasurableSet S1 := (isClosed_le (continuous_fst.add continuous_snd)
    continuous_const).measurableSet
  let F1 : ℝ → ℝ → ℝ := fun u z => S1.indicator (Function.uncurry H) (u, z)
  have hF1_int : IntegrableOn (Function.uncurry F1) (uIoc 0 t ×ˢ uIoc 0 t) :=
    ((hH.integrableOn_compact hcomp).mono_set hsq).indicator hS1_meas
  have hstep1 :
      (∫ u in 0..t, ∫ z in 0..(t - u), H u z) =
      ∫ z in 0..t, ∫ u in 0..(t - z), H u z := by
    have hL : (∫ u in 0..t, ∫ z in 0..(t - u), H u z) = ∫ u in 0..t, ∫ z in 0..t, F1 u z := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht] at hu
      have h_ind : (fun z => F1 u z) = (Iic (t - u)).indicator (fun z => H u z) := by
        funext z
        by_cases hz : z ≤ t - u
        · have hmem : (u, z) ∈ S1 := by change u + z ≤ t; linarith
          simp [F1, hmem, hz]
        · have hmem : (u, z) ∉ S1 := by change ¬(u + z ≤ t); linarith
          simp [F1, hmem, hz]
      rw [h_ind, intervalIntegral_indicator_Iic (by linarith [hu.2]) (by linarith [hu.1])]
    have hR : (∫ z in 0..t, ∫ u in 0..(t - z), H u z) = ∫ z in 0..t, ∫ u in 0..t, F1 u z := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le ht] at hz
      have h_ind : (fun u => F1 u z) = (Iic (t - z)).indicator (fun u => H u z) := by
        funext u
        by_cases hu : u ≤ t - z
        · have hmem : (u, z) ∈ S1 := by change u + z ≤ t; linarith
          simp [F1, hmem, hu]
        · have hmem : (u, z) ∉ S1 := by change ¬(u + z ≤ t); linarith
          simp [F1, hmem, hu]
      rw [h_ind, intervalIntegral_indicator_Iic (by linarith [hz.2]) (by linarith [hz.1])]
    rw [hL, hR, intervalIntegral_intervalIntegral_swap hF1_int]
  let S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS2_meas : MeasurableSet S2 := (isClosed_le continuous_snd continuous_fst).measurableSet
  let H2 : ℝ × ℝ → ℝ := fun p => H (max (p.1 - p.2) 0) p.2
  have hH2_cont : ContinuousOn H2 (Icc 0 t ×ˢ Icc 0 t) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (max (p.1 - p.2) 0, p.2))
        (Icc 0 t ×ˢ Icc 0 t) := by fun_prop
    refine hH.comp hmap fun p hp => ?_
    refine ⟨⟨le_max_right _ _, max_le (by linarith [hp.1.2, hp.2.1]) ht⟩, hp.2⟩
  let F2 : ℝ → ℝ → ℝ := fun s z => S2.indicator H2 (s, z)
  have hF2_int : IntegrableOn (Function.uncurry F2) (uIoc 0 t ×ˢ uIoc 0 t) :=
    ((hH2_cont.integrableOn_compact hcomp).mono_set hsq).indicator hS2_meas
  have hstep2 :
      (∫ z in 0..t, ∫ u in 0..(t - z), H u z) =
      ∫ s in 0..t, ∫ z in 0..s, H (s - z) z := by
    have hL : (∫ z in 0..t, ∫ u in 0..(t - z), H u z) = ∫ z in 0..t, ∫ s in 0..t, F2 s z := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le ht] at hz
      have hshift : ∫ u in 0..(t - z), H u z = ∫ s in z..t, H (s - z) z := by
        have := intervalIntegral.integral_comp_sub_right (fun u => H u z) z (a := z) (b := t)
        simpa [sub_self] using this.symm
      rw [hshift]
      have h_ind : (fun s => F2 s z) = (Ici z).indicator (fun s => H (max (s - z) 0) z) := by
        funext s
        by_cases hs : z ≤ s
        · have hmem : (s, z) ∈ S2 := hs
          simp [F2, H2, hmem, hs]
        · have hmem : (s, z) ∉ S2 := hs
          simp [F2, H2, hmem, hs]
      rw [h_ind, intervalIntegral_indicator_Ici hz.1 hz.2]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hz.2] at hs
      rw [max_eq_left (by linarith [hs.1])]
    have hR : (∫ s in 0..t, ∫ z in 0..s, H (s - z) z) = ∫ s in 0..t, ∫ z in 0..t, F2 s z := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      have h_ind : (fun z => F2 s z) = (Iic s).indicator (fun z => H (max (s - z) 0) z) := by
        funext z
        by_cases hz : z ≤ s
        · have hmem : (s, z) ∈ S2 := hz
          simp [F2, H2, hmem, hz]
        · have hmem : (s, z) ∉ S2 := hz
          simp [F2, H2, hmem, hz]
      rw [h_ind, intervalIntegral_indicator_Iic hs.1 hs.2]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le hs.1] at hz
      rw [max_eq_left (by linarith [hz.2])]
    rw [hL, hR, intervalIntegral_intervalIntegral_swap hF2_int]
  exact hstep1.trans hstep2

end Helpers

section MainTheorems

/-- **Normalization and balance equation of reproductive value** (Fisher 1930, ch. II, pp. 27, 30).
Under `IsLifeTable l μ b ω r`, `v(0) = 1`, and for every `x > 0`,
`v'(x) = (μ(x) + r) v(x) - b(x) v(0)`. -/
public theorem reproductiveValue_zero_and_hasDerivAt {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) :
    reproductiveValue l b r 0 = 1 ∧
      ∀ x, 0 < x → HasDerivAt (reproductiveValue l b r)
        ((μ x + r) * reproductiveValue l b r x - b x * reproductiveValue l b r 0) x := by
  have hv0 : reproductiveValue l b r 0 = 1 := by
    simp [reproductiveValue, h.l_zero, h.char_eq]
  refine ⟨hv0, fun x hx => ?_⟩
  let g : ℝ → ℝ := fun y => exp (-(r * y)) * l y * b y
  let M : ℝ := max ω (x + 1)
  have hxM : x < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hωM : ω ≤ M := le_max_left _ _
  have hIoo_mem : Ioo 0 M ∈ 𝓝 x := Ioo_mem_nhds hx hxM
  have hev : (fun u => ∫ y in Ioi u, g y) =ᶠ[𝓝 x] (fun u => ∫ y in u..M, g y) :=
    Filter.eventually_of_mem hIoo_mem fun u hu =>
      setIntegral_Ioi_kernel_eq_intervalIntegral h hu.1.le hu.2.le hωM
  have hg_cont : ContinuousAt g x :=
    (continuousOn_kernel h).continuousAt (Ici_mem_nhds hx)
  have hg_int : IntervalIntegrable g volume x M :=
    ((continuousOn_kernel h).mono (Icc_sub_Ici hx.le)).intervalIntegrable_of_Icc hxM.le
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    ((continuousOn_kernel h).mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx
  have hint_deriv : HasDerivAt (fun u => ∫ y in Ioi u, g y) (-g x) x :=
    (intervalIntegral.integral_hasDerivAt_left hg_int hg_meas hg_cont).congr_of_eventuallyEq hev
  have hl_deriv : HasDerivAt l (-(μ x * l x)) x :=
    (h.hasDerivWithinAt_l x hx.le).hasDerivAt (Ici_mem_nhds hx)
  have hexp_deriv : HasDerivAt (fun u => exp (r * u)) (exp (r * x) * r) x := by
    have h1 : HasDerivAt (fun u => r * u) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    exact (Real.hasDerivAt_exp (r * x)).comp x h1
  have hpre_deriv : HasDerivAt (fun u => exp (r * u) / l u)
      ((exp (r * x) * r * l x - exp (r * x) * -(μ x * l x)) / l x ^ 2) x :=
    hexp_deriv.div hl_deriv (h.l_pos x hx.le).ne'
  have hmul_deriv := hpre_deriv.mul hint_deriv
  have hval :
      (exp (r * x) * r * l x - exp (r * x) * -(μ x * l x)) / l x ^ 2 *
          (∫ y in Ioi x, g y) +
        exp (r * x) / l x * -g x =
      (μ x + r) * reproductiveValue l b r x - b x * reproductiveValue l b r 0 := by
    rw [hv0, mul_one]
    unfold reproductiveValue
    change (exp (r * x) * r * l x - exp (r * x) * -(μ x * l x)) / l x ^ 2 *
        (∫ y in Ioi x, g y) +
      exp (r * x) / l x * -(exp (-(r * x)) * l x * b x) =
      (μ x + r) * (exp (r * x) / l x * ∫ y in Ioi x, g y) - b x
    have hl : l x ≠ 0 := (h.l_pos x hx.le).ne'
    have hexp_cancel : exp (r * x) * exp (-(r * x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp
    calc exp (r * x) * (((r - -μ x) * ∫ y in Ioi x, g y) + -(l x * exp (-(r * x)) * b x))
        = (exp (r * x) * ∫ y in Ioi x, g y) * (μ x + r) -
          (exp (r * x) * exp (-(r * x))) * (l x * b x) := by ring
      _ = (exp (r * x) * ∫ y in Ioi x, g y) * (μ x + r) - l x * b x := by
          rw [hexp_cancel, one_mul]
  rw [hval] at hmul_deriv
  exact hmul_deriv

private lemma fisher_I1 {l μ b : ℝ → ℝ} {ω r : ℝ} (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in 0..t, n x t * reproductiveValue l b r x =
      (∫ s in 0..t, exp (r * (t - s)) * n 0 s) -
        ∫ u in 0..t, ∫ z in 0..(t - u), exp (r * (t - u - z)) * n 0 u * l z * b z := by
  let v : ℝ → ℝ := reproductiveValue l b r
  let B : ℝ → ℝ := fun τ => n 0 τ
  let H : ℝ → ℝ → ℝ := fun u z => exp (r * (t - u - z)) * B u * l z * b z
  have hB_cont : ContinuousOn B (Ici 0) :=
    hn.comp (by fun_prop : ContinuousOn (fun τ : ℝ => ((0 : ℝ), τ)) (Ici 0))
      (fun τ hτ => ⟨le_rfl, hτ⟩)
  have hsub : ∫ x in 0..t, n x t * v x = ∫ s in 0..t, n (t - s) t * v (t - s) := by
    have := intervalIntegral.integral_comp_sub_left (fun x => n x t * v x) t (a := 0) (b := t)
    simpa [sub_zero, sub_self] using this.symm
  rw [hsub]
  have hcongr :
      (∫ s in 0..t, n (t - s) t * v (t - s)) =
      ∫ s in 0..t, (exp (r * (t - s)) * B s - ∫ z in 0..(t - s), H s z) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    have hts0 : 0 ≤ t - s := by linarith [hs.2]
    have hnb := n_eq_birth h n hn hchar (x := t - s) (t := t) hts0 (by linarith [hs.1])
    rw [sub_sub_cancel] at hnb
    rw [hnb, show l (t - s) * B s * v (t - s) = B s * (l (t - s) * v (t - s)) by ring,
      mul_l_reproductiveValue h hts0]
    have hmul_int :
        B s * (exp (r * (t - s)) * ∫ z in 0..(t - s), exp (-(r * z)) * l z * b z) =
        ∫ z in 0..(t - s), H s z := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp only [H]
      have hexp : exp (r * (t - s)) * exp (-(r * z)) = exp (r * (t - s - z)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc B s * exp (r * (t - s)) * (exp (-(r * z)) * l z * b z)
          = (exp (r * (t - s)) * exp (-(r * z))) * B s * l z * b z := by ring
        _ = exp (r * (t - s - z)) * B s * l z * b z := by rw [hexp]
    linarith [hmul_int]
  rw [hcongr]
  have hA_int : IntervalIntegrable (fun s => exp (r * (t - s)) * B s) volume 0 t := by
    have hc : ContinuousOn (fun s => exp (r * (t - s)) * B s) (Icc 0 t) :=
      (by fun_prop : ContinuousOn (fun s => exp (r * (t - s))) (Icc 0 t)).mul
        (hB_cont.mono (Icc_sub_Ici le_rfl))
    exact hc.intervalIntegrable_of_Icc ht
  have hT1_int : IntervalIntegrable (fun s => ∫ z in 0..(t - s), H s z) volume 0 t := by
    have hcongr2 : EqOn (fun s => ∫ z in 0..(t - s), H s z)
        (fun s => B s * exp (r * (t - s)) * ∫ z in 0..(t - s), exp (-(r * z)) * l z * b z)
        (Icc 0 t) := by
      intro s _
      dsimp only
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp only [H]
      have hexp : exp (r * (t - s)) * exp (-(r * z)) = exp (r * (t - s - z)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc exp (r * (t - s - z)) * B s * l z * b z
          = (exp (r * (t - s)) * exp (-(r * z))) * B s * l z * b z := by rw [hexp]
        _ = B s * exp (r * (t - s)) * (exp (-(r * z)) * l z * b z) := by ring
    have hint_ker : IntegrableOn (fun z => exp (-(r * z)) * l z * b z) (uIcc 0 t) volume := by
      rw [uIcc_of_le ht]
      exact ((continuousOn_kernel h).mono (Icc_sub_Ici le_rfl)).integrableOn_Icc
    have hprim : ContinuousOn (fun y => ∫ z in 0..y, exp (-(r * z)) * l z * b z) (Icc 0 t) := by
      have hp := intervalIntegral.continuousOn_primitive_interval hint_ker
      rwa [uIcc_of_le ht] at hp
    have hc : ContinuousOn
        (fun s => B s * exp (r * (t - s)) * ∫ z in 0..(t - s), exp (-(r * z)) * l z * b z)
        (Icc 0 t) := by
      have h1 : ContinuousOn (fun s => B s * exp (r * (t - s))) (Icc 0 t) :=
        (hB_cont.mono (Icc_sub_Ici le_rfl)).mul (by fun_prop)
      have h2 : ContinuousOn (fun s => ∫ z in 0..(t - s), exp (-(r * z)) * l z * b z)
          (Icc 0 t) :=
        hprim.comp (by fun_prop : ContinuousOn (fun s : ℝ => t - s) (Icc 0 t))
          (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      exact h1.mul h2
    exact (hc.congr hcongr2).intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_sub hA_int hT1_int]

private lemma intervalIntegrable_triangle_inner {H : ℝ → ℝ → ℝ} {t : ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 t ×ˢ Icc 0 t)) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => ∫ z in 0..s, H (s - z) z) volume 0 t := by
  have hS2_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hmap : ContinuousOn (fun p : ℝ × ℝ => (max (p.1 - p.2) 0, p.2)) (Icc 0 t ×ˢ Icc 0 t) := by
    fun_prop
  have hH2_cont : ContinuousOn (fun p : ℝ × ℝ => H (max (p.1 - p.2) 0) p.2)
      (Icc 0 t ×ˢ Icc 0 t) :=
    hH.comp hmap fun p hp =>
      ⟨⟨le_max_right _ _, max_le (by linarith [hp.1.2, hp.2.1]) ht⟩, hp.2⟩
  have hF2_rect : IntegrableOn
      ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p : ℝ × ℝ => H (max (p.1 - p.2) 0) p.2))
      (Ioc 0 t ×ˢ Ioc 0 t) :=
    ((hH2_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hS2_meas
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hprod : Integrable
      ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p : ℝ × ℝ => H (max (p.1 - p.2) 0) p.2))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hF2_rect
  have hint := hprod.integral_prod_left
  refine IntegrableOn.congr_fun hint (fun s hs => ?_) measurableSet_Ioc
  rw [← intervalIntegral.integral_of_le ht]
  have h_ind : (fun z => {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p : ℝ × ℝ => H (max (p.1 - p.2) 0) p.2) (s, z)) =
      (Iic s).indicator (fun z => H (max (s - z) 0) z) := by
    funext z
    by_cases hz : z ≤ s <;> simp [hz]
  rw [h_ind, intervalIntegral_indicator_Iic hs.1.le hs.2]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le hs.1.le] at hz
  rw [max_eq_left (by linarith [hz.2])]

private lemma fisher_I2 {l μ b : ℝ → ℝ} {ω r : ℝ} (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in t..(ω + t), n x t * reproductiveValue l b r x =
      exp (r * t) * (∫ x in Icc 0 ω, n x 0 * reproductiveValue l b r x) -
        ((∫ s in 0..t, exp (r * (t - s)) * n 0 s) -
          ∫ s in 0..t, ∫ z in 0..s, exp (r * (t - (s - z) - z)) * n 0 (s - z) * l z * b z) := by
  let v : ℝ → ℝ := reproductiveValue l b r
  let B : ℝ → ℝ := fun τ => n 0 τ
  let H : ℝ → ℝ → ℝ := fun u z => exp (r * (t - u - z)) * B u * l z * b z
  have hB_cont : ContinuousOn B (Ici 0) :=
    hn.comp (by fun_prop : ContinuousOn (fun τ : ℝ => ((0 : ℝ), τ)) (Ici 0))
      (fun τ hτ => ⟨le_rfl, hτ⟩)
  have hn0_cont : ContinuousOn (fun x => n x 0) (Ici 0) :=
    hn.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x, (0 : ℝ))) (Ici 0))
      (fun x hx => ⟨hx, le_rfl⟩)
  have hv_cont : ContinuousOn v (Ici 0) := continuousOn_reproductiveValue h
  have hH_cont : ContinuousOn (Function.uncurry H) (Icc 0 t ×ˢ Icc 0 t) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => exp (r * (t - p.1 - p.2))) (Icc 0 t ×ˢ Icc 0 t) := by
      fun_prop
    have h2 : ContinuousOn (fun p : ℝ × ℝ => B p.1) (Icc 0 t ×ˢ Icc 0 t) :=
      hB_cont.comp continuousOn_fst (fun p hp => hp.1.1)
    have h3 : ContinuousOn (fun p : ℝ × ℝ => l p.2) (Icc 0 t ×ˢ Icc 0 t) :=
      (continuousOn_l h).comp continuousOn_snd (fun p hp => hp.2.1)
    have h4 : ContinuousOn (fun p : ℝ × ℝ => b p.2) (Icc 0 t ×ˢ Icc 0 t) :=
      h.continuousOn_b.comp continuousOn_snd (fun p hp => hp.2.1)
    exact ((h1.mul h2).mul h3).mul h4
  have hshift : ∫ x in t..(ω + t), n x t * v x = ∫ u in 0..ω, n (u + t) t * v (u + t) := by
    have := intervalIntegral.integral_comp_add_right (fun x => n x t * v x) t (a := 0) (b := ω)
    simpa [zero_add] using this.symm
  rw [hshift]
  let K : ℝ → ℝ → ℝ := fun u s => exp (r * (t - s)) * (b (u + s) * n (u + s) s)
  have hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 ω ×ˢ Icc 0 t) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => exp (r * (t - p.2))) (Icc 0 ω ×ˢ Icc 0 t) := by
      fun_prop
    have h2 : ContinuousOn (fun p : ℝ × ℝ => b (p.1 + p.2)) (Icc 0 ω ×ˢ Icc 0 t) :=
      h.continuousOn_b.comp (continuousOn_fst.add continuousOn_snd)
        (fun p hp => by change 0 ≤ p.1 + p.2; linarith [hp.1.1, hp.2.1])
    have h3 : ContinuousOn (fun p : ℝ × ℝ => n (p.1 + p.2) p.2) (Icc 0 ω ×ˢ Icc 0 t) :=
      hn.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => (p.1 + p.2, p.2))
          (Icc 0 ω ×ˢ Icc 0 t))
        (fun p hp => ⟨by change 0 ≤ p.1 + p.2; linarith [hp.1.1, hp.2.1],
          by change 0 ≤ p.2; exact hp.2.1⟩)
    exact h1.mul (h2.mul h3)
  have hcongr_u :
      (∫ u in 0..ω, n (u + t) t * v (u + t)) =
      ∫ u in 0..ω, (exp (r * t) * (n u 0 * v u) - ∫ s in 0..t, K u s) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le h.pos_omega.le] at hu
    have hnc := char_formula h n hn hchar hu.1 le_rfl ht
    rw [zero_add] at hnc
    rw [hnc, show l (u + t) / l u * n u 0 * v (u + t) =
        n u 0 * (l (u + t) / l u * v (u + t)) by ring,
      shift_reproductiveValue h hu.1 ht, mul_sub]
    congr 1
    · ring
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      have hns := char_formula h n hn hchar hu.1 le_rfl hs.1
      rw [zero_add] at hns
      dsimp only [K]
      rw [hns]
      ring
  rw [hcongr_u]
  have hV0_int : IntervalIntegrable (fun u => exp (r * t) * (n u 0 * v u)) volume 0 ω := by
    have hc : ContinuousOn (fun u => exp (r * t) * (n u 0 * v u)) (Icc 0 ω) :=
      continuousOn_const.mul ((hn0_cont.mul hv_cont).mono (Icc_sub_Ici le_rfl))
    exact hc.intervalIntegrable_of_Icc h.pos_omega.le
  have hK_rect : IntegrableOn (Function.uncurry K) (uIoc 0 ω ×ˢ uIoc 0 t) := by
    have hsub : uIoc 0 ω ×ˢ uIoc 0 t ⊆ Icc 0 ω ×ˢ Icc 0 t := by
      rw [uIoc_of_le h.pos_omega.le, uIoc_of_le ht]
      exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    exact (hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hKu_int : IntervalIntegrable (fun u => ∫ s in 0..t, K u s) volume 0 ω := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.pos_omega.le]
    have hprod : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc 0 ω)).prod (volume.restrict (Ioc 0 t))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hK_ioc : IntegrableOn (Function.uncurry K) (Ioc 0 ω ×ˢ Ioc 0 t) := by
        simpa only [uIoc_of_le h.pos_omega.le, uIoc_of_le ht] using hK_rect
      exact hK_ioc
    have hint := hprod.integral_prod_left
    change Integrable (fun u => ∫ s in 0..t, K u s) (volume.restrict (Ioc 0 ω))
    simp_rw [intervalIntegral.integral_of_le ht]
    exact hint
  rw [intervalIntegral.integral_sub hV0_int hKu_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le h.pos_omega.le, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral_intervalIntegral_swap hK_rect]
  congr 1
  have hinner :
      (∫ s in 0..t, ∫ u in 0..ω, K u s) =
      ∫ s in 0..t, (exp (r * (t - s)) * B s - ∫ z in 0..s, H (s - z) z) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    have hbn_cont : ContinuousOn (fun z => b z * n z s) (Ici 0) :=
      h.continuousOn_b.mul
        (hn.comp (by fun_prop : ContinuousOn (fun z : ℝ => (z, s)) (Ici 0))
          (fun z hz => ⟨hz, hs.1⟩))
    have hshift_u :
        (∫ u in 0..ω, b (u + s) * n (u + s) s) = ∫ z in s..(ω + s), b z * n z s := by
      have := intervalIntegral.integral_comp_add_right (fun z => b z * n z s) s (a := 0) (b := ω)
      simpa [zero_add] using this
    have h0ω : 0 ≤ ω := h.pos_omega.le
    have hωs : ω ≤ ω + s := by linarith [hs.1]
    have hzero : ∫ z in ω..(ω + s), b z * n z s = 0 := by
      rw [intervalIntegral.integral_of_le hωs]
      exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
        rw [h.b_eq_zero z hz.1, zero_mul]
    have htot : ∫ z in 0..(ω + s), b z * n z s = B s := by
      have h1 := (hbn_cont.mono (Icc_sub_Ici le_rfl)).intervalIntegrable_of_Icc (μ := volume) h0ω
      have h2 := (hbn_cont.mono (Icc_sub_Ici h0ω)).intervalIntegrable_of_Icc (μ := volume) hωs
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero, add_zero,
        intervalIntegral.integral_of_le h0ω, ← integral_Icc_eq_integral_Ioc, ← hbirth s hs.1]
    have hsplit_s :
        (∫ z in 0..s, b z * n z s) + ∫ z in s..(ω + s), b z * n z s = B s := by
      have h1 := (hbn_cont.mono (Icc_sub_Ici le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs.1
      have h2 := (hbn_cont.mono (Icc_sub_Ici hs.1)).intervalIntegrable_of_Icc (μ := volume)
        (show s ≤ ω + s by linarith)
      rw [intervalIntegral.integral_add_adjacent_intervals h1 h2, htot]
    have hKu_eval :
        (∫ u in 0..ω, K u s) =
        exp (r * (t - s)) * (B s - ∫ z in 0..s, b z * n z s) := by
      have hpull : (∫ u in 0..ω, K u s) =
          exp (r * (t - s)) * ∫ u in 0..ω, b (u + s) * n (u + s) s :=
        intervalIntegral.integral_const_mul _ _
      rw [hpull, hshift_u]
      congr 1
      linarith
    rw [hKu_eval, mul_sub]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hs.1] at hz
    have hnb := n_eq_birth h n hn hchar (x := z) (t := s) hz.1 hz.2
    dsimp only [H]
    rw [hnb]
    have heq_exp : t - (s - z) - z = t - s := by ring
    rw [heq_exp]
    ring
  rw [hinner]
  have hA_int : IntervalIntegrable (fun s => exp (r * (t - s)) * B s) volume 0 t := by
    have hc : ContinuousOn (fun s => exp (r * (t - s)) * B s) (Icc 0 t) :=
      (by fun_prop : ContinuousOn (fun s => exp (r * (t - s))) (Icc 0 t)).mul
        (hB_cont.mono (Icc_sub_Ici le_rfl))
    exact hc.intervalIntegrable_of_Icc ht
  have hT2_int : IntervalIntegrable (fun s => ∫ z in 0..s, H (s - z) z) volume 0 t :=
    intervalIntegrable_triangle_inner hH_cont ht
  rw [intervalIntegral.integral_sub hA_int hT2_int]

/-- **Fisher's theorem on total reproductive value** (Fisher 1930, ch. II, pp. 27–30).
Under `IsLifeTable l μ b ω r`, for every continuous solution `n(x, t)` of the McKendrick–von
Foerster characteristic equation with birth condition `n(0, t) = ∫_0^ω b(x) n(x, t) dx`,
`∫_0^ω n(x, t) v(x) dx = e^{rt} ∫_0^ω n(x, 0) v(x) dx` for all `t ≥ 0`. -/
public theorem totalReproductiveValue_eq {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Icc 0 ω, n x t * reproductiveValue l b r x =
      exp (r * t) * ∫ x in Icc 0 ω, n x 0 * reproductiveValue l b r x := by
  let v : ℝ → ℝ := reproductiveValue l b r
  have hB_cont : ContinuousOn (fun τ => n 0 τ) (Ici 0) :=
    hn.comp (by fun_prop : ContinuousOn (fun τ : ℝ => ((0 : ℝ), τ)) (Ici 0))
      (fun τ hτ => ⟨le_rfl, hτ⟩)
  have hnt_cont : ContinuousOn (fun x => n x t) (Ici 0) :=
    hn.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x, t)) (Ici 0))
      (fun x hx => ⟨hx, ht⟩)
  have hv_cont : ContinuousOn v (Ici 0) := continuousOn_reproductiveValue h
  have hLHS_split :
      (∫ x in Icc 0 ω, n x t * v x) =
      (∫ x in 0..t, n x t * v x) + ∫ x in t..(ω + t), n x t * v x := by
    have h0ω : 0 ≤ ω := h.pos_omega.le
    have hωt : ω ≤ ω + t := by linarith
    have h1 : IntervalIntegrable (fun x => n x t * v x) volume 0 ω :=
      ((hnt_cont.mul hv_cont).mono (Icc_sub_Ici le_rfl)).intervalIntegrable_of_Icc h0ω
    have h2 : IntervalIntegrable (fun x => n x t * v x) volume ω (ω + t) :=
      ((hnt_cont.mul hv_cont).mono (Icc_sub_Ici h0ω)).intervalIntegrable_of_Icc hωt
    have hzero : ∫ x in ω..(ω + t), n x t * v x = 0 := by
      rw [intervalIntegral.integral_of_le hωt]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        dsimp only [v]
        rw [reproductiveValue_eq_zero_of_gt h hx.1, mul_zero]
    have htot : ∫ x in Icc 0 ω, n x t * v x = ∫ x in 0..(ω + t), n x t * v x := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0ω,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero, add_zero]
    have h3 : IntervalIntegrable (fun x => n x t * v x) volume 0 t :=
      ((hnt_cont.mul hv_cont).mono (Icc_sub_Ici le_rfl)).intervalIntegrable_of_Icc ht
    have h4 : IntervalIntegrable (fun x => n x t * v x) volume t (ω + t) :=
      ((hnt_cont.mul hv_cont).mono (Icc_sub_Ici ht)).intervalIntegrable_of_Icc (by linarith)
    rw [htot, ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  let H : ℝ → ℝ → ℝ := fun u z => exp (r * (t - u - z)) * n 0 u * l z * b z
  have hH_cont : ContinuousOn (Function.uncurry H) (Icc 0 t ×ˢ Icc 0 t) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => exp (r * (t - p.1 - p.2))) (Icc 0 t ×ˢ Icc 0 t) := by
      fun_prop
    have h2 : ContinuousOn (fun p : ℝ × ℝ => n 0 p.1) (Icc 0 t ×ˢ Icc 0 t) :=
      hB_cont.comp continuousOn_fst (fun p hp => hp.1.1)
    have h3 : ContinuousOn (fun p : ℝ × ℝ => l p.2) (Icc 0 t ×ˢ Icc 0 t) :=
      (continuousOn_l h).comp continuousOn_snd (fun p hp => hp.2.1)
    have h4 : ContinuousOn (fun p : ℝ × ℝ => b p.2) (Icc 0 t ×ˢ Icc 0 t) :=
      h.continuousOn_b.comp continuousOn_snd (fun p hp => hp.2.1)
    exact ((h1.mul h2).mul h3).mul h4
  have hI1 := fisher_I1 h n hn hchar ht
  have hI2 := fisher_I2 h n hn hchar hbirth ht
  have htri := triangle_swap ht H hH_cont
  linarith [hLHS_split, hI1, hI2, htri]

end MainTheorems

end Domains.Biology.Ecology.FisherReproductiveValue

