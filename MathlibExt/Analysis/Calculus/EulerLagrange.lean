/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Euler–Lagrange equation

Proves the classical Euler–Lagrange equation (Knill §44): every `C²` variational extremum `x` of
the action functional `I(y) = ∫_a^b L(t, y(t), y'(t)) dt` with a `C²` Lagrangian `L` satisfies
`∂L/∂y (t, x(t), x'(t)) = (d/dt)(∂L/∂v (t, x(t), x'(t)))` pointwise for all `t ∈ (a, b)`.

## Proof outline
1. Express `lagrangianPartialX L x` and `lagrangianPartialV L x` via `fderiv ℝ F` of the uncurried
   `C²` Lagrangian `F(t, y, v) = L t y v` evaluated at `(0, 1, 0)` and `(0, 0, 1)`. This yields
   `ContDiff ℝ 1` regularity of both partials along `t ↦ (t, x t, deriv x t)`.
2. For any smooth test function `h` with compact support in `(a, b)`, differentiate under the
   integral sign at `ε = 0` (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), using a uniform
   constant bound on `[-1, 1] × [a, b]` integrable on the finite-measure interval `(a, b)`.
3. Integrate the velocity-variation term by parts on `[a, b]`, where boundary terms vanish because
   `tsupport h ⊆ (a, b)`.
4. Conclude pointwise equality on `(a, b)` via the fundamental lemma of the calculus of variations
   (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) and continuity of the Euler–Lagrange
   residual (`Measure.eqOn_open_of_ae_eq`).
-/

@[expose] public section

namespace MathlibExt.Analysis.EulerLagrangeWanted
namespace Analysis

open MeasureTheory Set
open scoped ContDiff

set_option linter.dupNamespace false in
/-- **Partial derivative of the Lagrangian in position.** For a real function $L(t, y, v)$
of three real variables, a function $x : \mathbb{R} \to \mathbb{R}$ and a real number $t$, this
is the value $\frac{\partial L}{\partial y}(t, x(t), x'(t))$, the derivative at $y = x(t)$ of
the function $y \mapsto L(t, y, x'(t))$.

By convention, a derivative that does not exist is taken to be $0$, both for $x'(t)$ and for
the derivative in $y$. -/
noncomputable def lagrangianPartialX
    (L : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun y => L t y (deriv x t)) (x t)

set_option linter.dupNamespace false in
/-- **Partial derivative of the Lagrangian in velocity.** For a real function $L(t, y, v)$
of three real variables, a function $x : \mathbb{R} \to \mathbb{R}$ and a real number $t$, this
is the value $\frac{\partial L}{\partial v}(t, x(t), x'(t))$, the derivative at $v = x'(t)$ of
the function $v \mapsto L(t, x(t), v)$.

By convention, a derivative that does not exist is taken to be $0$, both for $x'(t)$ and for
the derivative in $v$. -/
noncomputable def lagrangianPartialV
    (L : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun z => L t (x t) z) (deriv x t)

set_option linter.dupNamespace false in
/-- **Variational extremum.** Let $a, b$ be real numbers and let $L(t, y, v)$
be a real function of three real variables. A function $x : \mathbb{R} \to \mathbb{R}$ is a
variational extremum of the action of $L$ on $(a, b)$ if $x$ is continuously differentiable and,
for every infinitely differentiable function $h : \mathbb{R} \to \mathbb{R}$ of compact support
whose closed support lies in the open interval $(a, b)$, the derivative at $\varepsilon = 0$ of
$$
\varepsilon \mapsto \int_{(a, b)}
L\big(t, x(t) + \varepsilon h(t), x'(t) + \varepsilon h'(t)\big)\,dt
$$
is $0$.

By convention, a derivative that does not exist is taken to be $0$, and so is the integral of a
function that is not integrable. -/
def IsVariationalExtremum
    (a b : ℝ) (L : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 x ∧
  ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
    tsupport h ⊆ Set.Ioo a b →
    deriv (fun ε : ℝ => ∫ t in Set.Ioo a b,
        L t (x t + ε * h t) (deriv x t + ε * deriv h t)) 0 = 0

set_option linter.dupNamespace false in
/-- **Euler–Lagrange equation.** Let $a < b$ be real numbers, let $L(t, y, v)$ be a real function
of three real variables that is twice continuously differentiable on $\mathbb{R}^3$, and let
$x : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable. Write
$\partial L / \partial y$ and $\partial L / \partial v$ for the partial derivatives of $L$ in its
second and third arguments. If $x$ is a variational extremum of the action of $L$ on $(a, b)$,
then for every $t \in (a, b)$
$$
\frac{\partial L}{\partial y}(t, x(t), x'(t))
= \frac{d}{ds}\Big|_{s = t} \frac{\partial L}{\partial v}(s, x(s), x'(s)).
$$

Source: L. Euler (1744) and J.-L. Lagrange (1755). Listed as §44 in O. Knill, Some Fundamental
Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `euler_lagrange_equation`. -/
public theorem euler_lagrange_equation
    {a b : ℝ} (L : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) (hab : a < b)
    (hL : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => L p.1 p.2.1 p.2.2))
    (hx : ContDiff ℝ 2 x)
    (hxe : IsVariationalExtremum a b L x) :
    ∀ t ∈ Set.Ioo a b,
      lagrangianPartialX L x t = deriv (lagrangianPartialV L x) t := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p => L p.1 p.2.1 p.2.2
  have hF_diff : Differentiable ℝ F := hL.differentiable (by norm_num)
  have hF_fderiv : ContDiff ℝ 1 (fderiv ℝ F) := hL.fderiv_right (by norm_num)
  let eY : ℝ × ℝ × ℝ := (0, 1, 0)
  let eV : ℝ × ℝ × ℝ := (0, 0, 1)
  let dLy : ℝ × ℝ × ℝ → ℝ := fun p => fderiv ℝ F p eY
  let dLv : ℝ × ℝ × ℝ → ℝ := fun p => fderiv ℝ F p eV
  have hdLy_c1 : ContDiff ℝ 1 dLy := hF_fderiv.clm_apply contDiff_const
  have hdLv_c1 : ContDiff ℝ 1 dLv := hF_fderiv.clm_apply contDiff_const
  have hdLy_eq : ∀ t y v : ℝ, HasDerivAt (fun y' => L t y' v) (dLy (t, y, v)) y := by
    intro t y v
    have hpath : HasDerivAt (fun y' : ℝ => (t, y', v)) eY y :=
      (hasDerivAt_const y t).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y v))
    exact (hF_diff (t, y, v)).hasFDerivAt.comp_hasDerivAt y hpath
  have hdLv_eq : ∀ t y v : ℝ, HasDerivAt (fun v' => L t y v') (dLv (t, y, v)) v := by
    intro t y v
    have hpath : HasDerivAt (fun v' : ℝ => (t, y, v')) eV v :=
      (hasDerivAt_const v t).prodMk ((hasDerivAt_const v y).prodMk (hasDerivAt_id v))
    exact (hF_diff (t, y, v)).hasFDerivAt.comp_hasDerivAt v hpath
  have hPX_eq : lagrangianPartialX L x = fun t => dLy (t, x t, deriv x t) := by
    funext t
    exact (hdLy_eq t (x t) (deriv x t)).deriv
  have hPV_eq : lagrangianPartialV L x = fun t => dLv (t, x t, deriv x t) := by
    funext t
    exact (hdLv_eq t (x t) (deriv x t)).deriv
  have hx_c1 : ContDiff ℝ 1 x := hx.of_le (by norm_num)
  have hdx_c1 : ContDiff ℝ 1 (deriv x) := hx.deriv'
  have hγ_c1 : ContDiff ℝ 1 (fun t : ℝ => (t, x t, deriv x t)) :=
    contDiff_id.prodMk (hx_c1.prodMk hdx_c1)
  have hPX_c1 : ContDiff ℝ 1 (lagrangianPartialX L x) := by
    rw [hPX_eq]; exact hdLy_c1.comp hγ_c1
  have hPV_c1 : ContDiff ℝ 1 (lagrangianPartialV L x) := by
    rw [hPV_eq]; exact hdLv_c1.comp hγ_c1
  have hPX_cont : Continuous (lagrangianPartialX L x) := hPX_c1.continuous
  have hPV_cont : Continuous (lagrangianPartialV L x) := hPV_c1.continuous
  have hPV_diff : Differentiable ℝ (lagrangianPartialV L x) :=
    hPV_c1.differentiable (by norm_num)
  have hdPV_cont : Continuous (deriv (lagrangianPartialV L x)) :=
    hPV_c1.continuous_deriv (by norm_num)
  -- The Euler–Lagrange residual `g t = ∂L/∂y - (d/dt)(∂L/∂v)` is continuous on `ℝ`.
  let g : ℝ → ℝ := fun t => lagrangianPartialX L x t - deriv (lagrangianPartialV L x) t
  have hg_cont : Continuous g := hPX_cont.sub hdPV_cont
  have hg_li : LocallyIntegrableOn g (Set.Ioo a b) volume :=
    hg_cont.locallyIntegrable.locallyIntegrableOn _
  -- Step 1: for every test function `h ∈ C_c^∞(a, b)`, `∫ t, h t • g t = 0`.
  have htest : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      tsupport h ⊆ Set.Ioo a b → ∫ t, h t • g t ∂volume = 0 := by
    intro h hh hsupp_cp hsupp_sub
    have hh_c1 : ContDiff ℝ 1 h := hh.of_le (by simp)
    have hh_cont : Continuous h := hh_c1.continuous
    have hh_diff : Differentiable ℝ h := hh_c1.differentiable (by norm_num)
    have hdh_cont : Continuous (deriv h) := hh_c1.continuous_deriv (by norm_num)
    let Φ : ℝ → ℝ → ℝ := fun ε t => L t (x t + ε * h t) (deriv x t + ε * deriv h t)
    let Φ' : ℝ → ℝ → ℝ := fun ε t =>
      h t * dLy (t, x t + ε * h t, deriv x t + ε * deriv h t) +
      deriv h t * dLv (t, x t + ε * h t, deriv x t + ε * deriv h t)
    have hΦ_deriv : ∀ ε t : ℝ, HasDerivAt (fun ε' => Φ ε' t) (Φ' ε t) ε := by
      intro ε t
      have hp1 : HasDerivAt (fun _ : ℝ => t) 0 ε := hasDerivAt_const ε t
      have hp2 : HasDerivAt (fun ε' : ℝ => x t + ε' * h t) (h t) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (h t)).const_add (x t)
      have hp3 : HasDerivAt (fun ε' : ℝ => deriv x t + ε' * deriv h t) (deriv h t) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (deriv h t)).const_add (deriv x t)
      have hp : HasDerivAt (fun ε' : ℝ => (t, x t + ε' * h t, deriv x t + ε' * deriv h t))
          (0, h t, deriv h t) ε := hp1.prodMk (hp2.prodMk hp3)
      have hcomp :=
        (hF_diff (t, x t + ε * h t, deriv x t + ε * deriv h t)).hasFDerivAt.comp_hasDerivAt ε hp
      have hvec : ((0 : ℝ), h t, deriv h t) = h t • eY + deriv h t • eV := by
        ext <;> simp [eY, eV]
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hcomp
      exact hcomp
    have hΦ_cont_t : ∀ ε : ℝ, Continuous (Φ ε) := fun ε => by
      have hmap : Continuous (fun t : ℝ => (t, x t + ε * h t, deriv x t + ε * deriv h t)) :=
        continuous_id.prodMk
          ((hx_c1.continuous.add (continuous_const.mul hh_cont)).prodMk
            (hdx_c1.continuous.add (continuous_const.mul hdh_cont)))
      exact hL.continuous.comp hmap
    have hΦ'_cont : Continuous (fun q : ℝ × ℝ => Φ' q.1 q.2) := by
      have hmap : Continuous (fun q : ℝ × ℝ =>
          (q.2, x q.2 + q.1 * h q.2, deriv x q.2 + q.1 * deriv h q.2)) :=
        continuous_snd.prodMk
          (((hx_c1.continuous.comp continuous_snd).add
              (continuous_fst.mul (hh_cont.comp continuous_snd))).prodMk
            ((hdx_c1.continuous.comp continuous_snd).add
              (continuous_fst.mul (hdh_cont.comp continuous_snd))))
      exact ((hh_cont.comp continuous_snd).mul (hdLy_c1.continuous.comp hmap)).add
        ((hdh_cont.comp continuous_snd).mul (hdLv_c1.continuous.comp hmap))
    -- Uniform bound on `‖Φ' ε t‖` for `(ε, t) ∈ [-1, 1] × [a, b]`.
    have hK_cp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
    have hK_ne : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b).Nonempty :=
      ⟨(0, a), ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, hab.le⟩⟩⟩
    obtain ⟨q₀, _, hq₀⟩ := hK_cp.exists_isMaxOn hK_ne hΦ'_cont.norm.continuousOn
    let M : ℝ := ‖Φ' q₀.1 q₀.2‖
    have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
        ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖Φ' ε t‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht ε hε
      have hε_Icc : ε ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
        exact ⟨hε.1.le, hε.2.le⟩
      exact hq₀ (show (ε, t) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b from
        ⟨hε_Icc, Ioo_subset_Icc_self ht⟩)
    have hbound_int : Integrable (fun _ : ℝ => M) (volume.restrict (Set.Ioo a b)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hΦ_meas : ∀ᶠ ε in nhds (0 : ℝ),
        AEStronglyMeasurable (Φ ε) (volume.restrict (Set.Ioo a b)) :=
      Filter.Eventually.of_forall fun ε => (hΦ_cont_t ε).aestronglyMeasurable
    have hΦ_int : Integrable (Φ 0) (volume.restrict (Set.Ioo a b)) :=
      (hΦ_cont_t 0).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hΦ'_meas : AEStronglyMeasurable (Φ' 0) (volume.restrict (Set.Ioo a b)) :=
      (hΦ'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hdiff_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
        ∀ ε ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (Φ · t) (Φ' ε t) ε :=
      Filter.Eventually.of_forall fun t ε _ => hΦ_deriv ε t
    have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      hΦ_meas hΦ_int hΦ'_meas hbound hbound_int hdiff_ae).2
    have hvar0 : ∫ t in Set.Ioo a b, Φ' 0 t = 0 := by
      have h1 := hleib.deriv
      have h2 := hxe.2 h hh hsupp_cp hsupp_sub
      linarith
    have hΦ'0_eq : ∀ t : ℝ,
        Φ' 0 t = h t * lagrangianPartialX L x t + lagrangianPartialV L x t * deriv h t := by
      intro t
      simp only [Φ', zero_mul, add_zero, hPX_eq, hPV_eq]
      ring
    -- Convert to interval integral on `a..b` and integrate the velocity term by parts.
    have hint_ab : ∫ t in a..b,
        (h t * lagrangianPartialX L x t + lagrangianPartialV L x t * deriv h t) = 0 := by
      rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simpa only [hΦ'0_eq] using hvar0
    have ha0 : h a = 0 := by
      by_contra hne
      exact lt_irrefl a (hsupp_sub (subset_tsupport h hne)).1
    have hb0 : h b = 0 := by
      by_contra hne
      exact lt_irrefl b (hsupp_sub (subset_tsupport h hne)).2
    have hibp : ∫ t in a..b, lagrangianPartialV L x t * deriv h t =
        -(∫ t in a..b, deriv (lagrangianPartialV L x) t * h t) := by
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := a) (b := b)
        (u := lagrangianPartialV L x) (u' := deriv (lagrangianPartialV L x))
        (v := h) (v' := deriv h)
        (fun t _ => (hPV_diff t).hasDerivAt)
        (fun t _ => (hh_diff t).hasDerivAt)
        (hdPV_cont.intervalIntegrable a b)
        (hdh_cont.intervalIntegrable a b)
      rw [ha0, hb0, mul_zero, mul_zero, sub_zero, zero_sub] at hparts
      exact hparts
    have hterm1_int : IntervalIntegrable (fun t => h t * lagrangianPartialX L x t) volume a b :=
      (hh_cont.mul hPX_cont).intervalIntegrable a b
    have hterm2_int : IntervalIntegrable (fun t => lagrangianPartialV L x t * deriv h t)
        volume a b := (hPV_cont.mul hdh_cont).intervalIntegrable a b
    have hterm3_int : IntervalIntegrable (fun t => h t * deriv (lagrangianPartialV L x) t)
        volume a b := (hh_cont.mul hdPV_cont).intervalIntegrable a b
    have hint_g : ∫ t in a..b, h t * g t = 0 := by
      have h1 : ∫ t in a..b, h t * g t =
          (∫ t in a..b, h t * lagrangianPartialX L x t) -
          ∫ t in a..b, h t * deriv (lagrangianPartialV L x) t := by
        have hfg : (fun t => h t * g t) =
            fun t => h t * lagrangianPartialX L x t - h t * deriv (lagrangianPartialV L x) t := by
          funext t; simp only [g]; ring
        rw [hfg, intervalIntegral.integral_sub hterm1_int hterm3_int]
      have h2 : ∫ t in a..b, h t * deriv (lagrangianPartialV L x) t =
          ∫ t in a..b, deriv (lagrangianPartialV L x) t * h t := by
        congr 1; ext t; ring
      rw [intervalIntegral.integral_add hterm1_int hterm2_int, hibp] at hint_ab
      linarith
    -- Extend the integral from `Ioc a b` to all of `ℝ` using `tsupport h ⊆ Ioo a b`.
    have hzero : ∀ t, t ∉ Set.Ioc a b → h t • g t = 0 := by
      intro t ht
      have hz : h t = 0 := by
        by_contra hne
        exact ht (Ioo_subset_Ioc_self (hsupp_sub (subset_tsupport h hne)))
      rw [hz, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← intervalIntegral.integral_of_le hab.le]
    simpa only [smul_eq_mul] using hint_g
  -- Step 2: apply the fundamental lemma of the calculus of variations and continuity of `g`.
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_li htest
  have hae' : g =ᵐ[volume.restrict (Set.Ioo a b)] (fun _ => (0 : ℝ)) := by
    rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  intro t ht
  have hgt : g t = 0 :=
    Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo hg_cont.continuousOn continuousOn_const ht
  exact sub_eq_zero.1 hgt

end Analysis

end MathlibExt.Analysis.EulerLagrangeWanted
