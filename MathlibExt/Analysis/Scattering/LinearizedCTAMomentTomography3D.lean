/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTATensor3D

/-!
# The attenuated mixed ray transform, moment by moment (`AH103`, rung 2b)

Rung 1 (`attenuated_tensor_ray_eq_zero`) turns zero linearized DtN data at
`A₀ = diag(e^{2μ}, 1, 1)` into: for every real `λ` and every flow start `p`,
`∫ e^{λ t} Ŝ(λ, φ_t p) dt = 0`, where `Ŝ(λ, ·)` is the `x₀`-Fourier transform of the symbol
`S = raySymbol μ (matC H)`. The attenuation `λ` is constant and real (absorption), so no energy
identity closes for one `λ`. Here every `λ` is used at once.

* `laplaceMoment_eq_zero`: a double integral `∫∫ e^{λ(t + i x)} g` that vanishes for all real `λ`
  has all moments `∫∫ (t + i x)^n g` zero (differentiate in `λ` under the integral).
* `momentF n`: the `x₀`-moment `∫ (i x₀)^n / n! · S dx₀`, a trigonometric polynomial of degree
  `≤ 2` in the direction.
* `exists_moment_potentials`: on a nonpositively curved, convex square with uniform escape,
  there are potentials `u₀ = 0, u₁, u₂, …`, each `C³`, zero outside the open square,
  vanishing on its boundary, with every `θ`-Fourier mode of order `≥ 2` equal to `0`
  (degree `≤ 1`: a function plus a `1`-form), such that `X u_{n+1} = -(momentF n + u_n)`
  (real and imaginary parts).
  This is the moment form of `Ŝ(λ) = -(X + λ) û(λ)` with `û(λ)` of degree `≤ 1`.
  Each step is the UNATTENUATED transport lemma (`λ = 0`) plus the 2D Paternain–Salo–Uhlmann
  tensor theorem with `m = 2`; no regularity is lost per step. The first step (`n = 0`) is the
  `λ = 0` statement: the `x₀`-integrated symbol is `-X u₁` with `u₁` of degree `≤ 1`.
* `exists_moment_potentials_of_zeroData`: the same from `HasZeroLinearizedData`, through rung 1.

Not done here: summing the moments back to a per-`λ` statement, and the return to `x₀` (a
gauge field `V` supported in the box with `S = S_V`); see the AH103 rung-2 scope.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D

open MeasureTheory Real Set Filter Topology Metric
open scoped NNReal
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensor3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D
open MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)

/-! ## Moments of a Laplace-type double integral -/

section Laplace

/-- Differentiation under an interval integral, for jointly continuous complex integrands. -/
lemma hasDerivAt_intervalIntegral_ofC {a b : ℝ} {F F' : ℝ → ℝ → ℂ} {t₀ : ℝ}
    (hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF'c : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hdiff : ∀ t x, HasDerivAt (fun s => F s x) (F' t x) t) :
    HasDerivAt (fun t => ∫ x in a..b, F t x) (∫ x in a..b, F' t₀ x) t₀ := by
  let s : Set ℝ := Set.Icc (t₀ - 1) (t₀ + 1)
  have hs : s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hcomp : IsCompact (s ×ˢ Set.uIcc a b) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'c.continuousOn
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (F := F) (F' := F') (bound := fun _ => max M 0) hs
    (Filter.Eventually.of_forall fun t =>
      (hFc.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable)
    ((hFc.comp ((continuous_const (y := t₀)).prodMk continuous_id)).intervalIntegrable a b)
    (hF'c.comp ((continuous_const (y := t₀)).prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx t ht =>
      (hM (t, x) ⟨ht, Set.uIoc_subset_uIcc hx⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ t _ => hdiff t x)
  exact hres.2

/-- `ζ = t + i x`. -/
noncomputable abbrev zc (t x : ℝ) : ℂ := (t : ℂ) + Complex.I * (x : ℂ)


/-- The integrand of `laplaceMoment`. -/
noncomputable def lapF (g : ℝ → ℝ → ℂ) (n : ℕ) (l t x : ℝ) : ℂ :=
  Complex.exp ((l : ℂ) * zc t x) * (zc t x ^ n * g t x)

/-- `D_n(λ) = ∫_a^b ∫_c^d e^{λ ζ} ζ^n g(t, x) dx dt`, `ζ = t + i x`. -/
noncomputable def laplaceMoment (a b c d : ℝ) (g : ℝ → ℝ → ℂ) (n : ℕ) (lam : ℝ) : ℂ :=
  ∫ t in a..b, ∫ x in c..d, lapF g n lam t x

lemma continuous_zc : Continuous (fun q : ℝ × ℝ => zc q.1 q.2) := by unfold zc; fun_prop

lemma continuous_lapF {g : ℝ → ℝ → ℂ} (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2)) (n : ℕ) :
    Continuous (fun q : (ℝ × ℝ) × ℝ => lapF g n q.1.1 q.1.2 q.2) := by
  have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ => zc q.1.2 q.2) :=
    continuous_zc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ => g q.1.2 q.2) :=
    hg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul h1).cexp.mul
    ((h1.pow n).mul h2)

lemma hasDerivAt_lapF (g : ℝ → ℝ → ℂ) (n : ℕ) (l t x : ℝ) :
    HasDerivAt (fun s => lapF g n s t x) (lapF g (n + 1) l t x) l := by
  have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) * zc t x) (1 * zc t x) l :=
    (Complex.ofRealCLM.hasDerivAt (x := l)).mul_const (zc t x)
  have h1 := (h0.cexp).mul_const (zc t x ^ n * g t x)
  have e : lapF g (n + 1) l t x =
      Complex.exp ((l : ℂ) * zc t x) * (1 * zc t x) * (zc t x ^ n * g t x) := by
    unfold lapF; rw [pow_succ]; ring
  rw [e]; exact h1

lemma continuous_lapF_slice {g : ℝ → ℝ → ℂ} (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (n : ℕ) (t : ℝ) : Continuous (fun p : ℝ × ℝ => lapF g n p.1 t p.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ => zc t p.2) := by unfold zc; fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ => g t p.2) :=
    hg.comp ((continuous_const).prodMk continuous_snd)
  exact ((Complex.continuous_ofReal.comp continuous_fst).mul h1).cexp.mul ((h1.pow n).mul h2)

lemma hasDerivAt_laplaceMoment {a b c d : ℝ} {g : ℝ → ℝ → ℂ}
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2)) (n : ℕ) (lam : ℝ) :
    HasDerivAt (laplaceMoment a b c d g n) (laplaceMoment a b c d g (n + 1) lam) lam := by
  have hin : ∀ l t, HasDerivAt (fun s => ∫ x in c..d, lapF g n s t x)
      (∫ x in c..d, lapF g (n + 1) l t x) l := fun l t =>
    hasDerivAt_intervalIntegral_ofC (continuous_lapF_slice hg n t)
      (continuous_lapF_slice hg (n + 1) t) (fun s x => hasDerivAt_lapF g n s t x)
  have hGc : Continuous (fun q : ℝ × ℝ => ∫ x in c..d, lapF g n q.1 q.2 x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (q : ℝ × ℝ) (x : ℝ) => lapF g n q.1 q.2 x) (continuous_lapF hg n) _ _
  have hG'c : Continuous (fun q : ℝ × ℝ => ∫ x in c..d, lapF g (n + 1) q.1 q.2 x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (q : ℝ × ℝ) (x : ℝ) => lapF g (n + 1) q.1 q.2 x)
      (continuous_lapF hg (n + 1)) _ _
  have key := hasDerivAt_intervalIntegral_ofC (a := a) (b := b) (t₀ := lam)
    (F := fun s t => ∫ x in c..d, lapF g n s t x)
    (F' := fun s t => ∫ x in c..d, lapF g (n + 1) s t x) hGc hG'c (fun s t => hin s t)
  unfold laplaceMoment
  exact key

/-- **All moments vanish.** If `∫∫ e^{λ(t + i x)} g = 0` for every real `λ`, then
`∫∫ (t + i x)^n g = 0` for every `n`. -/
theorem laplaceMoment_eq_zero {a b c d : ℝ} {g : ℝ → ℝ → ℂ}
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (h : ∀ lam : ℝ, laplaceMoment a b c d g 0 lam = 0) (n : ℕ) :
    ∫ t in a..b, ∫ x in c..d, zc t x ^ n * g t x = 0 := by
  have hall : ∀ n : ℕ, ∀ lam : ℝ, laplaceMoment a b c d g n lam = 0 := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro lam
      have hd := hasDerivAt_laplaceMoment (a := a) (b := b) (c := c) (d := d) hg n lam
      have hz : laplaceMoment a b c d g n = fun _ => 0 := funext ih
      rw [hz] at hd
      exact hd.unique (hasDerivAt_const lam 0)
  have := hall n 0
  simpa [laplaceMoment, lapF] using this


/-- `ζ^n / n! = ∑_{j ≤ n} (t^j / j!) ((i x)^{n-j} / (n-j)!)`. -/
lemma zc_pow_div_factorial (t x : ℝ) (n : ℕ) :
    zc t x ^ n / (n.factorial : ℂ) = ∑ j ∈ Finset.range (n + 1),
      ((t : ℂ) ^ j / (j.factorial : ℂ)) *
        ((Complex.I * x) ^ (n - j) / ((n - j).factorial : ℂ)) := by
  rw [zc, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((n - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - j)
  have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  rw [← hfac]; ring

/-- The `ζ`-moment of a jointly continuous `g`, split into `t`- and `x`-moments. -/
theorem zc_moment_split {a b c d : ℝ} {g : ℝ → ℝ → ℂ}
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2)) (n : ℕ) :
    (∫ t in a..b, ∫ x in c..d, zc t x ^ n * g t x) / (n.factorial : ℂ) =
      ∑ j ∈ Finset.range (n + 1), ∫ t in a..b, ((t : ℂ) ^ j / (j.factorial : ℂ)) *
        ∫ x in c..d, (Complex.I * x) ^ (n - j) / ((n - j).factorial : ℂ) * g t x := by
  have hgx : ∀ t, Continuous (fun x : ℝ => g t x) := fun t =>
    hg.comp ((continuous_const).prodMk continuous_id)
  have hin : ∀ (j : ℕ), Continuous (fun t : ℝ => ∫ x in c..d,
      (Complex.I * x) ^ (n - j) / ((n - j).factorial : ℂ) * g t x) := fun j =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (t : ℝ) (x : ℝ) => (Complex.I * x) ^ (n - j) / ((n - j).factorial : ℂ) * g t x)
      (by
        have : Continuous (fun q : ℝ × ℝ => (Complex.I * (q.2 : ℂ)) ^ (n - j) /
            ((n - j).factorial : ℂ) * g q.1 q.2) := by fun_prop
        exact this) c d
  have hint : ∀ j ∈ Finset.range (n + 1), IntervalIntegrable (fun t : ℝ =>
      ((t : ℂ) ^ j / (j.factorial : ℂ)) * ∫ x in c..d,
        (Complex.I * x) ^ (n - j) / ((n - j).factorial : ℂ) * g t x) volume a b :=
    fun j _ => Continuous.intervalIntegrable
      ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ j / (j.factorial : ℂ)).mul (hin j)) _ _
  rw [← intervalIntegral.integral_finsetSum hint, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hint2 : ∀ j ∈ Finset.range (n + 1), IntervalIntegrable (fun x : ℝ =>
      ((t : ℂ) ^ j / (j.factorial : ℂ)) *
        ((Complex.I * x) ^ (n - j) / ((n - j).factorial : ℂ) * g t x)) volume c d :=
    fun j _ => Continuous.intervalIntegrable (continuous_const.mul
      ((by fun_prop : Continuous fun x : ℝ =>
        (Complex.I * (x : ℂ)) ^ (n - j) / ((n - j).factorial : ℂ)).mul (hgx t))) _ _
  have e1 : ∀ j ∈ Finset.range (n + 1), ((t : ℂ) ^ j / (j.factorial : ℂ)) *
      (∫ x in c..d, (Complex.I * x) ^ (n - j) / ((n - j).factorial : ℂ) * g t x) =
      ∫ x in c..d, ((t : ℂ) ^ j / (j.factorial : ℂ)) *
        ((Complex.I * x) ^ (n - j) / ((n - j).factorial : ℂ) * g t x) :=
    fun j _ => (intervalIntegral.integral_const_mul _ _).symm
  rw [Finset.sum_congr rfl e1, ← intervalIntegral.integral_finsetSum hint2,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [div_eq_mul_inv, mul_comm (zc t x ^ n), mul_assoc, ← div_eq_mul_inv, zc_pow_div_factorial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Laplace

/-! ## The rung-1 data as moment identities -/

section Data

variable {μ : R2 → ℝ} {H : AnisoMatR 3}

/-- The `k`-th `x₀`-moment of the symbol, as a function of the flow coordinates
`q = (x₁, x₂, θ)`: `∫ (i x₀)^k / k! · S(θ; x₀, x₁, x₂) dx₀` over `|x₀| ≤ L/2`. -/
noncomputable def momentF (μ : R2 → ℝ) (H : AnisoMatR 3) (L : ℝ) (k : ℕ) (q : R3) : ℂ :=
  ∫ x₀ in (-L / 2)..(L / 2), (Complex.I * x₀) ^ k / (k.factorial : ℂ) *
    raySymbol μ (matC H) (q 2) (mk3 x₀ (q 0) (q 1))

lemma continuous_mk3_of {α : Type*} [TopologicalSpace α] {f g h : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => mk3 (f x) (g x) (h x) := by
  unfold mk3
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

lemma continuous_raySymbol (hμ : Continuous μ) (hH : ∀ i j, Continuous fun x => H x i j) :
    Continuous fun q : ℝ × R3 => raySymbol μ (matC H) q.1 q.2 := by
  have hm : Continuous fun q : ℝ × R3 => μ (yz2 q.2) :=
    hμ.comp (contDiff_yz2.continuous.comp continuous_snd)
  have hHc : ∀ i j, Continuous fun q : ℝ × R3 => (H q.2 i j : ℂ) := fun i j =>
    Complex.continuous_ofReal.comp ((hH i j).comp continuous_snd)
  unfold raySymbol complexCovec matC
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have he : Continuous fun q : ℝ × R3 => ((Real.exp (μ (yz2 q.2)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hm)
  have he2 : Continuous fun q : ℝ × R3 => ((Real.exp (-(2 * μ (yz2 q.2))) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hm.const_mul 2).neg)
  have hc : Continuous fun q : ℝ × R3 => ((Real.cos q.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)
  have hs : Continuous fun q : ℝ × R3 => ((Real.sin q.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)
  have := hHc 0 0; have := hHc 0 1; have := hHc 0 2; have := hHc 1 0; have := hHc 1 1
  have := hHc 1 2; have := hHc 2 0; have := hHc 2 1; have := hHc 2 2
  fun_prop

/-- **The moment identities.** If the attenuated data vanish for every `λ`, then for every
`n` the `n`-th Taylor coefficient at `λ = 0` vanishes:
`∑_{j ≤ n} ∫ t^j/j! · momentF (n - j) (φ_t p) dt = 0`. -/
theorem moment_identity {L T : ℝ} {M K : ℝ≥0} (hμ : Continuous μ)
    (hH : ∀ i j, Continuous fun x => H x i j)
    {hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M} {hK : LipschitzWith K (geodesicVecField μ)}
    (p : R3)
    (hdata : ∀ lam : ℝ, ∫ s in (-T)..T, ((Real.exp (lam * s) : ℝ) : ℂ) *
      partialFourierX0 L (raySymbol μ (matC H) ((geodesicFlow2D hM hK s p) 2)) lam
        (xy2 (geodesicFlow2D hM hK s p)) = 0) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ∫ s in (-T)..T, ((s : ℂ) ^ j / (j.factorial : ℂ)) *
      momentF μ H L (n - j) (geodesicFlow2D hM hK s p) = 0 := by
  have hφ : Continuous fun s : ℝ => geodesicFlow2D hM hK s p :=
    (odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id)
  have hg : Continuous (fun q : ℝ × ℝ => raySymbol μ (matC H) ((geodesicFlow2D hM hK q.1 p) 2)
      (mk3 q.2 ((geodesicFlow2D hM hK q.1 p) 0) ((geodesicFlow2D hM hK q.1 p) 1))) := by
    have hφ1 : Continuous fun q : ℝ × ℝ => geodesicFlow2D hM hK q.1 p := hφ.comp continuous_fst
    have hco : ∀ i, Continuous fun q : ℝ × ℝ => (geodesicFlow2D hM hK q.1 p) i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp hφ1
    have hpair : Continuous fun q : ℝ × ℝ => ((geodesicFlow2D hM hK q.1 p) 2,
        mk3 q.2 ((geodesicFlow2D hM hK q.1 p) 0) ((geodesicFlow2D hM hK q.1 p) 1)) :=
      (hco 2).prodMk (continuous_mk3_of continuous_snd (hco 0) (hco 1))
    have hc := continuous_raySymbol hμ hH
    have hc2 := hc.comp hpair
    exact hc2
  have h0 : ∀ lam : ℝ, laplaceMoment (-T) T (-L / 2) (L / 2) (fun s x => raySymbol μ (matC H)
      ((geodesicFlow2D hM hK s p) 2)
      (mk3 x ((geodesicFlow2D hM hK s p) 0) ((geodesicFlow2D hM hK s p) 1))) 0 lam = 0 := by
    intro lam
    rw [← hdata lam]
    unfold laplaceMoment partialFourierX0
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [lapF, zc, pow_zero, one_mul, xy2_apply_0, xy2_apply_1]
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have key := zc_moment_split (a := -T) (b := T) (c := -L / 2) (d := L / 2)
    (g := fun s x => raySymbol μ (matC H)
      ((geodesicFlow2D hM hK s p) 2)
      (mk3 x ((geodesicFlow2D hM hK s p) 0) ((geodesicFlow2D hM hK s p) 1))) hg n
  rw [laplaceMoment_eq_zero (g := fun s x => raySymbol μ (matC H)
      ((geodesicFlow2D hM hK s p) 2)
      (mk3 x ((geodesicFlow2D hM hK s p) 0) ((geodesicFlow2D hM hK s p) 1))) hg h0 n,
    zero_div] at key
  unfold momentF
  exact key.symm

end Data

/-! ## Fourier modes of a trigonometric polynomial of degree two -/

section Trig

lemma integral_cos_nat_mul (m : ℕ) (hm : m ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ :=
    fun θ _ => by
      have h1 : HasDerivAt (fun t => (m : ℝ) * t) (m : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
      have h2 := h1.sin.div_const (m : ℝ)
      convert h2 using 1; field_simp [hmR]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hs1 : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi m
  have hs2 : Real.sin ((m : ℝ) * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  rw [hs1, hs2]; ring

lemma integral_sin_nat_mul (m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * θ) = 0 := by
  have hodd : ∀ θ, Real.sin ((m : ℝ) * -θ) = -Real.sin ((m : ℝ) * θ) := fun θ => by
    rw [mul_neg, Real.sin_neg]
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ => Real.sin ((m : ℝ) * θ))
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h
  linarith

/-- A trigonometric polynomial of degree `≤ 2` in `θ` has no Fourier modes of order `≥ 3`. -/
theorem trig2_modes_eq_zero (a b c d e : ℝ) {j : ℕ} (hj : 3 ≤ j) :
    (∫ θ in (-Real.pi)..Real.pi, (a + b * Real.cos θ + c * Real.sin θ + d * Real.cos (2 * θ) +
        e * Real.sin (2 * θ)) * Real.cos ((j : ℝ) * θ)) = 0 ∧
    (∫ θ in (-Real.pi)..Real.pi, (a + b * Real.cos θ + c * Real.sin θ + d * Real.cos (2 * θ) +
        e * Real.sin (2 * θ)) * Real.sin ((j : ℝ) * θ)) = 0 := by
  have e1 : ∀ θ : ℝ, (((j + 1 : ℕ) : ℝ)) * θ = (j : ℝ) * θ + θ := fun θ => by push_cast; ring
  have e2 : ∀ θ : ℝ, (((j + 2 : ℕ) : ℝ)) * θ = (j : ℝ) * θ + 2 * θ := fun θ => by
    push_cast; ring
  have e3 : ∀ θ : ℝ, (((j - 1 : ℕ) : ℝ)) * θ = (j : ℝ) * θ - θ := fun θ => by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring
  have e4 : ∀ θ : ℝ, (((j - 2 : ℕ) : ℝ)) * θ = (j : ℝ) * θ - 2 * θ := fun θ => by
    rw [Nat.cast_sub (by omega : 2 ≤ j)]; push_cast; ring
  have hc : ∀ θ : ℝ, (a + b * Real.cos θ + c * Real.sin θ + d * Real.cos (2 * θ) +
        e * Real.sin (2 * θ)) * Real.cos ((j : ℝ) * θ) =
      a * Real.cos ((j : ℝ) * θ) +
      (b / 2) * Real.cos (((j + 1 : ℕ) : ℝ) * θ) + (b / 2) * Real.cos (((j - 1 : ℕ) : ℝ) * θ) +
      (c / 2) * Real.sin (((j + 1 : ℕ) : ℝ) * θ) - (c / 2) * Real.sin (((j - 1 : ℕ) : ℝ) * θ) +
      (d / 2) * Real.cos (((j + 2 : ℕ) : ℝ) * θ) + (d / 2) * Real.cos (((j - 2 : ℕ) : ℝ) * θ) +
      (e / 2) * Real.sin (((j + 2 : ℕ) : ℝ) * θ) - (e / 2) * Real.sin (((j - 2 : ℕ) : ℝ) * θ) :=
    fun θ => by
      rw [e1, e2, e3, e4, Real.cos_add, Real.cos_add, Real.cos_sub, Real.cos_sub, Real.sin_add,
        Real.sin_add, Real.sin_sub, Real.sin_sub]
      ring
  have hs : ∀ θ : ℝ, (a + b * Real.cos θ + c * Real.sin θ + d * Real.cos (2 * θ) +
        e * Real.sin (2 * θ)) * Real.sin ((j : ℝ) * θ) =
      a * Real.sin ((j : ℝ) * θ) +
      (b / 2) * Real.sin (((j + 1 : ℕ) : ℝ) * θ) + (b / 2) * Real.sin (((j - 1 : ℕ) : ℝ) * θ) +
      (c / 2) * Real.cos (((j - 1 : ℕ) : ℝ) * θ) - (c / 2) * Real.cos (((j + 1 : ℕ) : ℝ) * θ) +
      (d / 2) * Real.sin (((j + 2 : ℕ) : ℝ) * θ) + (d / 2) * Real.sin (((j - 2 : ℕ) : ℝ) * θ) +
      (e / 2) * Real.cos (((j - 2 : ℕ) : ℝ) * θ) - (e / 2) * Real.cos (((j + 2 : ℕ) : ℝ) * θ) :=
    fun θ => by
      rw [e1, e2, e3, e4, Real.cos_add, Real.cos_add, Real.cos_sub, Real.cos_sub, Real.sin_add,
        Real.sin_add, Real.sin_sub, Real.sin_sub]
      ring
  simp_rw [hc, hs]
  constructor <;>
  · simp (disch := first | omega | exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, integral_cos_nat_mul, integral_sin_nat_mul]
    simp


end Trig

/-! ## The symbol is a trigonometric polynomial of degree two in `θ` -/

section SymbolTrig

variable {μ : R2 → ℝ} {H : AnisoMatR 3}

/-- Coefficient functions of the degree-two expansion of the symbol in `θ`. -/
noncomputable def symCoef (μ : R2 → ℝ) (H : AnisoMatR 3) : Fin 5 → R3 → ℂ :=
  ![fun x => ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) * (H x 0 0 : ℂ) -
      ((H x 1 1 : ℂ) + (H x 2 2 : ℂ)) / 2,
    fun x => -2 * Complex.I * ((Real.exp (-μ (yz2 x)) : ℝ) : ℂ) * (H x 0 1 : ℂ),
    fun x => -2 * Complex.I * ((Real.exp (-μ (yz2 x)) : ℝ) : ℂ) * (H x 0 2 : ℂ),
    fun x => -((H x 1 1 : ℂ) - (H x 2 2 : ℂ)) / 2,
    fun x => -(H x 1 2 : ℂ)]

lemma raySymbol_trig (hHs : ∀ x, (H x).IsSymm) (θ : ℝ) (x : R3) :
    raySymbol μ (matC H) θ x = symCoef μ H 0 x + symCoef μ H 1 x * (Real.cos θ : ℂ) +
      symCoef μ H 2 x * (Real.sin θ : ℂ) + symCoef μ H 3 x * (Real.cos (2 * θ) : ℂ) +
      symCoef μ H 4 x * (Real.sin (2 * θ) : ℂ) := by
  have h10 : H x 1 0 = H x 0 1 := by
    have := congrFun (congrFun (hHs x) 0) 1; simpa [Matrix.transpose_apply] using this
  have h20 : H x 2 0 = H x 0 2 := by
    have := congrFun (congrFun (hHs x) 0) 2; simpa [Matrix.transpose_apply] using this
  have h21 : H x 2 1 = H x 1 2 := by
    have := congrFun (congrFun (hHs x) 1) 2; simpa [Matrix.transpose_apply] using this
  have hE : ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * ((Real.exp (-μ (yz2 x)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hE2 : ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) =
      ((Real.exp (-μ (yz2 x)) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
      Complex.ofReal_one]
  unfold raySymbol complexCovec matC symCoef
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four, h10, h20, h21,
    Real.cos_two_mul, Real.sin_two_mul, hE2]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  set E := ((Real.exp (μ (yz2 x)) : ℝ) : ℂ)
  set Ei := ((Real.exp (-μ (yz2 x)) : ℝ) : ℂ)
  set c := (Real.cos θ : ℂ)
  set sn := (Real.sin θ : ℂ)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  set a01 := (H x 0 1 : ℂ)
  set a02 := (H x 0 2 : ℂ)
  set a11 := (H x 1 1 : ℂ)
  set a12 := (H x 1 2 : ℂ)
  set a22 := (H x 2 2 : ℂ)
  linear_combination Complex.I * (E * Ei * Complex.I * a11 * c ^ 2 +
      2 * E * Ei * Complex.I * a12 * c * sn + E * Ei * Complex.I * a22 * sn ^ 2 -
      2 * Ei * a01 * c - 2 * Ei * a02 * sn + Complex.I * a11 * c ^ 2 +
      2 * Complex.I * a12 * c * sn + Complex.I * a22 * sn ^ 2) * hE +
    (a11 * c ^ 2 + 2 * a12 * c * sn + a22 * sn ^ 2) * hI + (-a22) * hcs

end SymbolTrig

/-! ## The moments are trigonometric polynomials of degree two -/

section MomentModes

variable {μ : R2 → ℝ} {H : AnisoMatR 3}

/-- The `θ`-independent coefficients of `momentF`. -/
noncomputable def momCoef (μ : R2 → ℝ) (H : AnisoMatR 3) (L : ℝ) (k : ℕ) (i : Fin 5)
    (a b : ℝ) : ℂ :=
  ∫ x₀ in (-L / 2)..(L / 2), (Complex.I * x₀) ^ k / (k.factorial : ℂ) *
    symCoef μ H i (mk3 x₀ a b)

lemma continuous_symCoef (hμ : Continuous μ) (hH : ∀ i j, Continuous fun x => H x i j)
    (i : Fin 5) : Continuous (symCoef μ H i) := by
  have hm : Continuous fun x : R3 => μ (yz2 x) := hμ.comp contDiff_yz2.continuous
  have hHc : ∀ i j, Continuous fun x : R3 => (H x i j : ℂ) := fun i j =>
    Complex.continuous_ofReal.comp (hH i j)
  have he1 : Continuous fun x : R3 => ((Real.exp (-μ (yz2 x)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hm.neg)
  have he2 : Continuous fun x : R3 => ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hm.const_mul 2).neg)
  have h00 := hHc 0 0; have h01 := hHc 0 1; have h02 := hHc 0 2
  have h11 := hHc 1 1; have h12 := hHc 1 2; have h22 := hHc 2 2
  fin_cases i <;> simp only [symCoef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] <;> fun_prop

lemma continuous_mk3_left (a b : ℝ) : Continuous fun x₀ : ℝ => mk3 x₀ a b :=
  continuous_mk3_of continuous_id continuous_const continuous_const

lemma momentF_trig (hμ : Continuous μ) (hH : ∀ i j, Continuous fun x => H x i j)
    (hHs : ∀ x, (H x).IsSymm) (L : ℝ) (k : ℕ) (q : R3) :
    momentF μ H L k q = momCoef μ H L k 0 (q 0) (q 1) +
      momCoef μ H L k 1 (q 0) (q 1) * (Real.cos (q 2) : ℂ) +
      momCoef μ H L k 2 (q 0) (q 1) * (Real.sin (q 2) : ℂ) +
      momCoef μ H L k 3 (q 0) (q 1) * (Real.cos (2 * q 2) : ℂ) +
      momCoef μ H L k 4 (q 0) (q 1) * (Real.sin (2 * q 2) : ℂ) := by
  have hmk := continuous_mk3_left (q 0) (q 1)
  have hw : Continuous fun x₀ : ℝ => (Complex.I * (x₀ : ℂ)) ^ k / (k.factorial : ℂ) := by
    fun_prop
  have hc : ∀ i : Fin 5, IntervalIntegrable (fun x₀ : ℝ => (Complex.I * (x₀ : ℂ)) ^ k /
      (k.factorial : ℂ) * symCoef μ H i (mk3 x₀ (q 0) (q 1))) volume (-L / 2) (L / 2) :=
    fun i => (hw.mul ((continuous_symCoef hμ hH i).comp hmk)).intervalIntegrable _ _
  unfold momentF momCoef
  simp_rw [raySymbol_trig hHs]
  have hpt : ∀ x₀ : ℝ, (Complex.I * (x₀ : ℂ)) ^ k / (k.factorial : ℂ) *
      (symCoef μ H 0 (mk3 x₀ (q 0) (q 1)) +
        symCoef μ H 1 (mk3 x₀ (q 0) (q 1)) * (Real.cos (q 2) : ℂ) +
        symCoef μ H 2 (mk3 x₀ (q 0) (q 1)) * (Real.sin (q 2) : ℂ) +
        symCoef μ H 3 (mk3 x₀ (q 0) (q 1)) * (Real.cos (2 * q 2) : ℂ) +
        symCoef μ H 4 (mk3 x₀ (q 0) (q 1)) * (Real.sin (2 * q 2) : ℂ)) =
      (Complex.I * (x₀ : ℂ)) ^ k / (k.factorial : ℂ) * symCoef μ H 0 (mk3 x₀ (q 0) (q 1)) +
      ((Complex.I * (x₀ : ℂ)) ^ k / (k.factorial : ℂ) * symCoef μ H 1 (mk3 x₀ (q 0) (q 1))) *
        (Real.cos (q 2) : ℂ) +
      ((Complex.I * (x₀ : ℂ)) ^ k / (k.factorial : ℂ) * symCoef μ H 2 (mk3 x₀ (q 0) (q 1))) *
        (Real.sin (q 2) : ℂ) +
      ((Complex.I * (x₀ : ℂ)) ^ k / (k.factorial : ℂ) * symCoef μ H 3 (mk3 x₀ (q 0) (q 1))) *
        (Real.cos (2 * q 2) : ℂ) +
      ((Complex.I * (x₀ : ℂ)) ^ k / (k.factorial : ℂ) * symCoef μ H 4 (mk3 x₀ (q 0) (q 1))) *
        (Real.sin (2 * q 2) : ℂ) := fun x₀ => by ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (((((hc 0).add ((hc 1).mul_const _)).add
      ((hc 2).mul_const _)).add ((hc 3).mul_const _))) ((hc 4).mul_const _),
    intervalIntegral.integral_add ((((hc 0).add ((hc 1).mul_const _)).add
      ((hc 2).mul_const _))) ((hc 3).mul_const _),
    intervalIntegral.integral_add (((hc 0).add ((hc 1).mul_const _))) ((hc 2).mul_const _),
    intervalIntegral.integral_add (hc 0) ((hc 1).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

/-- **The moments have no `θ`-modes of order `≥ 3`.** -/
theorem momentF_modes_eq_zero (hμ : Continuous μ) (hH : ∀ i j, Continuous fun x => H x i j)
    (hHs : ∀ x, (H x).IsSymm) (L : ℝ) (k : ℕ) {j : ℕ} (hj : 3 ≤ j) (x y : ℝ) :
    fourierCosMode j (fun q => (momentF μ H L k q).re) (mk2 x y) = 0 ∧
      fourierSinMode j (fun q => (momentF μ H L k q).re) (mk2 x y) = 0 ∧
      fourierCosMode j (fun q => (momentF μ H L k q).im) (mk2 x y) = 0 ∧
      fourierSinMode j (fun q => (momentF μ H L k q).im) (mk2 x y) = 0 := by
  set c : Fin 5 → ℂ := fun i => momCoef μ H L k i x y
  have hre : ∀ θ : ℝ, (momentF μ H L k (mk3 ((mk2 x y) 0) ((mk2 x y) 1) θ)).re =
      (c 0).re + (c 1).re * Real.cos θ + (c 2).re * Real.sin θ +
        (c 3).re * Real.cos (2 * θ) + (c 4).re * Real.sin (2 * θ) := fun θ => by
    rw [momentF_trig hμ hH hHs]
    simp only [mk2_apply_0, mk2_apply_1, mk3_apply_0, mk3_apply_1, mk3_apply_2, Complex.add_re,
      Complex.re_mul_ofReal, c]
  have him : ∀ θ : ℝ, (momentF μ H L k (mk3 ((mk2 x y) 0) ((mk2 x y) 1) θ)).im =
      (c 0).im + (c 1).im * Real.cos θ + (c 2).im * Real.sin θ +
        (c 3).im * Real.cos (2 * θ) + (c 4).im * Real.sin (2 * θ) := fun θ => by
    rw [momentF_trig hμ hH hHs]
    simp only [mk2_apply_0, mk2_apply_1, mk3_apply_0, mk3_apply_1, mk3_apply_2, Complex.add_im,
      Complex.im_mul_ofReal, c]
  have tr := trig2_modes_eq_zero (c 0).re (c 1).re (c 2).re (c 3).re (c 4).re hj
  have ti := trig2_modes_eq_zero (c 0).im (c 1).im (c 2).im (c 3).im (c 4).im hj
  unfold fourierCosMode fourierSinMode
  simp only [hre, him]
  rw [tr.1, tr.2, ti.1, ti.2]
  simp

end MomentModes

/-! ## Regularity, periodicity and support of the moments -/

section MomentRegularity

variable {μ : R2 → ℝ} {H : AnisoMatR 3}

lemma contDiff_mk3_triple : ContDiff ℝ (⊤ : WithTop ℕ∞)
    (fun z : R3 × ℝ => mk3 z.2 (z.1 0) (z.1 1)) := by
  have heq : (fun z : R3 × ℝ => mk3 z.2 (z.1 0) (z.1 1)) =
      fun z => z.2 • b3 0 + (z.1 0) • b3 1 + (z.1 1) • b3 2 := by
    funext z; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
  rw [heq]
  have h0 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z : R3 × ℝ => z.1 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z : R3 × ℝ => z.1 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  exact ((contDiff_snd.smul contDiff_const).add (h0.smul contDiff_const)).add
    (h1.smul contDiff_const)

lemma contDiff_momentF (hμ : ContDiff ℝ 3 μ) (hH : ∀ i j, ContDiff ℝ 3 fun x => H x i j)
    (L : ℝ) (k : ℕ) : ContDiff ℝ 3 (momentF μ H L k) := by
  have hmk : ContDiff ℝ 3 (fun z : R3 × ℝ => mk3 z.2 (z.1 0) (z.1 1)) :=
    contDiff_mk3_triple.of_le le_top
  have hm : ContDiff ℝ 3 (fun z : R3 × ℝ => μ (yz2 (mk3 z.2 (z.1 0) (z.1 1)))) :=
    hμ.comp ((contDiff_yz2.of_le le_top).comp hmk)
  have hHc : ∀ i j, ContDiff ℝ 3 (fun z : R3 × ℝ => (H (mk3 z.2 (z.1 0) (z.1 1)) i j : ℂ)) :=
    fun i j => (Complex.ofRealCLM.contDiff.comp ((hH i j).comp hmk))
  have hθ : ContDiff ℝ 3 (fun z : R3 × ℝ => z.1 2) :=
    ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp contDiff_fst)
  have hx : ContDiff ℝ 3 (fun z : R3 × ℝ => (z.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hE : ContDiff ℝ 3 (fun z : R3 × ℝ =>
      ((Real.exp (μ (yz2 (mk3 z.2 (z.1 0) (z.1 1)))) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hm)
  have hE2 : ContDiff ℝ 3 (fun z : R3 × ℝ =>
      ((Real.exp (-(2 * μ (yz2 (mk3 z.2 (z.1 0) (z.1 1))))) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul hm).neg)
  have hc : ContDiff ℝ 3 (fun z : R3 × ℝ => ((Real.cos (z.1 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hθ)
  have hs : ContDiff ℝ 3 (fun z : R3 × ℝ => ((Real.sin (z.1 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hθ)
  have h00 := hHc 0 0; have h01 := hHc 0 1; have h02 := hHc 0 2; have h10 := hHc 1 0
  have h11 := hHc 1 1; have h12 := hHc 1 2; have h20 := hHc 2 0; have h21 := hHc 2 1
  have h22 := hHc 2 2
  have hF : ContDiff ℝ 3 (fun z : R3 × ℝ => (Complex.I * (z.2 : ℂ)) ^ k / (k.factorial : ℂ) *
      raySymbol μ (matC H) (z.1 2) (mk3 z.2 (z.1 0) (z.1 1))) := by
    unfold raySymbol complexCovec matC
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    fun_prop
  exact hF.parametric_intervalIntegral (μ := volume) (a := -L / 2) (b := L / 2)

lemma momentF_periodic (L : ℝ) (k : ℕ) (q : R3) :
    momentF μ H L k (q + mk3 0 0 (2 * Real.pi)) = momentF μ H L k q := by
  unfold momentF
  refine intervalIntegral.integral_congr fun x₀ _ => ?_
  have h0 : (q + mk3 0 0 (2 * Real.pi)) 0 = q 0 := by simp [mk3]
  have h1 : (q + mk3 0 0 (2 * Real.pi)) 1 = q 1 := by simp [mk3]
  have h2 : (q + mk3 0 0 (2 * Real.pi)) 2 = q 2 + 2 * Real.pi := by simp [mk3]
  simp only [h0, h1, h2]
  unfold raySymbol complexCovec
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma norm_mk3_ge_one (a b c : ℝ) : |b| ≤ ‖mk3 a b c‖ := by
  have := PiLp.norm_apply_le (mk3 a b c) 1
  simpa [mk3] using this

lemma norm_mk3_ge_two (a b c : ℝ) : |c| ≤ ‖mk3 a b c‖ := by
  have := PiLp.norm_apply_le (mk3 a b c) 2
  simpa [mk3] using this

lemma momentF_supp {R L : ℝ} (hRL : 2 * R < L) (hHR : ∀ x : R3, R < ‖x‖ → H x = 0)
    (k : ℕ) (q : R3) (hq : ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2)) : momentF μ H L k q = 0 := by
  unfold momentF
  have hz : ∀ x₀ : ℝ, raySymbol μ (matC H) (q 2) (mk3 x₀ (q 0) (q 1)) = 0 := fun x₀ => by
    refine raySymbol_eq_zero (R := R) (fun i l x hx => by simp [matC, hHR x hx]) _ _ ?_
    rcases not_and_or.mp hq with h | h
    · exact lt_of_lt_of_le (by linarith [not_lt.mp h]) (norm_mk3_ge_one _ _ _)
    · exact lt_of_lt_of_le (by linarith [not_lt.mp h]) (norm_mk3_ge_two _ _ _)
  simp [hz]

end MomentRegularity

/-! ## Transport potentials of degree one -/

section Potentials

variable {μ : R2 → ℝ} {H : AnisoMatR 3}

/-- A real transport potential: `C³`, admissible, supported in the open box, and with no
`θ`-modes of order `≥ 2` on the closed box. -/
def IsMomentPotential (L : ℝ) (w : R3 → ℝ) : Prop :=
  ContDiff ℝ 3 w ∧ IsPestovAdmissible L w ∧
    (∀ q : R3, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → w q = 0) ∧
    ∀ j : ℕ, 2 ≤ j → ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      fourierCosMode j w (mk2 x y) = 0 ∧ fourierSinMode j w (mk2 x y) = 0

lemma isMomentPotential_zero (L : ℝ) : IsMomentPotential L (fun _ => 0) := by
  refine ⟨contDiff_const, ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩,
    fun _ _ => rfl, fun j _ x _ y _ => ?_⟩
  simp [fourierCosMode, fourierSinMode]

lemma eta_mk3 (p : R3) : p = mk3 (p 0) (p 1) (p 2) := by
  ext i; fin_cases i <;> simp [mk3]

lemma add_mk3_two_pi (p : R3) :
    p + mk3 0 0 (2 * Real.pi) = mk3 (p 0) (p 1) (p 2 + 2 * Real.pi) := by
  ext i; fin_cases i <;> simp [mk3]

lemma IsPestovAdmissible.periodic {L : ℝ} {w : R3 → ℝ} (h : IsPestovAdmissible L w) (p : R3) :
    w (p + mk3 0 0 (2 * Real.pi)) = w p := by
  rw [add_mk3_two_pi, h.1, ← eta_mk3]

lemma continuous_theta_slice {w : R3 → ℝ} (hw : Continuous w) (x y : ℝ) :
    Continuous fun θ : ℝ => w (mk3 x y θ) :=
  hw.comp (continuous_mk3_of continuous_const continuous_const continuous_id)

lemma fourierCosMode_add {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (j : ℕ)
    (q : R2) : fourierCosMode j (fun p => f p + g p) q =
      fourierCosMode j f q + fourierCosMode j g q := by
  unfold fourierCosMode
  rw [← mul_add, ← intervalIntegral.integral_add]
  · simp only [add_mul]
  · exact ((continuous_theta_slice hf _ _).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact ((continuous_theta_slice hg _ _).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _

lemma fourierSinMode_add {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (j : ℕ)
    (q : R2) : fourierSinMode j (fun p => f p + g p) q =
      fourierSinMode j f q + fourierSinMode j g q := by
  unfold fourierSinMode
  rw [← mul_add, ← intervalIntegral.integral_add]
  · simp only [add_mul]
  · exact ((continuous_theta_slice hf _ _).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact ((continuous_theta_slice hg _ _).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _

lemma fourierCosMode_neg (f : R3 → ℝ) (j : ℕ) (q : R2) :
    fourierCosMode j (fun p => -f p) q = -fourierCosMode j f q := by
  unfold fourierCosMode; simp [neg_mul, intervalIntegral.integral_neg]

lemma fourierSinMode_neg (f : R3 → ℝ) (j : ℕ) (q : R2) :
    fourierSinMode j (fun p => -f p) q = -fourierSinMode j f q := by
  unfold fourierSinMode; simp [neg_mul, intervalIntegral.integral_neg]

/-- **One real transport step.** A `C³` source of degree `≤ 2`, periodic, supported in the
box and with vanishing unattenuated X-ray transform, is `-X w` for a potential `w` of degree
`≤ 1`. -/
theorem exists_moment_potential_of_xray {L T : ℝ} (hL : 0 < L) (hμ : ContDiff ℝ 3 μ)
    (hKc : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK) (hesc : HasUniformEscapeTime L T hM hK)
    {F : R3 → ℝ} (hF : ContDiff ℝ 3 F) (hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p)
    (hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L → ∫ t in (-T)..T, F (geodesicFlow2D hM hK t p) = 0)
    (hmodes : ∀ j : ℕ, 3 ≤ j → ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      fourierCosMode j F (mk2 x y) = 0 ∧ fourierSinMode j F (mk2 x y) = 0) :
    ∃ w : R3 → ℝ, IsMomentPotential L w ∧ ∀ q, vfX μ w q = -F q := by
  obtain ⟨w, hw, hadm, hsupp, htr⟩ :=
    attenuated_geodesic_flow_transport_solution_of_vanishing_xray hL 0 hM hK hW_c3 hconv hesc
      hF hF_per hF_supp (fun p hp0 hp1 => by simpa using hxray p hp0 hp1)
  have htr' : ∀ q, vfX μ w q = -F q := fun q => by simpa using htr q
  have hX : vfX μ w = fun q => -F q := funext htr'
  refine ⟨w, ⟨hw, hadm, hsupp, ?_⟩, htr'⟩
  have hpsu := paternain_salo_uhlmann_tensor_xray_injective_2D hL 2 hμ hKc hw hadm
    (fun j hj x hx y hy => by
      rw [hX, fourierCosMode_neg, fourierSinMode_neg, (hmodes j hj x hx y hy).1,
        (hmodes j hj x hx y hy).2, neg_zero]
      exact ⟨rfl, rfl⟩)
  exact fun j hj x hx y hy => hpsu j (by simpa using hj) x hx y hy

end Potentials

/-! ## Integration by parts along the flow -/

section ByParts

variable {μ : R2 → ℝ}

lemma hasDerivAt_flow_comp {M K : ℝ≥0} {hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M}
    {hK : LipschitzWith K (geodesicVecField μ)} {w : R3 → ℝ} (hw : ContDiff ℝ 1 w)
    (p : R3) (t : ℝ) :
    HasDerivAt (fun s => w (geodesicFlow2D hM hK s p))
      (vfX μ w (geodesicFlow2D hM hK t p)) t := by
  have h := (hw.differentiable (by norm_num) (geodesicFlow2D hM hK t p)).hasFDerivAt.comp_hasDerivAt
    t (odeGlobalFlow_hasDerivAt hM hK p t)
  rw [← fderiv_geodesicVecField_eq_vfX]
  exact h

/-- **Integration by parts along a trajectory**, for a complex function whose real and
imaginary parts are `C¹` and vanish off the open box. -/
theorem flow_moment_by_parts {L T : ℝ} {M K : ℝ≥0} {hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M}
    {hK : LipschitzWith K (geodesicVecField μ)} (hesc : HasUniformEscapeTime L T hM hK)
    {u : R3 → ℂ} (hur : ContDiff ℝ 1 fun q => (u q).re) (hui : ContDiff ℝ 1 fun q => (u q).im)
    (hXr : Continuous (vfX μ fun q => (u q).re)) (hXi : Continuous (vfX μ fun q => (u q).im))
    (hsr : ∀ q : R3, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → u q = 0)
    (p : R3) (hp0 : |p 0| ≤ L) (hp1 : |p 1| ≤ L) (j : ℕ) :
    ∫ t in (-T)..T, ((t : ℂ) ^ j / (j.factorial : ℂ)) * u (geodesicFlow2D hM hK t p) =
      -∫ t in (-T)..T, ((t : ℂ) ^ (j + 1) / ((j + 1).factorial : ℂ)) *
        (((vfX μ (fun q => (u q).re) (geodesicFlow2D hM hK t p) : ℝ) : ℂ) +
          Complex.I * ((vfX μ (fun q => (u q).im) (geodesicFlow2D hM hK t p) : ℝ) : ℂ)) := by
  have hφ : Continuous fun s : ℝ => geodesicFlow2D hM hK s p :=
    (odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id)
  have hv : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt (fun s => u (geodesicFlow2D hM hK s p))
      (((vfX μ (fun q => (u q).re) (geodesicFlow2D hM hK t p) : ℝ) : ℂ) +
        Complex.I * ((vfX μ (fun q => (u q).im) (geodesicFlow2D hM hK t p) : ℝ) : ℂ)) t := by
    intro t _
    have h := ((hasDerivAt_flow_comp (hM := hM) (hK := hK) hur p t).ofReal_comp).add
      (((hasDerivAt_flow_comp (hM := hM) (hK := hK) hui p t).ofReal_comp).const_mul Complex.I)
    convert h using 1
    funext s; simp only [Pi.add_apply]; rw [mul_comm]; exact (Complex.re_add_im _).symm
  have hU : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt (fun s : ℝ => (s : ℂ) ^ (j + 1) /
      ((j + 1).factorial : ℂ)) ((t : ℂ) ^ j / (j.factorial : ℂ)) t := by
    intro t _
    have h := ((hasDerivAt_pow (j + 1) t).div_const ((j + 1).factorial : ℝ)).ofReal_comp
    convert h using 1
    · funext s; push_cast; ring
    · simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp
  have hU' : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ j / (j.factorial : ℂ)) volume (-T) T :=
    (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ j / (j.factorial : ℂ)).intervalIntegrable _ _
  have hV' : IntervalIntegrable (fun t : ℝ =>
      ((vfX μ (fun q => (u q).re) (geodesicFlow2D hM hK t p) : ℝ) : ℂ) +
        Complex.I * ((vfX μ (fun q => (u q).im) (geodesicFlow2D hM hK t p) : ℝ) : ℂ))
      volume (-T) T :=
    (((Complex.continuous_ofReal.comp (hXr.comp hφ))).add (continuous_const.mul
      (Complex.continuous_ofReal.comp (hXi.comp hφ)))).intervalIntegrable _ _
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hv hU' hV'
  have hT := hesc.1
  have hend : ∀ t : ℝ, T ≤ |t| → u (geodesicFlow2D hM hK t p) = 0 := fun t ht =>
    hsr _ (by simpa [xy2] using hesc.2 p hp0 hp1 t ht)
  rw [hend T (by rw [abs_of_pos hT]), hend (-T) (by rw [abs_neg, abs_of_pos hT])] at key
  simp only [mul_zero, sub_zero, zero_sub] at key
  rw [key, neg_neg]

end ByParts

/-! ## The moment induction -/

section Induction

variable {μ : R2 → ℝ} {H : AnisoMatR 3}

/-- The invariant after `k` steps: `u = u^{(k-1)}` has real and imaginary parts that are
potentials, and its weighted trajectory integrals are the shifted moments. -/
def MomentInv (μ : R2 → ℝ) (H : AnisoMatR 3) (L T : ℝ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (k : ℕ) (u : R3 → ℂ) : Prop :=
  IsMomentPotential L (fun q => (u q).re) ∧ IsMomentPotential L (fun q => (u q).im) ∧
    ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L → ∀ j : ℕ,
      ∫ t in (-T)..T, ((t : ℂ) ^ j / (j.factorial : ℂ)) * u (geodesicFlow2D hM hK t p) =
        ∑ i ∈ Finset.range k, ∫ t in (-T)..T,
          ((t : ℂ) ^ (j + 1 + i) / ((j + 1 + i).factorial : ℂ)) *
            momentF μ H L (k - 1 - i) (geodesicFlow2D hM hK t p)

lemma momentInv_zero (L T : ℝ) {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField μ)) : MomentInv μ H L T hM hK 0 (fun _ => 0) := by
  refine ⟨?_, ?_, fun p _ _ j => by simp⟩
  · simpa using isMomentPotential_zero L
  · simpa using isMomentPotential_zero L

lemma IsMomentPotential.contDiff_cplx {L : ℝ} {u : R3 → ℂ}
    (hr : IsMomentPotential L fun q => (u q).re) (hi : IsMomentPotential L fun q => (u q).im) :
    ContDiff ℝ 3 u := by
  have h : u = fun q => (((u q).re : ℝ) : ℂ) + Complex.I * (((u q).im : ℝ) : ℂ) :=
    funext fun q => by rw [mul_comm]; exact (Complex.re_add_im _).symm
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp hr.1).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hi.1))

lemma vfX_continuous_of_eq {w F : R3 → ℝ} (hF : Continuous F) (h : ∀ q, vfX μ w q = -F q) :
    Continuous (vfX μ w) := by
  have : vfX μ w = fun q => -F q := funext h
  rw [this]; exact hF.neg

/-- **The induction step.** -/
theorem momentInv_succ {R L T : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hμ : ContDiff ℝ 3 μ)
    (hKc : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK) (hesc : HasUniformEscapeTime L T hM hK)
    (hH : ∀ i j, ContDiff ℝ 3 fun x => H x i j) (hHs : ∀ x, (H x).IsSymm)
    (hHR : ∀ x : R3, R < ‖x‖ → H x = 0) (k : ℕ)
    (hmom : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∑ j ∈ Finset.range (k + 1), ∫ s in (-T)..T, ((s : ℂ) ^ j / (j.factorial : ℂ)) *
        momentF μ H L (k - j) (geodesicFlow2D hM hK s p) = 0)
    {u : R3 → ℂ} (hu : MomentInv μ H L T hM hK k u) :
    ∃ u' : R3 → ℂ, MomentInv μ H L T hM hK (k + 1) u' ∧
      (∀ q, vfX μ (fun q => (u' q).re) q = -((momentF μ H L k q).re + (u q).re)) ∧
      (∀ q, vfX μ (fun q => (u' q).im) q = -((momentF μ H L k q).im + (u q).im)) := by
  obtain ⟨hur, hui, hint⟩ := hu
  have hμc : Continuous μ := hμ.continuous
  have hHc : ∀ i j, Continuous fun x => H x i j := fun i j => (hH i j).continuous
  have hS3 := contDiff_momentF hμ hH L k
  have hSc : Continuous (momentF μ H L k) := hS3.continuous
  have huc : Continuous u := (IsMomentPotential.contDiff_cplx hur hui).continuous
  have hφ : ∀ p : R3, Continuous fun s : ℝ => geodesicFlow2D hM hK s p := fun p =>
    (odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id)
  have hGint : ∀ p : R3, IntervalIntegrable (fun t => momentF μ H L k (geodesicFlow2D hM hK t p) +
      u (geodesicFlow2D hM hK t p)) volume (-T) T := fun p =>
    (((hSc.comp (hφ p)).add (huc.comp (hφ p)))).intervalIntegrable _ _
  -- the complex source `G = S_k + u` has vanishing X-ray transform
  have hG : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, (momentF μ H L k (geodesicFlow2D hM hK t p) +
        u (geodesicFlow2D hM hK t p)) = 0 := by
    intro p hp0 hp1
    have hi1 : IntervalIntegrable (fun t => momentF μ H L k (geodesicFlow2D hM hK t p))
        volume (-T) T := (hSc.comp (hφ p)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => u (geodesicFlow2D hM hK t p)) volume (-T) T :=
      (huc.comp (hφ p)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2]
    have h0 := hint p hp0 hp1 0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add] at h0
    rw [h0]
    have hm := hmom p hp0 hp1
    rw [Finset.sum_range_succ'] at hm
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.sub_zero] at hm
    rw [← hm, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : 1 + i = i + 1 := by omega
    have e2 : k - 1 - i = k - (i + 1) := by omega
    rw [e1, e2]
  -- real pieces
  have hpiece : ∀ (F : R3 → ℝ), ContDiff ℝ 3 F →
      (∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p) →
      (∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0) →
      (∀ p : R3, |p 0| ≤ L → |p 1| ≤ L → ∫ t in (-T)..T, F (geodesicFlow2D hM hK t p) = 0) →
      (∀ j : ℕ, 3 ≤ j → ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        fourierCosMode j F (mk2 x y) = 0 ∧ fourierSinMode j F (mk2 x y) = 0) →
      ∃ w : R3 → ℝ, IsMomentPotential L w ∧ ∀ q, vfX μ w q = -F q :=
    fun F hF hper hsupp hx hmd =>
      exists_moment_potential_of_xray hL hμ hKc hM hK hW_c3 hconv hesc hF hper hsupp hx hmd
  have hmodesS := fun j (hj : 3 ≤ j) x y => momentF_modes_eq_zero hμc hHc hHs L k hj x y
  have hSsupp := momentF_supp (μ := μ) hRL hHR k
  obtain ⟨wr, hwr, hXr⟩ := hpiece (fun q => (momentF μ H L k q).re + (u q).re)
    ((Complex.reCLM.contDiff.comp hS3).add hur.1)
    (fun p => by simp only [momentF_periodic, IsPestovAdmissible.periodic hur.2.1 p])
    (fun p hp => by simp [hSsupp p hp, hur.2.2.1 p hp])
    (fun p hp0 hp1 => by
      have h := Complex.reCLM.intervalIntegral_comp_comm (hGint p)
      rw [hG p hp0 hp1, map_zero] at h
      simpa using h)
    (fun j hj x hx y hy => by
      rw [fourierCosMode_add (f := fun q => (momentF μ H L k q).re)
        (g := fun q => (u q).re) (Complex.continuous_re.comp hSc) hur.1.continuous,
        fourierSinMode_add (f := fun q => (momentF μ H L k q).re)
        (g := fun q => (u q).re) (Complex.continuous_re.comp hSc) hur.1.continuous,
        (hmodesS j hj x y).1, (hmodesS j hj x y).2.1, (hur.2.2.2 j (by omega) x hx y hy).1,
        (hur.2.2.2 j (by omega) x hx y hy).2]
      simp)
  obtain ⟨wi, hwi, hXi⟩ := hpiece (fun q => (momentF μ H L k q).im + (u q).im)
    ((Complex.imCLM.contDiff.comp hS3).add hui.1)
    (fun p => by simp only [momentF_periodic, IsPestovAdmissible.periodic hui.2.1 p])
    (fun p hp => by simp [hSsupp p hp, hui.2.2.1 p hp])
    (fun p hp0 hp1 => by
      have h := Complex.imCLM.intervalIntegral_comp_comm (hGint p)
      rw [hG p hp0 hp1, map_zero] at h
      simpa using h)
    (fun j hj x hx y hy => by
      rw [fourierCosMode_add (f := fun q => (momentF μ H L k q).im)
        (g := fun q => (u q).im) (Complex.continuous_im.comp hSc) hui.1.continuous,
        fourierSinMode_add (f := fun q => (momentF μ H L k q).im)
        (g := fun q => (u q).im) (Complex.continuous_im.comp hSc) hui.1.continuous,
        (hmodesS j hj x y).2.2.1, (hmodesS j hj x y).2.2.2, (hui.2.2.2 j (by omega) x hx y hy).1,
        (hui.2.2.2 j (by omega) x hx y hy).2]
      simp)
  set u' : R3 → ℂ := fun q => ((wr q : ℝ) : ℂ) + Complex.I * ((wi q : ℝ) : ℂ) with hu'_def
  have hre' : (fun q => (u' q).re) = wr := funext fun q => by simp [u']
  have him' : (fun q => (u' q).im) = wi := funext fun q => by simp [u']
  refine ⟨u', ⟨by rw [hre']; exact hwr, by rw [him']; exact hwi, ?_⟩,
    by rw [hre']; exact hXr, by rw [him']; exact hXi⟩
  intro p hp0 hp1 j
  have hXu : ∀ q, ((vfX μ (fun q => (u' q).re) q : ℝ) : ℂ) +
      Complex.I * ((vfX μ (fun q => (u' q).im) q : ℝ) : ℂ) = -(momentF μ H L k q + u q) := by
    intro q
    rw [hre', him', hXr q, hXi q]
    apply Complex.ext <;> simp
  have hcr : Continuous (vfX μ fun q => (u' q).re) := by
    rw [hre']
    exact vfX_continuous_of_eq ((Complex.continuous_re.comp hSc).add hur.1.continuous) hXr
  have hci : Continuous (vfX μ fun q => (u' q).im) := by
    rw [him']
    exact vfX_continuous_of_eq ((Complex.continuous_im.comp hSc).add hui.1.continuous) hXi
  have hbp := flow_moment_by_parts hesc (u := u')
    (by rw [hre']; exact hwr.1.of_le (by norm_num))
    (by rw [him']; exact hwi.1.of_le (by norm_num)) hcr hci
    (fun q hq => by
      have h1 := hwr.2.2.1 q hq
      have h2 := hwi.2.2.1 q hq
      simp [u', h1, h2]) p hp0 hp1 j
  rw [hbp]
  simp_rw [hXu]
  simp only [mul_neg, intervalIntegral.integral_neg, neg_neg, mul_add]
  have hw : Continuous fun t : ℝ => (t : ℂ) ^ (j + 1) / ((j + 1).factorial : ℂ) := by fun_prop
  have hj1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (j + 1) / ((j + 1).factorial : ℂ) *
      momentF μ H L k (geodesicFlow2D hM hK t p)) volume (-T) T :=
    (hw.mul (hSc.comp (hφ p))).intervalIntegrable _ _
  have hj2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (j + 1) / ((j + 1).factorial : ℂ) *
      u (geodesicFlow2D hM hK t p)) volume (-T) T :=
    (hw.mul (huc.comp (hφ p))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hj1 hj2]
  rw [hint p hp0 hp1 (j + 1), Finset.sum_range_succ' _ k]
  simp only [add_zero, Nat.add_sub_cancel, Nat.sub_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : j + 1 + (i + 1) = j + 1 + 1 + i := by omega
  have e2 : k - (i + 1) = k - 1 - i := by omega
  rw [e1, e2]

/-- **The moment potentials.** If the moment identities hold at every order, there is a
sequence `U` with `U 0 = 0` and, for every `n`, `X (U (n+1)) = -(momentF n + U n)`
(real and imaginary parts), every `U (n+1)` being a potential of degree `≤ 1`. -/
theorem exists_moment_potentials {R L T : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    (hμ : ContDiff ℝ 3 μ)
    (hKc : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK) (hesc : HasUniformEscapeTime L T hM hK)
    (hH : ∀ i j, ContDiff ℝ 3 fun x => H x i j) (hHs : ∀ x, (H x).IsSymm)
    (hHR : ∀ x : R3, R < ‖x‖ → H x = 0)
    (hdata : ∀ (lam : ℝ) (p : R3), |p 0| ≤ L → |p 1| ≤ L →
      ∫ s in (-T)..T, ((Real.exp (lam * s) : ℝ) : ℂ) *
        partialFourierX0 L (raySymbol μ (matC H) ((geodesicFlow2D hM hK s p) 2)) lam
          (xy2 (geodesicFlow2D hM hK s p)) = 0) :
    ∃ U : ℕ → R3 → ℂ, U 0 = (fun _ => 0) ∧ ∀ n : ℕ,
      IsMomentPotential L (fun q => (U (n + 1) q).re) ∧
      IsMomentPotential L (fun q => (U (n + 1) q).im) ∧
      (∀ q, vfX μ (fun q => (U (n + 1) q).re) q = -((momentF μ H L n q).re + (U n q).re)) ∧
      (∀ q, vfX μ (fun q => (U (n + 1) q).im) q = -((momentF μ H L n q).im + (U n q).im)) := by
  have hHc : ∀ i j, Continuous fun x => H x i j := fun i j => (hH i j).continuous
  have hmom : ∀ k : ℕ, ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∑ j ∈ Finset.range (k + 1), ∫ s in (-T)..T, ((s : ℂ) ^ j / (j.factorial : ℂ)) *
        momentF μ H L (k - j) (geodesicFlow2D hM hK s p) = 0 :=
    fun k p hp0 hp1 => moment_identity hμ.continuous hHc p (fun lam => hdata lam p hp0 hp1) k
  have step : ∀ (k : ℕ) (u : R3 → ℂ), MomentInv μ H L T hM hK k u →
      ∃ u' : R3 → ℂ, MomentInv μ H L T hM hK (k + 1) u' ∧
        (∀ q, vfX μ (fun q => (u' q).re) q = -((momentF μ H L k q).re + (u q).re)) ∧
        (∀ q, vfX μ (fun q => (u' q).im) q = -((momentF μ H L k q).im + (u q).im)) :=
    fun k u hu => momentInv_succ hL hRL hμ hKc hM hK hW_c3 hconv hesc hH hHs hHR k (hmom k) hu
  classical
  let next : (k : ℕ) → {u : R3 → ℂ // MomentInv μ H L T hM hK k u} →
      {u : R3 → ℂ // MomentInv μ H L T hM hK (k + 1) u} :=
    fun k u => ⟨(step k u.1 u.2).choose, (step k u.1 u.2).choose_spec.1⟩
  let V : (n : ℕ) → {u : R3 → ℂ // MomentInv μ H L T hM hK n u} :=
    fun n => Nat.rec ⟨fun _ => 0, momentInv_zero L T hM hK⟩ next n
  refine ⟨fun n => (V n).1, rfl, fun n => ?_⟩
  have hV : (V (n + 1)).1 = (step n (V n).1 (V n).2).choose := rfl
  obtain ⟨h1, h2, h3⟩ := (step n (V n).1 (V n).2).choose_spec
  refine ⟨(V (n + 1)).2.1, (V (n + 1)).2.2.1, ?_, ?_⟩
  · simp only [hV]; exact h2
  · simp only [hV]; exact h3

/-- **From zero linearized DtN data.** `exists_moment_potentials` with the data hypothesis
discharged by rung 1 (`attenuated_tensor_ray_eq_zero`). -/
theorem exists_moment_potentials_of_zeroData {R L T c_min C_max : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c_min) (hμ : ContDiff ℝ (5 : ℕ) μ)
    (hKc : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK) (hesc : HasUniformEscapeTime L T hM hK)
    (hnt : HasNonTrappingExit L hM hK) (hE₀ : IsAnisoElliptic c_min C_max (ctaUnit μ))
    (hH : ∀ i j, ContDiff ℝ 3 fun x => H x i j) (hHs : ∀ x, (H x).IsSymm)
    (hHR : ∀ x : R3, R < ‖x‖ → H x = 0) (hdata : HasZeroLinearizedData hL μ H) :
    ∃ U : ℕ → R3 → ℂ, U 0 = (fun _ => 0) ∧ ∀ n : ℕ,
      IsMomentPotential L (fun q => (U (n + 1) q).re) ∧
      IsMomentPotential L (fun q => (U (n + 1) q).im) ∧
      (∀ q, vfX μ (fun q => (U (n + 1) q).re) q = -((momentF μ H L n q).re + (U n q).re)) ∧
      (∀ q, vfX μ (fun q => (U (n + 1) q).im) q = -((momentF μ H L n q).im + (U n q).im)) :=
  exists_moment_potentials hL hRL (hμ.of_le (by norm_num)) hKc hM hK
    (isBoundedContDiff_of_le (by norm_num) hW) hconv hesc hH hHs hHR
    (fun lam p hp0 hp1 => attenuated_tensor_ray_eq_zero hL hRL hc hμ hM hK hW hesc hnt hE₀
      (fun i j => (hH i j).continuous) hHs hHR hdata lam p hp0 hp1)

end Induction

end MathlibExt.Analysis.Scattering.LinearizedCTAMomentTomography3D
