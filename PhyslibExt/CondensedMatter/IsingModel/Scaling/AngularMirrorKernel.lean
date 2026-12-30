/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularMirrorBand

/-!
# Reflection-positive kernels of the separated density (mirror input, rung R2)

Second rung of the `mirror` input of `AngularInduction.AngularInputs` (Qiu `lem:two-mirrors`):
reflection positivity of the limit moments, a statement about TESTS supported in a closed
half-space, passes to the separated density `S` of order `2p` at POINTS of the open half-space.

* `isPSDKernel_mirror`: for a signed-permutation mirror `ρ` (`SignedMirror`), the kernel
  `(A, B) ↦ S(ρ.τ A, B)` on lists of `p` distinct points of `{L > 0}` is symmetric and positive
  semidefinite. Instances: `signedMirror_coord`, `signedMirror_diag`, `signedMirror_antiDiag`.
* `mirrorK hij S α (A, x) (B, y) = S(R_α Θ R_x A, R_α R_y B)` with `Θ` the mirror `x_i = 0` and
  `R` the rotation of the plane `(i, j)`: the kernels of Qiu's proof. `mirrorK_zero_nonneg` and
  `mirrorK_quarter_nonneg`: for `α = 0` and `α = π/4` they are positive semidefinite, with
  complex weights, on the pairs (list, angle) whose lists stay in `{x_i > 0}` for angles in
  `(-r, r)` (`RotConf`). `R_{π/4} Θ R_{-π/4}` is the anti-diagonal mirror `x_i = -x_j`.
* `mirrorK_add_quarter`: under the band form at order `2p` the half-sum of the two kernels is
  `mirrorG A B (x + y)`, so it depends on `x + y` only; `mirrorG_nonneg`: it is positive
  semidefinite. This is the input shape of the smooth Gram realization (rung R3).
* `mirrorK_sub_quarter`: at `x = -u`, `y = u` the half-difference is
  `c₄ e^{4iu} + c₋₄ e^{-4iu}` for every band representation `(c₀, c₄, c₋₄)` of the
  configuration `(Θ A, B)`.
* `exists_rotConf`: any two lists of distinct points in `{x_i > 0}` lie in `RotConf` for a common
  `r > 0`.

Route for `isPSDKernel_mirror`: the kernel of the monomials of tents of radius `r` at the points is
positive semidefinite (`isPSDKernel_osKernel`); it is `∫ S · tentProd` at the joint configuration;
divided by the mass of the tents, which does not depend on the configuration, it tends to `S` there
(`tendsto_tentAvg`). No rotation invariance and no smoothness of `S` is used.

Following Z. Qiu, *Universal rotational invariance of three-dimensional spin models*
(arXiv:2612.26587), `angle.tex`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open MeasureTheory Set Filter Metric Topology
open scoped Real ComplexConjugate ComplexOrder
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.SepDensity

variable {d p : ℕ}

/-! ## Mirrors that are signed permutations -/

section mirror

variable {R : SiteReflection d}

/-- The facts used about a mirror: it is an involutive signed permutation of the coordinates and
its height `L` is continuous and odd. -/
structure SignedMirror (ρ : RealReflection R) : Prop where
  invol : ∀ z, ρ.τ (ρ.τ z) = z
  signed : ∃ (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ), ρ.τ = signedPermR σ s
  L_cont : Continuous ρ.L
  L_tau : ∀ z, ρ.L (ρ.τ z) = -ρ.L z

theorem signedMirror_coord (i : Fin d) : SignedMirror (coordReal i) where
  invol := coordReal_tau_tau i
  signed := ⟨_, _, coordReal_tau_eq i⟩
  L_cont := continuous_apply i
  L_tau z := by simp [coordReal]

theorem signedMirror_diag {i j : Fin d} (hij : i ≠ j) : SignedMirror (diagReal hij) where
  invol := diagReal_tau_tau hij
  signed := ⟨_, _, diagReal_tau_eq hij⟩
  L_cont := (continuous_apply i).sub (continuous_apply j)
  L_tau z := by simp [diagReal]

theorem signedMirror_antiDiag {i j : Fin d} (hij : i ≠ j) : SignedMirror (antiDiagReal hij) where
  invol z := by
    funext k
    by_cases hi : k = i
    · subst hi; simp [antiDiagReal]
    by_cases hj : k = j
    · subst hj; simp [antiDiagReal]
    simp [antiDiagReal, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  signed := ⟨Equiv.swap i j, fun k => if k = i ∨ k = j then -1 else 1, by
    funext z k
    simp only [antiDiagReal, signedPermR]
    split_ifs <;> simp⟩
  L_cont := (continuous_apply i).add (continuous_apply j)
  L_tau z := by simp [antiDiagReal]

variable {ρ : RealReflection R}

theorem SignedMirror.dist_tau (h : SignedMirror ρ) (z w : Fin d → ℝ) :
    dist (ρ.τ z) (ρ.τ w) = dist z w := by
  obtain ⟨σ, s, e⟩ := h.signed
  rw [e, dist_eq_norm, dist_eq_norm, Law.signedPermR_sub, Law.norm_signedPermR]

theorem SignedMirror.norm_tau (h : SignedMirror ρ) (z : Fin d → ℝ) : ‖ρ.τ z‖ = ‖z‖ := by
  obtain ⟨σ, s, e⟩ := h.signed
  rw [e, Law.norm_signedPermR]

theorem SignedMirror.tent_comp (h : SignedMirror ρ) (q : Fin d → ℝ) (r : ℝ) :
    tent q r ∘ ρ.τ = tent (ρ.τ q) r := by
  funext z
  have : dist (ρ.τ z) q = dist z (ρ.τ q) := by
    rw [← h.dist_tau z (ρ.τ q), h.invol]
  simp only [Function.comp, tent, this]

/-- Lists of `p` distinct points of the open half-space `{L > 0}`. -/
def HalfConf (ρ : RealReflection R) (p : ℕ) : Set (Fin p → Fin d → ℝ) :=
  {a | a ∈ sepSet d p ∧ ∀ l, 0 < ρ.L (a l)}

/-- The configuration `(τ a, b)` of `2p` points. -/
def mirrorConf (ρ : RealReflection R) (a b : Fin p → Fin d → ℝ) : Fin (p + p) → Fin d → ℝ :=
  Fin.append (fun l => ρ.τ (a l)) b

theorem SignedMirror.mirrorConf_mem (h : SignedMirror ρ) {a b : Fin p → Fin d → ℝ}
    (ha : a ∈ HalfConf ρ p) (hb : b ∈ HalfConf ρ p) : mirrorConf ρ a b ∈ sepSet d (p + p) := by
  have key : ∀ l l', ρ.τ (a l) ≠ b l' := fun l l' e => by
    have h1 := h.L_tau (a l)
    rw [e] at h1
    linarith [ha.2 l, hb.2 l']
  intro m m'
  refine Fin.addCases (fun l => ?_) (fun l => ?_) m <;>
    refine Fin.addCases (fun l' => ?_) (fun l' => ?_) m' <;> intro hne <;>
    simp only [mirrorConf, Fin.append_left, Fin.append_right]
  · intro e
    refine ha.1 (i := l) (j := l') (fun e' => hne (by rw [e'])) ?_
    rw [← h.invol (a l), e, h.invol]
  · exact key l l'
  · exact (key l' l).symm
  · exact hb.1 fun e' => hne (by rw [e'])

/-! ## Positivity at the points -/

/-- The mass of a product of tents does not depend on the centres. -/
theorem integral_tentProd_eq {k : ℕ} (x₀ : Fin k → Fin d → ℝ) (r : ℝ) :
    ∫ x, tentProd x₀ r x = ∫ x, tentProd (0 : Fin k → Fin d → ℝ) r x := by
  rw [← integral_sub_right_eq_self (fun x => tentProd (0 : Fin k → Fin d → ℝ) r x) x₀]
  congr 1
  funext x
  simp [tentProd, tent, dist_eq_norm]

/-- The monomial of the tents of radius `r` at the points of `a`. -/
noncomputable def tentMono (ρ : RealReflection R) (a : Fin p → Fin d → ℝ) (r : ℝ)
    (h : ∀ l z, tent (a l) r z ≠ 0 → 0 ≤ ρ.L z) : PosMono ρ where
  k := p
  A l := ⌈‖a l‖ + r⌉₊ + 1
  f l := tent (a l) r
  one_le _ := by omega
  cont _ := continuous_tent _ _
  supp := h

/-- The kernel of two tent monomials is the integral of the density against the tents at the
joint configuration. -/
theorem osKernel_tentMono [MomentScales d]
    (hd : 2 < d) (h : SignedMirror ρ) {S : (Fin (p + p) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd (p + p) S) {a b : Fin p → Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ l z, tent (a l) r z ≠ 0 → 0 ≤ ρ.L z) (hb : ∀ l z, tent (b l) r z ≠ 0 → 0 ≤ ρ.L z)
    (hsep : ∀ m m', m ≠ m' → 3 * r < dist (mirrorConf ρ a b m) (mirrorConf ρ a b m')) :
    osKernel (isingMoment hd) ρ (tentMono ρ a r ha) (tentMono ρ b r hb) =
      ∫ x, S x * tentProd (mirrorConf ρ a b) r x := by
  have e : Fin.append (fun l => tent (a l) r ∘ ρ.τ) (fun l => tent (b l) r) =
      fun m => tent (mirrorConf ρ a b m) r := by
    funext m
    refine Fin.addCases (fun l => ?_) (fun l => ?_) m
    · rw [Fin.append_left, mirrorConf, Fin.append_left, h.tent_comp]
    · rw [Fin.append_right, mirrorConf, Fin.append_right]
  change isingMoment hd (p + p)
    (Fin.append (fun l => ⌈‖a l‖ + r⌉₊ + 1) (fun l => ⌈‖b l‖ + r⌉₊ + 1))
    (Fin.append (fun l => tent (a l) r ∘ ρ.τ) (fun l => tent (b l) r)) = _
  rw [e, hS.2 r hr _ (append_ge_one (fun _ => by omega) (fun _ => by omega)) _
    (sepTests_tent hsep) ?_]
  · rfl
  intro m
  refine Fin.addCases (fun l => ?_) (fun l => ?_) m
  · rw [Fin.append_left, mirrorConf, Fin.append_left, ← h.norm_tau (a l)]
    exact tent_supportedIn _
  · rw [Fin.append_right, mirrorConf, Fin.append_right]
    exact tent_supportedIn _

theorem tendsto_mul_nhdsGT_zero (a : ℝ) : Tendsto (fun r : ℝ => a * r) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => a * r) (𝓝 0) (𝓝 (a * 0)) := tendsto_const_nhds.mul tendsto_id
  rw [mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Small tents at the points of an open half-space live in the half-space. -/
theorem SignedMirror.eventually_supp (h : SignedMirror ρ) {a : Fin p → Fin d → ℝ}
    (ha : a ∈ HalfConf ρ p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ l z, tent (a l) r z ≠ 0 → 0 ≤ ρ.L z := by
  refine Filter.eventually_all.2 fun l => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (h.L_cont.continuousAt.eventually (lt_mem_nhds (ha.2 l)))
  refine ((tendsto_mul_nhdsGT_zero 1).eventually (gt_mem_nhds hε)).mono fun r hr z hz => ?_
  exact (hball ((tent_ne_zero_iff.1 hz).trans (by linarith))).le

theorem eventually_sep {k : ℕ} {x₀ : Fin k → Fin d → ℝ} (hx₀ : x₀ ∈ sepSet d k) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m m', m ≠ m' → 3 * r < dist (x₀ m) (x₀ m') := by
  refine Filter.eventually_all.2 fun m => Filter.eventually_all.2 fun m' => ?_
  by_cases hm : m = m'
  · exact Eventually.of_forall fun _ h => absurd hm h
  · exact ((tendsto_mul_nhdsGT_zero 3).eventually (gt_mem_nhds (dist_pos.2 (hx₀ hm)))).mono
      fun r hr _ => hr

/-- **Reflection positivity of the separated density at points**: for a signed-permutation mirror
the kernel `(a, b) ↦ S(τ a, b)` on lists of `p` distinct points of the open half-space is symmetric
and positive semidefinite. -/
theorem isPSDKernel_mirror [MomentScales d] (hd : 2 < d) (h : SignedMirror ρ)
    {S : (Fin (p + p) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd (p + p) S) :
    IsPSDKernel fun a b : HalfConf ρ p => S (mirrorConf ρ a.1 b.1) := by
  have hos : IsPSDKernel (osKernel (isingMoment hd) ρ) :=
    isPSDKernel_osKernel (tendsto_isingSubseq hd) (isMomentLimit_isingMoment hd) ρ h.invol
      fun k A f hA hf => by
        obtain ⟨σ, s, e⟩ := h.signed
        rw [e]
        exact (isMomentLimit_isingMoment hd).signedPerm_invariant A hA f hf σ s
  set mass : ℝ → ℝ := fun r => ∫ x, tentProd (0 : Fin (p + p) → Fin d → ℝ) r x with hmass
  set K : ℝ → HalfConf ρ p → HalfConf ρ p → ℝ := fun r a b =>
    (∫ x, S x * tentProd (mirrorConf ρ a.1 b.1) r x) / mass r with hK
  have hlim : ∀ a b, Tendsto (fun r => K r a b) (𝓝[>] 0) (𝓝 (S (mirrorConf ρ a.1 b.1))) := by
    intro a b
    have := tendsto_tentAvg sepSet_isOpen hS.1 (h.mirrorConf_mem a.2 b.2)
    simpa only [hK, hmass, integral_tentProd_eq] using this
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  -- the tent kernel at a good radius
  have hval : ∀ (r : ℝ) (_ : 0 < r) (a b : HalfConf ρ p)
      (ha : ∀ l z, tent (a.1 l) r z ≠ 0 → 0 ≤ ρ.L z)
      (hb : ∀ l z, tent (b.1 l) r z ≠ 0 → 0 ≤ ρ.L z)
      (_ : ∀ m m', m ≠ m' → 3 * r < dist (mirrorConf ρ a.1 b.1 m) (mirrorConf ρ a.1 b.1 m')),
      K r a b = osKernel (isingMoment hd) ρ (tentMono ρ a.1 r ha) (tentMono ρ b.1 r hb) / mass r :=
    fun r hr a b ha hb hsep => by rw [osKernel_tentMono hd h hS hr ha hb hsep]
  refine ⟨fun a b => ?_, fun m g c => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hlim a b) (hlim b a) ?_
    filter_upwards [hpos, h.eventually_supp a.2, h.eventually_supp b.2,
      eventually_sep (h.mirrorConf_mem a.2 b.2), eventually_sep (h.mirrorConf_mem b.2 a.2)]
      with r hr ha hb hab hba
    rw [hval r hr a b ha hb hab, hval r hr b a hb ha hba, hos.1]
  · refine ge_of_tendsto (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ =>
      (hlim (g j) (g l)).const_mul (c j * c l)) ?_
    filter_upwards [hpos, Filter.eventually_all.2 fun j => h.eventually_supp (g j).2,
      Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun l =>
        eventually_sep (h.mirrorConf_mem (g j).2 (g l).2)] with r hr hsupp hsep
    have e : ∑ j, ∑ l, c j * c l * K r (g j) (g l) =
        (∑ j, ∑ l, c j * c l * osKernel (isingMoment hd) ρ (tentMono ρ (g j).1 r (hsupp j))
          (tentMono ρ (g l).1 r (hsupp l))) / mass r := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hval r hr _ _ (hsupp j) (hsupp l) (hsep j l), mul_div_assoc]
    rw [e]
    exact div_nonneg (hos.2 m (fun j => tentMono ρ (g j).1 r (hsupp j)) c)
      (integral_tentProd_pos _ hr).le

end mirror

/-- **Complex weights**: a symmetric real kernel, positive semidefinite for real weights, is
positive semidefinite for complex weights. -/
theorem _root_.StatMech.Ising.Scaling.Transfer.IsPSDKernel.complex {ι : Type*} {K : ι → ι → ℝ}
    (hK : IsPSDKernel K) (n : ℕ) (g : Fin n → ι) (c : Fin n → ℂ) :
    0 ≤ ∑ a, ∑ b, conj (c a) * c b * ((K (g a) (g b) : ℝ) : ℂ) := by
  have him : ∑ a, ∑ b, ((c a).re * (c b).im - (c a).im * (c b).re) * K (g a) (g b) = 0 := by
    have e : ∑ a, ∑ b, (c a).im * (c b).re * K (g a) (g b) =
        ∑ a, ∑ b, (c a).re * (c b).im * K (g a) (g b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hK.1 (g b) (g a)]; ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [e, sub_self]
  have hre := add_nonneg (hK.2 n g fun a => (c a).re) (hK.2 n g fun a => (c a).im)
  rw [Complex.nonneg_iff]
  constructor
  · refine hre.trans_eq ?_
    simp only [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · refine him.symm.trans ?_
    simp only [Complex.im_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

/-! ## The two kernels of Qiu's proof -/

section kernels

variable {i j : Fin d}

/-- Lists of `p` distinct points that every rotation by an angle in `(-r, r)` keeps in the open
half-space `{x_i > 0}`. -/
def RotConf (i j : Fin d) (r : ℝ) (p : ℕ) : Set (Fin p → Fin d → ℝ) :=
  {a | a ∈ sepSet d p ∧ ∀ x : ℝ, |x| < r → ∀ l, 0 < planeRot i j x (a l) i}

/-- The configuration `(Θ R_b A, R_b B)`, `Θ` the mirror `x_i = 0`. -/
noncomputable def rotPair (i j : Fin d) (A B : Fin p → Fin d → ℝ) (b : ℝ) :
    Fin (p + p) → Fin d → ℝ :=
  mirrorConf (coordReal i) (fun l => planeRot i j b (A l)) (fun l => planeRot i j b (B l))

/-- **Qiu's kernel** `K_α((A, x), (B, y)) = S(R_α Θ R_x A, R_α R_y B)`. -/
noncomputable def mirrorK (i j : Fin d) (S : (Fin (p + p) → Fin d → ℝ) → ℝ) (α : ℝ)
    (A : Fin p → Fin d → ℝ) (x : ℝ) (B : Fin p → Fin d → ℝ) (y : ℝ) : ℝ :=
  S fun m => planeRot i j α (mirrorConf (coordReal i) (fun l => planeRot i j x (A l))
    (fun l => planeRot i j y (B l)) m)

/-- The half-sum kernel as a function of `s = x + y`:
`½ (S(Θ R_{s/2} A, R_{s/2} B) + S(R_{π/4} (Θ R_{s/2} A, R_{s/2} B)))`. -/
noncomputable def mirrorG (i j : Fin d) (S : (Fin (p + p) → Fin d → ℝ) → ℝ)
    (A B : Fin p → Fin d → ℝ) (s : ℝ) : ℂ :=
  (((S (rotPair i j A B (s / 2)) +
    S fun m => planeRot i j (π / 4) (rotPair i j A B (s / 2) m)) / 2 : ℝ) : ℂ)

theorem rot_mem_halfConf (hij : i ≠ j) {r : ℝ} {A : Fin p → Fin d → ℝ} (hA : A ∈ RotConf i j r p)
    {x : ℝ} (hx : |x| < r) : (fun l => planeRot i j x (A l)) ∈ HalfConf (coordReal i) p :=
  ⟨planeRot_mem_sepSet hij x hA.1, fun l => hA.2 x hx l⟩

theorem rotPair_mem (hij : i ≠ j) {r : ℝ} {A B : Fin p → Fin d → ℝ} (hA : A ∈ RotConf i j r p)
    (hB : B ∈ RotConf i j r p) {b : ℝ} (hb : |b| < r) : rotPair i j A B b ∈ sepSet d (p + p) :=
  (signedMirror_coord i).mirrorConf_mem (rot_mem_halfConf hij hA hb) (rot_mem_halfConf hij hB hb)

/-- `Θ R_s = R_{-s} Θ`. -/
theorem coordReal_planeRot (hij : i ≠ j) (s : ℝ) (z : Fin d → ℝ) :
    (coordReal i).τ (planeRot i j s z) = planeRot i j (-s) ((coordReal i).τ z) := by
  funext l
  by_cases hli : l = i
  · subst hli
    simp [coordReal, planeRot_i, hij.symm]; ring
  by_cases hlj : l = j
  · subst hlj
    simp [coordReal, planeRot_j hij, hij.symm]
  simp [coordReal, planeRot_other hli hlj, hli]

/-- `R_{π/4} Θ = Θ' R_{π/4}` with `Θ'` the anti-diagonal mirror `x_i = -x_j`. -/
theorem planeRot_quarter_coordReal (hij : i ≠ j) (z : Fin d → ℝ) :
    planeRot i j (π / 4) ((coordReal i).τ z) =
      (antiDiagReal hij).τ (planeRot i j (π / 4) z) := by
  funext l
  by_cases hli : l = i
  · subst hli
    simp [coordReal, antiDiagReal, planeRot_i, planeRot_j hij, hij.symm]; ring
  by_cases hlj : l = j
  · subst hlj
    simp [coordReal, antiDiagReal, planeRot_i, planeRot_j hij, hij.symm]; ring
  simp [coordReal, antiDiagReal, planeRot_other hli hlj, hli, hlj,
    Equiv.swap_apply_of_ne_of_ne hli hlj]

/-- `R_{π/4}` takes `{x_i > 0}` into `{x_i + x_j > 0}`. -/
theorem quarter_mem_halfConf (hij : i ≠ j) {A : Fin p → Fin d → ℝ}
    (hA : A ∈ HalfConf (coordReal i) p) :
    (fun l => planeRot i j (π / 4) (A l)) ∈ HalfConf (antiDiagReal hij) p := by
  refine ⟨planeRot_mem_sepSet hij _ hA.1, fun l => ?_⟩
  have h : 0 < A l i := hA.2 l
  change 0 < planeRot i j (π / 4) (A l) i + planeRot i j (π / 4) (A l) j
  rw [planeRot_i, planeRot_j hij, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have : 0 < √2 * A l i := by positivity
  linarith

/-- The joint configuration in terms of half-angle rotation: `(Θ R_x A, R_y B)` is
`R_{(y-x)/2} (Θ R_b A, R_b B)` with `b = (x + y)/2`. -/
theorem mirrorConf_eq_rot (hij : i ≠ j) (A B : Fin p → Fin d → ℝ) (x y : ℝ) :
    mirrorConf (coordReal i) (fun l => planeRot i j x (A l)) (fun l => planeRot i j y (B l)) =
      fun m => planeRot i j ((y - x) / 2) (rotPair i j A B ((x + y) / 2) m) := by
  funext m
  refine Fin.addCases (fun l => ?_) (fun l => ?_) m
  · simp only [mirrorConf, rotPair, Fin.append_left, coordReal_planeRot hij, planeRot_add hij]
    congr 1; ring
  · simp only [mirrorConf, rotPair, Fin.append_right, planeRot_add hij]
    congr 1; ring

theorem mirrorK_eq_rot (hij : i ≠ j) (S : (Fin (p + p) → Fin d → ℝ) → ℝ) (α : ℝ)
    (A B : Fin p → Fin d → ℝ) (x y : ℝ) :
    mirrorK i j S α A x B y =
      S fun m => planeRot i j (α + (y - x) / 2) (rotPair i j A B ((x + y) / 2) m) := by
  simp only [mirrorK, mirrorConf_eq_rot hij, planeRot_add hij]

variable {S : (Fin (p + p) → Fin d → ℝ) → ℝ}

/-- **`K_0` is positive semidefinite** on (list, angle) pairs, complex weights. -/
theorem mirrorK_zero_nonneg [MomentScales d]
    (hd : 2 < d) (hij : i ≠ j) (hS : IsSepDensity hd (p + p) S) {r : ℝ}
    (n : ℕ) (g : Fin n → RotConf i j r p × Ioo (-r) r) (c : Fin n → ℂ) :
    0 ≤ ∑ a, ∑ b, conj (c a) * c b *
      ((mirrorK i j S 0 (g a).1 (g a).2 (g b).1 (g b).2 : ℝ) : ℂ) := by
  have := (isPSDKernel_mirror hd (signedMirror_coord i) hS).complex n
    (fun a => ⟨_, rot_mem_halfConf hij (g a).1.2 (abs_lt.2 (g a).2.2)⟩) c
  simpa only [mirrorK, planeRot_zero] using this

/-- **`K_{π/4}` is positive semidefinite** on (list, angle) pairs, complex weights: reflection
positivity in the anti-diagonal mirror. -/
theorem mirrorK_quarter_nonneg [MomentScales d]
    (hd : 2 < d) (hij : i ≠ j) (hS : IsSepDensity hd (p + p) S) {r : ℝ}
    (n : ℕ) (g : Fin n → RotConf i j r p × Ioo (-r) r) (c : Fin n → ℂ) :
    0 ≤ ∑ a, ∑ b, conj (c a) * c b *
      ((mirrorK i j S (π / 4) (g a).1 (g a).2 (g b).1 (g b).2 : ℝ) : ℂ) := by
  have := (isPSDKernel_mirror hd (signedMirror_antiDiag hij) hS).complex n
    (fun a => ⟨_, quarter_mem_halfConf hij
      (rot_mem_halfConf hij (g a).1.2 (abs_lt.2 (g a).2.2))⟩) c
  convert this using 7 with a _ b _
  unfold mirrorK
  congr 1
  funext m
  refine Fin.addCases (fun l => ?_) (fun l => ?_) m
  · simp only [mirrorConf, Fin.append_left, planeRot_quarter_coordReal hij]
  · simp only [mirrorConf, Fin.append_right]

/-! ## The half-sum and the half-difference under the band form -/

theorem exp_quarter_shift (θ : ℝ) :
    Complex.exp (4 * Complex.I * ((π / 4 + θ : ℝ) : ℂ)) = -Complex.exp (4 * Complex.I * θ) ∧
    Complex.exp (-4 * Complex.I * ((π / 4 + θ : ℝ) : ℂ)) = -Complex.exp (-4 * Complex.I * θ) := by
  constructor
  · rw [show 4 * Complex.I * ((π / 4 + θ : ℝ) : ℂ) = 4 * Complex.I * θ + π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  · rw [show -4 * Complex.I * ((π / 4 + θ : ℝ) : ℂ) = -4 * Complex.I * θ - π * Complex.I by
      push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring

/-- **The half-sum depends on `x + y` only**: under the band form at order `2p`,
`½ (K_0 + K_{π/4})((A, x), (B, y)) = mirrorG A B (x + y)`. -/
theorem mirrorK_add_quarter [MomentScales d]
    (hd : 2 < d) (hij : i ≠ j) (hS : IsSepDensity hd (p + p) S)
    (hb : BandSep (isingMoment hd) (coordRot hij) (p + p)) {r : ℝ} {A B : Fin p → Fin d → ℝ}
    (hA : A ∈ RotConf i j r p) (hB : B ∈ RotConf i j r p) {x y : ℝ} (hx : |x| < r) (hy : |y| < r) :
    (((mirrorK i j S 0 A x B y + mirrorK i j S (π / 4) A x B y) / 2 : ℝ) : ℂ) =
      mirrorG i j S A B (x + y) := by
  have hs : |(x + y) / 2| < r := by
    rw [abs_lt] at hx hy ⊢; constructor <;> linarith
  obtain ⟨c0, c4, cm4, h⟩ := bandSep_density hd hij hS hb (rotPair_mem hij hA hB hs)
  have h0 := h 0
  have h1 := h (π / 4)
  have h2 := h ((y - x) / 2)
  have h3 := h (π / 4 + (y - x) / 2)
  have e1 := exp_quarter_shift 0
  rw [add_zero] at e1
  have e3 := exp_quarter_shift ((y - x) / 2)
  rw [e1.1, e1.2] at h1
  rw [e3.1, e3.2] at h3
  simp only [planeRot_zero] at h0
  rw [mirrorK_eq_rot hij, mirrorK_eq_rot hij, zero_add, mirrorG]
  push_cast
  rw [h0, h1, h2, h3]
  ring

/-- **The half-sum kernel is positive semidefinite**, in the shape consumed by the smooth Gram
realization: `G A B (x + y)` on (list, angle) pairs. -/
theorem mirrorG_nonneg [MomentScales d] (hd : 2 < d) (hij : i ≠ j) (hS : IsSepDensity hd (p + p) S)
    (hb : BandSep (isingMoment hd) (coordRot hij) (p + p)) {r : ℝ}
    (n : ℕ) (g : Fin n → RotConf i j r p × Ioo (-r) r) (c : Fin n → ℂ) :
    0 ≤ ∑ a, ∑ b, conj (c a) * c b *
      mirrorG i j S (g a).1.1 (g b).1.1 (((g a).2 : ℝ) + (g b).2) := by
  have h2 : (0 : ℂ) ≤ 1 / 2 := by
    rw [Complex.nonneg_iff]; norm_num
  have := mul_nonneg h2 (add_nonneg (mirrorK_zero_nonneg hd hij hS n g c)
    (mirrorK_quarter_nonneg hd hij hS n g c))
  refine this.trans_eq ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mirrorK_add_quarter hd hij hS hb (g a).1.2 (g b).1.2 (abs_lt.2 (g a).2.2)
    (abs_lt.2 (g b).2.2)]
  push_cast
  ring

/-- **The half-difference at `x = -u`, `y = u`** is the fourth-harmonic part of the configuration
`(Θ A, B)`, for every band representation of it. -/
theorem mirrorK_sub_quarter (hij : i ≠ j) (S : (Fin (p + p) → Fin d → ℝ) → ℝ)
    (A B : Fin p → Fin d → ℝ) {c0 c4 cm4 : ℂ}
    (h : ∀ θ : ℝ, ((S fun m => planeRot i j θ (mirrorConf (coordReal i) A B m) : ℝ) : ℂ) =
      c0 + c4 * Complex.exp (4 * Complex.I * θ) + cm4 * Complex.exp (-4 * Complex.I * θ))
    (u : ℝ) :
    (((mirrorK i j S 0 A (-u) B u - mirrorK i j S (π / 4) A (-u) B u) / 2 : ℝ) : ℂ) =
      c4 * Complex.exp (4 * Complex.I * u) + cm4 * Complex.exp (-4 * Complex.I * u) := by
  have e : rotPair i j A B ((-u + u) / 2) = mirrorConf (coordReal i) A B := by
    simp only [rotPair, neg_add_cancel, zero_div, planeRot_zero]
  have hu : (u - -u) / 2 = u := by ring
  have h1 := h u
  have h2 := h (π / 4 + u)
  have e2 := exp_quarter_shift u
  rw [e2.1, e2.2] at h2
  rw [mirrorK_eq_rot hij, mirrorK_eq_rot hij, e, hu, zero_add]
  push_cast
  rw [h1, h2]
  ring

/-! ## A common angle range -/

theorem RotConf.mono {r r' : ℝ} (h : r' ≤ r) : RotConf i j r p ⊆ RotConf i j r' p :=
  fun _ hA => ⟨hA.1, fun x hx => hA.2 x (hx.trans_le h)⟩

/-- Two lists of distinct points of `{x_i > 0}` stay there under all rotations by angles in a
common interval `(-r, r)`, `r > 0`. -/
theorem exists_rotConf {A B : Fin p → Fin d → ℝ} (hA : A ∈ HalfConf (coordReal i) p)
    (hB : B ∈ HalfConf (coordReal i) p) :
    ∃ r > 0, A ∈ RotConf i j r p ∧ B ∈ RotConf i j r p := by
  have key : ∀ {C : Fin p → Fin d → ℝ}, C ∈ HalfConf (coordReal i) p →
      ∀ᶠ x in 𝓝 (0 : ℝ), ∀ l, 0 < planeRot i j x (C l) i := fun {C} hC => by
    refine Filter.eventually_all.2 fun l => ?_
    have hc : Continuous fun x : ℝ => planeRot i j x (C l) i := by
      simp only [planeRot_i]; fun_prop
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simp only [planeRot_zero]
    exact hC.2 l
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 ((key hA).and (key hB))
  have hx : ∀ x : ℝ, |x| < r → dist x 0 < r := fun x hx => by rwa [Real.dist_0_eq_abs]
  exact ⟨r, hr, ⟨hA.1, fun x h' => (h (hx x h')).1⟩, ⟨hB.1, fun x h' => (h (hx x h')).2⟩⟩

end kernels

end StatMech.Ising.Scaling.AngularInduction
