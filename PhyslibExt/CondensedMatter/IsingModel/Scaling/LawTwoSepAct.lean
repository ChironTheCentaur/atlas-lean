/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqTwo
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawL4Rep
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawMonoApprox
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepCentre

/-!
# The Pairing Across Two Mirrors as an Integral of the Separated Density (rung TS3, step 2)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: the operator `P(s) U(v)` between the two edge vectors translates the right
cluster by `s` in the normal and `v` in the tangential direction, so the pairing is one moment of
the reflected left cluster and the translated right cluster.

* `monoCls F j`: the class in the reflection space of a family monomial in the closed positive
  half;
* `MomentAct F W κ w`: **the one property of the operator that is used**: on classes of family
  monomials, `𝓑([X_j], W [X_k]) = κ · M(f_j ∘ τ ++ f_k(· - w))`. For `W = P(s) U(v)` this is Qiu's
  reading of the transfer matrix as a translation, `w = s e + v u`, `κ = 1`;
* `PosApprox F f G`: `f` is an `L²` limit of family monomials in the positive half whose tests
  converge uniformly to `G`;
* `MomentAct.pairing_eq_isingMoment`: the property passes to `PosApprox` limits;
* `pairMap`, `MomentAct.pairing_eq_integral`: against a separated density `S`, the pairing is
  `κ ∫ S(τ x', x'' + w) ∏ (G₁ ++ G₂)(x)`, the tests staying fixed and the density moving.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.SepDensity
open StatMech.Ising.Scaling.Law.SepBlock
open scoped ENNReal

variable {d : ℕ}

/-! ## The configuration tests of a pairing, and the moving density -/

section Config

variable {k₁ k₂ : ℕ}

/-- The tests of the pairing: the left ones reflected, the right ones translated by `w`. -/
def pairTests (τ : (Fin d → ℝ) → Fin d → ℝ) (G₁ : Fin k₁ → (Fin d → ℝ) → ℝ)
    (G₂ : Fin k₂ → (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) : Fin (k₁ + k₂) → (Fin d → ℝ) → ℝ :=
  Fin.append (fun i z => G₁ i (τ z)) (fun i z => G₂ i (z - w))

/-- The configuration map: reflect the left points, translate the right points by `w`. -/
def pairMap (τ : (Fin d → ℝ) → Fin d → ℝ) (w : Fin d → ℝ) (x : Fin (k₁ + k₂) → Fin d → ℝ) :
    Fin (k₁ + k₂) → Fin d → ℝ :=
  Fin.append (fun i => τ (x (Fin.castAdd k₂ i))) (fun i => x (Fin.natAdd k₁ i) + w)

theorem pairTests_pairMap {τ : (Fin d → ℝ) → Fin d → ℝ} (hτ : ∀ z, τ (τ z) = z)
    (G₁ : Fin k₁ → (Fin d → ℝ) → ℝ) (G₂ : Fin k₂ → (Fin d → ℝ) → ℝ) (w : Fin d → ℝ)
    (x : Fin (k₁ + k₂) → Fin d → ℝ) (i : Fin (k₁ + k₂)) :
    pairTests τ G₁ G₂ w i (pairMap τ w x i) = Fin.append G₁ G₂ i (x i) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [pairTests, pairMap, hτ]

theorem continuous_pairMap {τ : (Fin d → ℝ) → Fin d → ℝ} (hτ : Continuous τ) (w : Fin d → ℝ) :
    Continuous (pairMap (k₁ := k₁) (k₂ := k₂) τ w) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [pairMap, Fin.append_left]
    exact hτ.comp (continuous_apply _)
  · simp only [pairMap, Fin.append_right]
    exact (continuous_apply _).add continuous_const

theorem injective_pairMap {τ : (Fin d → ℝ) → Fin d → ℝ} (hτ : ∀ z, τ (τ z) = z) (w : Fin d → ℝ) :
    Function.Injective (pairMap (k₁ := k₁) (k₂ := k₂) τ w) := by
  intro x y h
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have := congrFun h (Fin.castAdd k₂ i)
    simp only [pairMap, Fin.append_left] at this
    rw [← hτ (x _), this, hτ]
  · have := congrFun h (Fin.natAdd k₁ i)
    simp only [pairMap, Fin.append_right] at this
    exact add_right_cancel this

theorem measurePreserving_pairMap {τ : (Fin d → ℝ) → Fin d → ℝ}
    (hτ : MeasurePreserving τ volume volume) (w : Fin d → ℝ) :
    MeasurePreserving (pairMap (k₁ := k₁) (k₂ := k₂) τ w) volume volume := by
  have h := measurePreserving_pi (fun _ : Fin (k₁ + k₂) => (volume : Measure (Fin d → ℝ)))
    (fun _ => volume)
    (f := fun i => Fin.append (fun _ : Fin k₁ => τ) (fun _ : Fin k₂ => fun z => z + w) i)
    (fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa only [Fin.append_left] using hτ
      · simpa only [Fin.append_right] using measurePreserving_add_right volume w)
  convert h using 1
  funext x i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [pairMap]

/-- The configuration map commutes with a rigid translation of the two clusters: moving the left
points by `a` and the right points by `b` is a change of `w` followed by the translation `τ a`. -/
theorem pairMap_add {τ : (Fin d → ℝ) → Fin d → ℝ} (hτ : ∀ z z', τ (z + z') = τ z + τ z')
    (w a b : Fin d → ℝ) (x : Fin (k₁ + k₂) → Fin d → ℝ) :
    pairMap τ w (x + Fin.append (fun _ => a) (fun _ => b)) =
      fun i => pairMap τ (w + b - τ a) x i + τ a := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [pairMap, hτ]
  · simp only [pairMap, Fin.append_right, Pi.add_apply]; abel

/-- **Fixed tests, moving density**: the change of variables `x ↦ pairMap τ w x`. -/
theorem integral_pairTests {τ : (Fin d → ℝ) → Fin d → ℝ} (hττ : ∀ z, τ (τ z) = z)
    (hτc : Continuous τ) (hτ : MeasurePreserving τ volume volume)
    (S : (Fin (k₁ + k₂) → Fin d → ℝ) → ℝ) (G₁ : Fin k₁ → (Fin d → ℝ) → ℝ)
    (G₂ : Fin k₂ → (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) :
    ∫ x, S x * ∏ i, pairTests τ G₁ G₂ w i (x i) =
      ∫ x, S (pairMap τ w x) * ∏ i, Fin.append G₁ G₂ i (x i) := by
  rw [← (measurePreserving_pairMap hτ w).integral_comp
    ((continuous_pairMap hτc w).measurableEmbedding (injective_pairMap hττ w))]
  simp only [pairTests_pairMap hττ]

theorem integrable_pairTests {τ : (Fin d → ℝ) → Fin d → ℝ} (hττ : ∀ z, τ (τ z) = z)
    (hτc : Continuous τ) (hτ : MeasurePreserving τ volume volume)
    {S : (Fin (k₁ + k₂) → Fin d → ℝ) → ℝ} {G₁ : Fin k₁ → (Fin d → ℝ) → ℝ}
    {G₂ : Fin k₂ → (Fin d → ℝ) → ℝ} {w : Fin d → ℝ}
    (h : Integrable fun x => S x * ∏ i, pairTests τ G₁ G₂ w i (x i)) :
    Integrable fun x => S (pairMap τ w x) * ∏ i, Fin.append G₁ G₂ i (x i) := by
  have h' := ((measurePreserving_pairMap hτ w).integrable_comp_emb
    ((continuous_pairMap hτc w).measurableEmbedding (injective_pairMap hττ w))).2 h
  simpa only [Function.comp_def, pairTests_pairMap hττ] using h'

end Config

/-! ## Mirrors of the chart frames -/

section Mirror

theorem signedPermR_add (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (z w : Fin d → ℝ) :
    signedPermR σ s (z + w) = signedPermR σ s z + signedPermR σ s w := by
  funext i; simp [signedPermR, mul_add]

theorem tau_add (c : ChartMirror d) (z w : Fin d → ℝ) :
    c.real.τ (z + w) = c.real.τ z + c.real.τ w := by
  obtain ⟨σ, s, h⟩ := c.exists_signedPerm
  rw [h, signedPermR_add]

/-- The chart mirrors preserve the volume (linear involutions). -/
theorem measurePreserving_tau (c : ChartMirror d) :
    MeasurePreserving c.real.τ (volume : Measure (Fin d → ℝ)) volume := by
  obtain ⟨σ, s, h⟩ := c.exists_signedPerm
  set f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := c.real.τ
      map_add' := tau_add c
      map_smul' := fun a z => by
        rw [h]; funext i; simp [signedPermR]; ring } with hf
  have hcomp : f ∘ₗ f = LinearMap.id := LinearMap.ext fun z => c.tau_tau z
  have hdet : LinearMap.det f * LinearMap.det f = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |LinearMap.det f| = 1 := by
    rcases mul_self_eq_one_iff.1 hdet with h | h <;> simp [h]
  refine ⟨c.real.cont.measurable, ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin d → ℝ))
    (f := f) (fun h0 => by rw [h0, abs_zero] at habs; exact zero_ne_one habs)
  rw [abs_inv, habs, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact this

end Mirror

/-! ## The action on classes of family monomials -/

/-- A bounded form with an operator in its second slot is sequentially continuous. -/
theorem tendsto_form_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] E →L[ℂ] ℂ) (W : E →L[ℂ] E) {u v : ℕ → E} {a b : E}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => B (u n) (W (v n))) atTop (𝓝 (B a (W b))) := by
  have hc : Continuous fun p : E × E => B p.1 (W p.2) := by
    have h1 : Continuous fun p : E × E => (B p.1, W p.2) :=
      (B.continuous.comp continuous_fst).prodMk (W.continuous.comp continuous_snd)
    exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := ℂ)).continuous.comp h1
  exact (hc.tendsto (a, b)).comp (hu.prodMk_nhds hv)

theorem supportedIn_sub {A : ℝ} {B : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : SupportedIn A g)
    {w : Fin d → ℝ} (hw : ‖w‖ ≤ B) : SupportedIn (A + B) fun z => g (z - w) := by
  intro y hy i
  have h1 := hg _ hy i
  have h2 : |w i| ≤ ‖w‖ := by
    have := norm_le_pi_norm w i; rwa [Real.norm_eq_abs] at this
  have h3 := abs_sub_abs_le_abs_sub (y i) (w i)
  simp only [Pi.sub_apply] at h1
  linarith

section Act

variable {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}
  (F : FamilyReflection T c.real)

/-- The reflection space of the half-space variables, in the `RS` spelling of the kernels. -/
abbrev lawRS [MomentScales d] : Type :=
  RS (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)
    (halfV (T := T) (posIdx T c.real) hd'.out)

/-- The class of a half-space variable. -/
noncomputable def halfCls [MomentScales d]
    : halfV (T := T) (posIdx T c.real) hd'.out →L[ℂ] lawRS F :=
  clsL (R := reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))

/-- The half-space variable of a family monomial. -/
noncomputable def monoHalf [MomentScales d]
    {k : ℕ} (j : Fin k → ℕ) (hj : ∀ i, j i ∈ posIdx T c.real) :
    halfV (T := T) (posIdx T c.real) hd'.out :=
  ⟨(memLp_monoFun hd'.out j).toLp _, monoFun_mem_halfV j hj⟩

/-- **The action of the operator between the edges, read on moments** (Qiu `sec:two`: `P(s) U(v)`
translates the right cluster): on classes of family monomials in the positive half,
`𝓑([X_j], W [X_k]) = κ · M(f_j ∘ τ ++ f_k(· - w))`, for any box radii in which the tests fit. -/
def MomentAct [MomentScales d] (W : lawRS F →L[ℂ] lawRS F) (κ : ℂ) (w : Fin d → ℝ) : Prop :=
  ∀ (k₁ k₂ : ℕ) (j₁ : Fin k₁ → ℕ) (j₂ : Fin k₂ → ℕ) (h₁ : ∀ i, j₁ i ∈ posIdx T c.real)
    (h₂ : ∀ i, j₂ i ∈ posIdx T c.real),
    (∀ i, SupportedIn (T.A (j₁ i) : ℝ) (T.f (j₁ i))) →
    (∀ i, SupportedIn (T.A (j₂ i) : ℝ) (T.f (j₂ i))) →
    ∀ R : Fin (k₁ + k₂) → ℕ, (∀ i, 1 ≤ R i) →
      (∀ i, SupportedIn (R i : ℝ)
        (pairTests c.real.τ (fun i => T.f (j₁ i)) (fun i => T.f (j₂ i)) w i)) →
      lawPairRS F (halfCls F (monoHalf j₁ h₁)) (W (halfCls F (monoHalf j₂ h₂))) =
        κ * (isingMoment hd'.out _ R
          (pairTests c.real.τ (fun i => T.f (j₁ i)) (fun i => T.f (j₂ i)) w) : ℂ)

/-- A half-space variable approximated by family monomials **in the positive half**, with tests
converging uniformly to `G`. -/
def PosApprox [MomentScales d] {k : ℕ} (f : halfV (T := T) (posIdx T c.real) hd'.out)
    (G : Fin k → (Fin d → ℝ) → ℝ) : Prop :=
  ∃ R : Fin k → ℕ, (∀ i, 1 ≤ R i) ∧
    ∃ a : MonoApprox T hd'.out id (f : Lp ℂ 2 (isingLaw T hd'.out : Measure (ℕ → ℝ))) G R,
      ∀ n i, a.j n i ∈ posIdx T c.real

/-- The classes of the approximating monomials converge. -/
theorem tendsto_halfCls_mono [MomentScales d] {k : ℕ} {f : halfV (T := T) (posIdx T c.real) hd'.out}
    {G : Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ}
    (a : MonoApprox T hd'.out id (f : Lp ℂ 2 (isingLaw T hd'.out : Measure (ℕ → ℝ))) G R)
    (hp : ∀ n i, a.j n i ∈ posIdx T c.real) :
    Tendsto (fun n => halfCls F (monoHalf (a.j n) (hp n))) atTop (𝓝 (halfCls F f)) := by
  refine ((halfCls F).continuous.tendsto f).comp (tendsto_subtype_rng.2 ?_)
  refine a.lim.congr fun n => ?_
  exact Lp.ext ((a.hv n).trans (memLp_monoFun hd'.out (a.j n)).coeFn_toLp.symm)

variable {F}

/-- **The action passes to limits of monomials**: for `f₁, f₂` approximated by family monomials
in the positive half with limiting tests `G₁, G₂`, `𝓑([f₁], W [f₂]) = κ · M(G₁ ∘ τ ++ G₂(· - w))`
for some box radii in which the limiting tests fit. -/
theorem MomentAct.pairing_eq_isingMoment [MomentScales d]
    {W : lawRS F →L[ℂ] lawRS F} {κ : ℂ} {w : Fin d → ℝ}
    (hW : MomentAct F W κ w) {k₁ k₂ : ℕ} {f₁ f₂ : halfV (T := T) (posIdx T c.real) hd'.out}
    {G₁ : Fin k₁ → (Fin d → ℝ) → ℝ} {G₂ : Fin k₂ → (Fin d → ℝ) → ℝ}
    (h₁ : PosApprox f₁ G₁) (h₂ : PosApprox f₂ G₂)
    (hG : ∀ i, Continuous (pairTests c.real.τ G₁ G₂ w i)) :
    ∃ R : Fin (k₁ + k₂) → ℕ, (∀ i, 1 ≤ R i) ∧
      (∀ i, SupportedIn (R i : ℝ) (pairTests c.real.τ G₁ G₂ w i)) ∧
      lawPairRS F (halfCls F f₁) (W (halfCls F f₂)) =
        κ * (isingMoment hd'.out _ R (pairTests c.real.τ G₁ G₂ w) : ℂ) := by
  obtain ⟨R₁, hR₁, a₁, hp₁⟩ := h₁
  obtain ⟨R₂, hR₂, a₂, hp₂⟩ := h₂
  set b : ℕ := ⌈‖w‖⌉₊
  have hb : ‖w‖ ≤ b := Nat.le_ceil _
  set R : Fin (k₁ + k₂) → ℕ := Fin.append R₁ (fun i => R₂ i + b)
  have hR : ∀ i, 1 ≤ R i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [R] using hR₁ i
    · have := hR₂ i; simp only [R, Fin.append_right]; omega
  have hsupp : ∀ {g₁ : Fin k₁ → (Fin d → ℝ) → ℝ} {g₂ : Fin k₂ → (Fin d → ℝ) → ℝ},
      (∀ i, SupportedIn (R₁ i : ℝ) (g₁ i)) → (∀ i, SupportedIn (R₂ i : ℝ) (g₂ i)) →
      ∀ i, SupportedIn (R i : ℝ) (pairTests c.real.τ g₁ g₂ w i) := by
    intro g₁ g₂ hg₁ hg₂ i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [R, pairTests, Fin.append_left]
      exact MonoApprox.supportedIn_comp_tau F (hg₁ i)
    · simp only [R, pairTests, Fin.append_right, Nat.cast_add]
      exact supportedIn_sub (hg₂ i) hb
  refine ⟨R, hR, hsupp a₁.supportedIn_G a₂.supportedIn_G, ?_⟩
  have hl := tendsto_form_comp (lawPairRS F) W (tendsto_halfCls_mono F a₁ hp₁)
    (tendsto_halfCls_mono F a₂ hp₂)
  have hterm : ∀ n, lawPairRS F (halfCls F (monoHalf (a₁.j n) (hp₁ n)))
      (W (halfCls F (monoHalf (a₂.j n) (hp₂ n)))) = κ * (isingMoment hd'.out _ R
        (pairTests c.real.τ (fun i => T.f (a₁.j n i)) (fun i => T.f (a₂.j n i)) w) : ℂ) := fun n =>
    hW k₁ k₂ _ _ (hp₁ n) (hp₂ n) (a₁.supp_own n) (a₂.supp_own n) R hR
      (hsupp (a₁.supp_R n) (a₂.supp_R n))
  have hr : Tendsto (fun n => isingMoment hd'.out _ R
      (pairTests c.real.τ (fun i => T.f (a₁.j n i)) (fun i => T.f (a₂.j n i)) w)) atTop
      (𝓝 (isingMoment hd'.out _ R (pairTests c.real.τ G₁ G₂ w))) := by
    refine tendsto_isingMoment_of_unif hd'.out R hR (fun n i => ?_) hG (M := max a₁.Mb a₂.Mb)
      (fun n i y => ?_) (fun i y => ?_) (fun ε hε => ?_)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [pairTests, Fin.append_left]; exact (T.cont _).comp c.real.cont
      · simp only [pairTests, Fin.append_right]
        exact (T.cont _).comp (continuous_id.sub continuous_const)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [pairTests, Fin.append_left]; exact (a₁.bound n i _).trans (le_max_left _ _)
      · simp only [pairTests, Fin.append_right]; exact (a₂.bound n i _).trans (le_max_right _ _)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [pairTests, Fin.append_left]; exact (a₁.abs_G_le i _).trans (le_max_left _ _)
      · simp only [pairTests, Fin.append_right]; exact (a₂.abs_G_le i _).trans (le_max_right _ _)
    · filter_upwards [a₁.unif ε hε, a₂.unif ε hε] with n hn₁ hn₂ i y
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [pairTests, Fin.append_left]; exact hn₁ i _
      · simp only [pairTests, Fin.append_right]; exact hn₂ i _
  simp only [hterm] at hl
  exact tendsto_nhds_unique hl (((Complex.continuous_ofReal.tendsto _).comp hr).const_mul κ)

/-- **The pairing across the two mirrors is an integral of the separated density** (Qiu
`sec:two`): with the tests of the two clusters kept in the positive half and the density read at
the reflected left points and the translated right points,
`𝓑([f₁], W [f₂]) = κ ∫ S(τ x', x'' + w) ∏ (G₁ ++ G₂)(x)`. -/
theorem MomentAct.pairing_eq_integral [MomentScales d]
    {W : lawRS F →L[ℂ] lawRS F} {κ : ℂ} {w : Fin d → ℝ}
    (hW : MomentAct F W κ w) {k₁ k₂ : ℕ} {f₁ f₂ : halfV (T := T) (posIdx T c.real) hd'.out}
    {G₁ : Fin k₁ → (Fin d → ℝ) → ℝ} {G₂ : Fin k₂ → (Fin d → ℝ) → ℝ}
    (h₁ : PosApprox f₁ G₁) (h₂ : PosApprox f₂ G₂)
    {S : (Fin (k₁ + k₂) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd'.out _ S) {δ : ℝ} (hδ : 0 < δ)
    (hsep : SepProdTest δ (pairTests c.real.τ G₁ G₂ w)) :
    Integrable (fun x => S (pairMap c.real.τ w x) * ∏ i, Fin.append G₁ G₂ i (x i)) ∧
      lawPairRS F (halfCls F f₁) (W (halfCls F f₂)) =
        κ * ((∫ x, S (pairMap c.real.τ w x) * ∏ i, Fin.append G₁ G₂ i (x i) : ℝ) : ℂ) := by
  obtain ⟨R, hR, hs, h⟩ := hW.pairing_eq_isingMoment h₁ h₂ hsep.1
  have hmp := measurePreserving_tau c
  refine ⟨integrable_pairTests c.tau_tau c.real.cont hmp ?_, ?_⟩
  · refine integrable_sep hS.1 hδ (R := ((∑ i, R i : ℕ) : ℝ)) (Nat.cast_nonneg _) hsep fun i => ?_
    refine (hs i).mono ?_
    exact_mod_cast Finset.single_le_sum (f := R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · rw [h, hS.2 δ hδ R hR _ hsep hs, integral_pairTests c.tau_tau c.real.cont hmp]

end Act

end StatMech.Ising.Scaling.Law.TwoSep
