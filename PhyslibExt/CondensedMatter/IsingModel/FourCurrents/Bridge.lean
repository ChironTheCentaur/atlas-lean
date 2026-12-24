/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.Meeting
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCIntersectionClustering
public import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Four currents with a given total are colourings of the total

The weight of four currents with total `m` is the weight of `m` times the number of colourings of
the edge copies of `m` that have these four currents as colour classes (`weight_mul_card`). Hence a
sum over four currents, two pairs of them with an event on the sum of each pair, is a sum over the
total current of its weight times a number of colourings (`hasSum_colourings`).
-/

@[expose] public section

namespace StatMech.Ising.FourCurrents

open Finset
open StatMech.Sharpness StatMech.Sharpness.FluxEdgeCopy

/-! ### Functions with given fibre sizes -/

section Multinomial

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The functions `α → κ` with fibres of sizes `n q` are counted by a multinomial coefficient. -/
lemma card_fibres_mul (n : κ → ℕ) (hn : ∑ q, n q = Fintype.card α) :
    #{f : α → κ | ∀ q, #{a | f a = q} = n q} * ∏ q, (n q).factorial
      = (Fintype.card α).factorial := by
  obtain ⟨φ, hφ⟩ : ∃ φ : α → κ, ∀ q, #{a | φ a = q} = n q := by
    have e : α ≃ Σ q, Fin (n q) := Fintype.equivOfCardEq (by simp [hn])
    refine ⟨fun a => (e a).1, fun q => ?_⟩
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((e.subtypeEquiv (q := fun s => s.1 = q) fun _ => Iff.rfl).trans
        (Equiv.sigmaSubtype q)), Fintype.card_fin]
  have hcard : ∀ (f : α → κ) (q : κ), Fintype.card {a // f a = q} = #{a | f a = q} :=
    fun f q => Fintype.card_subtype _
  rw [← Fintype.card_perm, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := fun g : Equiv.Perm α => φ ∘ g) (t := {f : α → κ | ∀ q, #{a | f a = q} = n q})]
  · rw [Finset.sum_congr rfl, Finset.sum_const, smul_eq_mul]
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨g₀, rfl⟩ : ∃ g₀ : Equiv.Perm α, φ ∘ g₀ = f := by
      have e : ∀ q, Nonempty ({a // f a = q} ≃ {a // φ a = q}) := fun q =>
        ⟨Fintype.equivOfCardEq (by rw [hcard, hcard, hf, hφ])⟩
      refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
        ((Equiv.sigmaCongrRight fun q => (e q).some).trans (Equiv.sigmaFiberEquiv φ)), ?_⟩
      funext a
      exact ((e (f a)).some ⟨a, rfl⟩).2
    have hs := DomMulAct.stabilizer_card φ
    simp_rw [hcard, hφ] at hs
    rw [← hs, Fintype.card_subtype]
    refine Finset.card_nbij' (fun g => g * g₀⁻¹) (fun g => g * g₀) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      funext a
      have := congrFun hg (g₀⁻¹ a)
      simpa using this
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      funext a
      have := congrFun hg (g₀ a)
      simpa using this
    · intro g _; simp
    · intro g _; simp
  · intro g _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    intro q
    rw [← hφ q]
    exact Finset.card_bij (fun a _ => g a) (by simp) (by simp) fun b hb =>
      ⟨g⁻¹ b, by simpa using hb, by simp⟩

end Multinomial

/-! ### Colour classes as currents -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The current of colour `q`. -/
noncomputable def colourFlux (m : ↥G.edgeFinset → ℕ) (c : Copy G m → Colour) (q : Colour) :
    ↥G.edgeFinset → ℕ := profileFlux G m (edgesOf c q)

lemma colourFlux_apply (m : ↥G.edgeFinset → ℕ) (c : Copy G m → Colour) (q : Colour)
    (e : ↥G.edgeFinset) : colourFlux G m c q e = #{i : Fin (m e) | c ⟨e, i⟩ = q} := by
  unfold colourFlux profileFlux
  symm
  refine Finset.card_bij (fun i _ => (⟨e, i⟩ : Copy G m)) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i _ j _ h; simpa using h
  · rintro ⟨e', i⟩ hi
    simp only [Finset.mem_filter, mem_edgesOf] at hi
    obtain ⟨h1, rfl⟩ := hi
    exact ⟨i, by simpa using h1, rfl⟩

lemma sum_colourFlux (m : ↥G.edgeFinset → ℕ) (c : Copy G m → Colour) (e : ↥G.edgeFinset) :
    ∑ q, colourFlux G m c q e = m e := by
  simp_rw [colourFlux_apply]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
  simp

/-- The number of colourings with given colour classes. -/
lemma card_colourFlux_mul (m : ↥G.edgeFinset → ℕ) (n : Colour → ↥G.edgeFinset → ℕ)
    (hn : ∀ e, ∑ q, n q e = m e) :
    #{c : Copy G m → Colour | colourFlux G m c = n} * ∏ e, ∏ q, (n q e).factorial
      = ∏ e, (m e).factorial := by
  have h1 : #{c : Copy G m → Colour | colourFlux G m c = n}
      = ∏ e, #{f : Fin (m e) → Colour | ∀ q, #{a | f a = q} = n q e} := by
    rw [← Fintype.card_piFinset]
    refine Finset.card_equiv (Equiv.piCurry fun _ _ => Colour) fun c => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff,
      colourFlux_apply]
    exact forall_comm
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [card_fibres_mul _ (by simp [hn]), Fintype.card_fin]

/-- **Four currents are a colouring of their total.** -/
theorem weight_mul_card (β : ℝ) (J : Sym2 V → ℝ) (m : ↥G.edgeFinset → ℕ)
    (n : Colour → ↥G.edgeFinset → ℕ) (hn : ∀ e, ∑ q, n q e = m e) :
    ∏ q, weight G β J (ofEdgeFun G (n q))
      = weight G β J (ofEdgeFun G m) * #{c : Copy G m → Colour | colourFlux G m c = n} := by
  simp_rw [weight_ofEdgeFun]
  rw [Finset.prod_comm]
  have h := congrArg (Nat.cast : ℕ → ℝ) (card_colourFlux_mul G m n hn)
  push_cast at h
  have h0 : ∏ e, ∏ q, ((n q e).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  have h0' : ∏ e, ((m e).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ => by positivity
  simp_rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hn]
  rw [div_mul_eq_mul_div, div_eq_div_iff h0 h0', ← h]
  ring

/-! ### Sums over four currents -/

/-- The edges of the two colours of a pair. -/
def pairEdges {ι : Type*} [Fintype ι] (c : ι → Colour) (b : Bool) : Finset ι := {e | (c e).2 = b}

open Classical in
/-- The number of colourings with sources `S q` in colour `q` and with the events `P b` for the
edges of the two pairs of colours. -/
noncomputable def pairCount {ι : Type*} [Fintype ι] [DecidableEq ι] (ends : ι → Sym2 V)
    (S : Colour → Finset V) (P : Bool → Finset ι → Prop) : ℕ :=
  #{c : ι → Colour | (∀ q, RandomCurrent.sources ends (edgesOf c q) = S q)
    ∧ ∀ b, P b (pairEdges c b)}

lemma profileFlux_pairEdges (m : ↥G.edgeFinset → ℕ) (c : Copy G m → Colour) (b : Bool) :
    profileFlux G m (pairEdges c b)
      = fun e => colourFlux G m c (false, b) e + colourFlux G m c (true, b) e := by
  funext e
  unfold colourFlux profileFlux
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    rcases h : c i with ⟨_ | _, b'⟩ <;> simp [pairEdges, h]
  · refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    simp only [Finset.mem_filter, mem_edgesOf] at h1 h2
    simp [h1.1] at h2

/-- Four currents, as two pairs. -/
abbrev Quad : Type _ :=
  ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) × ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))

/-- The current of colour `q` of a quadruple. -/
def quadFun (n : Quad G) (q : Colour) : ↥G.edgeFinset → ℕ :=
  if q.2 then (if q.1 then n.2.2 else n.2.1) else (if q.1 then n.1.2 else n.1.1)

/-- The total of a quadruple. -/
def quadTotal (n : Quad G) : ↥G.edgeFinset → ℕ := fun e => ∑ q, quadFun G n q e

/-- The quadruple of a colouring. -/
noncomputable def quadOf (m : ↥G.edgeFinset → ℕ) (c : Copy G m → Colour) : Quad G :=
  ((colourFlux G m c (false, false), colourFlux G m c (true, false)),
    (colourFlux G m c (false, true), colourFlux G m c (true, true)))

lemma quadFun_quadOf (m : ↥G.edgeFinset → ℕ) (c : Copy G m → Colour) :
    quadFun G (quadOf G m c) = colourFlux G m c := by
  funext ⟨a, b⟩; cases a <;> cases b <;> rfl

omit [DecidableEq V] in
lemma quadFun_injective : Function.Injective (quadFun G) := by
  intro n n' h
  have h1 := congrFun h (false, false)
  have h2 := congrFun h (true, false)
  have h3 := congrFun h (false, true)
  have h4 := congrFun h (true, true)
  exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)

lemma quadOf_eq_iff (m : ↥G.edgeFinset → ℕ) (c : Copy G m → Colour) (n : Quad G) :
    quadOf G m c = n ↔ colourFlux G m c = quadFun G n := by
  rw [← quadFun_quadOf, (quadFun_injective G).eq_iff]

/-- A sum over four currents is a sum over the total current and over its colourings. -/
theorem hasSum_quad (β : ℝ) (J : Sym2 V → ℝ) (Φ : Quad G → ℝ)
    (hs : Summable fun n : Quad G => (∏ q, weight G β J (ofEdgeFun G (quadFun G n q))) * Φ n) :
    HasSum (fun m => weight G β J (ofEdgeFun G m) * ∑ c : Copy G m → Colour, Φ (quadOf G m c))
      (∑' n : Quad G, (∏ q, weight G β J (ofEdgeFun G (quadFun G n q))) * Φ n) := by
  classical
  refine (hs.hasSum.tsum_fiberwise (quadTotal G)).congr_fun fun m => ?_
  set I : Finset (quadTotal G ⁻¹' {m}) := univ.image fun c : Copy G m → Colour =>
    ⟨quadOf G m c, by
      funext e; simp only [quadTotal, quadFun_quadOf]; exact sum_colourFlux G m c e⟩ with hI
  have hw : ∀ n : quadTotal G ⁻¹' {m}, ∏ q, weight G β J (ofEdgeFun G (quadFun G n.1 q))
      = weight G β J (ofEdgeFun G m) * #{c : Copy G m → Colour | quadOf G m c = n.1} := by
    intro n
    rw [weight_mul_card G β J m _ fun e => congrFun n.2 e]
    simp_rw [quadOf_eq_iff]
  rw [tsum_eq_sum (s := I)]
  · rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := I)
      (g := fun c : Copy G m → Colour => (⟨quadOf G m c, by
        funext e; simp only [quadTotal, quadFun_quadOf]
        exact sum_colourFlux G m c e⟩ : quadTotal G ⁻¹' {m}))
      (fun c _ => Finset.mem_image_of_mem _ (Finset.mem_univ c))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hw n, Finset.sum_congr rfl (g := fun _ => weight G β J (ofEdgeFun G m) * Φ n.1)]
    · rw [Finset.sum_const, nsmul_eq_mul]
      simp only [Subtype.ext_iff]
      ring
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [← hc.2]
  · intro n hn
    rw [hw n, Finset.card_eq_zero.mpr, Nat.cast_zero, mul_zero, zero_mul]
    refine Finset.filter_eq_empty_iff.mpr fun c _ hc => hn ?_
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, Subtype.ext hc⟩

open Classical in
/-- **Two pairs of currents as colourings of the total.** The product of two double current sums
with events is a sum over the total current of its weight times a number of colourings. -/
theorem hasSum_colourings (β : ℝ) (J : Sym2 V → ℝ) (S : Colour → Finset V)
    (P : Bool → Current V → Prop) :
    HasSum (fun m => weight G β J (ofEdgeFun G m) * pairCount (endsM G m) S
        fun b K => P b (ofEdgeFun G (profileFlux G m K)))
      (Triviality.doubleCurrentEventSum G β J (S (false, false)) (S (true, false)) (P false)
        * Triviality.doubleCurrentEventSum G β J (S (false, true)) (S (true, true)) (P true)) := by
  set F : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun pq =>
    (if Sharpness.sources G (ofEdgeFun G pq.1) = S (false, false)
        then weight G β J (ofEdgeFun G pq.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G pq.2) = S (true, false)
        then weight G β J (ofEdgeFun G pq.2) else 0)
      * (if P false (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0) with hF
  set H : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun pq =>
    (if Sharpness.sources G (ofEdgeFun G pq.1) = S (false, true)
        then weight G β J (ofEdgeFun G pq.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G pq.2) = S (true, true)
        then weight G β J (ofEdgeFun G pq.2) else 0)
      * (if P true (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0) with hH
  have hFs : Summable F := Triviality.summable_doubleCurrentEvent G β J _ _ _
  have hHs : Summable H := Triviality.summable_doubleCurrentEvent G β J _ _ _
  set Φ : Quad G → ℝ := fun n =>
    if (∀ q, Sharpness.sources G (ofEdgeFun G (quadFun G n q)) = S q)
      ∧ ∀ b, P b (ofEdgeFun G fun e => quadFun G n (false, b) e + quadFun G n (true, b) e)
      then 1 else 0 with hΦ
  have hFH : ∀ n : Quad G, (∏ q, weight G β J (ofEdgeFun G (quadFun G n q))) * Φ n
      = F n.1 * H n.2 := by
    rintro ⟨⟨p, q⟩, ⟨r, s⟩⟩
    simp only [hΦ, hF, hH, ofEdgeFun_add, Fintype.prod_prod_type, Fintype.prod_bool, quadFun,
      Prod.forall, Bool.forall_bool, ite_true, ite_false, Bool.false_eq_true]
    by_cases h1 : Sharpness.sources G (ofEdgeFun G p) = S (false, false)
    · by_cases h2 : Sharpness.sources G (ofEdgeFun G q) = S (true, false)
      · by_cases h3 : Sharpness.sources G (ofEdgeFun G r) = S (false, true)
        · by_cases h4 : Sharpness.sources G (ofEdgeFun G s) = S (true, true)
          · by_cases h5 : P false (ofEdgeFun G fun e => p e + q e)
            · by_cases h6 : P true (ofEdgeFun G fun e => r e + s e)
              · simp [h1, h2, h3, h4, h5, h6]; ring
              · simp [h6]
            · simp [h5]
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  have hsum : Summable fun n : Quad G =>
      (∏ q, weight G β J (ofEdgeFun G (quadFun G n q))) * Φ n := by
    simp_rw [hFH]
    exact summable_mul_of_summable_norm hFs.norm hHs.norm
  have h := hasSum_quad G β J Φ hsum
  simp_rw [hFH] at h
  rw [← tsum_mul_tsum_of_summable_norm hFs.norm hHs.norm] at h
  refine h.congr_fun fun m => ?_
  congr 1
  rw [pairCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hΦ, quadFun_quadOf, sources_eq, profileFlux_pairEdges, colourFlux, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

end StatMech.Ising.FourCurrents
