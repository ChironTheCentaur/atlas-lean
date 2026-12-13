/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.EncodingConverters
import MathlibExt.Computability.TuringMachine.Composition

/-!
# If P = NP then the polynomial hierarchy collapses to P

If `P = NP`, every level `Σ_k^p` and `Π_k^p` of the polynomial hierarchy lies in `P`,
so `PH = P`.

* Base `k = 0`: trivial encoding shifts `x ↦ (x, [])` and `(x, ws) ↦ x` show `P ⊆ Σ_0^p`
  and `Σ_0^p ∪ Π_0^p ⊆ P`.
* Complement: negating the verifier gives `L ∈ Π_k^p → Lᶜ ∈ Σ_k^p`, so `Σ_k^p ⊆ P` implies
  `Π_k^p ⊆ P` via `compl_mem_P`.
* Inductive step `Σ_{k+1}^p ⊆ P` from `Π_k^p ⊆ P` and `P = NP`: a `Σ_{k+1}^p` verifier
  `R(x, w :: ws)` with length bound `p(|x|)` is wrapped into a `Π_k^p` verifier `stepVerifier p R`
  on inputs `(u, ws)` that decodes `u = bitEncode (x, w)`, computes `p(|x|)` in unary via
  Horner's rule, enforces the alternating length guards `|w_j| ≤ p(|x|)` inside `p(|u|)`, and
  otherwise delegates to `R(x, w :: ws)`. By IH the inner `Π_k^p` language is in `P`, making
  the outer `∃ w` an `NP` language, hence in `P`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

open Turing Function Polynomial
open Cslib.Complexity.Classes Cslib.Complexity.DenseSAT
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program

/-! ### Bitstring encoding helpers -/

private theorem undelimit_eq_some_iff (s a b : List Bool) :
    undelimit s = some (a, b) ↔ s = delimit a ++ b := by
  constructor
  · intro h
    induction a generalizing s with
    | nil =>
        cases s with
        | nil => simp [undelimit] at h
        | cons c s' =>
            cases c with
            | false =>
                simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
                rw [h.2]; rfl
            | true =>
                cases s' with
                | nil => simp [undelimit] at h
                | cons d rest =>
                    simp only [undelimit, Option.map_eq_some_iff, Prod.mk.injEq] at h
                    rcases h with ⟨⟨_, _⟩, _, hnil, _⟩
                    cases hnil
    | cons x a ih =>
        cases s with
        | nil => simp [undelimit] at h
        | cons c s' =>
            cases c with
            | false => simp [undelimit] at h
            | true =>
                cases s' with
                | nil => simp [undelimit] at h
                | cons d rest =>
                    simp only [undelimit, Option.map_eq_some_iff, Prod.mk.injEq] at h
                    rcases h with ⟨⟨a', b'⟩, hrest, hcons, hb⟩
                    injection hcons with hdx ha
                    subst hdx; subst ha; subst hb
                    simp only [delimit, List.cons_append, ih rest hrest]
  · rintro rfl
    exact undelimit_delimit a b

private theorem bitDecode_bool_eq_some_iff (s : List Bool) (b : Bool) :
    bitDecode (α := Bool) s = some b ↔ s = [b] := by
  cases s with
  | nil => simp [bitDecode, BitstringEncoding.toEncoding]
  | cons c s' =>
      cases s' with
      | nil => simp [bitDecode, BitstringEncoding.toEncoding]
      | cons d t => simp [bitDecode, BitstringEncoding.toEncoding]

private theorem undelimitBlocksAux_eq_some_iff (fuel : ℕ) (s : List Bool)
    (ls : List (List Bool)) :
    undelimitBlocksAux fuel s = some ls → s = (ls.map delimit).flatten := by
  induction fuel generalizing s ls with
  | zero =>
      cases s with
      | nil =>
          intro h
          simp only [undelimitBlocksAux, Option.some.injEq] at h
          subst h; rfl
      | cons _ _ => simp [undelimitBlocksAux]
  | succ fuel ih =>
      cases s with
      | nil =>
          intro h
          simp only [undelimitBlocksAux, Option.some.injEq] at h
          subst h; rfl
      | cons b s' =>
          intro h
          simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨blk, rest⟩, hu, ⟨ls', hrec, rfl⟩⟩
          rw [(undelimit_eq_some_iff _ _ _).mp hu, ih rest ls' hrec]
          rfl

private theorem bitDecode_listBool_eq_some_iff (s x : List Bool) :
    bitDecode (α := List Bool) s = some x ↔ s = Converter.encSnd x := by
  constructor
  · intro h
    change (undelimitBlocks s).bind (List.mapM (bitDecode (α := Bool))) = some x at h
    rw [Option.bind_eq_some_iff] at h
    rcases h with ⟨ls, hblocks, hmap⟩
    have hs := undelimitBlocksAux_eq_some_iff s.length s ls hblocks
    have hls : ls = x.map (fun b => [b]) := by
      clear hs hblocks s
      induction ls generalizing x with
      | nil =>
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmap
          subst hmap; rfl
      | cons l ls ih =>
          simp only [List.mapM_cons] at hmap
          cases hb : bitDecode (α := Bool) l with
          | none => simp [hb] at hmap
          | some b =>
              cases htl : ls.mapM (bitDecode (α := Bool)) with
              | none => simp [hb, htl] at hmap
              | some x' =>
                  have hx : b :: x' = x := by simpa [hb, htl] using hmap
                  subst hx
                  rw [(bitDecode_bool_eq_some_iff l b).mp hb, ih x' htl]
                  rfl
    rw [hs, hls]
    clear hs hblocks hmap s hls ls
    induction x with
    | nil => rfl
    | cons b x ih =>
        simp only [List.map_cons, List.flatten_cons, Converter.encSnd, List.flatMap_cons] at ih ⊢
        rw [ih]; rfl
  · rintro rfl
    rw [← Converter.bitEncode_list]
    exact bitDecode_bitEncode x

private theorem bitDecode_pair_eq_some_iff (u x w : List Bool) :
    bitDecode (α := List Bool × List Bool) u = some (x, w) ↔
      u = Converter.encFst x ++ false :: Converter.encSnd w := by
  constructor
  · intro h
    unfold bitDecode BitstringEncoding.instProd at h
    dsimp only at h
    cases hu : undelimit u with
    | none => simp [hu] at h
    | some p =>
        rcases p with ⟨blk, rest⟩
        simp only [hu] at h
        cases h1 : bitDecode (α := List Bool) blk with
        | none => simp [h1] at h
        | some a =>
            cases h2 : bitDecode (α := List Bool) rest with
            | none => simp [h1, h2] at h
            | some b =>
                simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                rw [(undelimit_eq_some_iff _ _ _).mp hu,
                  (bitDecode_listBool_eq_some_iff blk a).mp h1,
                  (bitDecode_listBool_eq_some_iff rest b).mp h2,
                  Converter.delimit_eq, Converter.flatMap_delimit_encSnd]
                simp
  · rintro rfl
    rw [← Converter.bitEncode_pair_eq]
    exact bitDecode_bitEncode (x, w)

private theorem bitEncode_list_listBool_cons (w : List Bool) (ws : List (List Bool)) :
    bitEncode (w :: ws) = Converter.encFst w ++ false :: bitEncode ws := by
  change delimit (bitEncode w) ++ bitEncode ws = _
  rw [Converter.bitEncode_list, Converter.delimit_eq, Converter.flatMap_delimit_encSnd]
  simp

private theorem bitEncode_pair_listBool_list (x : List Bool) (ws : List (List Bool)) :
    (BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (x, ws) =
      Converter.encFst x ++ false :: bitEncode ws := by
  change delimit (bitEncode x) ++ bitEncode ws = _
  rw [Converter.bitEncode_list, Converter.delimit_eq, Converter.flatMap_delimit_encSnd]
  simp

/-! ### Alternating quantifier algebra and guarded length bounds -/

private def guarded : Bool → ℕ → (List (List Bool) → Bool) → List (List Bool) → Bool
  | _, _, f, [] => f []
  | flag, bound, f, w :: ws =>
      if w.length ≤ bound then
        guarded (!flag) bound (fun ws' => f (w :: ws')) ws
      else !flag

private theorem altQuant_const_true (b : ℕ → ℕ) (k : ℕ) (flag : Bool) (x : List Bool) :
    AltQuant b k flag (fun _ => true) x := by
  induction k generalizing flag with
  | zero => simp [AltQuant]
  | succ k ih =>
      cases flag with
      | true => exact ⟨[], by simp, ih false⟩
      | false => intro _ _; exact ih true

private theorem altQuant_const_false (b : ℕ → ℕ) (k : ℕ) (flag : Bool) (x : List Bool) :
    ¬ AltQuant b k flag (fun _ => false) x := by
  induction k generalizing flag with
  | zero => simp [AltQuant]
  | succ k ih =>
      cases flag with
      | true =>
          rintro ⟨_, _, h⟩
          exact ih false h
      | false =>
          intro h
          exact ih true (h [] (by simp))

private theorem altQuant_not (b : ℕ → ℕ) (k : ℕ) (flag : Bool)
    (R : List Bool × List (List Bool) → Bool) (x : List Bool) :
    AltQuant b k (!flag) (fun q => !R q) x ↔ ¬ AltQuant b k flag R x := by
  induction k generalizing flag R with
  | zero =>
      cases flag <;> simp [AltQuant]
  | succ k ih =>
      cases flag with
      | true =>
          simp only [Bool.not_true, AltQuant, not_exists, not_and]
          refine forall_congr' fun w => imp_congr_right fun _ => ?_
          simpa using ih false (fun p => R (p.1, w :: p.2))
      | false =>
          simp only [Bool.not_false, AltQuant, not_forall, exists_prop]
          refine exists_congr fun w => and_congr_right fun _ => ?_
          simpa using ih true (fun p => R (p.1, w :: p.2))

private theorem altQuant_congr_bound {b₁ b₂ : ℕ → ℕ} {k : ℕ} {flag : Bool}
    {R₁ R₂ : List Bool × List (List Bool) → Bool} {x y : List Bool}
    (hb : b₁ x.length = b₂ y.length)
    (hR : ∀ ws, ws.length = k → R₁ (x, ws) = R₂ (y, ws)) :
    AltQuant b₁ k flag R₁ x ↔ AltQuant b₂ k flag R₂ y := by
  induction k generalizing flag R₁ R₂ with
  | zero =>
      simp only [AltQuant, hR [] rfl]
  | succ k ih =>
      cases flag with
      | true =>
          simp only [AltQuant, hb]
          refine exists_congr fun w => and_congr_right fun _ => ?_
          exact ih (fun ws hws => hR (w :: ws) (by simp [hws]))
      | false =>
          simp only [AltQuant, hb]
          refine forall_congr' fun w => imp_congr_right fun _ => ?_
          exact ih (fun ws hws => hR (w :: ws) (by simp [hws]))

private theorem altQuant_guarded {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (k : ℕ) (flag : Bool)
    (f : List (List Bool) → Bool) (x : List Bool) :
    AltQuant (fun _ => b₂) k flag (fun q => guarded flag b₁ f q.2) x ↔
      AltQuant (fun _ => b₁) k flag (fun q => f q.2) x := by
  induction k generalizing flag f with
  | zero =>
      simp [AltQuant, guarded]
  | succ k ih =>
      cases flag with
      | true =>
          simp only [AltQuant]
          constructor
          · rintro ⟨w, hw₂, h⟩
            by_cases hw₁ : w.length ≤ b₁
            · refine ⟨w, hw₁, ?_⟩
              have h' : AltQuant (fun _ => b₂) k false
                  (fun q => guarded false b₁ (fun ws => f (w :: ws)) q.2) x := by
                simpa [guarded, hw₁] using h
              exact (ih false (fun ws => f (w :: ws))).mp h'
            · exfalso
              have h' : AltQuant (fun _ => b₂) k false (fun _ => false) x := by
                simpa [guarded, hw₁] using h
              exact altQuant_const_false (fun _ => b₂) k false x h'
          · rintro ⟨w, hw₁, h⟩
            refine ⟨w, hw₁.trans hb, ?_⟩
            have h' := (ih false (fun ws => f (w :: ws))).mpr h
            simpa [guarded, hw₁] using h'
      | false =>
          simp only [AltQuant]
          constructor
          · intro h w hw₁
            have h' := h w (hw₁.trans hb)
            have h'' : AltQuant (fun _ => b₂) k true
                (fun q => guarded true b₁ (fun ws => f (w :: ws)) q.2) x := by
              simpa [guarded, hw₁] using h'
            exact (ih true (fun ws => f (w :: ws))).mp h''
          · intro h w hw₂
            by_cases hw₁ : w.length ≤ b₁
            · have h' := (ih true (fun ws => f (w :: ws))).mpr (h w hw₁)
              simpa [guarded, hw₁] using h'
            · have h' := altQuant_const_true (fun _ => b₂) k true x
              simpa [guarded, hw₁] using h'

/-! ### Simple polynomial-time encoding shifts and negation -/

section SmallTMs

private inductive SStk | inp | out | stash
  deriving DecidableEq

private instance : Fintype SStk where
  elems := ⟨↑[SStk.inp, .out, .stash], by decide⟩
  complete k := by cases k <;> decide

private def sstk (i o t : List Bool) : SStk → List Bool
  | .inp => i
  | .out => o
  | .stash => t

private theorem update_sstk_inp (i o t l : List Bool) :
    update (sstk i o t) .inp l = sstk l o t := by
  funext k; cases k <;> rfl

private theorem update_sstk_out (i o t l : List Bool) :
    update (sstk i o t) .out l = sstk i l t := by
  funext k; cases k <;> rfl

private theorem update_sstk_stash (i o t l : List Bool) :
    update (sstk i o t) .stash l = sstk i o l := by
  funext k; cases k <;> rfl

/-! #### Negation on `Bool` -/

private def notTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop () (fun _ o => !(o.getD false)) <|
    .push () id <| .load (fun _ => false) .halt

private theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  refine ⟨{
    tm := notTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1
    outputsFun := fun b => by
      refine ⟨⟨1, ?_⟩, by simp⟩
      change Run notTM.m 1 (initList notTM [b]) (haltList notTM [!b])
      apply Run.single
      apply congrArg (TM2.Cfg.mk none false)
      funext k; cases k; rfl
  }⟩

/-! #### `x ↦ (x, [])` via `delimit` -/

private inductive DelimLab | read | emit
  deriving DecidableEq

private instance : Fintype DelimLab where
  elems := ⟨↑[DelimLab.read, .emit], by decide⟩
  complete l := by cases l <;> decide

private def delimProg : DelimLab → TM2.Stmt (fun _ : SStk => Bool) DelimLab (Option Bool)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .stash (fun s => s.getD false) (.goto fun _ => .read))
        (.push .out (fun _ => false) (.goto fun _ => .emit))
  | .emit =>
      .pop .stash (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun s => s.getD false) <|
          .push .out (fun _ => true) (.goto fun _ => .emit))
        .halt

private def delimTM : FinTM2 where
  K := SStk
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := DelimLab
  main := .read
  σ := Option Bool
  initialState := none
  m := delimProg

private theorem delim_read_run (s t : List Bool) (v : Option Bool) :
    Run delimProg (s.length + 1) ⟨some .read, v, sstk s [] t⟩
      ⟨some .emit, none, sstk [] [false] (s.reverse ++ t)⟩ := by
  induction s generalizing t v with
  | nil =>
      exact Run.single (by simp [delimProg, TM2.stepAux, sstk, update_sstk_inp, update_sstk_out])
  | cons b s ih =>
      have h := ih (b :: t) (some b)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, delimProg, TM2.stepAux, sstk, update_sstk_inp, update_sstk_stash]

private theorem delim_emit_run (t o : List Bool) (v : Option Bool) :
    Run delimProg (t.length + 1) ⟨some .emit, v, sstk [] o t⟩
      ⟨none, none, sstk [] (t.reverse.flatMap (fun b => [true, b]) ++ o) []⟩ := by
  induction t generalizing o v with
  | nil =>
      exact Run.single (by simp [delimProg, TM2.stepAux, sstk, update_sstk_stash])
  | cons b t ih =>
      have h := ih (true :: b :: o) (some b)
      simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, delimProg, TM2.stepAux, sstk, update_sstk_stash, update_sstk_out]

private theorem isPolyTime_pairNil :
    IsPolyTime (fun x : List Bool => (x, ([] : List (List Bool)))) := by
  refine ⟨{
    tm := delimTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => by
      set s := (BitstringEncoding.toEncoding (α := List Bool)).encode x
      have h1 := delim_read_run s [] none
      have h2 := delim_emit_run s.reverse [false] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2
      have h := h1.trans h2
      have henc : (BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
          (x, []) = s.flatMap (fun b => [true, b]) ++ [false] := by
        change delimit s ++ [] = _
        rw [List.append_nil, Converter.delimit_eq]
      refine ⟨⟨s.length + 1 + (s.length + 1), ?_⟩, by simp; omega⟩
      have hi : initList delimTM (s.map (Equiv.refl Bool).symm) =
          ⟨some .read, none, sstk s [] []⟩ := by
        unfold initList; congr 1; funext k
        cases k
        · simp [delimTM, sstk]; rfl
        · simp [delimTM, sstk]
        · simp [delimTM, sstk]
      have ho : haltList delimTM
          (((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (x, [])).map
            (Equiv.refl Bool).symm) =
          ⟨none, none, sstk [] (s.flatMap (fun b => [true, b]) ++ [false]) []⟩ := by
        unfold haltList; congr 1; funext k
        cases k
        · simp [delimTM, sstk]
        · simp [delimTM, sstk, henc]; rfl
        · simp [delimTM, sstk]
      change Run delimProg _ (initList delimTM (s.map (Equiv.refl Bool).symm))
        (haltList delimTM (((BitstringEncoding.toEncoding
          (α := List Bool × List (List Bool))).encode (x, [])).map (Equiv.refl Bool).symm))
      rw [hi, ho]
      exact h
  }⟩

/-! #### `(x, ws) ↦ x` via `undelimit` prefix extraction -/

private inductive FstLab | read | readBit | drain | emit
  deriving DecidableEq

private instance : Fintype FstLab where
  elems := ⟨↑[FstLab.read, .readBit, .drain, .emit], by decide⟩
  complete l := by cases l <;> decide

private def fstProg : FstLab → TM2.Stmt (fun _ : SStk => Bool) FstLab (Option Bool)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch (fun s => s == some true)
        (.goto fun _ => .readBit)
        (.goto fun _ => .drain)
  | .readBit =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .stash (fun s => s.getD false) (.goto fun _ => .read))
        (.goto fun _ => .emit)
  | .drain =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.goto fun _ => .drain)
        (.goto fun _ => .emit)
  | .emit =>
      .pop .stash (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun s => s.getD false) (.goto fun _ => .emit))
        .halt

private def fstTM : FinTM2 where
  K := SStk
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := FstLab
  main := .read
  σ := Option Bool
  initialState := none
  m := fstProg

private theorem fst_read_run (s rest t : List Bool) (v : Option Bool) :
    Run fstProg (2 * s.length + 1) ⟨some .read, v, sstk (delimit s ++ rest) [] t⟩
      ⟨some .drain, some false, sstk rest [] (s.reverse ++ t)⟩ := by
  induction s generalizing t v with
  | nil =>
      exact Run.single (by simp [fstProg, TM2.stepAux, sstk, update_sstk_inp, delimit])
  | cons b s ih =>
      have h := ih (b :: t) (some b)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        delimit] at h ⊢
      have h1 : TM2.step fstProg ⟨some .read, v, sstk (true :: b :: (delimit s ++ rest)) [] t⟩ =
          some ⟨some .readBit, some true, sstk (b :: (delimit s ++ rest)) [] t⟩ := by
        simp [TM2.step, fstProg, TM2.stepAux, sstk, update_sstk_inp]
      have h2 : TM2.step fstProg
          ⟨some .readBit, some true, sstk (b :: (delimit s ++ rest)) [] t⟩ =
          some ⟨some .read, some b, sstk (delimit s ++ rest) [] (b :: t)⟩ := by
        simp [TM2.step, fstProg, TM2.stepAux, sstk, update_sstk_inp, update_sstk_stash]
      exact (Run.head h1 (Run.head h2 h)).of_eq (by simp only [List.length_cons]; omega)

private theorem fst_drain_run (rest t : List Bool) (v : Option Bool) :
    Run fstProg (rest.length + 1) ⟨some .drain, v, sstk rest [] t⟩
      ⟨some .emit, none, sstk [] [] t⟩ := by
  induction rest generalizing v with
  | nil =>
      exact Run.single (by simp [fstProg, TM2.stepAux, sstk, update_sstk_inp])
  | cons b rest ih =>
      refine Run.head ?_ (ih (some b))
      simp [TM2.step, fstProg, TM2.stepAux, sstk, update_sstk_inp]

private theorem fst_emit_run (t o : List Bool) (v : Option Bool) :
    Run fstProg (t.length + 1) ⟨some .emit, v, sstk [] o t⟩
      ⟨none, none, sstk [] (t.reverse ++ o) []⟩ := by
  induction t generalizing o v with
  | nil =>
      exact Run.single (by simp [fstProg, TM2.stepAux, sstk, update_sstk_stash])
  | cons b t ih =>
      have h := ih (b :: o) (some b)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, fstProg, TM2.stepAux, sstk, update_sstk_stash, update_sstk_out]

private theorem isPolyTime_fstList :
    IsPolyTime (Prod.fst : List Bool × List (List Bool) → List Bool) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun q => by
      obtain ⟨x, ws⟩ := q
      set s := bitEncode x
      set rest := bitEncode ws
      have h1 := fst_read_run s rest [] none
      have h2 := fst_drain_run rest s.reverse (some false)
      have h3 := fst_emit_run s.reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3
      have h := (h1.trans h2).trans h3
      refine ⟨⟨2 * s.length + 1 + (rest.length + 1) + (s.length + 1), ?_⟩, ?_⟩
      · have hi : initList fstTM ((delimit s ++ rest).map (Equiv.refl Bool).symm) =
            ⟨some .read, none, sstk (delimit s ++ rest) [] []⟩ := by
          unfold initList; congr 1; funext k
          cases k
          · simp [fstTM, sstk]; rfl
          · simp [fstTM, sstk]
          · simp [fstTM, sstk]
        have ho : haltList fstTM (s.map (Equiv.refl Bool).symm) = ⟨none, none, sstk [] s []⟩ := by
          unfold haltList; congr 1; funext k
          cases k
          · simp [fstTM, sstk]
          · simp [fstTM, sstk]; rfl
          · simp [fstTM, sstk]
        change Run fstProg _ (initList fstTM ((delimit s ++ rest).map (Equiv.refl Bool).symm))
          (haltList fstTM (s.map (Equiv.refl Bool).symm))
        rw [hi, ho]
        exact h
      · change 2 * s.length + 1 + (rest.length + 1) + (s.length + 1) ≤
          (Polynomial.C 2 * Polynomial.X + Polynomial.C 3).eval (delimit s ++ rest).length
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, List.length_append, length_delimit]
        omega
  }⟩

private theorem poly_encodePair : IsPolyTime (bitEncode (α := List Bool × List Bool)) :=
  ⟨{ EncodeBits.computable with
      outputsFun := fun q => EncodeBits.computable.outputsFun (bitEncode q) }⟩

end SmallTMs

/-! ### Horner evaluation of a polynomial in unary -/

private def hornerCoeffs (p : Polynomial ℕ) : List ℕ :=
  ((List.range (p.natDegree + 1)).reverse).map p.coeff

private def hornerEval : List ℕ → ℕ → ℕ → ℕ
  | [], acc, _ => acc
  | c :: cs, acc, n => hornerEval cs (acc * n + c) n

private theorem hornerEval_range (p : Polynomial ℕ) (d acc n : ℕ) :
    hornerEval (((List.range d).reverse).map p.coeff) acc n =
      acc * n ^ d + ∑ i ∈ Finset.range d, p.coeff i * n ^ i := by
  induction d generalizing acc with
  | zero => simp [hornerEval]
  | succ d ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.map_cons, hornerEval, ih,
        Finset.sum_range_succ]
      ring

private theorem hornerEval_coeffs (p : Polynomial ℕ) (n : ℕ) :
    hornerEval (hornerCoeffs p) 0 n = p.eval n := by
  unfold hornerCoeffs
  rw [hornerEval_range, zero_mul, zero_add, Polynomial.eval_eq_sum_range]

private def hornerSteps : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | c :: cs, acc, n =>
      (acc * (2 * n + 3) + 1) + (acc * n + c + 1) + hornerSteps cs (acc * n + c) n

private theorem exists_poly_hornerSteps (cs : List ℕ) (V : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ n, hornerSteps cs (V.eval n) n ≤ Q.eval n := by
  induction cs generalizing V with
  | nil => exact ⟨0, fun _ => by simp [hornerSteps]⟩
  | cons c cs ih =>
      obtain ⟨Q', hQ'⟩ := ih (V * Polynomial.X + Polynomial.C c)
      refine ⟨V * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) + Polynomial.C 1 +
          (V * Polynomial.X + Polynomial.C c + Polynomial.C 1) + Q', fun n => ?_⟩
      have hrec := hQ' n
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hrec ⊢
      unfold hornerSteps
      omega

/-! ### Guarded step verifier TM2 machine -/

section StepTM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private inductive GStk
  | inp | out | uBuf | uStk | xStk | xBuf | wStk | bStk | bBuf | wsSaved | lenStk
  deriving DecidableEq

private instance : Fintype GStk where
  elems := ⟨↑[GStk.inp, .out, .uBuf, .uStk, .xStk, .xBuf, .wStk, .bStk, .bBuf,
    .wsSaved, .lenStk], by decide⟩
  complete k := by cases k <;> decide

private inductive GLab (d : ℕ)
  | readU | revU
  | ux0 | ux1 | ux2 | uxBit | ux4 | ux5
  | uw0 | uwBit | uw2
  | hMulPop (j : Fin d) | hMulCopy (j : Fin d) | hMulRest (j : Fin d) | hMove (j : Fin d)
  | scanHead (flag : Bool) | scanWord (flag : Bool)
  | cmpLen (flag : Bool) | restoreB (flag : Bool)
  | emitWs | emitW | emitX | drainB | readSubOut
  | clean (res : Bool) (idx : Fin 10)
  deriving DecidableEq

private def gLabList (d : ℕ) : List (GLab d) :=
  [.readU, .revU, .ux0, .ux1, .ux2, .uxBit, .ux4, .ux5, .uw0, .uwBit, .uw2] ++
  (List.finRange d).map .hMulPop ++
  (List.finRange d).map .hMulCopy ++
  (List.finRange d).map .hMulRest ++
  (List.finRange d).map .hMove ++
  [.scanHead false, .scanHead true, .scanWord false, .scanWord true,
   .cmpLen false, .cmpLen true, .restoreB false, .restoreB true,
   .emitWs, .emitW, .emitX, .drainB, .readSubOut] ++
  (List.finRange 10).map (.clean false) ++
  (List.finRange 10).map (.clean true)

private theorem mem_gLabList {d : ℕ} (l : GLab d) : l ∈ gLabList d := by
  cases l with
  | hMulPop j | hMulCopy j | hMulRest j | hMove j =>
      simp [gLabList]
  | scanHead f | scanWord f | cmpLen f | restoreB f =>
      cases f <;> simp [gLabList]
  | clean r i =>
      cases r <;> simp [gLabList]
  | _ => simp [gLabList]

private noncomputable instance (d : ℕ) : Fintype (GLab d) :=
  Fintype.ofList (gLabList d) mem_gLabList

private abbrev StepK (M : FinTM2) := M.K ⊕ GStk

@[reducible] private def StepΓ (M : FinTM2) : StepK M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool

private abbrev StepΛ (M : FinTM2) (d : ℕ) := M.Λ ⊕ GLab d

private abbrev Stepσ (M : FinTM2) := M.σ × Option Bool

private def liftG (M : FinTM2) (d : ℕ) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (StepΓ M) (StepΛ M d) (Stepσ M)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftG M d q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftG M d q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftG M d q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftG M d q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftG M d q₁) (liftG M d q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr .readSubOut)

private def pushN {K Λ σ : Type} {Γ : K → Type} :
    ℕ → (k : K) → Γ k → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, _, _, q => q
  | m + 1, k, c, q => .push k (fun _ => c) (pushN m k c q)

private def cleanStk : Fin 10 → GStk
  | 0 => .inp
  | 1 => .uBuf
  | 2 => .uStk
  | 3 => .xStk
  | 4 => .xBuf
  | 5 => .wStk
  | 6 => .bStk
  | 7 => .bBuf
  | 8 => .wsSaved
  | 9 => .lenStk

private def stepProg (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cs : List ℕ) (hcs : 0 < cs.length) :
    StepΛ M cs.length → TM2.Stmt (StepΓ M) (StepΛ M cs.length) (Stepσ M)
  | .inl l => liftG M cs.length (M.m l)
  | .inr .readU =>
      .pop (.inr .inp) (fun s o => (s.1, o)) <| .branch (fun s => s.2 == some true)
        (.pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s o => (s.1, o)) <|
          .push (.inr .uBuf) (fun s => s.2.getD false) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .pop (.inr .inp) (fun s _ => s) <|
          .goto fun _ => .inr .readU)
        (.goto fun _ => .inr .revU)
  | .inr .revU =>
      .pop (.inr .uBuf) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inr .uStk) (fun s => s.2.getD false) (.goto fun _ => .inr .revU))
        (.goto fun _ => .inr .ux0)
  | .inr .ux0 =>
      .pop (.inr .uStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2 == some true)
        (.goto fun _ => .inr .ux1)
        (.branch (fun s => s.2 == some false)
          (.goto fun _ => .inr .uw0)
          (.goto fun _ => .inr (.clean false 0)))
  | .inr .ux1 =>
      .pop (.inr .uStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2 == some true)
        (.goto fun _ => .inr .ux2)
        (.goto fun _ => .inr (.clean false 0))
  | .inr .ux2 =>
      .pop (.inr .uStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2 == some true)
        (.goto fun _ => .inr .uxBit)
        (.goto fun _ => .inr (.clean false 0))
  | .inr .uxBit =>
      .pop (.inr .uStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inr .xStk) (fun s => s.2.getD false) (.goto fun _ => .inr .ux4))
        (.goto fun _ => .inr (.clean false 0))
  | .inr .ux4 =>
      .pop (.inr .uStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2 == some true)
        (.goto fun _ => .inr .ux5)
        (.goto fun _ => .inr (.clean false 0))
  | .inr .ux5 =>
      .pop (.inr .uStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2 == some false)
        (.goto fun _ => .inr .ux0)
        (.goto fun _ => .inr (.clean false 0))
  | .inr .uw0 =>
      .pop (.inr .uStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2 == some true)
        (.goto fun _ => .inr .uwBit)
        (.branch (fun s => s.2.isNone)
          (.goto fun _ => .inr (.hMulPop ⟨0, hcs⟩))
          (.goto fun _ => .inr (.clean false 0)))
  | .inr .uwBit =>
      .pop (.inr .uStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inr .wStk) (fun s => s.2.getD false) (.goto fun _ => .inr .uw2))
        (.goto fun _ => .inr (.clean false 0))
  | .inr .uw2 =>
      .pop (.inr .uStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2 == some false)
        (.goto fun _ => .inr .uw0)
        (.goto fun _ => .inr (.clean false 0))
  | .inr (.hMulPop j) =>
      .pop (.inr .bStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.goto fun _ => .inr (.hMulCopy j))
        (pushN (cs[j.1]'j.2) (.inr .bBuf) true (.goto fun _ => .inr (.hMove j)))
  | .inr (.hMulCopy j) =>
      .pop (.inr .xStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inr .xBuf) (fun s => s.2.getD false) <|
          .push (.inr .bBuf) (fun _ => true) (.goto fun _ => .inr (.hMulCopy j)))
        (.goto fun _ => .inr (.hMulRest j))
  | .inr (.hMulRest j) =>
      .pop (.inr .xBuf) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inr .xStk) (fun s => s.2.getD false) (.goto fun _ => .inr (.hMulRest j)))
        (.goto fun _ => .inr (.hMulPop j))
  | .inr (.hMove j) =>
      .pop (.inr .bBuf) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inr .bStk) (fun _ => true) (.goto fun _ => .inr (.hMove j)))
        (.goto fun _ =>
          if h : j.1 + 1 < cs.length then .inr (.hMulPop ⟨j.1 + 1, h⟩)
          else .inr (.scanHead false))
  | .inr (.scanHead flag) =>
      .pop (.inr .inp) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isNone)
        (.goto fun _ => .inr .emitWs)
        (.branch (fun s => s.2 == some true)
          (.push (.inr .wsSaved) (fun _ => true) <|
            .push (.inr .lenStk) (fun _ => true) <|
            .pop (.inr .inp) (fun s o => (s.1, o)) <|
            .push (.inr .wsSaved) (fun s => s.2.getD false) <|
            .pop (.inr .inp) (fun s o => (s.1, o)) <|
            .push (.inr .wsSaved) (fun s => s.2.getD false) <|
            .pop (.inr .inp) (fun s o => (s.1, o)) <|
            .push (.inr .wsSaved) (fun s => s.2.getD false) <|
            .pop (.inr .inp) (fun s o => (s.1, o)) <|
            .push (.inr .wsSaved) (fun s => s.2.getD false) <|
            .pop (.inr .inp) (fun s o => (s.1, o)) <|
            .push (.inr .wsSaved) (fun s => s.2.getD false) <|
            .goto fun _ => .inr (.scanWord flag))
          (.push (.inr .wsSaved) (fun _ => false) <|
            .goto fun _ => .inr (.scanHead (!flag))))
  | .inr (.scanWord flag) =>
      .pop (.inr .inp) (fun s o => (s.1, o)) <| .branch (fun s => s.2 == some true)
        (.push (.inr .wsSaved) (fun _ => true) <|
          .push (.inr .lenStk) (fun _ => true) <|
          .pop (.inr .inp) (fun s o => (s.1, o)) <|
          .push (.inr .wsSaved) (fun s => s.2.getD false) <|
          .pop (.inr .inp) (fun s o => (s.1, o)) <|
          .push (.inr .wsSaved) (fun s => s.2.getD false) <|
          .pop (.inr .inp) (fun s o => (s.1, o)) <|
          .push (.inr .wsSaved) (fun s => s.2.getD false) <|
          .pop (.inr .inp) (fun s o => (s.1, o)) <|
          .push (.inr .wsSaved) (fun s => s.2.getD false) <|
          .pop (.inr .inp) (fun s o => (s.1, o)) <|
          .push (.inr .wsSaved) (fun s => s.2.getD false) <|
          .goto fun _ => .inr (.scanWord flag))
        (.push (.inr .wsSaved) (fun _ => false) <|
          .goto fun _ => .inr (.cmpLen flag))
  | .inr (.cmpLen flag) =>
      .pop (.inr .lenStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isNone)
        (.goto fun _ => .inr (.restoreB flag))
        (.pop (.inr .bStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
          (.push (.inr .bBuf) (fun _ => true) (.goto fun _ => .inr (.cmpLen flag)))
          (.goto fun _ => .inr (.clean (!flag) 0)))
  | .inr (.restoreB flag) =>
      .pop (.inr .bBuf) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inr .bStk) (fun _ => true) (.goto fun _ => .inr (.restoreB flag)))
        (.goto fun _ => .inr (.scanHead (!flag)))
  | .inr .emitWs =>
      .pop (.inr .wsSaved) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inl M.k₀) (fun s => eIn (s.2.getD false)) (.goto fun _ => .inr .emitWs))
        (.push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitW))
  | .inr .emitW =>
      .pop (.inr .wStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .goto fun _ => .inr .emitW)
        (.push (.inl M.k₀) (fun _ => eIn false) (.goto fun _ => .inr .emitX))
  | .inr .emitX =>
      .pop (.inr .xStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.push (.inl M.k₀) (fun _ => eIn false) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun s => eIn (s.2.getD false)) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .push (.inl M.k₀) (fun _ => eIn true) <|
          .goto fun _ => .inr .emitX)
        (.goto fun _ => .inr .drainB)
  | .inr .drainB =>
      .pop (.inr .bStk) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.goto fun _ => .inr .drainB)
        (.load (fun s => (s.1, none)) (.goto fun _ => .inl M.main))
  | .inr .readSubOut =>
      .pop (.inl M.k₁) (fun s o => (s.1, o.map eOut)) <|
        .push (.inr .out) (fun s => s.2.getD false) <|
        .load (fun s => (s.1, none)) .halt
  | .inr (.clean res idx) =>
      .pop (.inr (cleanStk idx)) (fun s o => (s.1, o)) <| .branch (fun s => s.2.isSome)
        (.goto fun _ => .inr (.clean res idx))
        (if h : idx.1 + 1 < 10 then
          .goto fun _ => .inr (.clean res ⟨idx.1 + 1, h⟩)
        else
          .push (.inr .out) (fun _ => res) (.load (fun s => (s.1, none)) .halt))

private noncomputable def stepTM (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cs : List ℕ) (hcs : 0 < cs.length) : FinTM2 where
  K := StepK M
  k₀ := .inr .inp
  k₁ := .inr .out
  Γ := StepΓ M
  Λ := StepΛ M cs.length
  main := .inr .readU
  σ := Stepσ M
  initialState := (M.initialState, none)
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := stepProg M eIn eOut cs hcs

private def gStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk : List Bool) :
    ∀ k : StepK M, List (StepΓ M k)
  | .inl k => S k
  | .inr .inp => inp
  | .inr .out => out
  | .inr .uBuf => uBuf
  | .inr .uStk => uStk
  | .inr .xStk => xStk
  | .inr .xBuf => xBuf
  | .inr .wStk => wStk
  | .inr .bStk => bStk
  | .inr .bBuf => bBuf
  | .inr .wsSaved => wsSaved
  | .inr .lenStk => lenStk

private theorem update_gStk_inl (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk : List Bool)
    (k : M.K) (l : List (M.Γ k)) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inl k) l =
      gStk M (update S k l) inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk := by
  funext k'
  rcases k' with k' | h
  · by_cases hk : k' = k
    · subst hk; simp [gStk]
    · rw [update_of_ne (by simpa using hk)]; exact (update_of_ne hk _ _).symm
  · rw [update_of_ne (by simp)]; cases h <;> rfl

private theorem update_gStk_inp (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .inp) l =
      gStk M S l out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_out (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .out) l =
      gStk M S inp l uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_uBuf (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .uBuf) l =
      gStk M S inp out l uStk xStk xBuf wStk bStk bBuf wsSaved lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_uStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .uStk) l =
      gStk M S inp out uBuf l xStk xBuf wStk bStk bBuf wsSaved lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_xStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .xStk) l =
      gStk M S inp out uBuf uStk l xBuf wStk bStk bBuf wsSaved lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_xBuf (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .xBuf) l =
      gStk M S inp out uBuf uStk xStk l wStk bStk bBuf wsSaved lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_wStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .wStk) l =
      gStk M S inp out uBuf uStk xStk xBuf l bStk bBuf wsSaved lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_bStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .bStk) l =
      gStk M S inp out uBuf uStk xStk xBuf wStk l bBuf wsSaved lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_bBuf (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .bBuf) l =
      gStk M S inp out uBuf uStk xStk xBuf wStk bStk l wsSaved lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_wsSaved (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .wsSaved) l =
      gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf l lenStk := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem update_gStk_lenStk (M : FinTM2) (S : ∀ k, List (M.Γ k))
    (inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk l : List Bool) :
    update (gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) (.inr .lenStk) l =
      gStk M S inp out uBuf uStk xStk xBuf wStk bStk bBuf wsSaved l := by
  funext k; rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem stepAux_pushN {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (m : ℕ) (k : K) (c : Γ k) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushN m k c q) v S = TM2.stepAux q v (update S k (List.replicate m c ++ S k)) := by
  induction m generalizing S with
  | zero => simp [pushN]
  | succ m ih =>
      simp only [pushN, TM2.stepAux, ih, Function.update_idem, Function.update_self]
      congr 2
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-! #### Subroutine embedding for `stepTM` -/

private def labG (M : FinTM2) (d : ℕ) : Option M.Λ → StepΛ M d
  | some l => .inl l
  | none => .inr .readSubOut

private theorem stepAux_liftG (M : FinTM2) (d : ℕ) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) (o : Option Bool) :
    TM2.stepAux (liftG M d q) (v, o) (gStk M S [] [] [] [] [] [] [] [] [] [] []) =
      ⟨some (labG M d (TM2.stepAux q v S).l), ((TM2.stepAux q v S).var, o),
        gStk M (TM2.stepAux q v S).stk [] [] [] [] [] [] [] [] [] [] []⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [liftG, TM2.stepAux]
      rw [show gStk M S [] [] [] [] [] [] [] [] [] [] [] (.inl k) = S k from rfl,
        update_gStk_inl, ih]
  | peek k f q ih =>
      simp only [liftG, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [liftG, TM2.stepAux]
      rw [show gStk M S [] [] [] [] [] [] [] [] [] [] [] (.inl k) = S k from rfl,
        update_gStk_inl, ih]
  | load a q ih =>
      simp only [liftG, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [liftG, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [liftG, TM2.stepAux, labG]
  | halt => simp [liftG, TM2.stepAux, labG]

private def embG (M : FinTM2) (d : ℕ) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (StepΓ M) (StepΛ M d) (Stepσ M) :=
  ⟨some (labG M d c.l), (c.var, none), gStk M c.stk [] [] [] [] [] [] [] [] [] [] []⟩

private theorem run_embG (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
    (cs : List ℕ) (hcs : 0 < cs.length) {s : ℕ} {c c' : TM2.Cfg M.Γ M.Λ M.σ}
    (h : Run M.m s c c') :
    Run (stepProg M eIn eOut cs hcs) s (embG M cs.length c) (embG M cs.length c') := by
  refine TM2Composition.iter_sim (embG M cs.length) ?_ s c c' h
  intro a b hstep
  rcases a with ⟨_ | l, v, S⟩
  · simp [TM2.step] at hstep
  · simp only [TM2.step, Option.some.injEq] at hstep
    subst hstep
    simp only [embG, labG, TM2.step, stepProg]
    rw [stepAux_liftG]
    rfl

/-! #### Exact run lemmas for every phase of `stepTM` -/

section StepRuns

variable (M : FinTM2) (eIn : Bool → M.Γ M.k₀) (eOut : M.Γ M.k₁ → Bool)
  (cs : List ℕ) (hcs : 0 < cs.length)

private abbrev GRun := Run (stepProg M eIn eOut cs hcs)

private theorem clean_one_run (res : Bool) (idx : Fin 10) (v : M.σ)
    (S : ∀ k, List (StepΓ M k)) (o : Option Bool) :
    GRun M eIn eOut cs hcs ((S (.inr (cleanStk idx))).length + 1)
      ⟨some (.inr (.clean res idx)), (v, o), S⟩
      (if h : idx.1 + 1 < 10 then
        ⟨some (.inr (.clean res ⟨idx.1 + 1, h⟩)), (v, none),
          update S (.inr (cleanStk idx)) []⟩
      else
        ⟨none, (v, none), update (update S (.inr (cleanStk idx)) []) (.inr .out)
          (res :: S (.inr .out))⟩) := by
  induction hl : S (.inr (cleanStk idx)) generalizing S o with
  | nil =>
      split_ifs with h
      · refine Run.single ?_
        have hu : update S (.inr (cleanStk idx)) [] = S := by
          funext k; by_cases hk : k = .inr (cleanStk idx)
          · subst hk; simp [hl]
          · simp [hk]
        simp [stepProg, TM2.stepAux, hl, h, hu]
      · refine Run.single ?_
        have hu : update S (.inr (cleanStk idx)) [] = S := by
          funext k; by_cases hk : k = .inr (cleanStk idx)
          · subst hk; simp [hl]
          · simp [hk]
        have hne : GStk.out ≠ cleanStk idx := by fin_cases idx <;> decide
        simp [stepProg, TM2.stepAux, hl, h, hu, hne]
  | cons b t ih =>
      have hrec := ih (update S (.inr (cleanStk idx)) t) (some b) (by simp)
      simp only [Function.update_idem] at hrec
      have hne : (Sum.inr GStk.out : StepK M) ≠ .inr (cleanStk idx) := by
        intro heq
        have : GStk.out = cleanStk idx := Sum.inr.inj heq
        fin_cases idx <;> cases this
      simp only [update_of_ne hne] at hrec
      refine Run.head ?_ hrec
      simp [TM2.step, stepProg, TM2.stepAux, hl]

private theorem clean_all_run (res : Bool) (v : M.σ) (o : Option Bool)
    (inp uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk : List Bool) :
    GRun M eIn eOut cs hcs
      (inp.length + uBuf.length + uStk.length + xStk.length + xBuf.length +
        wStk.length + bStk.length + bBuf.length + wsSaved.length + lenStk.length + 10)
      ⟨some (.inr (.clean res 0)), (v, o),
        gStk M (fun _ => []) inp [] uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk⟩
      ⟨none, (v, none),
        gStk M (fun _ => []) [] [res] [] [] [] [] [] [] [] [] []⟩ := by
  have h0 := clean_one_run M eIn eOut cs hcs res 0 v
    (gStk M (fun _ => []) inp [] uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) o
  have h1 := clean_one_run M eIn eOut cs hcs res 1 v
    (gStk M (fun _ => []) [] [] uBuf uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) none
  have h2 := clean_one_run M eIn eOut cs hcs res 2 v
    (gStk M (fun _ => []) [] [] [] uStk xStk xBuf wStk bStk bBuf wsSaved lenStk) none
  have h3 := clean_one_run M eIn eOut cs hcs res 3 v
    (gStk M (fun _ => []) [] [] [] [] xStk xBuf wStk bStk bBuf wsSaved lenStk) none
  have h4 := clean_one_run M eIn eOut cs hcs res 4 v
    (gStk M (fun _ => []) [] [] [] [] [] xBuf wStk bStk bBuf wsSaved lenStk) none
  have h5 := clean_one_run M eIn eOut cs hcs res 5 v
    (gStk M (fun _ => []) [] [] [] [] [] [] wStk bStk bBuf wsSaved lenStk) none
  have h6 := clean_one_run M eIn eOut cs hcs res 6 v
    (gStk M (fun _ => []) [] [] [] [] [] [] [] bStk bBuf wsSaved lenStk) none
  have h7 := clean_one_run M eIn eOut cs hcs res 7 v
    (gStk M (fun _ => []) [] [] [] [] [] [] [] [] bBuf wsSaved lenStk) none
  have h8 := clean_one_run M eIn eOut cs hcs res 8 v
    (gStk M (fun _ => []) [] [] [] [] [] [] [] [] [] wsSaved lenStk) none
  have h9 := clean_one_run M eIn eOut cs hcs res 9 v
    (gStk M (fun _ => []) [] [] [] [] [] [] [] [] [] [] lenStk) none
  simp only [cleanStk, gStk, update_gStk_inp, update_gStk_uBuf, update_gStk_uStk,
    update_gStk_xStk, update_gStk_xBuf, update_gStk_wStk, update_gStk_bStk, update_gStk_bBuf,
    update_gStk_wsSaved, update_gStk_lenStk, update_gStk_out,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h := ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans
    h7).trans h8).trans h9
  exact h.of_eq (by omega)

private theorem readU_run (u rest uBuf : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (u.length + 1)
      ⟨some (.inr .readU), (v, o),
        gStk M (fun _ => []) (Converter.encFst u ++ false :: rest) [] uBuf [] [] [] [] [] [] [] []⟩
      ⟨some (.inr .revU), (v, some false),
        gStk M (fun _ => []) rest [] (u.reverse ++ uBuf) [] [] [] [] [] [] [] []⟩ := by
  induction u generalizing uBuf o with
  | nil =>
      exact Run.single (by
        simp [stepProg, TM2.stepAux, gStk, update_gStk_inp, Converter.encFst])
  | cons b u ih =>
      have h := ih (b :: uBuf) (some b)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        Converter.encFst, List.flatMap_cons] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_inp, update_gStk_uBuf]

private theorem revU_run (uBuf rest uStk : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (uBuf.length + 1)
      ⟨some (.inr .revU), (v, o),
        gStk M (fun _ => []) rest [] uBuf uStk [] [] [] [] [] [] []⟩
      ⟨some (.inr .ux0), (v, none),
        gStk M (fun _ => []) rest [] [] (uBuf.reverse ++ uStk) [] [] [] [] [] [] []⟩ := by
  induction uBuf generalizing uStk o with
  | nil =>
      exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uBuf])
  | cons b uBuf ih =>
      have h := ih (b :: uStk) (some b)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uBuf, update_gStk_uStk]

private theorem parseW_valid_run (w rest xStk wStk : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (3 * w.length + 1)
      ⟨some (.inr .uw0), (v, o),
        gStk M (fun _ => []) rest [] [] (Converter.encSnd w) xStk [] wStk [] [] [] []⟩
      ⟨some (.inr (.hMulPop ⟨0, hcs⟩)), (v, none),
        gStk M (fun _ => []) rest [] [] [] xStk [] (w.reverse ++ wStk) [] [] [] []⟩ := by
  induction w generalizing wStk o with
  | nil =>
      exact Run.single (by
        simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk, Converter.encSnd])
  | cons b w ih =>
      have h := ih (b :: wStk) (some false)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        Converter.encSnd, List.flatMap_cons] at h ⊢
      have h1 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr .uw0), (v, o),
            gStk M (fun _ => []) rest [] [] (true :: b :: false :: Converter.encSnd w)
              xStk [] wStk [] [] [] []⟩ =
          some ⟨some (.inr .uwBit), (v, some true),
            gStk M (fun _ => []) rest [] [] (b :: false :: Converter.encSnd w)
              xStk [] wStk [] [] [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      have h2 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr .uwBit), (v, some true),
            gStk M (fun _ => []) rest [] [] (b :: false :: Converter.encSnd w)
              xStk [] wStk [] [] [] []⟩ =
          some ⟨some (.inr .uw2), (v, some b),
            gStk M (fun _ => []) rest [] [] (false :: Converter.encSnd w)
              xStk [] (b :: wStk) [] [] [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_wStk]
      have h3 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr .uw2), (v, some b),
            gStk M (fun _ => []) rest [] [] (false :: Converter.encSnd w)
              xStk [] (b :: wStk) [] [] [] []⟩ =
          some ⟨some (.inr .uw0), (v, some false),
            gStk M (fun _ => []) rest [] [] (Converter.encSnd w)
              xStk [] (b :: wStk) [] [] [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      exact (Run.head h1 (Run.head h2 (Run.head h3 h))).of_eq
        (by simp only [List.length_cons]; omega)

private theorem parseX_valid_run (x w rest xStk : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (6 * x.length + 1)
      ⟨some (.inr .ux0), (v, o),
        gStk M (fun _ => []) rest [] [] (Converter.encFst x ++ false :: Converter.encSnd w)
          xStk [] [] [] [] [] []⟩
      ⟨some (.inr .uw0), (v, some false),
        gStk M (fun _ => []) rest [] [] (Converter.encSnd w) (x.reverse ++ xStk)
          [] [] [] [] [] []⟩ := by
  induction x generalizing xStk o with
  | nil =>
      exact Run.single (by
        simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk, Converter.encFst])
  | cons b x ih =>
      have h := ih (b :: xStk) (some false)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        Converter.encFst, List.flatMap_cons] at h ⊢
      have s1 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr .ux0), (v, o),
            gStk M (fun _ => []) rest [] []
              (true :: true :: true :: b :: true :: false ::
                (Converter.encFst x ++ false :: Converter.encSnd w))
              xStk [] [] [] [] [] []⟩ =
          some ⟨some (.inr .ux1), (v, some true),
            gStk M (fun _ => []) rest [] []
              (true :: true :: b :: true :: false ::
                (Converter.encFst x ++ false :: Converter.encSnd w))
              xStk [] [] [] [] [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      have s2 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr .ux1), (v, some true),
            gStk M (fun _ => []) rest [] []
              (true :: true :: b :: true :: false ::
                (Converter.encFst x ++ false :: Converter.encSnd w))
              xStk [] [] [] [] [] []⟩ =
          some ⟨some (.inr .ux2), (v, some true),
            gStk M (fun _ => []) rest [] []
              (true :: b :: true :: false :: (Converter.encFst x ++ false :: Converter.encSnd w))
              xStk [] [] [] [] [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      have s3 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr .ux2), (v, some true),
            gStk M (fun _ => []) rest [] []
              (true :: b :: true :: false :: (Converter.encFst x ++ false :: Converter.encSnd w))
              xStk [] [] [] [] [] []⟩ =
          some ⟨some (.inr .uxBit), (v, some true),
            gStk M (fun _ => []) rest [] []
              (b :: true :: false :: (Converter.encFst x ++ false :: Converter.encSnd w))
              xStk [] [] [] [] [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      have s4 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr .uxBit), (v, some true),
            gStk M (fun _ => []) rest [] []
              (b :: true :: false :: (Converter.encFst x ++ false :: Converter.encSnd w))
              xStk [] [] [] [] [] []⟩ =
          some ⟨some (.inr .ux4), (v, some b),
            gStk M (fun _ => []) rest [] []
              (true :: false :: (Converter.encFst x ++ false :: Converter.encSnd w))
              (b :: xStk) [] [] [] [] [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_xStk]
      have s5 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr .ux4), (v, some b),
            gStk M (fun _ => []) rest [] []
              (true :: false :: (Converter.encFst x ++ false :: Converter.encSnd w))
              (b :: xStk) [] [] [] [] [] []⟩ =
          some ⟨some (.inr .ux5), (v, some true),
            gStk M (fun _ => []) rest [] []
              (false :: (Converter.encFst x ++ false :: Converter.encSnd w))
              (b :: xStk) [] [] [] [] [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      have s6 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr .ux5), (v, some true),
            gStk M (fun _ => []) rest [] []
              (false :: (Converter.encFst x ++ false :: Converter.encSnd w))
              (b :: xStk) [] [] [] [] [] []⟩ =
          some ⟨some (.inr .ux0), (v, some false),
            gStk M (fun _ => []) rest [] []
              (Converter.encFst x ++ false :: Converter.encSnd w)
              (b :: xStk) [] [] [] [] [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      exact (Run.head s1 (Run.head s2 (Run.head s3 (Run.head s4
        (Run.head s5 (Run.head s6 h)))))).of_eq (by simp only [List.length_cons]; omega)

private theorem parseW_invalid_run (u rest xStk wStk : List Bool) (v : M.σ) (o : Option Bool)
    (hbad : ∀ w, u ≠ Converter.encSnd w) :
    ∃ s ≤ u.length + 1, ∃ u' w' o', u'.length ≤ u.length ∧ w'.length ≤ wStk.length + u.length ∧
      GRun M eIn eOut cs hcs s
        ⟨some (.inr .uw0), (v, o),
          gStk M (fun _ => []) rest [] [] u xStk [] wStk [] [] [] []⟩
        ⟨some (.inr (.clean false 0)), (v, o'),
          gStk M (fun _ => []) rest [] [] u' xStk [] w' [] [] [] []⟩ := by
  match u with
  | [] => exact absurd rfl (hbad [])
  | false :: t =>
      refine ⟨1, by simp, t, wStk, some false, by simp, by simp, Run.single ?_⟩
      simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk]
  | true :: [] =>
      refine ⟨2, by simp, [], wStk, none, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .uwBit), (v, some true),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: b :: [] =>
      refine ⟨3, by simp, [], b :: wStk, none, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .uwBit), (v, some true),
        gStk M (fun _ => []) rest [] [] [b] xStk [] wStk [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .uw2), (v, some b),
          gStk M (fun _ => []) rest [] [] [] xStk [] (b :: wStk) [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_wStk]
        · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: b :: true :: t =>
      refine ⟨3, by simp, t, b :: wStk, some true, by simp; omega, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .uwBit), (v, some true),
        gStk M (fun _ => []) rest [] [] (b :: true :: t) xStk [] wStk [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .uw2), (v, some b),
          gStk M (fun _ => []) rest [] [] (true :: t) xStk [] (b :: wStk) [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_wStk]
        · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: b :: false :: t =>
      have hbad' : ∀ w', t ≠ Converter.encSnd w' := fun w' heq =>
        hbad (b :: w') (by simp [Converter.encSnd, heq])
      obtain ⟨s, hs, u', w', o', hu', hw', hrec⟩ :=
        parseW_invalid_run t rest xStk (b :: wStk) v (some false) hbad'
      refine ⟨s + 3, by simp; omega, u', w', o', by simp; omega, by simp at hw' ⊢; omega, ?_⟩
      refine Run.head (d := ⟨some (.inr .uwBit), (v, some true),
        gStk M (fun _ => []) rest [] [] (b :: false :: t) xStk [] wStk [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .uw2), (v, some b),
          gStk M (fun _ => []) rest [] [] (false :: t) xStk [] (b :: wStk) [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_wStk]
        · refine Run.head (d := ⟨some (.inr .uw0), (v, some false),
            gStk M (fun _ => []) rest [] [] t xStk [] (b :: wStk) [] [] [] []⟩) ?_ hrec
          simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]

private theorem parseX_invalid_run (u rest xStk : List Bool) (v : M.σ) (o : Option Bool)
    (hbad : ∀ x w, u ≠ Converter.encFst x ++ false :: Converter.encSnd w) :
    ∃ s ≤ u.length + 1, ∃ u' x' w' o',
      u'.length ≤ u.length ∧ x'.length ≤ xStk.length + u.length ∧ w'.length ≤ u.length ∧
      GRun M eIn eOut cs hcs s
        ⟨some (.inr .ux0), (v, o),
          gStk M (fun _ => []) rest [] [] u xStk [] [] [] [] [] []⟩
        ⟨some (.inr (.clean false 0)), (v, o'),
          gStk M (fun _ => []) rest [] [] u' x' [] w' [] [] [] []⟩ := by
  match u with
  | [] =>
      refine ⟨1, by simp, [], xStk, [], none, by simp, by simp, by simp, Run.single ?_⟩
      simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk]
  | false :: t =>
      have hbadW : ∀ w, t ≠ Converter.encSnd w := fun w heq =>
        hbad [] w (by simp [Converter.encFst, heq])
      obtain ⟨s, hs, u', w', o', hu', hw', hrec⟩ :=
        parseW_invalid_run M eIn eOut cs hcs t rest xStk [] v (some false) hbadW
      refine ⟨s + 1, by simp; omega, u', xStk, w', o', by simp; omega, by simp,
        by simp at hw' ⊢; omega, ?_⟩
      refine Run.head ?_ hrec
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
  | true :: [] =>
      refine ⟨2, by simp, [], xStk, [], none, by simp, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] [] xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: false :: t =>
      refine ⟨2, by simp, t, xStk, [], some false, by simp; omega, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] (false :: t) xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: true :: [] =>
      refine ⟨3, by simp, [], xStk, [], none, by simp, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] [true] xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .ux2), (v, some true),
          gStk M (fun _ => []) rest [] [] [] xStk [] [] [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
        · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: true :: false :: t =>
      refine ⟨3, by simp, t, xStk, [], some false, by simp; omega, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] (true :: false :: t) xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .ux2), (v, some true),
          gStk M (fun _ => []) rest [] [] (false :: t) xStk [] [] [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
        · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: true :: true :: [] =>
      refine ⟨4, by simp, [], xStk, [], none, by simp, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] [true, true] xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .ux2), (v, some true),
          gStk M (fun _ => []) rest [] [] [true] xStk [] [] [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
        · refine Run.head (d := ⟨some (.inr .uxBit), (v, some true),
            gStk M (fun _ => []) rest [] [] [] xStk [] [] [] [] [] []⟩) ?_ ?_
          · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
          · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: true :: true :: b :: [] =>
      refine ⟨5, by simp, [], b :: xStk, [], none, by simp, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] [true, true, b] xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .ux2), (v, some true),
          gStk M (fun _ => []) rest [] [] [true, b] xStk [] [] [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
        · refine Run.head (d := ⟨some (.inr .uxBit), (v, some true),
            gStk M (fun _ => []) rest [] [] [b] xStk [] [] [] [] [] []⟩) ?_ ?_
          · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
          · refine Run.head (d := ⟨some (.inr .ux4), (v, some b),
              gStk M (fun _ => []) rest [] [] [] (b :: xStk) [] [] [] [] [] []⟩) ?_ ?_
            · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_xStk]
            · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: true :: true :: b :: false :: t =>
      refine ⟨5, by simp, t, b :: xStk, [], some false, by simp; omega, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] (true :: true :: b :: false :: t)
          xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .ux2), (v, some true),
          gStk M (fun _ => []) rest [] [] (true :: b :: false :: t) xStk [] [] [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
        · refine Run.head (d := ⟨some (.inr .uxBit), (v, some true),
            gStk M (fun _ => []) rest [] [] (b :: false :: t) xStk [] [] [] [] [] []⟩) ?_ ?_
          · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
          · refine Run.head (d := ⟨some (.inr .ux4), (v, some b),
              gStk M (fun _ => []) rest [] [] (false :: t) (b :: xStk) [] [] [] [] [] []⟩) ?_ ?_
            · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_xStk]
            · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: true :: true :: b :: true :: [] =>
      refine ⟨6, by simp, [], b :: xStk, [], none, by simp, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] [true, true, b, true] xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .ux2), (v, some true),
          gStk M (fun _ => []) rest [] [] [true, b, true] xStk [] [] [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
        · refine Run.head (d := ⟨some (.inr .uxBit), (v, some true),
            gStk M (fun _ => []) rest [] [] [b, true] xStk [] [] [] [] [] []⟩) ?_ ?_
          · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
          · refine Run.head (d := ⟨some (.inr .ux4), (v, some b),
              gStk M (fun _ => []) rest [] [] [true] (b :: xStk) [] [] [] [] [] []⟩) ?_ ?_
            · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_xStk]
            · refine Run.head (d := ⟨some (.inr .ux5), (v, some true),
                gStk M (fun _ => []) rest [] [] [] (b :: xStk) [] [] [] [] [] []⟩) ?_ ?_
              · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
              · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: true :: true :: b :: true :: true :: t =>
      refine ⟨6, by simp, t, b :: xStk, [], some true, by simp; omega, by simp, by simp, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] (true :: true :: b :: true :: true :: t)
          xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .ux2), (v, some true),
          gStk M (fun _ => []) rest [] [] (true :: b :: true :: true :: t)
            xStk [] [] [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
        · refine Run.head (d := ⟨some (.inr .uxBit), (v, some true),
            gStk M (fun _ => []) rest [] [] (b :: true :: true :: t) xStk [] [] [] [] [] []⟩) ?_ ?_
          · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
          · refine Run.head (d := ⟨some (.inr .ux4), (v, some b),
              gStk M (fun _ => []) rest [] [] (true :: true :: t) (b :: xStk)
                [] [] [] [] [] []⟩) ?_ ?_
            · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_xStk]
            · refine Run.head (d := ⟨some (.inr .ux5), (v, some true),
                gStk M (fun _ => []) rest [] [] (true :: t) (b :: xStk) [] [] [] [] [] []⟩) ?_ ?_
              · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
              · exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_uStk])
  | true :: true :: true :: b :: true :: false :: t =>
      have hbad' : ∀ x' w', t ≠ Converter.encFst x' ++ false :: Converter.encSnd w' :=
        fun x' w' heq => hbad (b :: x') w' (by simp [Converter.encFst, heq])
      obtain ⟨s, hs, u', x', w', o', hu', hx', hw', hrec⟩ :=
        parseX_invalid_run t rest (b :: xStk) v (some false) hbad'
      refine ⟨s + 6, by simp; omega, u', x', w', o', by simp; omega,
        by simp at hx' ⊢; omega, by simp; omega, ?_⟩
      refine Run.head (d := ⟨some (.inr .ux1), (v, some true),
        gStk M (fun _ => []) rest [] [] (true :: true :: b :: true :: false :: t)
          xStk [] [] [] [] [] []⟩) ?_ ?_
      · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
      · refine Run.head (d := ⟨some (.inr .ux2), (v, some true),
          gStk M (fun _ => []) rest [] [] (true :: b :: true :: false :: t)
            xStk [] [] [] [] [] []⟩) ?_ ?_
        · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
        · refine Run.head (d := ⟨some (.inr .uxBit), (v, some true),
            gStk M (fun _ => []) rest [] [] (b :: true :: false :: t) xStk [] [] [] [] [] []⟩) ?_ ?_
          · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
          · refine Run.head (d := ⟨some (.inr .ux4), (v, some b),
              gStk M (fun _ => []) rest [] [] (true :: false :: t) (b :: xStk)
                [] [] [] [] [] []⟩) ?_ ?_
            · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk, update_gStk_xStk]
            · refine Run.head (d := ⟨some (.inr .ux5), (v, some true),
                gStk M (fun _ => []) rest [] [] (false :: t) (b :: xStk) [] [] [] [] [] []⟩) ?_ ?_
              · simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]
              · refine Run.head (d := ⟨some (.inr .ux0), (v, some false),
                  gStk M (fun _ => []) rest [] [] t (b :: xStk) [] [] [] [] [] []⟩) ?_ hrec
                simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_uStk]

/-! #### Horner phase runs -/

private theorem hMulCopy_run (j : Fin cs.length) (xStk xBuf rest wStk bStk bBuf : List Bool)
    (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (xStk.length + 1)
      ⟨some (.inr (.hMulCopy j)), (v, o),
        gStk M (fun _ => []) rest [] [] [] xStk xBuf wStk bStk bBuf [] []⟩
      ⟨some (.inr (.hMulRest j)), (v, none),
        gStk M (fun _ => []) rest [] [] [] [] (xStk.reverse ++ xBuf) wStk bStk
          (List.replicate xStk.length true ++ bBuf) [] []⟩ := by
  induction xStk generalizing xBuf bBuf o with
  | nil =>
      exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_xStk])
  | cons b xStk ih =>
      have h := ih (b :: xBuf) (true :: bBuf) (some b)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons, List.replicate_succ'] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_xStk, update_gStk_xBuf,
        update_gStk_bBuf]

private theorem hMulRest_run (j : Fin cs.length) (xBuf xStk rest wStk bStk bBuf : List Bool)
    (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (xBuf.length + 1)
      ⟨some (.inr (.hMulRest j)), (v, o),
        gStk M (fun _ => []) rest [] [] [] xStk xBuf wStk bStk bBuf [] []⟩
      ⟨some (.inr (.hMulPop j)), (v, none),
        gStk M (fun _ => []) rest [] [] [] (xBuf.reverse ++ xStk) [] wStk bStk bBuf [] []⟩ := by
  induction xBuf generalizing xStk o with
  | nil =>
      exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_xBuf])
  | cons b xBuf ih =>
      have h := ih (b :: xStk) (some b)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_xBuf, update_gStk_xStk]

private theorem hMulPop_run (j : Fin cs.length) (acc : ℕ) (xStk rest wStk bBuf : List Bool)
    (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (acc * (2 * xStk.length + 3) + 1)
      ⟨some (.inr (.hMulPop j)), (v, o),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk (List.replicate acc true) bBuf [] []⟩
      ⟨some (.inr (.hMove j)), (v, none),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk []
          (List.replicate (acc * xStk.length + cs[j.1]'j.2) true ++ bBuf) [] []⟩ := by
  induction acc generalizing bBuf o with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero]
      refine Run.single ?_
      simp [stepProg, TM2.stepAux, gStk, update_gStk_bStk, stepAux_pushN, update_gStk_bBuf]
  | succ acc ih =>
      have h1 : TM2.step (stepProg M eIn eOut cs hcs)
          ⟨some (.inr (.hMulPop j)), (v, o),
            gStk M (fun _ => []) rest [] [] [] xStk [] wStk
              (true :: List.replicate acc true) bBuf [] []⟩ =
          some ⟨some (.inr (.hMulCopy j)), (v, some true),
            gStk M (fun _ => []) rest [] [] [] xStk [] wStk
              (List.replicate acc true) bBuf [] []⟩ := by
        simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_bStk]
      have h2 := hMulCopy_run M eIn eOut cs hcs j xStk [] rest wStk
        (List.replicate acc true) bBuf v (some true)
      have h3 := hMulRest_run M eIn eOut cs hcs j xStk.reverse [] rest wStk
        (List.replicate acc true) (List.replicate xStk.length true ++ bBuf) v none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      have h4 := ih (List.replicate xStk.length true ++ bBuf) none
      have hcomb := Run.head h1 ((h2.trans h3).trans h4)
      have hrep : List.replicate (acc * xStk.length + cs[j.1]'j.2) true ++
            (List.replicate xStk.length true ++ bBuf) =
          List.replicate ((acc + 1) * xStk.length + cs[j.1]'j.2) true ++ bBuf := by
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2; ring
      rw [hrep] at hcomb
      exact hcomb.of_eq (by ring)

private theorem hMove_run (j : Fin cs.length) (m n : ℕ) (xStk rest wStk : List Bool)
    (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (m + 1)
      ⟨some (.inr (.hMove j)), (v, o),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk
          (List.replicate n true) (List.replicate m true) [] []⟩
      ⟨some (if h : j.1 + 1 < cs.length then .inr (.hMulPop ⟨j.1 + 1, h⟩)
            else .inr (.scanHead false)), (v, none),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk
          (List.replicate (m + n) true) [] [] []⟩ := by
  induction m generalizing n o with
  | zero =>
      refine Run.single ?_
      simp [stepProg, TM2.stepAux, gStk, update_gStk_bBuf]
  | succ m ih =>
      have h := ih (n + 1) (some true)
      have hadd : m + (n + 1) = m + 1 + n := by omega
      rw [hadd] at h
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_bBuf, update_gStk_bStk,
        List.replicate_succ]

private theorem horner_run_from (j : ℕ) (hj : j < cs.length) (acc : ℕ)
    (xStk rest wStk : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (hornerSteps (cs.drop j) acc xStk.length)
      ⟨some (.inr (.hMulPop ⟨j, hj⟩)), (v, o),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk (List.replicate acc true) [] [] []⟩
      ⟨some (.inr (.scanHead false)), (v, none),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk
          (List.replicate (hornerEval (cs.drop j) acc xStk.length) true) [] [] []⟩ := by
  induction hd : cs.length - j generalizing j acc o with
  | zero => omega
  | succ rem ih =>
      have hdrop : cs.drop j = cs[j] :: cs.drop (j + 1) := List.drop_eq_getElem_cons hj
      have h1 := hMulPop_run M eIn eOut cs hcs ⟨j, hj⟩ acc xStk rest wStk [] v o
      simp only [List.append_nil] at h1
      have h2 := hMove_run M eIn eOut cs hcs ⟨j, hj⟩ (acc * xStk.length + cs[j]) 0
        xStk rest wStk v none
      simp only [Nat.add_zero] at h2
      by_cases hnext : j + 1 < cs.length
      · simp only [hnext, ↓reduceDIte] at h2
        have h3 := ih (j + 1) hnext (acc * xStk.length + cs[j]) none (by omega)
        have hcomb := (h1.trans h2).trans h3
        rw [hdrop]
        simpa [hornerSteps, hornerEval] using hcomb
      · simp only [hnext, ↓reduceDIte] at h2
        have hdrop_nil : cs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hcomb := h1.trans h2
        rw [hdrop, hdrop_nil]
        simpa [hornerSteps, hornerEval] using hcomb

/-! #### Scanning and comparing `ws` blocks -/

private theorem scanWord_run (flag : Bool) (w rest xStk wStk bStk wsSaved lenStk : List Bool)
    (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (w.length + 1)
      ⟨some (.inr (.scanWord flag)), (v, o),
        gStk M (fun _ => []) (Converter.encFst w ++ false :: rest) [] [] [] xStk [] wStk bStk []
          wsSaved lenStk⟩
      ⟨some (.inr (.cmpLen flag)), (v, some false),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk bStk []
          (false :: (Converter.encFst w).reverse ++ wsSaved)
          (List.replicate w.length true ++ lenStk)⟩ := by
  induction w generalizing wsSaved lenStk o with
  | nil =>
      exact Run.single (by
        simp [stepProg, TM2.stepAux, gStk, update_gStk_inp, update_gStk_wsSaved,
          Converter.encFst])
  | cons b w ih =>
      have h := ih (false :: true :: b :: true :: true :: true :: wsSaved) (true :: lenStk)
        (some false)
      simp only [Converter.encFst, List.flatMap_cons, List.reverse_cons,
        List.nil_append, List.append_assoc, List.cons_append,
        List.length_cons, List.replicate_succ'] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_inp, update_gStk_wsSaved,
        update_gStk_lenStk]

private theorem restoreB_run (flag : Bool) (m n : ℕ)
    (rest xStk wStk wsSaved : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (m + 1)
      ⟨some (.inr (.restoreB flag)), (v, o),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk
          (List.replicate n true) (List.replicate m true) wsSaved []⟩
      ⟨some (.inr (.scanHead (!flag))), (v, none),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk
          (List.replicate (m + n) true) [] wsSaved []⟩ := by
  induction m generalizing n o with
  | zero =>
      exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_bBuf])
  | succ m ih =>
      have h := ih (n + 1) (some true)
      have hadd : m + (n + 1) = m + 1 + n := by omega
      rw [hadd] at h
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_bBuf, update_gStk_bStk,
        List.replicate_succ]

private theorem cmpLen_le_run (flag : Bool) (len B acc : ℕ) (hle : len ≤ B)
    (rest xStk wStk wsSaved : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (len + 1)
      ⟨some (.inr (.cmpLen flag)), (v, o),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk
          (List.replicate B true) (List.replicate acc true) wsSaved (List.replicate len true)⟩
      ⟨some (.inr (.restoreB flag)), (v, none),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk
          (List.replicate (B - len) true) (List.replicate (len + acc) true) wsSaved []⟩ := by
  induction len generalizing B acc o with
  | zero =>
      exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_lenStk])
  | succ len ih =>
      cases B with
      | zero => omega
      | succ B =>
          have h := ih B (acc + 1) (by omega) (some true)
          have h1 : len + (acc + 1) = len + 1 + acc := by omega
          have h2 : B - len = B + 1 - (len + 1) := by omega
          rw [h1, h2] at h
          refine Run.head ?_ h
          simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_lenStk, update_gStk_bStk,
            update_gStk_bBuf, List.replicate_succ]

private theorem cmpLen_gt_run (flag : Bool) (len B acc : ℕ) (hgt : B < len)
    (rest xStk wStk wsSaved : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (B + 1)
      ⟨some (.inr (.cmpLen flag)), (v, o),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk
          (List.replicate B true) (List.replicate acc true) wsSaved (List.replicate len true)⟩
      ⟨some (.inr (.clean (!flag) 0)), (v, none),
        gStk M (fun _ => []) rest [] [] [] xStk [] wStk
          [] (List.replicate (B + acc) true) wsSaved (List.replicate (len - B - 1) true)⟩ := by
  induction B generalizing len acc o with
  | zero =>
      cases len with
      | zero => omega
      | succ len =>
          exact Run.single (by
            simp [stepProg, TM2.stepAux, gStk, update_gStk_lenStk, update_gStk_bStk,
              List.replicate_succ])
  | succ B ih =>
      cases len with
      | zero => omega
      | succ len =>
          have h := ih len (acc + 1) (by omega) (some true)
          have h1 : B + (acc + 1) = B + 1 + acc := by omega
          have h2 : len - B - 1 = len + 1 - (B + 1) - 1 := by omega
          rw [h1, h2] at h
          refine Run.head ?_ h
          simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_lenStk, update_gStk_bStk,
            update_gStk_bBuf, List.replicate_succ]

private theorem scanWs_all_le_run (ws : List (List Bool)) (B : ℕ) (flag : Bool)
    (xStk wStk wsSaved : List Bool) (v : M.σ) (o : Option Bool)
    (hall : ∀ w ∈ ws, w.length ≤ B) :
    ∃ s ≤ 4 * (bitEncode ws).length + 1,
      GRun M eIn eOut cs hcs s
        ⟨some (.inr (.scanHead flag)), (v, o),
          gStk M (fun _ => []) (bitEncode ws) [] [] [] xStk [] wStk
            (List.replicate B true) [] wsSaved []⟩
        ⟨some (.inr .emitWs), (v, none),
          gStk M (fun _ => []) [] [] [] [] xStk [] wStk
            (List.replicate B true) [] ((bitEncode ws).reverse ++ wsSaved) []⟩ := by
  induction ws generalizing flag wsSaved o with
  | nil =>
      refine ⟨1, by simp, Run.single ?_⟩
      change TM2.stepAux (stepProg M eIn eOut cs hcs (.inr (.scanHead flag))) (v, o)
        (gStk M (fun _ => []) [] [] [] [] xStk [] wStk (List.replicate B true) [] wsSaved []) =
        ⟨some (.inr .emitWs), (v, none),
          gStk M (fun _ => []) [] [] [] [] xStk [] wStk (List.replicate B true) [] wsSaved []⟩
      simp [stepProg, TM2.stepAux, gStk, update_gStk_inp]
  | cons w ws ih =>
      have hw : w.length ≤ B := hall w (by simp)
      have hws : ∀ w' ∈ ws, w'.length ≤ B := fun w' h' => hall w' (by simp [h'])
      rw [bitEncode_list_listBool_cons]
      cases w with
      | nil =>
          obtain ⟨s, hs, hrec⟩ := ih (!flag) (false :: wsSaved) (some false) hws
          refine ⟨s + 1, ?_, ?_⟩
          · simp only [Converter.encFst, List.flatMap_nil, List.nil_append, List.length_cons]
            omega
          · have hstep : TM2.step (stepProg M eIn eOut cs hcs)
                ⟨some (.inr (.scanHead flag)), (v, o),
                  gStk M (fun _ => []) (false :: bitEncode ws) [] [] [] xStk [] wStk
                    (List.replicate B true) [] wsSaved []⟩ =
                some ⟨some (.inr (.scanHead (!flag))), (v, some false),
                  gStk M (fun _ => []) (bitEncode ws) [] [] [] xStk [] wStk
                    (List.replicate B true) [] (false :: wsSaved) []⟩ := by
              simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_inp, update_gStk_wsSaved]
            simpa [Converter.encFst, List.reverse_cons, List.append_assoc] using
              Run.head hstep hrec
      | cons b w =>
          have h1 : TM2.step (stepProg M eIn eOut cs hcs)
              ⟨some (.inr (.scanHead flag)), (v, o),
                gStk M (fun _ => [])
                  (true :: true :: true :: b :: true :: false ::
                    (Converter.encFst w ++ false :: bitEncode ws))
                  [] [] [] xStk [] wStk (List.replicate B true) [] wsSaved []⟩ =
              some ⟨some (.inr (.scanWord flag)), (v, some false),
                gStk M (fun _ => []) (Converter.encFst w ++ false :: bitEncode ws)
                  [] [] [] xStk [] wStk (List.replicate B true) []
                  (false :: true :: b :: true :: true :: true :: wsSaved) [true]⟩ := by
            simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_inp, update_gStk_wsSaved,
              update_gStk_lenStk]
          have h2 := scanWord_run M eIn eOut cs hcs flag w (bitEncode ws) xStk wStk
            (List.replicate B true) (false :: true :: b :: true :: true :: true :: wsSaved) [true]
            v (some false)
          have hrep1 : List.replicate w.length true ++ [true] =
              List.replicate (w.length + 1) true := by
            rw [List.replicate_succ']
          rw [hrep1] at h2
          have h3 := cmpLen_le_run M eIn eOut cs hcs flag (w.length + 1) B 0 hw
            (bitEncode ws) xStk wStk
            (false :: (Converter.encFst w).reverse ++
              (false :: true :: b :: true :: true :: true :: wsSaved)) v (some false)
          simp only [Nat.add_zero] at h3
          have h4 := restoreB_run M eIn eOut cs hcs flag (w.length + 1) (B - (w.length + 1))
            (bitEncode ws) xStk wStk
            (false :: (Converter.encFst w).reverse ++
              (false :: true :: b :: true :: true :: true :: wsSaved)) v none
          have hB : w.length + 1 + (B - (w.length + 1)) = B := by
            simp only [List.length_cons] at hw; omega
          rw [hB] at h4
          obtain ⟨s, hs, h5⟩ := ih (!flag)
            (false :: (Converter.encFst w).reverse ++
              (false :: true :: b :: true :: true :: true :: wsSaved)) none hws
          have hcomb := Run.head h1 (((h2.trans h3).trans h4).trans h5)
          have hlen_ef : (Converter.encFst (b :: w)).length = 6 * (w.length + 1) := by
            simp only [Converter.encFst, List.length_flatMap, List.map_const',
              List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
            omega
          refine ⟨w.length + 1 + (w.length + 1 + 1) + (w.length + 1 + 1) + s + 1, ?_, ?_⟩
          · simp only [List.length_append, List.length_cons, hlen_ef]
            omega
          · simpa [Converter.encFst, List.flatMap_cons, List.reverse_append, List.reverse_cons,
              List.append_assoc] using hcomb

private theorem scanWs_guard_trigger_run (ws : List (List Bool)) (B : ℕ) (flag : Bool)
    (xStk wStk wsSaved : List Bool) (v : M.σ) (o : Option Bool)
    (f : List (List Bool) → Bool)
    (hfail : ∃ w ∈ ws, B < w.length) :
    ∃ s ≤ 4 * (bitEncode ws).length + B + 4,
      ∃ inp' bBuf' wsSaved' len' o',
        inp'.length ≤ (bitEncode ws).length ∧
        bBuf'.length ≤ B ∧
        wsSaved'.length ≤ wsSaved.length + (bitEncode ws).length ∧
        len'.length ≤ (bitEncode ws).length ∧
        GRun M eIn eOut cs hcs s
          ⟨some (.inr (.scanHead flag)), (v, o),
            gStk M (fun _ => []) (bitEncode ws) [] [] [] xStk [] wStk
              (List.replicate B true) [] wsSaved []⟩
          ⟨some (.inr (.clean (guarded flag B f ws) 0)), (v, o'),
            gStk M (fun _ => []) inp' [] [] [] xStk [] wStk [] bBuf' wsSaved' len'⟩ := by
  induction ws generalizing flag wsSaved o f with
  | nil => rcases hfail with ⟨_, hmem, _⟩; cases hmem
  | cons w ws ih =>
      rw [bitEncode_list_listBool_cons]
      by_cases hw : w.length ≤ B
      · have hfail' : ∃ w' ∈ ws, B < w'.length := by
          rcases hfail with ⟨w', hmem, hgt⟩
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · omega
          · exact ⟨w', hmem', hgt⟩
        have hguard : guarded flag B f (w :: ws) =
            guarded (!flag) B (fun ws' => f (w :: ws')) ws := by
          simp [guarded, hw]
        rw [hguard]
        cases w with
        | nil =>
            obtain ⟨s, hs, inp', bBuf', wsSaved', len', o', hi, hb, hws', hl, hrec⟩ :=
              ih (!flag) (false :: wsSaved) (some false) (fun ws' => f ([] :: ws')) hfail'
            refine ⟨s + 1, ?_, inp', bBuf', wsSaved', len', o', ?_, hb, ?_, ?_, ?_⟩
            · simp only [Converter.encFst, List.flatMap_nil, List.nil_append, List.length_cons]
              omega
            · simp only [Converter.encFst, List.flatMap_nil, List.nil_append, List.length_cons]
              omega
            · simp only [Converter.encFst, List.flatMap_nil, List.nil_append,
                List.length_cons] at hws' ⊢
              omega
            · simp only [Converter.encFst, List.flatMap_nil, List.nil_append, List.length_cons]
              omega
            · have hstep : TM2.step (stepProg M eIn eOut cs hcs)
                  ⟨some (.inr (.scanHead flag)), (v, o),
                    gStk M (fun _ => []) (false :: bitEncode ws) [] [] [] xStk [] wStk
                      (List.replicate B true) [] wsSaved []⟩ =
                  some ⟨some (.inr (.scanHead (!flag))), (v, some false),
                    gStk M (fun _ => []) (bitEncode ws) [] [] [] xStk [] wStk
                      (List.replicate B true) [] (false :: wsSaved) []⟩ := by
                simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_inp, update_gStk_wsSaved]
              simpa [Converter.encFst] using Run.head hstep hrec
        | cons b w =>
            have h1 : TM2.step (stepProg M eIn eOut cs hcs)
                ⟨some (.inr (.scanHead flag)), (v, o),
                  gStk M (fun _ => [])
                    (true :: true :: true :: b :: true :: false ::
                      (Converter.encFst w ++ false :: bitEncode ws))
                    [] [] [] xStk [] wStk (List.replicate B true) [] wsSaved []⟩ =
                some ⟨some (.inr (.scanWord flag)), (v, some false),
                  gStk M (fun _ => []) (Converter.encFst w ++ false :: bitEncode ws)
                    [] [] [] xStk [] wStk (List.replicate B true) []
                    (false :: true :: b :: true :: true :: true :: wsSaved) [true]⟩ := by
              simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_inp, update_gStk_wsSaved,
                update_gStk_lenStk]
            have h2 := scanWord_run M eIn eOut cs hcs flag w (bitEncode ws) xStk wStk
              (List.replicate B true) (false :: true :: b :: true :: true :: true :: wsSaved) [true]
              v (some false)
            have hrep1 : List.replicate w.length true ++ [true] =
                List.replicate (w.length + 1) true := by rw [List.replicate_succ']
            rw [hrep1] at h2
            have h3 := cmpLen_le_run M eIn eOut cs hcs flag (w.length + 1) B 0 hw
              (bitEncode ws) xStk wStk
              (false :: (Converter.encFst w).reverse ++
                (false :: true :: b :: true :: true :: true :: wsSaved)) v (some false)
            simp only [Nat.add_zero] at h3
            have h4 := restoreB_run M eIn eOut cs hcs flag (w.length + 1) (B - (w.length + 1))
              (bitEncode ws) xStk wStk
              (false :: (Converter.encFst w).reverse ++
                (false :: true :: b :: true :: true :: true :: wsSaved)) v none
            have hB : w.length + 1 + (B - (w.length + 1)) = B := by
              simp only [List.length_cons] at hw; omega
            rw [hB] at h4
            let wsNext := false :: (Converter.encFst w).reverse ++
              (false :: true :: b :: true :: true :: true :: wsSaved)
            obtain ⟨s, hs, inp', bBuf', wsSaved', len', o', hi, hb, hws', hl, h5⟩ :=
              ih (!flag) wsNext none (fun ws' => f ((b :: w) :: ws')) hfail'
            have hcomb := Run.head h1 (((h2.trans h3).trans h4).trans h5)
            have hlen_ef : (Converter.encFst (b :: w)).length = 6 * (w.length + 1) := by
              simp only [Converter.encFst, List.length_flatMap, List.map_const',
                List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
              omega
            have hlen_w : (Converter.encFst w).length = 6 * w.length := by
              simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
                List.map_const', List.sum_replicate, smul_eq_mul]
              omega
            refine ⟨w.length + 1 + (w.length + 1 + 1) + (w.length + 1 + 1) + s + 1,
              ?_, inp', bBuf', wsSaved', len', o', ?_, hb, ?_, ?_, ?_⟩
            · simp only [List.length_append, List.length_cons, hlen_ef]; omega
            · simp only [List.length_append, List.length_cons, hlen_ef]; omega
            · simp only [wsNext, List.length_cons, List.length_append, List.length_reverse,
                hlen_w, hlen_ef] at hws' ⊢
              omega
            · simp only [List.length_append, List.length_cons, hlen_ef]; omega
            · simpa [Converter.encFst, List.flatMap_cons, List.append_assoc] using hcomb
      · have hgt : B < w.length := by omega
        have hguard : guarded flag B f (w :: ws) = !flag := by simp [guarded, hw]
        rw [hguard]
        cases w with
        | nil => simp at hgt
        | cons b w =>
            have h1 : TM2.step (stepProg M eIn eOut cs hcs)
                ⟨some (.inr (.scanHead flag)), (v, o),
                  gStk M (fun _ => [])
                    (true :: true :: true :: b :: true :: false ::
                      (Converter.encFst w ++ false :: bitEncode ws))
                    [] [] [] xStk [] wStk (List.replicate B true) [] wsSaved []⟩ =
                some ⟨some (.inr (.scanWord flag)), (v, some false),
                  gStk M (fun _ => []) (Converter.encFst w ++ false :: bitEncode ws)
                    [] [] [] xStk [] wStk (List.replicate B true) []
                    (false :: true :: b :: true :: true :: true :: wsSaved) [true]⟩ := by
              simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_inp, update_gStk_wsSaved,
                update_gStk_lenStk]
            have h2 := scanWord_run M eIn eOut cs hcs flag w (bitEncode ws) xStk wStk
              (List.replicate B true) (false :: true :: b :: true :: true :: true :: wsSaved) [true]
              v (some false)
            have hrep1 : List.replicate w.length true ++ [true] =
                List.replicate (w.length + 1) true := by rw [List.replicate_succ']
            rw [hrep1] at h2
            have h3 := cmpLen_gt_run M eIn eOut cs hcs flag (w.length + 1) B 0 hgt
              (bitEncode ws) xStk wStk
              (false :: (Converter.encFst w).reverse ++
                (false :: true :: b :: true :: true :: true :: wsSaved)) v (some false)
            simp only [Nat.add_zero] at h3
            have hcomb := Run.head h1 (h2.trans h3)
            have hlen_ef : (Converter.encFst (b :: w)).length = 6 * (w.length + 1) := by
              simp only [Converter.encFst, List.length_flatMap, List.map_const',
                List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
              omega
            have hlen_w : (Converter.encFst w).length = 6 * w.length := by
              simp only [Converter.encFst, List.length_flatMap, List.length_cons, List.length_nil,
                List.map_const', List.sum_replicate, smul_eq_mul]
              omega
            refine ⟨w.length + 1 + (B + 1) + 1, ?_, bitEncode ws, List.replicate B true,
              false :: (Converter.encFst w).reverse ++
                (false :: true :: b :: true :: true :: true :: wsSaved),
              List.replicate (w.length + 1 - B - 1) true, none, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.length_append, List.length_cons, hlen_ef]; omega
            · simp only [List.length_append, List.length_cons, hlen_ef]; omega
            · simp
            · simp only [List.length_cons, List.length_append, List.length_reverse,
                hlen_w, hlen_ef]
              omega
            · simp only [List.length_replicate, List.length_append, List.length_cons, hlen_ef]
              omega
            · simpa [Converter.encFst, List.flatMap_cons, List.append_assoc] using hcomb

/-! #### Emit and subroutine assembly runs -/

private theorem emitWs_run (wsSaved : List Bool) (acc : List (M.Γ M.k₀))
    (xStk wStk bStk : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (wsSaved.length + 1)
      ⟨some (.inr .emitWs), (v, o),
        gStk M (update (fun _ => []) M.k₀ acc) [] [] [] [] xStk [] wStk bStk [] wsSaved []⟩
      ⟨some (.inr .emitW), (v, none),
        gStk M (update (fun _ => []) M.k₀ (eIn false :: wsSaved.reverse.map eIn ++ acc))
          [] [] [] [] xStk [] wStk bStk [] [] []⟩ := by
  induction wsSaved generalizing acc o with
  | nil =>
      exact Run.single (by
        simp [stepProg, TM2.stepAux, gStk, update_gStk_wsSaved, update_gStk_inl])
  | cons b wsSaved ih =>
      have h := ih (eIn b :: acc) (some b)
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_wsSaved, update_gStk_inl]

private theorem emitW_run (wStk : List Bool) (acc : List (M.Γ M.k₀))
    (xStk bStk : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (wStk.length + 1)
      ⟨some (.inr .emitW), (v, o),
        gStk M (update (fun _ => []) M.k₀ acc) [] [] [] [] xStk [] wStk bStk [] [] []⟩
      ⟨some (.inr .emitX), (v, none),
        gStk M (update (fun _ => []) M.k₀
            (eIn false :: (Converter.encFst wStk.reverse).map eIn ++ acc))
          [] [] [] [] xStk [] [] bStk [] [] []⟩ := by
  induction wStk generalizing acc o with
  | nil =>
      exact Run.single (by
        simp [stepProg, TM2.stepAux, gStk, update_gStk_wStk, update_gStk_inl, Converter.encFst])
  | cons b wStk ih =>
      have h := ih (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc)
        (some b)
      simp only [List.reverse_cons, Converter.encFst, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_wStk, update_gStk_inl]

private theorem emitX_run (xStk : List Bool) (acc : List (M.Γ M.k₀))
    (bStk : List Bool) (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (xStk.length + 1)
      ⟨some (.inr .emitX), (v, o),
        gStk M (update (fun _ => []) M.k₀ acc) [] [] [] [] xStk [] [] bStk [] [] []⟩
      ⟨some (.inr .drainB), (v, none),
        gStk M (update (fun _ => []) M.k₀ ((Converter.encFst xStk.reverse).map eIn ++ acc))
          [] [] [] [] [] [] [] bStk [] [] []⟩ := by
  induction xStk generalizing acc o with
  | nil =>
      exact Run.single (by
        simp [stepProg, TM2.stepAux, gStk, update_gStk_xStk, Converter.encFst])
  | cons b xStk ih =>
      have h := ih (eIn true :: eIn true :: eIn true :: eIn b :: eIn true :: eIn false :: acc)
        (some b)
      simp only [List.reverse_cons, Converter.encFst, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_xStk, update_gStk_inl]

private theorem drainB_run (bStk : List Bool) (S : ∀ k, List (M.Γ k))
    (v : M.σ) (o : Option Bool) :
    GRun M eIn eOut cs hcs (bStk.length + 1)
      ⟨some (.inr .drainB), (v, o),
        gStk M S [] [] [] [] [] [] [] bStk [] [] []⟩
      ⟨some (.inl M.main), (v, none),
        gStk M S [] [] [] [] [] [] [] [] [] [] []⟩ := by
  induction bStk generalizing o with
  | nil =>
      exact Run.single (by simp [stepProg, TM2.stepAux, gStk, update_gStk_bStk])
  | cons b bStk ih =>
      refine Run.head ?_ (ih (some b))
      simp [TM2.step, stepProg, TM2.stepAux, gStk, update_gStk_bStk]

end StepRuns

/-! #### Full run and `IsPolyTime (stepVerifier p R)` -/

private def stepVerifier (p : Polynomial ℕ) (R : List Bool × List (List Bool) → Bool)
    (q : List Bool × List (List Bool)) : Bool :=
  match bitDecode (α := List Bool × List Bool) q.1 with
  | none => false
  | some (x, w) => guarded false (p.eval x.length) (fun ws => R (x, w :: ws)) q.2

private theorem guarded_all_le (flag : Bool) (B : ℕ) (f : List (List Bool) → Bool)
    (ws : List (List Bool)) (hall : ∀ w ∈ ws, w.length ≤ B) :
    guarded flag B f ws = f ws := by
  induction ws generalizing flag f with
  | nil => rfl
  | cons w ws ih =>
      have hw : w.length ≤ B := hall w (by simp)
      have hws : ∀ w' ∈ ws, w'.length ≤ B := fun w' h' => hall w' (by simp [h'])
      simp only [guarded, hw, ↓reduceIte]
      exact ih (!flag) (fun ws' => f (w :: ws')) hws

private theorem stepTM_full_run (p : Polynomial ℕ) {R : List Bool × List (List Bool) → Bool}
    (hR : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode R)
    (Q : Polynomial ℕ) (hQ : ∀ n, hornerSteps (hornerCoeffs p) 0 n ≤ Q.eval n)
    (u : List Bool) (ws : List (List Bool)) :
    let cs := hornerCoeffs p
    have hcs : 0 < cs.length := by simp [cs, hornerCoeffs]
    let N := ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
      (u, ws)).length
    ∃ s ≤ (Polynomial.C 12 * Polynomial.X + Polynomial.C 25 +
        Polynomial.C 3 * p + Q + hR.time).eval N,
      GRun hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs s
        (initList (stepTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs)
          ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (u, ws)))
        (haltList (stepTM hR.tm hR.inputAlphabet.symm hR.outputAlphabet cs hcs)
          [stepVerifier p R (u, ws)]) := by
  intro cs hcs N
  set M := hR.tm
  set eIn := hR.inputAlphabet.symm
  set eOut := hR.outputAlphabet
  have henc_u_ws :
      (BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (u, ws) =
        Converter.encFst u ++ false :: bitEncode ws :=
    bitEncode_pair_listBool_list u ws
  have hN_eq : N = 6 * u.length + 1 + (bitEncode ws).length := by
    simp only [N, henc_u_ws, Converter.encFst, List.length_append, List.length_cons,
      List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, List.length_nil]
    omega
  have hinit : initList (stepTM M eIn eOut cs hcs)
        (Converter.encFst u ++ false :: bitEncode ws) =
      ⟨some (.inr .readU), (M.initialState, none),
        gStk M (fun _ => []) (Converter.encFst u ++ false :: bitEncode ws)
          [] [] [] [] [] [] [] [] [] []⟩ := by
    unfold initList; congr 1; funext k
    rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  have hhalt (res : Bool) : haltList (stepTM M eIn eOut cs hcs) [res] =
      ⟨none, (M.initialState, none),
        gStk M (fun _ => []) [] [res] [] [] [] [] [] [] [] [] []⟩ := by
    unfold haltList; congr 1; funext k
    rcases k with k | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  have h1 := readU_run M eIn eOut cs hcs u (bitEncode ws) [] M.initialState none
  simp only [List.append_nil] at h1
  have h2 := revU_run M eIn eOut cs hcs u.reverse (bitEncode ws) [] M.initialState (some false)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
  rw [henc_u_ws, hinit]
  cases hdec : bitDecode (α := List Bool × List Bool) u with
  | none =>
      have hbad : ∀ x w, u ≠ Converter.encFst x ++ false :: Converter.encSnd w := by
        intro x w heq
        have := (bitDecode_pair_eq_some_iff u x w).mpr heq
        rw [hdec] at this; cases this
      obtain ⟨sP, hsP, u', x', w', o', hu', hx', hw', h3⟩ :=
        parseX_invalid_run M eIn eOut cs hcs u (bitEncode ws) [] M.initialState none hbad
      have h4 := clean_all_run M eIn eOut cs hcs false M.initialState o'
        (bitEncode ws) [] u' x' [] w' [] [] [] []
      have hsv : stepVerifier p R (u, ws) = false := by simp [stepVerifier, hdec]
      rw [hsv, hhalt false]
      refine ⟨_, ?_, ((h1.trans h2).trans h3).trans h4⟩
      simp only [List.length_nil] at hx' ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  | some pxy =>
      rcases pxy with ⟨x, w⟩
      have hu_eq : u = Converter.encFst x ++ false :: Converter.encSnd w :=
        (bitDecode_pair_eq_some_iff u x w).mp hdec
      have hu_len : u.length = 6 * x.length + 1 + 3 * w.length := by
        rw [hu_eq]
        simp only [Converter.encFst, Converter.encSnd, List.length_append, List.length_cons,
          List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, List.length_nil]
        omega
      have hx_le_N : x.length ≤ N := by omega
      have h3 := parseX_valid_run M eIn eOut cs hcs x w (bitEncode ws) [] M.initialState none
      simp only [List.append_nil] at h3
      have h4 := parseW_valid_run M eIn eOut cs hcs w (bitEncode ws) x.reverse [] M.initialState
        (some false)
      simp only [List.append_nil] at h4
      have h5 := horner_run_from M eIn eOut cs hcs 0 hcs 0 x.reverse (bitEncode ws) w.reverse
        M.initialState none
      simp only [List.drop_zero, List.length_reverse] at h5
      have hhorner_val : hornerEval cs 0 x.length = p.eval x.length := hornerEval_coeffs p x.length
      rw [hhorner_val] at h5
      have hQ_bd : hornerSteps cs 0 x.length ≤ Q.eval N :=
        (hQ x.length).trans (TM2Composition.eval_mono Q hx_le_N)
      have hp_bd : p.eval x.length ≤ p.eval N := TM2Composition.eval_mono p hx_le_N
      rw [← hu_eq] at h3
      by_cases hall : ∀ w' ∈ ws, w'.length ≤ p.eval x.length
      · obtain ⟨sS, hsS, h6⟩ := scanWs_all_le_run M eIn eOut cs hcs ws (p.eval x.length) false
          x.reverse w.reverse [] M.initialState none hall
        simp only [List.append_nil] at h6
        have hupd_nil : (update (fun k : M.K => ([] : List (M.Γ k))) M.k₀ []) = fun _ => [] := by
          funext k; by_cases hk : k = M.k₀ <;> simp [hk]
        have h7 := emitWs_run M eIn eOut cs hcs (bitEncode ws).reverse [] x.reverse w.reverse
          (List.replicate (p.eval x.length) true) M.initialState none
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse, hupd_nil] at h7
        have h8 := emitW_run M eIn eOut cs hcs w.reverse
          (eIn false :: (bitEncode ws).map eIn) x.reverse (List.replicate (p.eval x.length) true)
          M.initialState none
        simp only [List.reverse_reverse, List.length_reverse] at h8
        have h9 := emitX_run M eIn eOut cs hcs x.reverse
          (eIn false :: (Converter.encFst w).map eIn ++ eIn false :: (bitEncode ws).map eIn)
          (List.replicate (p.eval x.length) true) M.initialState none
        simp only [List.reverse_reverse, List.length_reverse] at h9
        have hsub_enc :
            (Converter.encFst x).map eIn ++
              (eIn false :: (Converter.encFst w).map eIn ++ eIn false :: (bitEncode ws).map eIn) =
            ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
              (x, w :: ws)).map eIn := by
          rw [bitEncode_pair_listBool_list, bitEncode_list_listBool_cons]
          simp [List.map_append]
        have hstk_init :
            update (fun k : M.K => ([] : List (M.Γ k))) M.k₀
              (((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
                (x, w :: ws)).map eIn) =
            (initList M
              (((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
                (x, w :: ws)).map eIn)).stk :=
          TM2Composition.update_nil_eq_initList M _
        rw [hsub_enc, hstk_init] at h9
        have h10 := drainB_run M eIn eOut cs hcs (List.replicate (p.eval x.length) true)
          (initList M
            (((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
              (x, w :: ws)).map eIn)).stk M.initialState none
        simp only [List.length_replicate] at h10
        obtain ⟨⟨sM, hMeval⟩, hsM⟩ := hR.outputsFun (x, w :: ws)
        have hMrun : Run M.m sM
            (initList M
              (((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
                (x, w :: ws)).map eIn))
            (haltList M [hR.outputAlphabet.symm (R (x, w :: ws))]) := hMeval
        have h11 := run_embG M eIn eOut cs hcs hMrun
        have h12 : GRun M eIn eOut cs hcs 1
            (embG M cs.length (haltList M [hR.outputAlphabet.symm (R (x, w :: ws))]))
            ⟨none, (M.initialState, none),
              gStk M (fun _ => []) [] [R (x, w :: ws)] [] [] [] [] [] [] [] [] []⟩ := by
          have hstk_k1 :
              (haltList M [hR.outputAlphabet.symm (R (x, w :: ws))]).stk M.k₁ =
                [hR.outputAlphabet.symm (R (x, w :: ws))] :=
            TM2Composition.haltList_stk_self M _
          have hhalt_upd :
              update (haltList M [hR.outputAlphabet.symm (R (x, w :: ws))]).stk M.k₁ [] =
                fun _ => [] :=
            TM2Composition.update_haltList_stk M _
          change GRun M eIn eOut cs hcs 1
            ⟨some (.inr .readSubOut), (M.initialState, none),
              gStk M (haltList M [hR.outputAlphabet.symm (R (x, w :: ws))]).stk
                [] [] [] [] [] [] [] [] [] [] []⟩ _
          refine Run.single ?_
          simp [stepProg, TM2.stepAux, gStk, hstk_k1, update_gStk_inl, update_gStk_out,
            hhalt_upd, eOut]
        have hfull := ((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans
          h7).trans h8).trans h9).trans h10).trans h11).trans h12
        have hsv : stepVerifier p R (u, ws) = R (x, w :: ws) := by
          simp only [stepVerifier, hdec]
          exact guarded_all_le false (p.eval x.length) (fun ws' => R (x, w :: ws')) ws hall
        have hsub_len :
            ((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode
              (x, w :: ws)).length ≤ N := by
          rw [bitEncode_pair_listBool_list, bitEncode_list_listBool_cons]
          simp only [Converter.encFst, List.length_append, List.length_cons,
            List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
            List.length_nil]
          omega
        have hsM_bd : sM ≤ hR.time.eval N := by
          change sM ≤ hR.time.eval _ at hsM
          exact hsM.trans (TM2Composition.eval_mono hR.time hsub_len)
        rw [hsv, hhalt]
        refine ⟨_, ?_, hfull⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      · push Not at hall
        obtain ⟨sS, hsS, inp', bBuf', wsSaved', len', o', hi', hb', hws', hl', h6⟩ :=
          scanWs_guard_trigger_run M eIn eOut cs hcs ws (p.eval x.length) false
            x.reverse w.reverse [] M.initialState none (fun ws' => R (x, w :: ws')) hall
        have h7 := clean_all_run M eIn eOut cs hcs
          (guarded false (p.eval x.length) (fun ws' => R (x, w :: ws')) ws)
          M.initialState o' inp' [] [] x.reverse [] w.reverse [] bBuf' wsSaved' len'
        have hfull := (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7
        have hsv : stepVerifier p R (u, ws) =
            guarded false (p.eval x.length) (fun ws' => R (x, w :: ws')) ws := by
          simp [stepVerifier, hdec]
        rw [hsv, hhalt]
        refine ⟨_, ?_, hfull⟩
        simp only [List.length_nil, List.length_reverse] at hws' ⊢
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega

private theorem isPolyTime_stepVerifier (p : Polynomial ℕ)
    {R : List Bool × List (List Bool) → Bool} (hR : IsPolyTime R) :
    IsPolyTime (stepVerifier p R) := by
  obtain ⟨hRc⟩ := hR
  obtain ⟨Q, hQ⟩ := exists_poly_hornerSteps (hornerCoeffs p) 0
  have hQ' : ∀ n, hornerSteps (hornerCoeffs p) 0 n ≤ Q.eval n := by
    intro n; simpa using hQ n
  have hcs : 0 < (hornerCoeffs p).length := by simp [hornerCoeffs]
  refine ⟨{
    tm := stepTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet (hornerCoeffs p) hcs
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 12 * Polynomial.X + Polynomial.C 25 +
      Polynomial.C 3 * p + Q + hRc.time
    outputsFun := fun q => by
      have hex := stepTM_full_run p hRc Q hQ' q.1 q.2
      refine ⟨⟨hex.choose, ?_⟩, hex.choose_spec.1⟩
      have hrun := hex.choose_spec.2
      have hmi : (((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode q).map
          (Equiv.refl Bool).symm : List Bool) =
          (BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode (q.1, q.2) := by
        simp
      have hmo : (([stepVerifier p R q].map (Equiv.refl Bool).symm) : List Bool) =
          [stepVerifier p R (q.1, q.2)] := rfl
      change GRun hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet (hornerCoeffs p) hcs
        hex.choose
        (initList (stepTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet (hornerCoeffs p) hcs)
          ((((BitstringEncoding.toEncoding (α := List Bool × List (List Bool))).encode q).map
            (Equiv.refl Bool).symm) : List Bool))
        (haltList (stepTM hRc.tm hRc.inputAlphabet.symm hRc.outputAlphabet (hornerCoeffs p) hcs)
          (([stepVerifier p R q].map (Equiv.refl Bool).symm) : List Bool))
      rw [hmi, hmo]
      exact hrun
  }⟩

end StepTM

/-! ### Polynomial hierarchy collapse -/

private theorem mem_sigmaK_zero_of_mem_P {L : DecisionProblem} (hL : L ∈ P) :
    L ∈ SigmaK 0 := by
  refine ⟨0, L ∘ Prod.fst, isPolyTime_fstList.comp hL, fun x => ?_⟩
  simp [AltQuant]

private theorem mem_P_of_mem_sigmaK_zero {L : DecisionProblem} (hL : L ∈ SigmaK 0) :
    L ∈ P := by
  obtain ⟨_, R, hR, hiff⟩ := hL
  have heq : L = R ∘ (fun x : List Bool => (x, ([] : List (List Bool)))) := by
    funext x
    have hx := hiff x
    simp only [AltQuant] at hx
    exact Bool.eq_iff_iff.mpr hx
  rw [heq]
  exact isPolyTime_pairNil.comp hR

private theorem compl_mem_sigmaK_of_mem_piK {k : ℕ} {L : DecisionProblem} (hL : L ∈ PiK k) :
    Lᶜ ∈ SigmaK k := by
  obtain ⟨p, R, hR, hiff⟩ := hL
  refine ⟨p, (fun b => !b) ∘ R, hR.comp isPolyTime_not, fun x => ?_⟩
  have h1 : AltQuant (fun n => p.eval n) k (!false) (fun q => !R q) x ↔
      ¬ AltQuant (fun n => p.eval n) k false R x :=
    altQuant_not (fun n => p.eval n) k false R x
  simp only [Bool.not_false] at h1
  change (!L x) = true ↔ _
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact (not_congr (hiff x)).trans h1.symm

private theorem mem_P_of_mem_piK_of_sigmaK_subset_P {k : ℕ} (hS : SigmaK k ⊆ P)
    {L : DecisionProblem} (hL : L ∈ PiK k) : L ∈ P := by
  have hc : Lᶜ ∈ P := hS (compl_mem_sigmaK_of_mem_piK hL)
  have hcc : (Lᶜ)ᶜ ∈ P := compl_mem_P hc
  have heq : (Lᶜ)ᶜ = L := compl_compl L
  rwa [heq] at hcc

private theorem sigmaK_succ_subset_P {k : ℕ} (hPNP : P = NP) (hPi : PiK k ⊆ P) :
    SigmaK (k + 1) ⊆ P := by
  classical
  intro L hL
  obtain ⟨p, R, hR, hiff⟩ := hL
  let M : DecisionProblem := fun u => decide (AltQuant (fun n => p.eval n) k false
    (stepVerifier p R) u)
  have hM_pi : M ∈ PiK k := by
    refine ⟨p, stepVerifier p R, isPolyTime_stepVerifier p hR, fun u => ?_⟩
    simp [M]
  have hM_P : M ∈ P := hPi hM_pi
  have hRnp : IsPolyTime (M ∘ bitEncode (α := List Bool × List Bool)) :=
    poly_encodePair.comp hM_P
  have hL_NP : L ∈ NP := by
    refine ⟨p, M ∘ bitEncode (α := List Bool × List Bool), hRnp, fun x => ?_⟩
    rw [hiff x]
    simp only [AltQuant]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    change AltQuant (fun n => p.eval n) k false (fun q => R (q.1, w :: q.2)) x ↔
      M (bitEncode (x, w)) = true
    simp only [M, decide_eq_true_eq]
    set u := bitEncode (x, w)
    have hxu : x.length ≤ u.length := by
      have hu : u = Converter.encFst x ++ false :: Converter.encSnd w :=
        Converter.bitEncode_pair_eq x w
      rw [hu]
      simp only [Converter.encFst, Converter.encSnd, List.length_append, List.length_cons,
        List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, List.length_nil]
      omega
    have hpb : p.eval x.length ≤ p.eval u.length := TM2Composition.eval_mono p hxu
    have hdec : bitDecode (α := List Bool × List Bool) u = some (x, w) :=
      bitDecode_bitEncode (x, w)
    have hstep1 : AltQuant (fun n => p.eval n) k false (stepVerifier p R) u ↔
        AltQuant (fun _ => p.eval u.length) k false
          (fun q => guarded false (p.eval x.length) (fun ws => R (x, w :: ws)) q.2) u := by
      refine altQuant_congr_bound rfl fun ws _ => ?_
      simp [stepVerifier, hdec]
    have hstep2 := altQuant_guarded hpb k false (fun ws => R (x, w :: ws)) u
    have hstep3 : AltQuant (fun _ => p.eval x.length) k false (fun q => R (x, w :: q.2)) u ↔
        AltQuant (fun n => p.eval n) k false (fun q => R (q.1, w :: q.2)) x :=
      altQuant_congr_bound rfl fun _ _ => rfl
    exact (hstep1.trans (hstep2.trans hstep3)).symm
  rwa [hPNP]

private theorem sigmaK_and_piK_subset_P (hPNP : P = NP) (k : ℕ) :
    SigmaK k ⊆ P ∧ PiK k ⊆ P := by
  induction k with
  | zero =>
      have hS0 : SigmaK 0 ⊆ P := fun _ hL => mem_P_of_mem_sigmaK_zero hL
      exact ⟨hS0, fun _ hL => mem_P_of_mem_piK_of_sigmaK_subset_P hS0 hL⟩
  | succ k ih =>
      have hSk : SigmaK (k + 1) ⊆ P := sigmaK_succ_subset_P hPNP ih.2
      exact ⟨hSk, fun _ hL => mem_P_of_mem_piK_of_sigmaK_subset_P hSk hL⟩

/-- **If P = NP then the polynomial hierarchy collapses to P.** If the complexity classes P and NP
are equal, then the polynomial hierarchy PH, the union of the classes $\Sigma_k^p$ over all
natural numbers $k$, is equal to P.

Source: S. Arora and B. Barak,
Computational Complexity: A Modern Approach, 2009 (PH collapses to P if P = NP); L. J.
Stockmeyer, "The polynomial-time hierarchy", Theoretical Computer Science 3 (1977), 1-22. -/
public theorem ph_collapses :
    MetaMathlibExt.ComplexityTheory.P = MetaMathlibExt.ComplexityTheory.NP →
      PH = MetaMathlibExt.ComplexityTheory.P := by
  intro hPNP
  apply Set.Subset.antisymm
  · intro L hL
    rw [PH, Set.mem_iUnion] at hL
    obtain ⟨k, hk⟩ := hL
    exact (sigmaK_and_piK_subset_P hPNP k).1 hk
  · intro L hL
    rw [PH, Set.mem_iUnion]
    exact ⟨0, mem_sigmaK_zero_of_mem_P hL⟩

end MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

