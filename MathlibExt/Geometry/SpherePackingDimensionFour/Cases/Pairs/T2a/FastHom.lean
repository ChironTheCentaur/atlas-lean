/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinHomBig

/-!
# Strict straight-line-program Kronecker binding (`bindProg`, `bindUpS`)

`PackedBernstein.Hom.bindH` evaluates an `Ex` tree recursively without sharing and lifts degrees by
`Int.pow` on `(1 + bᵢ)`. Moreover, Lean's kernel reduces function arguments call-by-name, so naive
accumulators and register lists re-evaluate shared subexpressions exponentially unless forced via
continuation-passing pattern matches (`bindNat`, `bindInt`, `bindHV`).

This module defines:
- `bindNat`, `bindInt`, `bindListNat`, `bindHV`: kernel-strict continuation-passing combinators
  that force values to literals before substituting into their continuations.
- `Prog := List Step`: a straight-line program (De Bruijn register indexing on a reversed
  environment list) compiled to `Ex` (`progEx`), evaluated strictly once per instruction with
  strict shift-and-add lifts `mul1p2` (`v ↦ v + (v <<< s)`) and hoisted loop shifts in `bindProg`,
  with `bindProg_eq : bindProg c P prog ks F kp x = bindH c P (progEx prog) ks F kp x`.
- `bindUpS`: shift- and `digsS`-based `O(N log N)` equivalent of `bindUp` for the Gram bound.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.FastHom

open PackedBernstein PackedBernstein.Hom

/-! ## Kernel-strict continuation-passing combinators -/

/-- Force a `Nat` to a kernel literal before passing it to `k`. -/
def bindNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

theorem bindNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) : bindNat n k = k n := by
  cases n <;> rfl

/-- Force an `Int` to a kernel literal before passing it to `k`. -/
def bindInt {α : Type*} (v : ℤ) (k : ℤ → α) : α :=
  match v with
  | .ofNat 0 => k 0
  | .ofNat (Nat.succ m) => k (.ofNat (Nat.succ m))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (Nat.succ m) => k (.negSucc (Nat.succ m))

theorem bindInt_eq {α : Type*} (v : ℤ) (k : ℤ → α) : bindInt v k = k v := by
  rcases v with (_ | m) | (_ | m) <;> rfl

/-- Force a `List ℕ` elementwise to kernel literals before passing it to `k`. -/
def bindListNat {α : Type*} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | a :: l, k => bindNat a fun a' => bindListNat l fun l' => k (a' :: l')

theorem bindListNat_eq {α : Type*} : ∀ (l : List ℕ) (k : List ℕ → α), bindListNat l k = k l
  | [], _ => rfl
  | a :: l, k => by simp only [bindListNat, bindNat_eq, bindListNat_eq]

/-- Force all fields of an `HV` to kernel literals before passing it to `k`. -/
def bindHV {α : Type*} (x : HV) (k : HV → α) : α :=
  match x with
  | ⟨v, ks, d0, d1, d2⟩ =>
    bindInt v fun v' =>
    bindListNat ks fun ks' =>
    bindNat d0 fun d0' =>
    bindNat d1 fun d1' =>
    bindNat d2 fun d2' =>
      k ⟨v', ks', d0', d1', d2'⟩

theorem bindHV_eq {α : Type*} (x : HV) (k : HV → α) : bindHV x k = k x := by
  rcases x with ⟨v, ks, d0, d1, d2⟩
  simp only [bindHV, bindInt_eq, bindListNat_eq, bindNat_eq]

/-! ## Shift-and-add lifts -/

/-- Exact integer left shift `v * 2 ^ s` via `Nat.shiftLeft`. -/
def intShl (v : ℤ) (s : ℕ) : ℤ :=
  match v with
  | .ofNat n => .ofNat (n <<< s)
  | .negSucc n => -.ofNat ((n + 1) <<< s)

theorem intShl_eq (v : ℤ) (s : ℕ) : intShl v s = v * ((2 ^ s : ℕ) : ℤ) := by
  cases v with
  | ofNat n => simp [intShl, Nat.shiftLeft_eq]
  | negSucc n =>
    simp only [intShl, Int.negSucc_eq, Nat.shiftLeft_eq, Int.ofNat_eq_natCast, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Strictly multiply `n : ℕ` by `(1 + 2 ^ s) ^ k` using pure-`Nat` shift-and-adds. -/
def mul1p2Nat (s : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => bindNat (n + (n <<< s)) fun n' => mul1p2Nat s k n'

theorem mul1p2Nat_eq (s : ℕ) : ∀ k n, mul1p2Nat s k n = n * (1 + 2 ^ s) ^ k
  | 0, n => by simp [mul1p2Nat]
  | k + 1, n => by
    rw [mul1p2Nat, bindNat_eq, mul1p2Nat_eq s k, Nat.shiftLeft_eq]
    ring

/-- Strictly multiply `v : ℤ` by `(1 + 2 ^ s) ^ k` using pure-`Nat` shift-and-adds. -/
def mul1p2 (s k : ℕ) (v : ℤ) : ℤ :=
  if k == 0 then v
  else match v with
    | .ofNat 0 => 0
    | .ofNat (Nat.succ m) => .ofNat (mul1p2Nat s k (Nat.succ m))
    | .negSucc m => .negSucc (mul1p2Nat s k (Nat.succ m) - 1)

theorem mul1p2_eq (s k : ℕ) (v : ℤ) : mul1p2 s k v = v * (1 + ((2 ^ s : ℕ) : ℤ)) ^ k := by
  unfold mul1p2
  split_ifs with hk
  · rw [beq_iff_eq] at hk; subst hk; simp
  · cases v with
    | ofNat m =>
      cases m with
      | zero => simp
      | succ m =>
        change ((mul1p2Nat s k (m + 1) : ℕ) : ℤ) =
          ((m + 1 : ℕ) : ℤ) * (1 + ((2 ^ s : ℕ) : ℤ)) ^ k
        rw [mul1p2Nat_eq]; push_cast; ring
    | negSucc m =>
      have hpos : 1 ≤ mul1p2Nat s k (m + 1) := by
        rw [mul1p2Nat_eq]
        exact Nat.mul_pos (Nat.succ_pos m) (Nat.pow_pos (Nat.add_pos_left Nat.one_pos _))
      change Int.negSucc (mul1p2Nat s k (m + 1) - 1) =
        Int.negSucc m * (1 + ((2 ^ s : ℕ) : ℤ)) ^ k
      rw [Int.negSucc_eq, Int.negSucc_eq]
      have hcast : -(((mul1p2Nat s k (m + 1) - 1 : ℕ) : ℤ) + 1) =
          -((mul1p2Nat s k (m + 1) : ℕ) : ℤ) := by omega
      rw [hcast, mul1p2Nat_eq]
      push_cast; ring

/-- Multiply `v` by `pscale P a b`, skipping multiplication when the scale is `1`. -/
def mulPscale (P a b : List ℕ) (v : ℤ) : ℤ :=
  bindInt (pscale P a b) fun ps => if ps == 1 then v else v * ps

theorem mulPscale_eq (P a b : List ℕ) (v : ℤ) : mulPscale P a b v = v * pscale P a b := by
  unfold mulPscale
  rw [bindInt_eq]
  split_ifs with h
  · rw [beq_iff_eq] at h; rw [h, mul_one]
  · rfl

/-- `lift` at `b = (1, 1, 1)` via a single shift. -/
def lift1 (P : List ℕ) (x : HV) (ks : List ℕ) (d0 d1 d2 : ℕ) : ℤ :=
  intShl (mulPscale P x.ks ks x.v) ((d0 - x.d0) + (d1 - x.d1) + (d2 - x.d2))

theorem lift1_eq (P : List ℕ) (x : HV) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    lift1 P x ks d0 d1 d2 = lift P 1 1 1 x ks d0 d1 d2 := by
  simp only [lift1, lift, intShl_eq, mulPscale_eq]
  push_cast
  rw [pow_add, pow_add]
  ring

/-- `lift` at `b = (2 ^ s0, 2 ^ s1, 2 ^ s2)` via strict shift-and-add. -/
def liftS (P : List ℕ) (s0 s1 s2 : ℕ) (x : HV) (ks : List ℕ) (d0 d1 d2 : ℕ) : ℤ :=
  bindInt (mulPscale P x.ks ks x.v) fun v0 =>
  bindInt (mul1p2 s0 (d0 - x.d0) v0) fun v1 =>
  bindInt (mul1p2 s1 (d1 - x.d1) v1) fun v2 =>
    mul1p2 s2 (d2 - x.d2) v2

theorem liftS_eq (P : List ℕ) (s0 s1 s2 : ℕ) (x : HV) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    liftS P s0 s1 s2 x ks d0 d1 d2 =
      lift P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ) x ks d0 d1 d2 := by
  simp only [liftS, lift, bindInt_eq, mul1p2_eq, mulPscale_eq]

/-! ## Straight-line programs -/

/-- One instruction of a straight-line program with De Bruijn indices (`0` = latest register). -/
inductive Step where
  /-- Rational constant `n / ∏ Pⱼ ^ ksⱼ`. -/
  | c (n : ℤ) (ks : List ℕ)
  /-- Variable `zᵢ`. -/
  | v (i : ℕ)
  /-- Sum of two prior registers. -/
  | add (i j : ℕ)
  /-- Product of two prior registers. -/
  | mul (i j : ℕ)
  /-- Integer scalar multiple of a prior register. -/
  | smul (n : ℤ) (i : ℕ)
  /-- Integer linear combination `∑ c_m · reg[i_m]`. -/
  | lin (ts : List (ℤ × ℕ))

/-- A straight-line program is a list of instructions executed in order. -/
abbrev Prog := List Step

/-- Zero expression fallback for out-of-bounds register indices. -/
def exZero : Ex := .c 0 []

/-- Zero `HV` matching `hv P b0 b1 b2 exZero`. -/
def hvZero : HV := ⟨0, [], 0, 0, 0⟩

/-- Linear combination as an `Ex`. -/
def linEx (env : List Ex) : List (ℤ × ℕ) → Ex
  | [] => exZero
  | [(n, i)] => .mul (.c n []) (env.getD i exZero)
  | (n, i) :: rest => .add (.mul (.c n []) (env.getD i exZero)) (linEx env rest)

/-- Compile one step against the reversed environment of prior expressions. -/
def stepEx (env : List Ex) : Step → Ex
  | .c n ks => .c n ks
  | .v i => .v i
  | .add i j => .add (env.getD i exZero) (env.getD j exZero)
  | .mul i j => .mul (env.getD i exZero) (env.getD j exZero)
  | .smul n i => .mul (.c n []) (env.getD i exZero)
  | .lin ts => linEx env ts

/-- Execute a program into the reversed list of `Ex` registers. -/
def execEx : List Ex → Prog → List Ex
  | env, [] => env
  | env, s :: rest => execEx (stepEx env s :: env) rest

/-- The output `Ex` of a program (its latest register). -/
def progEx (prog : Prog) : Ex := (execEx [] prog).headD exZero

/-! ### Strict homogenised evaluation at `(2^s0, 2^s1, 2^s2)` -/

/-- Add two `HV` values using strict shift-and-add lifts. -/
def addHVS (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) : HV :=
  bindListNat (zmax x.ks y.ks) fun ks =>
  bindNat (max x.d0 y.d0) fun d0 =>
  bindNat (max x.d1 y.d1) fun d1 =>
  bindNat (max x.d2 y.d2) fun d2 =>
    ⟨liftS P s0 s1 s2 x ks d0 d1 d2 + liftS P s0 s1 s2 y ks d0 d1 d2, ks, d0, d1, d2⟩

/-- Multiply two `HV` values. -/
def mulHV (x y : HV) : HV :=
  ⟨x.v * y.v, zadd x.ks y.ks, x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2⟩

/-- Scale an `HV` value by an integer constant (matching `hv ... (.mul (.c n []) e)`). -/
def smulHV (n : ℤ) (x : HV) : HV :=
  ⟨n * x.v, x.ks, x.d0, x.d1, x.d2⟩

/-- Strict linear combination in `HV` at `(2^s0, 2^s1, 2^s2)`. -/
def linHVS (P : List ℕ) (s0 s1 s2 : ℕ) (env : List HV) : List (ℤ × ℕ) → HV
  | [] => hvZero
  | [(n, i)] => smulHV n (env.getD i hvZero)
  | (n, i) :: rest =>
    bindHV (linHVS P s0 s1 s2 env rest) fun r =>
      addHVS P s0 s1 s2 (smulHV n (env.getD i hvZero)) r

/-- Evaluate one step in `HV` at `(2^s0, 2^s1, 2^s2)`. -/
def stepHVS (P : List ℕ) (s0 s1 s2 : ℕ) (env : List HV) : Step → HV
  | .c n ks => ⟨n, ks, 0, 0, 0⟩
  | .v 0 => ⟨((p2 s0 : ℕ) : ℤ), [], 1, 0, 0⟩
  | .v 1 => ⟨((p2 s1 : ℕ) : ℤ), [], 0, 1, 0⟩
  | .v _ => ⟨((p2 s2 : ℕ) : ℤ), [], 0, 0, 1⟩
  | .add i j => addHVS P s0 s1 s2 (env.getD i hvZero) (env.getD j hvZero)
  | .mul i j => mulHV (env.getD i hvZero) (env.getD j hvZero)
  | .smul n i => smulHV n (env.getD i hvZero)
  | .lin ts => linHVS P s0 s1 s2 env ts

/-- Strictly execute a program in `HV` at `(2^s0, 2^s1, 2^s2)`. -/
def execHVS (P : List ℕ) (s0 s1 s2 : ℕ) : List HV → Prog → List HV
  | env, [] => env
  | env, s :: rest =>
    bindHV (stepHVS P s0 s1 s2 env s) fun h => execHVS P s0 s1 s2 (h :: env) rest

/-- Output `HV` of a program at `(2^s0, 2^s1, 2^s2)`. -/
def runHVS (P : List ℕ) (s0 s1 s2 : ℕ) (prog : Prog) : HV :=
  (execHVS P s0 s1 s2 [] prog).headD hvZero

/-! ### Strict absolute evaluation at `(1, 1, 1)` -/

/-- Add two `HV` values at `b = (1, 1, 1)`. -/
def addHV1 (P : List ℕ) (x y : HV) : HV :=
  bindListNat (zmax x.ks y.ks) fun ks =>
  bindNat (max x.d0 y.d0) fun d0 =>
  bindNat (max x.d1 y.d1) fun d1 =>
  bindNat (max x.d2 y.d2) fun d2 =>
    ⟨lift1 P x ks d0 d1 d2 + lift1 P y ks d0 d1 d2, ks, d0, d1, d2⟩

/-- Strict linear combination in `HV` for `e.abs` at `(1, 1, 1)`. -/
def linAbs1 (P : List ℕ) (env : List HV) : List (ℤ × ℕ) → HV
  | [] => hvZero
  | [(n, i)] => smulHV (n.natAbs : ℤ) (env.getD i hvZero)
  | (n, i) :: rest =>
    bindHV (linAbs1 P env rest) fun r =>
      addHV1 P (smulHV (n.natAbs : ℤ) (env.getD i hvZero)) r

/-- Evaluate one step for `e.abs` at `(1, 1, 1)`. -/
def stepAbs1 (P : List ℕ) (env : List HV) : Step → HV
  | .c n ks => ⟨(n.natAbs : ℤ), ks, 0, 0, 0⟩
  | .v 0 => ⟨1, [], 1, 0, 0⟩
  | .v 1 => ⟨1, [], 0, 1, 0⟩
  | .v _ => ⟨1, [], 0, 0, 1⟩
  | .add i j => addHV1 P (env.getD i hvZero) (env.getD j hvZero)
  | .mul i j => mulHV (env.getD i hvZero) (env.getD j hvZero)
  | .smul n i => smulHV (n.natAbs : ℤ) (env.getD i hvZero)
  | .lin ts => linAbs1 P env ts

/-- Strictly execute a program for `e.abs` at `(1, 1, 1)`. -/
def execAbs1 (P : List ℕ) : List HV → Prog → List HV
  | env, [] => env
  | env, s :: rest => bindHV (stepAbs1 P env s) fun h => execAbs1 P (h :: env) rest

/-- Output `HV` of `(progEx prog).abs` at `(1, 1, 1)`. -/
def runAbs1 (P : List ℕ) (prog : Prog) : HV :=
  (execAbs1 P [] prog).headD hvZero

/-! ### Exact equivalence with `hv` and `bindH` -/

private theorem getD_map_eq {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem headD_map_eq {α β : Type*} (f : α → β) (l : List α) (d : α) :
    (l.map f).headD (f d) = f (l.headD d) := by
  cases l <;> rfl

private theorem hv_exZero (P : List ℕ) (b0 b1 b2 : ℤ) : hv P b0 b1 b2 exZero = hvZero := rfl

private theorem hv_exZero_abs (P : List ℕ) : hv P 1 1 1 exZero.abs = hvZero := rfl

private theorem zadd_nil (ks : List ℕ) : zadd [] ks = ks := rfl

theorem linHVS_eq (P : List ℕ) (s0 s1 s2 : ℕ) (env : List Ex) : ∀ ts,
    linHVS P s0 s1 s2 (env.map (hv P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ)))
      ts =
    hv P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ) (linEx env ts)
  | [] => rfl
  | [(n, i)] => by
    simp only [linHVS, linEx, smulHV, hv, ← hv_exZero P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ)
      ((2 ^ s2 : ℕ) : ℤ), getD_map_eq, zadd_nil, Nat.zero_add]
  | (n, i) :: p :: rest => by
    have ih := linHVS_eq P s0 s1 s2 env (p :: rest)
    simp only [linHVS, linEx, addHVS, smulHV, hv, bindHV_eq, bindListNat_eq, bindNat_eq, liftS_eq,
      ih, ← hv_exZero P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ), getD_map_eq,
      zadd_nil, Nat.zero_add]

theorem stepHVS_eq (P : List ℕ) (s0 s1 s2 : ℕ) (env : List Ex) (s : Step) :
    stepHVS P s0 s1 s2 (env.map (hv P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ)))
      s =
    hv P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ) (stepEx env s) := by
  cases s with
  | c n ks => rfl
  | v i => rcases i with _ | _ | i <;> simp [stepHVS, stepEx, hv, p2_eq]
  | add i j =>
    simp only [stepHVS, stepEx, addHVS, hv, bindListNat_eq, bindNat_eq, liftS_eq,
      ← hv_exZero P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ), getD_map_eq]
  | mul i j =>
    simp only [stepHVS, stepEx, mulHV, hv, ← hv_exZero P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ)
      ((2 ^ s2 : ℕ) : ℤ), getD_map_eq]
  | smul n i =>
    simp only [stepHVS, stepEx, smulHV, hv, ← hv_exZero P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ)
      ((2 ^ s2 : ℕ) : ℤ), getD_map_eq, zadd_nil, Nat.zero_add]
  | lin ts => exact linHVS_eq P s0 s1 s2 env ts

theorem execHVS_eq (P : List ℕ) (s0 s1 s2 : ℕ) : ∀ (env : List Ex) (prog : Prog),
    execHVS P s0 s1 s2 (env.map (hv P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ)))
      prog =
    (execEx env prog).map (hv P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ))
  | _, [] => rfl
  | env, s :: rest => by
    simp only [execHVS, execEx, bindHV_eq, stepHVS_eq]
    exact execHVS_eq P s0 s1 s2 (stepEx env s :: env) rest

theorem runHVS_eq (P : List ℕ) (s0 s1 s2 : ℕ) (prog : Prog) :
    runHVS P s0 s1 s2 prog =
      hv P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ) (progEx prog) := by
  unfold runHVS progEx
  have h := execHVS_eq P s0 s1 s2 [] prog
  simp only [List.map_nil] at h
  rw [h, ← hv_exZero P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ), headD_map_eq]

theorem linAbs1_eq (P : List ℕ) (env : List Ex) : ∀ ts,
    linAbs1 P (env.map fun e => hv P 1 1 1 e.abs) ts = hv P 1 1 1 (linEx env ts).abs
  | [] => rfl
  | [(n, i)] => by
    simp only [linAbs1, linEx, Ex.abs, smulHV, hv, ← hv_exZero_abs P, getD_map_eq, zadd_nil,
      Nat.zero_add]
  | (n, i) :: p :: rest => by
    have ih := linAbs1_eq P env (p :: rest)
    simp only [linAbs1, linEx, Ex.abs, addHV1, smulHV, hv, bindHV_eq, bindListNat_eq, bindNat_eq,
      lift1_eq, ih, ← hv_exZero_abs P, getD_map_eq, zadd_nil, Nat.zero_add]

theorem stepAbs1_eq (P : List ℕ) (env : List Ex) (s : Step) :
    stepAbs1 P (env.map fun e => hv P 1 1 1 e.abs) s = hv P 1 1 1 (stepEx env s).abs := by
  cases s with
  | c n ks => rfl
  | v i => rcases i with _ | _ | i <;> rfl
  | add i j =>
    simp only [stepAbs1, stepEx, Ex.abs, addHV1, hv, bindListNat_eq, bindNat_eq, lift1_eq,
      ← hv_exZero_abs P, getD_map_eq]
  | mul i j =>
    simp only [stepAbs1, stepEx, Ex.abs, mulHV, hv, ← hv_exZero_abs P, getD_map_eq]
  | smul n i =>
    simp only [stepAbs1, stepEx, Ex.abs, smulHV, hv, ← hv_exZero_abs P, getD_map_eq, zadd_nil,
      Nat.zero_add]
  | lin ts => exact linAbs1_eq P env ts

theorem execAbs1_eq (P : List ℕ) : ∀ (env : List Ex) (prog : Prog),
    execAbs1 P (env.map fun e => hv P 1 1 1 e.abs) prog =
      (execEx env prog).map fun e => hv P 1 1 1 e.abs
  | _, [] => rfl
  | env, s :: rest => by
    simp only [execAbs1, execEx, bindHV_eq, stepAbs1_eq]
    exact execAbs1_eq P (stepEx env s :: env) rest

theorem runAbs1_eq (P : List ℕ) (prog : Prog) :
    runAbs1 P prog = hv P 1 1 1 (progEx prog).abs := by
  unfold runAbs1 progEx
  have h := execAbs1_eq P [] prog
  simp only [List.map_nil] at h
  rw [h, ← hv_exZero_abs P, headD_map_eq]

/-! ### The strict fast binding test `bindProg` -/

/-- **Strict straight-line Kronecker binding.** Equal to `bindH` on `progEx prog` (`bindProg_eq`),
evaluating each instruction strictly once via `bindHV`, using strict shift-and-add lifts, and
hoisting shifts out of the `N`-element check loop. -/
def bindProg (c : Cfg) (P : List ℕ) (prog : Prog) (ks : List ℕ) (F kp x : ℕ) : Bool :=
  bindHV (runAbs1 P prog) fun A =>
    decide (0 < F) && zle A.ks ks && Nat.ble A.d0 (c.n0 - 1) && Nat.ble A.d1 (c.n1 - 1) &&
      Nat.ble A.d2 (c.n2 - 1) &&
      decide (lift1 P A ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1) < ((p2 (F - 1) : ℕ) : ℤ)) &&
      (let s2 := F
       let s1 := F * c.n2
       let s0 := F * (c.n1 * c.n2)
       bindHV (runHVS P s0 s1 s2 prog) fun R =>
       bindInt (liftS P s0 s1 s2 R ks (c.n0 - 1) (c.n1 - 1) (c.n2 - 1)) fun V =>
       bindNat (V + ((p2 (F - 1) : ℕ) : ℤ) * (repS c.N F : ℤ)).toNat fun Q =>
       bindNat (c.O <<< kp) fun cOkp =>
         (((digsS F 16 c.N Q).zip (digsS c.W 16 c.N x)).zip
            (fac3 (c.n0 - 1) (c.n1 - 1) (c.n2 - 1))).all fun p =>
           Nat.ble ((p.1.2 <<< kp) + (p.2 <<< (F - 1))) (p.2 * p.1.1 + cOkp))

theorem bindProg_eq (c : Cfg) (P : List ℕ) (prog : Prog) (ks : List ℕ) (F kp x : ℕ) :
    bindProg c P prog ks F kp x = bindH c P (progEx prog) ks F kp x := by
  simp only [bindProg, bindH, bindHV_eq, bindInt_eq, bindNat_eq, runAbs1_eq, runHVS_eq, lift1_eq,
    liftS_eq, p2_eq, repS_eq, digsS_eq, Nat.shiftLeft_eq]

theorem bindH_of_prog {c : Cfg} {P : List ℕ} {prog : Prog} {ks : List ℕ} {F kp x : ℕ}
    (h : bindProg c P prog ks F kp x = true) : bindH c P (progEx prog) ks F kp x = true :=
  (bindProg_eq c P prog ks F kp x) ▸ h

/-! ### Fast `O(N log N)` upper binding for the Gram polynomial (`bindUpS`) -/

/-- `Terms.packed` with shift-based powers and `repS`. -/
def packedUpS (c : Cfg) (F : ℕ) (B : List Term) : ℤ :=
  (B.map fun t => t.1 * hz ((p2 (F * (c.n1 * c.n2)) : ℕ) : ℤ) t.2.1 *
      hz ((p2 (F * c.n2) : ℕ) : ℤ) t.2.2.1 * hz ((p2 F : ℕ) : ℤ) t.2.2.2).sum +
    ((p2 (F - 1) : ℕ) : ℤ) * (repS c.N F : ℤ)

theorem packedUpS_eq (c : Cfg) {F : ℕ} (hF : 0 < F) (B : List Term) :
    packedUpS c F B = Terms.packed c F B := by
  rw [← Terms.packedD_eq c hF]
  simp only [packedUpS, Terms.packedD, p2_eq, repS_eq]

/-- Fast `O(N log N)` Gram upper binding, implying `bindUp`. -/
def bindUpS (c : Cfg) (y k F : ℕ) (B : List Term) : Bool :=
  decide (Terms.bnd B < ((p2 (F - 1) : ℕ) : ℤ)) && decide (0 < F) &&
    bindNat (packedUpS c F B).toNat fun Q =>
    bindNat (c.O <<< k) fun cOk =>
    bindNat (p2 (F - 1)) fun off =>
      ((digsS F 16 c.N Q).zip (digsS c.W 16 c.N y)).all fun p =>
        Nat.ble (p.1 + cOk) ((p.2 <<< k) + off)

theorem bindUp_of_S {c : Cfg} {y k F : ℕ} {B : List Term}
    (h : bindUpS c y k F B = true) : bindUp c y k F B = true := by
  simp only [bindUpS, bindUp, bindNat_eq, Bool.and_eq_true, decide_eq_true_eq, p2_eq] at h ⊢
  obtain ⟨⟨hB, hF⟩, hall⟩ := h
  refine ⟨⟨hB, hF⟩, ?_⟩
  rw [packedUpS_eq c hF, digsS_eq, digsS_eq, digs_eq, digs_eq] at hall
  rw [List.all_eq_true] at hall ⊢
  intro m hm
  have hmN : m < c.N := List.mem_range.mp hm
  have hlen : m < (((List.range c.N).map (dig F (Terms.packed c F B).toNat)).zip
      ((List.range c.N).map (dig c.W y))).length := by
    simp [hmN]
  have hget := hall _ (List.getElem_mem hlen)
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range, Nat.ble_eq,
    Nat.shiftLeft_eq] at hget
  rw [decide_eq_true_eq]
  have hz : ((dig F (Terms.packed c F B).toNat m : ℕ) : ℤ) + ((c.O : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) ≤
      ((dig c.W y m : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) + ((2 ^ (F - 1) : ℕ) : ℤ) := by
    exact_mod_cast hget
  change ((dig F (Terms.packed c F B).toNat m : ℕ) : ℤ) ≤
    (((dig c.W y m : ℕ) : ℤ) - ((c.O : ℕ) : ℤ)) * ((2 ^ k : ℕ) : ℤ) + ((2 ^ (F - 1) : ℕ) : ℤ)
  linarith

/-! ### Real evaluation of a straight-line program -/

/-- Linear combination in `ℝ`. -/
noncomputable def linR (env : List ℝ) : List (ℤ × ℕ) → ℝ
  | [] => 0
  | [(n, i)] => (n : ℝ) * env.getD i 0
  | (n, i) :: rest => (n : ℝ) * env.getD i 0 + linR env rest

/-- Evaluate one step in `ℝ`. -/
noncomputable def stepR (P : List ℕ) (z : Fin 3 → ℝ) (env : List ℝ) : Step → ℝ
  | .c n ks => (n : ℝ) / (kf P ks : ℝ)
  | .v 0 => z 0
  | .v 1 => z 1
  | .v _ => z 2
  | .add i j => env.getD i 0 + env.getD j 0
  | .mul i j => env.getD i 0 * env.getD j 0
  | .smul n i => (n : ℝ) * env.getD i 0
  | .lin ts => linR env ts

/-- Execute a program in `ℝ`. -/
noncomputable def execR (P : List ℕ) (z : Fin 3 → ℝ) : List ℝ → Prog → List ℝ
  | env, [] => env
  | env, s :: rest => execR P z (stepR P z env s :: env) rest

/-- Real output value of a program. -/
noncomputable def evalProg (P : List ℕ) (z : Fin 3 → ℝ) (prog : Prog) : ℝ :=
  (execR P z [] prog).headD 0

private theorem ev_exZero (P : List ℕ) (z : Fin 3 → ℝ) : exZero.ev P z = 0 := by
  simp [exZero, Ex.ev, kf, pscale]

private theorem kf_nil (P : List ℕ) : kf P [] = 1 := by
  cases P <;> simp [kf, pscale]

theorem linR_eq (P : List ℕ) (z : Fin 3 → ℝ) (env : List Ex) : ∀ ts,
    linR (env.map (Ex.ev P z)) ts = (linEx env ts).ev P z
  | [] => by simp [linR, linEx, ev_exZero]
  | [(n, i)] => by
    simp only [linR, linEx, Ex.ev, kf_nil, Int.cast_one, div_one, ← ev_exZero P z, getD_map_eq]
  | (n, i) :: p :: rest => by
    have ih := linR_eq P z env (p :: rest)
    simp only [linR, linEx, Ex.ev, kf_nil, Int.cast_one, div_one, ih, ← ev_exZero P z, getD_map_eq]

theorem stepR_eq (P : List ℕ) (z : Fin 3 → ℝ) (env : List Ex) (s : Step) :
    stepR P z (env.map (Ex.ev P z)) s = (stepEx env s).ev P z := by
  cases s with
  | c n ks => rfl
  | v i => rcases i with _ | _ | i <;> rfl
  | add i j => simp only [stepR, stepEx, Ex.ev, ← ev_exZero P z, getD_map_eq]
  | mul i j => simp only [stepR, stepEx, Ex.ev, ← ev_exZero P z, getD_map_eq]
  | smul n i =>
    simp only [stepR, stepEx, Ex.ev, kf_nil, Int.cast_one, div_one, ← ev_exZero P z, getD_map_eq]
  | lin ts => exact linR_eq P z env ts

theorem execR_eq (P : List ℕ) (z : Fin 3 → ℝ) : ∀ (env : List Ex) (prog : Prog),
    execR P z (env.map (Ex.ev P z)) prog = (execEx env prog).map (Ex.ev P z)
  | _, [] => rfl
  | env, s :: rest => by
    simp only [execR, execEx, stepR_eq]
    exact execR_eq P z (stepEx env s :: env) rest

theorem evalProg_eq (P : List ℕ) (z : Fin 3 → ℝ) (prog : Prog) :
    evalProg P z prog = (progEx prog).ev P z := by
  unfold evalProg progEx
  have h := execR_eq P z [] prog
  simp only [List.map_nil] at h
  rw [h, ← ev_exZero P z, headD_map_eq]

/-- **Single-program soundness wrapper** directly from `bindProg`, `bindUpS`, `okB`, and `check`. -/
theorem sound_prog {c : Cfg} (hc : c.Good) {P : List ℕ} (hP : ∀ p ∈ P, 0 < p)
    {prog : Prog} {ks : List ℕ} {F kp x y kg FG : ℕ}
    (hb : bindProg c P prog ks F kp x = true)
    (hx : c.okB x = true) (hy : c.okB y = true) {G : List Term}
    (hG : Terms.fits c G = true) (hbG : bindUpS c y kg FG (Terms.conv c G) = true)
    (t : Tree) (hchk : check c t x y = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hz0 : 0 ≤ Terms.ev G z) :
    0 ≤ evalProg P z prog := by
  have hsum : sumOK c c x [x] = true := by
    simp only [sumOK, List.all_eq_true, List.mem_range, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, decide_eq_true_eq]
    intro _ _; exact le_rfl
  have key := sound_pieces hc rfl rfl rfl hP [(progEx prog, F, x)]
    (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact bindH_of_prog hb)
    hsum hx hy hG (bindUp_of_S hbG) t hchk z hz hz0
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at key
  rwa [evalProg_eq]

end D4Packing.CasePairs.T2a.FastHom
