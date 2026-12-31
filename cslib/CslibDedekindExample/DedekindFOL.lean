module

public import Cslib.Foundations.Logic.Operators
public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import CslibDedekindExample.DedekindCommon

/-!
# 🏭 Dedekind Completeness in First-Order Logic (the `cslib` way)

In **First-Order Logic (FOL)**, quantifiers `∀` and `∃` can ONLY talk about
**individual numbers** (`x ∈ ℝ`), NEVER about whole **sets** (`S ⊆ ℝ`).

So we can't write Dedekind completeness as one single sentence.
Instead, we build a **factory function** (`completenessAxiom`) that takes a
1-variable formula `S(x)` (a "describable set") and stamps out one FOL axiom for it.
Collecting all outputs gives a **(countably) infinite list of axioms**
(`DedekindCompletenessScheme`).

`cslib` idioms used here:
- `Cslib.Logic.HasAnd` / `HasImp` for connectives (`∧` and `→`).
- Expression-style set comprehension `{ completenessAxiom S | S : Semiformula 1 }`
  (same exact pattern as `CPL`, `LEM`, and `Peirce` in
  `Cslib/Logics/Propositional/Defs.lean`).
- `Cslib.Logic.InferenceSystem` (`M⇓φ`) for "model `M` makes sentence `φ` true".
-/

@[expose] public section

namespace Cslib.Logic.DedekindExample.FOL

open Cslib.Logic
open scoped Cslib.Logic.InferenceSystem

/--
📝 **A FOL/Predicate Logic formula (`Semiformula n`)** with `n` open number slots.

Notice what's MISSING:
- There is NO `∀²` (quantifier over sets).
- There is NO `x ∈ S` (membership in an arbitrary set variable).

To talk about a set `S`, the best FOL can do is pass a *fixed* 1-variable formula
`S : Semiformula 1` to `app`, representing the definable set `{x | S(x)}`.

NOTE: Propositional Logic: Only has and, imp, or, not. It has NO variables, NO ∀, NO ∃.
-/
inductive Semiformula : ℕ → Type where
  | le {n} (a b : Term n) : Semiformula n -- 📏 `a ≤ b`
  | lt {n} (a b : Term n) : Semiformula n -- 📐 `a < b`
  | and {n} (p q : Semiformula n) : Semiformula n -- 🤝 `p ∧ q`
  | imp {n} (p q : Semiformula n) : Semiformula n -- ➡️ `p → q`
  | all {n} (p : Semiformula (n + 1)) : Semiformula n -- 🌍 `∀ x, p`
  | ex {n} (p : Semiformula (n + 1)) : Semiformula n -- 🔍 `∃ x, p`,
  /-- 🧩 Plug term `t` into a 1-variable formula `S` (stands for `t ∈ {x | S(x)}`). -/
  | app {n} (S : Semiformula 1) (t : Term n) : Semiformula n -- alternative name is mem

/-- 🔒 A **sentence** is a finished formula with `0` open variable slots (no dangling blanks). -/
abbrev Sentence := Semiformula 0

-- 🔌 Plug our formula type into `cslib`'s standard `∧` and `→` typeclasses
instance {n} : HasAnd (Semiformula n) := ⟨.and⟩
instance {n} : HasImp (Semiformula n) := ⟨.imp⟩

/--
🧠 **Truth checker (`eval`)**: turns a syntactic FOL formula into a real Lean `Prop`
inside a number world `M` (like `ℝ` or `ℚ`).

- `ρ : Fin n → M` is the "lookup table" giving a concrete number to each open slot.
- Whenever we enter `∀ x` or `∃ x`, `Fin.snoc ρ x` glues the new number `x` onto the end.
- For `app S t`, we evaluate `t` to a number `v`, then check whether `S` holds on `![v]`.'

Tarskian Model-Theoretic Semantics (for First-Order Predicate Logic). (analogue of Boolean semantics for Propositional logic)

| Feature | My | `Foundation/Propositional/Boolean/Basic.lean` |
| :--- | :--- | :--- |
| **Semantics Type** | **Tarskian Semantics** (Concrete) | **Tarskian Semantics** (General) |
| **The Signature / Language** | Hard-coded: `+`, `*`, `0`, `1`, `≤`, `<` | Abstract: `L : Language` (`L.Func`, `L.Rel`) |
| **The Model Structure** | Typeclasses: `[Zero M] [Mul M] [LE M] ...` | Class: `class Tarski.Structure L M` |
| **Atomic Evaluation** | `a.eval ρ ≤ b.eval ρ` | `s.rel φ (fun i ↦ Semiterm.val b f (v i))` |
| **Quantifier $\forall$** | `∀ x : M, p.eval (Fin.snoc ρ x)` | `∀ x : M, φ.EvalAux s f (x :> b)` |
| **Environment update** | `Fin.snoc ρ x` (appends to end) | `x :> b` (prepends to start) |

-/
def Semiformula.eval
    {M : Type*} [Zero M] [One M] [Add M] [Mul M] [LE M] [LT M] {n : ℕ} (ρ : Fin n → M)
    : Semiformula n → Prop
  | .le a b => a.eval ρ ≤ b.eval ρ
  | .lt a b => a.eval ρ < b.eval ρ
  | .and p q => p.eval ρ ∧ q.eval ρ
  | .imp p q => p.eval ρ → q.eval ρ
  | .all p => ∀ x : M, p.eval (Fin.snoc ρ x)
  | .ex p => ∃ x : M, p.eval (Fin.snoc ρ x)
  -- singleton bc `S` is `Semiformula 1`. t is Term, evaluates to M, M has < and >
  | .app S t => S.eval (![t.eval ρ] : Fin 1 -> M)

-- `Semiformula.app (Semiformula.lt (Term.bvar 0) (Term.const 2)) (Term.const 1)` is `(λx.x < 2) 1` and is same as `1 ∈ {x | x < 2}`

/--
🚧 **Upper Bound `UB(S, x₁)`**: "`x₁` is a ceiling for every number in `S`."

In math: `∀ x₂, S(x₂) → x₂ ≤ x₁`.
Notice `x₁.shift`: because we stepped inside `∀ x₂`, we glued a new slot at the end
(`Fin.last n`), so `x₁` gets shifted to keep pointing at the same value!
-/
def ub {n} (S : Semiformula 1) (x₁ : Term n) : Semiformula n :=
  .all (                                        -- ∀ x₂,
    .imp                                        -- (
      (.app S (.bvar (Fin.last n)))             --    S(x₂) -- same as x₂ ∈ { x | S(x) }
      (.le (.bvar (Fin.last n)) x₁.shift)       --    → x₂ ≤ x₁
    )                                           -- )

/--
🏆 **Least Upper Bound `LUB(S, x₁)`**: "`x₁` is the LOWEST possible ceiling for `S`."

In math: `UB(S, x₁) ∧ ∀ x₂, UB(S, x₂) → x₁ ≤ x₂`.
1. First half: `x₁` is a ceiling for `S`.
2. Second half: no other ceiling `x₂` can sneak below `x₁`.
-/
def lub {n} (S : Semiformula 1) (x₁ : Term n) : Semiformula n :=
  .and (ub S x₁)
  (.all (.imp
    (ub S (.bvar (Fin.last n : Fin (n + 1))))
    (.le (x₁.shift : Term (n + 1)) (.bvar (Fin.last n)))
  ))

/--
🏭 **The schema generator (`Semiformula 1 → Sentence`)**.

Feed it ANY 1-variable formula `S` (representing a describable set `{x | S(x)}`),
and it stamps out the FOL sentence:
> "If `S` is nonempty AND has a ceiling, then `S` has a lowest ceiling."

Remember: FOL itself has NO way to write `∀ S` over formulas —
this function lives one level UP in Lean's meta-language!
-/
def completenessAxiom (S : Semiformula 1) : Sentence :=
  -- ∃ x, S(x)
  let nonempty : Sentence := .ex (.app S (.bvar 0))

  -- ∃ b, ∀ x, (S(x) → x ≤ b)
  let bounded : Sentence := .ex (ub S (.bvar 0))

  -- ∃ α, (UB(S, α) ∧ ∀ c, UB(S, c) → α ≤ c)
  let hasLub : Sentence := .ex (lub S (.bvar 0))

  -- (nonempty ∧ bounded) → hasLub
  -- nonempty, bounded ⊢ hasLub
  -- ∃ x, S(x) ∧ ∃ b, UB(S, b)  →  ∃ α, LUB(S, α)
  .imp (.and nonempty bounded) hasLub

/--
♾️ **The infinite axiom schema**: the set of ALL sentences stamped out by `completenessAxiom`,
written in the exact same expression-style set comprehension as `CPL`, `LEM`, and `Peirce` in
`Cslib/Logics/Propositional/Defs.lean`.
-/
abbrev DedekindCompletenessScheme : Set Sentence :=
  -- {completenessAxiom S | S : Semiformula 1}
  -- same as
  ⟨fun φ => ∃ S : Semiformula 1, completenessAxiom S = φ⟩
  -- Set.range completenessAxiom

/-- 🎟️ Every formula `S` produces a member of `DedekindCompletenessScheme`. -/
theorem mem_dedekindScheme (S : Semiformula 1) : completenessAxiom S ∈ DedekindCompletenessScheme :=
  ⟨S, rfl⟩

/--
✂️ **The `√2` cut**: `{x | x * x < 2}` written as a 1-variable FOL formula.
This is a concrete example of a describable subset we can feed into `completenessAxiom`.
-/
def sqrt2Cut : Semiformula 1 := .lt (.mul (.bvar 0) (.bvar 0)) .two

/-- 📄 One single axiom stamped out by the schema: "the `√2` cut has a supremum."

S = { x | x · x < 2 } -- numbers from -1.4 to 1.4. for ℚ is open, for ℝ is closed
(∃ x, x ∈ S) ∧ (∃ someUpperBound, UB(S, someUpperBound)) → ∃ leastUpperBound, LUB(S, leastUpperBound)

=>
(∃ x, x ∈ S) -- nonempty
∧ (∃ someUpperBound, ∀ x, S(x) → x ≤ someUpperBound) -- has some upper bound
→ ∃ leastUpperBound, UB(S, leastUpperBound) -- then also exists least upper bound
  ∧ ∀ allOtherSomeUpperBounds, UB(S, allOtherSomeUpperBounds) → leastUpperBound ≤ allOtherSomeUpperBounds
=>

(
  (∃ x, x · x < 2)
  ∧
  (∃ someUpperBound, ∀ x, x · x < 2 → x ≤ someUpperBound)
)
→
∃ leastUpperBound, (
  (∀ x, x · x < 2 → x ≤ leastUpperBound)
  ∧
  (∀ allOtherSomeUpperBounds, (∀ x, x · x < 2 → x ≤ allOtherSomeUpperBounds) → leastUpperBound ≤ allOtherSomeUpperBounds)
)
-/
def sqrt2Sentence : Sentence := completenessAxiom sqrt2Cut

/--
🏷️ **Model tag**: empty wrapper type so we can write `(Model ℝ)⇓φ` and `(Model ℚ)⇓φ`
using `cslib`'s `InferenceSystem` notation (`S⇓a`).
-/
structure Model (M : Type*) where

instance {M : Type*} [Zero M] [One M] [Add M] [Mul M] [LE M] [LT M]
    : InferenceSystem (Model M) Sentence where
  derivation φ := φ.eval (M := M) ![]

/-- 🔓 Helper lemma: unpacks `(Model M)⇓sqrt2Sentence` into plain everyday Lean math. -/
private lemma models_sqrt2_iff {M : Type*} [Zero M] [One M] [Add M] [Mul M] [LE M] [LT M] :
    (Model M)⇓sqrt2Sentence ↔
      ((∃ x : M, x * x < 1 + 1) ∧ (∃ x₁ : M, ∀ x₂ : M, x₂ * x₂ < 1 + 1 → x₂ ≤ x₁)) →
      ∃ α : M, (∀ x : M, x * x < 1 + 1 → x ≤ α) ∧
        (∀ y : M, (∀ x : M, x * x < 1 + 1 → x ≤ y) → α ≤ y) := by
  change Semiformula.eval (M := M) ![] sqrt2Sentence ↔ _
  simp [sqrt2Sentence, completenessAxiom, lub, ub, sqrt2Cut, Semiformula.eval, Term.eval,
    Term.two, Term.shift]

/--
✅ **`ℝ` passes the `√2` test**: real numbers have no gaps, so `sSup S` (= `√2`) exists!
Reuses the shared `reals_has_lub` proof from `CslibTests.DedekindCommon`.
-/
theorem reals_satisfy_sqrt2 : (Model ℝ)⇓sqrt2Sentence := by
  rw [models_sqrt2_iff]
  simp only [one_add_one_eq_two]
  intro ⟨hne, hbdd⟩
  exact reals_has_lub (S := {x : ℝ | x * x < 2}) hne hbdd

/--
❌ **`ℚ` fails the `√2` test**: no rational number can be the lowest ceiling of `{q | q² < 2}`!
Reuses the shared `rat_has_no_lub_bc_sqrt2_is_outside` proof from `CslibTests.DedekindCommon`.
-/
theorem rationals_refute_sqrt2 : ¬ (Model ℚ)⇓sqrt2Sentence := by
  rw [models_sqrt2_iff]
  simp only [one_add_one_eq_two]
  intro h
  rcases rat_has_no_lub_bc_sqrt2_is_outside with ⟨hne, hbdd, hno⟩
  rcases h ⟨hne, hbdd⟩ with ⟨α, hα, hleast⟩
  rcases hno α hα with ⟨y, hy, hy_lt⟩
  have hy_le : α ≤ y := hleast y hy
  linarith

end Cslib.Logic.DedekindExample.FOL
