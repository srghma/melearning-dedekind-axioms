module

public import Cslib.Foundations.Logic.Operators
public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import CslibDedekindExample.DedekindCommon

/-!
# 👑 Dedekind Completeness in Second-Order Logic (the `cslib` way)

In **Second-Order Logic (SOL)**, we add one superpower: `∀² S` —
"for every subset `S`!"

Now Dedekind completeness is **ONE single sentence** (`completeness`),
no factory function and no infinite list of axioms needed!
-/

@[expose] public section

namespace Cslib.Logic.DedekindExample.SOL

open Cslib.Logic
open scoped Cslib.Logic.InferenceSystem

/--
📝 **A monadic SOL formula (`Semiformula N n`)** with:
- `N` open **set** variable slots (`S`)
- `n` open **number** variable slots (`x`)
-/
inductive Semiformula : ℕ → ℕ → Type where
  -- 📏 1st-Order Relation: `a ≤ b`
  | le  {N n} (a b : Term n) : Semiformula N n

  -- 🧺 Membership: `t ∈ S` ("Number `t` belongs to set variable `S`")
  | mem {N n} (t : Term n) (S : Fin N) : Semiformula N n

  -- 🤝 Propositional Connectives
  | and {N n} (p q : Semiformula N n) : Semiformula N n     -- `p ∧ q`
  | imp {N n} (p q : Semiformula N n) : Semiformula N n     -- `p → q`

  -- 🌍 1st-Order Quantifiers (over numbers):
  | all {N n} (p : Semiformula N (n + 1)) : Semiformula N n -- `∀ x ∈ M, p` ("For all numbers x, p is true")
  | ex  {N n} (p : Semiformula N (n + 1)) : Semiformula N n -- `∃ x ∈ M, p` ("There exists a number x where p is true")

  -- 👑 2nd-Order Quantifier (over sets):
  | allSet {N n} (p : Semiformula (N + 1) n) : Semiformula N n -- `∀ S ⊆ M, p` ("For all sets S, p is true"). The `M` is what You will pass in `Semiformula.eval` function

-- A complete closed sentence (0 set variables, 0 number variables open)
def every_set_containing_zero_is_nonempty : Semiformula 0 0 :=
  .allSet (                -- 1. "∀ S ⊆ M,"       (Context becomes N=1, n=0)
    .imp                   -- 2. "If ... then ..."
      (.mem .zero 0)       -- 3.   "0 ∈ S₀"
      (.ex                 -- 4.   "∃ x,"         (Context becomes N=1, n=1)
        (.mem (.bvar 0) 0) -- 5.     "x₀ ∈ S₀"
      )
  )

/-
Example:
-- Context:
-- N = 1 (we have 1 set variable: S₀)
-- n = 1 (we have 1 number variable: x₀)
def x_plus_one_in_S : Semiformula 1 1 :=
  .mem (.add (.bvar 0) .one) 0

when evaluated -  the `+ 1` will be passed down when `.eval` func is used

`| .mem t S => (t.eval ρ_num) ∈ (ρ_set S)` - `ρ_num` will be called first
-/

/-- 🔒 A closed SOL sentence: `0` open set slots and `0` open number slots. -/
abbrev Sentence := Semiformula 0 0

instance {N n} : HasAnd (Semiformula N n) := ⟨.and⟩
instance {N n} : HasImp (Semiformula N n) := ⟨.imp⟩

/-- 🧠 **Truth checker (`eval`)** parameterized by `𝓢 : Set (Set M)`. -/
def Semiformula.eval {M : Type*} [Zero M] [One M] [Add M] [Mul M] [LE M]
    (𝓢 : Set (Set M)) {N n : ℕ}
    (ρS : Fin N → Set M) (ρ : Fin n → M) : Semiformula N n → Prop
  | .le a b => a.eval ρ ≤ b.eval ρ
  | .mem t S => t.eval ρ ∈ ρS S
  | .and p q => p.eval 𝓢 ρS ρ ∧ q.eval 𝓢 ρS ρ
  | .imp p q => p.eval 𝓢 ρS ρ → q.eval 𝓢 ρS ρ
  | .all p => ∀ x : M, p.eval 𝓢 ρS (Fin.snoc ρ x)
  | .ex  p => ∃ x : M, p.eval 𝓢 ρS (Fin.snoc ρ x)
  | .allSet p => ∀ S ∈ 𝓢, p.eval 𝓢 (Fin.snoc ρS S) ρ

/-- 🚧 **Upper Bound `UB(S, x₁)`**: "`x₁` is a ceiling for every element of `S`." -/
def ub {N n} (S : Fin N) (x₁ : Term n) : Semiformula N n :=
  .all (.imp (.mem (.bvar (Fin.last n)) S) (.le (.bvar (Fin.last n)) x₁.shift))

/-- 🏆 **Least Upper Bound `LUB(S, x₁)`**: "`x₁` is the LOWEST possible ceiling for `S`." -/
def lub {N n} (S : Fin N) (x₁ : Term n) : Semiformula N n :=
  .and (ub S x₁)
    (.all (.imp (ub S (.bvar (Fin.last n))) (.le x₁.shift (.bvar (Fin.last n)))))

/-- 👑 **Dedekind completeness as ONE single SOL sentence!** -/
def completeness : Sentence :=
  .allSet <|
    let S : Fin 1 := 0
    let nonempty : Semiformula 1 0 := .ex (.mem (.bvar 0) S)
    let bounded  : Semiformula 1 0 := .ex (ub S (.bvar 0))
    let hasLub   : Semiformula 1 0 := .ex (lub S (.bvar 0))
    .imp (.and nonempty bounded) hasLub

/-- 📚 The entire second-order theory is just a **1-element set** `{completeness}`! -/
abbrev CompletenessTheory : Set Sentence := {completeness}

/-- 🏷️ **Henkin model tag**: `𝓢 = Set.univ` is full SOL; smaller `𝓢` is Henkin semantics. -/
structure Model {M : Type*} (𝓢 : Set (Set M)) where

instance {M : Type*} [Zero M] [One M] [Add M] [Mul M] [LE M] {𝓢 : Set (Set M)} :
    InferenceSystem (Model 𝓢) Sentence where
  derivation φ := φ.eval (M := M) 𝓢 ![] ![]

/-- 🔓 Helper lemma: unpacks `(Model 𝓢)⇓completeness` into plain everyday Lean math. -/
private lemma models_completeness_iff {M : Type*} [Zero M] [One M] [Add M] [Mul M] [LE M]
    {𝓢 : Set (Set M)} :
    (Model 𝓢)⇓completeness ↔
      ∀ S ∈ 𝓢,
        ((∃ x : M, x ∈ S) ∧ (∃ x₁ : M, ∀ x₂ : M, x₂ ∈ S → x₂ ≤ x₁)) →
        ∃ α : M, (∀ x : M, x ∈ S → x ≤ α) ∧
          (∀ y : M, (∀ x : M, x ∈ S → x ≤ y) → α ≤ y) := by
  change Semiformula.eval (M := M) 𝓢 ![] ![] completeness ↔ _
  simp [completeness, lub, ub, Semiformula.eval, Term.eval, Term.shift]

/-- ✅ **Full SOL on `ℝ`** (reuses `reals_has_lub`). -/
theorem reals_model_completeness : (Model (Set.univ : Set (Set ℝ)))⇓completeness := by
  rw [models_completeness_iff]
  intro S _hS ⟨hne, hbdd⟩
  exact reals_has_lub hne hbdd

/-- ❌ **Full SOL on `ℚ`** (reuses `rat_has_no_lub_bc_sqrt2_is_outside`). -/
theorem rationals_refute_completeness : ¬ (Model (Set.univ : Set (Set ℚ)))⇓completeness := by
  rw [models_completeness_iff]
  intro h
  rcases rat_has_no_lub_bc_sqrt2_is_outside with ⟨hne, hbdd, hno⟩
  rcases h {q : ℚ | q * q < 2} trivial ⟨hne, hbdd⟩ with ⟨α, hα, hleast⟩
  rcases hno α hα with ⟨y, hy, hy_lt⟩
  have hy_le : α ≤ y := hleast y hy
  linarith

/--
🎭 **Henkin twist on `ℚ`**: if we shrink `𝓢` to ONLY singletons `{a}`,
then even `ℚ` satisfies `completeness`! (Because `{a}` always has supremum `a`.)
-/
theorem rationals_singletons_model_completeness :
    (Model ({S : Set ℚ | ∃ a : ℚ, S = {a}} : Set (Set ℚ)))⇓completeness := by
  rw [models_completeness_iff]
  rintro S ⟨a, rfl⟩ _
  exact ⟨a, fun x hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; exact le_rfl,
    fun y hy => hy a (Set.mem_singleton_self a)⟩

end Cslib.Logic.DedekindExample.SOL
