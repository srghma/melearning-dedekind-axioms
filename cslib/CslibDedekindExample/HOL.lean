module

public import Cslib.Foundations.Logic.Operators
public import Cslib.Foundations.Logic.InferenceSystem.Defs

@[expose] public section

namespace Cslib.Logic.DedekindExample.SOL

open Cslib.Logic
open scoped Cslib.Logic.InferenceSystem

inductive HOLType where
  | ind  : HOLType                        -- ι : Individuals (numbers like ℝ or ℕ)
  | prop : HOLType                        -- ο : Truth values (True / False)
  | fn   : HOLType → HOLType → HOLType    -- α → β : Functions
/-- In HOL, formulas and terms are the same thing:
    A formula is just a `Term ctx .prop`! -/

inductive Term : List HOLType → HOLType → Type where
  -- 🏷️ Variables of ANY type (numbers, sets, sets of sets...)
  | var {τ : HOLType} (i : Fin ctx.length) : Term ctx τ

  -- 🔢 A constant number (e.g. 0)
  | zero {ctx : List HOLType} : Term ctx .ind

  -- 🧩 Function Application: f(x)
  -- This REPLACES `mem`, `memSet`, and arithmetic!
  -- If `S : ind → prop` and `x : ind`, then `app S x` means `x ∈ S`!
  | app {α β} (f : Term ctx (.fn α β)) (arg : Term ctx α) : Term ctx β

  -- 람 Lambda Abstraction: λ (x : α), body
  -- This is how you BUILD sets! E.g. { x | x < 2 } is just (λ x, x < 2)
  | lam {α β} (body : Term (α :: ctx) β) : Term ctx (.fn α β)

  -- ➡️ Implication: p → q
  | imp (p q : Term ctx .prop) : Term ctx .prop

  -- 👑 ONE universal quantifier for ALL orders!
  -- If α = ind, it's ∀ x (1st-order)
  -- If α = ind → prop, it's ∀ S (2nd-order)
  -- If α = (ind → prop) → prop, it's ∀ 𝓕 (3rd-order)
  | all (α : HOLType) (body : Term (α :: ctx) .prop) : Term ctx .prop

-- ====================================================================
-- A closed formula in HOL: ∀ S ⊆ M, (0 ∈ S → 0 ∈ S)
-- ====================================================================
def example_hol : Term [] .prop :=
  -- ∀ (S : ind → prop),
  .all (.fn .ind .prop) (
    .imp
      -- S(0)  (meaning: 0 ∈ S)
      (.app (.var ⟨0, by decide⟩) .zero)
      -- S(0)  (meaning: 0 ∈ S)
      (.app (.var ⟨0, by decide⟩) .zero)
  )
