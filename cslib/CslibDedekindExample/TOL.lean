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
Third-Order Logic (TOL) formula:
- `K`: Number of 3rd-order variables (Families of sets: 𝓕 ⊆ 𝒫(M))
- `N`: Number of 2nd-order variables (Sets of numbers:   S ⊆ M)
- `n`: Number of 1st-order variables (Numbers:          x ∈ M)
-/
inductive Semiformula : ℕ → ℕ → ℕ → Type where
  -- 📏 Level 1 relation: a ≤ b
  | le {K N n} (a b : Term n) : Semiformula K N n

  -- 🧺 Level 1-into-2 membership: number `t` is in set `S` (t ∈ S)
  | mem {K N n} (t : Term n) (S : Fin N) : Semiformula K N n

  -- 📦 Level 2-into-3 membership: set `S` is in family `𝓕` (S ∈ 𝓕)
  | memSet {K N n} (S : Fin N) (F : Fin K) : Semiformula K N n

  -- 🤝 Standard connectives
  | and {K N n} (p q : Semiformula K N n) : Semiformula K N n
  | imp {K N n} (p q : Semiformula K N n) : Semiformula K N n

  -- 🌍 1st-Order Quantifiers: ∀ x ∈ M, p
  | all {K N n} (p : Semiformula K N (n + 1)) : Semiformula K N n
  | ex  {K N n} (p : Semiformula K N (n + 1)) : Semiformula K N n

  -- 👑 2nd-Order Quantifiers: ∀ S ⊆ M, p
  | allSet {K N n} (p : Semiformula K (N + 1) n) : Semiformula K N n
  | exSet  {K N n} (p : Semiformula K (N + 1) n) : Semiformula K N n

  -- 🏛️ 3rd-Order Quantifiers: ∀ 𝓕 ⊆ 𝒫(M), p  ("for all families of sets 𝓕")
  | allFamily {K N n} (p : Semiformula (K + 1) N n) : Semiformula K N n
  | exFamily  {K N n} (p : Semiformula (K + 1) N n) : Semiformula K N n
