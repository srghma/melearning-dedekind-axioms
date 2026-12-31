module

import Aesop
public import Foundation.SecondOrder.Arithmetic.Z2
public import Foundation.SecondOrder.Tarski.Basic
public import DedekindExample.Common

@[expose] public section

/-!
# 👑 Dedekind Completeness in Second-Order Logic (Foundation-style)

In monadic Second-Order Logic (SOL), we have the superpower `∀² S`,
which ranges directly over **subsets** (`S ⊆ M`)!

Therefore, unlike FOL (`DedekindFOL.lean`), Dedekind completeness is
**ONE single sentence** (`SecondOrder.Sentence ℒₒᵣ`) — no schema generator needed!

Key Foundation symbols:
* `S“...”` — Foundation's second-order formula quotation macro.
* `Tarski.Struc L` stores `sets : Set (Set Dom)` — **Henkin semantics**:
  - `sets := Set.univ` → **full SOL** (every subset in existence).
  - smaller `sets` → **Henkin semantics** (only subsets from that smaller menu).
-/

namespace DedekindSOL

open FFL FFL.FirstOrder FFL.SecondOrder

/-! ### 1. The single SOL axiom (mirroring `Z2.induction`) -/

/-- UB as a predicate over 1 SO variable (`#0` on the right of `∈`)
and 1 FO variable (`#0` at depth 0 / `#1` under `∀¹`). -/
def ubPred : SecondOrder.Semiformula ℒₒᵣ Empty Empty 1 1 :=
  S“∀¹ #0 ∈ #0 → #0 ≤ #1”

/-- LUB as a predicate over 1 SO variable (`#0` on the right of `∈`)
and 1 FO variable (`#0` at depth 0 / `#1` under `∀¹`). -/
def lubPred : SecondOrder.Semiformula ℒₒᵣ Empty Empty 1 1 :=
  let ub := ubPred
  S“(!ub #0) ∧ (∀¹ !ub #0 → #1 ≤ #0)”

/--
👑 **Dedekind completeness as ONE single SOL sentence!**
Read it straight off the blackboard:
* `∀² S` — for every allowed subset `S`
* `∃ x, x ∈ S` — `S ≠ ∅`
* `∃ x₁, UB(S, x₁)` — `S` has a ceiling
* `∃ x₂, LUB(S, x₂)` — `S` has a lowest ceiling
-/
def completeness : SecondOrder.Sentence ℒₒᵣ :=
  let ub := ubPred
  let lub := lubPred
  S“∀² S, ((∃ x, x ∈ S) ∧ (∃ x₁, !ub x₁)) → ∃ x₂, !lub x₂”

/-- 📚 The second-order theory is just a **1-element set** `{completeness}`! -/
def CompletenessTheory : SecondOrder.Theory ℒₒᵣ := {completeness}

/-- 🔓 Helper lemma: unpacks `𝓢↓[ℒₒᵣ] ⊧ completeness` into plain Lean math. -/
private lemma models_completeness_iff {M : Type*} [Nonempty M]
    [Zero M] [One M] [Add M] [Mul M] [PartialOrder M]
    {𝓢 : Set (Set M)} :
    𝓢↓[ℒₒᵣ] ⊧ completeness ↔
      ∀ S ∈ 𝓢,
        ((∃ x : M, x ∈ S) ∧ (∃ x₁ : M, ∀ x₂ : M, x₂ ∈ S → x₂ ≤ x₁)) →
        ∃ x₂ : M, (∀ x₃ : M, x₃ ∈ S → x₃ ≤ x₂) ∧
          (∀ y : M, (∀ x₃ : M, x₃ ∈ S → x₃ ≤ y) → x₂ ≤ y) := by
  have hsub : (ubPred/[#0] : SecondOrder.Semiformula ℒₒᵣ Empty Empty 1 2) =
      S“∀¹ #0 ∈ #0 → #0 ≤ #1” := by
    change SecondOrder.Semiformula.rewAux (Rew.subst ![#0]) ubPred = _
    simp [ubPred, SecondOrder.Semiformula.rewAux, LogicalConnective.DeMorgan.imply,
      Matrix.comp_vecCons'', (show (Rew.subst ![#0] : Rew ℒₒᵣ Empty 1 Empty 2).q #0 = #0 from rfl),
      (show (Rew.subst ![#0] : Rew ℒₒᵣ Empty 1 Empty 2).q #1 = #1 from rfl)]
    rfl
  rw [completeness, SecondOrder.models_iff]
  change SecondOrder.Semiformula.EvalAux 𝓢 Empty.elim Empty.elim ![] ![] _ ↔ _
  simp only [lubPred, LogicalConnective.DeMorgan.imply,
    SecondOrder.Semiformula.EvalAux, SecondOrder.Semiformula.EvalAux_neg,
    or_iff_not_imp_left]
  rw [hsub]
  simp [ubPred, LogicalConnective.DeMorgan.imply,
    SecondOrder.Semiformula.EvalAux, SecondOrder.Semiformula.EvalAux_neg,
    or_iff_not_imp_left, Semiterm.val_bvar,
    show ∀ a b : M, (¬a = b → a < b) ↔ a ≤ b from
      fun _ _ => or_iff_not_imp_left.symm.trans le_iff_eq_or_lt.symm]

/-! ### 2. Full SOL semantics: `ℝ` models `completeness` -/

/-- ✅ **Full SOL on `ℝ`**: even quantifying over ALL subsets `Set.univ`, `ℝ` has no gaps! -/
theorem reals_model_completeness :
    (Set.univ : Set (Set ℝ))↓[ℒₒᵣ] ⊧ completeness := by
  rw [models_completeness_iff]
  intro S _hS ⟨hne, hbdd⟩
  exact DedekindCommon.reals_has_lub hne hbdd

/-! ### 3. Full SOL semantics: `ℚ` refutes `completeness` -/

/--
❌ **Full SOL on `ℚ`**: reuses `DedekindCommon.rat_has_no_lub_bc_sqrt2_is_outside`
on `S = {q : ℚ | q² < 2}`.
-/
theorem rationals_refute_completeness :
    ¬ ((Set.univ : Set (Set ℚ))↓[ℒₒᵣ] ⊧ completeness) := by
  rw [models_completeness_iff]
  push Not
  rcases DedekindCommon.rat_has_no_lub_bc_sqrt2_is_outside with ⟨hne, hbdd, hno⟩
  exact ⟨{q : ℚ | q * q < 2}, trivial, ⟨hne, hbdd⟩, hno⟩

/-! ### 4. Bonus: Henkin semantics (why `Tarski.Struc` stores `sets : Set (Set Dom)`) -/

/--
🎭 **Henkin twist on `ℚ`**: if we shrink `𝓢` to ONLY singleton sets `{a}`,
even `ℚ` satisfies `completeness`! (Because `{a}` always has supremum `a`.)
-/
theorem rationals_singletons_model_completeness :
    ({S : Set ℚ | ∃ a : ℚ, S = {a}} : Set (Set ℚ))↓[ℒₒᵣ] ⊧ completeness := by
  rw [models_completeness_iff]
  rintro S ⟨a, rfl⟩ _
  exact ⟨a, fun _ hx => (Set.mem_singleton_iff.mp hx).le,
    fun _ hy => hy a (Set.mem_singleton a)⟩

end DedekindSOL
