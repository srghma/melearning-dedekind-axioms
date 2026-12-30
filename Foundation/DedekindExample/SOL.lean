module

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

/--
👑 **Dedekind completeness as ONE single SOL sentence!**
Read it straight off the blackboard:
* `∀² S` — for every allowed subset `S`
* `∃ x, x ∈ S` — `S ≠ ∅`
* `∃ x₁, ∀ x₂, x₂ ∈ S → x₂ ≤ x₁` — `S` has a ceiling
* `∃ x₂, LUB(S, x₂)` — `S` has a lowest ceiling
-/
def completeness : SecondOrder.Sentence ℒₒᵣ :=
  S“∀² S, ((∃ x, x ∈ S) ∧ (∃ x₁, ∀ x₂, x₂ ∈ S → x₂ ≤ x₁)) →
          ∃ x₂, (∀ x₃, x₃ ∈ S → x₃ ≤ x₂) ∧ (∀ y, (∀ x₃, x₃ ∈ S → x₃ ≤ y) → x₂ ≤ y)”

/-- 📚 The second-order theory is just a **1-element set** `{completeness}`! -/
def CompletenessTheory : SecondOrder.Theory ℒₒᵣ := {completeness}

/-- 🔓 Helper lemma: unpacks `𝓢↓[ℒₒᵣ] ⊧ completeness` into plain Lean math. -/
private lemma models_completeness_iff {M : Type*} [Nonempty M]
    [Zero M] [One M] [Add M] [Mul M] [LT M]
    {𝓢 : Set (Set M)} :
    𝓢↓[ℒₒᵣ] ⊧ completeness ↔
      ∀ S ∈ 𝓢,
        ((∃ x : M, x ∈ S) ∧ (∃ x₁ : M, ∀ x₂ : M, x₂ ∈ S → (x₂ = x₁ ∨ x₂ < x₁))) →
        ∃ x₂ : M, (∀ x₃ : M, x₃ ∈ S → (x₃ = x₂ ∨ x₃ < x₂)) ∧
          (∀ y : M, (∀ x₃ : M, x₃ ∈ S → (x₃ = y ∨ x₃ < y)) → (x₂ = y ∨ x₂ < y)) := by
  rw [completeness, SecondOrder.models_iff]
  change SecondOrder.Semiformula.EvalAux 𝓢 Empty.elim Empty.elim ![] ![] _ ↔ _
  simp only [LogicalConnective.DeMorgan.imply, SecondOrder.Semiformula.EvalAux,
    SecondOrder.Semiformula.EvalAux_neg, or_iff_not_imp_left]
  simp [Semiterm.val_bvar]

/-! ### 2. Full SOL semantics: `ℝ` models `completeness` -/

/-- ✅ **Full SOL on `ℝ`**: even quantifying over ALL subsets `Set.univ`, `ℝ` has no gaps! -/
theorem reals_model_completeness :
    (Set.univ : Set (Set ℝ))↓[ℒₒᵣ] ⊧ completeness := by
  rw [models_completeness_iff]
  intro S _hS ⟨hne, hbdd⟩
  have hbdd' : ∃ x₁ : ℝ, ∀ x ∈ S, x ≤ x₁ :=
    let ⟨x₁, hx₁⟩ := hbdd
    ⟨x₁, fun x hx => by simpa [← le_iff_eq_or_lt] using hx₁ x hx⟩
  rcases DedekindCommon.reals_has_lub hne hbdd' with ⟨α, hα, hleast⟩
  refine ⟨α, ?_, ?_⟩
  · intro x hx
    simpa [le_iff_eq_or_lt] using hα x hx
  · intro y hy
    have hy' : ∀ x ∈ S, x ≤ y := fun x hx => by
      simpa [← le_iff_eq_or_lt] using hy x hx
    simpa [le_iff_eq_or_lt] using hleast y hy'

/-! ### 3. Full SOL semantics: `ℚ` refutes `completeness` -/

/-- ❌ **Full SOL on `ℚ`**: reuses `DedekindCommon.sqrt2_rat_no_lub` on `S = {q : ℚ | q² < 2}`. -/
theorem rationals_refute_completeness :
    ¬ ((Set.univ : Set (Set ℚ))↓[ℒₒᵣ] ⊧ completeness) := by
  rw [models_completeness_iff]
  push Not
  rcases DedekindCommon.sqrt2_rat_no_lub with ⟨hne, hbdd, hno⟩
  refine ⟨{q : ℚ | q * q < 2}, trivial,
    ⟨hne, let ⟨x₁, hx₁⟩ := hbdd; ⟨x₁, fun q hq => by
      simpa [le_iff_eq_or_lt] using hx₁ q hq⟩⟩, ?_⟩
  intro α hα
  rcases hno α (fun q hq => by simpa [← le_iff_eq_or_lt] using hα q hq) with ⟨y, hy, hlt⟩
  exact ⟨y, fun q hq => by simpa [le_iff_eq_or_lt] using hy q hq,
    ⟨ne_of_gt hlt, le_of_lt hlt⟩⟩

/-! ### 4. Bonus: Henkin semantics (why `Tarski.Struc` stores `sets : Set (Set Dom)`) -/

/--
🎭 **Henkin twist on `ℚ`**: if we shrink `𝓢` to ONLY singleton sets `{a}`,
even `ℚ` satisfies `completeness`! (Because `{a}` always has supremum `a`.)
-/
theorem rationals_singletons_model_completeness :
    ({S : Set ℚ | ∃ a : ℚ, S = {a}} : Set (Set ℚ))↓[ℒₒᵣ] ⊧ completeness := by
  rw [models_completeness_iff]
  rintro S ⟨a, rfl⟩ _
  refine ⟨a, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    left; rfl
  · intro y hy
    exact hy a (Set.mem_singleton a)

end DedekindSOL
