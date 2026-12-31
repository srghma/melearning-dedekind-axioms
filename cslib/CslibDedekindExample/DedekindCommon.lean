module

public import Cslib.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# 🧱 Shared terms & math proofs for the `cslib`-style Dedekind completeness examples

1. The **Lego brick box** for ordered-ring terms (`0, 1, +, *, #i`).
2. The two **shared math facts** reused by both `DedekindFOL.lean` and `DedekindSOL.lean`:
   - ✅ `reals_has_lub`: every nonempty bounded-above subset of `ℝ` has a lowest ceiling.
   - ❌ `rat_has_no_lub_bc_sqrt2_is_outside`: `{q : ℚ | q * q < 2}` has NO rational lowest ceiling (`√2 ∉ ℚ`).
-/

@[expose] public section

namespace Cslib.Logic.DedekindExample

/-! ## 1. Shared term language -/

/--
🔢 **A number recipe (`Term n`)** with `n` available variable slots.

Instead of variable names like `x, y, z`, we use numbered slots `0, 1, ..., n-1`
(de Bruijn indices). Think of `#0` as "the first blank on the form".
-/
inductive Term (n : ℕ) where
  | bvar (i : Fin n)        -- 📍 Read the value stored in slot `i`
  | zero                    -- 0️⃣ The number `0`
  | one                     -- 1️⃣ The number `1`
  | add (a b : Term n)      -- ➕ Add two number recipes
  | mul (a b : Term n)      -- ✖️ Multiply two number recipes

/--
🧮 **Evaluate a term** by plugging real values (`ρ`) into every slot.

Example: if `ρ = ![3]`, then `add (bvar 0) one` evaluates to `3 + 1 = 4`.
-/
def Term.eval {M : Type*} [Zero M] [One M] [Add M] [Mul M] {n : ℕ}
    (ρ : Fin n → M) : Term n → M
  | .bvar i => ρ i
  | .zero => 0
  | .one => 1
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/--
📦 **Make room for one new variable (`shift`)**.

When you step inside a `∀ x, ...` or `∃ x, ...`, a brand-new slot is glued onto the END.
`shift` keeps every old slot pointing to the exact same value as before so nothing gets mixed up.
-/
def Term.shift {n : ℕ} : Term n → Term (n + 1)
  | .bvar i => .bvar i.castSucc
  | .zero => .zero
  | .one => .one
  | .add a b => .add a.shift b.shift
  | .mul a b => .mul a.shift b.shift

/-- 2️⃣ Shortcut for the number `2 = 1 + 1` (used to write `x * x < 2`). -/
abbrev Term.two {n : ℕ} : Term n := .add .one .one

/--
✅ **Sanity check for `shift`**: adding a new value `x` at the end of `ρ`
does NOT change what an already-shifted term evaluates to!
-/
@[simp]
lemma Term.eval_shift {M : Type*} [Zero M] [One M] [Add M] [Mul M] {n : ℕ}
    (ρ : Fin n → M) (x : M) (t : Term n) :
    t.shift.eval (Fin.snoc ρ x) = t.eval ρ := by
  induction t with
  | bvar i => simp [Term.shift, Term.eval, Fin.snoc_castSucc]
  | zero => rfl
  | one => rfl
  | add a b iha ihb => simp [Term.shift, Term.eval, iha, ihb]
  | mul a b iha ihb => simp [Term.shift, Term.eval, iha, ihb]

/-! ## 2. Shared mathematical proofs (`ℝ` complete, `ℚ` has a gap at `√2`) -/

/--
✅ **Completeness of `ℝ`**: if a set `S ⊆ ℝ` has at least one element and some ceiling `x₁`,
then `sSup S` is its lowest ceiling.
-/
theorem reals_has_lub {S : Set ℝ}
    (hne : ∃ x : ℝ, x ∈ S)
    (hbdd : ∃ x₁ : ℝ, ∀ x ∈ S, x ≤ x₁) :
    ∃ α : ℝ, (∀ x ∈ S, x ≤ α) ∧ (∀ y : ℝ, (∀ x ∈ S, x ≤ y) → α ≤ y) := by
  have hne' : S.Nonempty := hne
  have hbdd' : BddAbove S := hbdd
  have hα : IsLUB S (sSup S) := isLUB_csSup hne' hbdd'
  exact ⟨sSup S, fun x hx => hα.1 hx, fun y hy => hα.2 hy⟩

/--
❌ **Gap in `ℚ` at `√2`**: the set `{q : ℚ | q * q < 2}`
1. is nonempty (`0` is in it),
2. has a ceiling (`2` is bigger than every element),
3. yet has **NO** rational lowest ceiling `α`:
   - If `α² < 2`, nudge `α` UP by a tiny rational `ε` that still stays below `√2`.
   - If `α² > 2`, nudge `α` DOWN to `(α² + 2) / (2α)`, a strictly smaller ceiling.
   - `α² = 2` is impossible because `√2` is irrational!
-/
theorem rat_has_no_lub_bc_sqrt2_is_outside :
    (∃ x : ℚ, x * x < 2) ∧
    (∃ x₁ : ℚ, ∀ x : ℚ, x * x < 2 → x ≤ x₁) ∧
    ∀ α : ℚ, (∀ x : ℚ, x * x < 2 → x ≤ α) →
      ∃ y : ℚ, (∀ x : ℚ, x * x < 2 → x ≤ y) ∧ y < α := by
  refine ⟨⟨0, by norm_num⟩, ⟨2, fun x hx => by nlinarith⟩, ?_⟩
  intro α hα
  have hpos : 0 ≤ α := hα 0 (by norm_num)
  by_cases hlt : α * α < 2
  · -- ⬆️ `α² < 2`: pick a slightly bigger rational `α + ε` still satisfying `q² < 2`.
    let ε : ℚ := (2 - α * α) / (2 * (α + 1))
    have hε : 0 < ε := by positivity
    have hε_le : ε ≤ 1 := by
      dsimp [ε]
      rw [div_le_one (by linarith)]
      nlinarith
    have hq_sq : (α + ε) * (α + ε) < 2 := by
      nlinarith [mul_div_cancel₀ (2 - α * α) (ne_of_gt (show 0 < 2 * (α + 1) by linarith))]
    have : α + ε ≤ α := hα (α + ε) hq_sq
    linarith
  · -- `α² ≠ 2` (since `√2` is irrational), so `α² > 2`.
    have hne : α * α ≠ 2 := by
      intro heq
      apply irrational_sqrt_two
      refine ⟨α, ?_⟩
      have hcast : ((α : ℝ) * (α : ℝ)) = 2 := by exact_mod_cast heq
      have hnonneg : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hpos
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) hnonneg]
      linarith
    have hgt : 2 < α * α := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hα_pos : 0 < α := by
      by_contra h0
      have : α = 0 := le_antisymm (not_lt.mp h0) hpos
      subst this; norm_num at hgt
    -- ⬇️ `α² > 2`: one Newton step gives a strictly smaller rational ceiling `y`.
    let y : ℚ := (α * α + 2) / (2 * α)
    have hy_lt : y < α := by
      dsimp [y]
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hy_pos : 0 < y := by dsimp [y]; positivity
    have hy_sq : 2 < y * y := by
      dsimp [y]
      rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]
      nlinarith
    exact ⟨y, fun x hx => by nlinarith, hy_lt⟩

end Cslib.Logic.DedekindExample
