module

public import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# 🧱 Shared math proofs for `DedekindFOL.lean` and `DedekindSOL.lean`

Both FOL and SOL prove the exact same two mathematical facts:
1. ✅ In `ℝ`, every nonempty set with a ceiling has a lowest ceiling (`sSup S`).
2. ❌ In `ℚ`, the set `{q : ℚ | q * q < 2}` is nonempty and bounded above,
   but has NO lowest ceiling (because `√2 ∉ ℚ`).

Putting them here keeps both logic files short and focused on FOL vs. SOL!
-/

namespace DedekindCommon
/-!
# The 4 Types of "Ceilings" in Lean 4 / Mathlib

1. LUB / Supremum         : `IsLUB S α`
2. Maximum                : `IsGreatest S α`
3. Supremum without Max   : `IsLUB S α ∧ ¬ ∃ m, IsGreatest S m`
4. Limsup                 : `Filter.limsup u atTop`
-/

/--
✅ **Completeness of `ℝ`**: if a set `S ⊆ ℝ` has at least one element and some ceiling `x₁`,
then `sSup S` is its lowest ceiling.
-/
theorem reals_has_lub {S : Set ℝ}
    (hne : ∃ x : ℝ, x ∈ S) -- nonempty
    (hbdd : ∃ x₁ : ℝ, ∀ x ∈ S, x ≤ x₁) : -- bounded above
    ∃ α : ℝ, -- then exists α
    (∀ x ∈ S, x ≤ α) ∧  -- it is the ceiling
    (∀ y : ℝ, (∀ x ∈ S, x ≤ y) → α ≤ y) := by -- lowest ceiling
  have hne' : S.Nonempty := hne
  have hbdd' : BddAbove S := hbdd
  have hα : IsLUB S (sSup S) := isLUB_csSup hne' hbdd'
  exact ⟨sSup S, fun x hx => hα.1 hx, fun y hy => hα.2 hy⟩

/--
Plot twist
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
    have hε : 0 < ε := by
      have h1 : 0 < 2 - α * α := by linarith
      have h2 : 0 < 2 * (α + 1) := by linarith
      positivity
    have hq_sq : (α + ε) * (α + ε) < 2 := by
      have hε_le : ε ≤ 1 := by
        dsimp [ε]
        rw [div_le_one (by linarith)]
        nlinarith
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
      by_contra h
      have : α = 0 := le_antisymm (not_lt.mp h) hpos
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

end DedekindCommon
