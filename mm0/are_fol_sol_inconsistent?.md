**No — both `dedekind_fol.mm0` and `dedekind_sol.mm0` are consistent.**

I checked every definition, axiom, and MM0 variable-dependency condition across `dedekind_common.mm0`, `dedekind_fol_prelude.mm0`, and `dedekind_sol_prelude.mm0`. You can verify consistency by exhibiting models where all axioms hold simultaneously.

### 1. Standard model: $(\mathbb{R}, \mathcal{P}(\mathbb{R}))$
Interpret:
- `wff` as classical booleans (`Prop` / `Bool`) with standard connectives (`an`, `or`, `iff`, `ex`, `ex2` all match their classical definitions)
- `num` as $\mathbb{R}$ with standard `0`, `1`, `2 = 1 + 1`, `+`, `*`, `=`, `<`, `<=`
- `set` (for SOL) as the **full powerset** $\mathcal{P}(\mathbb{R})$, with `es.` as $\in$

Every axiom holds in this model:
- **`dedekind_common.mm0`:**
  - `ax_1`, `ax_2`, `ax_3`, `ax_mp`: complete Łukasiewicz classical propositional logic.
  - `ax_gen`, `ax_4`, `ax_5`: valid first-order quantifier rules (since $\mathbb{R} \neq \emptyset$ and `p: wff` in `ax_5` cannot depend on `x`).
  - `ax_6`: valid because `a: num` cannot depend on `x` in MM0, so taking $x := a$ witnesses `E. x x = a`.
  - `ax_eq_refl`, `ax_eq_sym`, `ax_eq_mul`, `ax_eq_lt`: all true for equality, `*`, and `<` on $\mathbb{R}$.
- **`dedekind_fol.mm0`:**
  - `app x ph a` (`E. x (x = a /\ ph)`) has no variable capture because `a: num` cannot depend on `x`.
  - `ub_fol` and `lub_fol` use dummy variable `.x2`, so it is guaranteed distinct from `x`, `x1`, and any free variables of `ph`.
  - `ax_dedekind_fol`: true in $\mathbb{R}$ for **every** formula `ph` (even with extra free parameter variables), by Dedekind completeness of $\mathbb{R}$.
- **`dedekind_sol.mm0`:**
  - `ax_gen2`, `ax_42`, `ax_52`: valid since $\mathcal{P}(\mathbb{R}) \neq \emptyset$ and `p: wff` in `ax_52` cannot depend on `S`.
  - `ax_comp`: true in the full powerset $\mathcal{P}(\mathbb{R})$ even with arbitrary `num` and `set` parameters or higher-order quantifiers inside `ph` (impredicative comprehension holds in the full model).
  - `ax_dedekind_sol`: true because every nonempty bounded-above subset of $\mathbb{R}$ has a least upper bound in $\mathbb{R}$.

*(Even simpler: because `dedekind_common.mm0` doesn't yet assert ordered-field axioms, both theories also have a trivial 1-element model `num = {0}`, `set = 𝒫({0})`, `=` always true, `<` always false. The real point is that $(\mathbb{R}, \mathcal{P}(\mathbb{R}))$ keeps them consistent even **after** you add full ordered-field axioms.)*

### 2. Why the common paradox traps don't trigger
- **No Russell-style diagonalization in `ax_comp`:**
  `axiom ax_comp {S: set} {x: num} (ph: wff x)` forbids `S` from occurring free in `ph` (since `S` is a bound variable not listed in `ph`'s dependencies). Also, `el` has type `num -> set -> wff`, so `S es. S` is ill-sorted anyway.
- **No unintended variable capture in `ax_dedekind_fol` / `ax_dedekind_sol`:**
  In MM0, `{x x0 x1 x2: num}` (and `{S: set} {x0 x1 x2: num}`) are pairwise distinct bound variables, and `ph: wff x` cannot mention `x0`, `x1`, or `x2`.
- **Your new sort restrictions only make the syntax *more* constrained:**
  Adding `free` to `wff` and `pure` to `set` can only disallow dummy `wff` variables / term constructors returning `set`; they cannot make a consistent axiom set inconsistent.

So both specifications are completely consistent (and remain consistent alongside the full ordered field axioms of $\mathbb{R}$). Note that checking a model is separate from verifying the `.mmb` certificates — the proof checker only guarantees your theorems follow from the axioms, while the $(\mathbb{R}, \mathcal{P}(\mathbb{R}))$ model guarantees you can't derive `~p /\ p`.
