# LEAN4CMT

LEAN4CMT is a Lean 4 formalization project for a finite-dimensional toy
Lieb-Schultz-Mattis (LSM) obstruction.

The current repository focuses on a deliberately small theorem: in a finite
periodic chain, a nonzero translation-invariant product state cannot be locally
symmetric under a projective on-site symmetry whose cocycle is nontrivial.

The project is intentionally finite-dimensional.  It avoids infinite Hilbert
spaces, spectral theory, thermodynamic limits, and analytic gap assumptions.
The goal is to isolate the algebraic obstruction first, then extend it toward a
more physical tensor-level LSM statement.

## Current Status

The repository currently contains:

- A Lake project using Mathlib.
- A finite cyclic translation model on `Fin L`.
- A finite tensor-product chain model using `PiTensorProduct`.
- Product states and translation invariance for finite chains.
- A minimal projective-representation interface.
- Local and tensor-level symmetry definitions.
- A proved local toy LSM obstruction.
- A proved cohomological lemma: a common eigenvector makes the cocycle a
  coboundary.

The latest checked build completed successfully:

```bash
lake build
```

The Lean files are intended to build without `axiom`, `admit`, or `sorry`.

## Main Theorem

The current main theorem is in `LSM/LSM/ToyLSM.lean`:

```lean
theorem toy_lsm (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ ψ : ProductState L H, ψ.Nonzero ∧ TranslationInvariant ψ ∧ Symmetric ρ ψ
```

In words:

If the local projective cocycle is pointwise nontrivial, then there is no
nonzero product state that is simultaneously translation invariant and locally
symmetric at every site.

This is a local-factor toy theorem.  The stronger physical statement should
replace `Symmetric ρ ψ` with tensor-level/global symmetry.  That extension
is not complete yet; see `docs/PROOF_STATUS_AND_ROADMAP.md`.

## Repository Layout

```text
LSM.lean
LSM/
  Basic/
    FiniteHilbert.lean
    Translation.lean
    TensorProduct.lean
    Symmetry.lean
  SpinChain/
    ProductStates.lean
  Cohomology/
    ProjectiveRep.lean
  LSM/
    ToyLSM.lean
docs/
  BUILD_AND_USAGE.md
  MATHEMATICAL_OVERVIEW.md
  CODE_WALKTHROUGH.md
  PROOF_STATUS_AND_ROADMAP.md
conversation-GPT-Codex/
  1-leanLSM_stuck_point.md
  2-codex-answer.md
lakefile.toml
lean-toolchain
lake-manifest.json
```

## Documentation

- `docs/BUILD_AND_USAGE.md`: how to install Lean, fetch dependencies, and
  build the project.
- `docs/MATHEMATICAL_OVERVIEW.md`: the mathematical goal and the simplified
  toy theorem.
- `docs/CODE_WALKTHROUGH.md`: file-by-file explanation of the Lean code.
- `docs/PROOF_STATUS_AND_ROADMAP.md`: what is proved, what remains, and the
  next theorem to formalize.

## Quick Start

Install Lean through `elan`, then from the repository root run:

```bash
lake update
lake build
```

If `lake` is not on your shell path, use:

```bash
~/.elan/bin/lake build
```

## Design Principles

- Keep the first milestone finite-dimensional.
- Use Mathlib structures instead of defining custom algebra.
- Prove small reusable lemmas before attempting the full physical theorem.
- Distinguish local-factor symmetry from tensor-level/global symmetry.
- Treat cohomological triviality as coboundary, not merely pointwise equality
  of the cocycle with `1`.

## Next Major Task

The next major theorem is the tensor-algebra bridge:

```lean
TensorSymmetric ρ ψ.tensor
  → ∃ φ : H, ρ.CommonEigenvector φ
```

under suitable assumptions that `ψ` is a nonzero translation-invariant
product state.

This is the hard step needed for the global product-state obstruction.
