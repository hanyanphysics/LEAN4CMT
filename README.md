# LEAN4CMT

LEAN4CMT is a Lean 4 formalization project for a finite-dimensional toy
Lieb-Schultz-Mattis (LSM) obstruction.

The current repository focuses on a deliberately small theorem: in a finite
periodic chain, a nonzero translation-invariant product state cannot be
symmetric under a projective on-site symmetry whose cocycle is nontrivial.  The
repository contains both a local-factor version and a tensor-level version for
complex local state spaces.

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
- Tensor contraction maps that extract one local factor from a pure tensor.
- A reusable pure-tensor proportionality lemma: equality against a nonzero
  reference pure tensor forces each factor to be a nonzero scalar multiple of
  the reference factor.
- A proved tensor-level bridge from global tensor symmetry to a common local
  eigenvector.
- A proved cohomological lemma: a common eigenvector makes the cocycle a
  coboundary.
- A proved tensor-level toy LSM obstruction under `¬ ρ.CoboundaryCocycle`.

The latest checked build completed successfully:

```bash
lake build
```

The Lean files are intended to build without `axiom`, `admit`, or `sorry`.

## Main Theorems

The local theorem is in `LSM/LSM/ToyLSM.lean`:

```lean
theorem toy_lsm (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ ψ : ProductState L H, ψ.Nonzero ∧ TranslationInvariant ψ ∧ Symmetric ρ ψ
```

In words:

If the local projective cocycle is pointwise nontrivial, then there is no
nonzero product state that is simultaneously translation invariant and locally
symmetric at every site.

This is a local-factor toy theorem.  The stronger physical statement should
replace `Symmetric ρ ψ` with tensor-level/global symmetry.

The tensor-level theorem is in `LSM/LSM/GlobalToyLSM.lean`:

```lean
theorem toy_lsm_global
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor
```

In words: if the projective cocycle is cohomologically nontrivial, then no
nonzero translation-invariant product state is fixed by the global
tensor-product symmetry action.

There is also a physics-facing wrapper using the finite-dimensional
Hilbert-space bundle:

```lean
theorem toy_lsm_global_finiteHilbert
    [FiniteHilbertSpace H]
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor
```

## Repository Layout

```text
LSM.lean
LSM/
  Basic/
    FiniteHilbert.lean
    Translation.lean
    TensorProduct.lean
    TensorContraction.lean
    Symmetry.lean
  SpinChain/
    ProductStates.lean
  Cohomology/
    ProjectiveRep.lean
  LSM/
    ToyLSM.lean
    GlobalToyLSM.lean
docs/
  BUILD_AND_USAGE.md
  MATHEMATICAL_OVERVIEW.md
  CODE_WALKTHROUGH.md
  PROOF_STATUS_AND_ROADMAP.md
conversation-GPT-Codex/
  1-leanLSM_stuck_point.md
  2-codex-answer.md
  3-project-status-and-next-target.md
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

The tensor-algebra bridge is now proved:

```lean
theorem tensor_symmetric_product_state_gives_common_eigenvector
    (ρ : ProjectiveRep G H) :
    TensorProductEigenvectorBridge (L := L) ρ
```

The next major task is interface cleanup: decide whether `ProjectiveRep` should
use linear equivalences and unit-valued cocycles instead of arbitrary linear
maps and complex scalars.
