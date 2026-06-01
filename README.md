# LEAN4CMT

LEAN4CMT is a Lean 4 formalization project for a finite-dimensional toy
Lieb-Schultz-Mattis (LSM) obstruction.

The current repository focuses on a deliberately small theorem: in a finite
periodic chain, a nonzero translation-invariant product state cannot be
symmetric under a projective on-site symmetry whose cocycle is nontrivial.  The
repository contains both a local-factor version and a tensor-level version for
complex local state spaces.  It also contains a finite-size anomaly
construction: a local anomalous symmetry-flux pair can be tensor-powered over
`L` sites, producing a finite-chain commutator phase `ω ^ L` and the associated
obstruction to a unique invariant state ray.  The current development also
connects a commuting pair in a projective representation to this anomaly
algebra.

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
- A projective-representation interface using invertible linear maps and
  unit-valued cocycles.
- Local and tensor-level symmetry definitions.
- A proved local toy LSM obstruction.
- Tensor contraction maps that extract one local factor from a pure tensor.
- A reusable pure-tensor proportionality lemma: equality against a nonzero
  reference pure tensor forces each factor to be a nonzero scalar multiple of
  the reference factor, with a specialized uniform-tensor form for nonempty
  chains.
- A proved tensor-level bridge from global tensor symmetry to a common local
  eigenvector.
- A proved cohomological lemma: a common eigenvector makes the cocycle a
  coboundary.
- A proved tensor-level toy LSM obstruction under `¬ ρ.CoboundaryCocycle`.
- A proved abstract finite-size anomaly obstruction under `ω ^ L ≠ 1`, plus
  the finite-order condition `orderOf ω ∤ L`.
- A concrete tensor-power construction: local `u v = ω v u` implies global
  `U V = ω ^ L V U` on `ChainHilbert L H`.
- A proved bridge from a unique invariant state line to the common-eigenvector
  hypothesis used by the finite-size anomaly obstruction.
- A proved bridge from a commuting projective symmetry pair to a local
  finite-size anomaly, with phase
  `cocycle g h * (cocycle h g)⁻¹`.
- A proved projective-symmetry version of the abstract finite-size LSM
  obstruction.
- A lightweight eigenspace bridge: if a symmetry operator commutes with a
  Hamiltonian operator, then it preserves every selected energy eigenspace.
- A projective finite-size LSM theorem whose symmetry assumptions are written
  as commutation with the Hamiltonian operator, rather than as manually assumed
  ground-sector preservation.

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

The abstract finite-size anomaly theorem is in `LSM/LSM/FiniteSizeAnomaly.lean`:

```lean
theorem no_common_eigenvector_of_power_phase_ne_one
    (left right : H ≃ₗ[ℂ] H) (ω : ℂˣ) (L : ℕ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        ((ω ^ L : ℂˣ) : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hωL : ω ^ L ≠ 1) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v
```

There is also a divisibility form:

```lean
theorem no_common_eigenvector_of_order_not_dvd :
    ¬ orderOf ω ∣ L →
    ¬ ∃ v : H, CommonEigenvectorFor left right v
```

In words: if the finite-size commutator phase is nontrivial, then even a
one-dimensional invariant state space is impossible, because such a state
would give a nonzero common eigenvector.

The concrete tensor-power construction is also in
`LSM/LSM/FiniteSizeAnomaly.lean`:

```lean
theorem tensorPowerOperator_commutation
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (ω : ℂ) • right.toLinearMap.comp left.toLinearMap) :
    (tensorPowerOperator (L := L) left).toLinearMap.comp
        (tensorPowerOperator (L := L) right).toLinearMap =
      ((ω ^ L : ℂˣ) : ℂ) •
        (tensorPowerOperator (L := L) right).toLinearMap.comp
          (tensorPowerOperator (L := L) left).toLinearMap
```

The packaged version is:

```lean
noncomputable def tensorPowerAnomaly
    {L : ℕ} (A : FiniteSizeAnomaly H) :
    FiniteSizeAnomaly (ChainHilbert L H)
```

The route-1 bridge from a unique invariant state line to the anomaly
obstruction is also proved:

```lean
theorem tensorPowerAnomaly_no_unique_invariant_state_line_of_order_not_dvd
    (hL : ¬ orderOf A.phase ∣ L) :
    ¬ ∃ (State : ChainHilbert L H → Prop) (Ψ : ChainHilbert L H),
      (tensorPowerAnomaly (L := L) A).UniqueInvariantStateLine State Ψ
```

Here `State` is an abstract predicate for the relevant one-dimensional sector,
for example a future ground-state subspace or symmetric ground-state sector.

The projective-representation-to-anomaly bridge is in
`LSM/LSM/ProjectiveToAnomaly.lean`.  A commuting pair of symmetry elements
`g`, `h` has projective commutator phase

```lean
CommutatorPhase ρ w = ρ.cocycle w.g w.h * (ρ.cocycle w.h w.g)⁻¹
```

and gives a local finite-size anomaly:

```lean
def projective_rep_gives_local_anomaly
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    FiniteSizeAnomaly H
```

The main projective-symmetry finite-size obstruction is:

```lean
theorem finite_size_LSM_from_projective_rep
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (Ham : Hamiltonian (ChainHilbert L H))
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft : SymmetryPreservesGroundSpace Ham ...)
    (hright : SymmetryPreservesGroundSpace Ham ...) :
    False
```

In physics language: a commuting pair of projective onsite symmetries gives an
anomaly phase.  If the chain length is incompatible with that anomaly period,
then a unique ground-state ray preserved by the corresponding finite-chain
symmetries is impossible.

The lightweight eigenspace bridge is in `LSM/LSM/SpectralGroundSpace.lean`:

```lean
def EigenspaceSet (T : H →ₗ[ℂ] H) (E : ℂ) : Set H :=
  {ψ : H | T ψ = E • ψ}

theorem invariant_eigenspace_of_commute
    (hcomm : U.comp T = T.comp U) :
    InvariantUnder U (EigenspaceSet T E)
```

This lets the projective finite-size theorem be stated with Hamiltonian
commutation assumptions:

```lean
theorem finite_size_LSM_from_projective_rep_of_commuting_symmetries
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (HamOp : ChainHilbert L H →ₗ[ℂ] ChainHilbert L H)
    (E0 : ℂ)
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine (EigenspaceSet HamOp E0))
    (hleft_comm : U_g.comp HamOp = HamOp.comp U_g)
    (hright_comm : U_h.comp HamOp = HamOp.comp U_h) :
    False
```

Here `E0` is a selected energy value.  The theorem does not prove that `E0` is
the lowest energy; that remains external data at this stage.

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
    FiniteSizeAnomaly.lean
    InvariantSubspace.lean
    GroundSpace.lean
    Hamiltonian.lean
    SpectralGroundSpace.lean
    ProjectiveToAnomaly.lean
docs/
  BUILD_AND_USAGE.md
  MATHEMATICAL_OVERVIEW.md
  CODE_WALKTHROUGH.md
  PROOF_STATUS_AND_ROADMAP.md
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

The projective-representation interface has been strengthened to:

```lean
ρ : G → H ≃ₗ[ℂ] H
cocycle : G → G → ℂˣ
```

The next major task is to choose between making an explicit finite-dimensional
projective example, such as a clock/shift pair, or refining the Hamiltonian
interface further.  Locality, spectral gaps, and thermodynamic limits remain
later extensions.
