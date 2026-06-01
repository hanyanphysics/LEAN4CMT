import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Invariant subspaces and invariant lines

This file records the lightweight subspace language used by the abstract
finite-size LSM layer.  It deliberately starts with `Set H` rather than a full
`Submodule` API so that ground-state spaces can be treated as primitive sets
first and refined later.
-/

namespace LSM

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- A set is invariant under a linear operator if the operator maps every
element of the set back into the set. -/
def InvariantUnder (U : H →ₗ[ℂ] H) (S : Set H) : Prop :=
  ∀ ψ, ψ ∈ S → U ψ ∈ S

/-- A set is invariant under a pair of linear operators. -/
def InvariantUnderPair (U V : H →ₗ[ℂ] H) (S : Set H) : Prop :=
  InvariantUnder U S ∧ InvariantUnder V S

/--
A one-dimensional line, represented as a set equal to the span of one nonzero
vector.
-/
def OneDimensionalLine (S : Set H) : Prop :=
  ∃ ψ : H, ψ ≠ 0 ∧ S = {φ : H | φ ∈ ℂ ∙ ψ}

/-- A one-dimensional line invariant under two operators. -/
def UniqueInvariantLineFor (U V : H →ₗ[ℂ] H) (S : Set H) : Prop :=
  OneDimensionalLine S ∧ InvariantUnderPair U V S

/-- Extract a nonzero generator which belongs to a one-dimensional line. -/
theorem OneDimensionalLine.exists_generator_mem {S : Set H}
    (hS : OneDimensionalLine S) :
    ∃ ψ : H, ψ ≠ 0 ∧ ψ ∈ S ∧ S = {φ : H | φ ∈ ℂ ∙ ψ} := by
  rcases hS with ⟨ψ, hψ_ne, hS_eq⟩
  refine ⟨ψ, hψ_ne, ?_, hS_eq⟩
  simp [hS_eq]

end LSM
