import LSM.LSM.InvariantSubspace

/-!
# Abstract ground-state spaces

This layer treats the ground-state space as primitive.  It avoids spectral
theory and Hamiltonian analysis while providing the bridge needed by the
finite-size anomaly obstruction.
-/

namespace LSM

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- Primitive data for an abstract ground-state space. -/
structure GroundSpaceData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  carrier : Set H

/-- A unique ground-state line is a one-dimensional ground-state set. -/
def UniqueGroundStateLine (GS : Set H) : Prop :=
  OneDimensionalLine GS

/-- A symmetry preserves the ground-state space if it maps ground states to
ground states. -/
def PreservesGroundSpace (U : H →ₗ[ℂ] H) (GS : Set H) : Prop :=
  InvariantUnder U GS

/--
The abstract ground-state bridge: a unique ground-state line preserved by both
operators is a unique invariant line for those operators.
-/
theorem unique_ground_state_line_gives_unique_invariant_line
    {U V : H →ₗ[ℂ] H} {GS : Set H}
    (hunique : UniqueGroundStateLine GS)
    (hU : PreservesGroundSpace U GS)
    (hV : PreservesGroundSpace V GS) :
    UniqueInvariantLineFor U V GS :=
  ⟨hunique, hU, hV⟩

end LSM
