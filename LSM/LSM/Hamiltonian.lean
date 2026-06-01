import LSM.LSM.FiniteSizeAnomaly
import LSM.LSM.GroundSpace

/-!
# Abstract Hamiltonian layer

The Hamiltonian object here stores its ground-state space as primitive data.
This is intentionally weaker than spectral theory, but strong enough to state
the first finite-size LSM obstruction at the ground-state-line level.
-/

namespace LSM

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- A minimal Hamiltonian interface with a primitive ground-state space. -/
structure Hamiltonian (H : Type*) [AddCommGroup H] [Module ℂ H] where
  op : H →ₗ[ℂ] H
  groundSpace : Set H

/-- A symmetry preserves the ground-state space of a Hamiltonian. -/
def SymmetryPreservesGroundSpace (Ham : Hamiltonian H) (U : H →ₗ[ℂ] H) : Prop :=
  PreservesGroundSpace U Ham.groundSpace

/--
Abstract anomaly-level LSM obstruction: a nontrivial finite-size anomaly is
incompatible with a unique ground-state line preserved by both anomaly
operators.
-/
theorem finite_size_LSM_of_phase_ne_one
    (A : FiniteSizeAnomaly H) (Ham : Hamiltonian H)
    (hphase : A.phase ≠ 1)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft : SymmetryPreservesGroundSpace Ham A.left.toLinearMap)
    (hright : SymmetryPreservesGroundSpace Ham A.right.toLinearMap) :
    False := by
  exact FiniteSizeAnomaly.no_unique_invariant_line_of_phase_ne_one A hphase
    ⟨Ham.groundSpace,
      unique_ground_state_line_gives_unique_invariant_line hunique hleft hright⟩

/--
Finite-size LSM theorem for the tensor-power anomaly: if the local anomaly
phase has order not dividing the chain length, then there is no unique
ground-state line preserved by the finite-chain anomaly operators.
-/
theorem finite_size_LSM
    {L : ℕ} (A : FiniteSizeAnomaly H) (Ham : Hamiltonian (ChainHilbert L H))
    (hL : ¬ orderOf A.phase ∣ L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerAnomaly (L := L) A).left.toLinearMap)
    (hright :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerAnomaly (L := L) A).right.toLinearMap) :
    False :=
  finite_size_LSM_of_phase_ne_one (tensorPowerAnomaly (L := L) A) Ham
    (CommonEigenvectorFor.phase_power_ne_one_of_order_not_dvd A.phase hL)
    hunique hleft hright

end LSM
