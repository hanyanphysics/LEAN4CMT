import LSM.Cohomology.ProjectiveRep
import LSM.LSM.SpectralGroundSpace

/-!
# From projective symmetry to finite-size anomaly

This file connects the projective-representation branch of the development to
the finite-size anomaly branch.  A commuting pair of symmetry elements in a
projective representation has a projective commutator phase.  That phase is
exactly the local anomaly phase used by `FiniteSizeAnomaly`.
-/

namespace LSM

variable {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]

/--
A commuting pair of group elements whose projective representatives can
therefore have a scalar commutator phase.
-/
structure ProjectivePhaseWitness (ρ : ProjectiveRep G H) where
  g : G
  h : G
  commute : g * h = h * g

/--
The projective commutator phase for a commuting pair:
`ρ(g)ρ(h) = CommutatorPhase ρ w • ρ(h)ρ(g)`.
-/
def CommutatorPhase (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) : ℂˣ :=
  ρ.cocycle w.g w.h * (ρ.cocycle w.h w.g)⁻¹

/--
The projective multiplication law turns a commuting group pair into a scalar
commutation relation for the two represented symmetry operators.
-/
theorem projective_rep_commutation
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    (ρ.ρ w.g).toLinearMap.comp (ρ.ρ w.h).toLinearMap =
      (CommutatorPhase ρ w : ℂ) •
        (ρ.ρ w.h).toLinearMap.comp (ρ.ρ w.g).toLinearMap := by
  calc
    (ρ.ρ w.g).toLinearMap.comp (ρ.ρ w.h).toLinearMap
        = (ρ.cocycle w.g w.h : ℂ) • (ρ.ρ (w.g * w.h)).toLinearMap := by
          exact ρ.map_mul' w.g w.h
    _ = (ρ.cocycle w.g w.h : ℂ) • (ρ.ρ (w.h * w.g)).toLinearMap := by
          rw [w.commute]
    _ =
        (CommutatorPhase ρ w : ℂ) •
          (ρ.ρ w.h).toLinearMap.comp (ρ.ρ w.g).toLinearMap := by
          rw [ρ.map_mul' w.h w.g]
          simp [CommutatorPhase, smul_smul]

/--
The local finite-size anomaly carried by a projective representation and a
commuting projective phase witness.
-/
def projective_rep_gives_local_anomaly
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    FiniteSizeAnomaly H where
  left := ρ.ρ w.g
  right := ρ.ρ w.h
  phase := CommutatorPhase ρ w
  commutation := projective_rep_commutation ρ w

@[simp]
theorem projective_rep_gives_local_anomaly_phase
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    (projective_rep_gives_local_anomaly ρ w).phase = CommutatorPhase ρ w :=
  rfl

@[simp]
theorem projective_rep_gives_local_anomaly_left
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    (projective_rep_gives_local_anomaly ρ w).left = ρ.ρ w.g :=
  rfl

@[simp]
theorem projective_rep_gives_local_anomaly_right
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    (projective_rep_gives_local_anomaly ρ w).right = ρ.ρ w.h :=
  rfl

/--
Tensoring the projective symmetry pair over `L` sites produces the already
formalized finite-chain anomaly with phase `(CommutatorPhase ρ w) ^ L`.
-/
theorem projective_rep_anomaly_accumulates
    {L : ℕ} (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    (tensorPowerOperator (L := L) (ρ.ρ w.g)).toLinearMap.comp
        (tensorPowerOperator (L := L) (ρ.ρ w.h)).toLinearMap =
      (((CommutatorPhase ρ w) ^ L : ℂˣ) : ℂ) •
        (tensorPowerOperator (L := L) (ρ.ρ w.h)).toLinearMap.comp
          (tensorPowerOperator (L := L) (ρ.ρ w.g)).toLinearMap :=
  tensorPowerOperator_commutation (ρ.ρ w.g) (ρ.ρ w.h) (CommutatorPhase ρ w)
    (projective_rep_commutation ρ w)

/--
Projective-symmetry version of the finite-size LSM obstruction.  The theorem
starts from a projective representation and a commuting pair of symmetry
elements, constructs the local anomaly internally, tensors it over the chain,
and applies the existing ground-state-ray obstruction.
-/
theorem finite_size_LSM_from_projective_rep
    {L : ℕ} (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (Ham : Hamiltonian (ChainHilbert L H))
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerAnomaly (L := L) (projective_rep_gives_local_anomaly ρ w)).left.toLinearMap)
    (hright :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerAnomaly (L := L) (projective_rep_gives_local_anomaly ρ w)).right.toLinearMap) :
    False :=
  finite_size_LSM (projective_rep_gives_local_anomaly ρ w) Ham
    (by simpa using hL) hunique hleft hright

/--
Equivalent statement whose symmetry-preservation assumptions are written
directly in terms of the tensor-power representatives of `g` and `h`.
-/
theorem finite_size_LSM_from_projective_rep_tensorPower
    {L : ℕ} (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (Ham : Hamiltonian (ChainHilbert L H))
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerOperator (L := L) (ρ.ρ w.g)).toLinearMap)
    (hright :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerOperator (L := L) (ρ.ρ w.h)).toLinearMap) :
    False := by
  exact finite_size_LSM_from_projective_rep ρ w Ham hL hunique
    (by simpa [tensorPowerAnomaly, projective_rep_gives_local_anomaly] using hleft)
    (by simpa [tensorPowerAnomaly, projective_rep_gives_local_anomaly] using hright)

/--
Projective-symmetry finite-size LSM theorem with the physical symmetry
assumptions written as commutation with the Hamiltonian operator on the chosen
energy eigenspace.
-/
theorem finite_size_LSM_from_projective_rep_of_commuting_symmetries
    {L : ℕ} (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (HamOp : ChainHilbert L H →ₗ[ℂ] ChainHilbert L H) (E0 : ℂ)
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine (EigenspaceSet HamOp E0))
    (hleft_comm :
      (tensorPowerOperator (L := L) (ρ.ρ w.g)).toLinearMap.comp HamOp =
        HamOp.comp (tensorPowerOperator (L := L) (ρ.ρ w.g)).toLinearMap)
    (hright_comm :
      (tensorPowerOperator (L := L) (ρ.ρ w.h)).toLinearMap.comp HamOp =
        HamOp.comp (tensorPowerOperator (L := L) (ρ.ρ w.h)).toLinearMap) :
    False :=
  finite_size_LSM_of_commuting_symmetries
    (projective_rep_gives_local_anomaly ρ w) HamOp E0
    (by simpa using hL) hunique
    (by simpa [tensorPowerAnomaly, projective_rep_gives_local_anomaly] using hleft_comm)
    (by simpa [tensorPowerAnomaly, projective_rep_gives_local_anomaly] using hright_comm)

end LSM
