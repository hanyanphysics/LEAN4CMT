import LSM.LSM.PauliAnomaly
import LSM.LSM.SpectralGroundSpace

/-!
# Concrete Pauli Hamiltonian LSM corollaries

This file packages the concrete Pauli `Z/X` finite-size anomaly as odd-chain
Hamiltonian and eigenspace obstruction statements.  It stays on the finite-size
anomaly branch: no MPS canonical form, split property, locality, or spectral
gap theorem is used here.
-/

namespace LSM

/--
Odd-length finite chains with the tensor-power Pauli `Z` and `X` symmetries
cannot have a unique ground-state line preserved by both symmetries.
-/
theorem pauli_finite_size_LSM_of_odd
    {L : ℕ} (Ham : Hamiltonian (ChainHilbert L Qubit))
    (hodd : Odd L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerOperator (L := L) pauliZ).toLinearMap)
    (hright :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerOperator (L := L) pauliX).toLinearMap) :
    False :=
  finite_size_LSM pauliFiniteSizeAnomaly Ham
    (by simpa [pauliFiniteSizeAnomaly] using not_orderOf_neg_one_dvd_of_odd hodd)
    hunique
    (by simpa [tensorPowerAnomaly, pauliFiniteSizeAnomaly] using hleft)
    (by simpa [tensorPowerAnomaly, pauliFiniteSizeAnomaly] using hright)

/--
Eigenspace form of the odd-chain Pauli finite-size LSM obstruction: if the
tensor-power Pauli `Z` and `X` symmetries commute with the Hamiltonian operator,
then the selected eigenspace cannot be a unique ground-state line.
-/
theorem pauli_finite_size_LSM_of_commuting_symmetries_odd
    {L : ℕ}
    (HamOp : ChainHilbert L Qubit →ₗ[ℂ] ChainHilbert L Qubit) (E0 : ℂ)
    (hodd : Odd L)
    (hunique : UniqueGroundStateLine (EigenspaceSet HamOp E0))
    (hleft_comm :
      (tensorPowerOperator (L := L) pauliZ).toLinearMap.comp HamOp =
        HamOp.comp (tensorPowerOperator (L := L) pauliZ).toLinearMap)
    (hright_comm :
      (tensorPowerOperator (L := L) pauliX).toLinearMap.comp HamOp =
        HamOp.comp (tensorPowerOperator (L := L) pauliX).toLinearMap) :
    False :=
  pauli_finite_size_LSM_of_odd
    { op := HamOp, groundSpace := EigenspaceSet HamOp E0 }
    hodd hunique
    (invariant_eigenspace_of_commute hleft_comm)
    (invariant_eigenspace_of_commute hright_comm)

end LSM
