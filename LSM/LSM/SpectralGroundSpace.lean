import LSM.LSM.Hamiltonian

/-!
# Lightweight eigenspace ground-sector bridge

This file deliberately avoids spectral ordering, self-adjointness, and gap
assumptions.  It only records the elementary fact needed by the current
finite-size LSM layer: an operator commuting with a Hamiltonian preserves each
ordinary eigenspace of that Hamiltonian.
-/

namespace LSM

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The `E`-eigenspace of a linear operator, represented as a set. -/
def EigenspaceSet (T : H →ₗ[ℂ] H) (E : ℂ) : Set H :=
  {ψ : H | T ψ = E • ψ}

/--
Primitive data identifying a selected ground-state sector with an eigenspace.
The word "ground" is still external data here; no energy ordering is
formalized in this structure.
-/
structure SpectralGroundSpaceData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  op : H →ₗ[ℂ] H
  energy : ℂ
  groundSpace : Set H
  groundSpace_eq_eigenspace : groundSpace = EigenspaceSet op energy

/--
If `U` commutes with `T`, then `U` preserves every eigenspace of `T`.
-/
theorem invariant_eigenspace_of_commute
    {T U : H →ₗ[ℂ] H} {E : ℂ}
    (hcomm : U.comp T = T.comp U) :
    InvariantUnder U (EigenspaceSet T E) := by
  intro ψ hψ
  dsimp [EigenspaceSet] at hψ ⊢
  calc
    T (U ψ) = U (T ψ) := by
      have happly := congrArg (fun f : H →ₗ[ℂ] H => f ψ) hcomm
      simpa [LinearMap.comp_apply] using happly.symm
    _ = U (E • ψ) := by rw [hψ]
    _ = E • U ψ := by simp

/--
The same eigenspace-preservation theorem with the commutation equation written
in the opposite order.
-/
theorem invariant_eigenspace_of_commute'
    {T U : H →ₗ[ℂ] H} {E : ℂ}
    (hcomm : T.comp U = U.comp T) :
    InvariantUnder U (EigenspaceSet T E) :=
  invariant_eigenspace_of_commute hcomm.symm

/--
A commuting symmetry preserves the selected primitive spectral ground-state
sector.
-/
theorem symmetry_preserves_groundspace_of_commute
    (GS : SpectralGroundSpaceData H) {U : H →ₗ[ℂ] H}
    (hcomm : U.comp GS.op = GS.op.comp U) :
    PreservesGroundSpace U GS.groundSpace := by
  intro ψ hψ
  rw [GS.groundSpace_eq_eigenspace] at hψ ⊢
  exact invariant_eigenspace_of_commute hcomm ψ hψ

/--
Hamiltonian wrapper form: if the primitive ground-state set of `Ham` is an
`E`-eigenspace and `U` commutes with `Ham.op`, then `U` preserves the
ground-state set.
-/
theorem symmetry_preserves_hamiltonian_groundSpace_of_eigenspace
    (Ham : Hamiltonian H) {U : H →ₗ[ℂ] H} {E : ℂ}
    (hground : Ham.groundSpace = EigenspaceSet Ham.op E)
    (hcomm : U.comp Ham.op = Ham.op.comp U) :
    SymmetryPreservesGroundSpace Ham U := by
  intro ψ hψ
  rw [hground] at hψ ⊢
  exact invariant_eigenspace_of_commute hcomm ψ hψ

/--
Finite-size LSM theorem with symmetry assumptions stated as commutation with
the Hamiltonian operator on a selected eigenspace.
-/
theorem finite_size_LSM_of_commuting_symmetries
    {L : ℕ} (A : FiniteSizeAnomaly H)
    (HamOp : ChainHilbert L H →ₗ[ℂ] ChainHilbert L H) (E0 : ℂ)
    (hL : ¬ orderOf A.phase ∣ L)
    (hunique : UniqueGroundStateLine (EigenspaceSet HamOp E0))
    (hleft_comm :
      (tensorPowerAnomaly (L := L) A).left.toLinearMap.comp HamOp =
        HamOp.comp (tensorPowerAnomaly (L := L) A).left.toLinearMap)
    (hright_comm :
      (tensorPowerAnomaly (L := L) A).right.toLinearMap.comp HamOp =
        HamOp.comp (tensorPowerAnomaly (L := L) A).right.toLinearMap) :
    False := by
  let Ham : Hamiltonian (ChainHilbert L H) :=
    { op := HamOp, groundSpace := EigenspaceSet HamOp E0 }
  exact finite_size_LSM A Ham hL hunique
    (invariant_eigenspace_of_commute hleft_comm)
    (invariant_eigenspace_of_commute hright_comm)

end LSM
