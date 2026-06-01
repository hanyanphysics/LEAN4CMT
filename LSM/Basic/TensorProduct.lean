import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.PiTensorProduct
import LSM.Basic.Translation

/-!
# Finite tensor-product chains

This file introduces the finite tensor-product state space for a chain indexed
by `Fin L`, using Mathlib's `PiTensorProduct`.
-/

open scoped TensorProduct

namespace LSM

/-- The tensor-product space of an `L`-site chain with local module `H`. -/
abbrev ChainHilbert (L : ℕ) (H : Type*) [AddCommMonoid H] [Module ℂ H] : Type _ :=
  ⨂[ℂ] _ : Fin L, H

/-- The pure tensor associated to a choice of one local vector at each site. -/
noncomputable def chainTProd {L : ℕ} {H : Type*} [AddCommMonoid H] [Module ℂ H]
    (f : Fin L → H) : ChainHilbert L H :=
  PiTensorProduct.tprod ℂ f

/-- Translation of tensor factors, implemented as reindexing by `translateSite`. -/
noncomputable def translationLinearEquiv (L : ℕ) (H : Type*) [NeZero L]
    [AddCommMonoid H] [Module ℂ H] :
    ChainHilbert L H ≃ₗ[ℂ] ChainHilbert L H :=
  PiTensorProduct.reindex ℂ (fun _ : Fin L => H) (translateSite L)

/-- Translation sends a pure tensor to the reindexed pure tensor. -/
@[simp]
theorem translationLinearEquiv_tprod (L : ℕ) (H : Type*) [NeZero L]
    [AddCommMonoid H] [Module ℂ H] (f : Fin L → H) :
    translationLinearEquiv L H (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ (fun i => f ((translateSite L).symm i)) := by
  simp [translationLinearEquiv]

end LSM
