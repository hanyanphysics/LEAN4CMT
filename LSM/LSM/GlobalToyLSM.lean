import LSM.Basic.FiniteHilbert
import LSM.Basic.Symmetry
import LSM.Basic.TensorContraction

/-!
# Tensor-level toy LSM obstruction

This file proves the tensor-algebra bridge needed for the tensor-level
product-state LSM obstruction.  The cohomological half is already proved: a
common local eigenvector trivializes the multiplier as a coboundary.
-/

namespace LSM

variable {L : ℕ} {G H : Type*} [NeZero L] [Group G] [AddCommGroup H] [Module ℂ H]

/--
The bridge from tensor-product symmetry to a local common eigenvector.

For a translation-invariant product state, tensor-level global symmetry should
force the common local factor to be a simultaneous eigenvector for the local
projective action.  This is the mathematically correct replacement for the
false implication from tensor-level symmetry to pointwise local invariance.
-/
def TensorProductEigenvectorBridge (ρ : ProjectiveRep G H) : Prop :=
  ∀ ψ : ProductState L H,
    ψ.Nonzero →
    TranslationInvariant ψ →
    TensorSymmetric ρ ψ.tensor →
    ∃ φ : H, ρ.CommonEigenvector φ

namespace TensorProductEigenvectorBridge

/--
Contracting all other factors in a tensor-symmetric product state shows that
each local transformed factor is proportional to the original local factor.
-/
theorem tensorSymmetric_factor_scalar_relation
    (ρ : ProjectiveRep G H) (ψ : ProductState L H)
    (hnonzero : ψ.Nonzero) (htrans : TranslationInvariant ψ)
    (htensor : TensorSymmetric ρ ψ.tensor) (g : G) (i : Fin L) :
    ∃ a : ℂ, a ≠ 0 ∧ a • ρ.ρ g (ψ.factor i) = ψ.factor i := by
  let hfactor := translation_invariant_nonzero_factor_ne ψ htrans hnonzero
  have htprod :
      PiTensorProduct.tprod ℂ (fun j => ρ.ρ g (ψ.factor j)) =
        PiTensorProduct.tprod ℂ ψ.factor := by
    simpa [ProductState.tensor, chainTProd] using htensor g
  exact TensorContraction.tprod_eq_tprod_factor_scalar_relation
    (i := i) (w := fun j => ρ.ρ g (ψ.factor j)) (f := ψ.factor) hfactor htprod

/-- Tensor symmetry gives a nonzero eigenvalue for each local transformed factor. -/
theorem tensorSymmetric_factor_common_eigenvalue
    (ρ : ProjectiveRep G H) (ψ : ProductState L H)
    (hnonzero : ψ.Nonzero) (htrans : TranslationInvariant ψ)
    (htensor : TensorSymmetric ρ ψ.tensor) (g : G) (i : Fin L) :
    ∃ χ : ℂˣ, ρ.ρ g (ψ.factor i) = (χ : ℂ) • ψ.factor i := by
  let hfactor := translation_invariant_nonzero_factor_ne ψ htrans hnonzero
  have htprod :
      PiTensorProduct.tprod ℂ (fun j => ρ.ρ g (ψ.factor j)) =
        PiTensorProduct.tprod ℂ ψ.factor := by
    simpa [ProductState.tensor, chainTProd] using htensor g
  exact TensorContraction.tprod_eq_tprod_factor_common_eigenvalue
    (i := i) (w := fun j => ρ.ρ g (ψ.factor j)) (f := ψ.factor) hfactor htprod

/--
Uniform form of the tensor-symmetry extraction: once translation invariance
identifies all local factors with a nonzero vector `φ`, tensor-level symmetry
forces `ρ.ρ g φ` to be proportional to `φ`.
-/
theorem tensorSymmetric_uniform_common_eigenvalue
    (ρ : ProjectiveRep G H) (ψ : ProductState L H)
    (htensor : TensorSymmetric ρ ψ.tensor) {φ : H}
    (hφ_ne : φ ≠ 0) (hφ : ∀ i, ψ.factor i = φ) (g : G) :
    ∃ χ : ℂˣ, ρ.ρ g φ = (χ : ℂ) • φ := by
  have hfactor : ψ.factor = fun _ : Fin L => φ := funext hφ
  have htprod :
      PiTensorProduct.tprod ℂ (fun _ : Fin L => ρ.ρ g φ) =
        PiTensorProduct.tprod ℂ (fun _ : Fin L => φ) := by
    simpa [ProductState.tensor, chainTProd, hfactor] using htensor g
  exact TensorContraction.tprod_eq_tprod_uniform_common_eigenvalue hφ_ne htprod

/--
Main tensor-algebra bridge: tensor-level symmetry of a nonzero
translation-invariant product state gives a common local eigenvector.
-/
theorem tensor_symmetric_product_state_gives_common_eigenvector
    (ρ : ProjectiveRep G H) :
    TensorProductEigenvectorBridge (L := L) ρ := by
  intro ψ hnonzero htrans htensor
  rcases translation_invariant_nonzero_uniform_factor ψ htrans hnonzero with
    ⟨φ, hφ_ne, hφ⟩
  refine ⟨φ, hφ_ne, ?_⟩
  have heigen :
      ∀ g : G, ∃ χ : ℂˣ, ρ.ρ g φ = (χ : ℂ) • φ := by
    intro g
    exact tensorSymmetric_uniform_common_eigenvalue ρ ψ htensor hφ_ne hφ g
  choose χ hχ using heigen
  exact ⟨χ, hχ⟩

end TensorProductEigenvectorBridge

/--
Tensor-level toy LSM theorem, conditional only on the tensor-algebra bridge.

Once `TensorProductEigenvectorBridge` is proved for the intended Hilbert-space
model, the obstruction follows immediately from the already proved fact that a
common eigenvector makes the projective cocycle a coboundary.
-/
theorem toy_lsm_global_of_tensor_bridge
    (ρ : ProjectiveRep G H)
    (hbridge : TensorProductEigenvectorBridge (L := L) ρ)
    (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor := by
  rintro ⟨ψ, hnonzero, htrans, htensor⟩
  rcases hbridge ψ hnonzero htrans htensor with ⟨φ, hφ⟩
  exact hω (projective_rep_coboundary_cocycle_of_common_eigenvector ρ hφ)

/-- Tensor-level toy LSM theorem for product states. -/
theorem toy_lsm_global
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor :=
  toy_lsm_global_of_tensor_bridge ρ
    (TensorProductEigenvectorBridge.tensor_symmetric_product_state_gives_common_eigenvector ρ)
    hω

section FiniteHilbert

variable {H : Type*} [FiniteHilbertSpace H]

/--
Tensor-level toy LSM theorem stated with the finite-dimensional Hilbert-space
bundle used in the project documentation.
-/
theorem toy_lsm_global_finiteHilbert
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor :=
  toy_lsm_global ρ hω

end FiniteHilbert

end LSM
