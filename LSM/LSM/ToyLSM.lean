import LSM.SpinChain.ProductStates
import LSM.Basic.Symmetry

/-!
# Toy LSM obstruction

The final theorem is currently expressed at the interface level.  The hard
physics-specific statement is localized in `toy_lsm_obstruction`, which future
milestones should prove from the tensor-product and projective-representation
infrastructure.
-/

namespace LSM

variable {L : ℕ} {G H : Type*} [NeZero L] [Group G] [AddCommGroup H] [Module ℂ H]

/--
Toy LSM theorem: no state is simultaneously a product state, translation
invariant, symmetric, and nonzero, whenever the local projective cocycle is
nontrivial.
-/
theorem toy_lsm (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ ψ : ProductState L H, ψ.Nonzero ∧ TranslationInvariant ψ ∧ Symmetric ρ ψ := by
  rintro ⟨ψ, hnonzero, _htrans, hsymm⟩
  exact no_symmetric_nonzero_product_state_of_nontrivial_cocycle ρ hω ⟨ψ, hnonzero, hsymm⟩

end LSM
