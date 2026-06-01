import LSM.Cohomology.ProjectiveRep
import LSM.SpinChain.ProductStates

/-!
# Symmetry actions on product states

This file connects the product-state model to a local projective
representation.  At this stage symmetry means that every local factor is fixed
by the projective representation.
-/

namespace LSM

variable {L : ℕ} {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]

/-- A product state is symmetric for `ρ` if every local factor is fixed by `ρ`. -/
def Symmetric (ρ : ProjectiveRep G H) (ψ : ProductState L H) : Prop :=
  ∀ g i, ρ.ρ g (ψ.factor i) = ψ.factor i

/-- The global tensor-product action of a local projective representation. -/
noncomputable def globalSymmetry (ρ : ProjectiveRep G H) (g : G) :
    ChainHilbert L H →ₗ[ℂ] ChainHilbert L H :=
  PiTensorProduct.map fun _ : Fin L => (ρ.ρ g).toLinearMap

/-- A tensor-vector state is symmetric if it is fixed by every global symmetry operator. -/
def TensorSymmetric (ρ : ProjectiveRep G H) (Ψ : ChainHilbert L H) : Prop :=
  ∀ g, globalSymmetry ρ g Ψ = Ψ

/-- The global symmetry action on a pure tensor applies the local action at every site. -/
@[simp]
theorem globalSymmetry_tprod (ρ : ProjectiveRep G H) (g : G) (f : Fin L → H) :
    globalSymmetry ρ g (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ fun i => ρ.ρ g (f i) := by
  simp [globalSymmetry]

/-- Local-factor symmetry implies tensor-level symmetry for the associated pure tensor. -/
theorem tensorSymmetric_of_symmetric
    (ρ : ProjectiveRep G H) (ψ : ProductState L H) (hψ : Symmetric ρ ψ) :
    TensorSymmetric ρ ψ.tensor := by
  intro g
  simp [ProductState.tensor, chainTProd, hψ g]

/-- A symmetric product state's factor at any site is an invariant vector. -/
theorem symmetric_factor_invariant
    (ρ : ProjectiveRep G H) (ψ : ProductState L H) (hψ : Symmetric ρ ψ) (i : Fin L) :
    ρ.InvariantVector (ψ.factor i) := by
  intro g
  exact hψ g i

/--
If a projective representation has nontrivial cocycle, then it admits no
symmetric nonzero product state in this local-factor model.
-/
theorem no_symmetric_nonzero_product_state_of_nontrivial_cocycle
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ ψ : ProductState L H, ψ.Nonzero ∧ Symmetric ρ ψ := by
  rintro ⟨ψ, ⟨i, hi_ne⟩, hsymm⟩
  exact projective_rep_no_invariant_vector ρ hω
    ⟨ψ.factor i, hi_ne, symmetric_factor_invariant ρ ψ hsymm i⟩

end LSM
