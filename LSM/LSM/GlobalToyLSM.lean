import LSM.Basic.Symmetry
import LSM.Basic.TensorContraction

/-!
# Tensor-level toy LSM obstruction

This file proves the tensor-algebra bridge needed for the tensor-level
product-state LSM obstruction under the standard projective-module hypothesis
used to obtain normalized dual functionals.  The cohomological half is already
proved: a common local eigenvector trivializes the multiplier as a coboundary.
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

noncomputable section

open Classical

/-- Dual functionals normalized on every factor except `i`. -/
def normalizedDuals [Module.Projective ℂ H]
    (ψ : ProductState L H) (hfactor : ∀ i, ψ.factor i ≠ 0) (i : Fin L) :
    {j : Fin L // j ≠ i} → Module.Dual ℂ H :=
  fun j => Classical.choose (Module.Projective.exists_dual_eq_one ℂ (hfactor j.1))

omit [NeZero L] in
@[simp]
theorem normalizedDuals_apply [Module.Projective ℂ H]
    (ψ : ProductState L H) (hfactor : ∀ i, ψ.factor i ≠ 0)
    (i : Fin L) (j : {j : Fin L // j ≠ i}) :
    normalizedDuals ψ hfactor i j (ψ.factor j.1) = 1 :=
  Classical.choose_spec (Module.Projective.exists_dual_eq_one ℂ (hfactor j.1))

/--
Contracting all other factors in a tensor-symmetric product state shows that
each local transformed factor is proportional to the original local factor.
-/
theorem tensorSymmetric_factor_scalar_relation [Module.Projective ℂ H]
    (ρ : ProjectiveRep G H) (ψ : ProductState L H)
    (hnonzero : ψ.Nonzero) (htrans : TranslationInvariant ψ)
    (htensor : TensorSymmetric ρ ψ.tensor) (g : G) (i : Fin L) :
    ∃ a : ℂ, a ≠ 0 ∧ a • ρ.ρ g (ψ.factor i) = ψ.factor i := by
  let hfactor := translation_invariant_nonzero_factor_ne ψ htrans hnonzero
  let η := normalizedDuals ψ hfactor i
  let a : ℂ := ∏ j : {j : Fin L // j ≠ i}, η j (ρ.ρ g (ψ.factor j.1))
  have hcontract := congrArg (fun Ψ => contractAllBut i η Ψ) (htensor g)
  have hright :
      (∏ j : {j : Fin L // j ≠ i}, η j (ψ.factor j.1)) = 1 := by
    simp [η]
  have hrelation : a • ρ.ρ g (ψ.factor i) = ψ.factor i := by
    simpa [ProductState.tensor, chainTProd, a, η, hright] using hcontract
  refine ⟨a, ?_, hrelation⟩
  intro ha
  exact hfactor i (by simpa [ha] using hrelation.symm)

/-- Tensor symmetry gives a nonzero eigenvalue for each local transformed factor. -/
theorem tensorSymmetric_factor_common_eigenvalue [Module.Projective ℂ H]
    (ρ : ProjectiveRep G H) (ψ : ProductState L H)
    (hnonzero : ψ.Nonzero) (htrans : TranslationInvariant ψ)
    (htensor : TensorSymmetric ρ ψ.tensor) (g : G) (i : Fin L) :
    ∃ χ : ℂˣ, ρ.ρ g (ψ.factor i) = (χ : ℂ) • ψ.factor i := by
  rcases tensorSymmetric_factor_scalar_relation ρ ψ hnonzero htrans htensor g i with
    ⟨a, ha, hrelation⟩
  refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha), ?_⟩
  have hscaled := congrArg (fun v : H => a⁻¹ • v) hrelation
  simpa [smul_smul, inv_mul_cancel₀ ha] using hscaled

/--
Main tensor-algebra bridge: tensor-level symmetry of a nonzero
translation-invariant product state gives a common local eigenvector.
-/
theorem tensor_symmetric_product_state_gives_common_eigenvector
    [Module.Projective ℂ H] (ρ : ProjectiveRep G H) :
    TensorProductEigenvectorBridge (L := L) ρ := by
  intro ψ hnonzero htrans htensor
  rcases hnonzero with ⟨i, hi⟩
  refine ⟨ψ.factor i, hi, ?_⟩
  have heigen :
      ∀ g : G, ∃ χ : ℂˣ, ρ.ρ g (ψ.factor i) = (χ : ℂ) • ψ.factor i := by
    intro g
    exact tensorSymmetric_factor_common_eigenvalue ρ ψ ⟨i, hi⟩ htrans htensor g i
  choose χ hχ using heigen
  exact ⟨χ, hχ⟩

end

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

/--
Tensor-level toy LSM theorem for local Hilbert modules with enough dual
functionals.
-/
theorem toy_lsm_global
    [Module.Projective ℂ H]
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor :=
  toy_lsm_global_of_tensor_bridge ρ
    (TensorProductEigenvectorBridge.tensor_symmetric_product_state_gives_common_eigenvector ρ)
    hω

end LSM
