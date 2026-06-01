import LSM.Basic.TensorProduct

/-!
# Product states on a finite chain

This file gives the first concrete model of a product state: a choice of one
local factor at each site of a finite periodic chain.  It does not yet build
the tensor product vector itself; the tensor-product realization will later
map this data into the chain Hilbert space.
-/

namespace LSM

variable {L : ℕ} {H : Type*}

/-- A product state, represented by its local factor at each site. -/
structure ProductState (L : ℕ) (H : Type*) where
  factor : Fin L → H

namespace ProductState

/-- The uniform product state with the same local factor at every site. -/
def uniform (L : ℕ) (v : H) : ProductState L H where
  factor := fun _ => v

/-- The pure tensor represented by this product state. -/
noncomputable def tensor [AddCommMonoid H] [Module ℂ H] (ψ : ProductState L H) :
    ChainHilbert L H :=
  chainTProd ψ.factor

/-- A product state is uniform if all of its local factors are equal. -/
def Uniform (ψ : ProductState L H) : Prop :=
  ∀ i j, ψ.factor i = ψ.factor j

/-- A product state is nonzero if at least one local factor is nonzero. -/
def Nonzero [Zero H] (ψ : ProductState L H) : Prop :=
  ∃ i, ψ.factor i ≠ 0

end ProductState

/-- A product state is translation invariant if cyclic translation preserves its local factors. -/
def TranslationInvariant [NeZero L] (ψ : ProductState L H) : Prop :=
  ∀ i, ψ.factor (translateSite L i) = ψ.factor i

/--
Translation invariance of a finite product state forces all local factors to be
equal.
-/
theorem translation_invariant_product_state_eq_uniform
    [NeZero L] (ψ : ProductState L H) (hψ : TranslationInvariant ψ) :
    ψ.Uniform := by
  intro i j
  have hiterate : ∀ n : ℕ, ψ.factor ((translateSite L)^[n] i) = ψ.factor i := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (hψ _).trans ih
  have hreach : (translateSite L)^[((j - i : Fin L) : ℕ)] i = j := by
    rw [translateSite]
    rw [← finCycle_eq_finRotate_iterate (k := j - i)]
    simp [finCycle_apply]
  rw [← hreach]
  exact (hiterate ((j - i : Fin L) : ℕ)).symm

/--
A translation-invariant product state with one nonzero local factor has every
local factor nonzero.
-/
theorem translation_invariant_nonzero_factor_ne
    [NeZero L] [Zero H] (ψ : ProductState L H)
    (hψ : TranslationInvariant ψ) (hnonzero : ψ.Nonzero) :
    ∀ i, ψ.factor i ≠ 0 := by
  rcases hnonzero with ⟨j, hj⟩
  have huniform := translation_invariant_product_state_eq_uniform ψ hψ
  intro i hi
  exact hj ((huniform j i).trans hi)

/--
A nonzero translation-invariant product state has a nonzero common local
factor.
-/
theorem translation_invariant_nonzero_uniform_factor
    [NeZero L] [Zero H] (ψ : ProductState L H)
    (hψ : TranslationInvariant ψ) (hnonzero : ψ.Nonzero) :
    ∃ φ : H, φ ≠ 0 ∧ ∀ i, ψ.factor i = φ := by
  rcases hnonzero with ⟨j, hj⟩
  refine ⟨ψ.factor j, hj, ?_⟩
  have huniform := translation_invariant_product_state_eq_uniform ψ hψ
  intro i
  exact huniform i j

/--
A translation-invariant product state gives a pure tensor fixed by tensor-factor
translation.
-/
theorem translationLinearEquiv_tensor_eq_of_translationInvariant
    [NeZero L] [AddCommMonoid H] [Module ℂ H]
    (ψ : ProductState L H) (hψ : TranslationInvariant ψ) :
    translationLinearEquiv L H ψ.tensor = ψ.tensor := by
  simp [ProductState.tensor, chainTProd]
  congr
  ext i
  simpa using (hψ ((translateSite L).symm i)).symm

end LSM
