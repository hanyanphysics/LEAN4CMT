import LSM.Basic.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tensor contractions

This file provides the basic linear maps used to extract one factor from a
pure tensor after pairing all other factors with dual vectors.
-/

namespace LSM

variable {L : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]

/--
Contract every tensor factor except `i` against the supplied dual vectors.

On a pure tensor this sends
`⊗ j, f j` to `(∏ j ≠ i, η j (f j)) • f i`.
-/
noncomputable def contractAllBut (i : Fin L)
    (η : {j : Fin L // j ≠ i} → Module.Dual ℂ H) :
    ChainHilbert L H →ₗ[ℂ] H :=
  PiTensorProduct.lift <|
    MultilinearMap.mk' (fun f : Fin L → H =>
      (∏ j : {j : Fin L // j ≠ i}, η j (f j.1)) • f i)
    (by
      intro m k x y
      by_cases hk : k = i
      · subst hk
        have hprod_xy :
            (∏ j : {j : Fin L // j ≠ k},
              η j (Function.update m k (x + y) j.1)) =
              ∏ j : {j : Fin L // j ≠ k}, η j (m j.1) := by
          refine Finset.prod_congr rfl ?_
          intro j _hj
          simp [Function.update_of_ne j.2]
        have hprod_x :
            (∏ j : {j : Fin L // j ≠ k},
              η j (Function.update m k x j.1)) =
              ∏ j : {j : Fin L // j ≠ k}, η j (m j.1) := by
          refine Finset.prod_congr rfl ?_
          intro j _hj
          simp [Function.update_of_ne j.2]
        have hprod_y :
            (∏ j : {j : Fin L // j ≠ k},
              η j (Function.update m k y j.1)) =
              ∏ j : {j : Fin L // j ≠ k}, η j (m j.1) := by
          refine Finset.prod_congr rfl ?_
          intro j _hj
          simp [Function.update_of_ne j.2]
        rw [hprod_xy, hprod_x, hprod_y]
        simp [Function.update_self, smul_add]
      · let a : {j : Fin L // j ≠ i} := ⟨k, hk⟩
        let base : {j : Fin L // j ≠ i} → ℂ := fun j => η j (m j.1)
        have hprod :
            ∀ z : H,
              (∏ j : {j : Fin L // j ≠ i},
                η j (Function.update m k z j.1)) =
                η a z * (∏ j ∈ Finset.univ.erase a, base j) := by
          intro z
          have hrewrite :
              (∏ j : {j : Fin L // j ≠ i},
                η j (Function.update m k z j.1)) =
                ∏ j ∈ Finset.univ, Function.update base a (η a z) j := by
            refine Finset.prod_congr rfl ?_
            intro j _hj
            by_cases hja : j = a
            · subst hja
              simp [a, base, Function.update_self]
            · have hjk : j.1 ≠ k := by
                intro hjk
                exact hja (Subtype.ext hjk)
              simp [a, base, Function.update_of_ne hja, Function.update_of_ne hjk]
          rw [hrewrite]
          simpa [Finset.sdiff_singleton_eq_erase] using
            (Finset.prod_update_of_mem (s := Finset.univ) (i := a) (by simp)
              base (η a z))
        rw [hprod (x + y), hprod x, hprod y]
        simp [a, base, Function.update_of_ne (Ne.symm hk), map_add, add_mul, add_smul])
    (by
      intro m k c x
      by_cases hk : k = i
      · subst hk
        have hprod_c :
            (∏ j : {j : Fin L // j ≠ k},
              η j (Function.update m k (c • x) j.1)) =
              ∏ j : {j : Fin L // j ≠ k}, η j (m j.1) := by
          refine Finset.prod_congr rfl ?_
          intro j _hj
          simp [Function.update_of_ne j.2]
        have hprod_x :
            (∏ j : {j : Fin L // j ≠ k},
              η j (Function.update m k x j.1)) =
              ∏ j : {j : Fin L // j ≠ k}, η j (m j.1) := by
          refine Finset.prod_congr rfl ?_
          intro j _hj
          simp [Function.update_of_ne j.2]
        rw [hprod_c, hprod_x]
        simp [Function.update_self, smul_smul, mul_comm]
      · let a : {j : Fin L // j ≠ i} := ⟨k, hk⟩
        let base : {j : Fin L // j ≠ i} → ℂ := fun j => η j (m j.1)
        have hprod :
            ∀ z : H,
              (∏ j : {j : Fin L // j ≠ i},
                η j (Function.update m k z j.1)) =
                η a z * (∏ j ∈ Finset.univ.erase a, base j) := by
          intro z
          have hrewrite :
              (∏ j : {j : Fin L // j ≠ i},
                η j (Function.update m k z j.1)) =
                ∏ j ∈ Finset.univ, Function.update base a (η a z) j := by
            refine Finset.prod_congr rfl ?_
            intro j _hj
            by_cases hja : j = a
            · subst hja
              simp [a, base, Function.update_self]
            · have hjk : j.1 ≠ k := by
                intro hjk
                exact hja (Subtype.ext hjk)
              simp [a, base, Function.update_of_ne hja, Function.update_of_ne hjk]
          rw [hrewrite]
          simpa [Finset.sdiff_singleton_eq_erase] using
            (Finset.prod_update_of_mem (s := Finset.univ) (i := a) (by simp)
              base (η a z))
        rw [hprod (c • x), hprod x]
        simp [a, base, Function.update_of_ne (Ne.symm hk), map_smul, smul_smul, mul_assoc])

@[simp]
theorem contractAllBut_tprod (i : Fin L)
    (η : {j : Fin L // j ≠ i} → Module.Dual ℂ H) (f : Fin L → H) :
    contractAllBut i η (PiTensorProduct.tprod ℂ f) =
      (∏ j : {j : Fin L // j ≠ i}, η j (f j.1)) • f i := by
  simp [contractAllBut]

@[simp]
theorem contractAllBut_chainTProd (i : Fin L)
    (η : {j : Fin L // j ≠ i} → Module.Dual ℂ H) (f : Fin L → H) :
    contractAllBut i η (chainTProd f) =
      (∏ j : {j : Fin L // j ≠ i}, η j (f j.1)) • f i := by
  simp [chainTProd]

namespace TensorContraction

noncomputable section

open Classical

/-- Dual functionals normalized on every factor except `i`. -/
def normalizedDuals
    (f : Fin L → H) (hf : ∀ i, f i ≠ 0) (i : Fin L) :
    {j : Fin L // j ≠ i} → Module.Dual ℂ H :=
  fun j => Classical.choose (Module.Projective.exists_dual_eq_one ℂ (hf j.1))

@[simp]
theorem normalizedDuals_apply
    (f : Fin L → H) (hf : ∀ i, f i ≠ 0)
    (i : Fin L) (j : {j : Fin L // j ≠ i}) :
    normalizedDuals f hf i j (f j.1) = 1 :=
  Classical.choose_spec (Module.Projective.exists_dual_eq_one ℂ (hf j.1))

/--
If two pure tensors are equal and the reference tensor has no zero factors,
then each corresponding factor of the other tensor is proportional to the
reference factor.
-/
theorem tprod_eq_tprod_factor_scalar_relation
    (i : Fin L) {w f : Fin L → H} (hf : ∀ j, f j ≠ 0)
    (h : PiTensorProduct.tprod ℂ w = PiTensorProduct.tprod ℂ f) :
    ∃ a : ℂ, a ≠ 0 ∧ a • w i = f i := by
  let η := normalizedDuals f hf i
  let a : ℂ := ∏ j : {j : Fin L // j ≠ i}, η j (w j.1)
  have hcontract := congrArg (fun Ψ => contractAllBut i η Ψ) h
  have hright :
      (∏ j : {j : Fin L // j ≠ i}, η j (f j.1)) = 1 := by
    simp [η]
  have hrelation : a • w i = f i := by
    simpa [a, η, hright] using hcontract
  refine ⟨a, ?_, hrelation⟩
  intro ha
  exact hf i (by simpa [ha] using hrelation.symm)

/--
Unit-valued proportionality form of `tprod_eq_tprod_factor_scalar_relation`.
-/
theorem tprod_eq_tprod_factor_common_eigenvalue
    (i : Fin L) {w f : Fin L → H} (hf : ∀ j, f j ≠ 0)
    (h : PiTensorProduct.tprod ℂ w = PiTensorProduct.tprod ℂ f) :
    ∃ χ : ℂˣ, w i = (χ : ℂ) • f i := by
  rcases tprod_eq_tprod_factor_scalar_relation i hf h with ⟨a, ha, hrelation⟩
  refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha), ?_⟩
  have hscaled := congrArg (fun v : H => a⁻¹ • v) hrelation
  simpa [smul_smul, inv_mul_cancel₀ ha] using hscaled

/--
Uniform pure-tensor proportionality, using an explicitly supplied tensor site.

If two nonempty uniform pure tensors are equal and the reference local factor
is nonzero, then the transformed local factor is a nonzero scalar multiple of
the reference local factor.
-/
theorem tprod_eq_tprod_uniform_common_eigenvalue_at
    (i : Fin L) {w v : H} (hv : v ≠ 0)
    (h :
      PiTensorProduct.tprod ℂ (fun _ : Fin L => w) =
        PiTensorProduct.tprod ℂ (fun _ : Fin L => v)) :
    ∃ χ : ℂˣ, w = (χ : ℂ) • v := by
  have hf : ∀ j : Fin L, (fun _ : Fin L => v) j ≠ 0 := by
    intro _j
    exact hv
  simpa using
    (tprod_eq_tprod_factor_common_eigenvalue
      (i := i) (w := fun _ : Fin L => w) (f := fun _ : Fin L => v) hf h)

/--
Uniform pure-tensor proportionality for a nonempty finite chain.

The `NeZero L` assumption is essential: for `L = 0`, the empty tensor does not
remember the local vectors `w` and `v`.
-/
theorem tprod_eq_tprod_uniform_common_eigenvalue
    [NeZero L] {w v : H} (hv : v ≠ 0)
    (h :
      PiTensorProduct.tprod ℂ (fun _ : Fin L => w) =
        PiTensorProduct.tprod ℂ (fun _ : Fin L => v)) :
    ∃ χ : ℂˣ, w = (χ : ℂ) • v :=
  tprod_eq_tprod_uniform_common_eigenvalue_at
    (i := default) (w := w) (v := v) hv h

end

end TensorContraction

end LSM
