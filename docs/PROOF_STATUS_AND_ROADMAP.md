# Proof Status and Roadmap

This document separates what is already formalized from what remains to prove.

## Completed

### Lean Project Setup

The repository is a working Lake project with Mathlib:

```text
lakefile.toml
lean-toolchain
lake-manifest.json
```

The project builds through:

```bash
lake build
```

### Finite Translation

File:

```text
LSM/Basic/Translation.lean
```

Completed:

- Defined cyclic one-site translation on `Fin L`.
- Proved that translation to the `L`th power is the identity.
- Added a simp theorem for the action of translation.

### Tensor-Product Chain

File:

```text
LSM/Basic/TensorProduct.lean
```

Completed:

- Defined `ChainHilbert L H` as a finite pi tensor product.
- Defined pure tensors with `chainTProd`.
- Lifted site translation to a linear equivalence on the tensor-product chain.
- Proved the action of tensor translation on pure tensors.

### Product States

File:

```text
LSM/SpinChain/ProductStates.lean
```

Completed:

- Defined product states as local-factor assignments.
- Defined uniformity, nonzero product states, and translation invariance.
- Proved that translation-invariant product states are uniform.
- Proved that if a translation-invariant product state has one nonzero factor,
  then every factor is nonzero.
- Proved that a nonzero translation-invariant product state has a nonzero
  common local factor.
- Proved that a translation-invariant product state's tensor is fixed by
  tensor translation.

### Projective Representation Algebra

File:

```text
LSM/Cohomology/ProjectiveRep.lean
```

Completed:

- Defined a minimal `ProjectiveRep`.
- Defined invariant vectors.
- Defined common eigenvectors.
- Defined pointwise trivial cocycles.
- Defined coboundary cocycles.
- Proved that a nonzero invariant vector forces the cocycle to be pointwise
  trivial.
- Proved that a nonzero common eigenvector forces the cocycle to be a
  coboundary.

The second theorem is the key cohomological component for the future global
LSM proof.

### Tensor Contractions

File:

```text
LSM/Basic/TensorContraction.lean
```

Completed:

- Defined `contractAllBut`, a linear map that pairs every tensor factor except
  one with a chosen dual functional.
- Proved its value on pure tensors:

```lean
contractAllBut i η (PiTensorProduct.tprod ℂ f)
  =
(∏ j : {j : Fin L // j ≠ i}, η j (f j.1)) • f i
```

This is the tensor-algebra tool needed to extract a local factor from a global
pure-tensor equality.

- Proved reusable pure-tensor proportionality lemmas:

```lean
theorem tprod_eq_tprod_factor_scalar_relation :
    PiTensorProduct.tprod ℂ w = PiTensorProduct.tprod ℂ f →
    ∃ a : ℂ, a ≠ 0 ∧ a • w i = f i

theorem tprod_eq_tprod_factor_common_eigenvalue :
    PiTensorProduct.tprod ℂ w = PiTensorProduct.tprod ℂ f →
    ∃ χ : ℂˣ, w i = (χ : ℂ) • f i
```

Both assume the reference tensor has no zero factors.

### Local and Global Symmetry Interfaces

File:

```text
LSM/Basic/Symmetry.lean
```

Completed:

- Defined local-factor symmetry, `Symmetric`.
- Defined the global tensor-product symmetry operator, `globalSymmetry`.
- Defined tensor-level symmetry, `TensorSymmetric`.
- Proved that local-factor symmetry implies tensor-level symmetry.
- Proved the local no-product-state obstruction from a nontrivial cocycle.

### Current Toy LSM Theorem

File:

```text
LSM/LSM/ToyLSM.lean
```

Completed theorem:

```lean
theorem toy_lsm (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ ψ : ProductState L H, ψ.Nonzero ∧ TranslationInvariant ψ ∧ Symmetric ρ ψ
```

This is the local-factor theorem.

### Tensor-Level Toy LSM Theorem

File:

```text
LSM/LSM/GlobalToyLSM.lean
```

Completed:

- Defined `TensorProductEigenvectorBridge`, the bridge from tensor-level
  symmetry to a local common eigenvector.
- Proved the bridge:

```lean
theorem tensor_symmetric_product_state_gives_common_eigenvector
    (ρ : ProjectiveRep G H) :
    TensorProductEigenvectorBridge (L := L) ρ
```

- Proved the tensor-level obstruction:

```lean
theorem toy_lsm_global
    (ρ : ProjectiveRep G H)
    (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧
      TranslationInvariant ψ ∧
      TensorSymmetric ρ ψ.tensor
```

- Proved a finite-Hilbert-space wrapper:

```lean
theorem toy_lsm_global_finiteHilbert
    [FiniteHilbertSpace H]
    (ρ : ProjectiveRep G H)
    (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧
      TranslationInvariant ψ ∧
      TensorSymmetric ρ ψ.tensor
```

The tensor-level theorem assumes cohomological nontriviality, not merely
pointwise nontriviality.

## Key Proof Idea

The false statement remains:

```lean
TensorSymmetric ρ ψ.tensor → Symmetric ρ ψ
```

This is false because equality of pure tensors does not determine each tensor
factor exactly.  Scalar factors can move between tensor positions.

The proved bridge extracts the correct weaker conclusion:

```lean
ρ.ρ g φ = (χ g : ℂ) • φ
```

The proof chooses dual functionals on all sites except one, normalized to be
`1` on the corresponding nonzero product-state factor.  Contracting the
tensor-symmetry equality then isolates the remaining local factor.  The scalar
obtained by contracting the transformed factors is nonzero, because otherwise
the isolated original factor would be zero.  Mathlib supplies the normalized
dual functionals because every complex vector space is free, hence projective.

## Recommended Next Implementation Plan

### Step 1: Consider Strengthening `ProjectiveRep`

Currently:

```lean
ρ : G → H →ₗ[ℂ] H
cocycle : G → G → ℂ
```

A more physical and technically useful interface is:

```lean
ρ : G → H ≃ₗ[ℂ] H
cocycle : G → G → ℂˣ
```

Reasons:

- Projective symmetry operators should be invertible.
- Cocycle phases should be nonzero.
- Common eigenvalues naturally live in `ℂˣ`.

This change will require updating downstream code that uses `ρ.ρ g` as a
linear map.

### Step 2: Strengthen the Uniform Pure-Tensor API

The extracted proportionality theorem is sitewise.  A later convenience theorem
could specialize it to uniform tensors:

```lean
PiTensorProduct.tprod ℂ (fun _ : Fin L => w)
  =
PiTensorProduct.tprod ℂ (fun _ : Fin L => v)
  →
∃ χ : ℂˣ, w = (χ : ℂ) • v
```

This is no longer needed for the current LSM theorem, but may be useful for
future proofs.

## Alternative Finite-Size Phase Route

A different proof strategy is to encode a concrete anomaly phase `omega` and
prove that the global anomaly is `omega ^ L`.

Then the obstruction requires:

```text
omega ^ L /= 1
```

or, if `omega` has finite order `n`:

```text
n does not divide L
```

This is a valid finite-size LSM route, but it is separate from the cleaner
cohomological common-eigenvector route currently represented in the code.
