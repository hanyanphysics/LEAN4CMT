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

This is the current final theorem.

## Not Yet Completed

### Global Tensor-Symmetry Obstruction

The stronger target should replace local-factor symmetry:

```lean
Symmetric ρ ψ
```

with tensor-level symmetry:

```lean
TensorSymmetric ρ ψ.tensor
```

The desired final theorem should look like:

```lean
theorem toy_lsm_global
    (ρ : ProjectiveRep G H)
    (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧
      TranslationInvariant ψ ∧
      TensorSymmetric ρ ψ.tensor
```

The theorem should assume cohomological nontriviality, not merely pointwise
nontriviality.

## Main Missing Lemma

The missing theorem is the tensor bridge:

```lean
tensor_symmetric_product_state_gives_common_eigenvector
```

Expected shape:

```lean
theorem tensor_symmetric_product_state_gives_common_eigenvector
    (ρ : ProjectiveRep G H)
    (ψ : ProductState L H)
    (hnonzero : ψ.Nonzero)
    (htrans : TranslationInvariant ψ)
    (hsymm : TensorSymmetric ρ ψ.tensor) :
    ∃ φ : H, ρ.CommonEigenvector φ
```

The exact statement may need additional assumptions, for example:

- `L` is nonzero.
- Every local factor of the product state is nonzero, or translation
  invariance plus `ψ.Nonzero` is used to prove that.
- Enough dual functionals exist on `H`, likely from finite-dimensional vector
  space assumptions over `ℂ`.
- The local symmetry operators are invertible.
- The projective cocycle takes values in nonzero complex units.

## Why the Missing Lemma Is Nontrivial

The false statement is:

```lean
TensorSymmetric ρ ψ.tensor → Symmetric ρ ψ
```

This is false because equality of pure tensors does not determine each tensor
factor exactly.  Scalar factors can move between tensor positions.

The correct conclusion is only that the common local factor is proportional to
itself after each symmetry action:

```lean
ρ.ρ g φ = (χ g : ℂ) • φ
```

Translation invariance should first reduce the product state to a uniform
factor `φ`.  Then tensor-level symmetry should imply that `ρ.ρ g φ` is
proportional to `φ` for every `g`.

## Recommended Next Implementation Plan

### Step 1: Strengthen `ProjectiveRep`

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

### Step 2: Prove Pure Tensor Proportionality

Prove a finite tensor lemma of the following form:

```lean
PiTensorProduct.tprod ℂ (fun _ : Fin L => w)
  =
PiTensorProduct.tprod ℂ (fun _ : Fin L => v)
  →
∃ χ : ℂˣ, w = (χ : ℂ) • v
```

This statement needs hypotheses such as `v ≠ 0`, `w ≠ 0`, and perhaps
`0 < L`.

Expected proof idea:

1. Choose a dual functional `f` with `f v = 1`.
2. Contract all tensor factors except one using `f`.
3. Use the resulting equality to isolate one local factor.
4. Show proportionality.

This is likely the hardest Lean proof in the next stage.

### Step 3: Apply Tensor Proportionality to Global Symmetry

From translation invariance, get a common factor:

```lean
ψ.factor i = φ
```

From tensor symmetry:

```lean
PiTensorProduct.tprod ℂ (fun _ => ρ.ρ g φ)
  =
PiTensorProduct.tprod ℂ (fun _ => φ)
```

Apply the pure tensor proportionality lemma to obtain:

```lean
∃ χg : ℂˣ,
  ρ.ρ g φ = (χg : ℂ) • φ
```

Use choice over `g` to build:

```lean
χ : G → ℂˣ
```

and prove:

```lean
ρ.CommonEigenvector φ
```

### Step 4: Finish the Global Theorem

Combine:

```lean
TensorSymmetric product state
  → CommonEigenvector
  → CoboundaryCocycle
```

with the hypothesis:

```lean
¬ ρ.CoboundaryCocycle
```

This gives the global product-state obstruction.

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
