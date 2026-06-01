# LEAN4CMT project status and next target

This note is intended as a handoff prompt/context document for ChatGPT.  The
goal is to get detailed mathematical and Lean-formalization instructions for
the next development step.

## Repository

GitHub repository:

```text
https://github.com/hanyanphysics/LEAN4CMT
```

Local project root:

```text
/Users/hanyan/Library/CloudStorage/Dropbox/14 Science with AI/SAI 4 Lean LSM/lean-LSM
```

Lean/Lake configuration:

```text
lean-toolchain: leanprover/lean4:v4.31.0-rc1
lakefile.toml: Mathlib dependency through leanprover-community/mathlib
```

The project builds successfully with:

```bash
lake build
```

The current Lean source files are intended to contain no `axiom`, `admit`, or
`sorry`.

## Project goal

The project formalizes a finite-dimensional toy version of a
Lieb-Schultz-Mattis (LSM) obstruction.

The current theorem is deliberately finite and algebraic:

- finite periodic chain;
- product states;
- translation invariance;
- projective on-site symmetry;
- obstruction to symmetric nonzero product states.

The project intentionally avoids, for now:

- infinite Hilbert spaces;
- spectral theory;
- thermodynamic limits;
- gap assumptions;
- analytic functional analysis beyond finite-dimensional linear algebra.

## What has been done

### 1. Lake/Mathlib project setup

The repository has a working Lake project:

```text
lakefile.toml
lean-toolchain
lake-manifest.json
LSM.lean
```

`LSM.lean` imports all project modules.

### 2. Finite cyclic translation

File:

```text
LSM/Basic/Translation.lean
```

Definitions/theorems:

```lean
def translateSite (L : ℕ) [NeZero L] : Equiv.Perm (Fin L)

theorem translateSite_pow_card (L : ℕ) [NeZero L] :
    (translateSite L) ^ L = 1

@[simp]
theorem translateSite_apply (L : ℕ) [NeZero L] (i : Fin L) :
    translateSite L i = i + 1
```

This formalizes one-site periodic translation on `Fin L`.

### 3. Tensor-product chain

File:

```text
LSM/Basic/TensorProduct.lean
```

Definitions/theorems:

```lean
abbrev ChainHilbert (L : ℕ) (H : Type*) [AddCommMonoid H] [Module ℂ H] : Type _ :=
  ⨂[ℂ] _ : Fin L, H

noncomputable def chainTProd (f : Fin L → H) : ChainHilbert L H

noncomputable def translationLinearEquiv (L : ℕ) (H : Type*) [NeZero L]
    [AddCommMonoid H] [Module ℂ H] :
    ChainHilbert L H ≃ₗ[ℂ] ChainHilbert L H

@[simp]
theorem translationLinearEquiv_tprod ...
```

This uses Mathlib's `PiTensorProduct` to model finite tensor products.

### 4. Product states

File:

```text
LSM/SpinChain/ProductStates.lean
```

Definitions:

```lean
structure ProductState (L : ℕ) (H : Type*) where
  factor : Fin L → H

ProductState.uniform
ProductState.tensor
ProductState.Uniform
ProductState.Nonzero
TranslationInvariant
```

Theorems:

```lean
theorem translation_invariant_product_state_eq_uniform
    [NeZero L] (ψ : ProductState L H) (hψ : TranslationInvariant ψ) :
    ψ.Uniform

theorem translationLinearEquiv_tensor_eq_of_translationInvariant
    [NeZero L] [AddCommMonoid H] [Module ℂ H]
    (ψ : ProductState L H) (hψ : TranslationInvariant ψ) :
    translationLinearEquiv L H ψ.tensor = ψ.tensor
```

So one-site translation invariance implies all local factors are equal, and it
also implies tensor-level translation invariance.

### 5. Projective representation interface

File:

```text
LSM/Cohomology/ProjectiveRep.lean
```

Current definition:

```lean
structure ProjectiveRep (G : Type*) [Group G] (H : Type*)
    [AddCommGroup H] [Module ℂ H] where
  ρ : G → H →ₗ[ℂ] H
  cocycle : G → G → ℂ
  map_mul' : ∀ g h, (ρ g).comp (ρ h) = (cocycle g h) • ρ (g * h)
```

Defined notions:

```lean
ProjectiveRep.InvariantVector
ProjectiveRep.CommonEigenvector
ProjectiveRep.TrivialCocycle
ProjectiveRep.CoboundaryCocycle
```

Important proved theorems:

```lean
theorem projective_rep_trivial_cocycle_of_invariant_vector
    (ρ : ProjectiveRep G H) {v : H} :
    v ≠ 0 → ρ.InvariantVector v → ρ.TrivialCocycle

theorem projective_rep_no_invariant_vector
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ v : H, v ≠ 0 ∧ ρ.InvariantVector v

theorem projective_rep_coboundary_cocycle_of_trivial_cocycle
    (ρ : ProjectiveRep G H) :
    ρ.TrivialCocycle → ρ.CoboundaryCocycle

theorem projective_rep_coboundary_cocycle_of_common_eigenvector
    (ρ : ProjectiveRep G H) {v : H} :
    ρ.CommonEigenvector v → ρ.CoboundaryCocycle

theorem projective_rep_no_common_eigenvector
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ v : H, ρ.CommonEigenvector v
```

The cohomological theorem is important: if a nonzero vector is a common
eigenvector for all projective symmetry operators, then the cocycle is a
coboundary.

### 6. Symmetry on product/tensor states

File:

```text
LSM/Basic/Symmetry.lean
```

Definitions:

```lean
def Symmetric (ρ : ProjectiveRep G H) (ψ : ProductState L H) : Prop :=
  ∀ g i, ρ.ρ g (ψ.factor i) = ψ.factor i

noncomputable def globalSymmetry (ρ : ProjectiveRep G H) (g : G) :
    ChainHilbert L H →ₗ[ℂ] ChainHilbert L H :=
  PiTensorProduct.map fun _ : Fin L => ρ.ρ g

def TensorSymmetric (ρ : ProjectiveRep G H) (Ψ : ChainHilbert L H) : Prop :=
  ∀ g, globalSymmetry ρ g Ψ = Ψ
```

Theorems:

```lean
@[simp]
theorem globalSymmetry_tprod ...

theorem tensorSymmetric_of_symmetric
    (ρ : ProjectiveRep G H) (ψ : ProductState L H) (hψ : Symmetric ρ ψ) :
    TensorSymmetric ρ ψ.tensor

theorem symmetric_factor_invariant ...

theorem no_symmetric_nonzero_product_state_of_nontrivial_cocycle
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ ψ : ProductState L H, ψ.Nonzero ∧ Symmetric ρ ψ
```

Local-factor symmetry implies tensor-level symmetry.  The reverse direction is
not stated because it is false in general.

### 7. Current final toy LSM theorem

File:

```text
LSM/LSM/ToyLSM.lean
```

Theorem:

```lean
theorem toy_lsm (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ ψ : ProductState L H, ψ.Nonzero ∧ TranslationInvariant ψ ∧ Symmetric ρ ψ
```

In words:

If the projective cocycle is pointwise nontrivial, then there is no nonzero
translation-invariant product state whose every local factor is fixed
pointwise by the projective representation.

This theorem is proved.

## Important correction already identified

The original tempting next step was to prove:

```lean
TensorSymmetric ρ ψ.tensor → Symmetric ρ ψ
```

This is mathematically false.

Reason: equality of pure tensors does not determine each tensor factor
exactly.  Local scalar factors/phases can move between tensor positions.

The correct conclusion should be:

```lean
ρ.ρ g φ = (χ g : ℂ) • φ
```

for a common local factor `φ` and some nonzero scalar/eigencharacter `χ`.

So global tensor symmetry should imply a common local eigenvector, not exact
local invariance.

## What is the next target?

The next target should be the global product-state LSM obstruction.

Desired final theorem shape:

```lean
theorem toy_lsm_global
    (ρ : ProjectiveRep G H)
    (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧
      TranslationInvariant ψ ∧
      TensorSymmetric ρ ψ.tensor
```

This should use cohomological nontriviality:

```lean
¬ ρ.CoboundaryCocycle
```

not just pointwise nontriviality:

```lean
¬ ρ.TrivialCocycle
```

## Main missing lemma

The core missing theorem is:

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

The exact hypotheses may need strengthening.  Possible needed assumptions:

- `[NeZero L]`;
- finite-dimensionality/projectivity/free-ness of `H` over `ℂ`;
- all local factors are nonzero, or prove this from translation invariance plus
  `ψ.Nonzero`;
- each `ρ.ρ g` is invertible;
- `ρ.cocycle` takes values in `ℂˣ`, not just `ℂ`.

## Suggested development plan for the next step

### Option A: first strengthen `ProjectiveRep`

Current:

```lean
ρ : G → H →ₗ[ℂ] H
cocycle : G → G → ℂ
```

Potentially better:

```lean
ρ : G → H ≃ₗ[ℂ] H
cocycle : G → G → ℂˣ
```

Reasons:

- projective symmetry operators should be invertible;
- projective phases should be nonzero;
- common eigenvalues naturally live in `ℂˣ`;
- this may make the tensor-symmetry-to-common-eigenvector theorem cleaner.

Question for ChatGPT:

Should the next step be to refactor `ProjectiveRep` now, before proving the
tensor bridge?  Or should the tensor bridge first be proved using the current
linear-map interface plus additional nonzero assumptions?

### Option B: prove a pure tensor proportionality lemma

A likely core lemma:

```lean
theorem tprod_uniform_eq_tprod_uniform_implies_proportional
    {L : ℕ} [NeZero L]
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H]
    {v w : H}
    (hv : v ≠ 0)
    (hw : w ≠ 0)
    (h :
      PiTensorProduct.tprod ℂ (fun _ : Fin L => w)
        =
      PiTensorProduct.tprod ℂ (fun _ : Fin L => v)) :
    ∃ χ : ℂˣ, w = (χ : ℂ) • v
```

The exact statement may need adjustment.

Expected proof idea:

1. Use finite-dimensional vector space duality to choose a functional
   `f : Module.Dual ℂ H` with `f v = 1`.
2. Contract all tensor factors except one using `f`.
3. Apply this contraction to the pure tensor equality.
4. Derive proportionality of the remaining factor.

Question for ChatGPT:

What is the cleanest Lean theorem statement and proof strategy for this pure
tensor proportionality lemma using Mathlib's `PiTensorProduct` API?

### Option C: prove the bridge directly

Use translation invariance to reduce the product state to a uniform local
factor:

```lean
ψ.factor i = φ
```

Tensor symmetry gives, for every `g`:

```lean
PiTensorProduct.tprod ℂ (fun _ : Fin L => ρ.ρ g φ)
  =
PiTensorProduct.tprod ℂ (fun _ : Fin L => φ)
```

Then pure tensor proportionality should produce:

```lean
∃ χg : ℂˣ, ρ.ρ g φ = (χg : ℂ) • φ
```

Using choice over `g`, build:

```lean
χ : G → ℂˣ
```

and prove:

```lean
ρ.CommonEigenvector φ
```

Finally combine with:

```lean
projective_rep_coboundary_cocycle_of_common_eigenvector
```

to prove the global obstruction.

## Specific request for ChatGPT

Please provide detailed next-step instructions for Codex to continue the Lean
formalization.  In particular:

1. Should `ProjectiveRep` be refactored to use `LinearEquiv` and `ℂˣ` before
   proving the global theorem?
2. What is the best precise statement of the pure tensor proportionality lemma
   needed for uniform product states?
3. Which Mathlib APIs should be used to construct the contraction maps from
   `PiTensorProduct` to `H` or `ℂ`?
4. Can the tensor bridge be proved cleanly for arbitrary finite `L`, or should
   the first version assume something stronger such as `1 < L`?
5. What should the next Lean file/module structure be?

