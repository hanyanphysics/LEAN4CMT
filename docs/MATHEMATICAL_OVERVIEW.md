# Mathematical Overview

LEAN4CMT formalizes a finite-dimensional toy version of a
Lieb-Schultz-Mattis obstruction.

The physical intuition is:

> A projective on-site symmetry can obstruct the existence of a simple
> symmetric product state.

The current Lean development proves this statement in a deliberately local
form.  It does not yet prove the full tensor-level global-symmetry theorem.

## Finite Chain

The lattice is a finite periodic chain with `L` sites.  Sites are indexed by:

```lean
Fin L
```

The translation operation is the cyclic rotation:

```lean
translateSite L : Equiv.Perm (Fin L)
```

The code proves:

```lean
(translateSite L) ^ L = 1
```

This records that translating by one site, repeated `L` times, returns to the
identity.

## Local Hilbert Space and Chain Space

The project does not build a concrete Hilbert space from coordinates.  Instead
it uses Mathlib's algebraic structures.

The local state space is a complex module `H`.  The full chain space is:

```lean
ChainHilbert L H
```

implemented using Mathlib's `PiTensorProduct`:

```lean
abbrev ChainHilbert (L : ℕ) (H : Type*) [AddCommMonoid H] [Module ℂ H] : Type _ :=
  ⨂[ℂ] _ : Fin L, H
```

A product state is represented by its local factors:

```lean
structure ProductState (L : ℕ) (H : Type*) where
  factor : Fin L → H
```

Its corresponding pure tensor is:

```lean
ProductState.tensor ψ
```

## Translation-Invariant Product States

A product state is translation invariant when:

```lean
∀ i, ψ.factor (translateSite L i) = ψ.factor i
```

The project proves that such a product state is uniform:

```lean
theorem translation_invariant_product_state_eq_uniform :
    TranslationInvariant ψ → ψ.Uniform
```

In words: on a finite cyclic chain, if a product-state assignment is unchanged
by one-site translation, then every site carries the same local factor.

## Projective Representation

A projective representation is encoded minimally as:

```lean
structure ProjectiveRep (G : Type*) [Group G]
    (H : Type*) [AddCommGroup H] [Module ℂ H] where
  ρ : G → H →ₗ[ℂ] H
  cocycle : G → G → ℂ
  map_mul' : ∀ g h, (ρ g).comp (ρ h) = (cocycle g h) • ρ (g * h)
```

The relation says that multiplication is represented only up to a scalar
multiplier.  That scalar is the projective cocycle.

## Two Notions of Triviality

The code distinguishes two notions:

1. Pointwise trivial cocycle:

   ```lean
   ρ.TrivialCocycle := ∀ g h, ρ.cocycle g h = 1
   ```

2. Cohomologically trivial cocycle, represented as a coboundary:

   ```lean
   ρ.CoboundaryCocycle :=
     ∃ χ : G → ℂˣ, ∀ g h,
       (χ g : ℂ) * (χ h : ℂ) = ρ.cocycle g h * (χ (g * h) : ℂ)
   ```

The first is stronger.  The second is the cohomological notion needed for the
global anomaly-style proof.

## Local Toy Obstruction

The local symmetry assumption is:

```lean
Symmetric ρ ψ :=
  ∀ g i, ρ.ρ g (ψ.factor i) = ψ.factor i
```

That is, every local factor is fixed pointwise by the on-site projective
representation.

Under this local assumption, the obstruction is direct:

1. A nonzero symmetric product state gives a nonzero local invariant vector.
2. A nonzero invariant vector forces the cocycle to be pointwise trivial.
3. Therefore a pointwise nontrivial cocycle rules out such a product state.

This is proved by:

```lean
theorem toy_lsm :
    ¬ ∃ ψ,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ Symmetric ρ ψ
```

assuming:

```lean
¬ ρ.TrivialCocycle
```

## Global Symmetry Is Harder

The physical target should use tensor-level symmetry:

```lean
TensorSymmetric ρ ψ.tensor
```

which means the global tensor product state is fixed by the global symmetry
operator.

One cannot generally prove:

```lean
TensorSymmetric ρ ψ.tensor → Symmetric ρ ψ
```

That implication is false.  Equality of pure tensors only determines local
factors up to nonzero scalars.  The correct local conclusion should be:

```lean
ρ.ρ g φ = (χ g : ℂ) • φ
```

for a common scalar-valued eigencharacter `chi`.

The repository already proves the next cohomological step:

```lean
ρ.CommonEigenvector φ → ρ.CoboundaryCocycle
```

So the remaining hard task is to prove that tensor-level symmetry of a nonzero
translation-invariant product state gives a common local eigenvector.
