# Stuck point: global symmetry versus local tensor factors

## Current formalized result

The current Lean development proves a deliberately local toy obstruction:

```lean
theorem toy_lsm
    (rho : ProjectiveRep G H)
    (homega : not rho.TrivialCocycle) :
    not exists psi : ProductState L H,
      psi.Nonzero and
      TranslationInvariant psi and
      Symmetric rho psi
```

Here `Symmetric rho psi` means every local tensor factor is fixed by the
on-site projective representation:

```lean
forall g i, rho.rho g (psi.factor i) = psi.factor i
```

With that local assumption, the obstruction is clean: a nonzero local
invariant vector would force the projective cocycle to be trivial, so a
nontrivial cocycle forbids such a product state.

This part is complete in the current repository and builds without
`axiom`, `admit`, or `sorry`.

## Stronger target

The more physical target is to assume only global/tensor-level symmetry:

```lean
TensorSymmetric rho psi.tensor
```

meaning the tensor product state is fixed by the global symmetry action:

```lean
globalSymmetry rho g psi.tensor = psi.tensor
```

The desired bridge would be something like:

```lean
TensorSymmetric rho psi.tensor
  -> local symmetry information about psi.factor i
```

or directly:

```lean
TensorSymmetric rho psi.tensor
  -> contradiction from the nontrivial LSM phase
```

This is where I stopped.

## Why this is a real mathematical issue

Equality of pure tensors does not determine each tensor factor exactly.
For example, morally:

```text
(a * v_1) tensor v_2 tensor ... tensor v_L
=
v_1 tensor (a * v_2) tensor ... tensor v_L
```

after compensating by inverse scalars on other sites.

So from global equality of tensors, one cannot generally conclude:

```lean
rho.rho g (psi.factor i) = psi.factor i
```

for each site individually.

At best, one may get local equality up to nonzero scalar factors/phases,
and those scalar factors can cancel across the whole tensor product.

## Relation to the LSM phase condition

Your comment about the lattice size being not commensurate with the LSM
phase is exactly the missing physical condition for ruling out global phase
cancellation.

Suppose the local projective phase is:

```text
omega = exp(i * theta)
```

Then on an `L`-site product state, the accumulated global phase is:

```text
omega^L = exp(i * L * theta)
```

If:

```text
L * theta in 2*pi*Z
```

equivalently:

```text
omega^L = 1
```

then the global phase cancels. In that case, the global tensor may be
invariant even though the local factors transform projectively.

The finite-size obstruction needs the opposite assumption:

```text
omega^L != 1
```

If `omega` has finite order `n`, this is:

```text
n does not divide L
```

This is the "not commensurate" condition.

## What needs to be added next

To continue from the current formalization, we need to encode the specific
LSM phase relation rather than only an abstract nontrivial cocycle.

A possible next theorem shape is:

```lean
theorem no_global_symmetric_product_state_of_anomalous_phase
    (omega : Complex)
    (hphase : omega ^ L != 1)
    (... hypotheses connecting rho to omega ...)
    :
    not exists psi : ProductState L H,
      psi.Nonzero and
      TranslationInvariant psi and
      TensorSymmetric rho psi.tensor
```

But the phrase:

```lean
hypotheses connecting rho to omega
```

is the key missing design choice.

We need to decide how to represent the local LSM anomaly in Lean. Reasonable
options are:

1. Add a concrete pair of symmetry generators `U` and `V` with a relation
   `U * V = omega * V * U` on each site.

2. Encode the cocycle evaluation directly, with a distinguished pair
   `(g, h)` such that the commutator/cocycle phase is `omega`.

3. Work with rays/projective states explicitly, so equality up to phase is
   part of the state representation.

4. Add normalization and nonzero-factor assumptions, then prove a pure tensor
   equality theorem that extracts scalar factors site by site.

## My recommended next step

The most direct path is option 1:

- Introduce two symmetry elements/operators whose local projective commutation
  relation has scalar phase `omega`.
- Prove the corresponding global relation has phase `omega^L`.
- Assume `omega^L != 1`.
- Derive contradiction with global symmetry of the product state.

This avoids trying to prove the false statement that global tensor invariance
always implies exact local invariance. Instead, it proves the finite-size LSM
obstruction from the accumulated anomaly phase.

