# Mathematical Overview

This document develops the mathematical motivation.  For an exact list of
kernel-checked results and a separation between proved implications and
external physics inputs, see [`RESULTS.md`](RESULTS.md).

LEAN4CMT formalizes a finite-dimensional toy version of a
Lieb-Schultz-Mattis obstruction.

The physical intuition is:

> A projective on-site symmetry can obstruct the existence of a simple
> symmetric product state.

The current Lean development proves this statement in both a deliberately
local form and a tensor-level form for complex local state spaces.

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

It also proves that if one factor is nonzero, then every factor is nonzero:

```lean
theorem translation_invariant_nonzero_factor_ne :
    TranslationInvariant ψ → ψ.Nonzero → ∀ i, ψ.factor i ≠ 0
```

## Projective Representation

A projective representation is encoded minimally as:

```lean
structure ProjectiveRep (G : Type*) [Group G]
    (H : Type*) [AddCommGroup H] [Module ℂ H] where
  ρ : G → H ≃ₗ[ℂ] H
  cocycle : G → G → ℂˣ
  map_mul' : ∀ g h,
    (ρ g).toLinearMap.comp (ρ h).toLinearMap =
      (cocycle g h : ℂ) • (ρ (g * h)).toLinearMap
```

The relation says that multiplication is represented only up to a nonzero
scalar multiplier.  Symmetry operators are linear equivalences, and the
projective cocycle is unit-valued.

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
       χ g * χ h = ρ.cocycle g h * χ (g * h)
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

The tensor bridge is now also proved:

```lean
theorem tensor_symmetric_product_state_gives_common_eigenvector
    (ρ : ProjectiveRep G H) :
    TensorProductEigenvectorBridge (L := L) ρ
```

The proof first uses translation invariance to choose a nonzero common local
factor `φ`.  The tensor-symmetry equality is then an equality between uniform
pure tensors.  The underlying extraction theorem uses tensor contractions: for
a chosen site `i`, it pairs every other tensor factor with a dual functional
normalized to equal `1` on the corresponding reference factor.  Mathlib can
supply such dual functionals because complex vector spaces are free, hence
projective, modules.  Applying this contraction to the global tensor-symmetry
equality yields:

```lean
a • ρ.ρ g (ψ.factor i) = ψ.factor i
```

Since `ψ.factor i` is nonzero, `a` is nonzero, so `ρ.ρ g (ψ.factor i)` is a
nonzero-scalar multiple of `ψ.factor i`.  This gives the common eigenvector
needed for the coboundary argument.

This contraction argument is also packaged as a reusable pure-tensor
proportionality theorem:

```lean
theorem tprod_eq_tprod_factor_common_eigenvalue :
    PiTensorProduct.tprod ℂ w = PiTensorProduct.tprod ℂ f →
    ∃ χ : ℂˣ, w i = (χ : ℂ) • f i

theorem tprod_eq_tprod_uniform_common_eigenvalue :
    PiTensorProduct.tprod ℂ (fun _ : Fin L => w) =
      PiTensorProduct.tprod ℂ (fun _ : Fin L => v) →
    ∃ χ : ℂˣ, w = (χ : ℂ) • v
```

The first theorem assumes the reference tensor factors `f i` are all nonzero.
The uniform theorem assumes the chain is nonempty and `v` is nonzero.

## Tensor-Level Obstruction

Combining the tensor bridge with the cohomological lemma gives:

```lean
theorem toy_lsm_global
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor
```

This is the current tensor-level toy LSM theorem.

The same theorem is also exposed through the finite-dimensional Hilbert-space
bundle used in the project documentation:

```lean
theorem toy_lsm_global_finiteHilbert
    [FiniteHilbertSpace H]
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor
```

## Finite-Size Anomaly Route

The project also contains the first finite-size phase route.  Suppose two
invertible finite-chain operators `left` and `right` obey a projective
commutation relation:

```lean
left.toLinearMap.comp right.toLinearMap =
  ((ω ^ L : ℂˣ) : ℂ) • right.toLinearMap.comp left.toLinearMap
```

If a nonzero vector is a common eigenvector,

```lean
left v = (χLeft : ℂ) • v
right v = (χRight : ℂ) • v
```

then applying both sides of the commutation relation to `v` forces:

```lean
ω ^ L = 1
```

The code also proves the bridge from a unique invariant state line to this
common-eigenvector hypothesis.  Abstractly, a predicate `State` represents the
relevant one-dimensional sector.  If every `State` vector lies in the span of a
nonzero vector `v`, and both anomaly operators preserve `State`, then `v` is a
common eigenvector:

```lean
theorem of_unique_invariant_state_line :
    UniqueInvariantStateLineFor left right State v →
    CommonEigenvectorFor left right v
```

Therefore the code proves:

```lean
theorem no_common_eigenvector_of_power_phase_ne_one
    (hωL : ω ^ L ≠ 1) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v
```

It also proves the standard finite-order arithmetic form:

```lean
theorem phase_power_ne_one_of_order_not_dvd
    (ω : ℂˣ) {L : ℕ} (hL : ¬ orderOf ω ∣ L) :
    ω ^ L ≠ 1
```

The concrete finite-chain construction starts from a local anomalous pair:

```lean
left.toLinearMap.comp right.toLinearMap =
  (ω : ℂ) • right.toLinearMap.comp left.toLinearMap
```

The tensor-power operator acts on the chain by applying the same local operator
at every site:

```lean
tensorPowerOperator (L := L) left : ChainHilbert L H ≃ₗ[ℂ] ChainHilbert L H
```

The code proves the expected accumulated phase:

```lean
theorem tensorPowerOperator_commutation :
    (tensorPowerOperator (L := L) left).toLinearMap.comp
        (tensorPowerOperator (L := L) right).toLinearMap =
      ((ω ^ L : ℂˣ) : ℂ) •
        (tensorPowerOperator (L := L) right).toLinearMap.comp
          (tensorPowerOperator (L := L) left).toLinearMap
```

Equivalently, a local anomalous pair packages into an `L`-site finite-size
anomaly:

```lean
noncomputable def tensorPowerAnomaly
    {L : ℕ} (A : FiniteSizeAnomaly H) :
    FiniteSizeAnomaly (ChainHilbert L H)
```

Combining the tensor-power construction, the invariant-line bridge, and the
finite-order arithmetic gives:

```lean
theorem tensorPowerAnomaly_no_unique_invariant_state_line_of_order_not_dvd :
    ¬ orderOf A.phase ∣ L →
    ¬ ∃ (State : ChainHilbert L H → Prop) (Ψ : ChainHilbert L H),
      (tensorPowerAnomaly (L := L) A).UniqueInvariantStateLine State Ψ
```

The subspace-style version replaces the abstract predicate by a set equal to a
one-dimensional span:

```lean
theorem tensorPowerAnomaly_no_unique_invariant_line_of_order_not_dvd :
    ¬ orderOf A.phase ∣ L →
    ¬ ∃ S : Set (ChainHilbert L H),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) A).left.toLinearMap
          (tensorPowerAnomaly (L := L) A).right.toLinearMap
          S
```

The repository now also has an abstract Hamiltonian wrapper with primitive
ground space:

```lean
structure Hamiltonian where
  op : H →ₗ[ℂ] H
  groundSpace : Set H
```

Combining the tensor-power anomaly with the one-dimensional ground-space
bridge gives the first Hamiltonian-level LSM statement:

```lean
theorem finite_size_LSM
    (hL : ¬ orderOf A.phase ∣ L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerAnomaly (L := L) A).left.toLinearMap)
    (hright :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerAnomaly (L := L) A).right.toLinearMap) :
    False
```

This is an abstract ground-state-line LSM theorem.  It does not yet formalize
spectral gaps, locality, or the derivation of `groundSpace` from the spectrum
of `Ham.op`.

## Eigenspace Preservation

The repository now includes the elementary Hamiltonian bridge needed to replace
manual ground-sector preservation assumptions by commutation assumptions.

The selected energy eigenspace is:

```lean
def EigenspaceSet (T : H →ₗ[ℂ] H) (E : ℂ) : Set H :=
  {ψ : H | T ψ = E • ψ}
```

If a symmetry operator commutes with the Hamiltonian operator, then it
preserves that eigenspace:

```lean
theorem invariant_eigenspace_of_commute
    (hcomm : U.comp T = T.comp U) :
    InvariantUnder U (EigenspaceSet T E)
```

Physics meaning:

```text
[U, H] = 0
=> U maps energy-E states to energy-E states
```

This is not yet a full spectral theorem.  The chosen value `E` can be treated
as the ground energy only as external data.

## Projective Symmetry to Anomaly

The projective-symmetry branch is now connected to the finite-size anomaly
branch.  The bridge starts from a commuting pair of symmetry elements in a
projective representation:

```lean
structure ProjectivePhaseWitness (ρ : ProjectiveRep G H) where
  g : G
  h : G
  commute : g * h = h * g
```

The commuting condition is essential: it lets the two products `g * h` and
`h * g` represent the same physical group element, so the difference between
`ρ(g)ρ(h)` and `ρ(h)ρ(g)` is a scalar phase.

That phase is:

```lean
CommutatorPhase ρ w =
  ρ.cocycle w.g w.h * (ρ.cocycle w.h w.g)⁻¹
```

The code proves:

```lean
ρ(g) ρ(h) = CommutatorPhase ρ w • ρ(h) ρ(g)
```

and packages this as a `FiniteSizeAnomaly`.  Tensoring over `L` sites gives
the finite-chain phase `(CommutatorPhase ρ w) ^ L`.

The resulting projective-symmetry LSM obstruction is:

```lean
theorem finite_size_LSM_from_projective_rep
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft : SymmetryPreservesGroundSpace Ham ...)
    (hright : SymmetryPreservesGroundSpace Ham ...) :
    False
```

In physics language: a commuting pair of projective onsite symmetries supplies
the anomaly phase directly.  If the finite chain length is incompatible with
the anomaly period, then a unique ground-state ray preserved by those
finite-chain symmetries is impossible.

The repository also now includes a concrete two-dimensional Pauli witness:
`Qubit = Fin 2 → ℂ`, with Pauli `X` and `Z` satisfying `Z X = - X Z`.  This
packages the standard spin-half finite-size anomaly as `pauliFiniteSizeAnomaly`
and reuses the tensor-power obstruction when `orderOf (-1) ∤ L`.  Since the
formalization also proves `orderOf (-1 : ℂˣ) = 2`, this is available directly
as an odd-chain obstruction.
The same Pauli pair is also packaged as a concrete projective representation of
the Klein four group, with explicit cocycle table and projective commutator
phase `-1`.

Combining this with eigenspace preservation gives the strongest current
physics-facing theorem:

```lean
theorem finite_size_LSM_from_projective_rep_of_commuting_symmetries
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (HamOp : ChainHilbert L H →ₗ[ℂ] ChainHilbert L H)
    (E0 : ℂ)
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine (EigenspaceSet HamOp E0))
    (hleft_comm : U_g.comp HamOp = HamOp.comp U_g)
    (hright_comm : U_h.comp HamOp = HamOp.comp U_h) :
    False
```

In physics language:

```text
projective anomaly
+ incompatible chain length
+ unique selected ground-state ray
+ finite-chain symmetry operators commute with H
=> contradiction
```

The theorem still does not prove that `E0` is the lowest energy, nor does it
formalize locality, spectral gaps, or thermodynamic limits.
