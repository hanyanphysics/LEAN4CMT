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

- Defined a `ProjectiveRep` with invertible local symmetry operators:

```lean
ρ : G → H ≃ₗ[ℂ] H
cocycle : G → G → ℂˣ
```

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

theorem tprod_eq_tprod_uniform_common_eigenvalue :
    PiTensorProduct.tprod ℂ (fun _ : Fin L => w) =
      PiTensorProduct.tprod ℂ (fun _ : Fin L => v) →
    ∃ χ : ℂˣ, w = (χ : ℂ) • v
```

The sitewise lemmas assume the reference tensor has no zero factors.  The
uniform lemma assumes a nonempty chain and a nonzero reference local factor.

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

### Abstract Finite-Size Anomaly Obstruction

File:

```text
LSM/LSM/FiniteSizeAnomaly.lean
```

Completed:

- Defined `CommonEigenvectorFor` for two invertible linear operators.
- Defined `InvariantStateLineFor` and `UniqueInvariantStateLineFor`, abstract
  line-level substitutes for a future unique symmetric ground-state sector.
- Defined `FiniteSizeAnomaly`, a packaged pair of operators satisfying a
  scalar commutation relation.
- Proved the bridge from a unique invariant state line to a common
  eigenvector:

```lean
theorem of_unique_invariant_state_line :
    UniqueInvariantStateLineFor left right State v →
    CommonEigenvectorFor left right v
```

- Proved that a nonzero common eigenvector forces the scalar commutator phase
  to be trivial:

```lean
theorem phase_eq_one_of_commutation
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (phase : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hv : CommonEigenvectorFor left right v) :
    phase = 1
```

- Proved the finite-size anomaly obstruction:

```lean
theorem no_common_eigenvector_of_power_phase_ne_one
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        ((ω ^ L : ℂˣ) : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hωL : ω ^ L ≠ 1) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v
```

- Proved the finite-order/noncommensurability helper:

```lean
theorem phase_power_ne_one_of_order_not_dvd
    (ω : ℂˣ) {L : ℕ} (hL : ¬ orderOf ω ∣ L) :
    ω ^ L ≠ 1
```

- Constructed concrete finite-chain tensor-power operators:

```lean
noncomputable def tensorPowerOperator {L : ℕ} (op : H ≃ₗ[ℂ] H) :
    ChainHilbert L H ≃ₗ[ℂ] ChainHilbert L H
```

- Proved that local anomalous commutation accumulates over the finite chain:

```lean
theorem tensorPowerOperator_commutation
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (ω : ℂ) • right.toLinearMap.comp left.toLinearMap) :
    (tensorPowerOperator (L := L) left).toLinearMap.comp
        (tensorPowerOperator (L := L) right).toLinearMap =
      ((ω ^ L : ℂˣ) : ℂ) •
        (tensorPowerOperator (L := L) right).toLinearMap.comp
          (tensorPowerOperator (L := L) left).toLinearMap
```

- Packaged this as a finite-chain anomaly:

```lean
noncomputable def tensorPowerAnomaly
    {L : ℕ} (A : FiniteSizeAnomaly H) :
    FiniteSizeAnomaly (ChainHilbert L H)
```

- Proved direct obstruction wrappers for the concrete tensor-power anomaly:

```lean
theorem tensorPowerAnomaly_no_common_eigenvector_of_phase_ne_one :
    A.phase ^ L ≠ 1 →
    ¬ ∃ Ψ : ChainHilbert L H,
      (tensorPowerAnomaly (L := L) A).CommonEigenvector Ψ

theorem tensorPowerAnomaly_no_common_eigenvector_of_order_not_dvd :
    ¬ orderOf A.phase ∣ L →
    ¬ ∃ Ψ : ChainHilbert L H,
      (tensorPowerAnomaly (L := L) A).CommonEigenvector Ψ

theorem tensorPowerAnomaly_no_unique_invariant_state_line_of_order_not_dvd :
    ¬ orderOf A.phase ∣ L →
    ¬ ∃ (State : ChainHilbert L H → Prop) (Ψ : ChainHilbert L H),
      (tensorPowerAnomaly (L := L) A).UniqueInvariantStateLine State Ψ
```

This route-1 result applies to arbitrary chain vectors, not only product
states, at the level of an abstract unique invariant state line.

### Invariant Subspace Layer

File:

```text
LSM/LSM/InvariantSubspace.lean
```

Completed:

- Defined `InvariantUnder` for a set preserved by a linear map.
- Defined `InvariantUnderPair` for a set preserved by two linear maps.
- Defined `OneDimensionalLine`, meaning a set equal to the span of a nonzero
  vector.
- Defined `UniqueInvariantLineFor`, the set/subspace version of a
  one-dimensional invariant sector.

The finite-size anomaly route now also proves:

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

### Abstract Ground-State Space Layer

File:

```text
LSM/LSM/GroundSpace.lean
```

Completed:

- Defined `GroundSpaceData` with primitive carrier `Set H`.
- Defined `UniqueGroundStateLine`.
- Defined `PreservesGroundSpace`.
- Proved that a unique ground-state line preserved by two operators gives a
  one-dimensional invariant line:

```lean
theorem unique_ground_state_line_gives_unique_invariant_line :
    UniqueGroundStateLine GS →
    PreservesGroundSpace U GS →
    PreservesGroundSpace V GS →
    UniqueInvariantLineFor U V GS
```

### Abstract Hamiltonian Layer

File:

```text
LSM/LSM/Hamiltonian.lean
```

Completed:

- Defined a minimal `Hamiltonian` with primitive `op` and `groundSpace`.
- Defined `SymmetryPreservesGroundSpace`.
- Proved the first Hamiltonian-level finite-size LSM obstruction:

```lean
theorem finite_size_LSM
    (A : FiniteSizeAnomaly H)
    (Ham : Hamiltonian (ChainHilbert L H))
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

This is a genuine abstract ground-state-line LSM statement, but it still treats
the ground space as primitive and does not yet derive it from spectra, locality,
or a gap assumption.

### Lightweight Eigenspace Preservation Layer

File:

```text
LSM/LSM/SpectralGroundSpace.lean
```

Completed:

- Defined the ordinary energy-`E` eigenspace as a set:

```lean
def EigenspaceSet (T : H →ₗ[ℂ] H) (E : ℂ) : Set H :=
  {ψ : H | T ψ = E • ψ}
```

- Proved that a commuting symmetry preserves each eigenspace:

```lean
theorem invariant_eigenspace_of_commute
    (hcomm : U.comp T = T.comp U) :
    InvariantUnder U (EigenspaceSet T E)
```

- Added `SpectralGroundSpaceData`, which identifies a selected primitive
  ground-state sector with an eigenspace without formalizing lowest energy.
- Proved the generic finite-size theorem with symmetry assumptions stated as
  commutation with the Hamiltonian operator:

```lean
theorem finite_size_LSM_of_commuting_symmetries
    (A : FiniteSizeAnomaly H)
    (HamOp : ChainHilbert L H →ₗ[ℂ] ChainHilbert L H)
    (E0 : ℂ)
    (hL : ¬ orderOf A.phase ∣ L)
    (hunique : UniqueGroundStateLine (EigenspaceSet HamOp E0))
    (hleft_comm : U_left.comp HamOp = HamOp.comp U_left)
    (hright_comm : U_right.comp HamOp = HamOp.comp U_right) :
    False
```

Physics meaning:

```text
finite-size anomaly
+ unique selected energy-sector ray
+ finite-chain anomaly symmetries commute with the Hamiltonian
+ chain length incompatible with anomaly period
=> contradiction
```

### Projective Symmetry to Anomaly Bridge

File:

```text
LSM/LSM/ProjectiveToAnomaly.lean
```

Completed:

- Defined `ProjectivePhaseWitness`, a commuting pair of group elements in a
  projective representation.
- Defined the projective commutator phase:

```lean
def CommutatorPhase (ρ : ProjectiveRep G H)
    (w : ProjectivePhaseWitness ρ) : ℂˣ :=
  ρ.cocycle w.g w.h * (ρ.cocycle w.h w.g)⁻¹
```

- Proved that the projective representatives obey the local anomaly algebra:

```lean
theorem projective_rep_commutation :
    (ρ.ρ w.g).toLinearMap.comp (ρ.ρ w.h).toLinearMap =
      (CommutatorPhase ρ w : ℂ) •
        (ρ.ρ w.h).toLinearMap.comp (ρ.ρ w.g).toLinearMap
```

- Packaged this local anomaly as the existing `FiniteSizeAnomaly` structure:

```lean
def projective_rep_gives_local_anomaly
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    FiniteSizeAnomaly H
```

- Proved phase accumulation for the projective symmetry pair:

```lean
theorem projective_rep_anomaly_accumulates :
    U_g U_h = (CommutatorPhase ρ w)^L U_h U_g
```

- Proved the projective-symmetry version of the abstract finite-size LSM
  obstruction:

```lean
theorem finite_size_LSM_from_projective_rep
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (Ham : Hamiltonian (ChainHilbert L H))
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft : SymmetryPreservesGroundSpace Ham ...)
    (hright : SymmetryPreservesGroundSpace Ham ...) :
    False
```

Physics meaning:

```text
commuting projective onsite symmetry pair
=> anomaly phase
=> finite-chain anomaly phase
=> no unique symmetry-preserved ground-state ray
   when the chain length is incompatible with the anomaly period
```

- Proved the strongest current projective-symmetry theorem, where the physical
  symmetry assumptions are written as commutation with the Hamiltonian:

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

Physics meaning:

```text
commuting projective onsite symmetry pair
=> anomaly phase
=> if the finite-chain symmetries commute with H,
   they preserve the selected energy eigenspace
=> no unique ground-state ray at incompatible chain length
```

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

The current proof first uses translation invariance to choose a nonzero common
local factor `φ`, then applies the uniform pure-tensor proportionality theorem.
That theorem is still proved by choosing dual functionals on all sites except
one, normalized to be `1` on the corresponding nonzero reference factor.
Contracting the tensor equality isolates the remaining local factor.  The
scalar obtained by contracting the transformed factors is nonzero, because
otherwise the isolated original factor would be zero.  Mathlib supplies the
normalized dual functionals because every complex vector space is free, hence
projective.

## Recommended Next Implementation Plan

### Step 1: Choose the Next Physics Layer

The projective-symmetry-to-anomaly bridge, tensor-power anomaly, invariant-line
bridge, abstract ground-state-line LSM theorem, and commutation-to-eigenspace
bridge are now available.  The next target is one of:

1. instantiate the projective anomaly with a concrete finite-dimensional
   clock/shift or cyclic-group model;
2. construct a more physical translation/twist pair and prove its commutator
   phase is `omega ^ L`; or
3. refine the Hamiltonian layer toward self-adjointness, real energies, and
   eventually spectral gaps.

The obstruction then requires:

```text
omega ^ L /= 1
```

or, if `omega` has finite order `n`:

```text
n does not divide L
```

This finite-size route now goes beyond product states and reaches an abstract
Hamiltonian eigenspace theorem.  It still does not include locality, spectral
gaps, or a proof that the selected energy is the lowest spectral value.
