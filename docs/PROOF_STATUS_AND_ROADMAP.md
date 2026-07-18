# Proof Status and Roadmap

This is the exhaustive declaration-level development record.  For the concise,
authoritative result set and the canonical proof route, start with
[`RESULTS.md`](RESULTS.md).  The ambient-class, central-extension, quaternion,
and Pauli-lift sections below are retained alternative derivations; they are not
all prerequisites of the canonical no-ambient endpoint.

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

### Concrete Pauli Spin-Half Finite-Size Anomaly

File:

```text
LSM/LSM/PauliAnomaly.lean
```

Completed:

- Defined the concrete two-dimensional coordinate model:

```lean
abbrev Qubit := Fin 2 → ℂ
```

- Defined Pauli `X` and `Z` as linear equivalences:

```lean
def pauliX : Qubit ≃ₗ[ℂ] Qubit
def pauliZ : Qubit ≃ₗ[ℂ] Qubit
```

- Proved the local anticommutation relation:

```lean
theorem pauliZX_anticommute :
    pauliZ.toLinearMap.comp pauliX.toLinearMap =
      ((-1 : ℂˣ) : ℂ) • pauliX.toLinearMap.comp pauliZ.toLinearMap
```

- Packaged it as a finite-size anomaly and inherited the existing tensor-power
  obstruction:

```lean
def pauliFiniteSizeAnomaly : FiniteSizeAnomaly Qubit

theorem pauli_tensorPower_no_unique_invariant_line_of_order_not_dvd :
    ¬ orderOf ((-1 : ℂˣ)) ∣ L →
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).left.toLinearMap
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).right.toLinearMap
          S
```

The file also proves the period computation and odd-chain specialization:

```lean
theorem orderOf_neg_one_complex_units :
    orderOf ((-1 : ℂˣ)) = 2

theorem pauli_tensorPower_no_unique_invariant_line_of_odd :
    Odd L →
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).left.toLinearMap
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).right.toLinearMap
          S
```

This concretizes the finite-size branch with the standard Pauli `Z X = - X Z`
anomaly.  It is separate from the MPS branch's still-missing task of deriving
physical-index tensor covariance and the injective/canonical-form route.

### Concrete Pauli Hamiltonian Corollaries

File:

```text
LSM/LSM/PauliHamiltonian.lean
```

Completed:

- Proved the odd-chain Hamiltonian-level Pauli obstruction with primitive
  ground-sector preservation:

```lean
theorem pauli_finite_size_LSM_of_odd :
    (Ham : Hamiltonian (ChainHilbert L Qubit)) →
    Odd L →
    UniqueGroundStateLine Ham.groundSpace →
    SymmetryPreservesGroundSpace Ham (tensorPowerOperator pauliZ).toLinearMap →
    SymmetryPreservesGroundSpace Ham (tensorPowerOperator pauliX).toLinearMap →
    False
```

- Proved the corresponding selected-eigenspace form whose symmetry assumptions
  are written as commutation with the Hamiltonian operator:

```lean
theorem pauli_finite_size_LSM_of_commuting_symmetries_odd :
    (HamOp : ChainHilbert L Qubit →ₗ[ℂ] ChainHilbert L Qubit) →
    (E0 : ℂ) →
    Odd L →
    UniqueGroundStateLine (EigenspaceSet HamOp E0) →
    (tensorPowerOperator pauliZ).toLinearMap.comp HamOp =
      HamOp.comp (tensorPowerOperator pauliZ).toLinearMap →
    (tensorPowerOperator pauliX).toLinearMap.comp HamOp =
      HamOp.comp (tensorPowerOperator pauliX).toLinearMap →
    False
```

This closes a concrete finite-size/Hamiltonian endpoint for the Pauli
spin-half anomaly.  It is still not a locality, self-adjointness, spectral-gap,
or thermodynamic-limit theorem.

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

## Abstract MPS Class Layer

Files:

```text
LSM/MPS/ProjectiveClass.lean
LSM/MPS/CocycleClass.lean
LSM/MPS/ProjectiveRepMultiplier.lean
LSM/MPS/LinearLiftProjectiveRep.lean
LSM/MPS/PhysicalVirtualRelation.lean
LSM/MPS/TranslationInvariantMPS.lean
LSM/MPS/MPS_LSM.lean
LSM/MPS/SpinHalfZ2.lean
LSM/MPS/SymmetryIntertwiner.lean
LSM/MPS/HomVirtualAction.lean
LSM/MPS/HomTensorBridge.lean
LSM/MPS/HomTensorMultiplierBridge.lean
LSM/MPS/HomTensorRepBridge.lean
LSM/MPS/FullLSMInterface.lean
LSM/MPS/SpinHalfKlein.lean
LSM/MPS/LinearLiftKleinBridge.lean
LSM/MPS/CentralExtensionLift.lean
LSM/MPS/CoordinateHomTensor.lean
LSM/MPS/SymmetricTensor.lean
```

Completed:

- Defined a minimal abstract projective-class interface:

```lean
class ProjectiveClassGroup (Class : Type u) extends Zero Class, Sub Class
```

This is a small stand-in for the additive group of projective classes, morally
`H^2(G, U(1))`.  The current interface only assumes the identity needed for the
first MPS obstruction, `c - c = 0`.

- Defined a cocycle-to-class interface:

```lean
class ProjectiveCocycleClassGroup
def projectiveCocycleClass
theorem projectiveCocycleClass_mul_inv
```

This is a lightweight stand-in for the quotient map from concrete cocycles to
cohomology classes.  It assumes the class rule needed by the MPS relation:

```text
class(omegaL * omegaR^{-1}) = class(omegaL) - class(omegaR)
```

- Added the restricted multiplier/classifier interface needed for the corrected
  cohomology route:

```lean
structure ProjectiveMultiplier
def ProjectiveMultiplier.mulInv
def ProjectiveMultiplier.pullback
theorem ProjectiveMultiplier.pullback_mulInv_cocycle
def ProjectiveMultiplier.Cohomologous
theorem ProjectiveMultiplier.cohomologous_refl
class ProjectiveMultiplierClassGroup
def projectiveMultiplierClass
theorem projectiveMultiplierClass_congr
theorem projectiveMultiplierClass_mul_inv
class ProjectiveMultiplierClassPullbackCompatible
theorem projectiveMultiplierClass_pullback
```

Unlike `ProjectiveCocycleClassGroup`, this interface classifies only data that
satisfies the projective multiplier associativity law.  The finite Klein-four
classifier is now implemented in `SpinHalfKlein.lean`.  Pullback compatibility
is exposed as a named interface, so later continuous-group cohomology work has a
precise theorem target.  A full continuous-group cohomology quotient remains a
later theorem.

- Added the projective-representation-to-multiplier bridge:

```lean
def ProjectiveRep.pullback
def ProjectiveRep.toMultiplier
theorem ProjectiveRep.toMultiplier_pullback_cocycle
```

For projective representations on a nontrivial complex module, associativity of
linear-map composition forces the cocycle identity, so the representation now
supplies an actual `ProjectiveMultiplier`.  This removes another handoff point
between representation-level physical symmetry data and the restricted
multiplier classifier.

- Added the generic linear-lift-to-projective-representation bridge:

```lean
structure LinearLiftProjectiveData
def LinearLiftProjectiveData.toProjectiveRep
theorem LinearLiftProjectiveData.toProjectiveRep_rho
theorem LinearLiftProjectiveData.toProjectiveRep_cocycle
```

This formalizes the algebraic core of the double-cover construction: a linear
representation of a cover, a section of the base group, and a scalar
multiplication defect produce a projective representation of the base group.
It does not yet prove the ambient `SO(3)`/`SU(2)` topology or cohomology
classifier.

- Added the linear-lift physical-input bridge for the ambient Klein MPS route:

```lean
def KleinLinearLiftRepresentativesAnticommute
theorem KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
structure KleinLinearLiftCentralSignWitness
theorem KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
structure HomMPSTensorLinearLiftPhysicalCovariance
def HomMPSTensorLinearLiftPhysicalCovariance.toHomMPSTensorRepCovariance
theorem hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
theorem hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
structure KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData
theorem klein_detected_compatible_ambient_linear_lift_physical_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_linear_lift_physical_reduction_data
structure KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData
theorem klein_detected_compatible_ambient_linear_lift_central_sign_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_linear_lift_central_sign_reduction_data
```

This lets cover-linear physical symmetry data feed directly into the existing
finite-Klein ambient MPS contradiction after conversion to the induced
projective representation.  The central-sign variant derives restricted
anticommutation from cover multiplication plus a sign element acting as `-id`.
It still assumes the Klein subgroup and pullback compatibility data; the
continuous `SO(3)`/`SU(2)` theorem remains future work.

- Added the central-extension lift bridge:

```lean
structure CentralExtensionLinearLiftData
def CentralExtensionLinearLiftData.sectionDefect
theorem CentralExtensionLinearLiftData.projection_sectionDefect
def CentralExtensionLinearLiftData.toLinearLiftProjectiveData
def CentralExtensionLinearLiftData.toProjectiveRep
structure KleinCentralExtensionSignWitness
def KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness
theorem centralExtension_projectiveRep_ambient_class_eq_spinHalf_of_klein_sign
theorem centralExtension_projectiveRep_no_trivial_ambient_class_of_klein_sign
theorem centralExtension_ambient_class_eq_spinHalf_of_klein_sign
theorem centralExtension_no_trivial_ambient_class_of_klein_sign
structure CentralExtensionSpinHalfClassifierData
theorem CentralExtensionSpinHalfClassifierData.projectiveRep_ambient_class_eq_spinHalf
theorem CentralExtensionSpinHalfClassifierData.projectiveRep_no_trivial_ambient_class
theorem CentralExtensionSpinHalfClassifierData.ambient_class_eq_spinHalf
theorem CentralExtensionSpinHalfClassifierData.no_trivial_ambient_class
structure HomMPSTensorCentralExtensionPhysicalCovariance
def HomMPSTensorCentralExtensionPhysicalCovariance.toHomMPSTensorLinearLiftPhysicalCovariance
theorem hom_mps_tensor_central_extension_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
structure KleinDetectedCompatibleAmbientCentralExtensionSignReductionData
theorem klein_detected_compatible_ambient_central_extension_sign_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_central_extension_sign_reduction_data
structure CentralExtensionClassifiedMPSReductionData
theorem central_extension_classified_mps_lsm_contradiction_of_reduction
theorem no_central_extension_classified_mps_reduction_data
structure CentralExtensionFullLSMReductionData
def CentralExtensionFullLSMReductionData.toCentralExtensionClassifiedMPSReductionData
theorem central_extension_full_lsm_contradiction_of_reduction
theorem no_central_extension_full_lsm_reduction_data
abbrev QuaternionKleinCover
def quaternionKleinProjection
def quaternionKleinSection
def quaternionKleinSign
structure QuaternionKleinLiftData
def QuaternionKleinLiftData.toCentralExtensionLinearLiftData
def QuaternionKleinLiftData.toCentralExtensionSpinHalfClassifierData
structure QuaternionKleinSubcoverData
def QuaternionKleinSubcoverData.standard
def QuaternionKleinSubcoverData.toKleinCentralExtensionSignWitness
def QuaternionKleinSubcoverData.toCentralExtensionSpinHalfClassifierData
structure QuaternionSubcoverFullLSMReductionData
def QuaternionSubcoverFullLSMReductionData.toCentralExtensionFullLSMReductionData
theorem quaternion_subcover_full_lsm_contradiction_of_reduction
theorem no_quaternion_subcover_full_lsm_reduction_data
structure QuaternionKleinFullLSMReductionData
def QuaternionKleinFullLSMReductionData.toQuaternionSubcoverFullLSMReductionData
theorem quaternion_klein_full_lsm_contradiction_of_reduction
theorem no_quaternion_klein_full_lsm_reduction_data
structure QuaternionKleinLiftFullLSMReductionData
def QuaternionKleinLiftFullLSMReductionData.toHomMPSTensorCentralExtensionPhysicalCovariance
def QuaternionKleinLiftFullLSMReductionData.toQuaternionKleinFullLSMReductionData
theorem quaternion_klein_lift_full_lsm_contradiction_of_reduction
theorem no_quaternion_klein_lift_full_lsm_reduction_data
def transportLinearEquiv
def QuaternionKleinLiftData.transport
def quaternionPauliHomLiftData
def quaternionPauliHomProjectiveRep
structure QuaternionPauliHomFullLSMReductionData
def QuaternionPauliHomFullLSMReductionData.toQuaternionKleinLiftFullLSMReductionData
theorem quaternion_pauli_hom_full_lsm_contradiction_of_reduction
theorem no_quaternion_pauli_hom_full_lsm_reduction_data
structure ProjectiveRepLinearConjugacy
def ProjectiveRepLinearConjugacy.pullback
theorem ProjectiveRepLinearConjugacy.cocycle_eq
theorem ProjectiveRepLinearConjugacy.multiplierClass_eq
theorem ProjectiveRepLinearConjugacy.pullback_multiplierClass_eq
theorem projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_commutator
theorem projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
theorem hom_mps_tensor_linear_lift_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
theorem hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
structure KleinDetectedAmbientCentralExtensionTranslatedSignReductionData
theorem klein_detected_ambient_central_extension_translated_sign_lsm_contradiction_of_reduction
theorem no_klein_detected_ambient_central_extension_translated_sign_reduction_data
structure CentralExtensionTranslatedFullLSMReductionData
def CentralExtensionTranslatedFullLSMReductionData.toCentralExtensionFullLSMReductionData
theorem central_extension_translated_full_lsm_contradiction_of_reduction
theorem no_central_extension_translated_full_lsm_reduction_data
structure QuaternionSubcoverTranslatedFullLSMReductionData
def QuaternionSubcoverTranslatedFullLSMReductionData.toQuaternionSubcoverFullLSMReductionData
theorem quaternion_subcover_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_subcover_translated_full_lsm_reduction_data
structure QuaternionKleinTranslatedFullLSMReductionData
def QuaternionKleinTranslatedFullLSMReductionData.toQuaternionKleinFullLSMReductionData
def QuaternionKleinTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem quaternion_klein_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_klein_translated_full_lsm_reduction_data
theorem quaternion_klein_translated_full_lsm_contradiction_of_reduction_no_ambient_class
theorem no_quaternion_klein_translated_full_lsm_reduction_data_no_ambient_class
structure QuaternionKleinLiftTranslatedFullLSMReductionData
def QuaternionKleinLiftTranslatedFullLSMReductionData.toQuaternionKleinLiftFullLSMReductionData
def QuaternionKleinLiftTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_klein_lift_translated_full_lsm_reduction_data
theorem quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction_no_ambient_class
theorem no_quaternion_klein_lift_translated_full_lsm_reduction_data_no_ambient_class
structure QuaternionSubcoverDetectedTranslatedFullLSMReductionData
theorem quaternion_subcover_detected_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_subcover_detected_translated_full_lsm_reduction_data
structure HomMPSTensorRepCovarianceNoAmbientClass
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
structure HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
structure KleinDetectedAmbientCentralExtensionRestrictedSignReductionData
theorem klein_detected_ambient_central_extension_restricted_sign_lsm_contradiction_of_reduction
structure QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_subcover_restricted_translated_full_lsm_reduction_data
structure QuaternionPauliHomTranslatedFullLSMReductionData
def QuaternionPauliHomTranslatedFullLSMReductionData.toQuaternionPauliHomFullLSMReductionData
def QuaternionPauliHomTranslatedFullLSMReductionData.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
def QuaternionPauliHomTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_pauli_hom_translated_full_lsm_reduction_data
theorem quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction_no_ambient_class
theorem no_quaternion_pauli_hom_translated_full_lsm_reduction_data_no_ambient_class
```

This derives the lower-level section defect from a cover projection and section,
proves the defect lies in the projection kernel, proves the induced ambient
projective class is the spin-half class from finite-Klein central-sign data, and
then reuses the existing linear-lift and finite-Klein MPS contradiction route.
`CentralExtensionSpinHalfClassifierData` packages the final external theorem
target: pullback compatibility for the detected Klein subgroup plus the
cover-level central sign.  `CentralExtensionFullLSMReductionData` is the current
top-level formal endpoint after excluding the analytic
unique-gapped-ground-state-to-MPS chain: it is a thin wrapper that converts to
`CentralExtensionClassifiedMPSReductionData` and immediately gives the same
contradiction.  The remaining continuous-group task is to construct the
classifier package for the actual `SU(2) → SO(3)` setting and prove the
corresponding cohomology classifier/pullback compatibility.

The finite subgroup cover part of that classifier route is now concrete:
`QuaternionKleinCover` is Mathlib's `QuaternionGroup 2`, equipped with a
projection to `KleinFour`, a section, and the central sign `a 2`.  Any linear
representation of this concrete cover whose central sign acts by `-id` now
produces `CentralExtensionLinearLiftData` and
`CentralExtensionSpinHalfClassifierData` for the identity-detected Klein
subgroup.  `QuaternionKleinSubcoverData` now packages the same finite `Q₈`
subcover inside an arbitrary ambient central extension: a homomorphism from the
concrete quaternion cover into the ambient cover, compatible sections over the
detected Klein subgroup, and the central sign acting by `-id` derive the
central-sign witness and classifier package used by the full MPS reduction.
The finite-specialized `QuaternionKleinFullLSMReductionData` endpoint sets the
symmetry group to `KleinFour` and the detected subgroup map to the identity, so
pullback compatibility is no longer an input field.  The more concrete
`QuaternionKleinLiftFullLSMReductionData` endpoint starts directly from
`QuaternionKleinLiftData (VR →ₗ[ℂ] VL)` and the Hom-space tensor covariance
fields, then packages the standard identity `Q₈ -> V₄` subcover internally.
`QuaternionPauliHomFullLSMReductionData` removes one more abstract field in the
finite Hom-space model: it transports the explicit Pauli `Q₈` lift on `Qubit`
to the Hom space through a supplied linear equivalence
`(VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit`.  `ProjectiveRepLinearConjugacy` proves that an
explicit linear equivalence intertwining the left and right virtual projective
actions forces equality of their cocycles and multiplier classes.  The
`CentralExtensionTranslatedFullLSMReductionData`, translated quaternion-subcover
endpoints, and `QuaternionPauliHomTranslatedFullLSMReductionData` use this to
replace the raw `translation_virtual_class` field by explicit virtual
translation conjugacy.  The restricted detected route goes further:
`KleinDetectedAmbientCentralExtensionTranslatedSignReductionData` and
`QuaternionSubcoverDetectedTranslatedFullLSMReductionData` prove the
contradiction by restricting to the detected Klein subgroup, using the concrete
finite Klein classifier there.  These endpoints no longer require
`ProjectiveMultiplierClassPullbackCompatible` for the contradiction itself.
`RestrictedDetectedKleinRoute.lean` removes one more bookkeeping assumption:
`HomMPSTensorRepCovarianceNoAmbientClass` and
`QuaternionSubcoverRestrictedTranslatedFullLSMReductionData` keep the ambient
Hom tensor data as raw projective representations and invoke
`ProjectiveMultiplierClassGroup` only over the restricted finite `KleinFour`.
Thus the strongest restricted contradiction needs neither ambient pullback
compatibility nor an ambient `ProjectiveMultiplierClassGroup G
Z2ProjectiveClass` instance.  It still does not construct the ambient
continuous `SU(2) → SO(3)` cover or identify the full ambient cohomology class.
The same file now exposes direct no-ambient representation-level detector
wrappers:
`hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_commutator_no_ambient_class`
and
`hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_anticommute_no_ambient_class`,
plus the corresponding projective-cocycle-table and multiplier-cocycle-table
variants.
They package the same assumptions as
`KleinDetectedRepCommutatorRestrictedReductionData` and
`KleinDetectedRepAnticommutingRestrictedReductionData`, plus
`KleinDetectedRepCocycleRestrictedReductionData` and
`KleinDetectedRepMultiplierCocycleRestrictedReductionData`, so callers can
supply a raw restricted Klein commutator sign, anticommuting projective
representatives, concrete projective cocycle table, or concrete multiplier
cocycle table without first constructing central-extension or quaternion lift
data.
The concrete Pauli-Hom translated endpoint also feeds this no-ambient route
directly through
`QuaternionPauliHomTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData`,
so the explicit transported Pauli `Q₈` lift has both the older finite full
contradiction wrapper and the restricted no-ambient wrapper.  The finite
translated quaternion-subcover and concrete quaternion-lift endpoints now have
the same direct no-ambient wrappers through
`QuaternionKleinTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData`
and
`QuaternionKleinLiftTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData`.

- Defined the class-level MPS physical-virtual relation:

```lean
structure PhysicalVirtualRelation
```

with the relation:

```lean
physicalClass = virtualLeftClass - virtualRightClass
```

- Defined translation-invariant MPS class data, where translation identifies
the left and right virtual classes.

- Proved the first MPS class-level theorem:

```lean
theorem translation_invariant_mps_trivial_physical_class :
    D.relation.physicalClass = 0
```

Physics meaning:

```text
physical class = virtual left - virtual right
+ one-site translation identifies virtual left and virtual right
=> physical class is trivial
```

- Defined an abstract nontrivial spin-half physical class and proved:

```lean
theorem MPS_LSM : False
```

from translation-invariant MPS class data whose physical class is the
nontrivial spin-half class.

- Added a minimal two-element class model:

```lean
inductive Z2ProjectiveClass
```

with a distinguished nonzero `spinHalf` element, and proved the specialized
theorem:

```lean
theorem MPS_LSM_z2_spinHalf : False
```

- Added a lightweight tensor-facing bridge:

```lean
structure MPSTensor
structure SymmetricMPSTensorClassData
structure TranslationInvariantSymmetricMPSTensorData
```

Here an MPS tensor is represented by its coefficient function with one physical
index and two virtual indices.  A symmetric tensor is packaged with the
class-level physical-virtual relation that a future tensor-level proof should
derive.

- Proved the tensor-shaped wrappers:

```lean
theorem translation_invariant_symmetric_mps_tensor_trivial_physical_class
theorem MPS_LSM_of_symmetric_tensor
theorem MPS_LSM_z2_spinHalf_of_symmetric_tensor
```

- Added an intertwiner-level symmetry bridge:

```lean
structure ProjectiveAction
structure SymmetryIntertwiner
theorem covariance_implies_matching_cocycle
```

This layer models the virtual symmetry as one already-combined projective
action.  A nonzero coherently covariant intertwiner forces equality of the
physical and combined-virtual cocycles:

```text
physical covariance on a nonzero intertwiner orbit
=> physical cocycle = combined virtual cocycle
```

- Added explicit class bookkeeping:

```lean
structure IntertwinerPhysicalVirtualClassData
def IntertwinerPhysicalVirtualClassData.toPhysicalVirtualRelation
theorem covariant_intertwiner_physical_virtual_relation
```

The class bridge still assumes the relevant class equalities explicitly,
because `ProjectiveClassGroup` is currently an abstract label interface and is
not yet constructed as a quotient of cocycles.

- Added a derived cocycle-class physical-virtual relation:

```lean
structure PhysicalVirtualCovariantIntertwiner
theorem physical_cocycle_eq_combined_virtual_cocycle
theorem physical_virtual_relation_of_covariant_intertwiner
def PhysicalVirtualCovariantIntertwiner.toPhysicalVirtualRelation
```

This layer assumes a concrete combined virtual cocycle formula

```text
omega_combined = omega_left * omega_right^{-1}
```

and derives

```text
[omega_phys] = [omega_left] - [omega_right]
```

from nonzero coherent covariance plus the cocycle-class rule above.

- Derived the combined Hom-space virtual action from explicit left and right
  virtual projective representations:

```lean
def homConjugationLinearEquiv
def homVirtualProjectiveRep
```

On `VR →ₗ[ℂ] VL`, the action is

```text
X |-> V_L(g) X V_R(g)^{-1}
```

and its cocycle is now proved to be

```text
omega_left(g,h) * omega_right(g,h)^{-1}.
```

- Added the Hom-space covariance bridge:

```lean
structure HomPhysicalVirtualCovariantIntertwiner
theorem hom_physical_virtual_relation_of_covariant_intertwiner
theorem translation_invariant_hom_mps_trivial_physical_class
theorem hom_mps_lsm_z2_spinHalf
theorem translation_invariant_hom_mps_trivial_physical_class_of_virtual_conjugacy
theorem hom_mps_lsm_z2_spinHalf_of_virtual_conjugacy
```

This converts explicit left/right virtual projective actions into the existing
physical-virtual class theorem, proving

```text
[omega_phys] = [omega_left] - [omega_right].
```

- Added the pointwise Hom-space MPS tensor equation bridge:

```lean
structure HomMPSTensorCovariance
def HomMPSTensorCovariance.toHomPhysicalVirtualCovariantIntertwiner
theorem hom_mps_tensor_physical_virtual_relation
theorem translation_invariant_hom_mps_tensor_trivial_physical_class
theorem hom_mps_tensor_lsm_z2_spinHalf
theorem translation_invariant_hom_mps_tensor_trivial_physical_class_of_virtual_conjugacy
theorem hom_mps_tensor_lsm_z2_spinHalf_of_virtual_conjugacy
```

This packages the explicit tensor covariance equation

```text
rho_phys(g) A = V_L(g) A V_R(g)^{-1}
```

as pointwise Hom-space data on `VR →ₗ[ℂ] VL`, converts it to
`HomPhysicalVirtualCovariantIntertwiner`, and reuses the existing
physical-virtual class theorem.  The base Hom-space and pointwise tensor layers
now also accept explicit virtual linear conjugacy directly, deriving the needed
left/right virtual class equality internally.

- Added the restricted-multiplier Hom-space MPS tensor bridge:

```lean
structure HomMPSTensorMultiplierCovariance
theorem HomMPSTensorMultiplierCovariance.physicalPullback_cocycle_eq_virtual_mulInv
theorem hom_mps_tensor_multiplier_physical_virtual_relation
theorem translation_invariant_hom_mps_tensor_multiplier_trivial_physical_class
theorem hom_mps_tensor_multiplier_lsm_z2_spinHalf
theorem hom_mps_tensor_multiplier_pullback_trivial_physical_class
theorem hom_mps_tensor_multiplier_lsm_z2_spinHalf_of_pullback
```

This proves the same Hom-space MPS class relation through
`ProjectiveMultiplierClassGroup`, using actual multiplier witnesses for the
physical, left, and right virtual cocycles.  It avoids the intentionally broad
raw-cochain classifier interface.  The pullback theorems let the obstruction be
detected after restricting to a subgroup.

- Added the representation-level Hom-space MPS tensor bridge:

```lean
structure HomMPSTensorRepCovariance
def HomMPSTensorRepCovariance.toHomMPSTensorMultiplierCovariance
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback
theorem hom_mps_tensor_rep_lsm_of_klein_subgroup_physical_cocycle
```

This derives the physical and virtual multipliers from projective
representations.  The physical Hom-space multiplier uses the nonzero tensor as
the nonzero carrier vector, so the reduced data no longer needs a separate
physical multiplier witness.  The Klein-subgroup physical-cocycle wrapper lets a
larger-group representation input identify the restricted physical cocycle
directly with `spinHalfKleinProjectiveRep.cocycle`; the corresponding multiplier
classification is then internal.

- Added a finite coordinate-to-Hom bridge:

```lean
structure CoordinateHomTensor
def CoordinateHomTensor.toLinearMap
theorem CoordinateHomTensor.toLinearMap_apply_rightBasis
theorem CoordinateHomTensor.toLinearMap_ne_zero_of_coeff_ne_zero
structure PhysicalIndexedCoordinateTensor
def PhysicalIndexedCoordinateTensor.homMap
theorem PhysicalIndexedCoordinateTensor.homMap_apply_rightBasis
theorem PhysicalIndexedCoordinateTensor.homMap_ne_zero_of_coeff_ne_zero
def PhysicalIndexedCoordinateTensor.toMPSTensor
def CoordinateHomTensor.toHomMPSTensorCovariance
def CoordinateHomTensor.toHomMPSTensorRepCovarianceNoAmbientClass
def CoordinateHomTensor.toDetectedKleinFullNoAmbientLSMReductionData
def CoordinateHomTensor.toKleinDetectedRepCommutatorRestrictedReductionData
def CoordinateHomTensor.toKleinDetectedRepAnticommutingRestrictedReductionData
def CoordinateHomTensor.toKleinDetectedRepCocycleRestrictedReductionData
def CoordinateHomTensor.toKleinDetectedRepMultiplierCocycleRestrictedReductionData
def CoordinateHomTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
def CoordinateHomTensor.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem coordinate_hom_tensor_detected_klein_full_no_ambient_lsm_contradiction
theorem coordinate_hom_tensor_klein_rep_commutator_restricted_lsm_contradiction
theorem coordinate_hom_tensor_klein_rep_anticommuting_restricted_lsm_contradiction
theorem coordinate_hom_tensor_klein_rep_cocycle_restricted_lsm_contradiction
theorem coordinate_hom_tensor_klein_rep_multiplier_cocycle_restricted_lsm_contradiction
theorem coordinate_hom_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
def PhysicalIndexedCoordinateTensor.toHomMPSTensorRepCovarianceNoAmbientClass
def PhysicalIndexedCoordinateTensor.toDetectedKleinFullNoAmbientLSMReductionData
def PhysicalIndexedCoordinateTensor.toKleinDetectedRepCommutatorRestrictedReductionData
def PhysicalIndexedCoordinateTensor.toKleinDetectedRepAnticommutingRestrictedReductionData
def PhysicalIndexedCoordinateTensor.toKleinDetectedRepCocycleRestrictedReductionData
def PhysicalIndexedCoordinateTensor.toKleinDetectedRepMultiplierCocycleRestrictedReductionData
def PhysicalIndexedCoordinateTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
def PhysicalIndexedCoordinateTensor.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem physical_indexed_coordinate_tensor_detected_klein_full_no_ambient_lsm_contradiction
theorem physical_indexed_coordinate_tensor_klein_rep_commutator_restricted_lsm_contradiction
theorem physical_indexed_coordinate_tensor_klein_rep_anticommuting_restricted_lsm_contradiction
theorem physical_indexed_coordinate_tensor_klein_rep_cocycle_restricted_lsm_contradiction
theorem physical_indexed_coordinate_tensor_klein_rep_multiplier_cocycle_restricted_lsm_contradiction
theorem physical_indexed_coordinate_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
```

Given bases for `VL` and `VR`, plus a coefficient matrix, this constructs the
linear map `VR →ₗ[ℂ] VL` whose image of each right-basis vector is the
corresponding coefficient column in the left basis.  This is the first concrete
coefficient-level bridge into the Hom-space tensor used by the MPS obstruction.
The nonzero tensor hypothesis can now be discharged directly from a single
nonzero coordinate coefficient.
The physical-indexed version turns
`MPSTensor.coeff : Physical → LeftIndex → RightIndex → ℂ` into a family
`Physical → (VR →ₗ[ℂ] VL)` of Hom-space tensors, with the same nonzero witness
available after selecting a physical index.
`CoordinateNoAmbientBridge.lean` now also lets a coordinate Hom tensor feed the
no-ambient restricted route directly: once covariance, explicit virtual
translation, and quaternion-subcover sign data are supplied, Lean packages the
coordinate tensor into
`QuaternionSubcoverRestrictedTranslatedFullLSMReductionData` and derives the
contradiction.  The same module now also exposes selected-physical-index
wrappers for `PhysicalIndexedCoordinateTensor`, delegating to `homTensor p`.
Thus coefficient data of type
`Physical → LeftIndex → RightIndex → ℂ` can be routed to the no-ambient
endpoint after choosing the physical index and supplying the covariance/sign
data.  The same file also supports the direct raw projective-representation
detector route: a restricted Klein commutator sign, anticommuting restricted
projective representatives, equality with the concrete projective cocycle table,
or equality with the concrete multiplier cocycle table can be supplied directly,
without constructing a central-extension or quaternion-subcover lift.  Coordinate
and selected physical-index tensors can now also package directly into the unified
`DetectedKleinFullNoAmbientLSMReductionData` endpoint using
`KleinPhysicalSpinHalfDetector`.

- Added the final reduced MPS LSM interface:

```lean
structure TraditionalLSMReductionData
theorem traditional_lsm_contradiction_of_reduction
theorem no_traditional_lsm_reduction_data
```

This proves that the current formal MPS branch closes once the remaining
physics reductions supply:

```text
Hom-space tensor covariance
+ translation equality of left/right virtual classes
+ nontrivial spin-half physical class
=> contradiction
```

Physics meaning:

```text
symmetric MPS tensor data
+ physical-virtual class relation
+ one-site translation identifies virtual classes
+ nontrivial spin-half physical class
=> contradiction
```

- Added a concrete finite spin-half projective representation:

```lean
inductive KleinFour
def spinHalfKleinProjectiveRep : ProjectiveRep KleinFour Qubit
def spinHalfKleinWitness :
    ProjectivePhaseWitness spinHalfKleinProjectiveRep
theorem spinHalfKlein_commutatorPhase :
    CommutatorPhase spinHalfKleinProjectiveRep spinHalfKleinWitness = -1

theorem spinHalfKlein_tensorPower_no_unique_invariant_line_of_odd :
    Odd L →
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L)
            (projective_rep_gives_local_anomaly
              spinHalfKleinProjectiveRep spinHalfKleinWitness)).left.toLinearMap
          (tensorPowerAnomaly (L := L)
            (projective_rep_gives_local_anomaly
              spinHalfKleinProjectiveRep spinHalfKleinWitness)).right.toLinearMap
          S

theorem spinHalfKlein_finite_size_LSM_of_odd :
    (Ham : Hamiltonian (ChainHilbert L Qubit)) →
    Odd L →
    UniqueGroundStateLine Ham.groundSpace →
    SymmetryPreservesGroundSpace Ham
      (tensorPowerOperator
        (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.g)).toLinearMap →
    SymmetryPreservesGroundSpace Ham
      (tensorPowerOperator
        (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.h)).toLinearMap →
    False

theorem spinHalfKlein_finite_size_LSM_of_commuting_symmetries_odd :
    (HamOp : ChainHilbert L Qubit →ₗ[ℂ] ChainHilbert L Qubit) →
    (E0 : ℂ) →
    Odd L →
    UniqueGroundStateLine (EigenspaceSet HamOp E0) →
    U_g.comp HamOp = HamOp.comp U_g →
    U_h.comp HamOp = HamOp.comp U_h →
    False
```

This model represents the Klein-four generators by Pauli `X` and `Z`, with
`Z X = - X Z` as the projective commutator.  The Hamiltonian-facing statements
use the tensor-power representatives of the two Klein witness elements.  It also
adds:

```lean
theorem hom_mps_tensor_lsm_of_spinHalfKlein_physical_cocycle
```

which lets the Hom-space MPS contradiction use a physical-cocycle equality to
the concrete Pauli/Klein cocycle, plus a cocycle-class calibration identifying
that cocycle with `Z2ProjectiveClass.spinHalf`.

The concrete endpoint is also packaged as reduced data:

```lean
def spinHalfKleinCocycleSqrt
theorem spinHalfKleinCocycleSqrt_square
def spinHalfKleinMultiplier
theorem spinHalfKleinProjectiveRep_toMultiplier_cocycle
def kleinMultiplierCommutator
theorem kleinMultiplierCommutator_eq_one_or_neg_one
theorem kleinMultiplierCommutator_eq_of_cohomologous
def kleinMultiplierClass
theorem kleinMultiplierClass_eq_of_cohomologous
instance kleinFourMultiplierClassGroup
theorem spinHalfKlein_projectiveMultiplierClass_concrete
theorem projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_pullback
theorem projectiveMultiplier_no_trivial_ambient_class_of_klein_pullback
theorem projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_commutator
theorem projectiveMultiplier_no_trivial_ambient_class_of_klein_commutator
theorem projectiveRep_klein_pullback_class_eq_spinHalf_of_cocycle
theorem projectiveRep_ambient_class_eq_spinHalf_of_klein_cocycle
theorem projectiveRep_no_trivial_ambient_class_of_klein_cocycle
theorem projectiveRep_ambient_class_eq_spinHalf_of_klein_commutator
theorem projectiveRep_no_trivial_ambient_class_of_klein_commutator
def KleinProjectiveRepresentativesAnticommute
theorem projectiveRep_klein_commutator_eq_neg_one_of_anticommute
theorem projectiveRep_ambient_class_eq_spinHalf_of_klein_anticommute
theorem projectiveRep_no_trivial_ambient_class_of_klein_anticommute
theorem spinHalfKleinCocycleSqrt_not_multiplier
theorem projectiveCocycleClass_z2_square_eq_zero
theorem spinHalfKlein_projectiveCocycleClass_eq_zero_of_raw_cochain_classifier
theorem no_spinHalfKleinCocycleClassifier
class SpinHalfKleinCocycleClassifier
theorem spinHalfKlein_projectiveCocycleClass
class SpinHalfKleinMultiplierClassifier
theorem spinHalfKlein_projectiveMultiplierClass
instance spinHalfKleinMultiplierClassifierConcrete
theorem hom_mps_tensor_multiplier_lsm_of_spinHalfKlein_physical_multiplier
theorem hom_mps_tensor_multiplier_lsm_of_klein_subgroup_physical_multiplier
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback
theorem hom_mps_tensor_rep_lsm_of_klein_subgroup_physical_cocycle
theorem hom_mps_tensor_rep_lsm_of_ambient_virtual_class_and_klein_physical_cocycle
theorem hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_cocycle
theorem hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_commutator
structure SpinHalfKleinMultiplierReductionData
theorem spinHalfKlein_multiplier_lsm_contradiction_of_reduction
theorem no_spinHalfKlein_multiplier_reduction_data
structure KleinSubgroupMultiplierReductionData
theorem klein_subgroup_multiplier_lsm_contradiction_of_reduction
theorem no_klein_subgroup_multiplier_reduction_data
structure KleinSubgroupRepReductionData
theorem klein_subgroup_rep_lsm_contradiction_of_reduction
theorem no_klein_subgroup_rep_reduction_data
structure KleinSubgroupPhysicalCocycleReductionData
theorem klein_subgroup_physical_cocycle_lsm_contradiction_of_reduction
theorem no_klein_subgroup_physical_cocycle_reduction_data
structure KleinDetectedAmbientPhysicalCocycleReductionData
theorem klein_detected_ambient_physical_cocycle_lsm_contradiction_of_reduction
theorem no_klein_detected_ambient_physical_cocycle_reduction_data
structure KleinDetectedCompatibleAmbientPhysicalCocycleReductionData
theorem klein_detected_compatible_ambient_physical_cocycle_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_physical_cocycle_reduction_data
structure KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData
theorem klein_detected_compatible_ambient_physical_commutator_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_physical_commutator_reduction_data
theorem hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
structure KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData
theorem klein_detected_compatible_ambient_anticommuting_physical_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_anticommuting_physical_reduction_data
structure SpinHalfKleinReductionData
def SpinHalfKleinReductionData.toTraditionalLSMReductionData
theorem spinHalfKlein_lsm_contradiction_of_reduction
theorem no_spinHalfKlein_reduction_data
structure CalibratedSpinHalfKleinReductionData
theorem calibrated_spinHalfKlein_lsm_contradiction_of_reduction
theorem no_calibrated_spinHalfKlein_reduction_data
```

Thus the MPS branch now has both an abstract final reduced interface and a
finite Klein/Pauli spin-half specialization of that interface.  The named
`SpinHalfKleinCocycleClassifier` assumption isolates the calibration that would
be needed by that specialization.

The latest check also proves an important limitation of the current
`ProjectiveCocycleClassGroup` interface: since it classifies all raw
`ℂˣ`-valued two-cochains and satisfies `classOf (ωL * ωR^{-1}) =
classOf ωL - classOf ωR` globally, every pointwise square has trivial `Z₂`
class.  The concrete Klein/Pauli cocycle has a pointwise square root as a raw
cochain, so it is forced to class `0` under that interface.  Therefore the
nontrivial spin-half classifier cannot be implemented as an instance of the
current raw-cochain class map.  The restricted multiplier interface has now
been added, the Pauli/Klein cocycle is packaged as `spinHalfKleinMultiplier`,
and the raw square root is proved not to satisfy the multiplier associativity
law.  The finite Klein-four restricted classifier is implemented by the
commutator detector, and the corrected multiplier reduced data is proved
contradictory.  The detector is also proved invariant under multiplier
coboundary equivalence.  A larger symmetry group can now be tested by pulling
its physical multiplier back along a homomorphism `KleinFour →* G`.  The
representation-level wrapper now derives those multipliers from projective
representations.  The physical-cocycle wrapper goes one step closer to ordinary
projective-representation input by accepting equality of the restricted physical
cocycle with the concrete Pauli/Klein projective-representation cocycle.  The
generic projective-representation detector exposes this finite subgroup
classification independently of MPS data.  The ambient wrapper additionally
keeps the virtual-class equality in the larger group and records the required
class-pullback compatibility to transport that equality to the Klein subgroup.
That compatibility is now factored into
`ProjectiveMultiplierClassPullbackCompatible`, and a typeclass-based ambient
wrapper uses it directly.  The ambient detector theorems also conclude the
ambient physical spin-half class itself from a finite Klein restriction, and
the class-level obstruction theorems rule out a trivial ambient physical class
under those hypotheses.  The commutator-sign ambient wrapper now weakens the
physical input to the restricted Klein detector value `-1`, avoiding equality
with the full Pauli/Klein cocycle table.  The anticommutation ambient wrapper
weakens that input further to the lift-level equation `U_z U_x = - U_x U_z` for
the two restricted projective representatives, then derives the commutator
detector internally.  The generic linear-lift constructor now also packages the
cover-section-defect mechanism that produces such projective representations
from linear cover data, and the linear-lift Klein bridge feeds that data into
the ambient MPS contradiction route.  Its central-sign wrapper now derives the
physical anticommutation from cover multiplication and scalar action of the sign
element.  The central-extension wrapper now also derives the section defect from
a cover projection and section, and its direct class detector proves the induced
ambient class is spin-half and not trivial.  The central-extension spin-half
classifier package is now the named target for the eventual concrete
`SO(3)`/`SU(2)` theorem.  The remaining classifier task is the larger topology
and cohomology upgrade for identifying the full ambient class; it is not needed
for the finite detected-Klein contradiction.

The strongest current algebraic endpoint is now the full no-ambient interface:

```lean
inductive KleinPhysicalSpinHalfDetector
constructor KleinPhysicalSpinHalfDetector.cocycle
constructor KleinPhysicalSpinHalfDetector.multiplierCocycle
theorem KleinPhysicalSpinHalfDetector.to_restricted_spinHalf_class
structure DetectedKleinFullNoAmbientLSMReductionData
theorem detected_klein_full_no_ambient_lsm_contradiction_of_reduction
theorem no_detected_klein_full_no_ambient_lsm_reduction_data
def HomMPSTensorCovariance.toHomMPSTensorRepCovarianceNoAmbientClass
def HomMPSTensorMultiplierCovariance.toHomMPSTensorRepCovarianceNoAmbientClass
def HomMPSTensorRepCovariance.toHomMPSTensorRepCovarianceNoAmbientClass
def HomMPSTensorLinearLiftPhysicalCovariance.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
def HomMPSTensorCentralExtensionPhysicalCovariance.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
def SpinHalfKleinReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def CalibratedSpinHalfKleinReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def SpinHalfKleinMultiplierReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinSubgroupMultiplierReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinSubgroupRepReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinSubgroupPhysicalCocycleReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedAmbientPhysicalCocycleReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientPhysicalCocycleReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientCentralExtensionSignReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedAmbientCentralExtensionTranslatedSignReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def CentralExtensionClassifiedMPSReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def CentralExtensionFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def CentralExtensionTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionSubcoverFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionSubcoverTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionSubcoverDetectedTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedRepCommutatorRestrictedReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedRepAnticommutingRestrictedReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedRepCocycleRestrictedReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedRepMultiplierCocycleRestrictedReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedAmbientCentralExtensionRestrictedSignReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionSubcoverRestrictedTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionKleinFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionKleinTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionKleinLiftFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionKleinLiftTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionPauliHomFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionPauliHomTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
```

This packages Hom-space tensor covariance, explicit virtual translation, and a
finite restricted Klein physical detector.  The detector accepts restricted
multiplier commutator sign `-1`, anticommuting restricted projective
representatives, equality with the concrete Pauli/Klein projective cocycle, or
equality with the concrete Pauli/Klein multiplier cocycle.  The top-level
contradiction uses projective classes only over the detected finite
`KleinFour`.  All already-formal finite detected branches now converge to this
endpoint: raw commutator data, anticommuting-representative data, corrected
multiplier-table data, projective-cocycle table data, concrete raw-cocycle
Klein/Pauli data, compatible ambient representation-level
commutator/anticommuting data, linear-lift anticommuting and central-sign data,
central-extension sign data, classful translated central-extension data,
quaternion-subcover data, finite quaternion data, concrete quaternion-lift data,
and transported Pauli-Hom data.  Older classful endpoints whose stored
translation input is only virtual class equality also map to this no-ambient
endpoint once that equality is strengthened by an explicit virtual linear
conjugacy.

Current limitation:

The algebraic MPS reduction is now closed at the interface level, and
physical-indexed finite virtual-coordinate tensors can now be turned into
Hom-space linear-map families.  What remains for a full traditional LSM theorem
is not a small cocycle calculation: it is the formalization or import of deep
theorem bridges from the literature.  In particular, the project does not yet
derive the physical symmetry covariance equation for that Hom-map family,
derive left/right class equality from injectivity and translation, or prove the
injective MPS canonical/fundamental theorem, split property, or
unique-gapped-ground-state-to-MPS reduction.  Constructing the full
`SO(3)`/`SU(2)` cohomology classifier beyond the finite Klein-four witness is a
separate ambient-class upgrade, not part of the finite detected no-ambient
endpoint.

## Recommended Next Implementation Plan

### Step 1: Choose the Next Physics Layer

The projective-symmetry-to-anomaly bridge, tensor-power anomaly, invariant-line
bridge, abstract ground-state-line LSM theorem, commutation-to-eigenspace
bridge, and abstract MPS class-level obstruction are now available.  The next
target is one of:

1. formalize the physical symmetry equation on the physical-indexed Hom-map
   family and derive pointwise Hom-space covariance from it;
2. upgrade the concrete finite Klein/Pauli multiplier classifier toward a full
   `SO(3)`/`SU(2)` cohomology theorem;
3. instantiate the finite-size anomaly branch with a concrete clock/shift or
   cyclic-group model;
4. refine the Hamiltonian layer toward self-adjointness, real energies, and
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
gaps, or a proof that the selected energy is the lowest spectral value.  The
MPS route instead targets the standard translation-protected even-`L` LSM
obstruction, but currently only at the projective-class interface level.
