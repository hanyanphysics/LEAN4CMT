# Formal Results

This document is the authoritative human-readable index of the results in the
repository.  It distinguishes three things that are easy to conflate:

- a theorem proved by Lean from explicit hypotheses;
- a reduction interface that packages hypotheses expected from physics;
- a theorem that has not yet been formalized.

The strongest result currently proved is an algebraic MPS contradiction after
finite Klein-four detection.  It is not yet a complete traditional LSM theorem
starting from a local Hamiltonian with a unique gapped thermodynamic ground
state.

## Status Summary

| Layer | Status | Precise meaning |
| --- | --- | --- |
| Finite-chain projective anomaly | Proved | A nontrivial accumulated commutator phase rules out a unique invariant eigenspace line. |
| Concrete odd-chain Pauli obstruction | Proved | Tensor-power Pauli `Z` and `X` symmetries commuting with a Hamiltonian rule out a unique selected eigenspace line for odd length. |
| Hom-space virtual action | Proved | `X ↦ V_L(g) X V_R(g)⁻¹` is projective with cocycle `ω_L ω_R⁻¹`. |
| MPS physical-virtual class relation | Proved from covariance data | Nonzero coherent Hom-tensor covariance implies `[ω_phys] = [ω_L] - [ω_R]`. |
| Translation cancellation | Proved from explicit virtual conjugacy | A linear conjugacy of the left and right virtual actions makes the physical class trivial. |
| Finite Klein spin-half detection | Proved | Four concrete detector forms identify the restricted physical class with the nontrivial `Z₂` spin-half class. |
| No-ambient MPS contradiction | Proved as a reduction theorem | Covariance, virtual conjugacy, and a finite Klein detector cannot coexist. |
| Coordinate tensor packaging | Proved | Finite coefficient data gives Hom maps; a nonzero coefficient gives a nonzero map; selected physical-index wrappers feed the no-ambient endpoint. |
| Ground state to MPS/covariance chain | Not proved | The deep analytic and canonical-form input remains external. |
| Full ambient `SO(3)`/`SU(2)` classifier | Not proved | The finite Klein witness suffices for the canonical contradiction, but the full continuous-group classification is not formalized. |

## Canonical Proof Route

The canonical MPS route is deliberately short:

```text
nonzero coherent Hom-tensor covariance
  => physical cocycle = left virtual cocycle * right virtual cocycle^-1

explicit conjugacy of left and right virtual actions
  => restricted physical projective class = 0

finite Klein detector
  => restricted physical projective class = spinHalf

spinHalf != 0
  => contradiction
```

The top-level package is
`DetectedKleinFullNoAmbientLSMReductionData` in
`LSM/MPS/FullNoAmbientLSMInterface.lean`.  Its fields are exactly:

1. a homomorphism `KleinFour →* G` selecting the finite detector subgroup;
2. `HomMPSTensorRepCovarianceNoAmbientClass G VL VR`;
3. `ProjectiveRepLinearConjugacy` between the virtual left and right actions;
4. one `KleinPhysicalSpinHalfDetector` for the physical action.

The conclusion is:

```lean
theorem detected_klein_full_no_ambient_lsm_contradiction_of_reduction
    (D : DetectedKleinFullNoAmbientLSMReductionData G VL VR) :
    False

theorem no_detected_klein_full_no_ambient_lsm_reduction_data :
    ¬ Nonempty (DetectedKleinFullNoAmbientLSMReductionData G VL VR)
```

This route is called "no-ambient" because it needs a projective-class map only
over the detected finite `KleinFour`, not over the full symmetry group `G`.

## Result Inventory

### 1. Toy Product-State Results

These early results are useful sanity checks, not the final MPS endpoint.

| Theorem | File | Result |
| --- | --- | --- |
| `toy_lsm` | `LSM/LSM/ToyLSM.lean` | Pointwise nontrivial local cocycle obstructs a nonzero translation-invariant locally symmetric product state. |
| `toy_lsm_global` | `LSM/LSM/GlobalToyLSM.lean` | A non-coboundary cocycle obstructs a nonzero translation-invariant product state fixed by the global tensor symmetry. |

### 2. Finite-Size Anomaly Results

| Theorem | File | Result |
| --- | --- | --- |
| `tensorPowerOperator_commutation` | `LSM/LSM/FiniteSizeAnomaly.lean` | A local phase `ω` accumulates to `ω ^ L` on an `L`-site tensor power. |
| `tensorPowerAnomaly_no_unique_invariant_line_of_order_not_dvd` | `LSM/LSM/FiniteSizeAnomaly.lean` | If `orderOf ω ∤ L`, no unique invariant line exists. |
| `projective_rep_commutation` | `LSM/LSM/ProjectiveToAnomaly.lean` | A commuting group pair in a projective representation has the cocycle-ratio commutator phase. |
| `finite_size_LSM_from_projective_rep_of_commuting_symmetries` | `LSM/LSM/ProjectiveToAnomaly.lean` | Hamiltonian commutation plus an incompatible projective phase rules out a unique selected eigenspace line. |
| `pauli_finite_size_LSM_of_commuting_symmetries_odd` | `LSM/LSM/PauliHamiltonian.lean` | Concrete odd-chain Pauli specialization. |

These are finite-dimensional algebraic/eigenspace theorems.  They do not
assert locality, self-adjointness, a lowest real energy, a spectral gap, or a
thermodynamic limit.

### 3. Hom-Space MPS Algebra

| Declaration | File | Role |
| --- | --- | --- |
| `homVirtualProjectiveRep` | `LSM/MPS/HomVirtualAction.lean` | Constructs the action `X ↦ V_L(g) X V_R(g)⁻¹`. |
| `homVirtualProjectiveRep_cocycle` | `LSM/MPS/HomVirtualAction.lean` | Computes its cocycle as `ω_L ω_R⁻¹`. |
| `HomMPSTensorCovariance` | `LSM/MPS/HomTensorBridge.lean` | Packages pointwise one-step and coherent two-step covariance of a nonzero Hom tensor. |
| `hom_mps_tensor_physical_virtual_relation` | `LSM/MPS/HomTensorBridge.lean` | Derives `[ω_phys] = [ω_L] - [ω_R]`. |
| `ProjectiveRepLinearConjugacy` | `LSM/MPS/VirtualTranslationClass.lean` | Records explicit translation identification of the two virtual actions. |
| `translation_invariant_hom_mps_tensor_trivial_physical_class_of_virtual_conjugacy` | `LSM/MPS/HomTensorBridge.lean` | Derives triviality of the physical class from virtual conjugacy. |

The no-ambient representation-level form is
`HomMPSTensorRepCovarianceNoAmbientClass`.  Its theorem
`physicalRep_cocycle_eq_virtual_mulInv` proves the cocycle identity without
assuming a class map for the ambient group.

### 4. Finite Klein Spin-Half Detection

`KleinPhysicalSpinHalfDetector` accepts any one of four equivalent forms of
finite evidence:

- restricted multiplier commutator equal to `-1`;
- anticommuting restricted projective representatives;
- equality with the concrete Pauli/Klein projective cocycle;
- equality with the concrete Pauli/Klein multiplier cocycle.

`KleinPhysicalSpinHalfDetector.to_restricted_spinHalf_class` converts each form
to the same nontrivial `Z2ProjectiveClass.spinHalf` conclusion.

### 5. Coordinate and Physical-Index Packaging

| Declaration | File | Role |
| --- | --- | --- |
| `CoordinateHomTensor.toLinearMap` | `LSM/MPS/CoordinateHomTensor.lean` | Converts a finite coefficient matrix into `VR →ₗ[ℂ] VL`. |
| `CoordinateHomTensor.toLinearMap_ne_zero_of_coeff_ne_zero` | `LSM/MPS/CoordinateHomTensor.lean` | Turns one nonzero coefficient into the required nonzero Hom-map witness. |
| `PhysicalIndexedCoordinateTensor.homMap` | `LSM/MPS/CoordinateHomTensor.lean` | Selects a Hom map at a physical index. |
| `PhysicalIndexedCoordinateTensor.homMap_ne_zero_of_coeff_ne_zero` | `LSM/MPS/CoordinateHomTensor.lean` | Gives nonzeroness from one selected physical coefficient. |
| `coordinate_hom_tensor_detected_klein_full_no_ambient_lsm_contradiction` | `LSM/MPS/CoordinateNoAmbientBridge.lean` | Feeds coordinate Hom data into the canonical endpoint. |
| `physical_indexed_coordinate_tensor_detected_klein_full_no_ambient_lsm_contradiction` | `LSM/MPS/CoordinateNoAmbientBridge.lean` | Feeds a selected physical-index Hom map into the canonical endpoint. |

The last theorem still assumes covariance for the selected Hom map.  It does
not derive the full physical-index tensor symmetry equation from an on-site
physical representation.

## Alternative Routes Retained

The following branches remain checked and available, but they are not needed
to state the canonical no-ambient result:

| Branch | Main files | Why it remains |
| --- | --- | --- |
| Abstract class bookkeeping | `ProjectiveClass.lean`, `CocycleClass.lean`, `MPS_LSM.lean` | Separates the group-law argument from concrete multiplier realizations. |
| Ambient multiplier/class route | `SpinHalfKlein.lean`, `FullLSMInterface.lean` | Useful when a projective class is already available for the full group. |
| Linear lift and central extension | `LinearLiftProjectiveRep.lean`, `LinearLiftKleinBridge.lean`, `CentralExtensionLift.lean` | Connects cover-linear symmetry data to projective base-group data. |
| Quaternion subcover | `QuaternionKleinCover.lean`, `QuaternionSubcoverBridge.lean` | Makes the finite `Q8 → KleinFour` witness explicit. |
| Concrete Pauli lift | `QuaternionPauliLift.lean`, `QuaternionPauliHomBridge.lean`, `QuaternionPauliHomTranslationBridge.lean` | Supplies a fully concrete finite lift and transports it to a Hom space. |

These branches are adapters or alternate input languages.  When explicit
virtual conjugacy is available, their reduction data can be converted to
`DetectedKleinFullNoAmbientLSMReductionData`.  They should not be read as five
independent missing pieces of the main proof.

## What Is Not Proved

The repository does not yet formalize the following chain:

```text
unique gapped translation-invariant symmetric ground state
  => split property or injective MPS data
  => physical-index tensor symmetry equation
  => virtual projective action and translation conjugacy
```

In particular, the existence of `HomMPSTensorRepCovarianceNoAmbientClass` and
`ProjectiveRepLinearConjugacy` is an input to the current strongest endpoint,
not a consequence of Hamiltonian assumptions proved here.

Also not proved:

- a full continuous `SO(3)`/`SU(2)` cohomology classifier;
- locality and self-adjointness of the Hamiltonian interface;
- a real lowest-energy theorem, uniform spectral gap, or thermodynamic limit;
- the injective MPS fundamental/canonical theorem or split-property theorem.

## Entry Points

- Import `LSM.MPS.Results` for the complete MPS result surface.
- Import `LSM` for the whole project.
- Read `docs/MPS_proof_route.md` for the physical narrative.
- Read `docs/PROOF_STATUS_AND_ROADMAP.md` for the exhaustive declaration-level
  development history.
- Read `docs/CODE_WALKTHROUGH.md` for file-by-file implementation notes.

The expected verification commands are:

```bash
lake build LSM.MPS.Results
lake build LSM
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
```
