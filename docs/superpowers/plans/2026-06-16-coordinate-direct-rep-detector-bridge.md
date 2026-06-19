# Coordinate Direct Rep Detector Bridge Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Let finite coordinate Hom tensors and selected physical-index coefficient tensors feed the new no-ambient restricted Klein commutator/anticommutation endpoints directly.

**Architecture:** Extend `LSM/MPS/CoordinateNoAmbientBridge.lean`. Reuse the existing `toHomMPSTensorRepCovarianceNoAmbientClass` constructors and package their output into `KleinDetectedRepCommutatorRestrictedReductionData` or `KleinDetectedRepAnticommutingRestrictedReductionData`.

**Tech Stack:** Lean 4, Lake, existing coordinate Hom tensor bridge, no-ambient restricted Klein route.

---

### Task 1: Red Probe

**Files:**
- Create: `tmp_coordinate_direct_rep_detector_probe.lean`

- [ ] **Step 1: Write the failing probe**

```lean
import LSM.MPS.CoordinateNoAmbientBridge

#check LSM.CoordinateHomTensor.toKleinDetectedRepCommutatorRestrictedReductionData
#check LSM.CoordinateHomTensor.toKleinDetectedRepAnticommutingRestrictedReductionData
#check LSM.PhysicalIndexedCoordinateTensor.toKleinDetectedRepCommutatorRestrictedReductionData
#check LSM.PhysicalIndexedCoordinateTensor.toKleinDetectedRepAnticommutingRestrictedReductionData
#check LSM.coordinate_hom_tensor_klein_rep_commutator_restricted_lsm_contradiction
#check LSM.coordinate_hom_tensor_klein_rep_anticommuting_restricted_lsm_contradiction
#check LSM.physical_indexed_coordinate_tensor_klein_rep_commutator_restricted_lsm_contradiction
#check LSM.physical_indexed_coordinate_tensor_klein_rep_anticommuting_restricted_lsm_contradiction
```

- [ ] **Step 2: Run the probe and verify red**

Run: `lake env lean tmp_coordinate_direct_rep_detector_probe.lean`

Expected: Lean reports unknown constants for the eight new names.

### Task 2: Coordinate Hom Tensor Conversions

**Files:**
- Modify: `LSM/MPS/CoordinateNoAmbientBridge.lean`

- [ ] **Step 1: Add `CoordinateHomTensor.toKleinDetectedRepCommutatorRestrictedReductionData`**

Package `T.toHomMPSTensorRepCovarianceNoAmbientClass` plus `virtualTranslation` and the commutator sign into `KleinDetectedRepCommutatorRestrictedReductionData`.

- [ ] **Step 2: Add `CoordinateHomTensor.toKleinDetectedRepAnticommutingRestrictedReductionData`**

Package the same data, replacing the commutator sign by `KleinProjectiveRepresentativesAnticommute kleinHom physicalRep`.

### Task 3: Physical-Indexed Conversions

**Files:**
- Modify: `LSM/MPS/CoordinateNoAmbientBridge.lean`

- [ ] **Step 1: Add selected-index commutator conversion**

Call the coordinate Hom tensor conversion on `T.homTensor p`.

- [ ] **Step 2: Add selected-index anticommutation conversion**

Call the coordinate Hom tensor conversion on `T.homTensor p`.

### Task 4: Contradiction Wrappers And Verification

**Files:**
- Modify: `LSM/MPS/CoordinateNoAmbientBridge.lean`
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`
- Delete: `tmp_coordinate_direct_rep_detector_probe.lean`

- [ ] **Step 1: Add four contradiction wrappers**

Add coordinate and physical-indexed wrappers for the commutator and anticommutation routes, each calling the corresponding no-ambient reduction contradiction.

- [ ] **Step 2: Verify**

Run:

```bash
lake env lean tmp_coordinate_direct_rep_detector_probe.lean
lake build LSM.MPS.CoordinateNoAmbientBridge
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files -g 'tmp_*'
```

Expected: the probe passes after implementation, all builds succeed, and both scans are empty after deleting the probe.
