# Physical-Indexed Coordinate No-Ambient Bridge Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Let a selected physical index of a finite physical-indexed coordinate MPS tensor feed the no-ambient restricted quaternion-subcover endpoint.

**Architecture:** Extend `LSM/MPS/CoordinateNoAmbientBridge.lean` with wrappers in the `PhysicalIndexedCoordinateTensor` namespace. Each wrapper delegates to `T.homTensor p`, preserving the existing coordinate Hom tensor proofs while exposing an API closer to raw physical-indexed coefficient data.

**Tech Stack:** Lean 4, Lake, existing coordinate Hom tensor and no-ambient restricted MPS modules.

---

### Task 1: Red Probe

**Files:**
- Create: `tmp_physical_indexed_coordinate_no_ambient_probe.lean`
- Delete: `tmp_physical_indexed_coordinate_no_ambient_probe.lean`

- [ ] **Step 1: Write the failing Lean probe**

```lean
import LSM.MPS.CoordinateNoAmbientBridge

#check LSM.PhysicalIndexedCoordinateTensor.toHomMPSTensorRepCovarianceNoAmbientClass
#check LSM.PhysicalIndexedCoordinateTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
#check LSM.PhysicalIndexedCoordinateTensor.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
#check LSM.physical_indexed_coordinate_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
```

- [ ] **Step 2: Run the probe and verify RED**

Run: `lake env lean tmp_physical_indexed_coordinate_no_ambient_probe.lean`

Expected: FAIL with unknown identifier errors for the four new declarations.

### Task 2: Add Physical-Indexed Coordinate Wrappers

**Files:**
- Modify: `LSM/MPS/CoordinateNoAmbientBridge.lean`

- [ ] **Step 1: Add representation-level wrapper**

```lean
noncomputable def PhysicalIndexedCoordinateTensor.toHomMPSTensorRepCovarianceNoAmbientClass
```

This accepts `p : Physical` and delegates to `(T.homTensor p).toHomMPSTensorRepCovarianceNoAmbientClass`.

- [ ] **Step 2: Add central-extension wrapper**

```lean
noncomputable def PhysicalIndexedCoordinateTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
```

This accepts `p : Physical` and delegates to `(T.homTensor p).toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass`.

- [ ] **Step 3: Add restricted quaternion-subcover endpoint wrapper**

```lean
noncomputable def PhysicalIndexedCoordinateTensor.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
```

This accepts `p : Physical`, covariance fields for `T.homMap p`, virtual translation, and subcover data.

- [ ] **Step 4: Add direct contradiction theorem**

```lean
theorem physical_indexed_coordinate_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
```

This immediately applies `coordinate_hom_tensor_quaternion_subcover_restricted_translated_lsm_contradiction` to `T.homTensor p`.

### Task 3: Docs And Verification

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`

- [ ] **Step 1: Update docs**

Record that physical-indexed coefficient data can feed the no-ambient endpoint after selecting a physical index and supplying covariance/sign data.

- [ ] **Step 2: Run green probe and builds**

Run:

```bash
lake env lean tmp_physical_indexed_coordinate_no_ambient_probe.lean
lake build LSM.MPS.CoordinateNoAmbientBridge
lake build LSM
lake build
```

Expected: all commands exit 0.

- [ ] **Step 3: Run hygiene scans**

Run:

```bash
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files -g 'tmp_*'
```

Expected: no matches.

### Self-Review

- Spec coverage: the plan adds selected-physical-index wrappers for representation, central-extension, and quaternion-subcover no-ambient routes.
- Placeholder scan: no placeholders or undefined target names are used.
- Type consistency: wrapper hypotheses are stated over `T.homMap p`, which is definitionally `(T.homTensor p).toLinearMap`.
