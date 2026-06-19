# Coordinate Full No-Ambient Endpoint Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Let finite coordinate Hom tensors and selected physical-index coefficient tensors package directly into the unified `DetectedKleinFullNoAmbientLSMReductionData` endpoint.

**Architecture:** Make `CoordinateNoAmbientBridge.lean` import `FullNoAmbientLSMInterface` instead of `RestrictedDetectedKleinRoute`, then add conversions from coordinate data to the full no-ambient endpoint using `KleinPhysicalSpinHalfDetector`.

**Tech Stack:** Lean 4, Lake, existing coordinate Hom tensor bridge, full no-ambient detected-Klein interface.

---

### Task 1: Red Probe

**Files:**
- Create: `tmp_coordinate_full_no_ambient_probe.lean`

- [ ] **Step 1: Write the failing probe**

```lean
import LSM

#check LSM.CoordinateHomTensor.toDetectedKleinFullNoAmbientLSMReductionData
#check LSM.PhysicalIndexedCoordinateTensor.toDetectedKleinFullNoAmbientLSMReductionData
#check LSM.coordinate_hom_tensor_detected_klein_full_no_ambient_lsm_contradiction
#check LSM.physical_indexed_coordinate_tensor_detected_klein_full_no_ambient_lsm_contradiction
```

- [ ] **Step 2: Run the probe and verify red**

Run: `lake env lean tmp_coordinate_full_no_ambient_probe.lean`

Expected: unknown identifiers for the four new names.

### Task 2: Implement Conversions

**Files:**
- Modify: `LSM/MPS/CoordinateNoAmbientBridge.lean`
- Modify: `LSM.lean`

- [ ] **Step 1: Change import**

Replace `import LSM.MPS.RestrictedDetectedKleinRoute` with `import LSM.MPS.FullNoAmbientLSMInterface`.

- [ ] **Step 2: Add coordinate Hom tensor conversion**

Add `CoordinateHomTensor.toDetectedKleinFullNoAmbientLSMReductionData`, with the same covariance and virtual translation fields as the existing direct detector conversions, plus:

```lean
physicalSpinHalf :
  KleinPhysicalSpinHalfDetector kleinHom physicalRep htensor_ne
```

- [ ] **Step 3: Add physical-indexed conversion**

Add the selected-index wrapper delegating to `T.homTensor p`.

- [ ] **Step 4: Add contradiction wrappers**

Add coordinate and selected physical-index theorem wrappers calling
`detected_klein_full_no_ambient_lsm_contradiction_of_reduction`.

- [ ] **Step 5: Root import order**

Move `import LSM.MPS.FullNoAmbientLSMInterface` before `CoordinateNoAmbientBridge` in `LSM.lean`.

### Task 3: Docs And Verification

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/CODE_WALKTHROUGH.md`
- Delete: `tmp_coordinate_full_no_ambient_probe.lean`

- [ ] **Step 1: Update docs**

State that coordinate and selected physical-index tensors can now package into the unified full no-ambient endpoint directly.

- [ ] **Step 2: Verify**

Run:

```bash
lake env lean tmp_coordinate_full_no_ambient_probe.lean
lake build LSM.MPS.CoordinateNoAmbientBridge
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files -g 'tmp_*'
```

Expected: the probe passes after implementation, all builds succeed, and both scans are empty after deleting the probe.
