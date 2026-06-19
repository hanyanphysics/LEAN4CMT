# Unify No-Ambient Endpoint Branches Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Convert all already-proved no-ambient central-extension/quaternion/Pauli-Hom branches into the unified `DetectedKleinFullNoAmbientLSMReductionData` endpoint.

**Architecture:** Extend `FullNoAmbientLSMInterface.lean` with conversions from central-extension and quaternion-subcover reduction data. Extend `QuaternionPauliHomTranslationBridge.lean` with the concrete Pauli-Hom conversion after importing the unified endpoint.

**Tech Stack:** Lean 4, Lake, existing no-ambient restricted route, central-extension sign witnesses, quaternion subcover data.

---

### Task 1: Red Probe

**Files:**
- Create: `tmp_unified_no_ambient_branches_probe.lean`

- [ ] **Step 1: Write the failing probe**

```lean
import LSM

#check LSM.KleinDetectedAmbientCentralExtensionRestrictedSignReductionData.toDetectedKleinFullNoAmbientLSMReductionData
#check LSM.QuaternionSubcoverRestrictedTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
#check LSM.QuaternionKleinTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
#check LSM.QuaternionKleinLiftTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
#check LSM.QuaternionPauliHomTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
```

- [ ] **Step 2: Run red probe**

Run: `lake env lean tmp_unified_no_ambient_branches_probe.lean`

Expected: unknown constants for all five conversion names.

### Task 2: Implement Conversions

**Files:**
- Modify: `LSM/MPS/FullNoAmbientLSMInterface.lean`
- Modify: `LSM/MPS/QuaternionPauliHomTranslationBridge.lean`

- [ ] **Step 1: Add central-extension restricted sign conversion**

Convert `KleinDetectedAmbientCentralExtensionRestrictedSignReductionData` through `toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass` and use `KleinPhysicalSpinHalfDetector.anticommuting` derived from the central-sign witness.

- [ ] **Step 2: Add quaternion-subcover conversion**

Convert `QuaternionSubcoverRestrictedTranslatedFullLSMReductionData` through the central-extension conversion using `quaternion_subcover.toKleinCentralExtensionSignWitness`.

- [ ] **Step 3: Add finite translated quaternion conversions**

Convert `QuaternionKleinTranslatedFullLSMReductionData` and `QuaternionKleinLiftTranslatedFullLSMReductionData` by first using their existing `toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData`.

- [ ] **Step 4: Add Pauli-Hom translated conversion**

Change `QuaternionPauliHomTranslationBridge.lean` to import `FullNoAmbientLSMInterface`, then convert via the existing restricted quaternion-subcover endpoint.

### Task 3: Docs And Verification

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/CODE_WALKTHROUGH.md`
- Delete: `tmp_unified_no_ambient_branches_probe.lean`

- [ ] **Step 1: Update docs**

State that every already-formal finite detected branch now converges to `DetectedKleinFullNoAmbientLSMReductionData`.

- [ ] **Step 2: Verify**

Run:

```bash
lake env lean tmp_unified_no_ambient_branches_probe.lean
lake build LSM.MPS.FullNoAmbientLSMInterface
lake build LSM.MPS.QuaternionPauliHomTranslationBridge
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files -g 'tmp_*'
```

Expected: probe passes after implementation, all builds succeed, no placeholder or temp-file matches.
