# Finite Quaternion Translated No-Ambient Wrappers Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Give the finite quaternion translated endpoints direct proof paths through the no-ambient restricted Klein route.

**Architecture:** Extend `LSM/MPS/RestrictedDetectedKleinRoute.lean`, which already imports `QuaternionSubcoverBridge`, with conversion wrappers from `QuaternionKleinTranslatedFullLSMReductionData` and `QuaternionKleinLiftTranslatedFullLSMReductionData` to `QuaternionSubcoverRestrictedTranslatedFullLSMReductionData`. The new contradiction theorems reuse `quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction`.

**Tech Stack:** Lean 4, Lake, existing MPS quaternion bridge and restricted detected Klein route.

---

### Task 1: Red Probe

**Files:**
- Create: `tmp_finite_quaternion_no_ambient_probe.lean`
- Delete: `tmp_finite_quaternion_no_ambient_probe.lean`

- [ ] **Step 1: Write the failing Lean probe**

```lean
import LSM.MPS.RestrictedDetectedKleinRoute

#check LSM.QuaternionKleinTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
#check LSM.quaternion_klein_translated_full_lsm_contradiction_of_reduction_no_ambient_class
#check LSM.QuaternionKleinLiftTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
#check LSM.quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction_no_ambient_class
```

- [ ] **Step 2: Run the probe and verify RED**

Run: `lake env lean tmp_finite_quaternion_no_ambient_probe.lean`

Expected: FAIL with unknown identifier errors for the four new names.

### Task 2: Add Finite Quaternion-Subcover Translated Wrappers

**Files:**
- Modify: `LSM/MPS/RestrictedDetectedKleinRoute.lean`

- [ ] **Step 1: Convert `QuaternionKleinTranslatedFullLSMReductionData` to no-ambient Hom tensor data**

```lean
noncomputable def QuaternionKleinTranslatedFullLSMReductionData.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
```

This copies `homTensor` fields into `HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass`.

- [ ] **Step 2: Convert `QuaternionKleinTranslatedFullLSMReductionData` to the no-ambient restricted endpoint**

```lean
noncomputable def QuaternionKleinTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
```

Use `kleinHom := MonoidHom.id KleinFour`, the converted Hom tensor data, the existing `virtualTranslation`, and the existing `quaternion_subcover`.

- [ ] **Step 3: Add contradiction and nonexistence theorems**

```lean
theorem quaternion_klein_translated_full_lsm_contradiction_of_reduction_no_ambient_class
theorem no_quaternion_klein_translated_full_lsm_reduction_data_no_ambient_class
```

### Task 3: Add Concrete Quaternion-Lift Translated Wrappers

**Files:**
- Modify: `LSM/MPS/RestrictedDetectedKleinRoute.lean`

- [ ] **Step 1: Convert `QuaternionKleinLiftTranslatedFullLSMReductionData` to no-ambient Hom tensor data**

```lean
noncomputable def QuaternionKleinLiftTranslatedFullLSMReductionData.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
```

Use `physicalLift.toCentralExtensionLinearLiftData` and copy the covariance fields.

- [ ] **Step 2: Convert `QuaternionKleinLiftTranslatedFullLSMReductionData` to the no-ambient restricted endpoint**

```lean
noncomputable def QuaternionKleinLiftTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
```

Use `QuaternionKleinSubcoverData.standard D.physicalLift`.

- [ ] **Step 3: Add contradiction and nonexistence theorems**

```lean
theorem quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction_no_ambient_class
theorem no_quaternion_klein_lift_translated_full_lsm_reduction_data_no_ambient_class
```

### Task 4: Docs And Verification

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`

- [ ] **Step 1: Update docs**

Record that the finite translated quaternion-subcover and quaternion-lift endpoints also have direct no-ambient proof wrappers.

- [ ] **Step 2: Run green probe and builds**

Run:

```bash
lake env lean tmp_finite_quaternion_no_ambient_probe.lean
lake build LSM.MPS.RestrictedDetectedKleinRoute
lake build LSM.MPS.QuaternionSubcoverBridge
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

- Spec coverage: wrappers are added for both finite translated quaternion endpoint families and verified through a red/green Lean probe.
- Placeholder scan: no placeholder tasks or undefined names are used.
- Type consistency: both conversions target `QuaternionSubcoverRestrictedTranslatedFullLSMReductionData ... KleinFour ...`, matching the finite detected identity subgroup route.
