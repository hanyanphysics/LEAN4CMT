# Coordinate No-Ambient Bridge Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Let finite coordinate Hom tensors feed the no-ambient restricted Klein/quaternion MPS contradiction route.

**Architecture:** Add a new module `LSM/MPS/CoordinateNoAmbientBridge.lean` that imports `CoordinateHomTensor` and `RestrictedDetectedKleinRoute`. It will provide conversions from `CoordinateHomTensor.toLinearMap` into no-ambient representation and central-extension Hom tensor covariance data, then package coordinate data directly as `QuaternionSubcoverRestrictedTranslatedFullLSMReductionData`.

**Tech Stack:** Lean 4, Lake, existing coordinate Hom tensor and no-ambient restricted MPS modules.

---

### Task 1: Red Probe

**Files:**
- Create: `tmp_coordinate_no_ambient_probe.lean`
- Delete: `tmp_coordinate_no_ambient_probe.lean`

- [ ] **Step 1: Write the failing Lean probe**

```lean
import LSM.MPS.CoordinateHomTensor

#check LSM.CoordinateHomTensor.toHomMPSTensorRepCovarianceNoAmbientClass
#check LSM.CoordinateHomTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
#check LSM.CoordinateHomTensor.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
#check LSM.coordinate_hom_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
```

- [ ] **Step 2: Run the probe and verify RED**

Run: `lake env lean tmp_coordinate_no_ambient_probe.lean`

Expected: FAIL with unknown identifier errors for the four new names.

### Task 2: Add Coordinate No-Ambient Bridge

**Files:**
- Create: `LSM/MPS/CoordinateNoAmbientBridge.lean`
- Modify: `LSM.lean`

- [ ] **Step 1: Add representation-level conversion**

```lean
noncomputable def CoordinateHomTensor.toHomMPSTensorRepCovarianceNoAmbientClass
```

It copies the supplied projective representations, nonzero proof, and pointwise covariance equations into `HomMPSTensorRepCovarianceNoAmbientClass`.

- [ ] **Step 2: Add central-extension conversion**

```lean
noncomputable def CoordinateHomTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
```

It accepts `CentralExtensionLinearLiftData Cover G (VR →ₗ[ℂ] VL)` and packages covariance for `T.toLinearMap`.

- [ ] **Step 3: Add restricted quaternion-subcover endpoint conversion**

```lean
noncomputable def CoordinateHomTensor.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
```

It accepts a detected `kleinHom`, central-extension physical lift, virtual reps, covariance fields, explicit virtual translation, and `QuaternionKleinSubcoverData`.

- [ ] **Step 4: Add direct contradiction theorem**

```lean
theorem coordinate_hom_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
```

It immediately applies `quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction`.

- [ ] **Step 5: Import the new module from `LSM.lean`**

Add:

```lean
import LSM.MPS.CoordinateNoAmbientBridge
```

after the coordinate/restricted MPS bridge imports.

### Task 3: Docs And Verification

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`

- [ ] **Step 1: Update docs**

Record that finite coordinate Hom tensors can now be packaged directly into the no-ambient restricted quaternion-subcover endpoint once covariance, virtual translation, and subcover sign data are provided.

- [ ] **Step 2: Run green probe and builds**

Run:

```bash
lake env lean tmp_coordinate_no_ambient_probe.lean
lake build LSM.MPS.CoordinateNoAmbientBridge
lake build LSM.MPS.RestrictedDetectedKleinRoute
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

- Spec coverage: the plan covers representation-level, central-extension, and quaternion-subcover no-ambient coordinate bridge conversions.
- Placeholder scan: there are no placeholder steps or undefined target names.
- Type consistency: all conversions use the already-defined `CoordinateHomTensor.toLinearMap` as the Hom tensor and target the no-ambient restricted endpoint.
