# Central Extension Lift Bridge Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build an algebraic central-extension layer that constructs `LinearLiftProjectiveData` from a cover projection, section, and section-defect scalar action, then feed it into the existing finite-Klein MPS contradiction route.

**Architecture:** Add a focused `LSM/MPS/CentralExtensionLift.lean` module importing `LinearLiftKleinBridge`. The module derives the section defect from `sec g * sec h * (sec (g*h))⁻¹`, converts central-extension data into existing linear-lift data, and reuses the central-sign bridge for Hom-space MPS contradiction wrappers.

**Tech Stack:** Lean 4, Lake, Mathlib groups and linear maps, existing `LinearLiftProjectiveData`, `LinearLiftKleinBridge`, and `HomMPSTensorRepCovariance` APIs.

---

### Task 1: Red Check Public API

**Files:**
- Create temporary: `/Users/hanyan/Developer/lean-LSM/tmp_central_extension_lift_check.lean`

- [x] **Step 1: Write failing checks**

```lean
import LSM.MPS.LinearLiftKleinBridge

#check LSM.CentralExtensionLinearLiftData
#check LSM.CentralExtensionLinearLiftData.sectionDefect
#check LSM.CentralExtensionLinearLiftData.projection_sectionDefect
#check LSM.CentralExtensionLinearLiftData.toLinearLiftProjectiveData
#check LSM.CentralExtensionLinearLiftData.toProjectiveRep
#check LSM.KleinCentralExtensionSignWitness
#check LSM.KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness
#check LSM.HomMPSTensorCentralExtensionPhysicalCovariance
#check LSM.HomMPSTensorCentralExtensionPhysicalCovariance.toHomMPSTensorLinearLiftPhysicalCovariance
#check LSM.hom_mps_tensor_central_extension_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
#check LSM.KleinDetectedCompatibleAmbientCentralExtensionSignReductionData
#check LSM.klein_detected_compatible_ambient_central_extension_sign_lsm_contradiction_of_reduction
#check LSM.no_klein_detected_compatible_ambient_central_extension_sign_reduction_data
```

- [x] **Step 2: Run red check**

Run: `lake env lean tmp_central_extension_lift_check.lean`

Expected: unknown identifier errors for all checked public names.

### Task 2: Implement Central Extension Lift Module

**Files:**
- Create: `/Users/hanyan/Developer/lean-LSM/LSM/MPS/CentralExtensionLift.lean`

- [x] **Step 1: Define central-extension lift data**

Create `CentralExtensionLinearLiftData` with fields:

```lean
projection : Cover →* G
sec : G → Cover
sec_projection : ∀ g, projection (sec g) = g
lift : Cover → H ≃ₗ[ℂ] H
lift_mul : ∀ a b, ...
factorCocycle : G → G → ℂˣ
defect_scalar : ∀ g h, ...
```

- [x] **Step 2: Define section defect and conversions**

Implement:

```lean
def CentralExtensionLinearLiftData.sectionDefect
theorem CentralExtensionLinearLiftData.projection_sectionDefect
def CentralExtensionLinearLiftData.toLinearLiftProjectiveData
def CentralExtensionLinearLiftData.toProjectiveRep
```

### Task 3: Implement Klein/MPS Wrappers

**Files:**
- Modify: `/Users/hanyan/Developer/lean-LSM/LSM/MPS/CentralExtensionLift.lean`

- [x] **Step 1: Add Klein central-sign witness**

Implement:

```lean
structure KleinCentralExtensionSignWitness
def KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness
```

- [x] **Step 2: Add Hom/MPS central-extension covariance**

Implement:

```lean
structure HomMPSTensorCentralExtensionPhysicalCovariance
def HomMPSTensorCentralExtensionPhysicalCovariance.toHomMPSTensorLinearLiftPhysicalCovariance
```

- [x] **Step 3: Add contradiction wrappers**

Implement:

```lean
theorem hom_mps_tensor_central_extension_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
structure KleinDetectedCompatibleAmbientCentralExtensionSignReductionData
theorem klein_detected_compatible_ambient_central_extension_sign_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_central_extension_sign_reduction_data
```

### Task 4: Root Import And Documentation

**Files:**
- Modify: `/Users/hanyan/Developer/lean-LSM/LSM.lean`
- Modify: `/Users/hanyan/Developer/lean-LSM/README.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/MPS_proof_route.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/CODE_WALKTHROUGH.md`

- [x] **Step 1: Add root import**

Add `import LSM.MPS.CentralExtensionLift` after `import LSM.MPS.LinearLiftKleinBridge`.

- [x] **Step 2: Document scope**

State that this module derives projective data from an abstract central extension and section, while the concrete `SO(3)`/`SU(2)` Lie/topology theorem remains future work.

### Task 5: Verification

**Files:**
- Delete temporary: `/Users/hanyan/Developer/lean-LSM/tmp_central_extension_lift_check.lean`

- [x] **Step 1: Run targeted checks**

Run:

```bash
lake env lean tmp_central_extension_lift_check.lean
lake build LSM.MPS.CentralExtensionLift
```

Expected: public names resolve and the new module builds.

- [x] **Step 2: Run integration and hygiene checks**

Run:

```bash
lake build LSM
lake build
rg "\baxiom\b|\badmit\b|sorry" LSM -g '*.lean'
find . -maxdepth 1 -name 'tmp_*' -print
rg -n $'\t' LSM README.md docs
```

Expected: builds succeed; no placeholder matches; no temporary files; no tab matches.
