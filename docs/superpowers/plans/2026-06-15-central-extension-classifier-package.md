# Central Extension Classifier Package Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Package the final external central-extension spin-half classifier input as reusable Lean data and prove it feeds the direct class detector and MPS contradiction route.

**Architecture:** Extend `LSM/MPS/CentralExtensionLift.lean` with a small classifier package over a chosen Klein subgroup and central-extension lift. Then define a classified MPS reduction wrapper that reuses the existing central-extension contradiction theorem.

**Tech Stack:** Lean 4, Lake, existing `CentralExtensionLinearLiftData`, `KleinCentralExtensionSignWitness`, `ProjectiveMultiplierClassPullbackCompatible`, and Hom-space MPS bridge APIs.

---

### Task 1: Red Check Public API

**Files:**
- Create temporary: `/Users/hanyan/Developer/lean-LSM/tmp_central_extension_classifier_package_check.lean`

- [x] **Step 1: Write failing checks**

```lean
import LSM.MPS.CentralExtensionLift

#check LSM.CentralExtensionSpinHalfClassifierData
#check LSM.CentralExtensionSpinHalfClassifierData.projectiveRep_ambient_class_eq_spinHalf
#check LSM.CentralExtensionSpinHalfClassifierData.projectiveRep_no_trivial_ambient_class
#check LSM.CentralExtensionSpinHalfClassifierData.ambient_class_eq_spinHalf
#check LSM.CentralExtensionSpinHalfClassifierData.no_trivial_ambient_class
#check LSM.CentralExtensionClassifiedMPSReductionData
#check LSM.central_extension_classified_mps_lsm_contradiction_of_reduction
#check LSM.no_central_extension_classified_mps_reduction_data
```

- [x] **Step 2: Run red check**

Run: `lake env lean tmp_central_extension_classifier_package_check.lean`

Expected: unknown identifier errors for all checked public names.

### Task 2: Implement Classifier Package

**Files:**
- Modify: `/Users/hanyan/Developer/lean-LSM/LSM/MPS/CentralExtensionLift.lean`

- [x] **Step 1: Add classifier data structure**

Implement:

```lean
structure CentralExtensionSpinHalfClassifierData
```

Fields:

```lean
class_pullback_compatible : ProjectiveMultiplierClassPullbackCompatible ...
central_sign : KleinCentralExtensionSignWitness ...
```

- [x] **Step 2: Add direct detector methods**

Implement:

```lean
theorem CentralExtensionSpinHalfClassifierData.projectiveRep_ambient_class_eq_spinHalf
theorem CentralExtensionSpinHalfClassifierData.projectiveRep_no_trivial_ambient_class
theorem CentralExtensionSpinHalfClassifierData.ambient_class_eq_spinHalf
theorem CentralExtensionSpinHalfClassifierData.no_trivial_ambient_class
```

### Task 3: Implement Classified MPS Reduction Wrapper

**Files:**
- Modify: `/Users/hanyan/Developer/lean-LSM/LSM/MPS/CentralExtensionLift.lean`

- [x] **Step 1: Add wrapper structure**

Implement:

```lean
structure CentralExtensionClassifiedMPSReductionData
```

- [x] **Step 2: Add contradiction theorems**

Implement:

```lean
theorem central_extension_classified_mps_lsm_contradiction_of_reduction
theorem no_central_extension_classified_mps_reduction_data
```

### Task 4: Documentation And Verification

**Files:**
- Modify: `/Users/hanyan/Developer/lean-LSM/README.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/CODE_WALKTHROUGH.md`
- Delete temporary: `/Users/hanyan/Developer/lean-LSM/tmp_central_extension_classifier_package_check.lean`

- [x] **Step 1: Document package**

Record that the external `SU(2) → SO(3)` theorem target is now a named classifier package over the abstract central-extension data.

- [x] **Step 2: Verify**

Run:

```bash
lake env lean tmp_central_extension_classifier_package_check.lean
lake build LSM.MPS.CentralExtensionLift
lake build LSM
lake build
rg "\baxiom\b|\badmit\b|sorry" LSM -g '*.lean'
find . -maxdepth 1 -name 'tmp_*' -print
rg -n $'\t' LSM README.md docs
```

Expected: public names resolve; builds succeed; no placeholder matches; no temporary files; no tab matches.
