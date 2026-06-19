# Central Extension Class Detector Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Expose central-extension Klein sign data as a direct ambient spin-half projective-class detector, independent of the MPS wrapper.

**Architecture:** Extend `LSM/MPS/CentralExtensionLift.lean` with theorems that convert central-extension sign witnesses into the existing projective-representation anticommutation detector. Keep this as theorem reuse, not a new classifier model.

**Tech Stack:** Lean 4, Lake, Mathlib, existing `CentralExtensionLinearLiftData`, `ProjectiveRep.toMultiplier`, and `SpinHalfKlein` detector theorems.

---

### Task 1: Red Check Public API

**Files:**
- Create temporary: `/Users/hanyan/Developer/lean-LSM/tmp_central_extension_class_detector_check.lean`

- [x] **Step 1: Write failing checks**

```lean
import LSM.MPS.CentralExtensionLift

#check LSM.centralExtension_projectiveRep_ambient_class_eq_spinHalf_of_klein_sign
#check LSM.centralExtension_projectiveRep_no_trivial_ambient_class_of_klein_sign
#check LSM.centralExtension_ambient_class_eq_spinHalf_of_klein_sign
#check LSM.centralExtension_no_trivial_ambient_class_of_klein_sign
```

- [x] **Step 2: Run red check**

Run: `lake env lean tmp_central_extension_class_detector_check.lean`

Expected: unknown identifier errors for the four checked theorem names.

### Task 2: Implement Theorems

**Files:**
- Modify: `/Users/hanyan/Developer/lean-LSM/LSM/MPS/CentralExtensionLift.lean`

- [x] **Step 1: Add explicit-nonzero-vector detector**

Implement:

```lean
theorem centralExtension_projectiveRep_ambient_class_eq_spinHalf_of_klein_sign
theorem centralExtension_projectiveRep_no_trivial_ambient_class_of_klein_sign
```

- [x] **Step 2: Add nontrivial-module detector**

Implement:

```lean
theorem centralExtension_ambient_class_eq_spinHalf_of_klein_sign
theorem centralExtension_no_trivial_ambient_class_of_klein_sign
```

These should reuse the explicit nonzero-vector theorems via `ProjectiveRep.toMultiplier`.

### Task 3: Documentation

**Files:**
- Modify: `/Users/hanyan/Developer/lean-LSM/README.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/CODE_WALKTHROUGH.md`

- [x] **Step 1: Document direct class detector**

Record that central-extension finite-Klein sign data now proves the ambient spin-half class directly, while the concrete continuous `SU(2) → SO(3)` instantiation remains future work.

### Task 4: Verification

**Files:**
- Delete temporary: `/Users/hanyan/Developer/lean-LSM/tmp_central_extension_class_detector_check.lean`

- [x] **Step 1: Targeted checks**

Run:

```bash
lake env lean tmp_central_extension_class_detector_check.lean
lake build LSM.MPS.CentralExtensionLift
```

Expected: public theorem names resolve and the module builds.

- [x] **Step 2: Integration and hygiene**

Run:

```bash
lake build LSM
lake build
rg "\baxiom\b|\badmit\b|sorry" LSM -g '*.lean'
find . -maxdepth 1 -name 'tmp_*' -print
rg -n $'\t' LSM README.md docs
```

Expected: builds succeed; no placeholder matches; no temporary files; no tab matches.
