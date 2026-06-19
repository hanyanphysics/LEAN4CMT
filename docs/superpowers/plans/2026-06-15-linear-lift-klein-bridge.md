# Linear Lift Klein Bridge Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Connect `LinearLiftProjectiveData` to the existing Klein-subgroup MPS contradiction route.

**Architecture:** Add a small module importing the generic linear-lift construction and the existing `SpinHalfKlein` detector. The module packages a lift-level anticommutation hypothesis, converts lift physical data to `HomMPSTensorRepCovariance`, and reuses the existing anticommuting-Klein contradiction theorem.

**Tech Stack:** Lean 4, Lake, Mathlib, existing `ProjectiveRep`, `HomMPSTensorRepCovariance`, and `SpinHalfKlein` APIs.

---

### Task 1: Red Check Public API

**Files:**
- Create temporary: `/Users/hanyan/Developer/lean-LSM/tmp_linear_lift_klein_bridge_check.lean`

- [x] **Step 1: Write the failing check**

```lean
import LSM.MPS.SpinHalfKlein
import LSM.MPS.LinearLiftProjectiveRep

#check LSM.KleinLinearLiftRepresentativesAnticommute
#check LSM.HomMPSTensorLinearLiftPhysicalCovariance
#check LSM.HomMPSTensorLinearLiftPhysicalCovariance.toHomMPSTensorRepCovariance
#check LSM.hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
#check LSM.KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData
#check LSM.klein_detected_compatible_ambient_linear_lift_physical_lsm_contradiction_of_reduction
```

- [x] **Step 2: Run the red check**

Run: `lake env lean tmp_linear_lift_klein_bridge_check.lean`

Expected: unknown identifier errors for the checked API names.

### Task 2: Implement Linear-Lift Klein Bridge

**Files:**
- Create: `/Users/hanyan/Developer/lean-LSM/LSM/MPS/LinearLiftKleinBridge.lean`

- [x] **Step 1: Add the new module**

```lean
import LSM.MPS.LinearLiftProjectiveRep
import LSM.MPS.SpinHalfKlein

namespace LSM

universe uCover uG uVL uVR uC

def KleinLinearLiftRepresentativesAnticommute
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G) (D : LinearLiftProjectiveData Cover G H) : Prop :=
  ((D.lift (D.sec (φ KleinFour.z))).toLinearMap).comp
      ((D.lift (D.sec (φ KleinFour.x))).toLinearMap) =
    (-1 : ℂ) •
      (((D.lift (D.sec (φ KleinFour.x))).toLinearMap).comp
        ((D.lift (D.sec (φ KleinFour.z))).toLinearMap))
```

- [x] **Step 2: Add conversion and contradiction wrappers**

Define:

```lean
theorem KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
structure HomMPSTensorLinearLiftPhysicalCovariance
def HomMPSTensorLinearLiftPhysicalCovariance.toHomMPSTensorRepCovariance
theorem hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
structure KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData
theorem klein_detected_compatible_ambient_linear_lift_physical_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_linear_lift_physical_reduction_data
```

- [x] **Step 3: Build the new module**

Run: `lake build LSM.MPS.LinearLiftKleinBridge`

Expected: build succeeds.

### Task 3: Root Import And Documentation

**Files:**
- Modify: `/Users/hanyan/Developer/lean-LSM/LSM.lean`
- Modify: `/Users/hanyan/Developer/lean-LSM/README.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/MPS_proof_route.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/CODE_WALKTHROUGH.md`

- [x] **Step 1: Add root import**

Add `import LSM.MPS.LinearLiftKleinBridge` after `import LSM.MPS.SpinHalfKlein`.

- [x] **Step 2: Document the bridge**

Record that cover-linear-lift physical data can now feed the finite Klein/ambient MPS contradiction route, while the full `SO(3)`/`SU(2)` topology and cohomology classifier remains outside the current formalization.

### Task 4: Verification

**Files:**
- Delete temporary: `/Users/hanyan/Developer/lean-LSM/tmp_linear_lift_klein_bridge_check.lean`

- [x] **Step 1: Run targeted checks**

Run:

```bash
lake env lean tmp_linear_lift_klein_bridge_check.lean
lake build LSM.MPS.LinearLiftKleinBridge
```

Expected: the temporary `#check` file resolves all names and the module builds.

- [x] **Step 2: Run integration checks**

Run:

```bash
lake build LSM
lake build
rg "\baxiom\b|\badmit\b|sorry" LSM -g '*.lean'
find . -maxdepth 1 -name 'tmp_*' -print
rg -n $'\t' LSM README.md docs
```

Expected: builds succeed, placeholder scan has no matches, no temporary files remain, and no tabs are found.

### Task 5: Central-Sign Lift Witness Addendum

**Files:**
- Modify: `/Users/hanyan/Developer/lean-LSM/LSM/MPS/LinearLiftKleinBridge.lean`
- Modify: `/Users/hanyan/Developer/lean-LSM/README.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/MPS_proof_route.md`
- Modify: `/Users/hanyan/Developer/lean-LSM/docs/CODE_WALKTHROUGH.md`
- Delete temporary: `/Users/hanyan/Developer/lean-LSM/tmp_linear_lift_central_sign_check.lean`

- [x] **Step 1: Red-check central-sign API**

Run: `lake env lean tmp_linear_lift_central_sign_check.lean`

Expected: unknown identifier errors for `KleinLinearLiftCentralSignWitness` and related wrappers.

- [x] **Step 2: Implement central-sign witness**

Define:

```lean
structure KleinLinearLiftCentralSignWitness
theorem KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
theorem hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
structure KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData
theorem klein_detected_compatible_ambient_linear_lift_central_sign_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_linear_lift_central_sign_reduction_data
```

- [x] **Step 3: Green-check central-sign API**

Run:

```bash
lake build LSM.MPS.LinearLiftKleinBridge
lake env lean tmp_linear_lift_central_sign_check.lean
```

Expected: module builds and the temporary `#check` file resolves all central-sign names.

- [x] **Step 4: Document central-sign route**

Record that the central-sign wrapper derives restricted anticommutation from
cover multiplication plus scalar action of the sign element.
