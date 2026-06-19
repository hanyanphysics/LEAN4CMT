# Restricted Detected Klein Route Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove the ambient central-extension/quaternion MPS contradiction by restricting to the detected Klein subgroup, avoiding the `ProjectiveMultiplierClassPullbackCompatible` assumption on the ambient projective-class map.

**Architecture:** Add a pullback theorem for `ProjectiveRepLinearConjugacy`, add a finite restricted spin-half theorem from anticommuting Klein representatives, then route linear-lift/central-extension/quaternion subcover data through the existing subgroup-detected Hom tensor theorem.

**Tech Stack:** Lean 4, Lake, existing `HomMPSTensorRepCovariance`, `ProjectiveRepLinearConjugacy`, `KleinProjectiveRepresentativesAnticommute`, `KleinLinearLiftCentralSignWitness`, `KleinCentralExtensionSignWitness`, and quaternion subcover data.

---

### Task 1: Pull Back Virtual Translation Conjugacy

**Files:**
- Modify: `LSM/MPS/VirtualTranslationClass.lean`

- [x] **Step 1: Red API check**

Create a temporary Lean probe:

```lean
import LSM.MPS.VirtualTranslationClass

#check LSM.ProjectiveRepLinearConjugacy.pullback
#check LSM.ProjectiveRepLinearConjugacy.pullback_multiplierClass_eq
```

Run:

```bash
lake env lean tmp_virtual_translation_pullback_check.lean
```

Expected: unknown identifier errors for both new names.

- [x] **Step 2: Implement pullback conjugacy**

Add:

```lean
noncomputable def ProjectiveRepLinearConjugacy.pullback
    (φ : K →* G) (C : ProjectiveRepLinearConjugacy left right) :
    ProjectiveRepLinearConjugacy (left.pullback φ) (right.pullback φ)
```

- [x] **Step 3: Implement restricted multiplier class equality**

Add:

```lean
theorem ProjectiveRepLinearConjugacy.pullback_multiplierClass_eq
    [Nontrivial VL] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup K Class]
    (φ : K →* G)
    (C : ProjectiveRepLinearConjugacy left right) :
    projectiveMultiplierClass (G := K) (Class := Class)
        (left.toMultiplier.pullback φ) =
      projectiveMultiplierClass (G := K) (Class := Class)
        (right.toMultiplier.pullback φ)
```

Use `ProjectiveRep.toMultiplier_pullback_cocycle` and `C.pullback.multiplierClass_eq`.

---

### Task 2: Restricted Physical Spin-Half Detector

**Files:**
- Modify: `LSM/MPS/SpinHalfKlein.lean`

- [x] **Step 1: Red API check**

Create a temporary Lean probe:

```lean
import LSM.MPS.SpinHalfKlein

#check LSM.projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_commutator
#check LSM.projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
```

Run:

```bash
lake env lean tmp_klein_restricted_spinhalf_check.lean
```

Expected: unknown identifier errors for both theorem names.

- [x] **Step 2: Add restricted commutator theorem**

Prove that if
`kleinMultiplierCommutator ((ρ.toMultiplierOfNonzero hv).pullback φ) = -1`,
then the restricted multiplier class is `Z2ProjectiveClass.spinHalf`.

- [x] **Step 3: Add restricted anticommutation theorem**

Combine the existing
`projectiveRep_klein_commutator_eq_neg_one_of_anticommute` with the restricted
commutator theorem.

---

### Task 3: No-Pullback-Compatible Linear/Central Route

**Files:**
- Modify: `LSM/MPS/LinearLiftKleinBridge.lean`
- Modify: `LSM/MPS/CentralExtensionLift.lean`

- [x] **Step 1: Red API check**

Create a temporary Lean probe:

```lean
import LSM.MPS.CentralExtensionLift
import LSM.MPS.VirtualTranslationClass

#check LSM.hom_mps_tensor_linear_lift_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
#check LSM.hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
#check LSM.KleinDetectedAmbientCentralExtensionTranslatedSignReductionData
```

Run:

```bash
lake env lean tmp_no_pullback_central_route_check.lean
```

Expected: unknown identifier errors for all new names.

- [x] **Step 2: Add linear-lift theorem**

Prove a linear-lift MPS contradiction from:

```lean
virtualTranslation :
  ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep
hphysical_central_sign :
  KleinLinearLiftCentralSignWitness φ D.physicalLift
```

using `hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback`.

- [x] **Step 3: Add central-extension theorem and data wrapper**

Define `hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign`
and `KleinDetectedAmbientCentralExtensionTranslatedSignReductionData` with no
`ProjectiveMultiplierClassPullbackCompatible` field.

---

### Task 4: No-Pullback-Compatible Quaternion Subcover Route

**Files:**
- Modify: `LSM/MPS/QuaternionSubcoverBridge.lean`

- [x] **Step 1: Red API check**

Create a temporary Lean probe:

```lean
import LSM.MPS.QuaternionSubcoverBridge
import LSM.MPS.VirtualTranslationClass

#check LSM.QuaternionSubcoverDetectedTranslatedFullLSMReductionData
#check LSM.quaternion_subcover_detected_translated_full_lsm_contradiction_of_reduction
```

Run:

```bash
lake env lean tmp_quaternion_detected_translated_check.lean
```

Expected: unknown identifier errors for both new names.

- [x] **Step 2: Add detected translated quaternion subcover data**

Define a wrapper with fields `kleinHom`, `homTensor`, `virtualTranslation`, and
`quaternion_subcover`, but no `class_pullback_compatible`.

- [x] **Step 3: Add contradiction/no-data theorems**

Use the central-extension no-pullback-compatible theorem and
`QuaternionKleinSubcoverData.toKleinCentralExtensionSignWitness`.

---

### Task 5: Docs And Verification

**Files:**
- Modify docs: `README.md`, `docs/PROOF_STATUS_AND_ROADMAP.md`,
  `docs/MPS_proof_route.md`, `docs/CODE_WALKTHROUGH.md`

- [x] **Step 1: Update docs**

State that the ambient contradiction route no longer needs ambient
pullback-compatibility when one is content to restrict the contradiction to the
detected Klein subgroup; the full ambient `SU(2) -> SO(3)` classifier remains
future work only for identifying the ambient class itself.

- [x] **Step 2: Verify**

Run:

```bash
lake build LSM.MPS.VirtualTranslationClass
lake build LSM.MPS.SpinHalfKlein
lake build LSM.MPS.LinearLiftKleinBridge
lake build LSM.MPS.CentralExtensionLift
lake build LSM.MPS.QuaternionSubcoverBridge
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files | rg '^tmp_'
```

Expected: all builds succeed; both scans have no matches.
