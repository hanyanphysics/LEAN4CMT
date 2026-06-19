# Central Extension Virtual Translation Bridge Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Remove the raw virtual multiplier-class equality assumption from the strongest central-extension and quaternion-subcover LSM endpoints, replacing it with explicit linear conjugacy of the left and right virtual projective actions.

**Architecture:** Reuse `ProjectiveRepLinearConjugacy.multiplierClass_eq`. Add translated variants of the central-extension full endpoint and quaternion finite/full endpoints that convert to the existing endpoints by deriving `translation_virtual_class` from the conjugacy field.

**Tech Stack:** Lean 4, Lake, existing `CentralExtensionFullLSMReductionData`, `QuaternionSubcoverFullLSMReductionData`, `QuaternionKleinFullLSMReductionData`, `QuaternionKleinLiftFullLSMReductionData`, and `ProjectiveRepLinearConjugacy`.

---

### Task 1: Translated Central-Extension Full Endpoint

**Files:**
- Modify: `LSM/MPS/FullCentralExtensionLSMInterface.lean`

- [x] **Step 1: Red API check**

Create a temporary Lean probe:

```lean
import LSM.MPS.FullCentralExtensionLSMInterface
import LSM.MPS.VirtualTranslationClass

#check LSM.CentralExtensionTranslatedFullLSMReductionData
#check LSM.CentralExtensionTranslatedFullLSMReductionData.toCentralExtensionFullLSMReductionData
#check LSM.central_extension_translated_full_lsm_contradiction_of_reduction
```

Run:

```bash
lake env lean tmp_central_extension_virtual_translation_check.lean
```

Expected: unknown identifier errors for the translated endpoint names.

- [x] **Step 2: Import virtual translation class theorem**

Change the import at the top of `LSM/MPS/FullCentralExtensionLSMInterface.lean`:

```lean
import LSM.MPS.CentralExtensionLift
import LSM.MPS.VirtualTranslationClass
```

- [x] **Step 3: Add translated central-extension data**

Add:

```lean
structure CentralExtensionTranslatedFullLSMReductionData
    (Cover : Type uCover) [Group Cover]
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  homTensor :
    HomMPSTensorCentralExtensionPhysicalCovariance Cover G VL VR
      Z2ProjectiveClass
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep homTensor.virtualRightRep
  spinHalfClassifier :
    CentralExtensionSpinHalfClassifierData kleinHom homTensor.physicalLift
```

- [x] **Step 4: Convert and prove contradiction**

Add:

```lean
noncomputable def CentralExtensionTranslatedFullLSMReductionData.toCentralExtensionFullLSMReductionData
theorem central_extension_translated_full_lsm_contradiction_of_reduction
theorem no_central_extension_translated_full_lsm_reduction_data
```

Use `D.virtualTranslation.multiplierClass_eq` for `translation_virtual_class`.

---

### Task 2: Translated Quaternion Endpoints

**Files:**
- Modify: `LSM/MPS/QuaternionSubcoverBridge.lean`

- [x] **Step 1: Red API check**

Create a temporary Lean probe:

```lean
import LSM.MPS.QuaternionSubcoverBridge
import LSM.MPS.VirtualTranslationClass

#check LSM.QuaternionSubcoverTranslatedFullLSMReductionData
#check LSM.QuaternionKleinTranslatedFullLSMReductionData
#check LSM.QuaternionKleinLiftTranslatedFullLSMReductionData
#check LSM.quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction
```

Run:

```bash
lake env lean tmp_quaternion_virtual_translation_check.lean
```

Expected: unknown identifier errors for the translated endpoint names.

- [x] **Step 2: Add ambient quaternion-subcover translated data**

Add `QuaternionSubcoverTranslatedFullLSMReductionData` with the same fields as
`QuaternionSubcoverFullLSMReductionData`, replacing `translation_virtual_class`
with:

```lean
virtualTranslation :
  ProjectiveRepLinearConjugacy homTensor.virtualLeftRep homTensor.virtualRightRep
```

Convert it to `QuaternionSubcoverFullLSMReductionData`.

- [x] **Step 3: Add finite Klein translated data**

Add `QuaternionKleinTranslatedFullLSMReductionData` with the same fields as
`QuaternionKleinFullLSMReductionData`, replacing raw class equality with
`virtualTranslation`, and convert it to `QuaternionKleinFullLSMReductionData`.

- [x] **Step 4: Add concrete quaternion-lift translated data**

Add `QuaternionKleinLiftTranslatedFullLSMReductionData` with the same fields as
`QuaternionKleinLiftFullLSMReductionData`, replacing raw class equality with
`virtualTranslation`, and convert it to `QuaternionKleinLiftFullLSMReductionData`.

- [x] **Step 5: Add contradiction/no-data theorems**

Expose contradiction and no-data theorems for all three translated quaternion
endpoints.

---

### Task 3: Docs And Verification

**Files:**
- Modify: `LSM.lean` only if imports require explicit root ordering changes.
- Modify docs: `README.md`, `docs/PROOF_STATUS_AND_ROADMAP.md`,
  `docs/MPS_proof_route.md`, `docs/CODE_WALKTHROUGH.md`

- [x] **Step 1: Update docs**

State that the central-extension and quaternion endpoints now have translated
variants where left/right virtual class equality is derived from explicit
projective-representation conjugacy.

- [x] **Step 2: Verify**

Run:

```bash
lake build LSM.MPS.FullCentralExtensionLSMInterface
lake build LSM.MPS.QuaternionSubcoverBridge
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files | rg '^tmp_'
```

Expected: all builds succeed; both scans have no matches.
