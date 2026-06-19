# Full Central-Extension LSM Interface Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add a top-level Lean endpoint for the current non-excluded LSM route: central-extension spin-half classifier data plus Hom-space MPS tensor covariance implies contradiction.

**Architecture:** Keep the new endpoint as a thin wrapper over `CentralExtensionClassifiedMPSReductionData`, so it adds no new mathematical assumptions and does not duplicate the proof. Place the wrapper in its own MPS module and import it from `LSM.lean`.

**Tech Stack:** Lean 4, Lake, Mathlib, existing `LSM.MPS.CentralExtensionLift` APIs.

---

### Task 1: Red Check For Missing Endpoint

**Files:**
- Create: `tmp_full_central_extension_interface_check.lean`

- [ ] **Step 1: Write the failing Lean check**

```lean
import LSM.MPS.CentralExtensionLift

#check LSM.CentralExtensionFullLSMReductionData
#check LSM.CentralExtensionFullLSMReductionData.toCentralExtensionClassifiedMPSReductionData
#check LSM.central_extension_full_lsm_contradiction_of_reduction
#check LSM.no_central_extension_full_lsm_reduction_data
```

- [ ] **Step 2: Run the check to verify it fails**

Run: `lake env lean tmp_full_central_extension_interface_check.lean`

Expected: Lean reports unknown constants for the four new endpoint names.

### Task 2: Implement Thin Final Interface

**Files:**
- Create: `LSM/MPS/FullCentralExtensionLSMInterface.lean`
- Modify: `LSM.lean`

- [ ] **Step 1: Add the new module**

Define:

```lean
structure CentralExtensionFullLSMReductionData
    (Cover : Type uCover) [Group Cover]
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where

noncomputable def
    CentralExtensionFullLSMReductionData.toCentralExtensionClassifiedMPSReductionData
    (D : CentralExtensionFullLSMReductionData Cover G VL VR) :
    CentralExtensionClassifiedMPSReductionData Cover G VL VR

theorem central_extension_full_lsm_contradiction_of_reduction
    (D : CentralExtensionFullLSMReductionData Cover G VL VR) :
    False

theorem no_central_extension_full_lsm_reduction_data :
    ¬ Nonempty (CentralExtensionFullLSMReductionData Cover G VL VR)
```

The fields should be:

```lean
kleinHom : KleinFour →* G
homTensor : HomMPSTensorCentralExtensionPhysicalCovariance Cover G VL VR Z2ProjectiveClass
translation_virtual_class :
  projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
      homTensor.virtualLeftRep.toMultiplier =
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
      homTensor.virtualRightRep.toMultiplier
spinHalfClassifier : CentralExtensionSpinHalfClassifierData kleinHom homTensor.physicalLift
```

- [ ] **Step 2: Import it from the root**

Add `import LSM.MPS.FullCentralExtensionLSMInterface` after `LSM.MPS.CentralExtensionLift` in `LSM.lean`.

- [ ] **Step 3: Run the original check and targeted build**

Run:

```bash
lake env lean tmp_full_central_extension_interface_check.lean
lake build LSM.MPS.FullCentralExtensionLSMInterface
```

Expected: both commands succeed.

### Task 3: Document Endpoint Status

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`

- [ ] **Step 1: Mention the new final endpoint**

Add concise text saying `CentralExtensionFullLSMReductionData` is the current top-level formal endpoint after excluding the unique-gapped-ground-state-to-MPS chain.

- [ ] **Step 2: Keep remaining gaps explicit**

State that the concrete `SU(2) → SO(3)` cover/cohomology classifier remains future work, as does the excluded ground-state-to-MPS chain.

### Task 4: Final Verification

**Files:**
- Delete: `tmp_full_central_extension_interface_check.lean`

- [ ] **Step 1: Remove the temp check file**

Use `apply_patch` to delete `tmp_full_central_extension_interface_check.lean`.

- [ ] **Step 2: Run verification**

Run:

```bash
lake build LSM.MPS.FullCentralExtensionLSMInterface
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
find . -maxdepth 1 -name 'tmp_*' -print
```

Expected: all builds succeed, the placeholder scan prints no matches, and no root temp files remain.

### Self-Review

- Spec coverage: this plan advances the objective by naming and proving the current strongest non-excluded endpoint without touching the excluded ground-state-to-MPS chain.
- Placeholder scan: no unfinished placeholder markers or undefined
  implementation placeholders are used.
- Type consistency: all field names match the existing `CentralExtensionClassifiedMPSReductionData` and `HomMPSTensorCentralExtensionPhysicalCovariance` APIs.
