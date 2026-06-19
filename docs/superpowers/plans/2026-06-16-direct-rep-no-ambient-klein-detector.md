# Direct Rep No-Ambient Klein Detector Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add no-ambient restricted Klein contradiction wrappers whose physical spin-half input is supplied directly by a projective-representation commutator or anticommutation witness.

**Architecture:** Extend `LSM/MPS/RestrictedDetectedKleinRoute.lean` near the existing raw Hom tensor contradiction. Reuse the restricted class detector theorems from `SpinHalfKlein.lean`, then package the same assumptions as reduction-data structures with no ambient `ProjectiveMultiplierClassGroup G Z2ProjectiveClass`.

**Tech Stack:** Lean 4, Lake, existing `ProjectiveRep`, `ProjectiveMultiplier`, and `Z2ProjectiveClass` APIs.

---

### Task 1: Red Probe

**Files:**
- Create: `tmp_rep_anticomm_no_ambient_probe.lean`

- [ ] **Step 1: Write the failing probe**

```lean
import LSM.MPS.RestrictedDetectedKleinRoute

#check LSM.hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_commutator_no_ambient_class
#check LSM.hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_anticommute_no_ambient_class
#check LSM.KleinDetectedRepCommutatorRestrictedReductionData
#check LSM.KleinDetectedRepAnticommutingRestrictedReductionData
```

- [ ] **Step 2: Run the probe and verify red**

Run: `lake env lean tmp_rep_anticomm_no_ambient_probe.lean`

Expected: Lean reports unknown constants for the four new names.

### Task 2: Implement Direct Wrappers

**Files:**
- Modify: `LSM/MPS/RestrictedDetectedKleinRoute.lean`

- [ ] **Step 1: Add the commutator wrapper**

Add a theorem after `hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class`:

```lean
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_commutator_no_ambient_class
    (φ : KleinFour →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hcomm :
      kleinMultiplierCommutator
          ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
        (-1 : ℂˣ)) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
    φ D virtualTranslation
    (projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_commutator
      φ D.physicalRep D.nonzero hcomm)
```

- [ ] **Step 2: Add the anticommutation wrapper**

Add:

```lean
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_anticommute_no_ambient_class
    (φ : KleinFour →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hanti : KleinProjectiveRepresentativesAnticommute φ D.physicalRep) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
    φ D virtualTranslation
    (projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
      φ D.physicalRep D.nonzero hanti)
```

### Task 3: Implement Reduction Data

**Files:**
- Modify: `LSM/MPS/RestrictedDetectedKleinRoute.lean`

- [ ] **Step 1: Add commutator reduction data**

Add a structure with fields `kleinHom`, `homTensor`, `virtualTranslation`, and `physical_commutator_on_klein`, followed by contradiction and no-data theorems that call the commutator wrapper.

- [ ] **Step 2: Add anticommuting reduction data**

Add a structure with fields `kleinHom`, `homTensor`, `virtualTranslation`, and `physical_anticommuting_on_klein`, followed by contradiction and no-data theorems that call the anticommutation wrapper.

### Task 4: Docs And Verification

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`
- Delete: `tmp_rep_anticomm_no_ambient_probe.lean`

- [ ] **Step 1: Update docs**

Mention that the no-ambient restricted route now accepts direct projective-representation commutator and anticommutation witnesses, in addition to central-extension/quaternion-subcover witnesses.

- [ ] **Step 2: Verify**

Run:

```bash
lake env lean tmp_rep_anticomm_no_ambient_probe.lean
lake build LSM.MPS.RestrictedDetectedKleinRoute
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files -g 'tmp_*'
```

Expected: all Lean/Lake commands succeed, placeholder scan is empty, temp scan is empty after deleting the probe.
