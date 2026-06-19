# Pauli-Hom No-Ambient Restricted Route Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Route the concrete Pauli-Hom translated endpoint through the no-ambient restricted Klein/quaternion contradiction.

**Architecture:** Extend `QuaternionPauliHomTranslationBridge.lean` with conversions from the existing explicit virtual-translation Pauli-Hom data to `HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass` and then to `QuaternionSubcoverRestrictedTranslatedFullLSMReductionData`. The final theorem reuses `quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction`.

**Tech Stack:** Lean 4, Lake, existing MPS modules `QuaternionPauliHomBridge`, `VirtualTranslationClass`, and `RestrictedDetectedKleinRoute`.

---

### Task 1: Red Probe

**Files:**
- Create: `tmp_pauli_hom_no_ambient_probe.lean`
- Delete: `tmp_pauli_hom_no_ambient_probe.lean`

- [ ] **Step 1: Write the failing Lean probe**

```lean
import LSM.MPS.QuaternionPauliHomTranslationBridge

#check LSM.QuaternionPauliHomTranslatedFullLSMReductionData.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
#check LSM.QuaternionPauliHomTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
#check LSM.quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction_no_ambient_class
#check LSM.no_quaternion_pauli_hom_translated_full_lsm_reduction_data_no_ambient_class
```

- [ ] **Step 2: Run the probe and verify RED**

Run: `lake env lean tmp_pauli_hom_no_ambient_probe.lean`

Expected: FAIL with unknown identifier errors for the four new names.

### Task 2: Add Conversion Wrappers

**Files:**
- Modify: `LSM/MPS/QuaternionPauliHomTranslationBridge.lean`

- [ ] **Step 1: Import the no-ambient route**

```lean
import LSM.MPS.RestrictedDetectedKleinRoute
```

- [ ] **Step 2: Add no-ambient Hom tensor conversion**

```lean
noncomputable def toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      QuaternionKleinCover KleinFour VL VR
```

- [ ] **Step 3: Add restricted quaternion-subcover conversion**

```lean
noncomputable def toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
      QuaternionKleinCover KleinFour VL VR
```

Use `QuaternionKleinSubcoverData.standard (quaternionPauliHomLiftData D.homEquivQubit)`.

### Task 3: Add Contradiction Theorems And Docs

**Files:**
- Modify: `LSM/MPS/QuaternionPauliHomTranslationBridge.lean`
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`

- [ ] **Step 1: Add no-ambient contradiction theorem**

```lean
theorem quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction_no_ambient_class
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    False
```

- [ ] **Step 2: Add no-ambient nonexistence theorem**

```lean
theorem no_quaternion_pauli_hom_translated_full_lsm_reduction_data_no_ambient_class :
    ¬ Nonempty (QuaternionPauliHomTranslatedFullLSMReductionData VL VR)
```

- [ ] **Step 3: Update docs**

Record that the concrete Pauli-Hom translated endpoint now has a direct no-ambient restricted proof path.

### Task 4: Verification

**Files:**
- None

- [ ] **Step 1: Run green probe**

Run: `lake env lean tmp_pauli_hom_no_ambient_probe.lean`

Expected: PASS and print the four checked declarations.

- [ ] **Step 2: Run targeted and integration builds**

Run:

```bash
lake build LSM.MPS.QuaternionPauliHomTranslationBridge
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

- Spec coverage: the plan adds the missing concrete Pauli-Hom route to the new no-ambient restricted endpoint and verifies public identifiers.
- Placeholder scan: no placeholder steps or undefined artifact names are used.
- Type consistency: the conversion target is `QuaternionSubcoverRestrictedTranslatedFullLSMReductionData QuaternionKleinCover KleinFour VL VR`, matching the standard finite quaternion/Klein subcover.
