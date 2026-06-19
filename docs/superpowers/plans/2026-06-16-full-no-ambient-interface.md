# Full No-Ambient Interface Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add a top-level final endpoint for the detected finite-Klein MPS route that needs no ambient projective-class group, no ambient pullback compatibility, and no quaternion/central-extension presentation when a raw restricted Klein detector is already supplied.

**Architecture:** Create `LSM/MPS/FullNoAmbientLSMInterface.lean`. The file imports `RestrictedDetectedKleinRoute`, defines one detector proposition with commutator and anticommutation constructors, packages the final Hom tensor/virtual translation/detector data, and proves contradiction by reusing the no-ambient restricted route.

**Tech Stack:** Lean 4, Lake, existing `ProjectiveRep`, `HomMPSTensorRepCovarianceNoAmbientClass`, and finite Klein `Z2ProjectiveClass` classifier APIs.

---

### Task 1: Red Probe

**Files:**
- Create: `tmp_full_no_ambient_probe.lean`

- [ ] **Step 1: Write the failing probe**

```lean
import LSM

#check LSM.KleinPhysicalSpinHalfDetector
#check LSM.KleinPhysicalSpinHalfDetector.to_restricted_spinHalf_class
#check LSM.DetectedKleinFullNoAmbientLSMReductionData
#check LSM.detected_klein_full_no_ambient_lsm_contradiction_of_reduction
#check LSM.no_detected_klein_full_no_ambient_lsm_reduction_data
#check LSM.KleinDetectedRepCommutatorRestrictedReductionData.toDetectedKleinFullNoAmbientLSMReductionData
#check LSM.KleinDetectedRepAnticommutingRestrictedReductionData.toDetectedKleinFullNoAmbientLSMReductionData
```

- [ ] **Step 2: Run the probe and verify red**

Run: `lake env lean tmp_full_no_ambient_probe.lean`

Expected: Lean reports unknown identifiers for all new names.

### Task 2: Implement The Interface

**Files:**
- Create: `LSM/MPS/FullNoAmbientLSMInterface.lean`
- Modify: `LSM.lean`

- [ ] **Step 1: Define `KleinPhysicalSpinHalfDetector`**

Use an inductive `Prop` with constructors for:

```lean
kleinMultiplierCommutator ((ρ.toMultiplierOfNonzero hv).pullback φ) = (-1 : ℂˣ)
KleinProjectiveRepresentativesAnticommute φ ρ
```

- [ ] **Step 2: Prove `to_restricted_spinHalf_class`**

Case on the detector and call the existing commutator or anticommutation class detector theorem.

- [ ] **Step 3: Define `DetectedKleinFullNoAmbientLSMReductionData`**

Fields:

```lean
kleinHom : KleinFour →* G
homTensor : HomMPSTensorRepCovarianceNoAmbientClass G VL VR
virtualTranslation : ProjectiveRepLinearConjugacy homTensor.virtualLeftRep homTensor.virtualRightRep
physicalSpinHalf : KleinPhysicalSpinHalfDetector kleinHom homTensor.physicalRep homTensor.nonzero
```

- [ ] **Step 4: Prove contradiction and no-data theorems**

Use `hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class` and the detector theorem.

- [ ] **Step 5: Add conversions from existing commutator and anticommuting data**

Add namespace defs for `KleinDetectedRepCommutatorRestrictedReductionData` and `KleinDetectedRepAnticommutingRestrictedReductionData`.

- [ ] **Step 6: Root import**

Add `import LSM.MPS.FullNoAmbientLSMInterface` to `LSM.lean`.

### Task 3: Docs And Verification

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`
- Delete: `tmp_full_no_ambient_probe.lean`

- [ ] **Step 1: Update status docs**

State that the strongest final formal endpoint is now the full no-ambient detected Klein interface, while the excluded ground-state-to-MPS/covariance/canonical-form chain remains external.

- [ ] **Step 2: Verify**

Run:

```bash
lake env lean tmp_full_no_ambient_probe.lean
lake build LSM.MPS.FullNoAmbientLSMInterface
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files -g 'tmp_*'
```

Expected: the probe passes after implementation, all builds succeed, and both scans are empty after deleting the probe.
