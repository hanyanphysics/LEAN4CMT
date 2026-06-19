# Virtual Translation Class Bridge Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Replace the raw virtual class equality assumption in the concrete Pauli-Hom endpoint with an explicit linear conjugacy between left and right virtual projective representations.

**Architecture:** Add a generic MPS module proving that linearly conjugate projective representations have equal cocycles and equal multiplier classes. Add a focused Pauli-Hom translation bridge that converts explicit virtual translation conjugacy into the existing `QuaternionPauliHomFullLSMReductionData`.

**Tech Stack:** Lean 4, Lake, existing `ProjectiveRep`, `ProjectiveRep.toMultiplier`, `ProjectiveMultiplierClassGroup`, `QuaternionPauliHomFullLSMReductionData`.

---

### Task 1: Generic Linear-Conjugacy Class Theorem

**Files:**
- Create: `LSM/MPS/VirtualTranslationClass.lean`

- [x] **Step 1: Red API check**

Create a temporary Lean probe:

```lean
import LSM.MPS.ProjectiveRepMultiplier

#check LSM.ProjectiveRepLinearConjugacy
#check LSM.ProjectiveRepLinearConjugacy.cocycle_eq
#check LSM.ProjectiveRepLinearConjugacy.multiplierClass_eq
```

Run:

```bash
lake env lean tmp_virtual_translation_class_check.lean
```

Expected: unknown identifier errors for all three names.

- [x] **Step 2: Implement the conjugacy structure**

Add:

```lean
structure ProjectiveRepLinearConjugacy
    (left : ProjectiveRep G VL) (right : ProjectiveRep G VR) where
  equiv : VL ≃ₗ[ℂ] VR
  intertwines : ∀ g v, right.ρ g (equiv v) = equiv (left.ρ g v)
```

- [x] **Step 3: Prove cocycle equality**

Add:

```lean
theorem ProjectiveRepLinearConjugacy.cocycle_eq
    [Nontrivial VL]
    (C : ProjectiveRepLinearConjugacy left right) :
    left.cocycle = right.cocycle
```

Proof method: choose a nonzero `v : VL`, compare the two projective
multiplication laws on `C.equiv v`, use `C.intertwines` to rewrite the left law
into the right carrier, and cancel the nonzero vector
`right.ρ (g * h) (C.equiv v)`.

- [x] **Step 4: Prove multiplier-class equality**

Add:

```lean
theorem ProjectiveRepLinearConjugacy.multiplierClass_eq
    [Nontrivial VL] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Class]
    (C : ProjectiveRepLinearConjugacy left right) :
    projectiveMultiplierClass (G := G) (Class := Class) left.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Class) right.toMultiplier
```

Proof method: apply `projectiveMultiplierClass_congr` to `C.cocycle_eq`.

---

### Task 2: Pauli-Hom Translated Endpoint

**Files:**
- Create: `LSM/MPS/QuaternionPauliHomTranslationBridge.lean`
- Modify: `LSM.lean`
- Modify docs: `README.md`, `docs/PROOF_STATUS_AND_ROADMAP.md`, `docs/MPS_proof_route.md`, `docs/CODE_WALKTHROUGH.md`

- [x] **Step 1: Red API check**

Create a temporary Lean probe:

```lean
import LSM.MPS.QuaternionPauliHomBridge
import LSM.MPS.VirtualTranslationClass

#check LSM.QuaternionPauliHomTranslatedFullLSMReductionData
#check LSM.QuaternionPauliHomTranslatedFullLSMReductionData.toQuaternionPauliHomFullLSMReductionData
#check LSM.quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction
```

Run:

```bash
lake env lean tmp_quaternion_pauli_hom_translation_check.lean
```

Expected: unknown identifier errors for the translated endpoint names.

- [x] **Step 2: Implement translated data**

Add:

```lean
structure QuaternionPauliHomTranslatedFullLSMReductionData
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  homEquivQubit : (VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit
  virtualLeftRep : ProjectiveRep KleinFour VL
  virtualRightRep : ProjectiveRep KleinFour VR
  virtualTranslation :
    ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep
  tensor : VR →ₗ[ℂ] VL
  nonzero : tensor ≠ 0
  covariance_pointwise :
    ∀ g v,
      (quaternionPauliHomProjectiveRep homEquivQubit).ρ g tensor v =
        virtualLeftRep.ρ g (tensor ((virtualRightRep.ρ g).symm v))
  coherent_covariance_pointwise :
    ∀ g h v,
      (quaternionPauliHomProjectiveRep homEquivQubit).ρ g
          ((quaternionPauliHomProjectiveRep homEquivQubit).ρ h tensor) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (tensor ((virtualRightRep.ρ h).symm
              ((virtualRightRep.ρ g).symm v))))
```

- [x] **Step 3: Convert to existing Pauli-Hom endpoint**

Add:

```lean
noncomputable def QuaternionPauliHomTranslatedFullLSMReductionData.toQuaternionPauliHomFullLSMReductionData
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    QuaternionPauliHomFullLSMReductionData VL VR
```

Set `translation_virtual_class := D.virtualTranslation.multiplierClass_eq`.

- [x] **Step 4: Add contradiction/no-data theorems**

Expose:

```lean
theorem quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_pauli_hom_translated_full_lsm_reduction_data
```

- [x] **Step 5: Wire docs and imports**

Import `LSM.MPS.VirtualTranslationClass` and
`LSM.MPS.QuaternionPauliHomTranslationBridge` from `LSM.lean`. Update docs to
state that virtual class equality can now be derived from explicit linear
conjugacy of the left and right virtual actions.

- [x] **Step 6: Verify**

Run:

```bash
lake build LSM.MPS.VirtualTranslationClass
lake build LSM.MPS.QuaternionPauliHomTranslationBridge
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files | rg '^tmp_'
```

Expected: all builds succeed; both scans have no matches.
