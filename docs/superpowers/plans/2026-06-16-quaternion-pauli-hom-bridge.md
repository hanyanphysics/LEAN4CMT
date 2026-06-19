# Quaternion Pauli Hom Bridge Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build a concrete finite spin-half Hom-space endpoint by transporting the proved Pauli `Q₈` lift on `Qubit` across a linear equivalence `(VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit`, then reusing the finite quaternion/Klein full LSM contradiction.

**Architecture:** Add one focused module importing `QuaternionPauliLift` and `QuaternionSubcoverBridge`. First define transport of `QuaternionKleinLiftData` along a linear equivalence, then specialize it to the Pauli lift and package Hom-space covariance as `QuaternionKleinLiftFullLSMReductionData`.

**Tech Stack:** Lean 4, Lake, Mathlib linear equivalences, existing `QuaternionKleinLiftData`, `quaternionPauliLiftData`, and `QuaternionKleinLiftFullLSMReductionData`.

---

### Task 1: Add The Pauli Hom Bridge

**Files:**
- Create: `LSM/MPS/QuaternionPauliHomBridge.lean`
- Modify: `LSM.lean`
- Modify docs: `README.md`, `docs/PROOF_STATUS_AND_ROADMAP.md`, `docs/MPS_proof_route.md`, `docs/CODE_WALKTHROUGH.md`

- [x] **Step 1: Red API check**

Create a temporary Lean probe:

```lean
import LSM.MPS.QuaternionSubcoverBridge
import LSM.MPS.QuaternionPauliLift

#check LSM.QuaternionKleinLiftData.transport
#check LSM.quaternionPauliHomLiftData
#check LSM.QuaternionPauliHomFullLSMReductionData
#check LSM.quaternion_pauli_hom_full_lsm_contradiction_of_reduction
```

Run:

```bash
lake env lean tmp_quaternion_pauli_hom_bridge_check.lean
```

Expected: unknown identifier errors for all new names.

- [x] **Step 2: Implement lift transport**

Add:

```lean
noncomputable def transportLinearEquiv
    (e : H₁ ≃ₗ[ℂ] H₂) (u : H₂ ≃ₗ[ℂ] H₂) : H₁ ≃ₗ[ℂ] H₁

noncomputable def QuaternionKleinLiftData.transport
    (D : QuaternionKleinLiftData H₂) (e : H₁ ≃ₗ[ℂ] H₂) :
    QuaternionKleinLiftData H₁
```

The action is `x ↦ e.symm (u (e x))`; multiplication and sign are proved by extensionality and the source `QuaternionKleinLiftData` laws.

- [x] **Step 3: Specialize Pauli lift to Hom space**

Add:

```lean
noncomputable def quaternionPauliHomLiftData
    (homEquivQubit : (VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit) :
    QuaternionKleinLiftData (VR →ₗ[ℂ] VL)
```

using `quaternionPauliLiftData.transport homEquivQubit`.

- [x] **Step 4: Add concrete Pauli-Hom full data**

Define:

```lean
structure QuaternionPauliHomFullLSMReductionData
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  homEquivQubit : (VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit
  virtualLeftRep : ProjectiveRep KleinFour VL
  virtualRightRep : ProjectiveRep KleinFour VR
  tensor : VR →ₗ[ℂ] VL
  nonzero : tensor ≠ 0
  covariance_pointwise : ...
  coherent_covariance_pointwise : ...
  translation_virtual_class : ...
```

Convert it to `QuaternionKleinLiftFullLSMReductionData`, then expose contradiction and no-data theorems.

- [x] **Step 5: Wire docs and root import**

Import `LSM.MPS.QuaternionPauliHomBridge` in `LSM.lean` after `QuaternionSubcoverBridge`. Update status docs to say the finite Hom-space endpoint can now use the concrete Pauli lift transported from `Qubit`.

- [x] **Step 6: Verify**

Run:

```bash
lake build LSM.MPS.QuaternionPauliHomBridge
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files | rg '^tmp_'
```

Expected: all builds succeed; both scans have no matches.
