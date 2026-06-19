# Quaternion Subcover Bridge Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add a Lean bridge from a detected quaternion/Klein subcover inside an ambient central-extension physical lift to the existing central-extension MPS contradiction.

**Architecture:** Create one focused MPS module importing `QuaternionKleinCover`. It packages a homomorphism from the concrete `QuaternionKleinCover` into an ambient cover, section compatibility over a detected `KleinFour` subgroup, and the central sign acting by `-id`; from this it derives `KleinCentralExtensionSignWitness`, `CentralExtensionSpinHalfClassifierData`, and a full reduced contradiction wrapper.

**Tech Stack:** Lean 4, Lake, Mathlib, existing `CentralExtensionLinearLiftData`, `HomMPSTensorCentralExtensionPhysicalCovariance`, `CentralExtensionFullLSMReductionData`, and `QuaternionKleinCover`.

---

### Task 1: Add The Quaternion Subcover Bridge

**Files:**
- Create: `LSM/MPS/QuaternionSubcoverBridge.lean`
- Modify: `LSM.lean`

- [x] **Step 1: Create the bridge structure**

Define `QuaternionKleinSubcoverData` with fields `coverHom`, `projection_coverHom`, `section_coverHom`, and `sign_linear`.

- [x] **Step 2: Derive central-sign witness**

Implement `QuaternionKleinSubcoverData.toKleinCentralExtensionSignWitness` using `quaternionKlein_sign_commutator` mapped through `coverHom`.

- [x] **Step 3: Derive classifier package**

Implement `QuaternionKleinSubcoverData.toCentralExtensionSpinHalfClassifierData` from an explicit pullback-compatibility instance.

- [x] **Step 4: Add full reduction wrapper**

Define `QuaternionSubcoverFullLSMReductionData`, convert it to `CentralExtensionFullLSMReductionData`, and prove contradiction/no-data theorems.

- [x] **Step 4b: Add finite Klein specialization**

Define `QuaternionKleinFullLSMReductionData`, convert it to `QuaternionSubcoverFullLSMReductionData`, and prove contradiction/no-data theorems without an ambient pullback-compatibility field.

- [x] **Step 5: Wire the module**

Add `import LSM.MPS.QuaternionSubcoverBridge` to `LSM.lean`.

- [x] **Step 6: Verify**

Run:

```bash
lake build LSM.MPS.QuaternionSubcoverBridge
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
```

Expected: all builds succeed and the placeholder scan has no matches.

---

### Task 2: Add A Concrete Quaternion-Lift Full Endpoint

**Goal:** Let the finite-Klein full LSM contradiction start directly from
`QuaternionKleinLiftData (VR →ₗ[ℂ] VL)` and Hom-space tensor covariance, rather
than requiring the caller to manually package identity subcover compatibility.

**Files:**
- Modify: `LSM/MPS/QuaternionSubcoverBridge.lean`
- Update docs: `README.md`, `docs/PROOF_STATUS_AND_ROADMAP.md`,
  `docs/MPS_proof_route.md`, `docs/CODE_WALKTHROUGH.md`

- [x] **Step 1: Add the standard identity-subcover constructor**

Define `QuaternionKleinSubcoverData.standard` for
`D : QuaternionKleinLiftData H`, targeting
`D.toCentralExtensionLinearLiftData`.

- [x] **Step 2: Add the concrete finite full-data wrapper**

Define `QuaternionKleinLiftFullLSMReductionData` with:

```lean
physicalLift : QuaternionKleinLiftData (VR →ₗ[ℂ] VL)
virtualLeftRep : ProjectiveRep KleinFour VL
virtualRightRep : ProjectiveRep KleinFour VR
tensor : VR →ₗ[ℂ] VL
nonzero : tensor ≠ 0
covariance_pointwise : ...
coherent_covariance_pointwise : ...
translation_virtual_class : ...
```

Convert it to `QuaternionKleinFullLSMReductionData`.

- [x] **Step 3: Add contradiction/no-data theorems**

Expose:

```lean
quaternion_klein_lift_full_lsm_contradiction_of_reduction
no_quaternion_klein_lift_full_lsm_reduction_data
```

- [x] **Step 4: Verify**

Run:

```bash
lake build LSM.MPS.QuaternionSubcoverBridge
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
```
