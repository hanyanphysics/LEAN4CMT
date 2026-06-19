# Quaternion Klein Cover Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Formalize the finite quaternion cover of the detected Klein-four subgroup and package its central sign as central-extension classifier data.

**Architecture:** Add a focused MPS module over Mathlib's `QuaternionGroup 2`. The module defines the quotient projection to `KleinFour`, a section, the central sign element, and a small `QuaternionKleinLiftData` interface that turns any linear representation of this concrete cover with sign acting by `-id` into the existing `CentralExtensionLinearLiftData` and `CentralExtensionSpinHalfClassifierData`.

**Tech Stack:** Lean 4, Lake, Mathlib `QuaternionGroup`, existing `LSM.MPS.CentralExtensionLift` APIs.

---

### Task 1: Red Check For Concrete Cover API

**Files:**
- Create: `tmp_quaternion_klein_cover_check.lean`

- [ ] **Step 1: Write the failing Lean check**

```lean
import LSM.MPS.CentralExtensionLift

#check LSM.QuaternionKleinCover
#check LSM.quaternionKleinProjection
#check LSM.quaternionKleinSection
#check LSM.quaternionKleinSign
#check LSM.QuaternionKleinLiftData
#check LSM.QuaternionKleinLiftData.toCentralExtensionLinearLiftData
#check LSM.QuaternionKleinLiftData.toCentralExtensionSpinHalfClassifierData
```

- [ ] **Step 2: Run the check to verify it fails**

Run: `lake env lean tmp_quaternion_klein_cover_check.lean`

Expected: Lean reports unknown constants for the new quaternion-cover names.

### Task 2: Implement The Concrete Q8/Klein Cover Module

**Files:**
- Create: `LSM/MPS/QuaternionKleinCover.lean`
- Modify: `LSM.lean`

- [ ] **Step 1: Add concrete cover definitions**

Define:

```lean
abbrev QuaternionKleinCover := QuaternionGroup 2
def quaternionKleinSign : QuaternionKleinCover := QuaternionGroup.a 2
def quaternionKleinProjection : QuaternionKleinCover →* KleinFour
def quaternionKleinSection : KleinFour → QuaternionKleinCover
theorem quaternionKleinProjection_section :
    ∀ g : KleinFour, quaternionKleinProjection (quaternionKleinSection g) = g
theorem quaternionKlein_sign_commutator :
    quaternionKleinSection KleinFour.z * quaternionKleinSection KleinFour.x =
      quaternionKleinSign *
        (quaternionKleinSection KleinFour.x * quaternionKleinSection KleinFour.z)
```

- [ ] **Step 2: Add the lift-data interface**

Define:

```lean
structure QuaternionKleinLiftData
    (H : Type uH) [AddCommGroup H] [Module ℂ H] where
  lift : QuaternionKleinCover → H ≃ₗ[ℂ] H
  lift_one : (lift 1).toLinearMap = LinearMap.id
  lift_mul :
    ∀ a b : QuaternionKleinCover,
      (lift a).toLinearMap.comp (lift b).toLinearMap =
        (lift (a * b)).toLinearMap
  sign_linear :
    (lift quaternionKleinSign).toLinearMap = (-1 : ℂ) • LinearMap.id
```

- [ ] **Step 3: Convert it to central-extension data**

Define:

```lean
noncomputable def QuaternionKleinLiftData.toCentralExtensionLinearLiftData
    (D : QuaternionKleinLiftData H) :
    CentralExtensionLinearLiftData QuaternionKleinCover KleinFour H

noncomputable def QuaternionKleinLiftData.toKleinCentralExtensionSignWitness
    (D : QuaternionKleinLiftData H) :
    KleinCentralExtensionSignWitness
      (MonoidHom.id KleinFour) D.toCentralExtensionLinearLiftData

noncomputable def QuaternionKleinLiftData.toCentralExtensionSpinHalfClassifierData
    (D : QuaternionKleinLiftData H) :
    CentralExtensionSpinHalfClassifierData
      (MonoidHom.id KleinFour) D.toCentralExtensionLinearLiftData
```

Also add direct theorem wrappers for ambient class detection and nontriviality.

- [ ] **Step 4: Import it from the root**

Add `import LSM.MPS.QuaternionKleinCover` after `LSM.MPS.FullCentralExtensionLSMInterface` in `LSM.lean`.

### Task 3: Green Check And Documentation

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`

- [ ] **Step 1: Run the green Lean check**

Update `tmp_quaternion_klein_cover_check.lean` to import `LSM.MPS.QuaternionKleinCover`, then run:

```bash
lake env lean tmp_quaternion_klein_cover_check.lean
lake build LSM.MPS.QuaternionKleinCover
```

Expected: both commands succeed.

- [ ] **Step 2: Document the new concrete finite-cover package**

State that the finite `QuaternionGroup 2 -> KleinFour` cover, section, central sign, and lift-data bridge are now formalized. State separately that the full continuous `SU(2) -> SO(3)` topology/classifier remains future work.

### Task 4: Final Verification

**Files:**
- Delete: `tmp_quaternion_klein_cover_check.lean`
- Delete: `tmp_quaternion_api_probe.lean`

- [ ] **Step 1: Remove temporary Lean files**

Use `apply_patch` to delete both root temp files.

- [ ] **Step 2: Run verification**

Run:

```bash
lake build LSM.MPS.QuaternionKleinCover
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
find . -maxdepth 1 -name 'tmp_*' -print
```

Expected: all builds succeed, the placeholder scan prints no matches, and no root temp files remain.

### Self-Review

- Spec coverage: this plan advances the remaining non-excluded spin-cover/classifier branch by replacing abstract finite-Klein cover data with the concrete quaternion cover of the detected Klein subgroup.
- Placeholder scan: this plan contains no unfinished placeholder markers.
- Type consistency: all conversion targets match the existing central-extension APIs in `LSM.MPS.CentralExtensionLift`.
