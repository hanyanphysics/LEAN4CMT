# No-Ambient Restricted Klein Route Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove the restricted detected Klein/Quaternion MPS contradiction without requiring an ambient `ProjectiveMultiplierClassGroup G Z2ProjectiveClass`.

**Architecture:** Add an additive Lean module that keeps Hom-space tensor covariance at the raw projective-representation level over the ambient group, then classifies only after pullback to `KleinFour`. Reuse the existing Hom virtual action cocycle comparison, finite Klein spin-half detector, linear-lift central-sign bridge, virtual translation conjugacy theorem, and quaternion-subcover witness.

**Tech Stack:** Lean 4, Lake, existing `LSM.MPS` projective-representation, Hom tensor, linear-lift, central-extension, and quaternion-subcover modules.

---

### Task 1: Red Probe For No-Ambient Identifiers

**Files:**
- Create: `tmp_no_ambient_restricted_probe.lean`
- Delete: `tmp_no_ambient_restricted_probe.lean`

- [ ] **Step 1: Write the failing Lean probe**

```lean
import LSM.MPS.QuaternionSubcoverBridge

#check LSM.HomMPSTensorRepCovarianceNoAmbientClass
#check LSM.hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
#check LSM.HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
#check LSM.QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
```

- [ ] **Step 2: Run the probe and verify RED**

Run: `lake env lean tmp_no_ambient_restricted_probe.lean`

Expected: FAIL with unknown identifier errors for the four new names.

### Task 2: Add The No-Ambient Restricted Module

**Files:**
- Create: `LSM/MPS/RestrictedDetectedKleinRoute.lean`

- [ ] **Step 1: Define raw Hom tensor covariance**

```lean
structure HomMPSTensorRepCovarianceNoAmbientClass
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL)
  virtualLeftRep : ProjectiveRep G VL
  virtualRightRep : ProjectiveRep G VR
  tensor : VR →ₗ[ℂ] VL
  nonzero : tensor ≠ 0
  covariance_pointwise :
    ∀ g v, physicalRep.ρ g tensor v =
      virtualLeftRep.ρ g (tensor ((virtualRightRep.ρ g).symm v))
  coherent_covariance_pointwise :
    ∀ g h v, physicalRep.ρ g (physicalRep.ρ h tensor) v =
      virtualLeftRep.ρ g
        (virtualLeftRep.ρ h
          (tensor ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v))))
```

- [ ] **Step 2: Prove raw physical cocycle equals Hom virtual `mulInv` cocycle**

Use `projective_cocycle_eq_of_common_action_on_nonzero_vector` exactly as in `HomMPSTensorMultiplierBridge.physicalMultiplier_cocycle_eq_virtual_mulInv`, but target:

```lean
D.physicalRep.cocycle =
  (D.virtualLeftRep.toMultiplier.mulInv D.virtualRightRep.toMultiplier).cocycle
```

- [ ] **Step 3: Prove restricted physical class is trivial**

For any `φ : K →* G`, require only `[ProjectiveMultiplierClassGroup K Z2ProjectiveClass]` and prove:

```lean
projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
    ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) = 0
```

under `ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep`.

- [ ] **Step 4: Prove the restricted spin-half contradiction**

```lean
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
    (φ : K →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical :
      projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
          ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
        Z2ProjectiveClass.spinHalf) :
    False
```

### Task 3: Add No-Ambient Lift And Central-Extension Wrappers

**Files:**
- Modify: `LSM/MPS/RestrictedDetectedKleinRoute.lean`

- [ ] **Step 1: Add `HomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass`**

The structure mirrors `HomMPSTensorLinearLiftPhysicalCovariance` but removes the `Class` parameter and ambient class typeclass. Add conversion:

```lean
noncomputable def toHomMPSTensorRepCovarianceNoAmbientClass :
    HomMPSTensorRepCovarianceNoAmbientClass G VL VR
```

- [ ] **Step 2: Prove linear-lift central-sign contradiction**

Use the no-ambient restricted theorem plus:

```lean
projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
```

- [ ] **Step 3: Add `HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass`**

The structure mirrors `HomMPSTensorCentralExtensionPhysicalCovariance` but removes the `Class` parameter and ambient class typeclass. Add conversion to the no-ambient linear-lift wrapper.

- [ ] **Step 4: Prove central-extension central-sign contradiction**

Use the no-ambient linear-lift theorem and `KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness`.

### Task 4: Add No-Ambient Reduction Endpoints

**Files:**
- Modify: `LSM/MPS/RestrictedDetectedKleinRoute.lean`
- Modify: `LSM.lean`

- [ ] **Step 1: Add detected ambient central-extension endpoint**

```lean
structure KleinDetectedAmbientCentralExtensionRestrictedSignReductionData
```

with `kleinHom`, no-ambient central-extension Hom tensor data, explicit virtual translation, and a `KleinCentralExtensionSignWitness`.

- [ ] **Step 2: Add quaternion-subcover endpoint**

```lean
structure QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
```

with `kleinHom`, no-ambient central-extension Hom tensor data, explicit virtual translation, and a `QuaternionKleinSubcoverData`.

- [ ] **Step 3: Add root import**

Add:

```lean
import LSM.MPS.RestrictedDetectedKleinRoute
```

to `LSM.lean` near the other MPS route imports.

### Task 5: Documentation And Verification

**Files:**
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`

- [ ] **Step 1: Update status text**

Record that the strongest detected finite-Klein route now needs no ambient `ProjectiveMultiplierClassGroup G Z2ProjectiveClass`; classification is used only on the finite restricted `KleinFour`.

- [ ] **Step 2: Run targeted builds**

Run:

```bash
lake build LSM.MPS.RestrictedDetectedKleinRoute
lake build LSM.MPS.QuaternionSubcoverBridge
```

Expected: both commands exit 0.

- [ ] **Step 3: Run integration and hygiene checks**

Run:

```bash
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
rg --files | rg '^tmp_'
```

Expected: both builds exit 0, placeholder scan has no matches, temporary file scan has no matches.

### Self-Review

- Spec coverage: the plan adds raw Hom tensor data, restricted no-ambient contradiction, lift and central-extension wrappers, quaternion endpoint, root import, docs, and builds.
- Placeholder scan: the plan contains no `TBD`, `TODO`, `implement later`, or undefined “similar to” steps.
- Type consistency: no-ambient structures remove the ambient `Class` parameter but keep the existing `ProjectiveRep`, `LinearLiftProjectiveData`, `CentralExtensionLinearLiftData`, `ProjectiveRepLinearConjugacy`, and quaternion-subcover types.
