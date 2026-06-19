# Quaternion Pauli Lift Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Instantiate the concrete `QuaternionKleinLiftData` interface with Pauli phase operators on `Qubit`.

**Architecture:** Add a new focused module `LSM/MPS/QuaternionPauliLift.lean` importing `QuaternionKleinCover`. It defines a phase-scaled linear equivalence helper, the eight-element Q8 Pauli lift table, proves the multiplication and central-sign laws, packages `QuaternionKleinLiftData Qubit`, and exposes the resulting spin-half classifier/class theorem.

**Tech Stack:** Lean 4, Lake, Mathlib `QuaternionGroup`, existing Pauli operators and central-extension APIs.

---

### Task 1: Red Check For Pauli Lift API

**Files:**
- Create: `tmp_quaternion_pauli_lift_check.lean`

- [ ] **Step 1: Write the failing Lean check**

```lean
import LSM.MPS.QuaternionKleinCover

#check LSM.qubitPhaseLinearEquiv
#check LSM.quaternionPauliLift
#check LSM.quaternionPauliLift_mul
#check LSM.quaternionPauliLiftData
#check LSM.quaternionPauliSpinHalfClassifierData
#check LSM.quaternionPauli_ambient_class_eq_spinHalf
```

- [ ] **Step 2: Run the check to verify it fails**

Run: `lake env lean tmp_quaternion_pauli_lift_check.lean`

Expected: Lean reports unknown constants for the new Pauli-lift names.

### Task 2: Implement Concrete Pauli Lift

**Files:**
- Create: `LSM/MPS/QuaternionPauliLift.lean`
- Modify: `LSM.lean`

- [ ] **Step 1: Add phase-scaled linear equivalence helper**

Define:

```lean
noncomputable def qubitPhaseLinearEquiv
    (u : ℂˣ) (e : Qubit ≃ₗ[ℂ] Qubit) : Qubit ≃ₗ[ℂ] Qubit
```

with a simp theorem for application.

- [ ] **Step 2: Add the Q8 Pauli lift table**

Define:

```lean
noncomputable def quaternionPauliLift :
    QuaternionKleinCover → Qubit ≃ₗ[ℂ] Qubit
```

Use the table:

```text
a 0  -> id
a 1  -> i Z
a 2  -> -id
a 3  -> -i Z
xa 0 -> i X
xa 1 -> -XZ
xa 2 -> -i X
xa 3 -> XZ
```

- [ ] **Step 3: Prove lift laws**

Define:

```lean
theorem quaternionPauliLift_one :
    (quaternionPauliLift 1).toLinearMap = LinearMap.id
theorem quaternionPauliLift_mul :
    ∀ a b : QuaternionKleinCover,
      (quaternionPauliLift a).toLinearMap.comp
        (quaternionPauliLift b).toLinearMap =
          (quaternionPauliLift (a * b)).toLinearMap
theorem quaternionPauliLift_sign :
    (quaternionPauliLift quaternionKleinSign).toLinearMap =
      (-1 : ℂ) • LinearMap.id
```

Prove the multiplication law by splitting the two constructors and the finite
`ZMod 4` indices, then proving coordinate equality on `Fin 2`.

- [ ] **Step 4: Package classifier data**

Define:

```lean
noncomputable def quaternionPauliLiftData :
    QuaternionKleinLiftData Qubit
noncomputable def quaternionPauliCentralExtensionLinearLiftData :
    CentralExtensionLinearLiftData QuaternionKleinCover KleinFour Qubit
noncomputable def quaternionPauliSpinHalfClassifierData :
    CentralExtensionSpinHalfClassifierData
      (MonoidHom.id KleinFour) quaternionPauliCentralExtensionLinearLiftData
theorem quaternionPauli_ambient_class_eq_spinHalf :
    projectiveMultiplierClass ... =
      Z2ProjectiveClass.spinHalf
```

- [ ] **Step 5: Import from root**

Add `import LSM.MPS.QuaternionPauliLift` after `LSM.MPS.QuaternionKleinCover` in `LSM.lean`.

### Task 3: Green Check And Documentation

**Files:**
- Modify: `tmp_quaternion_pauli_lift_check.lean`
- Modify: `README.md`
- Modify: `docs/PROOF_STATUS_AND_ROADMAP.md`
- Modify: `docs/MPS_proof_route.md`
- Modify: `docs/CODE_WALKTHROUGH.md`

- [ ] **Step 1: Green check**

Update the temp check to import `LSM.MPS.QuaternionPauliLift`, then run:

```bash
lake env lean tmp_quaternion_pauli_lift_check.lean
lake build LSM.MPS.QuaternionPauliLift
```

Expected: both commands succeed.

- [ ] **Step 2: Document the concrete lift**

State that the finite Q8/Klein cover now has an explicit Pauli phase linear
representation on `Qubit`, packaged into the central-extension classifier.

### Task 4: Final Verification

**Files:**
- Delete: `tmp_quaternion_pauli_lift_check.lean`

- [ ] **Step 1: Remove temp file**

Use `apply_patch` to delete the temp check file.

- [ ] **Step 2: Run verification**

Run:

```bash
lake build LSM.MPS.QuaternionPauliLift
lake build LSM
lake build
rg "\b(axiom|admit|sorry)\b" LSM -g '*.lean'
find . -maxdepth 1 -name 'tmp_*' -print
```

Expected: all builds succeed, the placeholder scan prints no matches, and no root temp files remain.

### Self-Review

- Spec coverage: this plan advances the remaining non-excluded finite spin-cover branch by constructing the explicit Pauli linear lift over the concrete Q8 cover.
- Placeholder scan: this plan contains no unfinished placeholder markers.
- Type consistency: all conversion targets match the existing `QuaternionKleinLiftData` and central-extension APIs.
