import LSM.MPS.QuaternionKleinCover

/-!
# Concrete Pauli lift of the quaternion Klein cover

This file instantiates the finite quaternion-cover interface with explicit
Pauli phase operators on `Qubit = Fin 2 -> ℂ`.

The lift sends the generator `a` of `QuaternionGroup 2` to `i Z`, and the
element `xa 0` to `i X`.  The central sign `a 2` acts by `-id`, so the concrete
lift supplies the central-extension spin-half classifier package from
`QuaternionKleinCover`.
-/

namespace LSM

open QuaternionGroup

private abbrev ZMod4 : Type :=
  ZMod (2 * 2)

private abbrev Fin4 : Type :=
  Fin (2 * 2)

@[simp] private theorem zmod4_mk_zero (h : 0 < 2 * 2) :
    (⟨0, h⟩ : ZMod4) = 0 := by
  rfl

@[simp] private theorem zmod4_mk_one (h : 1 < 2 * 2) :
    (⟨1, h⟩ : ZMod4) = 1 := by
  rfl

@[simp] private theorem zmod4_mk_two (h : 2 < 2 * 2) :
    (⟨2, h⟩ : ZMod4) = 2 := by
  rfl

@[simp] private theorem zmod4_mk_three (h : 3 < 2 * 2) :
    (⟨3, h⟩ : ZMod4) = 3 := by
  rfl

@[simp] private theorem zmod4_add_0_0 : (0 : ZMod4) + 0 = 0 := by native_decide
@[simp] private theorem zmod4_add_0_1 : (0 : ZMod4) + 1 = 1 := by native_decide
@[simp] private theorem zmod4_add_0_2 : (0 : ZMod4) + 2 = 2 := by native_decide
@[simp] private theorem zmod4_add_0_3 : (0 : ZMod4) + 3 = 3 := by native_decide
@[simp] private theorem zmod4_add_1_0 : (1 : ZMod4) + 0 = 1 := by native_decide
@[simp] private theorem zmod4_add_1_1 : (1 : ZMod4) + 1 = 2 := by native_decide
@[simp] private theorem zmod4_add_1_2 : (1 : ZMod4) + 2 = 3 := by native_decide
@[simp] private theorem zmod4_add_1_3 : (1 : ZMod4) + 3 = 0 := by native_decide
@[simp] private theorem zmod4_add_2_0 : (2 : ZMod4) + 0 = 2 := by native_decide
@[simp] private theorem zmod4_add_2_1 : (2 : ZMod4) + 1 = 3 := by native_decide
@[simp] private theorem zmod4_add_2_2 : (2 : ZMod4) + 2 = 0 := by native_decide
@[simp] private theorem zmod4_add_2_3 : (2 : ZMod4) + 3 = 1 := by native_decide
@[simp] private theorem zmod4_add_3_0 : (3 : ZMod4) + 0 = 3 := by native_decide
@[simp] private theorem zmod4_add_3_1 : (3 : ZMod4) + 1 = 0 := by native_decide
@[simp] private theorem zmod4_add_3_2 : (3 : ZMod4) + 2 = 1 := by native_decide
@[simp] private theorem zmod4_add_3_3 : (3 : ZMod4) + 3 = 2 := by native_decide

@[simp] private theorem zmod4_sub_0_0 : (0 : ZMod4) - 0 = 0 := by native_decide
@[simp] private theorem zmod4_sub_0_1 : (0 : ZMod4) - 1 = 3 := by native_decide
@[simp] private theorem zmod4_sub_0_2 : (0 : ZMod4) - 2 = 2 := by native_decide
@[simp] private theorem zmod4_sub_0_3 : (0 : ZMod4) - 3 = 1 := by native_decide
@[simp] private theorem zmod4_sub_1_0 : (1 : ZMod4) - 0 = 1 := by native_decide
@[simp] private theorem zmod4_sub_1_1 : (1 : ZMod4) - 1 = 0 := by native_decide
@[simp] private theorem zmod4_sub_1_2 : (1 : ZMod4) - 2 = 3 := by native_decide
@[simp] private theorem zmod4_sub_1_3 : (1 : ZMod4) - 3 = 2 := by native_decide
@[simp] private theorem zmod4_sub_2_0 : (2 : ZMod4) - 0 = 2 := by native_decide
@[simp] private theorem zmod4_sub_2_1 : (2 : ZMod4) - 1 = 1 := by native_decide
@[simp] private theorem zmod4_sub_2_2 : (2 : ZMod4) - 2 = 0 := by native_decide
@[simp] private theorem zmod4_sub_2_3 : (2 : ZMod4) - 3 = 3 := by native_decide
@[simp] private theorem zmod4_sub_3_0 : (3 : ZMod4) - 0 = 3 := by native_decide
@[simp] private theorem zmod4_sub_3_1 : (3 : ZMod4) - 1 = 2 := by native_decide
@[simp] private theorem zmod4_sub_3_2 : (3 : ZMod4) - 2 = 1 := by native_decide
@[simp] private theorem zmod4_sub_3_3 : (3 : ZMod4) - 3 = 0 := by native_decide

@[simp] private theorem fin4_add_0_0 : (0 : Fin4) + 0 = 0 := by native_decide
@[simp] private theorem fin4_add_0_1 : (0 : Fin4) + 1 = 1 := by native_decide
@[simp] private theorem fin4_add_0_2 : (0 : Fin4) + 2 = 2 := by native_decide
@[simp] private theorem fin4_add_0_3 : (0 : Fin4) + 3 = 3 := by native_decide
@[simp] private theorem fin4_add_1_0 : (1 : Fin4) + 0 = 1 := by native_decide
@[simp] private theorem fin4_add_1_1 : (1 : Fin4) + 1 = 2 := by native_decide
@[simp] private theorem fin4_add_1_2 : (1 : Fin4) + 2 = 3 := by native_decide
@[simp] private theorem fin4_add_1_3 : (1 : Fin4) + 3 = 0 := by native_decide
@[simp] private theorem fin4_add_2_0 : (2 : Fin4) + 0 = 2 := by native_decide
@[simp] private theorem fin4_add_2_1 : (2 : Fin4) + 1 = 3 := by native_decide
@[simp] private theorem fin4_add_2_2 : (2 : Fin4) + 2 = 0 := by native_decide
@[simp] private theorem fin4_add_2_3 : (2 : Fin4) + 3 = 1 := by native_decide
@[simp] private theorem fin4_add_3_0 : (3 : Fin4) + 0 = 3 := by native_decide
@[simp] private theorem fin4_add_3_1 : (3 : Fin4) + 1 = 0 := by native_decide
@[simp] private theorem fin4_add_3_2 : (3 : Fin4) + 2 = 1 := by native_decide
@[simp] private theorem fin4_add_3_3 : (3 : Fin4) + 3 = 2 := by native_decide

@[simp] private theorem fin4_sub_0_0 : (0 : Fin4) - 0 = 0 := by native_decide
@[simp] private theorem fin4_sub_0_1 : (0 : Fin4) - 1 = 3 := by native_decide
@[simp] private theorem fin4_sub_0_2 : (0 : Fin4) - 2 = 2 := by native_decide
@[simp] private theorem fin4_sub_0_3 : (0 : Fin4) - 3 = 1 := by native_decide
@[simp] private theorem fin4_sub_1_0 : (1 : Fin4) - 0 = 1 := by native_decide
@[simp] private theorem fin4_sub_1_1 : (1 : Fin4) - 1 = 0 := by native_decide
@[simp] private theorem fin4_sub_1_2 : (1 : Fin4) - 2 = 3 := by native_decide
@[simp] private theorem fin4_sub_1_3 : (1 : Fin4) - 3 = 2 := by native_decide
@[simp] private theorem fin4_sub_2_0 : (2 : Fin4) - 0 = 2 := by native_decide
@[simp] private theorem fin4_sub_2_1 : (2 : Fin4) - 1 = 1 := by native_decide
@[simp] private theorem fin4_sub_2_2 : (2 : Fin4) - 2 = 0 := by native_decide
@[simp] private theorem fin4_sub_2_3 : (2 : Fin4) - 3 = 3 := by native_decide
@[simp] private theorem fin4_sub_3_0 : (3 : Fin4) - 0 = 3 := by native_decide
@[simp] private theorem fin4_sub_3_1 : (3 : Fin4) - 1 = 2 := by native_decide
@[simp] private theorem fin4_sub_3_2 : (3 : Fin4) - 2 = 1 := by native_decide
@[simp] private theorem fin4_sub_3_3 : (3 : Fin4) - 3 = 0 := by native_decide

/-- Multiply a qubit linear equivalence by a nonzero complex phase. -/
noncomputable def qubitPhaseLinearEquiv
    (u : ℂˣ) (e : Qubit ≃ₗ[ℂ] Qubit) : Qubit ≃ₗ[ℂ] Qubit where
  toFun v := (u : ℂ) • e v
  invFun v := e.symm (((u⁻¹ : ℂˣ) : ℂ) • v)
  map_add' v w := by
    ext i
    simp [map_add, mul_add]
  map_smul' c v := by
    ext i
    simp [mul_left_comm]
  left_inv v := by
    ext i
    simp [smul_smul]
  right_inv v := by
    ext i
    simp

@[simp]
theorem qubitPhaseLinearEquiv_apply
    (u : ℂˣ) (e : Qubit ≃ₗ[ℂ] Qubit) (v : Qubit) (i : Fin 2) :
    qubitPhaseLinearEquiv u e v i = (u : ℂ) * e v i :=
  rfl

@[simp]
theorem qubitPhaseLinearEquiv_toLinearMap_apply
    (u : ℂˣ) (e : Qubit ≃ₗ[ℂ] Qubit) (v : Qubit) (i : Fin 2) :
    (qubitPhaseLinearEquiv u e).toLinearMap v i = (u : ℂ) * e v i :=
  rfl

@[simp] private theorem complex_I_mul_I_mul (z : ℂ) :
    Complex.I * (Complex.I * z) = -z := by
  rw [← mul_assoc, Complex.I_mul_I]
  simp

@[simp] private theorem neg_complex_I_mul_I_mul (z : ℂ) :
    -(Complex.I * (Complex.I * z)) = z := by
  simp

/-- The `a i` half of the Pauli representation table for `QuaternionGroup 2`. -/
noncomputable def quaternionPauliLiftA (i : ZMod (2 * 2)) : Qubit ≃ₗ[ℂ] Qubit :=
  match i.val with
  | 0 => LinearEquiv.refl ℂ Qubit
  | 1 => qubitPhaseLinearEquiv complexIUnit pauliZ
  | 2 => qubitPhaseLinearEquiv (-1 : ℂˣ) (LinearEquiv.refl ℂ Qubit)
  | _ => qubitPhaseLinearEquiv (-complexIUnit) pauliZ

/-- The `xa i` half of the Pauli representation table for `QuaternionGroup 2`. -/
noncomputable def quaternionPauliLiftXA (i : ZMod (2 * 2)) : Qubit ≃ₗ[ℂ] Qubit :=
  match i.val with
  | 0 => qubitPhaseLinearEquiv complexIUnit pauliX
  | 1 => qubitPhaseLinearEquiv (-1 : ℂˣ) pauliXZ
  | 2 => qubitPhaseLinearEquiv (-complexIUnit) pauliX
  | _ => pauliXZ

@[simp]
theorem quaternionPauliLiftA_zero :
    quaternionPauliLiftA (0 : ZMod (2 * 2)) = LinearEquiv.refl ℂ Qubit := by
  rfl

@[simp]
theorem quaternionPauliLiftA_one :
    quaternionPauliLiftA (1 : ZMod (2 * 2)) =
      qubitPhaseLinearEquiv complexIUnit pauliZ := by
  rfl

@[simp]
theorem quaternionPauliLiftA_two :
    quaternionPauliLiftA (2 : ZMod (2 * 2)) =
      qubitPhaseLinearEquiv (-1 : ℂˣ) (LinearEquiv.refl ℂ Qubit) := by
  rfl

@[simp]
theorem quaternionPauliLiftA_three :
    quaternionPauliLiftA (3 : ZMod (2 * 2)) =
      qubitPhaseLinearEquiv (-complexIUnit) pauliZ := by
  rfl

@[simp]
theorem quaternionPauliLiftXA_zero :
    quaternionPauliLiftXA (0 : ZMod (2 * 2)) =
      qubitPhaseLinearEquiv complexIUnit pauliX := by
  rfl

@[simp]
theorem quaternionPauliLiftXA_one :
    quaternionPauliLiftXA (1 : ZMod (2 * 2)) =
      qubitPhaseLinearEquiv (-1 : ℂˣ) pauliXZ := by
  rfl

@[simp]
theorem quaternionPauliLiftXA_two :
    quaternionPauliLiftXA (2 : ZMod (2 * 2)) =
      qubitPhaseLinearEquiv (-complexIUnit) pauliX := by
  rfl

@[simp]
theorem quaternionPauliLiftXA_three :
    quaternionPauliLiftXA (3 : ZMod (2 * 2)) = pauliXZ := by
  rfl

@[simp] private theorem quaternionPauliLiftA_fin_zero :
    quaternionPauliLiftA (0 : Fin4) = LinearEquiv.refl ℂ Qubit := by
  rfl

@[simp] private theorem quaternionPauliLiftA_fin_one :
    quaternionPauliLiftA (1 : Fin4) =
      qubitPhaseLinearEquiv complexIUnit pauliZ := by
  rfl

@[simp] private theorem quaternionPauliLiftA_fin_two :
    quaternionPauliLiftA (2 : Fin4) =
      qubitPhaseLinearEquiv (-1 : ℂˣ) (LinearEquiv.refl ℂ Qubit) := by
  rfl

@[simp] private theorem quaternionPauliLiftA_fin_three :
    quaternionPauliLiftA (3 : Fin4) =
      qubitPhaseLinearEquiv (-complexIUnit) pauliZ := by
  rfl

@[simp] private theorem quaternionPauliLiftXA_fin_zero :
    quaternionPauliLiftXA (0 : Fin4) =
      qubitPhaseLinearEquiv complexIUnit pauliX := by
  rfl

@[simp] private theorem quaternionPauliLiftXA_fin_one :
    quaternionPauliLiftXA (1 : Fin4) =
      qubitPhaseLinearEquiv (-1 : ℂˣ) pauliXZ := by
  rfl

@[simp] private theorem quaternionPauliLiftXA_fin_two :
    quaternionPauliLiftXA (2 : Fin4) =
      qubitPhaseLinearEquiv (-complexIUnit) pauliX := by
  rfl

@[simp] private theorem quaternionPauliLiftXA_fin_three :
    quaternionPauliLiftXA (3 : Fin4) = pauliXZ := by
  rfl

@[simp]
theorem quaternionPauliLiftA_zero_apply (v : Qubit) (i : Fin 2) :
    quaternionPauliLiftA (0 : ZMod (2 * 2)) v i = v i := by
  rw [quaternionPauliLiftA_zero]
  rfl

@[simp]
theorem quaternionPauliLiftA_one_apply (v : Qubit) (i : Fin 2) :
    quaternionPauliLiftA (1 : ZMod (2 * 2)) v i =
      (complexIUnit : ℂ) * pauliZ v i := by
  rw [quaternionPauliLiftA_one]
  rfl

@[simp]
theorem quaternionPauliLiftA_two_apply (v : Qubit) (i : Fin 2) :
    quaternionPauliLiftA (2 : ZMod (2 * 2)) v i = -v i := by
  rw [quaternionPauliLiftA_two]
  simp [qubitPhaseLinearEquiv]

@[simp]
theorem quaternionPauliLiftA_three_apply (v : Qubit) (i : Fin 2) :
    quaternionPauliLiftA (3 : ZMod (2 * 2)) v i =
      ((-complexIUnit : ℂˣ) : ℂ) * pauliZ v i := by
  rw [quaternionPauliLiftA_three]
  rfl

@[simp]
theorem quaternionPauliLiftXA_zero_apply (v : Qubit) (i : Fin 2) :
    quaternionPauliLiftXA (0 : ZMod (2 * 2)) v i =
      (complexIUnit : ℂ) * pauliX v i := by
  rw [quaternionPauliLiftXA_zero]
  rfl

@[simp]
theorem quaternionPauliLiftXA_one_apply (v : Qubit) (i : Fin 2) :
    quaternionPauliLiftXA (1 : ZMod (2 * 2)) v i = -pauliXZ v i := by
  rw [quaternionPauliLiftXA_one]
  simp [qubitPhaseLinearEquiv]

@[simp]
theorem quaternionPauliLiftXA_two_apply (v : Qubit) (i : Fin 2) :
    quaternionPauliLiftXA (2 : ZMod (2 * 2)) v i =
      ((-complexIUnit : ℂˣ) : ℂ) * pauliX v i := by
  rw [quaternionPauliLiftXA_two]
  rfl

@[simp]
theorem quaternionPauliLiftXA_three_apply (v : Qubit) (i : Fin 2) :
    quaternionPauliLiftXA (3 : ZMod (2 * 2)) v i = pauliXZ v i := by
  rw [quaternionPauliLiftXA_three]

/-- The concrete Pauli phase representation of the finite quaternion cover. -/
noncomputable def quaternionPauliLift :
    QuaternionKleinCover → Qubit ≃ₗ[ℂ] Qubit
  | QuaternionGroup.a i => quaternionPauliLiftA i
  | QuaternionGroup.xa i => quaternionPauliLiftXA i

theorem quaternionPauliLift_one :
    (quaternionPauliLift 1).toLinearMap = LinearMap.id := by
  rw [QuaternionGroup.one_def]
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i
  all_goals simp [quaternionPauliLift]

macro "quaternion_pauli_table" : tactic =>
  `(tactic|
    (apply LinearMap.ext
     intro v
     funext k
     fin_cases k <;>
       ring_nf <;>
       simp [quaternionPauliLift, qubitPhaseLinearEquiv, pauliXZ, complexIUnit] <;>
       first
       | change _ = (quaternionPauliLiftA (0 : ZMod (2 * 2))) v 0
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftA (0 : ZMod (2 * 2))) v 1
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftA (1 : ZMod (2 * 2))) v 0
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftA (1 : ZMod (2 * 2))) v 1
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftA (2 : ZMod (2 * 2))) v 0
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftA (2 : ZMod (2 * 2))) v 1
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftA (3 : ZMod (2 * 2))) v 0
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftA (3 : ZMod (2 * 2))) v 1
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftXA (0 : ZMod (2 * 2))) v 0
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftXA (0 : ZMod (2 * 2))) v 1
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftXA (1 : ZMod (2 * 2))) v 0
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftXA (1 : ZMod (2 * 2))) v 1
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftXA (2 : ZMod (2 * 2))) v 0
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftXA (2 : ZMod (2 * 2))) v 1
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftXA (3 : ZMod (2 * 2))) v 0
         simp [pauliXZ, complexIUnit]
       | change _ = (quaternionPauliLiftXA (3 : ZMod (2 * 2))) v 1
         simp [pauliXZ, complexIUnit]))

private theorem quaternionPauliLift_mul_a_a :
    (i j : ZMod (2 * 2)) →
    (quaternionPauliLift (QuaternionGroup.a i)).toLinearMap.comp
        (quaternionPauliLift (QuaternionGroup.a j)).toLinearMap =
      (quaternionPauliLift (QuaternionGroup.a i * QuaternionGroup.a j)).toLinearMap
  | ⟨0, _⟩, ⟨0, _⟩ => by quaternion_pauli_table
  | ⟨0, _⟩, ⟨1, _⟩ => by quaternion_pauli_table
  | ⟨0, _⟩, ⟨2, _⟩ => by quaternion_pauli_table
  | ⟨0, _⟩, ⟨3, _⟩ => by quaternion_pauli_table
  | ⟨1, _⟩, ⟨0, _⟩ => by quaternion_pauli_table
  | ⟨1, _⟩, ⟨1, _⟩ => by quaternion_pauli_table
  | ⟨1, _⟩, ⟨2, _⟩ => by quaternion_pauli_table
  | ⟨1, _⟩, ⟨3, _⟩ => by quaternion_pauli_table
  | ⟨2, _⟩, ⟨0, _⟩ => by quaternion_pauli_table
  | ⟨2, _⟩, ⟨1, _⟩ => by quaternion_pauli_table
  | ⟨2, _⟩, ⟨2, _⟩ => by quaternion_pauli_table
  | ⟨2, _⟩, ⟨3, _⟩ => by quaternion_pauli_table
  | ⟨3, _⟩, ⟨0, _⟩ => by quaternion_pauli_table
  | ⟨3, _⟩, ⟨1, _⟩ => by quaternion_pauli_table
  | ⟨3, _⟩, ⟨2, _⟩ => by quaternion_pauli_table
  | ⟨3, _⟩, ⟨3, _⟩ => by quaternion_pauli_table

private theorem quaternionPauliLift_mul_a_xa
    (i j : ZMod (2 * 2)) :
    (quaternionPauliLift (QuaternionGroup.a i)).toLinearMap.comp
        (quaternionPauliLift (QuaternionGroup.xa j)).toLinearMap =
      (quaternionPauliLift (QuaternionGroup.a i * QuaternionGroup.xa j)).toLinearMap := by
  fin_cases i <;> fin_cases j
  all_goals
    quaternion_pauli_table

private theorem quaternionPauliLift_mul_xa_a
    (i j : ZMod (2 * 2)) :
    (quaternionPauliLift (QuaternionGroup.xa i)).toLinearMap.comp
        (quaternionPauliLift (QuaternionGroup.a j)).toLinearMap =
      (quaternionPauliLift (QuaternionGroup.xa i * QuaternionGroup.a j)).toLinearMap := by
  fin_cases i <;> fin_cases j
  all_goals
    quaternion_pauli_table

private theorem quaternionPauliLift_mul_xa_xa
    (i j : ZMod (2 * 2)) :
    (quaternionPauliLift (QuaternionGroup.xa i)).toLinearMap.comp
        (quaternionPauliLift (QuaternionGroup.xa j)).toLinearMap =
      (quaternionPauliLift (QuaternionGroup.xa i * QuaternionGroup.xa j)).toLinearMap := by
  fin_cases i <;> fin_cases j
  all_goals
    quaternion_pauli_table

/-- The Pauli phase table is a linear representation of `QuaternionGroup 2`. -/
theorem quaternionPauliLift_mul
    (p q : QuaternionKleinCover) :
    (quaternionPauliLift p).toLinearMap.comp
        (quaternionPauliLift q).toLinearMap =
      (quaternionPauliLift (p * q)).toLinearMap := by
  rcases p with i | i <;> rcases q with j | j
  · exact quaternionPauliLift_mul_a_a i j
  · exact quaternionPauliLift_mul_a_xa i j
  · exact quaternionPauliLift_mul_xa_a i j
  · exact quaternionPauliLift_mul_xa_xa i j

theorem quaternionPauliLift_sign :
    (quaternionPauliLift quaternionKleinSign).toLinearMap =
      (-1 : ℂ) • LinearMap.id := by
  change (quaternionPauliLift (QuaternionGroup.a (2 : ZMod (2 * 2)))).toLinearMap =
    (-1 : ℂ) • LinearMap.id
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i
  all_goals
    simp [quaternionPauliLift, qubitPhaseLinearEquiv]

/-- The concrete Pauli phase representation as quaternion-cover lift data. -/
noncomputable def quaternionPauliLiftData :
    QuaternionKleinLiftData Qubit where
  lift := quaternionPauliLift
  lift_one := quaternionPauliLift_one
  lift_mul := quaternionPauliLift_mul
  sign_linear := quaternionPauliLift_sign

/-- The central-extension data induced by the concrete Pauli quaternion lift. -/
noncomputable def quaternionPauliCentralExtensionLinearLiftData :
    CentralExtensionLinearLiftData QuaternionKleinCover KleinFour Qubit :=
  quaternionPauliLiftData.toCentralExtensionLinearLiftData

/-- The spin-half classifier package induced by the concrete Pauli quaternion lift. -/
noncomputable def quaternionPauliSpinHalfClassifierData :
    CentralExtensionSpinHalfClassifierData
      (MonoidHom.id KleinFour) quaternionPauliCentralExtensionLinearLiftData :=
  quaternionPauliLiftData.toCentralExtensionSpinHalfClassifierData

/--
The concrete Pauli quaternion lift induces the nontrivial spin-half multiplier
class over the detected Klein subgroup.
-/
theorem quaternionPauli_ambient_class_eq_spinHalf :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        quaternionPauliCentralExtensionLinearLiftData.toProjectiveRep.toMultiplier =
      Z2ProjectiveClass.spinHalf := by
  exact quaternionPauliLiftData.ambient_class_eq_spinHalf

end LSM
