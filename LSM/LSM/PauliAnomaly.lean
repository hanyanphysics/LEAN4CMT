import LSM.LSM.FiniteSizeAnomaly
import Mathlib.Data.Fin.Basic

/-!
# Concrete Pauli spin-half anomaly

This file instantiates the finite-size anomaly branch with the Pauli `X` and
`Z` operators on a two-dimensional complex vector space.  The local relation

```text
Z X = - X Z
```

is the finite-dimensional spin-half commutator witness used by the already
formalized finite-size LSM obstruction.
-/

namespace LSM

/-- A two-dimensional complex vector space represented by coordinates. -/
abbrev Qubit : Type :=
  Fin 2 → ℂ

/-- Pauli `X`, swapping the two coordinates. -/
noncomputable def pauliX : Qubit ≃ₗ[ℂ] Qubit where
  toFun v i := if i = 0 then v 1 else v 0
  invFun v i := if i = 0 then v 1 else v 0
  map_add' v w := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

/-- Pauli `Z`, multiplying the second coordinate by `-1`. -/
noncomputable def pauliZ : Qubit ≃ₗ[ℂ] Qubit where
  toFun v i := if i = 0 then v i else -v i
  invFun v i := if i = 0 then v i else -v i
  map_add' v w := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [mul_neg]
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

@[simp]
theorem pauliX_apply_zero (v : Qubit) :
    pauliX v 0 = v 1 := by
  simp [pauliX]

@[simp]
theorem pauliX_apply_one (v : Qubit) :
    pauliX v 1 = v 0 := by
  simp [pauliX]

@[simp]
theorem pauliZ_apply_zero (v : Qubit) :
    pauliZ v 0 = v 0 := by
  simp [pauliZ]

@[simp]
theorem pauliZ_apply_one (v : Qubit) :
    pauliZ v 1 = -v 1 := by
  simp [pauliZ]

/-- The Pauli `Z` and `X` operators anticommute. -/
theorem pauliZX_anticommute :
    pauliZ.toLinearMap.comp pauliX.toLinearMap =
      ((-1 : ℂˣ) : ℂ) • pauliX.toLinearMap.comp pauliZ.toLinearMap := by
  ext v i
  fin_cases i <;> simp [LinearMap.comp_apply]

/-- The concrete local finite-size anomaly carried by Pauli `Z` and `X`. -/
noncomputable def pauliFiniteSizeAnomaly : FiniteSizeAnomaly Qubit where
  left := pauliZ
  right := pauliX
  phase := -1
  commutation := pauliZX_anticommute

@[simp]
theorem pauliFiniteSizeAnomaly_phase :
    pauliFiniteSizeAnomaly.phase = (-1 : ℂˣ) :=
  rfl

/-- The complex unit `-1` has order two. -/
theorem orderOf_neg_one_complex_units :
    orderOf ((-1 : ℂˣ)) = 2 := by
  rw [← orderOf_units]
  rw [Units.coe_neg_one]
  rw [orderOf_neg_one]
  norm_num

/-- Odd chain length is incompatible with the Pauli phase period. -/
theorem not_orderOf_neg_one_dvd_of_odd {L : ℕ} (hodd : Odd L) :
    ¬ orderOf ((-1 : ℂˣ)) ∣ L := by
  rw [orderOf_neg_one_complex_units]
  exact fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)

/--
The tensor-power Pauli anomaly obstructs unique invariant state lines whenever
the chain length is incompatible with the order of `-1`.
-/
theorem pauli_tensorPower_no_unique_invariant_line_of_order_not_dvd
    {L : ℕ} (hL : ¬ orderOf ((-1 : ℂˣ)) ∣ L) :
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).left.toLinearMap
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).right.toLinearMap
          S :=
  tensorPowerAnomaly_no_unique_invariant_line_of_order_not_dvd
    pauliFiniteSizeAnomaly hL

/--
Odd-length Pauli finite chains cannot have a unique invariant state line for
the tensor-power Pauli anomaly.
-/
theorem pauli_tensorPower_no_unique_invariant_line_of_odd
    {L : ℕ} (hodd : Odd L) :
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).left.toLinearMap
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).right.toLinearMap
          S :=
  pauli_tensorPower_no_unique_invariant_line_of_order_not_dvd
    (not_orderOf_neg_one_dvd_of_odd hodd)

end LSM
