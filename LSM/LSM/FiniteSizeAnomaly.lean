import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite-size anomaly obstruction

This file starts the finite-size anomaly route.  It isolates the algebraic
core used in LSM-style arguments: if two symmetry operators commute only up to
a nontrivial scalar phase, then they cannot have a nonzero common eigenvector.

The intended later use is to prove that concrete finite-chain operators obey a
commutation relation with phase `ω ^ L`; the obstruction then follows from
`ω ^ L ≠ 1`, or equivalently from `orderOf ω ∤ L`.
-/

namespace LSM

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/--
A nonzero vector which is a simultaneous eigenvector for two invertible linear
operators.

This is the right algebraic condition for a one-dimensional invariant subspace:
the operators may act by phases, not necessarily by the scalar `1`.
-/
def CommonEigenvectorFor (left right : H ≃ₗ[ℂ] H) (v : H) : Prop :=
  v ≠ 0 ∧
    ∃ χLeft χRight : ℂˣ,
      left v = (χLeft : ℂ) • v ∧ right v = (χRight : ℂ) • v

/--
A finite-size anomaly pair: two invertible operators whose commutator is a
scalar phase.
-/
structure FiniteSizeAnomaly (H : Type*) [AddCommGroup H] [Module ℂ H] where
  left : H ≃ₗ[ℂ] H
  right : H ≃ₗ[ℂ] H
  phase : ℂˣ
  commutation :
    left.toLinearMap.comp right.toLinearMap =
      (phase : ℂ) • right.toLinearMap.comp left.toLinearMap

namespace CommonEigenvectorFor

/--
If two invertible operators commute up to a scalar phase and have a nonzero
common eigenvector, then the scalar phase must be trivial.
-/
theorem phase_eq_one_of_commutation
    (left right : H ≃ₗ[ℂ] H) (phase : ℂˣ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (phase : ℂ) • right.toLinearMap.comp left.toLinearMap)
    {v : H} (hv : CommonEigenvectorFor left right v) :
    phase = 1 := by
  rcases hv with ⟨hv_ne, χLeft, χRight, hleft, hright⟩
  have happly := congrArg (fun f : H →ₗ[ℂ] H => f v) hcomm
  have hscalar :
      ((χLeft : ℂ) * (χRight : ℂ)) • v =
        ((phase : ℂ) * ((χLeft : ℂ) * (χRight : ℂ))) • v := by
    simpa [LinearMap.comp_apply, hleft, hright, smul_smul, mul_assoc, mul_comm,
      mul_left_comm] using happly
  have hzero :
      (((χLeft : ℂ) * (χRight : ℂ)) -
        (phase : ℂ) * ((χLeft : ℂ) * (χRight : ℂ))) • v = 0 := by
    rw [sub_smul, hscalar, sub_self]
  have hcoeff :
      ((χLeft : ℂ) * (χRight : ℂ)) -
        (phase : ℂ) * ((χLeft : ℂ) * (χRight : ℂ)) = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hv_ne
  have hχ : (χLeft : ℂ) * (χRight : ℂ) ≠ 0 :=
    mul_ne_zero χLeft.ne_zero χRight.ne_zero
  have hphase_val : (phase : ℂ) = 1 := by
    have hmul :
        (phase : ℂ) * ((χLeft : ℂ) * (χRight : ℂ)) =
          1 * ((χLeft : ℂ) * (χRight : ℂ)) := by
      simpa [one_mul] using (sub_eq_zero.mp hcoeff).symm
    exact mul_right_cancel₀ hχ hmul
  exact Units.ext hphase_val

/--
Contrapositive form: a nontrivial commutator phase forbids a nonzero common
eigenvector.
-/
theorem no_common_eigenvector_of_phase_ne_one
    (left right : H ≃ₗ[ℂ] H) (phase : ℂˣ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (phase : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hphase : phase ≠ 1) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v := by
  rintro ⟨v, hv⟩
  exact hphase (phase_eq_one_of_commutation left right phase hcomm hv)

/--
Finite-size anomaly form: if the commutator phase is `ω ^ L` and this power is
nontrivial, then no nonzero common eigenvector exists.
-/
theorem no_common_eigenvector_of_power_phase_ne_one
    (left right : H ≃ₗ[ℂ] H) (ω : ℂˣ) (L : ℕ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        ((ω ^ L : ℂˣ) : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hωL : ω ^ L ≠ 1) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v :=
  no_common_eigenvector_of_phase_ne_one left right (ω ^ L) hcomm hωL

/--
The usual noncommensurability condition: if the finite order of `ω` does not
divide the chain length `L`, then `ω ^ L` is nontrivial.
-/
theorem phase_power_ne_one_of_order_not_dvd
    (ω : ℂˣ) {L : ℕ} (hL : ¬ orderOf ω ∣ L) :
    ω ^ L ≠ 1 := by
  intro hωL
  exact hL (orderOf_dvd_iff_pow_eq_one.mpr hωL)

/--
Finite-order version of the finite-size anomaly obstruction.
-/
theorem no_common_eigenvector_of_order_not_dvd
    (left right : H ≃ₗ[ℂ] H) (ω : ℂˣ) {L : ℕ}
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        ((ω ^ L : ℂˣ) : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hL : ¬ orderOf ω ∣ L) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v :=
  no_common_eigenvector_of_power_phase_ne_one left right ω L hcomm
    (phase_power_ne_one_of_order_not_dvd ω hL)

end CommonEigenvectorFor

namespace FiniteSizeAnomaly

/-- Common eigenvector predicate for a packaged finite-size anomaly pair. -/
def CommonEigenvector (A : FiniteSizeAnomaly H) (v : H) : Prop :=
  CommonEigenvectorFor A.left A.right v

/--
A packaged anomaly pair with a common eigenvector must have trivial phase.
-/
theorem phase_eq_one_of_common_eigenvector
    (A : FiniteSizeAnomaly H) {v : H} (hv : A.CommonEigenvector v) :
    A.phase = 1 :=
  CommonEigenvectorFor.phase_eq_one_of_commutation A.left A.right A.phase A.commutation hv

/--
Packaged obstruction: a nontrivial anomaly phase forbids a nonzero common
eigenvector.
-/
theorem no_common_eigenvector_of_phase_ne_one
    (A : FiniteSizeAnomaly H) (hphase : A.phase ≠ 1) :
    ¬ ∃ v : H, A.CommonEigenvector v := by
  rintro ⟨v, hv⟩
  exact hphase (A.phase_eq_one_of_common_eigenvector hv)

end FiniteSizeAnomaly

end LSM
