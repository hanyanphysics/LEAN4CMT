import LSM.MPS.QuaternionPauliLift
import LSM.MPS.QuaternionSubcoverBridge

/-!
# Pauli quaternion lift transported to Hom spaces

This file specializes the finite quaternion/Klein full MPS endpoint to the
concrete Pauli spin-half lift.  If the Hom space `VR →ₗ[ℂ] VL` is linearly
identified with `Qubit`, the proved Pauli `Q₈` lift transports to a
`QuaternionKleinLiftData` value on that Hom space and feeds the finite full
contradiction route.

This is still separate from the analytic ground-state-to-MPS chain and from
constructing the physical-index tensor equation.
-/

namespace LSM

universe uH₁ uH₂ uVL uVR

variable {H₁ : Type uH₁} [AddCommGroup H₁] [Module ℂ H₁]
variable {H₂ : Type uH₂} [AddCommGroup H₂] [Module ℂ H₂]

/--
Transport a linear equivalence action across a linear equivalence of spaces.

If `e : H₁ ≃ₗ[ℂ] H₂` and `u` acts on `H₂`, the transported action on `H₁` is
`x ↦ e⁻¹ (u (e x))`.
-/
noncomputable def transportLinearEquiv
    (e : H₁ ≃ₗ[ℂ] H₂) (u : H₂ ≃ₗ[ℂ] H₂) :
    H₁ ≃ₗ[ℂ] H₁ where
  toFun x := e.symm (u (e x))
  invFun x := e.symm (u.symm (e x))
  map_add' x y := by
    simp
  map_smul' c x := by
    simp
  left_inv x := by
    simp
  right_inv x := by
    simp

@[simp]
theorem transportLinearEquiv_apply
    (e : H₁ ≃ₗ[ℂ] H₂) (u : H₂ ≃ₗ[ℂ] H₂) (x : H₁) :
    transportLinearEquiv e u x = e.symm (u (e x)) :=
  rfl

namespace QuaternionKleinLiftData

/--
Transport quaternion-cover lift data across a linear equivalence of vector
spaces.
-/
noncomputable def transport
    (D : QuaternionKleinLiftData H₂) (e : H₁ ≃ₗ[ℂ] H₂) :
    QuaternionKleinLiftData H₁ where
  lift q := transportLinearEquiv e (D.lift q)
  lift_one := by
    ext x
    have h :=
      congrArg (fun f : H₂ →ₗ[ℂ] H₂ => f (e x)) D.lift_one
    simpa [transportLinearEquiv] using congrArg e.symm h
  lift_mul a b := by
    ext x
    have h :=
      congrArg (fun f : H₂ →ₗ[ℂ] H₂ => f (e x)) (D.lift_mul a b)
    simpa [transportLinearEquiv, LinearMap.comp_apply] using
      congrArg e.symm h
  sign_linear := by
    ext x
    have h :=
      congrArg
        (fun f : H₂ →ₗ[ℂ] H₂ => f (e x)) D.sign_linear
    simpa [transportLinearEquiv] using congrArg e.symm h

end QuaternionKleinLiftData

variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]

/--
The concrete Pauli quaternion lift transported to a Hom space that has been
linearly identified with `Qubit`.
-/
noncomputable def quaternionPauliHomLiftData
    (homEquivQubit : (VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit) :
    QuaternionKleinLiftData (VR →ₗ[ℂ] VL) :=
  quaternionPauliLiftData.transport homEquivQubit

/--
The projective Klein-four representation on a Hom space induced by the
transported Pauli quaternion lift.
-/
noncomputable def quaternionPauliHomProjectiveRep
    (homEquivQubit : (VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit) :
    ProjectiveRep KleinFour (VR →ₗ[ℂ] VL) :=
  (quaternionPauliHomLiftData homEquivQubit).toCentralExtensionLinearLiftData.toProjectiveRep

/--
Concrete finite-Klein reduced MPS data whose physical Hom-space symmetry is the
Pauli spin-half `Q₈` lift transported from `Qubit`.

The remaining fields are exactly the Hom-space tensor covariance and
translation equality of the virtual classes.
-/
structure QuaternionPauliHomFullLSMReductionData
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  homEquivQubit : (VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit
  virtualLeftRep : ProjectiveRep KleinFour VL
  virtualRightRep : ProjectiveRep KleinFour VR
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
  translation_virtual_class :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        virtualRightRep.toMultiplier

namespace QuaternionPauliHomFullLSMReductionData

/--
Forget that the Hom-space lift came from the concrete Pauli model and use the
generic quaternion-lift full endpoint.
-/
noncomputable def toQuaternionKleinLiftFullLSMReductionData
    (D : QuaternionPauliHomFullLSMReductionData VL VR) :
    QuaternionKleinLiftFullLSMReductionData VL VR where
  physicalLift := quaternionPauliHomLiftData D.homEquivQubit
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  tensor := D.tensor
  nonzero := D.nonzero
  covariance_pointwise := by
    intro g v
    exact D.covariance_pointwise g v
  coherent_covariance_pointwise := by
    intro g h v
    exact D.coherent_covariance_pointwise g h v
  translation_virtual_class := D.translation_virtual_class

end QuaternionPauliHomFullLSMReductionData

/--
Any completed Pauli-Hom finite-Klein reduced MPS data is contradictory.
-/
theorem quaternion_pauli_hom_full_lsm_contradiction_of_reduction
    (D : QuaternionPauliHomFullLSMReductionData VL VR) :
    False :=
  quaternion_klein_lift_full_lsm_contradiction_of_reduction
    D.toQuaternionKleinLiftFullLSMReductionData

/--
No completed Pauli-Hom finite-Klein reduced MPS data can exist.
-/
theorem no_quaternion_pauli_hom_full_lsm_reduction_data
    : ¬ Nonempty (QuaternionPauliHomFullLSMReductionData VL VR) := by
  rintro ⟨D⟩
  exact quaternion_pauli_hom_full_lsm_contradiction_of_reduction D

end LSM
