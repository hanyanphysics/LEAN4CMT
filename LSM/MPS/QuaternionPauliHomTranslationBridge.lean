import LSM.MPS.QuaternionPauliHomBridge
import LSM.MPS.FullNoAmbientLSMInterface
import LSM.MPS.VirtualTranslationClass

/-!
# Pauli-Hom endpoint with explicit virtual translation

This file removes the raw virtual multiplier-class equality field from the
concrete Pauli-Hom endpoint.  Instead, it assumes an explicit linear conjugacy
between the left and right virtual projective representations and derives the
class equality from `ProjectiveRepLinearConjugacy.multiplierClass_eq`.
-/

namespace LSM

universe uVL uVR

variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]

namespace QuaternionPauliHomFullLSMReductionData

/--
View the classful Pauli-Hom endpoint as the unified no-ambient endpoint, when
virtual class equality has also been upgraded to an explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    (D : QuaternionPauliHomFullLSMReductionData VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData KleinFour VL VR :=
  D.toQuaternionKleinLiftFullLSMReductionData
    |>.toDetectedKleinFullNoAmbientLSMReductionData virtualTranslation

end QuaternionPauliHomFullLSMReductionData

/--
Concrete Pauli-Hom reduced MPS data with explicit virtual translation
conjugacy.

Compared with `QuaternionPauliHomFullLSMReductionData`, this replaces the raw
left/right virtual class equality by a linear equivalence intertwining the two
virtual projective representations.
-/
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

namespace QuaternionPauliHomTranslatedFullLSMReductionData

/--
Convert explicit virtual translation conjugacy into the raw virtual class
equality expected by the existing Pauli-Hom full endpoint.
-/
noncomputable def toQuaternionPauliHomFullLSMReductionData
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    QuaternionPauliHomFullLSMReductionData VL VR where
  homEquivQubit := D.homEquivQubit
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
  translation_virtual_class :=
    D.virtualTranslation.multiplierClass_eq

/--
Package the concrete Pauli-Hom translated data as no-ambient central-extension
Hom tensor covariance over the finite detected Klein group.
-/
noncomputable def toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      QuaternionKleinCover KleinFour VL VR where
  physicalLift := (quaternionPauliHomLiftData D.homEquivQubit).toCentralExtensionLinearLiftData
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

/--
View the concrete Pauli-Hom translated endpoint as the no-ambient restricted
quaternion-subcover endpoint.
-/
noncomputable def toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
      QuaternionKleinCover KleinFour VL VR where
  kleinHom := MonoidHom.id KleinFour
  homTensor := D.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
  virtualTranslation := D.virtualTranslation
  quaternion_subcover :=
    QuaternionKleinSubcoverData.standard
      (quaternionPauliHomLiftData D.homEquivQubit)

/--
View the concrete Pauli-Hom translated endpoint as the unified top-level
no-ambient detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData KleinFour VL VR :=
  D.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    |>.toDetectedKleinFullNoAmbientLSMReductionData

end QuaternionPauliHomTranslatedFullLSMReductionData

/--
Any completed Pauli-Hom translated reduced MPS data is contradictory.
-/
theorem quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    False :=
  quaternion_pauli_hom_full_lsm_contradiction_of_reduction
    D.toQuaternionPauliHomFullLSMReductionData

/--
Any completed Pauli-Hom translated reduced MPS data is contradictory via the
no-ambient restricted finite-Klein route.
-/
theorem quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction_no_ambient_class
    (D : QuaternionPauliHomTranslatedFullLSMReductionData VL VR) :
    False :=
  quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction
    D.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData

/--
No completed Pauli-Hom translated reduced MPS data can exist.
-/
theorem no_quaternion_pauli_hom_translated_full_lsm_reduction_data
    : ¬ Nonempty (QuaternionPauliHomTranslatedFullLSMReductionData VL VR) := by
  rintro ⟨D⟩
  exact quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction D

/--
No completed Pauli-Hom translated reduced MPS data can exist; this version uses
the no-ambient restricted finite-Klein route.
-/
theorem no_quaternion_pauli_hom_translated_full_lsm_reduction_data_no_ambient_class
    : ¬ Nonempty (QuaternionPauliHomTranslatedFullLSMReductionData VL VR) := by
  rintro ⟨D⟩
  exact
    quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction_no_ambient_class
      D

end LSM
