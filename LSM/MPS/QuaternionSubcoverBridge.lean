import LSM.MPS.QuaternionKleinCover

/-!
# Quaternion subcover bridge for central-extension MPS reductions

This file packages the finite `Q₈ -> V₄` part of a central-extension
spin-half input inside a general ambient cover.  If the ambient central
extension contains the concrete quaternion/Klein subcover, and the lift sends
the quaternion central sign to `-id`, then the existing central-extension MPS
route gets the required spin-half classifier package.

This is still separate from the analytic ground-state-to-MPS chain and from a
full continuous `SU(2) -> SO(3)` covering theorem.
-/

namespace LSM

universe uCover uG uH uVL uVR

/--
Data saying that an ambient central extension contains the standard finite
quaternion cover of the detected Klein subgroup.

The field `section_coverHom` identifies the ambient section on the detected
Klein subgroup with the image of the fixed quaternion section.  The field
`sign_linear` records the spin-half sign action for the ambient lifted
representation.
-/
structure QuaternionKleinSubcoverData
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H]
    (kleinHom : KleinFour →* G)
    (D : CentralExtensionLinearLiftData Cover G H) where
  coverHom : QuaternionKleinCover →* Cover
  projection_coverHom :
    ∀ q : QuaternionKleinCover,
      D.projection (coverHom q) = kleinHom (quaternionKleinProjection q)
  section_coverHom :
    ∀ g : KleinFour,
      D.sec (kleinHom g) = coverHom (quaternionKleinSection g)
  sign_linear :
    (D.lift (coverHom quaternionKleinSign)).toLinearMap =
      (-1 : ℂ) • LinearMap.id

namespace QuaternionKleinSubcoverData

variable {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
variable {H : Type uH} [AddCommGroup H] [Module ℂ H]
variable {kleinHom : KleinFour →* G}
variable {D : CentralExtensionLinearLiftData Cover G H}

/--
The standard finite quaternion cover supplies the identity detected-Klein
subcover package for its associated central-extension lift data.
-/
noncomputable def standard
    (D : QuaternionKleinLiftData H) :
    QuaternionKleinSubcoverData (MonoidHom.id KleinFour)
      D.toCentralExtensionLinearLiftData where
  coverHom := MonoidHom.id QuaternionKleinCover
  projection_coverHom := by
    intro q
    rfl
  section_coverHom := by
    intro g
    rfl
  sign_linear := by
    change (D.lift quaternionKleinSign).toLinearMap =
      (-1 : ℂ) • LinearMap.id
    exact D.sign_linear

/--
The detected quaternion subcover gives the central-sign witness expected by the
central-extension MPS route.
-/
noncomputable def toKleinCentralExtensionSignWitness
    (S : QuaternionKleinSubcoverData kleinHom D) :
    KleinCentralExtensionSignWitness kleinHom D where
  sign := S.coverHom quaternionKleinSign
  sign_commutator := by
    rw [S.section_coverHom KleinFour.z, S.section_coverHom KleinFour.x]
    have h := congrArg S.coverHom quaternionKlein_sign_commutator
    simpa using h
  sign_linear := S.sign_linear

/--
The detected quaternion subcover supplies the packaged spin-half classifier
once the multiplier class is known to be compatible with restriction to the
detected Klein subgroup.
-/
noncomputable def toCentralExtensionSpinHalfClassifierData
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (S : QuaternionKleinSubcoverData kleinHom D)
    (class_pullback_compatible :
      ProjectiveMultiplierClassPullbackCompatible
        (Class := Z2ProjectiveClass) kleinHom) :
    CentralExtensionSpinHalfClassifierData kleinHom D where
  class_pullback_compatible := class_pullback_compatible
  central_sign := S.toKleinCentralExtensionSignWitness

end QuaternionKleinSubcoverData

variable {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]

/--
Top-level reduced MPS data where the spin-half input is supplied by a concrete
quaternion/Klein subcover inside the central-extension physical lift.

Compared with `CentralExtensionFullLSMReductionData`, this replaces the
abstract classifier field by finite subcover data plus pullback compatibility.
-/
structure QuaternionSubcoverFullLSMReductionData
    (Cover : Type uCover) [Group Cover]
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  class_pullback_compatible :
    ProjectiveMultiplierClassPullbackCompatible
      (Class := Z2ProjectiveClass) kleinHom
  homTensor :
    HomMPSTensorCentralExtensionPhysicalCovariance Cover G VL VR
      Z2ProjectiveClass
  translation_virtual_class :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.toMultiplier
  quaternion_subcover :
    QuaternionKleinSubcoverData kleinHom homTensor.physicalLift

namespace QuaternionSubcoverFullLSMReductionData

/--
Convert the quaternion-subcover version of the reduced data into the existing
full central-extension endpoint.
-/
noncomputable def toCentralExtensionFullLSMReductionData
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : QuaternionSubcoverFullLSMReductionData Cover G VL VR) :
    CentralExtensionFullLSMReductionData Cover G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor
  translation_virtual_class := D.translation_virtual_class
  spinHalfClassifier :=
    D.quaternion_subcover.toCentralExtensionSpinHalfClassifierData
      D.class_pullback_compatible

end QuaternionSubcoverFullLSMReductionData

/--
Any completed quaternion-subcover full reduced MPS data is contradictory.
-/
theorem quaternion_subcover_full_lsm_contradiction_of_reduction
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : QuaternionSubcoverFullLSMReductionData Cover G VL VR) :
    False :=
  central_extension_full_lsm_contradiction_of_reduction
    D.toCentralExtensionFullLSMReductionData

/--
No completed quaternion-subcover full reduced MPS data can exist.
-/
theorem no_quaternion_subcover_full_lsm_reduction_data
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty (QuaternionSubcoverFullLSMReductionData Cover G VL VR) := by
  rintro ⟨D⟩
  exact quaternion_subcover_full_lsm_contradiction_of_reduction D

/--
Quaternion-subcover full reduced MPS data where virtual translation is supplied
by an explicit linear conjugacy of the left and right virtual projective
representations.
-/
structure QuaternionSubcoverTranslatedFullLSMReductionData
    (Cover : Type uCover) [Group Cover]
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  class_pullback_compatible :
    ProjectiveMultiplierClassPullbackCompatible
      (Class := Z2ProjectiveClass) kleinHom
  homTensor :
    HomMPSTensorCentralExtensionPhysicalCovariance Cover G VL VR
      Z2ProjectiveClass
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  quaternion_subcover :
    QuaternionKleinSubcoverData kleinHom homTensor.physicalLift

namespace QuaternionSubcoverTranslatedFullLSMReductionData

/--
Forget explicit virtual translation and use the existing quaternion-subcover
endpoint, deriving virtual class equality from conjugacy.
-/
noncomputable def toQuaternionSubcoverFullLSMReductionData
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : QuaternionSubcoverTranslatedFullLSMReductionData Cover G VL VR) :
    QuaternionSubcoverFullLSMReductionData Cover G VL VR where
  kleinHom := D.kleinHom
  class_pullback_compatible := D.class_pullback_compatible
  homTensor := D.homTensor
  translation_virtual_class := D.virtualTranslation.multiplierClass_eq
  quaternion_subcover := D.quaternion_subcover

end QuaternionSubcoverTranslatedFullLSMReductionData

/--
Any completed translated quaternion-subcover full reduced MPS data is
contradictory.
-/
theorem quaternion_subcover_translated_full_lsm_contradiction_of_reduction
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : QuaternionSubcoverTranslatedFullLSMReductionData Cover G VL VR) :
    False :=
  quaternion_subcover_full_lsm_contradiction_of_reduction
    D.toQuaternionSubcoverFullLSMReductionData

/--
No completed translated quaternion-subcover full reduced MPS data can exist.
-/
theorem no_quaternion_subcover_translated_full_lsm_reduction_data
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (QuaternionSubcoverTranslatedFullLSMReductionData Cover G VL VR) := by
  rintro ⟨D⟩
  exact quaternion_subcover_translated_full_lsm_contradiction_of_reduction D

/--
Ambient quaternion-subcover reduced MPS data detected after restriction to the
Klein subgroup.

This endpoint keeps the concrete quaternion subcover and explicit virtual
translation, but does not assume ambient pullback compatibility of projective
class maps.  The contradiction is proved using the finite restricted Klein
classifier.
-/
structure QuaternionSubcoverDetectedTranslatedFullLSMReductionData
    (Cover : Type uCover) [Group Cover]
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  homTensor :
    HomMPSTensorCentralExtensionPhysicalCovariance Cover G VL VR
      Z2ProjectiveClass
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  quaternion_subcover :
    QuaternionKleinSubcoverData kleinHom homTensor.physicalLift

/--
Any completed detected translated quaternion-subcover data is contradictory
after restriction to the detected Klein subgroup.
-/
theorem quaternion_subcover_detected_translated_full_lsm_contradiction_of_reduction
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      QuaternionSubcoverDetectedTranslatedFullLSMReductionData Cover G VL VR) :
    False :=
  hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
    D.kleinHom D.homTensor D.virtualTranslation
    D.quaternion_subcover.toKleinCentralExtensionSignWitness

/--
No completed detected translated quaternion-subcover data can exist.
-/
theorem no_quaternion_subcover_detected_translated_full_lsm_reduction_data
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (QuaternionSubcoverDetectedTranslatedFullLSMReductionData Cover G VL VR) := by
  rintro ⟨D⟩
  exact quaternion_subcover_detected_translated_full_lsm_contradiction_of_reduction D

variable {Cover : Type uCover} [Group Cover]

/--
Finite-subgroup version of the quaternion-subcover endpoint.

This specializes the ambient symmetry group to the detected `KleinFour` itself,
so pullback compatibility is the identity instance and is no longer an input
field.  The remaining data are exactly the Hom-space central-extension tensor
covariance, translation equality of virtual multiplier classes, and the finite
quaternion subcover/sign witness.
-/
structure QuaternionKleinFullLSMReductionData
    (Cover : Type uCover) [Group Cover]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  homTensor :
    HomMPSTensorCentralExtensionPhysicalCovariance Cover KleinFour VL VR
      Z2ProjectiveClass
  translation_virtual_class :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.toMultiplier
  quaternion_subcover :
    QuaternionKleinSubcoverData (MonoidHom.id KleinFour) homTensor.physicalLift

namespace QuaternionKleinFullLSMReductionData

/--
View the finite detected-Klein endpoint as the more general ambient
quaternion-subcover endpoint.
-/
noncomputable def toQuaternionSubcoverFullLSMReductionData
    (D : QuaternionKleinFullLSMReductionData Cover VL VR) :
    QuaternionSubcoverFullLSMReductionData Cover KleinFour VL VR where
  kleinHom := MonoidHom.id KleinFour
  class_pullback_compatible := inferInstance
  homTensor := D.homTensor
  translation_virtual_class := D.translation_virtual_class
  quaternion_subcover := D.quaternion_subcover

end QuaternionKleinFullLSMReductionData

/--
Any completed finite-Klein quaternion-subcover reduced MPS data is
contradictory.
-/
theorem quaternion_klein_full_lsm_contradiction_of_reduction
    (D : QuaternionKleinFullLSMReductionData Cover VL VR) :
    False :=
  quaternion_subcover_full_lsm_contradiction_of_reduction
    D.toQuaternionSubcoverFullLSMReductionData

/--
No completed finite-Klein quaternion-subcover reduced MPS data can exist.
-/
theorem no_quaternion_klein_full_lsm_reduction_data
    : ¬ Nonempty (QuaternionKleinFullLSMReductionData Cover VL VR) := by
  rintro ⟨D⟩
  exact quaternion_klein_full_lsm_contradiction_of_reduction D

/--
Finite-Klein quaternion-subcover data with explicit virtual translation
conjugacy.
-/
structure QuaternionKleinTranslatedFullLSMReductionData
    (Cover : Type uCover) [Group Cover]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  homTensor :
    HomMPSTensorCentralExtensionPhysicalCovariance Cover KleinFour VL VR
      Z2ProjectiveClass
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  quaternion_subcover :
    QuaternionKleinSubcoverData (MonoidHom.id KleinFour) homTensor.physicalLift

namespace QuaternionKleinTranslatedFullLSMReductionData

/--
Convert explicit virtual translation conjugacy to the finite-Klein endpoint.
-/
noncomputable def toQuaternionKleinFullLSMReductionData
    (D : QuaternionKleinTranslatedFullLSMReductionData Cover VL VR) :
    QuaternionKleinFullLSMReductionData Cover VL VR where
  homTensor := D.homTensor
  translation_virtual_class := D.virtualTranslation.multiplierClass_eq
  quaternion_subcover := D.quaternion_subcover

end QuaternionKleinTranslatedFullLSMReductionData

/--
Any completed translated finite-Klein quaternion-subcover data is
contradictory.
-/
theorem quaternion_klein_translated_full_lsm_contradiction_of_reduction
    (D : QuaternionKleinTranslatedFullLSMReductionData Cover VL VR) :
    False :=
  quaternion_klein_full_lsm_contradiction_of_reduction
    D.toQuaternionKleinFullLSMReductionData

/--
No completed translated finite-Klein quaternion-subcover data can exist.
-/
theorem no_quaternion_klein_translated_full_lsm_reduction_data
    : ¬ Nonempty (QuaternionKleinTranslatedFullLSMReductionData Cover VL VR) := by
  rintro ⟨D⟩
  exact quaternion_klein_translated_full_lsm_contradiction_of_reduction D

/--
Concrete finite-Klein reduced MPS data whose physical Hom-space symmetry comes
directly from a linear representation of the standard quaternion cover.

This is the finite endpoint closest to the explicit spin-half construction:
`physicalLift` is a `QuaternionKleinLiftData` value on the Hom space, while the
remaining fields are exactly the Hom-space tensor covariance and translation
equality of virtual multiplier classes.
-/
structure QuaternionKleinLiftFullLSMReductionData
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  physicalLift : QuaternionKleinLiftData (VR →ₗ[ℂ] VL)
  virtualLeftRep : ProjectiveRep KleinFour VL
  virtualRightRep : ProjectiveRep KleinFour VR
  tensor : VR →ₗ[ℂ] VL
  nonzero : tensor ≠ 0
  covariance_pointwise :
    ∀ g v,
      physicalLift.toCentralExtensionLinearLiftData.toProjectiveRep.ρ g tensor v =
        virtualLeftRep.ρ g (tensor ((virtualRightRep.ρ g).symm v))
  coherent_covariance_pointwise :
    ∀ g h v,
      physicalLift.toCentralExtensionLinearLiftData.toProjectiveRep.ρ g
          (physicalLift.toCentralExtensionLinearLiftData.toProjectiveRep.ρ h
            tensor) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (tensor ((virtualRightRep.ρ h).symm
              ((virtualRightRep.ρ g).symm v))))
  translation_virtual_class :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        virtualRightRep.toMultiplier

namespace QuaternionKleinLiftFullLSMReductionData

/--
Package the concrete quaternion-cover lift and Hom tensor covariance as the
central-extension Hom tensor data used by the existing route.
-/
noncomputable def toHomMPSTensorCentralExtensionPhysicalCovariance
    (D : QuaternionKleinLiftFullLSMReductionData VL VR) :
    HomMPSTensorCentralExtensionPhysicalCovariance
      QuaternionKleinCover KleinFour VL VR Z2ProjectiveClass where
  physicalLift := D.physicalLift.toCentralExtensionLinearLiftData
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
View concrete quaternion-cover lift full data as the finite-Klein
quaternion-subcover endpoint.
-/
noncomputable def toQuaternionKleinFullLSMReductionData
    (D : QuaternionKleinLiftFullLSMReductionData VL VR) :
    QuaternionKleinFullLSMReductionData QuaternionKleinCover VL VR where
  homTensor := D.toHomMPSTensorCentralExtensionPhysicalCovariance
  translation_virtual_class := D.translation_virtual_class
  quaternion_subcover := QuaternionKleinSubcoverData.standard D.physicalLift

end QuaternionKleinLiftFullLSMReductionData

/--
Any completed concrete quaternion-cover finite-Klein reduced MPS data is
contradictory.
-/
theorem quaternion_klein_lift_full_lsm_contradiction_of_reduction
    (D : QuaternionKleinLiftFullLSMReductionData VL VR) :
    False :=
  quaternion_klein_full_lsm_contradiction_of_reduction
    D.toQuaternionKleinFullLSMReductionData

/--
No completed concrete quaternion-cover finite-Klein reduced MPS data can exist.
-/
theorem no_quaternion_klein_lift_full_lsm_reduction_data
    : ¬ Nonempty (QuaternionKleinLiftFullLSMReductionData VL VR) := by
  rintro ⟨D⟩
  exact quaternion_klein_lift_full_lsm_contradiction_of_reduction D

/--
Concrete quaternion-cover finite-Klein reduced MPS data with explicit virtual
translation conjugacy.
-/
structure QuaternionKleinLiftTranslatedFullLSMReductionData
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  physicalLift : QuaternionKleinLiftData (VR →ₗ[ℂ] VL)
  virtualLeftRep : ProjectiveRep KleinFour VL
  virtualRightRep : ProjectiveRep KleinFour VR
  virtualTranslation :
    ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep
  tensor : VR →ₗ[ℂ] VL
  nonzero : tensor ≠ 0
  covariance_pointwise :
    ∀ g v,
      physicalLift.toCentralExtensionLinearLiftData.toProjectiveRep.ρ g tensor v =
        virtualLeftRep.ρ g (tensor ((virtualRightRep.ρ g).symm v))
  coherent_covariance_pointwise :
    ∀ g h v,
      physicalLift.toCentralExtensionLinearLiftData.toProjectiveRep.ρ g
          (physicalLift.toCentralExtensionLinearLiftData.toProjectiveRep.ρ h
            tensor) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (tensor ((virtualRightRep.ρ h).symm
              ((virtualRightRep.ρ g).symm v))))

namespace QuaternionKleinLiftTranslatedFullLSMReductionData

/--
Convert explicit virtual translation conjugacy to the concrete quaternion-lift
finite-Klein endpoint.
-/
noncomputable def toQuaternionKleinLiftFullLSMReductionData
    (D : QuaternionKleinLiftTranslatedFullLSMReductionData VL VR) :
    QuaternionKleinLiftFullLSMReductionData VL VR where
  physicalLift := D.physicalLift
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
  translation_virtual_class := D.virtualTranslation.multiplierClass_eq

end QuaternionKleinLiftTranslatedFullLSMReductionData

/--
Any completed translated concrete quaternion-cover finite-Klein reduced MPS
data is contradictory.
-/
theorem quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction
    (D : QuaternionKleinLiftTranslatedFullLSMReductionData VL VR) :
    False :=
  quaternion_klein_lift_full_lsm_contradiction_of_reduction
    D.toQuaternionKleinLiftFullLSMReductionData

/--
No completed translated concrete quaternion-cover finite-Klein reduced MPS data
can exist.
-/
theorem no_quaternion_klein_lift_translated_full_lsm_reduction_data
    : ¬ Nonempty (QuaternionKleinLiftTranslatedFullLSMReductionData VL VR) := by
  rintro ⟨D⟩
  exact quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction D

end LSM
