import LSM.MPS.CoordinateHomTensor
import LSM.MPS.FullNoAmbientLSMInterface

/-!
# Coordinate Hom tensors for the no-ambient restricted route

This file connects finite coordinate Hom tensors to the no-ambient restricted
Klein/quaternion MPS route.  It does not derive the physical-index tensor
symmetry equation; that covariance remains an explicit hypothesis.  The point
is only that once coordinate data and the covariance equation are supplied, the
resulting Hom tensor can feed the restricted no-ambient endpoint directly.
-/

namespace LSM

universe uLI uRI uVL uVR uG uCover

namespace CoordinateHomTensor

variable {LeftIndex : Type uLI} {RightIndex : Type uRI}
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]

/--
Package a coordinate Hom tensor as no-ambient representation-level Hom tensor
covariance data.
-/
noncomputable def toHomMPSTensorRepCovarianceNoAmbientClass
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v))))) :
    HomMPSTensorRepCovarianceNoAmbientClass G VL VR where
  physicalRep := physicalRep
  virtualLeftRep := virtualLeftRep
  virtualRightRep := virtualRightRep
  tensor := T.toLinearMap
  nonzero := htensor_ne
  covariance_pointwise := covariance_pointwise
  coherent_covariance_pointwise := coherent_covariance_pointwise

/--
Package coordinate Hom tensor data directly as the unified full no-ambient
detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physicalSpinHalf :
      KleinPhysicalSpinHalfDetector kleinHom physicalRep htensor_ne) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := kleinHom
  homTensor :=
    T.toHomMPSTensorRepCovarianceNoAmbientClass
      physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise
  virtualTranslation := virtualTranslation
  physicalSpinHalf := physicalSpinHalf

/--
Package coordinate Hom tensor data directly as no-ambient restricted
representation-level commutator reduction data.
-/
noncomputable def toKleinDetectedRepCommutatorRestrictedReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_commutator_on_klein :
      kleinMultiplierCommutator
          ((physicalRep.toMultiplierOfNonzero htensor_ne).pullback kleinHom) =
        (-1 : ℂˣ)) :
    KleinDetectedRepCommutatorRestrictedReductionData G VL VR where
  kleinHom := kleinHom
  homTensor :=
    T.toHomMPSTensorRepCovarianceNoAmbientClass
      physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise
  virtualTranslation := virtualTranslation
  physical_commutator_on_klein := physical_commutator_on_klein

/--
Package coordinate Hom tensor data directly as no-ambient restricted
representation-level anticommuting reduction data.
-/
noncomputable def toKleinDetectedRepAnticommutingRestrictedReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_anticommuting_on_klein :
      KleinProjectiveRepresentativesAnticommute kleinHom physicalRep) :
    KleinDetectedRepAnticommutingRestrictedReductionData G VL VR where
  kleinHom := kleinHom
  homTensor :=
    T.toHomMPSTensorRepCovarianceNoAmbientClass
      physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise
  virtualTranslation := virtualTranslation
  physical_anticommuting_on_klein := physical_anticommuting_on_klein

/--
Package coordinate Hom tensor data directly as no-ambient restricted
representation-level projective-cocycle-table reduction data.
-/
noncomputable def toKleinDetectedRepCocycleRestrictedReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_cocycle_on_klein :
      (physicalRep.pullback kleinHom).cocycle =
        spinHalfKleinProjectiveRep.cocycle) :
    KleinDetectedRepCocycleRestrictedReductionData G VL VR where
  kleinHom := kleinHom
  homTensor :=
    T.toHomMPSTensorRepCovarianceNoAmbientClass
      physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise
  virtualTranslation := virtualTranslation
  physical_cocycle_on_klein := physical_cocycle_on_klein

/--
Package coordinate Hom tensor data directly as no-ambient restricted
representation-level multiplier-cocycle-table reduction data.
-/
noncomputable def toKleinDetectedRepMultiplierCocycleRestrictedReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_multiplier_cocycle_on_klein :
      ((physicalRep.toMultiplierOfNonzero htensor_ne).pullback kleinHom).cocycle =
        spinHalfKleinMultiplier.cocycle) :
    KleinDetectedRepMultiplierCocycleRestrictedReductionData G VL VR where
  kleinHom := kleinHom
  homTensor :=
    T.toHomMPSTensorRepCovarianceNoAmbientClass
      physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise
  virtualTranslation := virtualTranslation
  physical_multiplier_cocycle_on_klein :=
    physical_multiplier_cocycle_on_klein

/--
Package a coordinate Hom tensor as no-ambient central-extension Hom tensor
covariance data.
-/
noncomputable def toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (physicalLift : CentralExtensionLinearLiftData Cover G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalLift.toProjectiveRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalLift.toProjectiveRep.ρ g
          (physicalLift.toProjectiveRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v))))) :
    HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      Cover G VL VR where
  physicalLift := physicalLift
  virtualLeftRep := virtualLeftRep
  virtualRightRep := virtualRightRep
  tensor := T.toLinearMap
  nonzero := htensor_ne
  covariance_pointwise := covariance_pointwise
  coherent_covariance_pointwise := coherent_covariance_pointwise

/--
Package coordinate Hom tensor data directly as the no-ambient restricted
quaternion-subcover endpoint.
-/
noncomputable def toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalLift : CentralExtensionLinearLiftData Cover G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalLift.toProjectiveRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalLift.toProjectiveRep.ρ g
          (physicalLift.toProjectiveRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (quaternion_subcover :
      QuaternionKleinSubcoverData kleinHom physicalLift) :
    QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
      Cover G VL VR where
  kleinHom := kleinHom
  homTensor :=
    T.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      physicalLift virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise
  virtualTranslation := virtualTranslation
  quaternion_subcover := quaternion_subcover

end CoordinateHomTensor

namespace PhysicalIndexedCoordinateTensor

variable {Physical : Type*}
variable {LeftIndex : Type uLI} {RightIndex : Type uRI}
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]

/--
Package a selected physical index of a physical-indexed coordinate tensor as
no-ambient representation-level Hom tensor covariance data.
-/
noncomputable def toHomMPSTensorRepCovarianceNoAmbientClass
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v))))) :
    HomMPSTensorRepCovarianceNoAmbientClass G VL VR :=
  (T.homTensor p).toHomMPSTensorRepCovarianceNoAmbientClass
    physicalRep virtualLeftRep virtualRightRep htensor_ne
    covariance_pointwise coherent_covariance_pointwise

/--
Package a selected physical index of physical-indexed coordinate data directly
as the unified full no-ambient detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physicalSpinHalf :
      KleinPhysicalSpinHalfDetector kleinHom physicalRep htensor_ne) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR :=
  (T.homTensor p).toDetectedKleinFullNoAmbientLSMReductionData
    kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
    covariance_pointwise coherent_covariance_pointwise virtualTranslation
    physicalSpinHalf

/--
Package a selected physical index of physical-indexed coordinate data directly
as no-ambient restricted representation-level commutator reduction data.
-/
noncomputable def toKleinDetectedRepCommutatorRestrictedReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_commutator_on_klein :
      kleinMultiplierCommutator
          ((physicalRep.toMultiplierOfNonzero htensor_ne).pullback kleinHom) =
        (-1 : ℂˣ)) :
    KleinDetectedRepCommutatorRestrictedReductionData G VL VR :=
  (T.homTensor p).toKleinDetectedRepCommutatorRestrictedReductionData
    kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
    covariance_pointwise coherent_covariance_pointwise virtualTranslation
    physical_commutator_on_klein

/--
Package a selected physical index of physical-indexed coordinate data directly
as no-ambient restricted representation-level anticommuting reduction data.
-/
noncomputable def toKleinDetectedRepAnticommutingRestrictedReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_anticommuting_on_klein :
      KleinProjectiveRepresentativesAnticommute kleinHom physicalRep) :
    KleinDetectedRepAnticommutingRestrictedReductionData G VL VR :=
  (T.homTensor p).toKleinDetectedRepAnticommutingRestrictedReductionData
    kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
    covariance_pointwise coherent_covariance_pointwise virtualTranslation
    physical_anticommuting_on_klein

/--
Package a selected physical index of physical-indexed coordinate data directly
as no-ambient restricted representation-level projective-cocycle-table
reduction data.
-/
noncomputable def toKleinDetectedRepCocycleRestrictedReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_cocycle_on_klein :
      (physicalRep.pullback kleinHom).cocycle =
        spinHalfKleinProjectiveRep.cocycle) :
    KleinDetectedRepCocycleRestrictedReductionData G VL VR :=
  (T.homTensor p).toKleinDetectedRepCocycleRestrictedReductionData
    kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
    covariance_pointwise coherent_covariance_pointwise virtualTranslation
    physical_cocycle_on_klein

/--
Package a selected physical index of physical-indexed coordinate data directly
as no-ambient restricted representation-level multiplier-cocycle-table
reduction data.
-/
noncomputable def toKleinDetectedRepMultiplierCocycleRestrictedReductionData
    {G : Type uG} [Group G]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_multiplier_cocycle_on_klein :
      ((physicalRep.toMultiplierOfNonzero htensor_ne).pullback kleinHom).cocycle =
        spinHalfKleinMultiplier.cocycle) :
    KleinDetectedRepMultiplierCocycleRestrictedReductionData G VL VR :=
  (T.homTensor p).toKleinDetectedRepMultiplierCocycleRestrictedReductionData
    kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
    covariance_pointwise coherent_covariance_pointwise virtualTranslation
    physical_multiplier_cocycle_on_klein

/--
Package a selected physical index of a physical-indexed coordinate tensor as
no-ambient central-extension Hom tensor covariance data.
-/
noncomputable def toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (physicalLift : CentralExtensionLinearLiftData Cover G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalLift.toProjectiveRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalLift.toProjectiveRep.ρ g
          (physicalLift.toProjectiveRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v))))) :
    HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      Cover G VL VR :=
  (T.homTensor p).toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
    physicalLift virtualLeftRep virtualRightRep htensor_ne
    covariance_pointwise coherent_covariance_pointwise

/--
Package a selected physical index of physical-indexed coordinate data directly
as the no-ambient restricted quaternion-subcover endpoint.
-/
noncomputable def toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalLift : CentralExtensionLinearLiftData Cover G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalLift.toProjectiveRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalLift.toProjectiveRep.ρ g
          (physicalLift.toProjectiveRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (quaternion_subcover :
      QuaternionKleinSubcoverData kleinHom physicalLift) :
    QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
      Cover G VL VR :=
  (T.homTensor p).toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    kleinHom physicalLift virtualLeftRep virtualRightRep htensor_ne
    covariance_pointwise coherent_covariance_pointwise virtualTranslation
    quaternion_subcover

end PhysicalIndexedCoordinateTensor

/--
Coordinate Hom tensor data with explicit virtual translation and quaternion
subcover sign witness is contradictory through the no-ambient restricted route.
-/
theorem coordinate_hom_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalLift : CentralExtensionLinearLiftData Cover G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalLift.toProjectiveRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalLift.toProjectiveRep.ρ g
          (physicalLift.toProjectiveRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (quaternion_subcover :
      QuaternionKleinSubcoverData kleinHom physicalLift) :
    False :=
  quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction
    (T.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
      kleinHom physicalLift virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise virtualTranslation
      quaternion_subcover)

/--
Coordinate Hom tensor data with explicit virtual translation and a unified
finite detected-Klein physical detector is contradictory through the full
no-ambient endpoint.
-/
theorem coordinate_hom_tensor_detected_klein_full_no_ambient_lsm_contradiction
    {G : Type uG} [Group G]
    {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physicalSpinHalf :
      KleinPhysicalSpinHalfDetector kleinHom physicalRep htensor_ne) :
    False :=
  detected_klein_full_no_ambient_lsm_contradiction_of_reduction
    (T.toDetectedKleinFullNoAmbientLSMReductionData
      kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise virtualTranslation
      physicalSpinHalf)

/--
Coordinate Hom tensor data with explicit virtual translation and a restricted
Klein physical commutator sign is contradictory through the direct no-ambient
representation-level route.
-/
theorem coordinate_hom_tensor_klein_rep_commutator_restricted_lsm_contradiction
    {G : Type uG} [Group G]
    {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_commutator_on_klein :
      kleinMultiplierCommutator
          ((physicalRep.toMultiplierOfNonzero htensor_ne).pullback kleinHom) =
        (-1 : ℂˣ)) :
    False :=
  klein_detected_rep_commutator_restricted_lsm_contradiction_of_reduction
    (T.toKleinDetectedRepCommutatorRestrictedReductionData
      kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise virtualTranslation
      physical_commutator_on_klein)

/--
Coordinate Hom tensor data with explicit virtual translation and anticommuting
restricted Klein physical representatives is contradictory through the direct
no-ambient representation-level route.
-/
theorem coordinate_hom_tensor_klein_rep_anticommuting_restricted_lsm_contradiction
    {G : Type uG} [Group G]
    {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_anticommuting_on_klein :
      KleinProjectiveRepresentativesAnticommute kleinHom physicalRep) :
    False :=
  klein_detected_rep_anticommuting_restricted_lsm_contradiction_of_reduction
    (T.toKleinDetectedRepAnticommutingRestrictedReductionData
      kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise virtualTranslation
      physical_anticommuting_on_klein)

/--
Coordinate Hom tensor data with explicit virtual translation and a restricted
projective-representation cocycle table is contradictory through the direct
no-ambient representation-level route.
-/
theorem coordinate_hom_tensor_klein_rep_cocycle_restricted_lsm_contradiction
    {G : Type uG} [Group G]
    {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_cocycle_on_klein :
      (physicalRep.pullback kleinHom).cocycle =
        spinHalfKleinProjectiveRep.cocycle) :
    False :=
  klein_detected_rep_cocycle_restricted_lsm_contradiction_of_reduction
    (T.toKleinDetectedRepCocycleRestrictedReductionData
      kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise virtualTranslation
      physical_cocycle_on_klein)

/--
Coordinate Hom tensor data with explicit virtual translation and a restricted
multiplier cocycle table is contradictory through the direct no-ambient
representation-level route.
-/
theorem coordinate_hom_tensor_klein_rep_multiplier_cocycle_restricted_lsm_contradiction
    {G : Type uG} [Group G]
    {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_multiplier_cocycle_on_klein :
      ((physicalRep.toMultiplierOfNonzero htensor_ne).pullback kleinHom).cocycle =
        spinHalfKleinMultiplier.cocycle) :
    False :=
  klein_detected_rep_multiplier_cocycle_restricted_lsm_contradiction_of_reduction
    (T.toKleinDetectedRepMultiplierCocycleRestrictedReductionData
      kleinHom physicalRep virtualLeftRep virtualRightRep htensor_ne
      covariance_pointwise coherent_covariance_pointwise virtualTranslation
      physical_multiplier_cocycle_on_klein)

/--
A selected physical index of physical-indexed coordinate tensor data is
contradictory through the no-ambient restricted route once the covariance
equation, explicit virtual translation, and quaternion subcover witness are
supplied.
-/
theorem physical_indexed_coordinate_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {Physical : Type*} {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalLift : CentralExtensionLinearLiftData Cover G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalLift.toProjectiveRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalLift.toProjectiveRep.ρ g
          (physicalLift.toProjectiveRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (quaternion_subcover :
      QuaternionKleinSubcoverData kleinHom physicalLift) :
    False :=
  coordinate_hom_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
    (T.homTensor p) kleinHom physicalLift virtualLeftRep virtualRightRep
    htensor_ne covariance_pointwise coherent_covariance_pointwise
    virtualTranslation quaternion_subcover

/--
A selected physical index of physical-indexed coordinate tensor data is
contradictory through the unified full no-ambient endpoint once the covariance
equation, explicit virtual translation, and finite detected-Klein physical
detector are supplied.
-/
theorem physical_indexed_coordinate_tensor_detected_klein_full_no_ambient_lsm_contradiction
    {G : Type uG} [Group G]
    {Physical : Type*} {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physicalSpinHalf :
      KleinPhysicalSpinHalfDetector kleinHom physicalRep htensor_ne) :
    False :=
  coordinate_hom_tensor_detected_klein_full_no_ambient_lsm_contradiction
    (T.homTensor p) kleinHom physicalRep virtualLeftRep virtualRightRep
    htensor_ne covariance_pointwise coherent_covariance_pointwise
    virtualTranslation physicalSpinHalf

/--
A selected physical index of physical-indexed coordinate tensor data is
contradictory through the direct no-ambient representation-level route once the
covariance equation, explicit virtual translation, and restricted Klein
commutator sign are supplied.
-/
theorem physical_indexed_coordinate_tensor_klein_rep_commutator_restricted_lsm_contradiction
    {G : Type uG} [Group G]
    {Physical : Type*} {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_commutator_on_klein :
      kleinMultiplierCommutator
          ((physicalRep.toMultiplierOfNonzero htensor_ne).pullback kleinHom) =
        (-1 : ℂˣ)) :
    False :=
  coordinate_hom_tensor_klein_rep_commutator_restricted_lsm_contradiction
    (T.homTensor p) kleinHom physicalRep virtualLeftRep virtualRightRep
    htensor_ne covariance_pointwise coherent_covariance_pointwise
    virtualTranslation physical_commutator_on_klein

/--
A selected physical index of physical-indexed coordinate tensor data is
contradictory through the direct no-ambient representation-level route once the
covariance equation, explicit virtual translation, and anticommuting restricted
Klein representatives are supplied.
-/
theorem physical_indexed_coordinate_tensor_klein_rep_anticommuting_restricted_lsm_contradiction
    {G : Type uG} [Group G]
    {Physical : Type*} {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_anticommuting_on_klein :
      KleinProjectiveRepresentativesAnticommute kleinHom physicalRep) :
    False :=
  coordinate_hom_tensor_klein_rep_anticommuting_restricted_lsm_contradiction
    (T.homTensor p) kleinHom physicalRep virtualLeftRep virtualRightRep
    htensor_ne covariance_pointwise coherent_covariance_pointwise
    virtualTranslation physical_anticommuting_on_klein

/--
A selected physical index of physical-indexed coordinate tensor data is
contradictory through the direct no-ambient representation-level route once the
covariance equation, explicit virtual translation, and restricted
projective-representation cocycle table are supplied.
-/
theorem physical_indexed_coordinate_tensor_klein_rep_cocycle_restricted_lsm_contradiction
    {G : Type uG} [Group G]
    {Physical : Type*} {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_cocycle_on_klein :
      (physicalRep.pullback kleinHom).cocycle =
        spinHalfKleinProjectiveRep.cocycle) :
    False :=
  coordinate_hom_tensor_klein_rep_cocycle_restricted_lsm_contradiction
    (T.homTensor p) kleinHom physicalRep virtualLeftRep virtualRightRep
    htensor_ne covariance_pointwise coherent_covariance_pointwise
    virtualTranslation physical_cocycle_on_klein

/--
A selected physical index of physical-indexed coordinate tensor data is
contradictory through the direct no-ambient representation-level route once the
covariance equation, explicit virtual translation, and restricted multiplier
cocycle table are supplied.
-/
theorem physical_indexed_coordinate_tensor_klein_rep_multiplier_cocycle_restricted_lsm_contradiction
    {G : Type uG} [Group G]
    {Physical : Type*} {LeftIndex : Type uLI} {RightIndex : Type uRI}
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical)
    (kleinHom : KleinFour →* G)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.homMap p ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g (T.homMap p) v =
        virtualLeftRep.ρ g ((T.homMap p) ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h (T.homMap p)) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            ((T.homMap p)
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v)))))
    (virtualTranslation :
      ProjectiveRepLinearConjugacy virtualLeftRep virtualRightRep)
    (physical_multiplier_cocycle_on_klein :
      ((physicalRep.toMultiplierOfNonzero htensor_ne).pullback kleinHom).cocycle =
        spinHalfKleinMultiplier.cocycle) :
    False :=
  coordinate_hom_tensor_klein_rep_multiplier_cocycle_restricted_lsm_contradiction
    (T.homTensor p) kleinHom physicalRep virtualLeftRep virtualRightRep
    htensor_ne covariance_pointwise coherent_covariance_pointwise
    virtualTranslation physical_multiplier_cocycle_on_klein

end LSM
