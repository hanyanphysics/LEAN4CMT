import LSM.MPS.RestrictedDetectedKleinRoute

/-!
# Full no-ambient detected-Klein LSM reduction interface

This file names the strongest current formal endpoint of the detected finite
Klein MPS route after excluding the ground-state-to-MPS/canonical-form chain.

The endpoint keeps the ambient symmetry group at the raw projective
representation level.  It requires only:

* Hom-space MPS tensor covariance;
* explicit linear conjugacy of the left and right virtual projective actions;
* a restricted finite-Klein physical spin-half detector.

The projective class map is used only over the detected finite `KleinFour`.
No ambient `ProjectiveMultiplierClassGroup G Z2ProjectiveClass`, ambient
pullback-compatibility theorem, continuous `SU(2) -> SO(3)` classifier, or
quaternion/central-extension presentation is needed for this endpoint when the
raw finite detector is already supplied.
-/

namespace LSM

universe uG uH uVL uVR

/--
Physical spin-half detector for the no-ambient restricted finite-Klein route.

The accepted inputs are concrete finite-Klein detectors: extracted multiplier
commutator sign `-1`, anticommuting restricted projective representatives,
equality with the concrete Pauli/Klein projective cocycle, or equality with the
concrete Pauli/Klein multiplier cocycle.  Each input is enough to identify the
pulled-back physical class as the nontrivial spin-half class over the finite
detected subgroup.
-/
inductive KleinPhysicalSpinHalfDetector
    {G : Type uG} {H : Type uH} [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G) (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0) :
    Prop where
  | commutator
      (hcomm :
        kleinMultiplierCommutator ((ρ.toMultiplierOfNonzero hv).pullback φ) =
          (-1 : ℂˣ)) :
      KleinPhysicalSpinHalfDetector φ ρ hv
  | anticommuting
      (hanti : KleinProjectiveRepresentativesAnticommute φ ρ) :
      KleinPhysicalSpinHalfDetector φ ρ hv
  | cocycle
      (hcocycle :
        (ρ.pullback φ).cocycle = spinHalfKleinProjectiveRep.cocycle) :
      KleinPhysicalSpinHalfDetector φ ρ hv
  | multiplierCocycle
      (hmultiplier :
        ((ρ.toMultiplierOfNonzero hv).pullback φ).cocycle =
          spinHalfKleinMultiplier.cocycle) :
      KleinPhysicalSpinHalfDetector φ ρ hv

namespace KleinPhysicalSpinHalfDetector

/--
Convert any supported finite-Klein detector into the restricted spin-half class.
-/
theorem to_restricted_spinHalf_class
    {G : Type uG} {H : Type uH} [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G) (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (hdetector : KleinPhysicalSpinHalfDetector φ ρ hv) :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        ((ρ.toMultiplierOfNonzero hv).pullback φ) =
      Z2ProjectiveClass.spinHalf := by
  cases hdetector with
  | commutator hcomm =>
      exact
        projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_commutator
          φ ρ hv hcomm
  | anticommuting hanti =>
      exact
        projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
          φ ρ hv hanti
  | cocycle hcocycle =>
      exact
        projectiveRep_klein_pullback_class_eq_spinHalf_of_cocycle
          φ ρ hv hcocycle
  | multiplierCocycle hmultiplier =>
      calc
        projectiveMultiplierClass (G := KleinFour)
            (Class := Z2ProjectiveClass)
            ((ρ.toMultiplierOfNonzero hv).pullback φ) =
          projectiveMultiplierClass (G := KleinFour)
            (Class := Z2ProjectiveClass)
            spinHalfKleinMultiplier := by
              exact projectiveMultiplierClass_congr hmultiplier
        _ = Z2ProjectiveClass.spinHalf :=
              spinHalfKlein_projectiveMultiplierClass_concrete

/--
Build the unified finite-Klein detector from a central-extension sign witness.
-/
theorem of_centralExtension_sign
    {Cover : Type*} {G : Type uG} {H : Type uH}
    [Group Cover] [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G)
    (D : CentralExtensionLinearLiftData Cover G H)
    {v : H} (hv : v ≠ 0)
    (W : KleinCentralExtensionSignWitness φ D) :
    KleinPhysicalSpinHalfDetector φ D.toProjectiveRep hv := by
  apply KleinPhysicalSpinHalfDetector.anticommuting
  have hanti_lift :
      KleinLinearLiftRepresentativesAnticommute φ
        D.toLinearLiftProjectiveData :=
    KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
      φ D.toLinearLiftProjectiveData
      (KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness
        φ D W)
  change
    KleinProjectiveRepresentativesAnticommute φ
      D.toLinearLiftProjectiveData.toProjectiveRep
  exact
    KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
      φ D.toLinearLiftProjectiveData hanti_lift

end KleinPhysicalSpinHalfDetector

/--
Top-level no-ambient detected-Klein MPS reduction data.

This is the final algebraic endpoint once the excluded physics chain has
supplied Hom-space tensor covariance and explicit virtual translation.  The
remaining physical spin-half input is stated as finite detected-Klein
commutator, anticommutation, projective-cocycle, or multiplier-cocycle data.
-/
structure DetectedKleinFullNoAmbientLSMReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  kleinHom : KleinFour →* G
  homTensor : HomMPSTensorRepCovarianceNoAmbientClass G VL VR
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  physicalSpinHalf :
    KleinPhysicalSpinHalfDetector kleinHom homTensor.physicalRep
      homTensor.nonzero

/--
The top-level no-ambient detected-Klein MPS endpoint is contradictory.
-/
theorem detected_klein_full_no_ambient_lsm_contradiction_of_reduction
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : DetectedKleinFullNoAmbientLSMReductionData G VL VR) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
    D.kleinHom D.homTensor D.virtualTranslation
    (KleinPhysicalSpinHalfDetector.to_restricted_spinHalf_class
      D.kleinHom D.homTensor.physicalRep D.homTensor.nonzero
      D.physicalSpinHalf)

/--
No complete no-ambient detected-Klein MPS reduction data can exist.
-/
theorem no_detected_klein_full_no_ambient_lsm_reduction_data
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] :
    ¬ Nonempty (DetectedKleinFullNoAmbientLSMReductionData G VL VR) := by
  rintro ⟨D⟩
  exact detected_klein_full_no_ambient_lsm_contradiction_of_reduction D

namespace HomMPSTensorMultiplierCovariance

/--
Forget multiplier witnesses and ambient projective-class bookkeeping to raw
representation-level no-ambient Hom tensor covariance.
-/
noncomputable def toHomMPSTensorRepCovarianceNoAmbientClass
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    {Class : Type*} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D : HomMPSTensorMultiplierCovariance G VL VR Class) :
    HomMPSTensorRepCovarianceNoAmbientClass G VL VR where
  physicalRep := D.physicalRep
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  tensor := D.tensor
  nonzero := D.nonzero
  covariance_pointwise := D.covariance_pointwise
  coherent_covariance_pointwise := D.coherent_covariance_pointwise

end HomMPSTensorMultiplierCovariance

namespace HomMPSTensorCovariance

/--
Forget raw cocycle-class bookkeeping to raw representation-level no-ambient Hom
tensor covariance.
-/
noncomputable def toHomMPSTensorRepCovarianceNoAmbientClass
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    {Class : Type*} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    (D : HomMPSTensorCovariance G VL VR Class) :
    HomMPSTensorRepCovarianceNoAmbientClass G VL VR where
  physicalRep := D.physicalRep
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  tensor := D.tensor
  nonzero := D.nonzero
  covariance_pointwise := D.covariance_pointwise
  coherent_covariance_pointwise := D.coherent_covariance_pointwise

end HomMPSTensorCovariance

namespace HomMPSTensorRepCovariance

/--
Forget ambient projective-class bookkeeping from representation-level Hom
tensor covariance.
-/
noncomputable def toHomMPSTensorRepCovarianceNoAmbientClass
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    {Class : Type*} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D : HomMPSTensorRepCovariance G VL VR Class) :
    HomMPSTensorRepCovarianceNoAmbientClass G VL VR where
  physicalRep := D.physicalRep
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  tensor := D.tensor
  nonzero := D.nonzero
  covariance_pointwise := D.covariance_pointwise
  coherent_covariance_pointwise := D.coherent_covariance_pointwise

end HomMPSTensorRepCovariance

namespace HomMPSTensorLinearLiftPhysicalCovariance

/--
Forget ambient projective-class bookkeeping from linear-lift Hom tensor
covariance.  The unified no-ambient endpoint uses only the raw lift,
projective representations, tensor, and pointwise covariance equations.
-/
noncomputable def toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    {Class : Type*} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D :
      HomMPSTensorLinearLiftPhysicalCovariance Cover G VL VR Class) :
    HomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      Cover G VL VR where
  physicalLift := D.physicalLift
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  tensor := D.tensor
  nonzero := D.nonzero
  covariance_pointwise := D.covariance_pointwise
  coherent_covariance_pointwise := D.coherent_covariance_pointwise

end HomMPSTensorLinearLiftPhysicalCovariance

namespace HomMPSTensorCentralExtensionPhysicalCovariance

/--
Forget ambient projective-class bookkeeping from central-extension Hom tensor
covariance.  The unified no-ambient endpoint uses only the raw lift,
projective representations, tensor, and pointwise covariance equations.
-/
noncomputable def toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    {Class : Type*} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D :
      HomMPSTensorCentralExtensionPhysicalCovariance
        Cover G VL VR Class) :
    HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      Cover G VL VR where
  physicalLift := D.physicalLift
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  tensor := D.tensor
  nonzero := D.nonzero
  covariance_pointwise := D.covariance_pointwise
  coherent_covariance_pointwise := D.coherent_covariance_pointwise

end HomMPSTensorCentralExtensionPhysicalCovariance

namespace SpinHalfKleinReductionData

/--
View concrete Klein/Pauli raw-cocycle reduced data as the unified no-ambient
endpoint, when virtual class equality has also been upgraded to an explicit
linear conjugacy.  This forgets the raw cocycle-class calibration and uses the
concrete finite-Klein physical cocycle table directly.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    (D : SpinHalfKleinReductionData VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData KleinFour VL VR where
  kleinHom := MonoidHom.id KleinFour
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.cocycle
      (by
        simpa [ProjectiveRep.pullback,
          HomMPSTensorCovariance.toHomMPSTensorRepCovarianceNoAmbientClass]
          using D.physical_cocycle)

end SpinHalfKleinReductionData

namespace CalibratedSpinHalfKleinReductionData

/--
View calibrated concrete Klein/Pauli raw-cocycle reduced data as the unified
no-ambient endpoint, when virtual class equality has also been upgraded to an
explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    [SpinHalfKleinCocycleClassifier]
    (D : CalibratedSpinHalfKleinReductionData VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData KleinFour VL VR where
  kleinHom := MonoidHom.id KleinFour
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.cocycle
      (by
        simpa [ProjectiveRep.pullback,
          HomMPSTensorCovariance.toHomMPSTensorRepCovarianceNoAmbientClass]
          using D.physical_cocycle)

end CalibratedSpinHalfKleinReductionData

namespace SpinHalfKleinMultiplierReductionData

/--
View corrected finite Klein/Pauli multiplier data as the unified no-ambient
endpoint, when virtual class equality has also been upgraded to an explicit
linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : SpinHalfKleinMultiplierReductionData VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData KleinFour VL VR where
  kleinHom := MonoidHom.id KleinFour
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.multiplierCocycle
      (by
        simpa [ProjectiveMultiplier.pullback,
          ProjectiveRep.toMultiplierOfNonzero,
          HomMPSTensorMultiplierCovariance.toHomMPSTensorRepCovarianceNoAmbientClass,
          D.homTensor.physicalMultiplier_cocycle]
          using D.physical_spinHalf_multiplier)

end SpinHalfKleinMultiplierReductionData

namespace KleinSubgroupMultiplierReductionData

/--
View Klein-subgroup multiplier-table data as the unified no-ambient endpoint,
when virtual class equality has also been upgraded to an explicit linear
conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinSubgroupMultiplierReductionData G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.multiplierCocycle
      (by
        simpa [ProjectiveMultiplier.pullback,
          ProjectiveRep.toMultiplierOfNonzero,
          HomMPSTensorMultiplierCovariance.toHomMPSTensorRepCovarianceNoAmbientClass,
          D.homTensor.physicalMultiplier_cocycle]
          using D.physical_spinHalf_on_klein)

end KleinSubgroupMultiplierReductionData

namespace KleinSubgroupRepReductionData

/--
View Klein-subgroup representation-level multiplier-table data as the unified
no-ambient endpoint, when virtual class equality has also been upgraded to an
explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinSubgroupRepReductionData G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.multiplierCocycle
      D.physical_spinHalf_on_klein

end KleinSubgroupRepReductionData

namespace KleinSubgroupPhysicalCocycleReductionData

/--
View Klein-subgroup projective-representation cocycle-table data as the
unified no-ambient endpoint, when virtual class equality has also been
upgraded to an explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinSubgroupPhysicalCocycleReductionData G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.cocycle
      D.physical_cocycle_on_klein

end KleinSubgroupPhysicalCocycleReductionData

namespace KleinDetectedAmbientPhysicalCocycleReductionData

/--
View ambient physical cocycle-table data as the unified no-ambient endpoint,
when virtual class equality has also been upgraded to an explicit linear
conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinDetectedAmbientPhysicalCocycleReductionData G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.cocycle
      D.physical_cocycle_on_klein

end KleinDetectedAmbientPhysicalCocycleReductionData

namespace KleinDetectedCompatibleAmbientPhysicalCocycleReductionData

/--
View compatible ambient physical cocycle-table data as the unified no-ambient
endpoint, when virtual class equality has also been upgraded to an explicit
linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinDetectedCompatibleAmbientPhysicalCocycleReductionData G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.cocycle
      D.physical_cocycle_on_klein

end KleinDetectedCompatibleAmbientPhysicalCocycleReductionData

namespace KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData

/--
View compatible ambient representation-level commutator data as the unified
no-ambient detected-Klein endpoint, when virtual class equality has also been
upgraded to an explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData
        G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.commutator
      D.physical_commutator_on_klein

end KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData

namespace KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData

/--
View compatible ambient representation-level anticommuting data as the unified
no-ambient detected-Klein endpoint, when virtual class equality has also been
upgraded to an explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData
        G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.anticommuting
      D.physical_anticommuting_on_klein

end KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData

namespace KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData

/--
View compatible ambient linear-lift anticommutation data as the unified
no-ambient detected-Klein endpoint, when virtual class equality has also been
upgraded to an explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData
        Cover G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.anticommuting
      (KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
        D.kleinHom D.homTensor.physicalLift
        D.physical_anticommuting_on_klein)

end KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData

namespace KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData

/--
View compatible ambient linear-lift central-sign data as the unified
no-ambient detected-Klein endpoint, when virtual class equality has also been
upgraded to an explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData
        Cover G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.anticommuting
      (KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
        D.kleinHom D.homTensor.physicalLift
        (KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
          D.kleinHom D.homTensor.physicalLift
          D.physical_central_sign_on_klein))

end KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData

namespace KleinDetectedCompatibleAmbientCentralExtensionSignReductionData

/--
View compatible ambient central-extension sign data as the unified no-ambient
detected-Klein endpoint, when virtual class equality has also been upgraded to
an explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedCompatibleAmbientCentralExtensionSignReductionData
        Cover G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.of_centralExtension_sign
      D.kleinHom D.homTensor.physicalLift D.homTensor.nonzero
      D.physical_central_sign_on_klein

end KleinDetectedCompatibleAmbientCentralExtensionSignReductionData

namespace KleinDetectedAmbientCentralExtensionTranslatedSignReductionData

/--
View translated ambient central-extension sign data as the unified no-ambient
detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedAmbientCentralExtensionTranslatedSignReductionData
        Cover G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := D.virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.of_centralExtension_sign
      D.kleinHom D.homTensor.physicalLift D.homTensor.nonzero
      D.physical_central_sign_on_klein

end KleinDetectedAmbientCentralExtensionTranslatedSignReductionData

namespace CentralExtensionFullLSMReductionData

/--
View the classful central-extension full endpoint as the unified no-ambient
detected-Klein endpoint, when the virtual-class translation hypothesis has
also been upgraded to an explicit linear conjugacy of virtual projective
representations.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : CentralExtensionFullLSMReductionData Cover G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.of_centralExtension_sign
      D.kleinHom D.homTensor.physicalLift D.homTensor.nonzero
      D.spinHalfClassifier.central_sign

end CentralExtensionFullLSMReductionData

namespace CentralExtensionTranslatedFullLSMReductionData

/--
View the translated classful central-extension endpoint as the unified
no-ambient detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : CentralExtensionTranslatedFullLSMReductionData Cover G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR :=
  D.toCentralExtensionFullLSMReductionData
    |>.toDetectedKleinFullNoAmbientLSMReductionData D.virtualTranslation

end CentralExtensionTranslatedFullLSMReductionData

namespace CentralExtensionClassifiedMPSReductionData

/--
View the classified central-extension endpoint as the unified no-ambient
detected-Klein endpoint, when virtual class equality has also been upgraded to
an explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : CentralExtensionClassifiedMPSReductionData Cover G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.of_centralExtension_sign
      D.kleinHom D.homTensor.physicalLift D.homTensor.nonzero
      D.spinHalfClassifier.central_sign

end CentralExtensionClassifiedMPSReductionData

namespace QuaternionSubcoverFullLSMReductionData

/--
View classful quaternion-subcover full data as the unified no-ambient
detected-Klein endpoint, when virtual class equality has also been upgraded to
an explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : QuaternionSubcoverFullLSMReductionData Cover G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.of_centralExtension_sign
      D.kleinHom D.homTensor.physicalLift D.homTensor.nonzero
      D.quaternion_subcover.toKleinCentralExtensionSignWitness

end QuaternionSubcoverFullLSMReductionData

namespace QuaternionSubcoverTranslatedFullLSMReductionData

/--
View translated classful quaternion-subcover data as the unified no-ambient
detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : QuaternionSubcoverTranslatedFullLSMReductionData Cover G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR :=
  D.toQuaternionSubcoverFullLSMReductionData
    |>.toDetectedKleinFullNoAmbientLSMReductionData D.virtualTranslation

end QuaternionSubcoverTranslatedFullLSMReductionData

namespace QuaternionSubcoverDetectedTranslatedFullLSMReductionData

/--
View detected translated quaternion-subcover data as the unified no-ambient
detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      QuaternionSubcoverDetectedTranslatedFullLSMReductionData
        Cover G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := D.virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.of_centralExtension_sign
      D.kleinHom D.homTensor.physicalLift D.homTensor.nonzero
      D.quaternion_subcover.toKleinCentralExtensionSignWitness

end QuaternionSubcoverDetectedTranslatedFullLSMReductionData

namespace QuaternionKleinFullLSMReductionData

/--
View finite-Klein quaternion-subcover full data as the unified no-ambient
endpoint, when virtual class equality has also been upgraded to an explicit
linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : QuaternionKleinFullLSMReductionData Cover VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.homTensor.virtualLeftRep
        D.homTensor.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData KleinFour VL VR :=
  D.toQuaternionSubcoverFullLSMReductionData
    |>.toDetectedKleinFullNoAmbientLSMReductionData virtualTranslation

end QuaternionKleinFullLSMReductionData

namespace QuaternionKleinLiftFullLSMReductionData

/--
View concrete quaternion-cover finite-Klein full data as the unified
no-ambient endpoint, when virtual class equality has also been upgraded to an
explicit linear conjugacy.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : QuaternionKleinLiftFullLSMReductionData VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep) :
    DetectedKleinFullNoAmbientLSMReductionData KleinFour VL VR :=
  D.toQuaternionKleinFullLSMReductionData
    |>.toDetectedKleinFullNoAmbientLSMReductionData virtualTranslation

end QuaternionKleinLiftFullLSMReductionData

namespace KleinDetectedRepCommutatorRestrictedReductionData

/--
View the explicit commutator-sign no-ambient data as the unified top-level
no-ambient detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : KleinDetectedRepCommutatorRestrictedReductionData G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor
  virtualTranslation := D.virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.commutator
      D.physical_commutator_on_klein

end KleinDetectedRepCommutatorRestrictedReductionData

namespace KleinDetectedRepAnticommutingRestrictedReductionData

/--
View the explicit anticommuting-representatives no-ambient data as the unified
top-level no-ambient detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : KleinDetectedRepAnticommutingRestrictedReductionData G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor
  virtualTranslation := D.virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.anticommuting
      D.physical_anticommuting_on_klein

end KleinDetectedRepAnticommutingRestrictedReductionData

namespace KleinDetectedRepCocycleRestrictedReductionData

/--
View the explicit projective-cocycle-table no-ambient data as the unified
top-level no-ambient detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : KleinDetectedRepCocycleRestrictedReductionData G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor
  virtualTranslation := D.virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.cocycle
      D.physical_cocycle_on_klein

end KleinDetectedRepCocycleRestrictedReductionData

namespace KleinDetectedRepMultiplierCocycleRestrictedReductionData

/--
View the explicit multiplier-cocycle-table no-ambient data as the unified
top-level no-ambient detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : KleinDetectedRepMultiplierCocycleRestrictedReductionData G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor
  virtualTranslation := D.virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.multiplierCocycle
      D.physical_multiplier_cocycle_on_klein

end KleinDetectedRepMultiplierCocycleRestrictedReductionData

namespace KleinDetectedAmbientCentralExtensionRestrictedSignReductionData

/--
View central-extension sign data as the unified top-level no-ambient
detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D :
      KleinDetectedAmbientCentralExtensionRestrictedSignReductionData
        Cover G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := D.virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.of_centralExtension_sign
      D.kleinHom D.homTensor.physicalLift D.homTensor.nonzero
      D.physical_central_sign_on_klein

end KleinDetectedAmbientCentralExtensionRestrictedSignReductionData

namespace QuaternionSubcoverRestrictedTranslatedFullLSMReductionData

/--
View quaternion-subcover no-ambient data as the unified top-level no-ambient
detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
      Cover G VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData G VL VR where
  kleinHom := D.kleinHom
  homTensor :=
    D.homTensor.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      |>.toHomMPSTensorRepCovarianceNoAmbientClass
  virtualTranslation := D.virtualTranslation
  physicalSpinHalf :=
    KleinPhysicalSpinHalfDetector.of_centralExtension_sign
      D.kleinHom D.homTensor.physicalLift D.homTensor.nonzero
      D.quaternion_subcover.toKleinCentralExtensionSignWitness

end QuaternionSubcoverRestrictedTranslatedFullLSMReductionData

namespace QuaternionKleinTranslatedFullLSMReductionData

/--
View translated finite-Klein quaternion-subcover data as the unified top-level
no-ambient detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {Cover : Type*} [Group Cover]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : QuaternionKleinTranslatedFullLSMReductionData Cover VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData KleinFour VL VR :=
  D.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    |>.toDetectedKleinFullNoAmbientLSMReductionData

end QuaternionKleinTranslatedFullLSMReductionData

namespace QuaternionKleinLiftTranslatedFullLSMReductionData

/--
View translated concrete quaternion-cover finite-Klein data as the unified
top-level no-ambient detected-Klein endpoint.
-/
noncomputable def toDetectedKleinFullNoAmbientLSMReductionData
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (D : QuaternionKleinLiftTranslatedFullLSMReductionData VL VR) :
    DetectedKleinFullNoAmbientLSMReductionData KleinFour VL VR :=
  D.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    |>.toDetectedKleinFullNoAmbientLSMReductionData

end QuaternionKleinLiftTranslatedFullLSMReductionData

end LSM
