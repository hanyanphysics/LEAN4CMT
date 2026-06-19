import LSM.MPS.CentralExtensionLift
import LSM.MPS.VirtualTranslationClass

/-!
# Full central-extension LSM reduction interface

This file names the current strongest formal endpoint of the MPS route after
excluding the analytic ground-state-to-MPS chain.

The external inputs are the Hom-space tensor covariance already packaged with
central-extension physical symmetry data, the translation equality of virtual
multiplier classes, and the central-extension spin-half classifier package.
Once those inputs are supplied, the existing central-extension MPS theorem gives
the contradiction.
-/

namespace LSM

universe uCover uG uVL uVR

/--
Top-level reduced data for the current central-extension MPS LSM endpoint.

This is a thin final interface over `CentralExtensionClassifiedMPSReductionData`.
It keeps the remaining external tasks explicit:

* produce Hom-space MPS tensor covariance from the physical tensor equation;
* prove translation equality of the left and right virtual classes;
* construct the ambient central-extension spin-half classifier.
-/
structure CentralExtensionFullLSMReductionData
    (Cover : Type uCover) [Group Cover]
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  homTensor :
    HomMPSTensorCentralExtensionPhysicalCovariance Cover G VL VR
      Z2ProjectiveClass
  translation_virtual_class :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.toMultiplier
  spinHalfClassifier :
    CentralExtensionSpinHalfClassifierData kleinHom homTensor.physicalLift

namespace CentralExtensionFullLSMReductionData

/--
Forget the final-interface name and use the already-proved classified
central-extension MPS reduction package.
-/
noncomputable def toCentralExtensionClassifiedMPSReductionData
    {Cover : Type uCover} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : CentralExtensionFullLSMReductionData Cover G VL VR) :
    CentralExtensionClassifiedMPSReductionData Cover G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor
  translation_virtual_class := D.translation_virtual_class
  spinHalfClassifier := D.spinHalfClassifier

end CentralExtensionFullLSMReductionData

/--
The current full central-extension reduced LSM endpoint is contradictory.
-/
theorem central_extension_full_lsm_contradiction_of_reduction
    {Cover : Type uCover} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : CentralExtensionFullLSMReductionData Cover G VL VR) :
    False :=
  central_extension_classified_mps_lsm_contradiction_of_reduction
    D.toCentralExtensionClassifiedMPSReductionData

/--
No complete central-extension full reduced LSM data can exist.
-/
theorem no_central_extension_full_lsm_reduction_data
    {Cover : Type uCover} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty (CentralExtensionFullLSMReductionData Cover G VL VR) := by
  rintro ⟨D⟩
  exact central_extension_full_lsm_contradiction_of_reduction D

/--
Top-level central-extension reduced data where translation of virtual classes
is supplied by an explicit linear conjugacy of the left and right virtual
projective representations.
-/
structure CentralExtensionTranslatedFullLSMReductionData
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
  spinHalfClassifier :
    CentralExtensionSpinHalfClassifierData kleinHom homTensor.physicalLift

namespace CentralExtensionTranslatedFullLSMReductionData

/--
Forget the explicit virtual translation and use the existing full
central-extension endpoint, deriving virtual class equality from conjugacy.
-/
noncomputable def toCentralExtensionFullLSMReductionData
    {Cover : Type uCover} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : CentralExtensionTranslatedFullLSMReductionData Cover G VL VR) :
    CentralExtensionFullLSMReductionData Cover G VL VR where
  kleinHom := D.kleinHom
  homTensor := D.homTensor
  translation_virtual_class := D.virtualTranslation.multiplierClass_eq
  spinHalfClassifier := D.spinHalfClassifier

end CentralExtensionTranslatedFullLSMReductionData

/--
The central-extension full endpoint is contradictory when virtual translation
is supplied by explicit linear conjugacy.
-/
theorem central_extension_translated_full_lsm_contradiction_of_reduction
    {Cover : Type uCover} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : CentralExtensionTranslatedFullLSMReductionData Cover G VL VR) :
    False :=
  central_extension_full_lsm_contradiction_of_reduction
    D.toCentralExtensionFullLSMReductionData

/--
No complete translated central-extension full reduced LSM data can exist.
-/
theorem no_central_extension_translated_full_lsm_reduction_data
    {Cover : Type uCover} [Group Cover]
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (CentralExtensionTranslatedFullLSMReductionData Cover G VL VR) := by
  rintro ⟨D⟩
  exact central_extension_translated_full_lsm_contradiction_of_reduction D

end LSM
