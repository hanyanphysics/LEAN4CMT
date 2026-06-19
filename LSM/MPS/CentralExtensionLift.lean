import LSM.MPS.LinearLiftKleinBridge

/-!
# Central-extension input for linear-lift projective representations

This file packages the algebraic part of a central-extension/double-cover
construction.  A cover projection with a chosen section gives a section defect
`sec g * sec h * (sec (g*h))⁻¹`; if a linear representation sends each defect
to scalar multiplication, then the existing `LinearLiftProjectiveData`
construction supplies a projective representation of the base group.

The module also connects this central-extension presentation to the finite
Klein/MPS central-sign bridge.  It does not prove a concrete `SO(3)`/`SU(2)`
covering theorem or continuous-group cohomology classifier.
-/

namespace LSM

universe uCover uG uH uVL uVR uC

/--
Data for constructing a projective representation from a linear representation
of a cover and a section of the base group.

The section is not assumed to be a homomorphism.  Its multiplication defect is
computed from the cover group, and `defect_scalar` records that the linear lift
sends that defect to scalar multiplication by `factorCocycle`.
-/
structure CentralExtensionLinearLiftData
    (Cover : Type uCover) (G : Type uG) [Group Cover] [Group G]
    (H : Type uH) [AddCommGroup H] [Module ℂ H] where
  projection : Cover →* G
  sec : G → Cover
  sec_projection : ∀ g : G, projection (sec g) = g
  lift : Cover → H ≃ₗ[ℂ] H
  lift_mul :
    ∀ a b : Cover,
      (lift a).toLinearMap.comp (lift b).toLinearMap =
        (lift (a * b)).toLinearMap
  factorCocycle : G → G → ℂˣ
  defect_scalar :
    ∀ g h : G,
      (lift (sec g * sec h * (sec (g * h))⁻¹)).toLinearMap =
        (factorCocycle g h : ℂ) • LinearMap.id

namespace CentralExtensionLinearLiftData

variable {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
variable {H : Type uH} [AddCommGroup H] [Module ℂ H]

/-- The section multiplication defect in the cover. -/
def sectionDefect (D : CentralExtensionLinearLiftData Cover G H)
    (g h : G) : Cover :=
  D.sec g * D.sec h * (D.sec (g * h))⁻¹

/-- The section defect projects to the identity in the base group. -/
theorem projection_sectionDefect
    (D : CentralExtensionLinearLiftData Cover G H) (g h : G) :
    D.projection (D.sectionDefect g h) = 1 := by
  simp [sectionDefect, D.sec_projection]

/--
Convert central-extension data into the lower-level linear-lift projective data.
-/
noncomputable def toLinearLiftProjectiveData
    (D : CentralExtensionLinearLiftData Cover G H) :
    LinearLiftProjectiveData Cover G H where
  lift := D.lift
  lift_mul := D.lift_mul
  sec := D.sec
  mulDefect := D.sectionDefect
  factorCocycle := D.factorCocycle
  sec_mul := by
    intro g h
    simp [sectionDefect, mul_assoc]
  defect_scalar := D.defect_scalar

/-- The projective representation induced by the central-extension data. -/
noncomputable def toProjectiveRep
    (D : CentralExtensionLinearLiftData Cover G H) : ProjectiveRep G H :=
  D.toLinearLiftProjectiveData.toProjectiveRep

@[simp]
theorem toProjectiveRep_rho
    (D : CentralExtensionLinearLiftData Cover G H) (g : G) :
    D.toProjectiveRep.ρ g = D.lift (D.sec g) :=
  rfl

@[simp]
theorem toProjectiveRep_cocycle
    (D : CentralExtensionLinearLiftData Cover G H) (g h : G) :
    D.toProjectiveRep.cocycle g h = D.factorCocycle g h :=
  rfl

end CentralExtensionLinearLiftData

/--
Cover-level central-sign witness written against central-extension lift data.
-/
structure KleinCentralExtensionSignWitness
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G)
    (D : CentralExtensionLinearLiftData Cover G H) where
  sign : Cover
  sign_commutator :
    D.sec (φ KleinFour.z) * D.sec (φ KleinFour.x) =
      sign * (D.sec (φ KleinFour.x) * D.sec (φ KleinFour.z))
  sign_linear :
    (D.lift sign).toLinearMap = (-1 : ℂ) • LinearMap.id

namespace KleinCentralExtensionSignWitness

/-- Convert central-extension sign data into the existing linear-lift sign data. -/
noncomputable def toLinearLiftCentralSignWitness
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G)
    (D : CentralExtensionLinearLiftData Cover G H)
    (W : KleinCentralExtensionSignWitness φ D) :
    KleinLinearLiftCentralSignWitness φ D.toLinearLiftProjectiveData where
  sign := W.sign
  sign_commutator := W.sign_commutator
  sign_linear := W.sign_linear

end KleinCentralExtensionSignWitness

/--
Central-extension finite-Klein sign data detects the ambient spin-half class for
the induced projective representation.
-/
theorem centralExtension_projectiveRep_ambient_class_eq_spinHalf_of_klein_sign
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D : CentralExtensionLinearLiftData Cover G H) {v : H} (hv : v ≠ 0)
    (W : KleinCentralExtensionSignWitness φ D) :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        (D.toProjectiveRep.toMultiplierOfNonzero hv) =
      Z2ProjectiveClass.spinHalf := by
  have hanti_lift :
      KleinLinearLiftRepresentativesAnticommute φ
          D.toLinearLiftProjectiveData :=
    KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
      φ D.toLinearLiftProjectiveData
      (KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness φ D W)
  have hanti_projective :
      KleinProjectiveRepresentativesAnticommute φ D.toProjectiveRep := by
    change
      KleinProjectiveRepresentativesAnticommute φ
        D.toLinearLiftProjectiveData.toProjectiveRep
    exact
      KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
        φ D.toLinearLiftProjectiveData hanti_lift
  exact
    projectiveRep_ambient_class_eq_spinHalf_of_klein_anticommute
      φ D.toProjectiveRep hv hanti_projective

/--
Central-extension finite-Klein sign data rules out a trivial ambient class for
the induced projective representation.
-/
theorem centralExtension_projectiveRep_no_trivial_ambient_class_of_klein_sign
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D : CentralExtensionLinearLiftData Cover G H) {v : H} (hv : v ≠ 0)
    (htrivial :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          (D.toProjectiveRep.toMultiplierOfNonzero hv) = 0)
    (W : KleinCentralExtensionSignWitness φ D) :
    False := by
  have hspin :=
    centralExtension_projectiveRep_ambient_class_eq_spinHalf_of_klein_sign
      φ D hv W
  exact Z2ProjectiveClass.spinHalf_ne_zero (hspin.symm.trans htrivial)

/--
Nontrivial-carrier version of the central-extension ambient spin-half detector.
-/
theorem centralExtension_ambient_class_eq_spinHalf_of_klein_sign
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H] [Nontrivial H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D : CentralExtensionLinearLiftData Cover G H)
    (W : KleinCentralExtensionSignWitness φ D) :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        D.toProjectiveRep.toMultiplier =
      Z2ProjectiveClass.spinHalf := by
  exact
    centralExtension_projectiveRep_ambient_class_eq_spinHalf_of_klein_sign
      φ D (Classical.choose_spec (exists_ne (0 : H))) W

/--
A nontrivial-carrier central-extension projective representation with finite
Klein central-sign data cannot have trivial ambient class.
-/
theorem centralExtension_no_trivial_ambient_class_of_klein_sign
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H] [Nontrivial H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D : CentralExtensionLinearLiftData Cover G H)
    (htrivial :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.toProjectiveRep.toMultiplier = 0)
    (W : KleinCentralExtensionSignWitness φ D) :
    False := by
  have hspin :=
    centralExtension_ambient_class_eq_spinHalf_of_klein_sign φ D W
  exact Z2ProjectiveClass.spinHalf_ne_zero (hspin.symm.trans htrivial)

/--
Reusable package for the external spin-half central-extension classifier input.

It records exactly the two facts needed by the current algebraic route:
projective class maps are compatible with restriction to the detected Klein
subgroup, and the restricted cover representatives carry the central sign.
-/
structure CentralExtensionSpinHalfClassifierData
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    (D : CentralExtensionLinearLiftData Cover G H) where
  class_pullback_compatible :
    ProjectiveMultiplierClassPullbackCompatible
      (Class := Z2ProjectiveClass) φ
  central_sign : KleinCentralExtensionSignWitness φ D

namespace CentralExtensionSpinHalfClassifierData

/--
The packaged classifier data detects the ambient spin-half class for an induced
projective representation, using an explicit nonzero carrier vector.
-/
theorem projectiveRep_ambient_class_eq_spinHalf
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    {φ : KleinFour →* G} {D : CentralExtensionLinearLiftData Cover G H}
    (C : CentralExtensionSpinHalfClassifierData φ D)
    {v : H} (hv : v ≠ 0) :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        (D.toProjectiveRep.toMultiplierOfNonzero hv) =
      Z2ProjectiveClass.spinHalf := by
  letI := C.class_pullback_compatible
  exact
    centralExtension_projectiveRep_ambient_class_eq_spinHalf_of_klein_sign
      φ D hv C.central_sign

/--
The packaged classifier data rules out a trivial ambient class for the induced
projective representation, using an explicit nonzero carrier vector.
-/
theorem projectiveRep_no_trivial_ambient_class
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    {φ : KleinFour →* G} {D : CentralExtensionLinearLiftData Cover G H}
    (C : CentralExtensionSpinHalfClassifierData φ D)
    {v : H} (hv : v ≠ 0)
    (htrivial :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          (D.toProjectiveRep.toMultiplierOfNonzero hv) = 0) :
    False := by
  letI := C.class_pullback_compatible
  exact
    centralExtension_projectiveRep_no_trivial_ambient_class_of_klein_sign
      φ D hv htrivial C.central_sign

/--
Nontrivial-carrier version of the packaged ambient spin-half detector.
-/
theorem ambient_class_eq_spinHalf
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H] [Nontrivial H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    {φ : KleinFour →* G} {D : CentralExtensionLinearLiftData Cover G H}
    (C : CentralExtensionSpinHalfClassifierData φ D) :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        D.toProjectiveRep.toMultiplier =
      Z2ProjectiveClass.spinHalf := by
  letI := C.class_pullback_compatible
  exact centralExtension_ambient_class_eq_spinHalf_of_klein_sign
    φ D C.central_sign

/--
The packaged classifier data rules out a trivial ambient class on a nontrivial
carrier module.
-/
theorem no_trivial_ambient_class
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type uH} [AddCommGroup H] [Module ℂ H] [Nontrivial H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    {φ : KleinFour →* G} {D : CentralExtensionLinearLiftData Cover G H}
    (C : CentralExtensionSpinHalfClassifierData φ D)
    (htrivial :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.toProjectiveRep.toMultiplier = 0) :
    False := by
  letI := C.class_pullback_compatible
  exact centralExtension_no_trivial_ambient_class_of_klein_sign
    φ D htrivial C.central_sign

end CentralExtensionSpinHalfClassifierData

variable {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]

/--
Hom-space MPS covariance where the physical Hom-space symmetry is supplied by
central-extension lift data.
-/
structure HomMPSTensorCentralExtensionPhysicalCovariance
    (Cover : Type uCover) (G : Type uG) [Group Cover] [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (Class : Type uC) [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class] where
  physicalLift : CentralExtensionLinearLiftData Cover G (VR →ₗ[ℂ] VL)
  virtualLeftRep : ProjectiveRep G VL
  virtualRightRep : ProjectiveRep G VR
  tensor : VR →ₗ[ℂ] VL
  nonzero : tensor ≠ 0
  covariance_pointwise :
    ∀ g v, physicalLift.toProjectiveRep.ρ g tensor v =
      virtualLeftRep.ρ g (tensor ((virtualRightRep.ρ g).symm v))
  coherent_covariance_pointwise :
    ∀ g h v, physicalLift.toProjectiveRep.ρ g
        (physicalLift.toProjectiveRep.ρ h tensor) v =
      virtualLeftRep.ρ g
        (virtualLeftRep.ρ h
          (tensor ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v))))

namespace HomMPSTensorCentralExtensionPhysicalCovariance

/--
Forget the central-extension presentation and use the induced lower-level
linear-lift Hom tensor bridge.
-/
noncomputable def toHomMPSTensorLinearLiftPhysicalCovariance
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D :
      HomMPSTensorCentralExtensionPhysicalCovariance Cover G VL VR Class) :
    HomMPSTensorLinearLiftPhysicalCovariance Cover G VL VR Class where
  physicalLift := D.physicalLift.toLinearLiftProjectiveData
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

end HomMPSTensorCentralExtensionPhysicalCovariance

/--
Ambient-group MPS contradiction from central-extension physical data and a
cover-level central-sign witness on a restricted Klein subgroup.
-/
theorem hom_mps_tensor_central_extension_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D :
      HomMPSTensorCentralExtensionPhysicalCovariance Cover G VL VR
        Z2ProjectiveClass)
    (hvirtual_ambient :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.toMultiplier =
        projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightRep.toMultiplier)
    (hphysical_central_sign :
      KleinCentralExtensionSignWitness φ D.physicalLift) :
    False := by
  exact
    hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
      φ D.toHomMPSTensorLinearLiftPhysicalCovariance hvirtual_ambient
      (KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness
        φ D.physicalLift hphysical_central_sign)

/--
Ambient-group MPS contradiction from central-extension physical data and
explicit virtual translation, detected after restriction to the Klein subgroup.

This route avoids assuming ambient pullback compatibility of the class map: the
contradiction is obtained from the restricted finite Klein classifier.
-/
theorem hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    (D :
      HomMPSTensorCentralExtensionPhysicalCovariance Cover G VL VR
        Z2ProjectiveClass)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical_central_sign :
      KleinCentralExtensionSignWitness φ D.physicalLift) :
    False :=
  hom_mps_tensor_linear_lift_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
    φ D.toHomMPSTensorLinearLiftPhysicalCovariance virtualTranslation
    (KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness
      φ D.physicalLift hphysical_central_sign)

/--
Completed ambient MPS reduction data where the physical spin-half input is
supplied by central-extension lift data and a cover-level central sign.
-/
structure KleinDetectedCompatibleAmbientCentralExtensionSignReductionData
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
  physical_central_sign_on_klein :
    KleinCentralExtensionSignWitness kleinHom homTensor.physicalLift

/--
Any completed compatible ambient central-extension reduced data with the
finite-Klein central-sign spin-half witness is contradictory.
-/
theorem klein_detected_compatible_ambient_central_extension_sign_lsm_contradiction_of_reduction
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedCompatibleAmbientCentralExtensionSignReductionData
        Cover G VL VR) :
    False := by
  letI := D.class_pullback_compatible
  exact
    hom_mps_tensor_central_extension_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
      D.kleinHom D.homTensor D.translation_virtual_class
      D.physical_central_sign_on_klein

/--
No completed compatible ambient central-extension reduced data can exist under
the finite-Klein central-sign spin-half detector hypotheses.
-/
theorem no_klein_detected_compatible_ambient_central_extension_sign_reduction_data
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (KleinDetectedCompatibleAmbientCentralExtensionSignReductionData
        Cover G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_compatible_ambient_central_extension_sign_lsm_contradiction_of_reduction
      D

/--
Ambient central-extension sign reduction data where virtual translation is
explicit and the contradiction is detected on the restricted Klein subgroup.

No ambient pullback-compatibility theorem is required for this restricted
detected contradiction.
-/
structure KleinDetectedAmbientCentralExtensionTranslatedSignReductionData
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
  physical_central_sign_on_klein :
    KleinCentralExtensionSignWitness kleinHom homTensor.physicalLift

/--
Any completed ambient central-extension sign data with explicit virtual
translation is contradictory after restriction to the detected Klein subgroup.
-/
theorem klein_detected_ambient_central_extension_translated_sign_lsm_contradiction_of_reduction
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedAmbientCentralExtensionTranslatedSignReductionData
        Cover G VL VR) :
    False :=
  hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
    D.kleinHom D.homTensor D.virtualTranslation
    D.physical_central_sign_on_klein

/--
No completed ambient central-extension sign data with explicit virtual
translation can exist.
-/
theorem no_klein_detected_ambient_central_extension_translated_sign_reduction_data
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (KleinDetectedAmbientCentralExtensionTranslatedSignReductionData
        Cover G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_ambient_central_extension_translated_sign_lsm_contradiction_of_reduction
      D

/--
Completed MPS reduction data where the external ambient spin-half classifier is
packaged as `CentralExtensionSpinHalfClassifierData`.
-/
structure CentralExtensionClassifiedMPSReductionData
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

/--
Any completed MPS reduction data with packaged central-extension spin-half
classifier input is contradictory.
-/
theorem central_extension_classified_mps_lsm_contradiction_of_reduction
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : CentralExtensionClassifiedMPSReductionData Cover G VL VR) :
    False := by
  letI := D.spinHalfClassifier.class_pullback_compatible
  exact
    hom_mps_tensor_central_extension_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
      D.kleinHom D.homTensor D.translation_virtual_class
      D.spinHalfClassifier.central_sign

/--
No completed MPS reduction data can exist once the central-extension spin-half
classifier input is packaged.
-/
theorem no_central_extension_classified_mps_reduction_data
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (CentralExtensionClassifiedMPSReductionData Cover G VL VR) := by
  rintro ⟨D⟩
  exact central_extension_classified_mps_lsm_contradiction_of_reduction D

end LSM
