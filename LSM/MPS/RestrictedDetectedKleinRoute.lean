import LSM.MPS.QuaternionSubcoverBridge

/-!
# Restricted detected Klein route without ambient class data

This file strengthens the detected finite-Klein MPS route.  The previous
ambient endpoints required a `ProjectiveMultiplierClassGroup` instance for the
full symmetry group `G`, even when the contradiction was detected only after
restriction to a `KleinFour` subgroup.  Here the Hom tensor data is kept at the
raw projective-representation level over `G`, and the projective class map is
used only after pullback to the restricted group.

The still-external physics input is unchanged: this module does not derive MPS
tensor covariance from a unique gapped ground state.  It only removes an
unnecessary ambient cohomology/classifier assumption from the already-formal
finite-Klein contradiction route.
-/

namespace LSM

universe uK uG uCover uVL uVR

variable {K : Type uK} [Group K]
variable {G : Type uG} [Group G]
variable {Cover : Type uCover} [Group Cover]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]

/--
Pointwise Hom-space covariance data where the ambient group carries only raw
projective representations.  No projective-class classifier is assumed for the
ambient group.
-/
structure HomMPSTensorRepCovarianceNoAmbientClass
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL)
  virtualLeftRep : ProjectiveRep G VL
  virtualRightRep : ProjectiveRep G VR
  tensor : VR →ₗ[ℂ] VL
  nonzero : tensor ≠ 0
  covariance_pointwise :
    ∀ g v, physicalRep.ρ g tensor v =
      virtualLeftRep.ρ g (tensor ((virtualRightRep.ρ g).symm v))
  coherent_covariance_pointwise :
    ∀ g h v, physicalRep.ρ g (physicalRep.ρ h tensor) v =
      virtualLeftRep.ρ g
        (virtualLeftRep.ρ h
          (tensor ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v))))

namespace HomMPSTensorRepCovarianceNoAmbientClass

/--
The Hom tensor covariance equation identifies the physical projective cocycle
with the left virtual cocycle times the inverse right virtual cocycle.
-/
theorem physicalRep_cocycle_eq_virtual_mulInv
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR) :
    D.physicalRep.cocycle =
      (D.virtualLeftRep.toMultiplier.mulInv D.virtualRightRep.toMultiplier).cocycle := by
  have hcov :
      ∀ g, D.physicalRep.ρ g D.tensor =
        (homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep).ρ g
          D.tensor := by
    intro g
    ext v
    simpa [homVirtualProjectiveRep, homConjugationLinearEquiv,
      LinearMap.comp_apply] using D.covariance_pointwise g v
  have hcoherent :
      ∀ g h, D.physicalRep.ρ g (D.physicalRep.ρ h D.tensor) =
        (homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep).ρ g
          ((homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep).ρ h
            D.tensor) := by
    intro g h
    ext v
    simpa [homVirtualProjectiveRep, homConjugationLinearEquiv,
      LinearMap.comp_apply] using D.coherent_covariance_pointwise g h v
  have hmatch :=
    projective_cocycle_eq_of_common_action_on_nonzero_vector
      D.physicalRep
      (homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep)
      D.nonzero hcov hcoherent
  funext g h
  calc
    D.physicalRep.cocycle g h
        = (homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep).cocycle g h :=
            hmatch g h
    _ = D.virtualLeftRep.cocycle g h * (D.virtualRightRep.cocycle g h)⁻¹ := rfl
    _ =
        (D.virtualLeftRep.toMultiplier.mulInv D.virtualRightRep.toMultiplier).cocycle
          g h := rfl

/--
After restriction, the physical multiplier extracted from the nonzero tensor is
the left restricted virtual multiplier times the inverse right restricted
virtual multiplier.
-/
theorem physicalPullback_cocycle_eq_virtual_mulInv
    (φ : K →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR) :
    ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ).cocycle =
      ((D.virtualLeftRep.toMultiplier.pullback φ).mulInv
        (D.virtualRightRep.toMultiplier.pullback φ)).cocycle := by
  funext k l
  simpa [ProjectiveMultiplier.pullback] using
    congrFun (congrFun D.physicalRep_cocycle_eq_virtual_mulInv (φ k)) (φ l)

end HomMPSTensorRepCovarianceNoAmbientClass

/--
Restricted virtual translation makes the restricted physical Hom tensor class
trivial, without requiring any projective-class map on the ambient group.
-/
theorem hom_mps_tensor_rep_pullback_trivial_physical_class_no_ambient_class
    [ProjectiveMultiplierClassGroup K Z2ProjectiveClass]
    (φ : K →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep) :
    projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
        ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) = 0 := by
  calc
    projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
        ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
      projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
        ((D.virtualLeftRep.toMultiplier.pullback φ).mulInv
          (D.virtualRightRep.toMultiplier.pullback φ)) := by
          exact projectiveMultiplierClass_congr
            (D.physicalPullback_cocycle_eq_virtual_mulInv φ)
    _ =
        projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
            (D.virtualLeftRep.toMultiplier.pullback φ) -
          projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
            (D.virtualRightRep.toMultiplier.pullback φ) :=
        projectiveMultiplierClass_mul_inv
          (G := K) (Class := Z2ProjectiveClass)
          (D.virtualLeftRep.toMultiplier.pullback φ)
          (D.virtualRightRep.toMultiplier.pullback φ)
    _ = 0 := by
      rw [virtualTranslation.pullback_multiplierClass_eq
        (Class := Z2ProjectiveClass) φ, projectiveClass_sub_self]

/--
Subgroup-detected spin-half contradiction for Hom tensor covariance, using
only the restricted group's projective-class map.
-/
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
    [ProjectiveMultiplierClassGroup K Z2ProjectiveClass]
    (φ : K →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical :
      projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
          ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
        Z2ProjectiveClass.spinHalf) :
    False := by
  have hphys_zero :=
    hom_mps_tensor_rep_pullback_trivial_physical_class_no_ambient_class
      φ D virtualTranslation
  exact Z2ProjectiveClass.spinHalf_ne_zero (hphysical.symm.trans hphys_zero)

/--
No-ambient representation-level MPS contradiction using the restricted Klein
commutator sign as the physical spin-half detector.
-/
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_commutator_no_ambient_class
    (φ : KleinFour →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hcomm :
      kleinMultiplierCommutator
          ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
        (-1 : ℂˣ)) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
    φ D virtualTranslation
    (projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_commutator
      φ D.physicalRep D.nonzero hcomm)

/--
No-ambient representation-level MPS contradiction from anticommuting restricted
Klein projective representatives.
-/
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_anticommute_no_ambient_class
    (φ : KleinFour →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hanti : KleinProjectiveRepresentativesAnticommute φ D.physicalRep) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
    φ D virtualTranslation
    (projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
      φ D.physicalRep D.nonzero hanti)

/--
No-ambient representation-level MPS contradiction using equality of the
restricted projective-representation cocycle with the concrete Pauli/Klein
cocycle table as the physical spin-half detector.
-/
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_cocycle_no_ambient_class
    (φ : KleinFour →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical_cocycle :
      (D.physicalRep.pullback φ).cocycle =
        spinHalfKleinProjectiveRep.cocycle) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
    φ D virtualTranslation
    (projectiveRep_klein_pullback_class_eq_spinHalf_of_cocycle
      φ D.physicalRep D.nonzero hphysical_cocycle)

/--
No-ambient representation-level MPS contradiction using equality of the
restricted extracted projective multiplier with the concrete Pauli/Klein
multiplier table as the physical spin-half detector.
-/
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_multiplier_cocycle_no_ambient_class
    (φ : KleinFour →* G)
    (D : HomMPSTensorRepCovarianceNoAmbientClass G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical_multiplier_cocycle :
      ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ).cocycle =
        spinHalfKleinMultiplier.cocycle) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
    φ D virtualTranslation
    (by
      calc
        projectiveMultiplierClass (G := KleinFour)
            (Class := Z2ProjectiveClass)
            ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
          projectiveMultiplierClass (G := KleinFour)
            (Class := Z2ProjectiveClass)
            spinHalfKleinMultiplier := by
              exact projectiveMultiplierClass_congr
                hphysical_multiplier_cocycle
        _ = Z2ProjectiveClass.spinHalf :=
              spinHalfKlein_projectiveMultiplierClass_concrete)

/--
No-ambient restricted representation-level reduction data where the physical
spin-half input is a Klein commutator sign for the extracted physical
multiplier.
-/
structure KleinDetectedRepCommutatorRestrictedReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  kleinHom : KleinFour →* G
  homTensor : HomMPSTensorRepCovarianceNoAmbientClass G VL VR
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  physical_commutator_on_klein :
    kleinMultiplierCommutator
        ((homTensor.physicalRep.toMultiplierOfNonzero homTensor.nonzero).pullback
          kleinHom) =
      (-1 : ℂˣ)

/--
Any completed no-ambient restricted representation-level commutator data is
contradictory.
-/
theorem klein_detected_rep_commutator_restricted_lsm_contradiction_of_reduction
    (D : KleinDetectedRepCommutatorRestrictedReductionData G VL VR) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_commutator_no_ambient_class
    D.kleinHom D.homTensor D.virtualTranslation
    D.physical_commutator_on_klein

/--
No completed no-ambient restricted representation-level commutator data can
exist.
-/
theorem no_klein_detected_rep_commutator_restricted_reduction_data :
    ¬ Nonempty (KleinDetectedRepCommutatorRestrictedReductionData G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_rep_commutator_restricted_lsm_contradiction_of_reduction D

/--
No-ambient restricted representation-level reduction data where the physical
spin-half input is anticommutation of the restricted Klein projective
representatives.
-/
structure KleinDetectedRepAnticommutingRestrictedReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  kleinHom : KleinFour →* G
  homTensor : HomMPSTensorRepCovarianceNoAmbientClass G VL VR
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  physical_anticommuting_on_klein :
    KleinProjectiveRepresentativesAnticommute kleinHom homTensor.physicalRep

/--
Any completed no-ambient restricted representation-level anticommuting data is
contradictory.
-/
theorem klein_detected_rep_anticommuting_restricted_lsm_contradiction_of_reduction
    (D : KleinDetectedRepAnticommutingRestrictedReductionData G VL VR) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_anticommute_no_ambient_class
    D.kleinHom D.homTensor D.virtualTranslation
    D.physical_anticommuting_on_klein

/--
No completed no-ambient restricted representation-level anticommuting data can
exist.
-/
theorem no_klein_detected_rep_anticommuting_restricted_reduction_data :
    ¬ Nonempty (KleinDetectedRepAnticommutingRestrictedReductionData G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_rep_anticommuting_restricted_lsm_contradiction_of_reduction
      D

/--
No-ambient restricted representation-level reduction data where the physical
spin-half input is equality of the restricted projective-representation
cocycle with the concrete Pauli/Klein cocycle table.
-/
structure KleinDetectedRepCocycleRestrictedReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  kleinHom : KleinFour →* G
  homTensor : HomMPSTensorRepCovarianceNoAmbientClass G VL VR
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  physical_cocycle_on_klein :
    (homTensor.physicalRep.pullback kleinHom).cocycle =
      spinHalfKleinProjectiveRep.cocycle

/--
Any completed no-ambient restricted representation-level cocycle-table data is
contradictory.
-/
theorem klein_detected_rep_cocycle_restricted_lsm_contradiction_of_reduction
    (D : KleinDetectedRepCocycleRestrictedReductionData G VL VR) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_cocycle_no_ambient_class
    D.kleinHom D.homTensor D.virtualTranslation
    D.physical_cocycle_on_klein

/--
No completed no-ambient restricted representation-level cocycle-table data can
exist.
-/
theorem no_klein_detected_rep_cocycle_restricted_reduction_data :
    ¬ Nonempty (KleinDetectedRepCocycleRestrictedReductionData G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_rep_cocycle_restricted_lsm_contradiction_of_reduction D

/--
No-ambient restricted representation-level reduction data where the physical
spin-half input is equality of the extracted restricted multiplier cocycle
with the concrete Pauli/Klein multiplier table.
-/
structure KleinDetectedRepMultiplierCocycleRestrictedReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  kleinHom : KleinFour →* G
  homTensor : HomMPSTensorRepCovarianceNoAmbientClass G VL VR
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  physical_multiplier_cocycle_on_klein :
    ((homTensor.physicalRep.toMultiplierOfNonzero homTensor.nonzero).pullback
      kleinHom).cocycle =
      spinHalfKleinMultiplier.cocycle

/--
Any completed no-ambient restricted representation-level multiplier-table data
is contradictory.
-/
theorem klein_detected_rep_multiplier_cocycle_restricted_lsm_contradiction_of_reduction
    (D : KleinDetectedRepMultiplierCocycleRestrictedReductionData G VL VR) :
    False :=
  hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_multiplier_cocycle_no_ambient_class
    D.kleinHom D.homTensor D.virtualTranslation
    D.physical_multiplier_cocycle_on_klein

/--
No completed no-ambient restricted representation-level multiplier-table data
can exist.
-/
theorem no_klein_detected_rep_multiplier_cocycle_restricted_reduction_data :
    ¬ Nonempty
      (KleinDetectedRepMultiplierCocycleRestrictedReductionData G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_rep_multiplier_cocycle_restricted_lsm_contradiction_of_reduction
      D

/--
Hom-space MPS covariance where the physical Hom-space symmetry is supplied as
linear-lift data, with no ambient projective-class classifier.
-/
structure HomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
    (Cover : Type uCover) (G : Type uG) [Group Cover] [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  physicalLift : LinearLiftProjectiveData Cover G (VR →ₗ[ℂ] VL)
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

namespace HomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass

/-- Forget the lift presentation to raw representation-level Hom tensor data. -/
noncomputable def toHomMPSTensorRepCovarianceNoAmbientClass
    (D : HomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
      Cover G VL VR) :
    HomMPSTensorRepCovarianceNoAmbientClass G VL VR where
  physicalRep := D.physicalLift.toProjectiveRep
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  tensor := D.tensor
  nonzero := D.nonzero
  covariance_pointwise := D.covariance_pointwise
  coherent_covariance_pointwise := D.coherent_covariance_pointwise

end HomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass

/--
No-ambient-class linear-lift MPS contradiction detected on the restricted
Klein subgroup.
-/
theorem hom_mps_tensor_linear_lift_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign_no_ambient_class
    (φ : KleinFour →* G)
    (D :
      HomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass Cover G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical_central_sign :
      KleinLinearLiftCentralSignWitness φ D.physicalLift) :
    False := by
  exact
    hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class
      φ D.toHomMPSTensorRepCovarianceNoAmbientClass virtualTranslation
      (projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
        φ D.physicalLift.toProjectiveRep D.nonzero
        (KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
          φ D.physicalLift
          (KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
            φ D.physicalLift hphysical_central_sign)))

/--
Hom-space MPS covariance where the physical Hom-space symmetry is supplied by
central-extension lift data, with no ambient projective-class classifier.
-/
structure HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
    (Cover : Type uCover) (G : Type uG) [Group Cover] [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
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

namespace HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass

/-- Forget the central-extension presentation to no-ambient linear-lift data. -/
noncomputable def toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
    (D : HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      Cover G VL VR) :
    HomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass Cover G VL VR where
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

end HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass

/--
No-ambient-class central-extension MPS contradiction detected on the restricted
Klein subgroup.
-/
theorem hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign_no_ambient_class
    (φ : KleinFour →* G)
    (D :
      HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
        Cover G VL VR)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical_central_sign :
      KleinCentralExtensionSignWitness φ D.physicalLift) :
    False :=
  hom_mps_tensor_linear_lift_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign_no_ambient_class
    φ D.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
    virtualTranslation
    (KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness
      φ D.physicalLift hphysical_central_sign)

/--
Ambient central-extension sign reduction data where the contradiction is
classified only after restriction to the detected Klein subgroup.
-/
structure KleinDetectedAmbientCentralExtensionRestrictedSignReductionData
    (Cover : Type uCover) [Group Cover]
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  kleinHom : KleinFour →* G
  homTensor :
    HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      Cover G VL VR
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  physical_central_sign_on_klein :
    KleinCentralExtensionSignWitness kleinHom homTensor.physicalLift

/--
Any completed no-ambient restricted central-extension sign data is
contradictory.
-/
theorem klein_detected_ambient_central_extension_restricted_sign_lsm_contradiction_of_reduction
    (D :
      KleinDetectedAmbientCentralExtensionRestrictedSignReductionData
        Cover G VL VR) :
    False :=
  hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign_no_ambient_class
    D.kleinHom D.homTensor D.virtualTranslation
    D.physical_central_sign_on_klein

/-- No completed no-ambient restricted central-extension sign data can exist. -/
theorem no_klein_detected_ambient_central_extension_restricted_sign_reduction_data :
    ¬ Nonempty
      (KleinDetectedAmbientCentralExtensionRestrictedSignReductionData
        Cover G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_ambient_central_extension_restricted_sign_lsm_contradiction_of_reduction
      D

/--
Ambient quaternion-subcover reduction data for the no-ambient restricted
detected route.
-/
structure QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    (Cover : Type uCover) [Group Cover]
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR] where
  kleinHom : KleinFour →* G
  homTensor :
    HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      Cover G VL VR
  virtualTranslation :
    ProjectiveRepLinearConjugacy homTensor.virtualLeftRep
      homTensor.virtualRightRep
  quaternion_subcover :
    QuaternionKleinSubcoverData kleinHom homTensor.physicalLift

/--
Any completed no-ambient restricted quaternion-subcover data is contradictory.
-/
theorem quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction
    (D :
      QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
        Cover G VL VR) :
    False :=
  hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign_no_ambient_class
    D.kleinHom D.homTensor D.virtualTranslation
    D.quaternion_subcover.toKleinCentralExtensionSignWitness

/-- No completed no-ambient restricted quaternion-subcover data can exist. -/
theorem no_quaternion_subcover_restricted_translated_full_lsm_reduction_data :
    ¬ Nonempty
      (QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
        Cover G VL VR) := by
  rintro ⟨D⟩
  exact quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction D

namespace QuaternionKleinTranslatedFullLSMReductionData

/--
Forget the finite endpoint's ambient-class bookkeeping and keep only the raw
central-extension Hom tensor data needed by the no-ambient restricted route.
-/
noncomputable def toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
    (D : QuaternionKleinTranslatedFullLSMReductionData Cover VL VR) :
    HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      Cover KleinFour VL VR where
  physicalLift := D.homTensor.physicalLift
  virtualLeftRep := D.homTensor.virtualLeftRep
  virtualRightRep := D.homTensor.virtualRightRep
  tensor := D.homTensor.tensor
  nonzero := D.homTensor.nonzero
  covariance_pointwise := D.homTensor.covariance_pointwise
  coherent_covariance_pointwise := D.homTensor.coherent_covariance_pointwise

/--
View the translated finite-Klein quaternion-subcover endpoint as the
no-ambient restricted endpoint.
-/
noncomputable def toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    (D : QuaternionKleinTranslatedFullLSMReductionData Cover VL VR) :
    QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
      Cover KleinFour VL VR where
  kleinHom := MonoidHom.id KleinFour
  homTensor := D.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
  virtualTranslation := D.virtualTranslation
  quaternion_subcover := D.quaternion_subcover

end QuaternionKleinTranslatedFullLSMReductionData

/--
Any completed translated finite-Klein quaternion-subcover data is contradictory
via the no-ambient restricted route.
-/
theorem quaternion_klein_translated_full_lsm_contradiction_of_reduction_no_ambient_class
    (D : QuaternionKleinTranslatedFullLSMReductionData Cover VL VR) :
    False :=
  quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction
    D.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData

/--
No completed translated finite-Klein quaternion-subcover data can exist; this
version uses the no-ambient restricted route.
-/
theorem no_quaternion_klein_translated_full_lsm_reduction_data_no_ambient_class :
    ¬ Nonempty (QuaternionKleinTranslatedFullLSMReductionData Cover VL VR) := by
  rintro ⟨D⟩
  exact
    quaternion_klein_translated_full_lsm_contradiction_of_reduction_no_ambient_class
      D

namespace QuaternionKleinLiftTranslatedFullLSMReductionData

/--
Package translated concrete quaternion-cover lift data as no-ambient
central-extension Hom tensor covariance over the finite detected Klein group.
-/
noncomputable def toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
    (D : QuaternionKleinLiftTranslatedFullLSMReductionData VL VR) :
    HomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
      QuaternionKleinCover KleinFour VL VR where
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
View translated concrete quaternion-cover lift data as the no-ambient
restricted quaternion-subcover endpoint.
-/
noncomputable def toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
    (D : QuaternionKleinLiftTranslatedFullLSMReductionData VL VR) :
    QuaternionSubcoverRestrictedTranslatedFullLSMReductionData
      QuaternionKleinCover KleinFour VL VR where
  kleinHom := MonoidHom.id KleinFour
  homTensor := D.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
  virtualTranslation := D.virtualTranslation
  quaternion_subcover := QuaternionKleinSubcoverData.standard D.physicalLift

end QuaternionKleinLiftTranslatedFullLSMReductionData

/--
Any completed translated concrete quaternion-cover finite-Klein data is
contradictory via the no-ambient restricted route.
-/
theorem quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction_no_ambient_class
    (D : QuaternionKleinLiftTranslatedFullLSMReductionData VL VR) :
    False :=
  quaternion_subcover_restricted_translated_full_lsm_contradiction_of_reduction
    D.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData

/--
No completed translated concrete quaternion-cover finite-Klein data can exist;
this version uses the no-ambient restricted route.
-/
theorem no_quaternion_klein_lift_translated_full_lsm_reduction_data_no_ambient_class :
    ¬ Nonempty (QuaternionKleinLiftTranslatedFullLSMReductionData VL VR) := by
  rintro ⟨D⟩
  exact
    quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction_no_ambient_class
      D

end LSM
