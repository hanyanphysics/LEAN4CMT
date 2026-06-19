import LSM.MPS.LinearLiftProjectiveRep
import LSM.MPS.SpinHalfKlein
import LSM.MPS.VirtualTranslationClass

/-!
# Linear-lift input for the Klein MPS obstruction

This file connects the generic linear-lift construction to the existing
finite-Klein detector used by the MPS obstruction route.  It lets the physical
symmetry be supplied as a linear representation of a covering group plus a
section defect, then reuses `LinearLiftProjectiveData.toProjectiveRep` and the
already-proved anticommuting-Klein contradiction theorem.

No `SO(3)`/`SU(2)` topology or continuous cohomology classifier is proved here.
-/

namespace LSM

universe uCover uG uVL uVR uC

/--
Lift-level anticommutation of the two restricted Klein representatives.

This is the cover-data version of
`KleinProjectiveRepresentativesAnticommute`: the representatives are obtained
by applying the linear lift to the chosen section values.
-/
def KleinLinearLiftRepresentativesAnticommute
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G) (D : LinearLiftProjectiveData Cover G H) : Prop :=
  ((D.lift (D.sec (φ KleinFour.z))).toLinearMap).comp
      ((D.lift (D.sec (φ KleinFour.x))).toLinearMap) =
    (-1 : ℂ) •
      (((D.lift (D.sec (φ KleinFour.x))).toLinearMap).comp
        ((D.lift (D.sec (φ KleinFour.z))).toLinearMap))

namespace KleinLinearLiftRepresentativesAnticommute

/--
The lift-level anticommutation hypothesis is exactly the projective
anticommutation hypothesis for the induced projective representation.
-/
theorem toProjectiveRep
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G) (D : LinearLiftProjectiveData Cover G H)
    (hanti : KleinLinearLiftRepresentativesAnticommute φ D) :
    KleinProjectiveRepresentativesAnticommute φ D.toProjectiveRep := by
  simpa [KleinLinearLiftRepresentativesAnticommute,
    KleinProjectiveRepresentativesAnticommute]
    using hanti

end KleinLinearLiftRepresentativesAnticommute

/--
Group-level cover witness for restricted Klein anticommutation.

The section lifts of the commuting Klein elements differ by `sign` when
multiplied in the opposite order, and the linear lift sends `sign` to `-id`.
This is the algebraic core of the central-sign input from a double cover.
-/
structure KleinLinearLiftCentralSignWitness
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G) (D : LinearLiftProjectiveData Cover G H) where
  sign : Cover
  sign_commutator :
    D.sec (φ KleinFour.z) * D.sec (φ KleinFour.x) =
      sign * (D.sec (φ KleinFour.x) * D.sec (φ KleinFour.z))
  sign_linear :
    (D.lift sign).toLinearMap = (-1 : ℂ) • LinearMap.id

namespace KleinLinearLiftCentralSignWitness

/--
A cover-level central sign acting as `-1` on the lifted representation gives
the required anticommutation of the two restricted Klein representatives.
-/
theorem toRepresentativesAnticommute
    {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G) (D : LinearLiftProjectiveData Cover G H)
    (W : KleinLinearLiftCentralSignWitness φ D) :
    KleinLinearLiftRepresentativesAnticommute φ D := by
  let sz : Cover := D.sec (φ KleinFour.z)
  let sx : Cover := D.sec (φ KleinFour.x)
  calc
    ((D.lift (D.sec (φ KleinFour.z))).toLinearMap).comp
        ((D.lift (D.sec (φ KleinFour.x))).toLinearMap) =
      (D.lift (sz * sx)).toLinearMap := by
        simpa [sz, sx] using D.lift_mul sz sx
    _ = (D.lift (W.sign * (sx * sz))).toLinearMap := by
        rw [← W.sign_commutator]
    _ =
      (D.lift W.sign).toLinearMap.comp
        (D.lift (sx * sz)).toLinearMap :=
        (D.lift_mul W.sign (sx * sz)).symm
    _ =
      ((-1 : ℂ) • LinearMap.id).comp
        (D.lift (sx * sz)).toLinearMap := by
        rw [W.sign_linear]
    _ = (-1 : ℂ) • (D.lift (sx * sz)).toLinearMap := by
        ext v
        simp
    _ =
      (-1 : ℂ) •
        (((D.lift (D.sec (φ KleinFour.x))).toLinearMap).comp
          ((D.lift (D.sec (φ KleinFour.z))).toLinearMap)) := by
        rw [D.lift_mul sx sz]

end KleinLinearLiftCentralSignWitness

variable {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]

/--
Hom-space MPS covariance where the physical Hom-space symmetry is supplied as
linear-lift data.  The induced physical projective representation is
`physicalLift.toProjectiveRep`.
-/
structure HomMPSTensorLinearLiftPhysicalCovariance
    (Cover : Type uCover) (G : Type uG) [Group Cover] [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (Class : Type uC) [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class] where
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

namespace HomMPSTensorLinearLiftPhysicalCovariance

/--
Forget the lift presentation and use the induced physical projective
representation in the existing representation-level Hom tensor bridge.
-/
noncomputable def toHomMPSTensorRepCovariance
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D : HomMPSTensorLinearLiftPhysicalCovariance Cover G VL VR Class) :
    HomMPSTensorRepCovariance G VL VR Class where
  physicalRep := D.physicalLift.toProjectiveRep
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  tensor := D.tensor
  nonzero := D.nonzero
  covariance_pointwise := D.covariance_pointwise
  coherent_covariance_pointwise := D.coherent_covariance_pointwise

end HomMPSTensorLinearLiftPhysicalCovariance

/--
Ambient-group MPS contradiction from linear-lift physical data whose restricted
Klein representatives anticommute.
-/
theorem hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D :
      HomMPSTensorLinearLiftPhysicalCovariance Cover G VL VR
        Z2ProjectiveClass)
    (hvirtual_ambient :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.toMultiplier =
        projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightRep.toMultiplier)
    (hphysical_anticommute :
      KleinLinearLiftRepresentativesAnticommute φ D.physicalLift) :
    False := by
  exact
    hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
      φ D.toHomMPSTensorRepCovariance hvirtual_ambient
      (KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
        φ D.physicalLift hphysical_anticommute)

/--
Ambient-group MPS contradiction from a cover-level central-sign witness for the
restricted Klein subgroup.
-/
theorem hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D :
      HomMPSTensorLinearLiftPhysicalCovariance Cover G VL VR
        Z2ProjectiveClass)
    (hvirtual_ambient :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.toMultiplier =
        projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightRep.toMultiplier)
    (hphysical_central_sign :
      KleinLinearLiftCentralSignWitness φ D.physicalLift) :
    False := by
  exact
    hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
      φ D hvirtual_ambient
      (KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
        φ D.physicalLift hphysical_central_sign)

/--
Ambient-group MPS contradiction from linear-lift physical data and explicit
virtual translation, detected after restriction to the Klein subgroup.

Unlike
`hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign`,
this theorem does not assume ambient pullback compatibility of the projective
class map.  It restricts the Hom tensor relation to the detected `KleinFour`
subgroup and uses the concrete finite Klein classifier there.
-/
theorem hom_mps_tensor_linear_lift_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    (D :
      HomMPSTensorLinearLiftPhysicalCovariance Cover G VL VR
        Z2ProjectiveClass)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical_central_sign :
      KleinLinearLiftCentralSignWitness φ D.physicalLift) :
    False := by
  exact
    hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback
      φ D.toHomMPSTensorRepCovariance
      (virtualTranslation.pullback_multiplierClass_eq φ)
      (projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
        φ D.physicalLift.toProjectiveRep D.nonzero
        (KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
          φ D.physicalLift
          (KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
            φ D.physicalLift hphysical_central_sign)))

/--
Completed ambient MPS reduction data where the physical spin-half input is
given directly by cover-linear-lift anticommutation on a Klein subgroup.
-/
structure KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData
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
    HomMPSTensorLinearLiftPhysicalCovariance Cover G VL VR
      Z2ProjectiveClass
  translation_virtual_class :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.toMultiplier
  physical_anticommuting_on_klein :
    KleinLinearLiftRepresentativesAnticommute kleinHom homTensor.physicalLift

/--
Any completed compatible ambient linear-lift reduced data whose restricted
physical Klein representatives anticommute is contradictory.
-/
theorem klein_detected_compatible_ambient_linear_lift_physical_lsm_contradiction_of_reduction
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData
        Cover G VL VR) :
    False := by
  letI := D.class_pullback_compatible
  exact
    hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
      D.kleinHom D.homTensor D.translation_virtual_class
      D.physical_anticommuting_on_klein

/--
No completed compatible ambient linear-lift reduced data can exist under the
finite Klein spin-half detector hypotheses.
-/
theorem no_klein_detected_compatible_ambient_linear_lift_physical_reduction_data
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData
        Cover G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_compatible_ambient_linear_lift_physical_lsm_contradiction_of_reduction
      D

/--
Completed ambient MPS reduction data where the physical spin-half input is a
cover-level central sign on a restricted Klein subgroup.
-/
structure KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData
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
    HomMPSTensorLinearLiftPhysicalCovariance Cover G VL VR
      Z2ProjectiveClass
  translation_virtual_class :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.toMultiplier
  physical_central_sign_on_klein :
    KleinLinearLiftCentralSignWitness kleinHom homTensor.physicalLift

/--
Any completed compatible ambient linear-lift reduced data whose restricted
physical Klein lifts differ by a central sign acting as `-1` is contradictory.
-/
theorem klein_detected_compatible_ambient_linear_lift_central_sign_lsm_contradiction_of_reduction
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D :
      KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData
        Cover G VL VR) :
    False := by
  letI := D.class_pullback_compatible
  exact
    hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
      D.kleinHom D.homTensor D.translation_virtual_class
      D.physical_central_sign_on_klein

/--
No completed compatible ambient linear-lift reduced data can exist when the
restricted physical spin-half input is supplied by a cover-level central sign.
-/
theorem no_klein_detected_compatible_ambient_linear_lift_central_sign_reduction_data
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData
        Cover G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_compatible_ambient_linear_lift_central_sign_lsm_contradiction_of_reduction
      D

end LSM
