import LSM.MPS.HomTensorBridge

/-!
# Full LSM reduction interface

This file packages the current endpoint of the MPS route toward the
translation-protected LSM theorem.

The deep physics inputs are not proved here: deriving Hom-space MPS tensor
covariance from a unique gapped symmetric ground state, deriving equality of
left and right virtual classes from one-site translation and injectivity, and
identifying the physical on-site class with the nontrivial spin-half class are
recorded as fields.  Once those reductions are supplied, the existing Hom-space
MPS obstruction gives the contradiction.
-/

namespace LSM

universe uG uVL uVR

variable {G : Type uG} [Group G]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]

/--
The reduced data needed by the current formal MPS branch to express the
traditional translation-protected spin-half LSM obstruction.

The fields correspond to the three remaining external theorem bridges:

* `homTensor` is the Hom-space tensor covariance data expected from the
  injective MPS canonical/fundamental theorem.
* `translation_virtual_class` is the equality of left and right virtual
  projective classes expected from one-site translation invariance.
* `physical_spinHalf` identifies the physical on-site cocycle class with the
  nontrivial spin-half class.
-/
structure TraditionalLSMReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup G Z2ProjectiveClass] where
  homTensor : HomMPSTensorCovariance G VL VR Z2ProjectiveClass
  translation_virtual_class :
    projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.cocycle =
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.cocycle
  physical_spinHalf :
    projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.physicalRep.cocycle =
      Z2ProjectiveClass.spinHalf

/--
If the remaining physics reductions produce the data above, the current MPS
formalization derives the LSM contradiction.
-/
theorem traditional_lsm_contradiction_of_reduction
    [ProjectiveCocycleClassGroup G Z2ProjectiveClass]
    (D : TraditionalLSMReductionData G VL VR) :
    False :=
  hom_mps_tensor_lsm_z2_spinHalf
    D.homTensor D.translation_virtual_class D.physical_spinHalf

/--
There is no complete spin-half translation-invariant Hom-space MPS reduction
data satisfying the three reduced hypotheses.
-/
theorem no_traditional_lsm_reduction_data
    [ProjectiveCocycleClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty (TraditionalLSMReductionData G VL VR) := by
  rintro ⟨D⟩
  exact traditional_lsm_contradiction_of_reduction D

end LSM
