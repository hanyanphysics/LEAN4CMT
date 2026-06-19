import LSM.MPS.HomTensorMultiplierBridge
import LSM.MPS.ProjectiveRepMultiplier

/-!
# Hom-space MPS tensor bridge from projective representations

This file removes one bookkeeping layer from the restricted-multiplier MPS
route.  If the physical and virtual symmetries are supplied as projective
representations, their cocycles can be converted into actual projective
multipliers.  The nonzero Hom tensor supplies the nonzero carrier vector needed
for the physical Hom-space representation.
-/

namespace LSM

universe uG uVL uVR uC

variable {G : Type uG} [Group G]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]

/--
Pointwise Hom-space covariance data where physical and virtual symmetries are
projective representations.  Multiplier witnesses are derived, not repeated as
fields.
-/
structure HomMPSTensorRepCovariance
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    (Class : Type uC) [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class] where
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

namespace HomMPSTensorRepCovariance

/-- Convert representation-level Hom tensor covariance to multiplier-level data. -/
noncomputable def toHomMPSTensorMultiplierCovariance
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D : HomMPSTensorRepCovariance G VL VR Class) :
    HomMPSTensorMultiplierCovariance G VL VR Class where
  physicalRep := D.physicalRep
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  physicalMultiplier := D.physicalRep.toMultiplierOfNonzero D.nonzero
  virtualLeftMultiplier := D.virtualLeftRep.toMultiplier
  virtualRightMultiplier := D.virtualRightRep.toMultiplier
  physicalMultiplier_cocycle := rfl
  virtualLeftMultiplier_cocycle := rfl
  virtualRightMultiplier_cocycle := rfl
  tensor := D.tensor
  nonzero := D.nonzero
  covariance_pointwise := D.covariance_pointwise
  coherent_covariance_pointwise := D.coherent_covariance_pointwise

end HomMPSTensorRepCovariance

/--
Subgroup-detected `Z₂` spin-half contradiction for representation-level
Hom-space MPS tensor covariance.
-/
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback
    {K : Type*} [Group K]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    [ProjectiveMultiplierClassGroup K Z2ProjectiveClass]
    (φ : K →* G)
    (D : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass)
    (hvirtual :
      projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
          (D.virtualLeftRep.toMultiplier.pullback φ) =
        projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
          (D.virtualRightRep.toMultiplier.pullback φ))
    (hphysical :
      projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
          ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
        Z2ProjectiveClass.spinHalf) :
    False :=
  hom_mps_tensor_multiplier_lsm_z2_spinHalf_of_pullback
    φ D.toHomMPSTensorMultiplierCovariance hvirtual hphysical

end LSM
