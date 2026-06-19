import LSM.MPS.HomVirtualAction

/-!
# Hom-space MPS tensor equation bridge

This file packages the explicit Hom-space MPS tensor covariance equation

```text
ρ_phys(g) A = V_L(g) A V_R(g)^{-1}
```

as pointwise data, then converts it to the existing Hom-space covariant
intertwiner interface.  It does not reconstruct the Hom-space tensor from raw
coefficient data or formalize injective MPS canonical forms.
-/

namespace LSM

universe uG uVL uVR uC

variable {G : Type uG} [Group G]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]

/--
Pointwise Hom-space covariance data for an MPS tensor regarded as a linear map
`VR →ₗ[ℂ] VL`.

The one-step field is the tensor equation
`ρ_phys(g) A = V_L(g) A V_R(g)^{-1}`.  The two-step field records the coherent
orbit compatibility needed by the existing cocycle-comparison theorem.
-/
structure HomMPSTensorCovariance
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR]
    (Class : Type uC) [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class] where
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

/--
Convert pointwise Hom-space tensor covariance into the existing Hom-space
covariant-intertwiner interface.
-/
noncomputable def HomMPSTensorCovariance.toHomPhysicalVirtualCovariantIntertwiner
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    (D : HomMPSTensorCovariance G VL VR Class) :
    HomPhysicalVirtualCovariantIntertwiner G VL VR Class where
  physicalRep := D.physicalRep
  virtualLeftRep := D.virtualLeftRep
  virtualRightRep := D.virtualRightRep
  intertwiner := D.tensor
  nonzero := D.nonzero
  covariance := by
    intro g
    ext v
    simpa [homVirtualProjectiveRep, homConjugationLinearEquiv,
      LinearMap.comp_apply] using D.covariance_pointwise g v
  coherent_covariance := by
    intro g h
    ext v
    simpa [homVirtualProjectiveRep, homConjugationLinearEquiv,
      LinearMap.comp_apply] using D.coherent_covariance_pointwise g h v

/--
The pointwise Hom-space tensor equation implies the MPS physical-virtual
projective-class relation.
-/
theorem hom_mps_tensor_physical_virtual_relation
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    (D : HomMPSTensorCovariance G VL VR Class) :
    projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle =
      projectiveCocycleClass (G := G) (Class := Class)
          D.virtualLeftRep.cocycle -
        projectiveCocycleClass (G := G) (Class := Class)
          D.virtualRightRep.cocycle :=
  hom_physical_virtual_relation_of_covariant_intertwiner
    D.toHomPhysicalVirtualCovariantIntertwiner

/--
Translation-invariant Hom-space MPS tensor covariance has trivial physical
projective class when translation identifies the left and right virtual classes.
-/
theorem translation_invariant_hom_mps_tensor_trivial_physical_class
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    (D : HomMPSTensorCovariance G VL VR Class)
    (hvirtual :
      projectiveCocycleClass (G := G) (Class := Class)
          D.virtualLeftRep.cocycle =
        projectiveCocycleClass (G := G) (Class := Class)
          D.virtualRightRep.cocycle) :
    projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle = 0 :=
  translation_invariant_hom_mps_trivial_physical_class
    D.toHomPhysicalVirtualCovariantIntertwiner hvirtual

/--
Translation-invariant Hom-space MPS tensor covariance has trivial physical
projective class when translation is supplied as explicit virtual linear
conjugacy.
-/
theorem translation_invariant_hom_mps_tensor_trivial_physical_class_of_virtual_conjugacy
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    [Nontrivial VL]
    (D : HomMPSTensorCovariance G VL VR Class)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep) :
    projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle = 0 :=
  translation_invariant_hom_mps_trivial_physical_class_of_virtual_conjugacy
    D.toHomPhysicalVirtualCovariantIntertwiner virtualTranslation

/--
`Z₂` spin-half contradiction for translation-invariant Hom-space MPS tensor
covariance data.
-/
theorem hom_mps_tensor_lsm_z2_spinHalf
    [ProjectiveCocycleClassGroup G Z2ProjectiveClass]
    (D : HomMPSTensorCovariance G VL VR Z2ProjectiveClass)
    (hvirtual :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.cocycle =
        projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightRep.cocycle)
    (hphysical :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          D.physicalRep.cocycle =
        Z2ProjectiveClass.spinHalf) :
    False :=
  hom_mps_lsm_z2_spinHalf
    D.toHomPhysicalVirtualCovariantIntertwiner hvirtual hphysical

/--
`Z₂` spin-half contradiction for Hom-space MPS tensor covariance when
translation is supplied as explicit virtual linear conjugacy.
-/
theorem hom_mps_tensor_lsm_z2_spinHalf_of_virtual_conjugacy
    [ProjectiveCocycleClassGroup G Z2ProjectiveClass]
    [Nontrivial VL]
    (D : HomMPSTensorCovariance G VL VR Z2ProjectiveClass)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          D.physicalRep.cocycle =
        Z2ProjectiveClass.spinHalf) :
    False :=
  hom_mps_lsm_z2_spinHalf_of_virtual_conjugacy
    D.toHomPhysicalVirtualCovariantIntertwiner virtualTranslation hphysical

end LSM
