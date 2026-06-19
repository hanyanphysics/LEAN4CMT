import LSM.MPS.HomVirtualAction

/-!
# Hom-space MPS tensor bridge for projective multipliers

This file is the restricted-multiplier analogue of `HomTensorBridge`.  It uses
`ProjectiveMultiplierClassGroup`, whose domain is actual projective
multipliers, instead of the raw-cochain `ProjectiveCocycleClassGroup`.

The tensor covariance proof still compares the cocycles of the physical and
combined Hom-space virtual projective representations.  The multiplier
equalities then move that cocycle equality into the restricted projective-class
interface.
-/

namespace LSM

universe uK uG uVL uVR uC

variable {K : Type uK} [Group K]
variable {G : Type uG} [Group G]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]

/--
Pointwise Hom-space covariance data together with actual multiplier witnesses
for the physical and virtual projective cocycles.
-/
structure HomMPSTensorMultiplierCovariance
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR]
    (Class : Type uC) [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class] where
  physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL)
  virtualLeftRep : ProjectiveRep G VL
  virtualRightRep : ProjectiveRep G VR
  physicalMultiplier : ProjectiveMultiplier G
  virtualLeftMultiplier : ProjectiveMultiplier G
  virtualRightMultiplier : ProjectiveMultiplier G
  physicalMultiplier_cocycle : physicalMultiplier.cocycle = physicalRep.cocycle
  virtualLeftMultiplier_cocycle :
    virtualLeftMultiplier.cocycle = virtualLeftRep.cocycle
  virtualRightMultiplier_cocycle :
    virtualRightMultiplier.cocycle = virtualRightRep.cocycle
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

namespace HomMPSTensorMultiplierCovariance

/--
The tensor covariance equation identifies the physical multiplier cocycle with
the left multiplier times the inverse right multiplier.
-/
theorem physicalMultiplier_cocycle_eq_virtual_mulInv
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D : HomMPSTensorMultiplierCovariance G VL VR Class) :
    D.physicalMultiplier.cocycle =
      (D.virtualLeftMultiplier.mulInv D.virtualRightMultiplier).cocycle := by
  have hcov :
      ∀ g, D.physicalRep.ρ g D.tensor =
        (homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep).ρ g D.tensor := by
    intro g
    ext v
    simpa [homVirtualProjectiveRep, homConjugationLinearEquiv,
      LinearMap.comp_apply] using D.covariance_pointwise g v
  have hcoherent :
      ∀ g h, D.physicalRep.ρ g (D.physicalRep.ρ h D.tensor) =
        (homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep).ρ g
          ((homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep).ρ h D.tensor) := by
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
    D.physicalMultiplier.cocycle g h
        = D.physicalRep.cocycle g h := by
            rw [D.physicalMultiplier_cocycle]
    _ = (homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep).cocycle g h :=
            hmatch g h
    _ = D.virtualLeftRep.cocycle g h * (D.virtualRightRep.cocycle g h)⁻¹ := rfl
    _ =
        D.virtualLeftMultiplier.cocycle g h *
          (D.virtualRightMultiplier.cocycle g h)⁻¹ := by
            rw [← D.virtualLeftMultiplier_cocycle,
              ← D.virtualRightMultiplier_cocycle]
    _ = (D.virtualLeftMultiplier.mulInv D.virtualRightMultiplier).cocycle g h := rfl

/--
After restricting along a group homomorphism, the physical multiplier cocycle is
still the left virtual multiplier times the inverse right virtual multiplier.
-/
theorem physicalPullback_cocycle_eq_virtual_mulInv
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (φ : K →* G)
    (D : HomMPSTensorMultiplierCovariance G VL VR Class) :
    (D.physicalMultiplier.pullback φ).cocycle =
      ((D.virtualLeftMultiplier.pullback φ).mulInv
        (D.virtualRightMultiplier.pullback φ)).cocycle := by
  funext k l
  simpa [ProjectiveMultiplier.pullback] using
    congrFun (congrFun D.physicalMultiplier_cocycle_eq_virtual_mulInv (φ k)) (φ l)

end HomMPSTensorMultiplierCovariance

/--
The multiplier-version Hom-space tensor equation implies the MPS
physical-virtual projective-class relation.
-/
theorem hom_mps_tensor_multiplier_physical_virtual_relation
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D : HomMPSTensorMultiplierCovariance G VL VR Class) :
    projectiveMultiplierClass (G := G) (Class := Class) D.physicalMultiplier =
      projectiveMultiplierClass (G := G) (Class := Class)
          D.virtualLeftMultiplier -
        projectiveMultiplierClass (G := G) (Class := Class)
          D.virtualRightMultiplier := by
  calc
    projectiveMultiplierClass (G := G) (Class := Class) D.physicalMultiplier =
        projectiveMultiplierClass (G := G) (Class := Class)
          (D.virtualLeftMultiplier.mulInv D.virtualRightMultiplier) := by
          exact projectiveMultiplierClass_congr
            (D.physicalMultiplier_cocycle_eq_virtual_mulInv)
    _ =
        projectiveMultiplierClass (G := G) (Class := Class)
            D.virtualLeftMultiplier -
          projectiveMultiplierClass (G := G) (Class := Class)
            D.virtualRightMultiplier :=
        projectiveMultiplierClass_mul_inv
          (G := G) (Class := Class)
          D.virtualLeftMultiplier D.virtualRightMultiplier

/--
Translation-invariant Hom-space MPS tensor covariance has trivial physical
multiplier class when translation identifies the left and right virtual
multiplier classes.
-/
theorem translation_invariant_hom_mps_tensor_multiplier_trivial_physical_class
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (D : HomMPSTensorMultiplierCovariance G VL VR Class)
    (hvirtual :
      projectiveMultiplierClass (G := G) (Class := Class)
          D.virtualLeftMultiplier =
        projectiveMultiplierClass (G := G) (Class := Class)
          D.virtualRightMultiplier) :
    projectiveMultiplierClass (G := G) (Class := Class) D.physicalMultiplier = 0 := by
  rw [hom_mps_tensor_multiplier_physical_virtual_relation D, hvirtual,
    projectiveClass_sub_self]

/--
`Z₂` spin-half contradiction for translation-invariant Hom-space MPS tensor
covariance data classified through actual multipliers.
-/
theorem hom_mps_tensor_multiplier_lsm_z2_spinHalf
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : HomMPSTensorMultiplierCovariance G VL VR Z2ProjectiveClass)
    (hvirtual :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftMultiplier =
        projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightMultiplier)
    (hphysical :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.physicalMultiplier =
        Z2ProjectiveClass.spinHalf) :
    False := by
  have hphys_zero :=
    translation_invariant_hom_mps_tensor_multiplier_trivial_physical_class
      D hvirtual
  exact Z2ProjectiveClass.spinHalf_ne_zero (hphysical.symm.trans hphys_zero)

/--
Subgroup-detected version of the translation-invariant multiplier obstruction:
if the restricted left and right virtual classes agree, then the restricted
physical multiplier class is trivial.
-/
theorem hom_mps_tensor_multiplier_pullback_trivial_physical_class
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    [ProjectiveMultiplierClassGroup K Class]
    (φ : K →* G)
    (D : HomMPSTensorMultiplierCovariance G VL VR Class)
    (hvirtual :
      projectiveMultiplierClass (G := K) (Class := Class)
          (D.virtualLeftMultiplier.pullback φ) =
        projectiveMultiplierClass (G := K) (Class := Class)
          (D.virtualRightMultiplier.pullback φ)) :
    projectiveMultiplierClass (G := K) (Class := Class)
        (D.physicalMultiplier.pullback φ) = 0 := by
  calc
    projectiveMultiplierClass (G := K) (Class := Class)
        (D.physicalMultiplier.pullback φ) =
      projectiveMultiplierClass (G := K) (Class := Class)
        ((D.virtualLeftMultiplier.pullback φ).mulInv
          (D.virtualRightMultiplier.pullback φ)) := by
          exact projectiveMultiplierClass_congr
            (D.physicalPullback_cocycle_eq_virtual_mulInv φ)
    _ =
        projectiveMultiplierClass (G := K) (Class := Class)
            (D.virtualLeftMultiplier.pullback φ) -
          projectiveMultiplierClass (G := K) (Class := Class)
            (D.virtualRightMultiplier.pullback φ) :=
        projectiveMultiplierClass_mul_inv
          (G := K) (Class := Class)
          (D.virtualLeftMultiplier.pullback φ)
          (D.virtualRightMultiplier.pullback φ)
    _ = 0 := by
      rw [hvirtual, projectiveClass_sub_self]

/--
Subgroup-detected `Z₂` spin-half contradiction.  This is the bridge needed to
use a finite Klein-four subgroup detector for a larger physical symmetry group.
-/
theorem hom_mps_tensor_multiplier_lsm_z2_spinHalf_of_pullback
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    [ProjectiveMultiplierClassGroup K Z2ProjectiveClass]
    (φ : K →* G)
    (D : HomMPSTensorMultiplierCovariance G VL VR Z2ProjectiveClass)
    (hvirtual :
      projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
          (D.virtualLeftMultiplier.pullback φ) =
        projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
          (D.virtualRightMultiplier.pullback φ))
    (hphysical :
      projectiveMultiplierClass (G := K) (Class := Z2ProjectiveClass)
          (D.physicalMultiplier.pullback φ) =
        Z2ProjectiveClass.spinHalf) :
    False := by
  have hphys_zero :=
    hom_mps_tensor_multiplier_pullback_trivial_physical_class
      (K := K) (G := G) (Class := Z2ProjectiveClass) φ D hvirtual
  exact Z2ProjectiveClass.spinHalf_ne_zero (hphysical.symm.trans hphys_zero)

end LSM
