import LSM.MPS.SpinHalfZ2
import LSM.MPS.SymmetryIntertwiner
import LSM.MPS.VirtualTranslationClass

/-!
# Hom-space virtual action for the MPS branch

This file derives the combined virtual projective action from explicit left and
right virtual projective actions.  On the Hom space `VR →ₗ[ℂ] VL`, the virtual
symmetry acts by conjugation:

```text
X ↦ V_L(g) ∘ X ∘ V_R(g)^{-1}.
```

The resulting projective cocycle is the left virtual cocycle times the inverse
of the right virtual cocycle.  This is the algebraic MPS ingredient needed by
the existing physical-virtual class relation.
-/

namespace LSM

universe uG uVL uVR uC

variable {G : Type uG} [Group G]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]

/--
The conjugation action on a Hom space:
`X ↦ left ∘ X ∘ right^{-1}`.
-/
noncomputable def homConjugationLinearEquiv
    (left : VL ≃ₗ[ℂ] VL) (right : VR ≃ₗ[ℂ] VR) :
    (VR →ₗ[ℂ] VL) ≃ₗ[ℂ] (VR →ₗ[ℂ] VL) where
  toFun X := left.toLinearMap.comp (X.comp right.symm.toLinearMap)
  invFun X := left.symm.toLinearMap.comp (X.comp right.toLinearMap)
  map_add' X Y := by
    ext v
    simp [LinearMap.comp_apply]
  map_smul' c X := by
    ext v
    simp [LinearMap.comp_apply]
  left_inv X := by
    ext v
    simp [LinearMap.comp_apply]
  right_inv X := by
    ext v
    simp [LinearMap.comp_apply]

@[simp]
theorem homConjugationLinearEquiv_apply
    (left : VL ≃ₗ[ℂ] VL) (right : VR ≃ₗ[ℂ] VR)
    (X : VR →ₗ[ℂ] VL) (v : VR) :
    homConjugationLinearEquiv left right X v =
      left (X (right.symm v)) :=
  rfl

/-- Applying the projective multiplication law to a vector. -/
theorem projectiveRep_mul_apply
    (ρ : ProjectiveRep G VL) (g h : G) (v : VL) :
    ρ.ρ g (ρ.ρ h v) =
      (ρ.cocycle g h : ℂ) • ρ.ρ (g * h) v := by
  have hmul := congrArg (fun f : VL →ₗ[ℂ] VL => f v) (ρ.map_mul' g h)
  simpa [LinearMap.comp_apply] using hmul

/--
Inverse form of the projective multiplication law:
`ρ(h)^{-1} ∘ ρ(g)^{-1}` contributes the inverse cocycle.
-/
theorem projectiveRep_symm_mul_apply
    (ρ : ProjectiveRep G VR) (g h : G) (v : VR) :
    (ρ.ρ h).symm ((ρ.ρ g).symm v) =
      (((ρ.cocycle g h)⁻¹ : ℂˣ) : ℂ) •
        (ρ.ρ (g * h)).symm v := by
  let y : VR := (ρ.ρ h).symm ((ρ.ρ g).symm v)
  have hmul := congrArg (fun f : VR →ₗ[ℂ] VR => f y) (ρ.map_mul' g h)
  have hv :
      v = (ρ.cocycle g h : ℂ) • ρ.ρ (g * h) y := by
    simpa [LinearMap.comp_apply, y] using hmul
  have hsymm :
      (ρ.ρ (g * h)).symm v = (ρ.cocycle g h : ℂ) • y := by
    calc
      (ρ.ρ (g * h)).symm v
          = (ρ.ρ (g * h)).symm
              ((ρ.cocycle g h : ℂ) • ρ.ρ (g * h) y) := by rw [hv]
      _ = (ρ.cocycle g h : ℂ) • y := by simp
  calc
    y = (1 : ℂ) • y := by simp
    _ = ((((ρ.cocycle g h)⁻¹ : ℂˣ) : ℂ) *
          (ρ.cocycle g h : ℂ)) • y := by
          rw [Units.inv_mul]
    _ = (((ρ.cocycle g h)⁻¹ : ℂˣ) : ℂ) •
          ((ρ.cocycle g h : ℂ) • y) := by rw [mul_smul]
    _ = (((ρ.cocycle g h)⁻¹ : ℂˣ) : ℂ) •
          (ρ.ρ (g * h)).symm v := by rw [← hsymm]

/--
The combined virtual projective representation on `VR →ₗ[ℂ] VL` induced by
left and right virtual projective representations.
-/
noncomputable def homVirtualProjectiveRep
    (left : ProjectiveRep G VL) (right : ProjectiveRep G VR) :
    ProjectiveRep G (VR →ₗ[ℂ] VL) where
  ρ g := homConjugationLinearEquiv (left.ρ g) (right.ρ g)
  cocycle g h := left.cocycle g h * (right.cocycle g h)⁻¹
  map_mul' g h := by
    ext X v
    simp [homConjugationLinearEquiv, LinearMap.comp_apply,
      projectiveRep_mul_apply, projectiveRep_symm_mul_apply,
      smul_smul, mul_comm]

@[simp]
theorem homVirtualProjectiveRep_cocycle
    (left : ProjectiveRep G VL) (right : ProjectiveRep G VR) (g h : G) :
    (homVirtualProjectiveRep left right).cocycle g h =
      left.cocycle g h * (right.cocycle g h)⁻¹ :=
  rfl

/--
Physical covariance data where the combined virtual action is the Hom-space
action induced by explicit left and right virtual projective representations.
-/
structure HomPhysicalVirtualCovariantIntertwiner
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR]
    (Class : Type uC) [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class] where
  physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL)
  virtualLeftRep : ProjectiveRep G VL
  virtualRightRep : ProjectiveRep G VR
  intertwiner : VR →ₗ[ℂ] VL
  nonzero : intertwiner ≠ 0
  covariance :
    ∀ g, physicalRep.ρ g intertwiner =
      (homVirtualProjectiveRep virtualLeftRep virtualRightRep).ρ g intertwiner
  coherent_covariance :
    ∀ g h, physicalRep.ρ g (physicalRep.ρ h intertwiner) =
      (homVirtualProjectiveRep virtualLeftRep virtualRightRep).ρ g
        ((homVirtualProjectiveRep virtualLeftRep virtualRightRep).ρ h intertwiner)

/-- Convert Hom-space covariance data to the existing combined-virtual interface. -/
noncomputable def HomPhysicalVirtualCovariantIntertwiner.toPhysicalVirtualCovariantIntertwiner
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    (D : HomPhysicalVirtualCovariantIntertwiner G VL VR Class) :
    PhysicalVirtualCovariantIntertwiner G (VR →ₗ[ℂ] VL) Class where
  physicalRep := D.physicalRep
  combinedVirtualRep := homVirtualProjectiveRep D.virtualLeftRep D.virtualRightRep
  virtualLeftCocycle := D.virtualLeftRep.cocycle
  virtualRightCocycle := D.virtualRightRep.cocycle
  intertwiner := D.intertwiner
  nonzero := D.nonzero
  covariance := D.covariance
  coherent_covariance := D.coherent_covariance
  combinedVirtual_cocycle := by
    intro g h
    rfl

/--
Hom-space covariance derives the physical-virtual projective-class relation:
`[ω_phys] = [ω_left] - [ω_right]`.
-/
theorem hom_physical_virtual_relation_of_covariant_intertwiner
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    (D : HomPhysicalVirtualCovariantIntertwiner G VL VR Class) :
    projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle =
      projectiveCocycleClass (G := G) (Class := Class)
          D.virtualLeftRep.cocycle -
        projectiveCocycleClass (G := G) (Class := Class)
          D.virtualRightRep.cocycle :=
  physical_virtual_relation_of_covariant_intertwiner
    D.toPhysicalVirtualCovariantIntertwiner

/--
Translation-invariant Hom-space MPS data has trivial physical projective class
when translation identifies the left and right virtual cocycle classes.
-/
theorem translation_invariant_hom_mps_trivial_physical_class
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    (D : HomPhysicalVirtualCovariantIntertwiner G VL VR Class)
    (hvirtual :
      projectiveCocycleClass (G := G) (Class := Class)
          D.virtualLeftRep.cocycle =
        projectiveCocycleClass (G := G) (Class := Class)
          D.virtualRightRep.cocycle) :
    projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle = 0 := by
  rw [hom_physical_virtual_relation_of_covariant_intertwiner D, hvirtual,
    projectiveClass_sub_self]

/--
Translation-invariant Hom-space MPS data has trivial physical projective class
when translation supplies an explicit linear conjugacy between the left and
right virtual projective representations.
-/
theorem translation_invariant_hom_mps_trivial_physical_class_of_virtual_conjugacy
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    [Nontrivial VL]
    (D : HomPhysicalVirtualCovariantIntertwiner G VL VR Class)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep) :
    projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle = 0 := by
  apply translation_invariant_hom_mps_trivial_physical_class D
  rw [virtualTranslation.cocycle_eq]

/--
`Z₂` spin-half contradiction for translation-invariant Hom-space MPS data.
-/
theorem hom_mps_lsm_z2_spinHalf
    [ProjectiveCocycleClassGroup G Z2ProjectiveClass]
    (D : HomPhysicalVirtualCovariantIntertwiner G VL VR Z2ProjectiveClass)
    (hvirtual :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.cocycle =
        projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightRep.cocycle)
    (hphysical :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          D.physicalRep.cocycle =
        Z2ProjectiveClass.spinHalf) :
    False := by
  have hphys_zero :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          D.physicalRep.cocycle = 0 :=
    translation_invariant_hom_mps_trivial_physical_class D hvirtual
  exact Z2ProjectiveClass.spinHalf_ne_zero (hphysical.symm.trans hphys_zero)

/--
`Z₂` spin-half contradiction for Hom-space MPS data when translation is supplied
as explicit virtual linear conjugacy.
-/
theorem hom_mps_lsm_z2_spinHalf_of_virtual_conjugacy
    [ProjectiveCocycleClassGroup G Z2ProjectiveClass]
    [Nontrivial VL]
    (D : HomPhysicalVirtualCovariantIntertwiner G VL VR Z2ProjectiveClass)
    (virtualTranslation :
      ProjectiveRepLinearConjugacy D.virtualLeftRep D.virtualRightRep)
    (hphysical :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          D.physicalRep.cocycle =
        Z2ProjectiveClass.spinHalf) :
    False := by
  have hphys_zero :=
    translation_invariant_hom_mps_trivial_physical_class_of_virtual_conjugacy
      D virtualTranslation
  exact Z2ProjectiveClass.spinHalf_ne_zero (hphysical.symm.trans hphys_zero)

end LSM
