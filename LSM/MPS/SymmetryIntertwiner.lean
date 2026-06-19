import LSM.Cohomology.ProjectiveRep
import LSM.MPS.CocycleClass
import LSM.MPS.PhysicalVirtualRelation

/-!
# Symmetry intertwiners for the MPS branch

This file adds the first proof layer between raw tensor symmetry and the
class-level MPS interface.

The virtual action is represented as one already-combined projective action on
the same carrier as the physical action.  Later milestones can refine this
combined action into explicit left and right virtual factors.
-/

namespace LSM

universe uG uH uC

/--
A projective action together with its abstract projective-class label.

The label is deliberately only bookkeeping here: the current projective-class
interface has not yet been tied to concrete cocycles or a formal `H^2`.
-/
structure ProjectiveAction
    (G : Type uG) [Group G]
    (H : Type uH) [AddCommGroup H] [Module ℂ H]
    (Class : Type uC) [ProjectiveClassGroup Class] where
  rep : ProjectiveRep G H
  classLabel : ProjectiveClass G Class

/--
Two projective representations with coherent covariance on a nonzero vector
have the same cocycle.

The one-step hypothesis `physical.ρ g v = virtual.ρ g v` alone is not enough
on a general carrier: the proof also needs the two-step orbit compatibility
stated by `hcoherent`.
-/
theorem projective_cocycle_eq_of_common_action_on_nonzero_vector
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (physical virtual : ProjectiveRep G H) {v : H}
    (hv_ne : v ≠ 0)
    (hcov : ∀ g, physical.ρ g v = virtual.ρ g v)
    (hcoherent :
      ∀ g h, physical.ρ g (physical.ρ h v) =
        virtual.ρ g (virtual.ρ h v)) :
    ∀ g h, physical.cocycle g h = virtual.cocycle g h := by
  intro g h
  have hphys_apply :
      physical.ρ g (physical.ρ h v) =
        (physical.cocycle g h : ℂ) • physical.ρ (g * h) v := by
    have hmul := congrArg (fun f : H →ₗ[ℂ] H => f v) (physical.map_mul' g h)
    simpa [LinearMap.comp_apply] using hmul
  have hvirt_apply :
      virtual.ρ g (virtual.ρ h v) =
        (virtual.cocycle g h : ℂ) • virtual.ρ (g * h) v := by
    have hmul := congrArg (fun f : H →ₗ[ℂ] H => f v) (virtual.map_mul' g h)
    simpa [LinearMap.comp_apply] using hmul
  have horbit_ne : virtual.ρ (g * h) v ≠ 0 := by
    intro hzero
    exact hv_ne (by
      apply (virtual.ρ (g * h)).injective
      simpa using hzero)
  have hscalar :
      (physical.cocycle g h : ℂ) • virtual.ρ (g * h) v =
        (virtual.cocycle g h : ℂ) • virtual.ρ (g * h) v := by
    calc
      (physical.cocycle g h : ℂ) • virtual.ρ (g * h) v
          = (physical.cocycle g h : ℂ) • physical.ρ (g * h) v := by
              rw [← hcov (g * h)]
      _ = physical.ρ g (physical.ρ h v) := hphys_apply.symm
      _ = virtual.ρ g (virtual.ρ h v) := hcoherent g h
      _ = (virtual.cocycle g h : ℂ) • virtual.ρ (g * h) v := hvirt_apply
  have hzero :
      (((physical.cocycle g h : ℂ) - (virtual.cocycle g h : ℂ)) •
        virtual.ρ (g * h) v) = 0 := by
    rw [sub_smul, hscalar, sub_self]
  have hcoeff :
      (physical.cocycle g h : ℂ) - (virtual.cocycle g h : ℂ) = 0 :=
    (smul_eq_zero.mp hzero).resolve_right horbit_ne
  exact Units.ext (sub_eq_zero.mp hcoeff)

/--
An abstract nonzero symmetry intertwiner between a physical projective action
and an already-combined virtual projective action.

The field `coherent_covariance` records the two-step orbit compatibility needed
to compare cocycles in a general carrier.
-/
structure SymmetryIntertwiner
    (G : Type uG) [Group G]
    (H : Type uH) [AddCommGroup H] [Module ℂ H]
    (Class : Type uC) [ProjectiveClassGroup Class] where
  physicalAction : ProjectiveAction G H Class
  virtualAction : ProjectiveAction G H Class
  intertwiner : H
  nonzero : intertwiner ≠ 0
  covariance :
    ∀ g, physicalAction.rep.ρ g intertwiner =
      virtualAction.rep.ρ g intertwiner
  coherent_covariance :
    ∀ g h, physicalAction.rep.ρ g (physicalAction.rep.ρ h intertwiner) =
      virtualAction.rep.ρ g (virtualAction.rep.ρ h intertwiner)

/--
Covariance of a nonzero symmetry intertwiner forces equality of the physical
and combined-virtual cocycles.
-/
theorem covariance_implies_matching_cocycle
    {G H Class : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveClassGroup Class]
    (D : SymmetryIntertwiner G H Class) :
    ∀ g h,
      D.physicalAction.rep.cocycle g h =
        D.virtualAction.rep.cocycle g h :=
  projective_cocycle_eq_of_common_action_on_nonzero_vector
    D.physicalAction.rep D.virtualAction.rep
    D.nonzero D.covariance D.coherent_covariance

/--
Class bookkeeping needed to turn a covariant intertwiner into the existing
class-level physical-virtual relation.

The class equalities are explicit assumptions because the current abstract
class interface is not yet constructed from cocycles.
-/
structure IntertwinerPhysicalVirtualClassData
    (G : Type uG) [Group G]
    (H : Type uH) [AddCommGroup H] [Module ℂ H]
    (Class : Type uC) [ProjectiveClassGroup Class] where
  intertwiner : SymmetryIntertwiner G H Class
  virtualLeftClass : VirtualProjectiveClass G Class
  virtualRightClass : VirtualProjectiveClass G Class
  physical_eq_combinedVirtualClass :
    intertwiner.physicalAction.classLabel =
      intertwiner.virtualAction.classLabel
  combinedVirtual_eq_virtual_difference :
    intertwiner.virtualAction.classLabel =
      virtualLeftClass - virtualRightClass

/-- Forget class-bookkept intertwiner data to the existing MPS relation. -/
def IntertwinerPhysicalVirtualClassData.toPhysicalVirtualRelation
    {G H Class : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveClassGroup Class]
    (D : IntertwinerPhysicalVirtualClassData G H Class) :
    PhysicalVirtualRelation G Class where
  physicalClass := D.intertwiner.physicalAction.classLabel
  virtualLeftClass := D.virtualLeftClass
  virtualRightClass := D.virtualRightClass
  physical_eq_virtual_difference :=
    Eq.trans D.physical_eq_combinedVirtualClass
      D.combinedVirtual_eq_virtual_difference

/--
The physical-virtual relation exposed from class-bookkept intertwiner data.
-/
theorem covariant_intertwiner_physical_virtual_relation
    {G H Class : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveClassGroup Class]
    (D : IntertwinerPhysicalVirtualClassData G H Class) :
    D.intertwiner.physicalAction.classLabel =
    D.virtualLeftClass - D.virtualRightClass :=
  physical_virtual_relation D.toPhysicalVirtualRelation

/--
Physical/virtual covariance data with explicit left and right virtual
cocycles.

The `combinedVirtualRep` is the already-combined virtual action on the tensor
carrier.  The field `combinedVirtual_cocycle` records the concrete MPS
fractionalization formula saying that its cocycle is the left virtual cocycle
times the inverse of the right virtual cocycle.
-/
structure PhysicalVirtualCovariantIntertwiner
    (G : Type uG) [Group G]
    (H : Type uH) [AddCommGroup H] [Module ℂ H]
    (Class : Type uC) [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class] where
  physicalRep : ProjectiveRep G H
  combinedVirtualRep : ProjectiveRep G H
  virtualLeftCocycle : ProjectiveCocycle G
  virtualRightCocycle : ProjectiveCocycle G
  intertwiner : H
  nonzero : intertwiner ≠ 0
  covariance :
    ∀ g, physicalRep.ρ g intertwiner =
      combinedVirtualRep.ρ g intertwiner
  coherent_covariance :
    ∀ g h, physicalRep.ρ g (physicalRep.ρ h intertwiner) =
      combinedVirtualRep.ρ g (combinedVirtualRep.ρ h intertwiner)
  combinedVirtual_cocycle :
    ∀ g h,
      combinedVirtualRep.cocycle g h =
        virtualLeftCocycle g h * (virtualRightCocycle g h)⁻¹

/--
The concrete physical cocycle and the combined virtual cocycle match under a
nonzero coherent covariant intertwiner.
-/
theorem physical_cocycle_eq_combined_virtual_cocycle
    {G H Class : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveClassGroup Class] [ProjectiveCocycleClassGroup G Class]
    (D : PhysicalVirtualCovariantIntertwiner G H Class) :
    ∀ g h,
      D.physicalRep.cocycle g h =
        D.combinedVirtualRep.cocycle g h :=
  projective_cocycle_eq_of_common_action_on_nonzero_vector
    D.physicalRep D.combinedVirtualRep
    D.nonzero D.covariance D.coherent_covariance

/--
Covariance plus the combined virtual cocycle formula derives the MPS
physical-virtual projective-class relation:

```text
[omega_phys] = [omega_left] - [omega_right].
```
-/
theorem physical_virtual_relation_of_covariant_intertwiner
    {G H Class : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveClassGroup Class] [ProjectiveCocycleClassGroup G Class]
    (D : PhysicalVirtualCovariantIntertwiner G H Class) :
    projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle =
      projectiveCocycleClass (G := G) (Class := Class) D.virtualLeftCocycle -
        projectiveCocycleClass (G := G) (Class := Class) D.virtualRightCocycle := by
  have hmatch :
      ∀ g h,
        D.physicalRep.cocycle g h =
          D.combinedVirtualRep.cocycle g h :=
    physical_cocycle_eq_combined_virtual_cocycle D
  have hphys_combined :
      projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle =
        projectiveCocycleClass (G := G) (Class := Class)
          D.combinedVirtualRep.cocycle := by
    apply congrArg
      (fun ω : ProjectiveCocycle G =>
        projectiveCocycleClass (G := G) (Class := Class) ω)
    funext g h
    exact hmatch g h
  have hcombined_formula :
      projectiveCocycleClass (G := G) (Class := Class)
          D.combinedVirtualRep.cocycle =
        projectiveCocycleClass (G := G) (Class := Class)
          (fun g h => D.virtualLeftCocycle g h *
            (D.virtualRightCocycle g h)⁻¹) := by
    apply congrArg
      (fun ω : ProjectiveCocycle G =>
        projectiveCocycleClass (G := G) (Class := Class) ω)
    funext g h
    exact D.combinedVirtual_cocycle g h
  calc
    projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle
        =
      projectiveCocycleClass (G := G) (Class := Class)
        D.combinedVirtualRep.cocycle := hphys_combined
    _ =
      projectiveCocycleClass (G := G) (Class := Class)
        (fun g h => D.virtualLeftCocycle g h *
          (D.virtualRightCocycle g h)⁻¹) := hcombined_formula
    _ =
      projectiveCocycleClass (G := G) (Class := Class) D.virtualLeftCocycle -
        projectiveCocycleClass (G := G) (Class := Class) D.virtualRightCocycle :=
          projectiveCocycleClass_mul_inv
            D.virtualLeftCocycle D.virtualRightCocycle

/--
Forget derived covariant-intertwiner data into the existing class-level MPS
relation interface.
-/
def PhysicalVirtualCovariantIntertwiner.toPhysicalVirtualRelation
    {G H Class : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveClassGroup Class] [ProjectiveCocycleClassGroup G Class]
    (D : PhysicalVirtualCovariantIntertwiner G H Class) :
    PhysicalVirtualRelation G Class where
  physicalClass :=
    projectiveCocycleClass (G := G) (Class := Class) D.physicalRep.cocycle
  virtualLeftClass :=
    projectiveCocycleClass (G := G) (Class := Class) D.virtualLeftCocycle
  virtualRightClass :=
    projectiveCocycleClass (G := G) (Class := Class) D.virtualRightCocycle
  physical_eq_virtual_difference :=
    physical_virtual_relation_of_covariant_intertwiner D

end LSM
