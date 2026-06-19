import LSM.MPS.SpinHalfZ2

/-!
# Symmetric MPS tensor interface

This file adds a lightweight tensor-facing bridge for the MPS branch.

An `MPSTensor` is represented only by its coefficient function.  The actual
canonical-form theorem is not proved here.  Instead, a symmetric tensor is
packaged with the projective-class data that a future tensor-level proof should
derive:

```text
physical class = left virtual class - right virtual class.
```

This makes the next proof obligation explicit while allowing the existing
class-level MPS obstruction to be applied to tensor-shaped data.
-/

namespace LSM

universe uG uS uP uVL uVR uC

/--
A finite-algebra style MPS tensor, represented by coefficients with one
physical index and two virtual indices.

The type parameters are deliberately unconstrained.  Later milestones can
specialize `Scalar` to `ℂ` and add finite-dimensional vector-space structure.
-/
structure MPSTensor
    (Scalar : Type uS) (Physical : Type uP)
    (VirtualLeft : Type uVL) (VirtualRight : Type uVR) where
  coeff : Physical → VirtualLeft → VirtualRight → Scalar

/--
Tensor-shaped data for a symmetric MPS tensor.

The field `relation` is the class-level physical-virtual relation associated
to the tensor.  At the current milestone this is data, not a theorem derived
from the coefficient function.
-/
structure SymmetricMPSTensorClassData
    (G : Type uG) (Scalar : Type uS) (Physical : Type uP)
    (VirtualLeft : Type uVL) (VirtualRight : Type uVR)
    (Class : Type uC) [ProjectiveClassGroup Class] where
  tensor : MPSTensor Scalar Physical VirtualLeft VirtualRight
  relation : PhysicalVirtualRelation G Class

/-- Extract the class-level physical-virtual relation from symmetric tensor data. -/
def SymmetricMPSTensorClassData.toPhysicalVirtualRelation
    {G : Type uG} {Scalar : Type uS} {Physical : Type uP}
    {VirtualLeft : Type uVL} {VirtualRight : Type uVR}
    {Class : Type uC} [ProjectiveClassGroup Class]
    (D : SymmetricMPSTensorClassData G Scalar Physical VirtualLeft VirtualRight Class) :
    PhysicalVirtualRelation G Class :=
  D.relation

/-- The physical-virtual relation associated with a symmetric MPS tensor. -/
theorem symmetric_mps_tensor_physical_virtual_relation
    {G : Type uG} {Scalar : Type uS} {Physical : Type uP}
    {VirtualLeft : Type uVL} {VirtualRight : Type uVR}
    {Class : Type uC} [ProjectiveClassGroup Class]
    (D : SymmetricMPSTensorClassData G Scalar Physical VirtualLeft VirtualRight Class) :
    D.relation.physicalClass =
      D.relation.virtualLeftClass - D.relation.virtualRightClass :=
  physical_virtual_relation D.relation

/--
Tensor-shaped data for a one-site translation-invariant symmetric MPS tensor.

Translation invariance is represented at the projective-class level by equality
of the left and right virtual classes.
-/
structure TranslationInvariantSymmetricMPSTensorData
    (G : Type uG) (Scalar : Type uS) (Physical : Type uP)
    (VirtualLeft : Type uVL) (VirtualRight : Type uVR)
    (Class : Type uC) [ProjectiveClassGroup Class] where
  symmetricTensor :
    SymmetricMPSTensorClassData G Scalar Physical VirtualLeft VirtualRight Class
  virtualLeft_eq_virtualRight :
    symmetricTensor.relation.virtualLeftClass =
      symmetricTensor.relation.virtualRightClass

/-- Forget tensor-shaped data down to the class-level MPS data. -/
def TranslationInvariantSymmetricMPSTensorData.toClassData
    {G : Type uG} {Scalar : Type uS} {Physical : Type uP}
    {VirtualLeft : Type uVL} {VirtualRight : Type uVR}
    {Class : Type uC} [ProjectiveClassGroup Class]
    (D :
      TranslationInvariantSymmetricMPSTensorData
        G Scalar Physical VirtualLeft VirtualRight Class) :
    TranslationInvariantMPSClassData G Class where
  relation := D.symmetricTensor.relation
  virtualLeft_eq_virtualRight := D.virtualLeft_eq_virtualRight

/--
A one-site translation-invariant symmetric MPS tensor has trivial physical
projective class.
-/
theorem translation_invariant_symmetric_mps_tensor_trivial_physical_class
    {G : Type uG} {Scalar : Type uS} {Physical : Type uP}
    {VirtualLeft : Type uVL} {VirtualRight : Type uVR}
    {Class : Type uC} [ProjectiveClassGroup Class]
    (D :
      TranslationInvariantSymmetricMPSTensorData
        G Scalar Physical VirtualLeft VirtualRight Class) :
    D.symmetricTensor.relation.physicalClass = 0 :=
  translation_invariant_mps_trivial_physical_class D.toClassData

/--
Tensor-shaped data for the abstract spin-half MPS LSM contradiction.
-/
structure SpinHalfTranslationInvariantMPSTensorData
    (G : Type uG) (Scalar : Type uS) (Physical : Type uP)
    (VirtualLeft : Type uVL) (VirtualRight : Type uVR)
    (Class : Type uC) [ProjectiveClassGroup Class] where
  mps :
    TranslationInvariantSymmetricMPSTensorData
      G Scalar Physical VirtualLeft VirtualRight Class
  spinHalf : SpinHalfPhysicalClass G Class
  physical_eq_spinHalf :
    mps.symmetricTensor.relation.physicalClass = spinHalf.physicalClass

/-- Forget tensor-shaped spin-half data down to the class-level MPS LSM data. -/
def SpinHalfTranslationInvariantMPSTensorData.toMPSLSMData
    {G : Type uG} {Scalar : Type uS} {Physical : Type uP}
    {VirtualLeft : Type uVL} {VirtualRight : Type uVR}
    {Class : Type uC} [ProjectiveClassGroup Class]
    (D :
      SpinHalfTranslationInvariantMPSTensorData
        G Scalar Physical VirtualLeft VirtualRight Class) :
    MPSLSMData G Class where
  mps := D.mps.toClassData
  spinHalf := D.spinHalf
  physical_eq_spinHalf := D.physical_eq_spinHalf

/--
MPS-style LSM theorem stated for tensor-shaped symmetric MPS data.
-/
theorem MPS_LSM_of_symmetric_tensor
    {G : Type uG} {Scalar : Type uS} {Physical : Type uP}
    {VirtualLeft : Type uVL} {VirtualRight : Type uVR}
    {Class : Type uC} [ProjectiveClassGroup Class]
    (D :
      SpinHalfTranslationInvariantMPSTensorData
        G Scalar Physical VirtualLeft VirtualRight Class) :
    False :=
  MPS_LSM D.toMPSLSMData

/--
`Z₂` spin-half specialization of the tensor-shaped MPS LSM theorem.
-/
theorem MPS_LSM_z2_spinHalf_of_symmetric_tensor
    {G : Type uG} {Scalar : Type uS} {Physical : Type uP}
    {VirtualLeft : Type uVL} {VirtualRight : Type uVR}
    (D :
      TranslationInvariantSymmetricMPSTensorData
        G Scalar Physical VirtualLeft VirtualRight Z2ProjectiveClass)
    (hphysical :
      D.symmetricTensor.relation.physicalClass = Z2ProjectiveClass.spinHalf) :
    False :=
  MPS_LSM_z2_spinHalf D.toClassData hphysical

end LSM
