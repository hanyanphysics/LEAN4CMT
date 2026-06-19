import LSM.MPS.TranslationInvariantMPS

/-!
# Abstract MPS-style LSM obstruction

This file packages the first MPS-based LSM theorem at the projective-class
level.  It proves the contradiction between:

* a translation-invariant injective MPS class relation, and
* a nontrivial physical projective class, such as the spin-1/2 class.

The spin-1/2 class is still represented abstractly.  A later file should
instantiate it using a concrete class group or a minimal `Z2` interface.
-/

namespace LSM

universe u v

variable {G : Type u} {Class : Type v} [ProjectiveClassGroup Class]

/--
The distinguished spin-1/2 physical class, kept abstract for the first MPS
milestone.
-/
structure SpinHalfPhysicalClass (G : Type u)
    (Class : Type v) [ProjectiveClassGroup Class] where
  physicalClass : PhysicalProjectiveClass G Class
  nontrivial : physicalClass ≠ 0

/-- The spin-1/2 physical class is nontrivial by definition of this interface. -/
theorem spin_half_physical_class_nontrivial
    (S : SpinHalfPhysicalClass G Class) :
    S.physicalClass ≠ 0 :=
  S.nontrivial

/--
Class-level data for the MPS LSM contradiction.

The field `physical_eq_spinHalf` says that the physical class of the MPS tensor
is the distinguished nontrivial spin-1/2 class.
-/
structure MPSLSMData (G : Type u)
    (Class : Type v) [ProjectiveClassGroup Class] where
  mps : TranslationInvariantMPSClassData G Class
  spinHalf : SpinHalfPhysicalClass G Class
  physical_eq_spinHalf : mps.relation.physicalClass = spinHalf.physicalClass

/--
Abstract MPS-style LSM theorem.

A one-site translation-invariant injective MPS cannot carry a nontrivial
spin-1/2 physical projective class.
-/
theorem MPS_LSM (D : MPSLSMData G Class) : False := by
  have hphys_zero :
      D.mps.relation.physicalClass = 0 :=
    translation_invariant_mps_trivial_physical_class D.mps
  have hspin_zero : D.spinHalf.physicalClass = 0 := by
    exact Eq.trans D.physical_eq_spinHalf.symm hphys_zero
  exact D.spinHalf.nontrivial hspin_zero

end LSM
