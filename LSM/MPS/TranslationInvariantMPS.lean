import LSM.MPS.PhysicalVirtualRelation

/-!
# Translation-invariant MPS class obstruction

This file formalizes the class-level consequence of one-site translation
invariance in the MPS proof.  Translation identifies the left and right virtual
projective classes of the repeated tensor.  Combined with the physical-virtual
relation, this forces the physical projective class to vanish.
-/

namespace LSM

universe u v

variable {G : Type u} {Class : Type v} [ProjectiveClassGroup Class]

/--
Class-level data for a one-site translation-invariant injective MPS.

The word "injective" is encoded only by the availability of a well-defined
physical-virtual class relation.  No transfer matrix or canonical-form theory
is formalized here yet.
-/
structure TranslationInvariantMPSClassData
    (G : Type u) (Class : Type v) [ProjectiveClassGroup Class] where
  relation : PhysicalVirtualRelation G Class
  virtualLeft_eq_virtualRight :
    relation.virtualLeftClass = relation.virtualRightClass

/--
One-site translation invariance forces the physical projective class of an
injective MPS tensor to be trivial.
-/
theorem translation_invariant_mps_trivial_physical_class
    (D : TranslationInvariantMPSClassData G Class) :
    D.relation.physicalClass = 0 := by
  rw [physical_virtual_relation D.relation, D.virtualLeft_eq_virtualRight,
    projectiveClass_sub_self]

end LSM
