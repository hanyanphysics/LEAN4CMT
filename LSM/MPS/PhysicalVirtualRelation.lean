import LSM.MPS.ProjectiveClass

/-!
# Physical-virtual projective-class relation

This file states the class-level relation behind the MPS proof of the LSM
obstruction:

```text
physical class = left virtual class - right virtual class.
```

At this stage the relation is an interface, not a theorem derived from MPS
tensors.  The later tensor-level MPS development should construct values of
`PhysicalVirtualRelation` from an actual symmetric injective tensor.
-/

namespace LSM

universe u v

variable {G : Type u} {Class : Type v} [ProjectiveClassGroup Class]

/--
Class-level data for a symmetric MPS tensor.

The relation says that the projective class seen by the physical index is the
difference between the left and right virtual projective classes.
-/
structure PhysicalVirtualRelation (G : Type u)
    (Class : Type v) [ProjectiveClassGroup Class] where
  physicalClass : PhysicalProjectiveClass G Class
  virtualLeftClass : VirtualProjectiveClass G Class
  virtualRightClass : VirtualProjectiveClass G Class
  physical_eq_virtual_difference :
    physicalClass = virtualLeftClass - virtualRightClass

/-- The physical-virtual relation exposed as a theorem for reuse. -/
theorem physical_virtual_relation
    (R : PhysicalVirtualRelation G Class) :
    R.physicalClass = R.virtualLeftClass - R.virtualRightClass :=
  R.physical_eq_virtual_difference

end LSM
