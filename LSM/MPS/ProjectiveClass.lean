import Init

/-!
# Abstract projective classes

This file introduces the deliberately small class-level interface used by the
first MPS-style LSM layer.  A `ProjectiveClass G Class` is an element of an
abstract additive group of projective symmetry classes for `G`.

The file does not attempt to construct `H^2(G, U(1))`.  That computation is a
later refinement.  For now, the additive structure is enough to express the
physical-virtual relation used in the MPS proof.
-/

namespace LSM

universe u v

/--
The minimal algebra needed for the first MPS class argument.

Morally this is the additive group structure on `H^2(G, U(1))`, but the first
milestone only needs zero, subtraction, and `c - c = 0`.
-/
class ProjectiveClassGroup (Class : Type u) extends Zero Class, Sub Class where
  sub_self : ∀ c : Class, c - c = 0

/-- The only algebraic identity used by the first MPS obstruction. -/
theorem projectiveClass_sub_self
    {Class : Type u} [ProjectiveClassGroup Class] (c : Class) :
    c - c = 0 :=
  ProjectiveClassGroup.sub_self c

/--
An abstract projective symmetry class for a group `G`.

`Class` should be read as the chosen class group, morally `H^2(G, U(1))`.
It is kept as a parameter so the first MPS obstruction can be proved without a
formal group-cohomology construction.
-/
abbrev ProjectiveClass (_G : Type u) (Class : Type v) : Type v :=
  Class

/-- A projective class carried by a physical on-site representation. -/
abbrev PhysicalProjectiveClass (G : Type u) (Class : Type v) : Type v :=
  ProjectiveClass G Class

/-- A projective class carried on an MPS virtual bond. -/
abbrev VirtualProjectiveClass (G : Type u) (Class : Type v) : Type v :=
  ProjectiveClass G Class

/--
A named nontrivial physical class.  The intended first example is the spin-1/2
class, represented abstractly before formalizing `H^2(SO(3), U(1))`.
-/
structure NontrivialPhysicalClass (G : Type u)
    (Class : Type v) [ProjectiveClassGroup Class] where
  physicalClass : PhysicalProjectiveClass G Class
  nontrivial : physicalClass ≠ 0

end LSM
