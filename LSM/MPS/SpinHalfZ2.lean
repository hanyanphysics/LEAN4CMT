import LSM.MPS.MPS_LSM

/-!
# Minimal `Z₂` spin-half class model

This file instantiates the abstract MPS obstruction with a two-element class
group.  It is a deliberately small stand-in for the physical statement
`H^2(SO(3), U(1)) = Z₂`: there is a trivial class and a distinguished
nontrivial spin-half class.
-/

namespace LSM

universe u

/-- A two-element projective class group with a distinguished spin-half class. -/
inductive Z2ProjectiveClass where
  | trivial
  | spinHalf

namespace Z2ProjectiveClass

instance : Zero Z2ProjectiveClass where
  zero := trivial

/-- Subtraction in `Z₂`, equivalently addition in characteristic two. -/
def sub : Z2ProjectiveClass → Z2ProjectiveClass → Z2ProjectiveClass
  | trivial, trivial => trivial
  | trivial, spinHalf => spinHalf
  | spinHalf, trivial => spinHalf
  | spinHalf, spinHalf => trivial

instance : Sub Z2ProjectiveClass where
  sub := sub

instance : ProjectiveClassGroup Z2ProjectiveClass where
  sub_self := by
    intro c
    cases c <;> rfl

/-- The spin-half class is the nonzero element of the two-element class group. -/
theorem spinHalf_ne_zero : spinHalf ≠ 0 := by
  intro h
  cases h

end Z2ProjectiveClass

/-- The distinguished nontrivial spin-half physical class in the `Z₂` model. -/
def spinHalfZ2PhysicalClass (G : Type u) :
    SpinHalfPhysicalClass G Z2ProjectiveClass where
  physicalClass := Z2ProjectiveClass.spinHalf
  nontrivial := Z2ProjectiveClass.spinHalf_ne_zero

/--
MPS-style LSM theorem specialized to the minimal `Z₂` spin-half class model.
-/
theorem MPS_LSM_z2_spinHalf
    {G : Type u}
    (D : TranslationInvariantMPSClassData G Z2ProjectiveClass)
    (hphysical : D.relation.physicalClass = Z2ProjectiveClass.spinHalf) :
    False :=
  MPS_LSM
    { mps := D
      spinHalf := spinHalfZ2PhysicalClass G
      physical_eq_spinHalf := hphysical }

end LSM
