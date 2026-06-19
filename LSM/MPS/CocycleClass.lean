import LSM.MPS.ProjectiveClass
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-!
# Projective classes attached to cocycles

This file adds the smallest interface connecting the abstract MPS projective
class labels to concrete cocycles.  It still does not construct group
cohomology.  Instead it assumes a class map from cocycles to the chosen
projective-class group, together with the one algebraic rule needed by the MPS
physical-virtual relation:

```text
class(omegaL * omegaR^{-1}) = class(omegaL) - class(omegaR).
```
-/

namespace LSM

universe uK uG uC

/-- A concrete projective multiplier/cocycle valued in nonzero complex units. -/
abbrev ProjectiveCocycle (G : Type uG) : Type uG :=
  G → G → ℂˣ

/--
A projective multiplier: a concrete two-cocycle valued in nonzero complex
units.

This is the restricted domain needed for a genuine cohomology classifier.  It
is stricter than `ProjectiveCocycle`, which is only a raw two-cochain.
-/
structure ProjectiveMultiplier (G : Type uG) [Group G] where
  cocycle : ProjectiveCocycle G
  cocycle_assoc :
    ∀ g h k,
      cocycle g h * cocycle (g * h) k =
        cocycle h k * cocycle g (h * k)

namespace ProjectiveMultiplier

variable {K : Type uK} {G : Type uG} [Group K] [Group G]

/-- Pull a projective multiplier back along a group homomorphism. -/
def pullback (φ : K →* G) (ω : ProjectiveMultiplier G) : ProjectiveMultiplier K where
  cocycle k l := ω.cocycle (φ k) (φ l)
  cocycle_assoc := by
    intro k l m
    simpa using ω.cocycle_assoc (φ k) (φ l) (φ m)

@[simp]
theorem pullback_cocycle (φ : K →* G) (ω : ProjectiveMultiplier G) :
    (ω.pullback φ).cocycle = fun k l => ω.cocycle (φ k) (φ l) :=
  rfl

@[simp]
theorem pullback_cocycle_apply
    (φ : K →* G) (ω : ProjectiveMultiplier G) (k l : K) :
    (ω.pullback φ).cocycle k l = ω.cocycle (φ k) (φ l) :=
  rfl

/-- Product with the inverse of another multiplier. -/
def mulInv (left right : ProjectiveMultiplier G) : ProjectiveMultiplier G where
  cocycle g h := left.cocycle g h * (right.cocycle g h)⁻¹
  cocycle_assoc := by
    intro g h k
    have hleft := left.cocycle_assoc g h k
    have hright := right.cocycle_assoc g h k
    calc
      (left.cocycle g h * (right.cocycle g h)⁻¹) *
          (left.cocycle (g * h) k * (right.cocycle (g * h) k)⁻¹)
          =
        (left.cocycle g h * left.cocycle (g * h) k) *
          (right.cocycle g h * right.cocycle (g * h) k)⁻¹ := by
          simp [mul_assoc, mul_left_comm, mul_comm]
      _ =
        (left.cocycle h k * left.cocycle g (h * k)) *
          (right.cocycle h k * right.cocycle g (h * k))⁻¹ := by
          rw [hleft, hright]
      _ =
        (left.cocycle h k * (right.cocycle h k)⁻¹) *
          (left.cocycle g (h * k) * (right.cocycle g (h * k))⁻¹) := by
          simp [mul_assoc, mul_left_comm, mul_comm]

@[simp]
theorem mulInv_cocycle (left right : ProjectiveMultiplier G) (g h : G) :
    (left.mulInv right).cocycle g h =
      left.cocycle g h * (right.cocycle g h)⁻¹ :=
  rfl

/-- Pullback commutes with multiplying by an inverse, at the cocycle level. -/
theorem pullback_mulInv_cocycle
    (φ : K →* G) (left right : ProjectiveMultiplier G) :
    ((left.mulInv right).pullback φ).cocycle =
      ((left.pullback φ).mulInv (right.pullback φ)).cocycle :=
  rfl

/--
Two projective multipliers are cohomologous when their cocycles differ by the
coboundary of a nonzero one-cochain.
-/
def Cohomologous (ω η : ProjectiveMultiplier G) : Prop :=
  ∃ χ : G → ℂˣ, ∀ g h,
    η.cocycle g h = χ g * χ h * (χ (g * h))⁻¹ * ω.cocycle g h

/-- Every multiplier is cohomologous to itself. -/
theorem cohomologous_refl (ω : ProjectiveMultiplier G) :
    Cohomologous ω ω := by
  refine ⟨fun _ => 1, ?_⟩
  intro g h
  simp

end ProjectiveMultiplier

/--
An abstract class map from concrete cocycles to projective-class labels.

Morally this is the quotient map from cocycles to `H^2(G, U(1))`.  The current
MPS milestone only needs compatibility with pointwise multiplication by an
inverse cocycle.
-/
class ProjectiveCocycleClassGroup (G : Type uG) (Class : Type uC)
    [ProjectiveClassGroup Class] where
  classOf : ProjectiveCocycle G → Class
  classOf_mul_inv :
    ∀ ωL ωR : ProjectiveCocycle G,
      classOf (fun g h => ωL g h * (ωR g h)⁻¹) =
        classOf ωL - classOf ωR

/-- The projective class represented by a concrete cocycle. -/
def projectiveCocycleClass
    {G : Type uG} {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    (ω : ProjectiveCocycle G) : ProjectiveClass G Class :=
  ProjectiveCocycleClassGroup.classOf ω

/-- The class of a left cocycle times the inverse right cocycle is a difference. -/
theorem projectiveCocycleClass_mul_inv
    {G : Type uG} {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    (ωL ωR : ProjectiveCocycle G) :
    projectiveCocycleClass (G := G) (Class := Class)
        (fun g h => ωL g h * (ωR g h)⁻¹) =
      projectiveCocycleClass (G := G) (Class := Class) ωL -
        projectiveCocycleClass (G := G) (Class := Class) ωR :=
  ProjectiveCocycleClassGroup.classOf_mul_inv ωL ωR

/--
A projective-class map whose domain is restricted to actual multipliers.

This is the corrected interface for future cohomology/classifier work.  Unlike
`ProjectiveCocycleClassGroup`, it does not try to classify every raw
two-cochain.
-/
class ProjectiveMultiplierClassGroup (G : Type uG) (Class : Type uC)
    [Group G] [ProjectiveClassGroup Class] where
  classOf : ProjectiveMultiplier G → Class
  classOf_congr :
    ∀ {ω η : ProjectiveMultiplier G}, ω.cocycle = η.cocycle →
      classOf ω = classOf η
  classOf_mul_inv :
    ∀ ωL ωR : ProjectiveMultiplier G,
      classOf (ωL.mulInv ωR) = classOf ωL - classOf ωR

/-- The projective class represented by a concrete multiplier. -/
def projectiveMultiplierClass
    {G : Type uG} {Class : Type uC} [Group G] [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (ω : ProjectiveMultiplier G) : ProjectiveClass G Class :=
  ProjectiveMultiplierClassGroup.classOf ω

/-- Multipliers with the same concrete cocycle have the same projective class. -/
theorem projectiveMultiplierClass_congr
    {G : Type uG} {Class : Type uC} [Group G] [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    {ω η : ProjectiveMultiplier G} (h : ω.cocycle = η.cocycle) :
    projectiveMultiplierClass (G := G) (Class := Class) ω =
      projectiveMultiplierClass (G := G) (Class := Class) η :=
  ProjectiveMultiplierClassGroup.classOf_congr h

/-- Multiplying a left multiplier by the inverse right multiplier gives a class difference. -/
theorem projectiveMultiplierClass_mul_inv
    {G : Type uG} {Class : Type uC} [Group G] [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup G Class]
    (ωL ωR : ProjectiveMultiplier G) :
    projectiveMultiplierClass (G := G) (Class := Class) (ωL.mulInv ωR) =
      projectiveMultiplierClass (G := G) (Class := Class) ωL -
        projectiveMultiplierClass (G := G) (Class := Class) ωR :=
  ProjectiveMultiplierClassGroup.classOf_mul_inv ωL ωR

/--
Compatibility of projective-multiplier class maps with restriction along a
group homomorphism.

This is the formal interface for the cohomological pullback/restriction theorem:
classifying a multiplier and then restricting to `K` gives the same class label
as restricting the multiplier first and classifying over `K`.
-/
class ProjectiveMultiplierClassPullbackCompatible
    {K : Type uK} {G : Type uG} {Class : Type uC}
    [Group K] [Group G] [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup K Class]
    [ProjectiveMultiplierClassGroup G Class]
    (φ : K →* G) : Prop where
  classOf_pullback :
    ∀ ω : ProjectiveMultiplier G,
      projectiveMultiplierClass (G := K) (Class := Class) (ω.pullback φ) =
        projectiveMultiplierClass (G := G) (Class := Class) ω

/-- Pullback compatibility for the projective class of a multiplier. -/
theorem projectiveMultiplierClass_pullback
    {K : Type uK} {G : Type uG} {Class : Type uC}
    [Group K] [Group G] [ProjectiveClassGroup Class]
    [ProjectiveMultiplierClassGroup K Class]
    [ProjectiveMultiplierClassGroup G Class]
    (φ : K →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Class) φ]
    (ω : ProjectiveMultiplier G) :
    projectiveMultiplierClass (G := K) (Class := Class) (ω.pullback φ) =
      projectiveMultiplierClass (G := G) (Class := Class) ω :=
  ProjectiveMultiplierClassPullbackCompatible.classOf_pullback ω

end LSM
