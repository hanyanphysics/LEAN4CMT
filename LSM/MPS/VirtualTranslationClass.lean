import LSM.MPS.ProjectiveRepMultiplier

/-!
# Virtual translation and projective classes

This file records the algebraic fact that linearly conjugate projective
representations have the same multiplier class.  In the MPS route, this is the
formal replacement for taking equality of the left and right virtual classes as
a primitive hypothesis.
-/

namespace LSM

universe uG uVL uVR uC

variable {G : Type uG} [Group G]
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]

/--
An explicit linear conjugacy between two projective representations.

The field `intertwines` says that `equiv` transports the left virtual action to
the right virtual action.
-/
structure ProjectiveRepLinearConjugacy
    (left : ProjectiveRep G VL) (right : ProjectiveRep G VR) where
  equiv : VL ≃ₗ[ℂ] VR
  intertwines : ∀ g v, right.ρ g (equiv v) = equiv (left.ρ g v)

namespace ProjectiveRepLinearConjugacy

variable {left : ProjectiveRep G VL} {right : ProjectiveRep G VR}

/--
Restrict a linear conjugacy of projective representations along a group
homomorphism.
-/
noncomputable def pullback
    {K : Type*} [Group K] (φ : K →* G)
    (C : ProjectiveRepLinearConjugacy left right) :
    ProjectiveRepLinearConjugacy (left.pullback φ) (right.pullback φ) where
  equiv := C.equiv
  intertwines := by
    intro k v
    exact C.intertwines (φ k) v

/-- Linearly conjugate projective representations have equal cocycles. -/
theorem cocycle_eq
    [Nontrivial VL]
    (C : ProjectiveRepLinearConjugacy left right) :
    left.cocycle = right.cocycle := by
  funext g h
  let v : VL := Classical.choose (exists_ne (0 : VL))
  have hv : v ≠ 0 := Classical.choose_spec (exists_ne (0 : VL))
  let w : VR := right.ρ (g * h) (C.equiv v)
  have hw : w ≠ 0 := by
    intro hzero
    have hequiv_zero : C.equiv v = 0 := by
      apply (right.ρ (g * h)).injective
      simpa [w] using hzero
    exact hv (by
      apply C.equiv.injective
      simpa using hequiv_zero)
  have hleft_mul :
      left.ρ g (left.ρ h v) =
        (left.cocycle g h : ℂ) • left.ρ (g * h) v := by
    have hmul := congrArg (fun f : VL →ₗ[ℂ] VL => f v) (left.map_mul' g h)
    simpa [LinearMap.comp_apply] using hmul
  have hright_mul :
      right.ρ g (right.ρ h (C.equiv v)) =
        (right.cocycle g h : ℂ) • right.ρ (g * h) (C.equiv v) := by
    have hmul :=
      congrArg (fun f : VR →ₗ[ℂ] VR => f (C.equiv v)) (right.map_mul' g h)
    simpa [LinearMap.comp_apply] using hmul
  have hleft_on_right :
      right.ρ g (right.ρ h (C.equiv v)) =
        (left.cocycle g h : ℂ) • right.ρ (g * h) (C.equiv v) := by
    calc
      right.ρ g (right.ρ h (C.equiv v))
          = right.ρ g (C.equiv (left.ρ h v)) := by
              rw [C.intertwines h v]
      _ = C.equiv (left.ρ g (left.ρ h v)) := by
              rw [C.intertwines g (left.ρ h v)]
      _ = C.equiv ((left.cocycle g h : ℂ) • left.ρ (g * h) v) := by
              rw [hleft_mul]
      _ = (left.cocycle g h : ℂ) • C.equiv (left.ρ (g * h) v) := by
              simp
      _ = (left.cocycle g h : ℂ) • right.ρ (g * h) (C.equiv v) := by
              rw [← C.intertwines (g * h) v]
  have hscalar_smul :
      (left.cocycle g h : ℂ) • w =
        (right.cocycle g h : ℂ) • w := by
    change
      (left.cocycle g h : ℂ) • right.ρ (g * h) (C.equiv v) =
        (right.cocycle g h : ℂ) • right.ρ (g * h) (C.equiv v)
    rw [← hleft_on_right, ← hright_mul]
  have hzero :
      ((left.cocycle g h : ℂ) - (right.cocycle g h : ℂ)) • w = 0 := by
    rw [sub_smul, hscalar_smul, sub_self]
  have hcoeff :
      (left.cocycle g h : ℂ) - (right.cocycle g h : ℂ) = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hw
  exact Units.ext (sub_eq_zero.mp hcoeff)

/-- Linearly conjugate projective representations have equal multiplier classes. -/
theorem multiplierClass_eq
    {Class : Type uC} [ProjectiveClassGroup Class]
    [Nontrivial VL] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Class]
    (C : ProjectiveRepLinearConjugacy left right) :
    projectiveMultiplierClass (G := G) (Class := Class) left.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Class) right.toMultiplier := by
  apply projectiveMultiplierClass_congr
  exact C.cocycle_eq

/--
After restriction to a subgroup, linearly conjugate projective representations
still have equal virtual multiplier classes.
-/
theorem pullback_multiplierClass_eq
    {K : Type*} [Group K]
    {Class : Type uC} [ProjectiveClassGroup Class]
    [Nontrivial VL] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup K Class]
    (φ : K →* G)
    (C : ProjectiveRepLinearConjugacy left right) :
    projectiveMultiplierClass (G := K) (Class := Class)
        (left.toMultiplier.pullback φ) =
      projectiveMultiplierClass (G := K) (Class := Class)
        (right.toMultiplier.pullback φ) := by
  calc
    projectiveMultiplierClass (G := K) (Class := Class)
        (left.toMultiplier.pullback φ) =
      projectiveMultiplierClass (G := K) (Class := Class)
        ((left.pullback φ).toMultiplier) := by
          exact projectiveMultiplierClass_congr
            ((ProjectiveRep.toMultiplier_pullback_cocycle φ left).symm)
    _ =
      projectiveMultiplierClass (G := K) (Class := Class)
        ((right.pullback φ).toMultiplier) :=
          (C.pullback φ).multiplierClass_eq
    _ =
      projectiveMultiplierClass (G := K) (Class := Class)
        (right.toMultiplier.pullback φ) := by
          exact projectiveMultiplierClass_congr
            (ProjectiveRep.toMultiplier_pullback_cocycle φ right)

end ProjectiveRepLinearConjugacy

end LSM
