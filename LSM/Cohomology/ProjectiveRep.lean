import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-!
# Minimal projective-representation interface

This is only the amount of projective-representation infrastructure needed for
the first toy obstruction.  It avoids a full group-cohomology development.
-/

namespace LSM

/-- A projective representation with invertible operators and multiplier valued in `ℂˣ`. -/
structure ProjectiveRep (G : Type*) [Group G] (H : Type*) [AddCommGroup H] [Module ℂ H] where
  ρ : G → H ≃ₗ[ℂ] H
  cocycle : G → G → ℂˣ
  map_mul' : ∀ g h,
    (ρ g).toLinearMap.comp (ρ h).toLinearMap =
      (cocycle g h : ℂ) • (ρ (g * h)).toLinearMap

namespace ProjectiveRep

/-- Restrict a projective representation along a group homomorphism. -/
def pullback
    {K G H : Type*} [Group K] [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : K →* G) (ρ : ProjectiveRep G H) : ProjectiveRep K H where
  ρ k := ρ.ρ (φ k)
  cocycle k l := ρ.cocycle (φ k) (φ l)
  map_mul' k l := by
    simpa using ρ.map_mul' (φ k) (φ l)

@[simp]
theorem pullback_cocycle
    {K G H : Type*} [Group K] [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : K →* G) (ρ : ProjectiveRep G H) :
    (ρ.pullback φ).cocycle = fun k l => ρ.cocycle (φ k) (φ l) :=
  rfl

@[simp]
theorem pullback_cocycle_apply
    {K G H : Type*} [Group K] [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : K →* G) (ρ : ProjectiveRep G H) (k l : K) :
    (ρ.pullback φ).cocycle k l = ρ.cocycle (φ k) (φ l) :=
  rfl

end ProjectiveRep

/-- A vector fixed by every operator in a projective representation. -/
def ProjectiveRep.InvariantVector {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (ρ : ProjectiveRep G H) (v : H) : Prop :=
  ∀ g, ρ.ρ g v = v

/--
A nonzero vector which is a simultaneous eigenvector for every operator in a
projective representation, with nonzero eigenvalues.
-/
def ProjectiveRep.CommonEigenvector {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (ρ : ProjectiveRep G H) (v : H) : Prop :=
  v ≠ 0 ∧ ∃ χ : G → ℂˣ, ∀ g, ρ.ρ g v = (χ g : ℂ) • v

/-- The cocycle of a projective representation is pointwise trivial. -/
def ProjectiveRep.TrivialCocycle {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (ρ : ProjectiveRep G H) : Prop :=
  ∀ g h, ρ.cocycle g h = 1

/--
The cocycle is a coboundary.  This is the cohomological notion of triviality:
`cocycle g h` is represented by the scalar coboundary of a nonzero
one-cochain `χ`.
-/
def ProjectiveRep.CoboundaryCocycle {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (ρ : ProjectiveRep G H) : Prop :=
  ∃ χ : G → ℂˣ, ∀ g h, χ g * χ h = ρ.cocycle g h * χ (g * h)

/--
A projective representation with a nonzero invariant vector has trivial
cocycle.
-/
theorem projective_rep_trivial_cocycle_of_invariant_vector
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (ρ : ProjectiveRep G H) {v : H} :
    v ≠ 0 → ρ.InvariantVector v → ρ.TrivialCocycle := by
  intro hv_ne hv_inv g h
  have hmul := congrArg (fun f : H →ₗ[ℂ] H => f v) (ρ.map_mul' g h)
  have hscalar : (ρ.cocycle g h : ℂ) • v = v := by
    have hmul' : v = (ρ.cocycle g h : ℂ) • v := by
      simpa [LinearMap.comp_apply, hv_inv g, hv_inv h, hv_inv (g * h)] using hmul
    exact hmul'.symm
  have hzero : ((ρ.cocycle g h : ℂ) - 1) • v = 0 := by
    rw [sub_smul, hscalar, one_smul, sub_self]
  have hcoeff : (ρ.cocycle g h : ℂ) - 1 = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hv_ne
  exact Units.ext (sub_eq_zero.mp hcoeff)

/--
The contrapositive form of the local obstruction: if the cocycle is nontrivial,
there is no nonzero invariant vector.
-/
theorem projective_rep_no_invariant_vector
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ v : H, v ≠ 0 ∧ ρ.InvariantVector v := by
  rintro ⟨v, hv_ne, hv_inv⟩
  exact hω (projective_rep_trivial_cocycle_of_invariant_vector ρ hv_ne hv_inv)

/-- A pointwise trivial cocycle is a coboundary, with the constant cochain `1`. -/
theorem projective_rep_coboundary_cocycle_of_trivial_cocycle
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (ρ : ProjectiveRep G H) :
    ρ.TrivialCocycle → ρ.CoboundaryCocycle := by
  intro hω
  refine ⟨fun _ => 1, ?_⟩
  intro g h
  simp [hω g h]

/--
A nonzero common eigenvector trivializes the multiplier in cohomology: its
eigenvalue cochain is a coboundary witness for the cocycle.
-/
theorem projective_rep_coboundary_cocycle_of_common_eigenvector
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (ρ : ProjectiveRep G H) {v : H} :
    ρ.CommonEigenvector v → ρ.CoboundaryCocycle := by
  rintro ⟨hv_ne, χ, hχ⟩
  refine ⟨χ, ?_⟩
  intro g h
  have hmul := congrArg (fun f : H →ₗ[ℂ] H => f v) (ρ.map_mul' g h)
  have hscalar :
      ((χ g : ℂ) * (χ h : ℂ)) • v =
        ((ρ.cocycle g h : ℂ) * (χ (g * h) : ℂ)) • v := by
    calc
      ((χ g : ℂ) * (χ h : ℂ)) • v
          = (χ h : ℂ) • ((χ g : ℂ) • v) := by
              rw [mul_comm, mul_smul]
      _ = (χ h : ℂ) • ρ.ρ g v := by rw [hχ g]
      _ = ρ.ρ g ((χ h : ℂ) • v) := by simp
      _ = ρ.ρ g (ρ.ρ h v) := by rw [hχ h]
      _ = (ρ.cocycle g h * (χ (g * h) : ℂ)) • v := by
          have hmul' :
              ρ.ρ g (ρ.ρ h v) =
                (ρ.cocycle g h : ℂ) • ρ.ρ (g * h) v := by
            simpa [LinearMap.comp_apply] using hmul
          rw [hmul', hχ (g * h), mul_smul]
  have hzero :
      (((χ g : ℂ) * (χ h : ℂ)) -
        (ρ.cocycle g h : ℂ) * (χ (g * h) : ℂ)) • v = 0 := by
    rw [sub_smul, hscalar, sub_self]
  have hcoeff :
      ((χ g : ℂ) * (χ h : ℂ)) -
        (ρ.cocycle g h : ℂ) * (χ (g * h) : ℂ) = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hv_ne
  exact Units.ext (sub_eq_zero.mp hcoeff)

/--
Contrapositive of the common-eigenvector obstruction: a cohomologically
nontrivial multiplier admits no nonzero common eigenvector.
-/
theorem projective_rep_no_common_eigenvector
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ v : H, ρ.CommonEigenvector v := by
  rintro ⟨v, hv⟩
  exact hω (projective_rep_coboundary_cocycle_of_common_eigenvector ρ hv)

end LSM
