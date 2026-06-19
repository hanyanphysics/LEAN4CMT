import LSM.Cohomology.ProjectiveRep
import LSM.MPS.CocycleClass

/-!
# Multipliers associated to projective representations

This file connects the projective-representation interface to the restricted
projective-multiplier interface.  A projective representation on a nontrivial
complex module has an actual multiplier: associativity of operator composition
forces the cocycle identity.
-/

namespace LSM

namespace ProjectiveRep

variable {K G H : Type*} [Group K] [Group G]
variable [AddCommGroup H] [Module ℂ H]

/--
The concrete multiplier carried by a projective representation, extracted from
an explicit nonzero vector in the carrier module.
-/
noncomputable def toMultiplierOfNonzero
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0) : ProjectiveMultiplier G where
  cocycle := ρ.cocycle
  cocycle_assoc := by
    intro g h k
    have hgh_apply :
        (ρ.ρ g).toLinearMap
            ((ρ.ρ h).toLinearMap ((ρ.ρ k).toLinearMap v)) =
          (ρ.cocycle g h : ℂ) •
            ((ρ.ρ (g * h)).toLinearMap ((ρ.ρ k).toLinearMap v)) := by
      have hghk := congrArg
        (fun f : H →ₗ[ℂ] H => f ((ρ.ρ k).toLinearMap v))
        (ρ.map_mul' g h)
      simpa [LinearMap.comp_apply] using hghk
    have hgh_k_apply :
        (ρ.ρ (g * h)).toLinearMap ((ρ.ρ k).toLinearMap v) =
          (ρ.cocycle (g * h) k : ℂ) •
            (ρ.ρ ((g * h) * k)).toLinearMap v := by
      have hgh_k := congrArg
        (fun f : H →ₗ[ℂ] H => f v)
        (ρ.map_mul' (g * h) k)
      simpa [LinearMap.comp_apply] using hgh_k
    have hhk_apply :
        (ρ.ρ h).toLinearMap ((ρ.ρ k).toLinearMap v) =
          (ρ.cocycle h k : ℂ) •
            (ρ.ρ (h * k)).toLinearMap v := by
      have hhk := congrArg
        (fun f : H →ₗ[ℂ] H => f v)
        (ρ.map_mul' h k)
      simpa [LinearMap.comp_apply] using hhk
    have hg_hk_apply :
        (ρ.ρ g).toLinearMap ((ρ.ρ (h * k)).toLinearMap v) =
          (ρ.cocycle g (h * k) : ℂ) •
            (ρ.ρ (g * (h * k))).toLinearMap v := by
      have hg_hk := congrArg
        (fun f : H →ₗ[ℂ] H => f v)
        (ρ.map_mul' g (h * k))
      simpa [LinearMap.comp_apply] using hg_hk
    have hleft_map :
        ((ρ.cocycle g h : ℂ) * (ρ.cocycle (g * h) k : ℂ)) •
            (ρ.ρ ((g * h) * k)).toLinearMap v =
          (ρ.ρ g).toLinearMap
            ((ρ.ρ h).toLinearMap ((ρ.ρ k).toLinearMap v)) := by
      calc
        ((ρ.cocycle g h : ℂ) * (ρ.cocycle (g * h) k : ℂ)) •
            (ρ.ρ ((g * h) * k)).toLinearMap v
            =
          (ρ.cocycle g h : ℂ) •
            ((ρ.cocycle (g * h) k : ℂ) •
              (ρ.ρ ((g * h) * k)).toLinearMap v) := by
              rw [mul_smul]
        _ =
          (ρ.cocycle g h : ℂ) •
            ((ρ.ρ (g * h)).toLinearMap ((ρ.ρ k).toLinearMap v)) := by
              rw [← hgh_k_apply]
        _ =
          (ρ.ρ g).toLinearMap
            ((ρ.ρ h).toLinearMap ((ρ.ρ k).toLinearMap v)) := by
              rw [← hgh_apply]
    have hright_map :
        ((ρ.cocycle h k : ℂ) * (ρ.cocycle g (h * k) : ℂ)) •
            (ρ.ρ (g * (h * k))).toLinearMap v =
          (ρ.ρ g).toLinearMap
            ((ρ.ρ h).toLinearMap ((ρ.ρ k).toLinearMap v)) := by
      calc
        ((ρ.cocycle h k : ℂ) * (ρ.cocycle g (h * k) : ℂ)) •
            (ρ.ρ (g * (h * k))).toLinearMap v
            =
          (ρ.cocycle h k : ℂ) •
            ((ρ.cocycle g (h * k) : ℂ) •
              (ρ.ρ (g * (h * k))).toLinearMap v) := by
              rw [mul_smul]
        _ =
          (ρ.cocycle h k : ℂ) •
            ((ρ.ρ g).toLinearMap
              ((ρ.ρ (h * k)).toLinearMap v)) := by
              rw [← hg_hk_apply]
        _ =
          (ρ.ρ g).toLinearMap
            ((ρ.cocycle h k : ℂ) •
              ((ρ.ρ (h * k)).toLinearMap v)) := by
              simp
        _ =
          (ρ.ρ g).toLinearMap
            ((ρ.ρ h).toLinearMap ((ρ.ρ k).toLinearMap v)) := by
              rw [← hhk_apply]
    have hsame :
        (((ρ.cocycle g h : ℂ) * (ρ.cocycle (g * h) k : ℂ)) -
          ((ρ.cocycle h k : ℂ) * (ρ.cocycle g (h * k) : ℂ))) •
            (ρ.ρ (g * (h * k))).toLinearMap v = 0 := by
      have hleft' :
          ((ρ.cocycle g h : ℂ) * (ρ.cocycle (g * h) k : ℂ)) •
              (ρ.ρ (g * (h * k))).toLinearMap v =
            (ρ.ρ g).toLinearMap
              ((ρ.ρ h).toLinearMap ((ρ.ρ k).toLinearMap v)) := by
        simpa [mul_assoc] using hleft_map
      rw [sub_smul, hleft', hright_map, sub_self]
    have horbit_ne : (ρ.ρ (g * (h * k))).toLinearMap v ≠ 0 := by
      intro hzero
      exact hv (by
        apply (ρ.ρ (g * (h * k))).injective
        simpa using hzero)
    have hcoeff :
        ((ρ.cocycle g h : ℂ) * (ρ.cocycle (g * h) k : ℂ)) -
          ((ρ.cocycle h k : ℂ) * (ρ.cocycle g (h * k) : ℂ)) = 0 :=
      (smul_eq_zero.mp hsame).resolve_right horbit_ne
    exact Units.ext (sub_eq_zero.mp hcoeff)

@[simp]
theorem toMultiplierOfNonzero_cocycle
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0) :
    (ρ.toMultiplierOfNonzero hv).cocycle = ρ.cocycle :=
  rfl

@[simp]
theorem toMultiplierOfNonzero_cocycle_apply
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0) (g h : G) :
    (ρ.toMultiplierOfNonzero hv).cocycle g h = ρ.cocycle g h :=
  rfl

variable [Nontrivial H]

/--
The concrete multiplier carried by a projective representation on a nontrivial
complex module.
-/
noncomputable def toMultiplier (ρ : ProjectiveRep G H) : ProjectiveMultiplier G :=
  ρ.toMultiplierOfNonzero (Classical.choose_spec (exists_ne (0 : H)))

@[simp]
theorem toMultiplier_cocycle (ρ : ProjectiveRep G H) :
    ρ.toMultiplier.cocycle = ρ.cocycle :=
  rfl

@[simp]
theorem toMultiplier_cocycle_apply (ρ : ProjectiveRep G H) (g h : G) :
    ρ.toMultiplier.cocycle g h = ρ.cocycle g h :=
  rfl

/-- Pulling back a projective representation pulls back its multiplier. -/
theorem toMultiplier_pullback_cocycle
    (φ : K →* G) (ρ : ProjectiveRep G H) :
    (ρ.pullback φ).toMultiplier.cocycle =
      (ρ.toMultiplier.pullback φ).cocycle :=
  rfl

end ProjectiveRep

end LSM
