import LSM.Cohomology.ProjectiveRep

/-!
# Projective representations from linear lifts

This file formalizes the algebraic bridge from a linear representation of a
covering group to a projective representation of a base group.  It is the
generic mechanism behind the usual double-cover construction: choose a section
of the base group into the cover; the section multiplication defect lies in the
kernel and acts by a scalar, producing the projective cocycle.

No topology or Lie-group-specific `SO(3)`/`SU(2)` theorem is proved here.
-/

namespace LSM

universe uCover uG uH

/--
Data turning a linear representation of a covering group into a projective
representation of the base group.

The section satisfies
`sec g * sec h = mulDefect g h * sec (g * h)`, and the linear representation
sends `mulDefect g h` to scalar multiplication by `factorCocycle g h`.
-/
structure LinearLiftProjectiveData
    (Cover : Type uCover) (G : Type uG) [Group Cover] [Group G]
    (H : Type uH) [AddCommGroup H] [Module ℂ H] where
  lift : Cover → H ≃ₗ[ℂ] H
  lift_mul :
    ∀ a b : Cover,
      (lift a).toLinearMap.comp (lift b).toLinearMap =
        (lift (a * b)).toLinearMap
  sec : G → Cover
  mulDefect : G → G → Cover
  factorCocycle : G → G → ℂˣ
  sec_mul :
    ∀ g h : G, sec g * sec h = mulDefect g h * sec (g * h)
  defect_scalar :
    ∀ g h : G,
      (lift (mulDefect g h)).toLinearMap =
        (factorCocycle g h : ℂ) • LinearMap.id

namespace LinearLiftProjectiveData

variable {Cover : Type uCover} {G : Type uG} [Group Cover] [Group G]
variable {H : Type uH} [AddCommGroup H] [Module ℂ H]

/--
The projective representation induced by a linear lift and a section.
-/
noncomputable def toProjectiveRep
    (D : LinearLiftProjectiveData Cover G H) : ProjectiveRep G H where
  ρ g := D.lift (D.sec g)
  cocycle := D.factorCocycle
  map_mul' g h := by
    calc
      (D.lift (D.sec g)).toLinearMap.comp
          (D.lift (D.sec h)).toLinearMap =
        (D.lift (D.sec g * D.sec h)).toLinearMap := D.lift_mul _ _
      _ = (D.lift (D.mulDefect g h * D.sec (g * h))).toLinearMap := by
            rw [D.sec_mul g h]
      _ =
        (D.lift (D.mulDefect g h)).toLinearMap.comp
          (D.lift (D.sec (g * h))).toLinearMap :=
            (D.lift_mul (D.mulDefect g h) (D.sec (g * h))).symm
      _ =
        ((D.factorCocycle g h : ℂ) • LinearMap.id).comp
          (D.lift (D.sec (g * h))).toLinearMap := by
            rw [D.defect_scalar g h]
      _ =
        (D.factorCocycle g h : ℂ) •
          (D.lift (D.sec (g * h))).toLinearMap := by
            ext v
            simp [LinearMap.comp_apply]

@[simp]
theorem toProjectiveRep_rho
    (D : LinearLiftProjectiveData Cover G H) (g : G) :
    (D.toProjectiveRep).ρ g = D.lift (D.sec g) :=
  rfl

@[simp]
theorem toProjectiveRep_cocycle
    (D : LinearLiftProjectiveData Cover G H) (g h : G) :
    (D.toProjectiveRep).cocycle g h = D.factorCocycle g h :=
  rfl

end LinearLiftProjectiveData

end LSM
