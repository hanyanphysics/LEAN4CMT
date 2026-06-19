import LSM.LSM.PauliAnomaly
import LSM.LSM.ProjectiveToAnomaly
import LSM.MPS.FullLSMInterface
import LSM.MPS.HomTensorMultiplierBridge
import LSM.MPS.HomTensorRepBridge
import LSM.MPS.ProjectiveRepMultiplier

/-!
# A concrete Klein-four spin-half projective representation

This file supplies a finite, explicit spin-half projective symmetry model.  The
group is the Klein four group with generators represented by Pauli `X` and
`Z` on `Qubit = Fin 2 → ℂ`.  The representatives commute only projectively:

```text
Z X = - X Z.
```

This is not a full `SO(3)` cohomology computation.  It is the concrete finite
subgroup/cocycle witness that can be used by the existing finite-size anomaly
branch and by the MPS class interface once an external cocycle classifier
identifies this cocycle with `Z2ProjectiveClass.spinHalf`.
-/

namespace LSM

universe uG uVL uVR

/-- The Klein four group, written with generators `x` and `z`. -/
inductive KleinFour where
  | e
  | x
  | z
  | xz
  deriving DecidableEq

namespace KleinFour

/-- Multiplication in the Klein four group. -/
def mul : KleinFour → KleinFour → KleinFour
  | e, a => a
  | a, e => a
  | x, x => e
  | z, z => e
  | xz, xz => e
  | x, z => xz
  | z, x => xz
  | x, xz => z
  | xz, x => z
  | z, xz => x
  | xz, z => x

instance : One KleinFour where
  one := e

instance : Mul KleinFour where
  mul := mul

instance : Inv KleinFour where
  inv a := a

instance : Div KleinFour where
  div a b := a * b⁻¹

instance : Group KleinFour where
  mul_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  one_mul := by
    intro a
    cases a <;> rfl
  mul_one := by
    intro a
    cases a <;> rfl
  inv_mul_cancel := by
    intro a
    cases a <;> rfl
  div_eq_mul_inv := by
    intro a b
    rfl
  zpow := zpowRec
  zpow_zero' := by
    intro a
    rfl
  zpow_succ' := by
    intro n a
    rfl
  zpow_neg' := by
    intro n a
    rfl

@[simp]
theorem mul_e (a : KleinFour) : a * e = a := by
  cases a <;> rfl

@[simp]
theorem e_mul (a : KleinFour) : e * a = a := by
  cases a <;> rfl

@[simp]
theorem x_mul_x : x * x = e := rfl

@[simp]
theorem z_mul_z : z * z = e := rfl

@[simp]
theorem xz_mul_xz : xz * xz = e := rfl

@[simp]
theorem x_mul_z : x * z = xz := rfl

@[simp]
theorem z_mul_x : z * x = xz := rfl

@[simp]
theorem x_mul_xz : x * xz = z := rfl

@[simp]
theorem xz_mul_x : xz * x = z := rfl

@[simp]
theorem z_mul_xz : z * xz = x := rfl

@[simp]
theorem xz_mul_z : xz * z = x := rfl

/-- The two Pauli-generator elements commute in the physical group. -/
theorem z_mul_x_commute : z * x = x * z := rfl

end KleinFour

/-- The projective representative of `xz`, chosen as `X ∘ Z`. -/
noncomputable def pauliXZ : Qubit ≃ₗ[ℂ] Qubit :=
  pauliZ.trans pauliX

@[simp]
theorem pauliXZ_apply_zero (v : Qubit) :
    pauliXZ v 0 = -v 1 := by
  simp [pauliXZ]

@[simp]
theorem pauliXZ_apply_one (v : Qubit) :
    pauliXZ v 1 = v 0 := by
  simp [pauliXZ]

/-- Pauli representatives for the four Klein-group elements. -/
noncomputable def spinHalfKleinRho : KleinFour → Qubit ≃ₗ[ℂ] Qubit
  | KleinFour.e => LinearEquiv.refl ℂ Qubit
  | KleinFour.x => pauliX
  | KleinFour.z => pauliZ
  | KleinFour.xz => pauliXZ

/--
The cocycle table for the Pauli representatives.

It is negative exactly when the left factor contains `z` and the right factor
contains `x`.
-/
def spinHalfKleinCocycle : KleinFour → KleinFour → ℂˣ
  | KleinFour.z, KleinFour.x => -1
  | KleinFour.z, KleinFour.xz => -1
  | KleinFour.xz, KleinFour.x => -1
  | KleinFour.xz, KleinFour.xz => -1
  | _, _ => 1

@[simp]
theorem spinHalfKleinCocycle_z_x :
    spinHalfKleinCocycle KleinFour.z KleinFour.x = (-1 : ℂˣ) :=
  rfl

@[simp]
theorem spinHalfKleinCocycle_x_z :
    spinHalfKleinCocycle KleinFour.x KleinFour.z = (1 : ℂˣ) :=
  rfl

/-- The concrete spin-half projective representation of the Klein four group. -/
noncomputable def spinHalfKleinProjectiveRep : ProjectiveRep KleinFour Qubit where
  ρ := spinHalfKleinRho
  cocycle := spinHalfKleinCocycle
  map_mul' g h := by
    cases g <;> cases h
    all_goals
      ext v i
      fin_cases i <;>
        simp [spinHalfKleinRho, spinHalfKleinCocycle, pauliXZ, LinearMap.comp_apply]

/-- The Klein/Pauli cocycle as an actual projective multiplier. -/
noncomputable def spinHalfKleinMultiplier : ProjectiveMultiplier KleinFour where
  cocycle := spinHalfKleinProjectiveRep.cocycle
  cocycle_assoc := by
    intro g h k
    cases g <;> cases h <;> cases k <;>
      simp [spinHalfKleinProjectiveRep, spinHalfKleinCocycle]

@[simp]
theorem spinHalfKleinMultiplier_cocycle :
    spinHalfKleinMultiplier.cocycle = spinHalfKleinProjectiveRep.cocycle :=
  rfl

@[simp]
theorem spinHalfKleinProjectiveRep_toMultiplier_cocycle :
    spinHalfKleinProjectiveRep.toMultiplier.cocycle =
      spinHalfKleinMultiplier.cocycle :=
  rfl

/--
The commutator-sign detector for Klein-four projective multipliers.

For the Pauli/Klein spin-half multiplier this value is `-1`; for the trivial
class it is `1`.  The cocycle identity forces every Klein-four multiplier to
have one of these two detector values.
-/
def kleinMultiplierCommutator (ω : ProjectiveMultiplier KleinFour) : ℂˣ :=
  ω.cocycle KleinFour.z KleinFour.x *
    (ω.cocycle KleinFour.x KleinFour.z)⁻¹

@[simp]
theorem kleinMultiplierCommutator_spinHalfKlein :
    kleinMultiplierCommutator spinHalfKleinMultiplier = (-1 : ℂˣ) := by
  simp [kleinMultiplierCommutator, spinHalfKleinMultiplier,
    spinHalfKleinProjectiveRep, spinHalfKleinCocycle]

/--
The Klein-four commutator detector is compatible with multiplying one
multiplier by the inverse of another.
-/
theorem kleinMultiplierCommutator_mulInv
    (left right : ProjectiveMultiplier KleinFour) :
    kleinMultiplierCommutator (left.mulInv right) =
      kleinMultiplierCommutator left * (kleinMultiplierCommutator right)⁻¹ := by
  simp [kleinMultiplierCommutator, mul_assoc, mul_comm, mul_left_comm]

/-- The Klein-four multiplier commutator detector squares to `1`. -/
theorem kleinMultiplierCommutator_square_one
    (ω : ProjectiveMultiplier KleinFour) :
    kleinMultiplierCommutator ω * kleinMultiplierCommutator ω = 1 := by
  have h1 := ω.cocycle_assoc KleinFour.z KleinFour.x KleinFour.z
  have h2 := ω.cocycle_assoc KleinFour.z KleinFour.z KleinFour.x
  have h3 := ω.cocycle_assoc KleinFour.x KleinFour.z KleinFour.z
  have h4 := ω.cocycle_assoc KleinFour.e KleinFour.e KleinFour.x
  have h5 := ω.cocycle_assoc KleinFour.x KleinFour.e KleinFour.e
  simp [kleinMultiplierCommutator] at h1 h2 h3 h4 h5 ⊢
  have hex :
      ω.cocycle KleinFour.e KleinFour.x =
        ω.cocycle KleinFour.x KleinFour.e :=
    h4.symm.trans h5.symm
  have h2eq :
      ω.cocycle KleinFour.z KleinFour.x * ω.cocycle KleinFour.z KleinFour.xz =
        ω.cocycle KleinFour.x KleinFour.z * ω.cocycle KleinFour.xz KleinFour.z := by
    calc
      ω.cocycle KleinFour.z KleinFour.x * ω.cocycle KleinFour.z KleinFour.xz =
          ω.cocycle KleinFour.z KleinFour.z * ω.cocycle KleinFour.e KleinFour.x := by
            exact h2.symm
      _ = ω.cocycle KleinFour.z KleinFour.z * ω.cocycle KleinFour.x KleinFour.e := by
            rw [hex]
      _ = ω.cocycle KleinFour.x KleinFour.z * ω.cocycle KleinFour.xz KleinFour.z := by
            exact h3.symm
  have hsquare :
      ω.cocycle KleinFour.z KleinFour.x * ω.cocycle KleinFour.z KleinFour.x =
        ω.cocycle KleinFour.x KleinFour.z * ω.cocycle KleinFour.x KleinFour.z := by
    calc
      ω.cocycle KleinFour.z KleinFour.x * ω.cocycle KleinFour.z KleinFour.x =
          ((ω.cocycle KleinFour.z KleinFour.x * ω.cocycle KleinFour.xz KleinFour.z) *
            (ω.cocycle KleinFour.z KleinFour.x * ω.cocycle KleinFour.z KleinFour.xz)) *
              (ω.cocycle KleinFour.xz KleinFour.z *
                ω.cocycle KleinFour.z KleinFour.xz)⁻¹ := by
            simp [mul_assoc, mul_comm, mul_left_comm]
      _ =
          ((ω.cocycle KleinFour.x KleinFour.z * ω.cocycle KleinFour.z KleinFour.xz) *
            (ω.cocycle KleinFour.x KleinFour.z * ω.cocycle KleinFour.xz KleinFour.z)) *
              (ω.cocycle KleinFour.xz KleinFour.z *
                ω.cocycle KleinFour.z KleinFour.xz)⁻¹ := by
            rw [h1, h2eq]
      _ = ω.cocycle KleinFour.x KleinFour.z * ω.cocycle KleinFour.x KleinFour.z := by
            simp [mul_assoc, mul_comm, mul_left_comm]
  calc
    ω.cocycle KleinFour.z KleinFour.x * (ω.cocycle KleinFour.x KleinFour.z)⁻¹ *
        (ω.cocycle KleinFour.z KleinFour.x * (ω.cocycle KleinFour.x KleinFour.z)⁻¹)
        =
      (ω.cocycle KleinFour.z KleinFour.x * ω.cocycle KleinFour.z KleinFour.x) *
        (ω.cocycle KleinFour.x KleinFour.z * ω.cocycle KleinFour.x KleinFour.z)⁻¹ := by
          simp [mul_assoc, mul_comm, mul_left_comm]
    _ = 1 := by
      rw [hsquare]
      simp

/-- Every Klein-four multiplier has commutator detector `1` or `-1`. -/
theorem kleinMultiplierCommutator_eq_one_or_neg_one
    (ω : ProjectiveMultiplier KleinFour) :
    kleinMultiplierCommutator ω = 1 ∨
      kleinMultiplierCommutator ω = (-1 : ℂˣ) := by
  have hsq_complex : ((kleinMultiplierCommutator ω : ℂ) ^ 2) = 1 := by
    have h := congrArg (fun u : ℂˣ => (u : ℂ))
      (kleinMultiplierCommutator_square_one ω)
    simpa [pow_two] using h
  rcases sq_eq_one_iff.mp hsq_complex with h | h
  · left
    ext
    exact h
  · right
    ext
    exact h

/--
The Klein-four commutator detector is invariant under multiplying by a
coboundary, hence depends only on the cohomology class of the multiplier.
-/
theorem kleinMultiplierCommutator_eq_of_cohomologous
    {ω η : ProjectiveMultiplier KleinFour}
    (h : ProjectiveMultiplier.Cohomologous ω η) :
    kleinMultiplierCommutator η = kleinMultiplierCommutator ω := by
  rcases h with ⟨χ, hχ⟩
  have hzx := hχ KleinFour.z KleinFour.x
  have hxz := hχ KleinFour.x KleinFour.z
  let c : ℂˣ := χ KleinFour.z * χ KleinFour.x * (χ KleinFour.xz)⁻¹
  have hzx' :
      η.cocycle KleinFour.z KleinFour.x =
        c * ω.cocycle KleinFour.z KleinFour.x := by
    simpa [c, mul_assoc] using hzx
  have hxz' :
      η.cocycle KleinFour.x KleinFour.z =
        c * ω.cocycle KleinFour.x KleinFour.z := by
    calc
      η.cocycle KleinFour.x KleinFour.z =
          χ KleinFour.x * χ KleinFour.z *
            (χ (KleinFour.x * KleinFour.z))⁻¹ *
              ω.cocycle KleinFour.x KleinFour.z := hxz
      _ = c * ω.cocycle KleinFour.x KleinFour.z := by
          simp [c, mul_assoc, mul_left_comm]
  calc
    kleinMultiplierCommutator η =
        (c * ω.cocycle KleinFour.z KleinFour.x) *
          (c * ω.cocycle KleinFour.x KleinFour.z)⁻¹ := by
          simp [kleinMultiplierCommutator, hzx', hxz']
    _ = kleinMultiplierCommutator ω := by
          simp [kleinMultiplierCommutator, mul_assoc, mul_comm, mul_left_comm]

/-- The concrete `Z₂` class detected by a Klein-four multiplier commutator. -/
noncomputable def kleinMultiplierClass
    (ω : ProjectiveMultiplier KleinFour) : Z2ProjectiveClass :=
  if kleinMultiplierCommutator ω = (-1 : ℂˣ) then
    Z2ProjectiveClass.spinHalf
  else
    Z2ProjectiveClass.trivial

/-- The concrete Klein-four classifier is invariant under multiplier cohomology. -/
theorem kleinMultiplierClass_eq_of_cohomologous
    {ω η : ProjectiveMultiplier KleinFour}
    (h : ProjectiveMultiplier.Cohomologous ω η) :
    kleinMultiplierClass η = kleinMultiplierClass ω := by
  have hcomm := kleinMultiplierCommutator_eq_of_cohomologous h
  simp [kleinMultiplierClass, hcomm]

/--
Concrete restricted multiplier classifier for the Klein four group.

This is the finite Pauli/Klein cohomology classifier needed by the current MPS
endpoint: it works on actual projective multipliers, not arbitrary raw
two-cochains.
-/
noncomputable instance kleinFourMultiplierClassGroup :
    ProjectiveMultiplierClassGroup KleinFour Z2ProjectiveClass where
  classOf := kleinMultiplierClass
  classOf_congr := by
    intro ω η h
    have hcomm :
        kleinMultiplierCommutator ω = kleinMultiplierCommutator η := by
      simp [kleinMultiplierCommutator, h]
    simp [kleinMultiplierClass, hcomm]
  classOf_mul_inv := by
    intro left right
    have hmul := kleinMultiplierCommutator_mulInv left right
    have hleft := kleinMultiplierCommutator_eq_one_or_neg_one left
    have hright := kleinMultiplierCommutator_eq_one_or_neg_one right
    rcases hleft with hleft | hleft <;> rcases hright with hright | hright
    · have hmul' : kleinMultiplierCommutator (left.mulInv right) = 1 := by
        rw [hmul, hleft, hright]
        simp
      simp [kleinMultiplierClass, hleft, hright, hmul']
      change Z2ProjectiveClass.trivial =
        Z2ProjectiveClass.sub Z2ProjectiveClass.trivial Z2ProjectiveClass.trivial
      rfl
    · have hmul' : kleinMultiplierCommutator (left.mulInv right) = (-1 : ℂˣ) := by
        rw [hmul, hleft, hright]
        simp
      simp [kleinMultiplierClass, hleft, hright, hmul']
      change Z2ProjectiveClass.spinHalf =
        Z2ProjectiveClass.sub Z2ProjectiveClass.trivial Z2ProjectiveClass.spinHalf
      rfl
    · have hmul' : kleinMultiplierCommutator (left.mulInv right) = (-1 : ℂˣ) := by
        rw [hmul, hleft, hright]
        simp
      simp [kleinMultiplierClass, hleft, hright, hmul']
      change Z2ProjectiveClass.spinHalf =
        Z2ProjectiveClass.sub Z2ProjectiveClass.spinHalf Z2ProjectiveClass.trivial
      rfl
    · have hmul' : kleinMultiplierCommutator (left.mulInv right) = 1 := by
        rw [hmul, hleft, hright]
        simp
      simp [kleinMultiplierClass, hleft, hright, hmul']
      change Z2ProjectiveClass.trivial =
        Z2ProjectiveClass.sub Z2ProjectiveClass.spinHalf Z2ProjectiveClass.spinHalf
      rfl

/-- The concrete restricted classifier sends the Pauli/Klein multiplier to the spin-half class. -/
theorem spinHalfKlein_projectiveMultiplierClass_concrete :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        spinHalfKleinMultiplier =
      Z2ProjectiveClass.spinHalf := by
  change kleinMultiplierClass spinHalfKleinMultiplier =
    Z2ProjectiveClass.spinHalf
  simp [kleinMultiplierClass]

/--
Ambient multiplier detector for the spin-half class.

If the class map is compatible with restriction along `φ : KleinFour →* G` and
an ambient multiplier restricts to the concrete Pauli/Klein multiplier, then the
ambient multiplier itself has the nontrivial spin-half `Z₂` class.
-/
theorem projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_pullback
    {G : Type uG} [Group G]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ω : ProjectiveMultiplier G)
    (hpullback :
      (ω.pullback φ).cocycle = spinHalfKleinMultiplier.cocycle) :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass) ω =
      Z2ProjectiveClass.spinHalf := by
  calc
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass) ω =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (ω.pullback φ) := by
            exact (projectiveMultiplierClass_pullback
              (Class := Z2ProjectiveClass) φ ω).symm
    _ =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          spinHalfKleinMultiplier := by
            exact projectiveMultiplierClass_congr hpullback
    _ = Z2ProjectiveClass.spinHalf :=
          spinHalfKlein_projectiveMultiplierClass_concrete

/--
A multiplier whose Klein restriction is the Pauli/Klein spin-half multiplier
cannot have trivial ambient class, provided the class map is compatible with
pullback to that Klein subgroup.
-/
theorem projectiveMultiplier_no_trivial_ambient_class_of_klein_pullback
    {G : Type uG} [Group G]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ω : ProjectiveMultiplier G)
    (htrivial :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass) ω = 0)
    (hpullback :
      (ω.pullback φ).cocycle = spinHalfKleinMultiplier.cocycle) :
    False := by
  have hspin :=
    projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_pullback
      φ ω hpullback
  exact Z2ProjectiveClass.spinHalf_ne_zero (hspin.symm.trans htrivial)

/--
Ambient multiplier detector stated by the Klein-four commutator sign.

This is the cohomological finite-subgroup detector in its most compact form:
once the class map is compatible with restriction along `φ : KleinFour →* G`,
an ambient multiplier has spin-half class as soon as its restricted Klein
commutator detector is `-1`.
-/
theorem projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_commutator
    {G : Type uG} [Group G]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ω : ProjectiveMultiplier G)
    (hcomm :
      kleinMultiplierCommutator (ω.pullback φ) = (-1 : ℂˣ)) :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass) ω =
      Z2ProjectiveClass.spinHalf := by
  calc
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass) ω =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (ω.pullback φ) := by
            exact (projectiveMultiplierClass_pullback
              (Class := Z2ProjectiveClass) φ ω).symm
    _ = Z2ProjectiveClass.spinHalf := by
          change kleinMultiplierClass (ω.pullback φ) =
            Z2ProjectiveClass.spinHalf
          simp [kleinMultiplierClass, hcomm]

/--
An ambient multiplier with restricted Klein commutator detector `-1` cannot have
trivial ambient class, provided the class map is compatible with pullback to the
Klein subgroup.
-/
theorem projectiveMultiplier_no_trivial_ambient_class_of_klein_commutator
    {G : Type uG} [Group G]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ω : ProjectiveMultiplier G)
    (htrivial :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass) ω = 0)
    (hcomm :
      kleinMultiplierCommutator (ω.pullback φ) = (-1 : ℂˣ)) :
    False := by
  have hspin :=
    projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_commutator
      φ ω hcomm
  exact Z2ProjectiveClass.spinHalf_ne_zero (hspin.symm.trans htrivial)

/--
Finite subgroup detector for spin-half projective representations.

If a projective representation of a larger group restricts along
`KleinFour →* G` to the concrete Pauli/Klein cocycle, then its extracted
projective multiplier has the nontrivial `Z₂` class on that Klein subgroup.
-/
theorem projectiveRep_klein_pullback_class_eq_spinHalf_of_cocycle
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G)
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (hphysical_cocycle :
      (ρ.pullback φ).cocycle = spinHalfKleinProjectiveRep.cocycle) :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        ((ρ.toMultiplierOfNonzero hv).pullback φ) =
      Z2ProjectiveClass.spinHalf := by
  have hphysical_pullback :
      ((ρ.toMultiplierOfNonzero hv).pullback φ).cocycle =
        spinHalfKleinMultiplier.cocycle := by
    simpa [ProjectiveMultiplier.pullback, ProjectiveRep.pullback,
      spinHalfKleinMultiplier] using hphysical_cocycle
  calc
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        ((ρ.toMultiplierOfNonzero hv).pullback φ) =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        spinHalfKleinMultiplier := by
          exact projectiveMultiplierClass_congr hphysical_pullback
    _ = Z2ProjectiveClass.spinHalf :=
          spinHalfKlein_projectiveMultiplierClass_concrete

/--
Ambient projective-representation detector for the spin-half class.

This is the representation-level form of
`projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_pullback`: if the
restricted projective-representation cocycle is the concrete Pauli/Klein
cocycle, then the ambient representation's extracted multiplier has the
spin-half class.
-/
theorem projectiveRep_ambient_class_eq_spinHalf_of_klein_cocycle
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (hphysical_cocycle :
      (ρ.pullback φ).cocycle = spinHalfKleinProjectiveRep.cocycle) :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        (ρ.toMultiplierOfNonzero hv) =
      Z2ProjectiveClass.spinHalf := by
  have hphysical_pullback :
      ((ρ.toMultiplierOfNonzero hv).pullback φ).cocycle =
        spinHalfKleinMultiplier.cocycle := by
    simpa [ProjectiveMultiplier.pullback, ProjectiveRep.pullback,
      spinHalfKleinMultiplier] using hphysical_cocycle
  exact projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_pullback
    φ (ρ.toMultiplierOfNonzero hv) hphysical_pullback

/--
A projective representation whose Klein restriction has the Pauli/Klein
spin-half cocycle cannot have trivial ambient class after extracting its
multiplier from a nonzero vector.
-/
theorem projectiveRep_no_trivial_ambient_class_of_klein_cocycle
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (htrivial :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          (ρ.toMultiplierOfNonzero hv) = 0)
    (hphysical_cocycle :
      (ρ.pullback φ).cocycle = spinHalfKleinProjectiveRep.cocycle) :
    False := by
  have hspin :=
    projectiveRep_ambient_class_eq_spinHalf_of_klein_cocycle
      φ ρ hv hphysical_cocycle
  exact Z2ProjectiveClass.spinHalf_ne_zero (hspin.symm.trans htrivial)

/--
Ambient projective-representation detector stated by the restricted Klein
commutator sign of the extracted multiplier.
-/
theorem projectiveRep_ambient_class_eq_spinHalf_of_klein_commutator
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (hcomm :
      kleinMultiplierCommutator ((ρ.toMultiplierOfNonzero hv).pullback φ) =
        (-1 : ℂˣ)) :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        (ρ.toMultiplierOfNonzero hv) =
      Z2ProjectiveClass.spinHalf :=
  projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_commutator
    φ (ρ.toMultiplierOfNonzero hv) hcomm

/--
A projective representation whose restricted extracted multiplier has Klein
commutator sign `-1` cannot have trivial ambient class.
-/
theorem projectiveRep_no_trivial_ambient_class_of_klein_commutator
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (htrivial :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          (ρ.toMultiplierOfNonzero hv) = 0)
    (hcomm :
      kleinMultiplierCommutator ((ρ.toMultiplierOfNonzero hv).pullback φ) =
        (-1 : ℂˣ)) :
    False := by
  have hspin :=
    projectiveRep_ambient_class_eq_spinHalf_of_klein_commutator
      φ ρ hv hcomm
  exact Z2ProjectiveClass.spinHalf_ne_zero (hspin.symm.trans htrivial)

/--
The two restricted Klein projective representatives anticommute as linear maps.

This is the lift-level input expected from a spin-half double-cover picture:
the chosen representatives of the commuting Klein elements `z` and `x` multiply
with a central sign.
-/
def KleinProjectiveRepresentativesAnticommute
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G) (ρ : ProjectiveRep G H) : Prop :=
  ((ρ.ρ (φ KleinFour.z)).toLinearMap).comp
      ((ρ.ρ (φ KleinFour.x)).toLinearMap) =
    (-1 : ℂ) •
      (((ρ.ρ (φ KleinFour.x)).toLinearMap).comp
        ((ρ.ρ (φ KleinFour.z)).toLinearMap))

/--
If the two restricted Klein projective representatives anticommute as linear
operators, then the extracted restricted multiplier has Klein commutator
detector `-1`.
-/
theorem projectiveRep_klein_commutator_eq_neg_one_of_anticommute
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G)
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (hanti : KleinProjectiveRepresentativesAnticommute φ ρ) :
    kleinMultiplierCommutator ((ρ.toMultiplierOfNonzero hv).pullback φ) =
      (-1 : ℂˣ) := by
  let gz : G := φ KleinFour.z
  let gx : G := φ KleinFour.x
  let w : H := (ρ.ρ (gz * gx)).toLinearMap v
  have hcomm_g : gx * gz = gz * gx := by
    have hzx : gz * gx = gx * gz := by
      calc
        gz * gx = φ (KleinFour.z * KleinFour.x) := by
          exact (φ.map_mul KleinFour.z KleinFour.x).symm
        _ = φ (KleinFour.x * KleinFour.z) := by rw [KleinFour.z_mul_x_commute]
        _ = gx * gz := by
          exact φ.map_mul KleinFour.x KleinFour.z
    exact hzx.symm
  have hw : w ≠ 0 := by
    intro hzero
    exact hv (by
      apply (ρ.ρ (gz * gx)).injective
      simpa [w] using hzero)
  have hzx_apply :
      (ρ.ρ gz).toLinearMap ((ρ.ρ gx).toLinearMap v) =
        (ρ.cocycle gz gx : ℂ) • w := by
    have hmul := congrArg (fun f : H →ₗ[ℂ] H => f v) (ρ.map_mul' gz gx)
    simpa [LinearMap.comp_apply, w] using hmul
  have hxz_apply :
      (ρ.ρ gx).toLinearMap ((ρ.ρ gz).toLinearMap v) =
        (ρ.cocycle gx gz : ℂ) • w := by
    have hmul := congrArg (fun f : H →ₗ[ℂ] H => f v) (ρ.map_mul' gx gz)
    simpa [LinearMap.comp_apply, w, hcomm_g] using hmul
  have hanti_v :
      (ρ.ρ gz).toLinearMap ((ρ.ρ gx).toLinearMap v) =
        (-1 : ℂ) • ((ρ.ρ gx).toLinearMap ((ρ.ρ gz).toLinearMap v)) := by
    unfold KleinProjectiveRepresentativesAnticommute at hanti
    have happly := congrArg (fun f : H →ₗ[ℂ] H => f v) hanti
    simpa [LinearMap.comp_apply, gz, gx] using happly
  have hscalar_vec :
      (ρ.cocycle gz gx : ℂ) • w =
        ((-1 : ℂ) * (ρ.cocycle gx gz : ℂ)) • w := by
    calc
      (ρ.cocycle gz gx : ℂ) • w =
          (ρ.ρ gz).toLinearMap ((ρ.ρ gx).toLinearMap v) := hzx_apply.symm
      _ = (-1 : ℂ) • ((ρ.ρ gx).toLinearMap ((ρ.ρ gz).toLinearMap v)) := hanti_v
      _ = (-1 : ℂ) • ((ρ.cocycle gx gz : ℂ) • w) := by rw [hxz_apply]
      _ = ((-1 : ℂ) * (ρ.cocycle gx gz : ℂ)) • w := by rw [mul_smul]
  have hzero :
      ((ρ.cocycle gz gx : ℂ) -
        ((-1 : ℂ) * (ρ.cocycle gx gz : ℂ))) • w = 0 := by
    rw [sub_smul, hscalar_vec, sub_self]
  have hcoeff :
      (ρ.cocycle gz gx : ℂ) =
        (-1 : ℂ) * (ρ.cocycle gx gz : ℂ) := by
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hw)
  have hcoeff_units :
      ρ.cocycle gz gx = (-1 : ℂˣ) * ρ.cocycle gx gz := by
    ext
    simpa using hcoeff
  calc
    kleinMultiplierCommutator ((ρ.toMultiplierOfNonzero hv).pullback φ) =
        ρ.cocycle gz gx * (ρ.cocycle gx gz)⁻¹ := by
          simp [kleinMultiplierCommutator, ProjectiveMultiplier.pullback, gz, gx]
    _ = (-1 : ℂˣ) := by
          rw [hcoeff_units]
          simp

/--
Restricted finite-Klein class detector from the commutator sign of the
restricted extracted multiplier.
-/
theorem projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_commutator
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G)
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (hcomm :
      kleinMultiplierCommutator ((ρ.toMultiplierOfNonzero hv).pullback φ) =
        (-1 : ℂˣ)) :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        ((ρ.toMultiplierOfNonzero hv).pullback φ) =
      Z2ProjectiveClass.spinHalf := by
  change kleinMultiplierClass ((ρ.toMultiplierOfNonzero hv).pullback φ) =
    Z2ProjectiveClass.spinHalf
  simp [kleinMultiplierClass, hcomm]

/--
Restricted finite-Klein class detector from anticommuting restricted projective
representatives.
-/
theorem projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    (φ : KleinFour →* G)
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (hanti : KleinProjectiveRepresentativesAnticommute φ ρ) :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        ((ρ.toMultiplierOfNonzero hv).pullback φ) =
      Z2ProjectiveClass.spinHalf := by
  exact projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_commutator
    φ ρ hv
    (projectiveRep_klein_commutator_eq_neg_one_of_anticommute
      φ ρ hv hanti)

/--
Ambient class detector from anticommuting restricted Klein projective
representatives.
-/
theorem projectiveRep_ambient_class_eq_spinHalf_of_klein_anticommute
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (hanti : KleinProjectiveRepresentativesAnticommute φ ρ) :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        (ρ.toMultiplierOfNonzero hv) =
      Z2ProjectiveClass.spinHalf := by
  have hcomm :=
    projectiveRep_klein_commutator_eq_neg_one_of_anticommute
      φ ρ hv hanti
  exact projectiveRep_ambient_class_eq_spinHalf_of_klein_commutator
    φ ρ hv hcomm

/--
A projective representation with anticommuting restricted Klein representatives
cannot have trivial ambient class.
-/
theorem projectiveRep_no_trivial_ambient_class_of_klein_anticommute
    {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (ρ : ProjectiveRep G H) {v : H} (hv : v ≠ 0)
    (htrivial :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          (ρ.toMultiplierOfNonzero hv) = 0)
    (hanti : KleinProjectiveRepresentativesAnticommute φ ρ) :
    False := by
  have hspin :=
    projectiveRep_ambient_class_eq_spinHalf_of_klein_anticommute
      φ ρ hv hanti
  exact Z2ProjectiveClass.spinHalf_ne_zero (hspin.symm.trans htrivial)

/-- The Pauli `Z`/`X` pair as a commuting pair in the Klein four group. -/
def spinHalfKleinWitness : ProjectivePhaseWitness spinHalfKleinProjectiveRep where
  g := KleinFour.z
  h := KleinFour.x
  commute := KleinFour.z_mul_x_commute

@[simp]
theorem spinHalfKlein_commutatorPhase :
    CommutatorPhase spinHalfKleinProjectiveRep spinHalfKleinWitness = (-1 : ℂˣ) := by
  simp [CommutatorPhase, spinHalfKleinWitness, spinHalfKleinProjectiveRep]

@[simp]
theorem spinHalfKlein_witness_left :
    spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.g = pauliZ :=
  rfl

@[simp]
theorem spinHalfKlein_witness_right :
    spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.h = pauliX :=
  rfl

/--
The concrete Klein projective representation produces the same local finite-size
anomaly phase as the Pauli `Z`/`X` pair.
-/
theorem spinHalfKlein_local_anomaly_phase :
    (projective_rep_gives_local_anomaly
      spinHalfKleinProjectiveRep spinHalfKleinWitness).phase = (-1 : ℂˣ) := by
  simp

/-- The concrete Klein/Pauli projective commutator has order two. -/
theorem spinHalfKlein_commutatorPhase_order :
    orderOf (CommutatorPhase
      spinHalfKleinProjectiveRep spinHalfKleinWitness) = 2 := by
  simp [orderOf_neg_one_complex_units]

/--
Finite-size obstruction specialized to the concrete Klein/Pauli projective
representation.
-/
theorem spinHalfKlein_tensorPower_no_unique_invariant_line_of_order_not_dvd
    {L : ℕ} (hL : ¬ orderOf (CommutatorPhase
      spinHalfKleinProjectiveRep spinHalfKleinWitness) ∣ L) :
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L)
            (projective_rep_gives_local_anomaly
              spinHalfKleinProjectiveRep spinHalfKleinWitness)).left.toLinearMap
          (tensorPowerAnomaly (L := L)
            (projective_rep_gives_local_anomaly
              spinHalfKleinProjectiveRep spinHalfKleinWitness)).right.toLinearMap
          S := by
  exact tensorPowerAnomaly_no_unique_invariant_line_of_order_not_dvd
    (L := L)
    (projective_rep_gives_local_anomaly
      spinHalfKleinProjectiveRep spinHalfKleinWitness)
    hL

/--
Odd-length finite chains are incompatible with the concrete Klein/Pauli
spin-half projective commutator.
-/
theorem spinHalfKlein_tensorPower_no_unique_invariant_line_of_odd
    {L : ℕ} (hodd : Odd L) :
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L)
            (projective_rep_gives_local_anomaly
              spinHalfKleinProjectiveRep spinHalfKleinWitness)).left.toLinearMap
          (tensorPowerAnomaly (L := L)
            (projective_rep_gives_local_anomaly
              spinHalfKleinProjectiveRep spinHalfKleinWitness)).right.toLinearMap
          S :=
  spinHalfKlein_tensorPower_no_unique_invariant_line_of_order_not_dvd
    (by
      simpa [spinHalfKlein_commutatorPhase]
        using not_orderOf_neg_one_dvd_of_odd hodd)

/--
Odd-length finite chains with the concrete Klein/Pauli spin-half projective
symmetries cannot have a unique ground-state line preserved by the two
tensor-power projective representatives.
-/
theorem spinHalfKlein_finite_size_LSM_of_odd
    {L : ℕ} (Ham : Hamiltonian (ChainHilbert L Qubit))
    (hodd : Odd L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerOperator (L := L)
          (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.g)).toLinearMap)
    (hright :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerOperator (L := L)
          (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.h)).toLinearMap) :
    False :=
  finite_size_LSM_from_projective_rep_tensorPower
    spinHalfKleinProjectiveRep spinHalfKleinWitness Ham
    (by
      simpa [spinHalfKlein_commutatorPhase]
        using not_orderOf_neg_one_dvd_of_odd hodd)
    hunique hleft hright

/--
Eigenspace form of the odd-chain Klein/Pauli finite-size LSM obstruction:
if the two tensor-power projective representatives commute with the Hamiltonian
operator, the selected eigenspace cannot be a unique ground-state line.
-/
theorem spinHalfKlein_finite_size_LSM_of_commuting_symmetries_odd
    {L : ℕ}
    (HamOp : ChainHilbert L Qubit →ₗ[ℂ] ChainHilbert L Qubit) (E0 : ℂ)
    (hodd : Odd L)
    (hunique : UniqueGroundStateLine (EigenspaceSet HamOp E0))
    (hleft_comm :
      (tensorPowerOperator (L := L)
          (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.g)).toLinearMap.comp HamOp =
        HamOp.comp
          (tensorPowerOperator (L := L)
            (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.g)).toLinearMap)
    (hright_comm :
      (tensorPowerOperator (L := L)
          (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.h)).toLinearMap.comp HamOp =
        HamOp.comp
          (tensorPowerOperator (L := L)
            (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.h)).toLinearMap) :
    False :=
  finite_size_LSM_from_projective_rep_of_commuting_symmetries
    spinHalfKleinProjectiveRep spinHalfKleinWitness HamOp E0
    (by
      simpa [spinHalfKlein_commutatorPhase]
        using not_orderOf_neg_one_dvd_of_odd hodd)
    hunique hleft_comm hright_comm

/--
Hom-space MPS contradiction when the physical cocycle is the concrete Pauli
Klein cocycle and the chosen cocycle-class map classifies that cocycle as the
spin-half `Z₂` class.
-/
theorem hom_mps_tensor_lsm_of_spinHalfKlein_physical_cocycle
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    (D : HomMPSTensorCovariance KleinFour VL VR Z2ProjectiveClass)
    (hvirtual :
      projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.cocycle =
        projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
          D.virtualRightRep.cocycle)
    (hphysical_cocycle :
      D.physicalRep.cocycle = spinHalfKleinProjectiveRep.cocycle)
    (hspinHalf_class :
      projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
          spinHalfKleinProjectiveRep.cocycle =
        Z2ProjectiveClass.spinHalf) :
    False :=
  hom_mps_tensor_lsm_z2_spinHalf D hvirtual
    (by rw [hphysical_cocycle, hspinHalf_class])

/-- The complex unit `I`, viewed as an element of `ℂˣ`. -/
noncomputable def complexIUnit : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

@[simp]
theorem complexIUnit_mul_self :
    complexIUnit * complexIUnit = (-1 : ℂˣ) := by
  ext
  simp [complexIUnit, Complex.I_mul_I]

/-- A pointwise square root of the concrete Klein/Pauli cocycle. -/
noncomputable def spinHalfKleinCocycleSqrt : ProjectiveCocycle KleinFour
  | KleinFour.z, KleinFour.x => complexIUnit
  | KleinFour.z, KleinFour.xz => complexIUnit
  | KleinFour.xz, KleinFour.x => complexIUnit
  | KleinFour.xz, KleinFour.xz => complexIUnit
  | _, _ => 1

/--
The concrete Klein/Pauli cocycle has a pointwise square root as a raw cochain.
This is why a nontrivial `Z₂` classifier cannot be defined on all raw
`ℂˣ`-valued two-cochains while satisfying the current `classOf_mul_inv` rule.
-/
theorem spinHalfKleinCocycleSqrt_square :
    (fun g h => spinHalfKleinCocycleSqrt g h * spinHalfKleinCocycleSqrt g h) =
      spinHalfKleinProjectiveRep.cocycle := by
  funext g h
  cases g <;> cases h <;>
    simp [spinHalfKleinCocycleSqrt, spinHalfKleinProjectiveRep, spinHalfKleinCocycle]

/--
The pointwise square root of the Klein/Pauli cocycle is not itself a projective
multiplier.
-/
theorem spinHalfKleinCocycleSqrt_not_multiplier :
    ¬ ∀ g h k,
      spinHalfKleinCocycleSqrt g h * spinHalfKleinCocycleSqrt (g * h) k =
        spinHalfKleinCocycleSqrt h k * spinHalfKleinCocycleSqrt g (h * k) := by
  intro hmultiplier
  have hbad := hmultiplier KleinFour.z KleinFour.x KleinFour.x
  have hbad' : ((-1 : ℂˣ) : ℂ) = (1 : ℂ) := by
    simpa [spinHalfKleinCocycleSqrt] using
      congrArg (fun u : ℂˣ => (u : ℂ)) hbad
  have hreal := congrArg Complex.re hbad'
  have hreal' : (-1 : ℝ) = 1 := by
    simpa using hreal
  have hlt : (-1 : ℝ) < 1 := by norm_num
  exact (ne_of_lt hlt) hreal'

/--
For the current raw-cochain class interface, every pointwise square has
trivial `Z₂` class.
-/
theorem projectiveCocycleClass_z2_square_eq_zero
    {G : Type*} [ProjectiveCocycleClassGroup G Z2ProjectiveClass]
    (ω : ProjectiveCocycle G) :
    projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
        (fun g h => ω g h * ω g h) = 0 := by
  let oneC : ProjectiveCocycle G := fun _ _ => 1
  let invC : ProjectiveCocycle G := fun g h => (ω g h)⁻¹
  have hOneStep :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) oneC =
        projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) oneC -
          projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) oneC := by
    simpa [oneC] using
      projectiveCocycleClass_mul_inv (G := G) (Class := Z2ProjectiveClass)
        oneC oneC
  have hOne :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) oneC = 0 :=
    hOneStep.trans (projectiveClass_sub_self _)
  have hInvStep :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) invC =
        projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) oneC -
          projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) ω := by
    simpa [oneC, invC] using
      projectiveCocycleClass_mul_inv (G := G) (Class := Z2ProjectiveClass)
        oneC ω
  have hInv :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) invC =
        projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) ω := by
    cases hω :
        projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) ω <;>
      simp [hOne, hω] at hInvStep ⊢
    · exact hInvStep
    · exact hInvStep
  have hSquareStep :
      projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass)
          (fun g h => ω g h * ω g h) =
        projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) ω -
          projectiveCocycleClass (G := G) (Class := Z2ProjectiveClass) invC := by
    simpa [invC, mul_comm] using
      projectiveCocycleClass_mul_inv (G := G) (Class := Z2ProjectiveClass)
        ω invC
  rw [hInv] at hSquareStep
  exact hSquareStep.trans (projectiveClass_sub_self _)

/--
Under the current raw-cochain class interface, the concrete Klein/Pauli cocycle
is forced to have trivial `Z₂` class.
-/
theorem spinHalfKlein_projectiveCocycleClass_eq_zero_of_raw_cochain_classifier
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass] :
    projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
        spinHalfKleinProjectiveRep.cocycle = 0 := by
  rw [← spinHalfKleinCocycleSqrt_square]
  exact projectiveCocycleClass_z2_square_eq_zero spinHalfKleinCocycleSqrt

/--
A cocycle-class map calibrated on the concrete Klein/Pauli spin-half cocycle.

This records the classifier fact that the reduced MPS endpoint would need.
The theorem `no_spinHalfKleinCocycleClassifier` below shows that the current
raw-cochain `ProjectiveCocycleClassGroup` interface is too broad to support
this calibration.
-/
class SpinHalfKleinCocycleClassifier
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass] : Prop where
  spinHalfKlein_class :
    projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
        spinHalfKleinProjectiveRep.cocycle =
      Z2ProjectiveClass.spinHalf

/-- The calibrated class of the concrete Klein/Pauli spin-half cocycle. -/
theorem spinHalfKlein_projectiveCocycleClass
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    [SpinHalfKleinCocycleClassifier] :
    projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
        spinHalfKleinProjectiveRep.cocycle =
      Z2ProjectiveClass.spinHalf :=
  SpinHalfKleinCocycleClassifier.spinHalfKlein_class

/--
A multiplier-class map calibrated on the concrete Klein/Pauli spin-half
multiplier.  This is the corrected domain for the finite classifier assumption.
-/
class SpinHalfKleinMultiplierClassifier
    [ProjectiveMultiplierClassGroup KleinFour Z2ProjectiveClass] : Prop where
  spinHalfKlein_class :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        spinHalfKleinMultiplier =
      Z2ProjectiveClass.spinHalf

/-- The calibrated restricted-multiplier class of the Klein/Pauli spin-half multiplier. -/
theorem spinHalfKlein_projectiveMultiplierClass
    [ProjectiveMultiplierClassGroup KleinFour Z2ProjectiveClass]
    [SpinHalfKleinMultiplierClassifier] :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        spinHalfKleinMultiplier =
      Z2ProjectiveClass.spinHalf :=
  SpinHalfKleinMultiplierClassifier.spinHalfKlein_class

/-- The concrete Klein-four multiplier classifier supplies the spin-half calibration. -/
noncomputable instance spinHalfKleinMultiplierClassifierConcrete :
    SpinHalfKleinMultiplierClassifier where
  spinHalfKlein_class := spinHalfKlein_projectiveMultiplierClass_concrete

/--
Hom-space MPS contradiction using the concrete restricted multiplier
classifier for the Klein/Pauli spin-half cocycle.
-/
theorem hom_mps_tensor_multiplier_lsm_of_spinHalfKlein_physical_multiplier
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    (D : HomMPSTensorMultiplierCovariance KleinFour VL VR Z2ProjectiveClass)
    (hvirtual :
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          D.virtualLeftMultiplier =
        projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          D.virtualRightMultiplier)
    (hphysical_multiplier :
      D.physicalMultiplier.cocycle = spinHalfKleinMultiplier.cocycle) :
    False := by
  have hphysical :
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          D.physicalMultiplier =
        Z2ProjectiveClass.spinHalf := by
    calc
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          D.physicalMultiplier =
        projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          spinHalfKleinMultiplier := by
            exact projectiveMultiplierClass_congr hphysical_multiplier
      _ = Z2ProjectiveClass.spinHalf :=
            spinHalfKlein_projectiveMultiplierClass_concrete
  exact hom_mps_tensor_multiplier_lsm_z2_spinHalf D hvirtual hphysical

/--
Corrected reduced MPS endpoint for the concrete Klein/Pauli spin-half
multiplier route.

Compared with `SpinHalfKleinReductionData`, this version uses the restricted
multiplier classifier and therefore does not require the impossible raw
cochain classifier calibration.
-/
structure SpinHalfKleinMultiplierReductionData
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] where
  homTensor : HomMPSTensorMultiplierCovariance KleinFour VL VR Z2ProjectiveClass
  translation_virtual_class :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftMultiplier =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        homTensor.virtualRightMultiplier
  physical_spinHalf_multiplier :
    homTensor.physicalMultiplier.cocycle = spinHalfKleinMultiplier.cocycle

/--
Any completed Klein/Pauli spin-half reduced data in the restricted multiplier
route gives the MPS LSM contradiction.
-/
theorem spinHalfKlein_multiplier_lsm_contradiction_of_reduction
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    (D : SpinHalfKleinMultiplierReductionData VL VR) :
    False :=
  hom_mps_tensor_multiplier_lsm_of_spinHalfKlein_physical_multiplier
    D.homTensor D.translation_virtual_class D.physical_spinHalf_multiplier

/-- The corrected restricted-multiplier Klein/Pauli reduced data cannot exist. -/
theorem no_spinHalfKlein_multiplier_reduction_data
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] :
    ¬ Nonempty (SpinHalfKleinMultiplierReductionData VL VR) := by
  rintro ⟨D⟩
  exact spinHalfKlein_multiplier_lsm_contradiction_of_reduction D

/--
Klein-subgroup-detected MPS contradiction for a larger symmetry group.

The homomorphism `φ : KleinFour →* G` is the formal placeholder for embedding
the Pauli `π`-rotation subgroup into a larger physical symmetry group such as
`SO(3)`.  The theorem only needs the restricted physical multiplier to be the
concrete Pauli/Klein spin-half multiplier.
-/
theorem hom_mps_tensor_multiplier_lsm_of_klein_subgroup_physical_multiplier
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    (D : HomMPSTensorMultiplierCovariance G VL VR Z2ProjectiveClass)
    (hvirtual :
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.virtualLeftMultiplier.pullback φ) =
        projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.virtualRightMultiplier.pullback φ))
    (hphysical_pullback :
      (D.physicalMultiplier.pullback φ).cocycle = spinHalfKleinMultiplier.cocycle) :
    False := by
  have hphysical :
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.physicalMultiplier.pullback φ) =
        Z2ProjectiveClass.spinHalf := by
    calc
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.physicalMultiplier.pullback φ) =
        projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          spinHalfKleinMultiplier := by
            exact projectiveMultiplierClass_congr hphysical_pullback
      _ = Z2ProjectiveClass.spinHalf :=
            spinHalfKlein_projectiveMultiplierClass_concrete
  exact hom_mps_tensor_multiplier_lsm_z2_spinHalf_of_pullback
    (K := KleinFour) (G := G) φ D hvirtual hphysical

/--
Reduced MPS data detected on a Klein-four subgroup of a larger symmetry group.

This is the formal bridge from an eventual `SO(3)`/`SU(2)` physical symmetry
model to the already-proved finite Pauli/Klein multiplier detector.
-/
structure KleinSubgroupMultiplierReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  homTensor : HomMPSTensorMultiplierCovariance G VL VR Z2ProjectiveClass
  translation_virtual_class_on_klein :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        (homTensor.virtualLeftMultiplier.pullback kleinHom) =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        (homTensor.virtualRightMultiplier.pullback kleinHom)
  physical_spinHalf_on_klein :
    (homTensor.physicalMultiplier.pullback kleinHom).cocycle =
      spinHalfKleinMultiplier.cocycle

/--
Any completed larger-group reduced data whose physical class restricts to the
Pauli/Klein spin-half multiplier is contradictory.
-/
theorem klein_subgroup_multiplier_lsm_contradiction_of_reduction
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinSubgroupMultiplierReductionData G VL VR) :
    False :=
  hom_mps_tensor_multiplier_lsm_of_klein_subgroup_physical_multiplier
    D.kleinHom D.homTensor D.translation_virtual_class_on_klein
    D.physical_spinHalf_on_klein

/-- No completed Klein-subgroup-detected reduced MPS data can exist. -/
theorem no_klein_subgroup_multiplier_reduction_data
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty (KleinSubgroupMultiplierReductionData G VL VR) := by
  rintro ⟨D⟩
  exact klein_subgroup_multiplier_lsm_contradiction_of_reduction D

/--
Representation-level reduced MPS data detected on a Klein-four subgroup of a
larger symmetry group.

Unlike `KleinSubgroupMultiplierReductionData`, this structure does not ask for
separate multiplier witnesses.  They are extracted from the projective
representations.
-/
structure KleinSubgroupRepReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  homTensor : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass
  translation_virtual_class_on_klein :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        (homTensor.virtualLeftRep.toMultiplier.pullback kleinHom) =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        (homTensor.virtualRightRep.toMultiplier.pullback kleinHom)
  physical_spinHalf_on_klein :
    ((homTensor.physicalRep.toMultiplierOfNonzero homTensor.nonzero).pullback
        kleinHom).cocycle =
      spinHalfKleinMultiplier.cocycle

/--
Any completed larger-group representation-level reduced data whose physical
class restricts to the Pauli/Klein spin-half multiplier is contradictory.
-/
theorem klein_subgroup_rep_lsm_contradiction_of_reduction
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinSubgroupRepReductionData G VL VR) :
    False := by
  have hphysical :
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          ((D.homTensor.physicalRep.toMultiplierOfNonzero D.homTensor.nonzero).pullback
            D.kleinHom) =
        Z2ProjectiveClass.spinHalf := by
    calc
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          ((D.homTensor.physicalRep.toMultiplierOfNonzero D.homTensor.nonzero).pullback
            D.kleinHom) =
        projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          spinHalfKleinMultiplier := by
            exact projectiveMultiplierClass_congr D.physical_spinHalf_on_klein
      _ = Z2ProjectiveClass.spinHalf :=
            spinHalfKlein_projectiveMultiplierClass_concrete
  exact hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback
    D.kleinHom D.homTensor D.translation_virtual_class_on_klein hphysical

/-- No completed Klein-subgroup-detected representation-level reduced data can exist. -/
theorem no_klein_subgroup_rep_reduction_data
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty (KleinSubgroupRepReductionData G VL VR) := by
  rintro ⟨D⟩
  exact klein_subgroup_rep_lsm_contradiction_of_reduction D

/--
Representation-level subgroup-detected MPS contradiction stated directly in
terms of the physical projective-representation cocycle.

This is the same obstruction as
`hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback`, but callers only need to
identify the restricted physical cocycle with the concrete Pauli/Klein cocycle;
the associated multiplier is extracted internally from the nonzero Hom tensor.
-/
theorem hom_mps_tensor_rep_lsm_of_klein_subgroup_physical_cocycle
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    (D : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass)
    (hvirtual :
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.virtualLeftRep.toMultiplier.pullback φ) =
        projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.virtualRightRep.toMultiplier.pullback φ))
    (hphysical_cocycle :
      (D.physicalRep.pullback φ).cocycle =
        spinHalfKleinProjectiveRep.cocycle) :
    False := by
  have hphysical :=
    projectiveRep_klein_pullback_class_eq_spinHalf_of_cocycle
      φ D.physicalRep D.nonzero hphysical_cocycle
  exact hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback
    φ D hvirtual hphysical

/--
Representation-level reduced MPS data whose physical spin-half input is stated
as equality of restricted projective-representation cocycles.
-/
structure KleinSubgroupPhysicalCocycleReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  homTensor : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass
  translation_virtual_class_on_klein :
    projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        (homTensor.virtualLeftRep.toMultiplier.pullback kleinHom) =
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
        (homTensor.virtualRightRep.toMultiplier.pullback kleinHom)
  physical_cocycle_on_klein :
    (homTensor.physicalRep.pullback kleinHom).cocycle =
      spinHalfKleinProjectiveRep.cocycle

/--
Any completed larger-group representation-level reduced data whose physical
cocycle restricts to the Pauli/Klein spin-half cocycle is contradictory.
-/
theorem klein_subgroup_physical_cocycle_lsm_contradiction_of_reduction
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinSubgroupPhysicalCocycleReductionData G VL VR) :
    False :=
  hom_mps_tensor_rep_lsm_of_klein_subgroup_physical_cocycle
    D.kleinHom D.homTensor D.translation_virtual_class_on_klein
    D.physical_cocycle_on_klein

/--
No completed Klein-subgroup-detected representation-level reduced data can
exist when its restricted physical cocycle is the Pauli/Klein spin-half cocycle.
-/
theorem no_klein_subgroup_physical_cocycle_reduction_data
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty (KleinSubgroupPhysicalCocycleReductionData G VL VR) := by
  rintro ⟨D⟩
  exact klein_subgroup_physical_cocycle_lsm_contradiction_of_reduction D

/--
Ambient-group representation-level MPS contradiction detected on a Klein-four
subgroup.

This version accepts the translation/MPS virtual-class equality in the ambient
group `G`.  The extra `hclass_pullback` hypothesis records the cohomological
restriction fact that the chosen `Z₂` class label is preserved by pulling
multipliers back along `φ : KleinFour →* G`.
-/
theorem hom_mps_tensor_rep_lsm_of_ambient_virtual_class_and_klein_physical_cocycle
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    (D : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass)
    (hclass_pullback :
      ∀ ω : ProjectiveMultiplier G,
        projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
            (ω.pullback φ) =
          projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass) ω)
    (hvirtual_ambient :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.toMultiplier =
        projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightRep.toMultiplier)
    (hphysical_cocycle :
      (D.physicalRep.pullback φ).cocycle =
        spinHalfKleinProjectiveRep.cocycle) :
    False := by
  have hvirtual_on_klein :
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.virtualLeftRep.toMultiplier.pullback φ) =
        projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.virtualRightRep.toMultiplier.pullback φ) := by
    rw [hclass_pullback D.virtualLeftRep.toMultiplier,
      hclass_pullback D.virtualRightRep.toMultiplier,
      hvirtual_ambient]
  exact hom_mps_tensor_rep_lsm_of_klein_subgroup_physical_cocycle
    φ D hvirtual_on_klein hphysical_cocycle

/--
Ambient-group reduced MPS data detected on a Klein-four subgroup, with
translation equality stated before restriction.

The field `class_pullback` is the finite-subgroup cohomology bridge: it says the
selected `Z₂` class map is compatible with restricting projective multipliers
along the chosen Klein subgroup.
-/
structure KleinDetectedAmbientPhysicalCocycleReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  homTensor : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass
  class_pullback :
    ∀ ω : ProjectiveMultiplier G,
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (ω.pullback kleinHom) =
        projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass) ω
  translation_virtual_class :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.toMultiplier
  physical_cocycle_on_klein :
    (homTensor.physicalRep.pullback kleinHom).cocycle =
      spinHalfKleinProjectiveRep.cocycle

/--
Any completed ambient representation-level reduced data whose physical cocycle
restricts to the Pauli/Klein spin-half cocycle is contradictory.
-/
theorem klein_detected_ambient_physical_cocycle_lsm_contradiction_of_reduction
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinDetectedAmbientPhysicalCocycleReductionData G VL VR) :
    False :=
  hom_mps_tensor_rep_lsm_of_ambient_virtual_class_and_klein_physical_cocycle
    D.kleinHom D.homTensor D.class_pullback D.translation_virtual_class
    D.physical_cocycle_on_klein

/--
No completed ambient representation-level reduced data can exist under the
finite Klein subgroup spin-half detector hypotheses.
-/
theorem no_klein_detected_ambient_physical_cocycle_reduction_data
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty (KleinDetectedAmbientPhysicalCocycleReductionData G VL VR) := by
  rintro ⟨D⟩
  exact klein_detected_ambient_physical_cocycle_lsm_contradiction_of_reduction D

/--
Ambient-group representation-level MPS contradiction using a typeclass
cohomology-restriction interface.

Compared with
`hom_mps_tensor_rep_lsm_of_ambient_virtual_class_and_klein_physical_cocycle`,
the pullback compatibility of the `Z₂` multiplier class map is supplied by the
`ProjectiveMultiplierClassPullbackCompatible` instance for `φ`.
-/
theorem hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_cocycle
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass)
    (hvirtual_ambient :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.toMultiplier =
        projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightRep.toMultiplier)
    (hphysical_cocycle :
      (D.physicalRep.pullback φ).cocycle =
        spinHalfKleinProjectiveRep.cocycle) :
    False :=
  hom_mps_tensor_rep_lsm_of_ambient_virtual_class_and_klein_physical_cocycle
    φ D
    (fun ω =>
      projectiveMultiplierClass_pullback
        (Class := Z2ProjectiveClass) φ ω)
    hvirtual_ambient hphysical_cocycle

/--
Ambient-group representation-level MPS contradiction using the restricted Klein
commutator sign as the physical spin-half detector.

Compared with
`hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_cocycle`,
this theorem only requires the extracted physical multiplier to have Klein
commutator detector `-1` after restriction along `φ`.
-/
theorem hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_commutator
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass)
    (hvirtual_ambient :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.toMultiplier =
        projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightRep.toMultiplier)
    (hphysical_commutator :
      kleinMultiplierCommutator
          ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
        (-1 : ℂˣ)) :
    False := by
  have hvirtual_on_klein :
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.virtualLeftRep.toMultiplier.pullback φ) =
        projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          (D.virtualRightRep.toMultiplier.pullback φ) := by
    rw [projectiveMultiplierClass_pullback (Class := Z2ProjectiveClass) φ
          D.virtualLeftRep.toMultiplier,
      projectiveMultiplierClass_pullback (Class := Z2ProjectiveClass) φ
          D.virtualRightRep.toMultiplier,
      hvirtual_ambient]
  have hphysical :
      projectiveMultiplierClass (G := KleinFour) (Class := Z2ProjectiveClass)
          ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
        Z2ProjectiveClass.spinHalf := by
    change
      kleinMultiplierClass
          ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
        Z2ProjectiveClass.spinHalf
    simp [kleinMultiplierClass, hphysical_commutator]
  exact hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback
    φ D hvirtual_on_klein hphysical

/--
Ambient-group representation-level MPS contradiction from anticommuting
restricted Klein projective representatives.

This is the lift-level form of the commutator detector: the physical input is
the linear-map anticommutation equation for the two restricted representatives,
which implies the restricted Klein multiplier commutator sign `-1`.
-/
theorem hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (φ : KleinFour →* G)
    [ProjectiveMultiplierClassPullbackCompatible (Class := Z2ProjectiveClass) φ]
    (D : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass)
    (hvirtual_ambient :
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualLeftRep.toMultiplier =
        projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
          D.virtualRightRep.toMultiplier)
    (hphysical_anticommute :
      KleinProjectiveRepresentativesAnticommute φ D.physicalRep) :
    False := by
  have hphysical_commutator :
      kleinMultiplierCommutator
          ((D.physicalRep.toMultiplierOfNonzero D.nonzero).pullback φ) =
        (-1 : ℂˣ) :=
    projectiveRep_klein_commutator_eq_neg_one_of_anticommute
      φ D.physicalRep D.nonzero hphysical_anticommute
  exact
    hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_commutator
      φ D hvirtual_ambient hphysical_commutator

/--
Ambient-group reduced MPS data whose cohomology-restriction compatibility is a
named typeclass-style field.

This is the version expected after a later ambient cohomology theorem: once that
theorem provides `ProjectiveMultiplierClassPullbackCompatible kleinHom`, the
remaining fields are the usual Hom tensor, ambient translation equality, and
restricted physical spin-half cocycle.
-/
structure KleinDetectedCompatibleAmbientPhysicalCocycleReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  class_pullback_compatible :
    ProjectiveMultiplierClassPullbackCompatible
      (Class := Z2ProjectiveClass) kleinHom
  homTensor : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass
  translation_virtual_class :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.toMultiplier
  physical_cocycle_on_klein :
    (homTensor.physicalRep.pullback kleinHom).cocycle =
      spinHalfKleinProjectiveRep.cocycle

/--
Any completed compatible ambient representation-level reduced data whose
physical cocycle restricts to the Pauli/Klein spin-half cocycle is contradictory.
-/
theorem klein_detected_compatible_ambient_physical_cocycle_lsm_contradiction_of_reduction
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinDetectedCompatibleAmbientPhysicalCocycleReductionData G VL VR) :
    False := by
  letI := D.class_pullback_compatible
  exact
    hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_cocycle
      D.kleinHom D.homTensor D.translation_virtual_class
      D.physical_cocycle_on_klein

/--
No completed compatible ambient representation-level reduced data can exist
under the finite Klein subgroup spin-half detector hypotheses.
-/
theorem no_klein_detected_compatible_ambient_physical_cocycle_reduction_data
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (KleinDetectedCompatibleAmbientPhysicalCocycleReductionData G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_compatible_ambient_physical_cocycle_lsm_contradiction_of_reduction D

/--
Ambient-group reduced MPS data whose physical spin-half input is the restricted
Klein commutator detector value `-1`.

This is the compact finite-subgroup detector expected from the physical
`SO(3)`/`SU(2)` double-cover picture: the restricted Klein subgroup sees the
nontrivial central sign through the projective commutator, while the ambient
cohomology-restriction compatibility is still recorded as explicit data.
-/
structure KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  class_pullback_compatible :
    ProjectiveMultiplierClassPullbackCompatible
      (Class := Z2ProjectiveClass) kleinHom
  homTensor : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass
  translation_virtual_class :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.toMultiplier
  physical_commutator_on_klein :
    kleinMultiplierCommutator
        ((homTensor.physicalRep.toMultiplierOfNonzero homTensor.nonzero).pullback
          kleinHom) =
      (-1 : ℂˣ)

/--
Any completed compatible ambient representation-level reduced data whose
physical restricted Klein commutator detector is `-1` is contradictory.
-/
theorem klein_detected_compatible_ambient_physical_commutator_lsm_contradiction_of_reduction
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData G VL VR) :
    False := by
  letI := D.class_pullback_compatible
  exact
    hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_commutator
      D.kleinHom D.homTensor D.translation_virtual_class
      D.physical_commutator_on_klein

/--
No completed compatible ambient representation-level reduced data can exist when
the physical spin-half input is supplied by the restricted Klein commutator sign.
-/
theorem no_klein_detected_compatible_ambient_physical_commutator_reduction_data
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_compatible_ambient_physical_commutator_lsm_contradiction_of_reduction D

/--
Ambient-group reduced MPS data whose physical spin-half input is the
anticommutation of the two restricted Klein projective representatives.

This is the closest current interface to the usual double-cover statement: the
commuting physical Klein elements are represented projectively by operators that
anticommute by the central sign.
-/
structure KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData
    (G : Type uG) [Group G]
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] where
  kleinHom : KleinFour →* G
  class_pullback_compatible :
    ProjectiveMultiplierClassPullbackCompatible
      (Class := Z2ProjectiveClass) kleinHom
  homTensor : HomMPSTensorRepCovariance G VL VR Z2ProjectiveClass
  translation_virtual_class :
    projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.toMultiplier =
      projectiveMultiplierClass (G := G) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.toMultiplier
  physical_anticommuting_on_klein :
    KleinProjectiveRepresentativesAnticommute kleinHom homTensor.physicalRep

/--
Any completed compatible ambient representation-level reduced data whose
physical restricted Klein representatives anticommute is contradictory.
-/
theorem klein_detected_compatible_ambient_anticommuting_physical_lsm_contradiction_of_reduction
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass]
    (D : KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData G VL VR) :
    False := by
  letI := D.class_pullback_compatible
  exact
    hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
      D.kleinHom D.homTensor D.translation_virtual_class
      D.physical_anticommuting_on_klein

/--
No completed compatible ambient representation-level reduced data can exist when
the physical spin-half input is supplied by anticommuting restricted Klein
representatives.
-/
theorem no_klein_detected_compatible_ambient_anticommuting_physical_reduction_data
    {G : Type uG} [Group G]
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL] [Nontrivial VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR] [Nontrivial VR]
    [ProjectiveMultiplierClassGroup G Z2ProjectiveClass] :
    ¬ Nonempty
      (KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData G VL VR) := by
  rintro ⟨D⟩
  exact
    klein_detected_compatible_ambient_anticommuting_physical_lsm_contradiction_of_reduction D

/--
No classifier satisfying the current raw-cochain `classOf_mul_inv` interface can
assign the concrete Klein/Pauli cocycle to the nontrivial `Z₂` class.
-/
theorem no_spinHalfKleinCocycleClassifier
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass] :
    ¬ SpinHalfKleinCocycleClassifier := by
  intro hclassifier
  letI := hclassifier
  have hzero :=
    spinHalfKlein_projectiveCocycleClass_eq_zero_of_raw_cochain_classifier
  have hspin := spinHalfKlein_projectiveCocycleClass
  exact Z2ProjectiveClass.spinHalf_ne_zero (hspin.symm.trans hzero)

/--
The concrete reduced data for the Klein/Pauli spin-half MPS endpoint.

Compared with `TraditionalLSMReductionData`, this replaces the abstract
`physical_spinHalf` field by:

* equality of the physical cocycle with the concrete Klein/Pauli cocycle;
* calibration of the chosen cocycle-class map on that concrete cocycle.
-/
structure SpinHalfKleinReductionData
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass] where
  homTensor : HomMPSTensorCovariance KleinFour VL VR Z2ProjectiveClass
  translation_virtual_class :
    projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.cocycle =
      projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.cocycle
  physical_cocycle :
    homTensor.physicalRep.cocycle = spinHalfKleinProjectiveRep.cocycle
  spinHalf_class :
    projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
        spinHalfKleinProjectiveRep.cocycle =
      Z2ProjectiveClass.spinHalf

namespace SpinHalfKleinReductionData

/-- Convert concrete Klein/Pauli reduced data to the abstract final MPS interface. -/
noncomputable def toTraditionalLSMReductionData
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    (D : SpinHalfKleinReductionData VL VR) :
    TraditionalLSMReductionData KleinFour VL VR where
  homTensor := D.homTensor
  translation_virtual_class := D.translation_virtual_class
  physical_spinHalf := by
    rw [D.physical_cocycle, D.spinHalf_class]

end SpinHalfKleinReductionData

/--
Concrete Klein/Pauli MPS reduction data is contradictory.
-/
theorem spinHalfKlein_lsm_contradiction_of_reduction
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    (D : SpinHalfKleinReductionData VL VR) :
    False :=
  traditional_lsm_contradiction_of_reduction
    (D.toTraditionalLSMReductionData)

/--
There is no complete translation-invariant Hom-space MPS reduction whose
physical cocycle is the concrete Klein/Pauli spin-half cocycle and whose
cocycle-class map calibrates that cocycle as the nontrivial `Z₂` class.
-/
theorem no_spinHalfKlein_reduction_data
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass] :
    ¬ Nonempty (SpinHalfKleinReductionData VL VR) := by
  rintro ⟨D⟩
  exact spinHalfKlein_lsm_contradiction_of_reduction D

/--
Concrete Klein/Pauli reduced data under a calibrated cocycle-classifier
assumption.  Unlike `SpinHalfKleinReductionData`, the classifier calibration is
not repeated as a field.
-/
structure CalibratedSpinHalfKleinReductionData
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    [SpinHalfKleinCocycleClassifier] where
  homTensor : HomMPSTensorCovariance KleinFour VL VR Z2ProjectiveClass
  translation_virtual_class :
    projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
        homTensor.virtualLeftRep.cocycle =
      projectiveCocycleClass (G := KleinFour) (Class := Z2ProjectiveClass)
        homTensor.virtualRightRep.cocycle
  physical_cocycle :
    homTensor.physicalRep.cocycle = spinHalfKleinProjectiveRep.cocycle

namespace CalibratedSpinHalfKleinReductionData

/-- Add the classifier calibration field to obtain `SpinHalfKleinReductionData`. -/
noncomputable def toSpinHalfKleinReductionData
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    [SpinHalfKleinCocycleClassifier]
    (D : CalibratedSpinHalfKleinReductionData VL VR) :
    SpinHalfKleinReductionData VL VR where
  homTensor := D.homTensor
  translation_virtual_class := D.translation_virtual_class
  physical_cocycle := D.physical_cocycle
  spinHalf_class := spinHalfKlein_projectiveCocycleClass

end CalibratedSpinHalfKleinReductionData

/--
Calibrated concrete Klein/Pauli MPS reduction data is contradictory.
-/
theorem calibrated_spinHalfKlein_lsm_contradiction_of_reduction
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    [SpinHalfKleinCocycleClassifier]
    (D : CalibratedSpinHalfKleinReductionData VL VR) :
    False :=
  spinHalfKlein_lsm_contradiction_of_reduction
    D.toSpinHalfKleinReductionData

/--
There is no complete calibrated Klein/Pauli spin-half MPS reduction data.
-/
theorem no_calibrated_spinHalfKlein_reduction_data
    {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
    {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]
    [ProjectiveCocycleClassGroup KleinFour Z2ProjectiveClass]
    [SpinHalfKleinCocycleClassifier] :
    ¬ Nonempty (CalibratedSpinHalfKleinReductionData VL VR) := by
  rintro ⟨D⟩
  exact calibrated_spinHalfKlein_lsm_contradiction_of_reduction D

end LSM
