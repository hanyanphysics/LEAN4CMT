import LSM.MPS.HomTensorBridge
import LSM.MPS.SymmetricTensor
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Coordinate Hom-space tensors

This file bridges finite coordinate data to the Hom-space tensor used by the
MPS obstruction.  Given bases for the left and right virtual spaces and a
coefficient matrix, it constructs the linear map `VR →ₗ[ℂ] VL` whose columns
are those coefficients.

This is still not the injective MPS canonical theorem: the symmetry covariance
of the resulting linear map remains a hypothesis when converting to
`HomMPSTensorCovariance`.
-/

namespace LSM

universe uLI uRI uVL uVR uG uC
universe uP

/--
A finite-coordinate Hom tensor.  The coefficient `coeff i j` is the coefficient
of the left basis vector `i` in the image of the right basis vector `j`.
-/
structure CoordinateHomTensor
    (LeftIndex : Type uLI) (RightIndex : Type uRI)
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] where
  leftBasis : Module.Basis LeftIndex ℂ VL
  rightBasis : Module.Basis RightIndex ℂ VR
  coeff : LeftIndex → RightIndex → ℂ

namespace CoordinateHomTensor

variable {LeftIndex : Type uLI} {RightIndex : Type uRI}
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]

/-- The `j`th output column as a vector in the left virtual space. -/
noncomputable def column [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR) (j : RightIndex) : VL :=
  ∑ i : LeftIndex, T.coeff i j • T.leftBasis i

/--
The Hom-space linear map represented by the coordinate tensor.
-/
noncomputable def toLinearMap [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR) :
    VR →ₗ[ℂ] VL :=
  (T.rightBasis.constr ℂ) (T.column)

/--
The constructed linear map sends each right basis vector to its coefficient
column.
-/
@[simp]
theorem toLinearMap_apply_rightBasis [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR) (j : RightIndex) :
    T.toLinearMap (T.rightBasis j) = T.column j := by
  simp [toLinearMap]

/--
Column formula written without the auxiliary `column` definition.
-/
theorem toLinearMap_apply_rightBasis_eq_sum [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR) (j : RightIndex) :
    T.toLinearMap (T.rightBasis j) =
      ∑ i : LeftIndex, T.coeff i j • T.leftBasis i := by
  simp [column]

/--
If some coordinate coefficient is nonzero, then the associated Hom-space linear
map is nonzero.
-/
theorem toLinearMap_ne_zero_of_coeff_ne_zero [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    {i : LeftIndex} {j : RightIndex}
    (hcoeff : T.coeff i j ≠ 0) :
    T.toLinearMap ≠ 0 := by
  classical
  intro hzero
  have hcolumn : T.column j = 0 := by
    rw [← T.toLinearMap_apply_rightBasis j, hzero]
    rfl
  have hcoeff_zero : T.coeff i j = 0 := by
    have hcoord :=
      congrArg (fun v : VL => T.leftBasis.equivFun v i) hcolumn
    have hsum :
        (∑ x : LeftIndex, T.coeff x j * (Finsupp.single x 1) i) = 0 := by
      simpa [column] using hcoord
    have hcollapse :
        (∑ x : LeftIndex, T.coeff x j * (Finsupp.single x 1) i) =
          T.coeff i j := by
      rw [Fintype.sum_eq_single i]
      · simp
      · intro x hx
        have hsingle : (Finsupp.single x (1 : ℂ)) i = 0 :=
          Finsupp.single_eq_of_ne (Ne.symm hx)
        rw [hsingle, mul_zero]
    exact hcollapse.symm.trans hsum
  exact hcoeff hcoeff_zero

/--
For finite right index sets, the map is determined by the coordinates of the
input vector in the right basis.
-/
theorem toLinearMap_apply [Fintype LeftIndex] [Fintype RightIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR) (v : VR) :
    T.toLinearMap v =
      ∑ j : RightIndex, T.rightBasis.equivFun v j • T.column j := by
  simp [toLinearMap,
    Module.Basis.constr_apply_fintype (S := ℂ) T.rightBasis T.column v
  ]

/--
Package a coordinate Hom tensor as Hom-space MPS covariance data, once the
physical/virtual representations and pointwise covariance hypotheses are
supplied.
-/
noncomputable def toHomMPSTensorCovariance
    {G : Type uG} [Group G]
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v))))) :
    HomMPSTensorCovariance G VL VR Class where
  physicalRep := physicalRep
  virtualLeftRep := virtualLeftRep
  virtualRightRep := virtualRightRep
  tensor := T.toLinearMap
  nonzero := htensor_ne
  covariance_pointwise := covariance_pointwise
  coherent_covariance_pointwise := coherent_covariance_pointwise

@[simp]
theorem toHomMPSTensorCovariance_tensor
    {G : Type uG} [Group G]
    {Class : Type uC} [ProjectiveClassGroup Class]
    [ProjectiveCocycleClassGroup G Class]
    [Fintype LeftIndex]
    (T : CoordinateHomTensor LeftIndex RightIndex VL VR)
    (physicalRep : ProjectiveRep G (VR →ₗ[ℂ] VL))
    (virtualLeftRep : ProjectiveRep G VL)
    (virtualRightRep : ProjectiveRep G VR)
    (htensor_ne : T.toLinearMap ≠ 0)
    (covariance_pointwise :
      ∀ g v, physicalRep.ρ g T.toLinearMap v =
        virtualLeftRep.ρ g (T.toLinearMap ((virtualRightRep.ρ g).symm v)))
    (coherent_covariance_pointwise :
      ∀ g h v, physicalRep.ρ g (physicalRep.ρ h T.toLinearMap) v =
        virtualLeftRep.ρ g
          (virtualLeftRep.ρ h
            (T.toLinearMap
              ((virtualRightRep.ρ h).symm ((virtualRightRep.ρ g).symm v))))) :
    (T.toHomMPSTensorCovariance (G := G) (Class := Class)
      physicalRep virtualLeftRep virtualRightRep
      htensor_ne covariance_pointwise coherent_covariance_pointwise).tensor =
      T.toLinearMap :=
  rfl

end CoordinateHomTensor

/--
A physical-indexed coordinate MPS tensor with finite virtual coordinate data.

For each physical index `p`, the coefficients define a Hom-space tensor
`VR →ₗ[ℂ] VL`.
-/
structure PhysicalIndexedCoordinateTensor
    (Physical : Type uP)
    (LeftIndex : Type uLI) (RightIndex : Type uRI)
    (VL : Type uVL) [AddCommGroup VL] [Module ℂ VL]
    (VR : Type uVR) [AddCommGroup VR] [Module ℂ VR] where
  leftBasis : Module.Basis LeftIndex ℂ VL
  rightBasis : Module.Basis RightIndex ℂ VR
  coeff : Physical → LeftIndex → RightIndex → ℂ

namespace PhysicalIndexedCoordinateTensor

variable {Physical : Type uP}
variable {LeftIndex : Type uLI} {RightIndex : Type uRI}
variable {VL : Type uVL} [AddCommGroup VL] [Module ℂ VL]
variable {VR : Type uVR} [AddCommGroup VR] [Module ℂ VR]

/--
The raw `MPSTensor` interface obtained from the physical-indexed coefficient
family.
-/
def toMPSTensor (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR) :
    MPSTensor ℂ Physical LeftIndex RightIndex where
  coeff := T.coeff

/--
The coordinate Hom tensor associated with a fixed physical index.
-/
def homTensor
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical) :
    CoordinateHomTensor LeftIndex RightIndex VL VR where
  leftBasis := T.leftBasis
  rightBasis := T.rightBasis
  coeff := T.coeff p

@[simp]
theorem homTensor_coeff
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical) (i : LeftIndex) (j : RightIndex) :
    (T.homTensor p).coeff i j = T.coeff p i j :=
  rfl

/--
The Hom-space map associated with a fixed physical index.
-/
noncomputable def homMap [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical) :
    VR →ₗ[ℂ] VL :=
  (T.homTensor p).toLinearMap

/--
The physical-indexed Hom map sends each right basis vector to the coefficient
column for that physical index.
-/
@[simp]
theorem homMap_apply_rightBasis [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical) (j : RightIndex) :
    T.homMap p (T.rightBasis j) =
      ∑ i : LeftIndex, T.coeff p i j • T.leftBasis i := by
  simpa [homMap, homTensor] using
    CoordinateHomTensor.toLinearMap_apply_rightBasis_eq_sum (T.homTensor p) j

/--
If a selected physical-index coefficient is nonzero, then the corresponding
Hom-space map is nonzero.
-/
theorem homMap_ne_zero_of_coeff_ne_zero [Fintype LeftIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    {p : Physical} {i : LeftIndex} {j : RightIndex}
    (hcoeff : T.coeff p i j ≠ 0) :
    T.homMap p ≠ 0 := by
  simpa [homMap, homTensor] using
    CoordinateHomTensor.toLinearMap_ne_zero_of_coeff_ne_zero
      (T.homTensor p) (i := i) (j := j) (by simpa using hcoeff)

/--
For finite right index sets, the physical-indexed Hom map is determined by
right-basis coordinates of the input.
-/
theorem homMap_apply [Fintype LeftIndex] [Fintype RightIndex]
    (T : PhysicalIndexedCoordinateTensor Physical LeftIndex RightIndex VL VR)
    (p : Physical) (v : VR) :
    T.homMap p v =
      ∑ j : RightIndex,
        T.rightBasis.equivFun v j •
          (∑ i : LeftIndex, T.coeff p i j • T.leftBasis i) := by
  simp [homMap, CoordinateHomTensor.toLinearMap_apply, homTensor,
    CoordinateHomTensor.column]

end PhysicalIndexedCoordinateTensor

end LSM
