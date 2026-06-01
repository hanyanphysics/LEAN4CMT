import LSM.Basic.TensorProduct
import LSM.LSM.InvariantSubspace
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite-size anomaly obstruction

This file starts the finite-size anomaly route.  It isolates the algebraic
core used in LSM-style arguments: if two symmetry operators commute only up to
a nontrivial scalar phase, then they cannot have a nonzero common eigenvector.

The intended later use is to prove that concrete finite-chain operators obey a
commutation relation with phase `ω ^ L`; the obstruction then follows from
`ω ^ L ≠ 1`, or equivalently from `orderOf ω ∤ L`.
-/

namespace LSM

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

open scoped TensorProduct

/--
A nonzero vector which is a simultaneous eigenvector for two invertible linear
operators.

This is the right algebraic condition for a one-dimensional invariant subspace:
the operators may act by phases, not necessarily by the scalar `1`.
-/
def CommonEigenvectorFor (left right : H ≃ₗ[ℂ] H) (v : H) : Prop :=
  v ≠ 0 ∧
    ∃ χLeft χRight : ℂˣ,
      left v = (χLeft : ℂ) • v ∧ right v = (χRight : ℂ) • v

/--
A nonzero line preserved by two invertible operators.
-/
def InvariantStateLineFor (left right : H ≃ₗ[ℂ] H) (v : H) : Prop :=
  v ≠ 0 ∧ left v ∈ ℂ ∙ v ∧ right v ∈ ℂ ∙ v

/--
An abstract unique invariant state line.

`State` is an abstract predicate for the relevant physical subspace, for
example a ground-state subspace or a symmetric state sector.  The predicate
says that all such states lie in the line spanned by `v`, and that both anomaly
operators preserve the predicate.
-/
def UniqueInvariantStateLineFor
    (left right : H ≃ₗ[ℂ] H) (State : H → Prop) (v : H) : Prop :=
  v ≠ 0 ∧ State v ∧
    (∀ w, State w → w ∈ ℂ ∙ v) ∧
    (∀ w, State w → State (left w)) ∧
    (∀ w, State w → State (right w))

/--
A finite-size anomaly pair: two invertible operators whose commutator is a
scalar phase.
-/
structure FiniteSizeAnomaly (H : Type*) [AddCommGroup H] [Module ℂ H] where
  left : H ≃ₗ[ℂ] H
  right : H ≃ₗ[ℂ] H
  phase : ℂˣ
  commutation :
    left.toLinearMap.comp right.toLinearMap =
      (phase : ℂ) • right.toLinearMap.comp left.toLinearMap

/--
The tensor power of a local invertible operator on an `L`-site chain.
-/
noncomputable def tensorPowerOperator {L : ℕ} (op : H ≃ₗ[ℂ] H) :
    ChainHilbert L H ≃ₗ[ℂ] ChainHilbert L H :=
  PiTensorProduct.congr fun _ : Fin L => op

@[simp]
theorem tensorPowerOperator_tprod {L : ℕ} (op : H ≃ₗ[ℂ] H) (f : Fin L → H) :
    tensorPowerOperator (L := L) op (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ (fun i => op (f i)) := by
  simp [tensorPowerOperator]

theorem tensorPowerOperator_toLinearMap {L : ℕ} (op : H ≃ₗ[ℂ] H) :
    (tensorPowerOperator (L := L) op).toLinearMap =
      PiTensorProduct.map (fun _ : Fin L => op.toLinearMap) := by
  rfl

/--
Scaling the same local linear map at every site scales the global tensor-power
map by the `L`th power of the scalar.
-/
theorem tensorPower_map_const_smul {L : ℕ} (c : ℂ) (op : H →ₗ[ℂ] H) :
    PiTensorProduct.map (fun _ : Fin L => c • op) =
      c ^ L • PiTensorProduct.map (fun _ : Fin L => op) := by
  classical
  have h :=
    (PiTensorProduct.mapMultilinear ℂ (fun _ : Fin L => H) (fun _ : Fin L => H)).map_smul_univ
      (fun _ : Fin L => c) (fun _ : Fin L => op)
  simpa [PiTensorProduct.mapMultilinear, Fintype.card_fin] using h

/--
Concrete finite-chain anomaly relation.

If local operators obey `left * right = ω • right * left`, then their tensor
powers over an `L`-site chain obey the commutation relation with phase `ω ^ L`.
-/
theorem tensorPowerOperator_commutation {L : ℕ}
    (left right : H ≃ₗ[ℂ] H) (ω : ℂˣ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (ω : ℂ) • right.toLinearMap.comp left.toLinearMap) :
    (tensorPowerOperator (L := L) left).toLinearMap.comp
        (tensorPowerOperator (L := L) right).toLinearMap =
      ((ω ^ L : ℂˣ) : ℂ) •
        (tensorPowerOperator (L := L) right).toLinearMap.comp
          (tensorPowerOperator (L := L) left).toLinearMap := by
  classical
  calc
    (tensorPowerOperator (L := L) left).toLinearMap.comp
        (tensorPowerOperator (L := L) right).toLinearMap
        =
      PiTensorProduct.map (fun _ : Fin L => left.toLinearMap.comp right.toLinearMap) := by
        rw [tensorPowerOperator_toLinearMap, tensorPowerOperator_toLinearMap]
        exact (PiTensorProduct.map_comp
          (g := fun _ : Fin L => left.toLinearMap)
          (f := fun _ : Fin L => right.toLinearMap)).symm
    _ =
      PiTensorProduct.map
        (fun _ : Fin L => (ω : ℂ) • right.toLinearMap.comp left.toLinearMap) := by
        exact congrArg
          (fun op : H →ₗ[ℂ] H => PiTensorProduct.map (fun _ : Fin L => op)) hcomm
    _ =
      ((ω ^ L : ℂˣ) : ℂ) •
        PiTensorProduct.map (fun _ : Fin L => right.toLinearMap.comp left.toLinearMap) := by
        simpa using tensorPower_map_const_smul (L := L) (c := (ω : ℂ))
          (op := right.toLinearMap.comp left.toLinearMap)
    _ =
      ((ω ^ L : ℂˣ) : ℂ) •
        (tensorPowerOperator (L := L) right).toLinearMap.comp
          (tensorPowerOperator (L := L) left).toLinearMap := by
        rw [tensorPowerOperator_toLinearMap, tensorPowerOperator_toLinearMap]
        rw [← PiTensorProduct.map_comp
          (g := fun _ : Fin L => right.toLinearMap)
          (f := fun _ : Fin L => left.toLinearMap)]

/--
Tensoring a local anomalous pair over `L` sites gives a concrete finite-chain
anomalous pair whose phase is the `L`th power of the local phase.
-/
noncomputable def tensorPowerAnomaly {L : ℕ} (A : FiniteSizeAnomaly H) :
    FiniteSizeAnomaly (ChainHilbert L H) where
  left := tensorPowerOperator (L := L) A.left
  right := tensorPowerOperator (L := L) A.right
  phase := A.phase ^ L
  commutation := tensorPowerOperator_commutation A.left A.right A.phase A.commutation

namespace CommonEigenvectorFor

/--
An invariant nonzero line gives a common eigenvector.  The eigenvalues are
nonzero because the operators are invertible.
-/
theorem of_invariant_state_line
    (left right : H ≃ₗ[ℂ] H) {v : H}
    (hline : InvariantStateLineFor left right v) :
    CommonEigenvectorFor left right v := by
  rcases hline with ⟨hv_ne, hleft_mem, hright_mem⟩
  rcases Submodule.mem_span_singleton.mp hleft_mem with ⟨χLeft, hχLeft⟩
  rcases Submodule.mem_span_singleton.mp hright_mem with ⟨χRight, hχRight⟩
  have hleft_ne : left v ≠ 0 := by
    intro hzero
    exact hv_ne (left.injective (by simpa using hzero))
  have hright_ne : right v ≠ 0 := by
    intro hzero
    exact hv_ne (right.injective (by simpa using hzero))
  have hχLeft_ne : χLeft ≠ 0 := by
    intro hzero
    exact hleft_ne (by simpa [hzero] using hχLeft.symm)
  have hχRight_ne : χRight ≠ 0 := by
    intro hzero
    exact hright_ne (by simpa [hzero] using hχRight.symm)
  refine ⟨hv_ne, Units.mk0 χLeft hχLeft_ne, Units.mk0 χRight hχRight_ne, ?_, ?_⟩
  · simpa using hχLeft.symm
  · simpa using hχRight.symm

/--
An abstract unique invariant state line gives a common eigenvector of the
operators preserving it.
-/
theorem of_unique_invariant_state_line
    (left right : H ≃ₗ[ℂ] H) {State : H → Prop} {v : H}
    (hline : UniqueInvariantStateLineFor left right State v) :
    CommonEigenvectorFor left right v := by
  rcases hline with ⟨hv_ne, hv_state, hspan, hleft, hright⟩
  exact of_invariant_state_line left right
    ⟨hv_ne, hspan (left v) (hleft v hv_state), hspan (right v) (hright v hv_state)⟩

/--
A one-dimensional invariant set gives a common eigenvector.  The generator of
the line is nonzero, and invariance puts the images of that generator back in
the same span.
-/
theorem exists_of_unique_invariant_line
    (left right : H ≃ₗ[ℂ] H) {S : Set H}
    (hline : UniqueInvariantLineFor left.toLinearMap right.toLinearMap S) :
    ∃ v : H, CommonEigenvectorFor left right v := by
  rcases hline with ⟨hS_line, hinv⟩
  rcases hS_line with ⟨v, hv_ne, hS_eq⟩
  have hv_mem : v ∈ S := by
    simp [hS_eq]
  refine ⟨v, of_invariant_state_line left right ?_⟩
  refine ⟨hv_ne, ?_, ?_⟩
  · have hleft_mem : left v ∈ S := hinv.1 v hv_mem
    simpa [hS_eq] using hleft_mem
  · have hright_mem : right v ∈ S := hinv.2 v hv_mem
    simpa [hS_eq] using hright_mem

/--
If two invertible operators commute up to a scalar phase and have a nonzero
common eigenvector, then the scalar phase must be trivial.
-/
theorem phase_eq_one_of_commutation
    (left right : H ≃ₗ[ℂ] H) (phase : ℂˣ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (phase : ℂ) • right.toLinearMap.comp left.toLinearMap)
    {v : H} (hv : CommonEigenvectorFor left right v) :
    phase = 1 := by
  rcases hv with ⟨hv_ne, χLeft, χRight, hleft, hright⟩
  have happly := congrArg (fun f : H →ₗ[ℂ] H => f v) hcomm
  have hscalar :
      ((χLeft : ℂ) * (χRight : ℂ)) • v =
        ((phase : ℂ) * ((χLeft : ℂ) * (χRight : ℂ))) • v := by
    simpa [LinearMap.comp_apply, hleft, hright, smul_smul, mul_assoc, mul_comm,
      mul_left_comm] using happly
  have hzero :
      (((χLeft : ℂ) * (χRight : ℂ)) -
        (phase : ℂ) * ((χLeft : ℂ) * (χRight : ℂ))) • v = 0 := by
    rw [sub_smul, hscalar, sub_self]
  have hcoeff :
      ((χLeft : ℂ) * (χRight : ℂ)) -
        (phase : ℂ) * ((χLeft : ℂ) * (χRight : ℂ)) = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hv_ne
  have hχ : (χLeft : ℂ) * (χRight : ℂ) ≠ 0 :=
    mul_ne_zero χLeft.ne_zero χRight.ne_zero
  have hphase_val : (phase : ℂ) = 1 := by
    have hmul :
        (phase : ℂ) * ((χLeft : ℂ) * (χRight : ℂ)) =
          1 * ((χLeft : ℂ) * (χRight : ℂ)) := by
      simpa [one_mul] using (sub_eq_zero.mp hcoeff).symm
    exact mul_right_cancel₀ hχ hmul
  exact Units.ext hphase_val

/--
Contrapositive form: a nontrivial commutator phase forbids a nonzero common
eigenvector.
-/
theorem no_common_eigenvector_of_phase_ne_one
    (left right : H ≃ₗ[ℂ] H) (phase : ℂˣ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (phase : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hphase : phase ≠ 1) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v := by
  rintro ⟨v, hv⟩
  exact hphase (phase_eq_one_of_commutation left right phase hcomm hv)

/--
A nontrivial commutator phase forbids an invariant nonzero state line.
-/
theorem no_invariant_state_line_of_phase_ne_one
    (left right : H ≃ₗ[ℂ] H) (phase : ℂˣ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (phase : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hphase : phase ≠ 1) :
    ¬ ∃ v : H, InvariantStateLineFor left right v := by
  rintro ⟨v, hline⟩
  exact no_common_eigenvector_of_phase_ne_one left right phase hcomm hphase
    ⟨v, of_invariant_state_line left right hline⟩

/--
A nontrivial commutator phase forbids a unique invariant state line.
-/
theorem no_unique_invariant_state_line_of_phase_ne_one
    (left right : H ≃ₗ[ℂ] H) (phase : ℂˣ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (phase : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hphase : phase ≠ 1) :
    ¬ ∃ (State : H → Prop) (v : H), UniqueInvariantStateLineFor left right State v := by
  rintro ⟨State, v, hline⟩
  exact no_common_eigenvector_of_phase_ne_one left right phase hcomm hphase
    ⟨v, of_unique_invariant_state_line left right hline⟩

/--
A nontrivial commutator phase forbids a one-dimensional invariant line.
-/
theorem no_unique_invariant_line_of_phase_ne_one
    (left right : H ≃ₗ[ℂ] H) (phase : ℂˣ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (phase : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hphase : phase ≠ 1) :
    ¬ ∃ S : Set H, UniqueInvariantLineFor left.toLinearMap right.toLinearMap S := by
  rintro ⟨S, hline⟩
  rcases exists_of_unique_invariant_line left right hline with ⟨v, hv⟩
  exact no_common_eigenvector_of_phase_ne_one left right phase hcomm hphase ⟨v, hv⟩

/--
Finite-size anomaly form: if the commutator phase is `ω ^ L` and this power is
nontrivial, then no nonzero common eigenvector exists.
-/
theorem no_common_eigenvector_of_power_phase_ne_one
    (left right : H ≃ₗ[ℂ] H) (ω : ℂˣ) (L : ℕ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        ((ω ^ L : ℂˣ) : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hωL : ω ^ L ≠ 1) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v :=
  no_common_eigenvector_of_phase_ne_one left right (ω ^ L) hcomm hωL

/--
The usual noncommensurability condition: if the finite order of `ω` does not
divide the chain length `L`, then `ω ^ L` is nontrivial.
-/
theorem phase_power_ne_one_of_order_not_dvd
    (ω : ℂˣ) {L : ℕ} (hL : ¬ orderOf ω ∣ L) :
    ω ^ L ≠ 1 := by
  intro hωL
  exact hL (orderOf_dvd_iff_pow_eq_one.mpr hωL)

/--
Finite-order version of the finite-size anomaly obstruction.
-/
theorem no_common_eigenvector_of_order_not_dvd
    (left right : H ≃ₗ[ℂ] H) (ω : ℂˣ) {L : ℕ}
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        ((ω ^ L : ℂˣ) : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hL : ¬ orderOf ω ∣ L) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v :=
  no_common_eigenvector_of_power_phase_ne_one left right ω L hcomm
    (phase_power_ne_one_of_order_not_dvd ω hL)

end CommonEigenvectorFor

namespace FiniteSizeAnomaly

/-- Common eigenvector predicate for a packaged finite-size anomaly pair. -/
def CommonEigenvector (A : FiniteSizeAnomaly H) (v : H) : Prop :=
  CommonEigenvectorFor A.left A.right v

/-- Invariant state-line predicate for a packaged finite-size anomaly pair. -/
def InvariantStateLine (A : FiniteSizeAnomaly H) (v : H) : Prop :=
  InvariantStateLineFor A.left A.right v

/-- Unique invariant state-line predicate for a packaged finite-size anomaly pair. -/
def UniqueInvariantStateLine (A : FiniteSizeAnomaly H) (State : H → Prop) (v : H) :
    Prop :=
  UniqueInvariantStateLineFor A.left A.right State v

/-- One-dimensional invariant-line predicate for a packaged anomaly pair. -/
def UniqueInvariantLine (A : FiniteSizeAnomaly H) (S : Set H) : Prop :=
  UniqueInvariantLineFor A.left.toLinearMap A.right.toLinearMap S

/-- An invariant line for a packaged anomaly pair gives a common eigenvector. -/
theorem commonEigenvector_of_invariant_state_line
    (A : FiniteSizeAnomaly H) {v : H} (hline : A.InvariantStateLine v) :
    A.CommonEigenvector v :=
  CommonEigenvectorFor.of_invariant_state_line A.left A.right hline

/-- A unique invariant state line for a packaged anomaly pair gives a common eigenvector. -/
theorem commonEigenvector_of_unique_invariant_state_line
    (A : FiniteSizeAnomaly H) {State : H → Prop} {v : H}
    (hline : A.UniqueInvariantStateLine State v) :
    A.CommonEigenvector v :=
  CommonEigenvectorFor.of_unique_invariant_state_line A.left A.right hline

/-- A one-dimensional invariant line for a packaged anomaly pair gives a common eigenvector. -/
theorem exists_commonEigenvector_of_unique_invariant_line
    (A : FiniteSizeAnomaly H) {S : Set H} (hline : A.UniqueInvariantLine S) :
    ∃ v : H, A.CommonEigenvector v :=
  CommonEigenvectorFor.exists_of_unique_invariant_line A.left A.right hline

/--
A packaged anomaly pair with a common eigenvector must have trivial phase.
-/
theorem phase_eq_one_of_common_eigenvector
    (A : FiniteSizeAnomaly H) {v : H} (hv : A.CommonEigenvector v) :
    A.phase = 1 :=
  CommonEigenvectorFor.phase_eq_one_of_commutation A.left A.right A.phase A.commutation hv

/--
Packaged obstruction: a nontrivial anomaly phase forbids a nonzero common
eigenvector.
-/
theorem no_common_eigenvector_of_phase_ne_one
    (A : FiniteSizeAnomaly H) (hphase : A.phase ≠ 1) :
    ¬ ∃ v : H, A.CommonEigenvector v := by
  rintro ⟨v, hv⟩
  exact hphase (A.phase_eq_one_of_common_eigenvector hv)

/-- A nontrivial packaged anomaly phase forbids an invariant state line. -/
theorem no_invariant_state_line_of_phase_ne_one
    (A : FiniteSizeAnomaly H) (hphase : A.phase ≠ 1) :
    ¬ ∃ v : H, A.InvariantStateLine v := by
  rintro ⟨v, hline⟩
  exact A.no_common_eigenvector_of_phase_ne_one hphase
    ⟨v, A.commonEigenvector_of_invariant_state_line hline⟩

/-- A nontrivial packaged anomaly phase forbids a unique invariant state line. -/
theorem no_unique_invariant_state_line_of_phase_ne_one
    (A : FiniteSizeAnomaly H) (hphase : A.phase ≠ 1) :
    ¬ ∃ (State : H → Prop) (v : H), A.UniqueInvariantStateLine State v := by
  rintro ⟨State, v, hline⟩
  exact A.no_common_eigenvector_of_phase_ne_one hphase
    ⟨v, A.commonEigenvector_of_unique_invariant_state_line hline⟩

/-- A nontrivial packaged anomaly phase forbids a one-dimensional invariant line. -/
theorem no_unique_invariant_line_of_phase_ne_one
    (A : FiniteSizeAnomaly H) (hphase : A.phase ≠ 1) :
    ¬ ∃ S : Set H, A.UniqueInvariantLine S := by
  rintro ⟨S, hline⟩
  rcases A.exists_commonEigenvector_of_unique_invariant_line hline with ⟨v, hv⟩
  exact A.no_common_eigenvector_of_phase_ne_one hphase ⟨v, hv⟩

end FiniteSizeAnomaly

/--
The concrete tensor-power anomaly obstructs common eigenvectors whenever the
finite-chain phase `A.phase ^ L` is nontrivial.
-/
theorem tensorPowerAnomaly_no_common_eigenvector_of_phase_ne_one
    {L : ℕ} (A : FiniteSizeAnomaly H) (hphase : A.phase ^ L ≠ 1) :
    ¬ ∃ Ψ : ChainHilbert L H, (tensorPowerAnomaly (L := L) A).CommonEigenvector Ψ :=
  FiniteSizeAnomaly.no_common_eigenvector_of_phase_ne_one
    (tensorPowerAnomaly (L := L) A) hphase

/--
The concrete tensor-power anomaly obstructs invariant state lines whenever the
finite-chain phase `A.phase ^ L` is nontrivial.
-/
theorem tensorPowerAnomaly_no_invariant_state_line_of_phase_ne_one
    {L : ℕ} (A : FiniteSizeAnomaly H) (hphase : A.phase ^ L ≠ 1) :
    ¬ ∃ Ψ : ChainHilbert L H, (tensorPowerAnomaly (L := L) A).InvariantStateLine Ψ :=
  FiniteSizeAnomaly.no_invariant_state_line_of_phase_ne_one
    (tensorPowerAnomaly (L := L) A) hphase

/--
The concrete tensor-power anomaly obstructs unique invariant state lines
whenever the finite-chain phase `A.phase ^ L` is nontrivial.
-/
theorem tensorPowerAnomaly_no_unique_invariant_state_line_of_phase_ne_one
    {L : ℕ} (A : FiniteSizeAnomaly H) (hphase : A.phase ^ L ≠ 1) :
    ¬ ∃ (State : ChainHilbert L H → Prop) (Ψ : ChainHilbert L H),
      (tensorPowerAnomaly (L := L) A).UniqueInvariantStateLine State Ψ :=
  FiniteSizeAnomaly.no_unique_invariant_state_line_of_phase_ne_one
    (tensorPowerAnomaly (L := L) A) hphase

/--
The concrete tensor-power anomaly obstructs one-dimensional invariant lines
whenever the finite-chain phase `A.phase ^ L` is nontrivial.
-/
theorem tensorPowerAnomaly_no_unique_invariant_line_of_phase_ne_one
    {L : ℕ} (A : FiniteSizeAnomaly H) (hphase : A.phase ^ L ≠ 1) :
    ¬ ∃ S : Set (ChainHilbert L H),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) A).left.toLinearMap
          (tensorPowerAnomaly (L := L) A).right.toLinearMap
          S :=
  FiniteSizeAnomaly.no_unique_invariant_line_of_phase_ne_one
    (tensorPowerAnomaly (L := L) A) hphase

/--
Finite-order form for the concrete tensor-power anomaly.
-/
theorem tensorPowerAnomaly_no_common_eigenvector_of_order_not_dvd
    {L : ℕ} (A : FiniteSizeAnomaly H) (hL : ¬ orderOf A.phase ∣ L) :
    ¬ ∃ Ψ : ChainHilbert L H, (tensorPowerAnomaly (L := L) A).CommonEigenvector Ψ :=
  tensorPowerAnomaly_no_common_eigenvector_of_phase_ne_one
    (L := L) A (CommonEigenvectorFor.phase_power_ne_one_of_order_not_dvd A.phase hL)

/--
Finite-order form for the concrete tensor-power anomaly obstruction to
invariant state lines.
-/
theorem tensorPowerAnomaly_no_invariant_state_line_of_order_not_dvd
    {L : ℕ} (A : FiniteSizeAnomaly H) (hL : ¬ orderOf A.phase ∣ L) :
    ¬ ∃ Ψ : ChainHilbert L H, (tensorPowerAnomaly (L := L) A).InvariantStateLine Ψ :=
  tensorPowerAnomaly_no_invariant_state_line_of_phase_ne_one
    (L := L) A (CommonEigenvectorFor.phase_power_ne_one_of_order_not_dvd A.phase hL)

/--
Finite-order form for the concrete tensor-power anomaly obstruction to unique
invariant state lines.
-/
theorem tensorPowerAnomaly_no_unique_invariant_state_line_of_order_not_dvd
    {L : ℕ} (A : FiniteSizeAnomaly H) (hL : ¬ orderOf A.phase ∣ L) :
    ¬ ∃ (State : ChainHilbert L H → Prop) (Ψ : ChainHilbert L H),
      (tensorPowerAnomaly (L := L) A).UniqueInvariantStateLine State Ψ :=
  tensorPowerAnomaly_no_unique_invariant_state_line_of_phase_ne_one
    (L := L) A (CommonEigenvectorFor.phase_power_ne_one_of_order_not_dvd A.phase hL)

/--
Finite-order form for the concrete tensor-power anomaly obstruction to
one-dimensional invariant lines.
-/
theorem tensorPowerAnomaly_no_unique_invariant_line_of_order_not_dvd
    {L : ℕ} (A : FiniteSizeAnomaly H) (hL : ¬ orderOf A.phase ∣ L) :
    ¬ ∃ S : Set (ChainHilbert L H),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) A).left.toLinearMap
          (tensorPowerAnomaly (L := L) A).right.toLinearMap
          S :=
  tensorPowerAnomaly_no_unique_invariant_line_of_phase_ne_one
    (L := L) A (CommonEigenvectorFor.phase_power_ne_one_of_order_not_dvd A.phase hL)

end LSM
