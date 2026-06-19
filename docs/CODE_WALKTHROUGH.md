# Code Walkthrough

This document explains the Lean source files and the role of the main
definitions and theorems.

## Root Module

File:

```text
LSM.lean
```

This imports all public modules:

```lean
import LSM.Basic.FiniteHilbert
import LSM.Basic.Translation
import LSM.Basic.TensorProduct
import LSM.Basic.TensorContraction
import LSM.Basic.Symmetry
import LSM.SpinChain.ProductStates
import LSM.Cohomology.ProjectiveRep
import LSM.LSM.ToyLSM
import LSM.LSM.GlobalToyLSM
import LSM.LSM.InvariantSubspace
import LSM.LSM.FiniteSizeAnomaly
import LSM.LSM.GroundSpace
import LSM.LSM.Hamiltonian
import LSM.LSM.SpectralGroundSpace
import LSM.LSM.ProjectiveToAnomaly
import LSM.LSM.PauliAnomaly
import LSM.LSM.PauliHamiltonian
import LSM.MPS.ProjectiveClass
import LSM.MPS.CocycleClass
import LSM.MPS.ProjectiveRepMultiplier
import LSM.MPS.LinearLiftProjectiveRep
import LSM.MPS.PhysicalVirtualRelation
import LSM.MPS.TranslationInvariantMPS
import LSM.MPS.MPS_LSM
import LSM.MPS.SpinHalfZ2
import LSM.MPS.SymmetryIntertwiner
import LSM.MPS.HomVirtualAction
import LSM.MPS.HomTensorBridge
import LSM.MPS.HomTensorMultiplierBridge
import LSM.MPS.HomTensorRepBridge
import LSM.MPS.FullLSMInterface
import LSM.MPS.SpinHalfKlein
import LSM.MPS.LinearLiftKleinBridge
import LSM.MPS.CentralExtensionLift
import LSM.MPS.FullCentralExtensionLSMInterface
import LSM.MPS.QuaternionKleinCover
import LSM.MPS.QuaternionPauliLift
import LSM.MPS.QuaternionSubcoverBridge
import LSM.MPS.QuaternionPauliHomBridge
import LSM.MPS.VirtualTranslationClass
import LSM.MPS.QuaternionPauliHomTranslationBridge
import LSM.MPS.RestrictedDetectedKleinRoute
import LSM.MPS.FullNoAmbientLSMInterface
import LSM.MPS.CoordinateHomTensor
import LSM.MPS.CoordinateNoAmbientBridge
import LSM.MPS.SymmetricTensor
```

Building target `LSM` checks the whole formalization.

## `LSM/Basic/FiniteHilbert.lean`

This file introduces a small typeclass bundle:

```lean
class FiniteHilbertSpace (H : Type*) extends
    NormedAddCommGroup H, InnerProductSpace ℂ H,
    FiniteDimensional ℂ H
```

It records the intended finite-dimensional Hilbert-space setting while reusing
Mathlib's existing structures.

At the moment, most later files only need the algebraic assumptions:

```lean
[AddCommGroup H] [Module ℂ H]
```

The analytic Hilbert-space bundle is reserved for later extensions.

## `LSM/Basic/Translation.lean`

This file defines cyclic translation on site labels:

```lean
def translateSite (L : ℕ) [NeZero L] : Equiv.Perm (Fin L) :=
  finRotate L
```

Important theorem:

```lean
theorem translateSite_pow_card (L : ℕ) [NeZero L] :
    (translateSite L) ^ L = 1
```

This proves that translating a finite periodic chain by one site, repeated `L`
times, is the identity.

There is also a simp theorem:

```lean
theorem translateSite_apply :
    translateSite L i = i + 1
```

## `LSM/Basic/TensorProduct.lean`

This file builds the tensor-product chain using Mathlib's `PiTensorProduct`.

Main abbreviation:

```lean
abbrev ChainHilbert (L : ℕ) (H : Type*) [AddCommMonoid H] [Module ℂ H] : Type _ :=
  ⨂[ℂ] _ : Fin L, H
```

Main pure tensor constructor:

```lean
noncomputable def chainTProd (f : Fin L → H) : ChainHilbert L H
```

Translation is lifted to the tensor product by reindexing:

```lean
noncomputable def translationLinearEquiv :
    ChainHilbert L H ≃ₗ[ℂ] ChainHilbert L H
```

The key simp theorem says that translation reindexes pure tensors:

```lean
theorem translationLinearEquiv_tprod :
    translationLinearEquiv L H (PiTensorProduct.tprod ℂ f)
      =
    PiTensorProduct.tprod ℂ
      (fun i => f ((translateSite L).symm i))
```

## `LSM/SpinChain/ProductStates.lean`

This file defines product states at the level of local factors:

```lean
structure ProductState (L : ℕ) (H : Type*) where
  factor : Fin L → H
```

Associated definitions:

```lean
ProductState.uniform
ProductState.tensor
ProductState.Uniform
ProductState.Nonzero
TranslationInvariant
```

The first important theorem is:

```lean
theorem translation_invariant_product_state_eq_uniform :
    TranslationInvariant ψ → ψ.Uniform
```

This turns one-site translation invariance into equality of all local factors.

The second important theorem is:

```lean
theorem translation_invariant_nonzero_factor_ne :
    TranslationInvariant ψ → ψ.Nonzero → ∀ i, ψ.factor i ≠ 0
```

This says translation invariance spreads one nonzero local factor to every
site.  It is used by the tensor bridge to choose normalized dual functionals
at all contracted tensor factors.

Another useful packaging theorem is:

```lean
theorem translation_invariant_nonzero_uniform_factor :
    TranslationInvariant ψ → ψ.Nonzero → ∃ φ, φ ≠ 0 ∧ ∀ i, ψ.factor i = φ
```

The final theorem in this file is:

```lean
theorem translationLinearEquiv_tensor_eq_of_translationInvariant :
    translationLinearEquiv L H ψ.tensor = ψ.tensor
```

This lifts translation invariance from factors to the tensor vector.

## `LSM/Basic/TensorContraction.lean`

This file defines the tensor contraction maps used in the tensor-level proof.

Main definition:

```lean
noncomputable def contractAllBut (i : Fin L)
    (η : {j : Fin L // j ≠ i} → Module.Dual ℂ H) :
    ChainHilbert L H →ₗ[ℂ] H
```

On a pure tensor, this pairs every factor except `i` with a chosen dual
functional and leaves the `i`th factor:

```lean
theorem contractAllBut_tprod :
    contractAllBut i η (PiTensorProduct.tprod ℂ f)
      =
    (∏ j : {j : Fin L // j ≠ i}, η j (f j.1)) • f i
```

This is the main tensor-algebra tool that makes the global symmetry bridge
possible.

The file also packages the reusable pure-tensor proportionality lemma:

```lean
theorem tprod_eq_tprod_factor_scalar_relation :
    PiTensorProduct.tprod ℂ w = PiTensorProduct.tprod ℂ f →
    ∃ a : ℂ, a ≠ 0 ∧ a • w i = f i
```

and its unit-valued eigenvalue form:

```lean
theorem tprod_eq_tprod_factor_common_eigenvalue :
    PiTensorProduct.tprod ℂ w = PiTensorProduct.tprod ℂ f →
    ∃ χ : ℂˣ, w i = (χ : ℂ) • f i

theorem tprod_eq_tprod_uniform_common_eigenvalue :
    PiTensorProduct.tprod ℂ (fun _ : Fin L => w) =
      PiTensorProduct.tprod ℂ (fun _ : Fin L => v) →
    ∃ χ : ℂˣ, w = (χ : ℂ) • v
```

The first two require the reference factors `f i` to be nonzero.  The uniform
form requires a nonempty chain and a nonzero reference local factor.

## `LSM/Cohomology/ProjectiveRep.lean`

This file gives a minimal projective-representation interface.

Main structure:

```lean
structure ProjectiveRep (G : Type*) [Group G]
    (H : Type*) [AddCommGroup H] [Module ℂ H] where
  ρ : G → H ≃ₗ[ℂ] H
  cocycle : G → G → ℂˣ
  map_mul' : ∀ g h,
    (ρ g).toLinearMap.comp (ρ h).toLinearMap =
      (cocycle g h : ℂ) • (ρ (g * h)).toLinearMap
```

The operators are invertible linear equivalences, and the cocycle values are
nonzero complex units.

Main definitions:

```lean
ProjectiveRep.InvariantVector
ProjectiveRep.CommonEigenvector
ProjectiveRep.TrivialCocycle
ProjectiveRep.CoboundaryCocycle
```

The local obstruction theorem:

```lean
theorem projective_rep_trivial_cocycle_of_invariant_vector :
    v ≠ 0 → ρ.InvariantVector v → ρ.TrivialCocycle
```

Contrapositive:

```lean
theorem projective_rep_no_invariant_vector :
    ¬ ρ.TrivialCocycle →
    ¬ ∃ v, v ≠ 0 ∧ ρ.InvariantVector v
```

Cohomological theorem:

```lean
theorem projective_rep_coboundary_cocycle_of_common_eigenvector :
    ρ.CommonEigenvector v → ρ.CoboundaryCocycle
```

Contrapositive:

```lean
theorem projective_rep_no_common_eigenvector :
    ¬ ρ.CoboundaryCocycle →
    ¬ ∃ v, ρ.CommonEigenvector v
```

This file is where the algebraic anomaly argument currently lives.

## `LSM/Basic/Symmetry.lean`

This file connects projective representations to product states.

Local-factor symmetry:

```lean
def Symmetric (ρ : ProjectiveRep G H) (ψ : ProductState L H) : Prop :=
  ∀ g i, ρ.ρ g (ψ.factor i) = ψ.factor i
```

Global tensor action:

```lean
noncomputable def globalSymmetry (ρ : ProjectiveRep G H) (g : G) :
    ChainHilbert L H →ₗ[ℂ] ChainHilbert L H
```

Tensor-level symmetry:

```lean
def TensorSymmetric (ρ : ProjectiveRep G H) (Ψ : ChainHilbert L H) : Prop :=
  ∀ g, globalSymmetry ρ g Ψ = Ψ
```

Important theorem:

```lean
theorem tensorSymmetric_of_symmetric :
    Symmetric ρ ψ → TensorSymmetric ρ ψ.tensor
```

This direction is easy: exact local invariance implies global invariance.

The reverse direction is intentionally not stated, because it is false in
general.  The correct reverse direction should produce a common eigenvector,
not pointwise fixed local factors.

## `LSM/LSM/ToyLSM.lean`

This file states and proves the current final theorem:

```lean
theorem toy_lsm (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ ψ : ProductState L H, ψ.Nonzero ∧ TranslationInvariant ψ ∧ Symmetric ρ ψ
```

The proof is short because most work is delegated:

1. Extract a nonzero local factor from `ψ.Nonzero`.
2. Use local symmetry to make that factor an invariant vector.
3. Apply the projective-representation obstruction.

## `LSM/LSM/GlobalToyLSM.lean`

This file proves the tensor-level product-state obstruction.

The bridge interface is:

```lean
def TensorProductEigenvectorBridge (ρ : ProjectiveRep G H) : Prop :=
  ∀ ψ : ProductState L H,
    ψ.Nonzero →
    TranslationInvariant ψ →
    TensorSymmetric ρ ψ.tensor →
    ∃ φ : H, ρ.CommonEigenvector φ
```

The bridge is proved for complex modules:

```lean
theorem tensor_symmetric_product_state_gives_common_eigenvector
    (ρ : ProjectiveRep G H) :
    TensorProductEigenvectorBridge (L := L) ρ
```

The proof first uses translation invariance to identify a nonzero common local
factor `φ`.  Tensor symmetry then becomes an equality between two uniform pure
tensors,

```lean
PiTensorProduct.tprod ℂ (fun _ : Fin L => ρ.ρ g φ)
  =
PiTensorProduct.tprod ℂ (fun _ : Fin L => φ)
```

and the uniform pure-tensor proportionality theorem turns this into an
eigenvalue in `ℂˣ`.  Internally, the proportionality theorem still uses
`contractAllBut` and normalized dual functionals.

The final tensor-level theorem is:

```lean
theorem toy_lsm_global
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor
```

The same result is also exposed through the finite-Hilbert-space class:

```lean
theorem toy_lsm_global_finiteHilbert
    [FiniteHilbertSpace H]
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor
```

## `LSM/LSM/FiniteSizeAnomaly.lean`

This file implements the separate finite-size anomaly route for a concrete
symmetry-flux tensor-power pair, and also proves the reusable algebraic
obstruction.

The basic common-eigenvector predicate is:

```lean
def CommonEigenvectorFor (left right : H ≃ₗ[ℂ] H) (v : H) : Prop :=
  v ≠ 0 ∧
    ∃ χLeft χRight : ℂˣ,
      left v = (χLeft : ℂ) • v ∧ right v = (χRight : ℂ) • v
```

This is stronger than fixed-vector symmetry in the right direction for physics:
a unique invariant ground-state line would make the ground vector a common
eigenvector, possibly with nontrivial eigenvalues.

The file also defines the invariant-line bridge predicates:

```lean
def InvariantStateLineFor (left right : H ≃ₗ[ℂ] H) (v : H) : Prop :=
  v ≠ 0 ∧ left v ∈ ℂ ∙ v ∧ right v ∈ ℂ ∙ v

def UniqueInvariantStateLineFor
    (left right : H ≃ₗ[ℂ] H) (State : H → Prop) (v : H) : Prop :=
  v ≠ 0 ∧ State v ∧
    (∀ w, State w → w ∈ ℂ ∙ v) ∧
    (∀ w, State w → State (left w)) ∧
    (∀ w, State w → State (right w))
```

Here `State` is an abstract predicate for the relevant physical sector.  The
proved bridge is:

```lean
theorem of_unique_invariant_state_line :
    UniqueInvariantStateLineFor left right State v →
    CommonEigenvectorFor left right v
```

The packaged anomaly interface is:

```lean
structure FiniteSizeAnomaly (H : Type*) [AddCommGroup H] [Module ℂ H] where
  left : H ≃ₗ[ℂ] H
  right : H ≃ₗ[ℂ] H
  phase : ℂˣ
  commutation :
    left.toLinearMap.comp right.toLinearMap =
      (phase : ℂ) • right.toLinearMap.comp left.toLinearMap
```

The core theorem says a common eigenvector forces the phase to be trivial:

```lean
theorem phase_eq_one_of_commutation :
    CommonEigenvectorFor left right v → phase = 1
```

The finite-size form specializes the phase to `ω ^ L`:

```lean
theorem no_common_eigenvector_of_power_phase_ne_one
    (hωL : ω ^ L ≠ 1) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v
```

The arithmetic helper converts the usual noncommensurability condition into
the needed phase condition:

```lean
theorem phase_power_ne_one_of_order_not_dvd
    (ω : ℂˣ) {L : ℕ} (hL : ¬ orderOf ω ∣ L) :
    ω ^ L ≠ 1
```

The concrete finite-chain operator is the tensor power of a local invertible
operator:

```lean
noncomputable def tensorPowerOperator {L : ℕ} (op : H ≃ₗ[ℂ] H) :
    ChainHilbert L H ≃ₗ[ℂ] ChainHilbert L H
```

On pure tensors it acts sitewise:

```lean
theorem tensorPowerOperator_tprod :
    tensorPowerOperator op (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ (fun i => op (f i))
```

The main concrete commutator theorem is:

```lean
theorem tensorPowerOperator_commutation
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        (ω : ℂ) • right.toLinearMap.comp left.toLinearMap) :
    (tensorPowerOperator (L := L) left).toLinearMap.comp
        (tensorPowerOperator (L := L) right).toLinearMap =
      ((ω ^ L : ℂˣ) : ℂ) •
        (tensorPowerOperator (L := L) right).toLinearMap.comp
          (tensorPowerOperator (L := L) left).toLinearMap
```

The packaged constructor turns a local anomalous pair into an `L`-site
finite-chain anomalous pair:

```lean
noncomputable def tensorPowerAnomaly
    {L : ℕ} (A : FiniteSizeAnomaly H) :
    FiniteSizeAnomaly (ChainHilbert L H)
```

Its obstruction wrappers are:

```lean
theorem tensorPowerAnomaly_no_common_eigenvector_of_phase_ne_one :
    A.phase ^ L ≠ 1 →
    ¬ ∃ Ψ : ChainHilbert L H,
      (tensorPowerAnomaly (L := L) A).CommonEigenvector Ψ

theorem tensorPowerAnomaly_no_common_eigenvector_of_order_not_dvd :
    ¬ orderOf A.phase ∣ L →
    ¬ ∃ Ψ : ChainHilbert L H,
      (tensorPowerAnomaly (L := L) A).CommonEigenvector Ψ

theorem tensorPowerAnomaly_no_unique_invariant_state_line_of_order_not_dvd :
    ¬ orderOf A.phase ∣ L →
    ¬ ∃ (State : ChainHilbert L H → Prop) (Ψ : ChainHilbert L H),
      (tensorPowerAnomaly (L := L) A).UniqueInvariantStateLine State Ψ
```

The newer subspace-style wrapper removes the abstract state predicate and uses
a set equal to a one-dimensional span:

```lean
theorem tensorPowerAnomaly_no_unique_invariant_line_of_order_not_dvd :
    ¬ orderOf A.phase ∣ L →
    ¬ ∃ S : Set (ChainHilbert L H),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) A).left.toLinearMap
          (tensorPowerAnomaly (L := L) A).right.toLinearMap
          S
```

## `LSM/LSM/PauliAnomaly.lean`

This file instantiates the finite-size anomaly branch with the concrete Pauli
operators on:

```lean
abbrev Qubit := Fin 2 → ℂ
```

It defines `pauliX` by swapping the two coordinates and `pauliZ` by multiplying
the second coordinate by `-1`.  The local anomaly witness is:

```lean
theorem pauliZX_anticommute :
    pauliZ.toLinearMap.comp pauliX.toLinearMap =
      ((-1 : ℂˣ) : ℂ) • pauliX.toLinearMap.comp pauliZ.toLinearMap

def pauliFiniteSizeAnomaly : FiniteSizeAnomaly Qubit
```

The finite-chain obstruction is exposed as:

```lean
theorem pauli_tensorPower_no_unique_invariant_line_of_order_not_dvd :
    ¬ orderOf ((-1 : ℂˣ)) ∣ L →
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).left.toLinearMap
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).right.toLinearMap
          S
```

The file also proves `orderOf ((-1 : ℂˣ)) = 2`, so the usual odd-length form is
available directly:

```lean
theorem pauli_tensorPower_no_unique_invariant_line_of_odd :
    Odd L →
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).left.toLinearMap
          (tensorPowerAnomaly (L := L) pauliFiniteSizeAnomaly).right.toLinearMap
          S
```

This is a concrete finite-size Pauli anomaly witness.  It does not replace the
separate MPS task of deriving physical-index tensor covariance or formalizing
the injective/canonical-form route.

## `LSM/LSM/PauliHamiltonian.lean`

This file packages the concrete Pauli anomaly as odd-chain Hamiltonian-facing
corollaries.  The primitive-ground-space version is:

```lean
theorem pauli_finite_size_LSM_of_odd :
    (Ham : Hamiltonian (ChainHilbert L Qubit)) →
    Odd L →
    UniqueGroundStateLine Ham.groundSpace →
    SymmetryPreservesGroundSpace Ham (tensorPowerOperator pauliZ).toLinearMap →
    SymmetryPreservesGroundSpace Ham (tensorPowerOperator pauliX).toLinearMap →
    False
```

The eigenspace version removes the manually supplied ground-sector preservation
assumptions and replaces them by commutation with the Hamiltonian operator:

```lean
theorem pauli_finite_size_LSM_of_commuting_symmetries_odd :
    (HamOp : ChainHilbert L Qubit →ₗ[ℂ] ChainHilbert L Qubit) →
    (E0 : ℂ) →
    Odd L →
    UniqueGroundStateLine (EigenspaceSet HamOp E0) →
    (tensorPowerOperator pauliZ).toLinearMap.comp HamOp =
      HamOp.comp (tensorPowerOperator pauliZ).toLinearMap →
    (tensorPowerOperator pauliX).toLinearMap.comp HamOp =
      HamOp.comp (tensorPowerOperator pauliX).toLinearMap →
    False
```

This is still finite-dimensional and finite-size.  It does not formalize
self-adjointness, lowest-energy ordering, spectral gaps, or thermodynamic
limits.

## `LSM/LSM/InvariantSubspace.lean`

This file introduces the lightweight subspace language used by the
Hamiltonian-facing route:

```lean
def InvariantUnder (U : H →ₗ[ℂ] H) (S : Set H) : Prop
def InvariantUnderPair (U V : H →ₗ[ℂ] H) (S : Set H) : Prop
def OneDimensionalLine (S : Set H) : Prop
def UniqueInvariantLineFor (U V : H →ₗ[ℂ] H) (S : Set H) : Prop
```

The line predicate means that `S` is the span of some nonzero vector.

## `LSM/LSM/GroundSpace.lean`

This file treats the ground-state space as primitive data, without spectral
theory:

```lean
structure GroundSpaceData where
  carrier : Set H

def UniqueGroundStateLine (GS : Set H) : Prop
def PreservesGroundSpace (U : H →ₗ[ℂ] H) (GS : Set H) : Prop
```

The bridge theorem is:

```lean
theorem unique_ground_state_line_gives_unique_invariant_line :
    UniqueGroundStateLine GS →
    PreservesGroundSpace U GS →
    PreservesGroundSpace V GS →
    UniqueInvariantLineFor U V GS
```

## `LSM/LSM/Hamiltonian.lean`

This file adds a minimal Hamiltonian wrapper whose ground space is primitive:

```lean
structure Hamiltonian where
  op : H →ₗ[ℂ] H
  groundSpace : Set H
```

The first Hamiltonian-level finite-size obstruction is:

```lean
theorem finite_size_LSM
    (A : FiniteSizeAnomaly H)
    (Ham : Hamiltonian (ChainHilbert L H))
    (hL : ¬ orderOf A.phase ∣ L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerAnomaly (L := L) A).left.toLinearMap)
    (hright :
      SymmetryPreservesGroundSpace Ham
        (tensorPowerAnomaly (L := L) A).right.toLinearMap) :
    False
```

This is not yet a spectral-gap theorem.  It is an abstract ground-state-line
LSM obstruction: finite-size anomaly plus incompatible chain length plus a
symmetry-preserved unique ground-state line gives a contradiction.

## `LSM/LSM/SpectralGroundSpace.lean`

This file adds the lightweight Hamiltonian/eigenspace bridge.  It does not
formalize lowest energy, self-adjointness, or spectral gaps.

The selected eigenspace is represented as a set:

```lean
def EigenspaceSet (T : H →ₗ[ℂ] H) (E : ℂ) : Set H :=
  {ψ : H | T ψ = E • ψ}
```

The key theorem is:

```lean
theorem invariant_eigenspace_of_commute
    (hcomm : U.comp T = T.comp U) :
    InvariantUnder U (EigenspaceSet T E)
```

Physics meaning: if `U` is a symmetry of the Hamiltonian operator `T`, then
`U` maps each energy-`E` eigenspace into itself.

The file also packages a primitive selected ground sector:

```lean
structure SpectralGroundSpaceData where
  op : H →ₗ[ℂ] H
  energy : ℂ
  groundSpace : Set H
  groundSpace_eq_eigenspace :
    groundSpace = EigenspaceSet op energy
```

The generic finite-size theorem using commutation with the Hamiltonian is:

```lean
theorem finite_size_LSM_of_commuting_symmetries
    (A : FiniteSizeAnomaly H)
    (HamOp : ChainHilbert L H →ₗ[ℂ] ChainHilbert L H)
    (E0 : ℂ)
    (hL : ¬ orderOf A.phase ∣ L)
    (hunique : UniqueGroundStateLine (EigenspaceSet HamOp E0))
    (hleft_comm : U_left.comp HamOp = HamOp.comp U_left)
    (hright_comm : U_right.comp HamOp = HamOp.comp U_right) :
    False
```

## `LSM/LSM/ProjectiveToAnomaly.lean`

This file connects the projective-symmetry branch to the finite-size anomaly
branch.

The witness data is a commuting pair of symmetry elements:

```lean
structure ProjectivePhaseWitness (ρ : ProjectiveRep G H) where
  g : G
  h : G
  commute : g * h = h * g
```

For such a pair, the projective commutator phase is:

```lean
def CommutatorPhase (ρ : ProjectiveRep G H)
    (w : ProjectivePhaseWitness ρ) : ℂˣ :=
  ρ.cocycle w.g w.h * (ρ.cocycle w.h w.g)⁻¹
```

The key local theorem is:

```lean
theorem projective_rep_commutation :
    (ρ.ρ w.g).toLinearMap.comp (ρ.ρ w.h).toLinearMap =
      (CommutatorPhase ρ w : ℂ) •
        (ρ.ρ w.h).toLinearMap.comp (ρ.ρ w.g).toLinearMap
```

This packages the projective representation into the existing anomaly
structure:

```lean
def projective_rep_gives_local_anomaly
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    FiniteSizeAnomaly H
```

The finite-chain phase accumulation is then inherited from the tensor-power
anomaly machinery:

```lean
theorem projective_rep_anomaly_accumulates :
    (tensorPowerOperator (L := L) (ρ.ρ w.g)).toLinearMap.comp
        (tensorPowerOperator (L := L) (ρ.ρ w.h)).toLinearMap =
      (((CommutatorPhase ρ w) ^ L : ℂˣ) : ℂ) •
        (tensorPowerOperator (L := L) (ρ.ρ w.h)).toLinearMap.comp
          (tensorPowerOperator (L := L) (ρ.ρ w.g)).toLinearMap
```

The main projective-symmetry version of the abstract finite-size LSM
obstruction is:

```lean
theorem finite_size_LSM_from_projective_rep
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (Ham : Hamiltonian (ChainHilbert L H))
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine Ham.groundSpace)
    (hleft : SymmetryPreservesGroundSpace Ham ...)
    (hright : SymmetryPreservesGroundSpace Ham ...) :
    False
```

In physics language, a commuting projective symmetry pair supplies the anomaly
phase, and the existing finite-size theorem rules out a unique
symmetry-preserved ground-state ray when the chain length is incompatible with
that anomaly period.

The strongest current theorem removes the manual ground-sector preservation
assumption and instead assumes that the finite-chain symmetry operators commute
with the Hamiltonian operator on the chosen energy eigenspace:

```lean
theorem finite_size_LSM_from_projective_rep_of_commuting_symmetries
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ)
    (HamOp : ChainHilbert L H →ₗ[ℂ] ChainHilbert L H)
    (E0 : ℂ)
    (hL : ¬ orderOf (CommutatorPhase ρ w) ∣ L)
    (hunique : UniqueGroundStateLine (EigenspaceSet HamOp E0))
    (hleft_comm : U_g.comp HamOp = HamOp.comp U_g)
    (hright_comm : U_h.comp HamOp = HamOp.comp U_h) :
    False
```

Here `U_g` and `U_h` are the tensor-power representatives of the two
projective symmetry elements.  The theorem still treats `E0` as a selected
ground energy; it does not prove a lowest-energy property.

## `LSM/MPS/SpinHalfKlein.lean`

This file gives a concrete finite spin-half projective representation.  The
physical symmetry group is the Klein four group:

```lean
inductive KleinFour where
  | e | x | z | xz
```

The representatives act on `Qubit = Fin 2 → ℂ` by:

```lean
def spinHalfKleinRho : KleinFour → Qubit ≃ₗ[ℂ] Qubit
```

with `x` represented by Pauli `X`, `z` by Pauli `Z`, and `xz` by `X ∘ Z`.  The
projective cocycle is explicit:

```lean
def spinHalfKleinCocycle : KleinFour → KleinFour → ℂˣ
```

The concrete projective representation is:

```lean
def spinHalfKleinProjectiveRep : ProjectiveRep KleinFour Qubit
```

and the Pauli generators give a commuting group-pair witness:

```lean
def spinHalfKleinWitness :
    ProjectivePhaseWitness spinHalfKleinProjectiveRep

theorem spinHalfKlein_commutatorPhase :
    CommutatorPhase spinHalfKleinProjectiveRep spinHalfKleinWitness = -1

theorem spinHalfKlein_tensorPower_no_unique_invariant_line_of_odd :
    Odd L →
    ¬ ∃ S : Set (ChainHilbert L Qubit),
      OneDimensionalLine S ∧
        InvariantUnderPair
          (tensorPowerAnomaly (L := L)
            (projective_rep_gives_local_anomaly
              spinHalfKleinProjectiveRep spinHalfKleinWitness)).left.toLinearMap
          (tensorPowerAnomaly (L := L)
            (projective_rep_gives_local_anomaly
              spinHalfKleinProjectiveRep spinHalfKleinWitness)).right.toLinearMap
          S

theorem spinHalfKlein_finite_size_LSM_of_odd :
    (Ham : Hamiltonian (ChainHilbert L Qubit)) →
    Odd L →
    UniqueGroundStateLine Ham.groundSpace →
    SymmetryPreservesGroundSpace Ham
      (tensorPowerOperator
        (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.g)).toLinearMap →
    SymmetryPreservesGroundSpace Ham
      (tensorPowerOperator
        (spinHalfKleinProjectiveRep.ρ spinHalfKleinWitness.h)).toLinearMap →
    False

theorem spinHalfKlein_finite_size_LSM_of_commuting_symmetries_odd :
    (HamOp : ChainHilbert L Qubit →ₗ[ℂ] ChainHilbert L Qubit) →
    (E0 : ℂ) →
    Odd L →
    UniqueGroundStateLine (EigenspaceSet HamOp E0) →
    U_g.comp HamOp = HamOp.comp U_g →
    U_h.comp HamOp = HamOp.comp U_h →
    False
```

Here `U_g` and `U_h` are the tensor-power representatives of the two Klein
witness elements `z` and `x`.  These Hamiltonian-facing statements are still
finite-size eigenspace obstructions, not spectral-gap theorems.

The file also exposes an MPS wrapper:

```lean
theorem hom_mps_tensor_lsm_of_spinHalfKlein_physical_cocycle
theorem hom_mps_tensor_multiplier_lsm_of_spinHalfKlein_physical_multiplier
theorem hom_mps_tensor_multiplier_lsm_of_klein_subgroup_physical_multiplier
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback
theorem hom_mps_tensor_rep_lsm_of_klein_subgroup_physical_cocycle
theorem hom_mps_tensor_rep_lsm_of_ambient_virtual_class_and_klein_physical_cocycle
theorem hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_cocycle
```

This replaces a bare `physical class = spinHalf` assumption by two more
concrete inputs: the physical cocycle equals the Pauli/Klein cocycle, and the
chosen cocycle-class map classifies that cocycle as
`Z2ProjectiveClass.spinHalf`.  The second input is still an external
cohomology-classifier calibration, not a full `SO(3)` cohomology computation.
The multiplier theorem is the corrected finite-group route: it uses the
concrete restricted Klein-four multiplier classifier and does not require the
raw-cochain classifier.  The subgroup theorem pulls a larger symmetry group's
physical multiplier back along `KleinFour →* G`, so the finite Pauli detector
can be used without a full ambient-group cohomology computation.  The
representation-level theorem derives those multipliers from projective
representations and the nonzero Hom tensor.  The physical-cocycle wrapper lets
callers state the restricted spin-half input directly as equality with
`spinHalfKleinProjectiveRep.cocycle`; the extracted multiplier is handled inside
the theorem.  The ambient wrapper accepts virtual-class equality in the larger
group and uses an explicit class-pullback compatibility hypothesis to transport
that equality to the Klein subgroup.  The typeclass-based ambient wrapper uses
the named `ProjectiveMultiplierClassPullbackCompatible` interface for this
cohomological restriction step.

The same endpoint is packaged as concrete reduced data:

```lean
def spinHalfKleinCocycleSqrt
theorem spinHalfKleinCocycleSqrt_square
def spinHalfKleinMultiplier
theorem spinHalfKleinProjectiveRep_toMultiplier_cocycle
def kleinMultiplierCommutator
theorem kleinMultiplierCommutator_eq_one_or_neg_one
theorem kleinMultiplierCommutator_eq_of_cohomologous
def kleinMultiplierClass
theorem kleinMultiplierClass_eq_of_cohomologous
instance kleinFourMultiplierClassGroup
theorem spinHalfKlein_projectiveMultiplierClass_concrete
theorem projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_pullback
theorem projectiveMultiplier_no_trivial_ambient_class_of_klein_pullback
theorem projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_commutator
theorem projectiveMultiplier_no_trivial_ambient_class_of_klein_commutator
theorem projectiveRep_klein_pullback_class_eq_spinHalf_of_cocycle
theorem projectiveRep_ambient_class_eq_spinHalf_of_klein_cocycle
theorem projectiveRep_no_trivial_ambient_class_of_klein_cocycle
theorem projectiveRep_ambient_class_eq_spinHalf_of_klein_commutator
theorem projectiveRep_no_trivial_ambient_class_of_klein_commutator
def KleinProjectiveRepresentativesAnticommute
theorem projectiveRep_klein_commutator_eq_neg_one_of_anticommute
theorem projectiveRep_ambient_class_eq_spinHalf_of_klein_anticommute
theorem projectiveRep_no_trivial_ambient_class_of_klein_anticommute
theorem spinHalfKleinCocycleSqrt_not_multiplier
theorem projectiveCocycleClass_z2_square_eq_zero
theorem spinHalfKlein_projectiveCocycleClass_eq_zero_of_raw_cochain_classifier
theorem no_spinHalfKleinCocycleClassifier
class SpinHalfKleinCocycleClassifier
theorem spinHalfKlein_projectiveCocycleClass
class SpinHalfKleinMultiplierClassifier
theorem spinHalfKlein_projectiveMultiplierClass
instance spinHalfKleinMultiplierClassifierConcrete
structure SpinHalfKleinMultiplierReductionData
theorem spinHalfKlein_multiplier_lsm_contradiction_of_reduction
theorem no_spinHalfKlein_multiplier_reduction_data
structure KleinSubgroupMultiplierReductionData
theorem klein_subgroup_multiplier_lsm_contradiction_of_reduction
theorem no_klein_subgroup_multiplier_reduction_data
structure KleinSubgroupRepReductionData
theorem klein_subgroup_rep_lsm_contradiction_of_reduction
theorem no_klein_subgroup_rep_reduction_data
structure KleinSubgroupPhysicalCocycleReductionData
theorem klein_subgroup_physical_cocycle_lsm_contradiction_of_reduction
theorem no_klein_subgroup_physical_cocycle_reduction_data
structure KleinDetectedAmbientPhysicalCocycleReductionData
theorem klein_detected_ambient_physical_cocycle_lsm_contradiction_of_reduction
theorem no_klein_detected_ambient_physical_cocycle_reduction_data
structure KleinDetectedCompatibleAmbientPhysicalCocycleReductionData
theorem klein_detected_compatible_ambient_physical_cocycle_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_physical_cocycle_reduction_data
theorem hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_commutator
structure KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData
theorem klein_detected_compatible_ambient_physical_commutator_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_physical_commutator_reduction_data
theorem hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
structure KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData
theorem klein_detected_compatible_ambient_anticommuting_physical_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_anticommuting_physical_reduction_data
structure SpinHalfKleinReductionData
def SpinHalfKleinReductionData.toTraditionalLSMReductionData
theorem spinHalfKlein_lsm_contradiction_of_reduction
theorem no_spinHalfKlein_reduction_data
structure CalibratedSpinHalfKleinReductionData
theorem calibrated_spinHalfKlein_lsm_contradiction_of_reduction
theorem no_calibrated_spinHalfKlein_reduction_data
```

This is the final reduced MPS contradiction specialized to the finite
Klein/Pauli spin-half cocycle witness.  The raw-cochain obstruction is
important: because `spinHalfKleinCocycle` has a pointwise square root as a raw
cochain, any `Z₂` classifier satisfying the current global
`classOf_mul_inv` rule on all raw cochains must send it to `0`.  Therefore the
remaining classifier work cannot be a calibrated instance of the current raw
cochain interface.  The restricted multiplier interface is now present,
`spinHalfKleinMultiplier` packages the Pauli/Klein multiplier, and the proved
`spinHalfKleinCocycleSqrt_not_multiplier` shows why the raw square-root
obstruction does not apply inside that restricted domain.  The finite
Klein-four restricted classifier is now implemented by the commutator detector
and proved invariant under multiplier coboundary equivalence.  The pullback
bridge lets larger-group data be tested on a `KleinFour` subgroup, and the
generic projective-representation detector turns equality with the restricted
Pauli/Klein cocycle into the nontrivial multiplier class.  The ambient reduced
data package keeps the usual translation equality in the larger group and
records the needed cohomological restriction compatibility as a field.  The
same condition is also named as
`ProjectiveMultiplierClassPullbackCompatible`, giving later ambient cohomology
work a reusable target.  The ambient multiplier and representation detector
theorems then conclude the ambient spin-half class itself from the finite Klein
restriction, and the class-level obstruction theorems rule out a trivial
ambient physical class under the same hypotheses.  The commutator-sign detector
variants reduce the physical spin-half input further: it is enough for the
restricted physical multiplier to have Klein commutator detector `-1`, without
supplying equality to the entire Pauli/Klein cocycle table.  The anticommutation
variant goes one step closer to the double-cover picture by accepting the
linear-map equation `U_z U_x = - U_x U_z` for the two restricted projective
representatives and deriving the commutator detector internally.  The remaining
classifier work is the larger `SO(3)`/`SU(2)` topology and cohomology upgrade
rather than the finite Klein/Pauli calibration.

## `LSM/MPS/LinearLiftProjectiveRep.lean`

This file packages the algebraic core of the double-cover route.  Given a
linear representation of a cover, a section of the base group, and a scalar
defect for section multiplication, it constructs the induced projective
representation:

```lean
structure LinearLiftProjectiveData
def LinearLiftProjectiveData.toProjectiveRep
theorem LinearLiftProjectiveData.toProjectiveRep_rho
theorem LinearLiftProjectiveData.toProjectiveRep_cocycle
```

This is intentionally group-algebraic.  It does not prove a concrete
`SO(3)`/`SU(2)` covering theorem or the corresponding cohomology classifier.

## `LSM/MPS/LinearLiftKleinBridge.lean`

This file connects the generic linear-lift construction to the existing
finite-Klein MPS obstruction.  It packages lift-level anticommutation,
converts physical lift data into `HomMPSTensorRepCovariance`, and reuses the
ambient anticommuting-Klein contradiction theorem:

```lean
def KleinLinearLiftRepresentativesAnticommute
theorem KleinLinearLiftRepresentativesAnticommute.toProjectiveRep
structure KleinLinearLiftCentralSignWitness
theorem KleinLinearLiftCentralSignWitness.toRepresentativesAnticommute
structure HomMPSTensorLinearLiftPhysicalCovariance
def HomMPSTensorLinearLiftPhysicalCovariance.toHomMPSTensorRepCovariance
theorem hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_anticommute
theorem hom_mps_tensor_linear_lift_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
structure KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData
theorem klein_detected_compatible_ambient_linear_lift_physical_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_linear_lift_physical_reduction_data
structure KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData
theorem klein_detected_compatible_ambient_linear_lift_central_sign_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_linear_lift_central_sign_reduction_data
```

This is the current closest Lean interface to the double-cover physical input:
cover-linear data can now be used directly, and cover multiplication with a
sign element acting by `-1` derives the restricted anticommutation internally.
The actual `SO(3)`/`SU(2)` covering and cohomology theorem is still external.

## `LSM/MPS/CentralExtensionLift.lean`

This file moves one layer closer to an actual double-cover formalization.  It
starts from an abstract cover projection and section, defines the section
defect `sec g * sec h * (sec (g*h))^{-1}`, proves that this defect projects to
the identity, and converts the data into `LinearLiftProjectiveData`.

```lean
structure CentralExtensionLinearLiftData
def CentralExtensionLinearLiftData.sectionDefect
theorem CentralExtensionLinearLiftData.projection_sectionDefect
def CentralExtensionLinearLiftData.toLinearLiftProjectiveData
def CentralExtensionLinearLiftData.toProjectiveRep
structure KleinCentralExtensionSignWitness
def KleinCentralExtensionSignWitness.toLinearLiftCentralSignWitness
theorem centralExtension_projectiveRep_ambient_class_eq_spinHalf_of_klein_sign
theorem centralExtension_projectiveRep_no_trivial_ambient_class_of_klein_sign
theorem centralExtension_ambient_class_eq_spinHalf_of_klein_sign
theorem centralExtension_no_trivial_ambient_class_of_klein_sign
structure CentralExtensionSpinHalfClassifierData
theorem CentralExtensionSpinHalfClassifierData.projectiveRep_ambient_class_eq_spinHalf
theorem CentralExtensionSpinHalfClassifierData.projectiveRep_no_trivial_ambient_class
theorem CentralExtensionSpinHalfClassifierData.ambient_class_eq_spinHalf
theorem CentralExtensionSpinHalfClassifierData.no_trivial_ambient_class
structure HomMPSTensorCentralExtensionPhysicalCovariance
def HomMPSTensorCentralExtensionPhysicalCovariance.toHomMPSTensorLinearLiftPhysicalCovariance
theorem hom_mps_tensor_central_extension_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_central_sign
structure KleinDetectedCompatibleAmbientCentralExtensionSignReductionData
theorem klein_detected_compatible_ambient_central_extension_sign_lsm_contradiction_of_reduction
theorem no_klein_detected_compatible_ambient_central_extension_sign_reduction_data
structure CentralExtensionClassifiedMPSReductionData
theorem central_extension_classified_mps_lsm_contradiction_of_reduction
theorem no_central_extension_classified_mps_reduction_data
structure CentralExtensionFullLSMReductionData
def CentralExtensionFullLSMReductionData.toCentralExtensionClassifiedMPSReductionData
theorem central_extension_full_lsm_contradiction_of_reduction
theorem no_central_extension_full_lsm_reduction_data
abbrev QuaternionKleinCover
def quaternionKleinProjection
def quaternionKleinSection
def quaternionKleinSign
structure QuaternionKleinLiftData
def QuaternionKleinLiftData.toCentralExtensionLinearLiftData
def QuaternionKleinLiftData.toCentralExtensionSpinHalfClassifierData
structure QuaternionKleinSubcoverData
def QuaternionKleinSubcoverData.standard
def QuaternionKleinSubcoverData.toKleinCentralExtensionSignWitness
def QuaternionKleinSubcoverData.toCentralExtensionSpinHalfClassifierData
structure QuaternionSubcoverFullLSMReductionData
def QuaternionSubcoverFullLSMReductionData.toCentralExtensionFullLSMReductionData
theorem quaternion_subcover_full_lsm_contradiction_of_reduction
theorem no_quaternion_subcover_full_lsm_reduction_data
structure QuaternionKleinFullLSMReductionData
def QuaternionKleinFullLSMReductionData.toQuaternionSubcoverFullLSMReductionData
theorem quaternion_klein_full_lsm_contradiction_of_reduction
theorem no_quaternion_klein_full_lsm_reduction_data
structure QuaternionKleinLiftFullLSMReductionData
def QuaternionKleinLiftFullLSMReductionData.toHomMPSTensorCentralExtensionPhysicalCovariance
def QuaternionKleinLiftFullLSMReductionData.toQuaternionKleinFullLSMReductionData
theorem quaternion_klein_lift_full_lsm_contradiction_of_reduction
theorem no_quaternion_klein_lift_full_lsm_reduction_data
def transportLinearEquiv
def QuaternionKleinLiftData.transport
def quaternionPauliHomLiftData
def quaternionPauliHomProjectiveRep
structure QuaternionPauliHomFullLSMReductionData
def QuaternionPauliHomFullLSMReductionData.toQuaternionKleinLiftFullLSMReductionData
theorem quaternion_pauli_hom_full_lsm_contradiction_of_reduction
theorem no_quaternion_pauli_hom_full_lsm_reduction_data
structure ProjectiveRepLinearConjugacy
def ProjectiveRepLinearConjugacy.pullback
theorem ProjectiveRepLinearConjugacy.cocycle_eq
theorem ProjectiveRepLinearConjugacy.multiplierClass_eq
theorem ProjectiveRepLinearConjugacy.pullback_multiplierClass_eq
theorem translation_invariant_hom_mps_trivial_physical_class_of_virtual_conjugacy
theorem hom_mps_lsm_z2_spinHalf_of_virtual_conjugacy
theorem translation_invariant_hom_mps_tensor_trivial_physical_class_of_virtual_conjugacy
theorem hom_mps_tensor_lsm_z2_spinHalf_of_virtual_conjugacy
theorem projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_commutator
theorem projectiveRep_klein_pullback_class_eq_spinHalf_of_klein_anticommute
theorem hom_mps_tensor_linear_lift_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
theorem hom_mps_tensor_central_extension_lsm_of_ambient_virtual_translation_and_klein_physical_central_sign
structure KleinDetectedAmbientCentralExtensionTranslatedSignReductionData
theorem klein_detected_ambient_central_extension_translated_sign_lsm_contradiction_of_reduction
theorem no_klein_detected_ambient_central_extension_translated_sign_reduction_data
structure CentralExtensionTranslatedFullLSMReductionData
def CentralExtensionTranslatedFullLSMReductionData.toCentralExtensionFullLSMReductionData
theorem central_extension_translated_full_lsm_contradiction_of_reduction
theorem no_central_extension_translated_full_lsm_reduction_data
structure QuaternionSubcoverTranslatedFullLSMReductionData
def QuaternionSubcoverTranslatedFullLSMReductionData.toQuaternionSubcoverFullLSMReductionData
theorem quaternion_subcover_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_subcover_translated_full_lsm_reduction_data
structure QuaternionKleinTranslatedFullLSMReductionData
def QuaternionKleinTranslatedFullLSMReductionData.toQuaternionKleinFullLSMReductionData
def QuaternionKleinTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem quaternion_klein_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_klein_translated_full_lsm_reduction_data
theorem quaternion_klein_translated_full_lsm_contradiction_of_reduction_no_ambient_class
theorem no_quaternion_klein_translated_full_lsm_reduction_data_no_ambient_class
structure QuaternionKleinLiftTranslatedFullLSMReductionData
def QuaternionKleinLiftTranslatedFullLSMReductionData.toQuaternionKleinLiftFullLSMReductionData
def QuaternionKleinLiftTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_klein_lift_translated_full_lsm_reduction_data
theorem quaternion_klein_lift_translated_full_lsm_contradiction_of_reduction_no_ambient_class
theorem no_quaternion_klein_lift_translated_full_lsm_reduction_data_no_ambient_class
structure QuaternionSubcoverDetectedTranslatedFullLSMReductionData
theorem quaternion_subcover_detected_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_subcover_detected_translated_full_lsm_reduction_data
structure QuaternionPauliHomTranslatedFullLSMReductionData
def QuaternionPauliHomTranslatedFullLSMReductionData.toQuaternionPauliHomFullLSMReductionData
def QuaternionPauliHomTranslatedFullLSMReductionData.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
def QuaternionPauliHomTranslatedFullLSMReductionData.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction
theorem no_quaternion_pauli_hom_translated_full_lsm_reduction_data
theorem quaternion_pauli_hom_translated_full_lsm_contradiction_of_reduction_no_ambient_class
theorem no_quaternion_pauli_hom_translated_full_lsm_reduction_data_no_ambient_class
```

The direct detector theorems prove that the induced ambient projective
multiplier class is `Z2ProjectiveClass.spinHalf` and therefore not trivial.
`CentralExtensionSpinHalfClassifierData` packages the two external inputs
needed from a future concrete continuous-group theorem: pullback compatibility
for the Klein subgroup and the cover-level central-sign witness.
`CentralExtensionFullLSMReductionData` is the named top-level endpoint for this
route after excluding the ground-state-to-MPS chain; it is only a wrapper over
the classified central-extension reduced data, so it adds no new assumptions.
The module remains algebraic: it assumes a cover projection, section, scalar
defect action, and finite-Klein central-sign witness.  The concrete Lie-group
construction and continuous cohomology classifier are still separate work.

`LSM/MPS/FullNoAmbientLSMInterface.lean` names the strongest current
finite-detected endpoint, avoiding ambient class assumptions entirely:

```lean
inductive KleinPhysicalSpinHalfDetector
constructor KleinPhysicalSpinHalfDetector.cocycle
constructor KleinPhysicalSpinHalfDetector.multiplierCocycle
theorem KleinPhysicalSpinHalfDetector.to_restricted_spinHalf_class
structure DetectedKleinFullNoAmbientLSMReductionData
theorem detected_klein_full_no_ambient_lsm_contradiction_of_reduction
theorem no_detected_klein_full_no_ambient_lsm_reduction_data
def HomMPSTensorCovariance.toHomMPSTensorRepCovarianceNoAmbientClass
def HomMPSTensorMultiplierCovariance.toHomMPSTensorRepCovarianceNoAmbientClass
def HomMPSTensorRepCovariance.toHomMPSTensorRepCovarianceNoAmbientClass
def HomMPSTensorLinearLiftPhysicalCovariance.toHomMPSTensorLinearLiftPhysicalCovarianceNoAmbientClass
def HomMPSTensorCentralExtensionPhysicalCovariance.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
def SpinHalfKleinReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def CalibratedSpinHalfKleinReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def SpinHalfKleinMultiplierReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinSubgroupMultiplierReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinSubgroupRepReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinSubgroupPhysicalCocycleReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedAmbientPhysicalCocycleReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientPhysicalCocycleReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientLinearLiftPhysicalReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientLinearLiftCentralSignReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedCompatibleAmbientCentralExtensionSignReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedAmbientCentralExtensionTranslatedSignReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def CentralExtensionClassifiedMPSReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def CentralExtensionFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def CentralExtensionTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionSubcoverFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionSubcoverTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionSubcoverDetectedTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedRepCommutatorRestrictedReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedRepAnticommutingRestrictedReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def KleinDetectedAmbientCentralExtensionRestrictedSignReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionSubcoverRestrictedTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionKleinFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionKleinTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionKleinLiftFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionKleinLiftTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionPauliHomFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
def QuaternionPauliHomTranslatedFullLSMReductionData.toDetectedKleinFullNoAmbientLSMReductionData
```

This endpoint takes Hom-space tensor covariance, explicit virtual translation,
and a restricted Klein detector.  The detector can be a multiplier commutator
sign `-1`, anticommuting restricted projective representatives, equality with
the concrete Pauli/Klein projective cocycle, or equality with the concrete
Pauli/Klein multiplier cocycle.  The class map appears only over the finite
detected `KleinFour`.  All previously separate finite detected branches now
have direct conversions into this endpoint.  Classful multiplier-level,
raw-cocycle, representation-level, linear-lift, and central-extension Hom
tensor packages can be forgotten to no-ambient packages.  The corrected
multiplier-table endpoints, projective-cocycle table endpoints, concrete
raw-cocycle Klein/Pauli endpoints, compatible ambient detector endpoints,
translated sign endpoints, quaternion-subcover endpoints, finite quaternion
endpoints, concrete quaternion-lift endpoints, and transported Pauli-Hom
endpoints now all map here when explicit virtual conjugacy is available.  Older
full endpoints that store only virtual class equality take that conjugacy as an
extra argument.

`LSM/MPS/QuaternionKleinCover.lean` supplies the concrete finite-cover version
for the detected Klein subgroup.  It uses Mathlib's `QuaternionGroup 2` as
`QuaternionKleinCover`, defines the quotient projection to `KleinFour`, fixes a
section, and proves the section's central-sign commutator.  The
`QuaternionKleinLiftData` structure records a linear representation of this
cover and the central sign acting by `-id`; it converts directly into
`CentralExtensionLinearLiftData` and the packaged spin-half classifier for the
identity Klein subgroup.

`LSM/MPS/QuaternionSubcoverBridge.lean` handles the ambient-cover version of the
same finite input.  `QuaternionKleinSubcoverData` records a homomorphism from
the concrete quaternion cover into an ambient cover, compatibility between the
ambient section and the fixed quaternion section over the detected Klein
subgroup, and the central sign acting by `-id`.  It derives
`KleinCentralExtensionSignWitness`, the packaged central-extension classifier,
and a `QuaternionSubcoverFullLSMReductionData` contradiction wrapper.  The
finite-specialized `QuaternionKleinFullLSMReductionData` version fixes the base
symmetry group to `KleinFour`, so the identity pullback compatibility instance
is used internally rather than supplied as a field.  The direct
`QuaternionKleinLiftFullLSMReductionData` version starts from concrete
`QuaternionKleinLiftData (VR →ₗ[ℂ] VL)` on the Hom space and constructs the
standard identity subcover package internally.

`LSM/MPS/QuaternionPauliHomBridge.lean` specializes this endpoint to the
explicit Pauli lift.  It defines transport of `QuaternionKleinLiftData` along a
linear equivalence and then transports `quaternionPauliLiftData` from `Qubit` to
any Hom space equipped with `(VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit`, yielding the concrete
`QuaternionPauliHomFullLSMReductionData` contradiction wrapper.

`LSM/MPS/VirtualTranslationClass.lean` proves that linearly conjugate projective
representations have equal cocycles and multiplier classes.  The
central-extension full endpoint and the quaternion-subcover endpoints now have
translated variants that use this theorem to replace the raw
`translation_virtual_class` field by an explicit `ProjectiveRepLinearConjugacy`
between the left and right virtual actions.  The
`LSM/MPS/QuaternionPauliHomTranslationBridge.lean` module gives the same
translated version for the concrete Pauli-Hom specialization.

The restricted detected route avoids the ambient pullback-compatibility
assumption for the contradiction itself.  `VirtualTranslationClass.lean`
provides `pullback_multiplierClass_eq`, `SpinHalfKlein.lean` identifies the
restricted Klein physical class from a commutator or anticommutation sign, and
`LinearLiftKleinBridge.lean`/`CentralExtensionLift.lean` combine those facts
with the subgroup-detected Hom tensor theorem.  The resulting
`QuaternionSubcoverDetectedTranslatedFullLSMReductionData` endpoint needs a
detected quaternion subcover and explicit virtual translation, but no
`ProjectiveMultiplierClassPullbackCompatible` field.

`LSM/MPS/RestrictedDetectedKleinRoute.lean` removes one more ambient
bookkeeping requirement from that detected route.  It defines
`HomMPSTensorRepCovarianceNoAmbientClass`, proves
`hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback_no_ambient_class`, and supplies
direct no-ambient projective-representation detector wrappers:

```lean
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_commutator_no_ambient_class
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_anticommute_no_ambient_class
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_cocycle_no_ambient_class
theorem hom_mps_tensor_rep_lsm_z2_spinHalf_of_virtual_translation_and_klein_physical_multiplier_cocycle_no_ambient_class
structure KleinDetectedRepCommutatorRestrictedReductionData
structure KleinDetectedRepAnticommutingRestrictedReductionData
structure KleinDetectedRepCocycleRestrictedReductionData
structure KleinDetectedRepMultiplierCocycleRestrictedReductionData
```

It also supplies no-ambient linear-lift, central-extension, and
quaternion-subcover wrappers.
The final
`QuaternionSubcoverRestrictedTranslatedFullLSMReductionData` endpoint classifies
only the pulled-back multiplier over the detected finite `KleinFour`; it needs
no ambient `ProjectiveMultiplierClassGroup G Z2ProjectiveClass` instance.
`QuaternionPauliHomTranslationBridge.lean` now has a direct conversion from the
explicit transported Pauli `Q₈` Hom endpoint into this restricted no-ambient
endpoint, giving the concrete Pauli-Hom translated data the same proof path.
`RestrictedDetectedKleinRoute.lean` also adds direct no-ambient wrappers for
`QuaternionKleinTranslatedFullLSMReductionData` and
`QuaternionKleinLiftTranslatedFullLSMReductionData`, so the finite translated
quaternion-subcover and concrete quaternion-lift endpoints can bypass the older
virtual multiplier-class equality route.

`LSM/MPS/CoordinateNoAmbientBridge.lean` connects finite coordinate Hom tensor
data to this same no-ambient endpoint:

```lean
def CoordinateHomTensor.toHomMPSTensorRepCovarianceNoAmbientClass
def CoordinateHomTensor.toDetectedKleinFullNoAmbientLSMReductionData
def CoordinateHomTensor.toKleinDetectedRepCommutatorRestrictedReductionData
def CoordinateHomTensor.toKleinDetectedRepAnticommutingRestrictedReductionData
def CoordinateHomTensor.toKleinDetectedRepCocycleRestrictedReductionData
def CoordinateHomTensor.toKleinDetectedRepMultiplierCocycleRestrictedReductionData
def CoordinateHomTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
def CoordinateHomTensor.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem coordinate_hom_tensor_detected_klein_full_no_ambient_lsm_contradiction
theorem coordinate_hom_tensor_klein_rep_commutator_restricted_lsm_contradiction
theorem coordinate_hom_tensor_klein_rep_anticommuting_restricted_lsm_contradiction
theorem coordinate_hom_tensor_klein_rep_cocycle_restricted_lsm_contradiction
theorem coordinate_hom_tensor_klein_rep_multiplier_cocycle_restricted_lsm_contradiction
theorem coordinate_hom_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
def PhysicalIndexedCoordinateTensor.toHomMPSTensorRepCovarianceNoAmbientClass
def PhysicalIndexedCoordinateTensor.toDetectedKleinFullNoAmbientLSMReductionData
def PhysicalIndexedCoordinateTensor.toKleinDetectedRepCommutatorRestrictedReductionData
def PhysicalIndexedCoordinateTensor.toKleinDetectedRepAnticommutingRestrictedReductionData
def PhysicalIndexedCoordinateTensor.toKleinDetectedRepCocycleRestrictedReductionData
def PhysicalIndexedCoordinateTensor.toKleinDetectedRepMultiplierCocycleRestrictedReductionData
def PhysicalIndexedCoordinateTensor.toHomMPSTensorCentralExtensionPhysicalCovarianceNoAmbientClass
def PhysicalIndexedCoordinateTensor.toQuaternionSubcoverRestrictedTranslatedFullLSMReductionData
theorem physical_indexed_coordinate_tensor_detected_klein_full_no_ambient_lsm_contradiction
theorem physical_indexed_coordinate_tensor_klein_rep_commutator_restricted_lsm_contradiction
theorem physical_indexed_coordinate_tensor_klein_rep_anticommuting_restricted_lsm_contradiction
theorem physical_indexed_coordinate_tensor_klein_rep_cocycle_restricted_lsm_contradiction
theorem physical_indexed_coordinate_tensor_klein_rep_multiplier_cocycle_restricted_lsm_contradiction
theorem physical_indexed_coordinate_tensor_quaternion_subcover_restricted_translated_lsm_contradiction
```

These declarations do not prove the physical-index tensor symmetry equation.
They package the coordinate linear map `CoordinateHomTensor.toLinearMap` once
the covariance equation, explicit virtual translation, and either a direct
restricted projective-representation detector or finite quaternion subcover
witness have been supplied.  The direct detector can be a commutator sign,
anticommutation of restricted representatives, concrete projective cocycle
table, or concrete multiplier cocycle table.  The nonzero Hom tensor hypothesis
can be obtained from a single nonzero coordinate coefficient, and the
physical-indexed version provides the same witness after selecting the physical
index.  They can now also target the unified
`DetectedKleinFullNoAmbientLSMReductionData` endpoint directly through
`KleinPhysicalSpinHalfDetector`.  The physical-indexed wrappers do the same for
a selected `homMap p`, delegating to the associated `homTensor p`.
