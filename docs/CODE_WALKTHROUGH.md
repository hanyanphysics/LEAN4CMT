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
