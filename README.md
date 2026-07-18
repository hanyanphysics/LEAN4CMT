# LEAN4CMT

LEAN4CMT is a Lean 4 formalization of algebraic Lieb-Schultz-Mattis (LSM)
obstructions.  It now has two checked branches: a finite-chain projective
anomaly theorem and an MPS projective-class contradiction detected on a finite
Klein-four subgroup.

The project remains finite-dimensional.  Its strongest MPS theorem is a
reduction result: once nonzero Hom-tensor covariance, explicit translation
conjugacy of the virtual actions, and a finite spin-half detector are supplied,
Lean derives a contradiction.  The deep chain from a unique gapped symmetric
ground state to those MPS inputs is not formalized.

See [docs/RESULTS.md](docs/RESULTS.md) for the authoritative theorem inventory,
assumption boundary, and canonical proof route.

## Current Status

The principal checked results are:

- a projective-representation finite-size obstruction, including a concrete
  odd-chain Pauli Hamiltonian/eigenspace theorem;
- the Hom-space action `X ↦ V_L(g) X V_R(g)⁻¹` with cocycle `ω_L ω_R⁻¹`;
- the MPS relation `[ω_phys] = [ω_L] - [ω_R]` from nonzero coherent tensor
  covariance;
- triviality of the physical class from explicit conjugacy of the left and
  right virtual actions;
- a concrete finite-Klein `Z₂` spin-half classifier with four accepted detector
  forms;
- the unified no-ambient contradiction
  `detected_klein_full_no_ambient_lsm_contradiction_of_reduction`;
- coordinate and selected physical-index wrappers feeding that endpoint.

The central-extension, quaternion-subcover, and concrete Pauli-lift branches
are retained as alternative ways to construct the same finite detector data.
They are not separate prerequisites of the canonical result.

<details>
<summary>Detailed implementation inventory</summary>

The repository currently contains:

- A Lake project using Mathlib.
- A finite cyclic translation model on `Fin L`.
- A finite tensor-product chain model using `PiTensorProduct`.
- Product states and translation invariance for finite chains.
- A projective-representation interface using invertible linear maps and
  unit-valued cocycles.
- Local and tensor-level symmetry definitions.
- A proved local toy LSM obstruction.
- Tensor contraction maps that extract one local factor from a pure tensor.
- A reusable pure-tensor proportionality lemma: equality against a nonzero
  reference pure tensor forces each factor to be a nonzero scalar multiple of
  the reference factor, with a specialized uniform-tensor form for nonempty
  chains.
- A proved tensor-level bridge from global tensor symmetry to a common local
  eigenvector.
- A proved cohomological lemma: a common eigenvector makes the cocycle a
  coboundary.
- A proved tensor-level toy LSM obstruction under `¬ ρ.CoboundaryCocycle`.
- A proved abstract finite-size anomaly obstruction under `ω ^ L ≠ 1`, plus
  the finite-order condition `orderOf ω ∤ L`.
- A concrete tensor-power construction: local `u v = ω v u` implies global
  `U V = ω ^ L V U` on `ChainHilbert L H`.
- A proved bridge from a unique invariant state line to the common-eigenvector
  hypothesis used by the finite-size anomaly obstruction.
- A proved bridge from a commuting projective symmetry pair to a local
  finite-size anomaly, with phase
  `cocycle g h * (cocycle h g)⁻¹`.
- A concrete Pauli spin-half finite-size anomaly witness on `Qubit = Fin 2 → ℂ`,
  proving `Z X = - X Z` and the resulting tensor-power obstruction for
  incompatible chain length, including the direct odd-chain specialization.
- A concrete odd-chain Pauli Hamiltonian/eigenspace corollary: tensor-power
  Pauli `Z` and `X` symmetries commuting with the Hamiltonian rule out a unique
  selected eigenspace line when `L` is odd.
- A concrete Klein-four spin-half projective representation using Pauli `X`
  and `Z`, with explicit cocycle table and proved projective commutator phase
  `-1`, again including the odd-chain finite-size obstruction and its
  Hamiltonian/eigenspace form.
- A proved projective-symmetry version of the abstract finite-size LSM
  obstruction.
- A lightweight eigenspace bridge: if a symmetry operator commutes with a
  Hamiltonian operator, then it preserves every selected energy eigenspace.
- A projective finite-size LSM theorem whose symmetry assumptions are written
  as commutation with the Hamiltonian operator, rather than as manually assumed
  ground-sector preservation.
- An abstract MPS projective-class layer, including a cocycle-class interface
  and a theorem deriving
  `[omega_phys] = [omega_left] - [omega_right]` from nonzero coherent
  physical/combined-virtual covariance plus
  `omega_combined = omega_left * omega_right^{-1}`.
- A restricted projective-multiplier class interface for genuine multiplier
  data, separating the valid cohomology route from arbitrary raw two-cochains,
  plus a concrete Klein-four `Z₂` classifier by the Pauli commutator sign,
  proved invariant under multiplier coboundary equivalence.
- A bridge from projective representations on nontrivial complex modules to
  actual projective multipliers, plus restriction along group homomorphisms.
- A generic linear-lift bridge turning a linear representation of a covering
  group, a section, and a scalar multiplication defect into a projective
  representation of the base group.
- A linear-lift Klein/MPS bridge letting cover-linear physical symmetry data,
  including a cover-level central sign acting by `-1`, feed the existing
  ambient finite-Klein spin-half contradiction route.
- A central-extension lift bridge deriving the section defect from a cover
  projection and section, and detecting the ambient spin-half class directly
  before feeding the same finite-Klein MPS route.  The final external
  classifier input is also packaged as reusable central-extension spin-half
  classifier data.
- A Hom-space MPS virtual-action layer deriving the combined action
  `X |-> V_L(g) X V_R(g)^{-1}` on `VR →ₗ[ℂ] VL` from explicit left and right
  virtual projective representations, with cocycle
  `omega_left * omega_right^{-1}`.
- A Hom-space tensor-equation bridge packaging the pointwise covariance
  equation `rho_phys(g) A = V_L(g) A V_R(g)^{-1}` and converting it to the
  existing physical-virtual class theorem.  The Hom-space and pointwise tensor
  layers can now take explicit virtual linear conjugacy directly instead of a
  bare left/right virtual class-equality hypothesis.
- A restricted-multiplier Hom-space tensor bridge proving the same MPS
  physical-virtual relation through actual projective multipliers rather than
  the raw-cochain class interface, including a pullback/subgroup-detection
  version.
- A representation-level Hom-space tensor bridge deriving the multiplier data
  from projective representations and a nonzero Hom tensor.
- A coordinate Hom tensor bridge constructing `VR →ₗ[ℂ] VL` from finite virtual
  basis data and a coefficient matrix, with the expected column formula on
  right-basis vectors.  A nonzero coordinate coefficient now gives the required
  nonzero Hom-map witness directly.
- A physical-indexed coordinate tensor bridge turning
  `MPSTensor.coeff : Physical → LeftIndex → RightIndex → ℂ` into a family
  `Physical → (VR →ₗ[ℂ] VL)` of Hom-space tensors, with the analogous nonzero
  witness from a selected nonzero coefficient.
- A coordinate no-ambient bridge packaging finite coordinate Hom tensors
  directly into the restricted quaternion-subcover endpoint once covariance,
  explicit virtual translation, and finite subcover sign data are supplied.
  The same bridge has selected-physical-index wrappers for physical-indexed
  coordinate coefficient data.  It also now exposes direct coordinate and
  selected-physical-index wrappers for the no-ambient restricted
  projective-representation commutator, anticommutation, projective-cocycle
  table, and multiplier-cocycle table detectors, so callers do not have to pass
  through quaternion lift data when the raw finite detector is already
  available.  These coordinate tensors can also now package directly into
  `DetectedKleinFullNoAmbientLSMReductionData` through the unified
  `KleinPhysicalSpinHalfDetector`.
- A full no-ambient detected-Klein MPS endpoint:
  `DetectedKleinFullNoAmbientLSMReductionData` packages Hom-space tensor
  covariance, explicit virtual translation, and a finite restricted Klein
  physical detector.  The detector can be a multiplier commutator sign `-1`,
  anticommuting restricted projective representatives, equality with the
  concrete Pauli/Klein projective cocycle, or equality with the concrete
  Pauli/Klein multiplier cocycle.  This is the current strongest algebraic
  endpoint after excluding the
  ground-state-to-MPS/canonical-form chain.  The central-extension sign,
  classful representation-level detector, linear-lift, central-extension,
  quaternion-subcover, finite quaternion, concrete quaternion-lift, and
  transported Pauli-Hom branches now all convert into this unified endpoint
  whenever explicit virtual linear conjugacy is available.
- A final MPS reduction interface proving that once the remaining physics
  reductions supply Hom-space tensor covariance, translation equality of
  virtual classes, and the nontrivial spin-half physical class, contradiction
  follows, plus a wrapper replacing the bare physical-class assertion by
  equality with the concrete Klein/Pauli spin-half cocycle and a classifier
  calibration.  This is also packaged as concrete Klein/Pauli reduced data
  whose nonexistence is proved.  A further check proves that the current
  raw-cochain classifier interface is too broad to calibrate this cocycle
  nontrivially; the restricted multiplier route now packages
  `spinHalfKleinMultiplier`, classifies it concretely for the Klein-four model,
  proves the corrected multiplier reduced data is contradictory, and exposes a
  `KleinFour →* G` subgroup wrapper for larger symmetry groups.  The latest
  wrapper lets larger-group representation data state the physical spin-half
  input directly as equality of restricted projective-representation cocycles,
  backed by a generic finite-subgroup detector for projective representations.
  An ambient wrapper also transports translation equality of virtual classes
  from the larger group to the Klein subgroup when the class map is compatible
  with pullback; that compatibility is now a named multiplier-class interface.
  The same restriction data also proves the ambient physical multiplier class is
  the spin-half class, and therefore rules out a trivial ambient physical class.
  A commutator-sign variant now uses only the restricted Klein detector value
  `-1`, avoiding equality with the full Pauli/Klein cocycle table.  A
  lift-level variant takes anticommutation of the two restricted projective
  representatives as input, matching the usual double-cover sign witness.  A
  separate linear-lift constructor now formalizes how covering-group linear
  representation data induces a projective representation, and the latest
  bridge lets that lift data serve directly as the physical Hom-space symmetry
  in the ambient finite-Klein MPS contradiction.  A central-sign witness now
  derives the needed restricted anticommutation from cover multiplication plus
  the sign element's scalar action.  A central-extension wrapper now derives
  the section defect from a cover projection and section, proves the induced
  ambient projective class is spin-half, and rules out a trivial ambient class.
  The same assumptions are now packaged as reusable central-extension spin-half
  classifier data, reducing the remaining continuous-group input to constructing
  that package for the actual `SO(3)`/`SU(2)` topology and classifier.  The
  ambient central-extension endpoint is also named as
  `CentralExtensionFullLSMReductionData`: after the excluded
  ground-state-to-MPS chain supplies Hom-space tensor covariance, translation
  equality of virtual classes, and this central-extension classifier package,
	  Lean proves the corresponding reduced data cannot exist.  A restricted
	  detected variant now proves the contradiction after restriction to the
	  detected Klein subgroup, so ambient pullback-compatibility is no longer
	  needed for that contradiction route; it remains future work for identifying
	  the full ambient `SO(3)`/`SU(2)` class itself.  The finite
	  quaternion preimage of the detected Klein subgroup is now also formalized as
	  `QuaternionKleinCover = QuaternionGroup 2`, with its quotient map to
	  `KleinFour`, section, central sign, and a lift-data bridge into the
	  central-extension classifier package.  A quaternion-subcover bridge now lets
	  an ambient central-extension physical lift supply that finite `Q₈ -> V₄`
	  subcover directly, replacing the abstract classifier field by concrete
	  subcover, central-sign, and pullback-compatibility data.  The finite
	  `QuaternionKleinFullLSMReductionData` specialization works directly over the
	  detected `KleinFour`, so no ambient pullback-compatibility field is needed.
	  The concrete `QuaternionKleinLiftFullLSMReductionData` endpoint now starts
	  directly from `QuaternionKleinLiftData (VR →ₗ[ℂ] VL)` on the Hom space and
	  converts it into that finite full-reduction contradiction.  A Pauli-Hom
	  bridge transports the explicit Pauli `Q₈` lift on `Qubit` across a linear
	  equivalence `(VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit`, giving the concrete
	  `QuaternionPauliHomFullLSMReductionData` endpoint.  A virtual-translation
	  bridge now derives the left/right virtual multiplier-class equality from an
	  explicit linear conjugacy of the two virtual projective actions, yielding
	  `CentralExtensionTranslatedFullLSMReductionData`, translated quaternion
	  subcover endpoints, and `QuaternionPauliHomTranslatedFullLSMReductionData`.
	  The strongest detected endpoint is now the no-ambient-class route in
	  `LSM.MPS.RestrictedDetectedKleinRoute`: it proves the contradiction from
	  raw ambient projective-representation Hom tensor covariance, explicit
	  virtual translation, and a concrete quaternion subcover, while using the
	  projective class map only after restriction to the detected `KleinFour`.
	  The endpoint
	  `QuaternionSubcoverRestrictedTranslatedFullLSMReductionData` therefore
	  needs no ambient pullback-compatibility field and no ambient
	  `ProjectiveMultiplierClassGroup G Z2ProjectiveClass` instance.  The
	  same no-ambient route now also has direct representation-level endpoints
	  for a restricted Klein commutator sign, anticommuting restricted
	  projective representatives, equality with the concrete Pauli/Klein
	  projective cocycle table, or equality with the concrete Pauli/Klein
	  multiplier cocycle table.  The first two are packaged as
	  `KleinDetectedRepCommutatorRestrictedReductionData` and
	  `KleinDetectedRepAnticommutingRestrictedReductionData`; the cocycle-table
	  variants are packaged as `KleinDetectedRepCocycleRestrictedReductionData`
	  and `KleinDetectedRepMultiplierCocycleRestrictedReductionData`.  These wrappers
	  are the raw projective-representation form underneath the
	  central-extension and quaternion-subcover presentations.
	  The top-level unified form is
	  `DetectedKleinFullNoAmbientLSMReductionData`, using
	  `KleinPhysicalSpinHalfDetector` to accept all four detector forms while
	  avoiding ambient class assumptions entirely.
	  The
	  concrete `QuaternionPauliHomTranslatedFullLSMReductionData` endpoint now
	  also converts directly into that no-ambient restricted endpoint, so the
	  transported Pauli `Q₈` lift has a proof path that uses projective classes
	  only over the detected finite `KleinFour`.  The finite translated
	  quaternion-subcover and quaternion-lift endpoints also have direct
	  no-ambient restricted wrappers, so the concrete finite quaternion branch no
	  longer has to route through the older virtual-class-equality endpoints.
	  The classful central-extension Hom tensor package can now also be
	  forgotten to the no-ambient package; consequently
	  `CentralExtensionTranslatedFullLSMReductionData` maps directly to
	  `DetectedKleinFullNoAmbientLSMReductionData`, while
	  `CentralExtensionFullLSMReductionData` maps there once an explicit virtual
	  conjugacy is provided in addition to its virtual class equality.  The same
	  forgetful adapter pattern now covers classful representation-level Hom
	  tensor covariance, classful raw-cocycle Hom tensor covariance, classful
	  linear-lift covariance, compatible ambient commutator/anticommuting
	  detectors, linear-lift sign data, quaternion subcover data, corrected
	  multiplier-table and projective-cocycle detector endpoints, the concrete
	  raw-cocycle Klein/Pauli endpoints, and the non-translated transported
	  Pauli-Hom endpoint once an explicit virtual conjugacy is supplied.

The latest checked build completed successfully:

```bash
lake build
```

The Lean files are intended to build without `axiom`, `admit`, or `sorry`.

</details>

## Main Theorems

The local theorem is in `LSM/LSM/ToyLSM.lean`:

```lean
theorem toy_lsm (ρ : ProjectiveRep G H) (hω : ¬ ρ.TrivialCocycle) :
    ¬ ∃ ψ : ProductState L H, ψ.Nonzero ∧ TranslationInvariant ψ ∧ Symmetric ρ ψ
```

In words:

If the local projective cocycle is pointwise nontrivial, then there is no
nonzero product state that is simultaneously translation invariant and locally
symmetric at every site.

This is a local-factor toy theorem.  The stronger physical statement should
replace `Symmetric ρ ψ` with tensor-level/global symmetry.

The tensor-level theorem is in `LSM/LSM/GlobalToyLSM.lean`:

```lean
theorem toy_lsm_global
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor
```

In words: if the projective cocycle is cohomologically nontrivial, then no
nonzero translation-invariant product state is fixed by the global
tensor-product symmetry action.

There is also a physics-facing wrapper using the finite-dimensional
Hilbert-space bundle:

```lean
theorem toy_lsm_global_finiteHilbert
    [FiniteHilbertSpace H]
    (ρ : ProjectiveRep G H) (hω : ¬ ρ.CoboundaryCocycle) :
    ¬ ∃ ψ : ProductState L H,
      ψ.Nonzero ∧ TranslationInvariant ψ ∧ TensorSymmetric ρ ψ.tensor
```

The abstract finite-size anomaly theorem is in `LSM/LSM/FiniteSizeAnomaly.lean`:

```lean
theorem no_common_eigenvector_of_power_phase_ne_one
    (left right : H ≃ₗ[ℂ] H) (ω : ℂˣ) (L : ℕ)
    (hcomm :
      left.toLinearMap.comp right.toLinearMap =
        ((ω ^ L : ℂˣ) : ℂ) • right.toLinearMap.comp left.toLinearMap)
    (hωL : ω ^ L ≠ 1) :
    ¬ ∃ v : H, CommonEigenvectorFor left right v
```

There is also a divisibility form:

```lean
theorem no_common_eigenvector_of_order_not_dvd :
    ¬ orderOf ω ∣ L →
    ¬ ∃ v : H, CommonEigenvectorFor left right v
```

In words: if the finite-size commutator phase is nontrivial, then even a
one-dimensional invariant state space is impossible, because such a state
would give a nonzero common eigenvector.

The concrete tensor-power construction is also in
`LSM/LSM/FiniteSizeAnomaly.lean`:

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

The packaged version is:

```lean
noncomputable def tensorPowerAnomaly
    {L : ℕ} (A : FiniteSizeAnomaly H) :
    FiniteSizeAnomaly (ChainHilbert L H)
```

The route-1 bridge from a unique invariant state line to the anomaly
obstruction is also proved:

```lean
theorem tensorPowerAnomaly_no_unique_invariant_state_line_of_order_not_dvd
    (hL : ¬ orderOf A.phase ∣ L) :
    ¬ ∃ (State : ChainHilbert L H → Prop) (Ψ : ChainHilbert L H),
      (tensorPowerAnomaly (L := L) A).UniqueInvariantStateLine State Ψ
```

Here `State` is an abstract predicate for the relevant one-dimensional sector,
for example a future ground-state subspace or symmetric ground-state sector.

The projective-representation-to-anomaly bridge is in
`LSM/LSM/ProjectiveToAnomaly.lean`.  A commuting pair of symmetry elements
`g`, `h` has projective commutator phase

```lean
CommutatorPhase ρ w = ρ.cocycle w.g w.h * (ρ.cocycle w.h w.g)⁻¹
```

and gives a local finite-size anomaly:

```lean
def projective_rep_gives_local_anomaly
    (ρ : ProjectiveRep G H) (w : ProjectivePhaseWitness ρ) :
    FiniteSizeAnomaly H
```

The main projective-symmetry finite-size obstruction is:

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

In physics language: a commuting pair of projective onsite symmetries gives an
anomaly phase.  If the chain length is incompatible with that anomaly period,
then a unique ground-state ray preserved by the corresponding finite-chain
symmetries is impossible.

The lightweight eigenspace bridge is in `LSM/LSM/SpectralGroundSpace.lean`:

```lean
def EigenspaceSet (T : H →ₗ[ℂ] H) (E : ℂ) : Set H :=
  {ψ : H | T ψ = E • ψ}

theorem invariant_eigenspace_of_commute
    (hcomm : U.comp T = T.comp U) :
    InvariantUnder U (EigenspaceSet T E)
```

This lets the projective finite-size theorem be stated with Hamiltonian
commutation assumptions:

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

Here `E0` is a selected energy value.  The theorem does not prove that `E0` is
the lowest energy; that remains external data at this stage.

The concrete Pauli odd-chain Hamiltonian endpoint is in
`LSM/LSM/PauliHamiltonian.lean`:

```lean
theorem pauli_finite_size_LSM_of_odd :
    (Ham : Hamiltonian (ChainHilbert L Qubit)) →
    Odd L →
    UniqueGroundStateLine Ham.groundSpace →
    SymmetryPreservesGroundSpace Ham (tensorPowerOperator pauliZ).toLinearMap →
    SymmetryPreservesGroundSpace Ham (tensorPowerOperator pauliX).toLinearMap →
    False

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

The strongest MPS reduction endpoint is in
`LSM/MPS/FullNoAmbientLSMInterface.lean`:

```lean
theorem detected_klein_full_no_ambient_lsm_contradiction_of_reduction
    (D : DetectedKleinFullNoAmbientLSMReductionData G VL VR) :
    False
```

`D` packages a nonzero coherently covariant Hom tensor, explicit linear
conjugacy of the two virtual projective actions, and one finite Klein-four
spin-half detector.  The theorem uses projective-class bookkeeping only over
the detected finite subgroup.  It does not construct `D` from a Hamiltonian or
ground state.

## Repository Layout

```text
LSM.lean
LSM/
  Basic/
    FiniteHilbert.lean
    Translation.lean
    TensorProduct.lean
    TensorContraction.lean
    Symmetry.lean
  SpinChain/
    ProductStates.lean
  Cohomology/
    ProjectiveRep.lean
  LSM/
    ToyLSM.lean
    GlobalToyLSM.lean
    FiniteSizeAnomaly.lean
    PauliAnomaly.lean
    PauliHamiltonian.lean
    InvariantSubspace.lean
    GroundSpace.lean
    Hamiltonian.lean
    SpectralGroundSpace.lean
    ProjectiveToAnomaly.lean
  MPS/
    Results.lean
    HomVirtualAction.lean
    HomTensorBridge.lean
    RestrictedDetectedKleinRoute.lean
    FullNoAmbientLSMInterface.lean
    CoordinateHomTensor.lean
    CoordinateNoAmbientBridge.lean
docs/
  RESULTS.md
  BUILD_AND_USAGE.md
  MATHEMATICAL_OVERVIEW.md
  CODE_WALKTHROUGH.md
  PROOF_STATUS_AND_ROADMAP.md
lakefile.toml
lean-toolchain
lake-manifest.json
```

## Documentation

- `docs/RESULTS.md`: authoritative result inventory, canonical proof route,
  exact assumption boundary, and retained alternative branches.
- `docs/BUILD_AND_USAGE.md`: how to install Lean, fetch dependencies, and
  build the project.
- `docs/MATHEMATICAL_OVERVIEW.md`: the mathematical goal and the simplified
  toy theorem.
- `docs/CODE_WALKTHROUGH.md`: file-by-file explanation of the Lean code.
- `docs/PROOF_STATUS_AND_ROADMAP.md`: exhaustive declaration-level development
  history and remaining work.

## Quick Start

Install Lean through `elan`, then from the repository root run:

```bash
lake update
lake build
```

If `lake` is not on your shell path, use:

```bash
~/.elan/bin/lake build
```

## Design Principles

- Keep the first milestone finite-dimensional.
- Use Mathlib structures instead of defining custom algebra.
- Prove small reusable lemmas before attempting the full physical theorem.
- Distinguish local-factor symmetry from tensor-level/global symmetry.
- Treat cohomological triviality as coboundary, not merely pointwise equality
  of the cocycle with `1`.

## Next Major Task

Within the finite-dimensional algebraic scope, the canonical no-ambient MPS
endpoint is closed.  The main missing physics is the deep upstream chain from a
unique gapped translation-invariant symmetric ground state to injective/split
MPS data, tensor covariance, and virtual translation conjugacy.  A full
`SO(3)`/`SU(2)` classifier and a more physical Hamiltonian/spectral-gap layer
are separate extensions; neither is hidden inside the present reduction
theorem.
