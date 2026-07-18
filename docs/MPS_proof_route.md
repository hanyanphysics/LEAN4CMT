# LEAN4CMT: Complete Logic Flow, Current Status, and Future MPS-LSM Route

Version: June 2026

This document gives the physical narrative and historical route through the
formalization.  For the current theorem inventory, canonical proof path, and
precise assumption boundary, see [`RESULTS.md`](RESULTS.md).  In particular,
the no-ambient finite-Klein endpoint is canonical; the ambient, cover, and
quaternion constructions below are optional input routes into it.

---

# Executive Summary

The current LEAN4CMT repository has completed a theorem chain proving:

text projective representation     ↓ global anomaly algebra     ↓ finite-size obstruction

This is a mathematically correct and nontrivial theorem.

However, after extensive discussion, it became clear that:

text global projective anomaly

and

text traditional translation-protected LSM anomaly

are different objects.

The current theorem detects:

[
\omega^L.
]

The traditional LSM theorem detects:

[
\omega_{\rm cell}.
]

The first vanishes when the total projective phase cancels.

The second survives because translation remembers the projective class carried by each unit cell.

Therefore the next major development should not extend the current anomaly chain.

Instead it should formalize the modern MPS/SPT/anomaly proof of the LSM theorem.

---

# Part I: Completed Theorem Chain

## Starting Assumptions

### A1. Projective Representation

Given

[
\rho(g)\rho(h)
=
\omega(g,h)\rho(gh).
]

Formalized as:

text ProjectiveRep

---

### A2. Commuting Symmetry Pair

Choose

[
g,h
]

with

[
gh=hg.
]

Formalized as:

text ProjectivePhaseWitness

---

### A3. Projective Commutator Phase

Define

[
\Omega
=
\frac{\omega(g,h)}
     {\omega(h,g)}.
]

Formalized as:

text CommutatorPhase

---

### A4. Hamiltonian Symmetry

Assume

[
[U_g,H]=0,
\qquad
[U_h,H]=0.
]

---

### A5. Unique Selected Eigenspace Ray

Assume:

text UniqueGroundStateLine

or equivalently a one-dimensional selected eigenspace.

---

# Lemma A1

Projective representation implies anomaly algebra:

[
U_g U_h
=
\Omega
U_h U_g.
]

Formalized:

text projective_rep_commutation

---

# Lemma A2

Tensor-power anomaly accumulation:

[
U_g^{(L)}
U_h^{(L)}
=
\Omega^L
U_h^{(L)}
U_g^{(L)}.
]

Formalized:

text tensorPowerOperator_commutation

---

# Lemma A3

If

[
\Omega^L \neq 1
]

then there is no common invariant ray.

Formalized:

text tensorPowerAnomaly_no_unique_invariant_line

---

# Lemma A4

If

[
[U,H]=0
]

then

[
U
]

preserves every eigenspace.

Formalized:

text invariant_eigenspace_of_commute

---

# Current Strongest Theorem

[
\Omega^L \neq 1
]

and

[
[U_g,H]=[U_h,H]=0
]

imply

[
\text{no unique invariant eigenspace ray}.
]

Formalized:

text finite_size_LSM_from_projective_rep_of_commuting_symmetries

---

# Interpretation

This theorem is about:

text global projective anomaly

rather than the traditional LSM anomaly.

For spin-1/2:

[
\Omega=-1.
]

Therefore:

[
(-1)^L\neq1.
]

This detects:

text odd L

but not the standard even-L LSM phenomenon.

---

# Part II: Why This Is Not Yet Traditional LSM

For a spin-1/2 chain:

[
XZ=-ZX.
]

On L sites:

[
X_{\rm tot}Z_{\rm tot}
=
(-1)^L
Z_{\rm tot}X_{\rm tot}.
]

For even L:

[
(-1)^L=1.
]

Thus:

[
X_{\rm tot}Z_{\rm tot}
=
Z_{\rm tot}X_{\rm tot}.
]

The global anomaly disappears.

Yet the standard LSM theorem still holds.

Therefore:

text global projective anomaly

and

text LSM anomaly

are not the same.

---

# Modern Understanding

The traditional LSM theorem measures:

text projective representation per unit cell

not

text projective representation of the entire chain.

Translation symmetry remembers the local projective class even when the global phase cancels.

---

# Part III: Oshikawa Interpretation

Oshikawa's flux insertion argument proves:

[
\Delta P
=
2\pi \nu.
]

For spin-1/2:

[
\nu=\frac12.
]

Therefore:

[
\Delta P=\pi.
]

The flux-inserted state is orthogonal to the original state.

Hence a unique gapped symmetric ground state is impossible.

---

# Important Conceptual Point

The flux operator is NOT itself a symmetry.

The anomaly relation is:

[
T F T^{-1}
=
e^{2\pi i \nu}
F.
]

where:

- (T) is translation,
- (F) is a symmetry defect.

Thus the traditional LSM anomaly is:

text translation + symmetry defect

rather than

text symmetry + symmetry.

---

# Part IV: MPS Interpretation

The modern proof uses injective MPS.

Assume:

text unique gapped translation symmetric

ground state exists.

Then:

[
|\Psi\rangle
]

can be represented by an injective MPS.

---

# Symmetry Covariance

The key equation is:

[
u_g A
=
V_L(g)
A
V_R(g)^{-1}.
]

where:

- (u_g) acts physically,
- (V_L,V_R) act on virtual bonds.

---

# Physical-Virtual Relation

The central theorem is:

[
[\omega_{\rm phys}]
=
[\omega_L]
-
[\omega_R].
]

This relation is now derived at a lightweight cocycle-class interface level:
nonzero coherent covariance identifies the physical cocycle with the combined
virtual cocycle, and the assumed cocycle-class rule sends
(\omega_L \omega_R^{-1}) to [\omega_L] - [\omega_R].

The Hom-space combined virtual action from explicit left/right virtual
projective representations is now formalized.  What is still not formalized here
is the full continuous-group cohomology quotient behind the traditional
`SO(3)` spin-half classification.

---

# Translation Invariance

Translation implies:

[
[\omega_L]
=
[\omega_R].
]

Therefore:

[
[\omega_{\rm phys}]
=
0.
]

---

# Spin-1/2 Contradiction

For spin-1/2:

[
[\omega_{\rm phys}]
=
1
\in
H^2(SO(3),U(1))
=
\mathbb Z_2.
]

Therefore:

[
[\omega_{\rm phys}]
\neq0.
]

Contradiction.

---

# MPS-LSM Theorem

The target theorem is:

text translation invariant injective symmetric MPS  cannot carry a nontrivial physical projective class.

This is the algebraic core of the even-L LSM theorem.

---

# Future Full LSM Theorem

Eventually one would combine:

text unique gapped symmetric GS

with the known theorem

text unique gapped symmetric GS ⇒ injective MPS

to obtain:

text spin-1/2 per unit cell + translation symmetry  ⇒  no unique gapped symmetric ground state.

This is the traditional LSM theorem.

---

# Recommended Immediate Goal

The next theorem layer to prove in LEAN4CMT is no longer the abstract
cocycle-class relation itself, the Hom-space combined virtual action, the
pointwise Hom-space tensor-equation bridge, or the final reduced contradiction.
Those relations are formalized by:

text physical_virtual_relation_of_covariant_intertwiner

text homVirtualProjectiveRep

text hom_physical_virtual_relation_of_covariant_intertwiner

text HomMPSTensorCovariance

text hom_mps_tensor_physical_virtual_relation

text TraditionalLSMReductionData

text traditional_lsm_contradiction_of_reduction

text CoordinateHomTensor.toLinearMap

text CoordinateHomTensor.toHomMPSTensorCovariance

text PhysicalIndexedCoordinateTensor.homMap

text PhysicalIndexedCoordinateTensor.toMPSTensor

text ProjectiveMultiplier

text ProjectiveRep.toMultiplier

text spinHalfKleinMultiplier

text spinHalfKleinProjectiveRep_toMultiplier_cocycle

text kleinFourMultiplierClassGroup

text kleinMultiplierClass_eq_of_cohomologous

text HomMPSTensorMultiplierCovariance

text hom_mps_tensor_multiplier_physical_virtual_relation

text HomMPSTensorRepCovariance

text hom_mps_tensor_rep_lsm_z2_spinHalf_of_pullback

text hom_mps_tensor_rep_lsm_of_klein_subgroup_physical_cocycle

text hom_mps_tensor_rep_lsm_of_ambient_virtual_class_and_klein_physical_cocycle

text hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_cocycle

text hom_mps_tensor_rep_lsm_of_pullback_compatible_ambient_virtual_class_and_klein_physical_commutator

text projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_pullback

text projectiveMultiplier_no_trivial_ambient_class_of_klein_pullback

text projectiveMultiplier_ambient_class_eq_spinHalf_of_klein_commutator

text projectiveMultiplier_no_trivial_ambient_class_of_klein_commutator

text projectiveRep_klein_pullback_class_eq_spinHalf_of_cocycle

text projectiveRep_ambient_class_eq_spinHalf_of_klein_cocycle

text projectiveRep_no_trivial_ambient_class_of_klein_cocycle

text projectiveRep_ambient_class_eq_spinHalf_of_klein_commutator

text projectiveRep_no_trivial_ambient_class_of_klein_commutator

text KleinProjectiveRepresentativesAnticommute

text projectiveRep_klein_commutator_eq_neg_one_of_anticommute

text projectiveRep_ambient_class_eq_spinHalf_of_klein_anticommute

text projectiveRep_no_trivial_ambient_class_of_klein_anticommute

text ProjectiveMultiplierClassPullbackCompatible

text hom_mps_tensor_multiplier_lsm_z2_spinHalf_of_pullback

text SpinHalfKleinMultiplierReductionData

text spinHalfKlein_multiplier_lsm_contradiction_of_reduction

text KleinSubgroupMultiplierReductionData

text klein_subgroup_multiplier_lsm_contradiction_of_reduction

text KleinSubgroupRepReductionData

text klein_subgroup_rep_lsm_contradiction_of_reduction

text KleinSubgroupPhysicalCocycleReductionData

text klein_subgroup_physical_cocycle_lsm_contradiction_of_reduction

text KleinDetectedAmbientPhysicalCocycleReductionData

text klein_detected_ambient_physical_cocycle_lsm_contradiction_of_reduction

text KleinDetectedCompatibleAmbientPhysicalCocycleReductionData

text klein_detected_compatible_ambient_physical_cocycle_lsm_contradiction_of_reduction

text KleinDetectedCompatibleAmbientPhysicalCommutatorReductionData

text klein_detected_compatible_ambient_physical_commutator_lsm_contradiction_of_reduction

text KleinDetectedCompatibleAmbientAnticommutingPhysicalReductionData

text klein_detected_compatible_ambient_anticommuting_physical_lsm_contradiction_of_reduction

text spinHalfKleinCocycleSqrt_not_multiplier

text SpinHalfKleinReductionData

text spinHalfKlein_lsm_contradiction_of_reduction

text SpinHalfKleinCocycleClassifier

text CalibratedSpinHalfKleinReductionData

text calibrated_spinHalfKlein_lsm_contradiction_of_reduction

text no_spinHalfKleinCocycleClassifier

The next missing layers are the external theorem bridges needed to construct
the reduced data from a physical spin chain: deriving the physical symmetry
equation on the physical-indexed Hom-map family, injective MPS canonical form,
translation equality of virtual classes, upgrading the concrete finite
Klein/Pauli spin-half cocycle witness to the desired physical
`SO(3)`/`SU(2)` cohomology classifier, and finally the
unique-gapped-ground-state-to-MPS/split-property step.  The current raw-cochain
classifier interface has also been shown too broad for a nontrivial
Klein/Pauli calibration, because the Pauli cocycle has a pointwise square root
as a raw cochain.  The restricted projective-multiplier interface is now
present, the raw square root is proved not to be a multiplier, and the concrete
finite Klein-four multiplier classifier now closes the finite Pauli/Klein MPS
calibration route.  It is invariant under multiplier coboundary equivalence,
and pullback along `KleinFour →* G` now makes this a subgroup-detection bridge
for larger symmetry groups.  Projective representations on nontrivial complex
modules now produce actual multipliers, so future physical representation data
can enter this route without a separate multiplier witness.  Hom-space MPS
covariance can also now be packaged directly at the projective-representation
level, and the physical spin-half input can be stated as equality of restricted
projective-representation cocycles.  The generic finite-subgroup detector also
states this classification independently of MPS data.  The ambient wrapper
transports virtual-class equality from the larger group to the Klein subgroup
when the class map is compatible with pullback; that compatibility is now a
named multiplier-class interface.  The ambient detector theorems then recover
the larger group's spin-half class from the finite Klein restriction, and the
class-level obstruction theorems rule out a trivial ambient physical class under
the same hypotheses.  The commutator-sign variant reduces the physical input to
the restricted Klein detector value `-1`, avoiding equality with the full
Pauli/Klein cocycle table.  The anticommutation variant reduces the physical
input further to the lift-level equation `U_z U_x = - U_x U_z` for the two
restricted projective representatives, matching the double-cover sign witness.
The generic linear-lift constructor now also formalizes how a linear
representation of a covering group, a section, and a scalar multiplication
defect induce a projective representation of the base group.  The linear-lift
Klein bridge now lets that cover-linear physical data feed directly into the
ambient finite-Klein MPS contradiction route, and its central-sign wrapper
derives restricted anticommutation from cover multiplication plus a sign element
acting by `-1`.  The central-extension wrapper now derives the section defect
from an abstract cover projection and section before feeding the same route.
The final non-excluded endpoint is now named
`CentralExtensionFullLSMReductionData`; it packages Hom-space MPS covariance,
ambient translation equality of virtual classes, and the central-extension
spin-half classifier, then reduces directly to the proved
`CentralExtensionClassifiedMPSReductionData` contradiction.  The remaining
classifier work is the larger `SO(3)`/`SU(2)` topology and cohomology upgrade.
The finite preimage of the detected Klein subgroup is now represented by
`QuaternionKleinCover = QuaternionGroup 2`; Lean has the quotient map to
`KleinFour`, the chosen section, the central sign, and the bridge from any
linear lift with sign acting by `-id` to the existing central-extension
spin-half classifier package.  `QuaternionKleinSubcoverData` upgrades this from
the identity finite cover to an arbitrary ambient central extension containing
the concrete `Q₈ -> V₄` subcover, deriving the central-sign witness and the full
reduced contradiction wrapper from that finite subcover data.  The
`QuaternionKleinFullLSMReductionData` specialization runs the same endpoint over
the detected `KleinFour` symmetry group itself, removing ambient pullback
compatibility from the input fields.  The still more concrete
`QuaternionKleinLiftFullLSMReductionData` endpoint starts from
`QuaternionKleinLiftData (VR →ₗ[ℂ] VL)` on the Hom space and packages the
standard identity quaternion/Klein subcover automatically.  The
`QuaternionPauliHomFullLSMReductionData` endpoint specializes this further by
transporting the explicit Pauli `Q₈` lift from `Qubit` to the Hom space through
a supplied linear equivalence `(VR →ₗ[ℂ] VL) ≃ₗ[ℂ] Qubit`.  The
`QuaternionPauliHomTranslatedFullLSMReductionData` endpoint replaces the raw
left/right virtual class equality with an explicit linear conjugacy of the two
virtual projective actions, using `ProjectiveRepLinearConjugacy.multiplierClass_eq`
to derive the class equality.  The base Hom-space and pointwise Hom tensor
routes now also have direct explicit-conjugacy wrappers, so this replacement is
available before entering the central-extension or no-ambient endpoints.  The
same virtual-translation replacement is now available at the central-extension
full endpoint and the ambient/finite quaternion-subcover endpoints, not only the
Pauli-Hom specialization.  There is
also a restricted detected route:
`QuaternionSubcoverDetectedTranslatedFullLSMReductionData` proves the
contradiction after restricting to the detected Klein subgroup, so it needs no
ambient pullback-compatibility theorem.  The continuous `SO(3)`/`SU(2)`
classifier remains future work for identifying the full ambient class, not for
this restricted contradiction.  The strongest unified version is now
`DetectedKleinFullNoAmbientLSMReductionData` in
`LSM.MPS.FullNoAmbientLSMInterface`: it keeps the ambient Hom tensor symmetry
as raw projective representations, takes explicit virtual translation, and
uses the projective class map only over the detected finite `KleinFour`.  It
therefore avoids any ambient `ProjectiveMultiplierClassGroup G
Z2ProjectiveClass` assumption.  The concrete
route also has direct no-ambient projective-representation detector wrappers:
a restricted Klein commutator sign, anticommutation of the restricted
projective representatives, equality with the concrete Pauli/Klein projective
cocycle table, or equality with the concrete Pauli/Klein multiplier cocycle
table already implies the contradiction under explicit virtual translation.
These are packaged by `KleinDetectedRepCommutatorRestrictedReductionData`,
`KleinDetectedRepAnticommutingRestrictedReductionData`,
`KleinDetectedRepCocycleRestrictedReductionData`, and
`KleinDetectedRepMultiplierCocycleRestrictedReductionData`, and all convert to
the unified full no-ambient endpoint before any central-extension or
quaternion-subcover presentation is introduced.  Classful representation-level
Hom tensor data, linear-lift data, and central-extension Hom tensor data can now
all be forgotten to their no-ambient forms.  Consequently, the compatible
ambient commutator/anticommuting detector endpoints, corrected multiplier-table
endpoints, projective-cocycle table endpoints, concrete raw-cocycle
Klein/Pauli endpoints, linear-lift sign endpoints, central-extension sign
endpoints, quaternion-subcover endpoints, finite quaternion endpoints, concrete
quaternion-lift endpoints, and transported Pauli-Hom endpoints also convert
into the same unified endpoint whenever explicit virtual linear conjugacy is
available.  The unified detector accepts
commutator, anticommutation, concrete projective-cocycle, or concrete
multiplier-cocycle evidence over the detected finite `KleinFour`.  Older full
endpoints that store only virtual class equality keep that conjugacy as an extra
argument.  The
concrete
`QuaternionPauliHomTranslatedFullLSMReductionData` endpoint now converts
directly into this restricted no-ambient endpoint through the transported Pauli
`Q₈` lift.  The finite translated quaternion-subcover and concrete
quaternion-lift endpoints now have the same direct no-ambient wrapper, avoiding
the older route through virtual multiplier-class equality when explicit virtual
translation is already available.
Separately, the finite-size branch
now has a concrete Pauli `X/Z` spin-half anomaly witness and an odd-chain
Hamiltonian/eigenspace corollary for tensor-power Pauli symmetries commuting
with the Hamiltonian.  The concrete Klein-four Pauli projective representation
now has the same odd-chain Hamiltonian/eigenspace wrapper for its two projective
witness elements; these do not by themselves supply the MPS physical-index
covariance or canonical-form bridges.

The coefficient-to-Hom packaging part is now formalized: finite coordinate Hom
tensors can be converted into `VR →ₗ[ℂ] VL`, physical-indexed coefficient data
can be restricted to a selected Hom map `homMap p`, nonzero Hom tensor
witnesses can be obtained from a single nonzero coefficient, and the coordinate
no-ambient bridge packages that map directly into the restricted
quaternion-subcover endpoint once covariance, explicit virtual translation, and
finite subcover sign data are supplied.  The same coordinate bridge now also
packages direct no-ambient restricted projective-representation detector data:
if the selected Hom tensor has restricted Klein commutator sign `-1`,
anticommuting restricted Klein representatives, the concrete projective cocycle
table, or the concrete multiplier cocycle table, the contradiction follows
without first constructing quaternion lift data.  It can also package the
coordinate or selected physical-index tensor directly into the unified
`DetectedKleinFullNoAmbientLSMReductionData` endpoint via
`KleinPhysicalSpinHalfDetector`.  The remaining physics-facing
bridge is to derive the physical symmetry equation on the full physical-index Hom-map
family:

[
u_g A
=
V_L(g)
A
V_R(g)^{-1}
]

including the concrete formula

[
\omega_{\rm combined}
=
\omega_L \omega_R^{-1}.
]

Everything else in the MPS branch can then reuse the existing no-ambient
restricted obstruction.  The later physics-heavy gap remains the injective MPS
canonical form, transfer-matrix, and unique-gapped-ground-state connection.

---

# References

## Original LSM

E. Lieb, T. Schultz, D. Mattis

"Two soluble models of an antiferromagnetic chain"

Annals of Physics 16, 407 (1961)

DOI:
https://doi.org/10.1016/0003-4916(61)90115-4

---

## Oshikawa Flux Insertion

Masaki Oshikawa

"Commensurability, Excitation Gap, and Topology in Quantum Many-Particle Systems on a Periodic Lattice"

Phys. Rev. Lett. 84, 1535 (2000)

arXiv:
https://arxiv.org/abs/cond-mat/9911137

DOI:
https://doi.org/10.1103/PhysRevLett.84.1535

---

## MPS / SPT Review

Frank Pollmann, Erez Berg, Ari Turner, Masaki Oshikawa

"Symmetry protection of topological phases in one-dimensional quantum spin systems"

Phys. Rev. B 85, 075125 (2012)

arXiv:
https://arxiv.org/abs/0909.4059

DOI:
https://doi.org/10.1103/PhysRevB.85.075125

---

## Entanglement Spectrum Paper

Frank Pollmann, Ari Turner, Erez Berg, Masaki Oshikawa

"Entanglement spectrum of a topological phase in one dimension"

Phys. Rev. B 81, 064439 (2010)

arXiv:
https://arxiv.org/abs/0910.1811

DOI:
https://doi.org/10.1103/PhysRevB.81.064439

---

## Mathematical Classification Review

Yoshiko Ogata

"Classification of symmetry protected topological phases in quantum spin chains"

arXiv:
https://arxiv.org/abs/2110.04671

---

## General Projective-Representation LSM Theorem

Yoshiko Ogata, Yuji Tachikawa, Hal Tasaki

"General Lieb-Schultz-Mattis type theorems for quantum spin chains"

arXiv:
https://arxiv.org/abs/2004.06458

---

## MPS Fundamental-Theorem Review

Ignacio Cirac, David Perez-Garcia, Norbert Schuch, Frank Verstraete

"Matrix Product States and Projected Entangled Pair States: Concepts,
Symmetries, and Theorems"

arXiv:
https://arxiv.org/abs/2011.12127

---

## 1D Gapped Phase Classification

Xie Chen, Zheng-Cheng Gu, Xiao-Gang Wen

"Complete classification of 1D gapped quantum phases in interacting spin systems"

arXiv:
https://arxiv.org/abs/1103.3323

---

## Rigorous Modern LSM

Hal Tasaki

"Lieb-Schultz-Mattis theorem with a local twist for general one-dimensional quantum systems"

arXiv:
https://arxiv.org/abs/1708.05186

---

# One-Sentence Summary

Current LEAN4CMT proves:

text global projective anomaly ⇒ obstruction.

The next phase should prove:

text projective representation per unit cell + translation ⇒ obstruction.

via the MPS symmetry-fractionalization framework.
