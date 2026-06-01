# Design Correction: Do Not Prove Local Invariance from Global Tensor Invariance

## Summary

The current development has reached an important point where the mathematics and the physics diverge from the original implementation plan.

The present repository already contains a complete theorem:

lean theorem toy_lsm     (rho : ProjectiveRep G H)     (homega : not rho.TrivialCocycle) :     not exists psi : ProductState L H,       psi.Nonzero and       TranslationInvariant psi and       Symmetric rho psi 

where

lean Symmetric rho psi 

means every local factor is fixed pointwise:

lean forall g i,   rho.rho g (psi.factor i) = psi.factor i 

This theorem is complete and mathematically correct.

However, this is stronger than the physical notion of symmetry used in LSM theory.

---

# The Current Stuck Point

The attempted next step was:

lean TensorSymmetric rho psi.tensor   -> local symmetry of each factor 

where

lean TensorSymmetric rho psi.tensor 

means

lean globalSymmetry rho g psi.tensor = psi.tensor 

for all symmetry elements.

This implication is false.

---

# Why It Is False

Pure tensor equality only determines factors up to nonzero scalars.

For example:

text (a * v₁) ⊗ (a⁻¹ * v₂) = v₁ ⊗ v₂ 

Therefore from

text U_global(g) Ψ = Ψ 

one cannot conclude

text U(g) v_i = v_i 

for each tensor factor individually.

The best possible conclusion is

text U(g) v_i = χ_i(g) v_i 

for some scalar character χ_i(g).

Translation invariance then forces all sites to share the same character.

Thus the correct local conclusion is:

text U(g) φ = χ(g) φ 

not

text U(g) φ = φ. 

---

# Correct Mathematical Strategy

For a translation-invariant product state

text Ψ = φ ⊗ φ ⊗ ... ⊗ φ 

global symmetry implies

text U(g) φ = χ(g) φ 

for some scalar-valued function χ.

The next goal should therefore be:

lean TensorSymmetric rho psi.tensor  -> exists χ,   forall g,     rho.rho g φ = χ g • φ 

for the common local factor φ.

This is the physically correct statement.

---

# The Key Observation

Suppose

text rho(g) phi = χ(g) phi 

for all g.

Since rho is projective,

text rho(g) rho(h) = ω(g,h) rho(gh) 

Applying both sides to phi gives

text χ(g) χ(h) = ω(g,h) χ(gh) 

for every g,h.

Equivalently,

text ω(g,h) = χ(g) χ(h) / χ(gh) 

which means

text ω = δχ. 

The cocycle is a coboundary.

Therefore:

text [ω] = 0. 

The projective class is trivial.

---

# This Is The Actual Contradiction

The contradiction should come from:

text existence of common eigenvector ⇒ cocycle trivial 

combined with

text LSM anomaly ⇒ cocycle nontrivial. 

No finite-size phase accumulation is required.

No ω^L argument is required.

No commensurability condition is required.

---

# New Theorem Roadmap

## Step 1

Introduce a notion:

lean def CommonEigenvector     (rho : ProjectiveRep G H)     (phi : H)     : Prop 

which means

lean exists χ,   forall g,     rho.rho g phi = χ g • phi 

with

lean phi ≠ 0. 

---

## Step 2

Prove:

lean theorem tensor_symmetric_product_state_gives_common_eigenvector 

For a translation-invariant product state,

lean TensorSymmetric rho psi.tensor 

implies

lean CommonEigenvector rho phi. 

This is the main tensor-algebra lemma.

This is where effort should now be concentrated.

---

## Step 3

Prove:

lean theorem common_eigenvector_implies_trivial_cocycle 

Assuming

lean CommonEigenvector rho phi 

derive

lean rho.TrivialCocycle 

by constructing the explicit coboundary χ.

The proof is essentially:

text ρ(g)ρ(h)φ = χ(g)χ(h)φ 

and

text ρ(g)ρ(h)φ = ω(g,h)χ(gh)φ. 

Since φ ≠ 0,

text χ(g)χ(h) = ω(g,h)χ(gh). 

Hence ω is a coboundary.

---

## Step 4

Combine with existing theorem.

Derive:

lean theorem toy_lsm_global 

of the form

lean not exists psi,   psi.Nonzero   and TranslationInvariant psi   and TensorSymmetric rho psi.tensor 

under

lean not rho.TrivialCocycle. 

---

# What Not To Do

Do not attempt to prove:

lean TensorSymmetric  -> local invariance 

because the statement is mathematically false.

Do not introduce:

lean ω^L ≠ 1 

or finite-size commensurability conditions yet.

Those belong to a different finite-size LSM proof based on anomaly accumulation.

They are unnecessary for the cleaner cohomological obstruction.

---

# Recommended Immediate Task

The next development target should be:

lean tensor_symmetric_product_state_gives_common_eigenvector 

because once this theorem exists, the remainder of the modern anomaly-based LSM obstruction becomes straightforward.

The key idea is:

text global symmetry → local common eigenvector → cocycle is a coboundary → contradiction with nontrivial LSM class. 

This is the mathematically correct analogue of the modern 1D LSM theorem and is closer to the anomaly interpretation than the original flux-insertion argument.