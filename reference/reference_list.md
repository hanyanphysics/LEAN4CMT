# Recommended Reading List for LSM, Oshikawa, MPS, and Anomaly

## 1. Original Oshikawa Flux-Insertion Paper

### Commensurability, Excitation Gap, and Topology in Quantum Many-Particle Systems on a Periodic Lattice

Masaki Oshikawa (2000)

APS:
https://link.aps.org/doi/10.1103/PhysRevLett.84.1535

arXiv:
https://arxiv.org/abs/cond-mat/9911137

PDF:
https://arxiv.org/pdf/cond-mat/9911137

Why read:

- Original flux insertion argument
- Momentum shift ΔP = 2πν
- Foundation of modern LSM proofs

Reference verified. (Physical Review Journals)


---

## 2. Pollmann–Berg–Turner–Oshikawa MPS/SPT Review

### Symmetry Protection of Topological Phases in One-Dimensional Quantum Spin Systems

Frank Pollmann, Erez Berg, Ari Turner, Masaki Oshikawa

PRB 85, 075125 (2012)

APS:
https://link.aps.org/doi/10.1103/PhysRevB.85.075125

arXiv:
https://arxiv.org/abs/0909.4059

PDF:
https://arxiv.org/pdf/0909.4059

Why read:

- MPS proof of LSM-type constraints
- Projective representations on virtual bonds
- Most useful paper for a Lean formalization

Reference verified. (Physical Review Journals)


---

## 3. Entanglement Spectrum of a Topological Phase in One Dimension

Frank Pollmann, Erez Berg, Ari Turner, Masaki Oshikawa

arXiv:
https://arxiv.org/abs/0910.1811

PDF:
https://arxiv.org/pdf/0910.1811

Why read:

- Symmetry fractionalization
- Virtual edge modes
- Useful intuition for MPS anomaly arguments

Reference verified. (arXiv)


---

## 4. Oshikawa Review Article

### Commensurability, Topology and Luttinger's Theorem in Fermi Liquids

Masaki Oshikawa

Springer chapter

https://link.springer.com/chapter/10.1007/978-94-010-0838-9_5

Why read:

- Broader explanation of flux insertion
- Topological viewpoint
- Easier to digest than the original PRL

Reference verified. (Springer Link)


---

## 5. Yoshiko Ogata Review

### Classification of Symmetry Protected Topological Phases in Quantum Spin Chains

Yoshiko Ogata

arXiv:
https://arxiv.org/abs/2110.04671

PDF:
https://arxiv.org/pdf/2110.04671

Why read:

- Modern mathematical treatment
- H²(G,U(1)) viewpoint
- Very close to Lean-compatible mathematics

Reference verified. (arXiv)


---

## 6. Verresen–Moessner–Pollmann

### One-Dimensional Symmetry Protected Topological Phases and Their Transitions

arXiv:
https://arxiv.org/abs/1707.05787

PDF:
https://arxiv.org/pdf/1707.05787

Why read:

- Modern MPS/SPT language
- Excellent pedagogical discussion of projective representations

Reference verified. (arXiv)


---

## 7. Tasaki's Modern LSM Notes

### Lieb-Schultz-Mattis Theorem with a Local Twist for General One-Dimensional Quantum Systems

Hal Tasaki

arXiv:
https://arxiv.org/abs/1708.05186

PDF:
https://arxiv.org/pdf/1708.05186

Why read:

- Modern rigorous version of LSM
- Closest to mathematical proof style

Reference verified. (arXiv)


---

## 8. General Projective-Representation LSM Theorem

### General Lieb-Schultz-Mattis Type Theorems for Quantum Spin Chains

Yoshiko Ogata, Yuji Tachikawa, Hal Tasaki (2020)

arXiv:
https://arxiv.org/abs/2004.06458

PDF:
https://arxiv.org/pdf/2004.06458

Why read:

- Directly targets LSM no-go theorems from projective on-site symmetry
- Treats unique gapped ground states and pure split states
- Best reference for the full operator-algebraic bridge beyond the current
  Lean MPS interface

Reference verified. (arXiv)


---

## 9. MPS Fundamental-Theorem Review

### Matrix Product States and Projected Entangled Pair States: Concepts, Symmetries, and Theorems

Ignacio Cirac, David Perez-Garcia, Norbert Schuch, Frank Verstraete (2020)

arXiv:
https://arxiv.org/abs/2011.12127

PDF:
https://arxiv.org/pdf/2011.12127

Why read:

- Reviews the fundamental theorem of matrix product states
- Explains how tensor symmetries become virtual symmetries
- Closest reference for formalizing the coefficient-level tensor-to-Hom-space
  bridge

Reference verified. (arXiv)


---

## 10. 1D Gapped Phase Classification

### Complete Classification of 1D Gapped Quantum Phases in Interacting Spin Systems

Xie Chen, Zheng-Cheng Gu, Xiao-Gang Wen (2011)

arXiv:
https://arxiv.org/abs/1103.3323

PDF:
https://arxiv.org/pdf/1103.3323

Why read:

- Connects 1D gapped phases to projective representations
- Gives the SPT-classification viewpoint behind the MPS obstruction
- Useful for understanding why spin-half projective class obstructs a unique
  symmetric gapped phase

Reference verified. (arXiv)


---

# Reading Order for LEAN4CMT

If your goal is understanding how to extend LEAN4CMT from

    anomaly → obstruction

to

    translation + projective rep → anomaly → obstruction

then read in this order:

1. Pollmann PRB 2012
2. Oshikawa PRL 2000
3. Ogata-Tachikawa-Tasaki 2020
4. Cirac-Perez-Garcia-Schuch-Verstraete 2020
5. Ogata 2021
6. Tasaki 2017

This sequence goes:

    MPS
        ↓
    flux insertion
        ↓
    mathematical classification
        ↓
    rigorous LSM

which is probably the shortest route from your current Lean theorem to a genuine even-L LSM theorem.
