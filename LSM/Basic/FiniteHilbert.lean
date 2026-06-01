import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite Hilbert spaces

This file records the finite-dimensional Hilbert-space assumptions used by
the toy LSM formalization.  It deliberately reuses Mathlib's structures
instead of introducing a new concrete model of Hilbert spaces.
-/

namespace LSM

/-- A typeclass bundle for finite-dimensional complex inner-product spaces. -/
class FiniteHilbertSpace (H : Type*) extends
    NormedAddCommGroup H, InnerProductSpace ℂ H, FiniteDimensional ℂ H

end LSM
