import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Translation on a finite periodic chain

For the first milestone we isolate the finite cyclic translation on site
labels.  A later file can lift this permutation to tensor products.
-/

namespace LSM

open scoped Fin.NatCast

/-- Cyclic translation of sites in a periodic chain. -/
def translateSite (L : ℕ) [NeZero L] : Equiv.Perm (Fin L) :=
  finRotate L

/-- Translating a site `L` times is the identity permutation. -/
theorem translateSite_pow_card (L : ℕ) [NeZero L] :
    (translateSite L) ^ L = 1 := by
  ext i
  have hiter : ∀ n : ℕ, (finRotate L)^[n] i = i + (n : Fin L) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        rw [ih]
        simp [add_assoc]
  have h : (finRotate L)^[L] i = i := by
    simpa using hiter L
  simpa [translateSite, Equiv.Perm.coe_pow] using congrArg Fin.val h

@[simp]
theorem translateSite_apply (L : ℕ) [NeZero L] (i : Fin L) :
    translateSite L i = i + 1 := by
  simp [translateSite]

end LSM
