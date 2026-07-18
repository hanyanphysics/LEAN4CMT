import LSM.MPS.CoordinateNoAmbientBridge
import LSM.MPS.QuaternionPauliHomTranslationBridge

/-!
# Public MPS result surface

This module is the stable entry point for the MPS part of the project.  Its two
leaf imports cover every MPS module while presenting one canonical proof route:

1. Hom-space tensor covariance determines the physical cocycle from the left
   and right virtual cocycles.
2. Explicit virtual linear conjugacy makes the restricted physical class
   trivial.
3. A finite `KleinFour` detector identifies the same restricted class with the
   nontrivial spin-half class.
4. `DetectedKleinFullNoAmbientLSMReductionData` packages the contradiction.

`CoordinateNoAmbientBridge` contains the canonical no-ambient endpoint and its
coordinate/physical-indexed input wrappers.  The second import preserves the
concrete quaternion/Pauli derivation and all ambient or cover-based adapters as
alternative routes; those routes are not prerequisites in the statement of the
canonical endpoint.

For a theorem-level inventory and an explicit account of assumptions that
remain external, see `docs/RESULTS.md`.
-/
