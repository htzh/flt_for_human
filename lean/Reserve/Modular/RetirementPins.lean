/-
  Pin sources retired by the modular refactor.

  This file declares nothing and imports nothing.  It is the aggregator for the
  `spec-pin:` wires of modules the modular refactor deleted or absorbed into the
  pure algebraic layer; `frontier.py` reads the wires here so the retired pins
  stay counted as ported and are not proposed for a second port from FLT.

  `ModularCurve/Gamma0DedekindPsi.lean` (deleted) — the `Γ₀`-index bound
  `card_quotient_gamma0_le_dedekindPsi` is now
  `Modular.Algebra.card_quotient_gamma0_le_dedekindPsi` in
  `FLTForHuman/Modular/Algebra/Gamma0Index.lean`, stated with the root
  `dedekindPsi` spelling rather than the historical `ModularCurve.dedekindPsi`
  shim.  Its only live importer (`ModularCurve/FullLevelFunctionField.lean`) was
  updated and `spec/SetAF106Consumer.lean` was deleted.

    spec-pin: Theorems/Thm_ModularCurve_card_quotient_gamma0_le_dedekindPsi.lean
    spec-pin: P2M/Sol/S_ModularCurve_card_quotient_gamma0_le_dedekindPsi.lean

  `WeierstrassCurve/Velu/CyclicSubgroupCount.lean` — its count now uses the root
  `dedekindPsi` spelling rather than the historical `ModularCurve.dedekindPsi`
  shim, so `WeierstrassCurve/Velu/` no longer imports `ModularCurve/`.  The
  retired pin wire:

    spec-pin: Theorems/Thm_WeierstrassCurve_natCard_addSubgroup_isAddCyclic_card_eq_dedekindPsi_of_isAlgClosed.lean
-/
module

