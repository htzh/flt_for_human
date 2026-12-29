/-
  Pins of the retired `ModularForms/EichlerShimura/Petersson.lean`.

  That live module defined `CuspForm.peterssonIntegrand`, `CuspForm.petersson`,
  `CuspForm.peterssonIntegrandOf` and `CuspForm.peterssonOf` by integrating mathlib's
  pointwise Petersson density over the standard fundamental domain. The definitions are
  vacuous for the rebuilt weight-two theory: nothing in `FLTForHuman` imported the
  module, its only consumer was the manager-written `spec/ModularCurveLeavesDefConsumer`
  (deleted together with it), and the live weight-two stack uses the intrinsic
  `cellPair` on modular curves instead.

  The file declares nothing and imports nothing. It carries the deleted module's
  `spec-pin:` lines so `frontier.py` keeps counting those pin sources as ported and does
  not propose them for a second port. `Definitions/Def_ModularCurve_PeriodOf.lean` is
  also wired live by `FLTForHuman/ModularForms/EichlerShimura/PeriodOf.lean`; the line is
  repeated here only because it travelled in the retired module's header.

    spec-pin: Definitions/Def_CuspForm_Petersson.lean
    spec-pin: Definitions/Def_ModularCurve_PeriodOf.lean
-/
module

