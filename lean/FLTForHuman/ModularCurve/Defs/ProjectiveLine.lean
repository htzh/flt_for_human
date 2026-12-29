/-
  Compatibility module for the projective line and Borel subgroup.

  The definitions and structural bijections now live in the pure algebraic layer:

  * `FLTForHuman/Modular/Algebra/ProjectiveLine.lean` — `IsUnimodularRow`,
    `UnimodularRow`, `ProjectiveLine`, its functorial action, and the
    product/CRT splittings;
  * `FLTForHuman/Modular/Algebra/BorelQuotient.lean` — `borel`,
    `borelQuotientEquivProjectiveLine`, `gamma0QuotientEquivProjectiveLine`, and
    the `SL₂(R)` / `SL₂(ℤ)` action, equivariance, transitivity, and stabilizer
    lemmas.

  This file re-exports their declarations under the historical `ModularCurve`
  names so that no downstream signature has to change.  The mathematics is the
  same as the port of `Definitions/Def_ModularCurve_ProjectiveLine.lean` (FLT
  pin `aa2d8b3`); see `topics/modular/TOPIC-modular-algebra.md` for the public
  API register and the split rationale.
-/
module

public import FLTForHuman.Modular.Algebra.ProjectiveLine -- shake: keep
public import FLTForHuman.Modular.Algebra.BorelQuotient -- shake: keep

@[expose] public section

set_option autoImplicit false

namespace ModularCurve

export Modular.Algebra (
  IsUnimodularRow isUnimodularRow_one_left isUnimodularRow_one_right IsUnimodularRow.map
  UnimodularRow unimodularRowSetoid ProjectiveLine instFiniteProjectiveLine
  ProjectiveLine.map ProjectiveLine.map_mk ProjectiveLine.map_id ProjectiveLine.map_comp
  ProjectiveLine.congr projectiveLineProdEquiv projectiveLineZModMulEquiv
  borel mem_borel_iff
  isUnimodularRow_firstCol firstColumnClass firstColumnClass_eq_iff
  borelQuotientEquivProjectiveLine borelQuotientEquivProjectiveLine_mk
  isUnimodularRow_mulVec UnimodularRow.smul instMulActionProjectiveLine
  ProjectiveLine.smul_mk ProjectiveLine.map_smul
  quotientComapEquiv Gamma0_eq_comap_borel gamma0QuotientEquivProjectiveLine
  borelQuotientEquivProjectiveLine_smul instIsPretransitiveProjectiveLine
  stabilizer_pointInf instMulActionSL2IntProjectiveLine quotientEquivOfEq_smul
  quotientComapEquiv_smul gamma0QuotientEquivProjectiveLine_smul
  instIsPretransitiveSL2IntProjectiveLine stabilizer_pointInf_int
)

end ModularCurve
