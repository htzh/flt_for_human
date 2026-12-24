/-
  Compatibility module for the projective line and Borel subgroup.

  The definitions and structural bijections now live in the pure algebraic layer:

  * `FLTForHuman/Modular/Algebra/ProjectiveLine.lean` — `IsUnimodularRow`,
    `UnimodularRow`, `ProjectiveLine`, its functorial action, and the
    product/CRT splittings;
  * `FLTForHuman/Modular/Algebra/BorelQuotient.lean` — `borel`,
    `borelQuotientEquivProjectiveLine`, `gamma0QuotientEquivProjectiveLine`.

  This file re-exports their declarations under the historical `ModularCurve`
  names so that no downstream signature has to change.  The mathematics is the
  same as the port of `Definitions/Def_ModularCurve_ProjectiveLine.lean` (FLT
  pin `aa2d8b3`); see `topics/modular/TOPIC-modular-algebra.md` for the public
  API register and the split rationale.
-/
import FLTForHuman.Modular.Algebra.ProjectiveLine
import FLTForHuman.Modular.Algebra.BorelQuotient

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
  quotientComapEquiv Gamma0_eq_comap_borel gamma0QuotientEquivProjectiveLine
)

end ModularCurve
