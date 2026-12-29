/-
# The residue theorem at a function field over `ℂ`

The general residue theorem of the port, `AlgebraicCurve.ResidueTheorem`, is produced over an
algebraically closed base by `residueTheorem_of_curve`; its hypotheses are the instance stack of a
curve over that base.  For `K = ℂ` all of them are consequences of the single class
`IsFunctionField ℂ F` (`AbelJacobi/Surface.lean`), with one exception: `DCoordGenerates` is stated
there as a theorem rather than registered as an instance.  This module supplies that instance and
hence the theorem in the shape a consumer wants,

`residueTheorem_of_isFunctionField : [IsFunctionField ℂ F] → ResidueTheorem ℂ F`,

together with its evaluated form: for a nonzero differential `ω` and a function `f` of the field,
the sum of the local residues of `ω · f` over the places vanishes,
`weilOfKaehler ℂ F hω ⟨diagonalHom f, ·⟩ = 0`.

Note that `ResidueTheorem` is not a closed `Prop` of the field: it carries the instance arguments of
its value, so a statement mentioning it must have them in scope, which the instance below arranges.
-/
module

public import FLTForHuman.AlgebraicCurve.ResidueTheorem.TraceSum
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- `DCoordGenerates` at every place, from the function-field class.  Registered as an instance so
that `ResidueTheorem ℂ F` is synthesizable from `IsFunctionField ℂ F`. -/
instance instDCoordGenerates_of_isFunctionField [IsFunctionField ℂ F] :
    ∀ v : Place ℂ F, v.DCoordGenerates :=
  fun v => dCoordGenerates_of_isCurveOver (K := ℂ) (F := F) v

/-- **The residue theorem at a function field over `ℂ`.**  All of the instance stack asked for by
`residueTheorem_of_curve` is a consequence of `IsFunctionField ℂ F`; the separability datum it takes
is the transcendence basis of `IsFunctionField.exists_transcendental`. -/
theorem residueTheorem_of_isFunctionField [IsFunctionField ℂ F] : ResidueTheorem ℂ F :=
  residueTheorem_of_curve (E := ℂ) (FE := F)
    (IsFunctionField.exists_transcendental (K := ℂ) (F := F))

/-- **The residue theorem, evaluated.**  For a nonzero differential `ω` and a function `f` of the
field, the sum of the local residues of `ω · f` over the places of the curve is zero. -/
theorem weilOfKaehler_diagonal_eq_zero_of_isFunctionField [IsFunctionField ℂ F]
    (ω : Ω[F⁄ℂ]) (hω : ω ≠ 0) (f : F) :
    weilOfKaehler ℂ F hω ⟨diagonalHom ℂ F f, diagonal_mem_adeleSpace f⟩ = 0 :=
  residueTheorem_of_isFunctionField hω f

end AlgebraicCurve
