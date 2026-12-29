/-
# The residue sum of `ω / (x − t)` over the places of a function field

For a one-variable function field `F` over `ℂ`, a nonzero differential `ω`, a function `x` and a
value `t : ℂ`, the sum of the residues of `ω / (x − t)` over the places of `F` vanishes, and the
sum is carried by the fibre of `x` over `t` — the places where `x − t` has nonzero order.  Off that
fibre, `x − t` is a unit, and for a regular `ω` the coefficient of `ω` at the place is integral, so
`(x − t)⁻¹` times that coefficient is integral and its residue is zero.  The fibre enters no
finiteness hypothesis: it is the finite set of
`Place.ConnectedOfCharted.finite_setOf_ord_ne_zero`.

The rows are, in order: the unfiltered residue sum, the vanishing of the summand off the fibre, the
sum confined to the fibre, and the same statement at the functional `weilOfKaehler` itself.

The analytic input is the residue theorem at a function field over `ℂ`,
`weilOfKaehler_diagonal_eq_zero_of_isFunctionField`, applied to the function `(x − t)⁻¹`; all four
rows are that theorem plus the integrality of the coefficient of a regular differential.  Nothing
here mentions `ℍ`, a chart or a place dictionary.
-/
module

public import FLTForHuman.AlgebraicCurve.ResidueTheorem.FromFunctionField
public import FLTForHuman.AlgebraicCurve.Place.ComplexDictionary
public import FLTForHuman.AlgebraicCurve.Defs.PushPull
public import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AlgebraicCurve

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- The sum of the residues of `ω / (x − t)` over *all* places of `F` is zero, for `ω ≠ 0`: the
residue theorem at the function `(x − t)⁻¹`. -/
theorem finsum_residue_div_sub_eq_zero [IsFunctionField ℂ F]
    (ω : Ω[F⁄ℂ]) (hω : ω ≠ 0) (x : F) (t : ℂ) :
    ∑ᶠ v : Place ℂ F, Algebra.trace ℂ v.ResidueField
        (v.localResidue ((x - algebraMap ℂ F t)⁻¹ * v.differentialCoeff ω)) = 0 :=
  weilOfKaehler_diagonal_eq_zero_of_isFunctionField ω hω _

/-- Off the fibre of `x` over `t` the summand vanishes, for a regular `ω`: at a place where
`x − t` has order zero it is a unit, the coefficient of `ω` is integral there, and the residue of
an integral coefficient is zero. -/
theorem residue_div_sub_eq_zero_of_ord_eq_zero [IsFunctionField ℂ F]
    {ω : Ω[F⁄ℂ]} (hω : ω ≠ 0) (hωreg : ω ∈ regularDifferentials ℂ F)
    {x : F} {t : ℂ} (hxt : x - algebraMap ℂ F t ≠ 0)
    {v : Place ℂ F} (hv : v.ord (x - algebraMap ℂ F t) = 0) :
    Algebra.trace ℂ v.ResidueField
        (v.localResidue ((x - algebraMap ℂ F t)⁻¹ * v.differentialCoeff ω)) = 0 := by
  obtain ⟨f, hf, hfeq⟩ := mem_regularDifferentials_iff.1 hωreg v
  have hcoeff : v.differentialCoeff ω = f := v.differentialCoeff_unique hfeq
  have hf0 : f ≠ 0 := fun h => hω (by rw [hfeq, h, zero_smul])
  have hcoeff0 : v.differentialCoeff ω ≠ 0 := hcoeff ▸ hf0
  have hprod : v.ord ((x - algebraMap ℂ F t)⁻¹ * v.differentialCoeff ω)
      = v.ord ((x - algebraMap ℂ F t)⁻¹) + v.ord (v.differentialCoeff ω) :=
    v.ord_mul (inv_ne_zero hxt) hcoeff0
  have hmem : (x - algebraMap ℂ F t)⁻¹ * v.differentialCoeff ω ∈ v.toValuationSubring := by
    refine v.mem_of_ord_nonneg (mul_ne_zero (inv_ne_zero hxt) hcoeff0) ?_
    rw [hprod, v.ord_inv, hv, neg_zero, zero_add, hcoeff]
    exact v.ord_nonneg_of_mem hf
  rw [v.localResidue_of_mem hmem, map_zero]

/-- The residue sum of `ω / (x − t)` confined to the places where `x − t` vanishes is zero,
`Σ_{v : x(v) = t} Res_v(ω / (x − t)) = 0`: the unfiltered sum has its support in that finite
set. -/
theorem sum_residue_div_sub_eq_zero [IsFunctionField ℂ F]
    (ω : Ω[F⁄ℂ]) (hω : ω ≠ 0) (hωreg : ω ∈ regularDifferentials ℂ F)
    (x : F) (t : ℂ) (hxt : x - algebraMap ℂ F t ≠ 0) :
    ∑ v ∈ (Place.ConnectedOfCharted.finite_setOf_ord_ne_zero (K := ℂ) hxt).toFinset,
        Algebra.trace ℂ v.ResidueField
          (v.localResidue ((x - algebraMap ℂ F t)⁻¹ * v.differentialCoeff ω)) = 0 := by
  have h0 := finsum_residue_div_sub_eq_zero (F := F) ω hω x t
  have hsub : Function.support (fun v : Place ℂ F => Algebra.trace ℂ v.ResidueField
        (v.localResidue ((x - algebraMap ℂ F t)⁻¹ * v.differentialCoeff ω)))
      ⊆ ↑((Place.ConnectedOfCharted.finite_setOf_ord_ne_zero (K := ℂ) hxt).toFinset) := by
    intro v hv
    by_contra hvs
    refine hv (residue_div_sub_eq_zero_of_ord_eq_zero hω hωreg hxt ?_)
    by_contra hne
    exact hvs (by rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hne)
  rw [finsum_eq_sum_of_support_subset _ hsub] at h0
  exact h0

/-- The same vanishing at the functional itself: the adele `(x − t)⁻¹` paired against `ω` by
`weilOfKaehler` gives zero. -/
theorem weilOfKaehler_inv_sub_eq_zero [IsFunctionField ℂ F]
    (ω : Ω[F⁄ℂ]) (hω : ω ≠ 0) (x : F) (t : ℂ) :
    weilOfKaehler ℂ F hω
      ⟨diagonalHom ℂ F (x - algebraMap ℂ F t)⁻¹,
        diagonal_mem_adeleSpace _⟩ = 0 :=
  weilOfKaehler_diagonal_eq_zero_of_isFunctionField ω hω _

end AlgebraicCurve
