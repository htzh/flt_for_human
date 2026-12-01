/-
  The θ-kernel of a narrow ray class character, and its dual.

  For a modulus `𝔣`, a character `χ` of the narrow ray class group with parity set `S`, and a fractional
  ideal `𝔞`, the weighted θ-series of the lattice `𝔞` is

    `Θ(t,u) = ∑_{x ∈ 𝔞} χ_𝔞(x) · signAt S x · ∏_{v∈S} x_v · exp (-π c ∑_w placeParam (t,u) w · (w x)²)`

  with `c = rayScale` the covolume normalisation of the lattice; `rayKernel` is its average over the
  fundamental box of the unit lattice, weighted by `∏_{v∈S} √(placeParam)`. The dual objects are built
  on the trace dual `rayDualIdeal` of `𝔣𝔞`, with the Gauss layer `gaussSummand` and the reciprocal
  scale. Only the definitions live here: their decay is `RayKernel`, their shape-coordinate geometry is
  `RayFold`, and the archimedean Mellin transform that consumes them is `RayAtom`.

-/
import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.CompletedZeta
import FLTForHuman.NumberTheory.NumberField.CompletedRayL.Defs
import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayTheta

set_option autoImplicit false
set_option linter.unusedSectionVars false

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.Units
  NumberField.Units.dirichletUnitTheorem NumberField.CompletedDedekindZeta
open NumberField.RayClass NumberField.RayClassCharacter NumberField.RayClassLSeries
open IsDedekindDomain
open Real MeasureTheory Set Filter Topology
open _root_.Complex hiding exp
open scoped Classical nonZeroDivisors

noncomputable section

namespace NumberField.RayClassLSeries

variable (K : Type) [Field K] [NumberField K]
variable (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
variable (S : Finset {w : InfinitePlace K // w.IsReal})
variable (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)


/-- The dual lattice of `𝔣𝔞`, where the θ-kernel's inversion lands. -/
noncomputable def rayDualIdeal (h𝔣 : 𝔣 ≠ ⊥) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  traceDualIdeal K (Units.mk0 ((𝔣 : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔣) * 𝔞)

/-- The parity factor of the Mellin kernel: `∏_{v∈S} √(placeParam)`. -/
noncomputable def rayParityWeight (p : ℝ × logSpace K) : ℂ :=
  ∏ v ∈ S, ((Real.sqrt (placeParam K p v.1) : ℝ) : ℂ)

/-- The weighted θ-series of the lattice `𝔞` at the archimedean point `(t, u)`. The `x = 0` term
vanishes because `uWeight` is read through `chiIdeal`, which is `0` at the zero ideal, so this kernel has
no constant term either. -/
noncomputable def rayTheta (t : ℝ) (u : logSpace K) : ℂ :=
  ∑' x : (𝔞 : FractionalIdeal (𝓞 K)⁰ K),
    uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
      * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
          placeParam K (t, u) w * (w (x : K)) ^ 2) : ℝ) : ℂ)

/-- The Mellin kernel of the ray-class L-series: the parity-weighted average of `rayTheta` over the
fundamental box of the unit lattice. -/
noncomputable def rayKernel (t : ℝ) : ℂ :=
  ∫ u in unitBox K, rayParityWeight K S (t, u) * rayTheta K 𝔣 χ S 𝔞 t u

/-- The θ-series of the dual lattice with the Gauss layer's weight, summed over its **nonzero**
elements: that is what makes the dual kernel's constant term vanish, and it is why a nontrivial `χ` has
one pair slot less to prove than the wide case (where `f₀ = g₀ = 1`). The Gaussian carries the
`(mult w)²` factor because `addChar x = exp (2πi Tr x)` makes the Poisson law run with the trace form:
its matrix in the orthonormal place coordinates is `1` at a real and `2` at a complex place, so the
transform of `exp (-π xᵀΛx)` gets `MΛ⁻¹M = diag (λ_v⁻¹, 4 λ_w⁻¹)`, i.e. `(mult w)² λ_w⁻¹`, while the
covolume, the trace dual `rayDualIdeal` and the prefactor are those of the unweighted exponent. -/
noncomputable def rayDualTheta (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) (t : ℝ) (u : logSpace K) : ℂ :=
  ∑' z : {z : (rayDualIdeal K 𝔣 𝔞 h𝔣 : FractionalIdeal (𝓞 K)⁰ K) // (z : K) ≠ 0},
    gaussSummand K 𝔣 χ S h𝔣 (x₀ * (z.1 : K)) * rayPolyWeight K S (z.1 : K)
      * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K,
          (mult w : ℝ) ^ 2 * placeParam K (t, u) w * (w (z.1 : K)) ^ 2) : ℝ) : ℂ)

/-- The Mellin kernel dual to `rayKernel`. -/
noncomputable def rayDualKernel (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) (t : ℝ) : ℂ :=
  ∫ u in unitBox K, rayParityWeight K S (t, u) * rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u

/-- The class-independent normalisation of `completedRayL_eq_sum_mellin`: the reciprocal of the
measure of the fundamental box, times the parity factor `(√rayScale)^{|S|}` the atom's scale exponent
leaves over. It carries **no** discriminant power — that factor `(|disc K| · N𝔣)^{s/2}` is the
archimedean half of `completedRayL` itself (`rayGammaFactor`), and the Mellin transform of the kernel
already produces it through `rayScale`. -/
noncomputable def rayGammaConst (h𝔣 : 𝔣 ≠ ⊥) : ℂ :=
  have _ := h𝔣
  ((2:ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ))
    * (((Real.sqrt (rayScale K 𝔣 𝔞) : ℝ) : ℂ)) ^ S.card
    * (((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ) : ℂ)

end NumberField.RayClassLSeries
