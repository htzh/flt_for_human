/-
  The shape-coordinate geometry of the ray kernel.

  The kernel `rayKernel` is an average over the fundamental box of the unit lattice in the shape
  coordinate `u`, at the norm parameter `t`. Two facts make that average a Mellin transform:

  * the parameter at the reflected point is the reciprocal, `placeParam (1/t, -u) = placeParam (t,u)⁻¹`,
    and the parity weight reciprocates accordingly (`rayParityWeight_one_div_neg_mul`);
  * the integrand `rayParityWeight · rayTheta` is invariant under the unit lattice
    (`rayFoldIntegrand_zlattice_invariant`), so the box and its reflection give the same integral
    (`setIntegral_rayFoldIntegrand_neg`).

  Those are the two halves of the `u ↦ -u` fold that a pointwise inversion at the reciprocal parameter
  needs in order to descend to the kernels. The inversion itself is `RayKernel`.

-/
import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayKernelDefs
import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayAtom

set_option autoImplicit false
set_option linter.unusedSectionVars false

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.Units
  NumberField.Units.dirichletUnitTheorem NumberField.CompletedDedekindZeta
open NumberField.RayClass NumberField.RayClassCharacter NumberField.RayClassLSeries
open Real MeasureTheory Set Filter Topology
open _root_.Complex hiding exp
open scoped Classical nonZeroDivisors

noncomputable section

namespace NumberField.RayClassLSeries

variable (K : Type) [Field K] [NumberField K]
variable (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
variable (S : Finset {w : InfinitePlace K // w.IsReal})
variable (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

open NumberField.mixedEmbedding.fundamentalCone
open Module
open scoped Pointwise

/-! ### The shape coordinate: `placeParam (1/t, -u) = (placeParam (t, u))⁻¹` -/

/-- `unitPart` at the reflected shape is the reciprocal. -/
private theorem unitPart_neg (u : logSpace K) (w : InfinitePlace K) :
    unitPart K (-u) w = (unitPart K u w)⁻¹ := by
  have hpos : ∀ i : {w : InfinitePlace K // w ≠ w₀},
      0 < (w : InfinitePlace K) (fundSystem K (equivFinRank.symm i) : K) := fun i =>
    InfinitePlace.pos_iff.mpr (by simp)
  unfold unitPart
  rw [show (∏ i : {w : InfinitePlace K // w ≠ w₀},
        ((w : InfinitePlace K) (fundSystem K (equivFinRank.symm i) : K)) ^ ((-u) i))
      = (∏ i : {w : InfinitePlace K // w ≠ w₀},
        ((w : InfinitePlace K) (fundSystem K (equivFinRank.symm i) : K)) ^ (u i))⁻¹ from by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Pi.neg_apply, Real.rpow_neg (hpos i).le]]
  rw [inv_pow]

/-- The norm–shape coordinates invert together: `(1/t, -u)` is the reciprocal of `(t, u)`. This is the
identity that turns the inversion's two sides into each other: the primal at `(1/t,-u)` has exponent
`∑ placeParam (t,u) w⁻¹`, which is why the dual series at `(t,u)` appears with the reciprocal scale. -/
theorem placeParam_one_div_neg (t : ℝ) (u : logSpace K) (w : InfinitePlace K) :
    placeParam K (1 / t, -u) w = (placeParam K (t, u) w)⁻¹ := by
  unfold placeParam
  rw [unitPart_neg]
  rw [show (1 / t) * (unitPart K u w)⁻¹ = (t * unitPart K u w)⁻¹ from by
    rw [mul_inv]; ring]

/-! ### The parity weight at the reciprocal parameter -/

/-- **The cancellation that makes the root number a constant**: the parity weight at the
reciprocal parameter, times `∏_{v∈S} placeParam v`, is the parity weight at the parameter. -/
theorem rayParityWeight_one_div_neg_mul {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    rayParityWeight (K := K) S (1 / t, -u)
        * (∏ v ∈ S, ((placeParam K (t, u) v.1 : ℝ) : ℂ))
      = rayParityWeight (K := K) S (t, u) := by
  have hp : ∀ v ∈ S, 0 < placeParam K (t, u) v.1 := fun v _ =>
    placeParam_pos K (p := (t, u)) ht v.1
  unfold rayParityWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [placeParam_one_div_neg, Real.sqrt_inv, ← Complex.ofReal_mul]
  congr 1
  have h : Real.sqrt (placeParam K (t, u) v.1) * Real.sqrt (placeParam K (t, u) v.1)
      = placeParam K (t, u) v.1 := by
    rw [← sq]; exact Real.sq_sqrt (hp v hv).le
  have hne : Real.sqrt (placeParam K (t, u) v.1) ≠ 0 := (Real.sqrt_pos.mpr (hp v hv)).ne'
  field_simp
  linarith [h]

/-! ### The sign / polynomial collapse -/


/-- **The collapse**: the sign character times the polynomial weight is the product of the
absolute place values, `∏_{v∈S} |v x| = ∏_{v∈S} w_v x` (the latter being `≥ 0`). -/
theorem signAt_mul_rayPolyWeight_embedding (x : K) :
    signAt K S x * rayPolyWeight K S x
      = ∏ v ∈ S, (((v.1 : InfinitePlace K) x : ℝ) : ℂ) := by
  unfold signAt rayPolyWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [intSign_mul_eq_abs, ← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal v.2 x]

/-- The collapsed weight is multiplicative, with the *positive* factor `∏_{v∈S} w_v η`. -/
theorem signAt_mul_rayPolyWeight_mul (η : (𝓞 K)ˣ) (x : K) :
    signAt K S (((η : 𝓞 K) : K) * x) * rayPolyWeight K S (((η : 𝓞 K) : K) * x)
      = (∏ v ∈ S, (((v.1 : InfinitePlace K) ((η : 𝓞 K) : K) : ℝ) : ℂ))
        * (signAt K S x * rayPolyWeight K S x) := by
  rw [signAt_mul_rayPolyWeight_embedding, signAt_mul_rayPolyWeight_embedding, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Complex.ofReal_mul, ← map_mul]

/-! ### The shape coordinate: adding a coordinate multiplies `placeParam` by `(w η)²` -/

/-- Shifting the shape coordinate `u` by the `i`-th basis vector multiplies the parameter by the
square of the `i`-th fundamental unit at each place. -/
theorem placeParam_add_single_sq {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (u : logSpace K) (w : InfinitePlace K) :
    placeParam K (t, u + Pi.single i 1) w
      = (((w : InfinitePlace K) (fundSystem K (equivFinRank.symm i) : K)) ^ 2)
        * placeParam K (t, u) w := by
  have hL : placeParam K (t, u + Pi.single i 1) w = t * unitPart K (u + Pi.single i 1) w := rfl
  have hR : placeParam K (t, u) w = t * unitPart K u w := rfl
  rw [hL, hR, ← yParam_mkParam_factor K ht (u + Pi.single i 1) w, mkParam_add_single,
    yParam_add_single K i.2, ← yParam_mkParam_factor K ht u w]
  rfl

/-! ### The theta series is periodic in the shape coordinate -/

/-- Multiplication by a unit is an equivalence of the fractional ideal `𝔞`. -/
private def unitMulEquiv (η : (𝓞 K)ˣ) :
    (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≃ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) where
  toFun x := ⟨((η : 𝓞 K) : K) * (x : K), by
    have h : ((η : 𝓞 K) : K) * (x : K) = (η : 𝓞 K) • (x : K) := (Algebra.smul_def _ _).symm
    rw [h]
    exact Submodule.smul_mem _ (η : 𝓞 K) x.2⟩
  invFun x := ⟨((↑η⁻¹ : 𝓞 K) : K) * (x : K), by
    have h : ((↑η⁻¹ : 𝓞 K) : K) * (x : K) = (↑η⁻¹ : 𝓞 K) • (x : K) :=
      (Algebra.smul_def _ _).symm
    rw [h]
    exact Submodule.smul_mem _ (↑η⁻¹ : 𝓞 K) x.2⟩
  left_inv x := by
    apply Subtype.ext
    show ((↑η⁻¹ : 𝓞 K) : K) * (((η : 𝓞 K) : K) * (x : K)) = (x : K)
    have h1 : (↑η⁻¹ : 𝓞 K) * (↑η : 𝓞 K) = 1 := by
      have := inv_mul_cancel η
      simpa using congrArg (fun u : (𝓞 K)ˣ => (u : 𝓞 K)) this
    calc ((↑η⁻¹ : 𝓞 K) : K) * (((η : 𝓞 K) : K) * (x : K))
        = (((↑η⁻¹ : 𝓞 K) * (↑η : 𝓞 K) : 𝓞 K) : K) * (x : K) := by push_cast; ring
      _ = (x : K) := by rw [h1]; simp
  right_inv x := by
    apply Subtype.ext
    show ((η : 𝓞 K) : K) * (((↑η⁻¹ : 𝓞 K) : K) * (x : K)) = (x : K)
    have h1 : (↑η : 𝓞 K) * (↑η⁻¹ : 𝓞 K) = 1 := by
      have := mul_inv_cancel η
      simpa using congrArg (fun u : (𝓞 K)ˣ => (u : 𝓞 K)) this
    calc ((η : 𝓞 K) : K) * (((↑η⁻¹ : 𝓞 K) : K) * (x : K))
        = (((↑η : 𝓞 K) * (↑η⁻¹ : 𝓞 K) : 𝓞 K) : K) * (x : K) := by push_cast; ring
      _ = (x : K) := by rw [h1]; simp

/-- `chiIdeal` is invariant under multiplying the generator by a unit. -/
theorem chiIdeal_unit_mul (η : (𝓞 K)ˣ) (x : K) :
    chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (((η : 𝓞 K) : K) * x)
        * (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)))
      = chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
        * (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, spanSingleton_unit, one_mul]

/-- The lattice of the fractional ideal `𝔞`, as an index type. -/
abbrev rayLat (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Type :=
  ↥((𝔞 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)

/-- **Shape periodicity of the theta series**: adding the `i`-th basis vector to the shape
coordinate multiplies `rayTheta` by `∏_{v∈S} w_v η`, `η = fundSystem i` the `i`-th fundamental
unit.  The proof is the change of summation variable `x ↦ ηx` on the lattice `𝔞`, which is legal
because `chiIdeal` is unchanged by a unit and the collapsed weight `signAt · rayPolyWeight` is
multiplicative with the positive factor `∏ w_v η`. -/
private theorem rayTheta_add_single {t : ℝ} (ht : 0 < t) (i : {w : InfinitePlace K // w ≠ w₀})
    (u : logSpace K) :
    rayTheta K 𝔣 χ S 𝔞 t (u + Pi.single i 1)
        * (∏ v ∈ S,
            ((((v.1 : InfinitePlace K)
              ((fundSystem K (equivFinRank.symm i) : 𝓞 K) : K)) : ℝ) : ℂ))
      = rayTheta K 𝔣 χ S 𝔞 t u := by
  classical
  set η : (𝓞 K)ˣ := fundSystem K (equivFinRank.symm i) with hη
  set cf : ℂ := ∏ v ∈ S, ((((v.1 : InfinitePlace K) ((η : 𝓞 K) : K)) : ℝ) : ℂ) with hcf
  have hcf0 : cf ≠ 0 := by
    rw [hcf]
    refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    have hp : (0 : ℝ) < ((v.1 : InfinitePlace K) ((η : 𝓞 K) : K)) :=
      InfinitePlace.pos_iff.mpr (by simp)
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  have hsummand : ∀ x : rayLat K 𝔞,
      uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
          * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
              placeParam K (t, u + Pi.single i 1) w * (w (x : K)) ^ 2) : ℝ) : ℂ)
        = cf⁻¹ * (uWeight K 𝔣 χ S 𝔞 (((unitMulEquiv K 𝔞 η) x : rayLat K 𝔞) : K)
            * rayPolyWeight K S (((unitMulEquiv K 𝔞 η) x : rayLat K 𝔞) : K)
            * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
                placeParam K (t, u) w
                  * (w (((unitMulEquiv K 𝔞 η) x : rayLat K 𝔞) : K)) ^ 2) : ℝ) : ℂ)) := by
    intro x
    have hval : (((unitMulEquiv K 𝔞 η) x : rayLat K 𝔞) : K) = ((η : 𝓞 K) : K) * (x : K) := rfl
    have hexp : (∑ w : InfinitePlace K,
          placeParam K (t, u + Pi.single i 1) w * (w (x : K)) ^ 2)
        = ∑ w : InfinitePlace K,
          placeParam K (t, u) w * (w (((unitMulEquiv K 𝔞 η) x : rayLat K 𝔞) : K)) ^ 2 := by
      rw [hval]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [placeParam_add_single_sq K ht i u w, map_mul]
      ring
    have hchi : chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (((η : 𝓞 K) : K) * (x : K))
          * (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)))
        = chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)
          * (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))) :=
      chiIdeal_unit_mul K 𝔣 χ 𝔞 η (x : K)
    have hspx : signAt K S (x : K) * rayPolyWeight K S (x : K)
        = cf⁻¹ * (signAt K S (((unitMulEquiv K 𝔞 η) x : rayLat K 𝔞) : K)
            * rayPolyWeight K S (((unitMulEquiv K 𝔞 η) x : rayLat K 𝔞) : K)) := by
      rw [hval, show cf⁻¹ * (signAt K S (((η : 𝓞 K) : K) * (x : K))
            * rayPolyWeight K S (((η : 𝓞 K) : K) * (x : K)))
          = cf⁻¹ * (cf * (signAt K S (x : K) * rayPolyWeight K S (x : K))) from by
        rw [signAt_mul_rayPolyWeight_mul]]
      rw [← mul_assoc, inv_mul_cancel₀ hcf0, one_mul]
    have hw : uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
        = cf⁻¹ * (uWeight K 𝔣 χ S 𝔞 (((unitMulEquiv K 𝔞 η) x : rayLat K 𝔞) : K)
            * rayPolyWeight K S (((unitMulEquiv K 𝔞 η) x : rayLat K 𝔞) : K)) := by
      rw [hval]
      simp only [uWeight]
      rw [hchi]
      set C : ℂ := chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)
        * (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))) with hC
      calc C * signAt K S (x : K) * rayPolyWeight K S (x : K)
          = C * (signAt K S (x : K) * rayPolyWeight K S (x : K)) := by ring
        _ = C * (cf⁻¹ * (signAt K S (((η : 𝓞 K) : K) * (x : K))
              * rayPolyWeight K S (((η : 𝓞 K) : K) * (x : K)))) := by
            rw [show signAt K S (x : K) * rayPolyWeight K S (x : K)
                = cf⁻¹ * (signAt K S (((η : 𝓞 K) : K) * (x : K))
                  * rayPolyWeight K S (((η : 𝓞 K) : K) * (x : K))) from by
              rw [show cf⁻¹ * (signAt K S (((η : 𝓞 K) : K) * (x : K))
                    * rayPolyWeight K S (((η : 𝓞 K) : K) * (x : K)))
                  = cf⁻¹ * (cf * (signAt K S (x : K) * rayPolyWeight K S (x : K))) from by
                rw [signAt_mul_rayPolyWeight_mul]]
              rw [← mul_assoc, inv_mul_cancel₀ hcf0, one_mul]]
        _ = cf⁻¹ * (C * signAt K S (((η : 𝓞 K) : K) * (x : K))
              * rayPolyWeight K S (((η : 𝓞 K) : K) * (x : K))) := by ring
    rw [hw, hexp]
    ring
  have e1 : rayTheta K 𝔣 χ S 𝔞 t (u + Pi.single i 1)
      = ∑' x : rayLat K 𝔞,
          uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
            * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
                placeParam K (t, u + Pi.single i 1) w * (w (x : K)) ^ 2) : ℝ) : ℂ) := rfl
  have e2 : cf⁻¹ * rayTheta K 𝔣 χ S 𝔞 t u
      = ∑' x : rayLat K 𝔞, cf⁻¹ *
          (uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
            * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
                placeParam K (t, u) w * (w (x : K)) ^ 2) : ℝ) : ℂ)) := by
    rw [tsum_mul_left]
    rfl
  have hstep : rayTheta K 𝔣 χ S 𝔞 t (u + Pi.single i 1) = cf⁻¹ * rayTheta K 𝔣 χ S 𝔞 t u := by
    rw [e1, e2]
    rw [← Equiv.tsum_eq (unitMulEquiv K 𝔞 η) (fun y : rayLat K 𝔞 => cf⁻¹ *
      (uWeight K 𝔣 χ S 𝔞 (y : K) * rayPolyWeight K S (y : K)
        * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
            placeParam K (t, u) w * (w (y : K)) ^ 2) : ℝ) : ℂ)))]
    exact tsum_congr hsummand
  rw [hstep]
  field_simp

section FoldHalf

open Module

open scoped Pointwise

/-! ### The kernel integrand is periodic in the shape coordinate -/

/-- The integrand of `rayKernel`. -/
def rayFoldIntegrand (t : ℝ) (u : logSpace K) : ℂ :=
  rayParityWeight K S (t, u) * rayTheta K 𝔣 χ S 𝔞 t u

private theorem rayFoldIntegrand_def_eq (t : ℝ) (u : logSpace K) :
    rayFoldIntegrand K 𝔣 χ S 𝔞 t u
      = rayParityWeight K S (t, u) * rayTheta K 𝔣 χ S 𝔞 t u := rfl

/-- The parity weight under a shape translation: it picks up `∏_{v∈S} w_v η`. -/
theorem rayParityWeight_add_single {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (u : logSpace K) :
    rayParityWeight K S (t, u + Pi.single i 1)
      = (∏ v ∈ S,
          ((((v.1 : InfinitePlace K)
            ((fundSystem K (equivFinRank.symm i) : 𝓞 K) : K)) : ℝ) : ℂ))
        * rayParityWeight K S (t, u) := by
  have hp : ∀ v ∈ S, 0 < placeParam K (t, u) v.1 := fun v _ => placeParam_pos K (p := (t, u)) ht v.1
  have hwη : ∀ v ∈ S, (0 : ℝ) < ((v.1 : InfinitePlace K)
      ((fundSystem K (equivFinRank.symm i) : 𝓞 K) : K)) := fun v _ =>
    InfinitePlace.pos_iff.mpr (by simp)
  have hstep : (∏ v ∈ S, Real.sqrt (placeParam K (t, u + Pi.single i 1) v.1))
      = (∏ v ∈ S,
          ((v.1 : InfinitePlace K) ((fundSystem K (equivFinRank.symm i) : 𝓞 K) : K)))
        * (∏ v ∈ S, Real.sqrt (placeParam K (t, u) v.1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [placeParam_add_single_sq K ht i u v.1, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (le_of_lt (hwη v hv))]
  unfold rayParityWeight
  rw [← Complex.ofReal_prod, hstep, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]

/-- **The kernel integrand is periodic** under a single shape translation. -/
private theorem rayFoldIntegrand_single_periodic {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (u : logSpace K) :
    rayFoldIntegrand K 𝔣 χ S 𝔞 t (u + Pi.single i 1)
      = rayFoldIntegrand K 𝔣 χ S 𝔞 t u := by
  have hTh := rayTheta_add_single K 𝔣 χ S 𝔞 ht i u
  rw [rayFoldIntegrand_def_eq, rayFoldIntegrand_def_eq, rayParityWeight_add_single K S ht i u]
  calc (∏ v ∈ S,
        ((((v.1 : InfinitePlace K)
          ((fundSystem K (equivFinRank.symm i) : 𝓞 K) : K)) : ℝ) : ℂ))
        * rayParityWeight K S (t, u) * rayTheta K 𝔣 χ S 𝔞 t (u + Pi.single i 1)
      = rayParityWeight K S (t, u)
          * ((∏ v ∈ S,
            ((((v.1 : InfinitePlace K)
              ((fundSystem K (equivFinRank.symm i) : 𝓞 K) : K)) : ℝ) : ℂ))
            * rayTheta K 𝔣 χ S 𝔞 t (u + Pi.single i 1)) := by ring
    _ = rayParityWeight K S (t, u) * rayTheta K 𝔣 χ S 𝔞 t u := by
        rw [mul_comm (∏ v ∈ S,
          ((((v.1 : InfinitePlace K)
            ((fundSystem K (equivFinRank.symm i) : 𝓞 K) : K)) : ℝ) : ℂ)), hTh]

/-- Iterating the single-step periodicity to integer multiples. -/
private theorem rayFoldIntegrand_single_zperiodic {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (k : ℤ) (u : logSpace K) :
    rayFoldIntegrand K 𝔣 χ S 𝔞 t (u + k • Pi.single i 1)
      = rayFoldIntegrand K 𝔣 χ S 𝔞 t u := by
  have hstep : ∀ v : logSpace K,
      rayFoldIntegrand K 𝔣 χ S 𝔞 t (v + Pi.single i 1)
        = rayFoldIntegrand K 𝔣 χ S 𝔞 t v := fun v =>
    rayFoldIntegrand_single_periodic K 𝔣 χ S 𝔞 ht i v
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_smul, one_smul, ← add_assoc, hstep]; exact ih
  | pred n ih =>
    have h' := (hstep (u + (-(n : ℤ) - 1) • Pi.single i 1)).symm
    rw [add_assoc, show (-(n:ℤ)-1) • Pi.single i (1:ℝ) + (Pi.single i 1 : logSpace K)
        = (-(n:ℤ)) • Pi.single i 1 from by rw [sub_smul, one_smul, sub_add_cancel]] at h'
    exact h'.trans ih

/-! ### The lattice action -/

local instance instVAddInvariantMeasureLogSpace :
    VAddInvariantMeasure
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
      (logSpace K) volume :=
  ⟨fun _ _ _ => measure_preimage_add _ _ _⟩

local instance instCountableUnitLattice :
    Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀}))) := by
  refine Countable.of_equiv ({w : InfinitePlace K // w ≠ w₀} → ℤ)
    (Equiv.ofBijective
      (fun k : {w : InfinitePlace K // w ≠ w₀} → ℤ =>
        (⟨fun i => (k i : ℝ), ?_⟩ :
          Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀}))))
      ⟨?_, ?_⟩)
  · rw [Basis.mem_span_iff_repr_mem]; intro i; exact ⟨k i, by simp⟩
  · intro k₁ k₂ h
    exact funext fun i => Int.cast_injective (congr_fun (Subtype.ext_iff.mp h) i)
  · intro ⟨v, hv⟩
    rw [Basis.mem_span_iff_repr_mem] at hv
    simp only [Pi.basisFun_repr] at hv
    choose k hk using hv
    exact ⟨k, Subtype.ext (funext fun i => by simp [← hk i, eq_intCast])⟩

/-- **Invariance of the kernel integrand** under the unit lattice. -/
private theorem rayFoldIntegrand_zlattice_invariant {t : ℝ} (ht : 0 < t)
    (g : Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
    (u : logSpace K) :
    rayFoldIntegrand K 𝔣 χ S 𝔞 t ((g : logSpace K) + u)
      = rayFoldIntegrand K 𝔣 χ S 𝔞 t u := by
  have hmem := g.2
  rw [Basis.mem_span_iff_repr_mem] at hmem
  simp only [Pi.basisFun_repr] at hmem
  choose k hk using hmem
  have hg : (g : logSpace K) = ∑ i, (k i) • Pi.single i (1:ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      ← hk, eq_intCast]
    simp [zsmul_eq_mul]
  rw [hg]
  induction (Finset.univ : Finset {w : InfinitePlace K // w ≠ w₀}) using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,
      show (k j • Pi.single j (1:ℝ) + ∑ i ∈ s, k i • Pi.single i 1) + u
          = (∑ i ∈ s, k i • Pi.single i 1 + u) + k j • Pi.single j 1 from by abel,
      rayFoldIntegrand_single_zperiodic K 𝔣 χ S 𝔞 ht j (k j)]
    exact ih

/-- **The reflection in the shape coordinate does not change the kernel**: `unitBox` and its
reflection are both fundamental domains of the unit lattice, and the integrand is invariant. -/
theorem setIntegral_rayFoldIntegrand_neg {t : ℝ} (ht : 0 < t) :
    (∫ u in unitBox K, rayFoldIntegrand K 𝔣 χ S 𝔞 t (-u))
      = ∫ u in unitBox K, rayFoldIntegrand K 𝔣 χ S 𝔞 t u := by
  calc ∫ u in unitBox K, rayFoldIntegrand K 𝔣 χ S 𝔞 t (-u)
      = ∫ v in (Neg.neg : logSpace K → logSpace K) '' unitBox K,
          rayFoldIntegrand K 𝔣 χ S 𝔞 t v :=
        ((Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_image_emb
          (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.neg (logSpace K)))
          (rayFoldIntegrand K 𝔣 χ S 𝔞 t) (unitBox K)).symm
    _ = ∫ u in unitBox K, rayFoldIntegrand K 𝔣 χ S 𝔞 t u :=
        (neg_unitBox_isAddFundamentalDomain K).setIntegral_eq
          (unitBox_isAddFundamentalDomain K)
          (fun g u => rayFoldIntegrand_zlattice_invariant K 𝔣 χ S 𝔞 ht g u)

end FoldHalf

end NumberField.RayClassLSeries
