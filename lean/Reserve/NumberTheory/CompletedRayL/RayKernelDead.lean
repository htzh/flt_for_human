/-
  The θ-kernel of a narrow ray class character and the strong pair of its functional equation.

  For a modulus `𝔣`, a character `χ` of the narrow ray class group with parity set `S`, and a
  fractional ideal `𝔞`, the weighted θ-series of the lattice `𝔞` is

    `Θ(t,u) = ∑_{x ∈ 𝔞} χ_𝔞(x) · signAt S x · ∏_{v∈S} x_v · exp (-π c ∑_w placeParam (t,u) w (w x)²)`

  with `c = rayScale` the covolume normalisation of the lattice and `(t,u)` the norm and shape
  coordinates of the archimedean space. `rayKernel` is its average over the fundamental box of the
  unit lattice, weighted by `∏_{v∈S} √(placeParam)`: that weight is what replaces `Γ_ℝ(s)` by
  `Γ_ℝ(s+1)` at the places of `S`, and consequently `completedRayL` is the sum, over the ideal class
  group, of the Mellin transforms of the kernels (`completedRayL_eq_sum_mellin`).

  Two properties settle entireness for `χ ≠ 1`. The kernels invert one another,
  `rayKernel (1/t) = ε · t^{nK/2} · rayDualKernel t` with `ε ≠ 0`, which transfers decay at zero to
  decay at infinity; and both decay faster than every power of `t` at infinity, because the Gauss
  layer's orthogonality cancels the leading term exactly when `χ ≠ 1`. An inverted pair of kernels
  with rapid decay at infinity is a strong pair in the sense of `WeakFEPair`, so its Mellin
  transform is entire.

  The archimedean coordinates are the port's: `placeParam`, `unitBox` and `yParam` of the completed
  Dedekind zeta, and `mellin` from mathlib. Nothing here is written in a second coordinate system.

-/
module

public import FLTForHuman.NumberTheory.NumberField.CompletedDedekindZeta.CompletedZeta
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.Defs
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayTheta
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayAtom
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayKernelDefs
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayFold
public import FLTForHuman.NumberTheory.NumberField.CompletedRayL.RayCoefficients
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.Units
  NumberField.Units.dirichletUnitTheorem NumberField.CompletedDedekindZeta
open NumberField.RayClass NumberField.RayClassCharacter
open IsDedekindDomain
open Real MeasureTheory Set Filter Topology
open _root_.Complex hiding exp
open scoped Classical nonZeroDivisors

noncomputable section

/- SHELF COPY -- imported by nothing.

Unused by the row and by every identified consumer of the row (the two cyclotomic density nodes consume
the headline only; the out-of-cone Artin-L consumer in `spec/` consumes the definitions only). These
declarations were reachable from no live declaration in the silo, so they were moved here to keep
`CompletedRayL` to what the row uses. -/

noncomputable section

namespace NumberField.RayClassLSeries

variable (K : Type) [Field K] [NumberField K]
variable (𝔣 : Ideal (𝓞 K)) (χ : NarrowRayClassGroup K 𝔣 →* ℂ)
variable (S : Finset {w : InfinitePlace K // IsReal w})
variable (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

/-! ## §1. The lattice reindexing -/

/-- The indexing of the lattice of `I` by `Fin (nK K) → ℤ`. -/
private noncomputable def latEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) ≃ (Fin (nK K) → ℤ) :=
  (idealLatticeSubEquiv K I).trans (idealLatticeEquiv K I).toEquiv.symm

private theorem mixedEmbedding_latEquiv_symm_apply (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (v : Fin (nK K) → ℤ) :
    mixedEmbedding K ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
      : Submodule (𝓞 K) K)) : K)) = (idealLatticeEquiv K I v : mixedSpace K) := by
  rw [latEquiv, Equiv.symm_trans_apply, Equiv.symm_symm]
  exact congrArg Subtype.val ((idealLatticeSubEquiv K I).right_inv (idealLatticeEquiv K I v))

/-- The quadratic form of the lattice in the `Fin (nK K) → ℤ` coordinates. -/
private noncomputable def latQ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (v : Fin (nK K) → ℤ) : ℝ :=
  ∑ w : InfinitePlace K,
    normAtPlace w ((idealLatticeEquiv K I v : ↥(mixedEmbedding.idealLattice K I)) : mixedSpace K) ^ 2

private theorem latQ_eq_gram (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (v : Fin (nK K) → ℤ) :
    latQ K I v = intCastVec v ⬝ᵥ (idealGram K I).mulVec (intCastVec v) := by
  have h := quadForm_scaledGram K I (fun _ => (1 : ℝ)) v
  rw [scaledGram_const_eq, one_smul] at h
  simpa [latQ] using h.symm

private theorem latQ_lower (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {lam : ℝ}
    (hlam : ∀ v : Fin (nK K) → ℤ,
      lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ intCastVec v ⬝ᵥ (idealGram K I).mulVec (intCastVec v))
    (v : Fin (nK K) → ℤ) :
    lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ latQ K I v := by
  rw [latQ_eq_gram]; exact hlam v

/-- `∑_w (w x)²` in lattice coordinates. -/
private theorem sum_sq_eq_latQ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (v : Fin (nK K) → ℤ) :
    ∑ w : InfinitePlace K, (w ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
      : Submodule (𝓞 K) K)) : K))) ^ 2 = latQ K I v := by
  rw [latQ]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mixedEmbedding_latEquiv_symm_apply K I v, normAtPlace_apply]

/-- `∑_w placeParam (t,u) w (w x)²` in lattice coordinates. -/
private theorem sum_placeParam_eq_gram (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ)
    (u : logSpace K) (v : Fin (nK K) → ℤ) :
    ∑ w : InfinitePlace K, placeParam K (t, u) w
        * (w ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
            : Submodule (𝓞 K) K)) : K))) ^ 2
      = intCastVec v ⬝ᵥ (scaledGram K I (fun w => t * unitPart K u w)).mulVec (intCastVec v) := by
  rw [quadForm_scaledGram]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mixedEmbedding_latEquiv_symm_apply K I v, normAtPlace_apply]
  rfl

/-! ## §2. The reindexed summand -/

/-- One summand of a ray theta series, indexed by `Fin (nK K) → ℤ`. -/
private noncomputable def thetaFamily (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (wt : K → ℂ) (s : ℝ)
    (t : ℝ) (u : logSpace K) (v : Fin (nK K) → ℤ) : ℂ :=
  wt ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K))
    * rayPolyWeight K S ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
        : Submodule (𝓞 K) K)) : K))
    * cexp ((-(π * s * ∑ w : InfinitePlace K, placeParam K (t, u) w
        * (w ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
            : Submodule (𝓞 K) K)) : K))) ^ 2) : ℝ) : ℂ)

/-- One summand of the **dual** reindexed θ-series: the weight and the polynomial weight of
`thetaFamily`, with the `(mult w)²` Gaussian weight that the trace pairing forces on the dual side
(see `rayDualTheta`). Every `(mult w)² ≥ 1`, so this summand is dominated by the primal one. -/
private noncomputable def rayDualFamily (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (wt : K → ℂ) (s : ℝ)
    (t : ℝ) (u : logSpace K) (v : Fin (nK K) → ℤ) : ℂ :=
  wt ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K))
    * rayPolyWeight K S ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
        : Submodule (𝓞 K) K)) : K))
    * cexp ((-(π * s * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2 * placeParam K (t, u) w
        * (w ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
            : Submodule (𝓞 K) K)) : K))) ^ 2) : ℝ) : ℂ)

/-! ## §3. Norm of the weight, polynomial absorption, one summand -/

section Helpers

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // IsReal w}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

/-- The places of `S` are dominated by all the places. -/
private theorem sum_sq_le_sum_sq_univ (x : K) :
    ∑ v ∈ S, (v.1 x) ^ 2 ≤ ∑ w : InfinitePlace K, (w x) ^ 2 := by
  have h1 : (∑ w ∈ S.image (Subtype.val : {w : InfinitePlace K // IsReal w} → InfinitePlace K),
      (w x) ^ 2) = ∑ v ∈ S, (v.1 x) ^ 2 := by
    rw [Finset.sum_image]
    exact fun a _ b _ h => Subtype.ext h
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => by positivity)

/-- The norm of one summand of the reindexed theta series. -/
private theorem norm_thetaFamily_le {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {wt : K → ℂ} {b s cK : ℝ}
    (hb : ∀ x, ‖wt x‖ ≤ b) (hb0 : 0 ≤ b) (hs : 0 < s) {u : logSpace K} (hcK : 0 < cK)
    (hu : ∀ w, cK ≤ unitPart K u w) {t : ℝ} (ht : 0 < t) (v : Fin (nK K) → ℤ) :
    ‖thetaFamily K S I wt s t u v‖
      ≤ b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card *
          Real.exp (-(π * s * cK * t / 2) * latQ K I v) := by
  set μ : ℝ := π * s * cK * t / 2 with hμdef
  have hμ : 0 < μ := by positivity
  set x : K := ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
    : Submodule (𝓞 K) K)) : K)) with hxdef
  have hQ : ∑ w : InfinitePlace K, (w x) ^ 2 = latQ K I v := sum_sq_eq_latQ K I v
  have hsum : ∑ w : InfinitePlace K, placeParam K (t, u) w * (w x) ^ 2
      = t * ∑ w : InfinitePlace K, unitPart K u w * (w x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [placeParam]; ring
  have hnorm : ‖thetaFamily K S I wt s t u v‖
      = ‖wt x‖ * (∏ v' ∈ S, (v'.1 x))
        * Real.exp (-(π * s * (t * ∑ w : InfinitePlace K, unitPart K u w * (w x) ^ 2))) := by
    rw [thetaFamily, ← hxdef, norm_mul, norm_mul, norm_rayPolyWeight, Complex.norm_exp,
      Complex.ofReal_re, hsum]
  rw [hnorm]
  have hQle : cK * ∑ w : InfinitePlace K, (w x) ^ 2
      ≤ ∑ w : InfinitePlace K, unitPart K u w * (w x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hu w) (by positivity)
  have hAAB : ∑ v' ∈ S, (v'.1 x) ^ 2 ≤ ∑ w : InfinitePlace K, (w x) ^ 2 :=
    sum_sq_le_sum_sq_univ x
  have hpoly := prod_place_le (S := S) (μ := μ) (hC := fun r hr => r_mul_exp_neg_mul_sq_le hμ hr)
    (x := x)
  have hpoly0 : (0 : ℝ) ≤ ∏ v' ∈ S, (v'.1 x) := Finset.prod_nonneg fun v _ => apply_nonneg _ _
  have hexp1 : Real.exp (-(π * s * (t * ∑ w : InfinitePlace K, unitPart K u w * (w x) ^ 2)))
      ≤ Real.exp (-(π * s * t * cK) * ∑ w : InfinitePlace K, (w x) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : t * (cK * ∑ w : InfinitePlace K, (w x) ^ 2)
        ≤ t * ∑ w : InfinitePlace K, unitPart K u w * (w x) ^ 2 :=
      mul_le_mul_of_nonneg_left hQle ht.le
    have h2 : π * s * (t * (cK * ∑ w : InfinitePlace K, (w x) ^ 2))
        ≤ π * s * (t * ∑ w : InfinitePlace K, unitPart K u w * (w x) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [h2]
  have hpt : π * s * t * cK = 2 * μ := by rw [hμdef]; ring
  have hkey : μ * ∑ v' ∈ S, (v'.1 x) ^ 2 + (-(π * s * t * cK) * ∑ w : InfinitePlace K, (w x) ^ 2)
      ≤ -(μ * ∑ w : InfinitePlace K, (w x) ^ 2) := by
    have h2 : μ * ∑ v' ∈ S, (v'.1 x) ^ 2 ≤ μ * ∑ w : InfinitePlace K, (w x) ^ 2 :=
      mul_le_mul_of_nonneg_left hAAB hμ.le
    rw [hpt]; nlinarith [h2]
  have hCμ : (0 : ℝ) ≤ b * (1 + 1 / μ) ^ S.card := mul_nonneg hb0 (by positivity)
  set A : ℝ := μ * ∑ v' ∈ S, (v'.1 x) ^ 2 with hAdef
  set B : ℝ := -(π * s * t * cK) * ∑ w : InfinitePlace K, (w x) ^ 2 with hBdef
  calc ‖wt x‖ * (∏ v' ∈ S, (v'.1 x))
        * Real.exp (-(π * s * (t * ∑ w : InfinitePlace K, unitPart K u w * (w x) ^ 2)))
      ≤ b * ((1 + 1 / μ) ^ S.card * Real.exp (μ * ∑ v' ∈ S, (v'.1 x) ^ 2))
        * Real.exp (-(π * s * t * cK) * ∑ w : InfinitePlace K, (w x) ^ 2) := by
        refine mul_le_mul (mul_le_mul (hb x) hpoly hpoly0 hb0) hexp1 (Real.exp_pos _).le ?_
        exact mul_nonneg hb0 (by positivity)
    _ = b * (1 + 1 / μ) ^ S.card * Real.exp (A + B) := by
        have hE : Real.exp (μ * ∑ v' ∈ S, (v'.1 x) ^ 2)
            * Real.exp (-(π * s * t * cK) * ∑ w : InfinitePlace K, (w x) ^ 2)
            = Real.exp (μ * ∑ v' ∈ S, (v'.1 x) ^ 2
                + (-(π * s * t * cK) * ∑ w : InfinitePlace K, (w x) ^ 2)) :=
          (Real.exp_add _ _).symm
        rw [← hE]; ring
    _ ≤ b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
          * Real.exp (-(π * s * cK * t / 2) * latQ K I v) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCμ
        rw [hQ] at hkey
        simpa [neg_mul] using hkey

end Helpers

/-! ## §4. Summability of the Gaussian tail and the integrated bound -/

section Bounds

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // IsReal w}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

/-- **The dual summand is dominated by the primal one.** Every `(mult w)² ≥ 1` and every
`placeParam (t,u) w * (w x)² ≥ 0`, so the dual Gaussian is the primal Gaussian with a larger
coefficient; the Gauss layer and the polynomial weight are shared. -/
private theorem norm_rayDualFamily_le_thetaFamily {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {wt : K → ℂ} {s : ℝ} {t : ℝ} (hs : 0 < s) (ht : 0 < t) {u : logSpace K}
    (v : Fin (nK K) → ℤ) :
    ‖rayDualFamily K S I wt s t u v‖ ≤ ‖thetaFamily K S I wt s t u v‖ := by
  set x : K := (((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
    : Submodule (𝓞 K) K)) : K) with hx
  have h1 : ‖rayDualFamily K S I wt s t u v‖
      = ‖wt x‖ * (∏ v' ∈ S, (v'.1 x))
        * Real.exp (-(π * s * ∑ w : InfinitePlace K,
            (mult w : ℝ) ^ 2 * placeParam K (t, u) w * (w x) ^ 2)) := by
    rw [rayDualFamily, ← hx, norm_mul, norm_mul, norm_rayPolyWeight, Complex.norm_exp,
      Complex.ofReal_re]
  have h2 : ‖thetaFamily K S I wt s t u v‖
      = ‖wt x‖ * (∏ v' ∈ S, (v'.1 x))
        * Real.exp (-(π * s * ∑ w : InfinitePlace K, placeParam K (t, u) w * (w x) ^ 2)) := by
    rw [thetaFamily, ← hx, norm_mul, norm_mul, norm_rayPolyWeight, Complex.norm_exp,
      Complex.ofReal_re]
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun v' _ => apply_nonneg _ _))
  have hle : (∑ w : InfinitePlace K, placeParam K (t, u) w * (w x) ^ 2)
      ≤ ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2 * placeParam K (t, u) w * (w x) ^ 2 := by
    refine Finset.sum_le_sum fun w _ => ?_
    have hp : (0 : ℝ) ≤ placeParam K (t, u) w * (w x) ^ 2 :=
      mul_nonneg (placeParam_pos K ht w).le (sq_nonneg _)
    have hm : (1 : ℝ) ≤ (mult w : ℝ) ^ 2 := by
      have h1 := InfinitePlace.one_le_mult (K := K) (w := w)
      nlinarith
    nlinarith
  have hπs : (0 : ℝ) ≤ π * s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hle hπs]

/-- The single-summand norm bound for the dual family, in the shape of `norm_thetaFamily_le`. -/
private theorem norm_rayDualFamily_le {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {wt : K → ℂ} {b s cK : ℝ}
    (hb : ∀ x, ‖wt x‖ ≤ b) (hb0 : 0 ≤ b) (hs : 0 < s) {u : logSpace K} (hcK : 0 < cK)
    (hu : ∀ w, cK ≤ unitPart K u w) {t : ℝ} (ht : 0 < t) (v : Fin (nK K) → ℤ) :
    ‖rayDualFamily K S I wt s t u v‖
      ≤ b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card *
          Real.exp (-(π * s * cK * t / 2) * latQ K I v) :=
  (norm_rayDualFamily_le_thetaFamily (S := S) (I := I) hs ht v).trans
    (norm_thetaFamily_le (S := S) (I := I) (wt := wt) hb hb0 hs hcK hu ht v)

private theorem exists_latQ_lower (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ lam > 0, ∀ v : Fin (nK K) → ℤ, lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ latQ K I v := by
  obtain ⟨lam, hlam, hGram⟩ := idealGram_lower_bound K I
  exact ⟨lam, hlam, fun v => latQ_lower K I hGram v⟩

private theorem summable_exp_latQ {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {μ lam : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) (hQ : ∀ v : Fin (nK K) → ℤ, lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ latQ K I v) :
    Summable fun v : Fin (nK K) → ℤ => Real.exp (-(μ * latQ K I v)) := by
  refine Summable.of_nonneg_of_le (fun v => (Real.exp_pos _).le) (fun v => ?_)
    (summable_dom_gaussian (K := K) (lam := μ * lam / π) (by positivity))
  refine Real.exp_le_exp.mpr ?_
  have h1 : μ * (lam * ∑ i, ((v i : ℝ)) ^ 2) ≤ μ * latQ K I v :=
    mul_le_mul_of_nonneg_left (hQ v) hμ.le
  have h2 : π * (μ * lam / π) * ∑ i, ((v i : ℝ)) ^ 2 = μ * lam * ∑ i, ((v i : ℝ)) ^ 2 := by
    field_simp
  rw [h2]; linarith

end Bounds

/-! ## §5. The weight bounds -/

section Weights

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // IsReal w}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

private theorem norm_signAt_le_one (x : K) : ‖signAt K S x‖ ≤ 1 := by
  rw [signAt, Complex.norm_prod]
  have h := prod_le_prod_nonneg S (f := fun v => ‖((SignType.sign (embedding_of_isReal v.2 x)
      : ℤ) : ℂ)‖) (g := fun _ => (1:ℝ)) (fun v _ => norm_nonneg _) (fun v _ => ?_)
  · simpa using h
  · rcases SignType.sign (embedding_of_isReal v.2 x) with _ | _ | _ <;> simp

private theorem norm_chiFin_le_one (h𝔣 : 𝔣 ≠ ⊥) (α : 𝓞 K) :
    ‖chiFin K 𝔣 χ S α‖ ≤ 1 := by
  rw [chiFin, norm_mul]
  refine le_trans (mul_le_mul (norm_chiIdeal_le_one K 𝔣 χ h𝔣 _)
    (norm_signAt_le_one (S := S) (α : K)) (norm_nonneg _) zero_le_one) ?_
  rw [mul_one]

private theorem norm_addChar_eq_one (x : K) : ‖addChar K x‖ = 1 := by
  unfold addChar
  rw [Complex.norm_exp]
  have hre : (2 * (π : ℂ) * Complex.I * ((Algebra.trace ℚ K x : ℚ) : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

/-- A uniform bound on the Gauss summand. -/
private theorem exists_gaussSummand_bound (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ y : K, ‖gaussSummand K 𝔣 χ S h𝔣 y‖ ≤ b := by
  letI := Ideal.finiteQuotientOfFreeOfNeBot 𝔣 h𝔣
  letI : Fintype (𝓞 K ⧸ 𝔣) := Fintype.ofFinite _
  refine ⟨(Nat.card (𝓞 K ⧸ 𝔣) : ℝ), by positivity, fun y => ?_⟩
  rw [gaussSummand]
  have h1 : ‖∑ r : 𝓞 K ⧸ 𝔣,
      chiFin K 𝔣 χ S (Quotient.out r) * addChar K ((Quotient.out r : 𝓞 K) * y)‖
      ≤ ∑ r : 𝓞 K ⧸ 𝔣,
        ‖chiFin K 𝔣 χ S (Quotient.out r) * addChar K ((Quotient.out r : 𝓞 K) * y)‖ :=
    norm_sum_le _ _
  have h2 : (∑ r : 𝓞 K ⧸ 𝔣,
        ‖chiFin K 𝔣 χ S (Quotient.out r) * addChar K ((Quotient.out r : 𝓞 K) * y)‖)
      ≤ ∑ _r : 𝓞 K ⧸ 𝔣, (1 : ℝ) :=
    Finset.sum_le_sum (fun r _ => by
      rw [norm_mul, norm_addChar_eq_one (K := K) ((Quotient.out r : 𝓞 K) * y), mul_one]
      exact norm_chiFin_le_one (S := S) h𝔣 _)
  have h3 : (∑ _r : 𝓞 K ⧸ 𝔣, (1 : ℝ)) = (Nat.card (𝓞 K ⧸ 𝔣) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    simp
  linarith

end Weights

/-! ## §6. The theta-series bounds and the kernel bounds -/

/-! ## §9. The pointwise inversion -/

/-- **The pointwise coset–Poisson inversion** (steps 1–4 of the reduction). The χ-weighted series at
the *reciprocal* norm–shape parameter `(1/t, -u)` equals the Gauss-weighted dual series, restricted to
`rayDualIdeal = (𝔣𝔞)^*`, at `(t, u)`, times `t^{nK/2}` and a constant `ε₀` independent of both `t` and
`u`. The coset partition of `𝔞` into translates of `𝔣𝔞` (`cosetIndexEquiv`), the finite Fourier
expansion of `χ` (`indicator_coset`), Poisson summation with the translate encoded as a complex shift
(`PoissonLaw`), and the polynomial weight as a derivative in that shift all live here. -/
private def ThetaInversion (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) (ε₀ : ℂ) : Prop :=
  ∀ t ∈ Set.Ioi (0:ℝ), ∀ u : logSpace K,
    rayParityWeight K S (1 / t, -u) * rayTheta K 𝔣 χ S 𝔞 (1 / t) (-u)
      = ε₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
        * (rayParityWeight K S (t, u) * rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u)

/-- The pointwise coset–Poisson inversion **with its polar term**: the same identity as
`ThetaInversion`, plus the `z = 0` summand of the dual series, which is exactly
`rayPolyWeight K S 0 * gaussSummand K 𝔣 χ S h𝔣 0` (the product `hpol` assumes to vanish). -/
def thetaInversionWithPole (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) (ε₀ : ℂ) : Prop :=
  ∀ t ∈ Set.Ioi (0:ℝ), ∀ u : logSpace K,
    rayParityWeight K S (1 / t, -u) * rayTheta K 𝔣 χ S 𝔞 (1 / t) (-u)
      = ε₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
          * (rayParityWeight K S (t, u) * rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u
              + rayParityWeight K S (t, u)
                  * (rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K)))

/-- `uWeight x₀ ≠ 0` is exactly what `IsCoprimeGenerator` gives — and it is what makes the root
number nonzero. -/
private theorem uWeight_ne_zero {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    uWeight K 𝔣 χ S 𝔞 x₀ ≠ 0 := by
  have hchi : chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
      * (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))) ≠ 0 := hx₀.2
  have hchi0 : chiIdeal K 𝔣 χ (0 : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
    unfold chiIdeal
    simp
  have hx0 : x₀ ≠ 0 := by
    rintro rfl
    exact hchi (by simp [FractionalIdeal.spanSingleton_zero, hchi0])
  have hsign : signAt K S x₀ ≠ 0 := by
    have h1 : ‖signAt K S x₀‖ = 1 := norm_signAt K S hx0
    intro h0
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  unfold uWeight
  exact mul_ne_zero hchi hsign

/-! ## §9a. The coset decomposition of the θ-series and the polar term -/

section InversionCoset

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // w.IsReal}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

/-- A positive lower bound for `unitPart` at a fixed shape coordinate, uniform over the finitely
many places. -/
private theorem exists_unitPart_pos_le (u : logSpace K) :
    ∃ cK : ℝ, 0 < cK ∧ ∀ w : InfinitePlace K, cK ≤ unitPart K u w := by
  classical
  have hne : (Finset.univ : Finset (InfinitePlace K)).Nonempty := ⟨w₀, Finset.mem_univ w₀⟩
  refine ⟨(∑ w : InfinitePlace K, (unitPart K u w)⁻¹)⁻¹, ?_, fun w => ?_⟩
  · have hS : 0 < ∑ w : InfinitePlace K, (unitPart K u w)⁻¹ :=
      Finset.sum_pos (fun w _ => inv_pos.mpr (unitPart_pos K u w)) hne
    positivity
  · have ha : 0 < unitPart K u w := unitPart_pos K u w
    have hS : 0 < ∑ w' : InfinitePlace K, (unitPart K u w')⁻¹ :=
      Finset.sum_pos (fun w' _ => inv_pos.mpr (unitPart_pos K u w')) hne
    have hle : (unitPart K u w)⁻¹ ≤ ∑ w' : InfinitePlace K, (unitPart K u w')⁻¹ :=
      Finset.single_le_sum (fun w' _ => le_of_lt (inv_pos.mpr (unitPart_pos K u w')))
        (Finset.mem_univ w)
    have hone : (1 : ℝ) ≤ (∑ w' : InfinitePlace K, (unitPart K u w')⁻¹) * unitPart K u w := by
      have h := mul_le_mul_of_nonneg_right hle ha.le
      rwa [inv_mul_cancel₀ ha.ne'] at h
    rw [inv_eq_one_div, div_le_iff₀ hS]
    linarith [hone, mul_comm (∑ w' : InfinitePlace K, (unitPart K u w')⁻¹) (unitPart K u w)]

/-- The summand of `rayTheta` is summable in absolute value at every positive norm. -/
private theorem summable_rayThetaSummand (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    Summable fun x : rayLat K 𝔞 =>
      ‖uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
        * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
            placeParam K (t, u) w * (w (x : K)) ^ 2) : ℝ) : ℂ)‖ := by
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower 𝔞
  obtain ⟨cK, hcK, hu⟩ := exists_unitPart_pos_le u
  have hs : (0 : ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hb : ∀ x : K, ‖uWeight K 𝔣 χ S 𝔞 x‖ ≤ 1 := norm_uWeight_le_one h𝔣
  set μ : ℝ := π * rayScale K 𝔣 𝔞 * cK * t / 2 with hμ
  have hμpos : 0 < μ := by rw [hμ]; positivity
  have hbnd : ∀ v : Fin (nK K) → ℤ,
      ‖thetaFamily K S 𝔞 (uWeight K 𝔣 χ S 𝔞) (rayScale K 𝔣 𝔞) t u v‖
        ≤ (1 + 1 / μ) ^ S.card * Real.exp (-(μ * latQ K 𝔞 v)) := by
    intro v
    have h := norm_thetaFamily_le (S := S) (I := 𝔞) (wt := uWeight K 𝔣 χ S 𝔞)
      (b := 1) hb zero_le_one hs hcK hu ht v
    rw [← hμ] at h
    simpa using h
  have hsum : Summable fun v : Fin (nK K) → ℤ =>
      ‖thetaFamily K S 𝔞 (uWeight K 𝔣 χ S 𝔞) (rayScale K 𝔣 𝔞) t u v‖ := by
    refine Summable.of_nonneg_of_le (fun v => norm_nonneg _) hbnd ?_
    exact (summable_exp_latQ (I := 𝔞) hμpos hlam hQ).mul_left ((1 + 1 / μ) ^ S.card)
  have hcomp : Summable ((fun x : rayLat K 𝔞 =>
      ‖uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
        * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
            placeParam K (t, u) w * (w (x : K)) ^ 2) : ℝ) : ℂ)‖) ∘ (latEquiv K 𝔞).symm) :=
    hsum.congr fun v => rfl
  exact ((latEquiv K 𝔞).symm.summable_iff (f := fun x : rayLat K 𝔞 =>
      ‖uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
        * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
            placeParam K (t, u) w * (w (x : K)) ^ 2) : ℝ) : ℂ)‖)).mp hcomp

/-- **The coset decomposition of the θ-series.** The lattice `𝔞` splits into the translates
`x₀·α + 𝔣𝔞`, one for each class `α` of `𝓞 K ⧸ 𝔣` (`cosetIndexEquiv`), and on each translate the
χ-weight is the single value `uWeight (genPoint a)` (`uWeight_add_mem`): the series becomes a finite
sum of shifted lattice Gaussian sums over `raySub = 𝔣𝔞`. -/
private theorem rayTheta_eq_tsum_coset (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤) (hS : IsParity K 𝔣 χ S)
    {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    rayTheta K 𝔣 χ S 𝔞 t u
      = ∑' a : 𝓞 K ⧸ 𝔣, ∑' m : raySub K 𝔣 𝔞,
          uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
            * rayPolyWeight K S ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (m : K))
            * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (t, u) w
                * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (m : K))) ^ 2) : ℝ) : ℂ) := by
  classical
  set g : rayLat K 𝔞 → ℂ := fun x =>
    uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
      * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
          placeParam K (t, u) w * (w (x : K)) ^ 2) : ℝ) : ℂ) with hg
  have hgsum : Summable g := (summable_rayThetaSummand h𝔣 ht u).of_norm
  have hpart := tsum_partition_quotient (raySub K 𝔣 𝔞) (f := g) hgsum
  calc rayTheta K 𝔣 χ S 𝔞 t u
      = ∑' x : rayLat K 𝔞, g x := by rw [hg]; rfl
    _ = ∑' c : rayLat K 𝔞 ⧸ raySub K 𝔣 𝔞,
          ∑' v : (QuotientAddGroup.mk ⁻¹' {c} : Set (rayLat K 𝔞)), g v := hpart
    _ = ∑' a : 𝓞 K ⧸ 𝔣,
          ∑' v : (QuotientAddGroup.mk ⁻¹'
            {QuotientAddGroup.mk (genPoint K 𝔣 χ 𝔞 hx₀ a)} : Set (rayLat K 𝔞)), g v := by
        rw [← Equiv.tsum_eq (cosetIndexEquiv K 𝔣 χ 𝔞 h𝔣 hx₀)
          (fun c => ∑' v : (QuotientAddGroup.mk ⁻¹' {c} : Set (rayLat K 𝔞)), g v)]
        exact tsum_congr fun a => rfl
    _ = ∑' a : 𝓞 K ⧸ 𝔣, ∑' m : raySub K 𝔣 𝔞,
          g ((m : rayLat K 𝔞) + genPoint K 𝔣 χ 𝔞 hx₀ a) :=
        tsum_congr fun a => tsum_fiber_eq_tsum_translate (raySub K 𝔣 𝔞)
          (QuotientAddGroup.mk (genPoint K 𝔣 χ 𝔞 hx₀ a)) (genPoint K 𝔣 χ 𝔞 hx₀ a) rfl
    _ = ∑' a : 𝓞 K ⧸ 𝔣, ∑' m : raySub K 𝔣 𝔞,
          uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
            * rayPolyWeight K S ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (m : K))
            * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (t, u) w
                * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (m : K))) ^ 2) : ℝ) : ℂ) := by
        refine tsum_congr fun a => tsum_congr fun m => ?_
        have hgp : (genPoint K 𝔣 χ 𝔞 hx₀ a : K) = x₀ * ((Quotient.out a : 𝓞 K) : K) := rfl
        have hcoe : (((m : rayLat K 𝔞) + genPoint K 𝔣 χ 𝔞 hx₀ a : rayLat K 𝔞) : K)
            = x₀ * ((Quotient.out a : 𝓞 K) : K) + (m : K) := by
          rw [Submodule.coe_add, hgp]
          ring
        have hmem : (m : K)
            ∈ ((𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K)) :=
          (mem_raySub (K := K) (𝔣 := 𝔣) (𝔞 := 𝔞)).mp m.2
        simp only [hg]
        rw [hcoe, hgp,
          uWeight_add_mem (K := K) (𝔣 := 𝔣) (χ := χ) (S := S) (𝔞 := 𝔞)
            h𝔣 h𝔣' hS hx₀ (Quotient.out a) hmem]

/-- The polynomial weight at the origin vanishes unless `S` is empty, so the polar term of the
inversion is automatically zero in the parity-carrying case. -/
private theorem rayPolyWeight_zero_of_nonempty (hS : S.Nonempty) :
    rayPolyWeight K S (0 : K) = 0 := by
  obtain ⟨v, hv⟩ := hS
  unfold rayPolyWeight
  exact Finset.prod_eq_zero hv (by simp)

/-- **The polar term of the dual series.** Its value at `z = 0` is exactly the product
`rayPolyWeight K S 0 * gaussSummand K 𝔣 χ S h𝔣 0` whose vanishing is the hypothesis `hpol`: the
Gaussian and the Gauss layer are `1` at the origin, and the polynomial weight is `rayPolyWeight S 0`. -/
private theorem rayDualTheta_zeroSummand (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) (t : ℝ) (u : logSpace K) :
    gaussSummand K 𝔣 χ S h𝔣 (x₀ * (0 : K)) * rayPolyWeight K S (0 : K)
        * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2 * placeParam K (t, u) w
            * (w (0 : K)) ^ 2) : ℝ) : ℂ)
      = rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) := by
  simp [mul_comm]

/-- **The polar term vanishes when `S` is nonempty**, so the hypothesis `hpol` of the inversion is
free in the parity-carrying case. -/
private theorem polarTerm_eq_zero_of_nonempty (h𝔣 : 𝔣 ≠ ⊥) (hS : S.Nonempty) :
    rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) = 0 := by
  rw [rayPolyWeight_zero_of_nonempty hS, zero_mul]

/-- The modulus-lattice `𝔣𝔞` inside `𝔞` is exactly the ideal `rayModIdeal = 𝔣𝔞`: the subgroup of the
coset partition is the ideal lattice of the modulus multiple, so the translates of the θ-series are
θ-series of that ideal. -/
private noncomputable def raySubEquivRayModIdeal (h𝔣 : 𝔣 ≠ ⊥) :
    ↥(raySub K 𝔣 𝔞) ≃ ↥((rayModIdeal K 𝔣 𝔞 h𝔣 : FractionalIdeal (𝓞 K)⁰ K)) where
  toFun m := ⟨(m : K), by
    have hm := (mem_raySub (K := K) (𝔣 := 𝔣) (𝔞 := 𝔞)).mp m.2
    rwa [coe_rayModIdeal]⟩
  invFun z := ⟨⟨(z : K), by
    have hz : (z : K) ∈ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
      simpa only [coe_rayModIdeal] using z.2
    have hle : (𝔣 : FractionalIdeal (𝓞 K)⁰ K) * (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
        ≤ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.mul_le]
      intro i hi j hj
      obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hi
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ a hj
    exact hle hz⟩, (mem_raySub (K := K) (𝔣 := 𝔣) (𝔞 := 𝔞)).mpr (by
      simpa only [coe_rayModIdeal] using z.2)⟩
  left_inv m := Subtype.ext (Subtype.ext rfl)
  right_inv z := Subtype.ext rfl

/-- **The coset decomposition on the ideal `𝔣𝔞`.** Same content as `rayTheta_eq_tsum_coset`, with the
inner sums indexed by the ideal `rayModIdeal = 𝔣𝔞` itself, i.e. by the lattice whose Gram matrix and
trace dual are the ones `PoissonLaw` consumes. -/
private theorem rayTheta_eq_tsum_coset_ideal (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤)
    (hS : IsParity K 𝔣 χ S) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) {t : ℝ} (ht : 0 < t)
    (u : logSpace K) :
    rayTheta K 𝔣 χ S 𝔞 t u
      = ∑' a : 𝓞 K ⧸ 𝔣,
          ∑' z : ↥((rayModIdeal K 𝔣 𝔞 h𝔣 : FractionalIdeal (𝓞 K)⁰ K)),
          uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
            * rayPolyWeight K S ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))
            * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (t, u) w
                * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2) : ℝ) : ℂ) := by
  classical
  rw [rayTheta_eq_tsum_coset h𝔣 h𝔣' hS hx₀ ht u]
  refine tsum_congr fun a => ?_
  have hsplit := Equiv.tsum_eq (raySubEquivRayModIdeal (K := K) (𝔣 := 𝔣) (𝔞 := 𝔞) h𝔣)
    (fun z : ↥((rayModIdeal K 𝔣 𝔞 h𝔣 : FractionalIdeal (𝓞 K)⁰ K)) =>
      uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
        * rayPolyWeight K S ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))
        * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (t, u) w
            * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2) : ℝ) : ℂ))
  exact (tsum_congr fun m => rfl).trans hsplit

end InversionCoset

/-- **The `hpol`-conditional inversion from the unconditional one.** Rewriting the polar product
`rayPolyWeight K S 0 * gaussSummand K 𝔣 χ S h𝔣 0` to `0` drops the extra `+`-conjunct of
`thetaInversionWithPole` and leaves `ThetaInversion`. -/
private theorem thetaInversion_of_gen (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K} {ε₀ : ℂ}
    (h : thetaInversionWithPole K 𝔣 χ S 𝔞 h𝔣 x₀ ε₀)
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) = 0) :
    ThetaInversion K 𝔣 χ S 𝔞 h𝔣 x₀ ε₀ := by
  intro t ht u
  rw [h t ht u, hpol, mul_zero, add_zero]

/-- The same, at the level of the existential constant. -/
private theorem exists_thetaInversion_of_gen (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K}
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) = 0)
    (h : ∃ ε₀ : ℂ, ε₀ ≠ 0 ∧ thetaInversionWithPole K 𝔣 χ S 𝔞 h𝔣 x₀ ε₀) :
    ∃ ε₀ : ℂ, ε₀ ≠ 0 ∧ ThetaInversion K 𝔣 χ S 𝔞 h𝔣 x₀ ε₀ := by
  obtain ⟨ε₀, hε₀, hG⟩ := h
  exact ⟨ε₀, hε₀, thetaInversion_of_gen K 𝔣 χ S 𝔞 h𝔣 hG hpol⟩

/-- **The constant of the pointwise inversion**: `uWeight x₀ · (-i)^{|S|} · c^{-(nK/2+|S|)} ·
covol(𝔣𝔞)^{-1}`. This is the pin's `rayInversionConstant` (whose `gaussFT c 0` is `c^{-nK/2}`) written in
the `(t, u)` coordinates of the port, where the polynomial Gaussian transform contributes
`∏_{v∈S} (1 / λ_v) = ∏_{v∈S} (t · unitPart u v / c)` and the parity weight supplies the remaining
`∏_{v∈S} √(t · unitPart u v)`. -/
noncomputable def rayInversionConstant (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) : ℂ :=
  uWeight K 𝔣 χ S 𝔞 x₀ * (-Complex.I) ^ S.card
    * (↑((1 / (rayScale K 𝔣 𝔞)) ^ ((nK K : ℝ) / 2) * (1 / (rayScale K 𝔣 𝔞)) ^ S.card
        * (ZLattice.covolume (mixedEmbedding.idealLattice K (rayModIdeal K 𝔣 𝔞 h𝔣)) : ℝ)⁻¹) : ℂ)

/-- `rayInversionConstant` is the product of four nonzero factors, so the root number of a coprime
generator is nonzero. -/
private theorem rayInvConst_ne_zero (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K}
    (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) : rayInversionConstant K 𝔣 χ S 𝔞 h𝔣 x₀ ≠ 0 := by
  have hc : (0 : ℝ) < 1 / (rayScale K 𝔣 𝔞) := by
    have := rayScale_pos K 𝔣 𝔞 h𝔣
    positivity
  have hcov : (0 : ℝ) < ZLattice.covolume
      (mixedEmbedding.idealLattice K (rayModIdeal K 𝔣 𝔞 h𝔣)) :=
    ZLattice.covolume_pos (mixedEmbedding.idealLattice K (rayModIdeal K 𝔣 𝔞 h𝔣))
      MeasureTheory.volume
  have hfac : (↑((1 / (rayScale K 𝔣 𝔞)) ^ ((nK K : ℝ) / 2)
        * (1 / (rayScale K 𝔣 𝔞)) ^ S.card
        * (ZLattice.covolume (mixedEmbedding.idealLattice K (rayModIdeal K 𝔣 𝔞 h𝔣)) : ℝ)⁻¹) : ℂ)
      ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hc _) (pow_pos hc _)) (inv_pos.mpr hcov)))
  unfold rayInversionConstant
  exact mul_ne_zero
    (mul_ne_zero (uWeight_ne_zero K 𝔣 χ S 𝔞 hx₀)
      (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))) hfac

/-- One summand of the **unclipped** dual θ-series: the Gauss layer `gaussSummand (x₀ z)`, the
polynomial weight `rayPolyWeight z`, and the Gaussian of the dual lattice at `(t, u)`. `rayDualTheta`
is this series restricted to `z ≠ 0`; Poisson summation produces it with the `z = 0` term kept. -/
noncomputable def rayDualSummand (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) (t : ℝ) (u : logSpace K)
    (z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣)) : ℂ :=
  gaussSummand K 𝔣 χ S h𝔣 (x₀ * (z : K)) * rayPolyWeight K S (z : K)
    * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K,
        (mult w : ℝ) ^ 2 * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ)

/-- **The unclipped dual series is summable in absolute value.** The Gauss layer is bounded
(`exists_gaussSummand_bound`), the polynomial weight is absorbed by the Gaussian, and the Gaussian
of `rayDualIdeal` decays along the lattice (`summable_exp_latQ`). -/
private theorem summable_norm_rayDualSummand (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) {t : ℝ} (ht : 0 < t)
    (u : logSpace K) :
    Summable fun z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) =>
      ‖rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z‖ := by
  classical
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower (rayDualIdeal K 𝔣 𝔞 h𝔣)
  obtain ⟨cK, hcK, hu⟩ := exists_unitPart_pos_le u
  obtain ⟨b, hb0, hb⟩ := exists_gaussSummand_bound (S := S) h𝔣
  have hs : (0 : ℝ) < (rayScale K 𝔣 𝔞)⁻¹ := inv_pos.mpr (rayScale_pos K 𝔣 𝔞 h𝔣)
  have hwtb : ∀ x : K, ‖gaussSummand K 𝔣 χ S h𝔣 (x₀ * x)‖ ≤ b := fun x => hb (x₀ * x)
  have hbnd : ∀ v : Fin (nK K) → ℤ,
      ‖rayDualFamily K S (rayDualIdeal K 𝔣 𝔞 h𝔣) (fun x : K => gaussSummand K 𝔣 χ S h𝔣 (x₀ * x))
          ((rayScale K 𝔣 𝔞)⁻¹) t u v‖
        ≤ b * (1 + 1 / (π * (rayScale K 𝔣 𝔞)⁻¹ * cK * t / 2)) ^ S.card
            * Real.exp (-(π * (rayScale K 𝔣 𝔞)⁻¹ * cK * t / 2
                * latQ K (rayDualIdeal K 𝔣 𝔞 h𝔣) v)) :=
    fun v => by
      have h := norm_rayDualFamily_le (S := S) (I := rayDualIdeal K 𝔣 𝔞 h𝔣)
        (wt := fun x : K => gaussSummand K 𝔣 χ S h𝔣 (x₀ * x)) (b := b)
        hwtb hb0 hs hcK hu ht v
      simpa only [neg_mul] using h
  have hsum : Summable fun v : Fin (nK K) → ℤ =>
      ‖rayDualFamily K S (rayDualIdeal K 𝔣 𝔞 h𝔣) (fun x : K => gaussSummand K 𝔣 χ S h𝔣 (x₀ * x))
          ((rayScale K 𝔣 𝔞)⁻¹) t u v‖ := by
    refine Summable.of_nonneg_of_le (fun v => norm_nonneg _) hbnd ?_
    exact (summable_exp_latQ (I := rayDualIdeal K 𝔣 𝔞 h𝔣)
      (by positivity : (0:ℝ) < π * (rayScale K 𝔣 𝔞)⁻¹ * cK * t / 2) hlam hQ).mul_left
      (b * (1 + 1 / (π * (rayScale K 𝔣 𝔞)⁻¹ * cK * t / 2)) ^ S.card)
  have hcomp : Summable ((fun z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) =>
      ‖rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z‖) ∘ (latEquiv K (rayDualIdeal K 𝔣 𝔞 h𝔣)).symm) :=
    hsum.congr fun v => rfl
  exact ((latEquiv K (rayDualIdeal K 𝔣 𝔞 h𝔣)).symm.summable_iff
    (f := fun z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) =>
      ‖rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z‖)).mp hcomp

/-- The scale of the pointwise inversion: `∏_w y_w^{mult w} · covol(𝔣𝔞)²` at the reciprocal
parameter `y_w = rayScale · placeParam (1/t, -u) w`. Its inverse square root is the inversion's
constant. -/
private noncomputable def rayPoissonScale (h𝔣 : 𝔣 ≠ ⊥) (t : ℝ) (u : logSpace K) : ℝ :=
  (∏ w : InfinitePlace K, (rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w) ^ mult w)
    * (ZLattice.covolume (mixedEmbedding.idealLattice K (rayModIdeal K 𝔣 𝔞 h𝔣))) ^ 2

/-- The constant of the pointwise inversion: the inverse square root of `rayPoissonScale`. -/
private noncomputable def rayPoissonConst (h𝔣 : 𝔣 ≠ ⊥) (t : ℝ) (u : logSpace K) : ℂ :=
  ((rayPoissonScale K 𝔣 𝔞 h𝔣 t u) ^ (-(1 / 2) : ℝ) : ℝ)

/-- The polynomial phase of the pointwise inversion: `∏_{v∈S} (-i)/y_v` at the reciprocal parameter,
the transform of the parity weight `∏_{v∈S} x_v`. -/
private noncomputable def rayPoissonPhase (t : ℝ) (u : logSpace K) : ℂ :=
  ∏ v ∈ S, (-(Complex.I) / (((rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) v.1 : ℝ)) : ℂ))

/-- The dual exponent at the reciprocal parameter is the one of `rayDualSummand`: the reciprocal place
parameter contributes `rayScale⁻¹ placeParam (t,u)`, so the trace-dual Gaussian is the primal scale's
inverse times the place parameters of the direct point. -/
private theorem rayDualExponent_eq (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t) (u : logSpace K) (x : K) :
    π * (∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
        * ((rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w))⁻¹ * (w x) ^ 2)
      = (π * (rayScale K 𝔣 𝔞)⁻¹) * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
          * placeParam K (t, u) w * (w x) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [placeParam_one_div_neg K t u w]
  have hc : (0:ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hq : (0:ℝ) < placeParam K (t, u) w := placeParam_pos K (p := (t, u)) ht w
  field_simp

/-- The scale of the inversion, evaluated: the `mult` product is `rayScale^{nK} t^{-nK}` because
`∏_w placeParam (1/t,-u)_w^{mult w} = t^{-nK}`. -/
private theorem rayPoissonScale_eq (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    rayPoissonScale K 𝔣 𝔞 h𝔣 t u
      = (rayScale K 𝔣 𝔞) ^ nK K * (1 / t) ^ nK K
        * (ZLattice.covolume (mixedEmbedding.idealLattice K (rayModIdeal K 𝔣 𝔞 h𝔣))) ^ 2 := by
  rw [rayPoissonScale]
  congr 1
  rw [show (∏ w : InfinitePlace K, (rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w) ^ mult w)
        = ∏ w : InfinitePlace K,
            ((rayScale K 𝔣 𝔞) ^ mult w * placeParam K (1 / t, -u) w ^ mult w)
      from Finset.prod_congr rfl fun w _ => mul_pow _ _ _,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    prod_placeParam_pow_mult (K := K) (by positivity : (0:ℝ) < 1 / t) (-u),
    show (∑ w : InfinitePlace K, mult w) = nK K from by rw [sum_mult_eq]]

/-- The phase of the inversion, evaluated: `y_v^{-1} = placeParam (t,u)_v` at the places of `S`, so the
phase is `(-i)^{|S|} rayScale^{-|S|} ∏_{v∈S} placeParam (t,u)_v`. -/
private theorem rayPhaseScale_eq (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    (∏ v ∈ S, (rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) v.1 : ℝ))⁻¹
      = (1 / rayScale K 𝔣 𝔞) ^ S.card * ∏ v ∈ S, placeParam K (t, u) v.1 := by
  have hc : (0:ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  rw [← Finset.prod_inv_distrib]
  rw [show (∏ v ∈ S, ((rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) v.1 : ℝ))⁻¹)
        = ∏ v ∈ S, ((1 / rayScale K 𝔣 𝔞) * placeParam K (t, u) v.1) from
      Finset.prod_congr rfl fun v _ => by
        have hq : placeParam K (t, u) v.1 ≠ 0 :=
          (placeParam_pos K (p := (t, u)) ht v.1).ne'
        rw [placeParam_one_div_neg K t u v.1]
        field_simp
    , Finset.prod_mul_distrib, Finset.prod_const]

/-- The inversion's own constant, evaluated: `rayPoissonConst` is `rayScale^{-nK/2} t^{nK/2}` times the
inverse covolume of `𝔣𝔞`. -/
private theorem rayPoissonConst_eq (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    rayPoissonConst K 𝔣 𝔞 h𝔣 t u
      = (((1 / rayScale K 𝔣 𝔞) ^ ((nK K : ℝ) / 2) * t ^ ((nK K : ℝ) / 2)
          * (ZLattice.covolume (mixedEmbedding.idealLattice K
              (rayModIdeal K 𝔣 𝔞 h𝔣)))⁻¹ : ℝ) : ℂ) := by
  have hc : (0:ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hcv : (0:ℝ) < ZLattice.covolume (mixedEmbedding.idealLattice K
    (rayModIdeal K 𝔣 𝔞 h𝔣)) := ZLattice.covolume_pos _ _
  have hcS : ((rayScale K 𝔣 𝔞) ^ nK K : ℝ) ^ (-(1 / 2) : ℝ)
      = (1 / rayScale K 𝔣 𝔞) ^ ((nK K : ℝ) / 2) := by
    rw [← Real.rpow_natCast (rayScale K 𝔣 𝔞) (nK K), ← Real.rpow_mul hc.le,
      show (nK K : ℝ) * (-(1 / 2)) = -((nK K : ℝ) / 2) by ring, Real.rpow_neg hc.le, one_div,
      ← Real.inv_rpow hc.le]
  have htS : (((1 / t : ℝ)) ^ nK K) ^ (-(1 / 2) : ℝ) = t ^ ((nK K : ℝ) / 2) := by
    rw [← Real.rpow_natCast (1 / t) (nK K), ← Real.rpow_mul (by positivity),
      show (nK K : ℝ) * (-(1 / 2)) = -((nK K : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      one_div, Real.inv_rpow (le_of_lt ht), inv_inv]
  have hcvS : (((ZLattice.covolume (mixedEmbedding.idealLattice K
      (rayModIdeal K 𝔣 𝔞 h𝔣))) ^ 2 : ℝ)) ^ (-(1 / 2) : ℝ)
      = (ZLattice.covolume (mixedEmbedding.idealLattice K (rayModIdeal K 𝔣 𝔞 h𝔣)))⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hcv.le,
      show (((2:ℕ) : ℝ) * (-(1 / 2))) = -1 by norm_num, Real.rpow_neg_one]
  rw [rayPoissonConst, rayPoissonScale_eq (K := K) (𝔣 := 𝔣) (𝔞 := 𝔞) h𝔣 ht u,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hcS, htS, hcvS]

/-- The inversion's phase, evaluated: `(-i)^{|S|}` times `rayScale^{-|S|} ∏_{v∈S} placeParam (t,u)_v`. -/
private theorem rayPoissonPhase_eq (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    rayPoissonPhase K 𝔣 S 𝔞 t u
      = (-(Complex.I)) ^ S.card
        * (((1 / rayScale K 𝔣 𝔞) ^ S.card * ∏ v ∈ S, placeParam K (t, u) v.1 : ℝ) : ℂ) := by
  rw [rayPoissonPhase, Finset.prod_div_distrib, Finset.prod_const, ← Complex.ofReal_prod,
    div_eq_mul_inv, ← Complex.ofReal_inv, rayPhaseScale_eq (K := K) (𝔣 := 𝔣) (S := S) (𝔞 := 𝔞) h𝔣 ht u]

/-- **The Poisson constant is the ray constant times the archimedean factor**: at the reciprocal
parameter, `(∏_w y_w^{mult w} · covol²)^{-1/2} ∏_{v∈S}(-i)/y_v` is `rayInversionConstant` times the norm power
`t^{nK/2}` and the parity weight `∏_{v∈S} placeParam (t,u)_v`. -/
private theorem rayInvConst_mul_eq (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K} {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    uWeight K 𝔣 χ S 𝔞 x₀ * rayPoissonConst K 𝔣 𝔞 h𝔣 t u * rayPoissonPhase K 𝔣 S 𝔞 t u
      = rayInversionConstant K 𝔣 χ S 𝔞 h𝔣 x₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
        * (∏ v ∈ S, ((placeParam K (t, u) v.1 : ℝ) : ℂ)) := by
  rw [rayPoissonConst_eq (K := K) (𝔣 := 𝔣) (𝔞 := 𝔞) h𝔣 ht u,
    rayPoissonPhase_eq (K := K) (𝔣 := 𝔣) (S := S) (𝔞 := 𝔞) h𝔣 ht u, rayInversionConstant]
  push_cast
  rw [show (((t : ℝ) ^ ((nK K : ℝ) / 2) : ℝ) : ℂ) = (t : ℂ) ^ ((nK K : ℂ) / 2) from by
    rw [Complex.ofReal_cpow (le_of_lt ht)]
    congr 1
    push_cast
    ring]
  ring

/-- The dual Gaussian series with the polynomial weight is summable. Each factor `v z` is absorbed
by half of the Gaussian `r e^{-λ r²} ≤ (λ e)^{-1/2}`, which leaves a Gaussian of the trace dual and is
summable along its lattice. -/
private theorem summable_norm_rayPolyWeight_dualGauss (h𝔣 : 𝔣 ≠ ⊥) {t : ℝ} (ht : 0 < t)
    (u : logSpace K) :
    Summable fun z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) =>
      ‖rayPolyWeight K S (z : K)
        * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
            * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ)‖ := by
  classical
  have hc : (0:ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  obtain ⟨cK, hcK, hu⟩ := exists_unitPart_pos_le (K := K) u
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower (K := K) (rayDualIdeal K 𝔣 𝔞 h𝔣)
  have hβ : (0:ℝ) < π * (rayScale K 𝔣 𝔞)⁻¹ * cK * t / 2 := by positivity
  have hbd : ∀ v : Fin (nK K) → ℤ,
      ‖rayDualFamily K S (rayDualIdeal K 𝔣 𝔞 h𝔣) (fun _ => (1:ℂ)) (rayScale K 𝔣 𝔞)⁻¹ t u v‖
        ≤ 1 * (1 + 1 / (π * (rayScale K 𝔣 𝔞)⁻¹ * cK * t / 2)) ^ S.card
            * Real.exp (-(π * (rayScale K 𝔣 𝔞)⁻¹ * cK * t / 2)
                * latQ K (rayDualIdeal K 𝔣 𝔞 h𝔣) v) := fun v =>
    norm_rayDualFamily_le (S := S) (I := rayDualIdeal K 𝔣 𝔞 h𝔣) (wt := fun _ => (1:ℂ))
      (b := 1) (fun _ => by simp) zero_le_one (inv_pos.mpr hc) hcK hu ht v
  have hsum : Summable fun v : Fin (nK K) → ℤ =>
      ‖rayDualFamily K S (rayDualIdeal K 𝔣 𝔞 h𝔣) (fun _ => (1:ℂ)) (rayScale K 𝔣 𝔞)⁻¹ t u v‖ := by
    refine Summable.of_nonneg_of_le (fun v => norm_nonneg _) hbd ?_
    simpa only [one_mul, neg_mul] using (summable_exp_latQ (K := K) (I := rayDualIdeal K 𝔣 𝔞 h𝔣)
      hβ hlam hQ).mul_left ((1 + 1 / (π * (rayScale K 𝔣 𝔞)⁻¹ * cK * t / 2)) ^ S.card)
  have hkey : ∀ v : Fin (nK K) → ℤ,
      ‖rayDualFamily K S (rayDualIdeal K 𝔣 𝔞 h𝔣) (fun _ => (1:ℂ)) (rayScale K 𝔣 𝔞)⁻¹ t u v‖
      = ‖rayPolyWeight K S
            ((((latEquiv K (rayDualIdeal K 𝔣 𝔞 h𝔣)).symm v
              : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣)) : K))
        * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
            * placeParam K (t, u) w
            * (w ((((latEquiv K (rayDualIdeal K 𝔣 𝔞 h𝔣)).symm v
              : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣)) : K))) ^ 2) : ℝ) : ℂ)‖ := by
    intro v
    simp only [rayDualFamily, one_mul]
  exact ((latEquiv K (rayDualIdeal K 𝔣 𝔞 h𝔣)).symm.summable_iff
    (f := fun z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) =>
      ‖rayPolyWeight K S (z : K)
        * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
            * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ)‖))
    |>.mp (hsum.congr fun v => hkey v)

/-- **The per-coset Poisson identity.** For one coset representative, the lattice sum over `𝔣𝔞` of the
parity polynomial times the Gaussian at the reciprocal parameter `(1/t, -u)` is the inversion's
constant and phase times the trace-dual sum carrying the character `addChar (genPoint a * z)`. This is
`multiIdealTheta_translate_poly` at `y w = rayScale · placeParam (1/t, -u) w`, read in the port's
place coordinates (`normAtPlace_apply`) and its polynomial weight (`rayPolyWeight`). -/
private theorem rayTheta_coset_eq (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K}
    (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) {t : ℝ} (ht : 0 < t) (u : logSpace K)
    (a : 𝓞 K ⧸ 𝔣) :
    ∑' z : rayLat K (rayModIdeal K 𝔣 𝔞 h𝔣),
        rayPolyWeight K S ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))
          * cexp ((-(π * rayScale K 𝔣 𝔞
              * ∑ w : InfinitePlace K, placeParam K (1 / t, -u) w
                * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2) : ℝ) : ℂ)
      = rayPoissonConst K 𝔣 𝔞 h𝔣 t u * rayPoissonPhase K 𝔣 S 𝔞 t u
        * ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
            rayPolyWeight K S (z : K)
              * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                  * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ)
              * addChar K ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) * (z : K)) := by
  classical
  have ht' : (0:ℝ) < 1 / t := by positivity
  have hy : ∀ w : InfinitePlace K, 0 < rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w := fun w =>
    mul_pos (rayScale_pos K 𝔣 𝔞 h𝔣) (placeParam_pos K (p := (1 / t, -u)) ht' w)
  have hmain := multiIdealTheta_translate_poly K (I := rayModIdeal K 𝔣 𝔞 h𝔣)
    (y := fun w => rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w) hy
    (genPoint K 𝔣 χ 𝔞 hx₀ a : K) S
  have hdual : ∀ z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
      π * (∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
          * ((rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w))⁻¹
          * normAtPlace w (mixedEmbedding K (z : K)) ^ 2)
        = (π * (rayScale K 𝔣 𝔞)⁻¹) * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
          * placeParam K (t, u) w * (w (z : K)) ^ 2 := fun z => by
    rw [show π * (∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
          * ((rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w))⁻¹
          * normAtPlace w (mixedEmbedding K (z : K)) ^ 2)
        = π * (∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
          * ((rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w))⁻¹ * (w (z : K)) ^ 2) from by
      congr 1
      exact Finset.sum_congr rfl fun w _ => by rw [normAtPlace_apply]]
    exact rayDualExponent_eq (K := K) (𝔣 := 𝔣) (𝔞 := 𝔞) h𝔣 ht u (z : K)
  refine (tsum_congr fun z => ?_).trans (hmain.trans
    (congrArg₂ (· * ·) rfl (tsum_congr fun z => by rw [hdual z, rayPolyWeight, addChar])))
  have hsumexp : (rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (1 / t, -u) w
        * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2)
      = ∑ w : InfinitePlace K, (rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w)
        * normAtPlace w (mixedEmbedding K ((z : K) + (genPoint K 𝔣 χ 𝔞 hx₀ a : K))) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [add_comm ((genPoint K 𝔣 χ 𝔞 hx₀ a : K)), normAtPlace_apply]
    ring
  have hpiexp : (π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (1 / t, -u) w
        * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2)
      = π * ∑ w : InfinitePlace K, (rayScale K 𝔣 𝔞 * placeParam K (1 / t, -u) w)
        * normAtPlace w (mixedEmbedding K ((z : K) + (genPoint K 𝔣 χ 𝔞 hx₀ a : K))) ^ 2 := by
    rw [show (π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (1 / t, -u) w
          * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2)
        = π * (rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (1 / t, -u) w
          * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2) from by ring, hsumexp]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [rayPolyWeight, add_comm ((genPoint K 𝔣 χ 𝔞 hx₀ a : K))]
  · exact congrArg (fun r : ℝ => Complex.exp ((r : ℂ))) (congrArg Neg.neg hpiexp)

/-- **Shifted Poisson summation with the polynomial weight, evaluated.** At the reciprocal parameter
`(1/t, -u)` the θ-series of `𝔞` is `rayInversionConstant · t^{nK/2} · ∏_{v∈S} placeParam (t,u)_v` times the
dual θ-series: the coset partition of `𝔞` turns the series into a finite sum of shifted lattice
Gaussians, each inverted by `rayTheta_coset_eq`, and the finite Gauss layer
`∑_a chiFin a · addChar (out a · x₀ z)` *is* `gaussSummand (x₀ z)` by its definition. -/
private theorem rayTheta_poisson [Fintype (𝓞 K ⧸ 𝔣)] (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤)
    (hS : IsParity K 𝔣 χ S) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀)
    {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    rayTheta K 𝔣 χ S 𝔞 (1 / t) (-u)
      = rayInversionConstant K 𝔣 χ S 𝔞 h𝔣 x₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
        * (∏ v ∈ S, ((placeParam K (t, u) v.1 : ℝ) : ℂ))
        * ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣), rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z := by
  classical
  have ht' : (0 : ℝ) < 1 / t := by positivity
  have hnorm : Summable fun z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) =>
      ‖rayPolyWeight K S (z : K)
        * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
            * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ)‖ :=
    summable_norm_rayPolyWeight_dualGauss (K := K) (𝔣 := 𝔣) (S := S) (𝔞 := 𝔞) h𝔣 ht u
  have hsumm : ∀ a : 𝓞 K ⧸ 𝔣, Summable fun z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) =>
      uWeight K 𝔣 χ S 𝔞 x₀ * rayPoissonConst K 𝔣 𝔞 h𝔣 t u * rayPoissonPhase K 𝔣 S 𝔞 t u
        * (chiFin K 𝔣 χ S (Quotient.out a)
          * ((rayPolyWeight K S (z : K)
              * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                  * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
            * addChar K ((Quotient.out a : 𝓞 K) * (x₀ * (z : K))))) := by
    intro a
    have hnorm_a : Summable fun z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) =>
        ‖(rayPolyWeight K S (z : K)
          * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
              * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
          * addChar K ((Quotient.out a : 𝓞 K) * (x₀ * (z : K)))‖ :=
      hnorm.congr fun z => by simp only [norm_mul, norm_addChar_eq_one, mul_one]
    exact (hnorm_a.of_norm.mul_left (chiFin K 𝔣 χ S (Quotient.out a))).mul_left
      (uWeight K 𝔣 χ S 𝔞 x₀ * rayPoissonConst K 𝔣 𝔞 h𝔣 t u * rayPoissonPhase K 𝔣 S 𝔞 t u)
  have hgauss : ∀ z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
      (∑ a : 𝓞 K ⧸ 𝔣, chiFin K 𝔣 χ S (Quotient.out a)
          * addChar K ((Quotient.out a : 𝓞 K) * (x₀ * (z : K))))
        = gaussSummand K 𝔣 χ S h𝔣 (x₀ * (z : K)) := fun z => by
    rw [gaussSummand]
    have huniv : (Finset.univ : Finset (𝓞 K ⧸ 𝔣))
        = @Finset.univ (𝓞 K ⧸ 𝔣) (Fintype.ofFinite (𝓞 K ⧸ 𝔣)) := by
      ext x
      simp
    rw [huniv]
  calc rayTheta K 𝔣 χ S 𝔞 (1 / t) (-u)
      = ∑' a : 𝓞 K ⧸ 𝔣, ∑' z : rayLat K (rayModIdeal K 𝔣 𝔞 h𝔣),
          uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
            * rayPolyWeight K S ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))
            * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (1 / t, -u) w
                * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2) : ℝ) : ℂ) :=
        rayTheta_eq_tsum_coset_ideal (K := K) (𝔣 := 𝔣) (χ := χ) (S := S) (𝔞 := 𝔞)
          h𝔣 h𝔣' hS hx₀ ht' (-u)
    _ = ∑' a : 𝓞 K ⧸ 𝔣, uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
          * ((rayPoissonConst K 𝔣 𝔞 h𝔣 t u * rayPoissonPhase K 𝔣 S 𝔞 t u)
            * ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
                (rayPolyWeight K S (z : K)
                  * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                      * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
                * addChar K ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) * (z : K))) := by
        refine tsum_congr fun a => ?_
        have hfac : (∑' z : rayLat K (rayModIdeal K 𝔣 𝔞 h𝔣),
            uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
              * rayPolyWeight K S ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))
              * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (1 / t, -u) w
                  * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2) : ℝ) : ℂ))
          = uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
            * ∑' z : rayLat K (rayModIdeal K 𝔣 𝔞 h𝔣),
                rayPolyWeight K S ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))
                  * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K, placeParam K (1 / t, -u) w
                      * (w ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) + (z : K))) ^ 2) : ℝ) : ℂ) := by
          simp only [mul_assoc]
          exact tsum_mul_left
        rw [hfac, rayTheta_coset_eq (K := K) (𝔣 := 𝔣) (χ := χ) (S := S) (𝔞 := 𝔞) h𝔣 hx₀ ht u a]
    _ = ∑' a : 𝓞 K ⧸ 𝔣, ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
          (uWeight K 𝔣 χ S 𝔞 x₀ * rayPoissonConst K 𝔣 𝔞 h𝔣 t u
              * rayPoissonPhase K 𝔣 S 𝔞 t u)
            * (chiFin K 𝔣 χ S (Quotient.out a)
              * ((rayPolyWeight K S (z : K)
                  * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                      * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
                * addChar K ((Quotient.out a : 𝓞 K) * (x₀ * (z : K))))) := by
        refine tsum_congr fun a => ?_
        have hpull : uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
              * ((rayPoissonConst K 𝔣 𝔞 h𝔣 t u * rayPoissonPhase K 𝔣 S 𝔞 t u)
                * ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
                    (rayPolyWeight K S (z : K)
                      * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                          * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
                    * addChar K ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) * (z : K)))
            = ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
                (uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
                  * (rayPoissonConst K 𝔣 𝔞 h𝔣 t u * rayPoissonPhase K 𝔣 S 𝔞 t u))
                  * ((rayPolyWeight K S (z : K)
                      * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                          * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
                    * addChar K ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) * (z : K))) := by
          rw [show (∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
                (uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
                  * (rayPoissonConst K 𝔣 𝔞 h𝔣 t u * rayPoissonPhase K 𝔣 S 𝔞 t u))
                  * ((rayPolyWeight K S (z : K)
                      * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                          * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
                    * addChar K ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) * (z : K))))
              = (uWeight K 𝔣 χ S 𝔞 (genPoint K 𝔣 χ 𝔞 hx₀ a : K)
                  * (rayPoissonConst K 𝔣 𝔞 h𝔣 t u * rayPoissonPhase K 𝔣 S 𝔞 t u))
                * ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
                    (rayPolyWeight K S (z : K)
                      * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                          * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
                    * addChar K ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) * (z : K)) from tsum_mul_left]
          ring
        refine hpull.trans (tsum_congr fun z => ?_)
        have hchar : addChar K ((genPoint K 𝔣 χ 𝔞 hx₀ a : K) * (z : K))
            = addChar K ((Quotient.out a : 𝓞 K) * (x₀ * (z : K))) := by
          congr 1
          show x₀ * ((Quotient.out a : 𝓞 K) : K) * (z : K)
              = ((Quotient.out a : 𝓞 K) : K) * (x₀ * (z : K))
          ring
        rw [hchar, uWeight_genPoint (K := K) (𝔣 := 𝔣) (χ := χ) (S := S) (𝔞 := 𝔞)
          h𝔣 h𝔣' hS hx₀ a]
        ring
    _ = ∑ a : 𝓞 K ⧸ 𝔣, ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
          (uWeight K 𝔣 χ S 𝔞 x₀ * rayPoissonConst K 𝔣 𝔞 h𝔣 t u
              * rayPoissonPhase K 𝔣 S 𝔞 t u)
            * (chiFin K 𝔣 χ S (Quotient.out a)
              * ((rayPolyWeight K S (z : K)
                  * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                      * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
                * addChar K ((Quotient.out a : 𝓞 K) * (x₀ * (z : K))))) :=
        tsum_fintype _
    _ = ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣), ∑ a : 𝓞 K ⧸ 𝔣,
          (uWeight K 𝔣 χ S 𝔞 x₀ * rayPoissonConst K 𝔣 𝔞 h𝔣 t u
              * rayPoissonPhase K 𝔣 S 𝔞 t u)
            * (chiFin K 𝔣 χ S (Quotient.out a)
              * ((rayPolyWeight K S (z : K)
                  * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                      * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
                * addChar K ((Quotient.out a : 𝓞 K) * (x₀ * (z : K))))) :=
        (Summable.tsum_finsetSum (s := Finset.univ) (fun a _ => hsumm a)).symm
    _ = ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
          (uWeight K 𝔣 χ S 𝔞 x₀ * rayPoissonConst K 𝔣 𝔞 h𝔣 t u
              * rayPoissonPhase K 𝔣 S 𝔞 t u)
            * ((rayPolyWeight K S (z : K)
                * cexp ((-(π * (rayScale K 𝔣 𝔞)⁻¹ * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
                    * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ))
              * ∑ a : 𝓞 K ⧸ 𝔣, chiFin K 𝔣 χ S (Quotient.out a)
                  * addChar K ((Quotient.out a : 𝓞 K) * (x₀ * (z : K)))) := by
        refine tsum_congr fun z => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
          (uWeight K 𝔣 χ S 𝔞 x₀ * rayPoissonConst K 𝔣 𝔞 h𝔣 t u
              * rayPoissonPhase K 𝔣 S 𝔞 t u)
            * rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z := by
        refine tsum_congr fun z => ?_
        rw [rayDualSummand, hgauss z]
        ring
    _ = rayInversionConstant K 𝔣 χ S 𝔞 h𝔣 x₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
          * (∏ v ∈ S, ((placeParam K (t, u) v.1 : ℝ) : ℂ))
          * ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣), rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z := by
        rw [tsum_mul_left,
          rayInvConst_mul_eq (K := K) (𝔣 := 𝔣) (χ := χ) (S := S) (𝔞 := 𝔞) h𝔣 ht u]

/-- **The dual series with its polar term**: keeping the `z = 0` summand of the unclipped dual
series adds back exactly `rayPolyWeight K S 0 * gaussSummand K 𝔣 χ S h𝔣 0`, the product that `hpol`
assumes to vanish. -/
theorem tsum_rayDualSummand_eq (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) {t : ℝ} (ht : 0 < t)
    (u : logSpace K) :
    ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣), rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z
      = rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u
        + rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) := by
  classical
  have hsum := (summable_norm_rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ ht u).of_norm
  have hsupp : Function.support (fun z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) =>
      if z = 0 then (0:ℂ) else rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z)
      ⊆ {z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) | (z : K) ≠ 0} := by
    intro z hz h0
    have hz0 : z = 0 := Subtype.ext (by simpa using h0)
    refine hz ?_
    show (if z = 0 then (0:ℂ) else rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z) = 0
    rw [if_pos hz0]
  have hzero : rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u (0 : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣))
      = rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) := by
    rw [rayDualSummand, Submodule.coe_zero, mul_zero]
    simp only [map_zero, pow_two, mul_zero, Finset.sum_const_zero, neg_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    exact mul_comm _ _
  have hdual : rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u
      = ∑' z : {z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) // (z : K) ≠ 0},
          rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z.1 := rfl
  have hsub := tsum_subtype_eq_of_support_subset hsupp
  calc ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣), rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z
      = rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u 0
          + ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
              (if z = 0 then (0:ℂ) else rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z) :=
        hsum.tsum_eq_add_tsum_ite _
    _ = rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K)
          + ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
              (if z = 0 then (0:ℂ) else rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z) := by
        rw [hzero]
    _ = rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K)
          + ∑' z : {z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣) // (z : K) ≠ 0},
              rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z.1 := by
        rw [← hsub]
        congr 1
        refine tsum_congr fun z => ?_
        have hz0 : ¬ (z.1 = 0) := fun h => z.2 (by rw [h]; exact Submodule.coe_zero)
        exact if_neg hz0
    _ = rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u
          + rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) := by
        rw [hdual, add_comm]

/-- **The pointwise coset–Poisson inversion with its polar term, unconditionally.** The pin proves
this as `rayFoldMellinIntegrand_inv_gen`; in the port's coordinates it is the statement that the
coset sum of shifted Gaussians over `𝔣𝔞` (*shifted* Poisson, with the polynomial weight
`rayPolyWeight` and the Gauss layer `chiFin`) evaluates to the dual θ-series. Unlike the pin's
version it carries no `hχ : χ ≠ 1`: the identity is a reindexing, and the nontriviality of `χ`
enters only through the nonvanishing of the Gauss sum at `z = 0`, which is not needed here. -/
theorem thetaInversionGen_holds [Fintype (𝓞 K ⧸ 𝔣)] (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤)
    (hS : IsParity K 𝔣 χ S) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    ∃ ε₀ : ℂ, ε₀ ≠ 0 ∧ thetaInversionWithPole K 𝔣 χ S 𝔞 h𝔣 x₀ ε₀ := by
  refine ⟨rayInversionConstant K 𝔣 χ S 𝔞 h𝔣 x₀,
    rayInvConst_ne_zero K 𝔣 χ S 𝔞 h𝔣 hx₀, fun t ht u => ?_⟩
  have hpar := rayParityWeight_one_div_neg_mul (K := K) (S := S) ht u
  rw [rayTheta_poisson K 𝔣 χ S 𝔞 h𝔣 h𝔣' hS hx₀ ht u,
    tsum_rayDualSummand_eq K 𝔣 χ S 𝔞 h𝔣 x₀ ht u, ← hpar]
  ring

section InversionTop

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset {w : InfinitePlace K // IsReal w}}

/-- **`chiFin` at the trivial modulus.** `IsParity` is vacuous for `𝔣 = ⊤` (`α - 1 ∈ ⊤` always), so
it forces `chiIdeal (span α) = signAt α` for every `α ≠ 0`, and the two signs cancel: `chiFin α = 1`.
With `chiFin 0 = 0` this pins `chiFin` at `⊤` to `if α = 0 then 0 else 1`, which is what makes the
Gauss layer degenerate there: `gaussSummand` becomes the constant `chiFin` of the single quotient
representative (`Quotient.out`), times `addChar` of that representative. -/
private theorem chiFin_eq_one_of_isParity_top {χ : NarrowRayClassGroup K (⊤ : Ideal (𝓞 K)) →* ℂ}
    (hS : IsParity K (⊤ : Ideal (𝓞 K)) χ S) {α : 𝓞 K} (hα : α ≠ 0) :
    chiFin K (⊤ : Ideal (𝓞 K)) χ S α = 1 := by
  have hαK : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα
  unfold chiFin
  rw [hS α hα (by simp), signAt_mul_self K S hαK]

end InversionTop

/-- **The inversion in the parity-carrying case, with `hpol` discharged.** For nonempty `S` the
polar product `rayPolyWeight K S 0 * gaussSummand K 𝔣 χ S h𝔣 0` is zero automatically
(`polarTerm_eq_zero_of_nonempty`), so the inversion holds without a polar hypothesis. -/
private theorem thetaInversion_holds_of_nonempty [Fintype (𝓞 K ⧸ 𝔣)] (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤)
    (hS : IsParity K 𝔣 χ S) (hSne : S.Nonempty) {x₀ : K}
    (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    ∃ ε₀ : ℂ, ε₀ ≠ 0 ∧ ThetaInversion K 𝔣 χ S 𝔞 h𝔣 x₀ ε₀ :=
  exists_thetaInversion_of_gen K 𝔣 χ S 𝔞 h𝔣
    (polarTerm_eq_zero_of_nonempty (S := S) h𝔣 hSne)
    (thetaInversionGen_holds K 𝔣 χ S 𝔞 h𝔣 h𝔣' hS hx₀)

open NumberField.mixedEmbedding.fundamentalCone

/-- **The parity cancellation.** The `(√rayScale)^{|S|}` of `rayGammaConst` cancels the
`rayScale^{-|S|/2}` that the archimedean atom's exponent leaves over at the places of `S`. -/
private theorem rayScale_sqrt_pow_mul_cpow_neg (h𝔣 : 𝔣 ≠ ⊥) :
    (((Real.sqrt (rayScale K 𝔣 𝔞) : ℝ) : ℂ)) ^ S.card
        * ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-((S.card : ℂ) / 2)) = 1 := by
  have hpos : (0 : ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hne : ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hsqrt : (Real.sqrt (rayScale K 𝔣 𝔞)) ^ S.card
      = rayScale K 𝔣 𝔞 ^ ((S.card : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    ring
  have hexp : (-((S.card : ℂ) / 2)) = -(((S.card : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [← Complex.ofReal_pow, hsqrt, Complex.ofReal_cpow hpos.le, hexp, Complex.cpow_neg,
    mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hne))]

/-! ## The one-dimensional moment of the odd Gaussian

The polynomial × Gaussian Fourier transform of the pin's `fourier_oddGaussian` needs the first
moment of a Gaussian against a linear factor, which mathlib does not have.  What is landed here is
that moment together with its two normalizations: `exp (-b x² + c x)` for a real quadratic
coefficient (obtained from the fundamental theorem of calculus, since the total derivative
`d/dx exp (-b x² + c x) = (-2b x + c) exp (-b x² + c x)` integrates to zero over `ℝ`), together
with the conversion `(π/(πb))^{1/2} = b^{-1/2}` of its prefactor into the one that mathlib's
`Complex.tsum_exp_neg_quadratic` and `fourier_gaussian_pi'` use, so that the odd transform can be
added to the even one.  The `exp (-π b x² + c x)` normalization of the moment in which the
θ-series is written is the one-line corollary at `b = π a` of the two (see `poisson/NOTES.md`,
item 3.1). -/

/-! ## §11. The unit modulus: the constant weight and the unclipped dual

At `𝔣 = ⊤` the coset partition is trivial and the Gauss layer `gaussSummand` degenerates
(`chiIdeal 0 = 0`), so the clipped dual `rayDualTheta` is identically zero there. The two facts
landed here are what replaces it: the weight `uWeight` is *constant* on `K \ {0}` (`uWeight_top_eq`,
math/031 (13.4)), and the kernel inversion holds for the dual series summed over the **whole** dual
lattice, the `z = 0` term included (`rayDualKernelFull`, `rayKernel_functionalEquation_full`). -/

/-- The dual kernel summed over the **whole** dual lattice of `𝔣𝔞`, the `z = 0` term included
(unlike the tree's `rayDualKernel`, which clips it). -/
noncomputable def rayDualKernelFull (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) (t : ℝ) : ℂ :=
  ∫ u in unitBox K, rayParityWeight K S (t, u)
    * ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣), rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z

/-- **The unclipped dual inversion.** `rayKernel (1/t)` is the constant `ε ≠ 0` times `t ^ (nK/2)`
times the whole-lattice dual kernel; no `hpol`, and no hypothesis on `S`. The `z = 0` summand of the
dual is not clipped away but carried: `tsum_rayDualSummand_eq` says the whole-lattice series is the
clipped one plus exactly the polar product. -/
theorem rayKernel_functionalEquation_full [Fintype (𝓞 K ⧸ 𝔣)] (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤)
    (hS : IsParity K 𝔣 χ S) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ t ∈ Set.Ioi (0:ℝ),
      rayKernel K 𝔣 χ S 𝔞 (1 / t)
        = ε * ((t : ℂ) ^ ((nK K : ℂ) / 2))
            * rayDualKernelFull K 𝔣 χ S 𝔞 h𝔣 x₀ t := by
  obtain ⟨ε₀, hε₀, hgen⟩ := thetaInversionGen_holds K 𝔣 χ S 𝔞 h𝔣 h𝔣' hS hx₀
  refine ⟨ε₀, hε₀, fun t ht => ?_⟩
  have h1t : (0 : ℝ) < 1 / t := by
    have : (0 : ℝ) < t := ht
    positivity
  calc rayKernel K 𝔣 χ S 𝔞 (1 / t)
      = ∫ u in unitBox K, rayFoldIntegrand K 𝔣 χ S 𝔞 (1 / t) u := rfl
    _ = ∫ u in unitBox K, rayFoldIntegrand K 𝔣 χ S 𝔞 (1 / t) (-u) :=
        (setIntegral_rayFoldIntegrand_neg K 𝔣 χ S 𝔞 h1t).symm
    _ = ∫ u in unitBox K,
          rayParityWeight K S (1 / t, -u) * rayTheta K 𝔣 χ S 𝔞 (1 / t) (-u) := rfl
    _ = ∫ u in unitBox K, ε₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
          * (rayParityWeight K S (t, u)
              * ∑' z : rayLat K (rayDualIdeal K 𝔣 𝔞 h𝔣),
                  rayDualSummand K 𝔣 χ S 𝔞 h𝔣 x₀ t u z) := by
        refine setIntegral_congr_fun
          (MeasurableSet.univ_pi fun _ : {w : InfinitePlace K // w ≠ w₀} => measurableSet_Ico)
          fun u _ => ?_
        rw [hgen t ht u, tsum_rayDualSummand_eq K 𝔣 χ S 𝔞 h𝔣 x₀ ht u]
        ring
    _ = ε₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
          * rayDualKernelFull K 𝔣 χ S 𝔞 h𝔣 x₀ t := by
        rw [integral_const_mul]
        rfl

/-! ## §12. The unit modulus with a nonempty parity set

At `𝔣 = ⊤` the coset partition is trivial and `gaussSummand` degenerates (`chiIdeal 0 = 0`), so the
clipped dual `rayDualTheta` is identically zero there. The replacement is the **constant Gauss layer
`1`** dual on the trace dual of `𝔞`: the primal θ is `χ_𝔞(𝔞⁻¹)` times the character-free weighted θ
(`rayTheta_top_eq`), the unshifted Poisson law at shift `0` inverts it (`rayTopPoisson_eq`), and the
`z = 0` term of that dual is killed by `rayPolyWeight S 0 = 0` when `S ≠ ∅`, so the dual kernel
decays like a Gaussian and the pair of kernels is **strong** (`exists_rayPair_top`). -/

end NumberField.RayClassLSeries
