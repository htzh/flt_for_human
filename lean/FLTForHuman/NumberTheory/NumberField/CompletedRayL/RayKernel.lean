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

/-- The primal reindexed summand is `thetaFamily`, the dual one `rayDualFamily`; the reindexing
`rayTheta_eq_tsum_thetaFamily` is unchanged. -/
private theorem rayTheta_eq_tsum_thetaFamily (t : ℝ) (u : logSpace K) :
    rayTheta K 𝔣 χ S 𝔞 t u
      = ∑' v : Fin (nK K) → ℤ, thetaFamily K S 𝔞 (uWeight K 𝔣 χ S 𝔞) (rayScale K 𝔣 𝔞) t u v := by
  rw [rayTheta]
  exact (((latEquiv K 𝔞).symm).tsum_eq _).symm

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

private theorem latQ_nonneg' (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (v : Fin (nK K) → ℤ) :
    0 ≤ latQ K I v :=
  Finset.sum_nonneg fun w _ => by positivity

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

private theorem latEquiv_symm_zero (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((latEquiv K I).symm 0 : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) = 0 := by
  have h := mixedEmbedding_latEquiv_symm_apply (K := K) I (0 : Fin (nK K) → ℤ)
  have h0 : (idealLatticeEquiv K I) (0 : Fin (nK K) → ℤ) = 0 := map_zero _
  rw [h0, Submodule.coe_zero] at h
  refine Subtype.ext ?_
  have hinj := mixedEmbedding_injective K
  have h2 : mixedEmbedding K ((((latEquiv K I).symm 0 : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
      : Submodule (𝓞 K) K)) : K)) = mixedEmbedding K (0 : K) := by rw [h, map_zero]
  simpa using hinj h2

/-- A lattice coordinate vanishes exactly when its lattice element does. -/
private theorem latEquiv_symm_coe_eq_zero_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (v : Fin (nK K) → ℤ) :
    ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K) = 0)
      ↔ v = 0 := by
  constructor
  · intro h
    have hz : (latEquiv K I).symm v = 0 := Subtype.ext h
    calc v = latEquiv K I ((latEquiv K I).symm v) :=
          (Equiv.apply_symm_apply (latEquiv K I) v).symm
      _ = latEquiv K I 0 := by rw [hz]
      _ = latEquiv K I ((latEquiv K I).symm 0) := by rw [latEquiv_symm_zero I]
      _ = 0 := Equiv.apply_symm_apply (latEquiv K I) 0
  · intro h
    rw [h, latEquiv_symm_zero I, Submodule.coe_zero]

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

private theorem summable_tail_latQ {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {μ lam : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) (hQ : ∀ v : Fin (nK K) → ℤ, lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ latQ K I v) :
    Summable fun v : Fin (nK K) → ℤ => (if v = 0 then (0:ℝ) else Real.exp (-(μ * latQ K I v))) := by
  refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_)
    (summable_exp_latQ (I := I) hμ hlam hQ)
  · split_ifs <;> positivity
  · split_ifs with h
    · exact (Real.exp_pos _).le
    · exact le_rfl

/-- Pointwise form of the Gaussian tail comparison. -/
private theorem tail_pointwise {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {lam μ μ₀ : ℝ} (hlam : 0 < lam)
    (hQ : ∀ v : Fin (nK K) → ℤ, lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ latQ K I v)
    (hμ₀ : 0 < μ₀) (hμ : μ₀ ≤ μ) (v : Fin (nK K) → ℤ) :
    (if v = 0 then (0:ℝ) else Real.exp (-(μ * latQ K I v)))
      ≤ Real.exp (-(μ * lam) + μ₀ * lam) * Real.exp (-(μ₀ * lam * ∑ i, ((v i : ℝ)) ^ 2)) := by
  have hμpos : 0 < μ := lt_of_lt_of_le hμ₀ hμ
  have hpos1 : (0:ℝ) < Real.exp (-(μ * lam) + μ₀ * lam) := Real.exp_pos _
  have hpos2 : (0:ℝ) < Real.exp (-(μ₀ * lam * ∑ i, ((v i : ℝ)) ^ 2)) := Real.exp_pos _
  by_cases hv : v = 0
  · rw [ite_eq_left hv]; positivity
  · rw [ite_eq_right hv]
    have hS1 : (1 : ℝ) ≤ ∑ i, ((v i : ℝ)) ^ 2 := one_le_sum_sq_of_ne_zero K hv
    have hSQ : μ * lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ μ * latQ K I v := by
      have h := mul_le_mul_of_nonneg_left (hQ v) hμpos.le
      linarith
    have hd : (0 : ℝ) ≤ (μ - μ₀) * lam := mul_nonneg (by linarith) hlam.le
    have hdS : (μ - μ₀) * lam ≤ (μ - μ₀) * lam * ∑ i, ((v i : ℝ)) ^ 2 := by
      have h1 : (0:ℝ) < lam * ∑ i, ((v i : ℝ)) ^ 2 := by
        have : (0:ℝ) < lam := hlam
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hμ) hlam.le, hS1]
    have hkey : -(μ * latQ K I v)
        ≤ (-(μ * lam) + μ₀ * lam) + (-(μ₀ * lam * ∑ i, ((v i : ℝ)) ^ 2)) := by
      linarith
    calc Real.exp (-(μ * latQ K I v))
        ≤ Real.exp ((-(μ * lam) + μ₀ * lam) + (-(μ₀ * lam * ∑ i, ((v i : ℝ)) ^ 2))) :=
          Real.exp_le_exp.mpr hkey
      _ = Real.exp (-(μ * lam) + μ₀ * lam)
            * Real.exp (-(μ₀ * lam * ∑ i, ((v i : ℝ)) ^ 2)) := Real.exp_add _ _

/-- The lattice tail is bounded by a fixed Gaussian series. -/
private theorem tsum_tail_le' {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {lam μ μ₀ : ℝ} (hlam : 0 < lam)
    (hQ : ∀ v : Fin (nK K) → ℤ, lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ latQ K I v)
    (hμ₀ : 0 < μ₀) (hμ : μ₀ ≤ μ) :
    ∑' v : Fin (nK K) → ℤ, (if v = 0 then (0:ℝ) else Real.exp (-(μ * latQ K I v)))
      ≤ Real.exp (-(μ * lam) + μ₀ * lam) *
          ∑' v : Fin (nK K) → ℤ, Real.exp (-(μ₀ * lam * ∑ i, ((v i : ℝ)) ^ 2)) := by
  have hμpos : 0 < μ := lt_of_lt_of_le hμ₀ hμ
  have hf : Summable fun v : Fin (nK K) → ℤ =>
      (if v = 0 then (0:ℝ) else Real.exp (-(μ * latQ K I v))) :=
    summable_tail_latQ (I := I) hμpos hlam hQ
  have hpi : π * (μ₀ * lam / π) = μ₀ * lam := by
    rw [mul_comm, div_mul_cancel₀ _ Real.pi_ne_zero]
  have hgaussian : Summable fun v : Fin (nK K) → ℤ =>
      Real.exp (-(μ₀ * lam * ∑ i, ((v i : ℝ)) ^ 2)) := by
    have h0 := summable_dom_gaussian (K := K) (lam := μ₀ * lam / π) (by positivity)
    refine h0.congr (fun v => ?_)
    rw [hpi]
  have hg : Summable fun v : Fin (nK K) → ℤ =>
      Real.exp (-(μ * lam) + μ₀ * lam) * Real.exp (-(μ₀ * lam * ∑ i, ((v i : ℝ)) ^ 2)) :=
    hgaussian.mul_left (Real.exp (-(μ * lam) + μ₀ * lam))
  have hle : (∑' v : Fin (nK K) → ℤ, (if v = 0 then (0:ℝ) else Real.exp (-(μ * latQ K I v))))
      ≤ ∑' v : Fin (nK K) → ℤ,
          Real.exp (-(μ * lam) + μ₀ * lam) * Real.exp (-(μ₀ * lam * ∑ i, ((v i : ℝ)) ^ 2)) :=
    hasSum_le (fun v => tail_pointwise (I := I) hlam hQ hμ₀ hμ v) hf.hasSum hg.hasSum
  refine hle.trans (le_of_eq ?_)
  exact tsum_mul_left

end Bounds

section Bound

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // IsReal w}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

/-- **The bound on the lattice series.** -/
private theorem theta_tsum_bound {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {wt : K → ℂ} {b s cK lam : ℝ}
    (hwt : ∀ x, ‖wt x‖ ≤ b) (hwt0 : wt 0 = 0) (hb0 : 0 ≤ b) (hs : 0 < s) (hcK : 0 < cK)
    (hlam : 0 < lam) (hQ : ∀ v : Fin (nK K) → ℤ, lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ latQ K I v)
    {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) {u : logSpace K} (hu : ∀ w, cK ≤ unitPart K u w) :
    ‖∑' v : Fin (nK K) → ℤ, thetaFamily K S I wt s t u v‖
      ≤ b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card * Real.exp (π * s * cK * lam / 2 * a)
          * (∑' v : Fin (nK K) → ℤ,
              Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)))
          * Real.exp (-(π * s * cK * lam / 2) * t) := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le ha ht
  have hμ : (0:ℝ) < π * s * cK * t / 2 := by positivity
  have hμ₀ : (0:ℝ) < π * s * cK * a / 2 := by positivity
  have hμle : π * s * cK * a / 2 ≤ π * s * cK * t / 2 := by nlinarith
  have hcoef0 : (0:ℝ) ≤ b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card :=
    mul_nonneg hb0 (by positivity)
  have hF0 : thetaFamily K S I wt s t u 0 = 0 := by
    rw [thetaFamily, latEquiv_symm_zero (K := K) I, Submodule.coe_zero, hwt0, zero_mul, zero_mul]
  have hbound : ∀ v : Fin (nK K) → ℤ, ‖thetaFamily K S I wt s t u v‖
      ≤ b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
          * Real.exp (-(π * s * cK * t / 2 * latQ K I v)) := by
    intro v
    have h := norm_thetaFamily_le (S := S) (I := I) (wt := wt) hwt hb0 hs hcK hu ht0 v
    rwa [neg_mul] at h
  have hnormsum : Summable fun v : Fin (nK K) → ℤ => ‖thetaFamily K S I wt s t u v‖ := by
    refine Summable.of_nonneg_of_le (fun v => norm_nonneg _) (fun v => hbound v) ?_
    exact (summable_exp_latQ (I := I) hμ hlam hQ).mul_left
      (b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card)
  have htailF : Summable fun v : Fin (nK K) → ℤ =>
      (if v = 0 then (0:ℝ) else ‖thetaFamily K S I wt s t u v‖) := by
    have hle : ∀ v : Fin (nK K) → ℤ,
        (if v = 0 then (0:ℝ) else ‖thetaFamily K S I wt s t u v‖)
          ≤ ‖thetaFamily K S I wt s t u v‖ := by
      intro v
      split_ifs with h
      · exact norm_nonneg _
      · exact le_rfl
    have h0 : ∀ v : Fin (nK K) → ℤ,
        (0:ℝ) ≤ (if v = 0 then (0:ℝ) else ‖thetaFamily K S I wt s t u v‖) := by
      intro v
      split_ifs with h <;> positivity
    exact Summable.of_nonneg_of_le h0 hle hnormsum
  have htailE : Summable fun v : Fin (nK K) → ℤ =>
      (if v = 0 then (0:ℝ) else Real.exp (-(π * s * cK * t / 2 * latQ K I v))) :=
    summable_tail_latQ (I := I) hμ hlam hQ
  have htailB : Summable fun v : Fin (nK K) → ℤ =>
      (if v = 0 then (0:ℝ) else b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
        * Real.exp (-(π * s * cK * t / 2 * latQ K I v))) := by
    refine (htailE.mul_left (b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card)).congr (fun v => ?_)
    split_ifs with h <;> ring
  have hpoint : ∀ v : Fin (nK K) → ℤ,
      (if v = 0 then (0:ℝ) else ‖thetaFamily K S I wt s t u v‖)
        ≤ (if v = 0 then (0:ℝ) else b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
            * Real.exp (-(π * s * cK * t / 2 * latQ K I v))) := by
    intro v
    by_cases hv : v = 0
    · rw [ite_eq_left hv, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right hv]
      exact hbound v
  have hstep1 : (∑' v : Fin (nK K) → ℤ,
        (if v = 0 then (0:ℝ) else ‖thetaFamily K S I wt s t u v‖))
      ≤ ∑' v : Fin (nK K) → ℤ, (if v = 0 then (0:ℝ)
          else b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
            * Real.exp (-(π * s * cK * t / 2 * latQ K I v))) :=
    hasSum_le hpoint htailF.hasSum htailB.hasSum
  have hstep2 : (∑' v : Fin (nK K) → ℤ, (if v = 0 then (0:ℝ)
        else b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
          * Real.exp (-(π * s * cK * t / 2 * latQ K I v))))
      = b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
        * ∑' v : Fin (nK K) → ℤ,
            (if v = 0 then (0:ℝ) else Real.exp (-(π * s * cK * t / 2 * latQ K I v))) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun v => by split_ifs with h <;> ring
  have hT : (∑' v : Fin (nK K) → ℤ,
        Real.exp (-((π * s * cK * a / 2) * lam * ∑ i, ((v i : ℝ)) ^ 2)))
      = ∑' v : Fin (nK K) → ℤ,
          Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)) := by
    refine tsum_congr fun v => ?_
    rw [show (π * s * cK * a / 2) * lam = π * s * cK * lam / 2 * a from by ring]
  have hstep3 : (∑' v : Fin (nK K) → ℤ,
        (if v = 0 then (0:ℝ) else Real.exp (-(π * s * cK * t / 2 * latQ K I v))))
      ≤ Real.exp (-(π * s * cK * lam / 2) * t) * Real.exp (π * s * cK * lam / 2 * a)
        * ∑' v : Fin (nK K) → ℤ,
            Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)) := by
    refine (tsum_tail_le' (I := I) hlam hQ hμ₀ hμle).trans (le_of_eq ?_)
    have hexp : Real.exp (-((π * s * cK * t / 2) * lam) + (π * s * cK * a / 2) * lam)
        = Real.exp (-(π * s * cK * lam / 2) * t) * Real.exp (π * s * cK * lam / 2 * a) := by
      rw [show -((π * s * cK * t / 2) * lam) + (π * s * cK * a / 2) * lam
          = (-(π * s * cK * lam / 2) * t) + (π * s * cK * lam / 2 * a) from by ring, Real.exp_add]
    rw [hexp, hT]
  have e1 : (∑' v : Fin (nK K) → ℤ, ‖thetaFamily K S I wt s t u v‖)
      = ∑' v : Fin (nK K) → ℤ, (if v = 0 then (0:ℝ) else ‖thetaFamily K S I wt s t u v‖) := by
    rw [hnormsum.tsum_eq_add_tsum_ite 0, hF0, norm_zero, zero_add]
  refine le_trans (norm_tsum_le_tsum_norm hnormsum) ?_
  rw [e1]
  refine le_trans hstep1 ?_
  rw [hstep2]
  refine le_trans (mul_le_mul_of_nonneg_left hstep3 hcoef0) ?_
  have hcard : (1 + 1 / (π * s * cK * t / 2)) ^ S.card ≤ (1 + 1 / (π * s * cK * a / 2)) ^ S.card := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hlt : 1 / (π * s * cK * t / 2) ≤ 1 / (π * s * cK * a / 2) :=
      one_div_le_one_div_of_le (by positivity) hμle
    linarith
  have hc1 : b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
      ≤ b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card := mul_le_mul_of_nonneg_left hcard hb0
  have hcp : (0:ℝ) ≤ b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card := mul_nonneg hb0 (by positivity)
  have hrest : (0:ℝ) ≤ (Real.exp (-(π * s * cK * lam / 2) * t)
      * Real.exp (π * s * cK * lam / 2 * a))
      * (∑' v : Fin (nK K) → ℤ, Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2))) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (tsum_nonneg fun v => (Real.exp_pos _).le)
  have hswap : (Real.exp (-(π * s * cK * lam / 2) * t)
      * Real.exp (π * s * cK * lam / 2 * a))
      * (∑' v : Fin (nK K) → ℤ, Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)))
      = Real.exp (π * s * cK * lam / 2 * a) * (∑' v : Fin (nK K) → ℤ,
          Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)))
        * Real.exp (-(π * s * cK * lam / 2) * t) := by ring
  refine (mul_le_mul hc1 (le_of_eq hswap) hrest hcp).trans (le_of_eq ?_)
  ring

/-- **The bound on the dual lattice series.** Identical to `theta_tsum_bound`, with the same
witnesses: `‖rayDualFamily v‖ ≤ ‖thetaFamily v‖` pointwise (`norm_rayDualFamily_le_thetaFamily`), so
the whole estimate is the primal one read through that domination. -/
private theorem rayDualFamily_tsum_bound {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {wt : K → ℂ} {b s cK lam : ℝ}
    (hwt : ∀ x, ‖wt x‖ ≤ b) (hwt0 : wt 0 = 0) (hb0 : 0 ≤ b) (hs : 0 < s) (hcK : 0 < cK)
    (hlam : 0 < lam) (hQ : ∀ v : Fin (nK K) → ℤ, lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ latQ K I v)
    {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) {u : logSpace K} (hu : ∀ w, cK ≤ unitPart K u w) :
    ‖∑' v : Fin (nK K) → ℤ, rayDualFamily K S I wt s t u v‖
      ≤ b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card * Real.exp (π * s * cK * lam / 2 * a)
          * (∑' v : Fin (nK K) → ℤ,
              Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)))
          * Real.exp (-(π * s * cK * lam / 2) * t) := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le ha ht
  have hμ : (0:ℝ) < π * s * cK * t / 2 := by positivity
  have hμ₀ : (0:ℝ) < π * s * cK * a / 2 := by positivity
  have hμle : π * s * cK * a / 2 ≤ π * s * cK * t / 2 := by nlinarith
  have hcoef0 : (0:ℝ) ≤ b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card :=
    mul_nonneg hb0 (by positivity)
  have hF0 : rayDualFamily K S I wt s t u 0 = 0 := by
    rw [rayDualFamily, latEquiv_symm_zero (K := K) I, Submodule.coe_zero, hwt0, zero_mul, zero_mul]
  have hbound : ∀ v : Fin (nK K) → ℤ, ‖rayDualFamily K S I wt s t u v‖
      ≤ b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
          * Real.exp (-(π * s * cK * t / 2 * latQ K I v)) := by
    intro v
    have h := norm_rayDualFamily_le (S := S) (I := I) (wt := wt) hwt hb0 hs hcK hu ht0 v
    rwa [neg_mul] at h
  have hnormsum : Summable fun v : Fin (nK K) → ℤ => ‖rayDualFamily K S I wt s t u v‖ := by
    refine Summable.of_nonneg_of_le (fun v => norm_nonneg _) (fun v => hbound v) ?_
    exact (summable_exp_latQ (I := I) hμ hlam hQ).mul_left
      (b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card)
  have htailF : Summable fun v : Fin (nK K) → ℤ =>
      (if v = 0 then (0:ℝ) else ‖rayDualFamily K S I wt s t u v‖) := by
    have hle : ∀ v : Fin (nK K) → ℤ,
        (if v = 0 then (0:ℝ) else ‖rayDualFamily K S I wt s t u v‖)
          ≤ ‖rayDualFamily K S I wt s t u v‖ := by
      intro v
      split_ifs with h
      · exact norm_nonneg _
      · exact le_rfl
    have h0 : ∀ v : Fin (nK K) → ℤ,
        (0:ℝ) ≤ (if v = 0 then (0:ℝ) else ‖rayDualFamily K S I wt s t u v‖) := by
      intro v
      split_ifs with h <;> positivity
    exact Summable.of_nonneg_of_le h0 hle hnormsum
  have htailE : Summable fun v : Fin (nK K) → ℤ =>
      (if v = 0 then (0:ℝ) else Real.exp (-(π * s * cK * t / 2 * latQ K I v))) :=
    summable_tail_latQ (I := I) hμ hlam hQ
  have htailB : Summable fun v : Fin (nK K) → ℤ =>
      (if v = 0 then (0:ℝ) else b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
        * Real.exp (-(π * s * cK * t / 2 * latQ K I v))) := by
    refine (htailE.mul_left (b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card)).congr (fun v => ?_)
    split_ifs with h <;> ring
  have hpoint : ∀ v : Fin (nK K) → ℤ,
      (if v = 0 then (0:ℝ) else ‖rayDualFamily K S I wt s t u v‖)
        ≤ (if v = 0 then (0:ℝ) else b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
            * Real.exp (-(π * s * cK * t / 2 * latQ K I v))) := by
    intro v
    by_cases hv : v = 0
    · rw [ite_eq_left hv, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right hv]
      exact hbound v
  have hstep1 : (∑' v : Fin (nK K) → ℤ,
        (if v = 0 then (0:ℝ) else ‖rayDualFamily K S I wt s t u v‖))
      ≤ ∑' v : Fin (nK K) → ℤ, (if v = 0 then (0:ℝ)
          else b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
            * Real.exp (-(π * s * cK * t / 2 * latQ K I v))) :=
    hasSum_le hpoint htailF.hasSum htailB.hasSum
  have hstep2 : (∑' v : Fin (nK K) → ℤ, (if v = 0 then (0:ℝ)
        else b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
          * Real.exp (-(π * s * cK * t / 2 * latQ K I v))))
      = b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
        * ∑' v : Fin (nK K) → ℤ,
            (if v = 0 then (0:ℝ) else Real.exp (-(π * s * cK * t / 2 * latQ K I v))) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun v => by split_ifs with h <;> ring
  have hT : (∑' v : Fin (nK K) → ℤ,
        Real.exp (-((π * s * cK * a / 2) * lam * ∑ i, ((v i : ℝ)) ^ 2)))
      = ∑' v : Fin (nK K) → ℤ,
          Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)) := by
    refine tsum_congr fun v => ?_
    rw [show (π * s * cK * a / 2) * lam = π * s * cK * lam / 2 * a from by ring]
  have hstep3 : (∑' v : Fin (nK K) → ℤ,
        (if v = 0 then (0:ℝ) else Real.exp (-(π * s * cK * t / 2 * latQ K I v))))
      ≤ Real.exp (-(π * s * cK * lam / 2) * t) * Real.exp (π * s * cK * lam / 2 * a)
        * ∑' v : Fin (nK K) → ℤ,
            Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)) := by
    refine (tsum_tail_le' (I := I) hlam hQ hμ₀ hμle).trans (le_of_eq ?_)
    have hexp : Real.exp (-((π * s * cK * t / 2) * lam) + (π * s * cK * a / 2) * lam)
        = Real.exp (-(π * s * cK * lam / 2) * t) * Real.exp (π * s * cK * lam / 2 * a) := by
      rw [show -((π * s * cK * t / 2) * lam) + (π * s * cK * a / 2) * lam
          = (-(π * s * cK * lam / 2) * t) + (π * s * cK * lam / 2 * a) from by ring, Real.exp_add]
    rw [hexp, hT]
  have e1 : (∑' v : Fin (nK K) → ℤ, ‖rayDualFamily K S I wt s t u v‖)
      = ∑' v : Fin (nK K) → ℤ, (if v = 0 then (0:ℝ) else ‖rayDualFamily K S I wt s t u v‖) := by
    rw [hnormsum.tsum_eq_add_tsum_ite 0, hF0, norm_zero, zero_add]
  refine le_trans (norm_tsum_le_tsum_norm hnormsum) ?_
  rw [e1]
  refine le_trans hstep1 ?_
  rw [hstep2]
  refine le_trans (mul_le_mul_of_nonneg_left hstep3 hcoef0) ?_
  have hcard : (1 + 1 / (π * s * cK * t / 2)) ^ S.card ≤ (1 + 1 / (π * s * cK * a / 2)) ^ S.card := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hlt : 1 / (π * s * cK * t / 2) ≤ 1 / (π * s * cK * a / 2) :=
      one_div_le_one_div_of_le (by positivity) hμle
    linarith
  have hc1 : b * (1 + 1 / (π * s * cK * t / 2)) ^ S.card
      ≤ b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card := mul_le_mul_of_nonneg_left hcard hb0
  have hcp : (0:ℝ) ≤ b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card := mul_nonneg hb0 (by positivity)
  have hrest : (0:ℝ) ≤ (Real.exp (-(π * s * cK * lam / 2) * t)
      * Real.exp (π * s * cK * lam / 2 * a))
      * (∑' v : Fin (nK K) → ℤ, Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2))) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (tsum_nonneg fun v => (Real.exp_pos _).le)
  have hswap : (Real.exp (-(π * s * cK * lam / 2) * t)
      * Real.exp (π * s * cK * lam / 2 * a))
      * (∑' v : Fin (nK K) → ℤ, Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)))
      = Real.exp (π * s * cK * lam / 2 * a) * (∑' v : Fin (nK K) → ℤ,
          Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2)))
        * Real.exp (-(π * s * cK * lam / 2) * t) := by ring
  refine (mul_le_mul hc1 (le_of_eq hswap) hrest hcp).trans (le_of_eq ?_)
  ring

end Bound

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

private theorem uWeight_zero : uWeight K 𝔣 χ S 𝔞 (0 : K) = 0 := by
  simp only [uWeight, FractionalIdeal.spanSingleton_zero, zero_mul, chiIdeal_zero]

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

-- The pin's `letI`s register the `Fintype`/`Finite` instances that the sum over `𝓞 K ⧸ 𝔣` and
-- `Nat.card` need; `let` would drop them from instance search, so the style linter is suppressed.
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

/-- A uniform upper bound for `unitPart` on the unit box. -/
private theorem exists_unitPart_upper :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ u : logSpace K,
      u ∈ (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => Set.Icc (0:ℝ) 1) →
      ∀ v : InfinitePlace K, unitPart K u v ≤ U := by
  have hcpct : IsCompact (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => Icc (0:ℝ) 1).Nonempty :=
    ⟨0, fun i _ => by simp⟩
  have hw : ∀ v : InfinitePlace K, ∃ U : ℝ, 0 < U ∧
      ∀ u ∈ (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => Set.Icc (0:ℝ) 1),
        unitPart K u v ≤ U := fun v => by
    obtain ⟨u₀, -, hmax⟩ := hcpct.exists_isMaxOn hne (continuous_unitPart K v).continuousOn
    exact ⟨unitPart K u₀ v, unitPart_pos K u₀ v, fun u hu => hmax hu⟩
  choose U hUpos hUle using hw
  refine ⟨Finset.univ.sup' ⟨w₀, Finset.mem_univ _⟩ U, ?_, fun u hu v => ?_⟩
  · exact le_trans (hUpos w₀).le (Finset.le_sup' U (Finset.mem_univ w₀))
  · exact le_trans (hUle v u hu) (Finset.le_sup' U (Finset.mem_univ v))

end Weights

/-! ## §6. The theta-series bounds and the kernel bounds -/

section Kernels

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // IsReal w}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

private theorem exists_rayTheta_bound (h𝔣 : 𝔣 ≠ ⊥) {a : ℝ} (ha : 0 < a) :
    ∃ C p : ℝ, 0 < p ∧ ∀ t : ℝ, a ≤ t → ∀ u ∈ unitBox K,
      ‖rayTheta K 𝔣 χ S 𝔞 t u‖ ≤ C * Real.exp (-p * t) := by
  obtain ⟨cK, hcK, hLB⟩ := unitPart_lower_bound K
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower (K := K) 𝔞
  have hs : (0:ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  refine ⟨(1 + 1 / (π * rayScale K 𝔣 𝔞 * cK * a / 2)) ^ S.card
      * Real.exp (π * rayScale K 𝔣 𝔞 * cK * lam / 2 * a)
      * (∑' v : Fin (nK K) → ℤ,
          Real.exp (-(π * rayScale K 𝔣 𝔞 * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2))),
    π * rayScale K 𝔣 𝔞 * cK * lam / 2, by positivity, ?_⟩
  intro t ht u hu
  have hu' : ∀ w, cK ≤ unitPart K u w :=
    fun w => hLB u (fun i hi => Ico_subset_Icc_self (hu i hi)) w
  rw [rayTheta_eq_tsum_thetaFamily K 𝔣 χ S 𝔞 t u]
  have hb := theta_tsum_bound (S := S) (I := 𝔞) (wt := uWeight K 𝔣 χ S 𝔞) (b := 1)
    (s := rayScale K 𝔣 𝔞) (cK := cK) (lam := lam)
    (fun x => norm_uWeight_le_one (K := K) h𝔣 x) uWeight_zero zero_le_one hs hcK hlam hQ ha ht hu'
  refine hb.trans (le_of_eq ?_)
  ring

/-- **The dual θ-series in lattice coordinates.** The dual series runs over the nonzero elements of
the dual lattice; the clipped Gauss weight `x ↦ if x = 0 then 0 else gaussSummand (x₀ * x)` agrees
with the Gauss summand on those and vanishes at the origin, so it reproduces the series exactly. The
reindexing is the primal one (`rayTheta_eq_tsum_thetaFamily`); only the Gaussian weight differs, so
the series is `rayDualFamily` in the `Fin (nK K) → ℤ` coordinates. -/
private theorem rayDualTheta_eq_tsum_rayDualFamily (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) (t : ℝ)
    (u : logSpace K) :
    rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u
      = ∑' v : Fin (nK K) → ℤ, rayDualFamily K S (rayDualIdeal K 𝔣 𝔞 h𝔣)
          (fun x : K => if x = 0 then 0 else gaussSummand K 𝔣 χ S h𝔣 (x₀ * x))
          ((rayScale K 𝔣 𝔞)⁻¹) t u v := by
  set I := rayDualIdeal K 𝔣 𝔞 h𝔣
  set wt : K → ℂ := fun x => if x = 0 then 0 else gaussSummand K 𝔣 χ S h𝔣 (x₀ * x)
  set s : ℝ := (rayScale K 𝔣 𝔞)⁻¹
  have hstep : ∀ z : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K), (z : K) ≠ 0 →
      gaussSummand K 𝔣 χ S h𝔣 (x₀ * (z : K)) * rayPolyWeight K S (z : K)
        * cexp ((-(π * s * ∑ w : InfinitePlace K,
            (mult w : ℝ) ^ 2 * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ)
      = rayDualFamily K S I wt s t u (latEquiv K I z) := by
    intro z hz
    rw [rayDualFamily, Equiv.symm_apply_apply]
    show gaussSummand K 𝔣 χ S h𝔣 (x₀ * (z : K)) * rayPolyWeight K S (z : K)
        * cexp ((-(π * s * ∑ w : InfinitePlace K,
            (mult w : ℝ) ^ 2 * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ)
      = wt (z : K) * rayPolyWeight K S (z : K)
        * cexp ((-(π * s * ∑ w : InfinitePlace K,
            (mult w : ℝ) ^ 2 * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ)
    rw [show wt (z : K) = gaussSummand K 𝔣 χ S h𝔣 (x₀ * (z : K)) from ite_eq_right hz]
  have hzero : rayDualFamily K S I wt s t u 0 = 0 := by
    rw [rayDualFamily, latEquiv_symm_zero I, Submodule.coe_zero]
    show wt (0 : K) * rayPolyWeight K S 0
        * cexp ((-(π * s * ∑ w : InfinitePlace K,
            (mult w : ℝ) ^ 2 * placeParam K (t, u) w * (w (0 : K)) ^ 2) : ℝ) : ℂ) = 0
    rw [show wt (0 : K) = 0 from ite_eq_left rfl, zero_mul, zero_mul]
  have hsupp : Function.support (fun v : Fin (nK K) → ℤ => rayDualFamily K S I wt s t u v)
      ⊆ {v : Fin (nK K) → ℤ | v ≠ 0} := by
    intro v hv
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hv ⊢
    rintro rfl
    exact hv hzero
  set e : {z : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) // (z : K) ≠ 0}
      ≃ ↥{v : Fin (nK K) → ℤ | v ≠ 0} :=
    Equiv.subtypeEquiv (latEquiv K I) (fun z => by
      have h := latEquiv_symm_coe_eq_zero_iff I (latEquiv K I z)
      rw [Equiv.symm_apply_apply] at h
      exact not_congr h)
  rw [rayDualTheta]
  trans ∑' z : {z : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) // (z : K) ≠ 0},
      rayDualFamily K S I wt s t u (latEquiv K I z)
  · exact tsum_congr fun z => hstep z.1 z.2
  · have h1 : (∑' z : {z : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) // (z : K) ≠ 0},
        rayDualFamily K S I wt s t u (latEquiv K I z))
        = ∑' v : ↥{v : Fin (nK K) → ℤ | v ≠ 0}, rayDualFamily K S I wt s t u v.1 :=
      e.tsum_eq (fun v : ↥{v : Fin (nK K) → ℤ | v ≠ 0} => rayDualFamily K S I wt s t u v.1)
    rw [h1]
    exact tsum_subtype_eq_of_support_subset hsupp

private theorem exists_rayDualTheta_bound (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) {a : ℝ} (ha : 0 < a) :
    ∃ C p : ℝ, 0 < p ∧ ∀ t : ℝ, a ≤ t → ∀ u ∈ unitBox K,
      ‖rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u‖ ≤ C * Real.exp (-p * t) := by
  obtain ⟨b, hb0, hb⟩ := exists_gaussSummand_bound (S := S) h𝔣
  obtain ⟨cK, hcK, hLB⟩ := unitPart_lower_bound K
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower (K := K) (rayDualIdeal K 𝔣 𝔞 h𝔣)
  set s : ℝ := (rayScale K 𝔣 𝔞)⁻¹
  have hs : 0 < s := inv_pos.mpr (rayScale_pos K 𝔣 𝔞 h𝔣)
  refine ⟨b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card * Real.exp (π * s * cK * lam / 2 * a)
      * (∑' v : Fin (nK K) → ℤ,
          Real.exp (-(π * s * cK * lam / 2 * a * ∑ i, ((v i : ℝ)) ^ 2))),
    π * s * cK * lam / 2, by positivity, ?_⟩
  have hwt : ∀ x : K, ‖(fun x : K => if x = 0 then 0 else gaussSummand K 𝔣 χ S h𝔣 (x₀ * x)) x‖ ≤ b := by
    intro x
    by_cases hx : x = 0
    · have hxb : (fun x : K => if x = 0 then (0:ℂ) else gaussSummand K 𝔣 χ S h𝔣 (x₀ * x)) x = 0 :=
        ite_eq_left hx
      rw [hxb, norm_zero]; exact hb0
    · have hxb : (fun x : K => if x = 0 then (0:ℂ) else gaussSummand K 𝔣 χ S h𝔣 (x₀ * x)) x
          = gaussSummand K 𝔣 χ S h𝔣 (x₀ * x) := ite_eq_right hx
      rw [hxb]; exact hb (x₀ * x)
  have hwt0 : (fun x : K => if x = 0 then 0 else gaussSummand K 𝔣 χ S h𝔣 (x₀ * x)) 0 = 0 := by
    simp
  intro t ht u hu
  have hu' : ∀ w, cK ≤ unitPart K u w :=
    fun w => hLB u (fun i hi => Ico_subset_Icc_self (hu i hi)) w
  rw [rayDualTheta_eq_tsum_rayDualFamily (S := S) (𝔞 := 𝔞) h𝔣 x₀ t u]
  have hbnd := rayDualFamily_tsum_bound (S := S) (I := rayDualIdeal K 𝔣 𝔞 h𝔣)
    (wt := fun x : K => if x = 0 then 0 else gaussSummand K 𝔣 χ S h𝔣 (x₀ * x))
    hwt hwt0 hb0 hs hcK hlam hQ ha ht hu'
  refine hbnd.trans (le_of_eq ?_)
  ring

/-- The parity weight is dominated by `(max U 1 · t)^{|S|}` on the unit box. -/
private theorem norm_rayParityWeight_le (U : ℝ) (hU : ∀ u : logSpace K,
      u ∈ (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => Set.Icc (0:ℝ) 1) →
      ∀ v : InfinitePlace K, unitPart K u v ≤ U)
    {t : ℝ} (ht : 1 ≤ t) {u : logSpace K} (hu : u ∈ unitBox K) :
    ‖rayParityWeight K S (t, u)‖ ≤ (max U 1) ^ S.card * t ^ S.card := by
  have hU1 : (1:ℝ) ≤ max U 1 := le_max_right _ _
  have hterm : ∀ v ∈ S, ‖((Real.sqrt (placeParam K (t, u) v.1) : ℝ) : ℂ)‖ ≤ max U 1 * t := by
    intro v _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have huI : u ∈ (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => Set.Icc (0:ℝ) 1) :=
      fun i hi => Ico_subset_Icc_self (hu i hi)
    have h1 : placeParam K (t, u) v.1 ≤ max U 1 * t := by
      rw [placeParam]
      calc t * unitPart K u v.1 ≤ t * max U 1 :=
            mul_le_mul_of_nonneg_left
              (le_trans (hU u huI v.1) (le_max_left _ _)) (by linarith)
        _ = max U 1 * t := by ring
    have h2 : (1:ℝ) ≤ max U 1 * t := by nlinarith
    calc Real.sqrt (placeParam K (t, u) v.1) ≤ Real.sqrt ((max U 1 * t) * (max U 1 * t)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = max U 1 * t := Real.sqrt_mul_self (by linarith)
  have h := prod_le_prod_nonneg S (f := fun v => ‖((Real.sqrt (placeParam K (t, u) v.1) : ℝ) : ℂ)‖)
    (g := fun _ => max U 1 * t) (fun v _ => norm_nonneg _) hterm
  rw [rayParityWeight, Complex.norm_prod]
  refine le_trans h (le_of_eq ?_)
  rw [Finset.prod_const, mul_pow]

private theorem exists_rayKernel_bound (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ C p : ℝ, 0 < p ∧ ∀ t : ℝ, 1 ≤ t →
      ‖rayKernel K 𝔣 χ S 𝔞 t‖ ≤ C * (t ^ S.card * Real.exp (-p * t)) := by
  obtain ⟨C, p, hp, hθ⟩ := exists_rayTheta_bound (S := S) (𝔞 := 𝔞) h𝔣 one_pos
  obtain ⟨U, hU0, hU⟩ := exists_unitPart_upper (K := K)
  refine ⟨C * (max U 1) ^ S.card, p, hp, fun t ht => ?_⟩
  have hU1 : (1:ℝ) ≤ max U 1 := le_max_right _ _
  have hbdd : ∀ u ∈ unitBox K,
      ‖rayParityWeight K S (t, u) * rayTheta K 𝔣 χ S 𝔞 t u‖
        ≤ (max U 1) ^ S.card * (t ^ S.card * (C * Real.exp (-p * t))) := by
    intro u hu
    rw [norm_mul]
    have hpar := norm_rayParityWeight_le (S := S) U hU ht hu
    have hth := hθ t ht u hu
    have ha : (0:ℝ) ≤ (max U 1) ^ S.card * t ^ S.card := by positivity
    refine le_trans (mul_le_mul hpar hth (norm_nonneg _) ha) (le_of_eq ?_)
    ring
  calc ‖rayKernel K 𝔣 χ S 𝔞 t‖
      ≤ ((max U 1) ^ S.card * (t ^ S.card * (C * Real.exp (-p * t))))
          * volume.real (unitBox K) :=
        norm_setIntegral_le_of_norm_le_const (volume_unitBox_lt_top K) hbdd
    _ = C * (max U 1) ^ S.card * (t ^ S.card * Real.exp (-p * t)) := by
        rw [MeasureTheory.measureReal_def, volume_unitBox_eq_one, ENNReal.toReal_one, mul_one]
        ring

private theorem exists_rayDualKernel_bound (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) :
    ∃ C p : ℝ, 0 < p ∧ ∀ t : ℝ, 1 ≤ t →
      ‖rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀ t‖ ≤ C * (t ^ S.card * Real.exp (-p * t)) := by
  obtain ⟨C, p, hp, hθ⟩ := exists_rayDualTheta_bound (S := S) (𝔞 := 𝔞) h𝔣 x₀ one_pos
  obtain ⟨U, hU0, hU⟩ := exists_unitPart_upper (K := K)
  refine ⟨C * (max U 1) ^ S.card, p, hp, fun t ht => ?_⟩
  have hU1 : (1:ℝ) ≤ max U 1 := le_max_right _ _
  have hbdd : ∀ u ∈ unitBox K,
      ‖rayParityWeight K S (t, u) * rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u‖
        ≤ (max U 1) ^ S.card * (t ^ S.card * (C * Real.exp (-p * t))) := by
    intro u hu
    rw [norm_mul]
    have hpar := norm_rayParityWeight_le (S := S) U hU ht hu
    have hth := hθ t ht u hu
    have ha : (0:ℝ) ≤ (max U 1) ^ S.card * t ^ S.card := by positivity
    refine le_trans (mul_le_mul hpar hth (norm_nonneg _) ha) (le_of_eq ?_)
    ring
  calc ‖rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀ t‖
      ≤ ((max U 1) ^ S.card * (t ^ S.card * (C * Real.exp (-p * t))))
          * volume.real (unitBox K) :=
        norm_setIntegral_le_of_norm_le_const (volume_unitBox_lt_top K) hbdd
    _ = C * (max U 1) ^ S.card * (t ^ S.card * Real.exp (-p * t)) := by
        rw [MeasureTheory.measureReal_def, volume_unitBox_eq_one, ENNReal.toReal_one, mul_one]
        ring

/-- A polynomial-exponential bound is `O (· ^ r)` at infinity. -/
private theorem isBigO_of_bound_pow {f : ℝ → ℂ} {C p : ℝ} (hp : 0 < p) (N : ℕ)
    (h : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * (t ^ N * Real.exp (-p * t))) (r : ℝ) :
    f =O[atTop] (fun t : ℝ => t ^ r) := by
  have h1 : (fun t : ℝ => Real.exp (-p * t)) =O[atTop] (fun t : ℝ => t ^ (r - (N : ℝ))) :=
    (isLittleO_exp_neg_mul_rpow_atTop hp (r - (N : ℝ))).isBigO
  have hEq : (fun t : ℝ => t ^ N) =ᶠ[atTop] (fun t : ℝ => t ^ (N : ℝ)) := by
    filter_upwards with t
    rw [Real.rpow_natCast]
  have h2 : (fun t : ℝ => t ^ N) =O[atTop] (fun t : ℝ => t ^ (N : ℝ)) :=
    (Asymptotics.isBigO_refl (fun t : ℝ => t ^ (N : ℝ)) atTop).congr' hEq.symm EventuallyEq.rfl
  have h3 : (fun t : ℝ => t ^ N * Real.exp (-p * t)) =O[atTop]
      (fun t : ℝ => t ^ (N : ℝ) * t ^ (r - (N : ℝ))) := h2.mul h1
  have h4 : (fun t : ℝ => t ^ (N : ℝ) * t ^ (r - (N : ℝ))) =ᶠ[atTop] (fun t : ℝ => t ^ r) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have h5 : (fun t : ℝ => t ^ N * Real.exp (-p * t)) =O[atTop] (fun t : ℝ => t ^ r) :=
    h3.congr' EventuallyEq.rfl h4
  refine (Asymptotics.IsBigO.of_bound (max C 1) ?_).trans h5
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hnn : (0:ℝ) ≤ t ^ N * Real.exp (-p * t) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc ‖f t‖ ≤ C * (t ^ N * Real.exp (-p * t)) := h t ht
    _ ≤ max C 1 * (t ^ N * Real.exp (-p * t)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnn

end Kernels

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

/-- **The kernel-level inversion from the pointwise one.** The pointwise identity at the reflected
shape integrates, over `unitBox`, to the statement about the two kernels, with the same constant: the
integrand is periodic under the unit lattice, so the box and its reflection give the same integral. -/
private theorem rayKernel_functionalEquation_of_thetaInversion [Fintype (𝓞 K ⧸ 𝔣)]
    (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀)
    {ε₀ : ℂ} (hε₀ : ε₀ ≠ 0) (h : ThetaInversion K 𝔣 χ S 𝔞 h𝔣 x₀ ε₀) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ t ∈ Set.Ioi (0:ℝ),
      rayKernel K 𝔣 χ S 𝔞 (1 / t)
        = ε * ((t : ℂ) ^ ((nK K : ℂ) / 2)) * rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀ t := by
  have _ := hx₀
  refine ⟨ε₀, hε₀, fun t ht => ?_⟩
  have ht' : (0 : ℝ) < t := ht
  have h1t : (0 : ℝ) < 1 / t := by positivity
  calc rayKernel K 𝔣 χ S 𝔞 (1 / t)
      = ∫ u in unitBox K, rayFoldIntegrand K 𝔣 χ S 𝔞 (1 / t) u := rfl
    _ = ∫ u in unitBox K, rayFoldIntegrand K 𝔣 χ S 𝔞 (1 / t) (-u) :=
        (setIntegral_rayFoldIntegrand_neg K 𝔣 χ S 𝔞 h1t).symm
    _ = ∫ u in unitBox K, ε₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
          * (rayParityWeight K S (t, u) * rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u) := by
        refine setIntegral_congr_fun
          (MeasurableSet.univ_pi fun _ : {w : InfinitePlace K // w ≠ w₀} => measurableSet_Ico)
          fun u _ => ?_
        exact h t ht u
    _ = ε₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2)) * rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀ t := by
        rw [show (∫ u in unitBox K, ε₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
              * (rayParityWeight K S (t, u) * rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u))
            = ε₀ * ((t : ℂ) ^ ((nK K : ℂ) / 2))
              * ∫ u in unitBox K,
                  (rayParityWeight K S (t, u) * rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u)
            from integral_const_mul _ _]
        rfl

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
    rw [ite_eq_left hz0]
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
        exact ite_eq_right hz0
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

/-- **The pointwise coset–Poisson inversion, with its constant.** The constant is
`uWeight x₀ · (±i)^{|S|} · rayScale^{-(nK/2+|S|)} · covol(𝔣𝔞)^{-1}`; the hypothesis `hpol` is the
vanishing of the polar term `rayPolyWeight K S 0 · ∑_a chiFin a` that the inversion leaves behind.
The proof is `thetaInversionGen_holds` with the polar product rewritten to `0`; it needs the
modulus to be proper (`𝔣 ≠ ⊤`), exactly as the pin's `rayFoldMellinIntegrand_inv_gen` does, because
the coset weight `uWeight (x₀α + m)` factors through `chiFin α` only when `𝔣𝔞 ≠ 𝔞`. -/
private theorem thetaInversion_holds [Fintype (𝓞 K ⧸ 𝔣)] (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤)
    (hS : IsParity K 𝔣 χ S) (hχ : χ ≠ 1) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀)
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) = 0) :
    ∃ ε₀ : ℂ, ε₀ ≠ 0 ∧ ThetaInversion K 𝔣 χ S 𝔞 h𝔣 x₀ ε₀ := by
  have _ := hχ
  exact exists_thetaInversion_of_gen K 𝔣 χ S 𝔞 h𝔣 hpol
    (thetaInversionGen_holds K 𝔣 χ S 𝔞 h𝔣 h𝔣' hS hx₀)

section Continuity

variable {K : Type} [Field K] [NumberField K]
variable {𝔣 : Ideal (𝓞 K)} {χ : NarrowRayClassGroup K 𝔣 →* ℂ}
variable {S : Finset {w : InfinitePlace K // IsReal w}}
variable {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}

/-- The Gaussian factor of a θ-summand as a function of the archimedean point `(t, u)`. -/
private theorem continuous_rayGaussFactor (s : ℝ) (x : K) :
    Continuous fun p : ℝ × logSpace K =>
      cexp ((-(π * s * ∑ w : InfinitePlace K, placeParam K p w * (w x) ^ 2) : ℝ) : ℂ) := by
  refine Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (Continuous.neg ?_))
  refine continuous_const.mul (continuous_finsetSum _ fun w _ => ?_)
  exact ((continuous_apply w).comp (continuous_placeParam K)).mul continuous_const

/-- The Gaussian factor of a dual θ-summand as a function of the archimedean point `(t, u)`. -/
private theorem continuous_rayDualGaussFactor (s : ℝ) (x : K) :
    Continuous fun p : ℝ × logSpace K => cexp ((-(π * s * ∑ w : InfinitePlace K,
      (mult w : ℝ) ^ 2 * placeParam K p w * (w x) ^ 2) : ℝ) : ℂ) := by
  refine Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (Continuous.neg ?_))
  refine continuous_const.mul (continuous_finsetSum _ fun w _ => ?_)
  have h1 : Continuous fun _ : ℝ × logSpace K => ((mult w : ℝ) ^ 2) := continuous_const
  have h2 : Continuous fun _ : ℝ × logSpace K => (((w : InfinitePlace K) x) ^ 2) := continuous_const
  have h3 := h1.mul (((continuous_apply w).comp (continuous_placeParam K)).mul h2)
  refine h3.congr fun p => ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  ring

/-- Each summand of the dual reindexed θ-series is continuous in the archimedean point. -/
private theorem continuous_rayDualFamily (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (wt : K → ℂ) (s : ℝ)
    (v : Fin (nK K) → ℤ) :
    Continuous fun p : ℝ × logSpace K => rayDualFamily K S I wt s p.1 p.2 v := by
  have hg : Continuous fun p : ℝ × logSpace K => cexp ((-(π * s * ∑ w : InfinitePlace K,
      (mult w : ℝ) ^ 2 * placeParam K p w * (w ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
        : Submodule (𝓞 K) K)) : K))) ^ 2) : ℝ) : ℂ) :=
    continuous_rayDualGaussFactor s _
  have hc : Continuous fun p : ℝ × logSpace K =>
      wt ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K))
        * rayPolyWeight K S ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
          : Submodule (𝓞 K) K)) : K)) :=
    continuous_const.mul continuous_const
  exact hc.mul hg

/-- Each summand of the reindexed θ-series is continuous in the archimedean point. -/
private theorem continuous_thetaFamily (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (wt : K → ℂ) (s : ℝ)
    (v : Fin (nK K) → ℤ) :
    Continuous fun p : ℝ × logSpace K => thetaFamily K S I wt s p.1 p.2 v := by
  have hg : Continuous fun p : ℝ × logSpace K => cexp ((-(π * s * ∑ w : InfinitePlace K,
      placeParam K p w * (w ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
        : Submodule (𝓞 K) K)) : K))) ^ 2) : ℝ) : ℂ) :=
    continuous_rayGaussFactor s _
  have hc : Continuous fun p : ℝ × logSpace K =>
      wt ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K))
        * rayPolyWeight K S ((((latEquiv K I).symm v : ↥((I : FractionalIdeal (𝓞 K)⁰ K)
          : Submodule (𝓞 K) K)) : K)) :=
    continuous_const.mul continuous_const
  exact hc.mul hg

/-- The parity weight is continuous in the archimedean point. -/
private theorem continuous_rayParityWeight :
    Continuous fun p : ℝ × logSpace K => rayParityWeight K S p := by
  simp only [rayParityWeight]
  exact continuous_finsetProd _ fun v _ =>
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((continuous_apply v.1).comp (continuous_placeParam K)))

/-- The single-summand Gaussian bound with the scale pinned at the base point `a`. -/
private theorem norm_thetaFamily_le_base {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {wt : K → ℂ}
    {b s cK : ℝ} (hb : ∀ x, ‖wt x‖ ≤ b) (hb0 : 0 ≤ b) (hs : 0 < s) (hcK : 0 < cK)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) {u : logSpace K} (hu : ∀ w, cK ≤ unitPart K u w)
    (v : Fin (nK K) → ℤ) :
    ‖thetaFamily K S I wt s t u v‖
      ≤ b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card
          * Real.exp (-(π * s * cK * a / 2 * latQ K I v)) := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have h := norm_thetaFamily_le (S := S) (I := I) (wt := wt) hb hb0 hs hcK hu ht v
  rw [neg_mul] at h
  have hμle : π * s * cK * a / 2 ≤ π * s * cK * t / 2 := by
    have h1 : π * s * cK * a ≤ π * s * cK * t :=
      mul_le_mul_of_nonneg_left hat (by positivity)
    linarith
  have hcard : (1 + 1 / (π * s * cK * t / 2)) ^ S.card
      ≤ (1 + 1 / (π * s * cK * a / 2)) ^ S.card := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h := one_div_le_one_div_of_le (by positivity) hμle
    linarith
  have hexp : Real.exp (-(π * s * cK * t / 2 * latQ K I v))
      ≤ Real.exp (-(π * s * cK * a / 2 * latQ K I v)) := by
    refine Real.exp_le_exp.mpr ?_
    have hQ0 := latQ_nonneg' I v
    nlinarith
  have hcoef : (0:ℝ) ≤ b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card :=
    mul_nonneg hb0 (by positivity)
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hcard hb0) hexp (Real.exp_pos _).le hcoef)

/-- The single-summand dual Gaussian bound with the scale pinned at the base point `a`. -/
private theorem norm_rayDualFamily_le_base {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {wt : K → ℂ}
    {b s cK : ℝ} (hb : ∀ x, ‖wt x‖ ≤ b) (hb0 : 0 ≤ b) (hs : 0 < s) (hcK : 0 < cK)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) {u : logSpace K} (hu : ∀ w, cK ≤ unitPart K u w)
    (v : Fin (nK K) → ℤ) :
    ‖rayDualFamily K S I wt s t u v‖
      ≤ b * (1 + 1 / (π * s * cK * a / 2)) ^ S.card
          * Real.exp (-(π * s * cK * a / 2 * latQ K I v)) :=
  (norm_rayDualFamily_le_thetaFamily (S := S) (I := I) hs (lt_of_lt_of_le ha hat) v).trans
    (norm_thetaFamily_le_base (S := S) (I := I) (wt := wt) hb hb0 hs hcK ha hat hu v)

/-- The parity weight is uniformly bounded on a compact interval of norms, inside the unit box. -/
private theorem norm_rayParityWeight_le_on_Icc (U : ℝ)
    (hU : ∀ u : logSpace K,
      u ∈ (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => Set.Icc (0:ℝ) 1) →
      ∀ v : InfinitePlace K, unitPart K u v ≤ U)
    {a b : ℝ} (hb : 0 < b) {t : ℝ} (ht : t ∈ Set.Icc a b)
    {u : logSpace K} (hu : u ∈ unitBox K) :
    ‖rayParityWeight K S (t, u)‖ ≤ ((max U 1) * (max b 1)) ^ S.card := by
  have hX1 : (1:ℝ) ≤ (max U 1) * (max b 1) := by
    have h1 : (1:ℝ) ≤ max U 1 := le_max_right _ _
    have h2 : (1:ℝ) ≤ max b 1 := le_max_right _ _
    nlinarith
  have hterm : ∀ v ∈ S, ‖((Real.sqrt (placeParam K (t, u) v.1) : ℝ) : ℂ)‖
      ≤ (max U 1) * (max b 1) := by
    intro v _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have huI : u ∈ (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => Set.Icc (0:ℝ) 1) :=
      fun i hi => Ico_subset_Icc_self (hu i hi)
    have h1 : placeParam K (t, u) v.1 ≤ (max U 1) * (max b 1) := by
      rw [placeParam]
      calc t * unitPart K u v.1 ≤ (max b 1) * (max U 1) :=
            mul_le_mul (ht.2.trans (le_max_left b 1))
              (le_trans (hU u huI v.1) (le_max_left U 1))
              (unitPart_pos K u v.1).le (by positivity)
        _ = (max U 1) * (max b 1) := by ring
    calc Real.sqrt (placeParam K (t, u) v.1)
        ≤ Real.sqrt (((max U 1) * (max b 1)) * ((max U 1) * (max b 1))) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (max U 1) * (max b 1) := Real.sqrt_mul_self (by linarith)
  have h := prod_le_prod_nonneg S (f := fun v => ‖((Real.sqrt (placeParam K (t, u) v.1) : ℝ) : ℂ)‖)
    (g := fun _ => (max U 1) * (max b 1)) (fun v _ => norm_nonneg _) hterm
  rw [rayParityWeight, Complex.norm_prod]
  refine le_trans h (le_of_eq ?_)
  rw [Finset.prod_const]

/-- The θ-series is jointly continuous on a compact interval of norms above the unit box. -/
private theorem continuousOn_rayTheta_integrand (h𝔣 : 𝔣 ≠ ⊥) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun q : ℝ × logSpace K =>
      rayParityWeight K S q * rayTheta K 𝔣 χ S 𝔞 q.1 q.2) (Set.Icc a b ×ˢ unitBox K) := by
  obtain ⟨cK, hcK, hLB⟩ := unitPart_lower_bound K
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower (K := K) 𝔞
  have hs : (0:ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hmaj : Summable fun v : Fin (nK K) → ℤ =>
      (1 + 1 / (π * rayScale K 𝔣 𝔞 * cK * a / 2)) ^ S.card
        * Real.exp (-(π * rayScale K 𝔣 𝔞 * cK * a / 2 * latQ K 𝔞 v)) :=
    (summable_exp_latQ (I := 𝔞) (by positivity) hlam hQ).mul_left _
  refine ContinuousOn.mul continuous_rayParityWeight.continuousOn ?_
  have hfun : (fun q : ℝ × logSpace K => rayTheta K 𝔣 χ S 𝔞 q.1 q.2)
      = fun q : ℝ × logSpace K =>
          ∑' v : Fin (nK K) → ℤ, thetaFamily K S 𝔞 (uWeight K 𝔣 χ S 𝔞) (rayScale K 𝔣 𝔞) q.1 q.2 v := by
    funext q
    exact rayTheta_eq_tsum_thetaFamily K 𝔣 χ S 𝔞 q.1 q.2
  rw [hfun]
  refine continuousOn_tsum (fun v =>
    (continuous_thetaFamily (S := S) (I := 𝔞) (uWeight K 𝔣 χ S 𝔞) (rayScale K 𝔣 𝔞) v).continuousOn)
    hmaj (fun v q hq => ?_)
  have hu : ∀ w, cK ≤ unitPart K q.2 w :=
    fun w => hLB q.2 (fun i hi => Ico_subset_Icc_self (hq.2 i hi)) w
  have h := norm_thetaFamily_le_base (S := S) (I := 𝔞) (wt := uWeight K 𝔣 χ S 𝔞) (b := 1)
    (fun x => norm_uWeight_le_one h𝔣 x) zero_le_one hs hcK ha hq.1.1 hu v
  simpa using h

/-- The dual θ-series is jointly continuous on a compact interval of norms above the unit box. -/
private theorem continuousOn_rayDualTheta_integrand (h𝔣 : 𝔣 ≠ ⊥) (x₀ : K) {a b : ℝ}
    (ha : 0 < a) :
    ContinuousOn (fun q : ℝ × logSpace K =>
      rayParityWeight K S q * rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ q.1 q.2)
      (Set.Icc a b ×ˢ unitBox K) := by
  set wt : K → ℂ := fun x => if x = 0 then 0 else gaussSummand K 𝔣 χ S h𝔣 (x₀ * x)
  obtain ⟨b', hb'0, hb'⟩ := exists_gaussSummand_bound (S := S) h𝔣
  obtain ⟨cK, hcK, hLB⟩ := unitPart_lower_bound K
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower (K := K) (rayDualIdeal K 𝔣 𝔞 h𝔣)
  have hs : (0:ℝ) < (rayScale K 𝔣 𝔞)⁻¹ := inv_pos.mpr (rayScale_pos K 𝔣 𝔞 h𝔣)
  have hwt : ∀ x : K, ‖wt x‖ ≤ b' := by
    intro x
    by_cases hx : x = 0
    · have hxb : wt x = 0 := ite_eq_left hx
      rw [hxb, norm_zero]; exact hb'0
    · have hxb : wt x = gaussSummand K 𝔣 χ S h𝔣 (x₀ * x) := ite_eq_right hx
      rw [hxb]; exact hb' (x₀ * x)
  have hmaj : Summable fun v : Fin (nK K) → ℤ =>
      b' * (1 + 1 / (π * (rayScale K 𝔣 𝔞)⁻¹ * cK * a / 2)) ^ S.card
        * Real.exp (-(π * (rayScale K 𝔣 𝔞)⁻¹ * cK * a / 2 * latQ K (rayDualIdeal K 𝔣 𝔞 h𝔣) v)) :=
    (summable_exp_latQ (I := rayDualIdeal K 𝔣 𝔞 h𝔣) (by positivity) hlam hQ).mul_left _
  refine ContinuousOn.mul continuous_rayParityWeight.continuousOn ?_
  have hfun : (fun q : ℝ × logSpace K => rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ q.1 q.2)
      = fun q : ℝ × logSpace K => ∑' v : Fin (nK K) → ℤ,
          rayDualFamily K S (rayDualIdeal K 𝔣 𝔞 h𝔣) wt ((rayScale K 𝔣 𝔞)⁻¹) q.1 q.2 v := by
    funext q
    exact rayDualTheta_eq_tsum_rayDualFamily (S := S) (𝔞 := 𝔞) h𝔣 x₀ q.1 q.2
  rw [hfun]
  refine continuousOn_tsum (fun v =>
    (continuous_rayDualFamily (S := S) (I := rayDualIdeal K 𝔣 𝔞 h𝔣) wt ((rayScale K 𝔣 𝔞)⁻¹) v).continuousOn)
    hmaj (fun v q hq => ?_)
  have hu : ∀ w, cK ≤ unitPart K q.2 w :=
    fun w => hLB q.2 (fun i hi => Ico_subset_Icc_self (hq.2 i hi)) w
  exact norm_rayDualFamily_le_base (S := S) (I := rayDualIdeal K 𝔣 𝔞 h𝔣) (wt := wt) (b := b')
    hwt hb'0 hs hcK ha hq.1.1 hu v

/-- Continuity of the averaged kernel from a locally uniformly bounded jointly continuous θ-series. -/
private theorem continuousOn_kernel (Θ : ℝ → logSpace K → ℂ)
    (hcont : ∀ a b : ℝ, 0 < a → ContinuousOn (fun q : ℝ × logSpace K =>
      rayParityWeight K S q * Θ q.1 q.2) (Set.Icc a b ×ˢ unitBox K))
    (hbound : ∀ a : ℝ, 0 < a → ∃ C p : ℝ, 0 < p ∧ ∀ t : ℝ, a ≤ t → ∀ u ∈ unitBox K,
      ‖Θ t u‖ ≤ C * Real.exp (-p * t)) :
    ContinuousOn (fun t : ℝ => ∫ u in unitBox K, rayParityWeight K S (t, u) * Θ t u)
      (Set.Ioi 0) := by
  have hfin : IsFiniteMeasure (volume.restrict (unitBox K)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_unitBox_lt_top K⟩
  have hbox : MeasurableSet (unitBox K) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  obtain ⟨U, hU0, hU⟩ := exists_unitPart_upper (K := K)
  intro t₀ ht₀
  have ht₀' : (0:ℝ) < t₀ := ht₀
  set a : ℝ := t₀ / 2 with ha_def
  set b : ℝ := t₀ + 1 with hb_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hb : 0 < b := by rw [hb_def]; linarith
  have hsnhds : Set.Icc a b ∈ 𝓝 t₀ := Icc_mem_nhds (by rw [ha_def]; linarith)
    (by rw [hb_def]; linarith)
  obtain ⟨C, p, hp, hC⟩ := hbound a ha
  set C' : ℝ := max C 0 with hC'_def
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hdom : ∀ t ∈ Set.Icc a b, ∀ u ∈ unitBox K,
      ‖rayParityWeight K S (t, u) * Θ t u‖
        ≤ ((max U 1) * (max b 1)) ^ S.card * (C' * Real.exp (-p * a)) := by
    intro t ht u hu
    have hpar := norm_rayParityWeight_le_on_Icc (S := S) U hU hb ht hu
    have hexp : Real.exp (-p * t) ≤ Real.exp (-p * a) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hp, ht.1]
    have hth : ‖Θ t u‖ ≤ C' * Real.exp (-p * a) := by
      refine (hC t ht.1 u hu).trans ?_
      calc C * Real.exp (-p * t) ≤ C' * Real.exp (-p * t) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le
        _ ≤ C' * Real.exp (-p * a) := mul_le_mul_of_nonneg_left hexp hC'0
    rw [norm_mul]
    exact mul_le_mul hpar hth (norm_nonneg _) (by positivity)
  have hcontOn : ContinuousOn (fun t : ℝ => ∫ u in unitBox K,
      rayParityWeight K S (t, u) * Θ t u) (Set.Icc a b) := by
    refine continuousOn_of_dominated (bound := fun _ : logSpace K =>
        ((max U 1) * (max b 1)) ^ S.card * (C' * Real.exp (-p * a)))
      (μ := volume.restrict (unitBox K)) ?_ ?_ ?_ ?_
    · intro t ht
      have hslice : ContinuousOn (fun u : logSpace K => rayParityWeight K S (t, u) * Θ t u)
          (unitBox K) := by
        refine ContinuousOn.comp (t := Set.Icc a b ×ˢ unitBox K) (hcont a b ha) ?_ ?_
        · exact (continuous_const.prodMk continuous_id).continuousOn
        · intro u hu; exact ⟨ht, hu⟩
      exact hslice.aestronglyMeasurable hbox
    · intro t ht
      exact ae_restrict_of_forall_mem hbox (fun u hu => hdom t ht u hu)
    · exact integrable_const _
    · refine ae_restrict_of_forall_mem hbox (fun u hu => ?_)
      refine ContinuousOn.comp (t := Set.Icc a b ×ˢ unitBox K) (hcont a b ha) ?_ ?_
      · exact (continuous_id.prodMk continuous_const).continuousOn
      · intro t ht; exact ⟨ht, hu⟩
  exact (hcontOn t₀ ⟨by rw [ha_def]; linarith, by rw [hb_def]; linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds hsnhds)

end Continuity

open NumberField.mixedEmbedding.fundamentalCone

/-! ### The unfold: the kernel's Mellin transform as an orbit sum -/

/-- The `i`-th fundamental unit, indexed by the shape coordinates rather than by `Fin (rank K)`. -/
private noncomputable def rayFundUnit (i : {w : InfinitePlace K // w ≠ w₀}) : (𝓞 K)ˣ :=
  fundSystem K (equivFinRank.symm i)

/-- The positive scalar `∏_{v∈S} v η` that the parity weight picks up under the shape translation by
the basis vector `i`, `η = rayFundUnit i`. -/
private noncomputable def rayFundScale (i : {w : InfinitePlace K // w ≠ w₀}) : ℂ :=
  ∏ v ∈ S, ((((v.1 : InfinitePlace K) ((rayFundUnit K i : 𝓞 K) : K)) : ℝ) : ℂ)

/-- The θ-summand of the kernel's Mellin integrand at a fixed lattice element `a`: the Mellin weight
of the kernel times the χ-weighted polynomial weight times the Gaussian at `a`. -/
noncomputable def rayMellinSummand (s : ℂ) (a : K) (p : ℝ × logSpace K) : ℂ :=
  rayMellinWeight K S s p
    * (uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a
        * cexp ((-(π * rayScale K 𝔣 𝔞
            * ∑ w : InfinitePlace K, placeParam K p w * (w a) ^ 2) : ℝ) : ℂ))

/-- The Mellin weight is the power of the norm coordinate times the parity weight. -/
private theorem rayMellinWeight_eq_cpow_mul_rayParityWeight (s : ℂ) (p : ℝ × logSpace K) :
    rayMellinWeight K S s p
      = ((p.1 : ℝ) : ℂ) ^ ((nK K : ℂ) * s / 2 - 1) * rayParityWeight K S p := rfl

/-- The summand vanishes at the origin: `uWeight` is read through `chiIdeal`, which is `0` at the
zero ideal. -/
private theorem rayMellinSummand_zero (s : ℂ) (p : ℝ × logSpace K) :
    rayMellinSummand K 𝔣 χ S 𝔞 s (0 : K) p = 0 := by
  simp only [rayMellinSummand, uWeight_zero, zero_mul, mul_zero]

/-- The summand only depends on the element through the collapsed weight `uWeight · rayPolyWeight`
and the quadratic form. -/
private theorem rayMellinSummand_congr {s : ℂ} {a a' : K} {p : ℝ × logSpace K}
    (hw : uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a
      = uWeight K 𝔣 χ S 𝔞 a' * rayPolyWeight K S a')
    (hq : (∑ w : InfinitePlace K, placeParam K p w * (w a) ^ 2)
      = ∑ w : InfinitePlace K, placeParam K p w * (w a') ^ 2) :
    rayMellinSummand K 𝔣 χ S 𝔞 s a p = rayMellinSummand K 𝔣 χ S 𝔞 s a' p := by
  unfold rayMellinSummand
  rw [hw, hq]

/-- The kernel's Mellin integrand is the lattice sum of the per-element summands. -/
private theorem rayMellinWeight_mul_rayTheta_eq_tsum (s : ℂ) (t : ℝ) (u : logSpace K) :
    rayMellinWeight K S s (t, u) * rayTheta K 𝔣 χ S 𝔞 t u
      = ∑' x : rayLat K 𝔞, rayMellinSummand K 𝔣 χ S 𝔞 s (x : K) (t, u) := by
  have hth : rayTheta K 𝔣 χ S 𝔞 t u
      = ∑' x : rayLat K 𝔞, (uWeight K 𝔣 χ S 𝔞 (x : K) * rayPolyWeight K S (x : K)
          * cexp ((-(π * rayScale K 𝔣 𝔞 * ∑ w : InfinitePlace K,
              placeParam K (t, u) w * (w (x : K)) ^ 2) : ℝ) : ℂ)) := rfl
  rw [hth, ← tsum_mul_left]
  exact tsum_congr fun x => by unfold rayMellinSummand; ring

/-- The nonzero lattice elements, as a subtype of `K`. -/
private noncomputable def rayLatNonzeroEquiv :
    {x : rayLat K 𝔞 // (x : K) ≠ 0} ≃ nonzeroIdeal K 𝔞 where
  toFun x := ⟨(x.1 : K), x.1.2, x.2⟩
  invFun a := ⟨⟨(a : K), a.2.1⟩, a.2.2⟩
  left_inv x := by ext; rfl
  right_inv a := by ext; rfl

/-- The lattice sum of the summands is the sum over the **nonzero** lattice elements. -/
private theorem rayMellinSummand_tsum_eq_nonzero (s : ℂ) (p : ℝ × logSpace K) :
    (∑' x : rayLat K 𝔞, rayMellinSummand K 𝔣 χ S 𝔞 s (x : K) p)
      = ∑' a : nonzeroIdeal K 𝔞, rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p := by
  have hsupp : Function.support (fun x : rayLat K 𝔞 =>
      rayMellinSummand K 𝔣 χ S 𝔞 s (x : K) p)
      ⊆ {x : rayLat K 𝔞 | (x : K) ≠ 0} := by
    intro x hx h0
    have h0' : x = 0 := Subtype.ext h0
    exact hx (by rw [h0']; exact rayMellinSummand_zero K 𝔣 χ S 𝔞 s p)
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  exact (rayLatNonzeroEquiv K 𝔞).tsum_eq
    (fun a : nonzeroIdeal K 𝔞 => rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p)

/-- The χ-weighted weight under a unit: the character and the sign are unit-invariant, so only the
positive factor `∏_{v∈S} v η` changes. -/
private theorem uWeight_mul_rayPolyWeight_unit (η : (𝓞 K)ˣ) (a : K) :
    uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a
      = (∏ v ∈ S, ((((v.1 : InfinitePlace K) ((η : 𝓞 K) : K)) : ℝ) : ℂ))⁻¹
        * (uWeight K 𝔣 χ S 𝔞 (((η : 𝓞 K) : K) * a)
            * rayPolyWeight K S (((η : 𝓞 K) : K) * a)) := by
  have hchi : chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰
        (((η : 𝓞 K) : K) * a)
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
      = chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ a
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) :=
    chiIdeal_unit_mul K 𝔣 χ 𝔞 η a
  have hsp : signAt K S (((η : 𝓞 K) : K) * a) * rayPolyWeight K S (((η : 𝓞 K) : K) * a)
      = (∏ v ∈ S, ((((v.1 : InfinitePlace K) ((η : 𝓞 K) : K)) : ℝ) : ℂ))
        * (signAt K S a * rayPolyWeight K S a) :=
    signAt_mul_rayPolyWeight_mul K S η a
  have hkey : uWeight K 𝔣 χ S 𝔞 (((η : 𝓞 K) : K) * a)
        * rayPolyWeight K S (((η : 𝓞 K) : K) * a)
      = (∏ v ∈ S, ((((v.1 : InfinitePlace K) ((η : 𝓞 K) : K)) : ℝ) : ℂ))
        * (uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a) := by
    unfold uWeight
    rw [hchi, mul_assoc, hsp]
    ring
  rw [hkey, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun v _ =>
    Complex.ofReal_ne_zero.mpr (pos_iff.mpr (by simp)).ne'

/-- **Shape periodicity of the summand**: translating the shape coordinate by the `i`-th basis vector
of the unit lattice is the same as multiplying the lattice element by the `i`-th fundamental unit.
The parity weight picks up `∏_{v∈S} v η` and the collapsed weight `uWeight · rayPolyWeight` loses
exactly its reciprocal. -/
private theorem rayMellinSummand_add_single {s : ℂ} {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (u : logSpace K) (a : K) :
    rayMellinSummand K 𝔣 χ S 𝔞 s a (t, u + Pi.single i 1)
      = rayMellinSummand K 𝔣 χ S 𝔞 s (((rayFundUnit K i : 𝓞 K) : K) * a) (t, u) := by
  have hcf0 : rayFundScale K S i ≠ 0 := by
    rw [rayFundScale]
    exact Finset.prod_ne_zero_iff.mpr fun v _ =>
      Complex.ofReal_ne_zero.mpr (pos_iff.mpr (by simp)).ne'
  have hquad : (∑ w : InfinitePlace K, placeParam K (t, u + Pi.single i 1) w * (w a) ^ 2)
      = ∑ w : InfinitePlace K, placeParam K (t, u) w
          * (w (((rayFundUnit K i : 𝓞 K) : K) * a)) ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [placeParam_add_single_sq K ht i u w, rayFundUnit, map_mul]
    ring
  have hmw : rayMellinWeight K S s (t, u + Pi.single i 1)
      = rayMellinWeight K S s (t, u) * rayFundScale K S i := by
    rw [rayMellinWeight_eq_cpow_mul_rayParityWeight,
      rayMellinWeight_eq_cpow_mul_rayParityWeight,
      rayParityWeight_add_single K S ht i u, rayFundScale, rayFundUnit]
    ring
  have hwt : uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a
      = (rayFundScale K S i)⁻¹
        * (uWeight K 𝔣 χ S 𝔞 (((rayFundUnit K i : 𝓞 K) : K) * a)
            * rayPolyWeight K S (((rayFundUnit K i : 𝓞 K) : K) * a)) := by
    rw [rayFundScale, rayFundUnit]
    exact uWeight_mul_rayPolyWeight_unit K 𝔣 χ S 𝔞 (rayFundUnit K i) a
  have hkey : rayFundScale K S i * (rayFundScale K S i)⁻¹ = 1 := mul_inv_cancel₀ hcf0
  unfold rayMellinSummand
  rw [hmw, hquad, hwt]
  have hstep : ∀ (P W G CF : ℂ), CF * CF⁻¹ = 1 →
      (P * CF) * (CF⁻¹ * W * G) = P * (W * G) := by
    intro P W G CF h
    calc (P * CF) * (CF⁻¹ * W * G) = P * (CF * CF⁻¹) * (W * G) := by ring
      _ = P * (W * G) := by rw [h, mul_one]
  exact hstep _ _ _ _ hkey

/-- The inverse of the shape periodicity: translating by the basis vector and multiplying by the
inverse fundamental unit. -/
private theorem rayMellinSummand_add_single_inv {s : ℂ} {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (u : logSpace K) (a : K) :
    rayMellinSummand K 𝔣 χ S 𝔞 s
        (((((rayFundUnit K i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * a) (t, u + Pi.single i 1)
      = rayMellinSummand K 𝔣 χ S 𝔞 s a (t, u) := by
  rw [rayMellinSummand_add_single K 𝔣 χ S 𝔞 (s := s) ht i u
    (((((rayFundUnit K i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * a)]
  congr 1
  have hη : (((rayFundUnit K i : (𝓞 K)ˣ) : 𝓞 K) : K)
      * (((((rayFundUnit K i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [← mul_assoc, hη, one_mul]

/-- Torsion units do not move the summand: they have place value `1` everywhere. -/
private theorem rayMellinSummand_torsion {s : ℂ} (ζ : torsion K) (a : K)
    (p : ℝ × logSpace K) :
    rayMellinSummand K 𝔣 χ S 𝔞 s (((ζ : (𝓞 K)ˣ) : 𝓞 K) • a) p
      = rayMellinSummand K 𝔣 χ S 𝔞 s a p := by
  have hζ : ∀ w : InfinitePlace K, w (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := fun w => by
    simpa using (mem_torsion K).mp ζ.2 w
  have hsmul : (((ζ : (𝓞 K)ˣ) : 𝓞 K) • a) = ((((ζ : (𝓞 K)ˣ) : 𝓞 K)) : K) * a := rfl
  have hprod : (∏ v ∈ S, ((((v.1 : InfinitePlace K)
      (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K)) : ℝ) : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun v _ => ?_
    rw [hζ v.1]
    norm_num
  have hq : (∑ w : InfinitePlace K,
        placeParam K p w * (w ((((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) * a)) ^ 2)
      = ∑ w : InfinitePlace K, placeParam K p w * (w a) ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, hζ w, one_mul]
  have hw : uWeight K 𝔣 χ S 𝔞 ((((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) * a)
        * rayPolyWeight K S ((((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) * a)
      = uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a := by
    rw [uWeight_mul_rayPolyWeight_unit K 𝔣 χ S 𝔞 (ζ : (𝓞 K)ˣ) a, hprod, inv_one, one_mul]
  rw [hsmul, rayMellinSummand_congr K 𝔣 χ S 𝔞 (s := s) hw hq]

/-- A positive shift by `N` basis steps, paid for by the `N`-th power of the fundamental unit. -/
private theorem rayMellinSummand_pow_single {s : ℂ} {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (v : logSpace K) (b : K) (N : ℕ) :
    rayMellinSummand K 𝔣 χ S 𝔞 s
        ((((rayFundUnit K i ^ N : (𝓞 K)ˣ) : 𝓞 K) : K) * b) (t, v)
      = rayMellinSummand K 𝔣 χ S 𝔞 s b (t, v + (N : ℝ) • Pi.single i 1) := by
  induction N generalizing b with
  | zero => simp
  | succ N ih =>
    have hη : (((rayFundUnit K i ^ (N + 1) : (𝓞 K)ˣ) : 𝓞 K) : K)
        = (((rayFundUnit K i ^ N : (𝓞 K)ˣ) : 𝓞 K) : K)
          * (((rayFundUnit K i : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      rw [pow_succ, Units.val_mul]
      push_cast
      ring
    have hpt : v + (((N : ℕ) + 1 : ℕ) : ℝ) • Pi.single i (1:ℝ)
        = (v + (N : ℝ) • Pi.single i (1:ℝ)) + Pi.single i (1:ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
    rw [hη, mul_assoc, ih, hpt, rayMellinSummand_add_single]
    exact ht

/-- The solved form of the negative single step: multiplying by the inverse fundamental unit is the
same as shifting the shape coordinate down by the basis vector. -/
private theorem rayMellinSummand_inv_single {s : ℂ} {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (u : logSpace K) (a : K) :
    rayMellinSummand K 𝔣 χ S 𝔞 s
        (((((rayFundUnit K i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * a) (t, u)
      = rayMellinSummand K 𝔣 χ S 𝔞 s a (t, u - Pi.single i 1) := by
  have h := rayMellinSummand_add_single_inv K 𝔣 χ S 𝔞 (s := s) ht i
    (u - Pi.single i 1) a
  simpa only [sub_add_cancel] using h

/-- A negative shift by `N` basis steps, paid for by the `N`-th power of the inverse unit. -/
private theorem rayMellinSummand_inv_pow_single {s : ℂ} {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (v : logSpace K) (b : K) (N : ℕ) :
    rayMellinSummand K 𝔣 χ S 𝔞 s
        (((((rayFundUnit K i)⁻¹ ^ N : (𝓞 K)ˣ) : 𝓞 K) : K) * b) (t, v)
      = rayMellinSummand K 𝔣 χ S 𝔞 s b (t, v + (-(N : ℝ)) • Pi.single i 1) := by
  induction N generalizing b with
  | zero => simp
  | succ N ih =>
    have hη : (((((rayFundUnit K i)⁻¹ ^ (N + 1) : (𝓞 K)ˣ) : 𝓞 K) : K))
        = ((((rayFundUnit K i)⁻¹ ^ N : (𝓞 K)ˣ) : 𝓞 K) : K)
          * (((((rayFundUnit K i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
      rw [pow_succ, Units.val_mul]
      push_cast
      ring
    have hshift : v + (-(((N : ℕ) + 1 : ℕ) : ℝ)) • Pi.single i (1:ℝ)
        = (v + (-(N : ℝ)) • Pi.single i (1:ℝ)) - Pi.single i (1:ℝ) := by
      have hcast : (-(((N : ℕ) + 1 : ℕ) : ℝ)) = -(N : ℝ) - 1 := by
        push_cast
        ring
      rw [hcast, sub_smul, one_smul, sub_eq_add_neg]
      abel
    rw [hη, mul_assoc, ih, hshift, rayMellinSummand_inv_single]
    exact ht

/-- Iterating the single-step shape periodicity to a shift by an integer multiple of a basis vector,
with the corresponding power of the fundamental unit on the element. -/
private theorem rayMellinSummand_zsmul_single {s : ℂ} {t : ℝ} (ht : 0 < t)
    (i : {w : InfinitePlace K // w ≠ w₀}) (m : ℤ) :
    ∀ (v : logSpace K) (b : K),
      rayMellinSummand K 𝔣 χ S 𝔞 s
          ((((rayFundUnit K i ^ m : (𝓞 K)ˣ) : 𝓞 K) : K) * b) (t, v)
        = rayMellinSummand K 𝔣 χ S 𝔞 s b (t, v + ((m : ℝ)) • Pi.single i 1) := by
  rcases Int.eq_nat_or_neg m with ⟨N, hN | hN⟩
  · subst hN
    intro v b
    simpa only [zpow_natCast, Int.cast_natCast] using
      rayMellinSummand_pow_single K 𝔣 χ S 𝔞 ht i v b N
  · subst hN
    intro v b
    have hcoe : (((rayFundUnit K i ^ (-(N : ℤ)) : (𝓞 K)ˣ) : 𝓞 K) : K)
        = (((((rayFundUnit K i)⁻¹ ^ N : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
    rw [hcoe, Int.cast_neg, Int.cast_natCast]
    exact rayMellinSummand_inv_pow_single K 𝔣 χ S 𝔞 ht i v b N

/-- The shape periodicity of the summand, iterated over a finite set of unit-lattice coordinates. -/
private theorem rayMellinSummand_shift_finset {s : ℂ} {t : ℝ} (ht : 0 < t)
    (g : Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
    (T : Finset {w : InfinitePlace K // w ≠ w₀}) :
    ∀ (v : logSpace K) (b : K),
      rayMellinSummand K 𝔣 χ S 𝔞 s
          (((((∏ i ∈ T, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) : 𝓞 K) : K) * b) (t, v)
        = rayMellinSummand K 𝔣 χ S 𝔞 s b
            (t, v + ∑ i ∈ T, ((spanEquiv K g i : ℤ) : ℝ) • Pi.single i (1 : ℝ)) := by
  induction T using Finset.induction with
  | empty =>
    intro v b
    simp
  | insert j T hj ih =>
    intro v b
    have hcoe : ((((((∏ i ∈ insert j T,
          rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) : 𝓞 K) : K) * b))
        = ((((rayFundUnit K j ^ (spanEquiv K g j) : (𝓞 K)ˣ) : 𝓞 K) : K)
          * (((((∏ i ∈ T, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) : 𝓞 K) : K) * b)) := by
      rw [Finset.prod_insert hj, Units.val_mul]
      push_cast
      ring
    have hsum : v + ∑ i ∈ insert j T, ((spanEquiv K g i : ℤ) : ℝ) • Pi.single i (1 : ℝ)
        = v + (((spanEquiv K g j : ℤ) : ℝ) • Pi.single j (1 : ℝ)
          + ∑ i ∈ T, ((spanEquiv K g i : ℤ) : ℝ) • Pi.single i (1 : ℝ)) := by
      rw [Finset.sum_insert hj]
    rw [hcoe, rayMellinSummand_zsmul_single, hsum, ih, add_assoc]
    exact ht

/-- **The span form of the shape periodicity**: a shift of the shape coordinate by a lattice vector is
the multiplication of the element by the corresponding product of fundamental units. -/
private theorem rayMellinSummand_shift_span {s : ℂ} {t : ℝ} (ht : 0 < t) (u : logSpace K)
    (g : Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
    (a : K) :
    rayMellinSummand K 𝔣 χ S 𝔞 s
        (((((∏ i, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) : 𝓞 K) : K) * a) (t, u)
      = rayMellinSummand K 𝔣 χ S 𝔞 s a (t, u + (g : logSpace K)) := by
  have hg : (g : logSpace K) = ∑ i, ((spanEquiv K g i : ℤ) : ℝ) • Pi.single i (1 : ℝ) := by
    have h : g = (spanEquiv K).symm (spanEquiv K g) := ((spanEquiv K).symm_apply_apply g).symm
    conv_lhs => rw [h]
    funext j
    simp only [spanEquiv_symm_apply_coe, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hg]
  exact rayMellinSummand_shift_finset K 𝔣 χ S 𝔞 (s := s) ht g Finset.univ u a

/-- The summand is continuous on the half-space `t > 0`. -/
private theorem continuousOn_rayMellinSummand (s : ℂ) (a : K) :
    ContinuousOn (rayMellinSummand K 𝔣 χ S 𝔞 s a)
      ((Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K))) := by
  have hcpow : ContinuousOn (fun p : ℝ × logSpace K =>
      ((p.1 : ℝ) : ℂ) ^ ((nK K : ℂ) * s / 2 - 1))
      ((Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K))) := fun p hp =>
    (((Complex.continuous_ofReal.comp continuous_fst).continuousAt (x := p)).cpow
        continuousAt_const (Or.inl (by
          simp only [Function.comp_apply, Complex.ofReal_re]; exact hp.1))).continuousWithinAt
  have heq : rayMellinSummand K 𝔣 χ S 𝔞 s a = fun p : ℝ × logSpace K =>
      (((p.1 : ℝ) : ℂ) ^ ((nK K : ℂ) * s / 2 - 1) * rayParityWeight K S p)
        * (uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a
          * cexp ((-(π * rayScale K 𝔣 𝔞
              * ∑ w : InfinitePlace K, placeParam K p w * (w a) ^ 2) : ℝ) : ℂ)) := by
    funext p
    unfold rayMellinSummand rayMellinWeight rayParityWeight
    ring
  rw [heq]
  exact (hcpow.mul continuous_rayParityWeight.continuousOn).mul
    ((continuous_const.mul (continuous_rayGaussFactor (rayScale K 𝔣 𝔞) a)).continuousOn)

section RayFold

open Module MeasureTheory
open scoped Pointwise

local instance : VAddInvariantMeasure
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
    (logSpace K) volume :=
  ⟨fun _ _ _ => measure_preimage_add _ _ _⟩

local instance : Countable
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀}))) :=
  (spanEquiv K).countable_iff.mpr inferInstance

local instance instSpanProdAddActionRayFold : AddAction
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
    (ℝ × logSpace K) where
  vadd g p := (p.1, g +ᵥ p.2)
  zero_vadd p := Prod.ext rfl (zero_vadd _ p.2)
  add_vadd _g _h p := Prod.ext rfl (add_vadd _ _ p.2)

local instance instSpanProdMeasurableConstVAddRayFold : MeasurableConstVAdd
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
    (ℝ × logSpace K) :=
  ⟨fun g => measurable_fst.prodMk ((measurable_const_vadd g).comp measurable_snd)⟩

local instance instSpanProdVAddInvariantRayFold : VAddInvariantMeasure
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
    (ℝ × logSpace K) (((volume : Measure ℝ).restrict (Set.Ioi 0)).prod volume) :=
  ⟨fun g _ hs =>
    ((MeasurePreserving.id _).prod (measurePreserving_vadd g volume)).measure_preimage
      hs.nullMeasurableSet⟩

/-! ### The Tonelli bound over the lattice -/

/-- `r · e^{-r²} ≤ 1` for `r ≥ 0`. -/
private theorem mul_exp_neg_sq_le_one {r : ℝ} (hr : 0 ≤ r) : r * Real.exp (-(r ^ 2)) ≤ 1 := by
  rcases le_or_gt r 1 with h | h
  · have h1 : Real.exp (-(r ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-(r ^ 2))]
  · have h2 : r ≤ Real.exp r := by
      have h3 := Real.add_one_le_exp r
      linarith
    have h4 : Real.exp (-(r ^ 2)) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by nlinarith)
    calc r * Real.exp (-(r ^ 2)) ≤ Real.exp r * Real.exp (-r) :=
          mul_le_mul h2 h4 (Real.exp_pos _).le (Real.exp_pos r).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- A linear factor is absorbed by a half-Gaussian, with constant `1/√μ`. -/
private theorem mul_exp_neg_mul_sq_le_inv_sqrt {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) :
    r * Real.exp (-(μ * r ^ 2)) ≤ 1 / Real.sqrt μ := by
  have hspos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsq : (Real.sqrt μ * r) ^ 2 = μ * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ.le]
  have h := mul_exp_neg_sq_le_one (r := Real.sqrt μ * r) (mul_nonneg hspos.le hr)
  rw [hsq] at h
  rw [le_div_iff₀ hspos]
  calc r * Real.exp (-(μ * r ^ 2)) * Real.sqrt μ
      = (Real.sqrt μ * r) * Real.exp (-(μ * r ^ 2)) := by ring
    _ ≤ 1 := h

/-- The parity polynomial weight is absorbed by half of the Gaussian. -/
private theorem prod_place_mul_exp_neg_le {μ : ℝ} (hμ : 0 < μ) (x : K) :
    (∏ v ∈ S, (v.1 x)) * Real.exp (-(μ * ∑ v ∈ S, (v.1 x) ^ 2))
      ≤ (1 / Real.sqrt μ) ^ S.card := by
  have hfac : ∀ v ∈ S, (v.1 x) * Real.exp (-(μ * (v.1 x) ^ 2)) ≤ 1 / Real.sqrt μ :=
    fun v _ => mul_exp_neg_mul_sq_le_inv_sqrt hμ (apply_nonneg _ _)
  have hprod : (∏ v ∈ S, ((v.1 x) * Real.exp (-(μ * (v.1 x) ^ 2))))
      = (∏ v ∈ S, (v.1 x)) * Real.exp (-(μ * ∑ v ∈ S, (v.1 x) ^ 2)) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
  rw [← hprod]
  calc (∏ v ∈ S, ((v.1 x) * Real.exp (-(μ * (v.1 x) ^ 2))))
      ≤ ∏ _v ∈ S, (1 / Real.sqrt μ) :=
        prod_le_prod_nonneg S
          (fun v _ => mul_nonneg (apply_nonneg _ _) (Real.exp_pos _).le)
          (fun v hv => hfac v hv)
    _ = (1 / Real.sqrt μ) ^ S.card := by rw [Finset.prod_const]

/-- The lattice coordinates of a nonzero lattice element. -/
private noncomputable def rayLatVec (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : nonzeroIdeal K I) :
    Fin (nK K) → ℤ :=
  latEquiv K I ⟨(a : K), a.2.1⟩

/-- `∑_w (w x)²` of a nonzero lattice element, read in its lattice coordinates. -/
private theorem sum_sq_eq_latQ_rayLatVec (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (a : nonzeroIdeal K I) :
    ∑ w : InfinitePlace K, (w (a : K)) ^ 2 = latQ K I (rayLatVec K I a) := by
  have h := sum_sq_eq_latQ K I (rayLatVec K I a)
  simp only [rayLatVec, Equiv.symm_apply_apply] at h
  exact h

private theorem rayLatVec_injective (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Function.Injective (rayLatVec K I) := by
  intro a b hab
  have h : (⟨(a : K), a.2.1⟩ : rayLat K I) = ⟨(b : K), b.2.1⟩ :=
    (latEquiv K I).injective hab
  exact Subtype.ext (congrArg (fun x : rayLat K I => (x : K)) h)

/-- Per coordinate the polynomial decay is absorbed by an exponential half-Gaussian, so a power of
`∑_i v_i²` is dominated by a product of one-dimensional functions. -/
private theorem pow_neg_sum_sq_le_prod {a : ℝ} (ha : (nK K : ℝ) / 2 < a)
    {v : Fin (nK K) → ℤ} (hv : v ≠ 0) :
    (∑ i, ((v i : ℝ)) ^ 2) ^ (-a)
      ≤ 2 ^ a * ∏ i, (1 + ((v i : ℝ)) ^ 2) ^ (-(a / (nK K : ℝ))) := by
  have hn : (0 : ℝ) < (nK K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hr : 1 / 2 < a / (nK K : ℝ) := by
    rw [lt_div_iff₀ hn]
    nlinarith
  have hS1 : (1 : ℝ) ≤ ∑ i, ((v i : ℝ)) ^ 2 := one_le_sum_sq_of_ne_zero K hv
  have hSpos : (0 : ℝ) < ∑ i, ((v i : ℝ)) ^ 2 := by linarith
  have hprod1 : ∏ i, (1 + ((v i : ℝ)) ^ 2) ≤ (1 + ∑ i, ((v i : ℝ)) ^ 2) ^ (nK K) := by
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin (nK K))),
        1 + ((v i : ℝ)) ^ 2 ≤ 1 + ∑ j, ((v j : ℝ)) ^ 2 := by
      intro i _
      have h1 := Finset.single_le_sum (f := fun j => ((v j : ℝ)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      linarith
    calc ∏ i, (1 + ((v i : ℝ)) ^ 2)
        ≤ ∏ _i : Fin (nK K), (1 + ∑ j, ((v j : ℝ)) ^ 2) :=
          prod_le_prod_nonneg Finset.univ (fun i _ => by positivity)
            (fun i _ => hle i (Finset.mem_univ i))
      _ = (1 + ∑ j, ((v j : ℝ)) ^ 2) ^ (nK K) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmono : (1 + ∑ i, ((v i : ℝ)) ^ 2) ^ (-a)
      ≤ ∏ i, (1 + ((v i : ℝ)) ^ 2) ^ (-(a / (nK K : ℝ))) := by
    have hpos : (0 : ℝ) < ∏ i, (1 + ((v i : ℝ)) ^ 2) :=
      Finset.prod_pos fun i _ => by positivity
    have h1 : ((1 + ∑ i, ((v i : ℝ)) ^ 2) ^ (nK K)) ^ (-(a / (nK K : ℝ)))
        ≤ (∏ i, (1 + ((v i : ℝ)) ^ 2)) ^ (-(a / (nK K : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hpos hprod1 (by linarith)
    rw [← Real.finsetProd_rpow Finset.univ (fun i => 1 + ((v i : ℝ)) ^ 2)
      (fun i _ => by positivity)] at h1
    have hkey : (1 + ∑ i, ((v i : ℝ)) ^ 2) ^ (-a)
        = ((1 + ∑ i, ((v i : ℝ)) ^ 2) ^ (nK K)) ^ (-(a / (nK K : ℝ))) := by
      rw [← Real.rpow_natCast (1 + ∑ i, ((v i : ℝ)) ^ 2) (nK K),
        ← Real.rpow_mul (by positivity)]
      congr 1
      field_simp
    rw [hkey]
    exact h1
  have hSle : (∑ i, ((v i : ℝ)) ^ 2) ^ (-a)
      ≤ (2 : ℝ) ^ a * (1 + ∑ i, ((v i : ℝ)) ^ 2) ^ (-a) := by
    have hmono2 : ((2 : ℝ) * ∑ i, ((v i : ℝ)) ^ 2) ^ (-a)
        ≤ (1 + ∑ i, ((v i : ℝ)) ^ 2) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have hsplit : ((2 : ℝ) * ∑ i, ((v i : ℝ)) ^ 2) ^ (-a)
        = (2 : ℝ) ^ (-a) * (∑ i, ((v i : ℝ)) ^ 2) ^ (-a) :=
      Real.mul_rpow (by norm_num) hSpos.le
    have h2a : (2 : ℝ) ^ a * (2 : ℝ) ^ (-a) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    calc (∑ i, ((v i : ℝ)) ^ 2) ^ (-a)
        = ((2 : ℝ) ^ a * (2 : ℝ) ^ (-a)) * (∑ i, ((v i : ℝ)) ^ 2) ^ (-a) := by
          rw [h2a, one_mul]
      _ = (2 : ℝ) ^ a * (((2 : ℝ) * ∑ i, ((v i : ℝ)) ^ 2) ^ (-a)) := by rw [hsplit]; ring
      _ ≤ (2 : ℝ) ^ a * (1 + ∑ i, ((v i : ℝ)) ^ 2) ^ (-a) := by gcongr
  calc (∑ i, ((v i : ℝ)) ^ 2) ^ (-a)
      ≤ (2 : ℝ) ^ a * (1 + ∑ i, ((v i : ℝ)) ^ 2) ^ (-a) := hSle
    _ ≤ (2 : ℝ) ^ a * ∏ i, (1 + ((v i : ℝ)) ^ 2) ^ (-(a / (nK K : ℝ))) := by gcongr

/-- One-dimensional Gaussian-type summability: `∑_{k : ℤ} (1 + k²)^{-r}` converges for `r > 1/2`. -/
private theorem summable_one_add_sq_rpow_neg {r : ℝ} (hr : 1 / 2 < r) :
    Summable fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-r) := by
  have hbase : Summable fun k : ℤ => |(k : ℝ)| ^ (-(2 * r)) :=
    Real.summable_abs_int_rpow (by linarith)
  have hone : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 :=
    (hasSum_single (f := fun k : ℤ => if k = 0 then (1 : ℝ) else 0) 0
      (fun b hb => by simp [hb])).summable
  have hsum : Summable fun k : ℤ =>
      |(k : ℝ)| ^ (-(2 * r)) + (if k = 0 then (1 : ℝ) else 0) := hbase.add hone
  refine hsum.of_nonneg_of_le (fun k => Real.rpow_nonneg (by positivity) _) (fun k => ?_)
  rcases eq_or_ne k 0 with hk | hk
  · subst hk
    have hz : |((0 : ℤ) : ℝ)| ^ (-(2 * r)) = 0 := by
      have h0 : |((0 : ℤ) : ℝ)| = 0 := by simp
      rw [h0]
      exact Real.zero_rpow (by linarith)
    rw [hz, zero_add, ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right hk, add_zero]
    have hkle : |(k : ℝ)| ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by
      rw [sq_abs]
      linarith [sq_nonneg (k : ℝ)]
    calc (1 + (k : ℝ) ^ 2) ^ (-r) ≤ (|(k : ℝ)| ^ 2) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hkle (by linarith)
      _ = |(k : ℝ)| ^ (-(2 * r)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (k : ℝ))]
          congr 1
          ring_nf

/-- `∑_{v : Fin n → ℤ} (∑_i v_i²)^{-a}` converges for `a > nK/2`. -/
private theorem summable_pow_neg_sum_sq {a : ℝ} (ha : (nK K : ℝ) / 2 < a) :
    Summable fun v : Fin (nK K) → ℤ => (∑ i, ((v i : ℝ)) ^ 2) ^ (-a) := by
  have hn : (0 : ℝ) < (nK K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  set m : ℝ := (nK K : ℝ) with hm
  have hmr : (0 : ℝ) < m := by rw [hm]; exact hn
  have hr : 1 / 2 < a / m := by
    rw [lt_div_iff₀ hmr, hm]
    nlinarith
  let g : ℤ → ℝ := fun k => (1 + (k : ℝ) ^ 2) ^ (-(a / m))
  have hg_sum : Summable g := summable_one_add_sq_rpow_neg hr
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k => Real.rpow_nonneg (by positivity) _
  have hmaj : Summable fun v : Fin (nK K) → ℤ => 2 ^ a * ∏ i, g (v i) :=
    (summable_prod_fin (fun i k => hg_nonneg k) (fun _ => hg_sum)).mul_left (2 ^ a)
  refine hmaj.of_nonneg_of_le (fun v => Real.rpow_nonneg (by positivity) _) (fun v => ?_)
  rcases eq_or_ne v 0 with hv | hv
  · subst hv
    have hzero : (∑ i, (((0 : Fin (nK K) → ℤ) i : ℝ)) ^ 2) = 0 := by simp
    rw [hzero, Real.zero_rpow (by linarith : -a ≠ 0)]
    positivity
  · have h := pow_neg_sum_sq_le_prod (K := K) ha hv
    simpa [g, hm] using h

/-- The lattice sum of `(∑_w (w x)²)^{-a}` converges for `a > nK/2`. -/
private theorem summable_rpow_neg_latQ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {a : ℝ}
    (ha : (nK K : ℝ) / 2 < a) :
    Summable fun v : Fin (nK K) → ℤ => (latQ K I v) ^ (-a) := by
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower I
  have hmaj : Summable fun v : Fin (nK K) → ℤ => (∑ i, ((v i : ℝ)) ^ 2) ^ (-a) :=
    summable_pow_neg_sum_sq (K := K) ha
  have h2a : (0 : ℝ) < a := by
    have h3 : (0 : ℝ) < (nK K : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    linarith
  have hneg : -a ≤ 0 := by linarith
  have hz : latQ K I (0 : Fin (nK K) → ℤ) = 0 := by
    rw [← sum_sq_eq_latQ K I (0 : Fin (nK K) → ℤ), latEquiv_symm_zero I, Submodule.coe_zero]
    simp
  refine (hmaj.mul_left (lam ^ (-a))).of_nonneg_of_le
    (fun v => Real.rpow_nonneg (latQ_nonneg' I v) _) (fun v => ?_)
  rcases eq_or_ne v 0 with hv | hv
  · subst hv
    have h0 : (∑ i, (((0 : Fin (nK K) → ℤ) i : ℝ)) ^ 2) = 0 := by simp
    rw [hz, h0]
    simp [Real.zero_rpow (by linarith : -a ≠ 0)]
  · have hSpos : (0 : ℝ) < ∑ i, ((v i : ℝ)) ^ 2 := by
      have h1 := one_le_sum_sq_of_ne_zero K hv
      linarith
    have hQS : lam * ∑ i, ((v i : ℝ)) ^ 2 ≤ latQ K I v := hQ v
    have hQSpos : (0 : ℝ) < lam * ∑ i, ((v i : ℝ)) ^ 2 := mul_pos hlam hSpos
    calc (latQ K I v) ^ (-a)
        ≤ (lam * ∑ i, ((v i : ℝ)) ^ 2) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos hQSpos hQS hneg
      _ = lam ^ (-a) * (∑ i, ((v i : ℝ)) ^ 2) ^ (-a) := Real.mul_rpow hlam.le hSpos.le

/-- **The Tonelli bound behind the box unfold.** For `1 < s.re` the double sum of the `L¹` norms of
the Mellin summands over the lattice and over the norm–shape box is finite. The polynomial weight
`∏_{v∈S} x_v` is absorbed by half of the Gaussian at the places of `S`, with constant of the shape
`(1/√(π c cK t/2))^{|S|}`, which cancels the `(√t)^{|S|}` of the Mellin weight; the Gaussian that
survives is in the full quadratic form `∑_w (w x)²`, whose `t`-integral is
`Γ(nKs/2) · (β ∑_w (w x)²)^{-nKs/2}` by the Γ-integral. That power is summable over the lattice
because `nK s/2 > nK/2`. -/
private theorem masterBound (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    (∑' x : nonzeroIdeal K 𝔞,
        ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
          ‖rayMellinSummand K 𝔣 χ S 𝔞 s (x : K) p‖ₑ) ≠ ⊤ := by
  obtain ⟨cK, hcK, hLB⟩ := unitPart_lower_bound K
  obtain ⟨U, hU0, hU⟩ := exists_unitPart_upper (K := K)
  have hc : (0:ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hn : (0 : ℝ) < (nK K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  set β : ℝ := π * rayScale K 𝔣 𝔞 * cK / 2 with hβ_def
  have hβ : 0 < β := by positivity
  set A : ℝ := Real.sqrt U * (1 / Real.sqrt β) with hA_def
  have hA0 : 0 ≤ A := by positivity
  set ν : ℝ := ((nK K : ℂ) * s / 2 - 1).re with hν_def
  have hν_eq : ν = (nK K : ℝ) * s.re / 2 - 1 := by
    rw [hν_def]
    have h1 : ((nK K : ℂ) * s / 2 - 1) = (((nK K : ℝ) / 2 : ℝ) : ℂ) * s - 1 := by
      push_cast
      ring
    rw [h1, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hν1 : (nK K : ℝ) / 2 < ν + 1 := by
    rw [hν_eq]
    nlinarith
  have hν0 : 0 < ν + 1 := by linarith
  have hrpow_meas : Measurable fun t : ℝ => t ^ ν :=
    measurable_of_continuousOn_compl_singleton (0:ℝ) (fun x hx =>
      (Real.continuousAt_rpow_const x ν (Or.inl hx)).continuousWithinAt)
  set L : nonzeroIdeal K 𝔞 → ℝ := fun a => ∑ w : InfinitePlace K, (w (a : K)) ^ 2 with hL_def
  set C₀ : ℝ := A ^ S.card * ((1 / β) ^ (ν + 1) * Real.Gamma (ν + 1)) with hC₀_def
  have key : ∀ a : nonzeroIdeal K 𝔞,
      ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖ₑ
        ≤ ENNReal.ofReal (C₀ * (L a) ^ (-(ν + 1))) := by
    intro a
    have hL : 0 < L a := by
      rw [hL_def]
      exact Finset.sum_pos (fun w _ => pow_pos (InfinitePlace.pos_iff.mpr a.2.2) 2)
        Finset.univ_nonempty
    have hSle : ∑ v ∈ S, (v.1 (a : K)) ^ 2 ≤ L a := by
      rw [hL_def]
      exact sum_sq_le_sum_sq_univ (S := S) (a : K)
    set P : ℝ := ∏ v ∈ S, (v.1 (a : K)) with hP_def
    have hP0 : 0 ≤ P := by
      rw [hP_def]
      exact Finset.prod_nonneg fun v _ => apply_nonneg _ _
    have hpt : ∀ p ∈ (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
        ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖
          ≤ A ^ S.card * p.1 ^ ν * Real.exp (-(β * L a) * p.1) := by
      intro p hp
      obtain ⟨ht, hu⟩ := hp
      have ht' : (0:ℝ) < p.1 := ht
      have huIcc : p.2 ∈ (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} =>
          Set.Icc (0:ℝ) 1) := fun i _ => Ico_subset_Icc_self (hu i trivial)
      have huU : ∀ w, unitPart K p.2 w ≤ U := hU p.2 huIcc
      have hucK : ∀ w, cK ≤ unitPart K p.2 w := fun w => hLB p.2 huIcc w
      set T : ℝ := β * p.1 with hT_def
      have hT : 0 < T := by rw [hT_def]; positivity
      have hW : ‖rayMellinWeight K S s p‖
          = p.1 ^ ν * ∏ v ∈ S, Real.sqrt (placeParam K p v.1) := by
        rw [rayMellinWeight, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast ht'), Complex.norm_prod, hν_def]
        congr 1
        exact Finset.prod_congr rfl fun v _ => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hnorm : ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖
          = p.1 ^ ν * (∏ v ∈ S, Real.sqrt (placeParam K p v.1))
            * ‖uWeight K 𝔣 χ S 𝔞 (a : K)‖ * P
            * Real.exp (-(π * rayScale K 𝔣 𝔞
                * ∑ w : InfinitePlace K, placeParam K p w * (w (a : K)) ^ 2)) := by
        simp only [rayMellinSummand, norm_mul, hW, norm_rayPolyWeight, hP_def, Complex.norm_exp,
          Complex.ofReal_re]
        ring
      have h1 : ‖uWeight K 𝔣 χ S 𝔞 (a : K)‖ ≤ 1 := norm_uWeight_le_one h𝔣 (a : K)
      have hsqrt : (∏ v ∈ S, Real.sqrt (placeParam K p v.1))
          ≤ Real.sqrt (p.1 * U) ^ S.card := by
        have hfac : ∀ v ∈ S, Real.sqrt (placeParam K p v.1) ≤ Real.sqrt (p.1 * U) := by
          intro v _
          refine Real.sqrt_le_sqrt ?_
          rw [placeParam]
          exact mul_le_mul_of_nonneg_left (huU v.1) ht'.le
        calc (∏ v ∈ S, Real.sqrt (placeParam K p v.1))
            ≤ ∏ _v ∈ S, Real.sqrt (p.1 * U) :=
              prod_le_prod_nonneg S (fun v _ => Real.sqrt_nonneg _) (fun v hv => hfac v hv)
          _ = Real.sqrt (p.1 * U) ^ S.card := by rw [Finset.prod_const]
      have hexp1 : Real.exp (-(π * rayScale K 𝔣 𝔞
            * ∑ w : InfinitePlace K, placeParam K p w * (w (a : K)) ^ 2))
          ≤ Real.exp (-(2 * (T * L a))) := by
        refine Real.exp_le_exp.mpr ?_
        have hsum : π * rayScale K 𝔣 𝔞
              * ∑ w : InfinitePlace K, placeParam K p w * (w (a : K)) ^ 2
            ≥ 2 * (T * L a) := by
          have hsum1 : ∑ w : InfinitePlace K, p.1 * cK * (w (a : K)) ^ 2
              ≤ ∑ w : InfinitePlace K, placeParam K p w * (w (a : K)) ^ 2 := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [placeParam]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hucK w) ht'.le)
              (sq_nonneg _)
          have hsum2 : ∑ w : InfinitePlace K, p.1 * cK * (w (a : K)) ^ 2
              = p.1 * cK * L a := by
            rw [← Finset.mul_sum, hL_def]
          have hsum3 : π * rayScale K 𝔣 𝔞 * (p.1 * cK * L a) = 2 * (T * L a) := by
            rw [hT_def, hβ_def]
            ring
          calc 2 * (T * L a) = π * rayScale K 𝔣 𝔞 * (p.1 * cK * L a) := hsum3.symm
            _ ≤ π * rayScale K 𝔣 𝔞
                  * ∑ w : InfinitePlace K, placeParam K p w * (w (a : K)) ^ 2 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [← hsum2]
                exact hsum1
        linarith
      have hexp2 : Real.exp (-(2 * (T * L a)))
          = Real.exp (-(T * L a)) * Real.exp (-(T * L a)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hPbound : P * Real.exp (-(T * L a)) ≤ (1 / Real.sqrt T) ^ S.card := by
        have hexp3 : Real.exp (-(T * L a))
            ≤ Real.exp (-(T * ∑ v ∈ S, (v.1 (a : K)) ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have h := mul_le_mul_of_nonneg_left hSle hT.le
          linarith
        calc P * Real.exp (-(T * L a))
            ≤ P * Real.exp (-(T * ∑ v ∈ S, (v.1 (a : K)) ^ 2)) := by
              rw [hP_def]
              exact mul_le_mul_of_nonneg_left hexp3 hP0
          _ ≤ (1 / Real.sqrt T) ^ S.card := prod_place_mul_exp_neg_le (K := K) (S := S) hT _
      have hcancel : Real.sqrt (p.1 * U) * (1 / Real.sqrt T) = A := by
        have hp1 : (0:ℝ) < Real.sqrt p.1 := Real.sqrt_pos.mpr ht'
        have hbs : (0:ℝ) < Real.sqrt β := Real.sqrt_pos.mpr hβ
        rw [hT_def, hA_def, Real.sqrt_mul ht'.le, Real.sqrt_mul hβ.le]
        field_simp
      calc ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖
          = p.1 ^ ν * (∏ v ∈ S, Real.sqrt (placeParam K p v.1))
              * ‖uWeight K 𝔣 χ S 𝔞 (a : K)‖ * P
              * Real.exp (-(π * rayScale K 𝔣 𝔞
                * ∑ w : InfinitePlace K, placeParam K p w * (w (a : K)) ^ 2)) := hnorm
        _ ≤ p.1 ^ ν * Real.sqrt (p.1 * U) ^ S.card * 1 * P
              * Real.exp (-(2 * (T * L a))) := by
            gcongr
        _ = p.1 ^ ν * Real.sqrt (p.1 * U) ^ S.card
              * (P * Real.exp (-(T * L a))) * Real.exp (-(T * L a)) := by
            rw [hexp2]
            ring
        _ ≤ p.1 ^ ν * Real.sqrt (p.1 * U) ^ S.card
              * ((1 / Real.sqrt T) ^ S.card) * Real.exp (-(T * L a)) := by
            gcongr
        _ = A ^ S.card * p.1 ^ ν * Real.exp (-(β * L a) * p.1) := by
            have hXY : Real.sqrt (p.1 * U) ^ S.card * (1 / Real.sqrt T) ^ S.card
                = A ^ S.card := by
              rw [← mul_pow, hcancel]
            have harg : -(T * L a) = -(β * L a) * p.1 := by
              rw [hT_def]
              ring
            rw [harg]
            calc p.1 ^ ν * Real.sqrt (p.1 * U) ^ S.card
                  * (1 / Real.sqrt T) ^ S.card * Real.exp (-(β * L a) * p.1)
                = p.1 ^ ν * (Real.sqrt (p.1 * U) ^ S.card * (1 / Real.sqrt T) ^ S.card)
                    * Real.exp (-(β * L a) * p.1) := by ring
              _ = p.1 ^ ν * A ^ S.card * Real.exp (-(β * L a) * p.1) := by rw [hXY]
              _ = A ^ S.card * p.1 ^ ν * Real.exp (-(β * L a) * p.1) := by ring
    have hmeas : Measurable fun p : ℝ × logSpace K =>
        ENNReal.ofReal (A ^ S.card * p.1 ^ ν * Real.exp (-(β * L a) * p.1)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (hrpow_meas.comp measurable_fst)).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_fst)))
    have hmono : ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
          ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖ₑ
        ≤ ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
            ENNReal.ofReal (A ^ S.card * p.1 ^ ν * Real.exp (-(β * L a) * p.1)) := by
      refine setLIntegral_mono hmeas ?_
      intro p hp
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hpt p hp)
    set g : ℝ → ℝ := fun t => t ^ ν * Real.exp (-(β * L a) * t) with hg_def
    have hg_meas : Measurable g := by
      rw [hg_def]
      exact hrpow_meas.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    have hg_int : IntegrableOn g (Set.Ioi (0:ℝ)) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ν)
        (b := β * L a) (by linarith) one_pos (mul_pos hβ hL)
      refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [hg_def, Real.rpow_one, neg_mul]
    have hg_nonneg : ∀ t ∈ Set.Ioi (0:ℝ), 0 ≤ g t := by
      intro t ht
      rw [hg_def]
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    have hgΓ : ∫ t in Set.Ioi (0:ℝ), g t
        = (1 / (β * L a)) ^ (ν + 1) * Real.Gamma (ν + 1) := by
      have h := integral_rpow_mul_exp_neg_mul_Ioi (a := ν + 1) (r := β * L a) hν0
        (mul_pos hβ hL)
      simpa only [hg_def, neg_mul, add_sub_cancel_right] using h
    have hstep1 : ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
          ENNReal.ofReal (A ^ S.card * p.1 ^ ν * Real.exp (-(β * L a) * p.1))
        = ENNReal.ofReal (A ^ S.card)
            * ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), ENNReal.ofReal (g p.1) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p => ?_
      rw [hg_def, show A ^ S.card * p.1 ^ ν * Real.exp (-(β * L a) * p.1)
          = A ^ S.card * (p.1 ^ ν * Real.exp (-(β * L a) * p.1)) from by ring,
        ENNReal.ofReal_mul (pow_nonneg hA0 _)]
    have hstep2 : ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), ENNReal.ofReal (g p.1)
        = ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (g t) := by
      have hprod : ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), ENNReal.ofReal (g p.1)
          = ∫⁻ t in Set.Ioi (0:ℝ), ∫⁻ u in unitBox K, ENNReal.ofReal (g t) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod (fun p : ℝ × logSpace K => ENNReal.ofReal (g p.1))
          (ENNReal.measurable_ofReal.comp (hg_meas.comp measurable_fst)).aemeasurable
      rw [hprod]
      exact lintegral_congr fun t => by
        rw [lintegral_const, Measure.restrict_apply_univ, volume_unitBox_eq_one, mul_one]
    have hstep3 : ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (g t)
        = ENNReal.ofReal ((1 / (β * L a)) ^ (ν + 1) * Real.Gamma (ν + 1)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg), hgΓ]
    have hsplit : (1 / (β * L a)) ^ (ν + 1) = (1 / β) ^ (ν + 1) * (L a) ^ (-(ν + 1)) := by
      have h1 : (1 / (β * L a)) = (1 / β) * (L a)⁻¹ := by
        field_simp
      rw [h1, Real.mul_rpow (by positivity) (le_of_lt (inv_pos.mpr hL)), Real.inv_rpow hL.le,
        ← Real.rpow_neg hL.le]
    calc ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖ₑ
        ≤ ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
            ENNReal.ofReal (A ^ S.card * p.1 ^ ν * Real.exp (-(β * L a) * p.1)) := hmono
      _ = ENNReal.ofReal (A ^ S.card) * ENNReal.ofReal ((1 / (β * L a)) ^ (ν + 1)
            * Real.Gamma (ν + 1)) := by rw [hstep1, hstep2, hstep3]
      _ = ENNReal.ofReal (C₀ * (L a) ^ (-(ν + 1))) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hA0 _)]
          congr 1
          rw [hsplit, hC₀_def]
          ring
  have hsumm : Summable fun a : nonzeroIdeal K 𝔞 => (L a) ^ (-(ν + 1)) := by
    have h1 : Summable fun v : Fin (nK K) → ℤ => (latQ K 𝔞 v) ^ (-(ν + 1)) :=
      summable_rpow_neg_latQ (K := K) 𝔞 hν1
    refine (h1.comp_injective (rayLatVec_injective (K := K) 𝔞)).congr (fun a => ?_)
    simp only [Function.comp_apply, hL_def]
    rw [← sum_sq_eq_latQ_rayLatVec]
  have hfin : (∑' a : nonzeroIdeal K 𝔞,
        ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖ₑ)
      ≤ ENNReal.ofReal (C₀ * ∑' a : nonzeroIdeal K 𝔞, (L a) ^ (-(ν + 1))) := by
    refine (ENNReal.tsum_le_tsum fun a => key a).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun a => C₀ * (L a) ^ (-(ν + 1)))
      (fun a => by positivity) (hsumm.mul_left C₀)]
    congr 1
    rw [tsum_mul_left]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin

/-- **The box step of the unfold**: the Mellin transform of the kernel is the integral, over the
norm--shape half-space times the fundamental box, of the lattice sum of the per-element summands. The
hypothesis is the Tonelli bound `hMaster` over the lattice, which is what lets the θ-series be
integrated term by term. -/
private theorem rayMellin_eq_boxIntegral {s : ℂ}
    (hMaster : (∑' x : nonzeroIdeal K 𝔞,
        ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
          ‖rayMellinSummand K 𝔣 χ S 𝔞 s (x : K) p‖ₑ) ≠ ⊤) :
    mellin (rayKernel K 𝔣 χ S 𝔞) ((nK K : ℂ) * s / 2)
      = ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
          ∑' a : nonzeroIdeal K 𝔞, rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p := by
  rw [mellin]
  set F : nonzeroIdeal K 𝔞 → ℝ × logSpace K → ℂ := fun a p =>
    rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p with hF_def
  have hF_sm : ∀ a, AEStronglyMeasurable (F a)
      (volume.restrict ((Set.Ioi (0:ℝ)) ×ˢ (unitBox K))) := fun a =>
    ((continuousOn_rayMellinSummand K 𝔣 χ S 𝔞 s (a : K)).mono
      (Set.prod_mono Subset.rfl (Set.subset_univ _))).aestronglyMeasurable
      (measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico))
  have hFsum_int : IntegrableOn (fun p => ∑' a, F a p)
      ((Set.Ioi (0:ℝ)) ×ˢ (unitBox K)) volume := by
    refine ⟨AEStronglyMeasurable.tsum hF_sm, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hMaster)
    rw [← lintegral_tsum fun a => (hF_sm a).enorm]
    exact lintegral_mono fun p => enorm_tsum_le_tsum_enorm
  have hbox : (∫ t in Set.Ioi (0:ℝ),
        (t : ℂ) ^ ((nK K : ℂ) * s / 2 - 1) • rayKernel K 𝔣 χ S 𝔞 t)
      = ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), ∑' a : nonzeroIdeal K 𝔞, F a p := by
    have hker : ∀ t ∈ Set.Ioi (0:ℝ),
        (t : ℂ) ^ ((nK K : ℂ) * s / 2 - 1) • rayKernel K 𝔣 χ S 𝔞 t
          = ∫ u in unitBox K,
              ((t : ℂ) ^ ((nK K : ℂ) * s / 2 - 1) * rayParityWeight K S (t, u))
                * rayTheta K 𝔣 χ S 𝔞 t u := by
      intro t _
      rw [smul_eq_mul,
        show rayKernel K 𝔣 χ S 𝔞 t
            = ∫ u in unitBox K, rayParityWeight K S (t, u) * rayTheta K 𝔣 χ S 𝔞 t u from rfl,
        ← integral_const_mul]
      exact setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hker, Measure.volume_eq_prod,
      setIntegral_prod _ hFsum_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    refine setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun u _ => ?_
    rw [show ((t : ℂ) ^ ((nK K : ℂ) * s / 2 - 1) * rayParityWeight K S (t, u))
          * rayTheta K 𝔣 χ S 𝔞 t u
        = rayMellinWeight K S s (t, u) * rayTheta K 𝔣 χ S 𝔞 t u from by
      rw [rayMellinWeight_eq_cpow_mul_rayParityWeight],
      rayMellinWeight_mul_rayTheta_eq_tsum, rayMellinSummand_tsum_eq_nonzero]
  exact hbox

/-- **The fold** — the orbit step of the unfold: the box integral of the lattice sum is `torsionOrder`
times the sum, over the unit orbits, of the whole-space integral of the orbit representative. The
shape periodicity `rayMellinSummand_shift_span` plays here the role that
`quadForm_shift_span_weighted` plays in the wide case's `rankinSelberg_unfold`; `hIntω` is the
integrability on each orbit. -/
private theorem rayMellin_boxIntegral_unfold {s : ℂ}
    (hMaster : (∑' x : nonzeroIdeal K 𝔞,
        ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
          ‖rayMellinSummand K 𝔣 χ S 𝔞 s (x : K) p‖ₑ) ≠ ⊤)
    (hIntω : ∀ ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
      IntegrableOn (rayMellinSummand K 𝔣 χ S 𝔞 s (orbitRepr K 𝔞 ω))
        ((Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K))) volume) :
    (∫ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
        ∑' a : nonzeroIdeal K 𝔞, rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p)
      = (torsionOrder K : ℂ) * ∑' ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
          ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
            rayMellinSummand K 𝔣 χ S 𝔞 s (orbitRepr K 𝔞 ω) p := by
  set F : nonzeroIdeal K 𝔞 → ℝ × logSpace K → ℂ := fun a p =>
    rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p with hF_def
  have hF_sm : ∀ a, AEStronglyMeasurable (F a)
      (volume.restrict ((Set.Ioi (0:ℝ)) ×ˢ (unitBox K))) := fun a =>
    ((continuousOn_rayMellinSummand K 𝔣 χ S 𝔞 s (a : K)).mono
      (Set.prod_mono Subset.rfl (Set.subset_univ _))).aestronglyMeasurable
      (measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico))
  rw [integral_tsum (fun a => hF_sm a) hMaster]
  have hSsum : Summable fun a : nonzeroIdeal K 𝔞 =>
      ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), F a p := by
    refine .of_norm (.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      (ENNReal.summable_toReal hMaster))
    rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top hMaster
        (ENNReal.le_tsum (f := fun a =>
          ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), ‖F a p‖ₑ) a))
      (enorm_integral_le_lintegral_enorm _)
  have hSsumSig : Summable ((fun a : nonzeroIdeal K 𝔞 =>
      ∫ q in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), F a q) ∘ (orbitSigmaEquiv K 𝔞)) :=
    (orbitSigmaEquiv K 𝔞).summable_iff.mpr hSsum
  have hsig : (∑' p : Σ _ : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)), (𝓞 K)ˣ,
        ∫ q in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), F (orbitSigmaEquiv K 𝔞 p) q)
      = ∑' ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
          ∑' u : (𝓞 K)ˣ, ∫ q in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), F (orbitSigmaEquiv K 𝔞 ⟨ω, u⟩) q :=
    hSsumSig.tsum_sigma
  rw [← (orbitSigmaEquiv K 𝔞).tsum_eq (f := fun b : nonzeroIdeal K 𝔞 =>
      ∫ q in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), F b q), hsig, ← tsum_mul_left]
  refine tsum_congr fun ω => ?_
  have hstep6a : ∀ p' : torsion K × (Fin (rank K) → ℤ), ∀ p : ℝ × logSpace K,
      F (orbitSigmaEquiv K 𝔞 ⟨ω, dirichletUnitEquiv K p'⟩) p
        = F ((∏ j, fundSystem K j ^ p'.2 j) • ω.out) p := fun p' p => by
    show rayMellinSummand K 𝔣 χ S 𝔞 s
        ((orbitSigmaEquiv K 𝔞 ⟨ω, dirichletUnitEquiv K p'⟩ : nonzeroIdeal K 𝔞) : K) p
      = rayMellinSummand K 𝔣 χ S 𝔞 s
        (((∏ j, fundSystem K j ^ p'.2 j) • ω.out : nonzeroIdeal K 𝔞) : K) p
    rw [orbitSigmaEquiv_apply,
      show dirichletUnitEquiv K p' • ω.out
          = (p'.1 : (𝓞 K)ˣ) • ((∏ j, fundSystem K j ^ p'.2 j) • ω.out) from by
        rw [← mul_smul]; rfl]
    exact rayMellinSummand_torsion K 𝔣 χ S 𝔞 p'.1 _ p
  rw [← (dirichletUnitEquiv K).tsum_eq,
    tsum_congr fun p' => setIntegral_congr_fun
      (measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico))
      fun p _ => hstep6a p' p]
  have hSsumPr : Summable fun p' : torsion K × (Fin (rank K) → ℤ) =>
      ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
        F ((∏ j, fundSystem K j ^ p'.2 j) • ω.out) p :=
    ((hSsumSig.sigma_factor ω).comp_injective (i := dirichletUnitEquiv K)
      (dirichletUnitEquiv K).injective).congr
      fun p' => setIntegral_congr_fun
        (measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico))
        fun p _ => hstep6a p' p
  rw [hSsumPr.tsum_prod]
  dsimp only
  rw [tsum_const, nsmul_eq_mul,
    show ((torsionOrder K : ℕ) : ℂ) = (Nat.card (torsion K) : ℂ) from rfl]
  congr 1
  set efr : (Fin (rank K) → ℤ) ≃
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})) :=
    (Equiv.arrowCongr
        (equivFinRank : Fin (rank K) ≃ {w : InfinitePlace K // w ≠ w₀}) (Equiv.refl ℤ)).trans
      (spanEquiv K).symm with hefr_def
  rw [← efr.symm.tsum_eq,
    tsum_congr fun g => by rw [show (∏ j, fundSystem K j ^ efr.symm g j)
        = (∏ i, fundSystem K (equivFinRank.symm i) ^ spanEquiv K g i) from
      Fintype.prod_equiv (equivFinRank : Fin (rank K) ≃ {w : InfinitePlace K // w ≠ w₀}) _ _
        fun j => by
          simp only [hefr_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.arrowCongr_symm,
            Equiv.refl_symm, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
            Equiv.symm_apply_apply, id_eq]]]
  have hInt_ω : IntegrableOn (F ω.out)
      ((Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K))) volume := hIntω ω
  set ν : Measure (ℝ × logSpace K) :=
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod volume with hν_def
  have hν_eq : (volume : Measure (ℝ × logSpace K)).restrict
      ((Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K))) = ν := by
    rw [hν_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hν_box : (volume : Measure (ℝ × logSpace K)).restrict
        ((Set.Ioi (0:ℝ)) ×ˢ (unitBox K))
      = ν.restrict (Prod.snd ⁻¹' unitBox K) := by
    rw [hν_def, show (Prod.snd ⁻¹' unitBox K : Set (ℝ × logSpace K))
          = Set.univ ×ˢ unitBox K from Set.univ_prod.symm,
      ← Measure.prod_restrict, Measure.restrict_univ, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
  have hInt_ω' : Integrable (F ω.out) ν := by rw [← hν_eq]; exact hInt_ω
  have hFD_prod : IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
      (Prod.snd ⁻¹' unitBox K) ν :=
    (unitBox_isAddFundamentalDomain K).preimage_of_equiv
      (f := Prod.snd) Measure.quasiMeasurePreserving_snd Function.bijective_id (fun _ _ => rfl)
  have hFint : (∫ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
      rayMellinSummand K 𝔣 χ S 𝔞 s (orbitRepr K 𝔞 ω) p) = ∫ p, F ω.out p ∂ν := by
    rw [← hν_eq]
    rfl
  rw [hFint, hFD_prod.integral_eq_tsum'' (F ω.out) hInt_ω']
  refine tsum_congr fun g => ?_
  rw [show (∫ p in Prod.snd ⁻¹' unitBox K, F ω.out (g +ᵥ p) ∂ν)
        = ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K), F ω.out (g +ᵥ p) from by
    show (∫ p, _ ∂(ν.restrict _)) = ∫ p, _ ∂(volume.restrict _); rw [hν_box]]
  refine setIntegral_congr_fun
    (measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico))
    fun p hp => ?_
  have hpt : (g +ᵥ p : ℝ × logSpace K) = (p.1, p.2 + (g : logSpace K)) := by
    refine Prod.ext rfl ?_
    show (g +ᵥ p.2 : logSpace K) = p.2 + (g : logSpace K)
    rw [AddSubmonoid.vadd_def]
    exact add_comm _ _
  rw [hpt]
  have hcoe : (((∏ i, fundSystem K (equivFinRank.symm i) ^ (spanEquiv K g i) : (𝓞 K)ˣ) • ω.out
      : nonzeroIdeal K 𝔞) : K)
      = (((∏ i, fundSystem K (equivFinRank.symm i) ^ (spanEquiv K g i) : (𝓞 K)ˣ) : 𝓞 K) : K)
        * (ω.out : K) := by
    show (((∏ i, fundSystem K (equivFinRank.symm i) ^ (spanEquiv K g i) : (𝓞 K)ˣ) : 𝓞 K)
        • (ω.out : K)) = _
    rw [Algebra.smul_def]
  have hgoal : rayMellinSummand K 𝔣 χ S 𝔞 s
        (((∏ i, fundSystem K (equivFinRank.symm i) ^ (spanEquiv K g i) : (𝓞 K)ˣ) • ω.out
          : nonzeroIdeal K 𝔞) : K) (p.1, p.2)
      = rayMellinSummand K 𝔣 χ S 𝔞 s (ω.out : K) (p.1, p.2 + (g : logSpace K)) := by
    rw [hcoe]
    exact rayMellinSummand_shift_span K 𝔣 χ S 𝔞 (s := s) (t := p.1) hp.1 p.2 g (ω.out : K)
  exact hgoal

/-- The unit lattice meets the action on the lattice elements freely, and its parametrisation by the
fundamental units is injective: `dirichletUnitEquiv` reads the exponent vector off an arbitrary unit,
and `stabilizer_eq_bot` says that no nontrivial unit fixes an element. -/
private theorem injective_rayFundUnit_smul (a : nonzeroIdeal K 𝔞) :
    Function.Injective fun g :
        Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})) =>
      (((∏ i, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) • a) := by
  have hprod : ∀ g :
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})),
      ((∏ i, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ)
        = ∏ j : Fin (rank K), fundSystem K j ^ (spanEquiv K g (equivFinRank j)) := fun g =>
    (Fintype.prod_equiv (equivFinRank : Fin (rank K) ≃ {w : InfinitePlace K // w ≠ w₀})
      (fun j => fundSystem K j ^ (spanEquiv K g (equivFinRank j)))
      (fun i => rayFundUnit K i ^ (spanEquiv K g i))
      (fun _ => by simp [rayFundUnit])).symm
  have hinj : Function.Injective fun v : Fin (rank K) → ℤ =>
      ((∏ j, fundSystem K j ^ v j) : (𝓞 K)ˣ) := by
    intro u v huv
    have h1 : dirichletUnitEquiv K (1, u) = dirichletUnitEquiv K (1, v) := by
      simpa [dirichletUnitEquiv] using huv
    exact (Prod.ext_iff.mp ((dirichletUnitEquiv K).injective h1)).2
  intro g h hgh
  simp only [] at hgh
  have hvec : (fun j : Fin (rank K) => spanEquiv K g (equivFinRank j))
      = fun j => spanEquiv K h (equivFinRank j) := by
    refine hinj ?_
    simp only
    rw [← hprod g, ← hprod h]
    refine inv_mul_eq_one.mp ?_
    have hmem : ((∏ i, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ)⁻¹
        * (∏ i, rayFundUnit K i ^ (spanEquiv K h i)) ∈ MulAction.stabilizer (𝓞 K)ˣ a := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hgh, inv_smul_smul]
    rw [stabilizer_eq_bot K 𝔞 a, Subgroup.mem_bot] at hmem
    exact hmem
  refine (spanEquiv K).injective (funext fun i => ?_)
  obtain ⟨j, rfl⟩ := equivFinRank.surjective i
  exact congrFun hvec j

/-- **The tiling of the shape space.** The shape coordinates modulo the lattice of fundamental units
are the orbit: the integral of the summand's norm over the whole shape space is the sum, over that
lattice, of its integrals over the fundamental box, a shift of the box being paid for by the unit
acting on the lattice element. -/
private theorem lintegral_rayMellinSummand_eq_tsum_shift {s : ℂ} (a : nonzeroIdeal K 𝔞) :
    ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
        ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖ₑ
      = ∑' g : Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})),
          ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
            ‖rayMellinSummand K 𝔣 χ S 𝔞 s
              (((((∏ i, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) • a
                : nonzeroIdeal K 𝔞) : K)) p‖ₑ := by
  classical
  set ν : Measure (ℝ × logSpace K) :=
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) with hν_def
  have hν_eq : (volume : Measure (ℝ × logSpace K)).restrict
      ((Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K))) = ν := by
    rw [hν_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hν_box : ν.restrict (Prod.snd ⁻¹' unitBox K)
      = (volume : Measure (ℝ × logSpace K)).restrict ((Set.Ioi (0:ℝ)) ×ˢ (unitBox K)) := by
    rw [hν_def, show (Prod.snd ⁻¹' unitBox K : Set (ℝ × logSpace K))
          = Set.univ ×ˢ unitBox K from Set.univ_prod.symm,
      ← Measure.prod_restrict, Measure.restrict_univ, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
  have hFD : IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})))
      (Prod.snd ⁻¹' unitBox K) ν :=
    (unitBox_isAddFundamentalDomain K).preimage_of_equiv
      (f := Prod.snd) Measure.quasiMeasurePreserving_snd Function.bijective_id (fun _ _ => rfl)
  rw [show (∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
        ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖ₑ)
      = ∫⁻ p, ‖rayMellinSummand K 𝔣 χ S 𝔞 s (a : K) p‖ₑ ∂ν from by rw [hν_eq],
    hFD.lintegral_eq_tsum'']
  refine tsum_congr fun g => ?_
  rw [hν_box]
  refine setLIntegral_congr_fun
    (measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico)) fun p hp => ?_
  have hpt : (g +ᵥ p : ℝ × logSpace K) = (p.1, p.2 + (g : logSpace K)) := by
    refine Prod.ext rfl ?_
    show (g +ᵥ p.2 : logSpace K) = p.2 + (g : logSpace K)
    rw [AddSubmonoid.vadd_def]
    exact add_comm _ _
  have hcoe : ((((∏ i, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) • a
      : nonzeroIdeal K 𝔞) : K)
      = ((((∏ i, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) : 𝓞 K) : K) * (a : K) := by
    show (((∏ i, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) : 𝓞 K) • (a : K) = _
    rw [Algebra.smul_def]
  rw [hpt, hcoe, (rayMellinSummand_shift_span K 𝔣 χ S 𝔞 (s := s) hp.1 p.2 g (a : K)).symm]

/-- **The fold** — the first step of the unfold: the Mellin transform of the kernel is `torsionOrder`
times the sum, over the unit orbits of the lattice, of the integral of the per-element summand over
the whole shape space, on the convergence half-plane. The Tonelli bound over the lattice is
`masterBound`; the integrability on each orbit, which the wide case's `rankinSelberg_unfold` takes as
a hypothesis, is the tiling's consequence. -/
theorem rayMellin_unfold_eq (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    mellin (rayKernel K 𝔣 χ S 𝔞) ((nK K : ℂ) * s / 2)
      = (torsionOrder K : ℂ) * ∑' ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
          ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
            rayMellinSummand K 𝔣 χ S 𝔞 s (orbitRepr K 𝔞 ω) p := by
  have hMaster := masterBound K 𝔣 χ S 𝔞 h𝔣 hs
  refine (rayMellin_eq_boxIntegral K 𝔣 χ S 𝔞 hMaster).trans
    (rayMellin_boxIntegral_unfold K 𝔣 χ S 𝔞 hMaster fun ω => ?_)
  have hle : (∑' g : Submodule.span ℤ (Set.range (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀})),
        ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
          ‖rayMellinSummand K 𝔣 χ S 𝔞 s
            (((((∏ i, rayFundUnit K i ^ (spanEquiv K g i)) : (𝓞 K)ˣ) • ω.out
              : nonzeroIdeal K 𝔞) : K)) p‖ₑ)
      ≤ ∑' x : nonzeroIdeal K 𝔞, ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
          ‖rayMellinSummand K 𝔣 χ S 𝔞 s (x : K) p‖ₑ :=
    ENNReal.tsum_comp_le_tsum_of_injective (injective_rayFundUnit_smul K 𝔞 ω.out)
      (fun x : nonzeroIdeal K 𝔞 => ∫⁻ p in (Set.Ioi (0:ℝ)) ×ˢ (unitBox K),
        ‖rayMellinSummand K 𝔣 χ S 𝔞 s (x : K) p‖ₑ)
  refine ⟨((continuousOn_rayMellinSummand K 𝔣 χ S 𝔞 s (orbitRepr K 𝔞 ω)).mono
    (Set.prod_mono Subset.rfl (Set.subset_univ _))).aestronglyMeasurable
    (measurableSet_Ioi.prod MeasurableSet.univ), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [orbitRepr]
  rw [lintegral_rayMellinSummand_eq_tsum_shift (s := s) K 𝔣 χ S 𝔞 ω.out]
  exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hMaster hle)

end RayFold

/-- The per-orbit integrand of the fold is the archimedean atom's integrand: the χ-weighted
θ-summand of the kernel's Mellin integrand is `uWeight · rayPolyWeight` times the integrand of
`perElement_integral_eq_S` at the lattice scale `rayScale`. -/
private theorem setIntegral_orbitSummand_eq (a : K) {s : ℂ} :
    ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
        rayMellinSummand K 𝔣 χ S 𝔞 s a p
      = uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a
        * ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
            rayMellinWeight K S s p
              * cexp ((-(π * rayScale K 𝔣 𝔞
                  * ∑ w : InfinitePlace K, placeParam K p w * (w a) ^ 2) : ℝ) : ℂ) := by
  rw [show (fun p : ℝ × logSpace K => rayMellinSummand K 𝔣 χ S 𝔞 s a p)
      = fun p => (uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a)
          * (rayMellinWeight K S s p
            * cexp ((-(π * rayScale K 𝔣 𝔞
                * ∑ w : InfinitePlace K, placeParam K p w * (w a) ^ 2) : ℝ) : ℂ))
      from funext fun p => by
        simp only [rayMellinSummand]; ring]
  rw [integral_const_mul]

/-- The χ-collapse at a lattice element: the character weight times the polynomial weight is the
ideal character of `(a)𝔞⁻¹` times `∏_{v∈S} |v a|`, which cancels the parity leftover of the atom. -/
private theorem uWeight_mul_rayPolyWeight_eq (a : K) :
    uWeight K 𝔣 χ S 𝔞 a * rayPolyWeight K S a
      = chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ a
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
        * ∏ v ∈ S, ((normAtPlace v.1 (mixedEmbedding K a) : ℝ) : ℂ) := by
  rw [uWeight, mul_assoc, signAt_mul_rayPolyWeight]

/-- The archimedean block of the atom at the lattice scale: `Γ_ℝ(s+1)` at the places of `S`,
`Γ_ℝ(s)` at the remaining real places, and `Γ_ℂ(s) · 2^{s-1}` at the complex ones. It is the
archimedean factor of `completedRayL` read through `rayScale`. -/
noncomputable def rayArchBlock (s : ℂ) : ℂ :=
  Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
    * (Gammaℂ s * (2:ℂ) ^ (s - 1)) ^ nrComplexPlaces K

/-- **The value of one unit orbit's Mellin integral.** The χ-weighted Mellin integral over a whole
orbit of the lattice is the ideal character of the orbit's ideal class, times the constant `A⁻¹` of
the archimedean atom, times the scale power `rayScale^{-(nK·s+|S|)/2}`, times the archimedean block,
times the norm power: the parity leftover `∏_{v∈S} |v a|^{-1}` of the atom has cancelled against the
polynomial weight of the summand. -/
theorem rayOrbitIntegral_eq {s : ℂ} (h𝔣 : 𝔣 ≠ ⊥) (hs : 1 < s.re)
    (ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞))) :
    ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
        rayMellinSummand K 𝔣 χ S 𝔞 s (orbitRepr K 𝔞 ω) p
      = chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (orbitRepr K 𝔞 ω)
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
        * (((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ)⁻¹
            * ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2))
            * rayArchBlock K S s
            * (((|(Algebra.norm ℚ (orbitRepr K 𝔞 ω) : ℚ)| : ℝ) : ℂ) ^ (-s))) := by
  have ha_ne : orbitRepr K 𝔞 ω ≠ 0 := (ω.out).2.2
  have hc : (0:ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hpos : ∀ v ∈ S, (0:ℝ) < normAtPlace v.1 (mixedEmbedding K (orbitRepr K 𝔞 ω)) := fun v _ => by
    rw [normAtPlace_apply]
    exact InfinitePlace.pos_iff.mpr ha_ne
  have hP : (∏ v ∈ S,
      ((normAtPlace v.1 (mixedEmbedding K (orbitRepr K 𝔞 ω)) : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv => Complex.ofReal_ne_zero.mpr (hpos v hv).ne'
  rw [setIntegral_orbitSummand_eq K 𝔣 χ S 𝔞 (orbitRepr K 𝔞 ω),
    perElement_integral_eq_S K S (orbitRepr K 𝔞 ω) ha_ne hc hs]
  rw [uWeight_mul_rayPolyWeight_eq K 𝔣 χ S 𝔞 (orbitRepr K 𝔞 ω)]
  rw [show (∏ v ∈ S,
        ((normAtPlace v.1 (mixedEmbedding K (orbitRepr K 𝔞 ω)) : ℝ) : ℂ) ^ (-(1 : ℂ)))
      = (∏ v ∈ S, ((normAtPlace v.1 (mixedEmbedding K (orbitRepr K 𝔞 ω)) : ℝ) : ℂ))⁻¹ from by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun v _ => Complex.cpow_neg_one _]
  have hcancel : (∏ v ∈ S,
        ((normAtPlace v.1 (mixedEmbedding K (orbitRepr K 𝔞 ω)) : ℝ) : ℂ))⁻¹
      * (∏ v ∈ S, ((normAtPlace v.1 (mixedEmbedding K (orbitRepr K 𝔞 ω)) : ℝ) : ℂ)) = 1 :=
    inv_mul_cancel₀ hP
  simp only [rayArchBlock]
  field_simp
  ring_nf
  have hconst : ((↑(2 ^ (-1 + (nrRealPlaces K : ℤ)) * (nK K : ℝ) * regulator K : ℝ) : ℂ))⁻¹
      = ((↑(2 ^ (-1 + (nrRealPlaces K : ℤ)) * (nK K : ℝ) * regulator K : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv]
  rw [hconst]
  ring

/-! ### The constant identity of the class terms -/

/-- The archimedean factor of `completedRayL`, as a function of `s`. -/
noncomputable def rayGammaFactor (s : ℂ) : ℂ :=
  (((|(discr K : ℝ)| * (Ideal.absNorm 𝔣 : ℝ)) : ℂ) ^ (s / 2))
    * Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card
    * Gammaℂ s ^ nrComplexPlaces K

/-- **The scale identity.** `rayScale^{-nK}` is the discriminant normalisation
`|disc K| · N𝔣 · N𝔞² · 4^{-r₂}` that `rayScale` is built from: this is the identity that fixes the
`2^{-2r₂}` in the definition, and hence the `Γ_ℂ` block of `completedRayL`. -/
private theorem rayScale_cpow_neg_nK (h𝔣 : 𝔣 ≠ ⊥) :
    ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(nK K : ℂ))
      = ((|(discr K : ℝ)| * (Ideal.absNorm 𝔣 : ℝ)
          * (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ 2
          * (4 : ℝ) ^ (-(nrComplexPlaces K) : ℤ) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hdiscr : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hmod : (0 : ℝ) < (Ideal.absNorm 𝔣 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h𝔣))
  have habs0 : FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun h =>
    Units.ne_zero 𝔞 (FractionalIdeal.absNorm_eq_zero_iff.mp h)
  have habs : (0 : ℝ) < (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) :=
    lt_of_le_of_ne (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))
      (Ne.symm (by exact_mod_cast habs0))
  have hbase : (0 : ℝ) < |(discr K : ℝ)| * (Ideal.absNorm 𝔣 : ℝ)
      * (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ 2
      * (4 : ℝ) ^ (-(nrComplexPlaces K) : ℤ) :=
    mul_pos (mul_pos (mul_pos hdiscr hmod) (pow_pos habs 2)) (by positivity)
  have hnK : ((nK K : ℝ)) ≠ 0 := by
    have h : (0 : ℝ) < (nK K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    exact h.ne'
  have hexp : (-(1 : ℝ) / (nK K : ℝ)) * (-(nK K : ℝ)) = 1 := by
    field_simp
  have hcast : (-(nK K : ℂ)) = ((-(nK K : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, ← Complex.ofReal_cpow hpos.le]
  congr 1
  rw [rayScale, ← Real.rpow_mul hbase.le, hexp, Real.rpow_one]

/-- `(x ^ n) ^ y = x ^ (n * y)` for a nonnegative real base and a natural `n`: the `ℂ`-power form
of `Complex.cpow_nat_mul'`, with its argument hypothesis discharged. -/
private theorem ofReal_cpow_nat_mul {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (y : ℂ) :
    (((r : ℂ)) ^ n) ^ y = (r : ℂ) ^ ((n : ℂ) * y) := by
  refine (Complex.cpow_nat_mul' (x := (r : ℂ)) (n := n) ?_ ?_ y).symm
  · rw [Complex.arg_ofReal_of_nonneg hr, mul_zero]
    linarith [Real.pi_pos]
  · rw [Complex.arg_ofReal_of_nonneg hr, mul_zero]
    linarith [Real.pi_pos]

/-- `(x ^ k) ^ y = x ^ (k * y)` for a nonnegative real base and an integer `k`. -/
private theorem ofReal_cpow_int_mul {r : ℝ} (hr : 0 ≤ r) (k : ℤ) (y : ℂ) :
    (((r : ℂ)) ^ k) ^ y = (r : ℂ) ^ ((k : ℂ) * y) := by
  refine (Complex.cpow_int_mul' (x := (r : ℂ)) (n := k) ?_ ?_ y).symm
  · rw [Complex.arg_ofReal_of_nonneg hr, mul_zero]
    linarith [Real.pi_pos]
  · rw [Complex.arg_ofReal_of_nonneg hr, mul_zero]
    linarith [Real.pi_pos]

/-- **The archimedean constant of a class term.** The scale power of the kernel's Mellin transform,
times the archimedean block of the atom, is the archimedean factor of `completedRayL` times the norm
power `N𝔞^s` of the lattice: the `4^{-r₂}` inside `rayScale` and the `2^{s-1}` of the `Γ_ℂ` block
combine to `2^{-s r₂}`, which the `2^{r₂}` of `rayGammaConst` cancels, and the `(√rayScale)^{|S|}`
of `rayGammaConst` cancels the `rayScale^{-|S|/2}` the atom's exponent leaves over at the places of
`S`. -/
theorem rayArchBlock_const (h𝔣 : 𝔣 ≠ ⊥) (s : ℂ) :
    (2 : ℂ) ^ nrComplexPlaces K * ((Real.sqrt (rayScale K 𝔣 𝔞) : ℝ) : ℂ) ^ S.card
        * ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2))
        * rayArchBlock K S s
      = rayGammaFactor K 𝔣 S s
        * ((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ s := by
  have hrc : (0:ℝ) < rayScale K 𝔣 𝔞 := rayScale_pos K 𝔣 𝔞 h𝔣
  have hrcC : (((rayScale K 𝔣 𝔞 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hrc.ne'
  have hdiscr : (0:ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hmod : (0:ℝ) < (Ideal.absNorm 𝔣 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h𝔣))
  have habs0 : FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun h =>
    Units.ne_zero 𝔞 (FractionalIdeal.absNorm_eq_zero_iff.mp h)
  have habs : (0:ℝ) < (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) :=
    lt_of_le_of_ne (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))
      (Ne.symm (by exact_mod_cast habs0))
  obtain ⟨D₁, hD₁⟩ : ∃ D : ℝ, D = |(discr K : ℝ)| * (Ideal.absNorm 𝔣 : ℝ) := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D : ℝ, D = (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨D₄, hD₄⟩ : ∃ D : ℝ, D = (4 : ℝ) ^ (-(nrComplexPlaces K) : ℤ) := ⟨_, rfl⟩
  have hD₁pos : (0:ℝ) < D₁ := by rw [hD₁]; exact mul_pos hdiscr hmod
  have hD₂pos : (0:ℝ) < D₂ := by rw [hD₂]; exact habs
  have hD₄pos : (0:ℝ) < D₄ := by rw [hD₄]; exact zpow_pos (by norm_num) _
  have hlog : Complex.log (((rayScale K 𝔣 𝔞 : ℝ) : ℂ))
      = ((Real.log (rayScale K 𝔣 𝔞) : ℝ) : ℂ) := (Complex.ofReal_log hrc.le).symm
  have h2pow : (2 : ℂ) ^ nrComplexPlaces K * ((2 : ℂ) ^ (s - 1)) ^ nrComplexPlaces K
      = (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * s) := by
    rw [← Complex.cpow_natCast (2:ℂ) (nrComplexPlaces K),
      ← Complex.cpow_nat_mul (2:ℂ) (nrComplexPlaces K) (s - 1),
      ← Complex.cpow_add _ _ (two_ne_zero (α := ℂ))]
    congr 1
    ring
  have hsqrtR : (Real.sqrt (rayScale K 𝔣 𝔞)) ^ S.card
      = rayScale K 𝔣 𝔞 ^ ((S.card : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hrc.le]
    congr 1
    ring
  have hsqrt : ((Real.sqrt (rayScale K 𝔣 𝔞) : ℝ) : ℂ) ^ S.card
      = ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ ((S.card : ℂ) / 2) := by
    rw [← Complex.ofReal_pow, hsqrtR, Complex.ofReal_cpow hrc.le]
    norm_num
  have hexp : ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ ((S.card : ℂ) / 2)
        * ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2))
      = ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-((nK K : ℂ) * s / 2)) := by
    rw [← Complex.cpow_add _ _ hrcC]
    congr 1
    ring
  have him1 : -Real.pi < (Complex.log (((rayScale K 𝔣 𝔞 : ℝ) : ℂ)) * (-(nK K : ℂ))).im := by
    rw [hlog, Complex.mul_im]
    simp
    linarith [Real.pi_pos]
  have him2 : (Complex.log (((rayScale K 𝔣 𝔞 : ℝ) : ℂ)) * (-(nK K : ℂ))).im ≤ Real.pi := by
    rw [hlog, Complex.mul_im]
    simp
    linarith [Real.pi_pos]
  have hscale1 : ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-((nK K : ℂ) * s / 2))
      = (((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(nK K : ℂ))) ^ (s / 2) := by
    rw [show (-((nK K : ℂ) * s / 2)) = (-(nK K : ℂ)) * (s / 2) from by ring,
      Complex.cpow_mul (x := ((rayScale K 𝔣 𝔞 : ℝ) : ℂ)) (y := -(nK K : ℂ)) (s / 2) him1 him2]
  have hscale2 : ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(nK K : ℂ))
      = ((D₁ * D₂ ^ 2 * D₄ : ℝ) : ℂ) := by
    rw [hD₁, hD₂, hD₄]
    exact rayScale_cpow_neg_nK K 𝔣 𝔞 h𝔣
  have hsplit : ((D₁ * D₂ ^ 2 * D₄ : ℝ) : ℂ) ^ (s / 2)
      = ((D₁ : ℝ) : ℂ) ^ (s / 2) * ((D₂ ^ 2 : ℝ) : ℂ) ^ (s / 2)
        * ((D₄ : ℝ) : ℂ) ^ (s / 2) := by
    rw [show D₁ * D₂ ^ 2 * D₄ = D₁ * (D₂ ^ 2 * D₄) from by ring,
      Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hD₁pos.le
        (mul_nonneg (pow_nonneg hD₂pos.le 2) hD₄pos.le) (s/2),
      Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (pow_nonneg hD₂pos.le 2) hD₄pos.le (s/2)]
    ring
  have hN2 : ((D₂ ^ 2 : ℝ) : ℂ) ^ (s / 2) = ((D₂ : ℝ) : ℂ) ^ s := by
    rw [Complex.ofReal_pow, ofReal_cpow_nat_mul hD₂pos.le 2 (s/2)]
    congr 1
    ring
  have hD₄eq : D₄ = (2:ℝ) ^ (-(2 * (nrComplexPlaces K)) : ℤ) := by
    rw [hD₄, show (4:ℝ) = (2:ℝ) ^ (2:ℕ) from by norm_num, ← zpow_natCast (2:ℝ) 2, ← zpow_mul]
    congr 1
    ring
  have hN4 : ((D₄ : ℝ) : ℂ) ^ (s / 2) = (2:ℂ) ^ (-(s * (nrComplexPlaces K : ℂ))) := by
    rw [hD₄eq, show ((((2:ℝ) ^ (-(2 * (nrComplexPlaces K)) : ℤ) : ℝ)) : ℂ)
        = (((2:ℝ)) : ℂ) ^ (-(2 * (nrComplexPlaces K)) : ℤ) from Complex.ofReal_zpow _ _,
      ofReal_cpow_int_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hZ : (2:ℂ) ^ ((nrComplexPlaces K : ℂ) * s)
      * (2:ℂ) ^ (-(s * (nrComplexPlaces K : ℂ))) = 1 := by
    rw [show (-(s * (nrComplexPlaces K : ℂ))) = -((nrComplexPlaces K : ℂ) * s) from by ring,
      ← Complex.cpow_add _ _ (two_ne_zero (α := ℂ)), add_neg_cancel, Complex.cpow_zero]
  have hkey : (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * s)
        * ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-((nK K : ℂ) * s / 2))
      = ((D₁ : ℝ) : ℂ) ^ (s / 2) * ((D₂ : ℝ) : ℂ) ^ s := by
    rw [hscale1, hscale2, hsplit, hN2, hN4]
    calc (2:ℂ) ^ ((nrComplexPlaces K : ℂ) * s)
          * (((D₁ : ℝ) : ℂ) ^ (s / 2) * ((D₂ : ℝ) : ℂ) ^ s
            * (2:ℂ) ^ (-(s * (nrComplexPlaces K : ℂ))))
        = (((D₁ : ℝ) : ℂ) ^ (s / 2) * ((D₂ : ℝ) : ℂ) ^ s)
          * ((2:ℂ) ^ ((nrComplexPlaces K : ℂ) * s)
            * (2:ℂ) ^ (-(s * (nrComplexPlaces K : ℂ)))) := by ring
      _ = ((D₁ : ℝ) : ℂ) ^ (s / 2) * ((D₂ : ℝ) : ℂ) ^ s := by rw [hZ, mul_one]
  calc (2 : ℂ) ^ nrComplexPlaces K * ((Real.sqrt (rayScale K 𝔣 𝔞) : ℝ) : ℂ) ^ S.card
        * ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2))
        * rayArchBlock K S s
      = Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
          * (Gammaℂ s) ^ nrComplexPlaces K
          * ((2 : ℂ) ^ nrComplexPlaces K * ((2 : ℂ) ^ (s - 1)) ^ nrComplexPlaces K)
          * (((Real.sqrt (rayScale K 𝔣 𝔞) : ℝ) : ℂ) ^ S.card
              * ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2))) := by
        rw [rayArchBlock, mul_pow]
        ring
    _ = Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
          * (Gammaℂ s) ^ nrComplexPlaces K
          * ((2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * s)
              * ((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-((nK K : ℂ) * s / 2))) := by
        rw [h2pow, hsqrt, hexp]
        ring_nf
    _ = Gammaℝ (s + 1) ^ S.card * Gammaℝ s ^ (nrRealPlaces K - S.card)
          * (Gammaℂ s) ^ nrComplexPlaces K
          * (((D₁ : ℝ) : ℂ) ^ (s / 2) * ((D₂ : ℝ) : ℂ) ^ s) := by
        rw [hkey]
    _ = rayGammaFactor K 𝔣 S s
          * ((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ s := by
        rw [rayGammaFactor, hD₁, hD₂]
        push_cast
        ring_nf

/-! ### The ideal-coefficient weight of the unfold -/

/-- The weight `chiIdeal J · |N J|^{-s}` of the ideal sum that `rayClassLSeries` becomes. -/
private noncomputable def idealWeight (s : ℂ) (J : (Ideal (𝓞 K))⁰) : ℂ :=
  chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
    * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)

private theorem summable_idealWeight (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    Summable (idealWeight K 𝔣 χ s) := by
  refine Summable.of_norm_bounded
    (g := fun J : (Ideal (𝓞 K))⁰ => ‖((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)‖)
    (summable_idealNorm_cpow_neg K hs).norm (fun J => ?_)
  have hle : ‖chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)‖ ≤ 1 :=
    norm_chiIdeal_le_one K 𝔣 χ h𝔣 _
  calc ‖idealWeight K 𝔣 χ s J‖
      = ‖chiIdeal K 𝔣 χ (((J : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)‖
          * ‖((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)‖ := by
        unfold idealWeight
        exact norm_mul _ _
    _ ≤ 1 * ‖((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)‖ := by gcongr
    _ = ‖((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ)) ^ (-s)‖ := one_mul _

/-- The ideal sum splits over the ideal classes. -/
private theorem tsum_idealWeight_eq_sum_classes (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    (∑' J : (Ideal (𝓞 K))⁰, idealWeight K 𝔣 χ s J)
      = ∑ C : ClassGroup (𝓞 K),
          ∑' J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}, idealWeight K 𝔣 χ s J := by
  have hsum : Summable (idealWeight K 𝔣 χ s) := summable_idealWeight K 𝔣 χ h𝔣 hs
  have hsig : Summable (fun p : (Σ C : ClassGroup (𝓞 K),
      {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}) => idealWeight K 𝔣 χ s p.2.1) :=
    (Equiv.sigmaFiberEquiv
      (ClassGroup.mk0 : (Ideal (𝓞 K))⁰ → ClassGroup (𝓞 K))).summable_iff.mpr hsum
  calc (∑' J : (Ideal (𝓞 K))⁰, idealWeight K 𝔣 χ s J)
      = ∑' p : (Σ C : ClassGroup (𝓞 K),
            {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}),
          idealWeight K 𝔣 χ s ((Equiv.sigmaFiberEquiv
            (ClassGroup.mk0 : (Ideal (𝓞 K))⁰ → ClassGroup (𝓞 K))) p) :=
        (Equiv.tsum_eq _ _).symm
    _ = ∑' p : (Σ C : ClassGroup (𝓞 K),
            {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}), idealWeight K 𝔣 χ s p.2.1 :=
        tsum_congr (fun p => by rw [Equiv.sigmaFiberEquiv_apply])
    _ = ∑' C : ClassGroup (𝓞 K),
          ∑' J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}, idealWeight K 𝔣 χ s J :=
        Summable.tsum_sigma hsig
    _ = ∑ C : ClassGroup (𝓞 K),
          ∑' J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}, idealWeight K 𝔣 χ s J :=
        tsum_fintype _

/-- **The per-class term of the unfold.** For a class `C`, with `𝔞 = classRepr K C`, the class
constant `rayGammaConst` times the Mellin transform of the kernel of `𝔞` is the archimedean factor
`rayGammaFactor` times the χ-weighted ideal sum of the class `C`. -/
private theorem perClass (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) (C : ClassGroup (𝓞 K)) :
    rayGammaConst K 𝔣 S (classRepr K C) h𝔣
        * mellin (rayKernel K 𝔣 χ S (classRepr K C)) ((nK K : ℂ) * s / 2)
      = rayGammaFactor K 𝔣 S s
        * ∑' J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}, idealWeight K 𝔣 χ s J := by
  set 𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ := classRepr K C with h𝔞
  -- the class of `𝔞` is `C⁻¹`, so the fibre of `mk0` at `C` is the fibre at `(mk 𝔞)⁻¹`
  have hfiber : (ClassGroup.mk K 𝔞)⁻¹ = C := by rw [h𝔞, mk_classRepr, inv_inv]
  rw [← hfiber]
  -- positivity of the two constants
  have hAbpos : (0:ℝ) < (2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K := by
    have h1 : (0:ℝ) < (2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) := zpow_pos (by norm_num) _
    have h2 : (0:ℝ) < (nK K : ℝ) := by
      have h := Module.finrank_pos (R := ℚ) (M := K)
      exact_mod_cast h
    have h3 : (0:ℝ) < regulator K := regulator_pos K
    exact mul_pos (mul_pos h1 h2) h3
  have hNpos : (0:ℝ) < (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    have h0 : FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun h =>
      Units.ne_zero 𝔞 (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact lt_of_le_of_ne (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))
      (Ne.symm (by exact_mod_cast h0))
  -- **the fold is unconditional on the half-plane**
  have hM := rayMellin_unfold_eq K 𝔣 χ S 𝔞 h𝔣 hs
  -- **the value of one orbit integral**, summed
  have hConst : (∑' ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
        ∫ p in (Set.Ioi (0:ℝ)) ×ˢ (Set.univ : Set (logSpace K)),
          rayMellinSummand K 𝔣 χ S 𝔞 s (orbitRepr K 𝔞 ω) p)
      = (((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ)⁻¹ : ℝ)
        * (((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2)))
        * rayArchBlock K S s
        * (∑' ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
            chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (orbitRepr K 𝔞 ω)
                * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
              * (((|(Algebra.norm ℚ (orbitRepr K 𝔞 ω) : ℚ)| : ℝ) : ℂ) ^ (-s))) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun ω => by
      rw [rayOrbitIntegral_eq K 𝔣 χ S 𝔞 h𝔣 hs ω]
      ring)
  -- **the orbit → ideal dictionary**
  have hReindex : (∑' ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
        chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (orbitRepr K 𝔞 ω)
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
          * (((|(Algebra.norm ℚ (orbitRepr K 𝔞 ω) : ℚ)| : ℝ) : ℂ) ^ (-s)))
      = (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
        * ∑' J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = (ClassGroup.mk K 𝔞)⁻¹},
            idealWeight K 𝔣 χ s J := by
    have key : ∀ ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
        chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (orbitRepr K 𝔞 ω)
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
          * (((|(Algebra.norm ℚ (orbitRepr K 𝔞 ω) : ℚ)| : ℝ) : ℂ) ^ (-s))
        = (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
          * idealWeight K 𝔣 χ s ((orbitQuotEquiv K 𝔞) ω) := by
      intro ω
      have hout : (((orbitQuotEquiv K 𝔞 ω : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
          = orbitToIdeal K 𝔞 ω.out := by
        conv_lhs => rw [← ω.out_eq]
        rfl
      have hrepr : orbitRepr K 𝔞 ω = (ω.out : K) := rfl
      -- the character
      have hchi : chiIdeal K 𝔣 χ ((((orbitQuotEquiv K 𝔞 ω : (Ideal (𝓞 K))⁰) :
            Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K)
          = chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (orbitRepr K 𝔞 ω)
              * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) := by
        rw [hout, hrepr, coe_orbitToIdeal]
      -- the norms
      have hnorm : (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
          * (((Ideal.absNorm (((orbitQuotEquiv K 𝔞 ω : (Ideal (𝓞 K))⁰) :
                Ideal (𝓞 K))) : ℂ)) ^ (-s))
          = (((|(Algebra.norm ℚ (orbitRepr K 𝔞 ω) : ℚ)| : ℝ) : ℂ) ^ (-s)) := by
        rw [hout, hrepr]
        have h := absNorm_orbitToIdeal K 𝔞 ω.out
        have h' : (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℚ)
            * (Ideal.absNorm (orbitToIdeal K 𝔞 ω.out : Ideal (𝓞 K)) : ℚ)
            = |(Algebra.norm ℚ (ω.out : K) : ℚ)| := by
          rw [mul_comm]
          exact h
        have hR : (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
            * (Ideal.absNorm (orbitToIdeal K 𝔞 ω.out : Ideal (𝓞 K)) : ℝ)
            = |((Algebra.norm ℚ (ω.out : K) : ℚ) : ℝ)| := by
          have h2 := congrArg (fun q : ℚ => (q : ℝ)) h'
          push_cast at h2
          exact h2
        have hM0 : (0:ℝ) ≤ (FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) :=
          Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
        have hN0 : (0:ℝ) ≤ (Ideal.absNorm
            (orbitToIdeal K 𝔞 ω.out : Ideal (𝓞 K)) : ℝ) := Nat.cast_nonneg _
        rw [← Complex.ofReal_natCast
            (Ideal.absNorm (orbitToIdeal K 𝔞 ω.out : Ideal (𝓞 K))),
          ← Complex.mul_cpow_ofReal_nonneg hM0 hN0, ← Complex.ofReal_mul, hR]
      unfold idealWeight
      rw [← hchi, ← hnorm]
      ring
    calc (∑' ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
          chiIdeal K 𝔣 χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ (orbitRepr K 𝔞 ω)
              * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
            * (((|(Algebra.norm ℚ (orbitRepr K 𝔞 ω) : ℚ)| : ℝ) : ℂ) ^ (-s)))
        = ∑' ω : Quotient (MulAction.orbitRel ((𝓞 K)ˣ) (nonzeroIdeal K 𝔞)),
            (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
              * idealWeight K 𝔣 χ s ((orbitQuotEquiv K 𝔞) ω) := tsum_congr key
      _ = ∑' J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = (ClassGroup.mk K 𝔞)⁻¹},
            (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
              * idealWeight K 𝔣 χ s J :=
        Equiv.tsum_eq (orbitQuotEquiv K 𝔞)
          (fun J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = (ClassGroup.mk K 𝔞)⁻¹} =>
            (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
              * idealWeight K 𝔣 χ s J)
      _ = (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
            * ∑' J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = (ClassGroup.mk K 𝔞)⁻¹},
                idealWeight K 𝔣 χ s J := tsum_mul_left
  -- **the archimedean constants**
  have hK0 : rayGammaConst K 𝔣 S 𝔞 h𝔣 * (torsionOrder K : ℂ)
      * ((((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ)⁻¹ : ℝ) : ℂ)
      * (((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2)))
      * rayArchBlock K S s
      = (2 : ℂ) ^ nrComplexPlaces K * (((Real.sqrt (rayScale K 𝔣 𝔞) : ℝ) : ℂ)) ^ S.card
          * (((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2)))
          * rayArchBlock K S s := by
    unfold rayGammaConst
    have hT : (torsionOrder K : ℂ) ≠ 0 := by
      exact_mod_cast (torsionOrder_pos K).ne'
    have hAb : (((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hAbpos.ne'
    rw [Complex.ofReal_inv]
    field_simp
  have hNmul : (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ s)
      * (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s)) = 1 := by
    have hNne : (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hNpos.ne'
    rw [← Complex.cpow_add _ _ hNne, add_neg_cancel, Complex.cpow_zero]
  have hFinal : rayGammaConst K 𝔣 S 𝔞 h𝔣 * (torsionOrder K : ℂ)
      * ((((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ)⁻¹ : ℝ) : ℂ)
      * (((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2)))
      * rayArchBlock K S s
      * (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
      = rayGammaFactor K 𝔣 S s := by
    rw [hK0, rayArchBlock_const K 𝔣 S 𝔞 h𝔣 s, mul_assoc, hNmul, mul_one]
  -- **assembly**
  calc rayGammaConst K 𝔣 S 𝔞 h𝔣
        * mellin (rayKernel K 𝔣 χ S 𝔞) ((nK K : ℂ) * s / 2)
      = rayGammaConst K 𝔣 S 𝔞 h𝔣
          * ((torsionOrder K : ℂ)
            * (((((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ)⁻¹ : ℝ) : ℂ)
              * (((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2)))
              * rayArchBlock K S s
              * ((((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
                * ∑' J : {J : (Ideal (𝓞 K))⁰ //
                      ClassGroup.mk0 J = (ClassGroup.mk K 𝔞)⁻¹},
                    idealWeight K 𝔣 χ s J))) := by
        rw [hM, hConst, hReindex]
    _ = rayGammaFactor K 𝔣 S s
        * ∑' J : {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = (ClassGroup.mk K 𝔞)⁻¹},
            idealWeight K 𝔣 χ s J := by
        rw [show rayGammaConst K 𝔣 S 𝔞 h𝔣
              * ((torsionOrder K : ℂ)
                * (((((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ)⁻¹ : ℝ) : ℂ)
                  * (((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2)))
                  * rayArchBlock K S s
                  * ((((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s))
                    * ∑' J : {J : (Ideal (𝓞 K))⁰ //
                          ClassGroup.mk0 J = (ClassGroup.mk K 𝔞)⁻¹},
                        idealWeight K 𝔣 χ s J)))
            = (rayGammaConst K 𝔣 S 𝔞 h𝔣 * (torsionOrder K : ℂ)
                * ((((2:ℝ) ^ ((nrRealPlaces K : ℤ) - 1) * nK K * regulator K : ℝ)⁻¹ : ℝ) : ℂ)
                * (((rayScale K 𝔣 𝔞 : ℝ) : ℂ) ^ (-(((nK K : ℂ) * s + (S.card : ℂ)) / 2)))
                * rayArchBlock K S s
                * (((FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) : ℂ) ^ (-s)))
              * ∑' J : {J : (Ideal (𝓞 K))⁰ //
                    ClassGroup.mk0 J = (ClassGroup.mk K 𝔞)⁻¹},
                  idealWeight K 𝔣 χ s J from by ring]
        rw [hFinal]

/-- **The unfold.** On the convergence half-plane the completed L-series is a sum, over the ideal
class group, of the Mellin transforms of the kernels: the χ-weighted θ-series of `𝔞` runs over the
inverse class of `𝔞`, and the normalisation `rayGammaConst` makes the class dependence a constant.
There is **no** hypothesis on the inversion's polar term: nothing in the identity uses decay at `0`,
only the pointwise orbit-integral formula and the absolute summability of the ideal sum on
`1 < s.re`. -/
theorem completedRayL_eq_sum_mellin (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    completedRayL K 𝔣 χ S s
      = ∑ C : ClassGroup (𝓞 K), rayGammaConst K 𝔣 S (classRepr K C) h𝔣
          * mellin (rayKernel K 𝔣 χ S (classRepr K C)) ((nK K : ℂ) * s / 2) := by
  have hcomp : completedRayL K 𝔣 χ S s
      = rayGammaFactor K 𝔣 S s * ∑' J : (Ideal (𝓞 K))⁰, idealWeight K 𝔣 χ s J := by
    unfold completedRayL rayGammaFactor
    rw [rayClassLSeries_eq_tsum_chiIdeal K 𝔣 χ h𝔣 hs, ← Complex.ofReal_mul]
    rfl
  rw [hcomp, tsum_idealWeight_eq_sum_classes K 𝔣 χ h𝔣 hs, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun C _ => (perClass K 𝔣 χ S h𝔣 hs C).symm)

/-- The archimedean factor is invertible for `𝔣 ≠ ⊥`, where its base `|disc K| * N𝔣` is nonzero:
its inverse is what turns entireness of the completed L-series into entireness of the series itself.
At `𝔣 = ⊥` the statement fails — the base vanishes, so the factor is `1` at `s = 0` and `0` elsewhere.

The factorisation is taken in inverted form because `Γ_ℝ` and `Γ_ℂ` do vanish (at the nonpositive
even integers resp. the nonpositive integers); `inv_pow` is unconditional, so the inverse splits. -/
theorem differentiable_inv_rayGammaFactor (h𝔣 : 𝔣 ≠ ⊥) :
    Differentiable ℂ fun s => (rayGammaFactor K 𝔣 S s)⁻¹ := by
  have hdiscr : (|(discr K : ℝ)|) ≠ 0 :=
    abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hnorm : (Ideal.absNorm 𝔣 : ℝ) ≠ 0 := by
    have h : Ideal.absNorm 𝔣 ≠ 0 := fun h0 => h𝔣 (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast h
  have hbne : (((|(discr K : ℝ)| : ℝ) : ℂ) * ((Ideal.absNorm 𝔣 : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hdiscr) (Complex.ofReal_ne_zero.mpr hnorm)
  have hkey : ∀ s : ℂ, (rayGammaFactor K 𝔣 S s)⁻¹
      = ((Gammaℂ s)⁻¹) ^ (nrComplexPlaces K) * ((Gammaℝ (s + 1))⁻¹) ^ S.card
        * ((Gammaℝ s)⁻¹) ^ (nrRealPlaces K - S.card)
        * (((((|(discr K : ℝ)| : ℝ) : ℂ) * ((Ideal.absNorm 𝔣 : ℝ) : ℂ)) ^ (s / 2))⁻¹) := by
    intro s
    simp only [rayGammaFactor]
    rw [mul_inv, mul_inv, mul_inv, ← inv_pow, ← inv_pow, ← inv_pow]
    ring
  rw [show (fun s : ℂ => (rayGammaFactor K 𝔣 S s)⁻¹)
      = fun s : ℂ => ((Gammaℂ s)⁻¹) ^ (nrComplexPlaces K) * ((Gammaℝ (s + 1))⁻¹) ^ S.card
        * ((Gammaℝ s)⁻¹) ^ (nrRealPlaces K - S.card)
        * (((((|(discr K : ℝ)| : ℝ) : ℂ) * ((Ideal.absNorm 𝔣 : ℝ) : ℂ)) ^ (s / 2))⁻¹) from
    funext hkey]
  refine (((Complex.differentiable_Gammaℂ_inv.pow _).mul
    ((Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)).pow _)).mul
    (Complex.differentiable_Gammaℝ_inv.pow _)).mul ?_
  have hpow : Differentiable ℂ fun s : ℂ =>
      (((|(discr K : ℝ)| : ℝ) : ℂ) * ((Ideal.absNorm 𝔣 : ℝ) : ℂ)) ^ (s / 2) :=
    Differentiable.const_cpow
      (c := (((|(discr K : ℝ)| : ℝ) : ℂ) * ((Ideal.absNorm 𝔣 : ℝ) : ℂ)))
      (f := fun s : ℂ => s / 2) (differentiable_id.div_const 2) (Or.inl hbne)
  exact hpow.inv (fun s => by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hbne)

/-- A coset representative exists in every ideal class: an element of `𝔞` whose principal ideal
scaled back to `𝓞 K` is coprime to `𝔣` and coprime to the modulus. The Chinese remainder theorem
prescribes its valuation at every prime over `𝔣` to be exactly that of `𝔞`. -/
theorem le_count_span_iff_mem_pow {y : 𝓞 K} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    y ∈ v.asIdeal ^ k
      ↔ (k : ℤ) ≤ FractionalIdeal.count K v
          ((Ideal.span {y} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  have hspan0 : (Ideal.span {y} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hy
  rw [FractionalIdeal.count_coe K v hspan0]
  have hirr : Irreducible (Associates.mk v.asIdeal) := v.associates_irreducible
  have hmk0 : Associates.mk (Ideal.span {y} : Ideal (𝓞 K)) ≠ 0 :=
    Associates.mk_ne_zero.mpr hspan0
  constructor
  · intro hmem
    have hdvd : v.asIdeal ^ k ∣ Ideal.span {y} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_le.trans Set.singleton_subset_iff).mpr hmem)
    have hmk := Associates.mk_le_mk_iff_dvd.mpr hdvd
    rw [Associates.mk_pow] at hmk
    exact_mod_cast (Associates.prime_pow_dvd_iff_le hmk0 hirr).mp hmk
  · intro hle
    have hk : k ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {y})).factors := by
      exact_mod_cast hle
    have hmk := (Associates.prime_pow_dvd_iff_le hmk0 hirr).mpr hk
    rw [← Associates.mk_pow] at hmk
    exact (Ideal.span_le.trans Set.singleton_subset_iff).mp
      (Ideal.le_of_dvd (Associates.mk_le_mk_iff_dvd.mp hmk))

theorem exists_isCoprimeGenerator (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ x₀ : K, IsCoprimeGenerator K 𝔣 χ 𝔞 x₀ := by
  classical
  by_cases htop : 𝔣 = ⊤
  · -- At the unit modulus *every* ideal is coprime: any nonzero element of `𝔞` works.
    have h𝔞0 : (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := Units.ne_zero 𝔞
    have hbot : ((𝔞 : FractionalIdeal (𝓞 K)⁰ K)).coeToSubmodule ≠ ⊥ := fun h =>
      h𝔞0 (FractionalIdeal.coeToSubmodule_inj.mp (h.trans FractionalIdeal.coe_zero.symm))
    obtain ⟨x₀, hx₀mem, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hmem : x₀ ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := FractionalIdeal.mem_coe.mp hx₀mem
    have hJ0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx₀0) (Units.ne_zero 𝔞⁻¹)
    have hJc : Units.mk0 _ hJ0 ∈ coprimeToModulus K 𝔣 := by
      rw [htop, coprimeToModulus_top]
      exact Subgroup.mem_top _
    exact ⟨x₀, hmem, chiIdeal_ne_zero_of_mem K 𝔣 χ hJ0 hJc⟩
  · -- `𝔞 = (d)⁻¹ 𝔟` with `𝔟` integral.
    obtain ⟨d, 𝔟, hd0, h𝔞⟩ :=
      FractionalIdeal.exists_eq_spanSingleton_mul (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
    have h𝔟0 : 𝔟 ≠ 0 := by
      rintro rfl
      exact Units.ne_zero 𝔞 (by rw [h𝔞, Ideal.zero_eq_bot, FractionalIdeal.coeIdeal_bot, mul_zero])
    have h𝔣0 : 𝔣 ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
    -- The primes that matter, and the exponent of `𝔟` at each.
    have hfin : {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ 𝔣 * 𝔟}.Finite :=
      Ideal.finite_factors (mul_ne_zero h𝔣0 h𝔟0)
    set s : Finset (HeightOneSpectrum (𝓞 K)) := hfin.toFinset with hsdef
    set c : HeightOneSpectrum (𝓞 K) → ℕ :=
      fun v => (Associates.mk v.asIdeal).count (Associates.mk 𝔟).factors with hcdef
    -- At a prime over `𝔣` pick an element of exact valuation `c v`, elsewhere `0`.
    have hpick : ∀ v : HeightOneSpectrum (𝓞 K), ∃ x : 𝓞 K,
        (v.asIdeal ∣ 𝔣 → x ∈ v.asIdeal ^ (c v) ∧ x ∉ v.asIdeal ^ (c v + 1))
          ∧ (¬ v.asIdeal ∣ 𝔣 → x = 0) := by
      intro v
      by_cases hdvd : v.asIdeal ∣ 𝔣
      · have hlt : v.asIdeal ^ (c v + 1) < v.asIdeal ^ (c v) :=
          Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self _)
        obtain ⟨x, hx1, hx2⟩ := SetLike.exists_of_lt hlt
        exact ⟨x, fun _ => ⟨hx1, hx2⟩, fun h => absurd hdvd h⟩
      · exact ⟨0, fun h => absurd h hdvd, fun _ => rfl⟩
    choose xv hxv𝔣 hxv0 using hpick
    -- Chinese remainder: `y ≡ xv v` modulo `v ^ (c v + 1)` for every prime.
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
      (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) (fun v => c v + 1)
      (fun v _ => Ideal.prime_of_isPrime v.ne_bot v.isPrime)
      (fun v _ w _ hvw => fun h => hvw (HeightOneSpectrum.ext h))
      (fun v => xv v.1)
    -- A prime over `𝔣`, to see that `y` is not zero and that `s` is not empty.
    obtain ⟨mx, hmx, hlemx⟩ := Ideal.exists_le_maximal 𝔣 htop
    have hmxbot : mx ≠ ⊥ := fun h => h𝔣 (le_bot_iff.mp (h ▸ hlemx))
    set v₀ : HeightOneSpectrum (𝓞 K) := ⟨mx, hmx.isPrime, hmxbot⟩ with hv₀def
    have hv₀𝔣 : v₀.asIdeal ∣ 𝔣 := Ideal.dvd_iff_le.mpr hlemx
    have hv₀s : v₀ ∈ s := by
      rw [hsdef, hfin.mem_toFinset]
      exact Dvd.dvd.mul_right hv₀𝔣 𝔟
    have hy0 : y ≠ 0 := by
      rintro rfl
      have h1 := hy v₀ hv₀s
      rw [zero_sub] at h1
      exact (hxv𝔣 v₀ hv₀𝔣).2 (by simpa using Submodule.neg_mem _ h1)
    have hycount_ge : ∀ v ∈ s, (c v : ℤ) ≤ FractionalIdeal.count K v
        ((Ideal.span {y} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      intro v hv
      rw [← le_count_span_iff_mem_pow K hy0 v (c v)]
      have hsub : y - xv v ∈ v.asIdeal ^ (c v + 1) := hy v hv
      have hsplit : y = xv v + (y - xv v) := by ring
      by_cases hdvd : v.asIdeal ∣ 𝔣
      · rw [hsplit]
        exact add_mem (hxv𝔣 v hdvd).1 (Ideal.pow_le_pow_right (Nat.le_succ _) hsub)
      · rw [hxv0 v hdvd, sub_zero] at hsub
        exact Ideal.pow_le_pow_right (Nat.le_succ _) hsub
    have hycount_eq : ∀ v ∈ s, v.asIdeal ∣ 𝔣 → FractionalIdeal.count K v
        ((Ideal.span {y} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = (c v : ℤ) := by
      intro v hv hdvd
      refine le_antisymm ?_ (hycount_ge v hv)
      by_contra hgt
      rw [not_le] at hgt
      have hsucc : ((c v + 1 : ℕ) : ℤ) ≤ FractionalIdeal.count K v
          ((Ideal.span {y} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
        push_cast
        omega
      have hmem := (le_count_span_iff_mem_pow K hy0 v (c v + 1)).mpr hsucc
      have hsub : y - xv v ∈ v.asIdeal ^ (c v + 1) := hy v hv
      have h2 : xv v ∈ v.asIdeal ^ (c v + 1) := by
        have hsplit : xv v = y - (y - xv v) := by ring
        rw [hsplit]
        exact sub_mem hmem hsub
      exact (hxv𝔣 v hdvd).2 h2
    have h𝔟count : ∀ v : HeightOneSpectrum (𝓞 K),
        FractionalIdeal.count K v ((𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = (c v : ℤ) := by
      intro v
      rw [FractionalIdeal.count_coe K v h𝔟0]
    have hcoffs : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ s → c v = 0 := by
      intro v hv
      by_contra hne
      apply hv
      rw [hsdef, hfin.mem_toFinset]
      have hdvd : v.asIdeal ∣ 𝔟 := by
        have := Associates.le_of_count_ne_zero (Associates.mk_ne_zero.mpr h𝔟0)
          v.associates_irreducible hne
        rwa [Associates.mk_le_mk_iff_dvd] at this
      exact Dvd.dvd.mul_left hdvd 𝔣
    -- The element `x₀ = y / d`, its principal ideal, and its weighted inverse.
    have hyK0 : algebraMap (𝓞 K) K y ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hy0
    have hdK0 : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hd0
    set x₀ : K := algebraMap (𝓞 K) K y * (algebraMap (𝓞 K) K d)⁻¹ with hx₀def
    have hinv : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K d)⁻¹)
        = (((Ideal.span {d} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
      rw [FractionalIdeal.coeIdeal_span_singleton]
      refine eq_inv_of_mul_eq_one_right ?_
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hdK0,
        FractionalIdeal.spanSingleton_one]
    have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
        = (((Ideal.span {y} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
          * (((Ideal.span {d} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
      rw [hx₀def, ← FractionalIdeal.spanSingleton_mul_spanSingleton, hinv,
        ← FractionalIdeal.coeIdeal_span_singleton]
    have hspany0 : ((Ideal.span {y} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      rw [Ne, FractionalIdeal.coeIdeal_eq_zero, Ideal.span_singleton_eq_bot]
      exact hy0
    have hspand0 : ((Ideal.span {d} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      rw [Ne, FractionalIdeal.coeIdeal_eq_zero, Ideal.span_singleton_eq_bot]
      exact hd0
    have hspanx₀0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀ ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr (mul_ne_zero hyK0 (inv_ne_zero hdK0))
    have h𝔞inv : ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
        = (((𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hJ0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      mul_ne_zero hspanx₀0 (Units.ne_zero 𝔞⁻¹)
    have hJcount : ∀ v : HeightOneSpectrum (𝓞 K),
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
        = FractionalIdeal.count K v
            ((Ideal.span {y} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          - FractionalIdeal.count K v ((𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      intro v
      rw [FractionalIdeal.count_mul K v hspanx₀0 (Units.ne_zero _), hspan,
        FractionalIdeal.count_mul K v hspany0 (inv_ne_zero hspand0),
        FractionalIdeal.count_inv, h𝔞inv, FractionalIdeal.count_inv, h𝔞,
        FractionalIdeal.count_mul K v
          (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hdK0))
          (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔟0),
        hinv, FractionalIdeal.count_inv]
      ring
    have hJle : FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
      refine le_one_of_forall_count_nonneg K hJ0 fun v => ?_
      rw [hJcount v, h𝔟count v]
      by_cases hv : v ∈ s
      · linarith [hycount_ge v hv]
      · rw [hcoffs v hv]
        have := FractionalIdeal.count_coe_nonneg K v (Ideal.span {y} : Ideal (𝓞 K))
        push_cast
        linarith
    have hJc : Units.mk0 _ hJ0 ∈ coprimeToModulus K 𝔣 := by
      rw [mem_coprimeToModulus_iff K]
      intro v hdvd
      have hvs : v ∈ s := by
        rw [hsdef, hfin.mem_toFinset]
        exact Dvd.dvd.mul_right hdvd 𝔟
      rw [Units.val_mk0, hJcount v, h𝔟count v, hycount_eq v hvs hdvd]
      ring
    have hmem : x₀ ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← FractionalIdeal.spanSingleton_le_iff_mem]
      have h1 := mul_le_mul_left hJle (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
      rw [one_mul] at h1
      calc FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
          = FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
            * (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
              * (𝔞 : FractionalIdeal (𝓞 K)⁰ K)) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ x₀
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
            * (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by rw [mul_assoc]
        _ ≤ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := h1
    exact ⟨x₀, hmem, chiIdeal_ne_zero_of_mem K 𝔣 χ hJ0 hJc⟩

/-! ## §10. The two targets -/

/-- **Rapid decay.** Both kernels decay faster than every power of `t` at infinity. No hypothesis
`χ ≠ 1` is used: the `x = 0` term of `rayTheta` vanishes because `uWeight 0 = 0`. For the dual
kernel the dual series is indexed by the *nonzero* elements of the dual lattice
(`rayDualTheta`), so it has no `z = 0` term at all. -/
theorem rayKernel_isBigO_decay (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K}
    (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    (∀ r : ℝ, rayKernel K 𝔣 χ S 𝔞 =O[atTop] (· ^ r))
      ∧ (∀ r : ℝ, rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀ =O[atTop] (· ^ r)) := by
  have _ := hx₀
  constructor
  · intro r
    obtain ⟨C, p, hp, h⟩ := exists_rayKernel_bound (S := S) (𝔞 := 𝔞) h𝔣
    exact isBigO_of_bound_pow hp S.card h r
  · intro r
    obtain ⟨C, p, hp, h⟩ := exists_rayDualKernel_bound (S := S) (𝔞 := 𝔞) h𝔣 x₀
    exact isBigO_of_bound_pow hp S.card h r

/-! ## The two properties of the kernels -/

/-- **The inversion.** The kernels are swapped by `t ↦ 1/t` up to the weight `t^{nK/2}` and a
nonzero constant, the root number of `χ`.

The polar term of the inversion is `hpol`'s product `rayPolyWeight K S 0 * ∑_a chiFin a`; it vanishes
when `S` is nonempty (the polynomial weight is `0` at the origin) and when `χ` is nontrivial on the
finite quotient `(𝓞 K ⧸ 𝔣)ˣ`. The case it does *not* cover — `S = ∅` with `χ` trivial on that quotient,
i.e. `χ` read through the class group — is the wide case, whose `L`-series is the class sum of the
ported per-class completed zetas; it is handled on the row's side (`FunctionalEquation.lean`), not
here. -/

theorem rayKernel_functionalEquation [Fintype (𝓞 K ⧸ 𝔣)] (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤)
    (hS : IsParity K 𝔣 χ S) (hχ : χ ≠ 1) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀)
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) = 0) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ t ∈ Set.Ioi (0:ℝ),
      rayKernel K 𝔣 χ S 𝔞 (1 / t)
        = ε * ((t : ℂ) ^ ((nK K : ℂ) / 2)) * rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀ t := by
  obtain ⟨ε₀, hε₀, hinv⟩ := thetaInversion_holds K 𝔣 χ S 𝔞 h𝔣 h𝔣' hS hχ hx₀ hpol
  exact rayKernel_functionalEquation_of_thetaInversion K 𝔣 χ S 𝔞 h𝔣 hx₀ hε₀ hinv

/-- **Rapid decay.** Both kernels decay faster than every power of `t` at infinity, for every `χ`:
each is a sum over the **nonzero** lattice elements, so neither has a constant term. -/
theorem rayKernel_isBigO (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K}
    (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    (∀ r : ℝ, rayKernel K 𝔣 χ S 𝔞 =O[atTop] (· ^ r))
      ∧ (∀ r : ℝ, rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀ =O[atTop] (· ^ r)) :=
  rayKernel_isBigO_decay K 𝔣 χ S 𝔞 h𝔣 hx₀

/-- **Continuity.** Both kernels are continuous on `t > 0`: the θ-series converges locally uniformly
there, dominated by a Gaussian at a fixed base point. -/
theorem rayKernel_continuousOn (h𝔣 : 𝔣 ≠ ⊥) {x₀ : K}
    (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀) :
    ContinuousOn (rayKernel K 𝔣 χ S 𝔞) (Set.Ioi 0)
      ∧ ContinuousOn (rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀) (Set.Ioi 0) := by
  have _ := hx₀
  have hprimal : ContinuousOn (fun t : ℝ => ∫ u in unitBox K,
      rayParityWeight K S (t, u) * rayTheta K 𝔣 χ S 𝔞 t u) (Set.Ioi 0) :=
    continuousOn_kernel (S := S) (Θ := fun t u => rayTheta K 𝔣 χ S 𝔞 t u)
      (fun a b ha => continuousOn_rayTheta_integrand (S := S) (𝔞 := 𝔞) h𝔣 ha)
      (fun a ha => exists_rayTheta_bound (S := S) (𝔞 := 𝔞) h𝔣 ha)
  have hdual : ContinuousOn (fun t : ℝ => ∫ u in unitBox K,
      rayParityWeight K S (t, u) * rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u) (Set.Ioi 0) :=
    continuousOn_kernel (S := S) (Θ := fun t u => rayDualTheta K 𝔣 χ S 𝔞 h𝔣 x₀ t u)
      (fun a b ha => continuousOn_rayDualTheta_integrand (S := S) (𝔞 := 𝔞) h𝔣 x₀ ha)
      (fun a ha => exists_rayDualTheta_bound (S := S) (𝔞 := 𝔞) h𝔣 x₀ ha)
  exact ⟨hprimal, hdual⟩

/-- **The strong pair.** The two kernels are the two halves of a strong `WeakFEPair` with weight
`nK/2`: their Mellin transform is entire, and their constant terms vanish because `χ ≠ 1`. -/
theorem exists_rayPair [Fintype (𝓞 K ⧸ 𝔣)] (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣 ≠ ⊤)
    (hS : IsParity K 𝔣 χ S) (hχ : χ ≠ 1) {x₀ : K} (hx₀ : IsCoprimeGenerator K 𝔣 χ 𝔞 x₀)
    (hpol : rayPolyWeight K S (0 : K) * gaussSummand K 𝔣 χ S h𝔣 (0 : K) = 0) :
    ∃ P : WeakFEPair ℂ, IsStrongFEPair P ∧ P.k = (nK K : ℝ) / 2
      ∧ P.f = rayKernel K 𝔣 χ S 𝔞 ∧ P.g = rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀ := by
  obtain ⟨ε, hε, hεeq⟩ := rayKernel_functionalEquation K 𝔣 χ S 𝔞 h𝔣 h𝔣' hS hχ hx₀ hpol
  obtain ⟨hfC, hgC⟩ := rayKernel_continuousOn K 𝔣 χ S 𝔞 h𝔣 hx₀
  obtain ⟨hfO, hgO⟩ := rayKernel_isBigO K 𝔣 χ S 𝔞 h𝔣 hx₀
  refine ⟨{ f := rayKernel K 𝔣 χ S 𝔞
            g := rayDualKernel K 𝔣 χ S 𝔞 h𝔣 x₀
            k := (nK K : ℝ) / 2
            ε := ε
            f₀ := 0
            g₀ := 0
            hf_int := hfC.locallyIntegrableOn measurableSet_Ioi
            hg_int := hgC.locallyIntegrableOn measurableSet_Ioi
            hk := div_pos (by exact_mod_cast Module.finrank_pos) two_pos
            hε := hε
            h_feq := ?_
            hf_top := fun r => ?_
            hg_top := fun r => ?_ }, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · intro t ht
    rw [smul_eq_mul, Complex.ofReal_cpow (le_of_lt ht)]
    have hcast : ((↑((nK K : ℝ) / 2) : ℂ)) = (nK K : ℂ) / 2 := by push_cast; ring
    rw [hcast]
    exact hεeq t ht
  · simpa using hfO r
  · simpa using hgO r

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

section TopWeight

variable {K : Type} [Field K] [NumberField K]

/-- **The weight at the unit modulus is constant** (math/031 (13.4)). Every fractional ideal is
coprime to `⊤`, so `chiIdeal` is multiplicative on all nonzero ideals; `IsParity` at `⊤` is vacuous
(`α - 1 ∈ ⊤` always) and reads `chiIdeal (α) = signAt α`; writing `x = n / d` and using
`signAt² = 1` cancels the sign of `x` against the sign of `d`. -/
theorem uWeight_top_eq (χ : NarrowRayClassGroup K (⊤ : Ideal (𝓞 K)) →* ℂ)
    (S : Finset {w : InfinitePlace K // w.IsReal}) (hS : IsParity K (⊤ : Ideal (𝓞 K)) χ S)
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : K} (hx : x ≠ 0) :
    uWeight K (⊤ : Ideal (𝓞 K)) χ S 𝔞 x
      = chiIdeal K (⊤ : Ideal (𝓞 K)) χ
          (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) := by
  -- every fractional ideal is a unit is coprime to `⊤`
  have htop : ∀ U : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      U ∈ coprimeToModulus K (⊤ : Ideal (𝓞 K)) := by
    intro U
    rw [coprimeToModulus_top]
    exact Subgroup.mem_top U
  -- write `x = n / d` with `n d : 𝓞 K`
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdK : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd0
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hx
    rw [← hnd]
    simp
  have hnK : (n : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hn0
  have hnd' : x * (d : K) = (n : K) := by
    rw [← hnd, div_mul_cancel₀ _ hdK]
  -- the principal ideals of `d`, `n`
  have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ x * prinFI K d = prinFI K n := by
    have hd' : prinFI K d = FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K) := by
      show ((Ideal.span {d} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = _
      rw [FractionalIdeal.coeIdeal_span_singleton]
    have hn' : prinFI K n = FractionalIdeal.spanSingleton (𝓞 K)⁰ (n : K) := by
      show ((Ideal.span {n} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = _
      rw [FractionalIdeal.coeIdeal_span_singleton]
    rw [hd', hn', ← hnd', ← FractionalIdeal.spanSingleton_mul_spanSingleton]
  -- multiplicativity of `chiIdeal` at `⊤`
  have hx0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
  have hC0 : (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 :=
    Units.ne_zero _
  have h1 : chiIdeal K (⊤ : Ideal (𝓞 K)) χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
      * chiIdeal K (⊤ : Ideal (𝓞 K)) χ (prinFI K d)
      = chiIdeal K (⊤ : Ideal (𝓞 K)) χ (prinFI K n)
        * chiIdeal K (⊤ : Ideal (𝓞 K)) χ
            (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) := by
    have hAC0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      mul_ne_zero hx0 hC0
    rw [← chiIdeal_mul_of_mem K (⊤ : Ideal (𝓞 K)) χ hAC0 (prinFI_ne_zero K hd0)
        (htop _) (htop _),
      ← chiIdeal_mul_of_mem K (⊤ : Ideal (𝓞 K)) χ (prinFI_ne_zero K hn0) hC0
        (htop _) (htop _)]
    congr 1
    rw [← hspan]
    ring
  -- `IsParity` at `⊤`
  have hSn : chiIdeal K (⊤ : Ideal (𝓞 K)) χ (prinFI K n) = signAt K S (n : K) :=
    hS n hn0 (Submodule.mem_top)
  have hSd : chiIdeal K (⊤ : Ideal (𝓞 K)) χ (prinFI K d) = signAt K S (d : K) :=
    hS d hd0 (Submodule.mem_top)
  have E1 : chiIdeal K (⊤ : Ideal (𝓞 K)) χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
        * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
      * signAt K S (d : K)
      = signAt K S (n : K)
        * chiIdeal K (⊤ : Ideal (𝓞 K)) χ
            (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) := by
    rw [← hSn, ← hSd]
    exact h1
  -- sign algebra
  have E4 : signAt K S x * signAt K S (d : K) = signAt K S (n : K) := by
    rw [← signAt_mul K S x (d : K), hnd']
  have hSd2 : signAt K S (d : K) * signAt K S (d : K) = 1 := signAt_mul_self K S hdK
  have hSn2 : signAt K S (n : K) * signAt K S (n : K) = 1 := signAt_mul_self K S hnK
  have hSx : signAt K S x = signAt K S (n : K) * signAt K S (d : K) := by
    rw [← E4, mul_assoc, hSd2, mul_one]
  have hSx2 : signAt K S x * signAt K S x = 1 := by
    rw [hSx, mul_mul_mul_comm, hSn2, hSd2, one_mul]
  rw [show uWeight K (⊤ : Ideal (𝓞 K)) χ S 𝔞 x
      = chiIdeal K (⊤ : Ideal (𝓞 K)) χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
        * signAt K S x from rfl]
  have hWs : chiIdeal K (⊤ : Ideal (𝓞 K)) χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
        * signAt K S x
      = (chiIdeal K (⊤ : Ideal (𝓞 K)) χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
          * signAt K S (d : K)) * signAt K S (d : K) * signAt K S x := by
    rw [mul_assoc (chiIdeal K (⊤ : Ideal (𝓞 K)) χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)))
        (signAt K S (d : K)) (signAt K S (d : K)), hSd2, mul_one]
  calc chiIdeal K (⊤ : Ideal (𝓞 K)) χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
          * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
        * signAt K S x
      = (chiIdeal K (⊤ : Ideal (𝓞 K)) χ (FractionalIdeal.spanSingleton (𝓞 K)⁰ x
            * ((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
          * signAt K S (d : K)) * signAt K S (d : K) * signAt K S x := hWs
    _ = (signAt K S (n : K)
          * chiIdeal K (⊤ : Ideal (𝓞 K)) χ
              (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)))
          * signAt K S (d : K) * signAt K S x := by rw [E1]
    _ = chiIdeal K (⊤ : Ideal (𝓞 K)) χ
          (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
          * (signAt K S x * signAt K S x)
          * (signAt K S (d : K) * signAt K S (d : K)) := by
        rw [← E4]; ring
    _ = chiIdeal K (⊤ : Ideal (𝓞 K)) χ
          (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) := by
        rw [hSx2, hSd2, mul_one, mul_one]

end TopWeight

/-! ## §12. The unit modulus with a nonempty parity set

At `𝔣 = ⊤` the coset partition is trivial and `gaussSummand` degenerates (`chiIdeal 0 = 0`), so the
clipped dual `rayDualTheta` is identically zero there. The replacement is the **constant Gauss layer
`1`** dual on the trace dual of `𝔞`: the primal θ is `χ_𝔞(𝔞⁻¹)` times the character-free weighted θ
(`rayTheta_top_eq`), the unshifted Poisson law at shift `0` inverts it (`rayTopPoisson_eq`), and the
`z = 0` term of that dual is killed by `rayPolyWeight S 0 = 0` when `S ≠ ∅`, so the dual kernel
decays like a Gaussian and the pair of kernels is **strong** (`exists_rayPair_top`). -/

section TopRayRow

variable (K : Type) [Field K] [NumberField K]
variable (χ : NarrowRayClassGroup K (⊤ : Ideal (𝓞 K)) →* ℂ)
variable (S : Finset {w : InfinitePlace K // w.IsReal})
variable (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

/-! ### The layer-`1` dual -/

/-- One summand of the layer-`1` dual series: the polynomial weight times the Gaussian of the trace
dual of `𝔞`, with the constant Gauss layer `1`. -/
noncomputable def rayDualSummandUnitModulus (t : ℝ) (u : logSpace K)
    (z : rayLat K (traceDualIdeal K 𝔞)) : ℂ :=
  rayPolyWeight K S (z : K)
    * cexp ((-(π * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹ * ∑ w : InfinitePlace K,
        (mult w : ℝ) ^ 2 * placeParam K (t, u) w * (w (z : K)) ^ 2) : ℝ) : ℂ)

/-- The **layer-`1` dual θ-series** at the unit modulus: summed over the whole trace dual of `𝔞`. The
`z = 0` term is `rayPolyWeight K S 0`, so it vanishes whenever `S ≠ ∅`. -/
noncomputable def rayDualThetaTop (t : ℝ) (u : logSpace K) : ℂ :=
  ∑' z : rayLat K (traceDualIdeal K 𝔞), rayDualSummandUnitModulus K S 𝔞 t u z

/-- The Mellin kernel of the layer-`1` dual. -/
noncomputable def rayDualKernelTop (t : ℝ) : ℂ :=
  ∫ u in unitBox K, rayParityWeight K S (t, u) * rayDualThetaTop K S 𝔞 t u

/-- **`rayModIdeal` at the unit modulus is `𝔞`.** That is what makes the tree's `rayPoissonConst`
the Poisson constant of the layer-`1` law with `I = 𝔞`. -/
private theorem rayModIdeal_top_eq :
    rayModIdeal K (⊤ : Ideal (𝓞 K)) 𝔞 (by simp) = 𝔞 := by
  refine Units.ext ?_
  rw [rayModIdeal, Units.val_mul, Units.val_mk0, FractionalIdeal.coeIdeal_top, one_mul]

/-! ### The reindexing in lattice coordinates -/

/-- The layer-`1` dual series is `rayDualFamily` with the constant weight `1` (clipped at the origin so
that the lattice-sum bound applies). -/
private theorem rayDualThetaTop_eq_tsum (hS : S.Nonempty) (t : ℝ) (u : logSpace K) :
    rayDualThetaTop K S 𝔞 t u
      = ∑' v : Fin (nK K) → ℤ,
          rayDualFamily K S (traceDualIdeal K 𝔞) (fun x : K => if x = 0 then (0:ℂ) else 1)
            ((rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹) t u v := by
  have hpoint : ∀ z : rayLat K (traceDualIdeal K 𝔞),
      rayDualSummandUnitModulus K S 𝔞 t u z
        = rayDualFamily K S (traceDualIdeal K 𝔞) (fun x : K => if x = 0 then (0:ℂ) else 1)
            ((rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹) t u (latEquiv K (traceDualIdeal K 𝔞) z) := by
    intro z
    rw [rayDualFamily, Equiv.symm_apply_apply, rayDualSummandUnitModulus]
    by_cases hz : (z : K) = 0
    · rw [ite_eq_left hz, show (z : K) = 0 from hz, rayPolyWeight_zero_of_nonempty hS]
      ring
    · rw [ite_eq_right hz, one_mul]
  have h := ((latEquiv K (traceDualIdeal K 𝔞)).symm).tsum_eq
    (fun z : rayLat K (traceDualIdeal K 𝔞) =>
      rayDualFamily K S (traceDualIdeal K 𝔞) (fun x : K => if x = 0 then (0:ℂ) else 1)
        ((rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹) t u (latEquiv K (traceDualIdeal K 𝔞) z))
  simp only [Equiv.apply_symm_apply] at h
  rw [rayDualThetaTop, h]
  exact tsum_congr (fun z => hpoint z)

/-! ### The primal θ at the unit modulus -/

/-- **The primal θ is the constant `χ_𝔞(𝔞⁻¹)` times the character-free weighted θ.** Both sides
vanish at `x = 0` (the left because `uWeight 0 = 0`, the right because `rayPolyWeight S 0 = 0`). -/
theorem rayTheta_top_eq (hpar : IsParity K (⊤ : Ideal (𝓞 K)) χ S) (hS : S.Nonempty)
    (t : ℝ) (u : logSpace K) :
    rayTheta K (⊤ : Ideal (𝓞 K)) χ S 𝔞 t u
      = chiIdeal K (⊤ : Ideal (𝓞 K)) χ
          (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
        * ∑' x : rayLat K 𝔞, rayPolyWeight K S (x : K)
            * cexp ((-(π * rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 * ∑ w : InfinitePlace K,
                placeParam K (t, u) w * (w (x : K)) ^ 2) : ℝ) : ℂ) := by
  rw [rayTheta, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases hx : (x : K) = 0
  · rw [show (x : K) = 0 from hx, rayPolyWeight_zero_of_nonempty hS]
    ring
  · rw [uWeight_top_eq (S := S) (𝔞 := 𝔞) χ hpar hx]
    ring

/-! ### The Poisson law at shift `0`, layer `1` -/

/-- **The unshifted Poisson law at the unit modulus.** `multiIdealTheta_translate_poly` at shift `0`,
`T = S` and `I = 𝔞`: no cosets, no `addChar`, and the constant Gauss layer. The tree's
`rayPoissonConst`/`rayPoissonPhase` are exactly the law's constant here (`rayModIdeal_top_eq`). -/
private theorem rayTopPoisson_eq {t : ℝ} (ht : 0 < t) (u : logSpace K) :
    (∑' x : rayLat K 𝔞, rayPolyWeight K S (x : K)
        * cexp ((-(π * rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 * ∑ w : InfinitePlace K,
            placeParam K (1 / t, -u) w * (w (x : K)) ^ 2) : ℝ) : ℂ))
      = rayPoissonConst K (⊤ : Ideal (𝓞 K)) 𝔞 (by simp) t u
        * rayPoissonPhase K (⊤ : Ideal (𝓞 K)) S 𝔞 t u
        * rayDualThetaTop K S 𝔞 t u := by
  have ht' : (0:ℝ) < 1 / t := by positivity
  have hc : (0:ℝ) < rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 := rayScale_pos K ⊤ 𝔞 (by simp)
  have hy : ∀ w : InfinitePlace K, 0 < rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 * placeParam K (1 / t, -u) w :=
    fun w => mul_pos hc (placeParam_pos K (p := (1 / t, -u)) ht' w)
  have hmain := multiIdealTheta_translate_poly K (I := 𝔞)
    (y := fun w => rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 * placeParam K (1 / t, -u) w) hy (0 : K) S
  -- the primal sides agree
  have hL : (∑' x : rayLat K 𝔞, rayPolyWeight K S (x : K)
        * cexp ((-(π * rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 * ∑ w : InfinitePlace K,
            placeParam K (1 / t, -u) w * (w (x : K)) ^ 2) : ℝ) : ℂ))
      = ∑' x : rayLat K 𝔞,
          (∏ v ∈ S, ((embedding_of_isReal v.2 ((x : K) + 0) : ℝ) : ℂ))
            * cexp ((-(π * ∑ w : InfinitePlace K, (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞
                * placeParam K (1 / t, -u) w)
                * normAtPlace w (mixedEmbedding K ((x : K) + 0)) ^ 2) : ℝ) : ℂ) := by
    refine tsum_congr fun x => ?_
    rw [add_zero]
    have hexp : π * (∑ w : InfinitePlace K, (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞
          * placeParam K (1 / t, -u) w) * normAtPlace w (mixedEmbedding K (x : K)) ^ 2)
        = π * rayScale K (⊤ : Ideal (𝓞 K)) 𝔞
          * ∑ w : InfinitePlace K, placeParam K (1 / t, -u) w * (w (x : K)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [normAtPlace_apply]; ring
    rw [hexp]
    rfl
  -- the dual sides agree
  have hR : (∑' z : rayLat K (traceDualIdeal K 𝔞),
        (∏ v ∈ S, ((embedding_of_isReal v.2 (z : K) : ℝ) : ℂ))
          * cexp ((-(π * ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
              * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 * placeParam K (1 / t, -u) w)⁻¹
              * normAtPlace w (mixedEmbedding K (z : K)) ^ 2) : ℝ) : ℂ)
          * Complex.exp (2 * π * Complex.I * (Algebra.trace ℚ K ((0 : K) * (z : K)) : ℂ)))
      = rayDualThetaTop K S 𝔞 t u := by
    rw [rayDualThetaTop]
    refine tsum_congr fun z => ?_
    have hzero : ((Algebra.trace ℚ K ((0 : K) * (z : K)) : ℚ) : ℂ) = 0 := by simp
    rw [hzero, mul_zero, Complex.exp_zero, mul_one]
    have hsum : (∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
          * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 * placeParam K (1 / t, -u) w)⁻¹
          * normAtPlace w (mixedEmbedding K (z : K)) ^ 2)
        = ∑ w : InfinitePlace K, (mult w : ℝ) ^ 2
            * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 * placeParam K (1 / t, -u) w)⁻¹
            * (w (z : K)) ^ 2 :=
      Finset.sum_congr rfl fun w _ => by rw [normAtPlace_apply]
    rw [hsum, rayDualExponent_eq K (⊤ : Ideal (𝓞 K)) 𝔞 (by simp) ht u (z : K)]
    rfl
  -- the constant
  have hK : ((((∏ w : InfinitePlace K, (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞
          * placeParam K (1 / t, -u) w) ^ mult w)
        * (ZLattice.covolume (mixedEmbedding.idealLattice K 𝔞)) ^ 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
      * (∏ v ∈ S, (-(Complex.I) / (((rayScale K (⊤ : Ideal (𝓞 K)) 𝔞
          * placeParam K (1 / t, -u) v.1 : ℝ)) : ℂ)))
      = rayPoissonConst K (⊤ : Ideal (𝓞 K)) 𝔞 (by simp) t u
        * rayPoissonPhase K (⊤ : Ideal (𝓞 K)) S 𝔞 t u := by
    rw [rayPoissonConst, rayPoissonScale, rayPoissonPhase, rayModIdeal_top_eq (K := K) (𝔞 := 𝔞)]
  calc (∑' x : rayLat K 𝔞, rayPolyWeight K S (x : K)
        * cexp ((-(π * rayScale K (⊤ : Ideal (𝓞 K)) 𝔞 * ∑ w : InfinitePlace K,
            placeParam K (1 / t, -u) w * (w (x : K)) ^ 2) : ℝ) : ℂ))
      = _ := hL
    _ = _ := hmain
    _ = rayPoissonConst K (⊤ : Ideal (𝓞 K)) 𝔞 (by simp) t u
          * rayPoissonPhase K (⊤ : Ideal (𝓞 K)) S 𝔞 t u
          * rayDualThetaTop K S 𝔞 t u := by
        rw [← hK, hR]

/-! ### The pointwise inversion at the unit modulus -/

/-- **The pointwise inversion at `𝔣 = ⊤`** (math/031 Lemma A, second step): no cosets, no `addChar`,
the constant Gauss layer; the root number is `rayInversionConstant x₀` for any `x₀ ≠ 0`, and
`rayParityWeight (1/t,-u) · ∏_{v∈S} placeParam (t,u)_v = rayParityWeight (t,u)` closes the constants. -/
theorem rayTopPointwise {x₀ : K} (hx₀ : x₀ ≠ 0)
    (hpar : IsParity K (⊤ : Ideal (𝓞 K)) χ S) (hS : S.Nonempty) :
    ∀ t ∈ Set.Ioi (0:ℝ), ∀ u : logSpace K,
      rayParityWeight K S (1 / t, -u) * rayTheta K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (1 / t) (-u)
        = rayInversionConstant K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) x₀
            * ((t : ℂ) ^ ((nK K : ℂ) / 2))
            * (rayParityWeight K S (t, u) * rayDualThetaTop K S 𝔞 t u) := by
  intro t ht u
  have ht0 : (0:ℝ) < t := ht
  have ht' : (0:ℝ) < 1 / t := by positivity
  have hU : uWeight K (⊤ : Ideal (𝓞 K)) χ S 𝔞 x₀
      = chiIdeal K (⊤ : Ideal (𝓞 K)) χ
          (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) :=
    uWeight_top_eq (S := S) (𝔞 := 𝔞) χ hpar hx₀
  have hmul : chiIdeal K (⊤ : Ideal (𝓞 K)) χ
        (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
      * (rayPoissonConst K (⊤ : Ideal (𝓞 K)) 𝔞 (by simp) t u
          * rayPoissonPhase K (⊤ : Ideal (𝓞 K)) S 𝔞 t u)
      = rayInversionConstant K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) x₀
        * ((t : ℂ) ^ ((nK K : ℂ) / 2))
        * ∏ v ∈ S, ((placeParam K (t, u) v.1 : ℝ) : ℂ) := by
    have h := rayInvConst_mul_eq (K := K) (𝔣 := (⊤ : Ideal (𝓞 K))) (χ := χ) (S := S) (𝔞 := 𝔞)
      (by simp) (x₀ := x₀) ht u
    rw [hU] at h
    simpa only [mul_assoc] using h
  have hparw := rayParityWeight_one_div_neg_mul (K := K) (S := S) ht u
  rw [rayTheta_top_eq (K := K) (S := S) (𝔞 := 𝔞) (χ := χ) hpar hS (1 / t) (-u),
    rayTopPoisson_eq (K := K) (S := S) (𝔞 := 𝔞) ht u]
  calc rayParityWeight K S (1 / t, -u)
        * (chiIdeal K (⊤ : Ideal (𝓞 K)) χ
            (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
          * ((rayPoissonConst K (⊤ : Ideal (𝓞 K)) 𝔞 (by simp) t u
              * rayPoissonPhase K (⊤ : Ideal (𝓞 K)) S 𝔞 t u)
            * rayDualThetaTop K S 𝔞 t u))
      = (chiIdeal K (⊤ : Ideal (𝓞 K)) χ
            (((𝔞⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
          * (rayPoissonConst K (⊤ : Ideal (𝓞 K)) 𝔞 (by simp) t u
            * rayPoissonPhase K (⊤ : Ideal (𝓞 K)) S 𝔞 t u))
        * (rayParityWeight K S (1 / t, -u) * rayDualThetaTop K S 𝔞 t u) := by ring
    _ = (rayInversionConstant K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) x₀
          * ((t : ℂ) ^ ((nK K : ℂ) / 2))
          * ∏ v ∈ S, ((placeParam K (t, u) v.1 : ℝ) : ℂ))
        * (rayParityWeight K S (1 / t, -u) * rayDualThetaTop K S 𝔞 t u) := by rw [hmul]
    _ = rayInversionConstant K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) x₀
          * ((t : ℂ) ^ ((nK K : ℂ) / 2))
          * (rayParityWeight K S (t, u) * rayDualThetaTop K S 𝔞 t u) := by
        rw [← hparw]; ring

/-! ### The kernel inversion at the unit modulus -/

/-- **The kernel inversion at `𝔣 = ⊤`, `S ≠ ∅`**, with no `hpol`: the constant is
`rayInversionConstant x₀ = χ_𝔞(𝔞⁻¹)·(-i)^{|S|}·c^{-(nK/2+|S|)}·covol(𝔞)^{-1}`. -/
theorem rayKernel_functionalEquation_top
    (hpar : IsParity K (⊤ : Ideal (𝓞 K)) χ S) (hS : S.Nonempty) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ t ∈ Set.Ioi (0:ℝ),
      rayKernel K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (1 / t)
        = ε * ((t : ℂ) ^ ((nK K : ℂ) / 2)) * rayDualKernelTop K S 𝔞 t := by
  obtain ⟨x₀, hx₀gen⟩ := exists_isCoprimeGenerator K (⊤ : Ideal (𝓞 K)) χ 𝔞 (by simp)
  have hx0 : x₀ ≠ 0 := by
    rintro rfl
    exact hx₀gen.2 (by rw [FractionalIdeal.spanSingleton_zero, zero_mul, chiIdeal_zero])
  refine ⟨rayInversionConstant K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) x₀,
    rayInvConst_ne_zero K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) hx₀gen, fun t ht => ?_⟩
  have ht0 : (0:ℝ) < t := ht
  have h1t : (0:ℝ) < 1 / t := by positivity
  calc rayKernel K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (1 / t)
      = ∫ u in unitBox K, rayFoldIntegrand K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (1 / t) u := rfl
    _ = ∫ u in unitBox K, rayFoldIntegrand K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (1 / t) (-u) :=
        (setIntegral_rayFoldIntegrand_neg K (⊤ : Ideal (𝓞 K)) χ S 𝔞 h1t).symm
    _ = ∫ u in unitBox K,
          rayParityWeight K S (1 / t, -u) * rayTheta K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (1 / t) (-u) := rfl
    _ = ∫ u in unitBox K, rayInversionConstant K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) x₀
          * ((t : ℂ) ^ ((nK K : ℂ) / 2))
          * (rayParityWeight K S (t, u) * rayDualThetaTop K S 𝔞 t u) := by
        refine setIntegral_congr_fun
          (MeasurableSet.univ_pi fun _ : {w : InfinitePlace K // w ≠ w₀} => measurableSet_Ico)
          fun u _ => ?_
        exact rayTopPointwise (K := K) (S := S) (𝔞 := 𝔞) (χ := χ) hx0 hpar hS t ht u
    _ = rayInversionConstant K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) x₀
          * ((t : ℂ) ^ ((nK K : ℂ) / 2)) * rayDualKernelTop K S 𝔞 t := by
        rw [show (∫ u in unitBox K, rayInversionConstant K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) x₀
              * ((t : ℂ) ^ ((nK K : ℂ) / 2))
              * (rayParityWeight K S (t, u) * rayDualThetaTop K S 𝔞 t u))
            = rayInversionConstant K (⊤ : Ideal (𝓞 K)) χ S 𝔞 (by simp) x₀
              * ((t : ℂ) ^ ((nK K : ℂ) / 2))
              * ∫ u in unitBox K,
                  (rayParityWeight K S (t, u) * rayDualThetaTop K S 𝔞 t u)
            from integral_const_mul _ _]
        rfl

/-! ### Rapid decay at `+∞` -/

/-- The layer-`1` dual θ-series decays like a Gaussian: the `z = 0` term is `rayPolyWeight S 0 = 0`. -/
private theorem exists_rayDualThetaTop_bound (hS : S.Nonempty) {a : ℝ} (ha : 0 < a) :
    ∃ C p : ℝ, 0 < p ∧ ∀ t : ℝ, a ≤ t → ∀ u ∈ unitBox K,
      ‖rayDualThetaTop K S 𝔞 t u‖ ≤ C * Real.exp (-p * t) := by
  obtain ⟨cK, hcK, hLB⟩ := unitPart_lower_bound K
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower (K := K) (traceDualIdeal K 𝔞)
  have hs : (0:ℝ) < (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹ :=
    inv_pos.mpr (rayScale_pos K ⊤ 𝔞 (by simp))
  refine ⟨1 * (1 + 1 / (π * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹ * cK * a / 2)) ^ S.card
      * Real.exp (π * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹ * cK * lam / 2 * a)
      * (∑' v : Fin (nK K) → ℤ,
          Real.exp (-(π * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹ * cK * lam / 2 * a
            * ∑ i, ((v i : ℝ)) ^ 2))),
    π * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹ * cK * lam / 2, by positivity, ?_⟩
  intro t ht u hu
  have hu' : ∀ w, cK ≤ unitPart K u w :=
    fun w => hLB u (fun i hi => Ico_subset_Icc_self (hu i hi)) w
  rw [rayDualThetaTop_eq_tsum (K := K) (S := S) (𝔞 := 𝔞) hS t u]
  exact rayDualFamily_tsum_bound (S := S) (I := traceDualIdeal K 𝔞)
    (wt := fun x : K => if x = 0 then (0:ℂ) else 1) (b := 1)
    (fun x => by split_ifs <;> simp) (by simp) zero_le_one hs hcK hlam hQ ha ht hu'

/-- The layer-`1` dual **kernel** decays faster than every power of `t` at `+∞`. -/
private theorem exists_rayDualKernelTop_bound (hS : S.Nonempty) :
    ∃ C p : ℝ, 0 < p ∧ ∀ t : ℝ, 1 ≤ t →
      ‖rayDualKernelTop K S 𝔞 t‖ ≤ C * (t ^ S.card * Real.exp (-p * t)) := by
  obtain ⟨C, p, hp, hθ⟩ := exists_rayDualThetaTop_bound (K := K) (S := S) (𝔞 := 𝔞) hS one_pos
  obtain ⟨U, hU0, hU⟩ := exists_unitPart_upper (K := K)
  refine ⟨C * (max U 1) ^ S.card, p, hp, fun t ht => ?_⟩
  have hU1 : (1:ℝ) ≤ max U 1 := le_max_right _ _
  have hbdd : ∀ u ∈ unitBox K,
      ‖rayParityWeight K S (t, u) * rayDualThetaTop K S 𝔞 t u‖
        ≤ (max U 1) ^ S.card * (t ^ S.card * (C * Real.exp (-p * t))) := by
    intro u hu
    rw [norm_mul]
    have hpar := norm_rayParityWeight_le (S := S) U hU ht hu
    have hth := hθ t ht u hu
    have hb : (0:ℝ) ≤ (max U 1) ^ S.card * t ^ S.card := by positivity
    refine le_trans (mul_le_mul hpar hth (norm_nonneg _) hb) (le_of_eq ?_)
    ring
  calc ‖rayDualKernelTop K S 𝔞 t‖
      ≤ ((max U 1) ^ S.card * (t ^ S.card * (C * Real.exp (-p * t))))
          * volume.real (unitBox K) :=
        norm_setIntegral_le_of_norm_le_const (volume_unitBox_lt_top K) hbdd
    _ = C * (max U 1) ^ S.card * (t ^ S.card * Real.exp (-p * t)) := by
        rw [MeasureTheory.measureReal_def, volume_unitBox_eq_one, ENNReal.toReal_one, mul_one]
        ring

/-! ### Continuity -/

/-- The layer-`1` dual θ-series is jointly continuous on a compact interval of norms. -/
private theorem continuousOn_rayDualThetaTop_integrand (hS : S.Nonempty) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun q : ℝ × logSpace K =>
      rayParityWeight K S q * rayDualThetaTop K S 𝔞 q.1 q.2) (Set.Icc a b ×ˢ unitBox K) := by
  set wt : K → ℂ := fun x => if x = 0 then (0:ℂ) else 1
  obtain ⟨cK, hcK, hLB⟩ := unitPart_lower_bound K
  obtain ⟨lam, hlam, hQ⟩ := exists_latQ_lower (K := K) (traceDualIdeal K 𝔞)
  have hs : (0:ℝ) < (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹ :=
    inv_pos.mpr (rayScale_pos K ⊤ 𝔞 (by simp))
  have hmaj : Summable fun v : Fin (nK K) → ℤ =>
      1 * (1 + 1 / (π * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹ * cK * a / 2)) ^ S.card
        * Real.exp (-(π * (rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹ * cK * a / 2
            * latQ K (traceDualIdeal K 𝔞) v)) :=
    (summable_exp_latQ (I := traceDualIdeal K 𝔞) (by positivity) hlam hQ).mul_left _
  refine ContinuousOn.mul continuous_rayParityWeight.continuousOn ?_
  have hfun : (fun q : ℝ × logSpace K => rayDualThetaTop K S 𝔞 q.1 q.2)
      = fun q : ℝ × logSpace K => ∑' v : Fin (nK K) → ℤ,
          rayDualFamily K S (traceDualIdeal K 𝔞) wt
            ((rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹) q.1 q.2 v := by
    funext q
    exact rayDualThetaTop_eq_tsum (K := K) (S := S) (𝔞 := 𝔞) hS q.1 q.2
  rw [hfun]
  refine continuousOn_tsum
    (fun v => (continuous_rayDualFamily (S := S) (traceDualIdeal K 𝔞) wt
      ((rayScale K (⊤ : Ideal (𝓞 K)) 𝔞)⁻¹) v).continuousOn) hmaj (fun v q hq => ?_)
  have hu : ∀ w, cK ≤ unitPart K q.2 w :=
    fun w => hLB q.2 (fun i hi => Ico_subset_Icc_self (hq.2 i hi)) w
  exact norm_rayDualFamily_le_base (S := S) (I := traceDualIdeal K 𝔞) (wt := wt) (b := 1)
    (fun x => by
      rw [show wt x = (if x = 0 then (0:ℂ) else 1) from rfl]
      split_ifs <;> simp) zero_le_one hs hcK ha hq.1.1 hu v

/-- The primal kernel is continuous on `t > 0` at the unit modulus. -/
private theorem rayKernel_continuousOn_top :
    ContinuousOn (rayKernel K (⊤ : Ideal (𝓞 K)) χ S 𝔞) (Set.Ioi 0) :=
  continuousOn_kernel (S := S) (Θ := fun t u => rayTheta K (⊤ : Ideal (𝓞 K)) χ S 𝔞 t u)
    (fun a _ ha => continuousOn_rayTheta_integrand (S := S) (𝔞 := 𝔞) (by simp) ha)
    (fun a ha => exists_rayTheta_bound (S := S) (𝔞 := 𝔞) (by simp) ha)

/-! ### The strong pair at the unit modulus -/

/-- **The strong pair at `𝔣 = ⊤`, `S ≠ ∅`**: both constant terms vanish (`uWeight 0 = 0` on the
primal side, `rayPolyWeight S 0 = 0` on the dual side because `S ≠ ∅`), so the Mellin transform of
the kernel is entire. -/
theorem exists_rayPair_top
    (hpar : IsParity K (⊤ : Ideal (𝓞 K)) χ S) (hS : S.Nonempty) :
    ∃ P : WeakFEPair ℂ, IsStrongFEPair P ∧ P.k = (nK K : ℝ) / 2
      ∧ P.f = rayKernel K (⊤ : Ideal (𝓞 K)) χ S 𝔞 ∧ P.g = rayDualKernelTop K S 𝔞 := by
  obtain ⟨ε, hε, hεeq⟩ := rayKernel_functionalEquation_top (K := K) (S := S) (𝔞 := 𝔞) (χ := χ) hpar hS
  have hfC := rayKernel_continuousOn_top (K := K) (S := S) (𝔞 := 𝔞) (χ := χ)
  have hgC : ContinuousOn (rayDualKernelTop K S 𝔞) (Set.Ioi 0) :=
    continuousOn_kernel (S := S) (Θ := fun t u => rayDualThetaTop K S 𝔞 t u)
      (fun a _ ha => continuousOn_rayDualThetaTop_integrand (K := K) (S := S) (𝔞 := 𝔞) hS ha)
      (fun a ha => exists_rayDualThetaTop_bound (K := K) (S := S) (𝔞 := 𝔞) hS ha)
  refine ⟨{ f := rayKernel K (⊤ : Ideal (𝓞 K)) χ S 𝔞
            g := rayDualKernelTop K S 𝔞
            k := (nK K : ℝ) / 2
            ε := ε
            f₀ := 0
            g₀ := 0
            hf_int := hfC.locallyIntegrableOn measurableSet_Ioi
            hg_int := hgC.locallyIntegrableOn measurableSet_Ioi
            hk := div_pos (by exact_mod_cast Module.finrank_pos) two_pos
            hε := hε
            h_feq := ?_
            hf_top := ?_
            hg_top := ?_ }, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · intro t ht
    rw [smul_eq_mul, Complex.ofReal_cpow (le_of_lt ht)]
    have hcast : ((↑((nK K : ℝ) / 2) : ℂ)) = (nK K : ℂ) / 2 := by push_cast; ring
    rw [hcast]
    exact hεeq t ht
  · intro r
    obtain ⟨C, p, hp, h⟩ := exists_rayKernel_bound (K := K) (𝔣 := (⊤ : Ideal (𝓞 K)))
      (χ := χ) (S := S) (𝔞 := 𝔞) (by simp)
    simpa using isBigO_of_bound_pow hp S.card h r
  · intro r
    obtain ⟨C, p, hp, h⟩ := exists_rayDualKernelTop_bound (K := K) (S := S) (𝔞 := 𝔞) hS
    simpa using isBigO_of_bound_pow hp S.card h r

end TopRayRow

end NumberField.RayClassLSeries
