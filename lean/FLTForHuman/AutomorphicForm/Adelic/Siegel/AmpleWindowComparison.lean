/-
The ample-window comparison: the torus peel, the absorption, and the window slab.

For a `K`-finite smooth family of cusp forms at level that agrees away from a finite set
with a genuine cusp realization, and an ample centre-cut Siegel window, the window's
`setLIntegral` of the squared unipotent-translate difference is strictly bounded by the
window's own mass — the comparison that lets the pretrace formula be evaluated by moving the
sum inside the integral.

## The row

* `AutomorphicForm.exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample` — 110 pin `S_` lines, the row's public surface.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean>

spec-pin: Theorems/Thm_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.GenuineRealization
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPinsTail
public import FLTForHuman.AutomorphicForm.Adelic.RankinSelbergShellIndicator
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.AmpleWindowData
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.ArchInsertion
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.CompactSlabComparison
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.UnipotentAveragePairing
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerSum
public import FLTForHuman.NumberTheory.AdelicHaar.MulRightInvariant
public import FLTForHuman.RepTheory.LocalLanglands.WhittakerRecursion
public import FLTForHuman.AutomorphicForm.Adelic.DetNormSlabFundamentalDomain
public import FLTForHuman.AutomorphicForm.Adelic.RationalCentreHaar
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.NormExponent

@[expose] public section

set_option autoImplicit false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Filter Topology
open NumberField.AdelicHaar
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors

namespace AutomorphicForm

section
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar
open scoped Pointwise ENNReal

section GroupGlue

private noncomputable def rationalIdele (α : K) (hα : α ≠ 0) : (AdeleRing (𝓞 K) K)ˣ :=
  Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom (Units.mk0 α hα)

private theorem coe_rationalIdele (α : K) (hα : α ≠ 0) :
    ((rationalIdele α hα : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K) =
      algebraMap K (AdeleRing (𝓞 K) K) α :=
  rfl

private theorem globalPoints_diagOne (α : K) (hα : α ≠ 0) :
    globalPoints (𝓞 K) K (diagOne (Units.mk0 α hα)) = diagOne (rationalIdele α hα) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [globalPoints, Matrix.GeneralLinearGroup.map, diagOne_coe_apply, rationalIdele]

private theorem unipotentGL2_mul_centralScalar (x : AdeleRing (𝓞 K) K) (z : (AdeleRing (𝓞 K) K)ˣ) :
    unipotentGL2 x * centralScalar (𝓞 K) K z = centralScalar (𝓞 K) K z * unipotentGL2 x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centralScalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem diagOne_mul_centralScalar (u z : (AdeleRing (𝓞 K) K)ˣ) :
    diagOne u * centralScalar (𝓞 K) K z = centralScalar (𝓞 K) K z * diagOne u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centralScalar, diagOne_coe_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem whittakerCoefficient_centralScalar_mul (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : ∀ (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      φ (centralScalar (𝓞 K) K x * g) = ω x * φ g)
    (α : K) (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ φ α (centralScalar (𝓞 K) K z * g)
      = ω z * whittakerCoefficient K (pinsOf K D) ψ φ α g := by
  have h : ∀ x : AdeleRing (𝓞 K) K,
      φ (unipotentGL2 x * (centralScalar (𝓞 K) K z * g)) = ω z * φ (unipotentGL2 x * g) := fun x => by
    rw [← mul_assoc, unipotentGL2_mul_centralScalar, mul_assoc, hφ]
  unfold whittakerCoefficient
  simp only [h, mul_assoc, integral_const_mul]

private theorem whittakerCoefficient_mul_centralScalar (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : ∀ (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      φ (centralScalar (𝓞 K) K x * g) = ω x * φ g)
    (α : K) (u z : (AdeleRing (𝓞 K) K)ˣ) :
    whittakerCoefficient K (pinsOf K D) ψ φ α (diagOne u * centralScalar (𝓞 K) K z)
      = ω z * whittakerCoefficient K (pinsOf K D) ψ φ α (diagOne u) := by
  rw [diagOne_mul_centralScalar, whittakerCoefficient_centralScalar_mul D ψ hφ]

end GroupGlue

section TorusAnchor

private theorem unipotent_periodic {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hleft : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g)
    (g : AdelicGL2 (𝓞 K) K) (β : K) (u : AdeleRing (𝓞 K) K) :
    φ (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β + u) * g) = φ (unipotentGL2 u * g) := by
  rw [unipotentGL2_add, mul_assoc, ← globalPoints_unipotentGL2 K β, hleft]

private theorem unipotent_left_invariant {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hleft : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g)
    (β : K) (g : AdelicGL2 (𝓞 K) K) :
    φ (unipotentGL2 (algebraMap K (AdeleRing (𝓞 K) K) β) * g) = φ g := by
  rw [← globalPoints_unipotentGL2 K β, hleft]

private theorem eq_zero_of_forall_whittakerCoefficient_one_diagOne_eq_zero (D : Set (AdelicGL2 (𝓞 K) K))
    {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ} (hψ : IsGlobalAddChar K ψ) {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))} {a b : HeightOneSpectrum (𝓞 K) → ℂ}
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsMatchVector K D ψ ω N exc a b φ)
    (hall : ∀ t : (AdeleRing (𝓞 K) K)ˣ, whittakerCoefficient K (pinsOf K D) ψ φ 1 (diagOne t) = 0) : φ = 0 := by
  have hu : Continuous (fun x : AdeleRing (𝓞 K) K => unipotentGL2 x) := continuous_unipotentGL2
  have hcoef : ∀ (x : AdeleRing (𝓞 K) K) (t z : (AdeleRing (𝓞 K) K)ˣ) (α : K),
      whittakerCoefficient K (pinsOf K D) ψ φ α (unipotentGL2 x * diagOne t * centralScalar (𝓞 K) K z) = 0 := by
    intro x t z α
    by_cases hα : α = 0
    · subst hα
      rw [whittakerCoefficient_zero_eq_constantTerm]
      exact hφ.cusp _
    rw [whittakerCoefficient_eq_whittakerCoefficient_one_globalPoints_diagOne_mul K D
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) ψ hψ φ
      hφ.left_invariant α hα]
    have hb : globalPoints (𝓞 K) K (diagOne (Units.mk0 α hα)) *
          (unipotentGL2 x * diagOne t * centralScalar (𝓞 K) K z) =
        unipotentGL2 (((rationalIdele α hα : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K) * x) *
          (diagOne (rationalIdele α hα * t) * centralScalar (𝓞 K) K z) := by
      rw [globalPoints_diagOne, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc, RankinSelberg.ShellSurgery.diagOne_mul_unipotentGL2, mul_assoc]
    rw [hb, whittakerCoefficient_unipotentGL2_mul K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
      (fun v => heckeGen (𝓞 K) K v) ψ hψ.principalInvariant φ _ (unipotent_periodic hφ.left_invariant _),
      whittakerCoefficient_mul_centralScalar D ψ hφ.central, hall, mul_zero, mul_zero]
  refine eq_of_forall_unipotentGL2_mul_diagOne_mul_centralScalar hφ.continuous continuous_const
    hφ.left_invariant (fun _ _ => rfl) fun x t z => ?_
  have hzero : (fun α : K => whittakerCoefficient K (pinsOf K D) ψ φ α
      (unipotentGL2 x * diagOne t * centralScalar (𝓞 K) K z)) = fun _ => 0 := funext fun α => hcoef x t z α
  have hS := hasSum_whittakerCoefficient K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
    (fun v => heckeGen (𝓞 K) K v) ψ hψ φ (unipotentGL2 x * diagOne t * centralScalar (𝓞 K) K z)
    (hφ.continuous.comp (hu.mul continuous_const)) (by rw [hzero]; exact summable_zero)
  rw [hzero] at hS
  exact hS.unique hasSum_zero

private theorem exists_diagOne_whittakerCoefficient_ne_zero (D : Set (AdelicGL2 (𝓞 K) K))
    {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ} (hψ : IsGlobalAddChar K ψ) {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))} {a b : HeightOneSpectrum (𝓞 K) → ℂ}
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsMatchVector K D ψ ω N exc a b φ) (hne : φ ≠ 0) :
    ∃ t : (AdeleRing (𝓞 K) K)ˣ, whittakerCoefficient K (pinsOf K D) ψ φ 1 (diagOne t) ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hne (eq_zero_of_forall_whittakerCoefficient_one_diagOne_eq_zero D hψ hφ hall)

end TorusAnchor

section IdeleSplit

open NumberField.AdelicLevel AdelicDock UnramifiedWhittaker

variable (v : HeightOneSpectrum (𝓞 K))

private theorem adele_mul_fst (x y : AdeleRing (𝓞 K) K) : (x * y).1 = x.1 * y.1 :=
  rfl

private theorem adele_mul_snd_apply (x y : AdeleRing (𝓞 K) K) (w : HeightOneSpectrum (𝓞 K)) :
    ((x * y).2 : FiniteAdeleRing (𝓞 K) K) w = (x.2 : FiniteAdeleRing (𝓞 K) K) w * (y.2 : FiniteAdeleRing (𝓞 K) K) w :=
  rfl

private theorem adele_one_fst : ((1 : AdeleRing (𝓞 K) K)).1 = 1 :=
  rfl

private theorem adele_zero_fst : ((0 : AdeleRing (𝓞 K) K)).1 = 0 :=
  rfl

private theorem adele_one_snd_apply (w : HeightOneSpectrum (𝓞 K)) :
    (((1 : AdeleRing (𝓞 K) K)).2 : FiniteAdeleRing (𝓞 K) K) w = 1 :=
  rfl

private theorem adele_zero_snd_apply (w : HeightOneSpectrum (𝓞 K)) :
    (((0 : AdeleRing (𝓞 K) K)).2 : FiniteAdeleRing (𝓞 K) K) w = 0 :=
  rfl

private theorem finAdeleRing_one_apply (w : HeightOneSpectrum (𝓞 K)) : (1 : FiniteAdeleRing (𝓞 K) K) w = 1 :=
  rfl

private theorem finAdeleRing_zero_apply (w : HeightOneSpectrum (𝓞 K)) : (0 : FiniteAdeleRing (𝓞 K) K) w = 0 :=
  rfl

private noncomputable def componentUnit : (AdeleRing (𝓞 K) K)ˣ →* (v.adicCompletion K)ˣ :=
  Units.map ((finAdeleEval (𝓞 K) K v).toMonoidHom.comp (adeleFin (𝓞 K) K).toMonoidHom)

private theorem coe_componentUnit (t : (AdeleRing (𝓞 K) K)ˣ) :
    ((componentUnit v t : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      ((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v :=
  rfl

private noncomputable def insertAt : (v.adicCompletion K)ˣ →* (AdeleRing (𝓞 K) K)ˣ :=
  (Units.map (finIncl (𝓞 K) K)).comp (localUnit (𝓞 K) K v)

private theorem heckeGenAt_eq_diagOne_insertAt (u : (v.adicCompletion K)ˣ) :
    heckeGenAt (𝓞 K) K v u = diagOne (insertAt v u) :=
  rfl

private theorem coe_insertAt_fst (u : (v.adicCompletion K)ˣ) :
    ((insertAt v u : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).1 = 1 :=
  rfl

private theorem coe_insertAt_snd_self (u : (v.adicCompletion K)ˣ) :
    (((insertAt v u : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v = u :=
  localUnit_apply_self (𝓞 K) K v u

private theorem coe_insertAt_snd_of_ne (u : (v.adicCompletion K)ˣ) {w : HeightOneSpectrum (𝓞 K)} (hw : w ≠ v) :
    (((insertAt v u : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) w = 1 :=
  localUnit_apply_of_ne (𝓞 K) K v u hw

private noncomputable def eraseAt (t : (AdeleRing (𝓞 K) K)ˣ) : (AdeleRing (𝓞 K) K)ˣ :=
  t * (insertAt v (componentUnit v t))⁻¹

private theorem diagOne_eq_diagOne_eraseAt_mul (t : (AdeleRing (𝓞 K) K)ˣ) :
    diagOne t = diagOne (eraseAt v t) * heckeGenAt (𝓞 K) K v (componentUnit v t) := by
  rw [heckeGenAt_eq_diagOne_insertAt, ← map_mul, eraseAt, inv_mul_cancel_right]

private theorem coe_eraseAt_fst (t : (AdeleRing (𝓞 K) K)ˣ) :
    ((eraseAt v t : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).1 = (t : AdeleRing (𝓞 K) K).1 := by
  rw [eraseAt, Units.val_mul, adele_mul_fst, ← map_inv, coe_insertAt_fst, mul_one]

private theorem coe_eraseAt_snd_self (t : (AdeleRing (𝓞 K) K)ˣ) :
    (((eraseAt v t : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v = 1 := by
  rw [eraseAt, Units.val_mul, adele_mul_snd_apply, ← map_inv, coe_insertAt_snd_self, ← coe_componentUnit,
    Units.mul_inv]

private theorem coe_eraseAt_snd_of_ne (t : (AdeleRing (𝓞 K) K)ˣ) {w : HeightOneSpectrum (𝓞 K)} (hw : w ≠ v) :
    (((eraseAt v t : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) w =
      ((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) w := by
  rw [eraseAt, Units.val_mul, adele_mul_snd_apply, ← map_inv, coe_insertAt_snd_of_ne v _ hw, mul_one]

private theorem finComponent_glFin_diagOne_of_eq_one {t : (AdeleRing (𝓞 K) K)ˣ}
    (ht : ((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v = 1) :
    finComponent (𝓞 K) K v (glFin (𝓞 K) K (diagOne t)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [finComponent_apply, glFin_apply, diagOne_coe_apply, ht, adele_zero_snd_apply, adele_one_snd_apply]

end IdeleSplit

section LocalCharacter

variable (v : HeightOneSpectrum (𝓞 K))

private noncomputable def atPlaceSplice (t : v.adicCompletion K) : FiniteAdeleRing (𝓞 K) K :=
  AdelicDock.splice (𝓞 K) K v 0 t

private theorem finAdeleEval_atPlace_self (t : v.adicCompletion K) :
    AdelicLevel.finAdeleEval (𝓞 K) K v (atPlaceSplice v t) = t := by
  rw [AdelicLevel.finAdeleEval_apply, atPlaceSplice, AdelicDock.splice_apply_self]

private theorem finAdeleEval_atPlace_of_ne (t : v.adicCompletion K) {w : HeightOneSpectrum (𝓞 K)} (hw : w ≠ v) :
    AdelicLevel.finAdeleEval (𝓞 K) K w (atPlaceSplice v t) = 0 := by
  rw [AdelicLevel.finAdeleEval_apply, atPlaceSplice, AdelicDock.splice_apply_of_ne (𝓞 K) K v _ _ hw]
  rfl

private theorem atPlace_zero : atPlaceSplice v 0 = 0 := by
  ext w
  by_cases hw : w = v
  · subst hw
    rw [← AdelicLevel.finAdeleEval_apply, finAdeleEval_atPlace_self, finAdeleRing_zero_apply]
  · rw [← AdelicLevel.finAdeleEval_apply, finAdeleEval_atPlace_of_ne v _ hw, finAdeleRing_zero_apply]

private theorem atPlace_add (s t : v.adicCompletion K) : atPlaceSplice v (s + t) = atPlaceSplice v s + atPlaceSplice v t := by
  ext w
  rw [← AdelicLevel.finAdeleEval_apply, ← AdelicLevel.finAdeleEval_apply, map_add]
  by_cases hw : w = v
  · subst hw
    rw [finAdeleEval_atPlace_self, finAdeleEval_atPlace_self, finAdeleEval_atPlace_self]
  · rw [finAdeleEval_atPlace_of_ne v _ hw, finAdeleEval_atPlace_of_ne v _ hw, finAdeleEval_atPlace_of_ne v _ hw,
      add_zero]

private noncomputable def localAdeleHom : v.adicCompletion K →+ AdeleRing (𝓞 K) K where
  toFun t := (((0 : InfiniteAdeleRing K), atPlaceSplice v t) : AdeleRing (𝓞 K) K)
  map_zero' := by
    show (((0 : InfiniteAdeleRing K), atPlaceSplice v 0) : AdeleRing (𝓞 K) K) = 0
    rw [atPlace_zero]
    rfl
  map_add' s t := by
    show (((0 : InfiniteAdeleRing K), atPlaceSplice v (s + t)) : AdeleRing (𝓞 K) K) =
      (((0 : InfiniteAdeleRing K), atPlaceSplice v s) : AdeleRing (𝓞 K) K) + ((0 : InfiniteAdeleRing K), atPlaceSplice v t)
    rw [atPlace_add]
    exact Prod.ext (zero_add _).symm rfl

private noncomputable def localAddChar (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) : AddChar (v.adicCompletion K) ℂ :=
  ψ.compAddMonoidHom (localAdeleHom v)

private theorem localAddChar_apply (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (t : v.adicCompletion K) :
    localAddChar v ψ t =
      ψ (((0 : InfiniteAdeleRing K), AdelicDock.splice (𝓞 K) K v 0 t) : AdeleRing (𝓞 K) K) :=
  rfl

private theorem localAddChar_integral_eq_one {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ} (h : UnramifiedAt ψ v)
    (r : v.adicCompletionIntegers K) :
    localAddChar v ψ (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) r) = 1 :=
  h.1 r

private theorem exists_localAddChar_div_heckePi_ne_one {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
    (h : UnramifiedAt ψ v) :
    ∃ r : v.adicCompletionIntegers K,
      localAddChar v ψ (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) r /
        algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (heckePi K v)) ≠ 1 :=
  h.2 (heckePi K v) (heckePi_spec K v).1

end LocalCharacter

section LocalPeel

open NumberField.AdelicLevel AdelicDock UnramifiedWhittaker

variable (v : HeightOneSpectrum (𝓞 K))

private noncomputable def piUnit : (v.adicCompletion K)ˣ :=
  Units.mk0 (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (heckePi K v)) (heckePi_ne_zero K v)

private theorem valued_piUnit :
    Valued.v ((piUnit v : (v.adicCompletion K)ˣ) : v.adicCompletion K) = WithZero.exp (-1 : ℤ) :=
  (heckePi_spec K v).1

private noncomputable def exponent (u : (v.adicCompletion K)ˣ) : ℤ :=
  - WithZero.log (Valued.v (u : v.adicCompletion K))

private theorem valued_eq_valued_piUnit_zpow (u : (v.adicCompletion K)ˣ) :
    Valued.v (u : v.adicCompletion K) =
      Valued.v ((piUnit v ^ exponent v u : (v.adicCompletion K)ˣ) : v.adicCompletion K) := by
  have hu : Valued.v (u : v.adicCompletion K) ≠ 0 := (Valuation.ne_zero_iff _).mpr u.ne_zero
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, valued_piUnit, ← WithZero.exp_zsmul]
  simp [exponent, hu]

private theorem coe_diagZ (π : v.adicCompletion K) (hπ : π ≠ 0) (m : ℤ) :
    (diagZ π hπ m : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) = !![π ^ m, 0; 0, 1] :=
  rfl

private theorem diagZ_eq_diagOne_piUnit_zpow (m : ℤ) :
    diagZ (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (heckePi K v)) (heckePi_ne_zero K v) m =
      diagOne (piUnit v ^ m) := by
  ext i j
  rw [coe_diagZ, diagOne_coe_apply, Units.val_zpow_eq_zpow_val]
  fin_cases i <;> fin_cases j <;> rfl

private theorem heckeGenAt_eq_placeEmbed_diagOne (u : (v.adicCompletion K)ˣ) :
    heckeGenAt (𝓞 K) K v u = placeEmbed K v (diagOne u) := by
  apply adelicGL2_ext
  · ext i j
    rw [placeEmbed, MonoidHom.coe_comp, Function.comp_apply, glArch_finEmbed, Units.val_one,
      AdelicLevel.glArch_apply]
    exact heckeGenAt_fst (R := 𝓞 K) (K := K) (v := v) u i j
  · intro w
    rw [placeEmbed, MonoidHom.coe_comp, Function.comp_apply, glFin_finEmbed]
    by_cases hw : w = v
    · subst hw
      rw [finComponent_localEmbed_self]
      ext i j
      have h := heckeGenAt_snd_apply_self (R := 𝓞 K) (K := K) (v := w) u i j
      simp only [finComponent_apply, glFin_apply, diagOne_coe_apply]
      exact congrArg (fun x : HeightOneSpectrum.adicCompletion K w => x.toCompletion) h
    · rw [finComponent_localEmbed_of_ne (𝓞 K) K v _ hw]
      ext i j
      have h := heckeGenAt_snd_apply_of_ne (R := 𝓞 K) (K := K) (v := v) u hw i j
      simp only [finComponent_apply, glFin_apply]
      exact congrArg (fun x : HeightOneSpectrum.adicCompletion K w => x.toCompletion) h

private theorem heckeGenAt_eq_placeEmbed_diagZ_mul (u : (v.adicCompletion K)ˣ) :
    ∃ k : GL (Fin 2) (v.adicCompletion K),
      (∀ N : Ideal (𝓞 K), finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v k) ∈ levelGroup K N) ∧
      heckeGenAt (𝓞 K) K v u =
        placeEmbed K v (diagZ (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (heckePi K v))
          (heckePi_ne_zero K v) (exponent v u)) * placeEmbed K v k := by
  refine ⟨diagOne ((piUnit v ^ exponent v u)⁻¹ * u), fun N => ?_, ?_⟩
  · have hmem := heckeGenAt_inv_mul_heckeGenAt_mem_levelOne (R := 𝓞 K) (K := K) (v := v)
      (piUnit v ^ exponent v u) u (valued_eq_valued_piUnit_zpow v u).symm N
    rw [← map_inv, ← map_mul, heckeGenAt_eq_placeEmbed_diagOne, placeEmbed, MonoidHom.coe_comp,
      Function.comp_apply] at hmem
    exact Subgroup.mem_inf.mpr ⟨hmem, (mem_finiteAdelicGL2Subgroup_iff K _).mpr (glArch_finEmbed (𝓞 K) K _)⟩
  · rw [diagZ_eq_diagOne_piUnit_zpow, ← map_mul, ← map_mul, mul_inv_cancel_left, heckeGenAt_eq_placeEmbed_diagOne]

end LocalPeel

section PeelOnePlace

open NumberField.AdelicLevel AdelicDock UnramifiedWhittaker

variable {D : Set (AdelicGL2 (𝓞 K) K)} {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ} {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ}
  {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))} {a b : HeightOneSpectrum (𝓞 K) → ℂ}

private theorem unipotent_eq_unipotentGL2 {v : HeightOneSpectrum (𝓞 K)} (x : v.adicCompletion K) :
    unipotent x = unipotentGL2 x := by
  ext i j
  rfl

private theorem placeEmbed_mem_levelGroup {v : HeightOneSpectrum (𝓞 K)} {k : GL (Fin 2) (v.adicCompletion K)}
    (hk : k ∈ localLevelOne (𝓞 K) K v N) : placeEmbed K v k ∈ levelGroup K N := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [placeEmbed, MonoidHom.coe_comp, Function.comp_apply, finEmbed_mem_levelOne_iff,
      localEmbed_mem_finiteLevelOne_iff]
    exact hk
  · rw [mem_finiteAdelicGL2Subgroup_iff, placeEmbed, MonoidHom.coe_comp, Function.comp_apply, glArch_finEmbed]

private theorem glArch_unipotentGL2_adelic (x : AdeleRing (𝓞 K) K) :
    glArch (𝓞 K) K (unipotentGL2 (R := AdeleRing (𝓞 K) K) x) = unipotentGL2 x.1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem unipotentGL2_localAdeleHom (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    unipotentGL2 (R := AdeleRing (𝓞 K) K) (localAdeleHom v x) = placeEmbed K v (unipotent x) := by
  rw [unipotent_eq_unipotentGL2]
  apply adelicGL2_ext
  · rw [glArch_unipotentGL2_adelic, placeEmbed, MonoidHom.coe_comp, Function.comp_apply, glArch_finEmbed]
    exact unipotentGL2_zero
  · intro w
    rw [finComponent_glFin_unipotentGL2, placeEmbed, MonoidHom.coe_comp, Function.comp_apply, glFin_finEmbed]
    by_cases hw : w = v
    · subst hw
      rw [finComponent_localEmbed_self]
      congr 1
      exact finAdeleEval_atPlace_self w x
    · rw [finComponent_localEmbed_of_ne (𝓞 K) K v _ hw]
      have h : ((localAdeleHom v x : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) w = 0 :=
        finAdeleEval_atPlace_of_ne v x hw
      rw [h]
      exact unipotentGL2_zero

private theorem whittakerCoefficient_mul_placeEmbed_of_mem {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ ω N exc a b φ) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ exc)
    {k : GL (Fin 2) (v.adicCompletion K)} (hk : placeEmbed K v k ∈ levelGroup K N) (α : K)
    (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ φ α (g * placeEmbed K v k) = whittakerCoefficient K (pinsOf K D) ψ φ α g :=
      by
  rw [← whittakerCoefficient_translate]
  congr 1
  funext z
  exact invariant_placeEmbed hφ hv hk z

private theorem whittakerCoefficient_diagOne_eq_mul_torusFactor (hψ : IsGlobalAddChar K ψ)
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsMatchVector K D ψ ω N exc a b φ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ exc) (hψv : UnramifiedAt ψ v) (t : (AdeleRing (𝓞 K) K)ˣ) :
    whittakerCoefficient K (pinsOf K D) ψ φ 1 (diagOne t) =
      whittakerCoefficient K (pinsOf K D) ψ φ 1 (diagOne (eraseAt v t)) *
        torusFactor (Nat.card (𝓞 K ⧸ v.asIdeal)) (a v) (b v) (exponent v (componentUnit v t)) := by
  classical
  have : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  obtain ⟨k, hk, hfac⟩ := heckeGenAt_eq_placeEmbed_diagZ_mul v (componentUnit v t)
  rw [diagOne_eq_diagOne_eraseAt_mul v t, hfac, ← mul_assoc, whittakerCoefficient_mul_placeEmbed_of_mem hφ hv (hk N),
    Nat.card_eq_fintype_card]
  refine apply_mul_placeEmbed_diagZ_eq_mul_torusFactor v (W := fun g => whittakerCoefficient K (pinsOf K D) ψ φ 1 g)
    (ψ := localAddChar v ψ) (heckePi_ne_zero K v) (lam := a v) (om := b v)
    (fun c : 𝓞 K ⧸ v.asIdeal => algebraMap (𝓞 K) (v.adicCompletionIntegers K) (heckeSec K v c))
    (localAddChar_integral_eq_one v hψv) (exists_localAddChar_div_heckePi_ne_one v hψv) ?_ ?_ ?_ ?_ ?_
    (exponent v (componentUnit v t))
  ·
    intro x g
    rw [← unipotentGL2_localAdeleHom, whittakerCoefficient_unipotentGL2_mul K D
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) ψ
      hψ.principalInvariant φ g (unipotent_periodic hφ.left_invariant g), map_one, one_mul, localAddChar_apply]
    rfl
  ·
    intro r g
    rw [unipotent_eq_unipotentGL2]
    exact whittakerCoefficient_mul_placeEmbed_of_mem hφ hv (placeEmbed_mem_levelGroup
      (unipotentGL2_mem_localLevelOne N (SetLike.coe_mem r))) 1 g
  ·
    intro g
    have h := hφ.hecke v hv g
    rwa [finsum_eq_sum_of_fintype] at h
  ·
    intro g
    exact hφ.central_hecke v hv (heckePi K v) (heckePi_ne_zero K v) (heckePi_spec K v).2.1 g
  ·
    intro x
    exact commute_placeEmbed (finComponent_glFin_diagOne_of_eq_one v (coe_eraseAt_snd_self v t)) x

end PeelOnePlace

section PeelFinset

open NumberField.AdelicLevel AdelicDock UnramifiedWhittaker

variable {D : Set (AdelicGL2 (𝓞 K) K)} {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
  {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ} {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))}
  {a b : HeightOneSpectrum (𝓞 K) → ℂ}

private noncomputable def ideleTorusFactor (a b : HeightOneSpectrum (𝓞 K) → ℂ) (v : HeightOneSpectrum (𝓞 K))
    (t : (AdeleRing (𝓞 K) K)ˣ) : ℂ :=
  torusFactor (Nat.card (𝓞 K ⧸ v.asIdeal)) (a v) (b v) (exponent v (componentUnit v t))

private noncomputable def eraseAll (F : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ) :
    (AdeleRing (𝓞 K) K)ˣ :=
  t * (∏ v ∈ F, insertAt v (componentUnit v t))⁻¹

open scoped Classical in
private theorem coe_prod_insertAt_snd (F : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ)
    (w : HeightOneSpectrum (𝓞 K)) :
    (((∏ v ∈ F, insertAt v (componentUnit v t) : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 :
        FiniteAdeleRing (𝓞 K) K) w =
      if w ∈ F then ((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) w else 1 := by
  induction F using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Units.val_one, adele_one_snd_apply, ite_eq_right (Finset.notMem_empty w)]
  | cons v F hv ih =>
    rw [Finset.prod_cons, Units.val_mul, adele_mul_snd_apply, ih]
    by_cases hwv : w = v
    · subst hwv
      rw [coe_insertAt_snd_self, ite_eq_right hv, mul_one, ite_eq_left (Finset.mem_cons_self _ _), coe_componentUnit]
    · rw [coe_insertAt_snd_of_ne v _ hwv, one_mul]
      by_cases hwF : w ∈ F
      · rw [ite_eq_left hwF, ite_eq_left (Finset.mem_cons_of_mem hwF)]
      · rw [ite_eq_right hwF, ite_eq_right fun h => (Finset.mem_cons.mp h).elim hwv hwF]

private theorem coe_prod_insertAt_fst (F : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ) :
    ((∏ v ∈ F, insertAt v (componentUnit v t) : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).1 = 1 := by
  induction F using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Units.val_one, adele_one_fst]
  | cons v F _ ih => rw [Finset.prod_cons, Units.val_mul, adele_mul_fst, coe_insertAt_fst, one_mul, ih]

private theorem prod_insertAt_inv (F : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ) :
    (∏ v ∈ F, insertAt v (componentUnit v t))⁻¹ = ∏ v ∈ F, insertAt v (componentUnit v t⁻¹) := by
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [← map_inv, ← map_inv]

open scoped Classical in
private theorem coe_eraseAll_snd (F : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ)
    (w : HeightOneSpectrum (𝓞 K)) :
    (((eraseAll F t : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) w =
      if w ∈ F then 1 else ((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) w := by
  rw [eraseAll, Units.val_mul, adele_mul_snd_apply, prod_insertAt_inv, coe_prod_insertAt_snd]
  split_ifs with hw
  · rw [← adele_mul_snd_apply, Units.mul_inv, adele_one_snd_apply]
  · rw [mul_one]

private theorem coe_eraseAll_fst (F : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ) :
    ((eraseAll F t : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).1 = (t : AdeleRing (𝓞 K) K).1 := by
  rw [eraseAll, Units.val_mul, adele_mul_fst, prod_insertAt_inv, coe_prod_insertAt_fst, mul_one]

private theorem componentUnit_eraseAll_of_notMem {F : Finset (HeightOneSpectrum (𝓞 K))}
    (t : (AdeleRing (𝓞 K) K)ˣ) {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ F) :
    componentUnit w (eraseAll F t) = componentUnit w t := by
  ext
  rw [coe_componentUnit, coe_componentUnit, coe_eraseAll_snd, ite_eq_right hw]

private theorem componentUnit_eraseAll_of_mem {F : Finset (HeightOneSpectrum (𝓞 K))}
    (t : (AdeleRing (𝓞 K) K)ˣ) {w : HeightOneSpectrum (𝓞 K)} (hw : w ∈ F) : componentUnit w (eraseAll F t) = 1 := by
  ext
  rw [coe_componentUnit, coe_eraseAll_snd, ite_eq_left hw, Units.val_one]

private theorem eraseAll_empty (t : (AdeleRing (𝓞 K) K)ˣ) : eraseAll ∅ t = t := by
  simp [eraseAll]

open scoped Classical in
private theorem eraseAll_insert {F : Finset (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ F) (t : (AdeleRing (𝓞 K) K)ˣ) : eraseAll (insert v F) t = eraseAt v (eraseAll F t) := by
  rw [eraseAt, componentUnit_eraseAll_of_notMem t hv, eraseAll, eraseAll, Finset.prod_insert hv, mul_inv,
    ← mul_assoc, mul_right_comm]

private theorem whittakerCoefficient_diagOne_eq_eraseAll_mul_prod (hψ : IsGlobalAddChar K ψ)
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsMatchVector K D ψ ω N exc a b φ)
    (hψexc : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → UnramifiedAt ψ v) (F : Finset (HeightOneSpectrum (𝓞 K)))
    (hF : ∀ v ∈ F, v ∉ exc) (t : (AdeleRing (𝓞 K) K)ˣ) :
    whittakerCoefficient K (pinsOf K D) ψ φ 1 (diagOne t) =
      whittakerCoefficient K (pinsOf K D) ψ φ 1 (diagOne (eraseAll F t)) * ∏ v ∈ F, ideleTorusFactor a b v t := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [eraseAll_empty, Finset.prod_empty, mul_one]
  | insert v F hvF ih =>
    have hv : v ∉ exc := hF v (Finset.mem_insert_self v F)
    rw [ih (fun w hw => hF w (Finset.mem_insert_of_mem hw)), Finset.prod_insert hvF, eraseAll_insert hvF,
      whittakerCoefficient_diagOne_eq_mul_torusFactor hψ hφ hv (hψexc v hv) (eraseAll F t),
      componentUnit_eraseAll_of_notMem t hvF]
    simp only [ideleTorusFactor]
    ring

end PeelFinset

section Absorb

open NumberField.AdelicLevel AdelicDock UnramifiedWhittaker

variable {D : Set (AdelicGL2 (𝓞 K) K)} {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
  {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ} {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))}
  {a b : HeightOneSpectrum (𝓞 K) → ℂ}

private noncomputable def archUnit : (AdeleRing (𝓞 K) K)ˣ →* (InfiniteAdeleRing K)ˣ :=
  Units.map (adeleArch (𝓞 K) K).toMonoidHom

private theorem coe_archUnit (t : (AdeleRing (𝓞 K) K)ˣ) :
    ((archUnit t : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) = (t : AdeleRing (𝓞 K) K).1 :=
  rfl

private noncomputable def finUnit : (AdeleRing (𝓞 K) K)ˣ →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
  Units.map (adeleFin (𝓞 K) K).toMonoidHom

private noncomputable def restOffExc (exc : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ) :
    (AdeleRing (𝓞 K) K)ˣ :=
  Units.map (finIncl (𝓞 K) K) (finUnit t * (∏ v ∈ exc, localUnit (𝓞 K) K v (componentUnit v t))⁻¹)

private noncomputable def excPart (exc : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ) :
    (AdeleRing (𝓞 K) K)ˣ :=
  t * (restOffExc exc t)⁻¹

private theorem excPart_mul_restOffExc (exc : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ) :
    excPart exc t * restOffExc exc t = t := by
  rw [excPart, inv_mul_cancel_right]

private theorem archUnit_restOffExc (exc : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ) :
    archUnit (restOffExc exc t) = 1 :=
  Units.ext rfl

private noncomputable def evalUnit (w : HeightOneSpectrum (𝓞 K)) :
    (FiniteAdeleRing (𝓞 K) K)ˣ →* (w.adicCompletion K)ˣ :=
  Units.map (finAdeleEval (𝓞 K) K w).toMonoidHom

private theorem componentUnit_map_finIncl (w : HeightOneSpectrum (𝓞 K)) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    componentUnit w (Units.map (finIncl (𝓞 K) K) x) = evalUnit w x :=
  Units.ext rfl

private theorem evalUnit_finUnit (w : HeightOneSpectrum (𝓞 K)) (t : (AdeleRing (𝓞 K) K)ˣ) :
    evalUnit w (finUnit t) = componentUnit w t :=
  Units.ext rfl

private theorem evalUnit_localUnit_self (w : HeightOneSpectrum (𝓞 K)) (c : (w.adicCompletion K)ˣ) :
    evalUnit w (localUnit (𝓞 K) K w c) = c :=
  Units.ext (localUnit_apply_self (𝓞 K) K w c)

private theorem evalUnit_localUnit_of_ne {v w : HeightOneSpectrum (𝓞 K)} (hvw : v ≠ w)
    (c : (v.adicCompletion K)ˣ) :
    evalUnit w (localUnit (𝓞 K) K v c) = 1 :=
  Units.ext (localUnit_apply_of_ne (𝓞 K) K v c hvw.symm)

open scoped Classical in
private theorem componentUnit_restOffExc (exc : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ)
    (w : HeightOneSpectrum (𝓞 K)) :
    componentUnit w (restOffExc exc t) = if w ∈ exc then 1 else componentUnit w t := by
  rw [restOffExc, componentUnit_map_finIncl, map_mul, map_inv, map_prod, evalUnit_finUnit]
  split_ifs with hw
  · rw [Finset.prod_eq_single w (fun v _ hv => evalUnit_localUnit_of_ne hv _) (fun h => (h hw).elim),
      evalUnit_localUnit_self, mul_inv_cancel]
  · rw [Finset.prod_eq_one (fun v hv => evalUnit_localUnit_of_ne (fun h : v = w => hw (h ▸ hv)) _), inv_one, mul_one]

private theorem componentUnit_restOffExc_of_mem (t : (AdeleRing (𝓞 K) K)ˣ) {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ exc) : componentUnit w (restOffExc exc t) = 1 := by
  rw [componentUnit_restOffExc, ite_eq_left hw]

private theorem componentUnit_restOffExc_of_notMem (t : (AdeleRing (𝓞 K) K)ˣ) {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∉ exc) : componentUnit w (restOffExc exc t) = componentUnit w t := by
  rw [componentUnit_restOffExc, ite_eq_right hw]

private theorem componentUnit_excPart_of_notMem (t : (AdeleRing (𝓞 K) K)ˣ) {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∉ exc) : componentUnit w (excPart exc t) = 1 := by
  rw [excPart, map_mul, map_inv, componentUnit_restOffExc_of_notMem t hw, mul_inv_cancel]

private theorem coe_excPart_snd_of_notMem (t : (AdeleRing (𝓞 K) K)ˣ) {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∉ exc) :
    (((excPart exc t : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) w = 1 := by
  rw [← coe_componentUnit, componentUnit_excPart_of_notMem t hw, Units.val_one]

open scoped Classical in
private theorem componentUnit_prod_insertAt (F : Finset (HeightOneSpectrum (𝓞 K))) (t : (AdeleRing (𝓞 K) K)ˣ)
    (w : HeightOneSpectrum (𝓞 K)) :
    componentUnit w (∏ v ∈ F, insertAt v (componentUnit v t)) = if w ∈ F then componentUnit w t else 1 := by
  ext
  rw [coe_componentUnit, coe_prod_insertAt_snd]
  split_ifs <;> rfl

private theorem valued_componentUnit_eq_one_of_exponent_eq_zero {v : HeightOneSpectrum (𝓞 K)}
    {u : (v.adicCompletion K)ˣ} (hu : exponent v u = 0) : Valued.v (u : v.adicCompletion K) = 1 := by
  have h0 : Valued.v (u : v.adicCompletion K) ≠ 0 := (Valuation.ne_zero_iff _).mpr u.ne_zero
  rw [exponent, neg_eq_zero] at hu
  rw [← WithZero.exp_log h0, hu, WithZero.exp_zero]

private theorem diagOne_mem_maximalCompactAway (S : Finset (HeightOneSpectrum (𝓞 K)))
    {r : (AdeleRing (𝓞 K) K)ˣ} (harch : archUnit r = 1) (hS : ∀ v ∈ S, componentUnit v r = 1)
    (hunit : ∀ v : HeightOneSpectrum (𝓞 K),
      Valued.v ((componentUnit v r : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1) :
    diagOne r ∈ maximalCompactAway K S := by
  have harch' : (r : AdeleRing (𝓞 K) K).1 = 1 := by rw [← coe_archUnit, harch, Units.val_one]
  have hr : ∀ v : HeightOneSpectrum (𝓞 K),
      ((r : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v ∈ v.adicCompletionIntegers K := fun v => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← coe_componentUnit, hunit v]
  have hr' : ∀ v : HeightOneSpectrum (𝓞 K),
      ((r⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 v ∈ v.adicCompletionIntegers K := fun v => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← coe_componentUnit, map_inv, Units.val_inv_eq_inv_val,
      map_inv₀, hunit v, inv_one]
  refine mem_maximalCompactAway_of K S (diagOne r)
    (mem_finiteIntegralGL2_of_forall_finComponent K _ fun v i j => ⟨?_, ?_⟩) ?_
    fun v hv => finComponent_glFin_diagOne_of_eq_one v (by rw [← coe_componentUnit, hS v hv, Units.val_one])
  · fin_cases i <;> fin_cases j <;>
      simp [finComponent_apply, glFin_apply, diagOne_coe_apply, hr v, zero_mem, one_mem, adele_zero_snd_apply,
        adele_one_snd_apply]
  · rw [← map_inv, ← map_inv]
    fin_cases i <;> fin_cases j <;>
      simp [-map_inv, finComponent_apply, glFin_apply, diagOne_coe_apply, hr' v, zero_mem, one_mem,
        adele_zero_snd_apply, adele_one_snd_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [glArch_apply, diagOne_coe_apply, harch', adele_zero_fst, adele_one_fst]

private theorem exists_finset_forall_mem_maximalCompactAway_apply_mul_eq {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hKf : IsKfSmooth K φ) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)), ∀ k ∈ maximalCompactAway K S₀, ∀ g : AdelicGL2 (𝓞 K) K,
      φ (g * k) = φ g := by
  have hopen : IsOpen ((MulAction.stabilizer (finiteAdelicGL2Subgroup K)
      (FLT.SmoothVectors.RightTranslationFn.mk φ :
        FLT.SmoothVectors.RightTranslationFn (AdelicGL2 (𝓞 K) K) ℂ) : Subgroup _) :
        Set (finiteAdelicGL2Subgroup K)) := hKf
  obtain ⟨V, hV, hVst⟩ := isOpen_induced_iff.mp hopen
  have h1V : (1 : AdelicGL2 (𝓞 K) K) ∈ V := by
    have h1 : (1 : finiteAdelicGL2Subgroup K) ∈ (Subtype.val ⁻¹' V : Set (finiteAdelicGL2Subgroup K)) := by
      rw [hVst]
      exact Subgroup.one_mem _
    exact h1
  obtain ⟨S₀, hS₀⟩ := exists_maximalCompactAway_subset_of_mem_nhds_one K V (hV.mem_nhds h1V)
  refine ⟨S₀, fun k hk g => ?_⟩
  have hkH : k ∈ finiteAdelicGL2Subgroup K :=
    (mem_finiteAdelicGL2Subgroup_iff K k).mpr (mem_maximalCompactAway_iff.mp hk).2.1
  have hkst : (⟨k, hkH⟩ : finiteAdelicGL2Subgroup K) ∈ (Subtype.val ⁻¹' V : Set (finiteAdelicGL2Subgroup K)) :=
    hS₀ hk
  rw [hVst] at hkst
  have hfix := MulAction.mem_stabilizer_iff.mp hkst
  have := congrArg
    (fun f : FLT.SmoothVectors.RightTranslationFn (AdelicGL2 (𝓞 K) K) ℂ =>
      FLT.SmoothVectors.RightTranslationFn.toFun f g)
    hfix
  simpa only [Subgroup.smul_def, FLT.SmoothVectors.RightTranslationFn.toFun_smul,
    FLT.SmoothVectors.RightTranslationFn.toFun_mk] using this

private theorem exists_finset_whittakerCoefficient_mul_diagOne_eq {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hKf : IsKfSmooth K φ) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)), ∀ r : (AdeleRing (𝓞 K) K)ˣ, archUnit r = 1 →
      (∀ v ∈ S₀, componentUnit v r = 1) →
      (∀ v : HeightOneSpectrum (𝓞 K),
        Valued.v ((componentUnit v r : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1) →
      ∀ g : AdelicGL2 (𝓞 K) K,
        whittakerCoefficient K (pinsOf K D) ψ φ 1 (g * diagOne r) = whittakerCoefficient K (pinsOf K D) ψ φ 1 g := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_forall_mem_maximalCompactAway_apply_mul_eq hKf
  refine ⟨S₀, fun r harch hS hunit g => ?_⟩
  rw [← whittakerCoefficient_translate]
  congr 1
  funext z
  exact hS₀ _ (diagOne_mem_maximalCompactAway S₀ harch hS hunit) z

private theorem exists_finset_whittakerCoefficient_diagOne_eq_excPart_mul_prod (hψ : IsGlobalAddChar K ψ)
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsMatchVector K D ψ ω N exc a b φ) (hKf : IsKfSmooth K φ)
    (hψexc : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → UnramifiedAt ψ v) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)), ∀ (t : (AdeleRing (𝓞 K) K)ˣ) (F : Finset (HeightOneSpectrum (𝓞 K))),
      (∀ v ∈ F, v ∉ exc) → (∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → v ∉ F → exponent v (componentUnit v t) = 0) →
      (∀ v ∈ S₀, v ∉ exc → v ∈ F) →
      whittakerCoefficient K (pinsOf K D) ψ φ 1 (diagOne t) =
        whittakerCoefficient K (pinsOf K D) ψ φ 1 (diagOne (excPart exc t)) * ∏ v ∈ F, ideleTorusFactor a b v t := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_whittakerCoefficient_mul_diagOne_eq (D := D) (ψ := ψ) hKf
  refine ⟨S₀, fun t F hF hunits hS₀F => ?_⟩
  rw [whittakerCoefficient_diagOne_eq_eraseAll_mul_prod hψ hφ hψexc F hF t]
  congr 1
  set r : (AdeleRing (𝓞 K) K)ˣ := restOffExc exc t * (∏ v ∈ F, insertAt v (componentUnit v t))⁻¹ with hr
  have hsplit : eraseAll F t = excPart exc t * r := by
    rw [hr, eraseAll, ← mul_assoc, excPart_mul_restOffExc]
  have harch : archUnit r = 1 := by
    have h : archUnit (∏ v ∈ F, insertAt v (componentUnit v t)) = 1 := by
      ext
      rw [coe_archUnit, coe_prod_insertAt_fst, Units.val_one]
    rw [hr, map_mul, map_inv, archUnit_restOffExc, h, inv_one, mul_one]
  have hunitr : ∀ w : HeightOneSpectrum (𝓞 K), componentUnit w r =
      if w ∈ exc ∨ w ∈ F then 1 else componentUnit w t := by
    intro w
    rw [hr, map_mul, map_inv, componentUnit_prod_insertAt]
    by_cases hwe : w ∈ exc
    · have hwF : w ∉ F := fun h => hF w h hwe
      rw [componentUnit_restOffExc_of_mem t hwe, ite_eq_right hwF, ite_eq_left (Or.inl hwe), inv_one, mul_one]
    · rw [componentUnit_restOffExc_of_notMem t hwe]
      by_cases hwF : w ∈ F
      · rw [ite_eq_left hwF, ite_eq_left (Or.inr hwF), mul_inv_cancel]
      · rw [ite_eq_right hwF, ite_eq_right (not_or.mpr ⟨hwe, hwF⟩), inv_one, mul_one]
  rw [hsplit, map_mul, hS₀ r harch (fun v hv => ?_) (fun v => ?_)]
  · rw [hunitr]
    by_cases hve : v ∈ exc
    · exact ite_eq_left (Or.inl hve)
    · exact ite_eq_left (Or.inr (hS₀F v hv hve))
  · rw [hunitr]
    split_ifs with h
    · exact map_one _
    · exact valued_componentUnit_eq_one_of_exponent_eq_zero (hunits v (fun h' => h (Or.inl h')) (fun h' => h (Or.inr
      h')))

end Absorb

section AdaptedFinish

open NumberField.AdelicLevel AdelicDock

variable {D : Set (AdelicGL2 (𝓞 K) K)} {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
  {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ} {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))}
  {a b : HeightOneSpectrum (𝓞 K) → ℂ}

private noncomputable def archOnly (u : (AdeleRing (𝓞 K) K)ˣ) : (AdeleRing (𝓞 K) K)ˣ :=
  u * (Units.map (finIncl (𝓞 K) K) (finUnit u))⁻¹

private theorem finUnit_map_finIncl (w : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finUnit (Units.map (finIncl (𝓞 K) K) w) = w :=
  Units.ext rfl

private theorem finUnit_archOnly (u : (AdeleRing (𝓞 K) K)ˣ) : finUnit (archOnly u) = 1 := by
  rw [archOnly, map_mul, map_inv, finUnit_map_finIncl, mul_inv_cancel]

private theorem coe_archOnly_snd (u : (AdeleRing (𝓞 K) K)ˣ) :
    ((archOnly u : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 = 1 := by
  have h := congrArg (fun w : (FiniteAdeleRing (𝓞 K) K)ˣ => (w : FiniteAdeleRing (𝓞 K) K)) (finUnit_archOnly u)
  simp only [Units.val_one] at h
  exact h

private theorem glFin_diagOne_archOnly (u : (AdeleRing (𝓞 K) K)ˣ) :
    glFin (𝓞 K) K (diagOne (archOnly u)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [glFin_apply, diagOne_coe_apply, coe_archOnly_snd, adele_zero_snd_apply, adele_one_snd_apply,
      finAdeleRing_zero_apply, finAdeleRing_one_apply]

private theorem eq_archOnly_mul_prod_insertAt (u : (AdeleRing (𝓞 K) K)ˣ)
    (hu : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ((u : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v = 1) :
    u = archOnly u * ∏ v ∈ exc, insertAt v (componentUnit v u) := by
  have h : Units.map (finIncl (𝓞 K) K) (finUnit u) = ∏ v ∈ exc, insertAt v (componentUnit v u) := by
    apply Units.ext
    refine Prod.ext ?_ ?_
    · rw [coe_prod_insertAt_fst]
      exact finIncl_apply_fst (𝓞 K) K _
    · apply RestrictedProduct.ext
      intro w
      refine Eq.trans ?_ (coe_prod_insertAt_snd exc u w).symm
      split_ifs with hw
      · rfl
      · exact hu w hw
  rw [archOnly, ← h, inv_mul_cancel_right]

private theorem diagOne_prod_insertAt_mem_excPlaces (u : (AdeleRing (𝓞 K) K)ˣ) :
    diagOne (∏ v ∈ exc, insertAt v (componentUnit v u)) ∈ excPlaces K exc := by
  suffices h : ∀ F : Finset (HeightOneSpectrum (𝓞 K)), (∀ v ∈ F, v ∈ exc) →
      diagOne (∏ v ∈ F, insertAt v (componentUnit v u)) ∈ excPlaces K exc from h exc fun _ hv => hv
  intro F
  induction F using Finset.cons_induction with
  | empty =>
    intro _
    rw [Finset.prod_empty, map_one]
    exact Subgroup.one_mem _
  | cons v F _ ih =>
    intro hF
    rw [Finset.prod_cons, map_mul]
    refine Subgroup.mul_mem _ ?_ (ih fun w hw => hF w (Finset.mem_cons_of_mem hw))
    rw [← heckeGenAt_eq_diagOne_insertAt, heckeGenAt_eq_placeEmbed_diagOne]
    exact Subgroup.subset_closure ⟨v, hF v (Finset.mem_cons_self v F), _, rfl⟩

private theorem adaptedElem_inv_diagOne_mul {t₀ : (AdeleRing (𝓞 K) K)ˣ}
    (ht₀ : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc →
      ((t₀ : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v = 1)
    {g₁ : AdelicGL2 (𝓞 K) K} (hg₁ : AdaptedElem K N exc g₁) : AdaptedElem K N exc ((diagOne t₀)⁻¹ * g₁) := by
  obtain ⟨z, hz, hℓ⟩ := hg₁
  have hsplit : diagOne t₀ =
      diagOne (archOnly t₀) * diagOne (∏ v ∈ exc, insertAt v (componentUnit v t₀)) := by
    rw [← map_mul, ← eq_archOnly_mul_prod_insertAt t₀ ht₀]
  refine ⟨(diagOne (∏ v ∈ exc, insertAt v (componentUnit v t₀)))⁻¹ * z,
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (diagOne_prod_insertAt_mem_excPlaces t₀)) hz, ?_⟩
  have hE : ((diagOne (∏ v ∈ exc, insertAt v (componentUnit v t₀)))⁻¹ * z)⁻¹ * ((diagOne t₀)⁻¹ * g₁) =
      z⁻¹ * ((diagOne (archOnly t₀))⁻¹ * g₁) := by
    rw [hsplit]
    group
  rw [hE, map_mul, map_mul, map_inv (glFin (𝓞 K) K) (diagOne (archOnly t₀)), glFin_diagOne_archOnly, inv_one, one_mul,
    ← map_mul]
  exact hℓ

end AdaptedFinish

section SlabMove

private theorem det_centralScalar_sq (z : (AdeleRing (𝓞 K) K)ˣ) :
    Matrix.GeneralLinearGroup.det (centralScalar (𝓞 K) K z) = z ^ 2 := by
  rw [show centralScalar (𝓞 K) K = Matrix.GeneralLinearGroup.scalar (Fin 2) from rfl,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]

private theorem ideleNorm_det_centralScalar_mul (z : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K) :
    NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (centralScalar (𝓞 K) K z * g)) =
      NumberField.TateGlobal.ideleNorm K z ^ 2 * NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g)
        := by
  rw [map_mul, NumberField.TateGlobal.ideleNorm_mul, det_centralScalar_sq]
  unfold NumberField.TateGlobal.ideleNorm
  rw [map_pow, NNReal.coe_pow]

private theorem eq_zero_of_forall_det_mem_Ioo {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ}
    (hω : ∀ x, ω x ≠ 0) {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hcentral : ∀ (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K), φ (centralScalar (𝓞 K) K x * g) = ω x * φ g)
    (h0 : ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Ioo α β → φ g = 0)
    (g : AdelicGL2 (𝓞 K) K) : φ g = 0 := by
  have hr : 0 < NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) :=
    NumberField.TateGlobal.ideleNorm_pos _
  obtain ⟨n, hn⟩ := PairingCovariance.exists_ideleNorm_eq (K := K)
    (Real.sqrt_pos.mpr (div_pos (by linarith : (0 : ℝ) < (α + β) / 2) hr))
  have hmem : NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (centralScalar (𝓞 K) K n * g)) ∈
      Set.Ioo α β := by
    rw [ideleNorm_det_centralScalar_mul, hn, Real.sq_sqrt (div_pos (by linarith) hr).le, div_mul_cancel₀ _ hr.ne']
    constructor <;> linarith
  have h := h0 _ hmem
  rw [hcentral, mul_eq_zero] at h
  exact h.resolve_left (hω n)

end SlabMove

section Exponents

attribute [local instance] NumberField.AdelicHaar.adeleBorel

private theorem whittakerCoefficient_fun_sub_of_integrable (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) {φ₁ φ₂ : AdelicGL2 (𝓞 K) K → ℂ} {α : K} {g : AdelicGL2 (𝓞 K) K}
    (h₁ : WhittakerCoefficientIntegrable K (pinsOf K D) ψ φ₁ α g)
    (h₂ : WhittakerCoefficientIntegrable K (pinsOf K D) ψ φ₂ α g) :
    whittakerCoefficient K (pinsOf K D) ψ (fun z => φ₁ z - φ₂ z) α g =
      whittakerCoefficient K (pinsOf K D) ψ φ₁ α g - whittakerCoefficient K (pinsOf K D) ψ φ₂ α g := by
  unfold WhittakerCoefficientIntegrable at h₁ h₂
  simp only [whittakerCoefficient, sub_mul]
  exact integral_sub h₁ h₂

private theorem slabBounded_fun_mul_right {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : SlabBounded K φ)
    (h : AdelicGL2 (𝓞 K) K) : SlabBounded K (fun z => φ (z * h)) := by
  intro a b ha
  have hd : 0 < CompactSlabComparison.detNorm h := CompactSlabComparison.detNorm_pos h
  obtain ⟨M, hM⟩ := hφ (a * CompactSlabComparison.detNorm h) (b * CompactSlabComparison.detNorm h) (mul_pos ha hd)
  refine ⟨M, fun g hg => hM (g * h) ?_⟩
  change CompactSlabComparison.detNorm (g * h) ∈ Set.Icc _ _
  rw [CompactSlabComparison.detNorm_mul]
  exact ⟨mul_le_mul_of_nonneg_right hg.1 hd.le, mul_le_mul_of_nonneg_right hg.2 hd.le⟩

private theorem exists_finset_forall_exponent_componentUnit_eq_zero (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (t : (AdeleRing (𝓞 K) K)ˣ) :
    ∃ F : Finset (HeightOneSpectrum (𝓞 K)), (∀ v ∈ F, v ∉ exc) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → v ∉ F → exponent v (componentUnit v t) = 0 := by
  classical
  have hx : IsUnit ((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) :=
    (Units.map (adeleFin (𝓞 K) K).toMonoidHom t).isUnit
  have hfin : {v : HeightOneSpectrum (𝓞 K) |
      ¬ Valued.v (((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v) = 1}.Finite :=
    Filter.eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 hx).2
  refine ⟨hfin.toFinset.filter (· ∉ exc), fun v hv => (Finset.mem_filter.1 hv).2, fun v hv hvF => ?_⟩
  have hv1 : Valued.v (((t : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v) = 1 := by
    by_contra hne
    exact hvF (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hne, hv⟩)
  unfold exponent
  rw [coe_componentUnit, hv1, WithZero.log_one, neg_zero]

end Exponents

end

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar in
open AutomorphicForm IsDedekindDomain LocalGL2 AdelicDock Filter Topology in
open AutomorphicForm.SiegelCovering in
open scoped Pointwise ENNReal in
private theorem match_contradiction
    (K : Type) [Field K] [NumberField K]
    (D : Set (AdelicGL2 (𝓞 K) K))
    (hcovN : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
          globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D)
    (Θ Θ' : HeckeEigensystem K ℂ)
    (hΘ : Θ.AgreesAwayFromFinite Θ')
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral R')
    (s : ℝ)
    (hs : ∀ x : (AdeleRing (𝓞 K) K)ˣ,
      ‖((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : IsGlobalAddChar K ψ)
    (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (hexcR : R.exceptionalSet ⊆ exc) (hexcR' : R'.exceptionalSet ⊆ exc)
    (hagree : ∀ v ∉ exc, Θ.toRawCentral.a v = Θ'.toRawCentral.a v ∧ Θ.toRawCentral.b v = Θ'.toRawCentral.b v)
    (hlevel : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc →
      ¬ v.asIdeal ∣ Θ.toRawCentral.level ∧ ¬ v.asIdeal ∣ Θ'.toRawCentral.level)
    (hψexc : ∀ v ∉ exc, UnramifiedAt ψ v)
    (hadapted : ∀ b : AdeleRing (𝓞 K) K → ℂ,
      StandardOutside K exc b →
        ∃ B : AdeleRing (𝓞 K) K → ℂ,
          StandardOutside K exc B ∧
          ∀ (α : K) (t : (AdeleRing (𝓞 K) K)ˣ),
            (letI := adeleBorel (𝓞 K) K
              ∫ x, B x * ψ (algebraMap K (AdeleRing (𝓞 K) K) α * ((t : AdeleRing (𝓞 K) K) * x))
                ∂(adelicAddHaar (𝓞 K) K))
              = b (algebraMap K (AdeleRing (𝓞 K) K) α * (t : AdeleRing (𝓞 K) K)))
    (δ : AdelicGL2 (𝓞 K) K → ℂ)
    (hδ : IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (δ) ∧
          IsKfSmooth K (δ) ∧ IsArchRegular K (δ) ∧ SlabBounded K (δ) ∧
          (∀ y : AdelicGL2 (𝓞 K) K,
            MemLp (fun z => δ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S)) ∧
          (∀ (y : AdelicGL2 (𝓞 K) K) (x : AdelicGL2 (𝓞 K) K → ℂ),
            x ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun →
              peterssonIntegral K s S (fun z => δ (z * y)) (fun z => x (z * y)) =
                ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
                  peterssonIntegral K s S (δ) x) ∧
          (∀ y : AdelicGL2 (𝓞 K) K,
            peterssonIntegral K s S (fun z => δ (z * y)) (fun z => δ (z * y)) =
              ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
                peterssonIntegral K s S (δ) (δ)) ∧
          (∀ h : AdelicGL2 (𝓞 K) K, IsMatchVector K D ψ
          (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
          Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b (fun z => R.toFun (z * h)) →
            peterssonIntegral K s S (δ) (fun z => R.toFun (z * h)) = 0) ∧
          (∀ g₀ : AdelicGL2 (𝓞 K) K, ArchTorusSmooth K D ψ δ g₀))
    (hδne : δ ≠ 0)
    {U₁ : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))} {F₁ : AdelicGL2 (𝓞 K) K → ℂ}
    (hF₁ : IsSmoothingKernel K Θ.toRawCentral.level U₁ F₁)
    {g₁ : AdelicGL2 (𝓞 K) K} (hg₁ : whittakerCoefficient K (pinsOf K D) ψ (rightConv K R.toFun F₁) 1 g₁ ≠ 0)
    (hg₁a : AdaptedElem K Θ'.toRawCentral.level exc g₁) :
    False := by
  classical
  have _ := hs; have _ := hαβ
  have hωeq : (fun x : (AdeleRing (𝓞 K) K)ˣ => ((R.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)) =
      fun x : (AdeleRing (𝓞 K) K)ˣ => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ) := by
    rw [SmoothCuspRealizationAt.centralChar_eq_of_agreesAwayFromFinite K D Θ Θ' hΘ R hR R' hR']
  have hRm : IsMatchVector K D ψ (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
      Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b R.toFun :=
    isMatchVector_congr_omega hωeq (isMatchVector_of_level D ψ _ _ _ exc exc subset_rfl hlevel _ _ _ _ hagree
      (isMatchVector_of_realization D ψ hψ Θ R hR exc hexcR fun v hv => (hlevel v hv).1))
  obtain ⟨hδm, hδkf, -, hδsb, hδmem, hδcov, -, hδorth, hδtorus⟩ := hδ
  obtain ⟨hρm₀, -, hρkf, -⟩ := isMatchVector_rightConv D ψ hψ _ _ exc _ _ hF₁
    (isMatchVector_of_realization D ψ hψ Θ R hR exc hexcR fun v hv => (hlevel v hv).1) R.smoothCusp.2
  have hρm := isMatchVector_congr_omega hωeq
    (isMatchVector_of_level D ψ _ _ _ exc exc subset_rfl hlevel _ _ _ _ hagree hρm₀)
  have hρsb : SlabBounded K (rightConv K R.toFun F₁) := by
    intro a b ha
    obtain ⟨c, -, hc⟩ := exists_forall_norm_rightConv_le_of_mem_span_of_isCuspidalFn K D hcovN Θ Θ' hΘ R hR R' hR'
      s hs α β hα hαβ S hSs hS F₁ (isFactorizableTestFn_of_isSmoothingKernel K hF₁) a b ha
    exact ⟨c * ‖peterssonIntegral K s S R.toFun R.toFun‖ ^ (1 / 2 : ℝ), fun g hg =>
      hc R.toFun (Submodule.mem_sup_left (Submodule.subset_span ⟨1, by funext z; simp only [mul_one]⟩)) hRm.cusp g hg⟩
  obtain ⟨t₁, ht₁⟩ := exists_diagOne_whittakerCoefficient_ne_zero D hψ hδm hδne
  obtain ⟨S₀δ, hS₀δ⟩ := exists_finset_whittakerCoefficient_diagOne_eq_excPart_mul_prod hψ hδm hδkf hψexc
  obtain ⟨F₁', hF₁'exc, hF₁'unit⟩ := exists_finset_forall_exponent_componentUnit_eq_zero exc t₁
  set t₀ : (AdeleRing (𝓞 K) K)ˣ := excPart exc t₁ with ht₀def
  have ht₀ : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ((t₀ : AdeleRing (𝓞 K) K).2 : FiniteAdeleRing (𝓞 K) K) v = 1 :=
    fun v hv => coe_excPart_snd_of_notMem t₁ hv
  have hδt₀ : whittakerCoefficient K (pinsOf K D) ψ δ 1 (diagOne t₀) ≠ 0 := by
    intro h0
    apply ht₁
    rw [hS₀δ t₁ (F₁' ∪ S₀δ.filter (· ∉ exc)) (fun v hv => ?_) (fun v hv hvF => ?_) (fun v hv hvexc => ?_), ← ht₀def,
      h0, zero_mul]
    · rcases Finset.mem_union.1 hv with hv | hv
      · exact hF₁'exc v hv
      · exact (Finset.mem_filter.1 hv).2
    · exact hF₁'unit v hv fun h => hvF (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, hvexc⟩)
  set h₀ : AdelicGL2 (𝓞 K) K := (diagOne t₀)⁻¹ * g₁ with hh₀def
  have hh₀ : AdaptedElem K Θ'.toRawCentral.level exc h₀ := adaptedElem_inv_diagOne_mul ht₀ hg₁a
  set ρ : AdelicGL2 (𝓞 K) K → ℂ := fun z => rightConv K R.toFun F₁ (z * h₀) with hρdef
  have hρ₂m : IsMatchVector K D ψ (fun x => ((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ))
      Θ'.toRawCentral.level exc Θ'.toRawCentral.a Θ'.toRawCentral.b ρ := UnipotentAverage.isMatchVector_mul_right_of_adaptedElem hρm hh₀
  have hρ₂kf : IsKfSmooth K ρ := CompactSlabComparison.isKfSmooth_mul_right hρkf h₀
  have hρ₂sb : SlabBounded K ρ := slabBounded_fun_mul_right hρsb h₀
  have hρ₂mem : ∀ y : AdelicGL2 (𝓞 K) K, MemLp (fun z => ρ (z * y)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    fun y => LimitVector.memLp_translate_of_slabBounded hα hαβ hS hSs hρ₂m.continuous hρ₂sb y
  have hρ₂cov : ∀ (y : AdelicGL2 (𝓞 K) K) (x : AdelicGL2 (𝓞 K) K → ℂ),
      x ∈ translateSpan K R.toFun ⊔ translateSpan K R'.toFun →
        peterssonIntegral K s S (fun z => ρ (z * y)) (fun z => x (z * y)) =
          ((NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det y) ^ s : ℝ) : ℂ) *
            peterssonIntegral K s S ρ x := by
    intro y x hx
    have : (adelicGLHaar (Fin 2) (𝓞 K) K).IsMulRightInvariant :=
      NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
    have hR'm := isMatchVector_of_realization D ψ hψ Θ' R' hR' exc hexcR' fun v hv => (hlevel v hv).2
    exact PairingCovariance.peterssonIntegral_translate hS hSs s hρ₂m.left_invariant hρ₂m.central
      (fun γ w => CompactSlabComparison.apply_mul_eq_of_mem_sup _ (hRm.left_invariant γ) (hR'm.left_invariant γ) hx w)
      (fun n w => CompactSlabComparison.apply_mul_of_mem_sup _ _ (hRm.central n) (hR'm.central n) hx w) hs y
  have hρ₂t₀ : whittakerCoefficient K (pinsOf K D) ψ ρ 1 (diagOne t₀) ≠ 0 := by
    rw [hρdef, whittakerCoefficient_mul_right D ψ _ 1 _ h₀, hh₀def, ← mul_assoc, mul_inv_cancel, one_mul]
    exact hg₁
  have hρ₂torus : ∀ g₀ : AdelicGL2 (𝓞 K) K, ArchTorusSmooth K D ψ ρ g₀ := by
    intro g₀
    have h := archTorusSmooth_rightConv K D ψ hψ Θ.toRawCentral.level hF₁ hRm.continuous (g₀ * h₀)
    unfold ArchTorusSmooth at h ⊢
    refine h.congr fun z _ => ?_
    rw [hρdef, whittakerCoefficient_mul_right D ψ _ 1 _ h₀, mul_assoc]
  obtain ⟨b₁, b₂, hb₁, hb₂, hmatch, hb₁t₀⟩ := exists_standardOutside_mul_whittakerCoefficient_diagOne_eq D ψ exc hδkf
    hρ₂kf hδtorus hρ₂torus t₀ ht₀ hδt₀ hρ₂t₀
  obtain ⟨B₁, hB₁, hB₁id⟩ := hadapted b₁ hb₁
  obtain ⟨B₂, hB₂, hB₂id⟩ := hadapted b₂ hb₂
  set Φδ : AdelicGL2 (𝓞 K) K → ℂ := fun h => (letI := adeleBorel (𝓞 K) K
    ∫ x, B₁ x * δ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K)) with hΦδdef
  set Φρ : AdelicGL2 (𝓞 K) K → ℂ := fun h => (letI := adeleBorel (𝓞 K) K
    ∫ x, B₂ x * ρ (h * unipotentGL2 x) ∂(adelicAddHaar (𝓞 K) K)) with hΦρdef
  obtain ⟨hΦδm, -, -, hΦδmem, -⟩ := isMatchVector_unipotentAverage K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S
    hSs hS ψ hψ exc hδm hδkf hδsb hδmem hδcov B₁ hB₁ Φδ fun h => rfl
  obtain ⟨hΦρm, -, -, -, -⟩ := isMatchVector_unipotentAverage K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S
    hSs hS ψ hψ exc hρ₂m hρ₂kf hρ₂sb hρ₂mem hρ₂cov B₂ hB₂ Φρ fun h => rfl
  have hcoefδ : ∀ t : (AdeleRing (𝓞 K) K)ˣ, whittakerCoefficient K (pinsOf K D) ψ Φδ 1 (diagOne t) =
      b₁ (t : AdeleRing (𝓞 K) K) * whittakerCoefficient K (pinsOf K D) ψ δ 1 (diagOne t) := by
    intro t
    have h := whittakerCoefficient_unipotentAverage_diagOne_eq_mul D ψ hψ δ hδm.continuous
      (unipotent_left_invariant hδm.left_invariant) B₁ hB₁.1 Φδ (fun h => rfl) 1 t
    rw [hB₁id 1 t, map_one, one_mul] at h
    exact h
  have hcoefρ : ∀ t : (AdeleRing (𝓞 K) K)ˣ, whittakerCoefficient K (pinsOf K D) ψ Φρ 1 (diagOne t) =
      b₂ (t : AdeleRing (𝓞 K) K) * whittakerCoefficient K (pinsOf K D) ψ ρ 1 (diagOne t) := by
    intro t
    have h := whittakerCoefficient_unipotentAverage_diagOne_eq_mul D ψ hψ ρ hρ₂m.continuous
      (unipotent_left_invariant hρ₂m.left_invariant) B₂ hB₂.1 Φρ (fun h => rfl) 1 t
    rw [hB₂id 1 t, map_one, one_mul] at h
    exact h
  obtain ⟨S₀Φδ, hS₀Φδ⟩ := exists_finset_whittakerCoefficient_diagOne_eq_excPart_mul_prod hψ hΦδm
    ((isMatchVector_unipotentAverage K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S hSs hS ψ hψ exc hδm hδkf hδsb
      hδmem hδcov B₁ hB₁ Φδ fun h => rfl).2.1) hψexc
  obtain ⟨S₀Φρ, hS₀Φρ⟩ := exists_finset_whittakerCoefficient_diagOne_eq_excPart_mul_prod hψ hΦρm
    ((isMatchVector_unipotentAverage K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S hSs hS ψ hψ exc hρ₂m hρ₂kf
      hρ₂sb hρ₂mem hρ₂cov B₂ hB₂ Φρ fun h => rfl).2.1) hψexc
  have hdiag : ∀ t : (AdeleRing (𝓞 K) K)ˣ,
      whittakerCoefficient K (pinsOf K D) ψ Φδ 1 (diagOne t) =
        whittakerCoefficient K (pinsOf K D) ψ Φρ 1 (diagOne t) := by
    intro t
    obtain ⟨Ft, hFtexc, hFtunit⟩ := exists_finset_forall_exponent_componentUnit_eq_zero exc t
    set F : Finset (HeightOneSpectrum (𝓞 K)) := Ft ∪ (S₀Φδ ∪ S₀Φρ).filter (· ∉ exc) with hFdef
    have hFexc : ∀ v ∈ F, v ∉ exc := fun v hv => by
      rcases Finset.mem_union.1 hv with hv | hv
      · exact hFtexc v hv
      · exact (Finset.mem_filter.1 hv).2
    have hFunit : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → v ∉ F → exponent v (componentUnit v t) = 0 :=
      fun v hv hvF => hFtunit v hv fun h => hvF (Finset.mem_union_left _ h)
    rw [hS₀Φδ t F hFexc hFunit fun v hv hvexc =>
        Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hv, hvexc⟩),
      hS₀Φρ t F hFexc hFunit fun v hv hvexc =>
        Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ hv, hvexc⟩),
      hcoefδ, hcoefρ, hmatch (excPart exc t) fun v hv => coe_excPart_snd_of_notMem t hv]
  have hΦeq : Φδ = Φρ := by
    have hΨ := eq_zero_of_forall_whittakerCoefficient_one_diagOne_eq_zero D hψ
      (isMatchVector_sub D ψ _ _ _ _ _ hΦδm hΦρm) fun t => by
        rw [whittakerCoefficient_fun_sub_of_integrable D ψ (hΦδm.integrable 1 _) (hΦρm.integrable 1 _), hdiag,
          sub_self]
    funext z
    exact sub_eq_zero.1 (congrFun hΨ z)
  have hΦδorth := peterssonIntegral_unipotentAverage_eq_zero K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S hSs hS ψ
    hψ exc hδm hδsb hδmem hδcov hδorth B₁ hB₁ Φδ fun h => rfl
  have hself : peterssonIntegral K s S Φδ Φδ = 0 := by
    have h := UnipotentAverage.peterssonIntegral_unipotentAverage_rightConv_eq_zero D hcovN Θ Θ' R hR R' s α β hα S hSs hS ψ exc hlevel
      hRm hΦδmem hΦδorth hF₁ hh₀ B₂ hB₂ Φρ fun h => rfl
    rwa [← hΦeq] at h
  have hae : Φδ =ᵐ[(adelicGLHaar (Fin 2) (𝓞 K) K).restrict S] 0 := by
    have hle := CompactSlabComparison.lintegral_enorm_sq_le_of_memLp hα hSs s (by simpa only [mul_one] using hΦδmem 1)
    rw [hself, norm_zero, ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero] at hle
    have hmeas : Measurable fun w : AdelicGL2 (𝓞 K) K => ‖Φδ w‖ₑ ^ 2 :=
      (hΦδm.continuous.measurable.enorm).pow_const 2
    refine (lintegral_eq_zero_iff hmeas).1 hle |>.mono fun w hw => ?_
    have hw' : ‖Φδ w‖ₑ ^ 2 = 0 := hw
    simpa [enorm_eq_zero] using pow_eq_zero_iff (two_ne_zero) |>.1 hw'
  have hΦδzero : Φδ = 0 := by
    funext g
    refine eq_zero_of_forall_det_mem_Ioo hα hαβ (fun x => Units.ne_zero _) hΦδm.central (fun g hg => ?_) g
    exact UnipotentAverage.eq_zero_of_ae_eq_zero_restrict_of_left_invariant α β S hSs hS hΦδm.continuous hΦδm.left_invariant hae g hg
  apply hb₁t₀
  rw [← hcoefδ t₀, hΦδzero]
  simp only [whittakerCoefficient, Pi.zero_apply, zero_mul, integral_zero]

section

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar

private theorem exists_mem_translateSpan_norm_peterssonIntegral_sub_lt
    (K : Type) [Field K] [NumberField K]
    (D : Set (AdelicGL2 (𝓞 K) K))
    (hcovN : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
          globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D)
    (Θ Θ' : HeckeEigensystem K ℂ)
    (hΘ : Θ.AgreesAwayFromFinite Θ')
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral R')
    (s : ℝ)
    (hs : ∀ x : (AdeleRing (𝓞 K) K)ˣ,
      ‖((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})) :
    ∀ η : ℝ, 0 < η →
      ∃ u ∈ translateSpan K R.toFun,
        ‖peterssonIntegral K s S (fun z => R'.toFun z - u z) (fun z => R'.toFun z - u z)‖ < η := by
  by_contra hnot
  have hψ : IsGlobalAddChar K (StandardAddChar.stdAddChar K) :=
    NumberField.StandardAddChar.isGlobalAddChar_stdAddChar K
  obtain ⟨U₁, F₁, g₁, hF₁, hg₁⟩ :=
    exists_kernel_whittakerCoefficient_rightConv_ne_zero K D _ hψ Θ R hR
  obtain ⟨exc, hexcR, hexcR', hg₁a, hagree, hlevel, hψexc, hadapted⟩ :=
    exists_exceptional_finset K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S hSs hS _ hψ g₁
  obtain ⟨w, hw, hwsm, hspan, hcauchy, horth, hbelow⟩ :=
    exists_match_sequence K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S hSs hS _ hψ exc hexcR hexcR' hagree
      hlevel hadapted hnot
  obtain ⟨δ, hδ, hne⟩ :=
    exists_smoothed_limit K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S hSs hS _ hψ exc hexcR hexcR' hagree
      hlevel hadapted w hw hwsm hspan hcauchy horth hbelow
  exact match_contradiction K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S hSs hS _ hψ exc hexcR hexcR' hagree
    hlevel hψexc hadapted δ hδ hne hF₁ hg₁ hg₁a

private theorem exists_sum_translate_peterssonIntegral_sub_lt
    (K : Type) [Field K] [NumberField K]
    (D : Set (AdelicGL2 (𝓞 K) K))
    (hcovN : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
          globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D)
    (Θ Θ' : HeckeEigensystem K ℂ)
    (hΘ : Θ.AgreesAwayFromFinite Θ')
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K D
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral R')
    (s : ℝ)
    (hs : ∀ x : (AdeleRing (𝓞 K) K)ˣ,
      ‖((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K x ^ s)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (t : Finset (AdelicGL2 (𝓞 K) K)) (l : AdelicGL2 (𝓞 K) K → ℂ),
        ‖peterssonIntegral K s S
            (fun z => R'.toFun z - ∑ h ∈ t, l h * R.toFun (z * h))
            (fun z => R'.toFun z - ∑ h ∈ t, l h * R.toFun (z * h))‖ < ε := by
  intro ε hε
  obtain ⟨u, hu, hlt⟩ :=
    exists_mem_translateSpan_norm_peterssonIntegral_sub_lt K D hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S
      hSs hS ε hε
  obtain ⟨t, l, hl⟩ := exists_finset_of_mem_translateSpan K R.toFun hu
  refine ⟨t, l, ?_⟩
  have hfun : (fun z => R'.toFun z - u z) =
      fun z => R'.toFun z - ∑ h ∈ t, l h * R.toFun (z * h) := funext fun z => by rw [hl z]
  simpa only [hfun] using hlt

end

open NumberField NumberField.AdelicLevel NumberField.AdelicBox NumberField.AdelicHaar
open scoped ENNReal
open NumberField.AdelicHaar NumberField.AdelicLevel NumberField.AdelicBox
open scoped ENNReal ProbabilityTheory
open NumberField.TateGlobal NumberField.AdelicVolume
open scoped Pointwise
attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

namespace SiegelCovering

namespace SlabGlue

variable {K : Type} [Field K] [NumberField K]

private theorem norm_eq_zpow_of_valued (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K} {m : ℤ}
    (hx : Valued.v x = WithZero.exp m) : ‖x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ m := by
  rw [NumberField.FinitePlace.norm_def, hx,
    show (WithZero.exp m) = ((Multiplicative.ofAdd m : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
      from rfl,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero, WithZero.unzero_coe, toAdd_ofAdd,
    NNReal.coe_zpow, NNReal.coe_natCast]

private theorem valued_det_le_one (v : HeightOneSpectrum (𝓞 K)) {M : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)}
    (h : ∀ i j, Valued.v (M i j) ≤ 1) : Valued.v M.det ≤ 1 := by
  rw [Matrix.det_fin_two]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact mul_le_one' (h 0 0) (h 1 1)
  · rw [map_mul]; exact mul_le_one' (h 0 1) (h 1 0)

private theorem det_snd_apply (X : AdelicGL2 (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) :
    ((Matrix.GeneralLinearGroup.det X : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 v
      = ((finComponent (𝓞 K) K v (glFin (𝓞 K) K X) : GL (Fin 2) (v.adicCompletion K)) :
          Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change ((finAdeleEval (𝓞 K) K v).comp (adeleFin (𝓞 K) K)) (X : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)).det = _
  rw [RingHom.map_det]
  rfl

private theorem det_fst_apply (X : AdelicGL2 (𝓞 K) K) (w : InfinitePlace K) :
    ((Matrix.GeneralLinearGroup.det X : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).1 w
      = ((archComponent K w (glArch (𝓞 K) K X) : GL (Fin 2) w.Completion) :
          Matrix (Fin 2) (Fin 2) w.Completion).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change ((archEval K w).comp (adeleArch (𝓞 K) K)) (X : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)).det = _
  rw [RingHom.map_det]
  rfl

private theorem valued_det_finComponent_eq_one (X : AdelicGL2 (𝓞 K) K)
    (hX : glFin (𝓞 K) K X ∈ finiteIntegralGL2 (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v ((finComponent (𝓞 K) K v (glFin (𝓞 K) K X) : GL (Fin 2) (v.adicCompletion K)) :
        Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det = 1 := by
  set A := finComponent (𝓞 K) K v (glFin (𝓞 K) K X) with hA
  obtain ⟨h1, h2⟩ := mem_finiteIntegralGL2_iff.mp hX
  have ha : Valued.v (A : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det ≤ 1 :=
    valued_det_le_one v fun i j =>
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp (h1 i j v)
  have hb : Valued.v ((A⁻¹ : GL (Fin 2) (v.adicCompletion K)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det
      ≤ 1 := by
    rw [hA, ← map_inv]
    exact valued_det_le_one v fun i j =>
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp (h2 i j v)
  have hab : (A : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det
      * ((A⁻¹ : GL (Fin 2) (v.adicCompletion K)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hprod : Valued.v (A : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det
      * Valued.v ((A⁻¹ : GL (Fin 2) (v.adicCompletion K)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det
        = 1 := by
    rw [← map_mul, hab, map_one]
  refine le_antisymm ha ?_
  calc (1 : WithZero (Multiplicative ℤ))
      = Valued.v (A : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det
          * Valued.v ((A⁻¹ : GL (Fin 2) (v.adicCompletion K)) :
              Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det := hprod.symm
    _ ≤ Valued.v (A : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)).det * 1 := mul_le_mul_right hb _
    _ = _ := mul_one _

private theorem ideleNorm_det_eq_prod_archDetNorm_pow (X : AdelicGL2 (𝓞 K) K)
    (hX : glFin (𝓞 K) K X ∈ finiteIntegralGL2 (𝓞 K) K) :
    ideleNorm K (Matrix.GeneralLinearGroup.det X)
      = ∏ w : InfinitePlace K, archDetNorm w X ^ w.mult := by
  have hS := NumberField.AdeleRing.distribHaarChar_eq_prod_norm_pow_mult_mul_finprod_norm K
    (Matrix.GeneralLinearGroup.det X)
  have hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖((Matrix.GeneralLinearGroup.det X : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 v‖ = 1 := by
    intro v
    rw [det_snd_apply, norm_eq_zpow_of_valued v (m := 0)
      (by rw [valued_det_finComponent_eq_one X hX v, WithZero.exp_zero]), zpow_zero]
  have harch : ∀ w : InfinitePlace K,
      ‖((Matrix.GeneralLinearGroup.det X : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).1 w‖
        = archDetNorm w X := by
    intro w
    rw [det_fst_apply]
    rfl
  unfold ideleNorm
  rw [hS, finprod_eq_one_of_forall_eq_one hfin, mul_one]
  exact Finset.prod_congr rfl fun w _ => by rw [harch w]

end SiegelCovering.SlabGlue

namespace SiegelCovering

namespace WindowSlab

open AutomorphicForm.SiegelCovering.SlabGlue NumberField.AdelicLevel NumberField.AdelicVolume NumberField.TateGlobal
open AutomorphicForm.WindowedSiegel Set

variable {K : Type} [Field K] [NumberField K]

private theorem exists_bounds_ideleNorm_det (T : Finset (AdelicGL2 (𝓞 K) K)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ x ∈ T, ideleNorm K (Matrix.GeneralLinearGroup.det x) ∈ Icc a b := by
  classical
  set N : Finset ℝ :=
    insert (1 : ℝ) (T.image fun x : AdelicGL2 (𝓞 K) K => ideleNorm K (Matrix.GeneralLinearGroup.det x))
  have hNne : N.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hpos : ∀ r ∈ N, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact one_pos
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hr
      exact ideleNorm_pos _
  refine ⟨N.min' hNne, N.max' hNne, hpos _ (N.min'_mem hNne), N.min'_le_max' hNne,
    fun x hx => ?_⟩
  have hmem : ideleNorm K (Matrix.GeneralLinearGroup.det x) ∈ N :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  exact ⟨N.min'_le _ hmem, N.le_max' _ hmem⟩

private theorem prod_pow_mult_pos {d : ℝ} (hd : 0 < d) : 0 < ∏ w : InfinitePlace K, d ^ w.mult :=
  Finset.prod_pos fun _ _ => pow_pos hd _

private theorem prod_pow_mult_lt_prod_pow_mult {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    ∏ w : InfinitePlace K, d₁ ^ w.mult < ∏ w : InfinitePlace K, d₂ ^ w.mult := by
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  exact Finset.prod_lt_prod₀ (fun w _ => pow_pos hd₁ _)
    (fun w _ => (pow_lt_pow_left₀ hd hd₁.le (InfinitePlace.mult_pos (w := w)).ne').le)
    ⟨w₀, Finset.mem_univ w₀, pow_lt_pow_left₀ hd hd₁.le (InfinitePlace.mult_pos (w := w₀)).ne'⟩

private theorem ideleNorm_det_mem_of_mem_centreCutSiegelSetAmple {c u d₁ d₂ κ : ℝ} (hd₁ : 0 < d₁)
    {h : AdelicGL2 (𝓞 K) K} (hh : h ∈ centreCutSiegelSetAmple K c u d₁ d₂ κ) :
    ideleNorm K (Matrix.GeneralLinearGroup.det h) ∈
      Icc (∏ w : InfinitePlace K, d₁ ^ w.mult) (∏ w : InfinitePlace K, d₂ ^ w.mult) := by
  have hint : glFin (𝓞 K) K h ∈ finiteIntegralGL2 (𝓞 K) K := (mem_centreCutSiegelSet_iff.mp hh.1).1
  have hwindow : ∀ v : InfinitePlace K, archDetNorm v h ∈ Icc d₁ d₂ := hh.1.2.2.2
  rw [ideleNorm_det_eq_prod_archDetNorm_pow h hint]
  constructor
  · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg hd₁.le _)
      (fun w _ => pow_le_pow_left₀ hd₁.le (hwindow w).1 _)
  · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (archDetNorm_pos w h).le _)
      (fun w _ => pow_le_pow_left₀ (archDetNorm_pos w h).le (hwindow w).2 _)

end SiegelCovering.WindowSlab

open AutomorphicForm.SiegelCovering.WindowSlab in
private theorem exists_window_subset_slab (K : Type) [Field K] [NumberField K] (c u d₁ d₂ κ : ℝ)
    (T : Finset (AdelicGL2 (𝓞 K) K)) (hd : d₁ < d₂) (hd₁ : 0 < d₁) :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧
      (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ) ⊆
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β} := by
  obtain ⟨a, b, ha, hab, hT⟩ := exists_bounds_ideleNorm_det (K := K) T
  have hP₁ : 0 < ∏ w : InfinitePlace K, d₁ ^ w.mult := prod_pow_mult_pos hd₁
  have hP : ∏ w : InfinitePlace K, d₁ ^ w.mult < ∏ w : InfinitePlace K, d₂ ^ w.mult :=
    prod_pow_mult_lt_prod_pow_mult hd₁ hd
  refine ⟨(∏ w : InfinitePlace K, d₁ ^ w.mult) * a, (∏ w : InfinitePlace K, d₂ ^ w.mult) * b,
    mul_pos hP₁ ha, ?_, ?_⟩
  · calc (∏ w : InfinitePlace K, d₁ ^ w.mult) * a < (∏ w : InfinitePlace K, d₂ ^ w.mult) * a :=
          mul_lt_mul_of_pos_right hP ha
      _ ≤ (∏ w : InfinitePlace K, d₂ ^ w.mult) * b := mul_le_mul_of_nonneg_left hab (hP₁.trans hP).le
  · intro g hg
    simp only [Set.mem_iUnion, Set.mem_image] at hg
    obtain ⟨x, hx, h, hh, rfl⟩ := hg
    have hh' := ideleNorm_det_mem_of_mem_centreCutSiegelSetAmple hd₁ hh
    have hx' := hT x hx
    show NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det (h * x)) ∈ Set.Icc _ _
    rw [map_mul, NumberField.TateGlobal.ideleNorm_mul]
    exact ⟨mul_le_mul hh'.1 hx'.1 ha.le (hP₁.le.trans hh'.1),
      mul_le_mul hh'.2 hx'.2 (NumberField.TateGlobal.ideleNorm_pos _).le (hP₁.trans hP).le⟩

private theorem exists_norm_centralChar_eq_ideleNorm_rpow (K : Type) [Field K] [NumberField K]
    (D : Set (AdelicGL2 (𝓞 K) K)) (Θ' : HeckeEigensystem K ℂ)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) Θ'.toRawCentral R') :
    ∃ s : ℝ, ∀ x : (AdeleRing (𝓞 K) K)ˣ,
      ‖((R'.centralChar ⟨x, Subgroup.mem_top x⟩ : ℂˣ) : ℂ)‖ = NumberField.TateGlobal.ideleNorm K x ^ s := by
  obtain ⟨hclass, -, hcont⟩ :=
    AutomorphicForm.SmoothCuspRealizationAt.isIdeleClassChar_and_admitsModulus_level_and_continuous_of_genuine K D
      (fun v => heckeGen (𝓞 K) K v) (adelicBox K) Θ'.toRawCentral R'
  obtain ⟨σ, hσ⟩ := NumberField.TateGlobal.exists_norm_apply_eq_ideleNorm_rpow K _ hclass (hcont hR')
  exact ⟨σ, fun x => hσ x⟩

private theorem countable_globalPoints_range {K : Type} [Field K] [NumberField K] :
    Countable ↥(globalPoints (𝓞 K) K).range := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable
  have : Countable (Matrix (Fin 2) (Fin 2) K) := inferInstanceAs (Countable (Fin 2 → Fin 2 → K))
  have : Countable (GL (Fin 2) K) := Units.val_injective.countable
  exact (MonoidHom.rangeRestrict_surjective (globalPoints (𝓞 K) K)).countable

attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel in
private theorem lintegral_window_le_mul_lintegral_fundamentalDomain (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ κ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K)) (hκ : 1 ≤ κ) (hc : 0 < c) (hd₁ : 0 < d₁) (α β : ℝ)
    (hW : (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ) ⊆
      {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (S : Set (AdelicGL2 (𝓞 K) K))
    (hSs : S ⊆ {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hS : MeasureTheory.IsFundamentalDomain (globalPoints (𝓞 K) K).range S
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})) :
    ∃ N : ℕ, ∀ f : AdelicGL2 (𝓞 K) K → ℝ≥0∞, Measurable f →
      (∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * g) = f g) →
      ∫⁻ y in ⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ, f y ∂(adelicGLHaar (Fin 2) (𝓞 K) K) ≤
        N * ∫⁻ y in S, f y ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := by
  obtain ⟨N, hN⟩ :=
    AutomorphicForm.exists_forall_ncard_setOf_globalPoints_mul_mem_iUnion_centreCutSiegelSetAmple_le K c u d₁ d₂ κ
      hκ hc hd₁ T
  refine ⟨N, fun f hf hinv => ?_⟩
  have : Countable ↥(globalPoints (𝓞 K) K).range := countable_globalPoints_range
  set W : Set (AdelicGL2 (𝓞 K) K) := ⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ with hWdef
  set slab : Set (AdelicGL2 (𝓞 K) K) :=
    {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β} with hslabdef
  set μ : Measure (AdelicGL2 (𝓞 K) K) := adelicGLHaar (Fin 2) (𝓞 K) K with hμdef
  have hslab : MeasurableSet slab := NumberField.TateGlobal.measurableSet_setOf_ideleNorm_det_mem_Icc K α β
  have hWm : MeasurableSet W := by
    refine MeasurableSet.biUnion T.countable_toSet fun x _ => ?_
    rw [Set.image_mul_right]
    exact (measurableSet_centreCutSiegelSetAmple c u d₁ d₂ κ).preimage (measurable_mul_const _)
  have : SMulInvariantMeasure ↥(globalPoints (𝓞 K) K).range (AdelicGL2 (𝓞 K) K) (μ.restrict slab) :=
    AutomorphicForm.PeterssonSlabPairing.smulInvariantMeasure_slab (F := K) α β
  have hνW : (μ.restrict slab).restrict W = μ.restrict W := by
    rw [Measure.restrict_restrict' hslab, Set.inter_eq_left.mpr hW]
  have hνS : (μ.restrict slab).restrict S = μ.restrict S := by
    rw [Measure.restrict_restrict' hslab, Set.inter_eq_left.mpr hSs]
  have hfg : ∀ (g : ↥(globalPoints (𝓞 K) K).range) (y : AdelicGL2 (𝓞 K) K), f (g⁻¹ • y) = f y := fun g y => by
    obtain ⟨γ, hγ⟩ := MonoidHom.mem_range.mp (g⁻¹).2
    rw [Subgroup.smul_def, smul_eq_mul, ← hγ]
    exact hinv γ y
  have hcount : ∀ y : AdelicGL2 (𝓞 K) K, ({g : ↥(globalPoints (𝓞 K) K).range | y ∈ g • W}).encard ≤ (N : ℕ∞) := by
    intro y
    obtain ⟨hfin, hcard⟩ := hN y
    calc ({g : ↥(globalPoints (𝓞 K) K).range | y ∈ g • W}).encard
        ≤ ((fun γ : GL (Fin 2) K =>
              (⟨globalPoints (𝓞 K) K γ, MonoidHom.mem_range.mpr ⟨γ, rfl⟩⟩ : ↥(globalPoints (𝓞 K) K).range)⁻¹) ''
            {γ : GL (Fin 2) K | globalPoints (𝓞 K) K γ * y ∈ W}).encard := by
          refine Set.encard_le_encard fun g hg => ?_
          obtain ⟨γ, hγ⟩ := MonoidHom.mem_range.mp (g⁻¹).2
          refine ⟨γ, ?_, ?_⟩
          · have hg' := Set.mem_smul_set_iff_inv_smul_mem.mp hg
            rw [Subgroup.smul_def, smul_eq_mul, ← hγ] at hg'
            exact hg'
          · have hg'' : (⟨globalPoints (𝓞 K) K γ, MonoidHom.mem_range.mpr ⟨γ, rfl⟩⟩ :
                ↥(globalPoints (𝓞 K) K).range) = g⁻¹ := Subtype.ext hγ
            show (⟨globalPoints (𝓞 K) K γ, MonoidHom.mem_range.mpr ⟨γ, rfl⟩⟩ :
                ↥(globalPoints (𝓞 K) K).range)⁻¹ = g
            rw [hg'', inv_inv]
      _ ≤ ({γ : GL (Fin 2) K | globalPoints (𝓞 K) K γ * y ∈ W}).encard := Set.encard_image_le _ _
      _ = (({γ : GL (Fin 2) K | globalPoints (𝓞 K) K γ * y ∈ W}).ncard : ℕ∞) := hfin.cast_ncard_eq.symm
      _ ≤ (N : ℕ∞) := by exact_mod_cast hcard
  calc ∫⁻ y in W, f y ∂μ = ∫⁻ y in W, f y ∂(μ.restrict slab) := by rw [hνW]
    _ = ∑' g : ↥(globalPoints (𝓞 K) K).range, ∫⁻ y in g • W ∩ S, f (g⁻¹ • y) ∂(μ.restrict slab) :=
        hS.setLIntegral_eq_tsum' f W
    _ = ∑' g : ↥(globalPoints (𝓞 K) K).range, ∫⁻ y in S, (g • W).indicator f y ∂(μ.restrict slab) := by
        refine tsum_congr fun g => ?_
        simp_rw [hfg g]
        rw [lintegral_indicator (hWm.const_smul g), Measure.restrict_restrict (hWm.const_smul g)]
    _ = ∫⁻ y in S, ∑' g : ↥(globalPoints (𝓞 K) K).range, (g • W).indicator f y ∂(μ.restrict slab) :=
        (lintegral_tsum fun g => (hf.indicator (hWm.const_smul g)).aemeasurable).symm
    _ ≤ ∫⁻ y in S, (N : ℝ≥0∞) * f y ∂(μ.restrict slab) := by
        refine lintegral_mono fun y => ?_
        have h1 : ∀ g : ↥(globalPoints (𝓞 K) K).range,
            (g • W).indicator f y = ({g : ↥(globalPoints (𝓞 K) K).range | y ∈ g • W}).indicator (fun _ => f y) g := by
          intro g
          by_cases hg : y ∈ g • W <;> simp [Set.indicator, hg]
        simp_rw [h1]
        rw [← tsum_subtype, ENNReal.tsum_set_const]
        refine mul_le_mul_left ?_ _
        have h2 := ENat.toENNReal_le.mpr (hcount y)
        simpa using h2
    _ = N * ∫⁻ y in S, f y ∂(μ.restrict slab) := lintegral_const_mul _ hf
    _ = N * ∫⁻ y in S, f y ∂μ := by rw [hνS]

theorem exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample
    (K : Type) [Field K] [NumberField K] (c u d₁ d₂ κ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hd : d₁ < d₂)
    (hκ : 1 ≤ κ)
    (hc : 0 < c)
    (hd₁ : 0 < d₁)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ))
    (Θ Θ' : HeckeEigensystem K ℂ)
    (hΘ : Θ.AgreesAwayFromFinite Θ')
    (R : SmoothCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral)
    (hR : IsGenuineCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ.toRawCentral R)
    (R' : SmoothCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral)
    (hR' : IsGenuineCuspRealizationAt K
      (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v) (adelicBox K))
      Θ'.toRawCentral R') :
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (s : Finset (AdelicGL2 (𝓞 K) K)) (l : AdelicGL2 (𝓞 K) K → ℂ),
        ∫⁻ y in ⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ,
            (‖R'.toFun y - ∑ h ∈ s, l h * R.toFun (y * h)‖₊ : ℝ≥0∞) ^ 2
              ∂(adelicGLHaar (Fin 2) (𝓞 K) K) < ε := by
  obtain ⟨α, β, hα, hαβ, hW⟩ := exists_window_subset_slab K c u d₁ d₂ κ T hd hd₁
  obtain ⟨S, hSs, hS⟩ := AutomorphicForm.exists_isFundamentalDomain_globalPoints_range_restrict_ideleNorm_det_Icc K α β
  obtain ⟨N, hN⟩ := lintegral_window_le_mul_lintegral_fundamentalDomain K c u d₁ d₂ κ T hκ hc hd₁ α β hW S hSs hS
  have hcovN :=
    AutomorphicForm.exists_finset_central_slab_covering_of_coversModCentre_centreCutSiegelSetAmple K c u d₁ d₂ κ T hd
      hcov
  obtain ⟨s, hs⟩ := exists_norm_centralChar_eq_ideleNorm_rpow K _ Θ' R' hR'
  have hq := exists_sum_translate_peterssonIntegral_sub_lt K _ hcovN Θ Θ' hΘ R hR R' hR' s hs α β hα hαβ S hSs hS
  have : (adelicGLHaar (Fin 2) (𝓞 K) K).IsMulRightInvariant :=
    NumberField.AdelicHaar.isMulRightInvariant_adelicGLHaar K
  obtain ⟨hRΓ, hRZ, hRD⟩ := CompactSlabComparison.realization_laws R
  obtain ⟨hR'Γ, hR'Z, hR'D⟩ := CompactSlabComparison.realization_laws R'
  have hRc : Continuous R.toFun := hR
  have hR'c : Continuous R'.toFun := hR'
  have hcovS : ∀ a b : ℝ, 0 < a → ∃ M : Finset (AdeleRing (𝓞 K) K)ˣ,
      CompactSlabComparison.IsCoveredBy (⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ) M
        (CompactSlabComparison.detSlab K a b) := by
    intro a b ha
    obtain ⟨M, hM⟩ := hcovN a b ha
    exact ⟨M, CompactSlabComparison.isCoveredBy_detSlab_of_forall hM⟩
  have hgenR : ∀ h : AdelicGL2 (𝓞 K) K,
      MemLp (fun z => R.toFun (z * h)) 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    fun h => CompactSlabComparison.memLp_translate_of_cover hα hRc hRD hRΓ hRZ hS hSs hcovS h
  have hR'S : MemLp R'.toFun 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) := by
    have h := CompactSlabComparison.memLp_translate_of_cover hα hR'c hR'D hR'Γ hR'Z hS hSs hcovS 1
    simpa only [mul_one] using h
  intro ε hε
  set C : ℝ≥0∞ := (N : ℝ≥0∞) * ENNReal.ofReal (max (α ^ s) (β ^ s)) with hCdef
  have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top
  set ε₀ : ℝ≥0∞ := min ε 1 with hε₀def
  have hε₀pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀top : ε₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  have hε₀real : 0 < ε₀.toReal := ENNReal.toReal_pos hε₀pos.ne' hε₀top
  have hC1 : 0 < C.toReal + 1 := by positivity
  obtain ⟨t, l, hpair⟩ := hq (ε₀.toReal / (2 * (C.toReal + 1))) (by positivity)
  refine ⟨t, l, ?_⟩
  set Φ : AdelicGL2 (𝓞 K) K → ℂ := fun z => R'.toFun z - ∑ h ∈ t, l h * R.toFun (z * h) with hΦdef
  have hsum_mem : (fun z => ∑ h ∈ t, l h * R.toFun (z * h)) ∈ translateSpan K R.toFun := by
    rw [CompactSlabComparison.mem_translateSpan_iff]
    have hmem : (∑ h ∈ t, l h • fun z => R.toFun (z * h)) ∈
        Submodule.span ℂ (Set.range fun h : AdelicGL2 (𝓞 K) K => fun z => R.toFun (z * h)) :=
      Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ (l h) (Submodule.subset_span ⟨h, rfl⟩)
    convert hmem using 1
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hΦS : MemLp Φ 2 ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict S) :=
    hR'S.sub (CompactSlabComparison.memLp_of_mem_translateSpan hgenR hsum_mem)
  have hΦc : Continuous Φ := by
    refine hR'c.sub (continuous_finsetSum _ fun h _ => continuous_const.mul (hRc.comp (continuous_mul_const h)))
  have hΦinv : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K),
      ((‖Φ (globalPoints (𝓞 K) K γ * g)‖₊ : ℝ≥0∞) ^ 2) = (‖Φ g‖₊ : ℝ≥0∞) ^ 2 := by
    intro γ g
    simp only [hΦdef, mul_assoc, hRΓ, hR'Γ]
  have hΦmeas : Measurable fun y => (‖Φ y‖₊ : ℝ≥0∞) ^ 2 :=
    (hΦc.measurable.nnnorm.coe_nnreal_ennreal).pow_const 2
  have hslab := CompactSlabComparison.lintegral_enorm_sq_le_of_memLp hα hSs s hΦS
  simp only [enorm_eq_nnnorm] at hslab
  have hpair' : ENNReal.ofReal ‖peterssonIntegral K s S Φ Φ‖ ≤ ENNReal.ofReal (ε₀.toReal / (2 * (C.toReal + 1))) :=
    ENNReal.ofReal_le_ofReal hpair.le
  have hmain : ∫⁻ y in ⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ, (‖Φ y‖₊ : ℝ≥0∞) ^ 2
      ∂(adelicGLHaar (Fin 2) (𝓞 K) K) ≤ C * ENNReal.ofReal (ε₀.toReal / (2 * (C.toReal + 1))) := by
    calc ∫⁻ y in ⋃ x ∈ T, (· * x) '' centreCutSiegelSetAmple K c u d₁ d₂ κ, (‖Φ y‖₊ : ℝ≥0∞) ^ 2
          ∂(adelicGLHaar (Fin 2) (𝓞 K) K)
        ≤ N * ∫⁻ y in S, (‖Φ y‖₊ : ℝ≥0∞) ^ 2 ∂(adelicGLHaar (Fin 2) (𝓞 K) K) := hN _ hΦmeas hΦinv
      _ ≤ N * (ENNReal.ofReal (max (α ^ s) (β ^ s)) * ENNReal.ofReal ‖peterssonIntegral K s S Φ Φ‖) :=
          mul_le_mul_right hslab _
      _ = C * ENNReal.ofReal ‖peterssonIntegral K s S Φ Φ‖ := by rw [hCdef, mul_assoc]
      _ ≤ C * ENNReal.ofReal (ε₀.toReal / (2 * (C.toReal + 1))) := mul_le_mul_right hpair' _
  have hsmall : C * ENNReal.ofReal (ε₀.toReal / (2 * (C.toReal + 1))) < ε₀ := by
    have hC0 : (0 : ℝ) ≤ C.toReal := ENNReal.toReal_nonneg
    have hlt : C.toReal * (ε₀.toReal / (2 * (C.toReal + 1))) < ε₀.toReal := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hC0 hε₀real.le, hε₀real]
    calc C * ENNReal.ofReal (ε₀.toReal / (2 * (C.toReal + 1)))
        = ENNReal.ofReal (C.toReal * (ε₀.toReal / (2 * (C.toReal + 1)))) := by
          rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_toReal hCtop]
      _ < ENNReal.ofReal ε₀.toReal := (ENNReal.ofReal_lt_ofReal_iff hε₀real).2 hlt
      _ = ε₀ := ENNReal.ofReal_toReal hε₀top
  exact lt_of_le_of_lt hmain (hsmall.trans_le (min_le_left ε 1))

end AutomorphicForm