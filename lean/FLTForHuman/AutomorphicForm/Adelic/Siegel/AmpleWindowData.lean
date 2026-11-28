/-
The ample window's local data: match vectors, adapted vectors, exceptional places, and the cut shape.

`IsMatchVector` records that a function matches a character vector `ψ`, a central character `ω` and a pair `a b` of local values; the block builds the vocabulary (production pins, the translate span, the smoothing kernels, the exceptional finite set) and the transport lemmas that move a match vector along multiplication, subtraction and level change.

## The seam

This module is the home of the vocabulary the later modules of the row import: the
declarations below are public and stated exactly as the pin states them, so a later
module imports them instead of re-proving them.  The module's own private development is
the order's work: it covers the whole pin range 1108–3011, with every pin proof
transcribed and no unfinished proof.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/S_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean>

spec-pin: Theorems/Thm_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean
-/
import FLTForHuman.AutomorphicForm.Adelic.Basic
import FLTForHuman.AutomorphicForm.Adelic.AddCharLocalComponents
import FLTForHuman.NumberTheory.AdelicFourier.SchwartzClosure
import FLTForHuman.NumberTheory.AdelicFourier.SchwartzInversion
import FLTForHuman.AutomorphicForm.Adelic.MaximalCompactFactors
import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
import FLTForHuman.AutomorphicForm.Adelic.PeterssonSlabPairing
import FLTForHuman.AutomorphicForm.Adelic.RightConvRegularity
import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCovering
import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCoveringTheorems
import FLTForHuman.AutomorphicForm.Adelic.TestFnTop
import FLTForHuman.NumberTheory.AdelicHaar.MulRightInvariant
import FLTForHuman.AutomorphicForm.Adelic.HeckeCosetSeam
import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
import FLTForHuman.RepTheory.LocalLanglands.UnramifiedWhittaker
import FLTForHuman.NumberTheory.AdelicDock.LocalEmbedding
import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
import FLTForHuman.RepTheory.LocalLanglands.PadicHeckeCosetSystem

set_option autoImplicit false
-- the row's statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix Filter Topology
open NumberField.AdelicHaar
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open FundamentalDomainSlab AdelicDock HeckeIntegralSeam UnramifiedWhittaker
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors

noncomputable section

namespace AutomorphicForm

open NumberField MeasureTheory

open AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering

open AutomorphicForm AutomorphicForm.SmoothCusp IsDedekindDomain LocalGL2 AdelicDock Filter Topology

attribute [local instance] NumberField.AdelicHaar.glBorel

variable (K : Type) [Field K] [NumberField K]

abbrev pinsOf (D : Set (AdelicGL2 (𝓞 K) K)) :=
  productionPinsOf K D (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K)
    (fun v => heckeGen (𝓞 K) K v) (adelicBox K)

abbrev levelGroup (N : Ideal (𝓞 K)) : Subgroup (AdelicGL2 (𝓞 K) K) :=
  levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K

def translateSpan (f : AdelicGL2 (𝓞 K) K → ℂ) : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) :=
  Submodule.span ℂ (Set.range fun h : AdelicGL2 (𝓞 K) K => fun z => f (z * h))

theorem exists_finset_of_mem_translateSpan (f : AdelicGL2 (𝓞 K) K → ℂ)
    {u : AdelicGL2 (𝓞 K) K → ℂ} (hu : u ∈ translateSpan K f) :
    ∃ (t : Finset (AdelicGL2 (𝓞 K) K)) (l : AdelicGL2 (𝓞 K) K → ℂ),
      ∀ z, u z = ∑ h ∈ t, l h * f (z * h) := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hu
  refine ⟨c.support, fun h => c h, fun z => ?_⟩
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The archimedean unipotent attached to a mixed-space element (the pin's `archUnipotent`). -/
private def archUnipotent (z : mixedEmbedding.mixedSpace K) : AdelicGL2 (𝓞 K) K :=
  unipotentGL2 (R := AdeleRing (𝓞 K) K) ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z, 0)

def IsSmoothingKernel (N : Ideal (𝓞 K)) (U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)))
    (F : AdelicGL2 (𝓞 K) K → ℂ) : Prop :=
  IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))) ∧
    IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))) ∧ U ≤ finiteLevelOne (𝓞 K) K N ∧
    ∃ fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ, IsArchTestFactor K fa ∧
      ∀ y : AdelicGL2 (𝓞 K) K, F y = fa (glArch (𝓞 K) K y) * (if glFin (𝓞 K) K y ∈ U then 1 else 0)

def SlabBounded (φ : AdelicGL2 (𝓞 K) K → ℂ) : Prop :=
  ∀ a b : ℝ, 0 < a → ∃ M : ℝ, ∀ g : AdelicGL2 (𝓞 K) K,
    NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b → ‖φ g‖ ≤ M

def IsArchRegular (φ : AdelicGL2 (𝓞 K) K → ℂ) : Prop :=
  ∀ g : AdelicGL2 (𝓞 K) K,
    ContDiff ℝ (Module.finrank ℚ K + 1) (fun z : mixedEmbedding.mixedSpace K => φ (archUnipotent K z * g))

noncomputable def heckePi (v : HeightOneSpectrum (𝓞 K)) : v.adicCompletionIntegers K :=
  Classical.choose (HeckeIntegralSeam.exists_isHeckeCosetSystem_localRep_heckeGen K v)

theorem heckePi_ne_zero (v : HeightOneSpectrum (𝓞 K)) :
    algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (heckePi K v) ≠ 0 :=
  Classical.choose (Classical.choose_spec (HeckeIntegralSeam.exists_isHeckeCosetSystem_localRep_heckeGen K v))

theorem heckePi_spec (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v (heckePi K v : v.adicCompletion K) = WithZero.exp (-1 : ℤ) ∧
    finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (diagPi (heckePi K v) (heckePi_ne_zero K v))) = heckeGen (𝓞 K) K v ∧
    ∃ sec : 𝓞 K ⧸ v.asIdeal → 𝓞 K,
      (∀ c : 𝓞 K ⧸ v.asIdeal, Ideal.Quotient.mk v.asIdeal (sec c) = c) ∧
      ∀ M : Ideal (𝓞 K), ¬ v.asIdeal ∣ M →
        HeckeIntegralSeam.IsHeckeCosetSystem (levelOne (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K) (heckeGen (𝓞 K) K v)
          (fun i : Option (𝓞 K ⧸ v.asIdeal) => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v
            (i.elim (localRepInf (heckePi K v) (heckePi_ne_zero K v)) (fun c => localRepSome (heckePi K v)
              (heckePi_ne_zero K v) (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (sec c)))))) :=
  Classical.choose_spec
    (Classical.choose_spec (HeckeIntegralSeam.exists_isHeckeCosetSystem_localRep_heckeGen K v))

noncomputable def heckeSec (v : HeightOneSpectrum (𝓞 K)) : 𝓞 K ⧸ v.asIdeal → 𝓞 K :=
  Classical.choose (heckePi_spec K v).2.2

theorem heckeSec_spec (v : HeightOneSpectrum (𝓞 K)) :
    (∀ c : 𝓞 K ⧸ v.asIdeal, Ideal.Quotient.mk v.asIdeal (heckeSec K v c) = c) ∧
    ∀ M : Ideal (𝓞 K), ¬ v.asIdeal ∣ M →
      HeckeIntegralSeam.IsHeckeCosetSystem (levelOne (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K) (heckeGen (𝓞 K) K v)
        (fun i : Option (𝓞 K ⧸ v.asIdeal) => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v
          (i.elim (localRepInf (heckePi K v) (heckePi_ne_zero K v)) (fun c => localRepSome (heckePi K v)
            (heckePi_ne_zero K v) (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (heckeSec K v c)))))) :=
  Classical.choose_spec (heckePi_spec K v).2.2

structure IsMatchVector (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (a b : HeightOneSpectrum (𝓞 K) → ℂ) (φ : AdelicGL2 (𝓞 K) K → ℂ) : Prop where
  left_invariant : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ (globalPoints (𝓞 K) K γ * g) = φ g
  continuous : Continuous φ
  off_exc_invariant : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc →
    ∀ k : GL (Fin 2) (v.adicCompletion K), finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v k) ∈ levelGroup K N →
      ∀ g : AdelicGL2 (𝓞 K) K, φ (g * finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v k)) = φ g
  central : ∀ (x : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
    φ (centralScalar (𝓞 K) K x * g) = ω x * φ g
  integrable : ∀ (α : K) (g : AdelicGL2 (𝓞 K) K), WhittakerCoefficientIntegrable K (pinsOf K D) ψ φ α g
  cusp : @IsCuspidalFn _ (pinsOf K D).nS _ _ (pinsOf K D).ν unipotentGL2 φ
  hecke : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ∀ g : AdelicGL2 (𝓞 K) K,
    (finsum fun c : 𝓞 K ⧸ v.asIdeal => whittakerCoefficient K (pinsOf K D) ψ φ 1
        (g * UnramifiedWhittaker.placeEmbed K v (UnramifiedWhittaker.repSome
          (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (heckePi K v)) (heckePi_ne_zero K v)
          (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
            (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (heckeSec K v c)))))) +
      whittakerCoefficient K (pinsOf K D) ψ φ 1
        (g * UnramifiedWhittaker.placeEmbed K v (UnramifiedWhittaker.repInf
          (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (heckePi K v)) (heckePi_ne_zero K v))) =
    a v * whittakerCoefficient K (pinsOf K D) ψ φ 1 g
  central_hecke : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc →
    ∀ (ϖ : v.adicCompletionIntegers K)
      (hϖ0 : algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ ≠ 0),
      finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (diagPi ϖ hϖ0)) = heckeGen (𝓞 K) K v →
      ∀ g : AdelicGL2 (𝓞 K) K,
        whittakerCoefficient K (pinsOf K D) ψ φ 1
            (g * UnramifiedWhittaker.placeEmbed K v (UnramifiedWhittaker.scalarPi
              (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ) hϖ0)) =
          b v * whittakerCoefficient K (pinsOf K D) ψ φ 1 g

def goodSpan (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (a b : HeightOneSpectrum (𝓞 K) → ℂ) (f : AdelicGL2 (𝓞 K) K → ℂ) : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) :=
  Submodule.span ℂ {y | (∃ h : AdelicGL2 (𝓞 K) K, y = fun z => f (z * h)) ∧ IsMatchVector K D ψ ω N exc a b y}

theorem goodSpan_le_translateSpan (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (a b : HeightOneSpectrum (𝓞 K) → ℂ) (f : AdelicGL2 (𝓞 K) K → ℂ) :
    goodSpan K D ψ ω N exc a b f ≤ translateSpan K f :=
  Submodule.span_mono fun y hy => by obtain ⟨⟨h, rfl⟩, -⟩ := hy; exact ⟨h, rfl⟩

def excPlaces (exc : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup (AdelicGL2 (𝓞 K) K) :=
  Subgroup.closure {y | ∃ v ∈ exc, ∃ k : GL (Fin 2) (v.adicCompletion K),
    y = finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v k)}

def AdaptedElem (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K))) (y : AdelicGL2 (𝓞 K) K) : Prop :=
  ∃ z ∈ excPlaces K exc, glFin (𝓞 K) K (z⁻¹ * y) ∈ finiteLevelOne (𝓞 K) K N

def Adapted (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K))) (x : AdeleRing (𝓞 K) K) : Prop :=
  AdaptedElem K N exc (unipotentGL2 (R := AdeleRing (𝓞 K) K) x)

def StandardOutside (exc : Finset (HeightOneSpectrum (𝓞 K))) (f : AdeleRing (𝓞 K) K → ℂ) : Prop :=
  f ∈ NumberField.AdelicFourier.schwartzBruhat K ∧
    (∀ x : AdeleRing (𝓞 K) K, f x ≠ 0 → x ∈ NumberField.TateGlobal.integralOutside exc) ∧
    ∀ x y : AdeleRing (𝓞 K) K, x.1 = y.1 →
      (∀ v ∈ exc, (x.2 : FiniteAdeleRing (𝓞 K) K) v = (y.2 : FiniteAdeleRing (𝓞 K) K) v) →
        x ∈ NumberField.TateGlobal.integralOutside exc → y ∈ NumberField.TateGlobal.integralOutside exc → f x = f y

def archTorus (z : mixedEmbedding.mixedSpace K) : AdelicGL2 (𝓞 K) K :=
  if h : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z) then
    diagOne (MulEquiv.prodUnits.symm (h.unit, (1 : (FiniteAdeleRing (𝓞 K) K)ˣ)))
  else 1

def archUnits : Set (mixedEmbedding.mixedSpace K) :=
  {z | IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z)}

def ArchTorusSmooth (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (φ : AdelicGL2 (𝓞 K) K → ℂ) (g₀ : AdelicGL2 (𝓞 K) K) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun z : mixedEmbedding.mixedSpace K =>
    whittakerCoefficient K (pinsOf K D) ψ φ 1 (archTorus K z * g₀)) (archUnits K)

variable {K}

theorem isMatchVector_congr_omega {D : Set (AdelicGL2 (𝓞 K) K)} {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
    {ω ω' : (AdeleRing (𝓞 K) K)ˣ → ℂ} (hω : ω = ω') {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))}
    {a b : HeightOneSpectrum (𝓞 K) → ℂ} {φ : AdelicGL2 (𝓞 K) K → ℂ} (h : IsMatchVector K D ψ ω N exc a b φ) :
    IsMatchVector K D ψ ω' N exc a b φ := by
  subst hω; exact h

variable (K)

variable {K}

theorem commute_placeEmbed {v : HeightOneSpectrum (𝓞 K)} {x : AdelicGL2 (𝓞 K) K}
    (hx : finComponent (𝓞 K) K v (glFin (𝓞 K) K x) = 1) (k : GL (Fin 2) (v.adicCompletion K)) :
    x * placeEmbed K v k = placeEmbed K v k * x := by
  apply adelicGL2_ext
  · simp only [map_mul, placeEmbed, MonoidHom.coe_comp, Function.comp_apply, glArch_finEmbed, mul_one, one_mul]
  · intro w
    simp only [map_mul, placeEmbed, MonoidHom.coe_comp, Function.comp_apply, glFin_finEmbed]
    by_cases hw : w = v
    · subst hw
      rw [finComponent_localEmbed_self, hx, one_mul, mul_one]
    · rw [finComponent_localEmbed_of_ne (𝓞 K) K v k hw, mul_one, one_mul]

private noncomputable def vPart (v : HeightOneSpectrum (𝓞 K)) (y : AdelicGL2 (𝓞 K) K) : AdelicGL2 (𝓞 K) K :=
  placeEmbed K v (finComponent (𝓞 K) K v (glFin (𝓞 K) K y))

private noncomputable def awayPart (v : HeightOneSpectrum (𝓞 K)) (y : AdelicGL2 (𝓞 K) K) :
    AdelicGL2 (𝓞 K) K :=
  y * (vPart v y)⁻¹

private theorem awayPart_mul_vPart (v : HeightOneSpectrum (𝓞 K)) (y : AdelicGL2 (𝓞 K) K) :
    awayPart v y * vPart v y = y := by
  simp [awayPart]

private theorem finComponent_awayPart (v : HeightOneSpectrum (𝓞 K)) (y : AdelicGL2 (𝓞 K) K) :
    finComponent (𝓞 K) K v (glFin (𝓞 K) K (awayPart v y)) = 1 := by
  simp only [awayPart, vPart, placeEmbed, MonoidHom.coe_comp, Function.comp_apply, map_mul, map_inv, glFin_finEmbed,
    finComponent_localEmbed_self, mul_inv_cancel]

private theorem awayPart_mul_placeEmbed (v : HeightOneSpectrum (𝓞 K)) (y : AdelicGL2 (𝓞 K) K)
    (k : GL (Fin 2) (v.adicCompletion K)) : awayPart v y * placeEmbed K v k = placeEmbed K v k * awayPart v y :=
  commute_placeEmbed (finComponent_awayPart v y) k

private theorem vPart_mem_levelGroup {N : Ideal (𝓞 K)} {y : AdelicGL2 (𝓞 K) K}
    (hy : glFin (𝓞 K) K y ∈ finiteLevelOne (𝓞 K) K N) (v : HeightOneSpectrum (𝓞 K)) :
    vPart v y ∈ levelGroup K N := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [vPart, placeEmbed, MonoidHom.coe_comp, Function.comp_apply, finEmbed_mem_levelOne_iff,
      localEmbed_mem_finiteLevelOne_iff, mem_localLevelOne_iff]
    obtain ⟨h₁, h₂⟩ := (mem_finiteLevelOne_iff.mp hy)
    constructor
    · exact ⟨fun i j => h₁.integral i j v, h₁.lowerLeft v, h₁.lowerRight v⟩
    · rw [← map_inv]
      exact ⟨fun i j => h₂.integral i j v, h₂.lowerLeft v, h₂.lowerRight v⟩
  · rw [mem_finiteAdelicGL2Subgroup_iff, vPart, placeEmbed, MonoidHom.coe_comp, Function.comp_apply, glArch_finEmbed]

variable {D : Set (AdelicGL2 (𝓞 K) K)} {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}

theorem whittakerCoefficient_translate (φ : AdelicGL2 (𝓞 K) K → ℂ) (y : AdelicGL2 (𝓞 K) K) (α : K)
    (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ (fun z => φ (z * y)) α g =
      whittakerCoefficient K (pinsOf K D) ψ φ α (g * y) := by
  simp only [whittakerCoefficient, mul_assoc]

variable {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ} {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))}
  {a b : HeightOneSpectrum (𝓞 K) → ℂ}

theorem invariant_placeEmbed {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ ω N exc a b φ) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ exc)
    {k : GL (Fin 2) (v.adicCompletion K)} (hk : placeEmbed K v k ∈ levelGroup K N)
    (g : AdelicGL2 (𝓞 K) K) : φ (g * placeEmbed K v k) = φ g :=
  hφ.off_exc_invariant v hv k hk g

private theorem invariant_vPart {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ ω N exc a b φ) {y : AdelicGL2 (𝓞 K) K}
    (hy : glFin (𝓞 K) K y ∈ finiteLevelOne (𝓞 K) K N) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ exc)
    (g : AdelicGL2 (𝓞 K) K) : φ (g * vPart v y) = φ g :=
  invariant_placeEmbed hφ hv (vPart_mem_levelGroup hy v) g

private theorem whittakerCoefficient_congr₀ {φ : AdelicGL2 (𝓞 K) K → ℂ} {p q : AdelicGL2 (𝓞 K) K}
    (h : ∀ g : AdelicGL2 (𝓞 K) K, φ (g * p) = φ (g * q)) (α : K) (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ φ α (g * p) = whittakerCoefficient K (pinsOf K D) ψ φ α (g * q) := by
  simp only [whittakerCoefficient]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [← mul_assoc, h]

private theorem whittakerCoefficient_congr₂ {φ : AdelicGL2 (𝓞 K) K → ℂ} {p p' q q' : AdelicGL2 (𝓞 K) K}
    (h : ∀ g : AdelicGL2 (𝓞 K) K, φ (g * p * p') = φ (g * q * q')) (α : K) (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ φ α (g * p * p') =
      whittakerCoefficient K (pinsOf K D) ψ φ α (g * q * q') := by
  simp only [whittakerCoefficient]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx := h (unipotentGL2 x * g)
  simp only [mul_assoc] at hx ⊢
  rw [hx]

private theorem isMatchVector_mul_right_of_forall_exists {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ ω N exc a b φ) (y : AdelicGL2 (𝓞 K) K)
    (H : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ∃ A : AdelicGL2 (𝓞 K) K,
      (∀ g : AdelicGL2 (𝓞 K) K, φ (g * y) = φ (g * A)) ∧
        ∀ (r : GL (Fin 2) (v.adicCompletion K)) (g : AdelicGL2 (𝓞 K) K),
          φ (g * placeEmbed K v r * y) = φ (g * A * placeEmbed K v r)) :
    IsMatchVector K D ψ ω N exc a b (fun z => φ (z * y)) where
  left_invariant γ g := by
    show φ (globalPoints (𝓞 K) K γ * g * y) = φ (g * y)
    rw [mul_assoc]; exact hφ.left_invariant γ (g * y)
  continuous := hφ.continuous.comp (continuous_mul_const y)
  off_exc_invariant v hv k hk g := by
    obtain ⟨A, hA₀, hA⟩ := H v hv
    show φ (g * placeEmbed K v k * y) = φ (g * y)
    rw [hA k g, hA₀ g]
    exact hφ.off_exc_invariant v hv k hk (g * A)
  central x g := by
    show φ (centralScalar (𝓞 K) K x * g * y) = ω x * φ (g * y)
    rw [mul_assoc]; exact hφ.central x (g * y)
  integrable α g := by
    have h := hφ.integrable α (g * y)
    simpa only [WhittakerCoefficientIntegrable, mul_assoc] using h
  cusp g := by
    have h := hφ.cusp (g * y)
    simpa only [constantTerm, constantTermIntegrand, mul_assoc] using h
  hecke v hv g := by
    obtain ⟨A, hA₀, hA⟩ := H v hv
    simp only [whittakerCoefficient_translate (D := D) (ψ := ψ)]
    have key : ∀ r : GL (Fin 2) (v.adicCompletion K),
        whittakerCoefficient K (pinsOf K D) ψ φ 1 (g * placeEmbed K v r * y) =
          whittakerCoefficient K (pinsOf K D) ψ φ 1 (g * A * placeEmbed K v r) :=
      fun r => whittakerCoefficient_congr₂ (fun h => hA r h) 1 g
    rw [whittakerCoefficient_congr₀ hA₀ 1 g]
    simp only [key]
    exact hφ.hecke v hv (g * A)
  central_hecke v hv ϖ hϖ0 hgen g := by
    obtain ⟨A, hA₀, hA⟩ := H v hv
    simp only [whittakerCoefficient_translate (D := D) (ψ := ψ)]
    rw [whittakerCoefficient_congr₀ hA₀ 1 g, whittakerCoefficient_congr₂ (fun h => hA _ h) 1 g]
    exact hφ.central_hecke v hv ϖ hϖ0 hgen (g * A)

variable {D : Set (AdelicGL2 (𝓞 K) K)} {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
  {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ} {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))}
  {a b : HeightOneSpectrum (𝓞 K) → ℂ}

variable {D : Set (AdelicGL2 (𝓞 K) K)} {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
  {ω : (AdeleRing (𝓞 K) K)ˣ → ℂ} {N : Ideal (𝓞 K)} {exc : Finset (HeightOneSpectrum (𝓞 K))}
  {a b : HeightOneSpectrum (𝓞 K) → ℂ}

private def excGenerators (exc : Finset (HeightOneSpectrum (𝓞 K))) : Set (AdelicGL2 (𝓞 K) K) :=
  {y | ∃ v ∈ exc, ∃ k : GL (Fin 2) (v.adicCompletion K), y = finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v k)}

private theorem excPlaces_eq_closure (exc : Finset (HeightOneSpectrum (𝓞 K))) :
    excPlaces K exc = Subgroup.closure (excGenerators exc) := rfl

private theorem inv_mem_excGenerators {exc : Finset (HeightOneSpectrum (𝓞 K))} {h : AdelicGL2 (𝓞 K) K}
    (hh : h ∈ excGenerators exc) : h⁻¹ ∈ excGenerators exc := by
  obtain ⟨v, hv, k, rfl⟩ := hh
  exact ⟨v, hv, k⁻¹, by simp only [map_inv]⟩

private theorem isMatchVector_mul_right_of_mem_excGenerators {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ ω N exc a b φ) {h : AdelicGL2 (𝓞 K) K} (hh : h ∈ excGenerators exc) :
    IsMatchVector K D ψ ω N exc a b (fun z => φ (z * h)) := by
  obtain ⟨v₀, hv₀, k, rfl⟩ := hh
  refine isMatchVector_mul_right_of_forall_exists hφ _ fun v hv => ⟨_, fun _ => rfl, fun r g => ?_⟩
  have hne : v ≠ v₀ := fun hvv => hv (hvv ▸ hv₀)
  have hcomp :
      finComponent (𝓞 K) K v (glFin (𝓞 K) K (finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v₀ k))) = 1 := by
    rw [glFin_finEmbed, finComponent_localEmbed_of_ne (𝓞 K) K v₀ k hne]
  rw [mul_assoc, ← commute_placeEmbed hcomp r, ← mul_assoc]

private theorem excPlaces_translation {y : AdelicGL2 (𝓞 K) K} (hy : y ∈ excPlaces K exc) :
    ∀ φ : AdelicGL2 (𝓞 K) K → ℂ, IsMatchVector K D ψ ω N exc a b φ →
      IsMatchVector K D ψ ω N exc a b (fun z => φ (z * y)) := by
  rw [excPlaces_eq_closure] at hy
  refine Subgroup.closure_induction_right
    (p := fun y _ => ∀ φ : AdelicGL2 (𝓞 K) K → ℂ, IsMatchVector K D ψ ω N exc a b φ →
      IsMatchVector K D ψ ω N exc a b (fun z => φ (z * y)))
    ?_ ?_ ?_ hy
  · intro φ hφ
    simpa only [mul_one] using hφ
  · intro x _ h hh ih φ hφ
    have h₁ := ih (fun z => φ (z * h)) (isMatchVector_mul_right_of_mem_excGenerators hφ hh)
    simpa only [mul_assoc] using h₁
  · intro x _ h hh ih φ hφ
    have h₁ := ih (fun z => φ (z * h⁻¹))
      (isMatchVector_mul_right_of_mem_excGenerators hφ (inv_mem_excGenerators hh))
    simpa only [mul_assoc] using h₁

theorem isMatchVector_mul_right_of_glFin_mem (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K))
    (exc : Finset (HeightOneSpectrum (𝓞 K))) (a b : HeightOneSpectrum (𝓞 K) → ℂ) {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ ω N exc a b φ) (y : AdelicGL2 (𝓞 K) K)
    (hy : glFin (𝓞 K) K y ∈ finiteLevelOne (𝓞 K) K N) :
    IsMatchVector K D ψ ω N exc a b (fun z => φ (z * y)) := by
  refine isMatchVector_mul_right_of_forall_exists hφ y fun v hv => ⟨awayPart v y, ?_, ?_⟩
  · intro g
    conv_lhs => rw [← awayPart_mul_vPart v y]
    rw [← mul_assoc]
    exact invariant_vPart hφ hy hv (g * awayPart v y)
  · intro r g
    conv_lhs => rw [← awayPart_mul_vPart v y]
    have hre : g * UnramifiedWhittaker.placeEmbed K v r * (awayPart v y * vPart v y) =
        g * awayPart v y * UnramifiedWhittaker.placeEmbed K v r * vPart v y := by
      calc g * UnramifiedWhittaker.placeEmbed K v r * (awayPart v y * vPart v y)
          = g * (UnramifiedWhittaker.placeEmbed K v r * awayPart v y) * vPart v y := by simp only [mul_assoc]
        _ = g * (awayPart v y * UnramifiedWhittaker.placeEmbed K v r) * vPart v y := by rw [awayPart_mul_placeEmbed]
        _ = g * awayPart v y * UnramifiedWhittaker.placeEmbed K v r * vPart v y := by simp only [mul_assoc]
    rw [hre]
    exact invariant_vPart hφ hy hv (g * awayPart v y * UnramifiedWhittaker.placeEmbed K v r)

theorem isMatchVector_mul_right_of_mem_excPlaces (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K))
    (exc : Finset (HeightOneSpectrum (𝓞 K))) (a b : HeightOneSpectrum (𝓞 K) → ℂ) {φ : AdelicGL2 (𝓞 K) K → ℂ}
    (hφ : IsMatchVector K D ψ ω N exc a b φ) (y : AdelicGL2 (𝓞 K) K) (hy : y ∈ excPlaces K exc) :
    IsMatchVector K D ψ ω N exc a b (fun z => φ (z * y)) := by
  exact excPlaces_translation hy φ hφ

variable (K)

variable {K}

attribute [local instance] NumberField.AdelicHaar.adeleBorel

attribute [local instance] NumberField.AdelicHaar.adeleBorel

variable (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)

variable (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K)))
  (a b : HeightOneSpectrum (𝓞 K) → ℂ)

private theorem whittakerCoefficient_add_of_integrable {φ₁ φ₂ : AdelicGL2 (𝓞 K) K → ℂ} {α : K}
    {g : AdelicGL2 (𝓞 K) K} (h₁ : WhittakerCoefficientIntegrable K (pinsOf K D) ψ φ₁ α g)
    (h₂ : WhittakerCoefficientIntegrable K (pinsOf K D) ψ φ₂ α g) :
    whittakerCoefficient K (pinsOf K D) ψ (φ₁ + φ₂) α g =
      whittakerCoefficient K (pinsOf K D) ψ φ₁ α g + whittakerCoefficient K (pinsOf K D) ψ φ₂ α g := by
  unfold WhittakerCoefficientIntegrable at h₁ h₂
  simp only [whittakerCoefficient, Pi.add_apply, add_mul]
  exact integral_add h₁ h₂

private theorem whittakerCoefficient_smul (c : ℂ) (φ : AdelicGL2 (𝓞 K) K → ℂ) (α : K)
    (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ (c • φ) α g = c * whittakerCoefficient K (pinsOf K D) ψ φ α g := by
  simp only [whittakerCoefficient, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem whittakerCoefficientIntegrable_add {φ₁ φ₂ : AdelicGL2 (𝓞 K) K → ℂ} {α : K}
    {g : AdelicGL2 (𝓞 K) K} (h₁ : WhittakerCoefficientIntegrable K (pinsOf K D) ψ φ₁ α g)
    (h₂ : WhittakerCoefficientIntegrable K (pinsOf K D) ψ φ₂ α g) :
    WhittakerCoefficientIntegrable K (pinsOf K D) ψ (φ₁ + φ₂) α g := by
  unfold WhittakerCoefficientIntegrable at h₁ h₂ ⊢
  convert h₁.add h₂ using 1
  funext x
  simp [add_mul]

private theorem whittakerCoefficientIntegrable_smul (c : ℂ) {φ : AdelicGL2 (𝓞 K) K → ℂ} {α : K}
    {g : AdelicGL2 (𝓞 K) K} (h : WhittakerCoefficientIntegrable K (pinsOf K D) ψ φ α g) :
    WhittakerCoefficientIntegrable K (pinsOf K D) ψ (c • φ) α g := by
  unfold WhittakerCoefficientIntegrable at h ⊢
  convert h.smul c using 1
  funext x
  simp [mul_assoc]

private theorem whittakerCoefficientIntegrable_zero (α : K) (g : AdelicGL2 (𝓞 K) K) :
    WhittakerCoefficientIntegrable K (pinsOf K D) ψ (0 : AdelicGL2 (𝓞 K) K → ℂ) α g := by
  unfold WhittakerCoefficientIntegrable
  simp

private theorem whittakerCoefficient_pi_zero (α : K) (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ (0 : AdelicGL2 (𝓞 K) K → ℂ) α g = 0 :=
  whittakerCoefficient_zero K (pinsOf K D) ψ α g

private def matchSubmodule : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) where
  carrier := {φ | IsMatchVector K D ψ ω N exc a b φ}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, continuous_const, fun _ _ _ _ _ => rfl, fun _ _ => by simp,
      fun α g => whittakerCoefficientIntegrable_zero D ψ α g, ?_, ?_, ?_⟩
    · intro g
      exact constantTerm_zero (pinsOf K D).ν unipotentGL2 g
    · intro v _ g
      simp [whittakerCoefficient_pi_zero]
    · intro v _ ϖ hϖ0 _ g
      simp [whittakerCoefficient_pi_zero]
  add_mem' := by
    intro φ₁ φ₂ h₁ h₂
    have hW : ∀ (α : K) (g : AdelicGL2 (𝓞 K) K),
        whittakerCoefficient K (pinsOf K D) ψ (φ₁ + φ₂) α g =
          whittakerCoefficient K (pinsOf K D) ψ φ₁ α g + whittakerCoefficient K (pinsOf K D) ψ φ₂ α g :=
      fun α g => whittakerCoefficient_add_of_integrable D ψ (h₁.integrable α g) (h₂.integrable α g)
    refine ⟨?_, h₁.continuous.add h₂.continuous, ?_, ?_,
      fun α g => whittakerCoefficientIntegrable_add D ψ (h₁.integrable α g) (h₂.integrable α g), ?_, ?_, ?_⟩
    · intro γ g
      simp [h₁.left_invariant γ g, h₂.left_invariant γ g]
    · intro v hv k hk g
      simp [h₁.off_exc_invariant v hv k hk g, h₂.off_exc_invariant v hv k hk g]
    · intro x g
      simp [h₁.central x g, h₂.central x g, mul_add]
    · intro g
      have e := hW 0 g
      rw [whittakerCoefficient_zero_eq_constantTerm, whittakerCoefficient_zero_eq_constantTerm,
        whittakerCoefficient_zero_eq_constantTerm] at e
      rw [e, h₁.cusp g, h₂.cusp g, add_zero]
    · intro v hv g
      haveI := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
      letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
      have r₁ := h₁.hecke v hv g
      have r₂ := h₂.hecke v hv g
      rw [finsum_eq_sum_of_fintype] at r₁ r₂ ⊢
      simp only [hW, Finset.sum_add_distrib]
      rw [mul_add, ← r₁, ← r₂]
      ring
    · intro v hv ϖ hϖ0 hgen g
      have r₁ := h₁.central_hecke v hv ϖ hϖ0 hgen g
      have r₂ := h₂.central_hecke v hv ϖ hϖ0 hgen g
      simp only [hW]
      rw [r₁, r₂, mul_add]
  smul_mem' := by
    intro c φ h
    have hW : ∀ (α : K) (g : AdelicGL2 (𝓞 K) K),
        whittakerCoefficient K (pinsOf K D) ψ (c • φ) α g = c * whittakerCoefficient K (pinsOf K D) ψ φ α g :=
      fun α g => whittakerCoefficient_smul D ψ c φ α g
    refine ⟨?_, h.continuous.const_smul c, ?_, ?_,
      fun α g => whittakerCoefficientIntegrable_smul D ψ c (h.integrable α g), ?_, ?_, ?_⟩
    · intro γ g
      simp [h.left_invariant γ g]
    · intro v hv k hk g
      simp [h.off_exc_invariant v hv k hk g]
    · intro x g
      simp only [Pi.smul_apply, smul_eq_mul, h.central x g]
      ring
    · intro g
      have e := hW 0 g
      rw [whittakerCoefficient_zero_eq_constantTerm, whittakerCoefficient_zero_eq_constantTerm] at e
      rw [e, h.cusp g, mul_zero]
    · intro v hv g
      haveI := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
      letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
      have r := h.hecke v hv g
      rw [finsum_eq_sum_of_fintype] at r ⊢
      simp only [hW, ← Finset.mul_sum]
      rw [← mul_add, r]
      ring
    · intro v hv ϖ hϖ0 hgen g
      have r := h.central_hecke v hv ϖ hϖ0 hgen g
      simp only [hW]
      rw [r]
      ring

attribute [local instance] NumberField.AdelicHaar.adeleBorel
theorem isMatchVector_sub (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (a b : HeightOneSpectrum (𝓞 K) → ℂ) {φ₁ φ₂ : AdelicGL2 (𝓞 K) K → ℂ} (h₁ : IsMatchVector K D ψ ω N exc a b φ₁)
    (h₂ : IsMatchVector K D ψ ω N exc a b φ₂) : IsMatchVector K D ψ ω N exc a b (fun z => φ₁ z - φ₂ z) := by
  exact (matchSubmodule D ψ ω N exc a b).sub_mem h₁ h₂

attribute [local instance] NumberField.AdelicHaar.adeleBorel
theorem isMatchVector_of_mem_goodSpan (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    (a b : HeightOneSpectrum (𝓞 K) → ℂ) (f : AdelicGL2 (𝓞 K) K → ℂ) {u : AdelicGL2 (𝓞 K) K → ℂ}
    (hu : u ∈ goodSpan K D ψ ω N exc a b f) : IsMatchVector K D ψ ω N exc a b u := by
  exact (Submodule.span_le.mpr fun _ hy => hy.2 : goodSpan K D ψ ω N exc a b f ≤ matchSubmodule D ψ ω N exc a b) hu

variable (K)

variable {K}

variable {v : HeightOneSpectrum (𝓞 K)}

private theorem isLocalLevelOne_of_not_dvd {N N' : Ideal (𝓞 K)} (hN : ¬ v.asIdeal ∣ N) (hN' : ¬ v.asIdeal ∣ N')
    {m : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)} (h : IsLocalLevelOne (𝓞 K) K v N' m) :
    IsLocalLevelOne (𝓞 K) K v N m := by
  have hN0 : N ≠ ⊥ := by rintro rfl; exact hN (dvd_zero _)
  have hN'0 : N' ≠ ⊥ := by rintro rfl; exact hN' (dvd_zero _)
  refine ⟨h.integral, ?_, ?_⟩
  · have h1 := h.lowerLeft
    rwa [idealBound_eq_one_of_not_dvd hN'0 hN', ← idealBound_eq_one_of_not_dvd hN0 hN] at h1
  · have h1 := h.lowerRight
    rwa [idealBound_eq_one_of_not_dvd hN'0 hN', ← idealBound_eq_one_of_not_dvd hN0 hN] at h1

private theorem mem_levelGroup_of_not_dvd {N N' : Ideal (𝓞 K)} (hN : ¬ v.asIdeal ∣ N) (hN' : ¬ v.asIdeal ∣ N')
    (k : GL (Fin 2) (v.adicCompletion K)) (hk : finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v k) ∈ levelGroup K N') :
    finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v k) ∈ levelGroup K N := by
  obtain ⟨hk₁, hk₂⟩ := Subgroup.mem_inf.mp hk
  refine Subgroup.mem_inf.mpr ⟨?_, hk₂⟩
  rw [finEmbed_mem_levelOne_iff, localEmbed_mem_finiteLevelOne_iff, mem_localLevelOne_iff] at hk₁ ⊢
  exact ⟨isLocalLevelOne_of_not_dvd hN hN' hk₁.1, isLocalLevelOne_of_not_dvd hN hN' hk₁.2⟩

theorem isMatchVector_of_level (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (ω : (AdeleRing (𝓞 K) K)ˣ → ℂ) (N N' : Ideal (𝓞 K)) (exc₀ exc : Finset (HeightOneSpectrum (𝓞 K)))
    (hexc : exc₀ ⊆ exc) (hN : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ¬ v.asIdeal ∣ N ∧ ¬ v.asIdeal ∣ N')
    (a b a' b' : HeightOneSpectrum (𝓞 K) → ℂ) (hab : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → a v = a' v ∧ b v = b' v)
    {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : IsMatchVector K D ψ ω N exc₀ a b φ) :
    IsMatchVector K D ψ ω N' exc a' b' φ := by
  have hv' : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ exc → w ∉ exc₀ := fun w hw h => hw (hexc h)
  exact
    { left_invariant := hφ.left_invariant
      continuous := hφ.continuous
      off_exc_invariant := fun w hw k hk g =>
        hφ.off_exc_invariant w (hv' w hw) k (mem_levelGroup_of_not_dvd (hN w hw).1 (hN w hw).2 k hk) g
      central := hφ.central
      integrable := hφ.integrable
      cusp := hφ.cusp
      hecke := fun w hw g => by rw [← (hab w hw).1]; exact hφ.hecke w (hv' w hw) g
      central_hecke := fun w hw ϖ hϖ0 hgen g => by
        rw [← (hab w hw).2]; exact hφ.central_hecke w (hv' w hw) ϖ hϖ0 hgen g }

variable (K)

variable {K}

private theorem excPlaces_mono {S S' : Finset (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') :
    excPlaces K S ≤ excPlaces K S' :=
  Subgroup.closure_mono fun y => by
    rintro ⟨v, hv, k, rfl⟩
    exact ⟨v, h hv, k, rfl⟩

private theorem vPart_mem_excPlaces {S : Finset (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ S) (y : AdelicGL2 (𝓞 K) K) : vPart v y ∈ excPlaces K S :=
  Subgroup.subset_closure ⟨v, hv, _, rfl⟩

private theorem mem_finiteLevelOne_of_forall_component (N : Ideal (𝓞 K))
    {m : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), finComponent (𝓞 K) K w m ∈ localLevelOne (𝓞 K) K w N) :
    m ∈ finiteLevelOne (𝓞 K) K N := by
  have key : ∀ g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K),
      (∀ w : HeightOneSpectrum (𝓞 K), IsLocalLevelOne (𝓞 K) K w N
        ((finComponent (𝓞 K) K w g : GL (Fin 2) (w.adicCompletion K)) :
          Matrix (Fin 2) (Fin 2) (w.adicCompletion K))) →
      IsLevelOneMatrix (𝓞 K) K N (g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) := by
    intro g hg
    refine ⟨⟨fun i j w => ?_, fun w => ?_⟩, fun w => ?_⟩
    · exact (hg w).integral i j
    · exact (hg w).lowerLeft
    · show Valued.v (((g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) 1 1 - 1) w) ≤
        idealBound (𝓞 K) N w
      rw [coe_sub_apply, coe_one_apply]
      exact (hg w).lowerRight
  rw [mem_finiteLevelOne_iff]
  refine ⟨key m fun w => ((mem_localLevelOne_iff (𝓞 K) K w _).mp (h w)).1, key m⁻¹ fun w => ?_⟩
  rw [map_inv]
  exact ((mem_localLevelOne_iff (𝓞 K) K w _).mp (h w)).2

private def LocalShape (N : Ideal (𝓞 K)) (S : Finset (HeightOneSpectrum (𝓞 K))) (y : AdelicGL2 (𝓞 K) K) :
    Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
    finComponent (𝓞 K) K w (glFin (𝓞 K) K y) ∈ localLevelOne (𝓞 K) K w N

private theorem localShape_awayPart [DecidableEq (HeightOneSpectrum (𝓞 K))] {N : Ideal (𝓞 K)}
    {S : Finset (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)} {y : AdelicGL2 (𝓞 K) K}
    (hy : LocalShape N (insert v S) y) : LocalShape N S (awayPart v y) := by
  intro w hw
  by_cases hwv : w = v
  · subst hwv
    rw [finComponent_awayPart]
    exact one_mem _
  · have h := hy w (by simp only [Finset.mem_insert, not_or]; exact ⟨hwv, hw⟩)
    rw [awayPart, map_mul, map_mul, map_inv, map_inv]
    simp only [vPart, placeEmbed, MonoidHom.coe_comp, Function.comp_apply, glFin_finEmbed,
      finComponent_localEmbed_of_ne (𝓞 K) K v _ hwv, inv_one, mul_one]
    exact h

private theorem exists_mem_excPlaces_of_localShape (N : Ideal (𝓞 K)) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∀ y : AdelicGL2 (𝓞 K) K, LocalShape N S y →
      ∃ z ∈ excPlaces K S, glFin (𝓞 K) K (z⁻¹ * y) ∈ finiteLevelOne (𝓞 K) K N := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro y hy
    refine ⟨1, one_mem _, ?_⟩
    rw [inv_one, one_mul]
    exact mem_finiteLevelOne_of_forall_component N fun w => hy w (Finset.notMem_empty w)
  · intro v S _ ih y hy
    obtain ⟨z', hz', hlevel⟩ := ih (awayPart v y) (localShape_awayPart hy)
    refine ⟨vPart v y * z', mul_mem (vPart_mem_excPlaces (Finset.mem_insert_self v S) y)
      (excPlaces_mono (Finset.subset_insert v S) hz'), ?_⟩
    have hc : vPart v y * awayPart v y = awayPart v y * vPart v y := (awayPart_mul_placeEmbed v y _).symm
    have hy' : (vPart v y)⁻¹ * y = awayPart v y := by
      rw [inv_mul_eq_iff_eq_mul, hc, awayPart_mul_vPart]
    rw [_root_.mul_inv_rev, mul_assoc, hy']
    exact hlevel

private theorem unipotentGL2_inv {A : Type*} [CommRing A] (t : A) :
    (unipotentGL2 t)⁻¹ = unipotentGL2 (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← unipotentGL2_add, add_neg_cancel, unipotentGL2_zero]

private theorem isLocalLevelOne_unipotentGL2 {w : HeightOneSpectrum (𝓞 K)} (N : Ideal (𝓞 K))
    {t : w.adicCompletion K} (ht : t ∈ w.adicCompletionIntegers K) :
    IsLocalLevelOne (𝓞 K) K w N
      ((unipotentGL2 t : GL (Fin 2) (w.adicCompletion K)) : Matrix (Fin 2) (Fin 2) (w.adicCompletion K)) := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [unipotentGL2_coe, ht]
  · simp [unipotentGL2_coe]
  · simp [unipotentGL2_coe]

theorem unipotentGL2_mem_localLevelOne {w : HeightOneSpectrum (𝓞 K)} (N : Ideal (𝓞 K))
    {t : w.adicCompletion K} (ht : t ∈ w.adicCompletionIntegers K) :
    unipotentGL2 t ∈ localLevelOne (𝓞 K) K w N := by
  rw [mem_localLevelOne_iff, unipotentGL2_inv]
  exact ⟨isLocalLevelOne_unipotentGL2 N ht, isLocalLevelOne_unipotentGL2 N (neg_mem ht)⟩

theorem finComponent_glFin_unipotentGL2 (x : AdeleRing (𝓞 K) K) (w : HeightOneSpectrum (𝓞 K)) :
    finComponent (𝓞 K) K w (glFin (𝓞 K) K (unipotentGL2 (R := AdeleRing (𝓞 K) K) x)) =
      unipotentGL2 ((x.2 : FiniteAdeleRing (𝓞 K) K) w) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem localShape_unipotentGL2 (N : Ideal (𝓞 K)) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {x : AdeleRing (𝓞 K) K} (hx : x ∈ NumberField.TateGlobal.integralOutside S) :
    LocalShape N S (unipotentGL2 (R := AdeleRing (𝓞 K) K) x) := by
  intro w hw
  rw [finComponent_glFin_unipotentGL2]
  exact unipotentGL2_mem_localLevelOne N (hx w hw)

theorem adapted_of_mem_integralOutside (N : Ideal (𝓞 K)) (exc : Finset (HeightOneSpectrum (𝓞 K)))
    {x : AdeleRing (𝓞 K) K} (hx : x ∈ NumberField.TateGlobal.integralOutside exc) : Adapted K N exc x := by
  exact exists_mem_excPlaces_of_localShape N exc _ (localShape_unipotentGL2 N exc hx)

open NumberField.AdelicFourier in
private theorem integral_mul_addChar_eq_fourierIntegral_neg
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (B : AdeleRing (𝓞 K) K → ℂ) (t : AdeleRing (𝓞 K) K) :
    (letI := adeleBorel (𝓞 K) K
      ∫ x, B x * ψ (t * x) ∂(adelicAddHaar (𝓞 K) K)) = (letI := adeleBorel (𝓞 K) K
      fourierIntegral ψ (adelicAddHaar (𝓞 K) K) B (-t)) := by
  letI := adeleBorel (𝓞 K) K
  unfold fourierIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show B x * ψ (t * x) = ψ (-(x * -t)) * B x
  rw [mul_neg, neg_neg, mul_comm x t, mul_comm]

variable (K)

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar
open AutomorphicForm IsDedekindDomain AdelicDock Filter Topology

variable {K}

def UnramifiedAt (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  (∀ r : v.adicCompletionIntegers K,
    ψ (((0 : InfiniteAdeleRing K), AdelicDock.splice (𝓞 K) K v 0
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) r)) : AdeleRing (𝓞 K) K) = 1) ∧
  ∀ ϖ : v.adicCompletionIntegers K, Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
    ∃ r : v.adicCompletionIntegers K,
      ψ (((0 : InfiniteAdeleRing K), AdelicDock.splice (𝓞 K) K v 0
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) r /
          algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ)) : AdeleRing (𝓞 K) K) ≠ 1

variable (K)

variable {K}

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar
private theorem finite_setOf_notMem_integers (x : FiniteAdeleRing (𝓞 K) K) :
    {w : HeightOneSpectrum (𝓞 K) | x w ∉ w.adicCompletionIntegers K}.Finite :=
  Filter.eventually_cofinite.mp (RestrictedProduct.eventually _ _ x)

private def badPlaces (m : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  ⋃ i : Fin 2, ⋃ j : Fin 2,
    ({w | (m : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) i j w ∉ w.adicCompletionIntegers K} ∪
      {w | ((m⁻¹ : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) i j w ∉
        w.adicCompletionIntegers K})

private theorem finite_badPlaces (m : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) : (badPlaces m).Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    (finite_setOf_notMem_integers _).union (finite_setOf_notMem_integers _)

private theorem isLocalLevelOne_of_integral_of_not_dvd {w : HeightOneSpectrum (𝓞 K)} {N : Ideal (𝓞 K)}
    (hN : ¬ w.asIdeal ∣ N) {m : Matrix (Fin 2) (Fin 2) (w.adicCompletion K)}
    (hm : ∀ i j, m i j ∈ w.adicCompletionIntegers K) : IsLocalLevelOne (𝓞 K) K w N m := by
  have hN0 : N ≠ ⊥ := by rintro rfl; exact hN (dvd_zero _)
  refine ⟨hm, ?_, ?_⟩
  · rw [idealBound_eq_one_of_not_dvd hN0 hN]
    exact hm 1 0
  · rw [idealBound_eq_one_of_not_dvd hN0 hN]
    exact sub_mem (hm 1 1) (one_mem _)

private theorem finComponent_mem_localLevelOne_of_notMem_badPlaces (N : Ideal (𝓞 K))
    (m : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ badPlaces m)
    (hN : ¬ w.asIdeal ∣ N) : finComponent (𝓞 K) K w m ∈ localLevelOne (𝓞 K) K w N := by
  simp only [badPlaces, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_not] at hw
  rw [mem_localLevelOne_iff, ← map_inv]
  exact ⟨isLocalLevelOne_of_integral_of_not_dvd hN fun i j => (hw i j).1,
    isLocalLevelOne_of_integral_of_not_dvd hN fun i j => (hw i j).2⟩

open NumberField.AdelicFourier in
private theorem exists_adapted_superset (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : IsGlobalAddChar K ψ)
    (exc₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ exc : Finset (HeightOneSpectrum (𝓞 K)), exc₀ ⊆ exc ∧ (∀ v ∉ exc, UnramifiedAt ψ v) ∧
      ∀ b : AdeleRing (𝓞 K) K → ℂ,
        StandardOutside K exc b →
          ∃ B : AdeleRing (𝓞 K) K → ℂ,
            StandardOutside K exc B ∧
            ∀ (α : K) (t : (AdeleRing (𝓞 K) K)ˣ),
              (letI := adeleBorel (𝓞 K) K
                ∫ x, B x * ψ (algebraMap K (AdeleRing (𝓞 K) K) α * ((t : AdeleRing (𝓞 K) K) * x))
                  ∂(adelicAddHaar (𝓞 K) K))
                = b (algebraMap K (AdeleRing (𝓞 K) K) α * (t : AdeleRing (𝓞 K) K)) := by
  classical
  letI := adeleBorel (𝓞 K) K
  obtain ⟨ψv, nψ, -, -, htriv, hnontriv, hfin, hprod, -, -, -⟩ :=
    exists_localComponents_of_isGlobalAddChar K ψ hψ
  set exc : Finset (HeightOneSpectrum (𝓞 K)) := exc₀ ∪ hfin.toFinset with hexc
  have hn : ∀ v, v ∉ exc → nψ v = 0 := fun v hv => by
    by_contra h
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
  have hloc : ∀ (v : HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K),
      ψ (((0 : InfiniteAdeleRing K), AdelicDock.splice (𝓞 K) K v 0 y) : AdeleRing (𝓞 K) K) = ψv v y := by
    intro v y
    have h := hprod (AdelicDock.splice (𝓞 K) K v 0 y)
    rw [AddMonoidHom.inr_apply] at h
    rw [h, finprod_eq_single _ v fun w hw => ?_]
    · rw [AdelicDock.splice_apply_self]
    · rw [AdelicDock.splice_apply_of_ne (𝓞 K) K v 0 y hw]
      exact AddChar.map_zero_eq_one _
  refine ⟨exc, by rw [hexc]; exact Finset.subset_union_left, fun v hv => ?_, fun b hb => ?_⟩
  · unfold UnramifiedAt
    have hn0 := hn v hv
    refine ⟨fun r => ?_, fun ϖ hϖ => ?_⟩
    · rw [hloc]
      refine htriv v _ ?_
      rw [hn0, WithZero.exp_zero]
      have hr := r.2
      rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at hr
    · obtain ⟨x, hxv, hx1⟩ := hnontriv v
      rw [hn0, zero_add] at hxv
      have hϖ0 : (ϖ : v.adicCompletion K) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hϖ
        exact WithZero.exp_ne_zero hϖ.symm
      have hr : x * (ϖ : v.adicCompletion K) ∈ v.adicCompletionIntegers K := by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, hϖ]
        calc Valued.v x * WithZero.exp (-1 : ℤ) ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) :=
              mul_le_mul_left hxv _
          _ = 1 := by rw [← WithZero.exp_add, show (1 : ℤ) + -1 = 0 by norm_num, WithZero.exp_zero]
      refine ⟨⟨x * ϖ, hr⟩, ?_⟩
      rw [hloc]
      have harg : algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ⟨x * ϖ, hr⟩ /
          algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ = x := by
        show x * (ϖ : v.adicCompletion K) / (ϖ : v.adicCompletion K) = x
        exact mul_div_cancel_right₀ x hϖ0
      rw [harg]
      exact hx1
  obtain ⟨hbSB, hbsupp, hbjoint⟩ := hb
  have hψone : ∀ z : FiniteAdeleRing (𝓞 K) K,
      (∀ v, v ∈ exc → z v = 0) → (∀ v, v ∉ exc → z v ∈ v.adicCompletionIntegers K) →
      ψ (AddMonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) z) = 1 := by
    intro z hz0 hzint
    rw [hprod z]
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    by_cases hv : v ∈ exc
    · rw [hz0 v hv]; exact AddChar.map_zero_eq_one _
    · refine htriv v (z v) ?_
      rw [hn v hv, WithZero.exp_zero]
      have hz := hzint v hv
      rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at hz
  have hinr : ∀ x : AdeleRing (𝓞 K) K, x.1 = 0 →
      x = AddMonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) x.2 := by
    intro x hx
    exact Prod.ext hx rfl
  have hb_add : ∀ (x y : AdeleRing (𝓞 K) K), y.1 = 0 → (∀ v, v ∈ exc → (y.2 : FiniteAdeleRing (𝓞 K) K) v = 0) →
      (∀ v, v ∉ exc → (y.2 : FiniteAdeleRing (𝓞 K) K) v ∈ v.adicCompletionIntegers K) → b (x + y) = b x := by
    intro x y hy1 hy0 hyint
    by_cases hx : x ∈ NumberField.TateGlobal.integralOutside exc
    · have hxy : x + y ∈ NumberField.TateGlobal.integralOutside exc := fun v hv => by
        show (x.2 + y.2 : FiniteAdeleRing (𝓞 K) K) v ∈ v.adicCompletionIntegers K
        rw [NumberField.AdelicLevel.coe_add_apply]
        exact add_mem (hx v hv) (hyint v hv)
      refine (hbjoint x (x + y) ?_ ?_ hx hxy).symm
      · show x.1 = x.1 + y.1
        rw [hy1, add_zero]
      · intro v hv
        show x.2 v = (x.2 + y.2 : FiniteAdeleRing (𝓞 K) K) v
        rw [NumberField.AdelicLevel.coe_add_apply, hy0 v hv, add_zero]
    · have hxy : x + y ∉ NumberField.TateGlobal.integralOutside exc := fun hxy => hx fun v hv => by
        have h1 : (x.2 + y.2 : FiniteAdeleRing (𝓞 K) K) v ∈ v.adicCompletionIntegers K := hxy v hv
        rw [NumberField.AdelicLevel.coe_add_apply] at h1
        simpa using sub_mem h1 (hyint v hv)
      rw [of_not_not (mt (hbsupp _) hxy), of_not_not (mt (hbsupp _) hx)]
  have hF_shift : ∀ (w y : AdeleRing (𝓞 K) K), y.1 = 0 → (∀ v, v ∈ exc → (y.2 : FiniteAdeleRing (𝓞 K) K) v = 0) →
      (∀ v, v ∉ exc → (y.2 : FiniteAdeleRing (𝓞 K) K) v ∈ v.adicCompletionIntegers K) →
      fourierIntegral ψ (adelicAddHaar (𝓞 K) K) b w
        = ψ (-(y * w)) * fourierIntegral ψ (adelicAddHaar (𝓞 K) K) b w := by
    intro w y hy1 hy0 hyint
    unfold fourierIntegral
    rw [← integral_const_mul]
    conv_lhs => rw [← integral_add_right_eq_self (μ := adelicAddHaar (𝓞 K) K) (fun v => ψ (-(v * w)) * b v) y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [hb_add x y hy1 hy0 hyint, show -((x + y) * w) = -(y * w) + -(x * w) by ring, AddChar.map_add_eq_mul,
      mul_assoc]
  have hFsupp : ∀ w : AdeleRing (𝓞 K) K, fourierIntegral ψ (adelicAddHaar (𝓞 K) K) b w ≠ 0 →
      w ∈ NumberField.TateGlobal.integralOutside exc := by
    intro w hw v hv
    have hkill : ∀ r : v.adicCompletion K, r ∈ v.adicCompletionIntegers K →
        ψv v (r * (w.2 : FiniteAdeleRing (𝓞 K) K) v) = 1 := by
      intro r hr
      have hy0 : ∀ u, u ∈ exc → (AdelicDock.splice (𝓞 K) K v 0 (-r) : FiniteAdeleRing (𝓞 K) K) u = 0 := by
        intro u hu
        have hne : u ≠ v := fun h => hv (h ▸ hu)
        rw [AdelicDock.splice_apply_of_ne _ _ _ _ _ hne, NumberField.AdelicLevel.coe_zero_apply]
      have hyint : ∀ u, u ∉ exc →
          (AdelicDock.splice (𝓞 K) K v 0 (-r) : FiniteAdeleRing (𝓞 K) K) u ∈ u.adicCompletionIntegers K := by
        intro u _
        by_cases h : u = v
        · subst h; rw [AdelicDock.splice_apply_self]; exact neg_mem hr
        · rw [AdelicDock.splice_apply_of_ne _ _ _ _ _ h, NumberField.AdelicLevel.coe_zero_apply]; exact zero_mem _
      have h1 := hF_shift w (0, AdelicDock.splice (𝓞 K) K v 0 (-r)) rfl hy0 hyint
      have h2 : ψ (-((show AdeleRing (𝓞 K) K from (0, AdelicDock.splice (𝓞 K) K v 0 (-r))) * w)) = 1 :=
        mul_right_cancel₀ hw (h1.symm.trans (one_mul _).symm)
      have h3 : -((show AdeleRing (𝓞 K) K from (0, AdelicDock.splice (𝓞 K) K v 0 (-r))) * w) =
          AddMonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
            (AdelicDock.splice (𝓞 K) K v 0 (r * (w.2 : FiniteAdeleRing (𝓞 K) K) v)) := by
        rw [AddMonoidHom.inr_apply]
        refine Prod.ext ?_ ?_
        · show -((0 : InfiniteAdeleRing K) * w.1) = 0
          rw [zero_mul, neg_zero]
        · refine DFunLike.ext _ _ fun u => ?_
          show (-(AdelicDock.splice (𝓞 K) K v 0 (-r) * w.2) : FiniteAdeleRing (𝓞 K) K) u = _
          rw [NumberField.AdelicLevel.coe_neg_apply, NumberField.AdelicLevel.coe_mul_apply]
          by_cases h : u = v
          · subst h; rw [AdelicDock.splice_apply_self, AdelicDock.splice_apply_self, neg_mul, neg_neg]
          · rw [AdelicDock.splice_apply_of_ne _ _ _ _ _ h, AdelicDock.splice_apply_of_ne _ _ _ _ _ h,
              NumberField.AdelicLevel.coe_zero_apply, zero_mul, neg_zero]
      rw [h3, hprod] at h2
      rwa [finprod_eq_single (fun u => ψv u _) v (fun u hu => by
        rw [AdelicDock.splice_apply_of_ne _ _ _ _ _ hu, NumberField.AdelicLevel.coe_zero_apply,
          AddChar.map_zero_eq_one]),
        AdelicDock.splice_apply_self] at h2
    by_contra hwv
    obtain ⟨x₀, hx₀, hx₀ne⟩ := hnontriv v
    rw [hn v hv, zero_add] at hx₀
    set wv := (w.2 : FiniteAdeleRing (𝓞 K) K) v with hwvdef
    have hwv0 : wv ≠ 0 := fun h => hwv (by
      rw [h]; exact zero_mem _)
    have hlt : 1 < Valued.v wv := by
      by_contra h
      exact hwv (by rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact not_lt.1 h)
    have hpos : 0 < Valued.v wv := zero_lt_one.trans hlt
    have hwvval : WithZero.exp 1 ≤ Valued.v wv := by
      have h0 : (0 : ℤ) < WithZero.log (Valued.v wv) := (WithZero.log_lt_log one_ne_zero hpos.ne').2 hlt
      have h1 : (1 : ℤ) ≤ WithZero.log (Valued.v wv) := by omega
      calc WithZero.exp 1 ≤ WithZero.exp (WithZero.log (Valued.v wv)) := WithZero.exp_le_exp.2 h1
        _ = Valued.v wv := WithZero.exp_log hpos.ne'
    have hr : x₀ / wv ∈ v.adicCompletionIntegers K := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀, div_le_one₀ hpos]
      exact hx₀.trans hwvval
    exact hx₀ne (by simpa [div_mul_cancel₀ x₀ hwv0] using hkill (x₀ / wv) hr)
  have hFjoint : ∀ w w' : AdeleRing (𝓞 K) K, w.1 = w'.1 →
      (∀ v ∈ exc, (w.2 : FiniteAdeleRing (𝓞 K) K) v = (w'.2 : FiniteAdeleRing (𝓞 K) K) v) →
      w ∈ NumberField.TateGlobal.integralOutside exc → w' ∈ NumberField.TateGlobal.integralOutside exc →
      fourierIntegral ψ (adelicAddHaar (𝓞 K) K) b w = fourierIntegral ψ (adelicAddHaar (𝓞 K) K) b w' := by
    intro w w' h1 hexc hw hw'
    unfold fourierIntegral
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    by_cases hx : b x = 0
    · simp [hx]
    · have hxint := hbsupp x hx
      congr 1
      have hsplit : -(x * w) = -(x * w') + x * (w' - w) := by ring
      have h1' : (x * (w' - w)).1 = 0 := by
        show x.1 * (w'.1 - w.1) = 0
        rw [h1, sub_self, mul_zero]
      have h2' : ∀ v, v ∈ exc → ((x * (w' - w)).2 : FiniteAdeleRing (𝓞 K) K) v = 0 := fun v hv => by
        show (x.2 * (w'.2 - w.2) : FiniteAdeleRing (𝓞 K) K) v = 0
        rw [NumberField.AdelicLevel.coe_mul_apply, NumberField.AdelicLevel.coe_sub_apply, hexc v hv, sub_self,
          mul_zero]
      have h3' : ∀ v, v ∉ exc →
          ((x * (w' - w)).2 : FiniteAdeleRing (𝓞 K) K) v ∈ v.adicCompletionIntegers K := fun v hv => by
        show (x.2 * (w'.2 - w.2) : FiniteAdeleRing (𝓞 K) K) v ∈ v.adicCompletionIntegers K
        rw [NumberField.AdelicLevel.coe_mul_apply, NumberField.AdelicLevel.coe_sub_apply]
        exact mul_mem (hxint v hv) (sub_mem (hw' v hv) (hw v hv))
      rw [hsplit, AddChar.map_add_eq_mul, hinr (x * (w' - w)) h1', hψone _ h2' h3', mul_one]
  set c : ℂ := ((adelicAddHaar (𝓞 K) K (adelicBox K)).toReal : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast (ENNReal.toReal_pos (adelicAddHaar_adelicBox_pos K).ne' (adelicAddHaar_adelicBox_lt_top K).ne).ne'
  refine ⟨(c ^ 2)⁻¹ • fourierIntegral ψ (adelicAddHaar (𝓞 K) K) b, ⟨?_, ?_, ?_⟩, fun α t => ?_⟩
  · exact (schwartzBruhat K).smul_mem _ (fourierIntegral_mem_schwartzBruhat K _ hψ hbSB)
  · intro w hw
    refine hFsupp w fun h => hw ?_
    simp [h]
  · intro w w' h1 hexc hw hw'
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hFjoint w w' h1 hexc hw hw']
  · have hpt : ∀ x : AdeleRing (𝓞 K) K,
        algebraMap K (AdeleRing (𝓞 K) K) α * ((t : AdeleRing (𝓞 K) K) * x)
          = (algebraMap K (AdeleRing (𝓞 K) K) α * (t : AdeleRing (𝓞 K) K)) * x := fun x => by ring
    simp_rw [hpt]
    rw [integral_mul_addChar_eq_fourierIntegral_neg]
    have hsmul : fourierIntegral ψ (adelicAddHaar (𝓞 K) K) ((c ^ 2)⁻¹ • fourierIntegral ψ (adelicAddHaar (𝓞 K) K) b)
        = fun w => (c ^ 2)⁻¹
            * fourierIntegral ψ (adelicAddHaar (𝓞 K) K) (fourierIntegral ψ (adelicAddHaar (𝓞 K) K) b) w := by
      funext w
      unfold fourierIntegral
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ ((c ^ 2)⁻¹), integral_const_mul]
    rw [hsmul]
    dsimp only
    -- the pin's `fourierIntegral_fourierIntegral_eq`, ported in
    -- `NumberTheory/AdelicFourier/SchwartzInversion.lean` (FR-0356: the port's declaration of that
    -- name in `FourierInversion.lean` is the locally-constant finite-adele inversion, a different
    -- theorem, so the pin's lives in the `SchwartzInversion` namespace).
    rw [NumberField.AdelicFourier.SchwartzInversion.fourierIntegral_fourierIntegral_eq K _ hψ hbSB,
      neg_neg, ← hc]
    field_simp

theorem exists_exceptional_finset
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
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (hψ : IsGlobalAddChar K ψ) (g₀ : AdelicGL2 (𝓞 K) K) :
    ∃ exc : Finset (HeightOneSpectrum (𝓞 K)),
      R.exceptionalSet ⊆ exc ∧ R'.exceptionalSet ⊆ exc ∧ AdaptedElem K Θ'.toRawCentral.level exc g₀ ∧
      (∀ v ∉ exc, Θ.toRawCentral.a v = Θ'.toRawCentral.a v ∧ Θ.toRawCentral.b v = Θ'.toRawCentral.b v) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc →
        ¬ v.asIdeal ∣ Θ.toRawCentral.level ∧ ¬ v.asIdeal ∣ Θ'.toRawCentral.level) ∧
      (∀ v ∉ exc, UnramifiedAt ψ v) ∧
      ∀ b : AdeleRing (𝓞 K) K → ℂ,
        StandardOutside K exc b →
          ∃ B : AdeleRing (𝓞 K) K → ℂ,
            StandardOutside K exc B ∧
            ∀ (α : K) (t : (AdeleRing (𝓞 K) K)ˣ),
              (letI := adeleBorel (𝓞 K) K
                ∫ x, B x * ψ (algebraMap K (AdeleRing (𝓞 K) K) α * ((t : AdeleRing (𝓞 K) K) * x))
                  ∂(adelicAddHaar (𝓞 K) K))
                = b (algebraMap K (AdeleRing (𝓞 K) K) α * (t : AdeleRing (𝓞 K) K)) := by
  have _ := hcovN; have _ := hR; have _ := hR'; have _ := hs; have _ := hα; have _ := hαβ; have _ := hSs; have _ := hS
  classical
  obtain ⟨S₀, hS₀⟩ := hΘ
  let exc₀ : Finset (HeightOneSpectrum (𝓞 K)) :=
    R.exceptionalSet ∪ R'.exceptionalSet ∪ S₀ ∪
      (Ideal.finite_factors Θ.toRawCentral.level_ne_bot).toFinset ∪
        (Ideal.finite_factors Θ'.toRawCentral.level_ne_bot).toFinset ∪
          (finite_badPlaces (glFin (𝓞 K) K g₀)).toFinset
  obtain ⟨exc, hexc₀, hψexc, hB⟩ := exists_adapted_superset ψ hψ exc₀
  have h₁ : R.exceptionalSet ⊆ exc := fun v hv => hexc₀ (by simp [exc₀, hv])
  have h₂ : R'.exceptionalSet ⊆ exc := fun v hv => hexc₀ (by simp [exc₀, hv])
  have h₃ : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → v ∉ S₀ := fun v hv h => hv (hexc₀ (by simp [exc₀, h]))
  have h₄ : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ¬ v.asIdeal ∣ Θ.toRawCentral.level :=
    fun v hv h => hv (hexc₀ (by have h' : v.asIdeal ∣ Θ.level := h; simp [exc₀, h']))
  have h₅ : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → ¬ v.asIdeal ∣ Θ'.toRawCentral.level :=
    fun v hv h => hv (hexc₀ (by have h' : v.asIdeal ∣ Θ'.level := h; simp [exc₀, h']))
  have h₆ : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ exc → v ∉ badPlaces (glFin (𝓞 K) K g₀) :=
    fun v hv h => hv (hexc₀ (by simp [exc₀, h]))
  refine ⟨exc, h₁, h₂, ?_, fun v hv => by
      obtain ⟨ha, hb⟩ := hS₀ v (h₃ v hv)
      exact ⟨by simpa using ha, by simp [hb]⟩, fun v hv => ⟨h₄ v hv, h₅ v hv⟩, hψexc, hB⟩
  exact exists_mem_excPlaces_of_localShape Θ'.toRawCentral.level exc g₀ fun w hw =>
    finComponent_mem_localLevelOne_of_notMem_badPlaces _ _ (h₆ w hw) (h₅ w hw)

variable (K)

variable {K}

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar
open AutomorphicForm IsDedekindDomain LocalGL2 AdelicDock Filter Topology

variable (K)

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdeleRing.secondCountableTopology in
attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdeleRing.secondCountableTopology in
private theorem isFinTestFactor_indicator (U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)))
    (hUo : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))))
    (hUc : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)))) :
    IsFinTestFactor K (fun k => if k ∈ U then (1 : ℂ) else 0) := by
  refine ⟨?_, ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro k
    by_cases hk : k ∈ U
    · refine ⟨U, hUo, hk, fun k' hk' => ?_⟩
      simp [show k' ∈ U from hk', hk]
    · refine ⟨(U : Set (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)))ᶜ, hUc.isClosed.isOpen_compl, hk, fun k' hk' => ?_⟩
      simp [show k' ∉ U from hk', hk]
  · refine HasCompactSupport.intro hUc fun k hk => ?_
    simp [show k ∉ U from hk]

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdeleRing.secondCountableTopology in
theorem isFactorizableTestFn_of_isSmoothingKernel {N : Ideal (𝓞 K)}
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))} {F : AdelicGL2 (𝓞 K) K → ℂ}
    (hF : IsSmoothingKernel K N U F) : IsFactorizableTestFn K F := by
  obtain ⟨hUo, hUc, -, fa, hfa, hFeq⟩ := hF
  exact ⟨fa, _, hfa, isFinTestFactor_indicator K U hUo hUc, hFeq⟩

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdeleRing.secondCountableTopology in
theorem secondCountable_adelicGL2 : SecondCountableTopology (AdelicGL2 (𝓞 K) K) := by
  haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) := NumberField.AdeleRing.secondCountableTopology K
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → AdeleRing (𝓞 K) K))
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact (Units.isInducing_embedProduct (M := Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K))).secondCountableTopology

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdeleRing.secondCountableTopology in
theorem sigmaFinite_adelicGLHaar : SigmaFinite (AdelicHaar.adelicGLHaar (Fin 2) (𝓞 K) K) := by
  haveI := secondCountable_adelicGL2 K
  infer_instance

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdeleRing.secondCountableTopology in
theorem isProbabilityMeasure_pins_ν (D : Set (AdelicGL2 (𝓞 K) K)) : IsProbabilityMeasure (pinsOf K D).ν :=
  isProbabilityMeasure_productionPinsOf_ν K D _ _ (adelicBox K)
    (NumberField.AdelicBox.adelicAddHaar_adelicBox_pos K).ne'
    (NumberField.AdelicBox.adelicAddHaar_adelicBox_lt_top K).ne

universe u

namespace RightConvRegularity

abbrev instNG : NormedAddCommGroup (mixedEmbedding.mixedSpace K) := inferInstance

attribute [local instance] instNG

abbrev instNS : NormedSpace ℝ (mixedEmbedding.mixedSpace K) := inferInstance

attribute [local instance] instNS

attribute [local instance] RightConvRegularity.instNG RightConvRegularity.instNS

section Shape

private theorem exists_integrable_bound
    {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {P : Type u} [NormedAddCommGroup P] [ProperSpace P] {E' : Type u} [NormedAddCommGroup E']
    (H : P → α → E') (hH : Continuous fun p : P × α => H p.1 p.2) (z₀ : P)
    {S : Set α} (hS : IsCompact S) (hHS : ∀ z ∈ Metric.ball z₀ 1, ∀ a, a ∉ S → H z a = 0) :
    ∃ bound : α → ℝ, Integrable bound μ ∧ ∀ z ∈ Metric.ball z₀ 1, ∀ a, ‖H z a‖ ≤ bound a := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall z₀ 1).prod hS).exists_bound_of_continuousOn hH.continuousOn
  refine ⟨S.indicator fun _ => M, ?_, ?_⟩
  · exact (integrable_indicator_iff hS.isClosed.measurableSet).2
      (integrableOn_const hS.measure_lt_top.ne)
  · intro z hz a
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha]
      exact hM (z, a) ⟨Metric.ball_subset_closedBall hz, ha⟩
    · rw [Set.indicator_of_notMem ha, hHS z hz a ha, norm_zero]

private theorem integrable_of_vanish
    {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {P : Type u} [NormedAddCommGroup P] {E' : Type u} [NormedAddCommGroup E']
    (H : P → α → E') (hH : Continuous fun p : P × α => H p.1 p.2) (z₀ : P)
    {S : Set α} (hS : IsCompact S) (hHS : ∀ z ∈ Metric.ball z₀ 1, ∀ a, a ∉ S → H z a = 0)
    (z : P) (hz : z ∈ Metric.ball z₀ 1) : Integrable (H z) μ := by
  have hcz : Continuous (H z) := hH.comp (Continuous.prodMk continuous_const continuous_id)
  exact hcz.integrable_of_hasCompactSupport
    (HasCompactSupport.intro' hS hS.isClosed fun a ha => hHS z hz a ha)

private theorem continuous_shape {α : Type*} [TopologicalSpace α]
    {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E E' : Type u} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedSpace ℝ E]
    [NormedSpace ℝ E'] (L : P →L[ℝ] X)
    (Ψ : X → E) (hΨ : Continuous Ψ) (T : α → E →L[ℝ] E') (hT : Continuous T)
    (c : α → X) (hc : Continuous c) :
    Continuous fun p : P × α => T p.2 (Ψ (c p.2 + L p.1)) :=
  (hT.comp continuous_snd).clm_apply
    (hΨ.comp ((hc.comp continuous_snd).add (L.continuous.comp continuous_fst)))

private theorem contDiff_integral_shape
    {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (L : P →L[ℝ] X) (n : ℕ) :
    ∀ {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
      [NormedSpace ℝ E'] [CompleteSpace E']
      (Ψ : X → E) (_hΨ : ∀ m : ℕ, ContDiff ℝ m Ψ) (T : α → E →L[ℝ] E') (_hT : Continuous T)
      (c : α → X) (_hc : Continuous c)
      (_hsupp : ∀ z₀ : P, ∃ S : Set α, IsCompact S ∧
        ∀ z ∈ Metric.ball z₀ 1, ∀ a, a ∉ S → T a (Ψ (c a + L z)) = 0),
      ContDiff ℝ n fun z : P => ∫ a, T a (Ψ (c a + L z)) ∂μ := by
  induction n with
  | zero =>
    intro E E' _ _ _ _ _ Ψ hΨ T hT c hc hsupp
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    obtain ⟨S, hS, hSz⟩ := hsupp z₀
    have hH := continuous_shape L Ψ (hΨ 0).continuous T hT c hc
    obtain ⟨bound, hbi, hb⟩ :=
      exists_integrable_bound (μ := μ) (fun z a => T a (Ψ (c a + L z))) hH z₀ hS hSz
    have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
    refine continuousAt_of_dominated (F := fun z a => T a (Ψ (c a + L z))) ?_ ?_ hbi ?_
    · exact eventually_of_mem hball fun z hz =>
        (integrable_of_vanish (μ := μ) (fun z a => T a (Ψ (c a + L z))) hH z₀ hS hSz z
          hz).aestronglyMeasurable
    · exact eventually_of_mem hball fun z hz => Eventually.of_forall (hb z hz)
    · refine Eventually.of_forall fun a => ?_
      exact ((T a).continuous.comp ((hΨ 0).continuous.comp
        (continuous_const.add L.continuous))).continuousAt
  | succ n ih =>
    intro E E' _ _ _ _ _ Ψ hΨ T hT c hc hsupp
    let T' : α → (X →L[ℝ] E) →L[ℝ] (P →L[ℝ] E') := fun a =>
      (ContinuousLinearMap.compL ℝ P E E' (T a)).comp ((ContinuousLinearMap.compL ℝ P X E).flip L)
    have hT'_apply : ∀ (a : α) (D : X →L[ℝ] E), T' a D = (T a).comp (D.comp L) := by
      intro a D
      simp only [T', ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply]
    have hT' : Continuous T' :=
      ((ContinuousLinearMap.compL ℝ P E E').continuous.comp hT).clm_comp continuous_const
    have hΨ' : ∀ m : ℕ, ContDiff ℝ m (fderiv ℝ Ψ) := fun m =>
      (hΨ (m + 1)).fderiv_right (by norm_cast)
    have hderiv : ∀ (a : α) (z : P),
        HasFDerivAt (fun w : P => T a (Ψ (c a + L w))) (T' a (fderiv ℝ Ψ (c a + L z))) z := by
      intro a z
      rw [hT'_apply]
      have h1 : HasFDerivAt (fun w : P => c a + L w) L z := L.hasFDerivAt.const_add (c a)
      have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ (c a + L z)) (c a + L z) :=
        (((hΨ 1).differentiable (by norm_cast)) (c a + L z)).hasFDerivAt
      exact (T a).hasFDerivAt.comp z (h2.comp z h1)
    have hsupp' : ∀ z₀ : P, ∃ S : Set α, IsCompact S ∧
        ∀ z ∈ Metric.ball z₀ 1, ∀ a, a ∉ S → T' a (fderiv ℝ Ψ (c a + L z)) = 0 := by
      intro z₀
      obtain ⟨S, hS, hSz⟩ := hsupp z₀
      refine ⟨S, hS, fun z hz a ha => ?_⟩
      rw [← (hderiv a z).fderiv]
      have hzero : (fun w : P => T a (Ψ (c a + L w))) =ᶠ[𝓝 z] fun _ => (0 : E') := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw using hSz w hw a ha
      rw [hzero.fderiv_eq]
      simp
    have hF' : ContDiff ℝ n fun z : P => ∫ a, T' a (fderiv ℝ Ψ (c a + L z)) ∂μ :=
      ih (fderiv ℝ Ψ) hΨ' T' hT' c hc hsupp'
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_hasFDerivAt.2
      ⟨fun z => ∫ a, T' a (fderiv ℝ Ψ (c a + L z)) ∂μ, hF', fun z₀ => ?_⟩
    obtain ⟨S, hS, hSz⟩ := hsupp z₀
    obtain ⟨S', hS', hSz'⟩ := hsupp' z₀
    have hH := continuous_shape L Ψ (hΨ 0).continuous T hT c hc
    have hH' := continuous_shape L (fderiv ℝ Ψ) (hΨ' 0).continuous T' hT' c hc
    obtain ⟨bound, hbi, hb⟩ :=
      exists_integrable_bound (μ := μ) (fun z a => T' a (fderiv ℝ Ψ (c a + L z))) hH' z₀ hS' hSz'
    have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun z a => T a (Ψ (c a + L z))) (F' := fun z a => T' a (fderiv ℝ Ψ (c a + L z)))
      (bound := bound) hball ?_ ?_ ?_ ?_ hbi ?_
    · exact eventually_of_mem hball fun z hz =>
        (integrable_of_vanish (μ := μ) (fun z a => T a (Ψ (c a + L z))) hH z₀ hS hSz z
          hz).aestronglyMeasurable
    · exact integrable_of_vanish (μ := μ) (fun z a => T a (Ψ (c a + L z))) hH z₀ hS hSz z₀
        (Metric.mem_ball_self one_pos)
    · exact (integrable_of_vanish (μ := μ) (fun z a => T' a (fderiv ℝ Ψ (c a + L z))) hH' z₀ hS'
        hSz' z₀ (Metric.mem_ball_self one_pos)).aestronglyMeasurable
    · exact Eventually.of_forall fun a z hz => hb z hz a
    · exact Eventually.of_forall fun a z _ => hderiv a z

end Shape

section Slice

private abbrev Par : Type :=
  (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) ×
    ((Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) × mixedEmbedding.mixedSpace K)

private def sliceL : mixedEmbedding.mixedSpace K →L[ℝ] Par K :=
  (ContinuousLinearMap.inr ℝ (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K)
      ((Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) × mixedEmbedding.mixedSpace K)).comp
    (ContinuousLinearMap.inr ℝ (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K)
      (mixedEmbedding.mixedSpace K))

omit [NumberField K] in
private theorem sliceL_apply (z : mixedEmbedding.mixedSpace K) : sliceL K z = (0, (0, z)) := by
  simp [sliceL]

private def slicePsi (Φ : (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) → ℂ) (q : Par K) : ℂ :=
  Φ fun i j => q.1 i j + q.2.2 * q.2.1 i j

private theorem contDiff_entries (m : ℕ) :
    ContDiff ℝ m fun q : Par K =>
      (fun i j => q.1 i j + q.2.2 * q.2.1 i j : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  have h1 : ContDiff ℝ m fun q : Par K => q.1 i j :=
    ((contDiff_apply ℝ _ j).comp (contDiff_apply ℝ _ i)).comp contDiff_fst
  have h2 : ContDiff ℝ m fun q : Par K => q.2.1 i j :=
    ((contDiff_apply ℝ _ j).comp (contDiff_apply ℝ _ i)).comp (contDiff_fst.comp contDiff_snd)
  exact h1.add ((contDiff_snd.comp contDiff_snd).mul h2)

private theorem contDiff_slicePsi (Φ : (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) → ℂ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (m : ℕ) : ContDiff ℝ m (slicePsi K Φ) :=
  (contDiff_infty.1 hΦ m).comp (contDiff_entries K m)

omit [NumberField K] in
theorem continuous_symm_ringEquiv_mixedSpace :
    Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm := by
  refine continuous_pi fun v => ?_
  by_cases hv : v.IsReal
  · have h : (fun x : mixedEmbedding.mixedSpace K =>
          (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x v) =
        fun x => (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm (x.1 ⟨v, hv⟩) := by
      funext x
      apply (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).injective
      rw [IsometryEquiv.apply_symm_apply]
      have hx := congrArg (fun p : mixedEmbedding.mixedSpace K => p.1 ⟨v, hv⟩)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply x)
      exact hx
    rw [h]
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous.comp
      ((continuous_apply _).comp continuous_fst)
  · have hc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
    have h : (fun x : mixedEmbedding.mixedSpace K =>
          (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x v) =
        fun x => (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).symm
          (x.2 ⟨v, hc⟩) := by
      funext x
      apply (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).injective
      rw [IsometryEquiv.apply_symm_apply]
      have hx := congrArg (fun p : mixedEmbedding.mixedSpace K => p.2 ⟨v, hc⟩)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply x)
      exact hx
    rw [h]
    exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).symm.continuous.comp
      ((continuous_apply _).comp continuous_snd)

end Slice

end RightConvRegularity

attribute [local instance] RightConvRegularity.instNG RightConvRegularity.instNS

private theorem contDiff_cut_integral {α : Type} [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasureOnCompacts μ]
    (Φ : (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) → ℂ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (u₀ : mixedEmbedding.mixedSpace K) (χ : ContDiffBump u₀)
    (wt : α → ℂ) (hwt : Continuous wt)
    (cd : α → (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) × (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K))
    (hcd : Continuous cd)
    (hsupp : ∃ S : Set α, IsCompact S ∧ ∀ u : mixedEmbedding.mixedSpace K, χ u ≠ 0 → ∀ a, a ∉ S →
      wt a * Φ (fun i j => (cd a).1 i j + u * (cd a).2 i j) = 0) (m : ℕ) :
    ContDiff ℝ m fun u : mixedEmbedding.mixedSpace K =>
      ∫ a, wt a * (((χ u : ℝ) : ℂ) * Φ (fun i j => (cd a).1 i j + u * (cd a).2 i j)) ∂μ := by
  let T : α → ℂ →L[ℝ] ℂ := fun a => ContinuousLinearMap.mul ℝ ℂ (wt a)
  have hT : Continuous T := (ContinuousLinearMap.mul ℝ ℂ).continuous.comp hwt
  let Ψ : RightConvRegularity.Par K → ℂ := fun q =>
    ((χ q.2.2 : ℝ) : ℂ) * Φ (fun i j => q.1 i j + q.2.2 * q.2.1 i j)
  have hΨ : ∀ n : ℕ, ContDiff ℝ n Ψ := by
    intro n
    have h1 : ContDiff ℝ n fun q : RightConvRegularity.Par K => ((χ q.2.2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_snd.comp contDiff_snd))
    exact h1.mul ((contDiff_infty.1 hΦ n).comp (RightConvRegularity.contDiff_entries K n))
  let cc : α → RightConvRegularity.Par K := fun a => ((cd a).1, ((cd a).2, 0))
  have hcc : Continuous cc :=
    (continuous_fst.comp hcd).prodMk ((continuous_snd.comp hcd).prodMk continuous_const)
  have hid : ∀ (u : mixedEmbedding.mixedSpace K) (a : α),
      T a (Ψ (cc a + RightConvRegularity.sliceL K u)) =
        wt a * (((χ u : ℝ) : ℂ) * Φ (fun i j => (cd a).1 i j + u * (cd a).2 i j)) := by
    intro u a
    simp [T, Ψ, cc, RightConvRegularity.sliceL_apply]
  have hsupp' : ∀ z₀ : mixedEmbedding.mixedSpace K, ∃ S : Set α, IsCompact S ∧
      ∀ u ∈ Metric.ball z₀ 1, ∀ a, a ∉ S → T a (Ψ (cc a + RightConvRegularity.sliceL K u)) = 0 := by
    intro z₀
    obtain ⟨S, hS, h⟩ := hsupp
    refine ⟨S, hS, fun u _ a ha => ?_⟩
    rw [hid]
    by_cases hχ : χ u = 0
    · simp [hχ]
    · rw [mul_left_comm, h u hχ a ha, mul_zero]
  have hkey : (fun u : mixedEmbedding.mixedSpace K =>
      ∫ a, wt a * (((χ u : ℝ) : ℂ) * Φ (fun i j => (cd a).1 i j + u * (cd a).2 i j)) ∂μ) =
      fun u => ∫ a, T a (Ψ (cc a + RightConvRegularity.sliceL K u)) ∂μ := by
    funext u
    simp_rw [hid]
  rw [hkey]
  exact RightConvRegularity.contDiff_integral_shape (RightConvRegularity.sliceL K) m Ψ hΨ T hT cc hcc hsupp'

private theorem torus_entry_affine {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) (a : R) (i j : Fin 2) :
    (A * Matrix.diagonal ![a, 1] * B) i j =
      (A * Matrix.diagonal ![(0 : R), 1] * B) i j + a * (A * Matrix.diagonal ![(1 : R), 0] * B) i j := by
  have h : (Matrix.diagonal ![a, 1] : Matrix (Fin 2) (Fin 2) R) =
      Matrix.diagonal ![(0 : R), 1] + a • Matrix.diagonal ![(1 : R), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]

private theorem diagOne_val {A : Type*} [CommRing A] (a : Aˣ) :
    ((diagOne a : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) = Matrix.diagonal ![(a : A), 1] := rfl

theorem archTorus_of_isUnit {z : mixedEmbedding.mixedSpace K}
    (hz : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z)) :
    archTorus K z = diagOne (MulEquiv.prodUnits.symm (hz.unit, (1 : (FiniteAdeleRing (𝓞 K) K)ˣ))) := by
  unfold archTorus
  exact dite_eq_left hz

private theorem glArch_archTorus {z : mixedEmbedding.mixedSpace K}
    (hz : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z)) :
    glArch (𝓞 K) K (archTorus K z) = diagOne hz.unit := by
  rw [archTorus_of_isUnit K hz]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem glFin_archTorus {z : mixedEmbedding.mixedSpace K}
    (hz : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z)) : glFin (𝓞 K) K (archTorus K z) = 1 := by
  rw [archTorus_of_isUnit K hz]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

omit [NumberField K] in
private theorem ringEquiv_unit_inv {z : mixedEmbedding.mixedSpace K}
    (hz : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z)) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((hz.unit⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) =
      Ring.inverse z := by
  set u : (InfiniteAdeleRing K)ˣ := hz.unit with hu_def
  have hu : (u : InfiniteAdeleRing K) = (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z := hz.unit_spec
  have hz' : z = InfiniteAdeleRing.ringEquiv_mixedSpace K (u : InfiniteAdeleRing K) := by
    rw [hu, RingEquiv.apply_symm_apply]
  have h₁ :
      z * InfiniteAdeleRing.ringEquiv_mixedSpace K ((u⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) = 1 := by
    rw [hz', ← map_mul, Units.mul_inv, map_one]
  have h₂ :
      InfiniteAdeleRing.ringEquiv_mixedSpace K ((u⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) * z = 1 := by
    rw [hz', ← map_mul, Units.inv_mul, map_one]
  exact (Ring.inverse_unit (⟨z, _, h₁, h₂⟩ : (mixedEmbedding.mixedSpace K)ˣ)).symm

omit [NumberField K] in
private theorem isUnit_symm_ringInverse {u : mixedEmbedding.mixedSpace K} (hu : IsUnit u) :
    IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (Ring.inverse u)) := by
  obtain ⟨w, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact (w⁻¹).isUnit.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toRingHom.toMonoidHom

omit [NumberField K] in
theorem isUnit_of_mem_archUnits {z : mixedEmbedding.mixedSpace K} (hz : z ∈ archUnits K) : IsUnit z := by
  have h : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z) := hz
  have h' := h.map (InfiniteAdeleRing.ringEquiv_mixedSpace K)
  rwa [RingEquiv.apply_symm_apply] at h'

private def torusCD (g₀ : AdelicGL2 (𝓞 K) K) (p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K) :
    (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) × (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) :=
  (fun i j => InfiniteAdeleRing.ringEquiv_mixedSpace K
      (((((glArch (𝓞 K) K g₀)⁻¹ : GL (Fin 2) (InfiniteAdeleRing K)) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) *
        Matrix.diagonal ![(0 : InfiniteAdeleRing K), 1] *
        (glArch (𝓞 K) K ((unipotentGL2 p.1)⁻¹ * p.2) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K))) i j),
   fun i j => InfiniteAdeleRing.ringEquiv_mixedSpace K
      (((((glArch (𝓞 K) K g₀)⁻¹ : GL (Fin 2) (InfiniteAdeleRing K)) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) *
        Matrix.diagonal ![(1 : InfiniteAdeleRing K), 0] *
        (glArch (𝓞 K) K ((unipotentGL2 p.1)⁻¹ * p.2) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K))) i j))

private theorem continuous_torusCD (g₀ : AdelicGL2 (𝓞 K) K) : Continuous (torusCD K g₀) := by
  have he := NumberField.AdelicBox.continuous_ringEquiv_mixedSpace K
  have hu : Continuous (fun x : AdeleRing (𝓞 K) K => unipotentGL2 x) := continuous_unipotentGL2
  have hM : Continuous fun p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K =>
      (glArch (𝓞 K) K ((unipotentGL2 p.1)⁻¹ * p.2) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) :=
    Units.continuous_val.comp ((continuous_glArch (𝓞 K) K).comp ((hu.comp continuous_fst).inv.mul continuous_snd))
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun i => continuous_pi fun j => he.comp ((continuous_const.matrix_mul hM).matrix_elem i j)
  · exact continuous_pi fun i => continuous_pi fun j => he.comp ((continuous_const.matrix_mul hM).matrix_elem i j)

private theorem slice_eq (z : mixedEmbedding.mixedSpace K) (g₀ : AdelicGL2 (𝓞 K) K) (x : AdeleRing (𝓞 K) K)
    (y : AdelicGL2 (𝓞 K) K) :
    (unipotentGL2 x * (archTorus K z * g₀))⁻¹ * y = g₀⁻¹ * ((archTorus K z)⁻¹ * ((unipotentGL2 x)⁻¹ * y)) := by
  simp only [_root_.mul_inv_rev, mul_assoc]

private theorem archEntries_torus_slice {z : mixedEmbedding.mixedSpace K}
    (hz : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z)) (g₀ : AdelicGL2 (𝓞 K) K)
    (p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K) :
    archEntries K (glArch (𝓞 K) K ((unipotentGL2 p.1 * (archTorus K z * g₀))⁻¹ * p.2)) =
      fun i j => (torusCD K g₀ p).1 i j + Ring.inverse z * (torusCD K g₀ p).2 i j := by
  funext i j
  rw [archEntries_apply, slice_eq, map_mul, map_mul, map_inv, map_inv, glArch_archTorus K hz, ← map_inv diagOne,
    Units.val_mul, Units.val_mul, diagOne_val, ← Matrix.mul_assoc, torus_entry_affine, map_add,
    map_mul (InfiniteAdeleRing.ringEquiv_mixedSpace K), ringEquiv_unit_inv K hz]
  rfl

private theorem glFin_torus_slice {z : mixedEmbedding.mixedSpace K}
    (hz : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z)) (g₀ : AdelicGL2 (𝓞 K) K)
    (p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K) :
    glFin (𝓞 K) K ((unipotentGL2 p.1 * (archTorus K z * g₀))⁻¹ * p.2) =
      (glFin (𝓞 K) K g₀)⁻¹ * glFin (𝓞 K) K ((unipotentGL2 p.1)⁻¹ * p.2) := by
  rw [slice_eq, map_mul, map_mul, map_inv, map_inv, glFin_archTorus K hz, inv_one, one_mul]

private theorem prodUnits_symm_val {M N : Type*} [Monoid M] [Monoid N] (a : Mˣ) (b : Nˣ) :
    ((MulEquiv.prodUnits.symm (a, b) : (M × N)ˣ) : M × N) = ((a : M), (b : N)) := rfl

private theorem prodUnits_symm_inv_val {M N : Type*} [Monoid M] [Monoid N] (a : Mˣ) (b : Nˣ) :
    (((MulEquiv.prodUnits.symm (a, b) : (M × N)ˣ)⁻¹ : (M × N)ˣ) : M × N) = (((a⁻¹ : Mˣ) : M), ((b⁻¹ : Nˣ) : N)) :=
  rfl

private def torusVal (z : mixedEmbedding.mixedSpace K) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K) :=
  Matrix.diagonal ![(((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z, 1) : AdeleRing (𝓞 K) K), 1]

private theorem continuous_torusVal : Continuous (torusVal K) := by
  have hsymm := RightConvRegularity.continuous_symm_ringEquiv_mixedSpace K
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  fin_cases i
  · exact hsymm.prodMk (continuous_const (y := (1 : FiniteAdeleRing (𝓞 K) K)))
  · exact continuous_const (y := (1 : AdeleRing (𝓞 K) K))

private theorem torusVal_eq {z : mixedEmbedding.mixedSpace K} (hz : z ∈ archUnits K) :
    ((archTorus K z : AdelicGL2 (𝓞 K) K) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) = torusVal K z := by
  have hz' : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z) := hz
  rw [archTorus_of_isUnit K hz', diagOne_val, prodUnits_symm_val, IsUnit.unit_spec]
  rfl

private theorem torusVal_inv_eq {z : mixedEmbedding.mixedSpace K} (hz : z ∈ archUnits K) :
    (((archTorus K z)⁻¹ : AdelicGL2 (𝓞 K) K) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) =
      torusVal K (Ring.inverse z) := by
  have hz' : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z) := hz
  have h1 : (diagOne (MulEquiv.prodUnits.symm (hz'.unit, (1 : (FiniteAdeleRing (𝓞 K) K)ˣ))) : AdelicGL2 (𝓞 K) K)⁻¹ =
      diagOne (MulEquiv.prodUnits.symm (hz'.unit, (1 : (FiniteAdeleRing (𝓞 K) K)ˣ)))⁻¹ :=
    (map_inv diagOne _).symm
  rw [archTorus_of_isUnit K hz']
  refine (congrArg Units.val h1).trans ?_
  rw [diagOne_val, prodUnits_symm_inv_val, torusVal, ← ringEquiv_unit_inv K hz', RingEquiv.symm_apply_apply]
  rfl

omit [NumberField K] in
private theorem coords_ne_zero_of_isUnit {z : mixedEmbedding.mixedSpace K} (hz : IsUnit z) :
    (∀ v, z.1 v ≠ 0) ∧ ∀ w, z.2 w ≠ 0 := by
  obtain ⟨h1, h2⟩ := Prod.isUnit_iff.1 hz
  exact ⟨fun v => (Pi.isUnit_iff.1 h1 v).ne_zero, fun w => (Pi.isUnit_iff.1 h2 w).ne_zero⟩

private def coordInv (z : mixedEmbedding.mixedSpace K) : mixedEmbedding.mixedSpace K :=
  (fun v => (z.1 v)⁻¹, fun w => (z.2 w)⁻¹)

omit [NumberField K] in
private theorem ringInverse_eq_coordInv {z : mixedEmbedding.mixedSpace K} (hz : IsUnit z) :
    Ring.inverse z = coordInv K z := by
  obtain ⟨h1, h2⟩ := coords_ne_zero_of_isUnit K hz
  obtain ⟨u, rfl⟩ := hz
  rw [Ring.inverse_unit]
  refine Units.inv_eq_of_mul_eq_one_right (Prod.ext (funext fun v => ?_) (funext fun w => ?_))
  · exact mul_inv_cancel₀ (h1 v)
  · exact mul_inv_cancel₀ (h2 w)

omit [NumberField K] in
private theorem mem_archUnits_iff {z : mixedEmbedding.mixedSpace K} : z ∈ archUnits K ↔ IsUnit z :=
  ⟨fun hz => (RingEquiv.apply_symm_apply (InfiniteAdeleRing.ringEquiv_mixedSpace K) z) ▸
      hz.map (InfiniteAdeleRing.ringEquiv_mixedSpace K),
    fun hz => hz.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toRingHom.toMonoidHom⟩

private theorem isOpen_setOf_isUnit : IsOpen {z : mixedEmbedding.mixedSpace K | IsUnit z} := by
  have hset : {z : mixedEmbedding.mixedSpace K | IsUnit z} =
      (⋂ v, {z : mixedEmbedding.mixedSpace K | z.1 v ≠ 0}) ∩ ⋂ w, {z : mixedEmbedding.mixedSpace K | z.2 w ≠ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Prod.isUnit_iff, Pi.isUnit_iff,
      isUnit_iff_ne_zero]
  rw [hset]
  exact (isOpen_iInter_of_finite fun v =>
      isOpen_ne_fun ((continuous_apply v).comp continuous_fst) continuous_const).inter
    (isOpen_iInter_of_finite fun w => isOpen_ne_fun ((continuous_apply w).comp continuous_snd) continuous_const)

open scoped Classical in
private theorem contDiffAt_ringInverse_of_isUnit {n : WithTop ℕ∞} {z : mixedEmbedding.mixedSpace K}
    (hz : IsUnit z) :
    ContDiffAt ℝ n (Ring.inverse : mixedEmbedding.mixedSpace K → mixedEmbedding.mixedSpace K) z := by
  obtain ⟨h1, h2⟩ := coords_ne_zero_of_isUnit K hz
  have hc : ContDiffAt ℝ n (fun u : mixedEmbedding.mixedSpace K =>
      ((fun v => (u.1 v)⁻¹, fun w => (u.2 w)⁻¹) : mixedEmbedding.mixedSpace K)) z := by
    refine ContDiffAt.prodMk (contDiffAt_pi.2 fun v => ?_) (contDiffAt_pi.2 fun w => ?_)
    · have hf : ContDiffAt ℝ n (fun u : mixedEmbedding.mixedSpace K => u.1 v) z :=
        ((ContinuousLinearMap.proj v : (_ → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffAt
      exact (contDiffAt_inv ℝ (h1 v)).comp z hf
    · have hf : ContDiffAt ℝ n (fun u : mixedEmbedding.mixedSpace K => u.2 w) z :=
        ((ContinuousLinearMap.proj w : (_ → ℂ) →L[ℝ] ℂ).contDiff.comp contDiff_snd).contDiffAt
      exact (contDiffAt_inv ℝ (h2 w)).comp z hf
  refine hc.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem ((isOpen_setOf_isUnit K).mem_nhds hz) fun u hu => ?_)
  exact ringInverse_eq_coordInv K hu

theorem continuousOn_ringInverse_archUnits :
    ContinuousOn (Ring.inverse : mixedEmbedding.mixedSpace K → mixedEmbedding.mixedSpace K) (archUnits K) :=
  fun _ hz =>
    (contDiffAt_ringInverse_of_isUnit K (n := 1) (isUnit_of_mem_archUnits K hz)).continuousAt.continuousWithinAt

private theorem continuousOn_archTorus : ContinuousOn (archTorus K) (archUnits K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_torusVal K).comp continuous_subtype_val).congr fun z => (torusVal_eq K z.2).symm
  · have h : Continuous fun z : archUnits K => torusVal K (Ring.inverse (z : mixedEmbedding.mixedSpace K)) :=
      (continuous_torusVal K).comp (continuousOn_iff_continuous_domRestrict.1 (continuousOn_ringInverse_archUnits K))
    exact h.congr fun z => (torusVal_inv_eq K z.2).symm

theorem isOpen_archUnits : IsOpen (archUnits K) := by
  have h : archUnits K = {z : mixedEmbedding.mixedSpace K | IsUnit z} := Set.ext fun _ => mem_archUnits_iff K
  rw [h]
  exact isOpen_setOf_isUnit K

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar RightConvRegularity.instNG RightConvRegularity.instNS
omit [NumberField K] in
private theorem ringInverse_mem_archUnits {u : mixedEmbedding.mixedSpace K} (hu : IsUnit u) :
    Ring.inverse u ∈ archUnits K :=
  isUnit_symm_ringInverse K hu

omit [NumberField K] in
private theorem ringInverse_ringInverse {u : mixedEmbedding.mixedSpace K} (hu : IsUnit u) :
    Ring.inverse (Ring.inverse u) = u := by
  obtain ⟨w, rfl⟩ := hu
  rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]

private def boxMeasure (D : Set (AdelicGL2 (𝓞 K) K)) : Measure (AdeleRing (𝓞 K) K) := (pinsOf K D).ν

private theorem isProbabilityMeasure_boxMeasure (D : Set (AdelicGL2 (𝓞 K) K)) :
    IsProbabilityMeasure (boxMeasure K D) :=
  isProbabilityMeasure_pins_ν K D

private theorem whittakerCoefficient_eq_integral_boxMeasure (D : Set (AdelicGL2 (𝓞 K) K))
    (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (f : AdelicGL2 (𝓞 K) K → ℂ) (α : K) (g : AdelicGL2 (𝓞 K) K) :
    whittakerCoefficient K (pinsOf K D) ψ f α g =
      ∫ x, f (unipotentGL2 x * g) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) α * x)) ∂boxMeasure K D :=
  rfl

private def sliceWeight (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (φ : AdelicGL2 (𝓞 K) K → ℂ)
    (ff : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) → ℂ) (χ₀ : AdeleRing (𝓞 K) K → ℝ) (g₀ : AdelicGL2 (𝓞 K) K)
    (p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K) : ℂ :=
  ((χ₀ p.1 : ℝ) : ℂ) * ψ (-(algebraMap K (AdeleRing (𝓞 K) K) (1 : K) * p.1)) *
    (φ p.2 * ff ((glFin (𝓞 K) K g₀)⁻¹ * glFin (𝓞 K) K ((unipotentGL2 p.1)⁻¹ * p.2)))

private theorem continuous_sliceWeight {ψ : AddChar (AdeleRing (𝓞 K) K) ℂ}
    (hψ : IsGlobalAddChar K ψ) {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : Continuous φ)
    {ff : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) → ℂ} (hff : Continuous ff) {χ₀ : AdeleRing (𝓞 K) K → ℝ}
    (hχ₀ : Continuous χ₀) (g₀ : AdelicGL2 (𝓞 K) K) : Continuous (sliceWeight K ψ φ ff χ₀ g₀) := by
  have hu : Continuous (fun x : AdeleRing (𝓞 K) K => unipotentGL2 x) := continuous_unipotentGL2
  refine ((Complex.continuous_ofReal.comp (hχ₀.comp continuous_fst)).mul
    (hψ.continuous.comp ((continuous_const.mul continuous_fst).neg))).mul ((hφ.comp continuous_snd).mul ?_)
  exact hff.comp (continuous_const.mul ((continuous_glFin (𝓞 K) K).comp ((hu.comp continuous_fst).inv.mul
    continuous_snd)))

private theorem slice_integrand_eq (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (φ : AdelicGL2 (𝓞 K) K → ℂ) {F : AdelicGL2 (𝓞 K) K → ℂ} {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ}
    {ff : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) → ℂ} {Φ : (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) → ℂ}
    (hfaΦ : ∀ g, fa g = Φ (archEntries K g)) (hFeq : ∀ y, F y = fa (glArch (𝓞 K) K y) * ff (glFin (𝓞 K) K y))
    (χ₀ : AdeleRing (𝓞 K) K → ℝ) (g₀ : AdelicGL2 (𝓞 K) K) {z : mixedEmbedding.mixedSpace K} (hz : z ∈ archUnits K)
    (p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K) :
    sliceWeight K ψ φ ff χ₀ g₀ p *
        Φ (fun i j => (torusCD K g₀ p).1 i j + Ring.inverse z * (torusCD K g₀ p).2 i j) =
      ((χ₀ p.1 : ℝ) : ℂ) * (ψ (-(algebraMap K (AdeleRing (𝓞 K) K) (1 : K) * p.1)) *
        (φ p.2 * F ((unipotentGL2 p.1 * (archTorus K z * g₀))⁻¹ * p.2))) := by
  have hz' : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z) := hz
  rw [hFeq, hfaΦ, archEntries_torus_slice K hz', glFin_torus_slice K hz']
  simp only [sliceWeight]
  ring

private theorem slice_vanishes (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ) (φ : AdelicGL2 (𝓞 K) K → ℂ)
    {F : AdelicGL2 (𝓞 K) K → ℂ} (hFc : HasCompactSupport F) {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ}
    {ff : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) → ℂ} {Φ : (Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) → ℂ}
    (hfaΦ : ∀ g, fa g = Φ (archEntries K g)) (hFeq : ∀ y, F y = fa (glArch (𝓞 K) K y) * ff (glFin (𝓞 K) K y))
    {χ₀ : AdeleRing (𝓞 K) K → ℝ} (hχ₀ : HasCompactSupport χ₀) (g₀ : AdelicGL2 (𝓞 K) K)
    {B : Set (mixedEmbedding.mixedSpace K)} (hB : IsCompact B) (hBu : ∀ u ∈ B, IsUnit u) :
    ∃ S : Set (AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K), IsCompact S ∧ ∀ u ∈ B, ∀ p, p ∉ S →
      sliceWeight K ψ φ ff χ₀ g₀ p * Φ (fun i j => (torusCD K g₀ p).1 i j + u * (torusCD K g₀ p).2 i j) = 0 := by
  have hTc : IsCompact ((archTorus K ∘ Ring.inverse) '' B) := by
    refine hB.image_of_continuousOn ?_
    refine (continuousOn_archTorus K).comp ((continuousOn_ringInverse_archUnits K).mono fun u hu => ?_) fun u hu =>
      ringInverse_mem_archUnits K (hBu u hu)
    exact (hBu u hu).map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toRingHom.toMonoidHom
  refine ⟨(fun q : AdeleRing (𝓞 K) K × (AdelicGL2 (𝓞 K) K × AdelicGL2 (𝓞 K) K) =>
      (q.1, unipotentGL2 q.1 * (q.2.1 * g₀) * q.2.2)) '' (tsupport χ₀ ×ˢ (((archTorus K ∘ Ring.inverse) '' B) ×ˢ
        tsupport F)), ?_, ?_⟩
  · refine (hχ₀.isCompact.prod (hTc.prod hFc.isCompact)).image ?_
    have hu : Continuous (fun x : AdeleRing (𝓞 K) K => unipotentGL2 x) := continuous_unipotentGL2
    exact continuous_fst.prodMk (((hu.comp continuous_fst).mul ((continuous_fst.comp continuous_snd).mul
      continuous_const)).mul (continuous_snd.comp continuous_snd))
  · intro u hu p hp
    have hzmem : Ring.inverse u ∈ archUnits K := ringInverse_mem_archUnits K (hBu u hu)
    have hkey := slice_integrand_eq K ψ φ hfaΦ hFeq χ₀ g₀ hzmem p
    rw [ringInverse_ringInverse K (hBu u hu)] at hkey
    rw [hkey]
    by_cases hx : χ₀ p.1 = 0
    · simp [hx]
    have hFs : F ((unipotentGL2 p.1 * (archTorus K (Ring.inverse u) * g₀))⁻¹ * p.2) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      apply hp
      refine ⟨(p.1, (archTorus K (Ring.inverse u), (unipotentGL2 p.1 * (archTorus K (Ring.inverse u) * g₀))⁻¹ * p.2)),
        ⟨subset_tsupport _ hx, ⟨⟨u, hu, rfl⟩, hs⟩⟩, ?_⟩
      dsimp only
      rw [mul_inv_cancel_left]
    rw [hFs, mul_zero, mul_zero, mul_zero]

theorem archTorusSmooth_rightConv (D : Set (AdelicGL2 (𝓞 K) K)) (ψ : AddChar (AdeleRing (𝓞 K) K) ℂ)
    (hψ : IsGlobalAddChar K ψ) (N : Ideal (𝓞 K)) {U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))}
    {F : AdelicGL2 (𝓞 K) K → ℂ} (hF : IsSmoothingKernel K N U F) {φ : AdelicGL2 (𝓞 K) K → ℂ} (hφ : Continuous φ)
    (g₀ : AdelicGL2 (𝓞 K) K) : ArchTorusSmooth K D ψ (rightConv K φ F) g₀ := by
  have hfact : IsFactorizableTestFn K F := isFactorizableTestFn_of_isSmoothingKernel K hF
  have hFc : HasCompactSupport F := (continuous_and_hasCompactSupport_of_isFactorizableTestFn K F hfact).2
  obtain ⟨fa, ff, ⟨⟨Φ, hΦ, hfaΦ⟩, -⟩, ⟨hff, -⟩, hFeq⟩ := hfact
  obtain ⟨C₀, hC₀, hboxC₀⟩ := NumberField.AdelicBox.exists_isCompact_adelicBox_subset K
  obtain ⟨χc, hχone, -, hχc', -⟩ :=
    exists_continuous_one_zero_of_isCompact hC₀ isClosed_empty (Set.disjoint_empty C₀)
  have hχcont : Continuous fun x => χc x := χc.continuous
  have hχcs : HasCompactSupport fun x => χc x := hχc'
  haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) := NumberField.AdeleRing.secondCountableTopology K
  haveI := secondCountable_adelicGL2 K
  haveI := sigmaFinite_adelicGLHaar K
  haveI := isProbabilityMeasure_boxMeasure K D
  have hwt : Continuous (sliceWeight K ψ φ ff (fun x => χc x) g₀) :=
    continuous_sliceWeight K hψ hφ hff.continuous hχcont g₀
  have hent : ∀ u : mixedEmbedding.mixedSpace K, Continuous fun p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K =>
      Φ (fun i j => (torusCD K g₀ p).1 i j + u * (torusCD K g₀ p).2 i j) := by
    intro u
    refine hΦ.continuous.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    have h1 : Continuous fun p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K => (torusCD K g₀ p).1 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp (continuous_torusCD K g₀)))
    have h2 : Continuous fun p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K => (torusCD K g₀ p).2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp (continuous_torusCD K g₀)))
    exact h1.add (continuous_const.mul h2)
  set G : mixedEmbedding.mixedSpace K → ℂ := fun u =>
    ∫ p, sliceWeight K ψ φ ff (fun x => χc x) g₀ p *
        Φ (fun i j => (torusCD K g₀ p).1 i j + u * (torusCD K g₀ p).2 i j)
      ∂((boxMeasure K D).prod (AdelicHaar.adelicGLHaar (Fin 2) (𝓞 K) K)) with hG_def
  have hid : ∀ z ∈ archUnits K,
      whittakerCoefficient K (pinsOf K D) ψ (rightConv K φ F) 1 (archTorus K z * g₀) = G (Ring.inverse z) := by
    intro z hz
    have hzu : IsUnit (Ring.inverse z) := by
      obtain ⟨w, rfl⟩ := isUnit_of_mem_archUnits K hz
      rw [Ring.inverse_unit]
      exact (w⁻¹).isUnit
    obtain ⟨S, hS, hvan⟩ := slice_vanishes K ψ φ hFc hfaΦ hFeq hχcs g₀ (isCompact_singleton (x := Ring.inverse z))
      (fun u hu => by rw [Set.mem_singleton_iff.1 hu]; exact hzu)
    have hint : Integrable (fun p : AdeleRing (𝓞 K) K × AdelicGL2 (𝓞 K) K =>
        sliceWeight K ψ φ ff (fun x => χc x) g₀ p *
          Φ (fun i j => (torusCD K g₀ p).1 i j + Ring.inverse z * (torusCD K g₀ p).2 i j))
        ((boxMeasure K D).prod (AdelicHaar.adelicGLHaar (Fin 2) (𝓞 K) K)) :=
      (hwt.mul (hent _)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hS fun p hp => hvan _ (Set.mem_singleton _) p hp)
    rw [hG_def]
    simp only
    rw [integral_prod _ hint, whittakerCoefficient_eq_integral_boxMeasure]
    refine integral_congr_ae ?_
    have hbox : ∀ᵐ x ∂boxMeasure K D, x ∈ adelicBox K := by
      show ∀ᵐ x ∂(pinsOf K D).ν, x ∈ adelicBox K
      rw [productionPinsOf_ν]
      exact ProbabilityTheory.ae_cond_mem (NumberField.AdelicBox.measurableSet_adelicBox K)
    filter_upwards [hbox] with x hx
    have hone : χc x = 1 := by simpa using hχone (hboxC₀ hx)
    simp_rw [slice_integrand_eq K ψ φ hfaΦ hFeq (fun x => χc x) g₀ hz, hone, Complex.ofReal_one, one_mul]
    rw [integral_const_mul, mul_comm]
    congr 1
    rw [← integral_mul_left_eq_self (μ := AdelicHaar.adelicGLHaar (Fin 2) (𝓞 K) K)
      (fun y => φ y * F ((unipotentGL2 x * (archTorus K z * g₀))⁻¹ * y)) (unipotentGL2 x * (archTorus K z * g₀))]
    simp only [inv_mul_cancel_left]
    rfl
  have hGsmooth : ∀ (m : ℕ) (u₀ : mixedEmbedding.mixedSpace K), IsUnit u₀ → ContDiffAt ℝ m G u₀ := by
    intro m u₀ hu₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOf_isUnit K) u₀ hu₀
    let χ : ContDiffBump u₀ := ⟨r / 2, 3 / 4 * r, by positivity, by linarith⟩
    have hχunits : ∀ u ∈ Metric.closedBall u₀ χ.rOut, IsUnit u := by
      intro u hu
      have hlt : χ.rOut < r := by
        show 3 / 4 * r < r
        linarith
      exact hball (Metric.closedBall_subset_ball hlt hu)
    obtain ⟨S, hS, hvan⟩ :=
      slice_vanishes K ψ φ hFc hfaΦ hFeq hχcs g₀ (isCompact_closedBall u₀ χ.rOut) hχunits
    have hsupp : ∀ u : mixedEmbedding.mixedSpace K, χ u ≠ 0 → u ∈ Metric.closedBall u₀ χ.rOut := by
      intro u hu
      have h := Function.mem_support.2 hu
      rw [χ.support_eq] at h
      exact Metric.ball_subset_closedBall h
    have hcut := contDiff_cut_integral K ((boxMeasure K D).prod (AdelicHaar.adelicGLHaar (Fin 2) (𝓞 K) K)) Φ hΦ u₀ χ
      (sliceWeight K ψ φ ff (fun x => χc x) g₀) hwt (torusCD K g₀) (continuous_torusCD K g₀)
      ⟨S, hS, fun u hu p hp => hvan u (hsupp u hu) p hp⟩ m
    refine hcut.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds u₀ χ.rIn_pos] with u hu
    rw [hG_def]
    simp only
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)]
    simp only [Complex.ofReal_one, one_mul]
  unfold ArchTorusSmooth
  refine contDiffOn_infty.2 fun m => ?_
  intro z hz
  obtain ⟨w, hw⟩ := isUnit_of_mem_archUnits K hz
  have hzu : IsUnit (Ring.inverse z) := by
    rw [← hw, Ring.inverse_unit]
    exact (w⁻¹).isUnit
  have hinv : ContDiffWithinAt ℝ m (Ring.inverse : mixedEmbedding.mixedSpace K → mixedEmbedding.mixedSpace K)
      (archUnits K) z := by
    exact (contDiffAt_ringInverse_of_isUnit K ⟨w, hw⟩).contDiffWithinAt
  exact ((hGsmooth m _ hzu).comp_contDiffWithinAt z hinv).congr_of_mem (fun y hy => hid y hy) hz

variable {K}

end AutomorphicForm
