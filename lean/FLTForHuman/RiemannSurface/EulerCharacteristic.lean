/-
# Euler characteristic and the divisor six-term sequence

This file develops the complex-linear refinement of the concrete finite-cover Čech
cohomology from `Sheaves.lean` / `SixTerm.lean`, and applies it to the short exact
sequence

  `0 → O_X(D) → O_X(D + P) → ℂ_P → 0`.

The main results are:

* generic complex vector-space structures on the Čech groups of a sheaf whose sections
  carry compatible complex module structures (`LinearSheaf`), together with linear
  versions of `δ⁰`, `δ¹`, the induced maps on `H⁰`/`H¹`, and the connecting map;
* the alternating-dimension (Euler characteristic) step
  `dim H⁰(𝒰, O(D+P)) - dim H⁰(𝒰, O(D)) + dim H¹(𝒰, O(D)) - dim H¹(𝒰, O(D+P)) = 1`
  on the principal-part cover, conditional on the two Čech `H¹` groups being
  finite-dimensional;
* the comparison of `H⁰` on a cover with the Riemann–Roch space `L(D)`.

The finite-dimensionality of `H⁰` is available unconditionally for a function field over
`ℂ` via the existing Riemann–Roch development (`riemannRoch_and_constantsAreBase`), so
the only explicit hypotheses in the divisor Euler step are the finite-dimensionality of
the two cover-dependent `H¹` groups.
-/
module

public import FLTForHuman.RiemannSurface.SixTerm
public import FLTForHuman.AlgebraicCurve.ResidueTheorem.FromFunctionField
public import FLTForHuman.AlgebraicCurve.Canonical.PolarDifferentials
public import FLTForHuman.AlgebraicCurve.Genus.Index

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology
open TopologicalSpace

namespace RiemannSurface.EulerCharacteristic

open RiemannSurface.Sheaf
open RiemannSurface.SixTerm

variable {X : Type} [TopologicalSpace X]

/-! ## Complex-linear sheaves -/

/-- A complex-linear structure on a concrete sheaf of abelian groups: each section
group is a complex vector space and the restriction maps are complex linear. -/
class LinearSheaf (ℱ : AbSheaf X) where
  /-- The complex module structure on sections over each open set. -/
  module : ∀ U : Opens X, Module ℂ (ℱ.sections U)
  /-- Restrictions are complex linear. -/
  res_smul : ∀ {U V : Opens X} (h : V ≤ U) (c : ℂ) (s : ℱ.sections U),
    letI : Module ℂ (ℱ.sections U) := module U
    letI : Module ℂ (ℱ.sections V) := module V
    ℱ.res h (c • s) = c • (ℱ.res h s)

noncomputable instance linearSheafModule (ℱ : AbSheaf X) [LinearSheaf ℱ] (U : Opens X) :
    Module ℂ (ℱ.sections U) :=
  LinearSheaf.module (ℱ := ℱ) U

/-- A complex-linear morphism of concrete sheaves. -/
class LinearSheafHom (ℱ 𝒢 : AbSheaf X) [LinearSheaf ℱ] [LinearSheaf 𝒢]
    (φ : SheafHom ℱ 𝒢) : Prop where
  /-- The map on sections over each open set is complex linear. -/
  app_smul : ∀ (U : Opens X) (c : ℂ) (s : ℱ.sections U),
    φ.app U (c • s) = c • φ.app U s

/-! ## Čech cochains and cohomology as complex vector spaces -/

variable {ℱ : AbSheaf X} [LinearSheaf ℱ]
variable {𝒢 : AbSheaf X} [LinearSheaf 𝒢]
variable (𝒰 : FiniteCover X)

noncomputable instance cochain0Module : Module ℂ (Cochain0 ℱ 𝒰) := inferInstance
noncomputable instance cochain1Module : Module ℂ (Cochain1 ℱ 𝒰) := inferInstance
noncomputable instance cochain2Module : Module ℂ (Cochain2 ℱ 𝒰) := inferInstance

/-- `δ⁰` as a complex-linear map. -/
noncomputable def cechDelta0Linear : Cochain0 ℱ 𝒰 →ₗ[ℂ] Cochain1 ℱ 𝒰 where
  toFun := cechDelta0 ℱ 𝒰
  map_add' := (cechDelta0 ℱ 𝒰).map_add
  map_smul' c x := by
    funext i j
    simp only [Pi.smul_apply]
    change ℱ.res inf_le_right (c • x j) - ℱ.res inf_le_left (c • x i) =
      c • (ℱ.res inf_le_right (x j) - ℱ.res inf_le_left (x i))
    rw [LinearSheaf.res_smul inf_le_right c (x j),
      LinearSheaf.res_smul inf_le_left c (x i), smul_sub]

/-- `δ¹` as a complex-linear map. -/
noncomputable def cechDelta1Linear : Cochain1 ℱ 𝒰 →ₗ[ℂ] Cochain2 ℱ 𝒰 where
  toFun := cechDelta1 ℱ 𝒰
  map_add' := (cechDelta1 ℱ 𝒰).map_add
  map_smul' c x := by
    funext i j k
    simp only [Pi.smul_apply]
    change ℱ.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c • x j k)
        - ℱ.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c • x i k)
        + ℱ.res inf_le_left (c • x i j) =
      c • (ℱ.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (x j k)
        - ℱ.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (x i k)
        + ℱ.res inf_le_left (x i j))
    rw [LinearSheaf.res_smul (le_inf (inf_le_left.trans inf_le_right) inf_le_right) c (x j k),
      LinearSheaf.res_smul (le_inf (inf_le_left.trans inf_le_left) inf_le_right) c (x i k),
      LinearSheaf.res_smul inf_le_left c (x i j), smul_add, smul_sub]

/-- The module structure on the Čech `1`-cocycles. -/
noncomputable instance cechDelta1KerModule :
    Module ℂ (cechDelta1 ℱ 𝒰).ker :=
  inferInstanceAs (Module ℂ (LinearMap.ker (cechDelta1Linear (ℱ := ℱ) 𝒰)))

/-- The complex vector space structure on Čech `H⁰`.  It is the module structure of the
kernel of the linear differential `δ⁰`; this is definitionally the same subtype as
`CechH0`. -/
noncomputable instance cechH0Module : Module ℂ (CechH0 ℱ 𝒰) :=
  inferInstanceAs (Module ℂ (LinearMap.ker (cechDelta0Linear (ℱ := ℱ) 𝒰)))

/-- The complex-linear coboundary submodule inside the Čech `1`-cocycles. -/
noncomputable def coboundarySubmodule :
    Submodule ℂ (LinearMap.ker (cechDelta1Linear (ℱ := ℱ) 𝒰)) where
  carrier := { z | ∃ c : Cochain0 ℱ 𝒰, cechDelta0 ℱ 𝒰 c = z.1 }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro z w ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    simp [map_add, hc, hd]
  smul_mem' := by
    rintro c z ⟨d, hd⟩
    refine ⟨c • d, ?_⟩
    have hz : ((c • z : ↥(LinearMap.ker (cechDelta1Linear (ℱ := ℱ) 𝒰))) :
        Cochain1 ℱ 𝒰) = c • (z : Cochain1 ℱ 𝒰) := rfl
    rw [hz]
    have hmap : cechDelta0 ℱ 𝒰 (c • d) = c • cechDelta0 ℱ 𝒰 d := by
      change (cechDelta0Linear (ℱ := ℱ) 𝒰) (c • d) =
        c • (cechDelta0Linear (ℱ := ℱ) 𝒰) d
      rw [map_smul]
    rw [hmap, hd]

/-- The complex vector space structure on Čech `H¹`, as the quotient of the linear
cocycles by the linear coboundaries. -/
noncomputable instance cechH1Module : Module ℂ (CechH1 ℱ 𝒰) :=
  inferInstanceAs (Module ℂ
    ((LinearMap.ker (cechDelta1Linear (ℱ := ℱ) 𝒰)) ⧸
      coboundarySubmodule (ℱ := ℱ) 𝒰))

@[simp]
lemma cechH0_smul_val (c : ℂ) (h : CechH0 ℱ 𝒰) :
    (c • h : CechH0 ℱ 𝒰).1 = c • h.1 := rfl

@[simp]
lemma cechH1_mk_smul (c : ℂ) (z : (cechDelta1 ℱ 𝒰).ker) :
    (QuotientAddGroup.mk (c • z) : CechH1 ℱ 𝒰) =
      c • (QuotientAddGroup.mk z : CechH1 ℱ 𝒰) := rfl

lemma cechDelta0Linear_apply (x : Cochain0 ℱ 𝒰) :
    cechDelta0Linear (ℱ := ℱ) 𝒰 x = cechDelta0 ℱ 𝒰 x := rfl

lemma cechDelta1Linear_apply (x : Cochain1 ℱ 𝒰) :
    cechDelta1Linear (ℱ := ℱ) 𝒰 x = cechDelta1 ℱ 𝒰 x := rfl

lemma cochain0Map_smul (φ : SheafHom ℱ 𝒢) [LinearSheafHom ℱ 𝒢 φ]
    (c : ℂ) (x : Cochain0 ℱ 𝒰) :
    cochain0Map φ 𝒰 (c • x) = c • cochain0Map φ 𝒰 x := by
  funext i
  exact LinearSheafHom.app_smul (φ := φ) (𝒰.U i) c (x i)

lemma cochain1Map_smul (φ : SheafHom ℱ 𝒢) [LinearSheafHom ℱ 𝒢 φ]
    (c : ℂ) (x : Cochain1 ℱ 𝒰) :
    cochain1Map φ 𝒰 (c • x) = c • cochain1Map φ 𝒰 x := by
  funext i j
  exact LinearSheafHom.app_smul (φ := φ) (𝒰.U i ⊓ 𝒰.U j) c (x i j)

/-! ## Linearity of the induced maps on Čech cohomology -/

/-- The induced map on degree-zero cochains is complex linear. -/
noncomputable def cochain0MapLinear (φ : SheafHom ℱ 𝒢) [LinearSheafHom ℱ 𝒢 φ] :
    Cochain0 ℱ 𝒰 →ₗ[ℂ] Cochain0 𝒢 𝒰 where
  toFun := cochain0Map φ 𝒰
  map_add' := (cochain0Map φ 𝒰).map_add
  map_smul' c x := by
    funext i
    exact LinearSheafHom.app_smul (φ := φ) (𝒰.U i) c (x i)

/-- The induced map on degree-one cochains is complex linear. -/
noncomputable def cochain1MapLinear (φ : SheafHom ℱ 𝒢) [LinearSheafHom ℱ 𝒢 φ] :
    Cochain1 ℱ 𝒰 →ₗ[ℂ] Cochain1 𝒢 𝒰 where
  toFun := cochain1Map φ 𝒰
  map_add' := (cochain1Map φ 𝒰).map_add
  map_smul' c x := by
    funext i j
    exact LinearSheafHom.app_smul (φ := φ) (𝒰.U i ⊓ 𝒰.U j) c (x i j)

/-- The induced map on Čech `H⁰` is complex linear. -/
noncomputable def cechH0MapLinear (φ : SheafHom ℱ 𝒢) [LinearSheafHom ℱ 𝒢 φ] :
    CechH0 ℱ 𝒰 →ₗ[ℂ] CechH0 𝒢 𝒰 where
  toFun := cechH0Map φ 𝒰
  map_add' := (cechH0Map φ 𝒰).map_add
  map_smul' c h := by
    apply Subtype.ext
    change cochain0Map φ 𝒰 (c • h.1) = c • cochain0Map φ 𝒰 h.1
    exact cochain0Map_smul 𝒰 φ c h.1

/-- The induced map on Čech `H¹` is complex linear. -/
noncomputable def cechH1MapLinear (φ : SheafHom ℱ 𝒢) [LinearSheafHom ℱ 𝒢 φ] :
    CechH1 ℱ 𝒰 →ₗ[ℂ] CechH1 𝒢 𝒰 where
  toFun := cechH1Map φ 𝒰
  map_add' := (cechH1Map φ 𝒰).map_add
  map_smul' c q := by
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      change cechH1Map φ 𝒰 (c • (QuotientAddGroup.mk z : CechH1 ℱ 𝒰)) =
        c • cechH1Map φ 𝒰 (QuotientAddGroup.mk z : CechH1 ℱ 𝒰)
      rw [← cechH1_mk_smul, cechH1Map_mk, cechH1Map_mk]
      have hc : cechCocycleMap φ 𝒰 (c • z) = c • cechCocycleMap φ 𝒰 z := by
        apply Subtype.ext
        change cochain1Map φ 𝒰 (c • z.1) = c • cochain1Map φ 𝒰 z.1
        exact cochain1Map_smul 𝒰 φ c z.1
      rw [hc, cechH1_mk_smul]


section Connecting

variable {ℱ' ℱ'' : AbSheaf X} [LinearSheaf ℱ'] [LinearSheaf ℱ'']
variable {ι : SheafHom ℱ' ℱ} {π : SheafHom ℱ ℱ''}
variable [LinearSheafHom ℱ' ℱ ι] [LinearSheafHom ℱ ℱ'' π]

/-- The connecting homomorphism of a short exact sequence on a cover is complex linear. -/
lemma connectingHom_smul (hSes : ShortExactOnCover 𝒰 ι π) (c : ℂ)
    (h : CechH0 ℱ'' 𝒰) :
    connectingHom 𝒰 ι π hSes (c • h) =
      c • connectingHom 𝒰 ι π hSes h := by
  let ch := liftCochain 𝒰 ι π hSes h
  have hch : cochain0Map π 𝒰 ch = h.1 :=
    cochain0Map_liftCochain 𝒰 ι π hSes h
  have hcsc : cochain0Map π 𝒰 (c • ch) = (c • h).1 := by
    rw [cochain0Map_smul 𝒰 π c ch, hch]
    rfl
  have hconn_c : connectingHom 𝒰 ι π hSes (c • h) =
      connectingClassOfLift 𝒰 ι π hSes (c • ch) hcsc := by
    change connectingClassOfLift 𝒰 ι π hSes (liftCochain 𝒰 ι π hSes (c • h))
      (cochain0Map_liftCochain 𝒰 ι π hSes (c • h)) = _
    rw [connectingClassOfLift_eq_of_lift 𝒰 ι π hSes
      (cochain0Map_liftCochain 𝒰 ι π hSes (c • h)) hcsc]
  have hconn_h : connectingHom 𝒰 ι π hSes h =
      connectingClassOfLift 𝒰 ι π hSes ch hch := rfl
  rw [hconn_c, hconn_h]
  have hcocycle : connectingCocycleOfLift 𝒰 ι π hSes (c • ch) hcsc =
      c • connectingCocycleOfLift 𝒰 ι π hSes ch hch := by
    apply Subtype.ext
    funext i j
    apply hSes.mono (𝒰.U i ⊓ 𝒰.U j)
    rw [show ((c • connectingCocycleOfLift 𝒰 ι π hSes ch hch :
          (cechDelta1 ℱ' 𝒰).ker) : Cochain1 ℱ' 𝒰) =
        c • (connectingCocycleOfLift 𝒰 ι π hSes ch hch).1 from rfl]
    simp only [Pi.smul_apply]
    rw [connectingCocycleOfLift_spec 𝒰 ι π hSes (c • ch) hcsc i j,
      LinearSheafHom.app_smul (φ := ι) (𝒰.U i ⊓ 𝒰.U j) c
        ((connectingCocycleOfLift 𝒰 ι π hSes ch hch).1 i j),
      connectingCocycleOfLift_spec 𝒰 ι π hSes ch hch i j]
    have hmap : cechDelta0 ℱ 𝒰 (c • ch) = c • cechDelta0 ℱ 𝒰 ch := by
      change (cechDelta0Linear (ℱ := ℱ) 𝒰) (c • ch) =
        c • (cechDelta0Linear (ℱ := ℱ) 𝒰) ch
      rw [map_smul]
    exact congrFun (congrFun hmap i) j
  unfold connectingClassOfLift
  rw [hcocycle, cechH1_mk_smul]

/-- The connecting map packaged as a complex-linear map. -/
noncomputable def connectingHomLinear (hSes : ShortExactOnCover 𝒰 ι π) :
    CechH0 ℱ'' 𝒰 →ₗ[ℂ] CechH1 ℱ' 𝒰 where
  toFun := connectingHom 𝒰 ι π hSes
  map_add' := (connectingHom 𝒰 ι π hSes).map_add
  map_smul' := connectingHom_smul (𝒰 := 𝒰) (ι := ι) (π := π) hSes

end Connecting


/-! ## Comparing Čech `H⁰` with global sections -/

section H0Comparison

variable {ℱ : AbSheaf X} [LinearSheaf ℱ]

lemma cechH0ToSections_smul (c : ℂ) (h : CechH0 ℱ 𝒰) :
    cechH0ToSections ℱ 𝒰 (c • h) = c • cechH0ToSections ℱ 𝒰 h := by
  apply ℱ.locality (fun i => 𝒰.U i) 𝒰.covers
  intro i
  rw [cechH0ToSections_restrict]
  rw [LinearSheaf.res_smul (ℱ := ℱ) (𝒰.covers ▸ le_iSup 𝒰.U i) c]
  rw [cechH0ToSections_restrict]
  simp only [cechH0_smul_val, Pi.smul_apply]

noncomputable def cechH0LinearEquiv :
    CechH0 ℱ 𝒰 ≃ₗ[ℂ] ℱ.sections ⊤ where
  toFun := cechH0ToSections ℱ 𝒰
  invFun := cechH0OfSections ℱ 𝒰
  map_add' := cechH0ToSections_add ℱ 𝒰
  map_smul' := cechH0ToSections_smul (ℱ := ℱ) 𝒰
  left_inv := cechH0ToSections_left_inv ℱ 𝒰
  right_inv := cechH0ToSections_right_inv ℱ 𝒰

end H0Comparison

/-! ## Linear structures on the divisor and skyscraper sheaves -/

section PlaceDivisorLinear

open AlgebraicCurve
open RiemannSurface.LineBundle

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

noncomputable instance divisorLinearSheaf (D : Divisor ℂ F) :
    LinearSheaf (divisorSheaf D) where
  module U := inferInstanceAs (Module ℂ (divisorSections D U))
  res_smul := by
    intro U V h c s
    apply Subtype.ext
    apply LocallyConstant.ext
    intro q
    rfl

noncomputable instance skyscraperLinearSheaf (P : Place ℂ F) :
    LinearSheaf (skyscraperSheaf P) where
  module U := inferInstanceAs (Module ℂ (skyscraperSections P U))
  res_smul := by
    intro U V h c s
    exact skyscraperRes_smul P h c s

noncomputable def divisorCechH0LinearEquiv (D : Divisor ℂ F)
    (𝒱 : FiniteCover (Place ℂ F)) :
    CechH0 (divisorSheaf D) 𝒱 ≃ₗ[ℂ] riemannRochSpace D :=
  (cechH0LinearEquiv (ℱ := divisorSheaf D) 𝒱).trans (divisorSectionsTopLinearEquiv D)

lemma finrank_divisorCechH0_eq_ell (D : Divisor ℂ F)
    (𝒱 : FiniteCover (Place ℂ F)) :
    Module.finrank ℂ (CechH0 (divisorSheaf D) 𝒱) =
      Module.finrank ℂ (riemannRochSpace D) :=
  (divisorCechH0LinearEquiv D 𝒱).finrank_eq

noncomputable def skyscraperTopLinearEquiv (P : Place ℂ F) :
    skyscraperSections P ⊤ ≃ₗ[ℂ] ℂ where
  toFun x := x.1
  invFun c := ⟨c, fun hnot => (hnot trivial).elim⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv c := rfl

noncomputable def skyscraperCechH0LinearEquiv (P : Place ℂ F)
    (𝒱 : FiniteCover (Place ℂ F)) :
    CechH0 (skyscraperSheaf P) 𝒱 ≃ₗ[ℂ] ℂ :=
  (cechH0LinearEquiv (ℱ := skyscraperSheaf P) 𝒱).trans
    (skyscraperTopLinearEquiv P)

lemma finrank_skyscraperCechH0 (P : Place ℂ F)
    (𝒱 : FiniteCover (Place ℂ F)) :
    Module.finrank ℂ (CechH0 (skyscraperSheaf P) 𝒱) = 1 := by
  rw [(skyscraperCechH0LinearEquiv P 𝒱).finrank_eq]
  simp

noncomputable instance divisorInclHom_linear (D : Divisor ℂ F) (P : Place ℂ F) :
    LinearSheafHom (divisorSheaf D) (divisorSheaf (D + pointDivisor P))
      (divisorInclHom D P) where
  app_smul U c s := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro q
    rfl

noncomputable instance principalPartHom_linear (D : Divisor ℂ F) (P : Place ℂ F) :
    LinearSheafHom (divisorSheaf (D + pointDivisor P)) (skyscraperSheaf P)
      (principalPartHom D P) where
  app_smul U c s := principalPartHom_smul D P U c s

lemma skyscraperSections_subsingleton_of_not_mem (P : Place ℂ F)
    {U : Opens (Place ℂ F)} (hP : P ∉ U) :
    Subsingleton (skyscraperSections P U) := by
  constructor
  intro x y
  apply Subtype.ext
  rw [x.2 hP, y.2 hP]

/-- The Čech `H¹` of the skyscraper sheaf vanishes on a cover with a unique chart
containing the support point. -/
lemma cechH1_skyscraper_subsingleton_of_unique
    (P : Place ℂ F) (𝒱 : FiniteCover (Place ℂ F)) (i0 : Fin 𝒱.n)
    (hi0 : P ∈ 𝒱.U i0)
    (hother : ∀ i : Fin 𝒱.n, i ≠ i0 → P ∉ 𝒱.U i) :
    Subsingleton (CechH1 (skyscraperSheaf P) 𝒱) := by
  constructor
  intro a b
  have hzero : ∀ z : (cechDelta1 (skyscraperSheaf P) 𝒱).ker,
      (QuotientAddGroup.mk z : CechH1 (skyscraperSheaf P) 𝒱) = 0 := by
    intro z
    have hz : z = 0 := by
      apply Subtype.ext
      funext i j
      by_cases hi : i = i0
      · by_cases hj : j = i0
        · subst i
          subst j
          apply Subtype.ext
          have hcocy : cechDelta1 (skyscraperSheaf P) 𝒱 z.1 i0 i0 i0 = 0 := by
            have h := congrFun (congrFun (congrFun z.2 i0) i0) i0
            simpa using h
          have hval := congrArg Subtype.val hcocy
          simpa [cechDelta1, skyscraperRes, skyscraperResFun, hi0] using hval
        · subst i
          have hnot : P ∉ 𝒱.U i0 ⊓ 𝒱.U j := fun h => hother j hj h.2
          haveI := skyscraperSections_subsingleton_of_not_mem P hnot
          exact Subsingleton.elim (z.1 i0 j) 0
      · have hnot : P ∉ 𝒱.U i ⊓ 𝒱.U j := fun h => hother i hi h.1
        haveI := skyscraperSections_subsingleton_of_not_mem P hnot
        exact Subsingleton.elim (z.1 i j) 0
    rw [hz, QuotientAddGroup.mk_zero]
  induction a using QuotientAddGroup.induction_on with
  | H za =>
    induction b using QuotientAddGroup.induction_on with
    | H zb =>
      rw [hzero za, hzero zb]

lemma cechH1_skyscraper_fixedPrincipalCover_subsingleton (P : Place ℂ F) :
    Subsingleton (CechH1 (skyscraperSheaf P) (fixedPrincipalCover P)) := by
  refine cechH1_skyscraper_subsingleton_of_unique P (fixedPrincipalCover P)
    ⟨0, Nat.succ_pos _⟩ (mem_fixedPrincipalCover_zero P) ?_
  intro i hi
  exact not_mem_fixedPrincipalCover_of_ne_zero P hi

lemma cechH1_skyscraper_principalCover_subsingleton (D : Divisor ℂ F) (P : Place ℂ F) :
    Subsingleton (CechH1 (skyscraperSheaf P) (principalCover D P)) := by
  refine cechH1_skyscraper_subsingleton_of_unique P (principalCover D P)
    ⟨0, Nat.succ_pos _⟩ (mem_principalCover_zero D P) ?_
  intro i hi
  exact not_mem_principalCover_of_ne_zero D P hi

end PlaceDivisorLinear


/-! ## A linear-algebra Euler-characteristic lemma -/

section EulerDimension

lemma range_eq_ker_of_exact {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℂ A] [Module ℂ B] [Module ℂ C]
    (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C) (h : Function.Exact f g) :
    LinearMap.range f = LinearMap.ker g := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    exact (h (f x)).mpr ⟨x, rfl⟩
  · intro hy
    exact (h y).mp hy

/-- The alternating-dimension formula for a six-term exact sequence of finite-dimensional
complex vector spaces. -/
lemma finrank_euler_of_exact {A B C D E : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E]
    [Module ℂ A] [Module ℂ B] [Module ℂ C] [Module ℂ D] [Module ℂ E]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
    [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C) (h : C →ₗ[ℂ] D) (k : D →ₗ[ℂ] E)
    (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hhk : Function.Exact h k) (hk : Function.Surjective k) :
    (Module.finrank ℂ B : ℤ) - (Module.finrank ℂ A : ℤ)
      + (Module.finrank ℂ D : ℤ) - (Module.finrank ℂ E : ℤ)
      = (Module.finrank ℂ C : ℤ) := by
  have h1 : LinearMap.range f = LinearMap.ker g := range_eq_ker_of_exact f g hfg
  have h2 : LinearMap.range g = LinearMap.ker h := range_eq_ker_of_exact g h hgh
  have h3 : LinearMap.range h = LinearMap.ker k := range_eq_ker_of_exact h k hhk
  have hfa : Module.finrank ℂ A = Module.finrank ℂ (LinearMap.range f) :=
    (LinearMap.finrank_range_of_inj hf).symm
  have hkE : Module.finrank ℂ (LinearMap.range k) = Module.finrank ℂ E := by
    rw [LinearMap.range_eq_top.mpr hk]
    simp
  have hg_rn := LinearMap.finrank_range_add_finrank_ker g
  have hh_rn := LinearMap.finrank_range_add_finrank_ker h
  have hk_rn := LinearMap.finrank_range_add_finrank_ker k
  rw [← h1] at hg_rn
  rw [← h2] at hh_rn
  rw [← h3, hkE] at hk_rn
  have hAZ : (Module.finrank ℂ A : ℤ) = Module.finrank ℂ (LinearMap.range f) := by
    exact_mod_cast hfa
  have hBZ : (Module.finrank ℂ B : ℤ) =
      (Module.finrank ℂ (LinearMap.range g) : ℤ) +
        (Module.finrank ℂ (LinearMap.range f) : ℤ) := by
    exact_mod_cast hg_rn.symm
  have hCZ : (Module.finrank ℂ C : ℤ) =
      (Module.finrank ℂ (LinearMap.range h) : ℤ) +
        (Module.finrank ℂ (LinearMap.range g) : ℤ) := by
    exact_mod_cast hh_rn.symm
  have hDZ : (Module.finrank ℂ D : ℤ) =
      (Module.finrank ℂ E : ℤ) +
        (Module.finrank ℂ (LinearMap.range h) : ℤ) := by
    exact_mod_cast hk_rn.symm
  omega

end EulerDimension

/-! ## The Euler step for the divisor sequence -/

section DivisorEulerStep

open AlgebraicCurve
open RiemannSurface.LineBundle

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

noncomputable instance finiteDimensional_riemannRochSpace (D : Divisor ℂ F) :
    FiniteDimensional ℂ (riemannRochSpace D) := by
  have hC : ConstantsAreBase ℂ F :=
    (riemannRoch_and_constantsAreBase (K := ℂ) (F := F)).2
  haveI : FiniteDimensional ℂ (LSpace (0 : Divisor ℂ F)) :=
    RationalFunctionField.finiteDimensional_lSpace_zero_of_constantsAreBase ℂ F hC
  exact finiteDimensional_lSpace D

noncomputable instance finiteDimensional_divisorCechH0 (D : Divisor ℂ F)
    (𝒱 : FiniteCover (Place ℂ F)) :
    FiniteDimensional ℂ (CechH0 (divisorSheaf D) 𝒱) :=
  Module.Finite.equiv (divisorCechH0LinearEquiv D 𝒱).symm

noncomputable instance finiteDimensional_skyscraperCechH0 (P : Place ℂ F)
    (𝒱 : FiniteCover (Place ℂ F)) :
    FiniteDimensional ℂ (CechH0 (skyscraperSheaf P) 𝒱) :=
  Module.Finite.equiv (skyscraperCechH0LinearEquiv P 𝒱).symm

/-- A short exact sequence of complex-linear sheaves on a finite cover, together with
`H¹(ℱ'') = 0`, gives the Euler-characteristic step
`dim H⁰(ℱ) - dim H⁰(ℱ') + dim H¹(ℱ') - dim H¹(ℱ) = dim H⁰(ℱ'')`. -/
theorem eulerStep_of_shortExact
    {ℱ' ℱ'' : AbSheaf X} [LinearSheaf ℱ'] [LinearSheaf ℱ'']
    {ι : SheafHom ℱ' ℱ} {π : SheafHom ℱ ℱ''}
    [LinearSheafHom ℱ' ℱ ι] [LinearSheafHom ℱ ℱ'' π]
    {𝒱 : FiniteCover X} (hSes : ShortExactOnCover 𝒱 ι π)
    [FiniteDimensional ℂ (CechH0 ℱ' 𝒱)]
    [FiniteDimensional ℂ (CechH0 ℱ 𝒱)]
    [FiniteDimensional ℂ (CechH0 ℱ'' 𝒱)]
    [FiniteDimensional ℂ (CechH1 ℱ' 𝒱)]
    [FiniteDimensional ℂ (CechH1 ℱ 𝒱)]
    (hZero : Subsingleton (CechH1 ℱ'' 𝒱)) :
    (Module.finrank ℂ (CechH0 ℱ 𝒱) : ℤ)
        - (Module.finrank ℂ (CechH0 ℱ' 𝒱) : ℤ)
        + (Module.finrank ℂ (CechH1 ℱ' 𝒱) : ℤ)
        - (Module.finrank ℂ (CechH1 ℱ 𝒱) : ℤ)
      = (Module.finrank ℂ (CechH0 ℱ'' 𝒱) : ℤ) := by
  let f := cechH0MapLinear (𝒰 := 𝒱) ι
  let g := cechH0MapLinear (𝒰 := 𝒱) π
  let h := connectingHomLinear (𝒰 := 𝒱) (ι := ι) (π := π) hSes
  let k := cechH1MapLinear (𝒰 := 𝒱) ι
  have hf : Function.Injective f := by
    change Function.Injective (cechH0Map ι 𝒱)
    exact (sixTermExactSeq 𝒱 ι π hSes).1
  have hfg : Function.Exact f g := by
    change Function.Exact (cechH0Map ι 𝒱) (cechH0Map π 𝒱)
    exact (sixTermExactSeq 𝒱 ι π hSes).2.1
  have hgh : Function.Exact g h := by
    change Function.Exact (cechH0Map π 𝒱) (connectingHom 𝒱 ι π hSes)
    exact (sixTermExactSeq 𝒱 ι π hSes).2.2.1
  have hhk : Function.Exact h k := by
    change Function.Exact (connectingHom 𝒱 ι π hSes) (cechH1Map ι 𝒱)
    exact (sixTermExactSeq 𝒱 ι π hSes).2.2.2.1
  have hlast : Function.Exact k (cechH1MapLinear (𝒰 := 𝒱) π) := by
    change Function.Exact (cechH1Map ι 𝒱) (cechH1Map π 𝒱)
    exact (sixTermExactSeq 𝒱 ι π hSes).2.2.2.2
  have hk : Function.Surjective k := by
    intro y
    have hker : LinearMap.range k = LinearMap.ker (cechH1MapLinear (𝒰 := 𝒱) π) :=
      range_eq_ker_of_exact k (cechH1MapLinear (𝒰 := 𝒱) π) hlast
    have hy : y ∈ LinearMap.ker (cechH1MapLinear (𝒰 := 𝒱) π) :=
      Subsingleton.elim _ _
    have hy' : y ∈ LinearMap.range k := by
      rw [hker]
      exact hy
    exact hy'
  exact finrank_euler_of_exact f g h k hf hfg hgh hhk hk

/-- The Euler step for the divisor sequence
`0 → O_X(D) → O_X(D + P) → ℂ_P → 0` on any covering on which it is short exact and the
skyscraper `H¹` vanishes. -/
theorem eulerStep_divisor
    (D : Divisor ℂ F) (P : Place ℂ F) (𝒱 : FiniteCover (Place ℂ F))
    (hSes : ShortExactOnCover 𝒱 (divisorInclHom D P) (principalPartHom D P))
    (hZero : Subsingleton (CechH1 (skyscraperSheaf P) 𝒱))
    [FiniteDimensional ℂ (CechH1 (divisorSheaf D) 𝒱)]
    [FiniteDimensional ℂ (CechH1 (divisorSheaf (D + pointDivisor P)) 𝒱)] :
    (Module.finrank ℂ (riemannRochSpace (D + pointDivisor P)) : ℤ)
      - (Module.finrank ℂ (riemannRochSpace D) : ℤ)
      + (Module.finrank ℂ (CechH1 (divisorSheaf D) 𝒱) : ℤ)
      - (Module.finrank ℂ (CechH1 (divisorSheaf (D + pointDivisor P)) 𝒱) : ℤ)
      = 1 := by
  have h := eulerStep_of_shortExact
    (𝒱 := 𝒱) (ℱ' := divisorSheaf D) (ℱ := divisorSheaf (D + pointDivisor P))
    (ℱ'' := skyscraperSheaf P) (ι := divisorInclHom D P)
    (π := principalPartHom D P) hSes hZero
  rw [finrank_divisorCechH0_eq_ell (D + pointDivisor P) 𝒱,
    finrank_divisorCechH0_eq_ell D 𝒱, finrank_skyscraperCechH0 P 𝒱] at h
  exact h

/-- The Euler step on the principal-part cover of `divisorSixTermExactSeq`. -/
theorem eulerStep_divisorSixTerm
    (D : Divisor ℂ F) (P : Place ℂ F)
    [FiniteDimensional ℂ (CechH1 (divisorSheaf D) (principalCover D P))]
    [FiniteDimensional ℂ (CechH1 (divisorSheaf (D + pointDivisor P)) (principalCover D P))] :
    (Module.finrank ℂ (riemannRochSpace (D + pointDivisor P)) : ℤ)
      - (Module.finrank ℂ (riemannRochSpace D) : ℤ)
      + (Module.finrank ℂ (CechH1 (divisorSheaf D) (principalCover D P)) : ℤ)
      - (Module.finrank ℂ (CechH1 (divisorSheaf (D + pointDivisor P))
          (principalCover D P)) : ℤ)
      = 1 :=
  eulerStep_divisor D P (principalCover D P) (divisorShortExactOnCover D P)
    (cechH1_skyscraper_principalCover_subsingleton D P)

/-- The Euler step on the fixed cover `fixedPrincipalCover P`. -/
theorem eulerStep_divisorFixedCover
    (D : Divisor ℂ F) (P : Place ℂ F)
    (hD : D.support.erase P = ∅)
    [FiniteDimensional ℂ (CechH1 (divisorSheaf D) (fixedPrincipalCover P))]
    [FiniteDimensional ℂ (CechH1 (divisorSheaf (D + pointDivisor P))
      (fixedPrincipalCover P))] :
    (Module.finrank ℂ (riemannRochSpace (D + pointDivisor P)) : ℤ)
      - (Module.finrank ℂ (riemannRochSpace D) : ℤ)
      + (Module.finrank ℂ (CechH1 (divisorSheaf D) (fixedPrincipalCover P)) : ℤ)
      - (Module.finrank ℂ (CechH1 (divisorSheaf (D + pointDivisor P))
          (fixedPrincipalCover P)) : ℤ)
      = 1 :=
  eulerStep_divisor D P (fixedPrincipalCover P)
    (divisorShortExactOnFixedCover D P hD)
    (cechH1_skyscraper_fixedPrincipalCover_subsingleton P)

/-- The Euler step for multiples of a point divisor on the fixed cover. -/
theorem eulerStep_divisorFixedCover_nsmul
    (n : ℕ) (P : Place ℂ F)
    [FiniteDimensional ℂ (CechH1 (divisorSheaf (n • pointDivisor P))
      (fixedPrincipalCover P))]
    [FiniteDimensional ℂ (CechH1 (divisorSheaf ((n + 1) • pointDivisor P))
      (fixedPrincipalCover P))] :
    (Module.finrank ℂ (riemannRochSpace ((n + 1) • pointDivisor P)) : ℤ)
      - (Module.finrank ℂ (riemannRochSpace (n • pointDivisor P)) : ℤ)
      + (Module.finrank ℂ (CechH1 (divisorSheaf (n • pointDivisor P))
          (fixedPrincipalCover P)) : ℤ)
      - (Module.finrank ℂ (CechH1 (divisorSheaf ((n + 1) • pointDivisor P))
          (fixedPrincipalCover P)) : ℤ)
      = 1 := by
  have hnsmul : n • pointDivisor P + pointDivisor P = (n + 1) • pointDivisor P :=
    (AddMonoid.nsmul_succ n (pointDivisor P)).symm
  haveI : FiniteDimensional ℂ (CechH1 (divisorSheaf (n • pointDivisor P + pointDivisor P))
      (fixedPrincipalCover P)) := by
    rw [hnsmul]
    infer_instance
  have h := eulerStep_divisorFixedCover (n • pointDivisor P) P
    (support_nsmul_pointDivisor_erase n P)
  rw [hnsmul] at h
  exact h

end DivisorEulerStep

end RiemannSurface.EulerCharacteristic
