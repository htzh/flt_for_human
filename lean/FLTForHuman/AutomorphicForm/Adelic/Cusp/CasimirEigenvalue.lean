/-
The Casimir eigenvalue on a cusp constituent.

Three rows: on the nonzero part of a cusp constituent's archimedean cut, the Casimir acts by a
*single* scalar — the constituent is an eigenspace of the Casimir, and its eigenvalue is the spectral
parameter the whole automorphic argument reads.

* `CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent` (real places)
  and its `_of_exists_isComplex` companion: at every real place there is one `lam : ℂ` with
  `archCasimirAt w x = lam • x` for all `x` in the constituent, the members being archimedean-smooth with
  continuous derivatives.
* `CuspidalConstituent.exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent`:
  the complex-place form of the same statement.

## The rows

* `AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent` — 318 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_forall_isReal` — 177 pin `S_` lines.
* `AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_exists_isComplex` — 173 pin `S_` lines.

## Route

A cusp constituent `V` is minimal among the cusp subrepresentations it contains, so a statement of
the form "every `x ∈ V` has the archimedean spectral property" follows once the *spectral cut*
`{x ∈ V | x archimedean-smooth with continuous first and second flow derivatives and Ω x = lam • x}`
is a nonzero cusp subrepresentation of `V`. Nonzero it is because the Casimir is ℂ-linear on the
finite-dimensional constituent cut `X = V ⊓ level-N invariants ⊓ archimedean cut`, so it has an
eigenvector `x₀ ∈ X` there, and `x₀` lies in the spectral cut of its own eigenvalue.

The engine below is written once against an `ArchCut` interface — a smoothness predicate with its
flow directions and derivatives, a Casimir operator, and the laws the cut's module structure needs —
and instantiated twice: at a real place (`ArchDir`/`archDerivAt`/`archCasimirAt`) and at a complex
place (`ArchDirComplex`/`archDerivAtComplex`, with either of the two complex Casimirs). The
smoothness halves come from `Cusp/CutArchDerivatives.lean`; the two place-transport facts (the
Casimir of a right translate, and of a right convolution) from `ArchDerivRightConv` and
`RightConvComm/Action`.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_forall_isReal.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_exists_isComplex.lean>

spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_forall_isReal.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_forall_isReal.lean
spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_exists_isComplex.lean
spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_exists_isComplex.lean
  spec-pin: Theorems/Thm_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent.lean
  spec-pin: P2M/Sol/S_AutomorphicForm_CuspidalConstituent_exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivCasimir
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivCasimirComplex
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivRightConv
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentCharCut
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.ConstituentCutFiniteness
public import FLTForHuman.AutomorphicForm.Adelic.Cusp.CutArchDerivatives
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.RightConvComm.Action
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

set_option autoImplicit false
-- the rows' statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open NumberField.AdelicHaar NumberField.TateGlobal AutomorphicForm.CuspidalConstituent
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate InnerProductSpace

attribute [local instance] NumberField.AdelicHaar.glBorel NumberField.AdelicHaar.borelSpace_glBorel

namespace AutomorphicForm.CasimirCut

/-- The functions the adelic Casimir acts on. -/
private abbrev Fn (K : Type) [Field K] [NumberField K] := AdelicGL2 (𝓞 K) K → ℂ

/-- Right convolution is ℂ-homogeneous in its function argument. -/
private theorem rightConv_smul_left {K : Type} [Field K] [NumberField K] (c : ℂ)
    (φ f : Fn K) : rightConv K (c • φ) f = c • rightConv K φ f := by
  funext g
  rw [Pi.smul_apply, rightConv_apply, rightConv_apply, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The data the place-transport lemmas need about a member: continuity, archimedean smoothness at
the place, and continuous first and second flow derivatives. -/
private def smoothData {K : Type} [Field K] [NumberField K] (sm : Fn K → Prop) (dir : Type)
    (deriv : dir → Fn K → Fn K) (x : Fn K) : Prop :=
  Continuous x ∧ sm x ∧ (∀ d : dir, Continuous (deriv d x)) ∧
    (∀ d d' : dir, Continuous (deriv d (deriv d' x)))

/-- The archimedean data at one infinite place on which the Casimir eigenvector argument runs: a
smoothness predicate with its flow directions and derivatives, a Casimir operator, and the laws the
spectral cut's module and subrepresentation structure is built from.

Two presentations share this interface: a real place (`ArchDir`/`archDerivAt`/`archCasimirAt`) and a
complex place (`ArchDirComplex`/`archDerivAtComplex`, with either of the two complex Casimirs). -/
private structure ArchCut (K : Type) [Field K] [NumberField K] where
  /-- the directions of the archimedean flow -/
  dir : Type
  /-- archimedean smoothness at the place -/
  sm : Fn K → Prop
  /-- the flow derivative in a direction -/
  deriv : dir → Fn K → Fn K
  /-- the Casimir -/
  casimir : Fn K → Fn K
  sm_zero : sm 0
  sm_add : ∀ {φ ψ : Fn K}, sm φ → sm ψ → sm (φ + ψ)
  sm_smul : ∀ {φ : Fn K}, sm φ → ∀ c : ℂ, sm (c • φ)
  sm_comp_mul_right : ∀ {φ : Fn K} (g : AdelicGL2 (𝓞 K) K),
    AdelicLevel.glArch (𝓞 K) K g = 1 → sm φ → sm (fun y => φ (y * g))
  deriv_zero : ∀ d : dir, deriv d 0 = 0
  deriv_add : ∀ (d : dir) {φ ψ : Fn K}, sm φ → sm ψ → deriv d (φ + ψ) = deriv d φ + deriv d ψ
  deriv_smul : ∀ (d : dir) (c : ℂ) (φ : Fn K), deriv d (c • φ) = c • deriv d φ
  deriv_sm : ∀ (d : dir) {φ : Fn K}, sm φ → sm (deriv d φ)
  deriv_comp_mul_right : ∀ (d : dir) (φ : Fn K) {g : AdelicGL2 (𝓞 K) K},
    AdelicLevel.glArch (𝓞 K) K g = 1 → deriv d (fun y => φ (y * g)) = fun y => deriv d φ (y * g)
  casimir_zero : casimir 0 = 0
  casimir_add : ∀ {φ ψ : Fn K}, sm φ → sm ψ → casimir (φ + ψ) = casimir φ + casimir ψ
  casimir_smul : ∀ (c : ℂ) (φ : Fn K), casimir (c • φ) = c • casimir φ
  casimir_comp_mul_right : ∀ (φ : Fn K) {g : AdelicGL2 (𝓞 K) K},
    AdelicLevel.glArch (𝓞 K) K g = 1 → casimir (fun y => φ (y * g)) = fun y => casimir φ (y * g)
  translate_arch : ∀ (w' : InfinitePlace K) (k : rowIsometrySubgroup₀ w'.Completion) (φ : Fn K),
    smoothData sm dir deriv φ →
      sm (rightTranslate K (rowIsometryInclAt₀ K w' k) φ) ∧
      (∀ d : dir, Continuous (deriv d (rightTranslate K (rowIsometryInclAt₀ K w' k) φ))) ∧
      (∀ d d' : dir, Continuous
        (deriv d (deriv d' (rightTranslate K (rowIsometryInclAt₀ K w' k) φ)))) ∧
      casimir (rightTranslate K (rowIsometryInclAt₀ K w' k) φ) =
        rightTranslate K (rowIsometryInclAt₀ K w' k) (casimir φ)
  conv_arch : ∀ (f : Fn K) (tys : ArchTypeFamily K), IsFactorizableTestFn K f →
    IsArchBiFinite K tys f → ∀ (φ : Fn K), smoothData sm dir deriv φ →
      sm (rightConv K φ f) ∧
      (∀ d : dir, Continuous (deriv d (rightConv K φ f))) ∧
      (∀ d d' : dir, Continuous (deriv d (deriv d' (rightConv K φ f)))) ∧
      casimir (rightConv K φ f) = rightConv K (casimir φ) f

/-- The spectral predicate: `x` is archimedean-smooth at the place with continuous first and second
flow derivatives, and is an eigenvector of the Casimir with eigenvalue `lam`. -/
private def ArchCut.Good {K : Type} [Field K] [NumberField K] (A : ArchCut K) (lam : ℂ)
    (x : Fn K) : Prop :=
  A.sm x ∧ (∀ d : A.dir, Continuous (A.deriv d x)) ∧
    (∀ d d' : A.dir, Continuous (A.deriv d (A.deriv d' x))) ∧ A.casimir x = lam • x

private theorem ArchCut.good_zero {K : Type} [Field K] [NumberField K] (A : ArchCut K) (lam : ℂ) :
    A.Good lam 0 := by
  refine ⟨A.sm_zero, ?_, ?_, ?_⟩
  · intro d; rw [A.deriv_zero d]; exact continuous_zero
  · intro d d'; rw [A.deriv_zero d', A.deriv_zero d]; exact continuous_zero
  · rw [A.casimir_zero]; simp

private theorem ArchCut.good_add {K : Type} [Field K] [NumberField K] {A : ArchCut K} {lam : ℂ}
    {φ ψ : Fn K} (hφ : A.Good lam φ) (hψ : A.Good lam ψ) : A.Good lam (φ + ψ) := by
  obtain ⟨hsφ, h1φ, h2φ, hΩφ⟩ := hφ
  obtain ⟨hsψ, h1ψ, h2ψ, hΩψ⟩ := hψ
  refine ⟨A.sm_add hsφ hsψ, ?_, ?_, ?_⟩
  · intro d; rw [A.deriv_add d hsφ hsψ]; exact (h1φ d).add (h1ψ d)
  · intro d d'
    rw [A.deriv_add d' hsφ hsψ, A.deriv_add d (A.deriv_sm d' hsφ) (A.deriv_sm d' hsψ)]
    exact (h2φ d d').add (h2ψ d d')
  · rw [A.casimir_add hsφ hsψ, hΩφ, hΩψ, smul_add]

private theorem ArchCut.good_smul {K : Type} [Field K] [NumberField K] {A : ArchCut K} {lam : ℂ}
    {φ : Fn K} (hφ : A.Good lam φ) (c : ℂ) : A.Good lam (c • φ) := by
  obtain ⟨hs, h1, h2, hΩ⟩ := hφ
  refine ⟨A.sm_smul hs c, ?_, ?_, ?_⟩
  · intro d; rw [A.deriv_smul d c φ]; exact (h1 d).const_smul c
  · intro d d'
    rw [A.deriv_smul d' c φ, A.deriv_smul d c (A.deriv d' φ)]
    exact (h2 d d').const_smul c
  · rw [A.casimir_smul c φ, hΩ, smul_comm]

/-- The spectral cut of `V` for the eigenvalue `lam`: the members of `V` that are archimedean-smooth
at the place with continuous first and second flow derivatives and on which the Casimir acts by
`lam`. -/
private def ArchCut.cut {K : Type} [Field K] [NumberField K] (A : ArchCut K)
    (V : Submodule ℂ (Fn K)) (lam : ℂ) : Submodule ℂ (Fn K) where
  carrier := {x | x ∈ V ∧ A.Good lam x}
  zero_mem' := ⟨V.zero_mem, A.good_zero lam⟩
  add_mem' := fun ha hb => ⟨V.add_mem ha.1 hb.1, A.good_add ha.2 hb.2⟩
  smul_mem' := fun c _ hx => ⟨V.smul_mem c hx.1, A.good_smul hx.2 c⟩

/-- The smoothness data the constituent's cut carries: every member of `X` is archimedean-smooth at
the place with continuous first and second flow derivatives, and its Casimir stays in `X`. -/
private structure OnCut {K : Type} [Field K] [NumberField K] (A : ArchCut K)
    (X : Submodule ℂ (Fn K)) where
  sm : ∀ x ∈ X, A.sm x
  deriv1 : ∀ x ∈ X, ∀ d : A.dir, Continuous (A.deriv d x)
  deriv2 : ∀ x ∈ X, ∀ d d' : A.dir, Continuous (A.deriv d (A.deriv d' x))
  casimir_mem : ∀ x ∈ X, A.casimir x ∈ X

/-- The Casimir as a ℂ-linear endomorphism of the cut `X`. -/
private def OnCut.casimirOp {K : Type} [Field K] [NumberField K] {A : ArchCut K}
    {X : Submodule ℂ (Fn K)} (O : OnCut A X) : X →ₗ[ℂ] X where
  toFun x := ⟨A.casimir (x : Fn K), O.casimir_mem x x.2⟩
  map_add' x y := Subtype.ext (by
    show A.casimir ((x : Fn K) + y) = A.casimir x + A.casimir y
    exact A.casimir_add (O.sm x x.2) (O.sm y y.2))
  map_smul' c x := Subtype.ext (by
    show A.casimir (c • (x : Fn K)) = c • A.casimir x
    exact A.casimir_smul c x)

/-- A finite-dimensional nonzero cut carries an eigenvector of the Casimir. -/
private theorem OnCut.exists_eigenvector {K : Type} [Field K] [NumberField K] {A : ArchCut K}
    {X : Submodule ℂ (Fn K)} (O : OnCut A X) [FiniteDimensional ℂ X] [Nontrivial X] :
    ∃ (lam : ℂ) (x : X), (x : Fn K) ≠ 0 ∧ A.casimir (x : Fn K) = lam • (x : Fn K) := by
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue O.casimirOp
  obtain ⟨x, hx⟩ := hlam.exists_hasEigenvector
  refine ⟨lam, x, fun h => hx.2 (Subtype.ext h), ?_⟩
  exact congrArg (Subtype.val) hx.apply_eq_smul

/-- A cusp subrepresentation of a cusp constituent that is not zero is the whole constituent. -/
private theorem eq_of_isCuspSubrep_of_ne_bot {K : Type} [Field K] [NumberField K]
    {pins : CarrierPins K} {ξ : ↥pins.Z →* ℂˣ} {V : Submodule ℂ (Fn K)}
    (hV : IsCuspConstituent K pins ξ V) {W : Submodule ℂ (Fn K)}
    (hW : IsCuspSubrep K pins ξ W) (hWle : W ≤ V) (hWne : W ≠ ⊥) : W = V := by
  rcases hV.2.2 W hW hWle with h | h
  · exact absurd h hWne
  · exact h

/-- Members of a cusp constituent are continuous: the constituent lies in the finite part of the
cuspidal subspace, which is spanned by continuous functions. -/
private theorem continuous_of_mem_constituent {K : Type} [Field K] [NumberField K]
    {pins : CarrierPins K} {ξ : ↥pins.Z →* ℂˣ} {V : Submodule ℂ (Fn K)}
    (hV : IsCuspConstituent K pins ξ V) {x : Fn K} (hx : x ∈ V) : Continuous x := by
  have hxK : x ∈ cuspKFiniteSubmodule K pins ξ := hV.1.le hx
  refine Submodule.span_induction (p := fun φ _ => Continuous φ) ?_ ?_ ?_ ?_ hxK
  · rintro φ ⟨-, hφc, -⟩; exact hφc
  · exact continuous_zero
  · intro u v _ _ hu hv; exact hu.add hv
  · intro r u _ hu; exact hu.const_smul r

/-- The spectral cut of a cusp subrepresentation is a cusp subrepresentation. -/
private theorem ArchCut.cut_isCuspSubrep {K : Type} [Field K] [NumberField K] (A : ArchCut K)
    {pins : CarrierPins K} {ξ : ↥pins.Z →* ℂˣ} {V : Submodule ℂ (Fn K)}
    (hV : IsCuspSubrep K pins ξ V) (hcont : ∀ x ∈ V, Continuous x) (lam : ℂ) :
    IsCuspSubrep K pins ξ (A.cut V lam) :=
  { le := fun _ hx => hV.le hx.1
    rightTranslate_fin_mem := by
      rintro g hg x ⟨hxV, hs, h1, h2, hΩ⟩
      have hk : AdelicLevel.glArch (𝓞 K) K g = 1 := (mem_finiteAdelicGL2Subgroup_iff K g).1 hg
      refine ⟨hV.rightTranslate_fin_mem g hg x hxV, A.sm_comp_mul_right g hk hs, ?_, ?_, ?_⟩
      · intro d
        show Continuous (A.deriv d (fun y => x (y * g)))
        rw [A.deriv_comp_mul_right d x hk]
        exact (h1 d).comp (continuous_id.mul continuous_const)
      · intro d d'
        show Continuous (A.deriv d (A.deriv d' (fun y => x (y * g))))
        rw [A.deriv_comp_mul_right d' x hk, A.deriv_comp_mul_right d _ hk]
        exact (h2 d d').comp (continuous_id.mul continuous_const)
      · show A.casimir (fun y => x (y * g)) = lam • (fun y => x (y * g))
        rw [A.casimir_comp_mul_right x hk, hΩ]; rfl
    rightTranslate_arch_mem := by
      rintro w' k x ⟨hxV, hs, h1, h2, hΩ⟩
      obtain ⟨hs', h1', h2', hΩ'⟩ := A.translate_arch w' k x ⟨hcont x hxV, hs, h1, h2⟩
      exact ⟨hV.rightTranslate_arch_mem w' k x hxV, hs', h1', h2', by rw [hΩ', hΩ]; rfl⟩
    rightConv_mem := by
      rintro f tys' hf hbf x ⟨hxV, hs, h1, h2, hΩ⟩
      obtain ⟨hs', h1', h2', hΩ'⟩ := A.conv_arch f tys' hf hbf x ⟨hcont x hxV, hs, h1, h2⟩
      refine ⟨hV.rightConv_mem f tys' hf hbf x hxV, hs', h1', h2', ?_⟩
      rw [hΩ', hΩ, rightConv_smul_left] }

/-- **The engine.** A nonzero eigenvector of the Casimir in `V` spreads: the spectral cut of its
eigenvalue is a nonzero cusp subrepresentation of the constituent `V`, hence `V` itself. -/
private theorem ArchCut.cut_eq_of_good {K : Type} [Field K] [NumberField K] (A : ArchCut K)
    {pins : CarrierPins K} {ξ : ↥pins.Z →* ℂˣ} {V : Submodule ℂ (Fn K)}
    (hV : IsCuspConstituent K pins ξ V) {lam : ℂ} {x₀ : Fn K} (hx₀V : x₀ ∈ V)
    (hx₀ : A.Good lam x₀) (hx₀ne : x₀ ≠ 0) : A.cut V lam = V := by
  have hcont : ∀ x ∈ V, Continuous x := fun x hx => continuous_of_mem_constituent hV hx
  have hle : A.cut V lam ≤ V := fun x hx => hx.1
  have hne : A.cut V lam ≠ ⊥ := by
    intro h
    have : x₀ ∈ (⊥ : Submodule ℂ (Fn K)) := h ▸ (⟨hx₀V, hx₀⟩ : x₀ ∈ A.cut V lam)
    exact hx₀ne (by simpa using this)
  exact eq_of_isCuspSubrep_of_ne_bot hV (cut_isCuspSubrep A hV.1 hcont lam) hle hne

/-- The real place as an `ArchCut`. -/
private noncomputable def archCutReal (K : Type) [Field K] [NumberField K] (w : InfinitePlace K)
    (hw : w.IsReal) : ArchCut K where
  dir := ArchDir
  sm := IsArchSmoothAt hw
  deriv := archDerivAt hw
  casimir := archCasimirAt hw
  sm_zero := isArchSmoothAt_const hw 0
  sm_add hφ hψ := hφ.add hψ
  sm_smul hφ c := hφ.smul c
  sm_comp_mul_right _g hk hφ := hφ.comp_mul_right hk
  deriv_zero d := archDerivAt_const hw d 0
  deriv_add d _φ _ψ hφ hψ := archDerivAt_add hφ hψ d
  deriv_smul d c φ := archDerivAt_smul hw d c φ
  deriv_sm d _φ hφ := hφ.archDerivAt d
  deriv_comp_mul_right d φ _g hk := archDerivAt_comp_mul_right hw d φ hk
  casimir_zero := archCasimirAt_const hw 0
  casimir_add hφ hψ := archCasimirAt_add hφ hψ
  casimir_smul c φ := archCasimirAt_smul hw c φ
  casimir_comp_mul_right φ _g hk := archCasimirAt_comp_mul_right hw φ hk
  translate_arch w' k φ hφ :=
    (AutomorphicForm.archCasimirAt_rightTranslate_and_rightConv_of_continuous_archDerivAt K w hw φ
      hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2).1 w' k
  conv_arch f tys hf hbf φ hφ :=
    (AutomorphicForm.archCasimirAt_rightTranslate_and_rightConv_of_continuous_archDerivAt K w hw φ
      hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2).2 f tys hf hbf

/-- The complex place as an `ArchCut`, for whichever of the two complex Casimirs is handed in
together with that Casimir's addition, scalar and right-translation laws and the two
place-transport facts. -/
private noncomputable def archCutComplex (K : Type) [Field K] [NumberField K] (w : InfinitePlace K)
    (hw : w.IsComplex) (cas : Fn K → Fn K)
    (cas_add : ∀ {φ ψ : Fn K}, IsArchSmoothAtComplex hw φ → IsArchSmoothAtComplex hw ψ →
      cas (φ + ψ) = cas φ + cas ψ)
    (cas_smul : ∀ (c : ℂ) (φ : Fn K), cas (c • φ) = c • cas φ)
    (cas_zero : cas 0 = 0)
    (cas_comp : ∀ (φ : Fn K) {g : AdelicGL2 (𝓞 K) K}, AdelicLevel.glArch (𝓞 K) K g = 1 →
      cas (fun y => φ (y * g)) = fun y => cas φ (y * g))
    (translate_arch : ∀ (w' : InfinitePlace K) (k : rowIsometrySubgroup₀ w'.Completion) (φ : Fn K),
      smoothData (IsArchSmoothAtComplex hw) ArchDirComplex (archDerivAtComplex hw) φ →
        IsArchSmoothAtComplex hw (rightTranslate K (rowIsometryInclAt₀ K w' k) φ) ∧
        (∀ d : ArchDirComplex,
          Continuous (archDerivAtComplex hw d (rightTranslate K (rowIsometryInclAt₀ K w' k) φ))) ∧
        (∀ d d' : ArchDirComplex, Continuous (archDerivAtComplex hw d
          (archDerivAtComplex hw d' (rightTranslate K (rowIsometryInclAt₀ K w' k) φ)))) ∧
        cas (rightTranslate K (rowIsometryInclAt₀ K w' k) φ) =
          rightTranslate K (rowIsometryInclAt₀ K w' k) (cas φ))
    (conv_arch : ∀ (f : Fn K) (tys : ArchTypeFamily K), IsFactorizableTestFn K f →
      IsArchBiFinite K tys f → ∀ (φ : Fn K),
      smoothData (IsArchSmoothAtComplex hw) ArchDirComplex (archDerivAtComplex hw) φ →
        IsArchSmoothAtComplex hw (rightConv K φ f) ∧
        (∀ d : ArchDirComplex, Continuous (archDerivAtComplex hw d (rightConv K φ f))) ∧
        (∀ d d' : ArchDirComplex, Continuous (archDerivAtComplex hw d
          (archDerivAtComplex hw d' (rightConv K φ f)))) ∧
        cas (rightConv K φ f) = rightConv K (cas φ) f) :
    ArchCut K where
  dir := ArchDirComplex
  sm := IsArchSmoothAtComplex hw
  deriv := archDerivAtComplex hw
  casimir := cas
  sm_zero := isArchSmoothAtComplex_const hw 0
  sm_add hφ hψ := hφ.add hψ
  sm_smul hφ c := hφ.smul c
  sm_comp_mul_right _g hk hφ := hφ.comp_mul_right hk
  deriv_zero d := archDerivAtComplex_const hw d 0
  deriv_add d _φ _ψ hφ hψ := archDerivAtComplex_add hφ hψ d
  deriv_smul d c φ := archDerivAtComplex_smul hw d c φ
  deriv_sm d _φ hφ := hφ.archDerivAtComplex d
  deriv_comp_mul_right d φ _g hk := archDerivAtComplex_comp_mul_right hw d φ hk
  casimir_zero := cas_zero
  casimir_add := cas_add
  casimir_smul := cas_smul
  casimir_comp_mul_right := cas_comp
  translate_arch := translate_arch
  conv_arch := conv_arch


end AutomorphicForm.CasimirCut

-- AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent
theorem AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAtComplex_and_archCasimirAtComplex_eq_smul_of_isCuspConstituent
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥)
    (w : InfinitePlace K) (hw : w.IsComplex) :
    ∃ lam lam' : ℂ, ∀ x ∈ V, IsArchSmoothAtComplex hw x ∧ (∀ d : ArchDirComplex, Continuous (archDerivAtComplex hw d x)) ∧
      (∀ d d' : ArchDirComplex, Continuous (archDerivAtComplex hw d (archDerivAtComplex hw d' x))) ∧
      archCasimirAtComplex hw x = lam • x ∧ archCasimirBarAtComplex hw x = lam' • x
  := by
  classical
  let X : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) :=
    V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
      (adelicBox K)) N ⊓ archCutSubmodule K tys
  have hXne : X ≠ ⊥ := hX
  haveI : FiniteDimensional ℂ X :=
    AutomorphicForm.finiteDimensional_inf_levelInvariantSubmodule_inf_archCutSubmodule_of_isCuspConstituent
      K c u d₁ d₂ T hd hcov ξ N hN tys V hV
  haveI : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hXne
  have hSMO : ∀ (x : AdelicGL2 (𝓞 K) K → ℂ), x ∈ X →
      IsArchSmoothAtComplex hw x ∧ (∀ d : ArchDirComplex, Continuous (archDerivAtComplex hw d x)) ∧
      (∀ d d' : ArchDirComplex, Continuous (archDerivAtComplex hw d (archDerivAtComplex hw d' x))) ∧
      archCasimirAtComplex hw x ∈ X ∧ archCasimirBarAtComplex hw x ∈ X :=
    fun x hx =>
      AutomorphicForm.CuspidalConstituent.isArchSmoothAtComplex_and_continuous_archDerivAtComplex_and_archCasimirAtComplex_mem_of_mem_cut
        K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys w hw x hx
  let A : AutomorphicForm.CasimirCut.ArchCut K :=
    AutomorphicForm.CasimirCut.archCutComplex K w hw (archCasimirAtComplex hw)
      (fun hφ hψ => AutomorphicForm.LeftCasimirComplex.archCasimirAtComplex_add' hw hφ hψ)
      (fun c φ => AutomorphicForm.LeftCasimirComplex.archCasimirAtComplex_smul' hw c φ)
      (archCasimirAtComplex_const hw 0)
      (fun φ g hk => archCasimirAtComplex_comp_mul_right hw φ hk)
      (by
        rintro w' k φ ⟨hφc, hφs, hφ1, hφ2⟩
        obtain ⟨hs, h1, h2, hΩ, -⟩ :=
          (AutomorphicForm.archCasimirAtComplex_rightTranslate_and_rightConv_of_continuous_archDerivAtComplex
            K w hw φ hφc hφs hφ1 hφ2).1 w' k
        exact ⟨hs, h1, h2, hΩ⟩)
      (by
        rintro f tys' hf hbf φ ⟨hφc, hφs, hφ1, hφ2⟩
        obtain ⟨hs, h1, h2, hΩ, -⟩ :=
          (AutomorphicForm.archCasimirAtComplex_rightTranslate_and_rightConv_of_continuous_archDerivAtComplex
            K w hw φ hφc hφs hφ1 hφ2).2 f tys' hf hbf
        exact ⟨hs, h1, h2, hΩ⟩)
  let A' : AutomorphicForm.CasimirCut.ArchCut K :=
    AutomorphicForm.CasimirCut.archCutComplex K w hw (archCasimirBarAtComplex hw)
      (fun hφ hψ => AutomorphicForm.LeftCasimirComplex.archCasimirBarAtComplex_add' hw hφ hψ)
      (fun c φ => AutomorphicForm.LeftCasimirComplex.archCasimirBarAtComplex_smul' hw c φ)
      (archCasimirBarAtComplex_const hw 0)
      (fun φ g hk => archCasimirBarAtComplex_comp_mul_right hw φ hk)
      (by
        rintro w' k φ ⟨hφc, hφs, hφ1, hφ2⟩
        obtain ⟨hs, h1, h2, -, hΩ⟩ :=
          (AutomorphicForm.archCasimirAtComplex_rightTranslate_and_rightConv_of_continuous_archDerivAtComplex
            K w hw φ hφc hφs hφ1 hφ2).1 w' k
        exact ⟨hs, h1, h2, hΩ⟩)
      (by
        rintro f tys' hf hbf φ ⟨hφc, hφs, hφ1, hφ2⟩
        obtain ⟨hs, h1, h2, -, hΩ⟩ :=
          (AutomorphicForm.archCasimirAtComplex_rightTranslate_and_rightConv_of_continuous_archDerivAtComplex
            K w hw φ hφc hφs hφ1 hφ2).2 f tys' hf hbf
        exact ⟨hs, h1, h2, hΩ⟩)
  let O : AutomorphicForm.CasimirCut.OnCut A X :=
    { sm := fun x hx => (hSMO x hx).1
      deriv1 := fun x hx d => (hSMO x hx).2.1 d
      deriv2 := fun x hx d d' => (hSMO x hx).2.2.1 d d'
      casimir_mem := fun x hx => (hSMO x hx).2.2.2.1 }
  let O' : AutomorphicForm.CasimirCut.OnCut A' X :=
    { sm := fun x hx => (hSMO x hx).1
      deriv1 := fun x hx d => (hSMO x hx).2.1 d
      deriv2 := fun x hx d d' => (hSMO x hx).2.2.1 d d'
      casimir_mem := fun x hx => (hSMO x hx).2.2.2.2 }
  obtain ⟨lam, x₀, hx₀ne, hx₀eq⟩ := AutomorphicForm.CasimirCut.OnCut.exists_eigenvector O
  obtain ⟨lam', x₁, hx₁ne, hx₁eq⟩ := AutomorphicForm.CasimirCut.OnCut.exists_eigenvector O'
  have hcut : AutomorphicForm.CasimirCut.ArchCut.cut A V lam = V :=
    AutomorphicForm.CasimirCut.ArchCut.cut_eq_of_good A hV x₀.2.1.1 ⟨O.sm x₀ x₀.2, O.deriv1 x₀ x₀.2, O.deriv2 x₀ x₀.2, hx₀eq⟩ hx₀ne
  have hcut' : AutomorphicForm.CasimirCut.ArchCut.cut A' V lam' = V :=
    AutomorphicForm.CasimirCut.ArchCut.cut_eq_of_good A' hV x₁.2.1.1 ⟨O'.sm x₁ x₁.2, O'.deriv1 x₁ x₁.2, O'.deriv2 x₁ x₁.2, hx₁eq⟩
      hx₁ne
  refine ⟨lam, lam', fun x hx => ?_⟩
  have hx₁ : x ∈ AutomorphicForm.CasimirCut.ArchCut.cut A V lam := by rw [hcut]; exact hx
  have hx₂ : x ∈ AutomorphicForm.CasimirCut.ArchCut.cut A' V lam' := by rw [hcut']; exact hx
  exact ⟨hx₁.2.1, hx₁.2.2.1, hx₁.2.2.2.1, hx₁.2.2.2.2, hx₂.2.2.2.2⟩

-- AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_forall_isReal
theorem AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_forall_isReal
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥)
    (hreal : ∀ v : InfinitePlace K, v.IsReal)
    (w : InfinitePlace K) (hw : w.IsReal) :
    ∃ lam : ℂ, ∀ x ∈ V, IsArchSmoothAt hw x ∧ (∀ d : ArchDir, Continuous (archDerivAt hw d x)) ∧
      (∀ d d' : ArchDir, Continuous (archDerivAt hw d (archDerivAt hw d' x))) ∧ archCasimirAt hw x = lam • x
  := by
  classical
  obtain ⟨χ, hXχ⟩ :=
    AutomorphicForm.CuspidalConstituent.exists_inf_archCutSubmodule_ofChar_ne_bot_of_ne_bot
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV hreal N hN tys hX
  clear hX
  let X : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) :=
    V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
      (adelicBox K)) N ⊓ archCutSubmodule K (ArchTypeFamily.ofChar K χ)
  have hXne : X ≠ ⊥ := hXχ
  haveI : FiniteDimensional ℂ X :=
    AutomorphicForm.finiteDimensional_inf_levelInvariantSubmodule_inf_archCutSubmodule_of_isCuspConstituent
      K c u d₁ d₂ T hd hcov ξ N hN (ArchTypeFamily.ofChar K χ) V hV
  haveI : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hXne
  have hSMO : ∀ (x : AdelicGL2 (𝓞 K) K → ℂ), x ∈ X →
      IsArchSmoothAt hw x ∧ (∀ d : ArchDir, Continuous (archDerivAt hw d x)) ∧
      (∀ d d' : ArchDir, Continuous (archDerivAt hw d (archDerivAt hw d' x))) ∧
      archCasimirAt hw x ∈ X :=
    fun x hx =>
      AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut_ofChar
        K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV hreal N hN χ w hw x hx
  let A : AutomorphicForm.CasimirCut.ArchCut K := AutomorphicForm.CasimirCut.archCutReal K w hw
  let O : AutomorphicForm.CasimirCut.OnCut A X :=
    { sm := fun x hx => (hSMO x hx).1
      deriv1 := fun x hx d => (hSMO x hx).2.1 d
      deriv2 := fun x hx d d' => (hSMO x hx).2.2.1 d d'
      casimir_mem := fun x hx => (hSMO x hx).2.2.2 }
  obtain ⟨lam, x₀, hx₀ne, hx₀eq⟩ := AutomorphicForm.CasimirCut.OnCut.exists_eigenvector O
  have hcut : AutomorphicForm.CasimirCut.ArchCut.cut A V lam = V :=
    AutomorphicForm.CasimirCut.ArchCut.cut_eq_of_good A hV x₀.2.1.1 ⟨O.sm x₀ x₀.2, O.deriv1 x₀ x₀.2, O.deriv2 x₀ x₀.2, hx₀eq⟩ hx₀ne
  refine ⟨lam, fun x hx => ?_⟩
  have hxc : x ∈ AutomorphicForm.CasimirCut.ArchCut.cut A V lam := by rw [hcut]; exact hx
  exact hxc.2

-- the frozen row carries the existence of a complex place, which this route does not read
set_option linter.unusedVariables false in
-- AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_exists_isComplex
theorem AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_exists_isComplex
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥)
    (hcx : ∃ v : InfinitePlace K, v.IsComplex)
    (w : InfinitePlace K) (hw : w.IsReal) :
    ∃ lam : ℂ, ∀ x ∈ V, IsArchSmoothAt hw x ∧ (∀ d : ArchDir, Continuous (archDerivAt hw d x)) ∧
      (∀ d d' : ArchDir, Continuous (archDerivAt hw d (archDerivAt hw d' x))) ∧ archCasimirAt hw x = lam • x
  := by
  classical
  let X : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ) :=
    V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
      (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
      (adelicBox K)) N ⊓ archCutSubmodule K tys
  have hXne : X ≠ ⊥ := hX
  haveI : FiniteDimensional ℂ X :=
    AutomorphicForm.finiteDimensional_inf_levelInvariantSubmodule_inf_archCutSubmodule_of_isCuspConstituent
      K c u d₁ d₂ T hd hcov ξ N hN tys V hV
  haveI : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hXne
  have hSMO : ∀ (x : AdelicGL2 (𝓞 K) K → ℂ), x ∈ X →
      IsArchSmoothAt hw x ∧ (∀ d : ArchDir, Continuous (archDerivAt hw d x)) ∧
      (∀ d d' : ArchDir, Continuous (archDerivAt hw d (archDerivAt hw d' x))) ∧
      archCasimirAt hw x ∈ X :=
    fun x hx =>
      AutomorphicForm.CuspidalConstituent.isArchSmoothAt_and_continuous_archDerivAt_and_archCasimirAt_mem_of_mem_cut
        K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys w hw x hx
  let A : AutomorphicForm.CasimirCut.ArchCut K := AutomorphicForm.CasimirCut.archCutReal K w hw
  let O : AutomorphicForm.CasimirCut.OnCut A X :=
    { sm := fun x hx => (hSMO x hx).1
      deriv1 := fun x hx d => (hSMO x hx).2.1 d
      deriv2 := fun x hx d d' => (hSMO x hx).2.2.1 d d'
      casimir_mem := fun x hx => (hSMO x hx).2.2.2 }
  obtain ⟨lam, x₀, hx₀ne, hx₀eq⟩ := AutomorphicForm.CasimirCut.OnCut.exists_eigenvector O
  have hcut : AutomorphicForm.CasimirCut.ArchCut.cut A V lam = V :=
    AutomorphicForm.CasimirCut.ArchCut.cut_eq_of_good A hV x₀.2.1.1 ⟨O.sm x₀ x₀.2, O.deriv1 x₀ x₀.2, O.deriv2 x₀ x₀.2, hx₀eq⟩ hx₀ne
  refine ⟨lam, fun x hx => ?_⟩
  have hxc : x ∈ AutomorphicForm.CasimirCut.ArchCut.cut A V lam := by rw [hcut]; exact hx
  exact hxc.2

-- The general form of this module's two `exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_…`
-- rows: the two variants (`_of_forall_isReal`, `_of_exists_isComplex`) are its two cases.
theorem AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent
    (K : Type) [Field K] [NumberField K]
    (c u d₁ d₂ : ℝ) (T : Finset (AdelicGL2 (𝓞 K) K))
    (hc : 0 < c) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hcov : CoversModCentre K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂))
    (ξ : (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)).Z →* ℂˣ)
    (V : Submodule ℂ (AdelicGL2 (𝓞 K) K → ℂ))
    (hV : IsCuspConstituent K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) ξ V)
    (N : Ideal (𝓞 K)) (hN : N ≠ ⊥) (tys : AutomorphicForm.ArchTypeFamily K)
    (hX : V ⊓ levelInvariantSubmodule K (productionPinsOf K (⋃ x ∈ T, (· * x) '' centreCutSiegelSet K c u d₁ d₂)
        (fun N => levelOne (𝓞 K) K N ⊓ finiteAdelicGL2Subgroup K) (fun v => heckeGen (𝓞 K) K v)
        (adelicBox K)) N ⊓ archCutSubmodule K tys ≠ ⊥)
    (w : InfinitePlace K) (hw : w.IsReal) :
    ∃ lam : ℂ, ∀ x ∈ V, IsArchSmoothAt hw x ∧ (∀ d : ArchDir, Continuous (archDerivAt hw d x)) ∧
      (∀ d d' : ArchDir, Continuous (archDerivAt hw d (archDerivAt hw d' x))) ∧ archCasimirAt hw x = lam • x := by
  by_cases hreal : ∀ v : InfinitePlace K, v.IsReal
  · exact AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_forall_isReal
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX hreal w hw
  · have hcx : ∃ v : InfinitePlace K, v.IsComplex := by
      push Not at hreal
      obtain ⟨v, hv⟩ := hreal
      exact ⟨v, InfinitePlace.not_isReal_iff_isComplex.1 hv⟩
    exact AutomorphicForm.CuspidalConstituent.exists_forall_isArchSmoothAt_and_archCasimirAt_eq_smul_of_isCuspConstituent_of_exists_isComplex
      K c u d₁ d₂ T hc hd₁ hd hcov ξ V hV N hN tys hX hcx w hw
