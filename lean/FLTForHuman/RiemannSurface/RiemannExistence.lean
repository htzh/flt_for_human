/-
# Riemann existence on a compact connected complex manifold

This module assembles the analytic Riemann-existence results on an arbitrary compact
connected T2 complex manifold `X : Type` (the Riemann-surface target), using the concrete
analytic divisor sheaves of `AnalyticOD.lean` and the conditional Tier 3 Leray interface of
`CechMontel.lean`.

The analytic input is supplied by the bounded Čech cohomology layer of
`CechBound.lean` and `CoverBound.lean`: the bounded Leray surjectivity and the unified
bounded refinement–extension lemma give finite-dimensionality of `H¹_bdd` on every
chart-disk cover, surjectivity of refinement pullbacks, and an isomorphism between the
bounded and ordinary holomorphic Čech `H¹` on a fixed chart-disk cover.  The genus
`analyticGenus X` is defined as the dimension of `H¹_bdd` on a fixed chart-disk cover;
for isolating refinements of that cover the refinement upper bound supplies the
`g`-dimensional bound needed in the rank argument.  The main Riemann-existence theorems
below are stated **unconditionally** (apart from the standard compact, T2, connected,
charted, analytic-manifold assumptions on `X`) and no `sorry` or new axiom is used.
-/
module

public import FLTForHuman.RiemannSurface.CechMontel
public import FLTForHuman.RiemannSurface.CechBound

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter

namespace RiemannSurface.AnalyticOD

open RiemannSurface.Sheaf
open RiemannSurface.SixTerm
open RiemannSurface.CechBound

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-! ## Complex-linear structure on the analytic divisor sections -/

section ODSectionLinear

variable {D : AnalyticDivisor X} {U : Opens X}

lemma holoRead_smul (V : Opens X) (P : X) (c : ℂ) (f : Holo (X := X) V) :
    holoRead V P (c • f) = c • holoRead V P f := by
  funext z
  unfold holoRead
  by_cases hz : (extChartAt 𝓘(ℂ) P).symm z ∈ V
  · simp only [extendByZero_apply_of_mem hz, Pi.smul_apply, smul_eq_mul]
    rfl
  · simp only [extendByZero_apply_of_not_mem hz, Pi.smul_apply, smul_eq_mul, mul_zero]

lemma chartExpr_smul (D : AnalyticDivisor X) (U : Opens X)
    (f : Holo (X := X) (punctured D U)) (P : X) (c : ℂ) :
    chartExpr D U (c • f) P = c • chartExpr D U f P := by
  funext z
  unfold chartExpr
  rw [holoRead_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Complex scalar multiplication on sections of `O_X(D)`. -/
noncomputable def ODSection.smul (D : AnalyticDivisor X) (U : Opens X) (c : ℂ)
    (s : ODSection D U) : ODSection D U :=
  ODSection.ofExtend (c • s.toHolo) (fun P hP => by
    obtain ⟨g, hgAn, hgEq⟩ := s.extend P hP
    refine ⟨fun z => c * g z, analyticAt_const.mul hgAn, ?_⟩
    filter_upwards [hgEq] with z hz
    rw [hz, chartExpr_smul]
    simp [Pi.smul_apply, smul_eq_mul])

noncomputable instance ODSection.instSMul (D : AnalyticDivisor X) (U : Opens X) :
    SMul ℂ (ODSection D U) :=
  ⟨fun c s => ODSection.smul D U c s⟩

@[simp] lemma ODSection.toHolo_smul (c : ℂ) (s : ODSection D U) :
    (c • s : ODSection D U).toHolo = c • s.toHolo := rfl

noncomputable instance ODSection.instModule (D : AnalyticDivisor X) (U : Opens X) :
    Module ℂ (ODSection D U) where
  smul := (· • ·)
  one_smul s := by
    apply ODSection.ext
    ext z
    simp
  mul_smul a b s := by
    apply ODSection.ext
    ext z
    simp [mul_smul]
  smul_zero a := by
    apply ODSection.ext
    simp
  smul_add a s t := by
    apply ODSection.ext
    simp [smul_add]
  add_smul a b s := by
    apply ODSection.ext
    simp [add_smul]
  zero_smul s := by
    apply ODSection.ext
    simp

lemma ODSection.total_smul (c : ℂ) (s : ODSection D U) (x : X) :
    (c • s).total x = c * s.total x := by
  unfold ODSection.total
  by_cases hx : x ∈ (punctured D U : Set X)
  · rw [extendByZero_apply_of_mem hx, extendByZero_apply_of_mem hx]
    change (c • s.toHolo).1 ⟨x, hx⟩ = c * s.toHolo.1 ⟨x, hx⟩
    rfl
  · rw [extendByZero_apply_of_not_mem hx, extendByZero_apply_of_not_mem hx,
      mul_zero]

lemma holoRes_smul' {U V : Opens X} (h : V ≤ U) (c : ℂ) (f : Holo (X := X) U) :
    holoRes (X := X) h (c • f) = c • holoRes (X := X) h f := by
  apply Subtype.ext
  funext x
  rfl

lemma ODSection.restrict_smul {V : Opens X} (h : V ≤ U) (c : ℂ) (s : ODSection D U) :
    (c • s).restrict h = c • s.restrict h := by
  apply ODSection.ext
  change holoRes (X := X) (punctured_mono (D := D) h) (c • s.toHolo) =
    c • holoRes (X := X) (punctured_mono (D := D) h) s.toHolo
  rw [holoRes_smul']

/-- `O_X(D)` is a complex-linear sheaf. -/
noncomputable instance linearSheaf_analyticODSheaf (D : AnalyticDivisor X) :
    RiemannSurface.EulerCharacteristic.LinearSheaf (analyticODSheaf D) where
  module U := (inferInstance : Module ℂ (ODSection D U))
  res_smul := by
    intro U V h c s
    exact ODSection.restrict_smul h c s

/-- `holoCongr` commutes with scalar multiplication. -/
lemma holoCongr_smul {V W : Opens X} (h : V = W) (c : ℂ) (f : Holo (X := X) W) :
    holoCongr h (c • f) = c • holoCongr h f := by
  cases h
  rfl

/-- The comparison `O_X(0) ≅ O_X` of `AnalyticOD.lean` is complex linear. -/
lemma zeroSectionEquiv_smul (U : Opens X) (c : ℂ) (s : ODSection (0 : AnalyticDivisor X) U) :
    zeroSectionEquiv U (c • s) = c • zeroSectionEquiv U s := by
  simp only [zeroSectionEquiv_apply]
  rw [ODSection.toHolo_smul, holoCongr_smul]

/-- Complex-linear version of `zeroSectionEquiv`. -/
noncomputable def zeroSectionLinearEquiv (U : Opens X) :
    ODSection (0 : AnalyticDivisor X) U ≃ₗ[ℂ] Holo (X := X) U where
  toFun := zeroSectionEquiv U
  invFun := (zeroSectionEquiv U).symm
  map_add' := (zeroSectionEquiv U).map_add
  map_smul' := zeroSectionEquiv_smul U
  left_inv := (zeroSectionEquiv U).left_inv
  right_inv := (zeroSectionEquiv U).right_inv

end ODSectionLinear

/-! ## Linear structures on the skyscraper sheaves -/

section SkyscraperLinear

noncomputable instance skyscraperSectionSMul (P : X) (U : Opens X) :
    SMul ℂ (SkyscraperSection P U) :=
  ⟨fun c s => ⟨c * s.1, by
    intro hnot
    rw [s.2 hnot, mul_zero]⟩⟩

@[simp] lemma skyscraperSection_smul_val (P : X) (U : Opens X) (c : ℂ)
    (s : SkyscraperSection P U) : (c • s).1 = c * s.1 := rfl

noncomputable instance skyscraperSectionModule (P : X) (U : Opens X) :
    Module ℂ (SkyscraperSection P U) where
  one_smul s := by apply Subtype.ext; simp
  mul_smul a b s := by apply Subtype.ext; simp [mul_assoc]
  smul_zero c := by apply Subtype.ext; simp
  smul_add c s t := by apply Subtype.ext; simp [mul_add]
  add_smul a b s := by apply Subtype.ext; simp [add_mul]
  zero_smul s := by apply Subtype.ext; simp

lemma skyscraperRes_smul (P : X) {U V : Opens X} (h : V ≤ U) (c : ℂ)
    (s : SkyscraperSection P U) :
    skyscraperRes P h (c • s) = c • skyscraperRes P h s := by
  apply Subtype.ext
  classical
  unfold skyscraperRes skyscraperResFun
  by_cases hP : P ∈ V
  · simp [hP]
  · simp [hP]

noncomputable instance linearSheaf_skyscraperSheaf (P : X) :
    RiemannSurface.EulerCharacteristic.LinearSheaf (skyscraperSheaf P) where
  module U := (inferInstance : Module ℂ (SkyscraperSection P U))
  res_smul := by
    intro U V h c s
    exact skyscraperRes_smul P h c s

lemma multiSkyscraperRes_smul (S : Finset X) {U V : Opens X} (h : V ≤ U) (c : ℂ)
    (s : MultiSkyscraperSection S U) :
    multiSkyscraperRes S h (c • s) = c • multiSkyscraperRes S h s := by
  funext P
  exact skyscraperRes_smul (P : X) h c (s P)

noncomputable instance linearSheaf_multiSkyscraperSheaf (S : Finset X) :
    RiemannSurface.EulerCharacteristic.LinearSheaf (multiSkyscraperSheaf S) where
  module U := (inferInstance : Module ℂ (MultiSkyscraperSection S U))
  res_smul := by
    intro U V h c s
    exact multiSkyscraperRes_smul S h c s

/-- Sections of the skyscraper sheaf over `⊤` are just complex numbers. -/
noncomputable def skyscraperTopLinearEquiv (P : X) :
    SkyscraperSection P (⊤ : Opens X) ≃ₗ[ℂ] ℂ where
  toFun s := s.1
  invFun c := ⟨c, fun hnot => (hnot trivial).elim⟩
  map_add' s t := rfl
  map_smul' c s := rfl
  left_inv s := by apply Subtype.ext; rfl
  right_inv c := rfl

instance finiteDimensional_skyscraperTop (P : X) :
    FiniteDimensional ℂ (SkyscraperSection P (⊤ : Opens X)) :=
  (skyscraperTopLinearEquiv P).symm.finiteDimensional

lemma finrank_skyscraperTop (P : X) :
    Module.finrank ℂ (SkyscraperSection P (⊤ : Opens X)) = 1 := by
  rw [(skyscraperTopLinearEquiv P).finrank_eq]
  simp

/-- Sections of the multi-point skyscraper over `⊤` are functions on `S`. -/
noncomputable def multiSkyscraperTopLinearEquiv (S : Finset X) :
    MultiSkyscraperSection S (⊤ : Opens X) ≃ₗ[ℂ] (S → ℂ) where
  toFun s P := (s P).1
  invFun f P := ⟨f P, fun hnot => (hnot trivial).elim⟩
  map_add' s t := rfl
  map_smul' c s := rfl
  left_inv s := by funext P; apply Subtype.ext; rfl
  right_inv f := rfl

instance finiteDimensional_multiSkyscraperTop (S : Finset X) :
    FiniteDimensional ℂ (MultiSkyscraperSection S (⊤ : Opens X)) :=
  (multiSkyscraperTopLinearEquiv S).symm.finiteDimensional

lemma finrank_multiSkyscraperTop (S : Finset X) :
    Module.finrank ℂ (MultiSkyscraperSection S (⊤ : Opens X)) = S.card := by
  rw [(multiSkyscraperTopLinearEquiv S).finrank_eq]
  rw [Module.finrank_pi]
  simp

end SkyscraperLinear


/-! ## Linearity of the inclusion and principal-part maps -/

section LinearMaps

lemma principalPartValueAt_smul (E : AnalyticDivisor X) (P : X) (U : Opens X)
    (c : ℂ) (s : ODSection E U) :
    principalPartValueAt E P U (c • s) = c • principalPartValueAt E P U s := by
  classical
  apply Subtype.ext
  by_cases hP : P ∈ U
  · change (principalPartValueAt E P U (c • s)).1 =
      c * (principalPartValueAt E P U s).1
    rw [principalPartValueAt_of_mem E P U (c • s) hP,
      principalPartValueAt_of_mem E P U s hP]
    have hs := principalPartExtensionAt_spec E P U s hP
    have hcs := principalPartExtensionAt_spec E P U (c • s) hP
    have heq : principalPartExtensionAt E P U (c • s) hP =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ) P P)]
        fun z => c * principalPartExtensionAt E P U s hP z := by
      filter_upwards [hcs.2, hs.2] with z hzCS hzS
      rw [hzCS, hzS]
      rw [show (c • s).toHolo = c • s.toHolo from rfl, chartExpr_smul]
      simp [Pi.smul_apply, smul_eq_mul]
    have huniq := analyticAt_value_eq_of_eventuallyEq_nhdsNE hcs.1
      (analyticAt_const.mul hs.1) heq
    simpa [Pi.smul_apply, smul_eq_mul] using huniq
  · rw [principalPartValueAt_of_not_mem E P U (c • s) hP,
      principalPartValueAt_of_not_mem E P U s hP]
    simp

lemma principalPartValue_smul (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (c : ℂ) (s : ODSection (D + pointDivisor P) U) :
    principalPartValue D P U (c • s) = c • principalPartValue D P U s := by
  rw [← principalPartValueAt_add_pointDivisor D P U (c • s),
    ← principalPartValueAt_add_pointDivisor D P U s]
  exact principalPartValueAt_smul (D + pointDivisor P) P U c s

lemma divisorInclSection_smul (D : AnalyticDivisor X) (P : X) (U : Opens X)
    (c : ℂ) (s : ODSection D U) :
    divisorInclSection D P U (c • s) = c • divisorInclSection D P U s := by
  apply ODSection.ext
  apply Subtype.ext
  funext x
  have hx : (x : X) ∈ (punctured (D + pointDivisor P) U : Set X) := x.2
  rw [divisorInclSection_toHolo_apply (D := D) (P := P) (U := U) (c • s) hx]
  change (c • s).total x =
    (c • (divisorInclSection D P U s).toHolo).1 x
  rw [show (c • (divisorInclSection D P U s).toHolo).1 x =
      c * (divisorInclSection D P U s).toHolo.1 x from rfl]
  rw [divisorInclSection_toHolo_apply (D := D) (P := P) (U := U) s hx]
  exact ODSection.total_smul c s x

lemma divisorInclFinsetSection_smul (D : AnalyticDivisor X) (S : Finset X)
    (U : Opens X) (c : ℂ) (s : ODSection D U) :
    divisorInclFinsetSection D S U (c • s) =
      c • divisorInclFinsetSection D S U s := by
  apply ODSection.ext
  apply Subtype.ext
  funext x
  have hx : (x : X) ∈ (punctured (D + sumPointDivisor S) U : Set X) := x.2
  change (divisorInclFinsetSection D S U (c • s)).toHolo.1 x =
    (c • (divisorInclFinsetSection D S U s).toHolo).1 x
  rw [show (c • (divisorInclFinsetSection D S U s).toHolo).1 x =
      c * (divisorInclFinsetSection D S U s).toHolo.1 x from rfl]
  rw [← ODSection.total_apply_of_mem (divisorInclFinsetSection D S U (c • s)) hx]
  rw [divisorInclFinsetSection_total_of_mem D S (c • s) hx]
  rw [← ODSection.total_apply_of_mem (divisorInclFinsetSection D S U s) hx]
  rw [divisorInclFinsetSection_total_of_mem D S s hx]
  exact ODSection.total_smul c s (x : X)

noncomputable instance divisorInclHom_linear (D : AnalyticDivisor X) (P : X) :
    RiemannSurface.EulerCharacteristic.LinearSheafHom (analyticODSheaf D)
      (analyticODSheaf (D + pointDivisor P)) (divisorInclHom D P) where
  app_smul := by
    intro U c s
    exact divisorInclSection_smul D P U c s

noncomputable instance principalPartHom_linear (D : AnalyticDivisor X) (P : X) :
    RiemannSurface.EulerCharacteristic.LinearSheafHom
      (analyticODSheaf (D + pointDivisor P)) (skyscraperSheaf P)
      (principalPartHom D P) where
  app_smul := by
    intro U c s
    exact principalPartValue_smul D P U c s

noncomputable instance divisorInclFinsetHom_linear (D : AnalyticDivisor X) (S : Finset X) :
    RiemannSurface.EulerCharacteristic.LinearSheafHom (analyticODSheaf D)
      (analyticODSheaf (D + sumPointDivisor S)) (divisorInclFinsetHom D S) where
  app_smul := by
    intro U c s
    exact divisorInclFinsetSection_smul D S U c s

noncomputable instance multiPrincipalPartHom_linear (D : AnalyticDivisor X) (S : Finset X) :
    RiemannSurface.EulerCharacteristic.LinearSheafHom
      (analyticODSheaf (D + sumPointDivisor S)) (multiSkyscraperSheaf S)
      (multiPrincipalPartHom D S) where
  app_smul := by
    intro U c s
    funext P
    exact principalPartValueAt_smul (D + sumPointDivisor S) (P : X) U c s

end LinearMaps

/-! ## The comparison `O_X(0) ≅ O_X` and its effect on Čech cohomology -/

section ZeroComparisonCech

variable {U V : Opens X}

/-- Restriction commutes with the comparison `O_X(0) ≅ O_X`. -/
lemma zeroSectionEquiv_restrict (h : V ≤ U) (s : ODSection (0 : AnalyticDivisor X) U) :
    zeroSectionEquiv V (s.restrict h) = holoRes (X := X) h (zeroSectionEquiv U s) := by
  apply Subtype.ext
  funext x
  change (holoCongr (punctured_zero V).symm (s.restrict h).toHolo).1 x =
    (holoCongr (punctured_zero U).symm s.toHolo).1 ⟨x, h x.2⟩
  rw [holoCongr_apply, holoCongr_apply]
  rfl

lemma zeroSectionEquiv_symm_restrict (h : V ≤ U) (f : Holo (X := X) U) :
    (zeroSectionEquiv V).symm (holoRes (X := X) h f) =
      ((zeroSectionEquiv U).symm f).restrict h := by
  apply (zeroSectionEquiv V).injective
  rw [(zeroSectionEquiv V).apply_symm_apply]
  rw [zeroSectionEquiv_restrict h ((zeroSectionEquiv U).symm f)]
  rw [(zeroSectionEquiv U).apply_symm_apply]

/-- The sheaf morphism `O_X(0) → O_X` induced by `zeroSectionEquiv`. -/
noncomputable def zeroToHoloHom :
    RiemannSurface.SixTerm.SheafHom (analyticODSheaf (0 : AnalyticDivisor X))
      (holomorphicSheaf (X := X)) where
  app U : ODSection (0 : AnalyticDivisor X) U →+ Holo (X := X) U :=
    { toFun := zeroSectionEquiv U
      map_zero' := (zeroSectionEquiv U).map_zero
      map_add' := (zeroSectionEquiv U).map_add }
  naturality := by
    intro U V h s
    exact zeroSectionEquiv_restrict h s

/-- The inverse sheaf morphism `O_X → O_X(0)`. -/
noncomputable def holoToZeroHom :
    RiemannSurface.SixTerm.SheafHom (holomorphicSheaf (X := X))
      (analyticODSheaf (0 : AnalyticDivisor X)) where
  app U : Holo (X := X) U →+ ODSection (0 : AnalyticDivisor X) U :=
    { toFun := fun f => (zeroSectionEquiv U).symm f
      map_zero' := (zeroSectionEquiv U).symm.map_zero
      map_add' := (zeroSectionEquiv U).symm.map_add }
  naturality := by
    intro U V h f
    exact zeroSectionEquiv_symm_restrict h f

noncomputable instance zeroToHoloHom_linear :
    RiemannSurface.EulerCharacteristic.LinearSheafHom
      (analyticODSheaf (0 : AnalyticDivisor X)) (holomorphicSheaf (X := X))
      (zeroToHoloHom (X := X)) where
  app_smul := by
    intro U c s
    exact zeroSectionEquiv_smul U c s

end ZeroComparisonCech

/-! ## Comparisons on Čech `H⁰` and `H¹` -/

section CechComparison

variable [CompactSpace X] [ConnectedSpace X]
variable {𝒰 : FiniteCover X}

/-- `H⁰(𝒰, O_X(0)) ≃ₗ[ℂ] ℂ`. -/
noncomputable def cechH0ODZeroLinearEquiv :
    CechH0 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰 ≃ₗ[ℂ] ℂ :=
  (RiemannSurface.EulerCharacteristic.cechH0LinearEquiv (ℱ := analyticODSheaf (0 : AnalyticDivisor X)) 𝒰).trans
    ((zeroSectionLinearEquiv (⊤ : Opens X)).trans
      (RiemannSurface.CechMontel.holoTopLinearEquiv (X := X)))

lemma finrank_cechH0_ODZero :
    Module.finrank ℂ (CechH0 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) = 1 := by
  rw [(cechH0ODZeroLinearEquiv (X := X) (𝒰 := 𝒰)).finrank_eq]
  simp

noncomputable def cechH0SkyscraperLinearEquiv (P : X) :
    CechH0 (skyscraperSheaf (X := X) P) 𝒰 ≃ₗ[ℂ] ℂ :=
  (RiemannSurface.EulerCharacteristic.cechH0LinearEquiv (ℱ := skyscraperSheaf (X := X) P) 𝒰).trans
    (skyscraperTopLinearEquiv (X := X) P)

lemma finrank_cechH0_skyscraper (P : X) :
    Module.finrank ℂ (CechH0 (skyscraperSheaf (X := X) P) 𝒰) = 1 := by
  rw [(cechH0SkyscraperLinearEquiv (X := X) (𝒰 := 𝒰) P).finrank_eq]
  simp

lemma finiteDimensional_cechH0_skyscraper (P : X) :
    FiniteDimensional ℂ (CechH0 (skyscraperSheaf (X := X) P) 𝒰) :=
  (cechH0SkyscraperLinearEquiv (X := X) (𝒰 := 𝒰) P).symm.finiteDimensional

noncomputable def cechH0MultiSkyscraperLinearEquiv (S : Finset X) :
    CechH0 (multiSkyscraperSheaf (X := X) S) 𝒰 ≃ₗ[ℂ] (S → ℂ) :=
  (RiemannSurface.EulerCharacteristic.cechH0LinearEquiv (ℱ := multiSkyscraperSheaf (X := X) S) 𝒰).trans
    (multiSkyscraperTopLinearEquiv (X := X) S)

lemma finrank_cechH0_multiSkyscraper (S : Finset X) :
    Module.finrank ℂ (CechH0 (multiSkyscraperSheaf (X := X) S) 𝒰) = S.card := by
  rw [(cechH0MultiSkyscraperLinearEquiv (X := X) (𝒰 := 𝒰) S).finrank_eq]
  rw [Module.finrank_pi]
  simp

lemma finiteDimensional_cechH0_multiSkyscraper (S : Finset X) :
    FiniteDimensional ℂ (CechH0 (multiSkyscraperSheaf (X := X) S) 𝒰) :=
  (cechH0MultiSkyscraperLinearEquiv (X := X) (𝒰 := 𝒰) S).symm.finiteDimensional

/-- The induced map on `H¹` from `O_X(0)` to `O_X` is bijective with inverse
induced by `holoToZeroHom`. -/
lemma cechH1Map_holoToZero_zeroToHolo (q : CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) :
    RiemannSurface.SixTerm.cechH1Map (holoToZeroHom (X := X)) 𝒰
      (RiemannSurface.SixTerm.cechH1Map (zeroToHoloHom (X := X)) 𝒰 q) = q := by
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [RiemannSurface.SixTerm.cechH1Map_mk, RiemannSurface.SixTerm.cechH1Map_mk]
    congr 1
    apply Subtype.ext
    funext i j
    change (zeroSectionEquiv (𝒰.U i ⊓ 𝒰.U j)).symm
      (zeroSectionEquiv (𝒰.U i ⊓ 𝒰.U j) (z.1 i j)) = z.1 i j
    exact (zeroSectionEquiv (𝒰.U i ⊓ 𝒰.U j)).symm_apply_apply (z.1 i j)

lemma cechH1Map_zeroToHolo_holoToZero
    (q : CechH1 (holomorphicSheaf (X := X)) 𝒰) :
    RiemannSurface.SixTerm.cechH1Map (zeroToHoloHom (X := X)) 𝒰
      (RiemannSurface.SixTerm.cechH1Map (holoToZeroHom (X := X)) 𝒰 q) = q := by
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [RiemannSurface.SixTerm.cechH1Map_mk, RiemannSurface.SixTerm.cechH1Map_mk]
    congr 1
    apply Subtype.ext
    funext i j
    change zeroSectionEquiv (𝒰.U i ⊓ 𝒰.U j)
      ((zeroSectionEquiv (𝒰.U i ⊓ 𝒰.U j)).symm (z.1 i j)) = z.1 i j
    exact (zeroSectionEquiv (𝒰.U i ⊓ 𝒰.U j)).apply_symm_apply (z.1 i j)

noncomputable def cechH1ODZeroLinearEquiv :
    CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰 ≃ₗ[ℂ]
      CechH1 (holomorphicSheaf (X := X)) 𝒰 :=
  LinearEquiv.ofBijective
    (RiemannSurface.EulerCharacteristic.cechH1MapLinear 𝒰 (zeroToHoloHom (X := X)))
    ⟨fun a b hab => by
      have h := congrArg
        (RiemannSurface.SixTerm.cechH1Map (holoToZeroHom (X := X)) 𝒰) hab
      change RiemannSurface.SixTerm.cechH1Map (holoToZeroHom (X := X)) 𝒰
        (RiemannSurface.SixTerm.cechH1Map (zeroToHoloHom (X := X)) 𝒰 a) =
        RiemannSurface.SixTerm.cechH1Map (holoToZeroHom (X := X)) 𝒰
        (RiemannSurface.SixTerm.cechH1Map (zeroToHoloHom (X := X)) 𝒰 b) at h
      rwa [cechH1Map_holoToZero_zeroToHolo a,
        cechH1Map_holoToZero_zeroToHolo b] at h,
     fun y => ⟨RiemannSurface.SixTerm.cechH1Map (holoToZeroHom (X := X)) 𝒰 y, by
       change RiemannSurface.SixTerm.cechH1Map (zeroToHoloHom (X := X)) 𝒰
         (RiemannSurface.SixTerm.cechH1Map (holoToZeroHom (X := X)) 𝒰 y) = y
       exact cechH1Map_zeroToHolo_holoToZero y⟩⟩

end CechComparison

/-! ## Vanishing of `H¹` for the skyscraper sheaf on a cover with a unique chart at `P` -/

section SkyscraperH1


lemma skyscraperRes_val_of_mem (P : X) {U V : Opens X} (h : V ≤ U) (hP : P ∈ V)
    (s : SkyscraperSection P U) :
    (skyscraperRes P h s).1 = s.1 := by
  classical
  unfold skyscraperRes skyscraperResFun
  simp [hP]

lemma skyscraperRes_val_of_not_mem (P : X) {U V : Opens X} (h : V ≤ U) (hP : P ∉ V)
    (s : SkyscraperSection P U) :
    (skyscraperRes P h s).1 = 0 := by
  classical
  unfold skyscraperRes skyscraperResFun
  simp [hP]

lemma skyscraperSections_subsingleton_of_not_mem (P : X) {U : Opens X} (hP : P ∉ U) :
    Subsingleton (SkyscraperSection P U) := by
  constructor
  intro x y
  apply Subtype.ext
  rw [x.2 hP, y.2 hP]

lemma skyscraper_sheaf_sections_subsingleton_of_not_mem (P : X) {U : Opens X}
    (hP : P ∉ U) : Subsingleton ((skyscraperSheaf (X := X) P).sections U) := by
  change Subsingleton (SkyscraperSection P U)
  exact skyscraperSections_subsingleton_of_not_mem P hP

/-- The Čech `H¹` of the generic skyscraper sheaf vanishes on a cover with a unique chart
containing the support point `P`. -/
lemma cechH1_skyscraper_subsingleton_of_unique (P : X) (𝒰 : FiniteCover X)
    (i0 : Fin 𝒰.n) (hi0 : P ∈ 𝒰.U i0)
    (hother : ∀ i : Fin 𝒰.n, i ≠ i0 → P ∉ 𝒰.U i) :
    Subsingleton (CechH1 (skyscraperSheaf (X := X) P) 𝒰) := by
  classical
  constructor
  intro a b
  have hzero : ∀ z : (cechDelta1 (skyscraperSheaf (X := X) P) 𝒰).ker,
      (QuotientAddGroup.mk z : CechH1 (skyscraperSheaf (X := X) P) 𝒰) = 0 := by
    intro z
    have hz : z = 0 := by
      apply Subtype.ext
      funext i j
      by_cases hi : i = i0
      · by_cases hj : j = i0
        · subst i
          subst j
          apply Subtype.ext
          have hcocy : cechDelta1 (skyscraperSheaf (X := X) P) 𝒰 z.1 i0 i0 i0 = 0 := by
            have h := congrFun (congrFun (congrFun z.2 i0) i0) i0
            simpa using h
          have hval := congrArg Subtype.val hcocy
          change (skyscraperRes P (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
                (z.1 i0 i0)).1 -
              (skyscraperRes P (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
                (z.1 i0 i0)).1 +
              (skyscraperRes P inf_le_left (z.1 i0 i0)).1 = 0 at hval
          let hPtriple : P ∈ (((𝒰.U i0 ⊓ 𝒰.U i0) ⊓ 𝒰.U i0 : Opens X) : Set X) :=
            ⟨⟨hi0, hi0⟩, hi0⟩
          have h1 : (skyscraperRes P (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
                (z.1 i0 i0)).1 = (z.1 i0 i0).1 :=
            skyscraperRes_val_of_mem (U := 𝒰.U i0 ⊓ 𝒰.U i0)
              (V := (𝒰.U i0 ⊓ 𝒰.U i0) ⊓ 𝒰.U i0)
              P (le_inf (inf_le_left.trans inf_le_right) inf_le_right) hPtriple (z.1 i0 i0)
          simp only [h1] at hval
          have hz0 : (z.1 i0 i0).1 = 0 := by
            simpa using hval
          change (z.1 i0 i0).1 = (0 : ℂ)
          exact hz0
        · subst i
          have hnot : P ∉ 𝒰.U i0 ⊓ 𝒰.U j := fun h => hother j hj h.2
          haveI := skyscraper_sheaf_sections_subsingleton_of_not_mem P hnot
          exact Subsingleton.elim (z.1 i0 j) 0
      · have hnot : P ∉ 𝒰.U i ⊓ 𝒰.U j := fun h => hother i hi h.1
        haveI := skyscraper_sheaf_sections_subsingleton_of_not_mem P hnot
        exact Subsingleton.elim (z.1 i j) 0
    rw [hz, QuotientAddGroup.mk_zero]
  induction a using QuotientAddGroup.induction_on with
  | H za =>
    induction b using QuotientAddGroup.induction_on with
    | H zb =>
      rw [hzero za, hzero zb]

end SkyscraperH1

/-! ## Finite-dimensionality of `H⁰` and propagation of finite-dimensional `H¹` -/

section FiniteDimensionality

/-- A linear map induced by a linear sheaf morphism on sections over an open set. -/
noncomputable def appLinear {ℱ 𝒢 : AbSheaf X} [RiemannSurface.EulerCharacteristic.LinearSheaf ℱ]
    [RiemannSurface.EulerCharacteristic.LinearSheaf 𝒢] (φ : SheafHom ℱ 𝒢)
    [RiemannSurface.EulerCharacteristic.LinearSheafHom ℱ 𝒢 φ] (U : Opens X) :
    ℱ.sections U →ₗ[ℂ] 𝒢.sections U where
  toFun := φ.app U
  map_add' := (φ.app U).map_add
  map_smul' := fun c x => RiemannSurface.EulerCharacteristic.LinearSheafHom.app_smul U c x

variable [CompactSpace X] [ConnectedSpace X]

lemma finiteDimensional_holoTop :
    FiniteDimensional ℂ (Holo (X := X) (⊤ : Opens X)) :=
  (RiemannSurface.CechMontel.holoTopLinearEquiv (X := X)).symm.finiteDimensional

lemma finiteDimensional_ODSection_top_zero :
    FiniteDimensional ℂ (ODSection (0 : AnalyticDivisor X) (⊤ : Opens X)) := by
  haveI := finiteDimensional_holoTop (X := X)
  exact (zeroSectionLinearEquiv (⊤ : Opens X)).symm.finiteDimensional

/-- Global sections of `O_X(D + P)` are finite-dimensional whenever those of `O_X(D)` are,
because `H⁰(O_X(D + P))` embeds into a quotient of `H⁰(O_X(D))` together with one complex
principal-part direction. -/
lemma finiteDimensional_ODSection_top_add_point (D : AnalyticDivisor X) (P : X)
    [FiniteDimensional ℂ (ODSection D (⊤ : Opens X))] :
    FiniteDimensional ℂ (ODSection (D + pointDivisor P) (⊤ : Opens X)) := by
  let V := ODSection (D + pointDivisor P) (⊤ : Opens X)
  let f : ODSection D (⊤ : Opens X) →ₗ[ℂ] V :=
    appLinear (divisorInclHom D P) (⊤ : Opens X)
  let g : V →ₗ[ℂ] SkyscraperSection P (⊤ : Opens X) :=
    appLinear (principalPartHom D P) (⊤ : Opens X)
  let N : Submodule ℂ V := LinearMap.range f
  have hNker : N = LinearMap.ker g := by
    ext s
    change s ∈ ((divisorInclHom D P).app (⊤ : Opens X)).range ↔
      s ∈ ((principalPartHom D P).app (⊤ : Opens X)).ker
    rw [principalPartHom_exact_mid D P (⊤ : Opens X)]
  have hNfin : FiniteDimensional ℂ N := by
    haveI : FiniteDimensional ℂ (LinearMap.range f) :=
      FiniteDimensional.of_surjective f.rangeRestrict (LinearMap.surjective_rangeRestrict f)
    simpa [N] using (inferInstance : FiniteDimensional ℂ (LinearMap.range f))
  have hQfin : FiniteDimensional ℂ (V ⧸ N) := by
    have hN : N = LinearMap.ker g := hNker
    -- transport the quotient along the equality of submodules
    have e : (V ⧸ N) ≃ₗ[ℂ] (V ⧸ LinearMap.ker g) :=
      Submodule.quotEquivOfEq N (LinearMap.ker g) hN
    haveI : FiniteDimensional ℂ (V ⧸ LinearMap.ker g) := by
      have hRange : FiniteDimensional ℂ (LinearMap.range g) := inferInstance
      exact (LinearMap.quotKerEquivRange g).symm.finiteDimensional
    exact e.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient N

lemma finiteDimensional_cechH0_of_ODSection_top (D : AnalyticDivisor X) (𝒰 : FiniteCover X)
    [FiniteDimensional ℂ (ODSection D (⊤ : Opens X))] :
    FiniteDimensional ℂ (CechH0 (analyticODSheaf D) 𝒰) := by
  haveI : FiniteDimensional ℂ ((analyticODSheaf D).sections (⊤ : Opens X)) := by
    change FiniteDimensional ℂ (ODSection D (⊤ : Opens X))
    infer_instance
  exact (RiemannSurface.EulerCharacteristic.cechH0LinearEquiv
    (ℱ := analyticODSheaf D) 𝒰).symm.finiteDimensional

lemma finiteDimensional_ODSection_top_of_cechH0 (D : AnalyticDivisor X) (𝒰 : FiniteCover X)
    [FiniteDimensional ℂ (CechH0 (analyticODSheaf D) 𝒰)] :
    FiniteDimensional ℂ (ODSection D (⊤ : Opens X)) := by
  haveI : FiniteDimensional ℂ ((analyticODSheaf D).sections (⊤ : Opens X)) :=
    (RiemannSurface.EulerCharacteristic.cechH0LinearEquiv
      (ℱ := analyticODSheaf D) 𝒰).finiteDimensional
  change FiniteDimensional ℂ ((analyticODSheaf D).sections (⊤ : Opens X))
  exact inferInstance

lemma finiteDimensional_cechH1_add_point (D : AnalyticDivisor X) (P : X) (𝒰 : FiniteCover X)
    (hSes : RiemannSurface.SixTerm.ShortExactOnCover 𝒰
      (divisorInclHom D P) (principalPartHom D P))
    [FiniteDimensional ℂ (CechH1 (analyticODSheaf D) 𝒰)]
    (hZero : Subsingleton (CechH1 (skyscraperSheaf (X := X) P) 𝒰)) :
    FiniteDimensional ℂ (CechH1 (analyticODSheaf (D + pointDivisor P)) 𝒰) := by
  classical
  let f := RiemannSurface.EulerCharacteristic.cechH1MapLinear 𝒰 (divisorInclHom D P)
  let g := RiemannSurface.EulerCharacteristic.cechH1MapLinear 𝒰 (principalPartHom D P)
  have hexact : Function.Exact f g := by
    change Function.Exact (RiemannSurface.SixTerm.cechH1Map (divisorInclHom D P) 𝒰)
      (RiemannSurface.SixTerm.cechH1Map (principalPartHom D P) 𝒰)
    exact (RiemannSurface.SixTerm.sixTermExactSeq 𝒰
      (divisorInclHom D P) (principalPartHom D P) hSes).2.2.2.2
  have htarget : FiniteDimensional ℂ (CechH1 (skyscraperSheaf (X := X) P) 𝒰) :=
    FiniteDimensional.of_surjective
      (0 : ℂ →ₗ[ℂ] CechH1 (skyscraperSheaf (X := X) P) 𝒰)
      (fun y => ⟨0, Subsingleton.elim _ y⟩)
  have hg : Function.Surjective g := by
    intro y
    refine ⟨0, ?_⟩
    exact Subsingleton.elim _ _
  exact Module.Finite.of_exact hexact hg

end FiniteDimensionality

/-! ## Genus and finiteness of holomorphic Čech `H¹` -/

section AnalyticGenus

variable [CompactSpace X] [ConnectedSpace X]

/-- A fixed chart-disk cover of `X`, used to define the common genus `analyticGenus X`. -/
noncomputable def fixedChartDiskCover : ChartDiskCover X :=
  Classical.choose (exists_chartDiskCover (X := X))

/-- The common genus `dim_ℂ H¹_bdd(X, O_X)`, defined using the fixed chart-disk cover. -/
noncomputable def analyticGenus : ℕ :=
  Module.finrank ℂ (H1Bdd (fixedChartDiskCover (X := X)))

/-- Concrete finiteness of ordinary holomorphic Čech `H¹` on every chart-disk cover,
transported from bounded Čech cohomology through the isomorphism `jBdd`. -/
theorem finiteDimensional_cechH1_concrete (𝒟 : ChartDiskCover X) :
    FiniteDimensional ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒟.innerFiniteCover) :=
  RiemannSurface.CechBound.finiteDimensional_cechH1_holomorphic 𝒟

lemma finiteDimensional_cechH1_ODZero (𝒟 : ChartDiskCover X) :
    FiniteDimensional ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
      𝒟.innerFiniteCover) := by
  haveI := finiteDimensional_cechH1_concrete (X := X) 𝒟
  exact (cechH1ODZeroLinearEquiv (X := X) (𝒰 := 𝒟.innerFiniteCover)).symm.finiteDimensional

/-- Finite-dimensionality of `H¹` on a cover refining the fixed chart-disk cover, with
dimension bounded by the genus. -/
lemma finrank_cechH1_ODZero_le_genus
    {𝒟 : ChartDiskCover X} (ρ : RiemannSurface.CechBound.BddRefinement
      (fixedChartDiskCover (X := X)) 𝒟) :
    Module.finrank ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
      𝒟.innerFiniteCover) ≤ analyticGenus (X := X) := by
  haveI := finiteDimensional_cechH1_concrete (X := X) 𝒟
  haveI := RiemannSurface.CechBound.finiteDimensional_H1Bdd_chartDisk
    (fixedChartDiskCover (X := X))
  rw [(cechH1ODZeroLinearEquiv (X := X) (𝒰 := 𝒟.innerFiniteCover)).finrank_eq]
  rw [RiemannSurface.CechBound.finrank_cechH1_eq_finrank_H1Bdd]
  exact RiemannSurface.CechBound.finrank_H1Bdd_le_of_refinement ρ

end AnalyticGenus

/-! ## Infinitude of a nonempty complex manifold and finite subsets of prescribed size -/

section Infinitude

variable [Nonempty X]

lemma infinite_of_chartedSpace : Infinite X := by
  classical
  let p : X := Classical.arbitrary X
  let e := extChartAt 𝓘(ℂ) p
  have hpt : e p ∈ e.target := mem_extChartAt_target p
  obtain ⟨ε, hεpos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓘(ℂ)) p) (e p) hpt
  let seq : ℕ → ℂ := fun n => e p + ((ε / (2 * (n + 1)) : ℝ) : ℂ)
  have hseq_ball : ∀ n, seq n ∈ Metric.ball (e p) ε := by
    intro n
    have hnonneg : 0 ≤ ε / (2 * (n + 1) : ℝ) := by positivity
    have hden : (1 : ℝ) < 2 * (n + 1) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hlt : ε / (2 * (n + 1) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n + 1))]
      nlinarith [hεpos]
    have hsub : seq n - (e p : ℂ) = ((ε / (2 * (n + 1)) : ℝ) : ℂ) := by
      simp [seq]
    rw [Metric.mem_ball, dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnonneg]
    exact hlt
  have hseq_target : ∀ n, seq n ∈ e.target := fun n => hball (hseq_ball n)
  let f : ℕ → X := fun n => e.symm (seq n)
  have hinj : Function.Injective f := by
    intro n m hnm
    dsimp [f] at hnm
    have hval : seq n = seq m := by
      calc seq n = e (e.symm (seq n)) := (e.right_inv (hseq_target n)).symm
        _ = e (e.symm (seq m)) := by rw [hnm]
        _ = seq m := e.right_inv (hseq_target m)
    have hcast : ((ε / (2 * (n + 1)) : ℝ) : ℂ) =
        ((ε / (2 * (m + 1)) : ℝ) : ℂ) := by
      have := congrArg (fun z : ℂ => z - e p) hval
      simpa [seq] using this
    have hreal : (ε / (2 * (n + 1)) : ℝ) = (ε / (2 * (m + 1)) : ℝ) :=
      Complex.ofReal_injective hcast
    have hdenn : (2 * (n + 1) : ℝ) ≠ 0 := by positivity
    have hdenm : (2 * (m + 1) : ℝ) ≠ 0 := by positivity
    have hmul : ε * (2 * (m + 1)) = ε * (2 * (n + 1)) :=
      (div_eq_div_iff hdenn hdenm).mp hreal
    have hcancel : (2 * (m + 1) : ℝ) = 2 * (n + 1) :=
      mul_left_cancel₀ (a := ε) hεpos.ne' hmul
    have hnm' : (n : ℝ) = m := by nlinarith
    exact_mod_cast hnm'
  have hrange : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
  exact Set.infinite_univ_iff.mp (hrange.mono (Set.subset_univ _))

/-- Every nonnegative integer occurs as the cardinality of a finite subset of a connected
complex manifold. -/
lemma exists_finset_card_eq (n : ℕ) : ∃ S : Finset X, S.card = n := by
  haveI : Infinite X := infinite_of_chartedSpace (X := X)
  have hinf : (Set.univ : Set X).Infinite := Set.infinite_univ
  obtain ⟨S, -, hcard⟩ := hinf.exists_subset_card_eq n
  exact ⟨S, hcard⟩

end Infinitude

/-! ## Compatibility of gluing with sheaf morphisms -/

section GluingNaturality

lemma cechH0ToSections_map {ℱ 𝒢 : AbSheaf X} (φ : SheafHom ℱ 𝒢) (𝒰 : FiniteCover X)
    (h : CechH0 ℱ 𝒰) :
    cechH0ToSections 𝒢 𝒰 (cechH0Map φ 𝒰 h) =
      φ.app ⊤ (cechH0ToSections ℱ 𝒰 h) := by
  apply 𝒢.locality (fun i => 𝒰.U i) 𝒰.covers
  intro i
  rw [cechH0ToSections_restrict]
  change φ.app (𝒰.U i) (h.1 i) =
    𝒢.res (𝒰.covers ▸ le_iSup 𝒰.U i) (φ.app ⊤ (cechH0ToSections ℱ 𝒰 h))
  rw [← φ.naturality (𝒰.covers ▸ le_iSup 𝒰.U i) (cechH0ToSections ℱ 𝒰 h)]
  rw [cechH0ToSections_restrict]

end GluingNaturality

/-! ## Main theorem 1: nonconstant meromorphic functions -/

lemma exists_ne_zero_mem_ker_of_finrank_lt {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (h : Module.finrank ℂ W < Module.finrank ℂ V) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  by_contra hno
  have hinj : Function.Injective f := by
    intro a b hab
    have hsub : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hzero : a - b = 0 := by
      by_contra hne
      exact hno ⟨a - b, hne, hsub⟩
    exact sub_eq_zero.mp hzero
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  omega

noncomputable instance multiPointInclHom_linear (S : Finset X) :
    RiemannSurface.EulerCharacteristic.LinearSheafHom
      (analyticODSheaf (0 : AnalyticDivisor X))
      (analyticODSheaf (0 + sumPointDivisor S)) (multiPointInclHom S) :=
  divisorInclFinsetHom_linear 0 S

noncomputable instance multiPointPrincipalPartHom_linear (S : Finset X) :
    RiemannSurface.EulerCharacteristic.LinearSheafHom
      (analyticODSheaf (0 + sumPointDivisor S))
      (multiSkyscraperSheaf S) (multiPointPrincipalPartHom S) :=
  multiPrincipalPartHom_linear 0 S

section NonconstantMeromorphic

variable [CompactSpace X] [ConnectedSpace X]

/-- A section with a nonzero principal part at a point `P` in its pole divisor has
nonconstant total function. -/
lemma nonconstant_section_of_principalPartValueAt_ne_zero {E : AnalyticDivisor X} {P : X}
    (hP : P ∈ E.support) (s : ODSection E (⊤ : Opens X))
    (hpp : (principalPartValueAt E P (⊤ : Opens X) s).1 ≠ 0) :
    ∃ x y : X, s.total x ≠ s.total y := by
  by_contra h
  have h : ∀ x y : X, s.total x = s.total y := by
    intro x y
    by_contra hne
    exact h ⟨x, y, hne⟩
  have htotalP : s.total P = 0 :=
    ODSection.total_apply_of_not_mem s (by
      intro hmem
      exact hmem.2 hP)
  have htotal_zero : s.total = fun _ => (0 : ℂ) := by
    funext x
    rw [h x P, htotalP]
  have htoHolo_zero : s.toHolo = 0 := by
    apply Subtype.ext
    funext x
    have hx := congrFun htotal_zero (x : X)
    rw [ODSection.total_apply_of_mem s x.2] at hx
    simpa using hx
  have hzero : s = 0 := by
    apply ODSection.ext
    simpa using htoHolo_zero
  have hpp0 : (principalPartValueAt E P (⊤ : Opens X) s).1 = 0 := by
    rw [hzero]
    simp [principalPartValueAt_zero]
  exact hpp hpp0

lemma exists_component_ne_zero_of_multiSkyscraper_ne_zero {S : Finset X}
    (t : MultiSkyscraperSection S (⊤ : Opens X)) (ht : t ≠ 0) :
    ∃ P : S, (t P).1 ≠ 0 := by
  by_contra h
  apply ht
  funext P
  apply Subtype.ext
  by_contra hP
  exact h ⟨P, hP⟩

/-- **Main theorem 1 (nonconstant meromorphic function).**  For any finite set `S` of
`g + 1` points on `X`, where `g = analyticGenus X`, there is a nonzero global section `s`
of `O_X(D_S)` (`D_S = ∑_{P ∈ S} P`) with a nonzero principal part at some `P ∈ S`.
Equivalently, `s` is a nonconstant meromorphic function on `X` with poles bounded by `D_S`.

The proof is the `g + 1` point dimension count: the connecting map from the
`(g+1)`-dimensional principal-parts space to the `g`-dimensional `H¹(X, O_X)` is not
injective, so its kernel contains a nonzero principal-part class, which by exactness is
the image of a global section of `O_X(D_S)`. -/
theorem exists_nonzero_principal_part_section
    (S : Finset X) (hS : S.card = analyticGenus (X := X) + 1) :
    ∃ s : ODSection (0 + sumPointDivisor S) (⊤ : Opens X), ∃ P : S,
      (principalPartValueAt (0 + sumPointDivisor S) (P : X) (⊤ : Opens X) s).1 ≠ 0 := by
  classical
  let E : AnalyticDivisor X := 0 + sumPointDivisor S
  -- Choose an isolating cover that refines the fixed chart-disk cover, so that the
  -- refinement upper bound controls its bounded Čech `H¹` by `analyticGenus`.
  obtain ⟨𝒟, idx, ρ, hidx, hcenter, hUsub, hwithin, hUdisj, hVdisj,
      hnonimage, hinner⟩ :=
    RiemannSurface.CechBound.exists_bddRefinement_isolatingWithin
      (fixedChartDiskCover (X := X)) S (fun _ => Set.univ)
      (fun _ => isOpen_univ) (fun _ => Set.mem_univ _)
  have hSes : RiemannSurface.SixTerm.ShortExactOnCover 𝒟.innerFiniteCover
      (multiPointInclHom (X := X) S) (multiPointPrincipalPartHom (X := X) S) := by
    refine RiemannSurface.AnalyticOD.shortExactOnCover_of_isolating_multi
      (D := 0) (S := S) (𝒟 := 𝒟) (T := S) (fun P => P.2) idx hidx
      hcenter hUdisj hnonimage ?_
    intro Q hQ
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hQ
    by_contra hQS
    apply hQ
    rw [Finsupp.add_apply, Finsupp.zero_apply, zero_add, sumPointDivisor_apply,
      ite_eq_right hQS]
  let 𝒰 : FiniteCover X := 𝒟.innerFiniteCover
  haveI hfinHolo : FiniteDimensional ℂ
      (CechH1 (holomorphicSheaf (X := X)) 𝒰) :=
    finiteDimensional_cechH1_concrete (X := X) 𝒟
  haveI hfinOD : FiniteDimensional ℂ
      (CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) :=
    finiteDimensional_cechH1_ODZero (X := X) 𝒟
  haveI hfinH0OD : FiniteDimensional ℂ
      (CechH0 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) := by
    haveI := finiteDimensional_ODSection_top_zero (X := X)
    exact finiteDimensional_cechH0_of_ODSection_top (X := X) 0 𝒰
  haveI hfinH0Multi : FiniteDimensional ℂ
      (CechH0 (multiSkyscraperSheaf (X := X) S) 𝒰) :=
    finiteDimensional_cechH0_multiSkyscraper (X := X) (𝒰 := 𝒰) S
  let ι := multiPointInclHom (X := X) S
  let π := multiPointPrincipalPartHom (X := X) S
  let δ : CechH0 (multiSkyscraperSheaf (X := X) S) 𝒰 →ₗ[ℂ]
      CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰 :=
    RiemannSurface.EulerCharacteristic.connectingHomLinear
      (𝒰 := 𝒰) (ι := ι) (π := π) hSes
  have hdimSource : Module.finrank ℂ (CechH0 (multiSkyscraperSheaf (X := X) S) 𝒰) =
      analyticGenus (X := X) + 1 := by
    rw [finrank_cechH0_multiSkyscraper (X := X) (𝒰 := 𝒰) S, hS]
  have hdimTargetLe : Module.finrank ℂ
      (CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) ≤ analyticGenus (X := X) :=
    finrank_cechH1_ODZero_le_genus (X := X) ρ
  have hlt : Module.finrank ℂ
        (CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒰) <
      Module.finrank ℂ (CechH0 (multiSkyscraperSheaf (X := X) S) 𝒰) := by
    rw [hdimSource]
    omega
  obtain ⟨c, hcne, hc0⟩ := exists_ne_zero_mem_ker_of_finrank_lt δ hlt
  have hExact : Function.Exact (cechH0Map π 𝒰) (connectingHom 𝒰 ι π hSes) :=
    (RiemannSurface.SixTerm.sixTermExactSeq 𝒰 ι π hSes).2.2.1
  obtain ⟨b, hb⟩ := (hExact c).mp hc0
  have hbne : cechH0Map π 𝒰 b ≠ 0 := by
    intro hzero
    apply hcne
    rw [← hb, hzero]
  let s : ODSection E (⊤ : Opens X) := cechH0ToSections (analyticODSheaf E) 𝒰 b
  have hmap := cechH0ToSections_map π 𝒰 b
  have htop_ne : π.app ⊤ s ≠ 0 := by
    intro hzero
    apply hbne
    have hres : cechH0ToSections (multiSkyscraperSheaf (X := X) S) 𝒰
        (cechH0Map π 𝒰 b) = 0 := by
      rw [hmap, hzero]
    calc cechH0Map π 𝒰 b
        = cechH0OfSections (multiSkyscraperSheaf (X := X) S) 𝒰
            (cechH0ToSections (multiSkyscraperSheaf (X := X) S) 𝒰
              (cechH0Map π 𝒰 b)) :=
            (cechH0ToSections_left_inv (multiSkyscraperSheaf (X := X) S) 𝒰 _).symm
      _ = cechH0OfSections (multiSkyscraperSheaf (X := X) S) 𝒰 0 := by rw [hres]
      _ = 0 := by
          apply Subtype.ext
          funext i
          simp [cechH0OfSections]
  have hcomp := exists_component_ne_zero_of_multiSkyscraper_ne_zero
    (π.app ⊤ s) htop_ne
  obtain ⟨P, hP⟩ := hcomp
  refine ⟨s, P, ?_⟩
  change (principalPartValueAt E (P : X) (⊤ : Opens X) s).1 ≠ 0
  exact hP

/-- **Main theorem 1, existential form.**  There exists a finite set `S` of `g+1` points and
a nonconstant meromorphic function on `X` represented by a section of `O_X(D_S)` with a
nonzero principal part at some `P ∈ S`. -/
theorem exists_nonconstant_meromorphic_function :
    ∃ (S : Finset X) (s : ODSection (0 + sumPointDivisor S) (⊤ : Opens X)) (P : S),
      S.card = analyticGenus (X := X) + 1 ∧
      (principalPartValueAt (0 + sumPointDivisor S) (P : X) (⊤ : Opens X) s).1 ≠ 0 ∧
      (∃ x y : X, s.total x ≠ s.total y) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_card_eq (X := X) (analyticGenus (X := X) + 1)
  haveI : Infinite X := infinite_of_chartedSpace (X := X)
  obtain ⟨s, P, hpp⟩ := exists_nonzero_principal_part_section (X := X) S hS
  have hnonconst := nonconstant_section_of_principalPartValueAt_ne_zero
    (E := 0 + sumPointDivisor S) (P := (P : X)) ?_ s hpp
  · exact ⟨S, s, P, hS, hpp, hnonconst⟩
  · rw [Finsupp.mem_support_iff]
    rw [Finsupp.add_apply, Finsupp.zero_apply, zero_add, sumPointDivisor_apply]
    simp [P.2]

end NonconstantMeromorphic

/-! ## Main theorem 2: meromorphic functions with a pole at a prescribed point (separation) -/

section PointSeparation

variable [CompactSpace X] [ConnectedSpace X]

lemma mem_singleton_of_mem_support_nsmul_pointDivisor (n : ℕ) {P Q : X}
    (hQ : Q ∈ ((n • pointDivisor P).support : Set X)) : Q = P := by
  by_contra hne
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hQ
  apply hQ
  rw [Finsupp.smul_apply, pointDivisor_apply_of_ne hne]
  simp

/-- **Main theorem 2 (pole at a prescribed point).**  For every point `P` of `X` there is a
nonzero `n` and a global section `s` of `O_X(nP)` with a nonzero principal part at `P`; hence
`s` is a meromorphic function with a pole at `P` and with no other poles.

The proof uses one-point short exact sequences on a fixed cover isolating `P`, propagates
finiteness of `H¹(O_X(kP))`, and applies the Euler step `g+1` times to see that the
dimension of `H⁰(O_X(kP))` must increase at some step `k ≤ g`; that jump produces a section
of `O_X((k+1)P)` with nonzero principal part at `P`. -/
theorem exists_meromorphic_function_pole_at (P : X) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : ODSection (n • pointDivisor P) (⊤ : Opens X),
      (principalPartValueAt (n • pointDivisor P) P (⊤ : Opens X) s).1 ≠ 0 := by
  classical
  let Sset : Finset X := {P}
  obtain ⟨𝒟, idx, hidx, hcenter, hUdisj, hVdisj, hnonimage, hinner⟩ :=
    exists_isolating (X := X) Sset
  let 𝒰 : FiniteCover X := 𝒟.innerFiniteCover
  let P' : Sset := ⟨P, by simp [Sset]⟩
  let i0 : Fin 𝒟.n := idx P'
  have hi0_mem : P ∈ (𝒰.U i0 : Set X) := by
    change P ∈ (𝒟.innerDisk i0 : Set X)
    have hc : 𝒟.center i0 = P := hcenter P'
    rw [← hc]
    exact 𝒟.center_mem_innerDisk i0
  have hother : ∀ i : Fin 𝒰.n, i ≠ i0 → P ∉ (𝒰.U i : Set X) := by
    intro i hi hPmem
    by_cases hir : i ∈ Set.range idx
    · rcases hir with ⟨Q, rfl⟩
      have hQval : (Q : X) = P := by
        have hQmem : (Q : X) ∈ ({P} : Finset X) := Q.2
        exact Finset.mem_singleton.mp hQmem
      have hQP : Q = P' := Subtype.ext hQval
      subst hQP
      exact hi rfl
    · have hPouter : P ∈ (𝒟.U i : Set X) := 𝒟.inner_subset_outer i hPmem
      exact hnonimage i hir P' (by simpa using hPouter)
  have hZero : Subsingleton (CechH1 (skyscraperSheaf (X := X) P) 𝒰) :=
    cechH1_skyscraper_subsingleton_of_unique (X := X) P 𝒰 i0 hi0_mem hother
  have hSes_k : ∀ k : ℕ, RiemannSurface.SixTerm.ShortExactOnCover 𝒰
      (divisorInclHom (k • pointDivisor P) P)
      (principalPartHom (k • pointDivisor P) P) := by
    intro k
    refine shortExactOnCover_of_isolating (k • pointDivisor P) P 𝒟 Sset (by simp [Sset])
      idx hidx hcenter hUdisj hnonimage ?_
    intro Q hQ
    by_contra hneS
    have hne : Q ≠ P := by
      intro hQP
      exact hneS (by simp [Sset, hQP])
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hQ
    apply hQ
    rw [Finsupp.add_apply, Finsupp.smul_apply, pointDivisor_apply_of_ne hne,
      smul_zero]
    simp
  have hfin : ∀ k : ℕ,
      FiniteDimensional ℂ (CechH1 (analyticODSheaf (k • pointDivisor P)) 𝒰) ∧
      FiniteDimensional ℂ (CechH0 (analyticODSheaf (k • pointDivisor P)) 𝒰) := by
    intro k
    induction k with
    | zero =>
      constructor
      · have hzero : (0 : ℕ) • pointDivisor P = (0 : AnalyticDivisor X) := by simp
        rw [hzero]
        exact finiteDimensional_cechH1_ODZero (X := X) 𝒟
      · have hzero : (0 : ℕ) • pointDivisor P = (0 : AnalyticDivisor X) := by simp
        rw [hzero]
        haveI := finiteDimensional_ODSection_top_zero (X := X)
        exact finiteDimensional_cechH0_of_ODSection_top (X := X) 0 𝒰
    | succ k ih =>
      constructor
      · haveI hH1k := ih.1
        have h := finiteDimensional_cechH1_add_point (X := X)
          (k • pointDivisor P) P 𝒰 (hSes_k k) hZero
        have hsucc : (k + 1) • pointDivisor P =
            k • pointDivisor P + pointDivisor P :=
          AddMonoid.nsmul_succ k (pointDivisor P)
        rw [hsucc]
        exact h
      · haveI hH0k := ih.2
        haveI hH0topk : FiniteDimensional ℂ
            (ODSection (k • pointDivisor P) (⊤ : Opens X)) :=
          finiteDimensional_ODSection_top_of_cechH0 (X := X)
            (k • pointDivisor P) 𝒰
        have htop := finiteDimensional_ODSection_top_add_point (X := X)
          (k • pointDivisor P) P
        have hsucc : (k + 1) • pointDivisor P =
            k • pointDivisor P + pointDivisor P :=
          AddMonoid.nsmul_succ k (pointDivisor P)
        rw [hsucc]
        haveI := htop
        exact finiteDimensional_cechH0_of_ODSection_top (X := X)
          (k • pointDivisor P + pointDivisor P) 𝒰
  let l : ℕ → ℕ := fun k =>
    Module.finrank ℂ (CechH0 (analyticODSheaf (k • pointDivisor P)) 𝒰)
  let hh : ℕ → ℕ := fun k =>
    Module.finrank ℂ (CechH1 (analyticODSheaf (k • pointDivisor P)) 𝒰)
  have hl0 : l 0 = 1 := by
    dsimp [l]
    have hzero : (0 : ℕ) • pointDivisor P = (0 : AnalyticDivisor X) := by simp
    rw [hzero]
    exact finrank_cechH0_ODZero (X := X) (𝒰 := 𝒰)
  have hformula : ∀ n : ℕ,
      (l n : ℤ) = 1 + (n : ℤ) - (hh 0 : ℤ) + (hh n : ℤ) := by
    intro n
    induction n with
    | zero => rw [hl0]; ring
    | succ n ih =>
      haveI hH0source : FiniteDimensional ℂ
          (CechH0 (analyticODSheaf (n • pointDivisor P)) 𝒰) := (hfin n).2
      haveI hH1source : FiniteDimensional ℂ
          (CechH1 (analyticODSheaf (n • pointDivisor P)) 𝒰) := (hfin n).1
      haveI hH0target : FiniteDimensional ℂ
          (CechH0 (skyscraperSheaf (X := X) P) 𝒰) :=
        finiteDimensional_cechH0_skyscraper (X := X) (𝒰 := 𝒰) P
      haveI hH0middle : FiniteDimensional ℂ
          (CechH0 (analyticODSheaf (n • pointDivisor P + pointDivisor P)) 𝒰) := by
        have hsucc : (n + 1) • pointDivisor P =
            n • pointDivisor P + pointDivisor P :=
          AddMonoid.nsmul_succ n (pointDivisor P)
        rw [← hsucc]
        exact (hfin (n + 1)).2
      haveI hH1middle : FiniteDimensional ℂ
          (CechH1 (analyticODSheaf (n • pointDivisor P + pointDivisor P)) 𝒰) := by
        have hsucc : (n + 1) • pointDivisor P =
            n • pointDivisor P + pointDivisor P :=
          AddMonoid.nsmul_succ n (pointDivisor P)
        rw [← hsucc]
        exact (hfin (n + 1)).1
      have he := RiemannSurface.EulerCharacteristic.eulerStep_of_shortExact
        (𝒱 := 𝒰)
        (ℱ' := analyticODSheaf (n • pointDivisor P))
        (ℱ := analyticODSheaf (n • pointDivisor P + pointDivisor P))
        (ℱ'' := skyscraperSheaf (X := X) P)
        (ι := divisorInclHom (n • pointDivisor P) P)
        (π := principalPartHom (n • pointDivisor P) P)
        (hSes_k n) hZero
      have hnsucc : n • pointDivisor P + pointDivisor P =
          (n + 1) • pointDivisor P :=
        (AddMonoid.nsmul_succ n (pointDivisor P)).symm
      have hsk : (Module.finrank ℂ (CechH0 (skyscraperSheaf (X := X) P) 𝒰) : ℤ) = 1 := by
        rw [finrank_cechH0_skyscraper (X := X) (𝒰 := 𝒰) P]
        simp
      rw [hnsucc] at he
      rw [hsk] at he
      have he' : (l (n + 1) : ℤ) - (l n : ℤ) + (hh n : ℤ) - (hh (n + 1) : ℤ) = 1 := by
        simpa [l, hh] using he
      have ih' : (l n : ℤ) = 1 + (n : ℤ) - (hh 0 : ℤ) + (hh n : ℤ) := ih
      omega
  let N : ℕ := hh 0 + 1
  have hNl : (l N : ℤ) = 2 + (hh N : ℤ) := by
    have h := hformula N
    dsimp [N] at h ⊢
    omega
  have hN_ge : 2 ≤ l N := by
    have hhN : 0 ≤ hh N := Nat.zero_le _
    omega
  have hstep : ∃ k < N, l k < l (k + 1) := by
    by_contra h
    have hle : ∀ k < N, l (k + 1) ≤ l k := by
      intro k hk
      by_contra hgt
      exact h ⟨k, hk, Nat.lt_of_not_ge hgt⟩
    have hle_all : ∀ n ≤ N, l n ≤ l 0 := by
      intro n hn
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have hnlt : n < N := Nat.lt_of_succ_le hn
        exact le_trans (hle n hnlt) (ih (Nat.le_of_succ_le hn))
    have := hle_all N le_rfl
    omega
  obtain ⟨k, hklt, hlt⟩ := hstep
  let Dk : AnalyticDivisor X := k • pointDivisor P
  have hsucc : (k + 1) • pointDivisor P = Dk + pointDivisor P :=
    AddMonoid.nsmul_succ k (pointDivisor P)
  have hback : Dk + pointDivisor P = (k + 1) • pointDivisor P := hsucc.symm
  haveI hH0Dk : FiniteDimensional ℂ (CechH0 (analyticODSheaf Dk) 𝒰) := (hfin k).2
  haveI hH1Dk : FiniteDimensional ℂ (CechH1 (analyticODSheaf Dk) 𝒰) := (hfin k).1
  haveI hH0DkP : FiniteDimensional ℂ
      (CechH0 (analyticODSheaf (Dk + pointDivisor P)) 𝒰) := by
    rw [hback]
    exact (hfin (k + 1)).2
  haveI hH1DkP : FiniteDimensional ℂ
      (CechH1 (analyticODSheaf (Dk + pointDivisor P)) 𝒰) := by
    rw [hback]
    exact (hfin (k + 1)).1
  let f := RiemannSurface.EulerCharacteristic.cechH0MapLinear 𝒰
    (divisorInclHom Dk P)
  let g := RiemannSurface.EulerCharacteristic.cechH0MapLinear 𝒰
    (principalPartHom Dk P)
  have hf_inj : Function.Injective f := by
    change Function.Injective
      (RiemannSurface.SixTerm.cechH0Map (divisorInclHom Dk P) 𝒰)
    exact (RiemannSurface.SixTerm.sixTermExactSeq 𝒰
      (divisorInclHom Dk P) (principalPartHom Dk P) (hSes_k k)).1
  have hfg : Function.Exact f g := by
    change Function.Exact
      (RiemannSurface.SixTerm.cechH0Map (divisorInclHom Dk P) 𝒰)
      (RiemannSurface.SixTerm.cechH0Map (principalPartHom Dk P) 𝒰)
    exact (RiemannSurface.SixTerm.sixTermExactSeq 𝒰
      (divisorInclHom Dk P) (principalPartHom Dk P) (hSes_k k)).2.1
  have hlt' : Module.finrank ℂ (CechH0 (analyticODSheaf Dk) 𝒰) <
      Module.finrank ℂ (CechH0 (analyticODSheaf (Dk + pointDivisor P)) 𝒰) := by
    change Module.finrank ℂ (CechH0 (analyticODSheaf (k • pointDivisor P)) 𝒰) <
      Module.finrank ℂ (CechH0 (analyticODSheaf
        (k • pointDivisor P + pointDivisor P)) 𝒰)
    rw [← hsucc]
    exact hlt
  have hg_ne : ∃ b, g b ≠ 0 := by
    by_contra h
    have hgzero : ∀ b, g b = 0 := by
      intro b
      by_contra hb
      exact h ⟨b, hb⟩
    have hker_top : LinearMap.ker g = ⊤ := by
      ext x
      simp [LinearMap.mem_ker, hgzero x]
    have hRangeEq : LinearMap.range f = LinearMap.ker g :=
      RiemannSurface.EulerCharacteristic.range_eq_ker_of_exact f g hfg
    have hfinK : Module.finrank ℂ (LinearMap.ker g) =
        Module.finrank ℂ (CechH0 (analyticODSheaf Dk) 𝒰) := by
      rw [← hRangeEq, LinearMap.finrank_range_of_inj hf_inj]
    have hKtop : Module.finrank ℂ (LinearMap.ker g) =
        Module.finrank ℂ (CechH0 (analyticODSheaf (Dk + pointDivisor P)) 𝒰) := by
      rw [hker_top, finrank_top]
    omega
  obtain ⟨b, hbne⟩ := hg_ne
  let π := principalPartHom Dk P
  let s : ODSection (Dk + pointDivisor P) (⊤ : Opens X) :=
    cechH0ToSections (analyticODSheaf (Dk + pointDivisor P)) 𝒰 b
  have hmap := cechH0ToSections_map π 𝒰 b
  have htop_ne : π.app ⊤ s ≠ 0 := by
    intro hzero
    apply hbne
    have hres : cechH0ToSections (skyscraperSheaf (X := X) P) 𝒰
        (RiemannSurface.SixTerm.cechH0Map π 𝒰 b) = 0 := by
      rw [hmap, hzero]
    calc RiemannSurface.SixTerm.cechH0Map π 𝒰 b
        = cechH0OfSections (skyscraperSheaf (X := X) P) 𝒰
            (cechH0ToSections (skyscraperSheaf (X := X) P) 𝒰
              (RiemannSurface.SixTerm.cechH0Map π 𝒰 b)) :=
            (cechH0ToSections_left_inv (skyscraperSheaf (X := X) P) 𝒰 _).symm
      _ = cechH0OfSections (skyscraperSheaf (X := X) P) 𝒰 0 := by rw [hres]
      _ = 0 := by
          apply Subtype.ext
          funext i
          simp [cechH0OfSections]
  let s' : ODSection ((k + 1) • pointDivisor P) (⊤ : Opens X) :=
    ODSection.cast hback s
  have hpp : (principalPartValueAt ((k + 1) • pointDivisor P) P
      (⊤ : Opens X) s').1 ≠ 0 := by
    have hcast := principalPartValueAt_cast hback P (⊤ : Opens X) s
    have hval : (principalPartValueAt ((k + 1) • pointDivisor P) P
        (⊤ : Opens X) s').1 =
        (principalPartValue Dk P (⊤ : Opens X) s).1 := by
      rw [show principalPartValueAt ((k + 1) • pointDivisor P) P
          (⊤ : Opens X) s' = principalPartValueAt (Dk + pointDivisor P) P
            (⊤ : Opens X) s from hcast]
      exact congrArg Subtype.val (principalPartValueAt_add_pointDivisor Dk P
        (⊤ : Opens X) s)
    rw [hval]
    intro hv
    apply htop_ne
    apply Subtype.ext
    exact hv
  exact ⟨k + 1, Nat.succ_pos k, s', hpp⟩

/-- **Main theorem 2, separation form.**  For distinct points `P ≠ Q` of `X`, there is a
meromorphic function with a pole at `P` and holomorphic (finite) at `Q`; in particular
`P` and `Q` are separated by a meromorphic function. -/
theorem exists_separating_meromorphic_function {P Q : X} (hPQ : P ≠ Q) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : ODSection (n • pointDivisor P) (⊤ : Opens X),
      (principalPartValueAt (n • pointDivisor P) P (⊤ : Opens X) s).1 ≠ 0 ∧
      Q ∈ (punctured (n • pointDivisor P) (⊤ : Opens X) : Set X) ∧
      (∃ x y : X, s.total x ≠ s.total y) := by
  obtain ⟨n, hnpos, s, hpp⟩ := exists_meromorphic_function_pole_at (X := X) P
  have hPQnot : Q ∉ ((n • pointDivisor P).support : Set X) := by
    intro hQ
    exact hPQ (mem_singleton_of_mem_support_nsmul_pointDivisor n hQ).symm
  have hQpunct : Q ∈ (punctured (n • pointDivisor P) (⊤ : Opens X) : Set X) :=
    ⟨trivial, hPQnot⟩
  have hPmem : P ∈ ((n • pointDivisor P).support : Set X) := by
    have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp hnpos
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.smul_apply, pointDivisor_self]
    have hsmul : n • (1 : ℤ) = (n : ℤ) := by
      rw [nsmul_eq_mul, mul_one]
    rw [hsmul]
    exact Nat.cast_ne_zero.mpr hn
  have hnonconst := nonconstant_section_of_principalPartValueAt_ne_zero
    (E := n • pointDivisor P) (P := P) hPmem s hpp
  exact ⟨n, hnpos, s, hpp, hQpunct, hnonconst⟩

end PointSeparation
