/-
# Bounded holomorphic functions on open subsets of a complex manifold

We mirror the planar `BddHol` construction of `CechMontel.lean` intrinsically on an arbitrary
open subset `U` of a complex manifold `X`: bounded holomorphic functions carry the sup norm and
form a Banach space whenever `U` is contained in a chart source.  Chart reading identifies this
space linearly and isometrically with the planar `BddHol` space, which transfers completeness and
Montel compactness of restrictions.
-/
module

public import FLTForHuman.RiemannSurface.CechMontel
public import FLTForHuman.RiemannSurface.AnalyticOD

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open TopologicalSpace Filter Metric

namespace RiemannSurface.BddHoloSpace

open RiemannSurface.Sheaf
open RiemannSurface.AnalyticOD
open RiemannSurface.CechMontel

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- Carrier submodule of bounded holomorphic functions on an open set `U`. -/
noncomputable def BddHoloCarrier (U : Opens X) : Submodule ℂ (Holo (X := X) U) where
  carrier := {f | ∃ C, ∀ x : U, ‖f.1 x‖ ≤ C}
  zero_mem' := ⟨0, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨Cf, hf⟩ ⟨Cg, hg⟩
    refine ⟨Cf + Cg, fun x => ?_⟩
    calc ‖(f + g).1 x‖ = ‖f.1 x + g.1 x‖ := rfl
      _ ≤ ‖f.1 x‖ + ‖g.1 x‖ := norm_add_le _ _
      _ ≤ Cf + Cg := add_le_add (hf x) (hg x)
  smul_mem' := by
    rintro c f ⟨Cf, hf⟩
    refine ⟨‖c‖ * Cf, fun x => ?_⟩
    calc ‖(c • f).1 x‖ = ‖c * f.1 x‖ := rfl
      _ = ‖c‖ * ‖f.1 x‖ := norm_mul _ _
      _ ≤ ‖c‖ * Cf := by gcongr; exact hf x

/-- The complex Banach space of bounded holomorphic functions on `U`. -/
def BddHolo (U : Opens X) : Type := ↥(BddHoloCarrier (X := X) U)

namespace BddHolo

variable {U : Opens X}

noncomputable instance : AddCommGroup (BddHolo U) :=
  inferInstanceAs (AddCommGroup ↥(BddHoloCarrier (X := X) U))
noncomputable instance : Module ℂ (BddHolo U) :=
  inferInstanceAs (Module ℂ ↥(BddHoloCarrier (X := X) U))

/-- The underlying holomorphic function on `U`. -/
def toHolo (f : BddHolo U) : Holo (X := X) U := f.1

@[simp] theorem toHolo_add (f g : BddHolo U) : (f + g).toHolo = f.toHolo + g.toHolo := rfl
@[simp] theorem toHolo_smul (c : ℂ) (f : BddHolo U) :
    (c • f).toHolo = c • f.toHolo := rfl
@[simp] theorem toHolo_zero : (0 : BddHolo U).toHolo = 0 := rfl

theorem bddOn (f : BddHolo U) : ∃ C, ∀ x : U, ‖f.1.1 x‖ ≤ C := f.2

theorem continuous_toFun (f : BddHolo U) : Continuous (fun x : U => f.1.1 x) :=
  f.1.2.continuous

/-- Restriction of a bounded holomorphic function to a smaller open set. -/
noncomputable def restrict {V : Opens X} (h : V ≤ U) (f : BddHolo U) : BddHolo V :=
  ⟨holoRes (X := X) h f.1, by
    obtain ⟨C, hC⟩ := f.bddOn
    refine ⟨C, fun x => ?_⟩
    change ‖f.1.1 ⟨x.1, h x.2⟩‖ ≤ C
    exact hC ⟨x.1, h x.2⟩⟩

@[simp] theorem restrict_toHolo {V : Opens X} (h : V ≤ U) (f : BddHolo U) :
    (restrict h f).toHolo = holoRes (X := X) h f.1 := rfl

/-- Restriction of `f` to the subtype `↥U`, as a bounded continuous function. -/
noncomputable def toBcf (f : BddHolo U) : U →ᵇ ℂ :=
  ⟨⟨fun x => f.1.1 x, f.continuous_toFun⟩,
    2 * Classical.choose f.bddOn, fun x y => by
      have hC := Classical.choose_spec f.bddOn
      calc dist (f.1.1 x) (f.1.1 y)
          ≤ ‖f.1.1 x‖ + ‖f.1.1 y‖ := dist_le_norm_add_norm _ _
        _ ≤ Classical.choose f.bddOn + Classical.choose f.bddOn :=
            add_le_add (hC x) (hC y)
        _ = 2 * Classical.choose f.bddOn := by ring⟩

@[simp] theorem toBcf_apply (f : BddHolo U) (x : U) : f.toBcf x = f.1.1 x := rfl

/-- Bounded-continuous embedding as a complex-linear map. -/
noncomputable def toBcfₗ : BddHolo U →ₗ[ℂ] (U →ᵇ ℂ) where
  toFun := toBcf
  map_add' f g := by
    ext x
    rfl
  map_smul' c f := by
    ext x
    rfl

@[simp] theorem toBcfₗ_apply (f : BddHolo U) : toBcfₗ f = f.toBcf := rfl

theorem toBcf_injective : Function.Injective (toBcf : BddHolo U → (U →ᵇ ℂ)) := by
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have := congrArg (fun φ => φ x) h
  simpa [toBcf_apply] using this

noncomputable instance : NormedAddCommGroup (BddHolo U) :=
  NormedAddCommGroup.induced (BddHolo U) (U →ᵇ ℂ) toBcfₗ toBcf_injective

noncomputable instance : NormedSpace ℂ (BddHolo U) :=
  NormedSpace.induced ℂ (BddHolo U) (U →ᵇ ℂ) toBcfₗ

theorem norm_def (f : BddHolo U) : ‖f‖ = ‖f.toBcf‖ := rfl

theorem norm_toFun_le (f : BddHolo U) (x : U) : ‖f.1.1 x‖ ≤ ‖f‖ := by
  rw [norm_def]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f.toBcf)).mp le_rfl x

lemma norm_restrict_le {V : Opens X} (h : V ≤ U) (f : BddHolo U) :
    ‖restrict h f‖ ≤ ‖f‖ := by
  rw [norm_def, norm_def]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f.toBcf)).mpr fun x => ?_
  change ‖f.1.1 ⟨x.1, h x.2⟩‖ ≤ ‖f.toBcf‖
  rw [← norm_def]
  exact f.norm_toFun_le ⟨x.1, h x.2⟩

noncomputable def restrictₗ {V : Opens X} (h : V ≤ U) : BddHolo U →ₗ[ℂ] BddHolo V where
  toFun := restrict h
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext
    ext x
    rfl
  map_smul' c f := by
    apply Subtype.ext; apply Subtype.ext
    ext x
    rfl

@[simp] theorem restrictₗ_apply {V : Opens X} (h : V ≤ U) (f : BddHolo U) :
    restrictₗ h f = restrict h f := rfl

@[simp] theorem restrict_zero {V : Opens X} (h : V ≤ U) :
    restrict h (0 : BddHolo U) = 0 :=
  (restrictₗ h).map_zero

@[simp] theorem restrict_add {V : Opens X} (h : V ≤ U) (f g : BddHolo U) :
    restrict h (f + g) = restrict h f + restrict h g :=
  (restrictₗ h).map_add f g

@[simp] theorem restrict_smul {V : Opens X} (h : V ≤ U) (c : ℂ) (f : BddHolo U) :
    restrict h (c • f) = c • restrict h f :=
  (restrictₗ h).map_smul c f

@[simp] theorem restrict_sub {V : Opens X} (h : V ≤ U) (f g : BddHolo U) :
    restrict h (f - g) = restrict h f - restrict h g :=
  (restrictₗ h).map_sub f g

theorem restrict_restrict {W V : Opens X} (hWV : W ≤ V) (hVU : V ≤ U)
    (f : BddHolo U) :
    restrict hWV (restrict hVU f) = restrict (hWV.trans hVU) f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rfl

noncomputable def restrictCLM {V : Opens X} (h : V ≤ U) : BddHolo U →L[ℂ] BddHolo V :=
  (restrictₗ h).mkContinuous 1 fun f => by
    rw [one_mul]
    exact norm_restrict_le h f

@[simp] theorem restrictCLM_apply {V : Opens X} (h : V ≤ U) (f : BddHolo U) :
    restrictCLM h f = restrict h f := rfl

theorem norm_restrictCLM_le {V : Opens X} (h : V ≤ U) : ‖restrictCLM h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end BddHolo

/-! ## Chart transfer -/

section ChartTransfer

/-- The planar chart image of an open subset `U` under the canonical chart at `p`. -/
def chartImage (p : X) (U : Opens X) : Set ℂ :=
  extChartAt 𝓘(ℂ) p '' (U : Set X)

lemma isOpen_chartImage (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) :
    IsOpen (chartImage p U) := by
  let e := extChartAt 𝓘(ℂ) p
  have himg : chartImage p U = e.target ∩ e.symm ⁻¹' (U : Set X) := by
    rw [chartImage, ← e.image_source_inter_eq' (U : Set X)]
    congr 1
    ext x
    constructor
    · intro hx; exact ⟨hU hx, hx⟩
    · intro hx; exact hx.2
  rw [himg]
  exact (continuousOn_extChartAt_symm (I := 𝓘(ℂ)) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓘(ℂ)) p) U.isOpen

lemma symm_mem_of_mem_chartImage (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) {z : ℂ}
    (hz : z ∈ chartImage p U) :
    (extChartAt 𝓘(ℂ) p).symm z ∈ (U : Set X) := by
  let e := extChartAt 𝓘(ℂ) p
  rcases hz with ⟨x, hx, hxz⟩
  have hleft : e.symm (e x) = x := e.left_inv (hU hx)
  have hzx : e.symm z = x := by rw [← hxz]; exact hleft
  rw [hzx]
  exact hx

/-- The chart reading of a section is analytic at every point of the chart image. -/
lemma analyticAt_holoRead_mem_chartImage (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source)
    (f : Holo (X := X) U) {z0 : ℂ} (hz0 : z0 ∈ chartImage p U) :
    AnalyticAt ℂ (holoRead U p f) z0 := by
  let e := extChartAt 𝓘(ℂ) p
  let F : X → ℂ := extendByZero U f.1
  have hUimg_open : IsOpen (chartImage p U) := isOpen_chartImage p hU
  have hev : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ (holoRead U p f) z := by
    filter_upwards [hUimg_open.mem_nhds hz0] with z hz
    have hzt : z ∈ e.target := by
      rcases hz with ⟨x, hx, hxz⟩
      rw [← hxz]
      exact e.map_source (hU hx)
    have hsymmC : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) (ω : ℕ∞ω) e.symm e.target :=
      contMDiffOn_extChartAt_symm (I := 𝓘(ℂ)) p
    have hsymmAt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) (ω : ℕ∞ω) e.symm z :=
      hsymmC.contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℂ)) p).mem_nhds hzt)
    have hsymmMD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
      hsymmAt.mdifferentiableAt (by simp)
    have hzU : e.symm z ∈ (U : Set X) := symm_mem_of_mem_chartImage p hU hz
    have hFMD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (e.symm z) :=
      mdifferentiableAt_extendByZero (X := X) U f.2 hzU
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w : ℂ => F (e.symm w)) z :=
      MDifferentiableAt.comp (f := e.symm) z (g := F) hFMD hsymmMD
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => F (e.symm w)) z :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp
    change DifferentiableAt ℂ
      (fun w : ℂ => extendByZero U f.1 ((extChartAt 𝓘(ℂ) p).symm w)) z
    simpa only [F, e] using hdiff
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hev

theorem analyticOn_holoRead_chartImage (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (f : Holo (X := X) U) :
    AnalyticOn ℂ (holoRead U p f) (chartImage p U) :=
  fun _ hz => (analyticAt_holoRead_mem_chartImage p hU f hz).analyticWithinAt

/-- Planar representative of a bounded holomorphic function on `U`. -/
noncomputable def toPlanarFun (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (f : BddHolo U) : ℂ → ℂ := by
  classical
  exact fun z => if hz : z ∈ chartImage p U then
    f.1.1 ⟨(extChartAt 𝓘(ℂ) p).symm z, symm_mem_of_mem_chartImage p hU hz⟩
  else 0

lemma toPlanarFun_eq_holoRead (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (f : BddHolo U) :
    ∀ z ∈ chartImage p U, toPlanarFun p hU f z = holoRead U p f.1 z := by
  intro z hz
  have hzU : (extChartAt 𝓘(ℂ) p).symm z ∈ (U : Set X) :=
    symm_mem_of_mem_chartImage p hU hz
  classical
  unfold toPlanarFun
  simp only [hz, dite_true]
  unfold holoRead
  rw [extendByZero_apply_of_mem hzU]

noncomputable def toPlanar (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) :
    BddHolo U →ₗ[ℂ] BddHol (chartImage p U) where
  toFun f :=
    ⟨toPlanarFun p hU f, by
      refine ⟨?_, ?_, ?_⟩
      · -- analytic on image via congr with holoRead
        intro z hz
        have heq : ∀ w ∈ chartImage p U,
            toPlanarFun p hU f w = holoRead U p f.1 w :=
          fun w hw => toPlanarFun_eq_holoRead p hU f w hw
        exact AnalyticWithinAt.congr
          (analyticAt_holoRead_mem_chartImage p hU f.1 hz).analyticWithinAt
          (fun w hw => heq w hw) (heq z hz)
      · intro z hz
        classical
        unfold toPlanarFun
        simp [hz]
      · obtain ⟨C, hC⟩ := f.bddOn
        refine ⟨C, fun z hz => ?_⟩
        have hzU : (extChartAt 𝓘(ℂ) p).symm z ∈ (U : Set X) :=
          symm_mem_of_mem_chartImage p hU hz
        classical
        unfold toPlanarFun
        simp only [hz, dite_true]
        exact hC ⟨(extChartAt 𝓘(ℂ) p).symm z, hzU⟩⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    classical
    by_cases hz : z ∈ chartImage p U
    · have hzU : (extChartAt 𝓘(ℂ) p).symm z ∈ (U : Set X) :=
        symm_mem_of_mem_chartImage p hU hz
      change toPlanarFun p hU (f + g) z = toPlanarFun p hU f z + toPlanarFun p hU g z
      unfold toPlanarFun
      simp only [hz, dite_true]
      change ((f + g).toHolo.1) ⟨(extChartAt 𝓘(ℂ) p).symm z, hzU⟩ =
        f.toHolo.1 ⟨(extChartAt 𝓘(ℂ) p).symm z, hzU⟩ +
          g.toHolo.1 ⟨(extChartAt 𝓘(ℂ) p).symm z, hzU⟩
      rw [BddHolo.toHolo_add]
      rfl
    · change toPlanarFun p hU (f + g) z = toPlanarFun p hU f z + toPlanarFun p hU g z
      unfold toPlanarFun
      simp [hz]
  map_smul' c f := by
    apply Subtype.ext
    funext z
    classical
    by_cases hz : z ∈ chartImage p U
    · have hzU : (extChartAt 𝓘(ℂ) p).symm z ∈ (U : Set X) :=
        symm_mem_of_mem_chartImage p hU hz
      change toPlanarFun p hU (c • f) z = c • toPlanarFun p hU f z
      unfold toPlanarFun
      simp only [hz, dite_true]
      change ((c • f).toHolo.1) ⟨(extChartAt 𝓘(ℂ) p).symm z, hzU⟩ =
        c * f.toHolo.1 ⟨(extChartAt 𝓘(ℂ) p).symm z, hzU⟩
      rw [BddHolo.toHolo_smul]
      rfl
    · change toPlanarFun p hU (c • f) z = c • toPlanarFun p hU f z
      unfold toPlanarFun
      simp [hz]

/-- Inverse chart transfer: pull a planar bounded holomorphic function back to `U`. -/
noncomputable def ofPlanar (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) :
    BddHol (chartImage p U) →ₗ[ℂ] BddHolo U where
  toFun g :=
    ⟨⟨fun x : U => g.toFun (extChartAt 𝓘(ℂ) p x), by
      -- holomorphic on `U` via composition with the chart
      intro x
      let e := extChartAt 𝓘(ℂ) p
      have hxsrc : (x : X) ∈ e.source := hU x.2
      have hxsrc' : (x : X) ∈ (chartAt ℂ p).source := by
        rw [← extChartAt_source (I := 𝓘(ℂ)) p]
        exact hxsrc
      have hchartMD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (x : X) :=
        mdifferentiableAt_extChartAt (I := 𝓘(ℂ)) hxsrc'
      have hxmem : e (x : X) ∈ chartImage p U :=
        ⟨(x : X), x.2, rfl⟩
      have hgAt : AnalyticAt ℂ g.toFun (e (x : X)) := by
        rw [Complex.analyticAt_iff_eventually_differentiableAt]
        filter_upwards [(isOpen_chartImage p hU).mem_nhds hxmem] with w hw
        have hnhds : insert w (chartImage p U) ∈ 𝓝 w := by
          simpa [Set.insert_eq_of_mem hw] using (isOpen_chartImage p hU).mem_nhds hw
        exact (g.analyticOn w hw).differentiableWithinAt.differentiableAt hnhds
      have hgMD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g.toFun (e (x : X)) :=
        hgAt.differentiableAt.mdifferentiableAt
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y : X => g.toFun (e y)) (x : X) :=
        MDifferentiableAt.comp (f := e) (x : X) (g := g.toFun) hgMD hchartMD
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y : U => g.toFun (e (y : X))) x :=
        MDifferentiableAt.comp (f := Subtype.val) x
          (g := fun y : X => g.toFun (e y)) h1
          (mdifferentiable_subtype_val (X := X) U x)
      simpa [e] using h2⟩, by
        obtain ⟨C, hC⟩ := g.bddOn
        refine ⟨C, fun x => ?_⟩
        have hxmem : extChartAt 𝓘(ℂ) p (x : X) ∈ chartImage p U :=
          ⟨(x : X), x.2, rfl⟩
        exact hC _ hxmem⟩
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext
    funext x; rfl
  map_smul' c f := by
    apply Subtype.ext; apply Subtype.ext
    funext x; rfl

lemma toPlanar_ofPlanar (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source)
    (g : BddHol (chartImage p U)) :
    toPlanar p hU (ofPlanar p hU g) = g := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ chartImage p U
  · have hzt : z ∈ (extChartAt 𝓘(ℂ) p).target := by
      rcases hz with ⟨x, hx, hxz⟩
      rw [← hxz]
      exact (extChartAt 𝓘(ℂ) p).map_source (hU hx)
    have hzU : (extChartAt 𝓘(ℂ) p).symm z ∈ (U : Set X) :=
      symm_mem_of_mem_chartImage p hU hz
    have hright : extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) p).symm z) = z :=
      (extChartAt 𝓘(ℂ) p).right_inv hzt
    classical
    change toPlanarFun p hU (ofPlanar p hU g) z = g.toFun z
    unfold toPlanarFun
    simp only [hz, dite_true]
    change g.toFun (extChartAt 𝓘(ℂ) p ((extChartAt 𝓘(ℂ) p).symm z)) = g.toFun z
    rw [hright]
  · classical
    change toPlanarFun p hU (ofPlanar p hU g) z = g.toFun z
    unfold toPlanarFun
    simp [hz, g.zero_off z hz]

lemma ofPlanar_toPlanar (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (f : BddHolo U) :
    ofPlanar p hU (toPlanar p hU f) = f := by
  apply Subtype.ext; apply Subtype.ext
  funext x
  have hxmem : extChartAt 𝓘(ℂ) p (x : X) ∈ chartImage p U :=
    ⟨(x : X), x.2, rfl⟩
  have hleft : (extChartAt 𝓘(ℂ) p).symm (extChartAt 𝓘(ℂ) p (x : X)) = (x : X) :=
    (extChartAt 𝓘(ℂ) p).left_inv (hU x.2)
  classical
  change toPlanarFun p hU f (extChartAt 𝓘(ℂ) p x) = f.1.1 x
  unfold toPlanarFun
  simp only [hxmem, dite_true]
  have hpt : (⟨(extChartAt 𝓘(ℂ) p).symm (extChartAt 𝓘(ℂ) p (x : X)), by
      exact symm_mem_of_mem_chartImage p hU hxmem⟩ : U) = x := Subtype.ext hleft
  rw [hpt]

noncomputable def chartEquiv (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) :
    BddHolo U ≃ₗ[ℂ] BddHol (chartImage p U) where
  toFun := toPlanar p hU
  invFun := ofPlanar p hU
  map_add' f g := (toPlanar p hU).map_add f g
  map_smul' c f := (toPlanar p hU).map_smul c f
  left_inv f := ofPlanar_toPlanar p hU f
  right_inv g := toPlanar_ofPlanar p hU g

/-- Pointwise value of the planar representative at a point of the chart image. -/
lemma toPlanar_apply (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (f : BddHolo U) {z : ℂ}
    (hz : z ∈ chartImage p U) :
    (toPlanar p hU f).toFun z =
      f.1.1 ⟨(extChartAt 𝓘(ℂ) p).symm z, symm_mem_of_mem_chartImage p hU hz⟩ := by
  classical
  change toPlanarFun p hU f z = _
  unfold toPlanarFun
  simp only [hz, dite_true]

lemma toPlanar_toFun_of_notMem (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (f : BddHolo U) {z : ℂ}
    (hz : z ∉ chartImage p U) :
    (toPlanar p hU f).toFun z = 0 := by
  classical
  change toPlanarFun p hU f z = 0
  unfold toPlanarFun
  simp [hz]

/-- Chart reading is norm non-expanding. -/
theorem norm_toPlanar_le (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (f : BddHolo U) :
    ‖toPlanar p hU f‖ ≤ ‖f‖ := by
  rw [BddHol.norm_def]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f.toBcf)).mpr fun z => ?_
  change ‖(toPlanar p hU f).toFun z.1‖ ≤ ‖f‖
  rw [toPlanar_apply p hU f z.2]
  exact f.norm_toFun_le ⟨_, symm_mem_of_mem_chartImage p hU z.2⟩

/-- Chart reading preserves the sup norm (the inverse chart transfer is norm non-expanding). -/
theorem le_norm_toPlanar (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (f : BddHolo U) :
    ‖f‖ ≤ ‖toPlanar p hU f‖ := by
  rw [BddHolo.norm_def, BddHol.norm_def]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg (toPlanar p hU f).toBcf)).mpr fun x => ?_
  change ‖f.1.1 x‖ ≤ ‖(toPlanar p hU f).toBcf‖
  have hxmem : extChartAt 𝓘(ℂ) p (x : X) ∈ chartImage p U := ⟨(x : X), x.2, rfl⟩
  have hleft : (extChartAt 𝓘(ℂ) p).symm (extChartAt 𝓘(ℂ) p (x : X)) = (x : X) :=
    (extChartAt 𝓘(ℂ) p).left_inv (hU x.2)
  have hpt : (⟨(extChartAt 𝓘(ℂ) p).symm (extChartAt 𝓘(ℂ) p (x : X)),
      symm_mem_of_mem_chartImage p hU hxmem⟩ : U) = x := Subtype.ext hleft
  have hbound := (toPlanar p hU f).norm_toFun_le hxmem
  rw [BddHol.norm_def] at hbound
  rw [toPlanar_apply p hU f hxmem, hpt] at hbound
  exact hbound

/-- Chart reading is an isometric linear map. -/
theorem norm_toPlanar (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (f : BddHolo U) :
    ‖toPlanar p hU f‖ = ‖f‖ :=
  le_antisymm (norm_toPlanar_le p hU f) (le_norm_toPlanar p hU f)

/-- The inverse chart transfer is an isometric linear map. -/
theorem norm_ofPlanar (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (g : BddHol (chartImage p U)) :
    ‖ofPlanar p hU g‖ = ‖g‖ := by
  rw [← norm_toPlanar p hU (ofPlanar p hU g), toPlanar_ofPlanar]

/-- Chart reading as a linear isometric equivalence. -/
noncomputable def chartIsometry (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) :
    BddHolo U ≃ₗᵢ[ℂ] BddHol (chartImage p U) where
  toFun := toPlanar p hU
  invFun := ofPlanar p hU
  map_add' := (toPlanar p hU).map_add
  map_smul' := (toPlanar p hU).map_smul
  left_inv := ofPlanar_toPlanar p hU
  right_inv := toPlanar_ofPlanar p hU
  norm_map' := norm_toPlanar p hU

end ChartTransfer

namespace BddHolo

/-- The intrinsic bounded holomorphic space over any open set contained in a chart source is
complete: transfer the completeness of the planar `BddHol` space through the chart isometry. -/
theorem completeSpace (p : X) {U : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) :
    CompleteSpace (BddHolo U) := by
  haveI : CompleteSpace (BddHol (chartImage p U)) :=
    BddHol.completeSpace (isOpen_chartImage p hU)
  exact (chartIsometry p hU).toIsometryEquiv.completeSpace

end BddHolo

/-! ## Completeness for chart-contained opens -/

end RiemannSurface.BddHoloSpace

/-! ## Restriction between open planar sets -/

namespace RiemannSurface.CechMontel

namespace BddHol

/-- The restricted function, extended by zero off `V`. -/
noncomputable def restrictOpenFun {U V : Set ℂ} (_hVU : V ⊆ U) (f : BddHol U) : ℂ → ℂ := by
  classical
  exact fun z => if hz : z ∈ V then f.toFun z else 0

theorem restrictOpenFun_apply_of_mem {U V : Set ℂ} (hVU : V ⊆ U) (f : BddHol U)
    {z : ℂ} (hz : z ∈ V) :
    restrictOpenFun hVU f z = f.toFun z := by
  classical
  unfold restrictOpenFun
  rw [dif_pos hz]

theorem restrictOpenFun_apply_of_notMem {U V : Set ℂ} (hVU : V ⊆ U) (f : BddHol U)
    {z : ℂ} (hz : z ∉ V) :
    restrictOpenFun hVU f z = 0 := by
  classical
  unfold restrictOpenFun
  rw [dif_neg hz]

/-- Restriction of a bounded holomorphic function on `U` to an open subset `V ⊆ U`. -/
noncomputable def restrictOpen {U V : Set ℂ} (hVU : V ⊆ U) (f : BddHol U) : BddHol V :=
  ⟨restrictOpenFun hVU f, by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have hf : AnalyticWithinAt ℂ f.toFun U z := f.analyticOn z (hVU hz)
      have hfV : AnalyticWithinAt ℂ f.toFun V z := hf.mono hVU
      refine hfV.congr ?_ ?_
      · intro w hw
        exact restrictOpenFun_apply_of_mem hVU f hw
      · exact restrictOpenFun_apply_of_mem hVU f hz
    · intro z hz
      exact restrictOpenFun_apply_of_notMem hVU f hz
    · obtain ⟨C, hC⟩ := f.bddOn
      refine ⟨C, fun z hz => ?_⟩
      rw [restrictOpenFun_apply_of_mem hVU f hz]
      exact hC z (hVU hz)⟩

@[simp] theorem restrictOpen_toFun_of_mem {U V : Set ℂ} (hVU : V ⊆ U) (f : BddHol U)
    {z : ℂ} (hz : z ∈ V) :
    (restrictOpen hVU f).toFun z = f.toFun z :=
  restrictOpenFun_apply_of_mem hVU f hz

theorem restrictOpen_toFun_of_notMem {U V : Set ℂ} (hVU : V ⊆ U) (f : BddHol U)
    {z : ℂ} (hz : z ∉ V) :
    (restrictOpen hVU f).toFun z = 0 :=
  restrictOpenFun_apply_of_notMem hVU f hz

/-- Restriction as a complex-linear map. -/
noncomputable def restrictOpenₗ {U V : Set ℂ} (hVU : V ⊆ U) :
    BddHol U →ₗ[ℂ] BddHol V where
  toFun := restrictOpen hVU
  map_add' f g := by
    apply Subtype.ext
    funext z
    change (restrictOpen hVU (f + g)).toFun z =
      (restrictOpen hVU f + restrictOpen hVU g).toFun z
    by_cases hz : z ∈ V
    · simp only [restrictOpen_toFun_of_mem hVU _ hz, BddHol.toFun_add, Pi.add_apply,
        restrictOpen_toFun_of_mem hVU f hz, restrictOpen_toFun_of_mem hVU g hz]
    · rw [restrictOpen_toFun_of_notMem hVU _ hz, BddHol.toFun_add, Pi.add_apply,
        restrictOpen_toFun_of_notMem hVU f hz, restrictOpen_toFun_of_notMem hVU g hz, add_zero]
  map_smul' c f := by
    apply Subtype.ext
    funext z
    change (restrictOpen hVU (c • f)).toFun z =
      (c • restrictOpen hVU f).toFun z
    by_cases hz : z ∈ V
    · simp only [restrictOpen_toFun_of_mem hVU _ hz, BddHol.toFun_smul, Pi.smul_apply,
        restrictOpen_toFun_of_mem hVU f hz]
    · rw [restrictOpen_toFun_of_notMem hVU _ hz, BddHol.toFun_smul, Pi.smul_apply,
        restrictOpen_toFun_of_notMem hVU f hz, smul_zero]

/-- Restriction as a continuous linear map of operator norm at most `1`. -/
noncomputable def restrictOpenCLM {U V : Set ℂ} (hVU : V ⊆ U) :
    BddHol U →L[ℂ] BddHol V :=
  (restrictOpenₗ hVU).mkContinuous 1 fun f => by
    rw [one_mul, BddHol.norm_def, BddHol.norm_def]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg f.toBcf)).mpr fun z => ?_
    change ‖(restrictOpen hVU f).toFun z.1‖ ≤ ‖f.toBcf‖
    rw [restrictOpen_toFun_of_mem hVU f z.2]
    have hle := f.norm_toFun_le (hVU z.2)
    rw [BddHol.norm_def] at hle
    exact hle

@[simp] theorem restrictOpenCLM_toFun_of_mem {U V : Set ℂ} (hVU : V ⊆ U) (f : BddHol U)
    {z : ℂ} (hz : z ∈ V) :
    (restrictOpenCLM hVU f).toFun z = f.toFun z :=
  restrictOpen_toFun_of_mem hVU f hz

theorem norm_restrictOpenCLM_le {U V : Set ℂ} (hVU : V ⊆ U) :
    ‖restrictOpenCLM hVU‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Montel compactness for an open relatively-compact inclusion `V ⋐ U`.**
The restriction `BddHol U →L[ℂ] BddHol V` is a compact operator. -/
theorem isCompactOperator_restrictOpenCLM_of_compact {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hKcpt : IsCompact (closure V)) (hKU : closure V ⊆ U) :
    IsCompactOperator (restrictOpenCLM (U := U) (V := V) hVU) := by
  classical
  letI : CompactSpace (closure V) := isCompact_iff_compactSpace.mp hKcpt
  let K : Set ℂ := closure V
  let S : BddHol U →L[ℂ] (K →ᵇ ℂ) := BddHol.restrictCLM (U := U) (K := K) hKU
  have hS : IsCompactOperator S :=
    BddHol.isCompactOperator_restrictCLM_of_compact (U := U) (K := K) hU hKcpt hKU
  let T : BddHol U →L[ℂ] BddHol V := restrictOpenCLM (U := U) (V := V) hVU
  have hdist : ∀ f g : BddHol U, dist (T f) (T g) ≤ dist (S f) (S g) := by
    intro f g
    rw [dist_eq_norm, dist_eq_norm, BddHol.norm_def, ← map_sub T f g]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg (S f - S g))).mpr fun z => ?_
    have hzV : z.1 ∈ V := z.2
    change ‖(restrictOpen hVU (f - g)).toFun z.1‖ ≤ ‖S f - S g‖
    rw [restrictOpen_toFun_of_mem hVU _ hzV]
    have hSval : ((S f - S g) : K →ᵇ ℂ) ⟨z.1, subset_closure hzV⟩
        = f.toFun z.1 - g.toFun z.1 := by
      rw [BoundedContinuousFunction.sub_apply]
      rfl
    have hfg : (f - g).toFun z.1 = f.toFun z.1 - g.toFun z.1 := rfl
    rw [hfg, ← hSval]
    exact (S f - S g).norm_coe_le_norm ⟨z.1, subset_closure hzV⟩
  have htb : TotallyBounded (T '' closedBall (0 : BddHol U) 1) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hStb : TotallyBounded (closure (S '' closedBall (0 : BddHol U) 1)) :=
      (hS.isCompact_closure_image_closedBall 1).totallyBounded
    obtain ⟨t, ht_sub, hfin, htcover⟩ :=
      Metric.finite_approx_of_totallyBounded hStb (ε / 2) (by positivity)
    have hpre : ∀ y : (K →ᵇ ℂ), y ∈ t →
        ∃ f : BddHol U, ‖f‖ ≤ 1 ∧ dist (S f) y < ε / 2 := by
      intro y hy
      have hyc : y ∈ closure (S '' closedBall (0 : BddHol U) 1) := ht_sub hy
      obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hyc (ε / 2) (by positivity)
      rcases hz with ⟨f, hf, rfl⟩
      have hdist' : dist (S f) y < ε / 2 := by simpa [dist_comm] using hdist
      refine ⟨f, ?_, hdist'⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hf
      exact hf
    let pick : (y : K →ᵇ ℂ) → y ∈ t → BddHol U := fun y hy => Classical.choose (hpre y hy)
    have pick_spec : ∀ y (hy : y ∈ t),
        ‖pick y hy‖ ≤ 1 ∧ dist (S (pick y hy)) y < ε / 2 :=
      fun y hy => Classical.choose_spec (hpre y hy)
    let fs : Finset (K →ᵇ ℂ) := hfin.toFinset
    have hfs_mem : ∀ y, y ∈ fs ↔ y ∈ t := fun y => hfin.mem_toFinset
    let centers : Finset (BddHol V) :=
      fs.attach.image (fun y => T (pick y.1 ((hfs_mem y.1).mp y.2)))
    refine ⟨(centers : Set (BddHol V)), centers.finite_toSet, ?_⟩
    rintro x ⟨f, hf, rfl⟩
    have hfball : f ∈ closedBall (0 : BddHol U) 1 := hf
    have hSfmem : S f ∈ closure (S '' closedBall (0 : BddHol U) 1) :=
      subset_closure ⟨f, hfball, rfl⟩
    have hSfcover := htcover hSfmem
    rw [Set.mem_iUnion₂] at hSfcover
    obtain ⟨y, hy, hyball⟩ := hSfcover
    have hyfs : y ∈ fs := (hfs_mem y).mpr hy
    have hcent : (T (pick y hy) : BddHol V) ∈ (centers : Set (BddHol V)) := by
      refine Finset.mem_coe.mpr ?_
      refine Finset.mem_image.mpr ⟨⟨y, hyfs⟩, Finset.mem_attach _ _, ?_⟩
      simp only
    refine Set.mem_iUnion₂.mpr ⟨T (pick y hy), hcent, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hyball
    have htri1 : dist (T f) (T (pick y hy)) < ε := by
      have h1 := hdist f (pick y hy)
      have h2 : dist (S f) (S (pick y hy)) ≤
          dist (S f) y + dist y (S (pick y hy)) := dist_triangle _ _ _
      have h3 : dist y (S (pick y hy)) < ε / 2 := by
        simpa [dist_comm] using (pick_spec y hy).2
      have h4 : dist (S f) y < ε / 2 := by rw [dist_eq_norm]; exact hyball
      linarith
    simpa [dist_eq_norm] using htri1
  have htb_closure : TotallyBounded (closure (T '' closedBall (0 : BddHol U) 1)) :=
    htb.closure
  haveI : CompleteSpace (BddHol V) := BddHol.completeSpace hV
  have hcompact : IsCompact (closure (T '' closedBall (0 : BddHol U) 1)) :=
    htb_closure.isCompact_of_isClosed isClosed_closure
  show IsCompactOperator (⇑T.toLinearMap)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap one_pos]
  exact hcompact

end BddHol

end RiemannSurface.CechMontel

namespace RiemannSurface.BddHoloSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

lemma opens_le_to_set {U V : Opens X} (h : V ≤ U) : (V : Set X) ⊆ (U : Set X) := by
  intro x hx
  exact (h : (V : Set X) ⊆ (U : Set X)) hx

lemma chartImage_mono (p : X) {U V : Opens X} (h : V ≤ U) :
    chartImage p V ⊆ chartImage p U := by
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, (h : (V : Set X) ⊆ (U : Set X)) hx, rfl⟩

/-- The closure of the chart image of a relatively compact open set lies in the chart image of its
containing open set. -/
lemma closure_chartImage_subset (p : X) {U V : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (hVU : V ≤ U)
    (hVcpt : IsCompact (closure (V : Set X)))
    (hclV : closure (V : Set X) ⊆ (U : Set X)) :
    closure (chartImage p V) ⊆ chartImage p U := by
  let e := extChartAt 𝓘(ℂ) p
  have hV : (V : Set X) ⊆ e.source := (opens_le_to_set hVU).trans hU
  have hclVsrc : closure (V : Set X) ⊆ e.source := hclV.trans hU
  have hImgCpt : IsCompact (e '' closure (V : Set X)) :=
    hVcpt.image_of_continuousOn
      ((continuousOn_extChartAt (I := 𝓘(ℂ)) p).mono hclVsrc)
  have hsub : chartImage p V ⊆ e '' closure (V : Set X) := Set.image_mono subset_closure
  have hclBsub : closure (chartImage p V) ⊆ e '' closure (V : Set X) :=
    closure_minimal hsub hImgCpt.isClosed
  refine hclBsub.trans ?_
  exact Set.image_mono hclV

lemma isCompact_closure_chartImage (p : X) {U V : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (hVU : V ≤ U)
    (hVcpt : IsCompact (closure (V : Set X)))
    (hclV : closure (V : Set X) ⊆ (U : Set X)) :
    IsCompact (closure (chartImage p V)) := by
  let e := extChartAt 𝓘(ℂ) p
  have hV : (V : Set X) ⊆ e.source := (opens_le_to_set hVU).trans hU
  have hclVsrc : closure (V : Set X) ⊆ e.source := hclV.trans hU
  have hImgCpt : IsCompact (e '' closure (V : Set X)) :=
    hVcpt.image_of_continuousOn
      ((continuousOn_extChartAt (I := 𝓘(ℂ)) p).mono hclVsrc)
  refine hImgCpt.of_isClosed_subset isClosed_closure ?_
  exact closure_minimal (Set.image_mono subset_closure) hImgCpt.isClosed

/-- Chart reading commutes with restriction to a smaller open subset. -/
lemma toPlanar_restrict (p : X) {U V : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (hVU : V ≤ U)
    (f : BddHolo U) :
    toPlanar p ((opens_le_to_set hVU).trans hU) (BddHolo.restrict (X := X) hVU f) =
      RiemannSurface.CechMontel.BddHol.restrictOpen (chartImage_mono p hVU)
        (toPlanar p hU f) := by
  apply Subtype.ext
  funext z
  change (toPlanar p ((opens_le_to_set hVU).trans hU) (BddHolo.restrict (X := X) hVU f)).toFun z =
    (RiemannSurface.CechMontel.BddHol.restrictOpen (chartImage_mono p hVU)
      (toPlanar p hU f)).toFun z
  by_cases hz : z ∈ chartImage p V
  · have hzA : z ∈ chartImage p U := chartImage_mono p hVU hz
    rw [RiemannSurface.CechMontel.BddHol.restrictOpen_toFun_of_mem (chartImage_mono p hVU) _ hz]
    rw [toPlanar_apply p ((opens_le_to_set hVU).trans hU) (BddHolo.restrict (X := X) hVU f) hz]
    rw [toPlanar_apply p hU f hzA]
    congr 1
  · rw [toPlanar_toFun_of_notMem p ((opens_le_to_set hVU).trans hU) _ hz]
    rw [RiemannSurface.CechMontel.BddHol.restrictOpen_toFun_of_notMem (chartImage_mono p hVU) _ hz]

namespace BddHolo

/-- **Compactness of restriction to a relatively compact open subset.**  If `closure V ⊆ U` and
`closure V` is compact, and `U` is contained in a chart source, then restriction
`BddHolo U →L[ℂ] BddHolo V` is a compact operator (Montel's theorem transported through the
chart isometry). -/
theorem restrictCLM_isCompactOperator (p : X) {U V : Opens X}
    (hU : (U : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source) (hVU : V ≤ U)
    (hVcpt : IsCompact (closure (V : Set X)))
    (hclV : closure (V : Set X) ⊆ (U : Set X)) :
    IsCompactOperator (BddHolo.restrictCLM (X := X) hVU) := by
  let A : Set ℂ := chartImage p U
  let B : Set ℂ := chartImage p V
  have hV : (V : Set X) ⊆ (extChartAt 𝓘(ℂ) p).source := (opens_le_to_set hVU).trans hU
  have hAopen : IsOpen A := isOpen_chartImage p hU
  have hBopen : IsOpen B := isOpen_chartImage p hV
  have hBA : B ⊆ A := chartImage_mono p hVU
  have hclB : closure B ⊆ A := closure_chartImage_subset p hU hVU hVcpt hclV
  have hclBcpt : IsCompact (closure B) :=
    isCompact_closure_chartImage p hU hVU hVcpt hclV
  have hPlanar : IsCompactOperator
      (RiemannSurface.CechMontel.BddHol.restrictOpenCLM (U := A) (V := B) hBA) :=
    RiemannSurface.CechMontel.BddHol.isCompactOperator_restrictOpenCLM_of_compact
      (U := A) (V := B) hAopen hBopen hBA hclBcpt hclB
  let jU : BddHolo U →L[ℂ] RiemannSurface.CechMontel.BddHol A :=
    (chartIsometry p hU).toContinuousLinearEquiv.toContinuousLinearMap
  let jV : BddHolo V →L[ℂ] RiemannSurface.CechMontel.BddHol B :=
    (chartIsometry p hV).toContinuousLinearEquiv.toContinuousLinearMap
  let jVinv : RiemannSurface.CechMontel.BddHol B →L[ℂ] BddHolo V :=
    (chartIsometry p hV).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : jV.comp (BddHolo.restrictCLM (X := X) hVU) =
      (RiemannSurface.CechMontel.BddHol.restrictOpenCLM (U := A) (V := B) hBA).comp jU := by
    ext f
    exact toPlanar_restrict p hU hVU f
  have hcompCompact : IsCompactOperator
      (jV.comp (BddHolo.restrictCLM (X := X) hVU)) := by
    rw [hcomp]
    exact hPlanar.comp_clm jU
  have hT : BddHolo.restrictCLM (X := X) hVU =
      jVinv.comp (jV.comp (BddHolo.restrictCLM (X := X) hVU)) := by
    ext f
    simp only [ContinuousLinearMap.comp_apply, jVinv, jV]
    change BddHolo.restrict hVU f =
      (chartIsometry p hV).symm (chartIsometry p hV (BddHolo.restrict hVU f))
    exact ((chartIsometry p hV).symm_apply_apply _).symm
  rw [hT]
  exact hcompCompact.clm_comp jVinv

end BddHolo

end RiemannSurface.BddHoloSpace
