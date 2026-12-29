/-
# Cell Riemann bilinear identity and the holomorphic Hodge period map

This module implements Step 2 of the cell-dissection Hodge programme: the conjugate
Riemann bilinear identity for `cellPair` from `CellHermitianPairing.lean`.  It uses the
radial Green identity of `RadialLoop.lean` and the primitive/jump bookkeeping of
`ReciprocityRaw.lean`.
-/
module

public import FLTForHuman.RiemannSurface.CellHermitianPairing
public import FLTForHuman.AlgebraicCurve.AbelJacobi.ReciprocityRaw
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open scoped Manifold ContDiff Topology Real ComplexConjugate Interval
open Filter MeasureTheory Set Complex intervalIntegral

namespace RiemannSurface

open AlgebraicCurve
open CellPeriods

/-! ## Real-linear derivative helpers -/

section DerivativeHelpers

/-- The `ℝ`-linear map `v ↦ a * v + b * conj v`. -/
private noncomputable def realLin (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private lemma realLin_apply (a b v : ℂ) : realLin a b v = a * v + b * conj v := by
  simp [realLin]

private lemma realLin_kernel (a b : ℂ) :
    (realLin a b 1 + I * realLin a b I) / 2 = b := by
  simp only [realLin_apply, Complex.conj_I, map_one, mul_one, mul_neg]
  ring_nf
  rw [show I ^ 2 = (-1 : ℂ) from I_sq]
  ring

private lemma hasFDerivAt_mul_conj {f g : ℂ → ℂ} {z K G' : ℂ}
    (hf : HasDerivAt f K z) (hg : HasDerivAt g G' z) :
    HasFDerivAt (fun w : ℂ => f w * conj (g w))
      (realLin (K * conj (g z)) (f z * conj G')) z := by
  have h1 : HasFDerivAt (fun w : ℂ => f w)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) K).restrictScalars ℝ) z :=
    hf.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun w : ℂ => conj (g w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) G').restrictScalars ℝ)) z :=
    Complex.conjCLE.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [realLin, map_mul, mul_comm, mul_left_comm, mul_assoc]
  ring

private lemma dbar_mul_conj_eq {f g : ℂ → ℂ} {z K G' : ℂ}
    (hf : HasDerivAt f K z) (hg : HasDerivAt g G' z) :
    (fderiv ℝ (fun w : ℂ => f w * conj (g w)) z 1 +
        I * fderiv ℝ (fun w : ℂ => f w * conj (g w)) z I) / 2 =
      f z * conj G' := by
  have h := hasFDerivAt_mul_conj hf hg
  rw [h.fderiv]
  exact realLin_kernel _ _

end DerivativeHelpers

/-! ## Per-cell conjugate Green identity -/

section CellArea

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

include hfg hF in
/-- The per-cell polar Green identity for the conjugate pairing. -/
theorem cell_area_eq_boundary_conj
    (C : Cell F) (θ₁ η : Ω[F⁄ℂ])
    (hθ₁ : θ₁ ∈ regularDifferentials ℂ F)
    (hη : η ∈ regularDifferentials ℂ F)
    (V : Set ℂ) (hV : IsOpen V) (hKV : C.R.K ⊆ V) (hVt : V ⊆ C.ζ.target)
    (Ψ : ℂ → ℂ) (hΨ : ∀ w ∈ V, HasDerivAt Ψ (coeffIn C.ζ η w) w) :
    (∫ φ in (0 : ℝ)..(2 * π), conj (Ψ (C.R.loop φ)) * C.bdryIntegrand θ₁ φ) =
      2 * I * ∫ z in C.R.K, coeffIn C.ζ θ₁ z * conj (coeffIn C.ζ η z) := by
  have hAnF1 : AnalyticOnNhd ℂ (coeffIn C.ζ θ₁) V := by
    intro z hz
    exact CellPeriods.analyticAt_coeff (F := F) hfg hF C (hVt hz)
      (CellPeriods.ordDifferential_nonneg_of_mem_regularDifferentials hθ₁ (C.ζ.symm z))
  have hAnF2 : AnalyticOnNhd ℂ (coeffIn C.ζ η) V := by
    intro z hz
    exact CellPeriods.analyticAt_coeff (F := F) hfg hF C (hVt hz)
      (CellPeriods.ordDifferential_nonneg_of_mem_regularDifferentials hη (C.ζ.symm z))
  have hDiffΨ : DifferentiableOn ℂ Ψ V := fun z hz =>
    (hΨ z hz).differentiableAt.differentiableWithinAt
  have hAnΨ : AnalyticOnNhd ℂ Ψ V := hDiffΨ.analyticOnNhd hV
  have hF1Real : ContDiffOn ℝ (⊤ : ℕ∞) (coeffIn C.ζ θ₁) V :=
    (hAnF1.restrictScalars (𝕜 := ℝ)).contDiffOn hV.uniqueDiffOn
  have hAnF2Real : ContDiffOn ℝ (⊤ : ℕ∞) (coeffIn C.ζ η) V :=
    (hAnF2.restrictScalars (𝕜 := ℝ)).contDiffOn hV.uniqueDiffOn
  have hΨReal : ContDiffOn ℝ (⊤ : ℕ∞) Ψ V :=
    (hAnΨ.restrictScalars (𝕜 := ℝ)).contDiffOn hV.uniqueDiffOn
  have hConjΨReal : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℂ => conj (Ψ w)) V :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hΨReal
  have hP : ContDiffOn ℝ 1 (fun w : ℂ => coeffIn C.ζ θ₁ w * conj (Ψ w)) V :=
    ((hF1Real.mul hConjΨReal).of_le (by simp))
  have hgreen := Complex.integral_radial_loop_eq_two_mul_I_mul_setIntegral
    C.R.q C.R.r C.R.hcont C.R.hper C.R.hpos C.R.N C.R.φs C.R.hφ0 C.R.hφN
    C.R.hmono C.R.hC2
    (fun w : ℂ => coeffIn C.ζ θ₁ w * conj (Ψ w)) (fun _ : ℂ => 0)
    V hV hKV hP contDiffOn_const
  have hboundary : (∫ φ in (0 : ℝ)..(2 * π),
      conj (Ψ (C.R.loop φ)) * C.bdryIntegrand θ₁ φ) =
      ∫ φ in (0 : ℝ)..(2 * π),
        ((fun w : ℂ => coeffIn C.ζ θ₁ w * conj (Ψ w)) (C.R.loop φ) * C.R.loop' φ +
          (fun _ : ℂ => (0 : ℂ)) (C.R.loop φ) * conj (C.R.loop' φ)) := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [AlgebraicCurve.Cell.bdryIntegrand]
    ring
  have hgreen' : (∫ φ in (0 : ℝ)..(2 * π),
      ((fun w : ℂ => coeffIn C.ζ θ₁ w * conj (Ψ w)) (C.R.loop φ) * C.R.loop' φ +
        (fun _ : ℂ => (0 : ℂ)) (C.R.loop φ) * conj (C.R.loop' φ))) =
      2 * I * ∫ z in C.R.K,
        (fderiv ℝ (fun w : ℂ => coeffIn C.ζ θ₁ w * conj (Ψ w)) z 1 +
          I * fderiv ℝ (fun w : ℂ => coeffIn C.ζ θ₁ w * conj (Ψ w)) z I) / 2 := by
    simpa only [AlgebraicCurve.RadialRegion.loop, AlgebraicCurve.RadialRegion.loop',
      AlgebraicCurve.RadialRegion.K, fderiv_const_apply, zero_apply, mul_zero, sub_self,
      sub_zero, zero_div] using hgreen
  have hRHS : (∫ z in C.R.K,
      (fderiv ℝ (fun w : ℂ => coeffIn C.ζ θ₁ w * conj (Ψ w)) z 1 +
          I * fderiv ℝ (fun w : ℂ => coeffIn C.ζ θ₁ w * conj (Ψ w)) z I) / 2) =
      ∫ z in C.R.K, coeffIn C.ζ θ₁ z * conj (coeffIn C.ζ η z) := by
    refine setIntegral_congr_fun
      (CellPeriods.isCompact_K C.R).isClosed.measurableSet fun z hz => ?_
    have hzV : z ∈ V := hKV hz
    have hf1 : HasDerivAt (coeffIn C.ζ θ₁) (deriv (coeffIn C.ζ θ₁) z) z :=
      (hAnF1 z hzV).differentiableAt.hasDerivAt
    exact dbar_mul_conj_eq hf1 (hΨ z hzV)
  rw [hRHS] at hgreen'
  rw [hboundary]
  exact hgreen'


end CellArea

/-! ## Edge-pairing lemma with an arbitrary jump -/

section EdgeJump

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

include hfg hF in
private theorem edge_pair_jump (C C' : Cell F) (k : Fin C.R.N) (k' : Fin C'.R.N)
    (ψ : ℝ → ℝ)
    (hψanti : StrictAntiOn ψ (C'.R.arcIcc k'))
    (hψC1 : ContDiffOn ℝ 1 ψ (C'.R.arcIcc k'))
    (hψa : ψ (C'.R.φs k'.castSucc) = C.R.φs k.succ)
    (hψb : ψ (C'.R.φs k'.succ) = C.R.φs k.castSucc)
    (hbd : ∀ t ∈ C'.R.arcIcc k', C'.bdry t = C.bdry (ψ t))
    {θ : Ω[F⁄ℂ]} (hθ : ∀ s ∈ C.R.arcIcc k, 0 ≤ (C.bdry s).ordDifferential θ)
    {Φ Φ' : ℂ → ℂ} {J : ℂ}
    (hΦl : ContinuousOn (fun s : ℝ => Φ (C.R.loop s)) (C.R.arcIcc k))
    (hΦ'f : ContinuousOn (fun s : ℝ => Φ' (C'.ζ (C.bdry s))) (C.R.arcIcc k))
    (hJump : ∀ s ∈ C.R.arcIcc k, Φ (C.R.loop s) - Φ' (C'.ζ (C.bdry s)) = J) :
    (∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), Φ (C.R.loop s) * gθ C θ s) +
        (∫ t in (C'.R.φs k'.castSucc)..(C'.R.φs k'.succ), Φ' (C'.R.loop t) * gθ C' θ t) =
      J * ∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), gθ C θ s := by
  set a := C.R.φs k.castSucc with ha
  set b := C.R.φs k.succ with hb
  set a' := C'.R.φs k'.castSucc with ha'
  set b' := C'.R.φs k'.succ with hb'
  have hab : a < b := arc_lt C.R k
  have hab' : a' < b' := arc_lt C'.R k'
  have harc : C.R.arcIcc k = Icc a b := rfl
  have harc' : C'.R.arcIcc k' = Icc a' b' := rfl
  rw [harc'] at hψanti hψC1 hbd
  rw [harc] at hθ hΦl hΦ'f hJump
  set ζ := C.ζ with hζdef
  set ζ' := C'.ζ with hζ'def
  have hψcont : ContinuousOn ψ (Icc a' b') := hψC1.continuousOn
  have hψanti' : AntitoneOn ψ (Icc a' b') := hψanti.antitoneOn
  have hψd_cont : Continuous (RadialGreen.radialDeriv ψ a' b' hab'.le) :=
    (hψC1.continuousOn_derivWithin (uniqueDiffOn_Icc hab') le_rfl).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc a' b' hab'.le t).2
  have hψd_deriv : ∀ t ∈ Ioo a' b',
      HasDerivAt ψ (RadialGreen.radialDeriv ψ a' b' hab'.le t) t := by
    intro t ht
    have hmem : t ∈ Icc a' b' := ⟨ht.1.le, ht.2.le⟩
    have hd : DifferentiableAt ℝ ψ t :=
      (hψC1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hclamp : RadialGreen.radialDeriv ψ a' b' hab'.le t = deriv ψ t := by
      rw [RadialGreen.radialDeriv, projIcc_of_mem hab'.le hmem]
      exact hd.derivWithin (uniqueDiffOn_Icc hab' t hmem)
    rw [hclamp]
    exact hd.hasDerivAt
  have hψmaps : ∀ t ∈ Icc a' b', ψ t ∈ Icc a b := by
    intro t ht
    have h := hψanti'.image_Icc_subset ⟨t, ht, rfl⟩
    rwa [hψa, hψb] at h
  have hψmaps' : ∀ t ∈ Ioo a' b', ψ t ∈ Ioo a b := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [← hψb]
      exact hψanti ⟨ht.1.le, ht.2.le⟩ (right_mem_Icc.2 hab'.le) ht.2
    · rw [← hψa]
      exact hψanti (left_mem_Icc.2 hab'.le) ⟨ht.1.le, ht.2.le⟩ ht.1
  have hψsurj : ∀ s ∈ Icc a b, ∃ t ∈ Icc a' b', ψ t = s := by
    intro s hs
    have h := intermediate_value_Icc' hab'.le hψcont
    rw [hψa, hψb] at h
    exact h hs
  have hs' : ∀ s ∈ Icc a b, C.bdry s ∈ ζ'.source ∧ ζ' (C.bdry s) ∈ C'.R.K := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hψsurj s hs
    rw [← hbd t ht]
    obtain ⟨hsrc, hζ⟩ := bdry_mem C' t
    exact ⟨hsrc, by rw [hζ]; exact loop_mem_K C'.R t⟩
  have hθ' : ∀ s ∈ Icc a b, 0 ≤ (C.bdry s).ordDifferential θ := hθ
  have hgd : ContinuousOn (gθd C k θ) (Icc a b) := continuousOn_gθd hfg hF C k hθ'
  have hΨl : ContinuousOn (fun s : ℝ => Φ (C.R.loop s)) (Icc a b) := hΦl
  have hWf : ContinuousOn (fun s : ℝ => Φ' (ζ' (C.bdry s))) (Icc a b) := hΦ'f
  obtain ⟨-, hI1⟩ := arc_twin hab (hΨl.mul hgd)
    (H := fun s : ℝ => Φ (C.R.loop s) * gθ C θ s) fun s hs => by
      show Φ (C.R.loop s) * gθ C θ s = Φ (C.R.loop s) * gθd C k θ s
      rw [gθ_eq_gθd C k θ hs]
  obtain ⟨-, hI2⟩ := arc_twin hab hgd (H := gθ C θ) fun s hs => gθ_eq_gθd C k θ hs
  set G : ℝ → ℂ := fun s => Φ' (ζ' (C.bdry s)) * gθd C k θ s with hG
  have hGc : ContinuousOn G (Icc a b) := hWf.mul hgd
  have hsub : (∫ t in a'..b', RadialGreen.radialDeriv ψ a' b' hab'.le t • (G ∘ ψ) t) =
      ∫ s in ψ a'..ψ b', G s := by
    refine integral_deriv_smul_comp'' (by rwa [uIcc_of_le hab'.le]) ?_
      hψd_cont.continuousOn ?_
    · intro t ht
      rw [min_eq_left hab'.le, max_eq_right hab'.le] at ht
      exact (hψd_deriv t ht).hasDerivWithinAt
    · rw [uIcc_of_le hab'.le]
      refine hGc.mono ?_
      have h := hψanti'.image_Icc_subset (a := a') (b := b')
      rwa [hψa, hψb] at h
  rw [hψa, hψb] at hsub
  have hsub' : (∫ t in a'..b', RadialGreen.radialDeriv ψ a' b' hab'.le t • (G ∘ ψ) t) =
      -∫ s in a..b, G s := by
    rw [hsub, integral_symm a b]
  have hHd3 : ContinuousOn (fun t => (RadialGreen.radialDeriv ψ a' b' hab'.le t : ℝ) •
      (G ∘ ψ) t) (Icc a' b') := by
    refine (hψd_cont.continuousOn.smul (hGc.comp hψcont ?_))
    exact fun t ht => hψmaps t ht
  have heq3 : ∀ t ∈ Ioo a' b',
      Φ' (C'.R.loop t) * gθ C' θ t =
        (RadialGreen.radialDeriv ψ a' b' hab'.le t : ℝ) • (G ∘ ψ) t := by
    intro t ht
    have htI : t ∈ Icc a' b' := ⟨ht.1.le, ht.2.le⟩
    have hψt : ψ t ∈ Ioo a b := hψmaps' t ht
    obtain ⟨hsrc', hζt⟩ := bdry_mem C' t
    set Q := C'.bdry t with hQ
    have hQ' : Q = C.bdry (ψ t) := hbd t htI
    obtain ⟨hsrc, hζs⟩ := bdry_mem C (ψ t)
    rw [← hQ'] at hsrc hζs
    have hγ' : HasDerivAt C'.R.loop (C'.R.loop' t) t := by
      rw [loop_eq, loop'_eq]; exact hasDerivAt_γ hab' (C'.R.hC2 k') ht
    have hγ : HasDerivAt C.R.loop (C.R.loop' (ψ t)) (ψ t) := by
      rw [loop_eq, loop'_eq]; exact hasDerivAt_γ hab (C.R.hC2 k) hψt
    have hψ' : HasDerivAt ψ (RadialGreen.radialDeriv ψ a' b' hab'.le t) t := hψd_deriv t ht
    obtain ⟨hW1, hW1'⟩ := coeff_mul_deriv ζ' hsrc' (C'.analytic Q hsrc') (C'.deriv_ne Q hsrc') θ
      hγ' hζt.symm
    obtain ⟨hW2, hW2'⟩ := coeff_mul_deriv ζ hsrc (C.analytic Q hsrc) (C.deriv_ne Q hsrc) θ
      hγ hζs.symm
    have hcomp : HasDerivAt ((extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm ∘ C.R.loop) ∘ ψ)
        (deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q) * C.R.loop' (ψ t) *
          RadialGreen.radialDeriv ψ a' b' hab'.le t) t := by
      refine (hW2.scomp t hψ').congr_deriv ?_
      rw [Complex.real_smul]
      ring
    have hagree : (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ'.symm ∘ C'.R.loop) =ᶠ[𝓝 t]
        ((extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm ∘ C.R.loop) ∘ ψ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      show extChartAt 𝓘(ℂ, ℂ) Q (ζ'.symm (C'.R.loop u)) =
        extChartAt 𝓘(ℂ, ℂ) Q (ζ.symm (C.R.loop (ψ u)))
      have := hbd u ⟨hu.1.le, hu.2.le⟩
      exact congrArg (extChartAt 𝓘(ℂ, ℂ) Q) this
    have huniq : deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ'.symm) (ζ' Q) * C'.R.loop' t =
        deriv (extChartAt 𝓘(ℂ, ℂ) Q ∘ ζ.symm) (ζ Q) * C.R.loop' (ψ t) *
          RadialGreen.radialDeriv ψ a' b' hab'.le t :=
      hW1.unique (hcomp.congr_of_eventuallyEq hagree)
    have hg : gθ C' θ t = gθ C θ (ψ t) * RadialGreen.radialDeriv ψ a' b' hab'.le t := by
      simp only [gθ, AlgebraicCurve.Cell.bdryIntegrand]
      rw [hW1', huniq, ← hζs, coeff_apply_self ζ hsrc θ]
      ring
    rw [hg, gθ_eq_gθd C k θ hψt, ← hζt]
    simp only [hG, Function.comp_apply, Complex.real_smul]
    rw [← hQ']
    ring
  obtain ⟨-, hI3⟩ := arc_twin hab' hHd3 heq3
  rw [hI1, hI3, hsub', hI2, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add,
    ← intervalIntegral.integral_const_mul]
  rotate_left
  · exact ((hΨl.mul hgd).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  · exact ((hGc.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable).neg
  refine integral_congr_ae ?_
  have hb' : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ ({b} : Set ℝ) :=
    compl_mem_ae_iff.2 (measure_singleton _)
  filter_upwards [hb'] with s hsb hsI
  rw [uIoc_of_le hab.le] at hsI
  have hs : s ∈ Ioo a b := ⟨hsI.1, lt_of_le_of_ne hsI.2 hsb⟩
  have hDs : Φ (C.R.loop s) - Φ' (ζ' (C.bdry s)) = J := hJump s ⟨hs.1.le, hs.2.le⟩
  simp only [hG, Pi.mul_apply]
  rw [← hDs]
  ring

end EdgeJump



/-! ## Unfolding the cell pairing to the edge jumps -/

section EdgeUnfold

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

include hfg hF in
/-- For a basis family with normalized primitives and jump table, the complex conjugate of
the jumps unfolds the cell pairing into the edge integrals. -/
theorem two_mul_I_mul_cellPair_eq_sum_edgeInt_mul_conj_jump
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
    (𝒟 : CellDissection F)
    (V : 𝒟.ιC → Set ℂ) (Ψ : Fin n → 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → Fin n → ℂ)
    (hP : PrimData 𝒟 (fun i => (b i : Ω[F⁄ℂ])) V Ψ)
    (hJ : IsJump 𝒟 Ψ J)
    (θ₁ : ↥(regularDifferentials ℂ F)) (i : Fin n) :
    2 * I * cellPair 𝒟 θ₁ (b i) =
      ∑ e : 𝒟.ιE, edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e * conj (J e i) := by
  classical
  set η : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ]) with hη
  set H : (C : 𝒟.ιC) → ℝ → ℂ :=
    fun C s => conj (Ψ i C ((𝒟.cell C).R.loop s)) * gθ (𝒟.cell C) (θ₁ : Ω[F⁄ℂ]) s with hH
  set X : (Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N) → ℂ :=
    fun p => arcInt 𝒟 H p with hX
  have hcell : ∀ C : 𝒟.ιC,
      2 * I * ∫ z in (𝒟.cell C).R.K,
        coeffIn (𝒟.cell C).ζ (θ₁ : Ω[F⁄ℂ]) z *
          conj (coeffIn (𝒟.cell C).ζ (η i) z) =
      ∑ k : Fin (𝒟.cell C).R.N, X ⟨C, k⟩ := by
    intro C
    rw [← cell_area_eq_boundary_conj hfg hF (𝒟.cell C) (θ₁ : Ω[F⁄ℂ]) (η i)
      θ₁.2 (b i).2 (V C) (hP.hVo C) (hP.hKV C) (hP.hVt C) (Ψ i C) (hP.hΨ i C)]
    refine integral_eq_sum_arcInt 𝒟 H C fun k => ?_
    have hθk : ∀ s ∈ Icc ((𝒟.cell C).R.φs k.castSucc)
        ((𝒟.cell C).R.φs k.succ),
        0 ≤ ((𝒟.cell C).bdry s).ordDifferential (θ₁ : Ω[F⁄ℂ]) :=
      fun s _ => CellPeriods.ordDifferential_nonneg_of_mem_regularDifferentials θ₁.2 _
    have hgd := continuousOn_gθd hfg hF (𝒟.cell C) k hθk
    have hΨl : ContinuousOn (fun s : ℝ => Ψ i C ((𝒟.cell C).R.loop s))
        (Icc ((𝒟.cell C).R.φs k.castSucc) ((𝒟.cell C).R.φs k.succ)) := by
      intro s hs
      have hmem : (𝒟.cell C).R.loop s ∈ V C :=
        hP.hKV C (loop_mem_K _ s)
      exact ((hP.hΨ i C _ hmem).continuousAt.comp
        (continuous_γ (𝒟.cell C).R.hcont).continuousAt).continuousWithinAt
    have hconjl : ContinuousOn (fun s : ℝ => conj (Ψ i C ((𝒟.cell C).R.loop s)))
        (Icc ((𝒟.cell C).R.φs k.castSucc) ((𝒟.cell C).R.φs k.succ)) :=
      Complex.continuous_conj.comp_continuousOn' hΨl
    exact (arc_twin (arc_lt (𝒟.cell C).R k) (hconjl.mul hgd)
      (H := H C) fun s hs => by
        show H C s = conj (Ψ i C ((𝒟.cell C).R.loop s)) * gθd (𝒟.cell C) k (θ₁ : Ω[F⁄ℂ]) s
        simp only [hH, gθ_eq_gθd (𝒟.cell C) k (θ₁ : Ω[F⁄ℂ]) hs]).1
  have hsum : 2 * I * cellPair 𝒟 θ₁ (b i) = ∑ C : 𝒟.ιC, ∑ k, X ⟨C, k⟩ := by
    rw [cellPair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    exact hcell C
  rw [hsum]
  have hsig : (∑ C : 𝒟.ιC, ∑ k : Fin (𝒟.cell C).R.N, X ⟨C, k⟩) =
      ∑ p : (Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N), X p := (Fintype.sum_sigma X).symm
  rw [hsig]
  have hbij : (∑ p : (Σ C : 𝒟.ιC, Fin (𝒟.cell C).R.N), X p) =
      ∑ q : 𝒟.ιE × Bool, X (arcOf 𝒟 q) := by
    rw [← 𝒟.side_bij.sum_comp (fun q => X (arcOf 𝒟 q))]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact congrArg X (Function.leftInverse_surjInv 𝒟.side_bij p).symm
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  let Ci : 𝒟.ιC := (arcOf 𝒟 (e, true)).1
  let C : Cell F := 𝒟.cell Ci
  let ki : Fin (𝒟.cell Ci).R.N := (arcOf 𝒟 (e, true)).2
  let k : Fin C.R.N := ki
  let Ci' : 𝒟.ιC := (arcOf 𝒟 (e, false)).1
  let C' : Cell F := 𝒟.cell Ci'
  let ki' : Fin (𝒟.cell Ci').R.N := (arcOf 𝒟 (e, false)).2
  let k' : Fin C'.R.N := ki'
  have hs1 : 𝒟.side Ci ki = (e, true) := side_arcOf 𝒟 (e, true)
  have hs2 : 𝒟.side Ci' ki' = (e, false) := side_arcOf 𝒟 (e, false)
  obtain ⟨ψ, hψanti, hψC1, hψa, hψb, hbd⟩ := 𝒟.arc_rev Ci ki Ci' ki'
    (by simp only [hs1, hs2]) (by simp only [hs1]) (by simp only [hs2])
  have hab : C.R.φs k.castSucc < C.R.φs k.succ := arc_lt C.R k
  have hab' : C'.R.φs k'.castSucc < C'.R.φs k'.succ := arc_lt C'.R k'
  have harc : C.R.arcIcc k = Icc (C.R.φs k.castSucc) (C.R.φs k.succ) := rfl
  have harc' : C'.R.arcIcc k' = Icc (C'.R.φs k'.castSucc) (C'.R.φs k'.succ) := rfl
  have hψC1' : ContDiffOn ℝ 1 ψ (Icc (C'.R.φs k'.castSucc) (C'.R.φs k'.succ)) := by
    change ContDiffOn ℝ 1 ψ (C'.R.arcIcc k')
    exact hψC1
  have hψanti' : StrictAntiOn ψ (Icc (C'.R.φs k'.castSucc) (C'.R.φs k'.succ)) := by
    change StrictAntiOn ψ (C'.R.arcIcc k')
    exact hψanti
  have hbd' : ∀ t ∈ Icc (C'.R.φs k'.castSucc) (C'.R.φs k'.succ),
      C'.bdry t = C.bdry (ψ t) := by
    intro t ht
    exact hbd t (by simpa only [C', k', Ci', ki', AlgebraicCurve.RadialRegion.arcIcc] using ht)
  have hψcont : ContinuousOn ψ (Icc (C'.R.φs k'.castSucc) (C'.R.φs k'.succ)) :=
    hψC1'.continuousOn
  have hψanti_anti : AntitoneOn ψ (Icc (C'.R.φs k'.castSucc) (C'.R.φs k'.succ)) :=
    hψanti'.antitoneOn
  have hψsurj : ∀ s ∈ Icc (C.R.φs k.castSucc) (C.R.φs k.succ),
      ∃ t ∈ Icc (C'.R.φs k'.castSucc) (C'.R.φs k'.succ), ψ t = s := by
    intro s hs
    have h := intermediate_value_Icc' (le_of_lt hab') hψcont
    rw [hψa, hψb] at h
    exact h hs
  have hs' : ∀ s ∈ Icc (C.R.φs k.castSucc) (C.R.φs k.succ),
      C.bdry s ∈ C'.ζ.source ∧ C'.ζ (C.bdry s) ∈ C'.R.K := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hψsurj s hs
    rw [← hbd' t ht]
    obtain ⟨hsrc, hζ⟩ := bdry_mem C' t
    exact ⟨hsrc, by rw [hζ]; exact loop_mem_K C'.R t⟩
  have hΦl : ContinuousOn (fun s : ℝ => conj (Ψ i Ci (C.R.loop s))) (C.R.arcIcc k) := by
    rw [harc]
    intro s hs
    have hmem : C.R.loop s ∈ V Ci := hP.hKV Ci (loop_mem_K C.R s)
    have h1 : ContinuousAt (fun s : ℝ => Ψ i Ci (C.R.loop s)) s :=
      (hP.hΨ i Ci _ hmem).continuousAt.comp (continuous_γ C.R.hcont).continuousAt
    exact (Complex.continuous_conj.continuousAt.comp h1).continuousWithinAt
  have hΦ'f : ContinuousOn (fun s : ℝ => conj (Ψ i Ci' (C'.ζ (C.bdry s)))) (C.R.arcIcc k) := by
    rw [harc]
    intro s hs
    obtain ⟨hsrc', hK'⟩ := hs' s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt C.bdry s := by
      have ht : C.R.loop s ∈ C.ζ.target := C.hUt (C.hKU (loop_mem_K C.R s))
      exact (C.ζ.continuousAt_symm ht).comp (continuous_γ C.R.hcont).continuousAt
    have h2 : ContinuousAt C'.ζ (C.bdry s) := C'.ζ.continuousAt hsrc'
    have h3 : ContinuousAt (fun w : ℂ => conj (Ψ i Ci' w)) (C'.ζ (C.bdry s)) :=
      Complex.continuous_conj.continuousAt.comp
        ((hP.hΨ i Ci' _ (hP.hKV Ci' hK')).continuousAt)
    exact (h3.comp h2).comp h1
  have hθarc : ∀ s ∈ C.R.arcIcc k, 0 ≤ (C.bdry s).ordDifferential (θ₁ : Ω[F⁄ℂ]) :=
    fun s _ => CellPeriods.ordDifferential_nonneg_of_mem_regularDifferentials θ₁.2 _
  have hJump : ∀ s ∈ C.R.arcIcc k,
      conj (Ψ i Ci (C.R.loop s)) - conj (Ψ i Ci' (C'.ζ (C.bdry s))) = conj (J e i) := by
    intro s hs
    have hsI : s ∈ Icc (C.R.φs k.castSucc) (C.R.φs k.succ) := hs
    have h := hJ i e s (by simpa only [Ci, ki, C, k] using hsI)
    rw [← map_sub, h]
  have hpair : X (arcOf 𝒟 (e, true)) + X (arcOf 𝒟 (e, false)) =
      edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e * conj (J e i) := by
    have h := edge_pair_jump (Φ := fun w : ℂ => conj (Ψ i Ci w))
      (Φ' := fun w : ℂ => conj (Ψ i Ci' w)) (J := conj (J e i))
      hfg hF C C' k k' ψ hψanti hψC1 hψa hψb hbd hθarc hΦl hΦ'f hJump
    have hleft : X (arcOf 𝒟 (e, true)) + X (arcOf 𝒟 (e, false)) =
        (∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ),
            conj (Ψ i Ci (C.R.loop s)) * gθ C (θ₁ : Ω[F⁄ℂ]) s) +
        (∫ t in (C'.R.φs k'.castSucc)..(C'.R.φs k'.succ),
            conj (Ψ i Ci' (C'.R.loop t)) * gθ C' (θ₁ : Ω[F⁄ℂ]) t) := by
      simp [hX, hH, arcInt, C, C', k, k', Ci, Ci', ki, ki']
    have hright : edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e =
        ∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), gθ C (θ₁ : Ω[F⁄ℂ]) s := by
      rfl
    rw [hleft, hright, h]
    rw [mul_comm]
  exact hpair

end EdgeUnfold



/-! ## Linearity of edge integrals, periods, and cellPair in the second slot -/

section EdgeLinearity

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

private lemma bdryIntegrand_add (C : Cell F) {θ₁ θ₂ : Ω[F⁄ℂ]}
    (hθ₁ : θ₁ ∈ regularDifferentials ℂ F) (hθ₂ : θ₂ ∈ regularDifferentials ℂ F) (s : ℝ) :
    C.bdryIntegrand (θ₁ + θ₂) s =
      C.bdryIntegrand θ₁ s + C.bdryIntegrand θ₂ s := by
  have hz : C.R.loop s ∈ C.ζ.target := C.hKt (loop_mem_K C.R s)
  simp only [AlgebraicCurve.Cell.bdryIntegrand]
  rw [coeffIn_add_of_mem C.ζ hθ₁ hθ₂ hz]
  ring

private lemma bdryIntegrand_smul (C : Cell F) (c : ℂ) {θ : Ω[F⁄ℂ]}
    (hθ : θ ∈ regularDifferentials ℂ F) (s : ℝ) :
    C.bdryIntegrand (c • θ) s = c * C.bdryIntegrand θ s := by
  have hz : C.R.loop s ∈ C.ζ.target := C.hKt (loop_mem_K C.R s)
  simp only [AlgebraicCurve.Cell.bdryIntegrand]
  rw [coeffIn_smul_of_mem C.ζ c hθ hz]
  ring

include hfg hF in
private lemma intervalIntegrable_bdryIntegrand (C : Cell F)
    (k : Fin C.R.N) {θ : Ω[F⁄ℂ]} (hθ : θ ∈ regularDifferentials ℂ F) :
    IntervalIntegrable (C.bdryIntegrand θ) volume
      (C.R.φs k.castSucc) (C.R.φs k.succ) := by
  have hθk : ∀ s ∈ Icc (C.R.φs k.castSucc) (C.R.φs k.succ),
      0 ≤ (C.bdry s).ordDifferential θ :=
    fun s _ => CellPeriods.ordDifferential_nonneg_of_mem_regularDifferentials hθ _
  have hgd := continuousOn_gθd hfg hF C k hθk
  exact (arc_twin (arc_lt C.R k) hgd (H := gθ C θ)
    fun s hs => gθ_eq_gθd C k θ hs).1

include hfg hF in
/-- Additivity of the edge integral in the differential slot. -/
theorem edgeInt_add (𝒟 : CellDissection F)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) (e : 𝒟.ιE) :
    edgeInt 𝒟 (((θ₁ + θ₂ : ↥(regularDifferentials ℂ F)) : Ω[F⁄ℂ])) e =
      edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e + edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e := by
  let C : Cell F := 𝒟.cell ((arcOf 𝒟 (e, true)).1)
  let k : Fin C.R.N := (arcOf 𝒟 (e, true)).2
  change (∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ),
      C.bdryIntegrand (((θ₁ + θ₂ : ↥(regularDifferentials ℂ F)) : Ω[F⁄ℂ])) s) =
    (∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), C.bdryIntegrand (θ₁ : Ω[F⁄ℂ]) s) +
    (∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), C.bdryIntegrand (θ₂ : Ω[F⁄ℂ]) s)
  rw [intervalIntegral.integral_congr fun s _ => ?_]
  · exact intervalIntegral.integral_add
      (intervalIntegrable_bdryIntegrand hfg hF C k θ₁.2)
      (intervalIntegrable_bdryIntegrand hfg hF C k θ₂.2)
  · rw [Submodule.coe_add]
    exact bdryIntegrand_add C θ₁.2 θ₂.2 s

include hfg hF in
/-- Homogeneity of the edge integral in the differential slot. -/
theorem edgeInt_smul (𝒟 : CellDissection F) (c : ℂ)
    (θ : ↥(regularDifferentials ℂ F)) (e : 𝒟.ιE) :
    edgeInt 𝒟 (((c • θ : ↥(regularDifferentials ℂ F)) : Ω[F⁄ℂ])) e =
      c * edgeInt 𝒟 (θ : Ω[F⁄ℂ]) e := by
  let C : Cell F := 𝒟.cell ((arcOf 𝒟 (e, true)).1)
  let k : Fin C.R.N := (arcOf 𝒟 (e, true)).2
  change (∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ),
      C.bdryIntegrand (((c • θ : ↥(regularDifferentials ℂ F)) : Ω[F⁄ℂ])) s) =
    c * ∫ s in (C.R.φs k.castSucc)..(C.R.φs k.succ), C.bdryIntegrand (θ : Ω[F⁄ℂ]) s
  rw [intervalIntegral.integral_congr fun s _ => ?_]
  · exact intervalIntegral.integral_const_mul c _
  · rw [Submodule.coe_smul]
    exact bdryIntegrand_smul C c θ.2 s

include hfg hF in
private lemma per_edgeInt_add (𝒟 : CellDissection F) (Z : 𝒟.ιE → 𝒟.ιE → ℤ)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) (j : 𝒟.ιE) :
    per Z (fun e => edgeInt 𝒟 (((θ₁ + θ₂ : ↥(regularDifferentials ℂ F)) : Ω[F⁄ℂ])) e) j =
      per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j +
      per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) j := by
  simp only [per, edgeInt_add hfg hF, mul_add, Finset.sum_add_distrib]

include hfg hF in
private lemma per_edgeInt_smul (𝒟 : CellDissection F) (Z : 𝒟.ιE → 𝒟.ιE → ℤ) (c : ℂ)
    (θ : ↥(regularDifferentials ℂ F)) (j : 𝒟.ιE) :
    per Z (fun e => edgeInt 𝒟 (((c • θ : ↥(regularDifferentials ℂ F)) : Ω[F⁄ℂ])) e) j =
      c * per Z (fun e => edgeInt 𝒟 (θ : Ω[F⁄ℂ]) e) j := by
  simp only [per, edgeInt_smul hfg hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- The period functional on regular differentials associated to a cotree flow. -/
noncomputable def period (𝒟 : CellDissection F) (Z : 𝒟.ιE → 𝒟.ιE → ℤ)
    (θ : ↥(regularDifferentials ℂ F)) (j : 𝒟.ιE) : ℂ :=
  per Z (fun e => edgeInt 𝒟 (θ : Ω[F⁄ℂ]) e) j

include hfg hF in
lemma period_add (𝒟 : CellDissection F) (Z : 𝒟.ιE → 𝒟.ιE → ℤ)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) (j : 𝒟.ιE) :
    period 𝒟 Z (θ₁ + θ₂) j = period 𝒟 Z θ₁ j + period 𝒟 Z θ₂ j := by
  simpa only [period, Submodule.coe_add] using per_edgeInt_add hfg hF 𝒟 Z θ₁ θ₂ j

include hfg hF in
lemma period_smul (𝒟 : CellDissection F) (Z : 𝒟.ιE → 𝒟.ιE → ℤ) (c : ℂ)
    (θ : ↥(regularDifferentials ℂ F)) (j : 𝒟.ιE) :
    period 𝒟 Z (c • θ) j = c * period 𝒟 Z θ j := by
  simpa only [period, Submodule.coe_smul] using per_edgeInt_smul hfg hF 𝒟 Z c θ j

include hfg hF in
private lemma cellPair_add_right (𝒟 : CellDissection F)
    (θ₁ θ₂ θ₂' : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟 θ₁ (θ₂ + θ₂') = cellPair 𝒟 θ₁ θ₂ + cellPair 𝒟 θ₁ θ₂' := by
  calc
    cellPair 𝒟 θ₁ (θ₂ + θ₂') =
        conj (conj (cellPair 𝒟 θ₁ (θ₂ + θ₂'))) := (Complex.conj_conj _).symm
    _ = conj (cellPair 𝒟 (θ₂ + θ₂') θ₁) := by
      rw [← cellPair_conj_symm 𝒟 θ₁ (θ₂ + θ₂')]
    _ = conj (cellPair 𝒟 θ₂ θ₁ + cellPair 𝒟 θ₂' θ₁) := by
      rw [cellPair_add_left hfg hF]
    _ = conj (cellPair 𝒟 θ₂ θ₁) + conj (cellPair 𝒟 θ₂' θ₁) := map_add _ _ _
    _ = cellPair 𝒟 θ₁ θ₂ + cellPair 𝒟 θ₁ θ₂' := by
      rw [cellPair_conj_symm 𝒟 θ₂ θ₁, cellPair_conj_symm 𝒟 θ₂' θ₁]

include hfg hF in
private lemma cellPair_smul_right (𝒟 : CellDissection F) (c : ℂ)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟 θ₁ (c • θ₂) = conj c * cellPair 𝒟 θ₁ θ₂ := by
  calc
    cellPair 𝒟 θ₁ (c • θ₂) =
        conj (conj (cellPair 𝒟 θ₁ (c • θ₂))) := (Complex.conj_conj _).symm
    _ = conj (cellPair 𝒟 (c • θ₂) θ₁) := by
      rw [← cellPair_conj_symm 𝒟 θ₁ (c • θ₂)]
    _ = conj (c * cellPair 𝒟 θ₂ θ₁) := by
      rw [cellPair_smul_left hfg hF]
    _ = conj c * conj (cellPair 𝒟 θ₂ θ₁) := map_mul _ _ _
    _ = conj c * cellPair 𝒟 θ₁ θ₂ := by
      rw [cellPair_conj_symm 𝒟 θ₂ θ₁]

end EdgeLinearity



/-! ## Conjugating the jump formula and the bilinear identity -/

section ConjBilinear

variable {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

variable
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))

private lemma zv_conj {κ : Type*} [Fintype κ] {𝒟 : CellDissection F}
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ} (I : 𝒟.ιE → κ → ℂ) (l : 𝒟.ιE) (i : κ) :
    conj (zv Z I l i) = zv Z (fun e i => conj (I e i)) l i := by
  simp only [zv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, show (starRingEnd ℂ) (Z l e : ℂ) = (Z l e : ℂ) from map_intCast _ _]

private lemma isJump_conj {n : ℕ} {𝒟 : CellDissection F}
    {Ψ : Fin n → 𝒟.ιC → ℂ → ℂ} {J : 𝒟.ιE → Fin n → ℂ}
    (hJ : IsJump 𝒟 Ψ J) :
    IsJump 𝒟 (fun i C w => conj (Ψ i C w)) (fun e i => conj (J e i)) := by
  intro i e s hs
  have h := hJ i e s hs
  rw [← map_sub, h]

private lemma jumpFormula_conj {κ : Type*} [Fintype κ] {𝒟 : CellDissection F}
    {𝒯 𝒯s : Finset 𝒟.ιE} {Z : 𝒟.ιE → 𝒟.ιE → ℤ}
    {I : 𝒟.ιE → κ → ℂ} {J : 𝒟.ιE → κ → ℂ} {P : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hJF : JumpFormula 𝒯 𝒯s Z I J P) :
    JumpFormula 𝒯 𝒯s Z (fun e i => conj (I e i))
      (fun e i => conj (J e i)) P := by
  intro j hj
  funext i
  have h := congrFun (hJF j hj) i
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  change conj (J j i) =
    -∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ, (P j l : ℂ) * zv Z (fun e i => conj (I e i)) l i
  rw [h]
  simp only [map_neg, map_sum, map_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show conj (P j l : ℂ) = (P j l : ℂ) from map_intCast _ _, zv_conj I l i]

include hfg hF in
/-- The conjugate Riemann bilinear identity for a basis vector in the second slot. -/
private theorem two_mul_I_mul_cellPair_eq_bilinear_basis
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
    (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert)
    (V : 𝒟.ιC → Set ℂ) (Ψ : Fin n → 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → Fin n → ℂ)
    (hP : PrimData 𝒟 (fun i => (b i : Ω[F⁄ℂ])) V Ψ)
    (hJ : IsJump 𝒟 Ψ J)
    {𝒯 𝒯s : Finset 𝒟.ιE} (hJ0 : ∀ e ∈ 𝒯s, J e = 0)
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ} (hZ' : FlowDecomp (Fin n → ℂ) 𝒟 𝒯 Z)
    {P : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hJF : JumpFormula 𝒯 𝒯s Z (Ivec 𝒟 (fun i => (b i : Ω[F⁄ℂ]))) J P)
    (θ₁ : ↥(regularDifferentials ℂ F)) (i : Fin n) :
    2 * I * cellPair 𝒟 θ₁ (b i) =
      -∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
        per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
          conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l) := by
  classical
  let η : Fin n → Ω[F⁄ℂ] := fun i => (b i : Ω[F⁄ℂ])
  let I0 : 𝒟.ιE → Fin n → ℂ := Ivec 𝒟 η
  let Ic : 𝒟.ιE → Fin n → ℂ := fun e i => conj (I0 e i)
  let Jc : 𝒟.ιE → Fin n → ℂ := fun e i => conj (J e i)
  have hJc : IsJump 𝒟 (fun i C w => conj (Ψ i C w)) Jc := isJump_conj hJ
  have hJc0 : ∀ e ∈ 𝒯s, Jc e = 0 := by
    intro e he
    funext i
    simp [Jc, hJ0 e he]
  have hJFc : JumpFormula 𝒯 𝒯s Z Ic Jc P := jumpFormula_conj hJF
  have hrad := two_mul_I_mul_cellPair_eq_sum_edgeInt_mul_conj_jump hfg hF b 𝒟 V Ψ J hP hJ θ₁ i
  have hsm := sum_mul_jump_eq hvert hJc hJc0 hZ' hJFc
    (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) i
  have hsm_conj : (∑ e : 𝒟.ιE,
      edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e * conj (J e i)) =
      -∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
        per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) * zv Z Ic l i := by
    simpa only [Jc] using hsm
  rw [hrad, hsm_conj]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hpv : per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l = zv Z I0 l i :=
    per_eq_zv Z η l i
  rw [hpv]
  exact (zv_conj I0 l i).symm



include hfg hF in
private lemma cellPair_zero_right (𝒟 : CellDissection F)
    (θ₁ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟 θ₁ 0 = 0 := by
  have h0 : cellPair 𝒟 (0 : ↥(regularDifferentials ℂ F)) θ₁ = 0 := by
    have h := cellPair_smul_left hfg hF 𝒟 (0 : ℂ)
      (0 : ↥(regularDifferentials ℂ F)) θ₁
    simpa using h
  have h := cellPair_conj_symm 𝒟 θ₁ (0 : ↥(regularDifferentials ℂ F))
  rw [h0] at h
  have hc := congrArg (starRingEnd ℂ) h
  simpa using hc.symm

include hfg hF in
private lemma cellPair_sum_right {n : ℕ}
    (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
    (𝒟 : CellDissection F) (θ₁ : ↥(regularDifferentials ℂ F))
    (s : Finset (Fin n)) (f : Fin n → ℂ) :
    cellPair 𝒟 θ₁ (∑ i ∈ s, f i • b i) =
      ∑ i ∈ s, conj (f i) * cellPair 𝒟 θ₁ (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact cellPair_zero_right hfg hF 𝒟 θ₁
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [cellPair_add_right hfg hF, cellPair_smul_right hfg hF, ih]

include hfg hF in
lemma period_zero (𝒟 : CellDissection F) (Z : 𝒟.ιE → 𝒟.ιE → ℤ)
    (j : 𝒟.ιE) : period 𝒟 Z 0 j = 0 := by
  have h := period_smul hfg hF 𝒟 Z (0 : ℂ) (0 : ↥(regularDifferentials ℂ F)) j
  simpa using h

include hfg hF in
lemma period_sum {n : ℕ}
    (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
    (𝒟 : CellDissection F) (Z : 𝒟.ιE → 𝒟.ιE → ℤ)
    (s : Finset (Fin n)) (f : Fin n → ℂ) (j : 𝒟.ιE) :
    period 𝒟 Z (∑ i ∈ s, f i • b i) j =
      ∑ i ∈ s, f i * period 𝒟 Z (b i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact period_zero hfg hF 𝒟 Z j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [period_add hfg hF, period_smul hfg hF, ih]

include hfg hF in
/-- The conjugate Riemann bilinear identity for arbitrary regular differentials. -/
theorem two_mul_I_mul_cellPair_eq_bilinear
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
    (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert)
    (V : 𝒟.ιC → Set ℂ) (Ψ : Fin n → 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → Fin n → ℂ)
    (hP : PrimData 𝒟 (fun i => (b i : Ω[F⁄ℂ])) V Ψ)
    (hJ : IsJump 𝒟 Ψ J)
    {𝒯 𝒯s : Finset 𝒟.ιE} (hJ0 : ∀ e ∈ 𝒯s, J e = 0)
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ} (hZ' : FlowDecomp (Fin n → ℂ) 𝒟 𝒯 Z)
    {P : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hJF : JumpFormula 𝒯 𝒯s Z (Ivec 𝒟 (fun i => (b i : Ω[F⁄ℂ]))) J P)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    2 * I * cellPair 𝒟 θ₁ θ₂ =
      -∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
        per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
          conj (per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l) := by
  classical
  let c : Fin n → ℂ := fun i => b.repr θ₂ i
  have hθ₂ : θ₂ = ∑ i : Fin n, c i • b i := (b.sum_repr θ₂).symm
  have hLHS : 2 * I * cellPair 𝒟 θ₁ θ₂ =
      ∑ i : Fin n, conj (c i) * (2 * I * cellPair 𝒟 θ₁ (b i)) := by
    conv_lhs => rw [hθ₂]
    rw [cellPair_sum_right hfg hF b 𝒟 θ₁ Finset.univ c]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hper : ∀ l : 𝒟.ιE,
      per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l =
        ∑ i : Fin n, c i * per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l := by
    intro l
    have h' : period 𝒟 Z θ₂ l = ∑ i : Fin n, c i * period 𝒟 Z (b i) l := by
      rw [hθ₂]
      exact period_sum hfg hF b 𝒟 Z Finset.univ c l
    simpa only [period] using h' 
  have hconjper : ∀ l : 𝒟.ιE,
      conj (per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l) =
        ∑ i : Fin n, conj (c i) *
          conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l) := by
    intro l
    rw [hper l, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
  have hRHSrewrite :
      (-∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
        per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
          conj (per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l)) =
      ∑ i : Fin n, conj (c i) *
        (-∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
            conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l)) := by
    simp_rw [hconjper, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    -- move the i-sum outside
    calc
      (∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, -(∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          ∑ i : Fin n, per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
            (conj (c i) * conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l)))) =
          ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ, -(∑ i : Fin n,
            per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
              (conj (c i) * conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_neg_distrib]
      _ = ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ i : Fin n,
            -(per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
              (conj (c i) * conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l))) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_neg_distrib]
      _ = ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ i : Fin n, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
            -(per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
              (conj (c i) * conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
            -(per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
              (conj (c i) * conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l))) := by
        rw [Finset.sum_comm]
      _ = ∑ i : Fin n, conj (c i) *
            (-∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
              per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
                conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
  calc
    2 * I * cellPair 𝒟 θ₁ θ₂
        = ∑ i : Fin n, conj (c i) * (2 * I * cellPair 𝒟 θ₁ (b i)) := hLHS
    _ = ∑ i : Fin n, conj (c i) *
          (-∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
            per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
              conj (per Z (fun e => edgeInt 𝒟 ((b i : Ω[F⁄ℂ])) e) l)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [two_mul_I_mul_cellPair_eq_bilinear_basis hfg hF b 𝒟 hvert V Ψ J hP hJ hJ0 hZ' hJF θ₁ i]
    _ = -∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
            conj (per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l) := hRHSrewrite.symm

include hfg hF in
/-- The conjugate Riemann bilinear identity in the `cellPair_eq_frame_pairing` form. -/
theorem cellPair_eq_frame_pairing
    {n : ℕ} (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
    (𝒟 : CellDissection F) (hvert : Function.Injective 𝒟.vert)
    (V : 𝒟.ιC → Set ℂ) (Ψ : Fin n → 𝒟.ιC → ℂ → ℂ) (J : 𝒟.ιE → Fin n → ℂ)
    (hP : PrimData 𝒟 (fun i => (b i : Ω[F⁄ℂ])) V Ψ)
    (hJ : IsJump 𝒟 Ψ J)
    {𝒯 𝒯s : Finset 𝒟.ιE} (hJ0 : ∀ e ∈ 𝒯s, J e = 0)
    {Z : 𝒟.ιE → 𝒟.ιE → ℤ} (hZ' : FlowDecomp (Fin n → ℂ) 𝒟 𝒯 Z)
    {P : 𝒟.ιE → 𝒟.ιE → ℤ}
    (hJF : JumpFormula 𝒯 𝒯s Z (Ivec 𝒟 (fun i => (b i : Ω[F⁄ℂ]))) J P)
    (θ₁ θ₂ : ↥(regularDifferentials ℂ F)) :
    cellPair 𝒟 θ₁ θ₂ =
      (-1 / (2 * I)) *
        ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
            conj (per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l) := by
  have h2I : (2 * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    exact I_ne_zero
  have h := two_mul_I_mul_cellPair_eq_bilinear hfg hF b 𝒟 hvert V Ψ J hP hJ
    hJ0 hZ' hJF θ₁ θ₂
  calc
    cellPair 𝒟 θ₁ θ₂ = (2 * I)⁻¹ * (2 * I * cellPair 𝒟 θ₁ θ₂) := by
      field_simp [h2I]
    _ = (2 * I)⁻¹ *
        (-∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
            conj (per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l)) := by
      rw [h]
    _ = (-1 / (2 * I)) *
        ∑ j ∈ (𝒯 ∪ 𝒯s)ᶜ, ∑ l ∈ (𝒯 ∪ 𝒯s)ᶜ,
          per Z (fun e => edgeInt 𝒟 (θ₁ : Ω[F⁄ℂ]) e) j * (P j l : ℂ) *
            conj (per Z (fun e => edgeInt 𝒟 (θ₂ : Ω[F⁄ℂ]) e) l) := by
      field_simp [h2I]

end ConjBilinear

end RiemannSurface

export RiemannSurface (cell_area_eq_boundary_conj
  two_mul_I_mul_cellPair_eq_sum_edgeInt_mul_conj_jump
  edgeInt_add edgeInt_smul period period_add period_smul period_zero period_sum
  two_mul_I_mul_cellPair_eq_bilinear cellPair_eq_frame_pairing)
