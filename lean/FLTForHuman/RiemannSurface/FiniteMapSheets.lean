/-
# Local sheets for finite separable morphisms of curves

This module collects the local analytic sheet machinery used by the finite-map
transformation laws for the intrinsic / cell Hermitian pairing.  It starts from
the single-coordinate covering theorem `AlgebraicCurve.isCoveringMapOn_evalAt`
and decomposes a small disk in the coordinate plane simultaneously for a
transcendental coordinate `x` on `F` and its image `φ x` on `F'`.

The main result is `exists_local_sheet_trivialization`: away from the two
finite branch-value sets, a disk in `ℂ` carries sheets for both curves, and
`Place.restrictAlong φ` maps each sheet of `F'` bijectively onto a sheet of
`F`, with `finrankAlong ℂ φ` sheets over each base sheet.
-/
module

public import FLTForHuman.AlgebraicCurve.CellDissection.ScaleData
public import FLTForHuman.AlgebraicCurve.IsCurveOver.ConstantFieldDescent
public import FLTForHuman.AlgebraicCurve.IsCurveOver.BaseChangeCorrespondence
public import FLTForHuman.AlgebraicCurve.ResidueTheorem.KFamily
public import FLTForHuman.AlgebraicCurve.Place.RestrictAlongContinuity
public import FLTForHuman.Topology.Covering.Sheet
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open scoped Manifold ContDiff Topology Real
open Filter MeasureTheory Set Complex AlgebraicCurve

namespace RiemannSurface

/-! ## Sheets over a ball for one coordinate -/

private lemma exists_sheetFam_on_ball
    {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)]
    (x : F) (hx : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F]
    (n : ℕ) (hn : 0 < n) {t : ℂ}
    (hcard_t : {w : Place ℂ F | x ∈ w.toValuationSubring ∧ Place.evalAt w x = t}.ncard = n)
    {U : Set ℂ} (htU : t ∈ U) (_hUopen : IsOpen U)
    (hfU : IsOpen ((fun P : {P : Place ℂ F // x ∈ P.toValuationSubring} =>
        Place.evalAt P.1 x) ⁻¹' U))
    {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (H : (fun P : {P : Place ℂ F // x ∈ P.toValuationSubring} =>
        Place.evalAt P.1 x) ⁻¹' U ≃ₜ U × I)
    (hH : ∀ e, (H e).1.1 = Place.evalAt e.1.1 x)
    {V : Set ℂ} (hVopen : IsOpen V) (hVU : V ⊆ U) (htV : t ∈ V) :
    ∃ ζ : Fin n → OpenPartialHomeomorph (Place ℂ F) ℂ,
      ScaleData.IsSheetFam x V ζ := by
  classical
  have hx0 : x ≠ 0 := by
    intro h0
    exact hx (h0 ▸ isAlgebraic_zero)
  have hopen : IsOpen {P : Place ℂ F | x ∈ P.toValuationSubring} :=
    AlgebraicCurve.Place.isOpen_setOf_mem_toValuationSubring hx0
  let f : {P : Place ℂ F // x ∈ P.toValuationSubring} → ℂ :=
    fun P => Place.evalAt P.1 x
  have hfibne : ({w : Place ℂ F | x ∈ w.toValuationSubring ∧
      Place.evalAt w x = t}).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hcard_t]
    exact hn.ne'
  obtain ⟨P₁, hP₁x, hP₁t⟩ := hfibne
  haveI : Nonempty {P : Place ℂ F // x ∈ P.toValuationSubring} := ⟨⟨P₁, hP₁x⟩⟩
  haveI : Nonempty (f ⁻¹' U) :=
    ⟨⟨⟨P₁, hP₁x⟩, by show Place.evalAt P₁ x ∈ U; rw [hP₁t]; exact htU⟩⟩
  have hpre : IsOpen (f ⁻¹' U) := hfU
  obtain ⟨ζ', h1, h2, h3, h4, h5⟩ := SheetDecomposition.sheet_decomposition
    (f := f) (hpre := hpre) (H := H) (hH := hH) (hV := hVopen) (hVU := hVU)
  obtain ⟨ζ, hζ⟩ := ScaleData.exists_sheetFam_of_subtype (x := x) hopen ζ' h1
    (fun i e he => (h2 i e he).2) h4 (fun e he => h5 e (hVU he) he)
  exact ScaleData.IsSheetFam.exists_fin hζ htV hn hcard_t

/-! ## Unramified points over a covering value -/

lemma ord_sub_eq_one_of_ncard
    {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    {x : F} (hx : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F]
    {t : ℂ}
    (hcard_t : {w : Place ℂ F | x ∈ w.toValuationSubring ∧ Place.evalAt w x = t}.ncard =
      Module.finrank (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    {P : Place ℂ F} (hPx : x ∈ P.toValuationSubring) (hPt : Place.evalAt P x = t) :
    P.ord (x - algebraMap ℂ F t) = 1 := by
  classical
  let S : Set (Place ℂ F) := {w | x ∈ w.toValuationSubring ∧ Place.evalAt w x = t}
  have hfin : S.Finite := by
    apply Set.finite_of_ncard_pos
    rw [show S.ncard = Module.finrank (IntermediateField.adjoin ℂ ({x} : Set F)) F from hcard_t]
    exact Module.finrank_pos
  let s : Finset (Place ℂ F) := hfin.toFinset
  have hs : ∀ w, w ∈ s ↔ x ∈ w.toValuationSubring ∧ Place.evalAt w x = t := by
    intro w
    simp [s, S]
  have hsum := (AlgebraicCurve.Place.sum_fiber_ord_eq_finrank (F := F) hx).1 t s hs
  have hcard_s : s.card = Module.finrank (IntermediateField.adjoin ℂ ({x} : Set F)) F := by
    rw [← Set.ncard_eq_toFinset_card S hfin]
    exact hcard_t
  let f : Place ℂ F → ℕ := fun w => (w.ord (x - algebraMap ℂ F t)).toNat
  have hfpos : ∀ w ∈ s, 1 ≤ f w := by
    intro w hw
    obtain ⟨hwx, hwt⟩ := (hs w).mp hw
    have hne : x - algebraMap ℂ F t ≠ 0 := by
      intro h0
      have hxval : x = algebraMap ℂ F t := sub_eq_zero.mp h0
      apply hx
      rw [hxval]
      exact isAlgebraic_algebraMap t
    have hmem : x - algebraMap ℂ F t ∈ w.toValuationSubring :=
      sub_mem hwx (w.algebraMap_mem' t)
    have hev : w.evalAt (x - algebraMap ℂ F t) = 0 := by
      rw [Place.evalAt_sub_algebraMap w (Place.isRational_of_isCurveOver w) hwx t, hwt,
        sub_self]
    have hordpos : 0 < w.ord (x - algebraMap ℂ F t) :=
      Place.ord_pos_of_evalAt_eq_zero w (Place.isRational_of_isCurveOver w) hne hmem hev
    have : 0 < (w.ord (x - algebraMap ℂ F t)).toNat := by omega
    exact this
  let g : Place ℂ F → ℤ := fun w => (f w : ℤ) - 1
  have hg_nonneg : ∀ w ∈ s, 0 ≤ g w := by
    intro w hw
    have := hfpos w hw
    dsimp [g]
    omega
  have hgsum : ∑ w ∈ s, g w = 0 := by
    have hsumZ : ∑ w ∈ s, (f w : ℤ) = (s.card : ℤ) := by
      have h1 : ((∑ w ∈ s, f w : ℕ) : ℤ) = ∑ w ∈ s, (f w : ℤ) :=
        Nat.cast_sum s f
      rw [← h1, hsum, hcard_s]
    have hsub : ∑ w ∈ s, g w = (∑ w ∈ s, (f w : ℤ)) - ∑ w ∈ s, (1 : ℤ) := by
      have hfun : g = fun w => (f w : ℤ) - (1 : ℤ) := rfl
      rw [hfun, Finset.sum_sub_distrib]
    rw [hsub, hsumZ]
    simp
  have hall : ∀ w ∈ s, g w = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hg_nonneg).mp hgsum
  have hf1 : f P = 1 := by
    have hPmem : P ∈ s := (hs P).mpr ⟨hPx, hPt⟩
    have hgP := hall P hPmem
    dsimp [g] at hgP
    have hpos := hfpos P hPmem
    omega
  have hord_nonneg : 0 ≤ P.ord (x - algebraMap ℂ F t) := by
    have hne : x - algebraMap ℂ F t ≠ 0 := by
      intro h0
      have hxval : x = algebraMap ℂ F t := sub_eq_zero.mp h0
      apply hx
      rw [hxval]
      exact isAlgebraic_algebraMap t
    have hmem : x - algebraMap ℂ F t ∈ P.toValuationSubring :=
      sub_mem hPx (P.algebraMap_mem' t)
    have hev : P.evalAt (x - algebraMap ℂ F t) = 0 := by
      rw [Place.evalAt_sub_algebraMap P (Place.isRational_of_isCurveOver P) hPx t, hPt,
        sub_self]
    exact (Place.ord_pos_of_evalAt_eq_zero P (Place.isRational_of_isCurveOver P) hne hmem
      hev).le
  have hcast : ((f P : ℕ) : ℤ) = P.ord (x - algebraMap ℂ F t) :=
    Int.toNat_of_nonneg hord_nonneg
  rw [← hcast, hf1]
  simp

/-! ## Local sheet trivialization for a finite morphism -/

/-- **Local sheets for a finite separable morphism.**  Away from a finite branch-value
set, a ball in the coordinate plane carries `n` sheets for `x` on `F` and `m` sheets for
`φ x` on `F'`, and `Place.restrictAlong φ` maps each `F'`-sheet biholomorphically onto
an `F`-sheet, with `finrankAlong ℂ φ` sheets above every base sheet. -/
theorem exists_local_sheet_trivialization
    {F F' : Type}
    [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [Field F'] [Algebra ℂ F'] [IsCurveOver ℂ F'] [Algebra.EssFiniteType ℂ F']
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [T2Space (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
    [CompactSpace (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    [TopologicalSpace (Place ℂ F')] [ChartedSpace ℂ (Place ℂ F')]
    [T2Space (Place ℂ F')] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F')]
    [CompactSpace (Place ℂ F')] [ConnectedSpace (Place ℂ F')]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (hF' : ∀ f : F', f ≠ 0 → ∀ v : Place ℂ F',
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong ℂ φ) (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    {x : F} (hx : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] :
    ∃ (B : Finset ℂ) (n m : ℕ),
      0 < n ∧ 0 < m ∧
      n = Module.finrank (IntermediateField.adjoin ℂ ({x} : Set F)) F ∧
      m = Module.finrank (IntermediateField.adjoin ℂ ({φ x} : Set F')) F' ∧
      (∀ t : ℂ, t ∉ B → ∃ r > 0,
        Metric.ball t r ⊆ (↑B : Set ℂ)ᶜ ∧
        ∃ (ζ : Fin n → OpenPartialHomeomorph (Place ℂ F) ℂ)
          (η : Fin m → OpenPartialHomeomorph (Place ℂ F') ℂ)
          (rel : Fin m → Fin n),
          ScaleData.IsSheetFam x (Metric.ball t r) ζ ∧
          ScaleData.IsSheetFam (φ x) (Metric.ball t r) η ∧
          (∀ j W, W ∈ (η j).source →
            W.restrictAlong φ hφ ∈ (ζ (rel j)).source ∧
            (ζ (rel j)) (W.restrictAlong φ hφ) = (η j) W) ∧
          (∀ i : Fin n, Nat.card {j : Fin m | rel j = i} = finrankAlong ℂ φ) ∧
          (∀ z ∈ Metric.ball t r, ∀ P : Place ℂ F, x ∈ P.toValuationSubring →
            Place.evalAt P x = z → P.ord (x - algebraMap ℂ F z) = 1) ∧
          (∀ z ∈ Metric.ball t r, ∀ W : Place ℂ F',
            φ x ∈ W.toValuationSubring → Place.evalAt W (φ x) = z →
              W.ord (φ x - algebraMap ℂ F' z) = 1)) := by
  classical
  have htrφx : Transcendental ℂ (φ x) := by
    rintro ⟨p, hp0, hp⟩
    refine hx ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_algHom_apply] at hp
    exact (map_eq_zero_iff φ (RingHom.injective (φ : F →+* F'))).mp hp
  haveI hfd' : FiniteDimensional (IntermediateField.adjoin ℂ ({φ x} : Set F')) F' :=
    AlgebraicCurve.ConstantFieldDescent.finiteDimensional_adjoin_map (k := ℂ) (x := x)
      (by infer_instance : FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F) φ hfin
  let n := Module.finrank (IntermediateField.adjoin ℂ ({x} : Set F)) F
  let m := Module.finrank (IntermediateField.adjoin ℂ ({φ x} : Set F')) F'
  have hn : 0 < n := Module.finrank_pos
  have hm : 0 < m := Module.finrank_pos
  obtain ⟨B₁, hcov₁, hcard₁⟩ :=
    AlgebraicCurve.isCoveringMapOn_evalAt F hF x hx
  obtain ⟨B₂, hcov₂, hcard₂⟩ :=
    AlgebraicCurve.isCoveringMapOn_evalAt F' hF' (φ x) htrφx
  have hcard₁set : ∀ t : ℂ, t ∉ B₁ →
      {w : Place ℂ F | x ∈ w.toValuationSubring ∧ Place.evalAt w x = t}.ncard = n := by
    intro t ht
    have h := hcard₁ t ht
    have h' : Nat.card {P : Place ℂ F // x ∈ P.toValuationSubring ∧ Place.evalAt P x = t} =
        {w : Place ℂ F | x ∈ w.toValuationSubring ∧ Place.evalAt w x = t}.ncard :=
      Nat.card_coe_set_eq _
    rw [← h']
    simpa [n] using h
  have hcard₂set : ∀ t : ℂ, t ∉ B₂ →
      {w : Place ℂ F' | φ x ∈ w.toValuationSubring ∧
        Place.evalAt w (φ x) = t}.ncard = m := by
    intro t ht
    have h := hcard₂ t ht
    have h' : Nat.card {P : Place ℂ F' // φ x ∈ P.toValuationSubring ∧
        Place.evalAt P (φ x) = t} =
        {w : Place ℂ F' | φ x ∈ w.toValuationSubring ∧
          Place.evalAt w (φ x) = t}.ncard := Nat.card_coe_set_eq _
    rw [← h']
    simpa [m] using h
  refine ⟨B₁ ∪ B₂, n, m, hn, hm, rfl, rfl, ?_⟩
  intro t htB
  have ht₁ : t ∉ B₁ := fun h => htB (Finset.mem_union_left _ h)
  have ht₂ : t ∉ B₂ := fun h => htB (Finset.mem_union_right _ h)
  obtain ⟨hdisc₁, U₁, htU₁, hU₁, hfU₁, H₁, hH₁⟩ := hcov₁ t ht₁
  obtain ⟨hdisc₂, U₂, htU₂, hU₂, hfU₂, H₂, hH₂⟩ := hcov₂ t ht₂
  have hopenB : IsOpen ((↑(B₁ ∪ B₂) : Set ℂ)ᶜ) :=
    (B₁ ∪ B₂).finite_toSet.isClosed.isOpen_compl
  have hopen : IsOpen (U₁ ∩ U₂ ∩ (↑(B₁ ∪ B₂) : Set ℂ)ᶜ) :=
    (hU₁.inter hU₂).inter hopenB
  have htmem : t ∈ U₁ ∩ U₂ ∩ (↑(B₁ ∪ B₂) : Set ℂ)ᶜ :=
    ⟨⟨htU₁, htU₂⟩, by simpa using htB⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen t htmem
  let V : Set ℂ := Metric.ball t r
  have hVopen : IsOpen V := Metric.isOpen_ball
  have htV : t ∈ V := Metric.mem_ball_self hr
  have hVU₁ : V ⊆ U₁ := fun z hz => (hball hz).1.1
  have hVU₂ : V ⊆ U₂ := fun z hz => (hball hz).1.2
  have hVbad : V ⊆ (↑(B₁ ∪ B₂) : Set ℂ)ᶜ := fun z hz => (hball hz).2
  obtain ⟨ζ, hζ⟩ := exists_sheetFam_on_ball (F := F) (x := x) hx n hn
    (hcard₁set t ht₁) htU₁ hU₁ hfU₁ H₁ hH₁ hVopen hVU₁ htV
  obtain ⟨η, hη⟩ := exists_sheetFam_on_ball (F := F') (x := φ x) htrφx m hm
    (hcard₂set t ht₂) htU₂ hU₂ hfU₂ H₂ hH₂ hVopen hVU₂ htV
  rcases hζ with ⟨hζtarg, hζsrc, hζdisj, hζcov⟩
  rcases hη with ⟨hηtarg, hηsrc, hηdisj, hηcov⟩
  -- Unramified orders at all places over the ball.
  have hordF_all : ∀ z ∈ V, ∀ P : Place ℂ F, x ∈ P.toValuationSubring →
      Place.evalAt P x = z → P.ord (x - algebraMap ℂ F z) = 1 := by
    intro z hz P hPx hPz
    have hzB : z ∉ B₁ := by
      intro h
      exact (hVbad hz) (Finset.mem_coe.mpr (Finset.mem_union_left B₂ h))
    exact ord_sub_eq_one_of_ncard (x := x) hx (hcard₁set z hzB) hPx hPz
  have hordF'_all : ∀ z ∈ V, ∀ W : Place ℂ F',
      φ x ∈ W.toValuationSubring → Place.evalAt W (φ x) = z →
        W.ord (φ x - algebraMap ℂ F' z) = 1 := by
    intro z hz W hWx hWz
    have hzB : z ∉ B₂ := by
      intro h
      exact (hVbad hz) (Finset.mem_coe.mpr (Finset.mem_union_right B₁ h))
    exact ord_sub_eq_one_of_ncard (F := F') (x := φ x) htrφx
      (hcard₂set z hzB) hWx hWz
  have hordF : ∀ {P : Place ℂ F}, x ∈ P.toValuationSubring →
      Place.evalAt P x = t → P.ord (x - algebraMap ℂ F t) = 1 :=
    fun hPx hPt => hordF_all t htV _ hPx hPt
  have hordF' : ∀ {W : Place ℂ F'}, φ x ∈ W.toValuationSubring →
      Place.evalAt W (φ x) = t → W.ord (φ x - algebraMap ℂ F' t) = 1 :=
    fun hWx hWt => hordF'_all t htV _ hWx hWt
  -- Index function on each `F'` sheet.
  let idx : ∀ (j : Fin m) (W : Place ℂ F'), W ∈ (η j).source → Fin n := fun j W hW =>
    Classical.choose (hζcov (W.restrictAlong φ hφ) (by
      rw [Place.mem_restrictAlong_iff]
      exact (hηsrc j W hW).1)
      (by
        rw [ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
          (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) x]
        rw [← (hηsrc j W hW).2]
        have hmem : (η j) W ∈ (η j).target := (η j).map_source hW
        simpa [hηtarg j] using hmem))
  have hidx_mem : ∀ (j : Fin m) (W : Place ℂ F'), ∀ hW : W ∈ (η j).source,
      W.restrictAlong φ hφ ∈ (ζ (idx j W hW)).source := by
    intro j W hW
    exact Classical.choose_spec (hζcov (W.restrictAlong φ hφ) (by
      rw [Place.mem_restrictAlong_iff]
      exact (hηsrc j W hW).1)
      (by
        rw [ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
          (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) x]
        rw [← (hηsrc j W hW).2]
        have hmem : (η j) W ∈ (η j).target := (η j).map_source hW
        simpa [hηtarg j] using hmem))
  have hidx_unique : ∀ (j : Fin m) (W : Place ℂ F'), ∀ hW : W ∈ (η j).source,
      ∀ i : Fin n, W.restrictAlong φ hφ ∈ (ζ i).source → i = idx j W hW := by
    intro j W hW i hi
    by_contra hne
    exact Set.disjoint_left.mp (hζdisj hne) hi (hidx_mem j W hW)
  -- Preconnectedness of a sheet source over a ball.
  have hsheet_pre : ∀ j : Fin m, IsPreconnected (η j).source := by
    intro j
    have hVtgt : V ⊆ (η j).target := by rw [hηtarg j]
    have himg : (η j).symm '' V = (η j).source := by
      rw [← hηtarg j]
      exact (η j).symm_image_target_eq_source
    rw [← himg]
    exact IsPreconnected.image (Metric.isPreconnected_ball (x := t) (r := r)) (η j).symm
      ((η j).continuousOn_symm.mono hVtgt)
  -- Constant sheet index on each connected sheet.
  have hidx_const : ∀ (j : Fin m) (W : Place ℂ F') (hW : W ∈ (η j).source),
      idx j W hW = idx j ((η j).symm t) ((η j).map_target (by rw [hηtarg j]; exact htV)) := by
    intro j W hW
    let W₀ := (η j).symm t
    have hW₀ : W₀ ∈ (η j).source := (η j).map_target (by rw [hηtarg j]; exact htV)
    let i₀ := idx j W₀ hW₀
    -- Use the ambient open sets `ρ⁻¹' ζ i₀.source` and its complement in the sheet.
    let u : Set (Place ℂ F') := (fun W : Place ℂ F' => W.restrictAlong φ hφ) ⁻¹' (ζ i₀).source
    let v : Set (Place ℂ F') := (fun W : Place ℂ F' => W.restrictAlong φ hφ) ⁻¹'
      (⋃ i : Fin n, if i = i₀ then (∅ : Set (Place ℂ F)) else (ζ i).source)
    have hu : IsOpen u := by
      exact (ζ i₀).open_source.preimage
        (Place.continuous_restrictAlong F F' hF hF' φ hφ)
    have hv : IsOpen v := by
      refine ((isOpen_iUnion fun i => ?_).preimage
        (Place.continuous_restrictAlong F F' hF hF' φ hφ))
      by_cases hi : i = i₀
      · simp [hi]
      · simpa [hi] using (ζ i).open_source
    have huv : Disjoint u v := by
      rw [Set.disjoint_left]
      intro W hWu hWv
      rw [Set.mem_preimage] at hWu hWv
      rw [Set.mem_iUnion] at hWv
      obtain ⟨i, hi⟩ := hWv
      by_cases hii : i = i₀
      · simp [hii] at hi
      · have hne : i₀ ≠ i := fun h => hii h.symm
        simp [hii] at hi
        exact Set.disjoint_left.mp (hζdisj hne) hWu hi
    have hsub : (η j).source ⊆ u ∪ v := by
      intro W hW
      have hWbase := (hηsrc j W hW).2
      have hWx : x ∈ (W.restrictAlong φ hφ).toValuationSubring := by
        rw [Place.mem_restrictAlong_iff]
        exact (hηsrc j W hW).1
      have hWval : Place.evalAt (W.restrictAlong φ hφ) x ∈ V := by
        rw [ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
          (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) x]
        rw [← hWbase]
        have hmem : (η j) W ∈ (η j).target := (η j).map_source hW
        simpa [hηtarg j] using hmem
      obtain ⟨i, hi⟩ := hζcov (W.restrictAlong φ hφ) hWx hWval
      by_cases hii : i = i₀
      · left
        show W.restrictAlong φ hφ ∈ (ζ i₀).source
        simpa [hii] using hi
      · right
        show W.restrictAlong φ hφ ∈ ⋃ k : Fin n,
          if k = i₀ then (∅ : Set (Place ℂ F)) else (ζ k).source
        rw [Set.mem_iUnion]
        exact ⟨i, by simpa [hii] using hi⟩
    have hne_inter : ((η j).source ∩ u).Nonempty := by
      refine ⟨W₀, hW₀, ?_⟩
      show W₀.restrictAlong φ hφ ∈ (ζ i₀).source
      exact hidx_mem j W₀ hW₀
    have hsub_u : (η j).source ⊆ u :=
      (hsheet_pre j).subset_left_of_subset_union hu hv huv hsub hne_inter
    have hWmem : W.restrictAlong φ hφ ∈ (ζ i₀).source := hsub_u hW
    have := hidx_unique j W hW i₀ hWmem
    exact this.symm
  let rel : Fin m → Fin n := fun j => idx j ((η j).symm t)
    ((η j).map_target (by rw [hηtarg j]; exact htV))
  have hrel_spec : ∀ (j : Fin m) (W : Place ℂ F') (hW : W ∈ (η j).source),
      W.restrictAlong φ hφ ∈ (ζ (rel j)).source ∧
        (ζ (rel j)) (W.restrictAlong φ hφ) = (η j) W := by
    intro j W hW
    have hidxeq : idx j W hW = rel j := hidx_const j W hW
    constructor
    · have hmem := hidx_mem j W hW
      simpa [hidxeq] using hmem
    · have hmem := hidx_mem j W hW
      have hleft := (hζsrc (idx j W hW) _ hmem).2
      have hcoord : (ζ (idx j W hW)) (W.restrictAlong φ hφ) = (η j) W := by
        rw [hleft, ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
          (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) x,
          ← (hηsrc j W hW).2]
      simpa [hidxeq] using hcoord
  -- Cardinality of the sheets over a base sheet.
  have hfiber_card : ∀ i : Fin n, Nat.card {j : Fin m | rel j = i} = finrankAlong ℂ φ := by
    intro i
    let Pᵢ : Place ℂ F := (ζ i).symm t
    have hPᵢsrc : Pᵢ ∈ (ζ i).source := (ζ i).map_target (by rw [hζtarg i]; exact htV)
    have hPᵢx : x ∈ Pᵢ.toValuationSubring := (hζsrc i Pᵢ hPᵢsrc).1
    have hPᵢcoord : (ζ i) Pᵢ = t :=
      (ζ i).right_inv (by rw [hζtarg i]; exact htV)
    have hPᵢval : Place.evalAt Pᵢ x = t := by
      rw [← (hζsrc i Pᵢ hPᵢsrc).2]
      exact hPᵢcoord
    have hPᵢord : Pᵢ.ord (x - algebraMap ℂ F t) = 1 := hordF hPᵢx hPᵢval
    let Wj : Fin m → Place ℂ F' := fun j => (η j).symm t
    have hWj_src : ∀ j, Wj j ∈ (η j).source := fun j =>
      (η j).map_target (by rw [hηtarg j]; exact htV)
    have htoFib_rel : ∀ j : Fin m, rel j = i → (Wj j).restrictAlong φ hφ = Pᵢ := by
      intro j hrel
      have hmem := (hrel_spec j (Wj j) (hWj_src j)).1
      have hc := (hrel_spec j (Wj j) (hWj_src j)).2
      have hmem_i : (Wj j).restrictAlong φ hφ ∈ (ζ i).source := by
        simpa [hrel] using hmem
      have hc_i : (ζ i) ((Wj j).restrictAlong φ hφ) = t := by
        have hc' := hc
        simp only [hrel] at hc'
        rw [hc']
        show (η j) ((η j).symm t) = t
        exact (η j).right_inv (by rw [hηtarg j]; exact htV)
      exact (ζ i).injOn hmem_i hPᵢsrc (by rw [hc_i, hPᵢcoord])
    let toFib : {j : Fin m // rel j = i} →
        {W : Place ℂ F' // W.restrictAlong φ hφ = Pᵢ} :=
      fun j => ⟨Wj j.1, htoFib_rel j.1 j.2⟩
    have hbij : Function.Bijective toFib := by
      constructor
      · intro a b hab
        apply Subtype.ext
        have hpoint : Wj a.1 = Wj b.1 := congrArg Subtype.val hab
        by_contra hne
        exact Set.disjoint_left.mp (hηdisj hne) (hWj_src a.1) (by rw [hpoint]; exact hWj_src b.1)
      · intro W
        have hWbase : Place.evalAt W.1 (φ x) = t := by
          have h := ContinuousRestrictProof.evalAt_restrictAlong φ hφ W.1
            (Place.isRational_of_isCurveOver W.1) (Place.isRational_of_isCurveOver _) x
          rw [W.2, hPᵢval] at h
          exact h.symm
        have hWxmem : φ x ∈ W.1.toValuationSubring := by
          rw [← Place.mem_restrictAlong_iff φ hφ W.1 x, W.2]
          exact hPᵢx
        have hWval : Place.evalAt W.1 (φ x) ∈ V := by
          rw [hWbase]
          exact htV
        obtain ⟨j, hjmem⟩ := hηcov W.1 hWxmem hWval
        have hrelj : rel j = i := by
          have hP := (hrel_spec j W.1 hjmem).1
          have hc := (hrel_spec j W.1 hjmem).2
          rw [W.2] at hP hc
          have hcoord : (ζ (rel j)) Pᵢ = t := by
            rw [hc]
            have h2 := (hηsrc j W.1 hjmem).2
            rw [hWbase] at h2
            exact h2
          by_contra hne
          exact Set.disjoint_left.mp (hζdisj hne) hP hPᵢsrc
        refine ⟨⟨j, hrelj⟩, ?_⟩
        apply Subtype.ext
        have hWt : (η j) W.1 = t := by
          have h2 := (hηsrc j W.1 hjmem).2
          rw [hWbase] at h2
          exact h2
        have hWjeq : (η j) (Wj j) = t := by
          show (η j) ((η j).symm t) = t
          exact (η j).right_inv (by rw [hηtarg j]; exact htV)
        have hinj : (η j) W.1 = (η j) (Wj j) := hWt.trans hWjeq.symm
        exact ((η j).injOn hjmem (hWj_src j) hinj).symm
    have hcard_sub : Nat.card {j : Fin m // rel j = i} =
        Nat.card {W : Place ℂ F' // W.restrictAlong φ hφ = Pᵢ} :=
      Nat.card_eq_of_bijective toFib hbij
    have hcard_fib : Nat.card {W : Place ℂ F' // W.restrictAlong φ hφ = Pᵢ} =
        (Place.fiberAlong φ hφ Pᵢ).card := by
      have hcard_eq : Nat.card {W : Place ℂ F' // W.restrictAlong φ hφ = Pᵢ} =
          {W : Place ℂ F' | W.restrictAlong φ hφ = Pᵢ}.ncard :=
        Nat.card_coe_set_eq _
      rw [hcard_eq]
      have hset : {W : Place ℂ F' | W.restrictAlong φ hφ = Pᵢ} =
          ((Place.fiberAlong φ hφ Pᵢ : Finset (Place ℂ F')) : Set (Place ℂ F')) := by
        ext W
        simp [Place.mem_fiberAlong]
      rw [hset, Set.ncard_coe_finset]
    have hfib_card : (Place.fiberAlong φ hφ Pᵢ).card = finrankAlong ℂ φ := by
      have hsum := AlgebraicCurve.Place.sum_ramificationIndexAlong_mul_inertiaDegAlong
        (K := ℂ) φ hφ hfin hsep Pᵢ
      have hterm : ∀ W ∈ Place.fiberAlong φ hφ Pᵢ,
          (W.ramificationIndexAlong φ : ℤ) * (W.inertiaDegAlong φ hφ : ℤ) = 1 := by
        intro W hW
        have hWrest : W.restrictAlong φ hφ = Pᵢ := (Place.mem_fiberAlong.mp hW)
        have hWsub : φ x ∈ W.toValuationSubring :=
          (Place.mem_restrictAlong_iff φ hφ W x).mp (by rwa [hWrest])
        have hWval : Place.evalAt W (φ x) = t := by
          rw [← ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
            (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) x,
            hWrest, hPᵢval]
        have hordWφ : W.ord (φ x - algebraMap ℂ F' t) = 1 := hordF' hWsub hWval
        have hordrel := Place.ord_restrictAlong φ hφ W (x - algebraMap ℂ F t)
        have hleft : φ (x - algebraMap ℂ F t) = φ x - algebraMap ℂ F' t := by simp
        rw [hleft] at hordrel
        rw [hordWφ, hWrest, hPᵢord, mul_one] at hordrel
        have hramZ : (W.ramificationIndexAlong φ : ℤ) = 1 := hordrel.symm
        have hram : W.ramificationIndexAlong φ = 1 := by exact_mod_cast hramZ
        have hinert : W.inertiaDegAlong φ hφ = 1 :=
          AlgebraicCurve.BaseChangeCorrespondence.inertiaDegAlong_eq_one φ hφ W
        simp [hram, hinert]
      rw [Finset.sum_congr rfl hterm] at hsum
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
      exact_mod_cast hsum
    exact hcard_sub.trans (hcard_fib.trans hfib_card)
  exact ⟨r, hr, hVbad, ζ, η, rel, ⟨hζtarg, hζsrc, hζdisj, hζcov⟩,
    ⟨hηtarg, hηsrc, hηdisj, hηcov⟩, hrel_spec, hfiber_card, hordF_all, hordF'_all⟩

open scoped Classical in
/-- **Fibre-sheet bijection for a matched sheet family.**  Over a base sheet `ζ i` and a
point `z` in the common disk, the fibre of `Place.restrictAlong φ` over `(ζ i)⁻¹ z` is
exactly the finite set of matched upper sheets `{j // rel j = i}` evaluated at `z`. -/
theorem sheet_fiberAlong_eq_image
    {F F' : Type}
    [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [Field F'] [Algebra ℂ F'] [IsCurveOver ℂ F']
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [TopologicalSpace (Place ℂ F')] [ChartedSpace ℂ (Place ℂ F')]
    (φ : F →ₐ[ℂ] F') (hφ : φ.toRingHom.IsIntegral)
    {x : F} {V : Set ℂ} {n m : ℕ}
    {ζ : Fin n → OpenPartialHomeomorph (Place ℂ F) ℂ}
    (hζ : ScaleData.IsSheetFam x V ζ)
    {η : Fin m → OpenPartialHomeomorph (Place ℂ F') ℂ}
    (hη : ScaleData.IsSheetFam (φ x) V η)
    (rel : Fin m → Fin n)
    (hrel : ∀ (j : Fin m) (W : Place ℂ F'), W ∈ (η j).source →
      W.restrictAlong φ hφ ∈ (ζ (rel j)).source ∧
        (ζ (rel j)) (W.restrictAlong φ hφ) = (η j) W)
    {i : Fin n} {z : ℂ} (hz : z ∈ V) :
    Place.fiberAlong φ hφ ((ζ i).symm z) =
      Finset.univ.image
        (fun j : {j : Fin m // rel j = i} => (η j.1).symm z) := by
  classical
  rcases hζ with ⟨hζtarg, hζsrc, hζdisj, hζcov⟩
  rcases hη with ⟨hηtarg, hηsrc, hηdisj, hηcov⟩
  let P : Place ℂ F := (ζ i).symm z
  have hzζ : z ∈ (ζ i).target := by simpa [hζtarg i] using hz
  have hPζ : P ∈ (ζ i).source := (ζ i).map_target hzζ
  have hζP : (ζ i) P = z := (ζ i).right_inv hzζ
  have hPx : x ∈ P.toValuationSubring := (hζsrc i P hPζ).1
  have hPval : Place.evalAt P x = z := by
    rw [← hζP]
    exact (hζsrc i P hPζ).2.symm
  apply Finset.ext
  intro W
  rw [Place.mem_fiberAlong, Finset.mem_image]
  constructor
  · intro hWrest
    have hWbase : Place.evalAt W (φ x) = z := by
      have hval := ContinuousRestrictProof.evalAt_restrictAlong φ hφ W
        (Place.isRational_of_isCurveOver W) (Place.isRational_of_isCurveOver _) x
      rw [hWrest, hPval] at hval
      exact hval.symm
    have hWxmem : φ x ∈ W.toValuationSubring := by
      rw [← Place.mem_restrictAlong_iff φ hφ W x, hWrest]
      exact hPx
    have hWvalV : Place.evalAt W (φ x) ∈ V := by rw [hWbase]; exact hz
    obtain ⟨j, hj⟩ := hηcov W hWxmem hWvalV
    have hrelj : rel j = i := by
      by_contra hne
      have hPmem : P ∈ (ζ (rel j)).source := by
        change (ζ i).symm z ∈ (ζ (rel j)).source
        rw [← hWrest]
        exact (hrel j W hj).1
      exact Set.disjoint_left.mp (hζdisj hne) hPmem hPζ
    refine ⟨⟨j, hrelj⟩, Finset.mem_univ _, ?_⟩
    have heq : W = (η j).symm z := by
      apply (η j).injOn hj ((η j).map_target (by simpa [hηtarg j] using hz))
      rw [(hηsrc j W hj).2, hWbase]
      exact ((η j).right_inv (by simpa [hηtarg j] using hz)).symm
    exact heq.symm
  · rintro ⟨j, -, rfl⟩
    show ((η j.1).symm z).restrictAlong φ hφ = P
    have hWs : (η j.1).symm z ∈ (η j.1).source :=
      (η j.1).map_target (by simpa [hηtarg j.1] using hz)
    have hmem := (hrel j.1 _ hWs).1
    have hcoord := (hrel j.1 _ hWs).2
    have hcoord' : (ζ (rel j.1)) (((η j.1).symm z).restrictAlong φ hφ) = z := by
      rw [hcoord]
      exact (η j.1).right_inv (by simpa [hηtarg j.1] using hz)
    have hcoord_i : (ζ i) (((η j.1).symm z).restrictAlong φ hφ) = z := by
      simpa [j.2] using hcoord'
    apply (ζ i).injOn ?_ hPζ ?_
    · simpa [j.2] using hmem
    · rw [hcoord_i, hζP]


end RiemannSurface
