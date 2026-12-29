/-
# W5 — the bridge between the two Abel–Jacobi instances

The cusp forms of `Γ_H(M)` are the first-kind differentials of `X_H(M)`, so the modular period lattice
`Λ_H` and the curve's `periodLattice` are two presentations of one object, and the two Abel–Jacobi maps
agree up to a period. The interface states this as one hypothesis, `SegmentCompatible` on a differential
dictionary `Φ : S₂(Γ_H) ≃ H⁰(X_H, Ω¹)`, and two rows: the existence of a segment-compatible dictionary
(row 26) and the resulting map-level identity (row 27, `abelJacobi_mapDomain_eq`).

The hypothesis splits into two properties of the dictionary, and `segmentCompatible_iff` proves the split
exact: an arbitrary path between two places is a chosen path composed with a loop, so a point-level segment
comparison (`ChosenPathComparison`) together with the membership of the loop periods in `Λ_H`
(`LoopPeriods`) is `SegmentCompatible`. The loop half does not depend on the base point
(`loopPeriods_any_base`), so `Φ^*` carries the curve's period lattice into `Λ_H`
(`map_periodLattice_le`); the reverse inclusion is the exact projected-segment identity
`SegmentPathsProjected`, and `latticeIdentified_iff` says that is exactly what remains of the lattice
clause of row 26.

**Status: retired as a live consumer route (2026-12-07), but the comparison is now closed.**
Nothing in the port, and nothing in `FLTForHuman/`, depends on this module. The modular mouth is proved
without it (`ModularCurve/Period/AbelJacobiMap.lean`), and the D–S rows that consume the modular interface
read it through `periodLatticeOf` / `periodAlongOf` directly rather than by identifying the two lattices;
the plan is `topics/deligneSerre/PLAN-consumers-clearance.md`. The mathematics — the dictionary, its
segment compatibility, and the lattice comparison — is kept because a future consumer of both spellings
may want the definitions.

The two inputs of `ExactBridge` are now supplied unconditionally for the period-normalized dictionary:
`exactBridge_periodDictionary` and `latticeIdentified_periodDictionary` below prove them using the
lattice comparison in `PeriodLatticeComparison.lean` and the projected-segment identity from
`PeriodDictionary.lean`. The old false chart predicates (`ChartsReadSegments`,
`ReadDifferentialNormalized`) have been removed; the corrected hypotheses live in `PeriodDictionary` as
`PtChartedHolomorphic` and `PtPullbackCompatible`, and `segmentPathsProjected_of_chartedPullback` below
is the replacement reduction.
-/
module

public import Reserve.AbelJacobi.Uniformization
public import FLTForHuman.ModularCurve.Period.PeriodLatticeComparison

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve Filter
open scoped Manifold ContDiff MatrixGroups ModularForm Topology TensorProduct

namespace AbelJacobi

section Vocabulary

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The complex-place dictionary of `X_H(M)`. -/
abbrev Dict :=
  ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
    (ModularCurve.xHFunctionField M H)

/-- The differential dictionary: the weight-two cusp forms of `Γ_H(M)`, read as the first-kind
differentials of `X_H(M)`. -/
abbrev DictEquiv := SH M H ≃ₗ[ℂ] FirstKind (XH M H)

/-- The segment period functional `∫_I^τ`. -/
abbrev segAt (τ : UpperHalfPlane) : Module.Dual ℂ (SH M H) :=
  ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ

end Vocabulary

section PeriodCalculus

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

end PeriodCalculus

section Bridge

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) [IsFunctionField ℂ (XH M H)]

private def ajPath (P Q : Place ℂ (XH M H)) : Path P Q := Classical.choice (Place.nonempty_path P Q)

/-- The point-level half of the segment comparison: the curve's Abel–Jacobi point of the place over `τ`,
integrated along the chosen path from the place over `I`, is the segment functional modulo a period. This
is the form in which the derivative dictionary at `pt τ` delivers the comparison. -/
def ChosenPathComparison (D : Dict M H) (Φ : DictEquiv M H) : Prop :=
  ∀ τ : UpperHalfPlane, ∃ l ∈ ΛH M H, ∀ f : SH M H,
    abelJacobiPoint (D.pt UpperHalfPlane.I) (D.pt τ) (Φ f) = segAt M H τ f + l f

/-- The loop half of the segment comparison: the periods of the dictionary along loops at `pt τ` are
lattice elements. An arbitrary path differs from the chosen one by a loop, so this is exactly the
content of the primitive comparison. -/
def LoopPeriods (D : Dict M H) (Φ : DictEquiv M H) : Prop :=
  ∀ (τ : UpperHalfPlane) (γ : Path (D.pt τ) (D.pt τ)),
    Φ.dualMap (periodAlong γ) ∈ ΛH M H

/-- The dictionary carries the curve's period lattice onto `Λ_H`. -/
def LatticeIdentified (Φ : DictEquiv M H) : Prop :=
  Submodule.map (Φ.dualMap.toLinearMap.restrictScalars ℤ) (periodLattice (XH M H)) = ΛH M H

private theorem chosenPathComparison_of_segmentCompatible (D : Dict M H) (Φ : DictEquiv M H)
    (hΦ : SegmentCompatible Φ D) : ChosenPathComparison M H D Φ := by
  intro τ
  obtain ⟨l, hl, h⟩ := hΦ UpperHalfPlane.I τ (ajPath M H (D.pt UpperHalfPlane.I) (D.pt τ))
  exact ⟨l, hl, h⟩

private theorem loopPeriods_of_segmentCompatible (D : Dict M H) (Φ : DictEquiv M H)
    (hΦ : SegmentCompatible Φ D) : LoopPeriods M H D Φ := by
  intro τ γ
  obtain ⟨l, hl, h⟩ := hΦ τ τ γ
  have hl' : Φ.dualMap (periodAlong γ) = l := by
    ext f
    show periodAlong γ (Φ f) = l f
    rw [periodAlong_apply, h f,
      ModularCurve.periodAlongOf_self (CohCarrier.GammaH M H), zero_add]
  rw [hl']
  exact hl

private theorem segmentCompatible_of_packages (D : Dict M H) (Φ : DictEquiv M H)
    (hch : ChosenPathComparison M H D Φ) (hloop : LoopPeriods M H D Φ) :
    SegmentCompatible Φ D := by
  intro τ₀ τ₁ γ
  obtain ⟨l₀, hl₀, h₀⟩ := hch τ₀
  obtain ⟨l₁, hl₁, h₁⟩ := hch τ₁
  let c₀ : Path (D.pt UpperHalfPlane.I) (D.pt τ₀) := ajPath M H (D.pt UpperHalfPlane.I) (D.pt τ₀)
  let c₁ : Path (D.pt UpperHalfPlane.I) (D.pt τ₁) := ajPath M H (D.pt UpperHalfPlane.I) (D.pt τ₁)
  let b : Path (D.pt τ₀) (D.pt τ₁) := c₀.symm.trans c₁
  let L : Path (D.pt τ₀) (D.pt τ₀) := b.trans γ.symm
  refine ⟨-l₀ + l₁ - Φ.dualMap (periodAlong L), ?_, ?_⟩
  · exact sub_mem (add_mem (neg_mem hl₀) hl₁) (hloop τ₀ L)
  · intro f
    have reg : ∀ (P Q : Place ℂ (XH M H)) (δ : Path P Q) (t : unitInterval),
        0 ≤ (δ t).ordDifferential (Φ f : Ω[(XH M H)⁄ℂ]) := fun P Q δ t =>
      ordDifferential_nonneg_of_mem_regularDifferentials (Φ f).2 (δ t)
    have hbI : pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) b =
        -pathIntegral (Φ f) c₀ + pathIntegral (Φ f) c₁ := by
      have htr := pathIntegral_trans (Φ f : Ω[(XH M H)⁄ℂ]) c₀.symm c₁
        (reg _ _ c₀.symm) (reg _ _ c₁)
      have hsym := CellPeriods.pathIntegral_symm (Φ f : Ω[(XH M H)⁄ℂ]) c₀
      show pathIntegral (Φ f) b = _
      rw [show b = c₀.symm.trans c₁ from rfl, htr, hsym]
    have hLI : pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) L =
        pathIntegral (Φ f) b - pathIntegral (Φ f) γ := by
      have htr := pathIntegral_trans (Φ f : Ω[(XH M H)⁄ℂ]) b γ.symm
        (reg _ _ b) (reg _ _ γ.symm)
      have hsym := CellPeriods.pathIntegral_symm (Φ f : Ω[(XH M H)⁄ℂ]) γ
      show pathIntegral (Φ f) L = _
      rw [show L = b.trans γ.symm from rfl, htr, hsym]
      ring
    have hγ : pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) γ =
        -pathIntegral (Φ f) c₀ + pathIntegral (Φ f) c₁ - pathIntegral (Φ f) L := by
      have h1 : pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) γ =
          pathIntegral (Φ f) b - pathIntegral (Φ f) L := by
        rw [hLI]; ring
      rw [h1, hbI]
    have hLval : (Φ.dualMap (periodAlong L)) f = pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) L := by
      show periodAlong L (Φ f) = pathIntegral (Φ f) L
      rfl
    have hseg : ModularCurve.periodAlongOf (CohCarrier.GammaH M H) τ₀ τ₁ f =
        segAt M H τ₁ f - segAt M H τ₀ f :=
      ModularCurve.periodAlongOf_endpoints (CohCarrier.GammaH M H) f UpperHalfPlane.I τ₀ τ₁
    have hc₀val : pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) c₀ = segAt M H τ₀ f + l₀ f := h₀ f
    have hc₁val : pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) c₁ = segAt M H τ₁ f + l₁ f := h₁ f
    rw [hγ, hc₀val, hc₁val, ← hLval, hseg]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply]
    ring

/-- **The segment comparison, split exactly.** A path between two places is the chosen path composed with
a loop, so `SegmentCompatible` is the point-level comparison together with the membership of the loop
periods in the lattice. -/
theorem segmentCompatible_iff (D : Dict M H) (Φ : DictEquiv M H) :
    SegmentCompatible Φ D ↔ ChosenPathComparison M H D Φ ∧ LoopPeriods M H D Φ :=
  ⟨fun h => ⟨chosenPathComparison_of_segmentCompatible M H D Φ h,
    loopPeriods_of_segmentCompatible M H D Φ h⟩,
   fun ⟨h₁, h₂⟩ => segmentCompatible_of_packages M H D Φ h₁ h₂⟩

/-- `Φ^*` carries curve periods into `Λ_H`. -/
theorem dualMap_mem_lattice (Φ : DictEquiv M H) (hlat : LatticeIdentified M H Φ)
    {u : Module.Dual ℂ (FirstKind (XH M H))} (hu : u ∈ periodLattice (XH M H)) :
    Φ.dualMap u ∈ ΛH M H := by
  have h := Submodule.mem_map_of_mem
    (f := (Φ.dualMap.toLinearMap.restrictScalars ℤ))
    (p := periodLattice (XH M H)) hu
  rw [show (Φ.dualMap.toLinearMap.restrictScalars ℤ) u = Φ.dualMap u from rfl] at h
  rw [← hlat]
  exact h

/-- Every element of `Λ_H` is `Φ^*` of a curve period. -/
theorem exists_mem_periodLattice_of_mem_lattice (Φ : DictEquiv M H)
    (hlat : LatticeIdentified M H Φ) {u' : Module.Dual ℂ (SH M H)} (hu' : u' ∈ ΛH M H) :
    ∃ u ∈ periodLattice (XH M H), Φ.dualMap u = u' := by
  rw [← hlat] at hu'
  obtain ⟨u, hu, h⟩ := Submodule.mem_map.mp hu'
  refine ⟨u, hu, ?_⟩
  rw [← h]
  rfl

private theorem abelJacobi_single (P₀ v : Place ℂ (XH M H)) (n : ℤ) :
    abelJacobi P₀ (Finsupp.single v n) = n • abelJacobiPoint P₀ v := by
  simp [abelJacobi, Finsupp.liftAddHom_apply]

/-- **The bridge at the level of the maps.** For a segment-compatible dictionary, the curve's
Abel–Jacobi value of the divisor `Σ τ ↦ c τ` upstairs is the segment functional modulo a period. -/
theorem abelJacobi_mapDomain_eq
    (Φ : SH M H ≃ₗ[ℂ] FirstKind (XH M H))
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (hΦ : SegmentCompatible Φ D)
    (c : UpperHalfPlane →₀ ℤ) :
    ∃ l ∈ ΛH M H, ∀ f : SH M H,
      (abelJacobi (D.pt UpperHalfPlane.I)
          (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) (Φ f) =
        (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
          UpperHalfPlane.I τ) f + l f := by
  classical
  have key : ∀ τ : UpperHalfPlane, ∃ l ∈ ΛH M H, ∀ f : SH M H,
      pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) (ajPath M H (D.pt UpperHalfPlane.I) (D.pt τ)) =
        segAt M H τ f + l f := by
    intro τ
    exact hΦ UpperHalfPlane.I τ (ajPath M H (D.pt UpperHalfPlane.I) (D.pt τ))
  choose corr hcorrMem hcorrSpec using key
  refine ⟨c.sum fun τ n => n • corr τ, ?_, ?_⟩
  · rw [Finsupp.sum]
    exact Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (hcorrMem τ)
  · intro f
    have hmap : (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) =
        ∑ τ ∈ c.support, Finsupp.single (D.pt τ) (c τ) := by
      rw [Finsupp.mapDomain, Finsupp.sum]
    have hfun : abelJacobi (D.pt UpperHalfPlane.I)
          (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) =
        ∑ τ ∈ c.support, ((c τ : ℂ)) •
          abelJacobiPoint (D.pt UpperHalfPlane.I) (D.pt τ) := by
      rw [hmap, map_sum]
      exact Finset.sum_congr rfl fun τ _ => by
        rw [abelJacobi_single M H]
        exact (Int.cast_smul_eq_zsmul ℂ (c τ)
          (abelJacobiPoint (D.pt UpperHalfPlane.I) (D.pt τ))).symm
    have hcast : ∀ g : UpperHalfPlane → Module.Dual ℂ (SH M H),
        (c.sum fun τ n => n • g τ) = c.sum fun τ n => ((n : ℂ)) • g τ := by
      intro g
      rw [Finsupp.sum, Finsupp.sum]
      exact Finset.sum_congr rfl fun τ _ => (Int.cast_smul_eq_zsmul ℂ (c τ) (g τ)).symm
    have hpt : ∀ g : UpperHalfPlane → Module.Dual ℂ (SH M H),
        (c.sum fun τ n => n • g τ) f = ∑ τ ∈ c.support, ((c τ : ℂ) * g τ f) := by
      intro g
      rw [hcast g, Finsupp.sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun τ _ => by
        rw [LinearMap.smul_apply, smul_eq_mul]
    rw [hpt (fun τ => segAt M H τ), hpt (fun τ => corr τ)]
    have hleft : (abelJacobi (D.pt UpperHalfPlane.I)
          (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) (Φ f) =
        ∑ τ ∈ c.support, ((c τ : ℂ) * (segAt M H τ f + corr τ f)) := by
      rw [hfun, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul]
      have hs : abelJacobiPoint (D.pt UpperHalfPlane.I) (D.pt τ) (Φ f) =
          segAt M H τ f + corr τ f := hcorrSpec τ f
      rw [hs]
    rw [hleft]
    simp only [mul_add, Finset.sum_add_distrib]

/-- **The loop half does not depend on the base point.** A loop at an arbitrary place is homologous to a
loop at the place over `I`, obtained by conjugating with a path; the periods agree because `pathIntegral`
is additive and reverses sign under `Path.symm`. So the loop half, stated at the places over `ℍ`, covers
every place of `X_H`, and no surjectivity of the place map is involved. -/
theorem loopPeriods_any_base (Φ : DictEquiv M H) (D : Dict M H)
    (hloop : LoopPeriods M H D Φ) (P : Place ℂ (XH M H)) (γ : Path P P) :
    Φ.dualMap (periodAlong γ) ∈ ΛH M H := by
  let c : Path (D.pt UpperHalfPlane.I) P := ajPath M H (D.pt UpperHalfPlane.I) P
  let L : Path (D.pt UpperHalfPlane.I) (D.pt UpperHalfPlane.I) := c.trans (γ.trans c.symm)
  have hper : periodAlong γ = periodAlong L := by
    ext u
    have reg : ∀ (A B : Place ℂ (XH M H)) (δ : Path A B) (t : unitInterval),
        0 ≤ (δ t).ordDifferential (u : Ω[(XH M H)⁄ℂ]) := fun A B δ t =>
      ordDifferential_nonneg_of_mem_regularDifferentials u.2 (δ t)
    have h1 : pathIntegral (u : Ω[(XH M H)⁄ℂ]) L =
        pathIntegral (u : Ω[(XH M H)⁄ℂ]) c +
          pathIntegral (u : Ω[(XH M H)⁄ℂ]) (γ.trans c.symm) := by
      rw [show L = c.trans (γ.trans c.symm) from rfl]
      exact pathIntegral_trans _ c _ (reg _ _ c) (reg _ _ (γ.trans c.symm))
    have h2 : pathIntegral (u : Ω[(XH M H)⁄ℂ]) (γ.trans c.symm) =
        pathIntegral (u : Ω[(XH M H)⁄ℂ]) γ +
          pathIntegral (u : Ω[(XH M H)⁄ℂ]) c.symm :=
      pathIntegral_trans _ γ c.symm (reg _ _ γ) (reg _ _ c.symm)
    have h3 : pathIntegral (u : Ω[(XH M H)⁄ℂ]) c.symm =
        -pathIntegral (u : Ω[(XH M H)⁄ℂ]) c :=
      CellPeriods.pathIntegral_symm _ c
    show pathIntegral (u : Ω[(XH M H)⁄ℂ]) γ = pathIntegral (u : Ω[(XH M H)⁄ℂ]) L
    rw [h1, h2, h3]
    ring
  rw [hper]
  exact hloop UpperHalfPlane.I L

/-- **The dictionary carries the curve's period lattice into `Λ_H`.** The period lattice is the `ℤ`-span
of the loop periods, so this is `Submodule.span_le` on top of the base-point independence of the loop
half. -/
theorem map_periodLattice_le (Φ : DictEquiv M H) (D : Dict M H)
    (hΦ : SegmentCompatible Φ D) :
    Submodule.map (Φ.dualMap.toLinearMap.restrictScalars ℤ)
      (periodLattice (XH M H)) ≤ ΛH M H := by
  have hloop := loopPeriods_any_base M H Φ D (loopPeriods_of_segmentCompatible M H D Φ hΦ)
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨P, γ⟩, rfl⟩
  exact hloop P γ

/-- The reverse inclusion of the lattice identification: every element of `Λ_H` is a curve period. -/
def LatticeSurjective (Φ : DictEquiv M H) (_D : Dict M H) : Prop :=
  ΛH M H ≤ Submodule.map (Φ.dualMap.toLinearMap.restrictScalars ℤ) (periodLattice (XH M H))

/-- The lattice identification, split into its two inclusions. -/
theorem latticeIdentified_iff (Φ : DictEquiv M H) (D : Dict M H) :
    LatticeIdentified M H Φ ↔
      Submodule.map (Φ.dualMap.toLinearMap.restrictScalars ℤ)
          (periodLattice (XH M H)) ≤ ΛH M H ∧ LatticeSurjective M H Φ D := by
  constructor
  · intro h
    exact ⟨le_of_eq h, ge_of_eq h⟩
  · rintro ⟨h₁, h₂⟩
    exact le_antisymm h₁ h₂

/-- **The exact projected-segment identity.** Every segment `τ₀ → τ₁` of `ℍ` projects through the place
map to a path of `X_H`, along which the integral of `Φ f` is the modular segment integral `∫_{τ₀}^{τ₁} f`
with no correction: this is the pullback normalisation `Φ f = pt^*(f dτ)` read along a segment. -/
def SegmentPathsProjected (Φ : DictEquiv M H) (D : Dict M H) : Prop :=
  ∀ τ₀ τ₁ : UpperHalfPlane, ∃ σ : Path (D.pt τ₀) (D.pt τ₁),
    ∀ f : SH M H,
      pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) σ =
        ModularCurve.periodAlongOf (CohCarrier.GammaH M H) τ₀ τ₁ f

/-- The exact projected-segment identity at the deck group: for each deck element `γ`, a path from the
place over `I` to the place over `γ • I` whose period is the segment period `periodOf γ` exactly. -/
def SegmentLoopsRealize (Φ : DictEquiv M H) (D : Dict M H) : Prop :=
  ∀ γ : CohCarrier.GammaH M H,
    ∃ σ : Path (D.pt UpperHalfPlane.I) (D.pt ((γ : SL(2, ℤ)) • UpperHalfPlane.I)),
      Φ.dualMap (periodAlong σ) = ModularCurve.periodOf (CohCarrier.GammaH M H) γ

/-- The deck-group form of the projected-segment identity: `SegmentPathsProjected` at `τ₀ = I`. -/
theorem segmentLoopsRealize_of_segmentPathsProjected (Φ : DictEquiv M H) (D : Dict M H)
    (h : SegmentPathsProjected M H Φ D) : SegmentLoopsRealize M H Φ D := by
  intro γ
  obtain ⟨σ, hσ⟩ := h UpperHalfPlane.I ((γ : SL(2, ℤ)) • UpperHalfPlane.I)
  refine ⟨σ, ?_⟩
  ext f
  show pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) σ =
    (ModularCurve.periodOf (CohCarrier.GammaH M H) γ) f
  rw [show ModularCurve.periodOf (CohCarrier.GammaH M H) γ =
      ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I
        ((γ : SL(2, ℤ)) • UpperHalfPlane.I) from rfl]
  exact hσ f

/-- The projected-segment identity gives the reverse inclusion of the lattice identification: `Λ_H` is the
`ℤ`-span of the periods `periodOf γ`, and the projected segment is a loop at the place over `I` because
`pt` is invariant under `Γ_H`. -/
theorem latticeSurjective_of_segmentLoops (Φ : DictEquiv M H) (D : Dict M H)
    (h : SegmentLoopsRealize M H Φ D) : LatticeSurjective M H Φ D := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨σ, hσ⟩ := h γ
  let σ' : Path (D.pt UpperHalfPlane.I) (D.pt UpperHalfPlane.I) :=
    σ.cast rfl (D.pt_smul γ UpperHalfPlane.I).symm
  exact ⟨periodAlong σ', Submodule.subset_span ⟨⟨D.pt UpperHalfPlane.I, σ'⟩, rfl⟩, hσ⟩

/-- The deck-group comparison modulo the lattice: the exact period, corrected by a lattice element. -/
def DeckComparisonModLattice (Φ : DictEquiv M H) (D : Dict M H) : Prop :=
  ∀ γ : CohCarrier.GammaH M H, ∃ l ∈ ΛH M H,
    ∀ f : SH M H,
      abelJacobiPoint (D.pt UpperHalfPlane.I) (D.pt ((γ : SL(2, ℤ)) • UpperHalfPlane.I)) (Φ f) =
        ModularCurve.periodOf (CohCarrier.GammaH M H) γ f + l f

/-- `SegmentCompatible` gives the deck-group comparison modulo the lattice. Its correction is an element
of `Λ_H` — the very lattice whose generators the reverse inclusion has to produce — so this is strictly
weaker than `SegmentLoopsRealize`. -/
theorem deckComparisonModLattice_of_segmentCompatible (Φ : DictEquiv M H) (D : Dict M H)
    (hΦ : SegmentCompatible Φ D) : DeckComparisonModLattice M H Φ D := by
  intro γ
  exact hΦ UpperHalfPlane.I ((γ : SL(2, ℤ)) • UpperHalfPlane.I)
    (ajPath M H (D.pt UpperHalfPlane.I) (D.pt ((γ : SL(2, ℤ)) • UpperHalfPlane.I)))

end Bridge

section Dictionary

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) [IsFunctionField ℂ (XH M H)]

/-- **The exact projected-segment identity from the corrected local analytic dictionary.**
The chart-holomorphy and local pullback laws are stated intrinsically in `PeriodDictionary`
(as `PtChartedHolomorphic` and `PtPullbackCompatible`), using the actual chart coordinate at
the place and the chain rule for its derivative.  This is the replacement for the old
over-strong predicates that incorrectly identified the extended chart with the identity
coordinate and evaluated `readDifferential` at the absolute point `τ` rather than at the
chart centre. -/
theorem segmentPathsProjected_of_chartedPullback
    (Φ : DictEquiv M H) (D : Dict M H)
    (hholo : PeriodDictionary.PtChartedHolomorphic D)
    (hpull : PeriodDictionary.PtPullbackCompatible D Φ) :
    SegmentPathsProjected M H Φ D :=
  PeriodDictionary.segmentPathsProjected_of_dictionary D Φ hholo hpull

end Dictionary

section Closure

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) [IsFunctionField ℂ (XH M H)]

/-- **The two analytic inputs of the bridge**, as one datum: a dictionary with the exact projected
segment identity and with its loop periods in `Λ_H`. The exact segment identity gives the inclusion
`Λ_H ≤ Φ^*(Λ_X)`; the loop half gives the reverse inclusion and the point comparison. -/
def ExactBridge (D : Dict M H) : Prop :=
  ∃ Φ : DictEquiv M H, SegmentPathsProjected M H Φ D ∧ LoopPeriods M H D Φ

/-- The exact segment identity together with the loop half gives the point comparison: an
arbitrary path from `pt I` to `pt τ` differs from the projected segment by a loop at `pt I`, whose
period is a lattice element. -/
theorem chosenPathComparison_of_exact (Φ : DictEquiv M H) (D : Dict M H)
    (hexact : SegmentPathsProjected M H Φ D) (hloop : LoopPeriods M H D Φ) :
    ChosenPathComparison M H D Φ := by
  intro τ
  obtain ⟨σ, hσ⟩ := hexact UpperHalfPlane.I τ
  let c : Path (D.pt UpperHalfPlane.I) (D.pt τ) := ajPath M H (D.pt UpperHalfPlane.I) (D.pt τ)
  let L : Path (D.pt UpperHalfPlane.I) (D.pt UpperHalfPlane.I) := σ.trans c.symm
  refine ⟨-Φ.dualMap (periodAlong L), neg_mem (hloop UpperHalfPlane.I L), ?_⟩
  intro f
  have hreg : ∀ (A B : Place ℂ (XH M H)) (δ : Path A B) (t : unitInterval),
      0 ≤ (δ t).ordDifferential (Φ f : Ω[(XH M H)⁄ℂ]) := fun A B δ t =>
    ordDifferential_nonneg_of_mem_regularDifferentials (Φ f).2 (δ t)
  have hval : (Φ.dualMap (periodAlong L)) f = pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) L := by
    show periodAlong L (Φ f) = pathIntegral (Φ f) L
    rfl
  have hsplit : pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) L =
      pathIntegral (Φ f) σ + pathIntegral (Φ f) c.symm := by
    rw [show L = σ.trans c.symm from rfl]
    exact pathIntegral_trans _ σ c.symm (hreg _ _ σ) (hreg _ _ c.symm)
  have hrev : pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) c.symm = -pathIntegral (Φ f) c :=
    CellPeriods.pathIntegral_symm _ c
  show pathIntegral (Φ f : Ω[(XH M H)⁄ℂ]) c = segAt M H τ f + (-Φ.dualMap (periodAlong L)) f
  rw [LinearMap.neg_apply, hval, hsplit, hrev, hσ f]
  ring

/-- **Segment compatibility from the exact segment identity and the loop half.** This is the
reserve's path-level hypothesis, assembled from the two named analytic inputs through the
point-comparison reduction. -/
theorem segmentCompatible_of_exact (Φ : DictEquiv M H) (D : Dict M H)
    (hexact : SegmentPathsProjected M H Φ D) (hloop : LoopPeriods M H D Φ) :
    SegmentCompatible Φ D :=
  segmentCompatible_of_packages M H D Φ
    (chosenPathComparison_of_exact M H Φ D hexact hloop) hloop

/-- **The lattice identification from the exact segment identity and the loop half.** The exact
identity gives `Λ_H ≤ Φ^*(Λ_X)` on the generators `periodOf γ`; the loop half gives the reverse
inclusion by the base-point-free loop transport. -/
theorem latticeIdentified_of_exact (Φ : DictEquiv M H) (D : Dict M H)
    (hexact : SegmentPathsProjected M H Φ D) (hloop : LoopPeriods M H D Φ) :
    LatticeIdentified M H Φ :=
  (latticeIdentified_iff M H Φ D).mpr
    ⟨map_periodLattice_le M H Φ D (segmentCompatible_of_exact M H Φ D hexact hloop),
      latticeSurjective_of_segmentLoops M H Φ D
        (segmentLoopsRealize_of_segmentPathsProjected M H Φ D hexact)⟩

/-- **Row 26, from the exact bridge.** The reserve's existential, reduced to the two analytic inputs: a
dictionary whose chart reading is the pullback of `f dτ`, and whose loop periods lie in `Λ_H`. -/
theorem exists_segmentCompatible_dual_map_periodLattice_eq_of_exact (D : Dict M H)
    (h : ExactBridge M H D) :
    ∃ Φ : DictEquiv M H, SegmentCompatible Φ D ∧
      Submodule.map (Φ.dualMap.toLinearMap.restrictScalars ℤ)
        (periodLattice (XH M H)) = ΛH M H := by
  obtain ⟨Φ, hexact, hloop⟩ := h
  exact ⟨Φ, segmentCompatible_of_exact M H Φ D hexact hloop,
    latticeIdentified_of_exact M H Φ D hexact hloop⟩

/-- The projected-segment identity for the period-normalized dictionary, in the bridge's
vocabulary. -/
theorem segmentPathsProjected_periodDictionary (D : Dict M H) :
    SegmentPathsProjected M H (PeriodDictionary.periodNormalizedEquiv M H) D :=
  PeriodDictionary.segmentPathsProjected_periodDictionary M H D

/-- The loop-period half of the bridge for the period-normalized dictionary.  The period
lattices of `X_H(M)` and of `Γ_H(M)` are identified by
`PeriodLatticeComparison.periodNormalizedEquiv_map_periodLattice_eq`, so every curve loop
period is a modular period. -/
theorem loopPeriods_periodDictionary (D : Dict M H) :
    LoopPeriods M H D (PeriodDictionary.periodNormalizedEquiv M H) := by
  intro τ γ
  let Φ : DictEquiv M H := PeriodDictionary.periodNormalizedEquiv M H
  have hmem : Φ.dualMap (periodAlong γ) ∈
      Submodule.map (Φ.dualMap.toLinearMap.restrictScalars ℤ)
        (periodLattice (XH M H)) := by
    refine Submodule.mem_map.mpr ⟨periodAlong γ, ?_, rfl⟩
    exact Submodule.subset_span ⟨⟨D.pt τ, γ⟩, rfl⟩
  rw [ModularCurve.PeriodLatticeComparison.periodNormalizedEquiv_map_periodLattice_eq D] at hmem
  exact hmem

/-- **The exact bridge is realized** by the period-normalized dictionary. -/
theorem exactBridge_periodDictionary (D : Dict M H) : ExactBridge M H D :=
  ⟨PeriodDictionary.periodNormalizedEquiv M H,
    segmentPathsProjected_periodDictionary M H D,
    loopPeriods_periodDictionary M H D⟩

/-- **The lattice identification is realized** by the period-normalized dictionary. -/
theorem latticeIdentified_periodDictionary (D : Dict M H) :
    LatticeIdentified M H (PeriodDictionary.periodNormalizedEquiv M H) :=
  latticeIdentified_of_exact M H _ D
    (segmentPathsProjected_periodDictionary M H D)
    (loopPeriods_periodDictionary M H D)

/-- **The segment compatibility is realized** by the period-normalized dictionary. -/
theorem segmentCompatible_periodDictionary (D : Dict M H) :
    SegmentCompatible (PeriodDictionary.periodNormalizedEquiv M H) D :=
  segmentCompatible_of_exact M H _ D
    (segmentPathsProjected_periodDictionary M H D)
    (loopPeriods_periodDictionary M H D)

/-- **The point-level comparison is realized** by the period-normalized dictionary. -/
theorem chosenPathComparison_periodDictionary (D : Dict M H) :
    ChosenPathComparison M H D (PeriodDictionary.periodNormalizedEquiv M H) :=
  chosenPathComparison_of_exact M H _ D
    (segmentPathsProjected_periodDictionary M H D)
    (loopPeriods_periodDictionary M H D)

end Closure

end AbelJacobi
