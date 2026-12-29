/-
The cell dissection: the paired cell family read as one `CellDissection` structure, with its
vertex set injective, every vertex on an edge, the Euler count, and the branch condition at `S`.

The statement is transcribed verbatim from the pinned FLT proof (`anthropics/fermats-last-theorem`,
`aa2d8b3`); only the proof body is the port's.

The pin's `S_` node is the *reading* of the paired cell family: its own prelude re-states the
minimal carrier (`PairedCellFamily.CellFamily`, a type of cells) and the pairing
(`EdgeData`), then reindexes both by `Fin m` so that the conjuncts of
`exists_pairedCellFamily` become the fields of `Defs/CellDissection`'s `CellDissection`:
`ιC = Fin m`, `cell = cell`, `side = pair` with its orientation, `ends`/`vert` from the
vertices of the paired sides (the endpoint set `VertSet` of `bdry` at the `φs` grid points),
`side_bij` from the involution and the orientation flip (`sideOf`), `arc_ends` from the
pairing (`endPt_pair`), `arc_rev` from the reversing `ψ` (`hrev`), `cover` from the cover
conjunct, `inter` from the star-shaped connectivity conjunct, and `conn` from it as well —
the last one is not assumed but *proved* here (`conn_of_cover_inter`): the reaches of a cell
are both closed and open in the connected curve, so they are everything.

The headline's six clauses are, in that order: the marked places lie in a cell's interior
(the `hd1` conjunct), each cell meets `S` in at most one point (`hd2`), the Euler count
`V - E + C = 2 - 2g` (the `hd3` conjunct, itself `Combinatorics.euler_count_grid` at Y5:
transported by `card_idxV`, which reads `Fintype.card IdxV` as `VertSet.ncard` through
`vertSet_eq`, and by `two_mul_card_idxE`, because the orientation splits the arcs into two
halves, so that `2·ncard(V) - ∑ N + 2m = 2·(2 - 2g)` is exactly the structure's count by
`omega`), the branch condition `ζ v = R.q` at the marked places (the last conjunct, `hd5`),
`vert` injective (`CellFamily.vert_injective`, transported by `finVert_injective`), and every
vertex on an edge (`hends'`, through the orientation flip).  Nothing here is new analysis:
the whole node is the pair `(m, cell)` reindexed.

**Reuse.**  This row's pin prelude is the prelude of the other `CellDissection` `S_` files, and
the port has already paid for the part of it that is independent of the carrier:

* `RadialRegion.CellPeriods.isCompact_K` (`RadialRegion/IsOpenStarConvex.lean`) is the pin's
  `isCompact_K` of this file, so the pin's `section Compact` block is imported rather than
  re-proved: its three declarations (`periodic_apply_arg`, `K_eq_image`, `isCompact_K`) are
  exactly those of `RadialRegion/Engine/IsOpenStarConvex.lean`, which this module imports.
* the eight conjuncts are `AlgebraicCurve.exists_pairedCellFamily`
  (`CellDissection/CellFamily.lean`), the set's premise; the structure is a reindexing of them
  and proves nothing new about cells.

The pin's `CellFamily`/`EdgeData` of this file therefore *are* declared here: they are the
minimal carrier (a type of cells plus a pairing), whereas Y5's landed `AssemblyData`/`EdgeData`
carry the whole scale-data package and cannot be built from a bare `Fin m → Cell F`.  This is the
pin's own layout — two standalone `S_` files re-state the same prelude — and the two copies
differ in their carrier type only.

**Deviations, all forced.**  `dif_pos`/`dif_neg` are the new `dite_eq_left`/`dite_eq_right`; four
of the pin's proofs (`sideOf_bij`, `arc_rev'`, `sideOf_fst_eq_of_pair`, and
`exists_cellDissection_of_data`'s last clause) hit the 4.34 change in `rw`'s keyed occurrence
search, which no longer sees a pattern under the `def`s `A.ArcIdx`/`A.eqV`: the same rewrites are
written with the pin's `E.hpair`, `E.horient` and `A.eqV.apply_symm_apply` given their argument
(Y5's port needed the same repair in its `sideOf_bij`); the pin's `p2m_reactivate` lines and its
`scoped` instances are dropped — the port writes plain `instance` for its structures, as
`CellDissection/CellFamily.lean` does, and the registration mentions only `CellFamily.IdxC`, so it
cannot fire in a module that does not use this carrier; the pin's `theorem solution` is this
module's frozen headline `AlgebraicCurve.exists_cellDissection` with the pin's two-line body.
Nothing else in the pin's body needed changing.

**The `CellFamily` overlap is not duplication.**  `dedup` reports twelve clusters between this
module's `PairedCellFamily` and `CellDissection/CellFamily.lean`'s `CurveCellFamily`.  The two are
*different carriers* — the abstract family has `IdxC`/`cellOf` as fields, the concrete
`AssemblyData` has them as `def`s — so the matching statement text is a metric artefact and sharing
a body would re-parent a public structure (a statement change).  Recorded, not merged.

spec-pin: Theorems/Thm_AlgebraicCurve_exists_cellDissection.lean
spec-pin: P2M/Sol/S_AlgebraicCurve_exists_cellDissection.lean
-/
module

public import FLTForHuman.AlgebraicCurve.CellDissection.CellFamily
public import FLTForHuman.AlgebraicCurve.CellDissection.Combinatorics
public import FLTForHuman.AlgebraicCurve.CellDissection.ScaleData
public import FLTForHuman.AlgebraicCurve.Defs.CellDissection
public import FLTForHuman.AlgebraicCurve.RadialRegion.Engine.IsOpenStarConvex

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set AlgebraicCurve Complex
open scoped Manifold ContDiff Topology Real

universe u

namespace AlgebraicCurve

namespace PairedCellFamily

variable {F : Type*} [Field F] [Algebra ℂ F] [TopologicalSpace (Place ℂ F)]
variable [ChartedSpace ℂ (Place ℂ F)]

structure CellFamily (F : Type*) [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] where

  IdxC : Type
  [instFintype : Fintype IdxC]

  cellOf : IdxC → Cell F

attribute [instance] CellFamily.instFintype

namespace CellFamily

variable (A : CellFamily F)

noncomputable instance : DecidableEq A.IdxC := Classical.decEq _

def ArcIdx : Type _ := Σ C : A.IdxC, Fin (A.cellOf C).R.N

noncomputable instance : Fintype A.ArcIdx := by
  unfold ArcIdx
  infer_instance

noncomputable instance : DecidableEq A.ArcIdx := Classical.decEq _

noncomputable def endPt (a : A.ArcIdx) (b : Bool) : Place ℂ F :=
  (A.cellOf a.1).bdry ((A.cellOf a.1).R.φs (if b then a.2.succ else a.2.castSucc))

theorem endPt_false (a : A.ArcIdx) :
    A.endPt a false = (A.cellOf a.1).bdry ((A.cellOf a.1).R.φs a.2.castSucc) := rfl

theorem endPt_true (a : A.ArcIdx) :
    A.endPt a true = (A.cellOf a.1).bdry ((A.cellOf a.1).R.φs a.2.succ) := rfl

def VertSet : Set (Place ℂ F) :=
  Set.range fun ab : A.ArcIdx × Bool => A.endPt ab.1 ab.2

theorem endPt_mem_vertSet (a : A.ArcIdx) (b : Bool) : A.endPt a b ∈ A.VertSet :=
  ⟨(a, b), rfl⟩

theorem vertSet_finite : A.VertSet.Finite := Set.finite_range _

def IdxV : Type _ := {v : Place ℂ F // v ∈ A.VertSet}

noncomputable instance : Fintype A.IdxV := A.vertSet_finite.fintype

noncomputable instance : DecidableEq A.IdxV := Classical.decEq _

def vert : A.IdxV → Place ℂ F := Subtype.val

theorem vert_injective : Function.Injective A.vert := Subtype.val_injective

end CellFamily

structure EdgeData (A : CellFamily F) where
  pair : A.ArcIdx → A.ArcIdx
  hpair : ∀ a, pair (pair a) = a
  orient : A.ArcIdx → Bool
  horient : ∀ a, orient (pair a) = !orient a
  hrev : ∀ (C : A.IdxC) (k : Fin (A.cellOf C).R.N) (C' : A.IdxC)
    (k' : Fin (A.cellOf C').R.N),
    pair ⟨C, k⟩ = ⟨C', k'⟩ → orient ⟨C, k⟩ = true →
    ∃ ψ : ℝ → ℝ,
      StrictAntiOn ψ ((A.cellOf C').R.arcIcc k') ∧
      ContDiffOn ℝ 1 ψ ((A.cellOf C').R.arcIcc k') ∧
      ψ ((A.cellOf C').R.φs k'.castSucc) = (A.cellOf C).R.φs k.succ ∧
      ψ ((A.cellOf C').R.φs k'.succ) = (A.cellOf C).R.φs k.castSucc ∧
      ∀ t ∈ (A.cellOf C').R.arcIcc k', (A.cellOf C').bdry t = (A.cellOf C).bdry (ψ t)

namespace EdgeData

variable {A : CellFamily F} (E : EdgeData A)

theorem orient_pair_of_not {a : A.ArcIdx} (h : ¬E.orient a = true) :
    E.orient (E.pair a) = true := by
  have h' : E.orient a = false := by
    revert h
    cases E.orient a <;> simp
  rw [E.horient, h']
  rfl

def IdxE : Type _ := {a : A.ArcIdx // E.orient a = true}

noncomputable instance : Fintype E.IdxE := by
  unfold IdxE
  infer_instance

noncomputable instance : DecidableEq E.IdxE := Classical.decEq _

noncomputable def sideOf (C : A.IdxC) (k : Fin (A.cellOf C).R.N) : E.IdxE × Bool :=
  if h : E.orient ⟨C, k⟩ = true then (⟨⟨C, k⟩, h⟩, true)
  else (⟨E.pair ⟨C, k⟩, E.orient_pair_of_not h⟩, false)

theorem sideOf_bij :
    Function.Bijective fun a : A.ArcIdx => E.sideOf a.1 a.2 := by
  constructor
  · rintro ⟨C, k⟩ ⟨C', k'⟩ h
    simp only [sideOf] at h
    by_cases ha : E.orient ⟨C, k⟩ = true <;> by_cases ha' : E.orient ⟨C', k'⟩ = true
    · rw [dite_eq_left ha, dite_eq_left ha'] at h
      exact Subtype.ext_iff.mp (congrArg Prod.fst h)
    · rw [dite_eq_left ha, dite_eq_right ha'] at h
      exact Bool.noConfusion (congrArg Prod.snd h)
    · rw [dite_eq_right ha, dite_eq_left ha'] at h
      exact Bool.noConfusion (congrArg Prod.snd h)
    · rw [dite_eq_right ha, dite_eq_right ha'] at h
      have hval : E.pair ⟨C, k⟩ = E.pair ⟨C', k'⟩ :=
        Subtype.ext_iff.mp (congrArg Prod.fst h)
      have hgoal : (⟨C, k⟩ : A.ArcIdx) = ⟨C', k'⟩ := by
        rw [← E.hpair ⟨C, k⟩, hval, E.hpair ⟨C', k'⟩]
      exact hgoal
  · rintro ⟨e, b⟩
    cases b
    · rcases hpe : E.pair e.1 with ⟨C, k⟩
      refine ⟨⟨C, k⟩, ?_⟩
      show E.sideOf C k = (e, false)
      have ha : ¬E.orient ⟨C, k⟩ = true := by
        rw [← hpe, E.horient, e.2]
        simp
      unfold sideOf
      rw [dite_eq_right ha]
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      show E.pair ⟨C, k⟩ = e.1
      rw [← hpe, E.hpair]
    · rcases he1 : e.1 with ⟨C, k⟩
      refine ⟨⟨C, k⟩, ?_⟩
      show E.sideOf C k = (e, true)
      have ha : E.orient ⟨C, k⟩ = true := he1 ▸ e.2
      unfold sideOf
      rw [dite_eq_left ha]
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      show (⟨C, k⟩ : A.ArcIdx) = e.1
      exact he1.symm

theorem endPt_pair {a a' : A.ArcIdx} (hpa : E.pair a = a') (ha : E.orient a = true) :
    A.endPt a' false = A.endPt a true ∧ A.endPt a' true = A.endPt a false := by
  obtain ⟨ψ, -, -, hstart, hend, hpt⟩ := E.hrev a.1 a.2 a'.1 a'.2 hpa ha
  have hmemL : (A.cellOf a'.1).R.φs a'.2.castSucc ∈ (A.cellOf a'.1).R.arcIcc a'.2 :=
    Set.left_mem_Icc.mpr ((A.cellOf a'.1).R.hmono Fin.castSucc_lt_succ).le
  have hmemR : (A.cellOf a'.1).R.φs a'.2.succ ∈ (A.cellOf a'.1).R.arcIcc a'.2 :=
    Set.right_mem_Icc.mpr ((A.cellOf a'.1).R.hmono Fin.castSucc_lt_succ).le
  constructor
  · rw [A.endPt_false, A.endPt_true, hpt _ hmemL, hstart]
  · rw [A.endPt_true, A.endPt_false, hpt _ hmemR, hend]

noncomputable def endsOf (e : E.IdxE) : A.IdxV × A.IdxV :=
  (⟨A.endPt e.1 false, A.endPt_mem_vertSet _ _⟩, ⟨A.endPt e.1 true, A.endPt_mem_vertSet _ _⟩)

theorem arc_ends' (C : A.IdxC) (k : Fin (A.cellOf C).R.N) :
    (A.cellOf C).bdry ((A.cellOf C).R.φs k.castSucc) =
        A.vert (if (E.sideOf C k).2 then (E.endsOf (E.sideOf C k).1).1
          else (E.endsOf (E.sideOf C k).1).2) ∧
      (A.cellOf C).bdry ((A.cellOf C).R.φs k.succ) =
        A.vert (if (E.sideOf C k).2 then (E.endsOf (E.sideOf C k).1).2
          else (E.endsOf (E.sideOf C k).1).1) := by
  unfold sideOf
  split
  · exact ⟨rfl, rfl⟩
  · next h =>
      obtain ⟨h1, h2⟩ := E.endPt_pair (E.hpair ⟨C, k⟩) (E.orient_pair_of_not h)
      exact ⟨h1, h2⟩

theorem arc_rev' (C : A.IdxC) (k : Fin (A.cellOf C).R.N) (C' : A.IdxC)
    (k' : Fin (A.cellOf C').R.N)
    (he : (E.sideOf C k).1 = (E.sideOf C' k').1) (h2 : (E.sideOf C k).2 = true)
    (h2' : (E.sideOf C' k').2 = false) :
    ∃ ψ : ℝ → ℝ,
      StrictAntiOn ψ ((A.cellOf C').R.arcIcc k') ∧
      ContDiffOn ℝ 1 ψ ((A.cellOf C').R.arcIcc k') ∧
      ψ ((A.cellOf C').R.φs k'.castSucc) = (A.cellOf C).R.φs k.succ ∧
      ψ ((A.cellOf C').R.φs k'.succ) = (A.cellOf C).R.φs k.castSucc ∧
      ∀ t ∈ (A.cellOf C').R.arcIcc k', (A.cellOf C').bdry t = (A.cellOf C).bdry (ψ t) := by
  by_cases hCk : E.orient ⟨C, k⟩ = true
  · by_cases hCk' : E.orient ⟨C', k'⟩ = true
    · exfalso
      have : (E.sideOf C' k').2 = true := by
        unfold sideOf
        rw [dite_eq_left hCk']
      rw [this] at h2'
      exact Bool.noConfusion h2'
    · have he' : (⟨(⟨C, k⟩ : A.ArcIdx), hCk⟩ : E.IdxE) =
          ⟨E.pair ⟨C', k'⟩, E.orient_pair_of_not hCk'⟩ := by
        have hL : (E.sideOf C k).1 = ⟨(⟨C, k⟩ : A.ArcIdx), hCk⟩ := by
          unfold sideOf
          rw [dite_eq_left hCk]
        have hR : (E.sideOf C' k').1 = ⟨E.pair ⟨C', k'⟩, E.orient_pair_of_not hCk'⟩ := by
          unfold sideOf
          rw [dite_eq_right hCk']
        rw [← hL, ← hR]
        exact he
      have hval : (⟨C, k⟩ : A.ArcIdx) = E.pair ⟨C', k'⟩ := Subtype.ext_iff.mp he'
      have hpk : E.pair ⟨C, k⟩ = ⟨C', k'⟩ := by
        rw [hval, E.hpair ⟨C', k'⟩]
      exact E.hrev C k C' k' hpk hCk
  · exfalso
    have : (E.sideOf C k).2 = false := by
      unfold sideOf
      rw [dite_eq_right hCk]
    rw [this] at h2
    exact Bool.noConfusion h2

theorem hends' (v : A.IdxV) :
    ∃ e : E.IdxE, (E.endsOf e).1 = v ∨ (E.endsOf e).2 = v := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨⟨a, b⟩, hab⟩ := hv
  by_cases ha : E.orient a = true
  · refine ⟨⟨a, ha⟩, ?_⟩
    cases b
    · exact Or.inl (Subtype.ext hab)
    · exact Or.inr (Subtype.ext hab)
  · obtain ⟨h1, h2⟩ := E.endPt_pair (E.hpair a) (E.orient_pair_of_not ha)
    refine ⟨⟨E.pair a, E.orient_pair_of_not ha⟩, ?_⟩
    cases b
    · exact Or.inr (Subtype.ext (show A.endPt (E.pair a) true = v by rw [← h1]; exact hab))
    · exact Or.inl (Subtype.ext (show A.endPt (E.pair a) false = v by rw [← h2]; exact hab))

end EdgeData

namespace CellFamily

variable (A : CellFamily F)

noncomputable def eqC : A.IdxC ≃ Fin (Fintype.card A.IdxC) := Fintype.equivFin _

noncomputable def eqV : A.IdxV ≃ Fin (Fintype.card A.IdxV) := Fintype.equivFin _

noncomputable def finCell (c : Fin (Fintype.card A.IdxC)) : Cell F :=
  A.cellOf (A.eqC.symm c)

noncomputable def finVert (v : Fin (Fintype.card A.IdxV)) : Place ℂ F :=
  A.vert (A.eqV.symm v)

theorem finVert_injective : Function.Injective A.finVert :=
  A.vert_injective.comp A.eqV.symm.injective

theorem finCell_cover (hcover : ∀ w : Place ℂ F, ∃ C : A.IdxC, w ∈ (A.cellOf C).carrier) :
    ⋃ c, (A.finCell c).carrier = Set.univ :=
  Set.iUnion_eq_univ_iff.mpr fun w => by
    obtain ⟨C, hC⟩ := hcover w
    refine ⟨A.eqC C, ?_⟩
    show w ∈ (A.cellOf (A.eqC.symm (A.eqC C))).carrier
    rw [Equiv.symm_apply_apply]
    exact hC

end CellFamily

namespace EdgeData

variable {A : CellFamily F} (E : EdgeData A)

noncomputable def eqE : E.IdxE ≃ Fin (Fintype.card E.IdxE) := Fintype.equivFin _

noncomputable def finSide (c : Fin (Fintype.card A.IdxC)) (k : Fin (A.finCell c).R.N) :
    Fin (Fintype.card E.IdxE) × Bool :=
  (E.eqE (E.sideOf (A.eqC.symm c) k).1, (E.sideOf (A.eqC.symm c) k).2)

noncomputable def finEnds (e : Fin (Fintype.card E.IdxE)) :
    Fin (Fintype.card A.IdxV) × Fin (Fintype.card A.IdxV) :=
  (A.eqV (E.endsOf (E.eqE.symm e)).1, A.eqV (E.endsOf (E.eqE.symm e)).2)

theorem finSide_bij :
    Function.Bijective
      fun p : Σ c : Fin (Fintype.card A.IdxC), Fin (A.finCell c).R.N =>
        E.finSide p.1 p.2 := by
  have hΦ : Function.Bijective
      fun p : Σ c : Fin (Fintype.card A.IdxC), Fin (A.finCell c).R.N =>
        (⟨A.eqC.symm p.1, p.2⟩ : A.ArcIdx) :=
    (Equiv.sigmaCongrLeft (β := fun C : A.IdxC => Fin ((A.cellOf C).R.N))
      A.eqC.symm).bijective
  have hP : Function.Bijective fun q : E.IdxE × Bool => (E.eqE q.1, q.2) :=
    (E.eqE.prodCongr (Equiv.refl Bool)).bijective
  exact (hP.comp E.sideOf_bij).comp hΦ

theorem finSide_ends (c : Fin (Fintype.card A.IdxC)) (k : Fin (A.finCell c).R.N) :
    (A.finCell c).bdry ((A.finCell c).R.φs k.castSucc) =
        A.finVert (if (E.finSide c k).2 then (E.finEnds (E.finSide c k).1).1
          else (E.finEnds (E.finSide c k).1).2) ∧
      (A.finCell c).bdry ((A.finCell c).R.φs k.succ) =
        A.finVert (if (E.finSide c k).2 then (E.finEnds (E.finSide c k).1).2
          else (E.finEnds (E.finSide c k).1).1) := by
  obtain ⟨h1, h2⟩ := E.arc_ends' (A.eqC.symm c) k
  constructor
  · refine h1.trans ?_
    cases hb : (E.sideOf (A.eqC.symm c) k).2 <;>
      simp [CellFamily.finVert, finEnds, finSide, hb]
  · refine h2.trans ?_
    cases hb : (E.sideOf (A.eqC.symm c) k).2 <;>
      simp [CellFamily.finVert, finEnds, finSide, hb]

theorem finSide_rev (c : Fin (Fintype.card A.IdxC)) (k : Fin (A.finCell c).R.N)
    (c' : Fin (Fintype.card A.IdxC)) (k' : Fin (A.finCell c').R.N)
    (he : (E.finSide c k).1 = (E.finSide c' k').1) (h2 : (E.finSide c k).2 = true)
    (h2' : (E.finSide c' k').2 = false) :
    ∃ ψ : ℝ → ℝ,
      StrictAntiOn ψ ((A.finCell c').R.arcIcc k') ∧
      ContDiffOn ℝ 1 ψ ((A.finCell c').R.arcIcc k') ∧
      ψ ((A.finCell c').R.φs k'.castSucc) = (A.finCell c).R.φs k.succ ∧
      ψ ((A.finCell c').R.φs k'.succ) = (A.finCell c).R.φs k.castSucc ∧
      ∀ t ∈ (A.finCell c').R.arcIcc k', (A.finCell c').bdry t = (A.finCell c).bdry (ψ t) := by
  have he₀ : (E.sideOf (A.eqC.symm c) k).1 = (E.sideOf (A.eqC.symm c') k').1 :=
    E.eqE.injective he
  exact E.arc_rev' (A.eqC.symm c) k (A.eqC.symm c') k' he₀ h2 h2'

theorem sideOf_fst_eq_of_pair {C : A.IdxC} {k : Fin (A.cellOf C).R.N} {C' : A.IdxC}
    {k' : Fin (A.cellOf C').R.N} (hp : E.pair ⟨C, k⟩ = ⟨C', k'⟩) :
    (E.sideOf C k).1 = (E.sideOf C' k').1 := by
  have hor : E.orient ⟨C', k'⟩ = !E.orient ⟨C, k⟩ := by
    rw [← hp, E.horient ⟨C, k⟩]
  by_cases h : E.orient ⟨C, k⟩ = true
  · have h' : ¬E.orient ⟨C', k'⟩ = true := by
      rw [hor, h]
      simp
    unfold sideOf
    rw [dite_eq_left h, dite_eq_right h']
    apply Subtype.ext
    show (⟨C, k⟩ : A.ArcIdx) = E.pair ⟨C', k'⟩
    rw [← hp, E.hpair ⟨C, k⟩]
  · have h' : E.orient ⟨C', k'⟩ = true := by
      rw [hor]
      revert h
      cases E.orient ⟨C, k⟩ <;> simp
    unfold sideOf
    rw [dite_eq_right h, dite_eq_left h']
    apply Subtype.ext
    show E.pair ⟨C, k⟩ = (⟨C', k'⟩ : A.ArcIdx)
    exact hp

theorem finCell_inter
    (hinter : ∀ (C C' : A.IdxC) (x : Place ℂ F), x ∈ (A.cellOf C).carrier →
      x ∈ (A.cellOf C').carrier → Relation.ReflTransGen
        (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
          (E.sideOf X k).1 = (E.sideOf Y k').1 ∧ x ∈ (A.cellOf X).arc k) C C')
    (c c' : Fin (Fintype.card A.IdxC)) (x : Place ℂ F) (hc : x ∈ (A.finCell c).carrier)
    (hc' : x ∈ (A.finCell c').carrier) :
    Relation.ReflTransGen
      (fun a b : Fin (Fintype.card A.IdxC) =>
        ∃ (k : Fin (A.finCell a).R.N) (k' : Fin (A.finCell b).R.N),
          (E.finSide a k).1 = (E.finSide b k').1 ∧ x ∈ (A.finCell a).arc k) c c' := by
  have hmap : ∀ X Y : A.IdxC,
      (∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
        (E.sideOf X k).1 = (E.sideOf Y k').1 ∧ x ∈ (A.cellOf X).arc k) →
      ∃ (k₁ : Fin (A.finCell (A.eqC X)).R.N) (k₁' : Fin (A.finCell (A.eqC Y)).R.N),
        (E.finSide (A.eqC X) k₁).1 = (E.finSide (A.eqC Y) k₁').1 ∧
          x ∈ (A.finCell (A.eqC X)).arc k₁ := by
    intro X Y hXY
    obtain ⟨k, k', hkk', hxk⟩ := hXY
    unfold CellFamily.finCell finSide
    rw [A.eqC.symm_apply_apply, A.eqC.symm_apply_apply]
    exact ⟨k, k', congrArg E.eqE hkk', hxk⟩
  have h := Relation.ReflTransGen.lift
    (p := fun a b : Fin (Fintype.card A.IdxC) =>
      ∃ (k : Fin (A.finCell a).R.N) (k' : Fin (A.finCell b).R.N),
        (E.finSide a k).1 = (E.finSide b k').1 ∧ x ∈ (A.finCell a).arc k)
    A.eqC hmap _ _ (hinter (A.eqC.symm c) (A.eqC.symm c') x hc hc')
  simp only [Function.onFun, A.eqC.apply_symm_apply] at h
  exact h

theorem finCell_conn
    (hconn : ∀ C C' : A.IdxC, Relation.ReflTransGen
      (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
        (E.sideOf X k).1 = (E.sideOf Y k').1) C C')
    (c c' : Fin (Fintype.card A.IdxC)) :
    Relation.ReflTransGen
      (fun a b : Fin (Fintype.card A.IdxC) =>
        ∃ (k : Fin (A.finCell a).R.N) (k' : Fin (A.finCell b).R.N),
          (E.finSide a k).1 = (E.finSide b k').1) c c' := by
  have hmap : ∀ X Y : A.IdxC,
      (∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
        (E.sideOf X k).1 = (E.sideOf Y k').1) →
      ∃ (k₁ : Fin (A.finCell (A.eqC X)).R.N) (k₁' : Fin (A.finCell (A.eqC Y)).R.N),
        (E.finSide (A.eqC X) k₁).1 = (E.finSide (A.eqC Y) k₁').1 := by
    intro X Y hXY
    obtain ⟨k, k', hkk'⟩ := hXY
    unfold CellFamily.finCell finSide
    rw [A.eqC.symm_apply_apply, A.eqC.symm_apply_apply]
    exact ⟨k, k', congrArg E.eqE hkk'⟩
  have h := Relation.ReflTransGen.lift
    (p := fun a b : Fin (Fintype.card A.IdxC) =>
      ∃ (k : Fin (A.finCell a).R.N) (k' : Fin (A.finCell b).R.N),
        (E.finSide a k).1 = (E.finSide b k').1)
    A.eqC hmap _ _ (hconn (A.eqC.symm c) (A.eqC.symm c'))
  simp only [Function.onFun, A.eqC.apply_symm_apply] at h
  exact h

noncomputable def toDissection
    (hcover : ∀ w : Place ℂ F, ∃ C : A.IdxC, w ∈ (A.cellOf C).carrier)
    (hinter : ∀ (C C' : A.IdxC) (x : Place ℂ F), x ∈ (A.cellOf C).carrier →
      x ∈ (A.cellOf C').carrier → Relation.ReflTransGen
        (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
          (E.sideOf X k).1 = (E.sideOf Y k').1 ∧ x ∈ (A.cellOf X).arc k) C C')
    (hconn : ∀ C C' : A.IdxC, Relation.ReflTransGen
      (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
        (E.sideOf X k).1 = (E.sideOf Y k').1) C C') :
    CellDissection F where
  ιC := Fin (Fintype.card A.IdxC)
  ιE := Fin (Fintype.card E.IdxE)
  ιV := Fin (Fintype.card A.IdxV)
  cell := A.finCell
  side := E.finSide
  side_bij := E.finSide_bij
  ends := E.finEnds
  vert := A.finVert
  arc_ends := E.finSide_ends
  arc_rev := E.finSide_rev
  cover := A.finCell_cover hcover
  inter := E.finCell_inter hinter
  conn := E.finCell_conn hconn

def Adj (X Y : A.IdxC) : Prop :=
  ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N), E.pair ⟨X, k⟩ = ⟨Y, k'⟩

theorem reflTransGen_adj_of_star {x : Place ℂ F} {X Y : A.IdxC}
    (h : Relation.ReflTransGen
      (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
        E.pair ⟨X, k⟩ = ⟨Y, k'⟩ ∧ x ∈ (A.cellOf X).arc k) X Y) :
    Relation.ReflTransGen E.Adj X Y := by
  refine Relation.ReflTransGen.mono ?_ _ _ h
  rintro X' Y' ⟨k, k', hp, -⟩
  exact ⟨k, k', hp⟩

theorem isClosed_carrier [T2Space (Place ℂ F)] (C : Cell F) : IsClosed C.carrier :=
  ((RadialRegion.CellPeriods.isCompact_K C.R).image_of_continuousOn (C.ζ.continuousOn_symm.mono C.hKt)).isClosed

theorem carrier_nonempty (C : Cell F) : C.carrier.Nonempty := by
  refine ⟨C.ζ.symm C.R.q, C.R.q, ?_, rfl⟩
  show ‖C.R.q - C.R.q‖ ≤ C.R.r (Complex.arg (C.R.q - C.R.q))
  rw [sub_self, norm_zero]
  exact (C.R.hpos _).le

theorem conn_of_cover_inter [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hcover : ∀ w : Place ℂ F, ∃ C : A.IdxC, w ∈ (A.cellOf C).carrier)
    (hinter : ∀ (C C' : A.IdxC) (x : Place ℂ F), x ∈ (A.cellOf C).carrier →
      x ∈ (A.cellOf C').carrier → Relation.ReflTransGen
        (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
          E.pair ⟨X, k⟩ = ⟨Y, k'⟩ ∧ x ∈ (A.cellOf X).arc k) C C')
    (C C' : A.IdxC) :
    Relation.ReflTransGen
      (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
        E.pair ⟨X, k⟩ = ⟨Y, k'⟩) C C' := by
  classical
  set Reach : Set A.IdxC := {D | Relation.ReflTransGen E.Adj C D} with hReach
  set U : Set (Place ℂ F) := ⋃ D ∈ Reach, (A.cellOf D).carrier with hU
  set V : Set (Place ℂ F) := ⋃ D ∈ Reachᶜ, (A.cellOf D).carrier with hV
  have hUc : IsClosed U :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun D _ => isClosed_carrier (A.cellOf D)
  have hVc : IsClosed V :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun D _ => isClosed_carrier (A.cellOf D)
  have hdisj : ∀ x ∈ U, x ∉ V := by
    intro x hxU hxV
    obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hxU
    obtain ⟨D', hD', hxD'⟩ := mem_iUnion₂.mp hxV
    exact hD' (Relation.ReflTransGen.trans hD
      (E.reflTransGen_adj_of_star (hinter D D' x hxD hxD')))
  have hcov : ∀ x : Place ℂ F, x ∈ U ∨ x ∈ V := by
    intro x
    obtain ⟨D, hxD⟩ := hcover x
    by_cases hD : D ∈ Reach
    · exact Or.inl (mem_iUnion₂.mpr ⟨D, hD, hxD⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨D, hD, hxD⟩)
  have hcompl : Uᶜ = V := by
    ext x
    constructor
    · intro hx
      exact (hcov x).resolve_left hx
    · intro hx hxU
      exact hdisj x hxU hx
  have hUo : IsOpen U := by
    rw [← isClosed_compl_iff, hcompl]
    exact hVc
  have hUne : U.Nonempty := by
    obtain ⟨x, hx⟩ := carrier_nonempty (A.cellOf C)
    exact ⟨x, mem_iUnion₂.mpr ⟨C, Relation.ReflTransGen.refl, hx⟩⟩
  have hUuniv : U = univ := IsClopen.eq_univ ⟨hUc, hUo⟩ hUne
  obtain ⟨x, hx⟩ := carrier_nonempty (A.cellOf C')
  have hxU : x ∈ U := by
    rw [hUuniv]
    exact mem_univ x
  obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hxU
  show Relation.ReflTransGen E.Adj C C'
  exact Relation.ReflTransGen.trans hD (E.reflTransGen_adj_of_star (hinter D C' x hxD hx))

theorem vertSet_eq : A.VertSet = {v : Place ℂ F | ∃ (C : A.IdxC) (k : Fin (A.cellOf C).R.N),
    v = (A.cellOf C).bdry ((A.cellOf C).R.φs k.castSucc) ∨
      v = (A.cellOf C).bdry ((A.cellOf C).R.φs k.succ)} := by
  ext v
  constructor
  · rintro ⟨⟨⟨C, k⟩, b⟩, rfl⟩
    refine ⟨C, k, ?_⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨C, k, h | h⟩
    · exact ⟨(⟨C, k⟩, false), h.symm⟩
    · exact ⟨(⟨C, k⟩, true), h.symm⟩

theorem card_idxV : Fintype.card A.IdxV = A.VertSet.ncard := by
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_coe_set_eq _

theorem card_arcIdx : Fintype.card A.ArcIdx = ∑ C : A.IdxC, (A.cellOf C).R.N := by
  show Fintype.card (Σ C : A.IdxC, Fin (A.cellOf C).R.N) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

noncomputable def posEquivNeg : E.IdxE ≃ {a : A.ArcIdx // ¬ E.orient a = true} where
  toFun a := ⟨E.pair a.1, by rw [E.horient, a.2]; simp⟩
  invFun a := ⟨E.pair a.1, by rw [E.horient]; simpa using a.2⟩
  left_inv a := Subtype.ext (E.hpair a.1)
  right_inv a := Subtype.ext (E.hpair a.1)

theorem two_mul_card_idxE : 2 * Fintype.card E.IdxE = Fintype.card A.ArcIdx := by
  classical
  have h1 : Fintype.card E.IdxE = Fintype.card {a : A.ArcIdx // E.orient a = true} :=
    Fintype.card_congr (Equiv.refl _)
  have h2 : Fintype.card E.IdxE = Fintype.card {a : A.ArcIdx // ¬ E.orient a = true} :=
    Fintype.card_congr E.posEquivNeg
  have h3 := Fintype.card_subtype_compl (fun a : A.ArcIdx => E.orient a = true)
  have h4 : Fintype.card {a : A.ArcIdx // E.orient a = true} ≤ Fintype.card A.ArcIdx :=
    Fintype.card_subtype_le _
  omega

theorem exists_cellDissection_of_data [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hcover : ∀ w : Place ℂ F, ∃ C : A.IdxC, w ∈ (A.cellOf C).carrier)
    (hinter : ∀ (C C' : A.IdxC) (x : Place ℂ F), x ∈ (A.cellOf C).carrier →
      x ∈ (A.cellOf C').carrier → Relation.ReflTransGen
        (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
          E.pair ⟨X, k⟩ = ⟨Y, k'⟩ ∧ x ∈ (A.cellOf X).arc k) C C')
    (P₀ : Place ℂ F) (S : Finset (Place ℂ F))
    (hd1 : ∀ v ∈ insert P₀ (S : Set (Place ℂ F)), ∃ C : A.IdxC, v ∈ (A.cellOf C).interior')
    (hd2 : ∀ C : A.IdxC, ((A.cellOf C).carrier ∩ (S : Set (Place ℂ F))).Subsingleton)
    (g : ℤ)
    (hd3 : 2 * ({v : Place ℂ F | ∃ (C : A.IdxC) (k : Fin (A.cellOf C).R.N),
        v = (A.cellOf C).bdry ((A.cellOf C).R.φs k.castSucc) ∨
          v = (A.cellOf C).bdry ((A.cellOf C).R.φs k.succ)}.ncard : ℤ)
        - (∑ C : A.IdxC, ((A.cellOf C).R.N : ℤ)) + 2 * (Fintype.card A.IdxC : ℤ)
        = 2 * (2 - 2 * g))
    (hd5 : ∀ v ∈ (S : Set (Place ℂ F)), ∃ C : A.IdxC,
      v ∈ (A.cellOf C).interior' ∧ (A.cellOf C).ζ v = (A.cellOf C).R.q) :
    ∃ 𝒟 : CellDissection F,
      (∀ v ∈ insert P₀ (S : Set (Place ℂ F)), ∃ C : 𝒟.ιC, v ∈ (𝒟.cell C).interior') ∧
      (∀ C : 𝒟.ιC, ((𝒟.cell C).carrier ∩ (S : Set (Place ℂ F))).Subsingleton) ∧
      (Fintype.card 𝒟.ιV : ℤ) - (Fintype.card 𝒟.ιE : ℤ) + (Fintype.card 𝒟.ιC : ℤ)
        = 2 - 2 * g ∧
      (∀ v ∈ (S : Set (Place ℂ F)), ∃ C : 𝒟.ιC,
        v ∈ (𝒟.cell C).interior' ∧ (𝒟.cell C).ζ v = (𝒟.cell C).R.q) ∧
      Function.Injective 𝒟.vert ∧
      (∀ v : 𝒟.ιV, ∃ e : 𝒟.ιE, (𝒟.ends e).1 = v ∨ (𝒟.ends e).2 = v) := by
  have hinter' : ∀ (C C' : A.IdxC) (x : Place ℂ F), x ∈ (A.cellOf C).carrier →
      x ∈ (A.cellOf C').carrier → Relation.ReflTransGen
        (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
          (E.sideOf X k).1 = (E.sideOf Y k').1 ∧ x ∈ (A.cellOf X).arc k) C C' := by
    intro C C' x hC hC'
    refine Relation.ReflTransGen.mono ?_ _ _ (hinter C C' x hC hC')
    rintro X Y ⟨k, k', hp, hx⟩
    exact ⟨k, k', E.sideOf_fst_eq_of_pair hp, hx⟩
  have hconn := E.conn_of_cover_inter hcover hinter
  have hconn' : ∀ C C' : A.IdxC, Relation.ReflTransGen
      (fun X Y : A.IdxC => ∃ (k : Fin (A.cellOf X).R.N) (k' : Fin (A.cellOf Y).R.N),
        (E.sideOf X k).1 = (E.sideOf Y k').1) C C' := by
    intro C C'
    refine Relation.ReflTransGen.mono ?_ _ _ (hconn C C')
    rintro X Y ⟨k, k', hp⟩
    exact ⟨k, k', E.sideOf_fst_eq_of_pair hp⟩
  refine ⟨E.toDissection hcover hinter' hconn', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨C, hC⟩ := hd1 v hv
    refine ⟨A.eqC C, ?_⟩
    show v ∈ (A.cellOf (A.eqC.symm (A.eqC C))).interior'
    rw [A.eqC.symm_apply_apply]
    exact hC
  · intro C
    exact hd2 (A.eqC.symm C)
  · show (Fintype.card (Fin (Fintype.card A.IdxV)) : ℤ)
      - (Fintype.card (Fin (Fintype.card E.IdxE)) : ℤ)
      + (Fintype.card (Fin (Fintype.card A.IdxC)) : ℤ) = 2 - 2 * g
    simp only [Fintype.card_fin]
    have hV : (Fintype.card A.IdxV : ℤ) = ({v : Place ℂ F | ∃ (C : A.IdxC) (k : Fin (A.cellOf C).R.N),
        v = (A.cellOf C).bdry ((A.cellOf C).R.φs k.castSucc) ∨
          v = (A.cellOf C).bdry ((A.cellOf C).R.φs k.succ)}.ncard : ℤ) := by
      rw [card_idxV (A := A), vertSet_eq (A := A)]
    have hE : (2 * Fintype.card E.IdxE : ℤ) = ∑ C : A.IdxC, ((A.cellOf C).R.N : ℤ) := by
      have h := E.two_mul_card_idxE
      rw [card_arcIdx (A := A)] at h
      exact_mod_cast h
    omega
  · intro v hv
    obtain ⟨C, hC1, hC2⟩ := hd5 v hv
    refine ⟨A.eqC C, ?_, ?_⟩
    · show v ∈ (A.cellOf (A.eqC.symm (A.eqC C))).interior'
      rw [A.eqC.symm_apply_apply]
      exact hC1
    · show (A.cellOf (A.eqC.symm (A.eqC C))).ζ v = (A.cellOf (A.eqC.symm (A.eqC C))).R.q
      rw [A.eqC.symm_apply_apply]
      exact hC2
  · exact A.finVert_injective
  · intro v
    obtain ⟨e, he⟩ := E.hends' (A.eqV.symm v)
    refine ⟨E.eqE e, ?_⟩
    rcases he with h | h
    · left
      show A.eqV (E.endsOf (E.eqE.symm (E.eqE e))).1 = v
      rw [E.eqE.symm_apply_apply, h]
      exact A.eqV.apply_symm_apply v
    · right
      show A.eqV (E.endsOf (E.eqE.symm (E.eqE e))).2 = v
      rw [E.eqE.symm_apply_apply, h]
      exact A.eqV.apply_symm_apply v

end EdgeData

end PairedCellFamily

open PairedCellFamily in

theorem PairedCellFamily.exists_cellDissection_of_pairedCellFamily
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (P₀ : Place ℂ F) (S : Finset (Place ℂ F)) :
    ∃ 𝒟 : CellDissection F,
      (∀ v ∈ insert P₀ (S : Set (Place ℂ F)), ∃ C : 𝒟.ιC, v ∈ (𝒟.cell C).interior') ∧
      (∀ C : 𝒟.ιC, ((𝒟.cell C).carrier ∩ (S : Set (Place ℂ F))).Subsingleton) ∧
      (Fintype.card 𝒟.ιV : ℤ) - (Fintype.card 𝒟.ιE : ℤ) + (Fintype.card 𝒟.ιC : ℤ)
        = 2 - 2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) ∧
      (∀ v ∈ (S : Set (Place ℂ F)), ∃ C : 𝒟.ιC,
        v ∈ (𝒟.cell C).interior' ∧ (𝒟.cell C).ζ v = (𝒟.cell C).R.q) ∧
      Function.Injective 𝒟.vert ∧
      (∀ v : 𝒟.ιV, ∃ e : 𝒟.ιE, (𝒟.ends e).1 = v ∨ (𝒟.ends e).2 = v) := by
  obtain ⟨m, cell, pair, orient, hpair, horient, hrev, hcover, hinter, hd1, hd2, hd3, hd5⟩ :=
    AlgebraicCurve.exists_pairedCellFamily F hfg hF P₀ S
  let A : CellFamily F := { IdxC := Fin m, cellOf := cell }
  let E : EdgeData A := ⟨pair, hpair, orient, horient, hrev⟩
  have hcard : Fintype.card A.IdxC = m := Fintype.card_fin m
  have hd3' : 2 * ({v : Place ℂ F | ∃ (C : A.IdxC) (k : Fin (A.cellOf C).R.N),
        v = (A.cellOf C).bdry ((A.cellOf C).R.φs k.castSucc) ∨
          v = (A.cellOf C).bdry ((A.cellOf C).R.φs k.succ)}.ncard : ℤ)
        - (∑ C : A.IdxC, ((A.cellOf C).R.N : ℤ)) + 2 * (Fintype.card A.IdxC : ℤ)
        = 2 * (2 - 2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ)) := by
    rw [hcard]
    exact hd3
  exact E.exists_cellDissection_of_data hcover hinter P₀ S hd1 hd2 _ hd3' hd5

end AlgebraicCurve

theorem AlgebraicCurve.exists_cellDissection
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (P₀ : Place ℂ F) (S : Finset (Place ℂ F)) :
    ∃ 𝒟 : CellDissection F,
      (∀ v ∈ insert P₀ (S : Set (Place ℂ F)), ∃ C : 𝒟.ιC, v ∈ (𝒟.cell C).interior') ∧
      (∀ C : 𝒟.ιC, ((𝒟.cell C).carrier ∩ (S : Set (Place ℂ F))).Subsingleton) ∧
      (Fintype.card 𝒟.ιV : ℤ) - (Fintype.card 𝒟.ιE : ℤ) + (Fintype.card 𝒟.ιC : ℤ)
        = 2 - 2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) ∧
      (∀ v ∈ (S : Set (Place ℂ F)), ∃ C : 𝒟.ιC,
        v ∈ (𝒟.cell C).interior' ∧ (𝒟.cell C).ζ v = (𝒟.cell C).R.q) ∧
      Function.Injective 𝒟.vert ∧
      (∀ v : 𝒟.ιV, ∃ e : 𝒟.ιE, (𝒟.ends e).1 = v ∨ (𝒟.ends e).2 = v) := by
  exact PairedCellFamily.exists_cellDissection_of_pairedCellFamily
    (F := F) (hfg := hfg) (hF := hF) (P₀ := P₀) (S := S)
