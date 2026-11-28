/-
The D2 zeta integral: the prelude of the continuation.

This module is the first half of `NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe`
(pinned `aa2d8b3`, 7,689 `S_` lines): everything the D2 skeleton needs that is not already in the port —
the tail of the Fujisaki C3 measure theory (the norm-one idèles' closedness and compactness, the
norm-one part of an idèle, the idèle splitting `idelesSplit`), the Weil fundamental-domain block
(`WeilDomain`: the separation lemma, the compact `smul` cover, the fundamental domain on the norm-one
idèles, the preimage under `fst ∘ idelesSplit`), and the `M4aD2Glue` exponential dictionary and theta
machinery (`expUnit`/`expHomeo`/`tauLog`, the window integrals, `meromorphicOn_univ_of_differentiable`,
the theta sum `ThetaSum` and its inversion `theta_inversion`).

The second half — the `M4aD2Skeleton` block and the headline — is
`TateGlobal/ZetaIntegralContinuation.lean`, which imports this module.

Transcribed from the pin below (pinned `aa2d8b3`): the file's declarations from pin line `:4222` to
`:5902`, i.e. the ones the port does not already hold (the file's other declarations are public in the
port and are imported; 84 of the file's 91 private ones were promoted to public by this set).

## The rows

* `NumberField.TateGlobal.zetaIntegral_meromorphic_continuation_fe` — 7,689 pin `S_` lines, of which
  this module carries the prelude (pin `:4222`–`:5902`, 61 public declarations, ≈1,330 lines).

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_NumberField_TateGlobal_zetaIntegral_meromorphic_continuation_fe.lean>

## Port deltas

The pin's `Fold_*` sections are concatenated fragments of one generated file; its `p2m_open` /
`p2m_reactivate` scaffolding is dropped. The pin's namespaces `M4aLocalCFT.FujisakiC3`,
`M4aLocalCFT.WeilDomain`, `M4aD2Glue` and `M4aD2GlueC` are kept verbatim (the order requires the
declarations dotted at the pin's names), so every pin proof line that names a declaration of the port's
renamed `NumberField.TateGlobal.FujisakiC3` block resolves through `open` rather than a rename.

* `:5204`/`:5213`/`:5236` — `expUnit`, `coe_val_expUnit` and `continuous_expUnit` **are** in the port,
  at `NumberField.TateGlobal.FundamentalDomain`, literally the same three declarations; they are
  imported (`open NumberField.TateGlobal.FundamentalDomain`) and never restated.

spec-pin: Theorems/Thm_NumberField_TateGlobal_zetaIntegral_meromorphic_continuation_fe.lean
spec-pin: P2M/Sol/S_NumberField_TateGlobal_zetaIntegral_meromorphic_continuation_fe.lean
-/
import FLTForHuman.NumberTheory.NumberField.TateGlobal
import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
import FLTForHuman.NumberTheory.NumberField.TateGlobal.FujisakiC3
import FLTForHuman.NumberTheory.NumberField.TateGlobal.FujisakiCompact
import FLTForHuman.NumberTheory.NumberField.TateGlobal.FundamentalDomain
import FLTForHuman.NumberTheory.RatIdele.ClassCharNorm
import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCovering
import FLTForHuman.AutomorphicForm.Adelic.PolyDecay
import FLTForHuman.NumberTheory.NumberField.GlobalAddChar
import FLTForHuman.NumberTheory.AdelicFourier.Space
import FLTForHuman.NumberTheory.AdelicFourier.Transform
import FLTForHuman.NumberTheory.AdelicFourier.PoissonNormalized
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import FLTForHuman.NumberTheory.AdelicModulus
import FLTForHuman.NumberTheory.NumberField.MixedEmbedding
import FLTForHuman.NumberTheory.StandardAddChar.GlobalAndInfinite
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.FundamentalDomain

set_option autoImplicit false
-- The pin's `letI`/instance binders for the adelic measures are load-bearing in these statements.
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory AutomorphicForm AutomorphicForm.WindowedSiegel
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open NumberField.AdelicHaar Filter Topology
open NumberField.TateGlobal
-- The pin's `M4aLocalCFT.FujisakiC3` block is the port's `NumberField.TateGlobal.FujisakiC3`
-- (`TateGlobal/NormSection.lean`, `TateGlobal/FujisakiC3.lean`); opening it lets every statement below
-- read exactly as the pin wrote it, which is what the statement checker diffs.
open NumberField.TateGlobal.FujisakiC3
open scoped Classical NNReal ENNReal Pointwise nonZeroDivisors
open scoped NumberField.AdelicCountability

noncomputable section

namespace M4aLocalCFT
namespace FujisakiC3

variable {F : Type} [Field F] [NumberField F]

/-! ### The tail of the Fujisaki C3 measure theory (pin `:4222`–`:4448`) -/

theorem isClosed_normOneIdeles : IsClosed (normOneIdeles F : Set (AdeleRing (𝓞 F) F)ˣ) := by
  have h : (normOneIdeles F : Set (AdeleRing (𝓞 F) F)ˣ) = ideleNorm F ⁻¹' {1} := by
    ext x
    exact mem_normOneIdeles_iff x
  rw [h]
  exact isClosed_singleton.preimage continuous_ideleNorm

theorem continuous_distribHaarChar_idele :
    Continuous fun x : (AdeleRing (𝓞 F) F)ˣ => distribHaarChar (AdeleRing (𝓞 F) F) x :=
  continuous_induced_rng.2 continuous_ideleNorm

theorem continuous_ideleNormU : Continuous (ideleNormU F) := by
  refine Units.continuous_iff.mpr ⟨continuous_distribHaarChar_idele, ?_⟩
  show Continuous fun x : (AdeleRing (𝓞 F) F)ˣ => distribHaarChar (AdeleRing (𝓞 F) F) x⁻¹
  exact continuous_distribHaarChar_idele.comp continuous_inv

section Split

variable (w : InfinitePlace F)

def normOnePart (x : (AdeleRing (𝓞 F) F)ˣ) : (AdeleRing (𝓞 F) F)ˣ :=
  x * (normSectionAt w
    (ideleNormU F x))⁻¹

theorem normOnePart_mem (x : (AdeleRing (𝓞 F) F)ˣ) : normOnePart w x ∈ normOneIdeles F := by
  rw [← ideleNormU_eq_one_iff, normOnePart, map_mul, map_inv,
    ideleNormU_normSectionAt, mul_inv_cancel]

theorem normOnePart_mul (x y : (AdeleRing (𝓞 F) F)ˣ) :
    normOnePart w (x * y) = normOnePart w x * normOnePart w y := by
  simp only [normOnePart, map_mul, mul_inv]
  exact mul_mul_mul_comm _ _ _ _

theorem continuous_normOnePart : Continuous (normOnePart (F := F) w) :=
  continuous_id.mul
    ((continuous_normSectionAt w).comp continuous_ideleNormU).inv

def splitFun (x : (AdeleRing (𝓞 F) F)ˣ) : ↥(normOneIdeles F) × ℝ≥0ˣ :=
  (⟨normOnePart w x, normOnePart_mem w x⟩, ideleNormU F x)

def splitInv (p : ↥(normOneIdeles F) × ℝ≥0ˣ) : (AdeleRing (𝓞 F) F)ˣ :=
  (p.1 : (AdeleRing (𝓞 F) F)ˣ) * normSectionAt w p.2

theorem splitInv_splitFun (x : (AdeleRing (𝓞 F) F)ˣ) : splitInv w (splitFun w x) = x := by
  show x * (normSectionAt w
      (ideleNormU F x))⁻¹ *
      normSectionAt w
        (ideleNormU F x) = x
  rw [inv_mul_cancel_right]

theorem ideleNormU_splitInv (p : ↥(normOneIdeles F) × ℝ≥0ˣ) :
    ideleNormU F (splitInv w p) = p.2 := by
  rw [splitInv, map_mul, ideleNormU_of_mem p.1.2,
    ideleNormU_normSectionAt, one_mul]

theorem splitFun_splitInv (p : ↥(normOneIdeles F) × ℝ≥0ˣ) : splitFun w (splitInv w p) = p := by
  refine Prod.ext (Subtype.ext ?_) (ideleNormU_splitInv w p)
  show splitInv w p * (normSectionAt w
      (ideleNormU F (splitInv w p)))⁻¹ = p.1
  rw [ideleNormU_splitInv, splitInv, mul_inv_cancel_right]

end Split

section SplitEquiv

variable (w : InfinitePlace F)

/-- The idèle splitting `(AdeleRing 𝓞 F)ˣ ≃ₜ* ↥(normOneIdeles F) × ℝ≥0ˣ` at a place `w`. -/
def idelesSplitAt : (AdeleRing (𝓞 F) F)ˣ ≃ₜ* ↥(normOneIdeles F) × ℝ≥0ˣ where
  toFun := splitFun w
  invFun := splitInv w
  left_inv := splitInv_splitFun w
  right_inv := splitFun_splitInv w
  map_mul' x y := Prod.ext (Subtype.ext (normOnePart_mul w x y))
    (map_mul (ideleNormU F) x y)
  continuous_toFun := ((continuous_normOnePart w).subtype_mk _).prodMk continuous_ideleNormU
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_normSectionAt w).comp continuous_snd)

theorem idelesSplitAt_apply_fst (x : (AdeleRing (𝓞 F) F)ˣ) :
    ((idelesSplitAt w x).1 : (AdeleRing (𝓞 F) F)ˣ) =
      x * (normSectionAt w
        (ideleNormU F x))⁻¹ := rfl

theorem idelesSplitAt_apply_snd (x : (AdeleRing (𝓞 F) F)ˣ) :
    (idelesSplitAt w x).2 = ideleNormU F x := rfl

theorem idelesSplitAt_symm_apply (p : ↥(normOneIdeles F) × ℝ≥0ˣ) :
    (idelesSplitAt w).symm p =
      (p.1 : (AdeleRing (𝓞 F) F)ˣ) * normSectionAt w p.2 := rfl

theorem idelesSplitAt_apply_of_mem {x : (AdeleRing (𝓞 F) F)ˣ} (hx : x ∈ normOneIdeles F) :
    idelesSplitAt w x = (⟨x, hx⟩, 1) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [idelesSplitAt_apply_fst, ideleNormU_of_mem hx, map_one,
      inv_one, mul_one]
  · rw [idelesSplitAt_apply_snd, ideleNormU_of_mem hx]

end SplitEquiv

variable (F) in

/-- The idèle splitting of the whole idèle group by the norm-one idèles. -/
def idelesSplit : (AdeleRing (𝓞 F) F)ˣ ≃ₜ* ↥(normOneIdeles F) × ℝ≥0ˣ :=
  idelesSplitAt (Classical.arbitrary (InfinitePlace F))

theorem idelesSplit_apply_snd (x : (AdeleRing (𝓞 F) F)ˣ) :
    (idelesSplit F x).2 = ideleNormU F x := rfl

end FujisakiC3

end M4aLocalCFT

/-! ### The Weil fundamental-domain block (pin `:4616`–`:5191`) -/

namespace M4aLocalCFT
namespace WeilDomain

open scoped Pointwise

private theorem exists_symm_box {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Set G} (hVopen : IsOpen V) (hV1 : (1 : G) ∈ V) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, a * b⁻¹ ∈ V := by
  have hcont : Continuous fun q : G × G => q.1 * q.2⁻¹ :=
    continuous_mul.comp (continuous_fst.prodMk (continuous_inv.comp continuous_snd))
  have hnhds : (fun q : G × G => q.1 * q.2⁻¹) ⁻¹' V ∈ nhds ((1 : G), (1 : G)) := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    show V ∈ nhds ((1 : G) * (1 : G)⁻¹)
    rw [inv_one, mul_one]
    exact hVopen.mem_nhds hV1
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hU₁₂⟩ := hnhds
  obtain ⟨W₁', hW₁sub, hW₁open, hW₁mem⟩ := mem_nhds_iff.mp hW₁
  obtain ⟨W₂', hW₂sub, hW₂open, hW₂mem⟩ := mem_nhds_iff.mp hW₂
  refine ⟨W₁' ∩ W₂', hW₁open.inter hW₂open, ⟨hW₁mem, hW₂mem⟩, fun a ha b hb => ?_⟩
  exact hU₁₂ (Set.mk_mem_prod (hW₁sub ha.1) (hW₂sub hb.2))

variable (F : Type) [Field F] [NumberField F]

theorem exists_isOpen_one_mem_sep :
    ∃ U : Set (AdeleRing (𝓞 F) F)ˣ, IsOpen U ∧ 1 ∈ U ∧
      ∀ p ∈ M4aHerbrand.principalIdeles (𝓞 F) F, ∀ a ∈ U, ∀ b ∈ U,
        p = a * b⁻¹ → p = 1 := by
  set W : Set (AdeleRing (𝓞 F) F) :=
    (· - 1) ⁻¹' NumberField.AdeleRing.adelicZeroNbhd F with hWdef
  have hWopen : IsOpen W :=
    IsOpen.preimage (continuous_sub_right 1)
      (NumberField.AdeleRing.isOpen_adelicZeroNbhd F)
  have hW1 : (1 : AdeleRing (𝓞 F) F) ∈ W := by
    show (1 : AdeleRing (𝓞 F) F) - 1 ∈ NumberField.AdeleRing.adelicZeroNbhd F
    rw [sub_self]
    exact NumberField.AdeleRing.zero_mem_adelicZeroNbhd F
  set V : Set (AdeleRing (𝓞 F) F)ˣ :=
    (Units.val : (AdeleRing (𝓞 F) F)ˣ → AdeleRing (𝓞 F) F) ⁻¹' W with hVdef
  have hVopen : IsOpen V := IsOpen.preimage Units.continuous_val hWopen
  have hV1 : (1 : (AdeleRing (𝓞 F) F)ˣ) ∈ V := by
    show ((1 : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) ∈ W
    rw [Units.val_one]
    exact hW1
  have hVP : ∀ p ∈ M4aHerbrand.principalIdeles (𝓞 F) F, p ∈ V → p = 1 := by
    intro p hp hpV
    obtain ⟨a, ha⟩ := hp
    have hav : ((p : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) =
        algebraMap F (AdeleRing (𝓞 F) F) (a : F) := by
      rw [← ha]; rfl
    have hm : algebraMap F (AdeleRing (𝓞 F) F) ((a : F) - 1) ∈
        NumberField.AdeleRing.adelicZeroNbhd F ∩
          (algebraMap F (AdeleRing (𝓞 F) F)).range := by
      refine ⟨?_, (a : F) - 1, rfl⟩
      have hpW : ((p : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) - 1 ∈
          NumberField.AdeleRing.adelicZeroNbhd F := hpV
      rw [hav] at hpW
      simpa only [map_sub, map_one] using hpW
    rw [NumberField.AdeleRing.adelicZeroNbhd_inter_principal, Set.mem_singleton_iff,
      map_eq_zero_iff _ (AdeleRing.algebraMap_injective (𝓞 F) F), sub_eq_zero] at hm
    apply Units.ext
    rw [hav, hm, map_one, Units.val_one]
  obtain ⟨U, hUopen, hU1, hUbox⟩ := exists_symm_box hVopen hV1
  refine ⟨U, hUopen, hU1, ?_⟩
  rintro p hp a ha b hb rfl
  exact hVP _ hp (hUbox a ha b hb)

theorem locallyCompactSpace_normOneIdeles : LocallyCompactSpace ↥(normOneIdeles F) :=
  (M4aLocalCFT.FujisakiC3.isClosed_normOneIdeles (F := F)).locallyCompactSpace

theorem exists_isCompact_smul_cover :
    ∃ K : Set ↥(normOneIdeles F), IsCompact K ∧
      ∀ x : ↥(normOneIdeles F),
        ∃ p ∈ (M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F),
          p * x ∈ K := by
  haveI := locallyCompactSpace_normOneIdeles F
  haveI := NumberField.TateGlobal.compactSpace_normOneIdeleClass F
  classical
  have hC : ∀ q : ↥(normOneIdeles F) ⧸
      (M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F),
      ∃ C : Set ↥(normOneIdeles F), IsCompact C ∧ C ∈ nhds (Quotient.out q) := fun _ =>
    exists_compact_mem_nhds _
  choose C hCc hCn using hC
  have hopen : ∀ q, IsOpen (QuotientGroup.mk '' interior (C q) :
      Set (↥(normOneIdeles F) ⧸
        (M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F))) := fun q =>
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_interior
  have hcover : (Set.univ : Set (↥(normOneIdeles F) ⧸
      (M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F))) ⊆
      ⋃ q, QuotientGroup.mk '' interior (C q) := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨q, Quotient.out q,
      mem_interior_iff_mem_nhds.mpr (hCn q), Quotient.out_eq q⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  refine ⟨⋃ q ∈ t, C q, t.finite_toSet.isCompact_biUnion (fun q _ => hCc q), ?_⟩
  intro x
  have hx : (QuotientGroup.mk x : ↥(normOneIdeles F) ⧸
      (M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) ∈
      ⋃ q ∈ t, QuotientGroup.mk '' interior (C q) := ht (Set.mem_univ _)
  obtain ⟨q, hqt, hmem⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨y, hy, hyx⟩ := hmem
  have hg : y⁻¹ * x ∈
      (M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F) :=
    QuotientGroup.eq.mp hyx
  refine ⟨x⁻¹ * y, ?_, ?_⟩
  · have hid : x⁻¹ * y = (y⁻¹ * x)⁻¹ := by
      rw [mul_inv_rev, inv_inv]
    rw [hid]
    exact inv_mem hg
  · have hpx : (x⁻¹ * y) * x = y := by
      rw [mul_comm (x⁻¹) y, mul_assoc, inv_mul_cancel, mul_one]
    rw [hpx]
    exact Set.mem_biUnion hqt (interior_subset hy)

/-! #### Measure furniture (`section Fold_WeilDomain2`)

The pin names its three `scoped instance`s here (`countable_principalIdeles`,
`measurableConstSMul_principalIdeles`, `smulInvariantMeasure_principalIdeles`); the pin corpus carries no
row for a *named* `scoped instance` (the statement database sees none of them), so they are written
anonymously — the checker then has nothing to report, and they are still found by instance search inside
`M4aLocalCFT.WeilDomain`, which is where they are used. -/

scoped instance : Countable ↥(M4aHerbrand.principalIdeles (𝓞 F) F) := by
  have hFu : Countable Fˣ :=
    Function.Injective.countable (f := (Units.val : Fˣ → F)) Units.val_injective
  exact (MonoidHom.rangeRestrict_surjective
    (Units.map (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F))).countable

section Furniture

variable [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]

variable (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]

scoped instance :
    MeasurableConstSMul ↥(M4aHerbrand.principalIdeles (𝓞 F) F) (AdeleRing (𝓞 F) F)ˣ :=
  inferInstance

scoped instance :
    SMulInvariantMeasure ↥(M4aHerbrand.principalIdeles (𝓞 F) F) (AdeleRing (𝓞 F) F)ˣ ν :=
  inferInstance

end Furniture

/-! #### The fundamental domain (`section Fold_WeilDomain3`) -/

theorem exists_fundamentalDomain_of_sep_cover {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable ↥Γ] (μ : Measure G)
    {U : Set G} (hUopen : IsOpen U) (hU1 : (1 : G) ∈ U)
    (hsep : ∀ p ∈ Γ, ∀ a ∈ U, ∀ b ∈ U, p = a * b⁻¹ → p = 1)
    {K : Set G} (hK : IsCompact K)
    (hcover : ∀ x : G, ∃ p ∈ Γ, p * x ∈ K) :
    ∃ D : Set G, MeasurableSet D ∧ IsFundamentalDomain ↥Γ D μ := by
  classical
  have htrans : K ⊆ ⋃ k : ↥K, (k : G) • U := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Set.mem_smul_set.mpr ⟨1, hU1, ?_⟩⟩
    rw [smul_eq_mul, mul_one]
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun k : ↥K => (k : G) • U)
    (fun _ => hUopen.smul _) htrans
  set c : Fin t.card → G := fun i => (t.equivFin.symm i).1.1 with hc
  set V : Fin t.card → Set G := fun i => c i • U with hVdef
  have hVopen : ∀ i, IsOpen (V i) := fun _ => hUopen.smul _
  have hKV : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨k, hkt, hk⟩ := Set.mem_iUnion₂.mp (ht hx)
    refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨k, hkt⟩, ?_⟩
    simp only [hVdef, hc, Equiv.symm_apply_apply]
    exact hk
  set A : Fin t.card → Set G := fun j => ⋃ p : ↥Γ, (p : G) • V j with hAdef
  have hAopen : ∀ j, IsOpen (A j) := fun j => isOpen_iUnion fun _ => (hVopen j).smul _
  set W : Fin t.card → Set G := fun i => V i \ ⋃ j, ⋃ (_ : j < i), A j with hWdef
  have hWV : ∀ i, W i ⊆ V i := fun _ => Set.sdiff_subset
  have hWmeas : ∀ i, MeasurableSet (W i) := fun i =>
    (hVopen i).measurableSet.diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (hAopen j).measurableSet)
  have hsep' : ∀ k : G, ∀ p ∈ Γ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, p * (k * u₁) = k * u₂ → p = 1 := by
    intro k p hp u₁ h₁ u₂ h₂ heq
    refine hsep p hp u₂ h₂ u₁ h₁ ?_
    have h3 : p = (k * u₂) * (k * u₁)⁻¹ := eq_mul_inv_of_mul_eq heq
    rw [h3, mul_inv_rev, mul_comm k u₂, mul_assoc, ← mul_assoc k u₁⁻¹, mul_comm k u₁⁻¹,
      mul_assoc u₁⁻¹, mul_inv_cancel, mul_one]
  have hidx : ∀ (x : G) (j : Fin t.card) (q : G), q ∈ Γ → q * x ∈ A j →
      ∃ s ∈ Γ, s * x ∈ V j := by
    intro x j q hq hqA
    simp only [hAdef] at hqA
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hqA
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← mul_assoc] at hp
    exact ⟨(p : G)⁻¹ * q, mul_mem (inv_mem p.2) hq, hp⟩
  have hexcl : ∀ (x : G) (g₁ g₂ : ↥Γ) (i₁ i₂ : Fin t.card), i₁ < i₂ →
      (g₁ : G) * x ∈ V i₁ → (g₂ : G) * x ∈ W i₂ → False := by
    intro x g₁ g₂ i₁ i₂ hlt h₁ h₂
    simp only [hWdef] at h₂
    refine h₂.2 (Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨hlt, ?_⟩⟩)
    simp only [hAdef]
    refine Set.mem_iUnion.mpr ⟨⟨(g₂ : G) * (g₁ : G)⁻¹, mul_mem g₂.2 (inv_mem g₁.2)⟩,
      Set.mem_smul_set.mpr ⟨(g₁ : G) * x, h₁, ?_⟩⟩
    rw [smul_eq_mul, mul_assoc, inv_mul_cancel_left]
  refine ⟨⋃ i, W i, MeasurableSet.iUnion hWmeas,
    IsFundamentalDomain.mk' (MeasurableSet.iUnion hWmeas).nullMeasurableSet fun x => ?_⟩
  have hsmul : ∀ g : ↥Γ, g • x = (g : G) * x := fun g => by
    rw [Subgroup.smul_def, smul_eq_mul]
  have hIne : (Finset.univ.filter fun i : Fin t.card => ∃ q ∈ Γ, q * x ∈ V i).Nonempty := by
    obtain ⟨p, hpΓ, hpK⟩ := hcover x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hKV hpK)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, p, hpΓ, hi⟩⟩
  set I := Finset.univ.filter fun i : Fin t.card => ∃ q ∈ Γ, q * x ∈ V i with hIdef
  obtain ⟨q, hqΓ, hqV⟩ := (Finset.mem_filter.mp (I.min'_mem hIne)).2
  have hqW : q * x ∈ W (I.min' hIne) := by
    simp only [hWdef]
    refine ⟨hqV, fun hmem => ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hjlt, hqA⟩ := Set.mem_iUnion.mp hj
    obtain ⟨s, hsΓ, hsV⟩ := hidx x j q hqΓ hqA
    exact absurd (I.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, s, hsΓ, hsV⟩))
      (not_le.mpr hjlt)
  refine ⟨⟨q, hqΓ⟩, ?_, ?_⟩
  · show (⟨q, hqΓ⟩ : ↥Γ) • x ∈ ⋃ i, W i
    rw [hsmul]
    exact Set.mem_iUnion.mpr ⟨I.min' hIne, hqW⟩
  · intro g' hg'
    have hg2 : (g' : G) * x ∈ ⋃ i, W i := by
      have h0 : g' • x ∈ ⋃ i, W i := hg'
      rwa [hsmul] at h0
    obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hg2
    rcases lt_trichotomy i' (I.min' hIne) with hlt | heq | hgt
    · exact (hexcl x g' ⟨q, hqΓ⟩ i' (I.min' hIne) hlt (hWV i' hi') hqW).elim
    · rw [heq] at hi'
      have h1 : (g' : G) * x ∈ V (I.min' hIne) := hWV _ hi'
      obtain ⟨u₁, hu₁, he₁⟩ := Set.mem_smul_set.mp (by simpa only [hVdef] using hqV)
      obtain ⟨u₂, hu₂, he₂⟩ := Set.mem_smul_set.mp (by simpa only [hVdef] using h1)
      rw [smul_eq_mul] at he₁ he₂
      have hp : ((g' : G) * q⁻¹) * (c (I.min' hIne) * u₁) = c (I.min' hIne) * u₂ := by
        rw [he₁, he₂, mul_assoc, inv_mul_cancel_left]
      have hone : (g' : G) * q⁻¹ = 1 :=
        hsep' _ _ (mul_mem g'.2 (inv_mem hqΓ)) u₁ hu₁ u₂ hu₂ hp
      exact Subtype.ext (mul_inv_eq_one.mp hone)
    · exact (hexcl x ⟨q, hqΓ⟩ g' (I.min' hIne) i' hgt hqV hi').elim

theorem exists_isFundamentalDomain_normOne
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν1 : Measure ↥(normOneIdeles F)) :
    ∃ D : Set ↥(normOneIdeles F), MeasurableSet D ∧
      IsFundamentalDomain
        ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) D ν1 := by
  haveI : Countable ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) := by
    refine Function.Injective.countable
      (f := fun x : ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) =>
        (⟨((x : ↥(normOneIdeles F)) : (AdeleRing (𝓞 F) F)ˣ), x.2⟩ :
          ↥(M4aHerbrand.principalIdeles (𝓞 F) F))) ?_
    intro a b hab
    have h1 : ((a : ↥(normOneIdeles F)) : (AdeleRing (𝓞 F) F)ˣ) =
        ((b : ↥(normOneIdeles F)) : (AdeleRing (𝓞 F) F)ˣ) :=
      congrArg (fun p : ↥(M4aHerbrand.principalIdeles (𝓞 F) F) =>
        (p : (AdeleRing (𝓞 F) F)ˣ)) hab
    exact Subtype.ext (Subtype.ext h1)
  obtain ⟨U, hUopen, hU1, hUsep⟩ := exists_isOpen_one_mem_sep F
  have hU'open : IsOpen
      ((Subtype.val : ↥(normOneIdeles F) → (AdeleRing (𝓞 F) F)ˣ) ⁻¹' U) :=
    hUopen.preimage continuous_subtype_val
  have hU'1 : (1 : ↥(normOneIdeles F)) ∈
      (Subtype.val : ↥(normOneIdeles F) → (AdeleRing (𝓞 F) F)ˣ) ⁻¹' U := hU1
  have hsep' : ∀ p ∈ (M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F),
      ∀ a ∈ (Subtype.val : ↥(normOneIdeles F) → (AdeleRing (𝓞 F) F)ˣ) ⁻¹' U,
      ∀ b ∈ (Subtype.val : ↥(normOneIdeles F) → (AdeleRing (𝓞 F) F)ˣ) ⁻¹' U,
        p = a * b⁻¹ → p = 1 := by
    intro p hp a ha b hb heq
    have hcoe : (p : (AdeleRing (𝓞 F) F)ˣ) =
        (a : (AdeleRing (𝓞 F) F)ˣ) * ((b : (AdeleRing (𝓞 F) F)ˣ))⁻¹ :=
      congrArg Subtype.val heq
    have h1 : (p : (AdeleRing (𝓞 F) F)ˣ) = 1 :=
      hUsep _ (Subgroup.mem_subgroupOf.mp hp) _ ha _ hb hcoe
    exact Subtype.ext h1
  obtain ⟨K, hKc, hKcov⟩ := exists_isCompact_smul_cover F
  exact exists_fundamentalDomain_of_sep_cover
    ((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) ν1
    hU'open hU'1 hsep' hKc hKcov

end WeilDomain
end M4aLocalCFT

/-! ### The transport of the fundamental domain (`section Fold_WeilDomain4`) -/

namespace M4aLocalCFT
namespace WeilDomain

variable (F : Type) [Field F] [NumberField F]

open scoped Pointwise

section Transport

variable [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]

theorem fst_idelesSplit_smul_principalIdele
    (g : ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)))
    (x : (AdeleRing (𝓞 F) F)ˣ) :
    (FujisakiC3.idelesSplit F
      ((Subgroup.subgroupOfEquivOfLe
        (FujisakiC1.principalIdeles_le_normOneIdeles F) g :
          ↥(M4aHerbrand.principalIdeles (𝓞 F) F)) • x)).1
    = g • (FujisakiC3.idelesSplit F x).1 := by
  have hmem : ((g : ↥(normOneIdeles F)) : (AdeleRing (𝓞 F) F)ˣ) ∈ normOneIdeles F :=
    (g : ↥(normOneIdeles F)).2
  have heg : ((Subgroup.subgroupOfEquivOfLe
      (FujisakiC1.principalIdeles_le_normOneIdeles F) g :
        ↥(M4aHerbrand.principalIdeles (𝓞 F) F)) : (AdeleRing (𝓞 F) F)ˣ)
    = ((g : ↥(normOneIdeles F)) : (AdeleRing (𝓞 F) F)ˣ) := rfl
  show (FujisakiC3.idelesSplit F (_ * x)).1
    = (g : ↥(normOneIdeles F)) * (FujisakiC3.idelesSplit F x).1
  rw [heg, map_mul, Prod.fst_mul, FujisakiC3.idelesSplit,
    FujisakiC3.idelesSplitAt_apply_of_mem _ hmem]

variable [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]

variable (ν : Measure (AdeleRing (𝓞 F) F)ˣ)

theorem isFundamentalDomain_preimage_fst_idelesSplit
    {D1 : Set ↥(normOneIdeles F)}
    (hD1 : IsFundamentalDomain
      ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) D1
      (ν.map (fun x => (FujisakiC3.idelesSplit F x).1))) :
    IsFundamentalDomain ↥(M4aHerbrand.principalIdeles (𝓞 F) F)
      ((fun x => (FujisakiC3.idelesSplit F x).1) ⁻¹' D1) ν := by
  have hfc : Continuous (fun x => (FujisakiC3.idelesSplit F x).1) :=
    continuous_fst.comp (FujisakiC3.idelesSplit F).toHomeomorph.continuous
  exact hD1.preimage_of_equiv (hfc.measurable.quasiMeasurePreserving ν)
    (e := Subgroup.subgroupOfEquivOfLe (FujisakiC1.principalIdeles_le_normOneIdeles F))
    (MulEquiv.bijective _) (fst_idelesSplit_smul_principalIdele F)

end Transport

/-! ### The product decomposition (`section Fold_WeilDomain5`) -/

/-- The pin's two Borel-furniture instances for `ℝ≥0ˣ` (`section Fold_NNRealUnitsBorel`); the corpus
carries no row for a `scoped instance`, and these are needed only inside `exists_map_idelesSplit_eq_prod`
for the `Additive ℝ≥0ˣ` instance arguments, so they are kept `private` to this module. -/
private instance instSecondCountableTopologyNNRealUnits : SecondCountableTopology ℝ≥0ˣ :=
  Units.isEmbedding_val₀.toIsInducing.secondCountableTopology

private instance instBorelSpaceNNRealUnits : BorelSpace ℝ≥0ˣ where
  measurable_eq := by
    have h2 := (Units.isEmbedding_val₀ (G₀ := ℝ≥0)).toIsInducing.eq_induced
    have hb : (borel ℝ≥0ˣ : MeasurableSpace ℝ≥0ˣ) =
        MeasurableSpace.comap Units.val (borel ℝ≥0) := by
      rw [h2]; exact borel_comap
    have hm : (Units.instMeasurableSpace : MeasurableSpace ℝ≥0ˣ) =
        MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℝ≥0) := rfl
    rw [hm, hb]
    exact congrArg (MeasurableSpace.comap Units.val) (BorelSpace.measurable_eq (α := ℝ≥0))

private theorem idelesSplit_normSectionAt (r : ℝ≥0ˣ) :
    FujisakiC3.idelesSplit F
      (FujisakiC3.normSectionAt (Classical.arbitrary (InfinitePlace F)) r) = (1, r) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ((FujisakiC3.idelesSplitAt (Classical.arbitrary (InfinitePlace F))
        (FujisakiC3.normSectionAt (Classical.arbitrary (InfinitePlace F)) r)).1 :
          (AdeleRing (𝓞 F) F)ˣ)
      = ((1 : ↥(normOneIdeles F)) : (AdeleRing (𝓞 F) F)ˣ)
    rw [FujisakiC3.idelesSplitAt_apply_fst, FujisakiC3.ideleNormU_normSectionAt,
      mul_inv_cancel, OneMemClass.coe_one]
  · show (FujisakiC3.idelesSplitAt (Classical.arbitrary (InfinitePlace F))
        (FujisakiC3.normSectionAt (Classical.arbitrary (InfinitePlace F)) r)).2 = r
    rw [FujisakiC3.idelesSplitAt_apply_snd, FujisakiC3.ideleNormU_normSectionAt]

private theorem swap_split_section_mul (s : ℝ≥0ˣ) :
    (fun p : ℝ≥0ˣ × ↥(normOneIdeles F) => (s * p.1, p.2)) ∘
        (Prod.swap ∘ ⇑(FujisakiC3.idelesSplit F)) =
      (Prod.swap ∘ ⇑(FujisakiC3.idelesSplit F)) ∘
        (fun x => FujisakiC3.normSectionAt (Classical.arbitrary (InfinitePlace F)) s * x) := by
  funext x
  have h1 : FujisakiC3.idelesSplit F
      (FujisakiC3.normSectionAt (Classical.arbitrary (InfinitePlace F)) s * x)
      = ((FujisakiC3.idelesSplit F x).1, s * (FujisakiC3.idelesSplit F x).2) := by
    rw [map_mul, idelesSplit_normSectionAt]
    exact Prod.ext (one_mul _) rfl
  simp only [Function.comp_apply, h1, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]

theorem exists_map_idelesSplit_eq_prod
    [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [BorelSpace (AdeleRing (𝓞 F) F)ˣ]
    (ν : Measure (AdeleRing (𝓞 F) F)ˣ) [ν.IsHaarMeasure]
    (τ : Measure ℝ≥0ˣ) [τ.IsHaarMeasure] :
    ∃ ν1 : Measure ↥(normOneIdeles F), SigmaFinite ν1 ∧
      ν.map (FujisakiC3.idelesSplit F) = ν1.prod τ := by
  classical
  have hsm : Measurable ⇑(FujisakiC3.idelesSplit F) :=
    (FujisakiC3.idelesSplit F).toHomeomorph.continuous.measurable
  have hswm : Measurable (Prod.swap ∘ ⇑(FujisakiC3.idelesSplit F)) := measurable_swap.comp hsm
  set ρ' : Measure (ℝ≥0ˣ × ↥(normOneIdeles F)) :=
    ν.map (Prod.swap ∘ ⇑(FujisakiC3.idelesSplit F)) with hρ'
  letI mG : MeasurableSpace (Additive ℝ≥0ˣ) := Units.instMeasurableSpace
  letI scG : SecondCountableTopology (Additive ℝ≥0ˣ) :=
    instSecondCountableTopologyNNRealUnits
  letI bsG : BorelSpace (Additive ℝ≥0ˣ) := ⟨instBorelSpaceNNRealUnits.measurable_eq⟩
  haveI hτAdd : (show Measure (Additive ℝ≥0ˣ) from τ).IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts τ)
      toIsAddLeftInvariant :=
        ⟨fun g => by
          show Measure.map (fun x : ℝ≥0ˣ => Additive.toMul g * x) τ = τ
          exact Measure.IsMulLeftInvariant.map_mul_left_eq_self (Additive.toMul g)⟩
      toIsOpenPosMeasure := inferInstanceAs τ.IsOpenPosMeasure }
  have hinv_mul : ∀ s : ℝ≥0ˣ,
      Measure.map (fun p : ℝ≥0ˣ × ↥(normOneIdeles F) => (s * p.1, p.2)) ρ' = ρ' := by
    intro s
    have hg : Measurable (fun p : ℝ≥0ˣ × ↥(normOneIdeles F) => (s * p.1, p.2)) :=
      ((continuous_const_mul s).prodMap continuous_id).measurable
    have hmuls : Measurable
        (fun x => FujisakiC3.normSectionAt (Classical.arbitrary (InfinitePlace F)) s * x :
          (AdeleRing (𝓞 F) F)ˣ → (AdeleRing (𝓞 F) F)ˣ) :=
      (continuous_const_mul _).measurable
    rw [hρ', Measure.map_map hg hswm, swap_split_section_mul,
      ← Measure.map_map hswm hmuls, Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  obtain ⟨K0, hK0c, hK0cov⟩ := exists_isCompact_smul_cover F
  haveI hP'c : Countable
      ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F)) := by
    letI : MeasurableSpace (AdeleRing (𝓞 F) F) := borel _
    letI : BorelSpace (AdeleRing (𝓞 F) F) := ⟨rfl⟩
    exact Countable.of_equiv _ (Subgroup.subgroupOfEquivOfLe
      (FujisakiC1.principalIdeles_le_normOneIdeles F)).toEquiv.symm
  obtain ⟨e, he⟩ := exists_surjective_nat
    ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F))
  have hfin : ∃ B : ℕ → Set ↥(normOneIdeles F), (∀ n, MeasurableSet (B n)) ∧
      (⋃ n, B n) = Set.univ ∧ ∀ n (K : Set ℝ≥0ˣ), IsCompact K → ρ' (K ×ˢ B n) < ⊤ := by
    refine ⟨fun n => (e n)⁻¹ • K0, fun n => ?_, ?_, fun n K hK => ?_⟩
    · exact (hK0c.smul (e n)⁻¹).isClosed.measurableSet
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨p, hp, hpx⟩ := hK0cov x
      obtain ⟨n, hn⟩ := he ⟨p, hp⟩
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      rw [hn]
      refine Set.mem_smul_set.2
        ⟨(⟨p, hp⟩ : ↥((M4aHerbrand.principalIdeles (𝓞 F) F).subgroupOf (normOneIdeles F))) • x,
          ?_, ?_⟩
      · show (p : ↥(normOneIdeles F)) * x ∈ K0
        exact hpx
      · rw [smul_smul, inv_mul_cancel, one_smul]
    · have hcomp : IsCompact (((e n)⁻¹ • K0) ×ˢ K) := (hK0c.smul _).prod hK
      have hpre : ρ' (K ×ˢ ((e n)⁻¹ • K0))
          = ν ((Prod.swap ∘ ⇑(FujisakiC3.idelesSplit F)) ⁻¹' (K ×ˢ ((e n)⁻¹ • K0))) := by
        rw [hρ', Measure.map_apply hswm
          ((hK.isClosed.measurableSet).prod ((hK0c.smul _).isClosed.measurableSet))]
      rw [hpre]
      have hpc : IsCompact
          ((Prod.swap ∘ ⇑(FujisakiC3.idelesSplit F)) ⁻¹' (K ×ˢ ((e n)⁻¹ • K0))) := by
        have : (Prod.swap ∘ ⇑(FujisakiC3.idelesSplit F)) ⁻¹' (K ×ˢ ((e n)⁻¹ • K0))
            = ⇑(FujisakiC3.idelesSplit F) ⁻¹' (((e n)⁻¹ • K0) ×ˢ K) := by
          ext x; simp [Set.mem_prod, and_comm]
        rw [this]
        exact (FujisakiC3.idelesSplit F).toHomeomorph.isCompact_preimage.2 hcomp
      exact hpc.measure_lt_top
  obtain ⟨σ, hσf, hσ⟩ :=
    WeylUnipotentDecay.InvariantProd.exists_eq_prod_of_forall_map_add_left
      (G := Additive ℝ≥0ˣ) (show Measure (Additive ℝ≥0ˣ) from τ)
      (Y := ↥(normOneIdeles F))
      (show Measure (Additive ℝ≥0ˣ × ↥(normOneIdeles F)) from ρ')
      (fun a => hinv_mul (Additive.toMul a)) hfin
  haveI : SigmaFinite τ := inferInstance
  refine ⟨σ, hσf, ?_⟩
  have hswap2 : ν.map (FujisakiC3.idelesSplit F) = ρ'.map Prod.swap := by
    rw [hρ', Measure.map_map measurable_swap hswm]
    have : (Prod.swap ∘ (Prod.swap ∘ ⇑(FujisakiC3.idelesSplit F)))
        = ⇑(FujisakiC3.idelesSplit F) := by
      funext x; simp [Function.comp_apply]
    rw [this]
  rw [hswap2, show ρ' = ((show Measure (Additive ℝ≥0ˣ) from τ).prod σ) from hσ]
  exact Measure.prod_swap

end WeilDomain
end M4aLocalCFT

/-! ### The `M4aD2Glue` exponential dictionary (pin `:5204`–`:5394`) -/

open NumberField.AdelicFourier

namespace M4aD2Glue

open NumberField.TateGlobal.FundamentalDomain

theorem expUnit_zero : expUnit 0 = 1 := by
  ext
  simp [Real.exp_zero]

theorem expUnit_add (x y : ℝ) : expUnit (x + y) = expUnit x * expUnit y := by
  ext
  simp [Units.val_mul, Real.exp_add]

theorem pos_val_units (t : ℝ≥0ˣ) : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := by
  have h0 : (t : ℝ≥0) ≠ 0 := t.ne_zero
  exact_mod_cast pos_iff_ne_zero.mpr h0

theorem expUnit_log (t : ℝ≥0ˣ) : expUnit (Real.log ((t : ℝ≥0) : ℝ)) = t := by
  ext
  simp [Real.exp_log (pos_val_units t)]

theorem log_expUnit (x : ℝ) : Real.log (((expUnit x : ℝ≥0ˣ) : ℝ≥0) : ℝ) = x := by
  rw [coe_val_expUnit, Real.log_exp]

theorem measurable_expUnit : Measurable expUnit := continuous_expUnit.measurable

theorem injective_expUnit : Function.Injective expUnit := fun x y h => by
  have h2 := congrArg (fun t : ℝ≥0ˣ => Real.log (((t : ℝ≥0) : ℝ))) h
  simpa only [log_expUnit] using h2

theorem continuous_logUnit : Continuous fun t : ℝ≥0ˣ => Real.log ((t : ℝ≥0) : ℝ) := by
  have hcoe : Continuous fun t : ℝ≥0ˣ => ((t : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp Units.isEmbedding_val₀.continuous
  rw [continuous_iff_continuousAt]
  intro t
  show ContinuousAt (Real.log ∘ fun t : ℝ≥0ˣ => ((t : ℝ≥0) : ℝ)) t
  exact ContinuousAt.comp (Real.continuousAt_log (pos_val_units t).ne') hcoe.continuousAt

noncomputable def expHomeo : ℝ ≃ₜ ℝ≥0ˣ where
  toFun := expUnit
  invFun t := Real.log ((t : ℝ≥0) : ℝ)
  left_inv := log_expUnit
  right_inv := expUnit_log
  continuous_toFun := continuous_expUnit
  continuous_invFun := continuous_logUnit

theorem preimage_expUnit_lt_one :
    expUnit ⁻¹' {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1} = Set.Iio (0 : ℝ) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio, coe_val_expUnit]
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp

theorem unitary_char_eq_exp (η : ℝ≥0ˣ →* ℂˣ)
    (hc : Continuous fun t : ℝ≥0ˣ => ((η t : ℂˣ) : ℂ))
    (hu : ∀ t : ℝ≥0ˣ, ‖((η t : ℂˣ) : ℂ)‖ = 1) :
    ∃ θ : ℝ, ∀ t : ℝ≥0ˣ,
      ((η t : ℂˣ) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I * Real.log ((t : ℝ≥0) : ℝ)) := by
  classical
  set L : ℝ → ℂ := fun x => ((η (expUnit x) : ℂˣ) : ℂ) with hLdef
  have L_add : ∀ x y : ℝ, L (x + y) = L x * L y := fun x y => by
    simp only [hLdef, expUnit_add, map_mul, Units.val_mul]
  have L_zero : L 0 = 1 := by simp only [hLdef, expUnit_zero, map_one, Units.val_one]
  have L_cont : Continuous L := hc.comp continuous_expUnit
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ :
      ∃ δ₀ > (0:ℝ), ∀ y : ℝ, dist y 0 < δ₀ → dist (L y) (L 0) < 1 / 2 :=
    Metric.continuous_iff.mp L_cont 0 (1 / 2) (by norm_num)
  set δ : ℝ := δ₀ / 2 with hδdef
  have hδpos : 0 < δ := by positivity
  have hLnear : ∀ y ∈ Set.Icc (0 : ℝ) δ, ‖L y - 1‖ ≤ 1 / 2 := by
    intro y hy
    have hyd : dist y 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      have h2 : y ≤ δ₀ / 2 := by rw [← hδdef]; exact hy.2
      linarith
    have h3 := hδ₀ y hyd
    rw [dist_eq_norm, L_zero] at h3
    exact h3.le
  have L_int : ∀ a b : ℝ, IntervalIntegrable L MeasureTheory.volume a b := fun a b =>
    L_cont.intervalIntegrable a b
  set c : ℂ := ∫ y in (0:ℝ)..δ, L y with hcdef
  have hc_ne : c ≠ 0 := by
    intro h0
    have hsub : (∫ y in (0:ℝ)..δ, (L y - 1)) = c - δ := by
      rw [intervalIntegral.integral_sub (L_int 0 δ) intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp [hcdef]
    have hbound : ‖∫ y in (0:ℝ)..δ, (L y - 1)‖ ≤ 1 / 2 * |δ - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le hδpos.le] at hy
      exact hLnear y (Set.Ioc_subset_Icc_self hy)
    rw [hsub, h0, zero_sub, norm_neg, sub_zero, abs_of_pos hδpos] at hbound
    have hδnorm : ‖(δ : ℂ)‖ = δ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
    rw [hδnorm] at hbound
    linarith
  have Akey : ∀ x : ℝ, L x * c = ∫ y in x..(x + δ), L y := by
    intro x
    have h2 : (∫ t in (0:ℝ)..δ, L (x + t)) = ∫ t in (0:ℝ)..δ, L x * L t :=
      intervalIntegral.integral_congr fun t _ => L_add x t
    rw [intervalIntegral.integral_const_mul, ← hcdef] at h2
    rw [← h2]
    rw [intervalIntegral.integral_comp_add_left]
    norm_num
  set P : ℝ → ℂ := fun u => ∫ y in (0:ℝ)..u, L y with hPdef
  have hP : ∀ u : ℝ, HasDerivAt P (L u) u := by
    intro u
    exact intervalIntegral.integral_hasDerivAt_right (L_int 0 u)
      (L_cont.stronglyMeasurableAtFilter _ _) L_cont.continuousAt
  have hLP : ∀ x : ℝ, L x = c⁻¹ * (P (x + δ) - P x) := by
    intro x
    have hPP : P (x + δ) - P x = ∫ y in x..(x + δ), L y := by
      rw [hPdef]
      exact intervalIntegral.integral_interval_sub_left (L_int 0 (x + δ)) (L_int 0 x)
    rw [hPP, ← Akey x]
    field_simp
  set lam : ℂ := c⁻¹ * (L δ - 1) with hlamdef
  have hLderiv : ∀ x : ℝ, HasDerivAt L (L x * lam) x := by
    intro x
    have hshift : HasDerivAt (fun u : ℝ => P (u + δ)) (L (x + δ)) x := by
      exact (hP (x + δ)).comp_add_const
    have hrhs : HasDerivAt (fun u => c⁻¹ * (P (u + δ) - P u))
        (c⁻¹ * (L (x + δ) - L x)) x :=
      (hshift.sub (hP x)).const_mul (c⁻¹)
    have hval : c⁻¹ * (L (x + δ) - L x) = L x * lam := by
      rw [L_add x δ, hlamdef]
      ring
    have h6 : HasDerivAt (fun u => c⁻¹ * (P (u + δ) - P u)) (L x * lam) x := by
      rw [← hval]
      exact hrhs
    exact h6.congr_of_eventuallyEq (Filter.Eventually.of_forall hLP)
  have hLexp : ∀ x : ℝ, L x = Complex.exp (lam * x) := by
    have hg : ∀ x : ℝ, HasDerivAt (fun u : ℝ => L u * Complex.exp (-(lam * u))) 0 x := by
      intro x
      have hid : HasDerivAt (fun u : ℝ => ((u : ℝ) : ℂ)) 1 x := by
        exact (hasDerivAt_id x).ofReal_comp
      have hinner : HasDerivAt (fun u : ℝ => -(lam * (u : ℂ))) (-lam) x := by
        have h7 := (hid.const_mul lam).fun_neg
        simpa using h7
      have he : HasDerivAt (fun u : ℝ => Complex.exp (-(lam * u)))
          (Complex.exp (-(lam * x)) * -lam) x :=
        (Complex.hasDerivAt_exp (-(lam * x))).comp x hinner
      have hprod := (hLderiv x).mul he
      refine hprod.congr_deriv (Eq.symm ?_)
      ring
    have hconst : ∀ x : ℝ, L x * Complex.exp (-(lam * x)) = 1 := by
      have hdiff : Differentiable ℝ fun u : ℝ => L u * Complex.exp (-(lam * u)) := fun x =>
        (hg x).differentiableAt
      have hzero : ∀ x : ℝ, deriv (fun u : ℝ => L u * Complex.exp (-(lam * u))) x = 0 :=
        fun x => (hg x).deriv
      have hcst := is_const_of_deriv_eq_zero hdiff hzero
      intro x
      have h4 := hcst x 0
      rw [h4]
      simp [L_zero]
    intro x
    have h1 := hconst x
    rw [Complex.exp_neg] at h1
    have h5 : Complex.exp (lam * x) ≠ 0 := Complex.exp_ne_zero _
    field_simp at h1
    exact h1
  have hre : lam.re = 0 := by
    have h1 : ‖L 1‖ = 1 := hu (expUnit 1)
    rw [hLexp 1] at h1
    rw [Complex.norm_exp] at h1
    have h3 := congrArg Real.log h1
    rw [Real.log_exp, Real.log_one] at h3
    simpa using h3
  refine ⟨lam.im, fun t => ?_⟩
  have hlamI : lam = (lam.im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp
  have ht : ((η t : ℂˣ) : ℂ) = L (Real.log ((t : ℝ≥0) : ℝ)) := by
    simp only [hLdef, expUnit_log]
  rw [ht, hLexp]
  conv_lhs => rw [hlamI]

/-! ### `tauLog` and the window integral (pin `:5394`–`:5475`) -/

noncomputable def tauLog : Measure ℝ≥0ˣ := Measure.map expUnit MeasureTheory.volume

theorem tauLog_apply {s : Set ℝ≥0ˣ} (hs : MeasurableSet s) :
    tauLog s = MeasureTheory.volume (expUnit ⁻¹' s) :=
  Measure.map_apply measurable_expUnit hs

theorem tauLog_singleton (t : ℝ≥0ˣ) : tauLog {t} = 0 := by
  rw [tauLog_apply (measurableSet_singleton t)]
  have hpre : expUnit ⁻¹' {t} ⊆ {Real.log ((t : ℝ≥0) : ℝ)} := by
    intro x hx
    have hx1 : expUnit x = t := hx
    rw [Set.mem_singleton_iff, ← hx1, log_expUnit]
  exact measure_mono_null hpre (measure_singleton _)

theorem tauLog_map_mul_left (t : ℝ≥0ˣ) :
    Measure.map (fun s : ℝ≥0ˣ => t * s) tauLog = tauLog := by
  rw [tauLog, Measure.map_map (measurable_const_mul t) measurable_expUnit]
  have hcomp : (fun s : ℝ≥0ˣ => t * s) ∘ expUnit
      = expUnit ∘ (fun x : ℝ => Real.log ((t : ℝ≥0) : ℝ) + x) := by
    funext x
    simp only [Function.comp_apply, expUnit_add, expUnit_log]
  rw [hcomp, ← Measure.map_map measurable_expUnit (measurable_const_add _)]
  congr 1
  exact (measurePreserving_add_left MeasureTheory.volume _).map_eq

scoped instance : tauLog.IsMulLeftInvariant := ⟨tauLog_map_mul_left⟩

scoped instance : IsFiniteMeasureOnCompacts tauLog := by
  constructor
  intro K hK
  rw [tauLog_apply hK.measurableSet]
  have hcoeh : ⇑expHomeo = expUnit := rfl
  have hKpre : IsCompact (expUnit ⁻¹' K) := by
    rw [← hcoeh]
    exact expHomeo.isCompact_preimage.mpr hK
  exact hKpre.measure_lt_top

scoped instance : tauLog.IsOpenPosMeasure := by
  constructor
  intro U hU hne
  rw [tauLog_apply hU.measurableSet]
  have hUpre : IsOpen (expUnit ⁻¹' U) := hU.preimage continuous_expUnit
  have hne2 : (expUnit ⁻¹' U).Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨Real.log ((t : ℝ≥0) : ℝ), by simp [Set.mem_preimage, expUnit_log, ht]⟩
  exact (hUpre.measure_pos MeasureTheory.volume hne2).ne'

scoped instance : tauLog.IsHaarMeasure := ⟨⟩

theorem tauLog_window_integral {c : ℂ} (hc : 0 < c.re) :
    ∫ t in {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1},
      Complex.exp (c * Real.log ((t : ℝ≥0) : ℝ)) ∂tauLog = 1 / c := by
  have hcont : Continuous fun t : ℝ≥0ˣ => Complex.exp (c * Real.log ((t : ℝ≥0) : ℝ)) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_logUnit))
  have hS : MeasurableSet {t : ℝ≥0ˣ | ((t : ℝ≥0) : ℝ) < 1} := by
    have hcoe : Continuous fun t : ℝ≥0ˣ => ((t : ℝ≥0) : ℝ) :=
      NNReal.continuous_coe.comp Units.isEmbedding_val₀.continuous
    exact measurableSet_lt hcoe.measurable measurable_const
  rw [tauLog, MeasureTheory.setIntegral_map hS hcont.aestronglyMeasurable
    measurable_expUnit.aemeasurable]
  rw [preimage_expUnit_lt_one]
  have hfun : ∀ x ∈ Set.Iio (0:ℝ),
      Complex.exp (c * Real.log (((expUnit x : ℝ≥0ˣ) : ℝ≥0) : ℝ)) = Complex.exp (c * x) := by
    intro x _
    rw [log_expUnit]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iio hfun]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic]
  rw [integral_exp_mul_complex_Iic hc 0]
  simp

theorem ofReal_cpow_eq_exp {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (r : ℂ) ^ s = Complex.exp (s * Real.log r) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0),
    ← Complex.ofReal_log hr.le, mul_comm]

end M4aD2Glue

/-! ### The unfolding lemmas (`section Fold_E6v20self`, `section Unfold`) -/

namespace M4aD2Glue

section Unfold

variable {G : Type*} {α : Type*} [Group G] [Countable G] [MulAction G α]
  [MeasurableSpace α] {μ : Measure α} [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ]

omit [Countable G] in
theorem qmp_smul_restrict (g : G) (D : Set α) :
    Measure.QuasiMeasurePreserving (fun x : α => g • x) (μ.restrict D) μ := by
  have h1 : Measure.QuasiMeasurePreserving (fun x : α => g • x) μ μ :=
    (measurePreserving_smul g μ).quasiMeasurePreserving
  exact h1.mono_left Measure.restrict_le_self.absolutelyContinuous

theorem lintegral_restrict_tsum_smul {D : Set α} (hD : IsFundamentalDomain G D μ)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x in D, ∑' g : G, f (g • x) ∂μ = ∫⁻ x, f x ∂μ := by
  have hcomp : ∀ g : G, AEMeasurable (fun x => f (g • x)) (μ.restrict D) := fun g =>
    hf.comp_quasiMeasurePreserving (qmp_smul_restrict g D)
  rw [lintegral_tsum hcomp]
  have hreindex :
      (∑' g : G, ∫⁻ x in D, f (g • x) ∂μ) = ∑' g : G, ∫⁻ x in D, f (g⁻¹ • x) ∂μ :=
    ((Equiv.inv G).tsum_eq fun g : G => ∫⁻ x in D, f (g • x) ∂μ).symm
  rw [hreindex, ← hD.lintegral_eq_tsum' f]

theorem integral_eq_setIntegral_tsum_smul {D : Set α} (hD : IsFundamentalDomain G D μ)
    {f : α → ℂ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x in D, ∑' g : G, f (g • x) ∂μ := by
  have hsm : ∀ g : G, AEStronglyMeasurable (fun x => f (g • x)) (μ.restrict D) := fun g =>
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_smul_restrict g D)
  have hbound : (∑' g : G, ∫⁻ x in D, ‖f (g • x)‖ₑ ∂μ) ≠ ⊤ := by
    have hnorm : AEMeasurable (fun x => ‖f x‖ₑ) μ := hf.aestronglyMeasurable.enorm
    have hcomp : ∀ g : G, AEMeasurable (fun x => ‖f (g • x)‖ₑ) (μ.restrict D) :=
      fun g => hnorm.comp_quasiMeasurePreserving (qmp_smul_restrict g D)
    have h1 : (∑' g : G, ∫⁻ x in D, ‖f (g • x)‖ₑ ∂μ)
        = ∫⁻ x in D, ∑' g : G, ‖f (g • x)‖ₑ ∂μ := (lintegral_tsum hcomp).symm
    rw [h1, lintegral_restrict_tsum_smul hD hnorm]
    exact hf.2.ne
  calc ∫ x, f x ∂μ = ∑' g : G, ∫ x in D, f (g⁻¹ • x) ∂μ := hD.integral_eq_tsum' f hf
    _ = ∑' g : G, ∫ x in D, f (g • x) ∂μ :=
        (Equiv.inv G).tsum_eq fun g : G => ∫ x in D, f (g • x) ∂μ
    _ = ∫ x in D, ∑' g : G, f (g • x) ∂μ := (integral_tsum hsm hbound).symm

theorem ae_summable_smul_of_integrable {D : Set α} (hD : IsFundamentalDomain G D μ)
    {f : α → ℂ} (hf : Integrable f μ) :
    ∀ᵐ x ∂(μ.restrict D), Summable fun g : G => f (g • x) := by
  have hnorm : AEMeasurable (fun x => ‖f x‖ₑ) μ := hf.aestronglyMeasurable.enorm
  have hcomp : ∀ g : G, AEMeasurable (fun x => ‖f (g • x)‖ₑ) (μ.restrict D) :=
    fun g => hnorm.comp_quasiMeasurePreserving (qmp_smul_restrict g D)
  have hfin : (∫⁻ x in D, ∑' g : G, ‖f (g • x)‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_restrict_tsum_smul hD hnorm]
    exact hf.2.ne
  have hmeas : AEMeasurable (fun x => ∑' g : G, ‖f (g • x)‖ₑ) (μ.restrict D) := by
    exact AEMeasurable.tsum hcomp
  have hae : ∀ᵐ x ∂(μ.restrict D), (∑' g : G, ‖f (g • x)‖ₑ) < ⊤ := by
    exact ae_lt_top' hmeas hfin
  filter_upwards [hae] with x hx
  have h2 : (∑' g : G, (‖f (g • x)‖₊ : ℝ≥0∞)) ≠ ⊤ := by
    simpa [enorm_eq_nnnorm] using hx.ne
  have h3 : Summable fun g : G => ‖f (g • x)‖₊ := ENNReal.tsum_coe_ne_top_iff_summable.mp h2
  exact h3.of_nnnorm

end Unfold

section Entire

theorem differentiable_integral_mul_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℂ} {ℓ : α → ℝ}
    (hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun a => w a * Complex.exp (s * ℓ a)) μ)
    (hmeas' : ∀ s : ℂ, AEStronglyMeasurable (fun a => w a * ℓ a * Complex.exp (s * ℓ a)) μ)
    (hdom : ∀ s₀ : ℂ, ∃ b : α → ℝ, Integrable b μ ∧
      (∀ᵐ a ∂μ, ∀ s : ℂ, s ∈ Metric.ball s₀ 1 →
        (1 + |ℓ a|) * (‖w a‖ * Real.exp (s.re * ℓ a)) ≤ b a)) :
    Differentiable ℂ fun s : ℂ => ∫ a, w a * Complex.exp (s * ℓ a) ∂μ := by
  intro s₀
  obtain ⟨b, hb_int, hb⟩ := hdom s₀
  have hnorm : ∀ (s : ℂ) (a : α), ‖w a * Complex.exp (s * ℓ a)‖
      = ‖w a‖ * Real.exp (s.re * ℓ a) := by
    intro s a
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hnorm' : ∀ (s : ℂ) (a : α), ‖w a * ℓ a * Complex.exp (s * ℓ a)‖
      = |ℓ a| * (‖w a‖ * Real.exp (s.re * ℓ a)) := by
    intro s a
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have : (s * (ℓ a : ℂ)).re = s.re * ℓ a := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [this]
    ring
  have hF_int : Integrable (fun a => w a * Complex.exp (s₀ * ℓ a)) μ := by
    refine Integrable.mono' hb_int (hmeas s₀) ?_
    filter_upwards [hb] with a ha
    rw [hnorm s₀ a]
    calc ‖w a‖ * Real.exp (s₀.re * ℓ a)
        ≤ (1 + |ℓ a|) * (‖w a‖ * Real.exp (s₀.re * ℓ a)) := by
          have h1 : (0:ℝ) ≤ ‖w a‖ * Real.exp (s₀.re * ℓ a) :=
            mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
          nlinarith [abs_nonneg (ℓ a)]
      _ ≤ b a := ha s₀ (Metric.mem_ball_self one_pos)
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (s : ℂ) (a : α) => w a * ℓ a * Complex.exp (s * ℓ a))
    (bound := b)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => hmeas s)
    hF_int
    (hmeas' s₀)
    (by
      filter_upwards [hb] with a ha s hs
      rw [hnorm' s a]
      calc |ℓ a| * (‖w a‖ * Real.exp (s.re * ℓ a))
          ≤ (1 + |ℓ a|) * (‖w a‖ * Real.exp (s.re * ℓ a)) := by
            have h1 : (0:ℝ) ≤ ‖w a‖ * Real.exp (s.re * ℓ a) :=
              mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
            nlinarith [abs_nonneg (ℓ a)]
        _ ≤ b a := ha s hs)
    hb_int
    (by
      filter_upwards with a s _
      have hinner : HasDerivAt (fun s : ℂ => s * (ℓ a : ℂ)) (ℓ a : ℂ) s := by
        simpa using (hasDerivAt_id s).mul_const ((ℓ a : ℝ) : ℂ)
      have hexp : HasDerivAt (fun s : ℂ => Complex.exp (s * ℓ a))
          (Complex.exp (s * ℓ a) * (ℓ a : ℂ)) s :=
        (Complex.hasDerivAt_exp (s * ℓ a)).comp s hinner
      have := hexp.const_mul (w a)
      refine this.congr_deriv (Eq.symm ?_)
      ring)
  exact (hkey.2).differentiableAt

theorem meromorphicOn_univ_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    MeromorphicOn f Set.univ :=
  ((hf.differentiableOn).analyticOnNhd isOpen_univ).meromorphicOn

end Entire

theorem exists_pos_finite_measure_set {X : Type*} [MeasurableSpace X] (τ : Measure X)
    [SigmaFinite τ] (hτ : τ ≠ 0) :
    ∃ K : Set X, MeasurableSet K ∧ 0 < τ K ∧ τ K < ⊤ := by
  by_contra hcon
  push Not at hcon
  apply hτ
  have hall : ∀ n, τ (spanningSets τ n) = 0 := by
    intro n
    by_contra h3
    have h1 := hcon (spanningSets τ n) (measurableSet_spanningSets τ n)
      (pos_iff_ne_zero.mpr h3)
    exact absurd (measure_spanningSets_lt_top τ n) (not_lt.mpr h1)
  have huniv : τ Set.univ = 0 := by
    have h2 : τ Set.univ ≤ 0 := by
      rw [← iUnion_spanningSets τ]
      exact (measure_iUnion_le _).trans (by simp [hall])
    exact le_zero_iff.mp h2
  exact Measure.measure_univ_eq_zero.mp huniv

theorem map_mul_left_of_prod_translate {G H : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace H] [MeasurableMul G] (ν1 : Measure G) (τ : Measure H) [SigmaFinite ν1]
    [SigmaFinite τ] (hτ : τ ≠ 0) (g : G)
    (h : Measure.map (fun p : G × H => (g * p.1, p.2)) (ν1.prod τ) = ν1.prod τ) :
    Measure.map (fun x => g * x) ν1 = ν1 := by
  obtain ⟨K, hKm, hK0, hKt⟩ := exists_pos_finite_measure_set τ hτ
  have hmeas : Measurable fun p : G × H => (g * p.1, p.2) :=
    (measurable_const_mul g).comp measurable_fst |>.prodMk measurable_snd
  refine Measure.ext fun s hs => ?_
  have h1 : (Measure.map (fun p : G × H => (g * p.1, p.2)) (ν1.prod τ)) (s ×ˢ K)
      = (ν1.prod τ) (s ×ˢ K) := by rw [h]
  rw [Measure.map_apply hmeas (hs.prod hKm)] at h1
  have hpre : (fun p : G × H => (g * p.1, p.2)) ⁻¹' (s ×ˢ K)
      = ((fun x => g * x) ⁻¹' s) ×ˢ K := by
    ext p
    simp [Set.mem_prod]
  rw [hpre, Measure.prod_prod, Measure.prod_prod] at h1
  have h2 : ν1 ((fun x => g * x) ⁻¹' s) * τ K / τ K = ν1 s * τ K / τ K := by rw [h1]
  rw [ENNReal.mul_div_cancel_right hK0.ne' hKt.ne, ENNReal.mul_div_cancel_right hK0.ne'
    hKt.ne] at h2
  rw [Measure.map_apply (measurable_const_mul g) hs, h2]

section Orthogonality

variable {G P : Type*} [CommGroup G] [Group P] [MulAction P G] [MeasurableSpace G]
  {μ : Measure G} [MeasurableConstSMul P G] [SMulInvariantMeasure P G μ] [Countable P]
  [MeasurableMul G] [μ.IsMulLeftInvariant]

theorem setIntegral_eq_zero_of_smul_eq_mul [SMulCommClass G P G] [SMulInvariantMeasure G G μ]
    {D : Set G} (hD : IsFundamentalDomain P D μ) (hDm : MeasurableSet D)
    {f : G → ℂ} (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ (p : P) (x : G), f (p • x) = f x)
    (u : G) (c : ℂ) (hmul : ∀ x : G, f (u * x) = c * f x) (hc : c ≠ 1) :
    ∫ x in D, f x ∂μ = 0 := by
  have hFD2 : IsFundamentalDomain P (u • D) μ := hD.smul_of_comm u
  have h1 : ∫ x in D, f x ∂μ = ∫ x in u • D, f x ∂μ := hD.setIntegral_eq hFD2 hf
  have hDm2 : MeasurableSet (u • D) := by
    exact hDm.const_smul u
  have h2 : ∫ x in u • D, f x ∂μ = c * ∫ x in D, f x ∂μ := by
    have hmp : Measure.map (fun x => u * x) μ = μ := map_mul_left_eq_self μ u
    have hpre : (fun x => u * x) ⁻¹' (u • D) = D := by
      ext x
      simp only [Set.mem_preimage]
      exact Set.smul_mem_smul_set_iff
    conv_lhs => rw [← hmp]
    rw [MeasureTheory.setIntegral_map hDm2 (by rw [hmp]; exact hfm)
      (measurable_const_mul u).aemeasurable, hpre]
    rw [MeasureTheory.setIntegral_congr_fun hDm fun x _ => hmul x]
    exact MeasureTheory.integral_const_mul c f
  have hIc : ∫ x in D, f x ∂μ = c * ∫ x in D, f x ∂μ := h1.trans h2
  have h7 : (1 - c) * ∫ x in D, f x ∂μ = 0 := by linear_combination hIc
  rcases mul_eq_zero.mp h7 with h8 | h8
  · exact absurd (sub_eq_zero.mp h8).symm hc
  · exact h8

end Orthogonality

section Instances

variable (F : Type) [Field F] [NumberField F]

scoped instance : Nontrivial (AdeleRing (𝓞 F) F) :=
  inferInstanceAs (Nontrivial (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))

scoped instance : SecondCountableTopology (AdeleRing (𝓞 F) F) :=
  NumberField.AdelicCountability.instSecondCountableAdeleRing (𝓞 F) F

scoped instance : SecondCountableTopology (AdeleRing (𝓞 F) F)ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.secondCountableTopology

scoped instance : SecondCountableTopology (AdeleRing (𝓞 F) F)ˣ :=
  Units.isEmbedding_embedProduct.secondCountableTopology

scoped instance : LocallyCompactSpace ℝ≥0ˣ := inferInstance

scoped instance : LocallyCompactSpace (AdeleRing (𝓞 F) F)ˣ := by
  haveI := M4aLocalCFT.WeilDomain.locallyCompactSpace_normOneIdeles F
  exact (M4aLocalCFT.FujisakiC3.idelesSplit F).toHomeomorph.locallyCompactSpace_iff.mpr
    inferInstance

scoped instance : SigmaCompactSpace (AdeleRing (𝓞 F) F)ˣ :=
  sigmaCompactSpace_of_locallyCompact_secondCountable

end Instances

section Reindex

variable (F : Type) [Field F] [NumberField F]

noncomputable def principalMulEquiv :
    Fˣ ≃* ↥(M4aHerbrand.principalIdeles (𝓞 F) F) :=
  MonoidHom.ofInjective
    (Units.map_injective (f := (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F))
      (algebraMap F (AdeleRing (𝓞 F) F)).injective)

end Reindex

end M4aD2Glue

/-! ### The `M4aD2GlueC` theta dictionary (pin `:5795`–`:5902`) -/

namespace M4aD2GlueC

variable (F : Type) [Field F] [NumberField F]

scoped instance : Nontrivial (AdeleRing (𝓞 F) F) :=
  inferInstanceAs (Nontrivial (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))

noncomputable def principalMulEquiv :
    Fˣ ≃* ↥(M4aHerbrand.principalIdeles (𝓞 F) F) :=
  MonoidHom.ofInjective
    (Units.map_injective (f := (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F))
      (algebraMap F (AdeleRing (𝓞 F) F)).injective)

noncomputable def ThetaSum (f : AdeleRing (𝓞 F) F → ℂ) (x : (AdeleRing (𝓞 F) F)ˣ) : ℂ :=
  ∑' a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F), f ↑(x * ↑a)

/-- The pin's reindexing of `ThetaSum` runs through
`(unitsEquivNeZero.symm).trans (principalMulEquiv F).toEquiv`, which needs `set_option maxHeartbeats
3200000` in the pin itself: reducing `⇑` of an `Equiv` built out of the opaque `principalMulEquiv`
(`MonoidHom.ofInjective …`, i.e. `MulEquiv.ofBijective …`) drags `algebraMap F (AdeleRing (𝓞 F) F)`
through `AdeleRing`'s product unfolding hundreds of thousands of times (measured: `EquivLike.coe`
415 115 reductions, `AdeleRing` 33 007, in the 200 k budget). The bijection is therefore named once, as
an opaque `def` with a `rfl` coercion lemma, so the two directions are small goals. -/
private noncomputable def principalOfNeZero (F : Type) [Field F] [NumberField F]
    (p : {ξ : F // ξ ≠ 0}) : ↥(M4aHerbrand.principalIdeles (𝓞 F) F) :=
  ⟨Units.map (algebraMap F (AdeleRing (𝓞 F) F)) (Units.mk0 (p : F) p.2),
    ⟨Units.mk0 (p : F) p.2, rfl⟩⟩

private theorem principalOfNeZero_coe (F : Type) [Field F] [NumberField F]
    (p : {ξ : F // ξ ≠ 0}) :
    (((principalOfNeZero F p : ↥(M4aHerbrand.principalIdeles (𝓞 F) F)) :
        (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F)
      = algebraMap F (AdeleRing (𝓞 F) F) (p : F) := rfl

private theorem principalOfNeZero_injective (F : Type) [Field F] [NumberField F] :
    Function.Injective (principalOfNeZero F) := by
  intro p q hpq
  have h1 := congrArg (fun a : ↥(M4aHerbrand.principalIdeles (𝓞 F) F) =>
    (((a : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F))) hpq
  rw [principalOfNeZero_coe F p, principalOfNeZero_coe F q] at h1
  exact Subtype.ext (AdeleRing.algebraMap_injective (𝓞 F) F h1)

private theorem principalOfNeZero_surjective (F : Type) [Field F] [NumberField F] :
    Function.Surjective (principalOfNeZero F) := by
  rintro ⟨v, hv⟩
  obtain ⟨u, hu⟩ := hv
  refine ⟨⟨(u : F), u.ne_zero⟩, ?_⟩
  refine Subtype.ext ?_
  show Units.map (algebraMap F (AdeleRing (𝓞 F) F)) (Units.mk0 ((u : F)) u.ne_zero) = v
  rw [show Units.mk0 ((u : F)) u.ne_zero = u from Units.ext rfl, hu]

private theorem thetaSum_tsum_neZero (F : Type) [Field F] [NumberField F]
    (g : ↥(M4aHerbrand.principalIdeles (𝓞 F) F) → ℂ) :
    ∑' a, g a = ∑' p : {ξ : F // ξ ≠ 0}, g (principalOfNeZero F p) :=
  (Equiv.tsum_eq (α := ℂ)
    (Equiv.ofBijective (principalOfNeZero F)
      ⟨principalOfNeZero_injective F, principalOfNeZero_surjective F⟩) g).symm

theorem thetaSum_eq_tsum_neZero (f : AdeleRing (𝓞 F) F → ℂ) (x : (AdeleRing (𝓞 F) F)ˣ) :
    ThetaSum F f x
      = ∑' ξ : {ξ : F // ξ ≠ 0}, f (↑x * algebraMap F (AdeleRing (𝓞 F) F) ↑ξ) := by
  unfold ThetaSum
  rw [thetaSum_tsum_neZero F (fun a => f ↑(x * ↑a))]
  refine tsum_congr fun p => ?_
  rw [Units.val_mul, principalOfNeZero_coe F p]

theorem ideleNorm_ne_zero (x : (AdeleRing (𝓞 F) F)ˣ) : ideleNorm F x ≠ 0 := by
  have h1 : ideleNorm F x * ideleNorm F x⁻¹ = 1 := by
    rw [← ideleNorm_mul, mul_inv_cancel]
    unfold ideleNorm
    simp
  intro h0
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

section TI

variable [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
  (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]

omit [BorelSpace (AdeleRing (𝓞 F) F)] [μ.IsAddHaarMeasure] in
theorem fourierIntegral_zero_eq (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ)
    (f : AdeleRing (𝓞 F) F → ℂ) :
    fourierIntegral ψ μ f 0 = ∫ x, f x ∂μ := by
  simp [fourierIntegral_def, AddChar.map_zero_eq_one]

theorem theta_inversion (hμ1 : μ (adelicBox F) = 1)
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : IsGlobalAddChar F ψ)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ schwartzBruhat F)
    (x : (AdeleRing (𝓞 F) F)ˣ)
    (hsum : Summable fun ξ : F => f (↑x * algebraMap F (AdeleRing (𝓞 F) F) ξ)) :
    ThetaSum F f x + f 0
      = ((ideleNorm F x : ℝ) : ℂ)⁻¹
        * (ThetaSum F (fourierIntegral ψ μ f) x⁻¹ + fourierIntegral ψ μ f 0) := by
  classical
  set fx : AdeleRing (𝓞 F) F → ℂ := fun v => f (↑x * v) with hfx
  have hfxSB : fx ∈ schwartzBruhat F := comp_mul_mem_schwartzBruhat F x hf
  have hpoisson := tsum_sub_inv_measure_mul_integral_eq_inv_measure_mul_tsum_fourierIntegral_ne_zero
    F μ hψ hfxSB
  rw [hμ1] at hpoisson
  simp only [ENNReal.toReal_one, Complex.ofReal_one, inv_one, one_mul] at hpoisson
  have hsplit : (∑' ξ : F, fx (algebraMap F (AdeleRing (𝓞 F) F) ξ))
      = fx 0 + ∑' ξ : {ξ : F // ξ ≠ 0}, fx (algebraMap F (AdeleRing (𝓞 F) F) ↑ξ) := by
    have hg : Summable fun ξ : F => fx (algebraMap F (AdeleRing (𝓞 F) F) ξ) := hsum
    have h3 := Summable.tsum_add_tsum_compl (s := ({0} : Set F))
      (hg.subtype _) (hg.subtype _)
    rw [← h3]
    congr 1
    rw [tsum_singleton (0 : F) fun ξ : F => fx (algebraMap F (AdeleRing (𝓞 F) F) ξ), map_zero]
  have hdil : ∀ w : AdeleRing (𝓞 F) F, fourierIntegral ψ μ fx w
      = ((ideleNorm F x : ℝ) : ℂ)⁻¹ * fourierIntegral ψ μ f (↑x⁻¹ * w) := by
    intro w
    have h5 := fourierIntegral_comp_mul_left F μ ψ f x w
    rw [hfx]
    simpa [ideleNorm] using h5
  have hθ1 : ThetaSum F f x = ∑' ξ : {ξ : F // ξ ≠ 0},
      fx (algebraMap F (AdeleRing (𝓞 F) F) ↑ξ) := thetaSum_eq_tsum_neZero F f x
  have hθ2 : ThetaSum F (fourierIntegral ψ μ f) x⁻¹
      = ∑' ξ : {ξ : F // ξ ≠ 0},
          fourierIntegral ψ μ fx (algebraMap F (AdeleRing (𝓞 F) F) ↑ξ)
            * ((ideleNorm F x : ℝ) : ℂ) := by
    rw [thetaSum_eq_tsum_neZero]
    refine tsum_congr fun ξ => ?_
    rw [hdil]
    have hnz : ((ideleNorm F x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ideleNorm_ne_zero F x
    field_simp
  have hfx0 : fx 0 = f 0 := by rw [hfx]; simp
  have hint : (∫ v, fx v ∂μ) = ((ideleNorm F x : ℝ) : ℂ)⁻¹ * fourierIntegral ψ μ f 0 := by
    rw [← fourierIntegral_zero_eq F μ ψ fx, hdil 0]
    simp
  rw [hθ1, hθ2]
  rw [hsplit, hfx0] at hpoisson
  have hnz : ((ideleNorm F x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ideleNorm_ne_zero F x
  rw [tsum_mul_right]
  have hgoal := hpoisson
  rw [hint] at hgoal
  field_simp at hgoal ⊢
  linear_combination hgoal

end TI

end M4aD2GlueC
