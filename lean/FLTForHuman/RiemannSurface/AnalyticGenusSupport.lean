/-
# Support lemmas for closing the analytic genus gap

This module implements the algebraic/Čech bookkeeping steps of the analytic-genus plan:

* Step 2: ordinary refinement pullback for finite covers of an `AbSheaf`, Forster's
  refinement injectivity `12.4` (proved purely from the gluing/locality axioms), and
  cover independence of ordinary `CechH1 (analyticODSheaf 0)` for `ChartDiskCover`s.
* Step 1: the principal-parts connecting map
  `CechH0 (multiSkyscraperSheaf S) 𝒰 → CechH1 (analyticODSheaf 0) 𝒰` on an isolating
  multi-point cover, together with the rank computation
  `finrank (range δ) = AlgebraicCurve.genus ℂ (MeroField X)` when `2 * g < S.card`.

No analytic surjectivity/Runge/Serre-duality input is used or proved here.
-/
module

public import FLTForHuman.RiemannSurface.AnalyticRR

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped Manifold ContDiff Topology
open TopologicalSpace Filter

namespace RiemannSurface.AnalyticGenusSupport

open RiemannSurface.Sheaf
open RiemannSurface.SixTerm
open RiemannSurface.AnalyticOD
open RiemannSurface.EulerCharacteristic
open RiemannSurface.CechBound
open AlgebraicCurve
open RiemannSurface.MeroField

/-! ## Step 2: ordinary refinement pullback and injectivity -/

section OrdinaryRefinement

variable {X : Type} [TopologicalSpace X]

/-- A refinement between finite covers: a map on indices whose cover sets reverse the
inclusions. -/
structure CoverRefinement (𝒰 𝒱 : FiniteCover X) where
  /-- Map from the fine index type to the coarse index type. -/
  map : Fin 𝒱.n → Fin 𝒰.n
  /-- Every fine cover set is contained in the corresponding coarse cover set. -/
  le : ∀ j : Fin 𝒱.n, 𝒱.U j ≤ 𝒰.U (map j)

namespace CoverRefinement

variable {𝒰 𝒱 : FiniteCover X} (ρ : CoverRefinement 𝒰 𝒱)

/-- Pullback of ordinary `0`-cochains along a refinement. -/
noncomputable def refineCochain0 (ℱ : AbSheaf X) :
    Cochain0 ℱ 𝒰 →+ Cochain0 ℱ 𝒱 where
  toFun c j := ℱ.res (ρ.le j) (c (ρ.map j))
  map_zero' := by funext j; simp
  map_add' c d := by funext j; simp

/-- Pullback of ordinary `1`-cochains along a refinement. -/
noncomputable def refineCochain1 (ℱ : AbSheaf X) :
    Cochain1 ℱ 𝒰 →+ Cochain1 ℱ 𝒱 where
  toFun z j k :=
    ℱ.res (inf_le_inf (ρ.le j) (ρ.le k)) (z (ρ.map j) (ρ.map k))
  map_zero' := by funext j k; simp
  map_add' z w := by funext j k; simp

@[simp] lemma refineCochain0_apply (ℱ : AbSheaf X) (c : Cochain0 ℱ 𝒰)
    (j : Fin 𝒱.n) :
    ρ.refineCochain0 ℱ c j = ℱ.res (ρ.le j) (c (ρ.map j)) := rfl

@[simp] lemma refineCochain1_apply (ℱ : AbSheaf X) (z : Cochain1 ℱ 𝒰)
    (j k : Fin 𝒱.n) :
    ρ.refineCochain1 ℱ z j k =
      ℱ.res (inf_le_inf (ρ.le j) (ρ.le k)) (z (ρ.map j) (ρ.map k)) := rfl

/-- Refinement pullback commutes with `δ⁰`. -/
lemma refineCochain1_delta0 (ℱ : AbSheaf X) (c : Cochain0 ℱ 𝒰) :
    ρ.refineCochain1 ℱ (cechDelta0 ℱ 𝒰 c) =
      cechDelta0 ℱ 𝒱 (ρ.refineCochain0 ℱ c) := by
  funext j k
  change ℱ.res (inf_le_inf (ρ.le j) (ρ.le k))
      (ℱ.res inf_le_right (c (ρ.map k)) - ℱ.res inf_le_left (c (ρ.map j))) =
    ℱ.res inf_le_right (ℱ.res (ρ.le k) (c (ρ.map k))) -
      ℱ.res inf_le_left (ℱ.res (ρ.le j) (c (ρ.map j)))
  rw [map_sub, ℱ.res_comp, ℱ.res_comp, ℱ.res_comp, ℱ.res_comp]

/-- Evaluating `δ¹` after refinement gives the refinement of `δ¹`. -/
lemma refineCochain1_cechDelta1_apply (ℱ : AbSheaf X) (z : Cochain1 ℱ 𝒰)
    (j k l : Fin 𝒱.n) :
    cechDelta1 ℱ 𝒱 (ρ.refineCochain1 ℱ z) j k l =
      ℱ.res (inf_le_inf (inf_le_inf (ρ.le j) (ρ.le k)) (ρ.le l))
        (cechDelta1 ℱ 𝒰 z (ρ.map j) (ρ.map k) (ρ.map l)) := by
  change
    ℱ.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (ℱ.res (inf_le_inf (ρ.le k) (ρ.le l)) (z (ρ.map k) (ρ.map l)))
      - ℱ.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        (ℱ.res (inf_le_inf (ρ.le j) (ρ.le l)) (z (ρ.map j) (ρ.map l)))
      + ℱ.res inf_le_left
        (ℱ.res (inf_le_inf (ρ.le j) (ρ.le k)) (z (ρ.map j) (ρ.map k)))
    = ℱ.res (inf_le_inf (inf_le_inf (ρ.le j) (ρ.le k)) (ρ.le l))
        (ℱ.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
            (z (ρ.map k) (ρ.map l))
          - ℱ.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
            (z (ρ.map j) (ρ.map l))
          + ℱ.res inf_le_left (z (ρ.map j) (ρ.map k)))
  simp only [map_sub, map_add, ℱ.res_comp]

/-- Pullback of ordinary `1`-cocycles along a refinement. -/
noncomputable def refineCocycle (ℱ : AbSheaf X)
    (z : (cechDelta1 ℱ 𝒰).ker) : (cechDelta1 ℱ 𝒱).ker :=
  ⟨ρ.refineCochain1 ℱ z.1, by
    funext j k l
    rw [ρ.refineCochain1_cechDelta1_apply ℱ z.1 j k l]
    have hz : cechDelta1 ℱ 𝒰 z.1 = 0 := z.2
    rw [hz]
    exact map_zero _⟩

@[simp] lemma refineCocycle_coe (ℱ : AbSheaf X) (z : (cechDelta1 ℱ 𝒰).ker) :
    (ρ.refineCocycle ℱ z : Cochain1 ℱ 𝒱) = ρ.refineCochain1 ℱ z.1 := rfl

/-- Refinement pullback sends ordinary coboundaries to ordinary coboundaries. -/
lemma refineCocycle_mem_coboundary (ℱ : AbSheaf X)
    {z : (cechDelta1 ℱ 𝒰).ker}
    (hz : z ∈ coboundarySubgroup ℱ 𝒰) :
    ρ.refineCocycle ℱ z ∈ coboundarySubgroup ℱ 𝒱 := by
  rw [mem_coboundarySubgroup_iff] at hz ⊢
  obtain ⟨c, hc⟩ := hz
  refine ⟨ρ.refineCochain0 ℱ c, ?_⟩
  rw [← ρ.refineCochain1_delta0 ℱ c, hc]
  rfl

/-- Refinement pullback on ordinary `1`-cocycles, as an additive homomorphism. -/
noncomputable def refineCocycleHom (ℱ : AbSheaf X) :
    (cechDelta1 ℱ 𝒰).ker →+ (cechDelta1 ℱ 𝒱).ker where
  toFun := ρ.refineCocycle ℱ
  map_zero' := by
    apply Subtype.ext
    funext j k
    simp [refineCocycle, refineCochain1]
  map_add' z w := by
    apply Subtype.ext
    funext j k
    simp [refineCocycle, refineCochain1]

/-- Induced additive map on ordinary Čech `H¹`. -/
noncomputable def refineH1Hom (ℱ : AbSheaf X) :
    CechH1 ℱ 𝒰 →+ CechH1 ℱ 𝒱 :=
  QuotientAddGroup.map (coboundarySubgroup ℱ 𝒰) (coboundarySubgroup ℱ 𝒱)
    (ρ.refineCocycleHom ℱ) (fun _z hz => ρ.refineCocycle_mem_coboundary ℱ hz)

@[simp] lemma refineH1Hom_mk (ℱ : AbSheaf X)
    (z : (cechDelta1 ℱ 𝒰).ker) :
    ρ.refineH1Hom ℱ (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (ρ.refineCocycle ℱ z) := by
  unfold refineH1Hom
  exact QuotientAddGroup.map_mk _ _ _ _ z

/-- A cover admits covers of any open set obtained by intersecting with its sets. -/
private lemma iSup_inter_eq_of_covers {ι : Type} (V : ι → Opens X)
    (hV : (⨆ i, V i) = ⊤) (U : Opens X) :
    (⨆ i, V i ⊓ U) = U := by
  apply le_antisymm
  · exact iSup_le fun i => inf_le_right
  · intro x hx
    have hxV : x ∈ (⨆ i, V i : Opens X) := by
      rw [hV]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxV
    exact Opens.mem_iSup.mpr ⟨i, ⟨hi, hx⟩⟩

/-- `H¹`-classes vanishing under refinement vanish already on the coarse cover.  This is
Forster 12.4, proved from the sheaf gluing and locality axioms alone. -/
private lemma mem_coboundary_of_refineCocycle_mem_coboundary (ℱ : AbSheaf X)
    {z : (cechDelta1 ℱ 𝒰).ker}
    (hz : ρ.refineCocycle ℱ z ∈ coboundarySubgroup ℱ 𝒱) :
    z ∈ coboundarySubgroup ℱ 𝒰 := by
  classical
  rw [mem_coboundarySubgroup_iff] at hz ⊢
  obtain ⟨b, hb⟩ := hz
  let Wi : Fin 𝒰.n → Fin 𝒱.n → Opens X := fun i α => 𝒱.U α ⊓ 𝒰.U i
  have hWi : ∀ i : Fin 𝒰.n, (⨆ α, Wi i α) = 𝒰.U i :=
    fun i => iSup_inter_eq_of_covers 𝒱.U 𝒱.covers (𝒰.U i)
  let s : ∀ i : Fin 𝒰.n, ∀ α : Fin 𝒱.n, ℱ.sections (Wi i α) :=
    fun i α =>
      ℱ.res (inf_le_left : Wi i α ≤ 𝒱.U α) (b α) -
        ℱ.res (le_inf (inf_le_right : Wi i α ≤ 𝒰.U i)
          (inf_le_left.trans (ρ.le α))) (z.1 i (ρ.map α))
  have hs_compat : ∀ i : Fin 𝒰.n, ∀ α β : Fin 𝒱.n,
      ℱ.res (inf_le_left : Wi i α ⊓ Wi i β ≤ Wi i α) (s i α) =
        ℱ.res (inf_le_right : Wi i α ⊓ Wi i β ≤ Wi i β) (s i β) := by
    intro i α β
    let W : Opens X := Wi i α ⊓ Wi i β
    let hVα : W ≤ 𝒱.U α := (inf_le_left : W ≤ Wi i α).trans inf_le_left
    let hVβ : W ≤ 𝒱.U β := (inf_le_right : W ≤ Wi i β).trans inf_le_left
    let hUi : W ≤ 𝒰.U i := (inf_le_left : W ≤ Wi i α).trans inf_le_right
    let hUa : W ≤ 𝒰.U (ρ.map α) := hVα.trans (ρ.le α)
    let hUb : W ≤ 𝒰.U (ρ.map β) := hVβ.trans (ρ.le β)
    let Bα : ℱ.sections W := ℱ.res hVα (b α)
    let Bβ : ℱ.sections W := ℱ.res hVβ (b β)
    let Zia : ℱ.sections W := ℱ.res (le_inf hUi hUa) (z.1 i (ρ.map α))
    let Zib : ℱ.sections W := ℱ.res (le_inf hUi hUb) (z.1 i (ρ.map β))
    let Zab : ℱ.sections W := ℱ.res (le_inf hUa hUb) (z.1 (ρ.map α) (ρ.map β))
    have hb_αβ : cechDelta0 ℱ 𝒱 b α β =
        (ρ.refineCocycle ℱ z).1 α β := congrFun (congrFun hb α) β
    have hbW : Bβ - Bα = Zab := by
      have h := congrArg
        (fun f => ℱ.res (le_inf hVα hVβ : W ≤ 𝒱.U α ⊓ 𝒱.U β) f) hb_αβ
      have hL : ℱ.res (le_inf hVα hVβ : W ≤ 𝒱.U α ⊓ 𝒱.U β)
          (cechDelta0 ℱ 𝒱 b α β) = Bβ - Bα := by
        change ℱ.res (le_inf hVα hVβ)
          (ℱ.res inf_le_right (b β) - ℱ.res inf_le_left (b α)) =
            ℱ.res hVβ (b β) - ℱ.res hVα (b α)
        rw [map_sub, ℱ.res_comp, ℱ.res_comp]
      have hR : ℱ.res (le_inf hVα hVβ : W ≤ 𝒱.U α ⊓ 𝒱.U β)
          ((ρ.refineCocycle ℱ z).1 α β) = Zab := by
        change ℱ.res (le_inf hVα hVβ)
          (ℱ.res (inf_le_inf (ρ.le α) (ρ.le β))
            (z.1 (ρ.map α) (ρ.map β))) =
            ℱ.res (le_inf hUa hUb) (z.1 (ρ.map α) (ρ.map β))
        rw [ℱ.res_comp]
      rw [hL, hR] at h
      exact h
    have hz_αβ : cechDelta1 ℱ 𝒰 z.1 i (ρ.map α) (ρ.map β) = 0 :=
      congrFun (congrFun (congrFun z.2 i) (ρ.map α)) (ρ.map β)
    have hzW : Zab - Zib + Zia = 0 := by
      have h := congrArg
        (fun f => ℱ.res (le_inf (le_inf hUi hUa) hUb :
          W ≤ (𝒰.U i ⊓ 𝒰.U (ρ.map α)) ⊓ 𝒰.U (ρ.map β)) f) hz_αβ
      have hL : ℱ.res (le_inf (le_inf hUi hUa) hUb :
            W ≤ (𝒰.U i ⊓ 𝒰.U (ρ.map α)) ⊓ 𝒰.U (ρ.map β))
          (cechDelta1 ℱ 𝒰 z.1 i (ρ.map α) (ρ.map β)) =
          Zab - Zib + Zia := by
        change ℱ.res (le_inf (le_inf hUi hUa) hUb)
            (ℱ.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
                (z.1 (ρ.map α) (ρ.map β))
              - ℱ.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
                (z.1 i (ρ.map β))
              + ℱ.res inf_le_left (z.1 i (ρ.map α))) =
          ℱ.res (le_inf hUa hUb) (z.1 (ρ.map α) (ρ.map β))
            - ℱ.res (le_inf hUi hUb) (z.1 i (ρ.map β))
            + ℱ.res (le_inf hUi hUa) (z.1 i (ρ.map α))
        rw [map_add, map_sub, ℱ.res_comp, ℱ.res_comp, ℱ.res_comp]
      have hR : ℱ.res (le_inf (le_inf hUi hUa) hUb :
            W ≤ (𝒰.U i ⊓ 𝒰.U (ρ.map α)) ⊓ 𝒰.U (ρ.map β)) 0 =
          (0 : ℱ.sections W) := map_zero _
      rw [hL, hR] at h
      exact h
    have hZ : Zab = Zib - Zia := by
      have h3' : Zab + Zia = Zib := by
        have h3 := congrArg (fun x => x + Zib) hzW
        calc
          Zab + Zia = Zab - Zib + Zia + Zib := by abel
          _ = Zib := by simpa using h3
      exact (eq_sub_iff_add_eq).mpr h3'
    have hBa : Bα - Zia = Bβ - Zib := by
      calc
        Bα - Zia = Bα - Zia + (Zab - Zib + Zia) := by rw [hzW, add_zero]
        _ = Bα + Zab - Zib := by abel
        _ = Bβ - Zib := by rw [← hbW]; abel
    have hsL : ℱ.res (inf_le_left : W ≤ Wi i α) (s i α) = Bα - Zia := by
      change ℱ.res (inf_le_left : W ≤ Wi i α)
          (ℱ.res (inf_le_left : Wi i α ≤ 𝒱.U α) (b α) -
            ℱ.res (le_inf (inf_le_right : Wi i α ≤ 𝒰.U i)
              (inf_le_left.trans (ρ.le α))) (z.1 i (ρ.map α))) =
        ℱ.res hVα (b α) - ℱ.res (le_inf hUi hUa) (z.1 i (ρ.map α))
      rw [map_sub, ℱ.res_comp, ℱ.res_comp]
    have hsR : ℱ.res (inf_le_right : W ≤ Wi i β) (s i β) = Bβ - Zib := by
      change ℱ.res (inf_le_right : W ≤ Wi i β)
          (ℱ.res (inf_le_left : Wi i β ≤ 𝒱.U β) (b β) -
            ℱ.res (le_inf (inf_le_right : Wi i β ≤ 𝒰.U i)
              (inf_le_left.trans (ρ.le β))) (z.1 i (ρ.map β))) =
        ℱ.res hVβ (b β) - ℱ.res (le_inf hUi hUb) (z.1 i (ρ.map β))
      rw [map_sub, ℱ.res_comp, ℱ.res_comp]
    rw [hsL, hsR]
    exact hBa
  have hglue : ∀ i : Fin 𝒰.n, ∃ a_i : ℱ.sections (𝒰.U i),
      ∀ α : Fin 𝒱.n,
        ℱ.res (hWi i ▸ le_iSup (Wi i) α) a_i = s i α :=
    fun i => ℱ.gluing (Wi i) (hWi i) (s i) (hs_compat i)
  choose a ha using hglue
  refine ⟨a, ?_⟩
  funext i j
  let Wfamily : Fin 𝒱.n → Opens X := fun α => 𝒱.U α ⊓ (𝒰.U i ⊓ 𝒰.U j)
  have hWcover : (⨆ α, Wfamily α) = 𝒰.U i ⊓ 𝒰.U j :=
    iSup_inter_eq_of_covers 𝒱.U 𝒱.covers (𝒰.U i ⊓ 𝒰.U j)
  apply ℱ.locality Wfamily hWcover
  intro α
  let W : Opens X := Wfamily α
  let hWV : W ≤ 𝒱.U α := inf_le_left
  let hWij : W ≤ 𝒰.U i ⊓ 𝒰.U j := inf_le_right
  let hWi' : W ≤ 𝒰.U i := hWij.trans inf_le_left
  let hWj' : W ≤ 𝒰.U j := hWij.trans inf_le_right
  let hWa : W ≤ 𝒰.U (ρ.map α) := hWV.trans (ρ.le α)
  let Bα : ℱ.sections W := ℱ.res hWV (b α)
  let Zia : ℱ.sections W := ℱ.res (le_inf hWi' hWa) (z.1 i (ρ.map α))
  let Zja : ℱ.sections W := ℱ.res (le_inf hWj' hWa) (z.1 j (ρ.map α))
  let Zij : ℱ.sections W := ℱ.res hWij (z.1 i j)
  have h_ai : ℱ.res hWi' (a i) = Bα - Zia := by
    have hWtoWi : W ≤ Wi i α := le_inf hWV hWi'
    have h := congrArg (fun f => ℱ.res hWtoWi f) (ha i α)
    rw [ℱ.res_comp] at h
    have hR : ℱ.res hWtoWi (s i α) = Bα - Zia := by
      change ℱ.res hWtoWi
          (ℱ.res (inf_le_left : Wi i α ≤ 𝒱.U α) (b α) -
            ℱ.res (le_inf (inf_le_right : Wi i α ≤ 𝒰.U i)
              (inf_le_left.trans (ρ.le α))) (z.1 i (ρ.map α))) =
        ℱ.res hWV (b α) - ℱ.res (le_inf hWi' hWa) (z.1 i (ρ.map α))
      rw [map_sub, ℱ.res_comp, ℱ.res_comp]
    rwa [hR] at h
  have h_aj : ℱ.res hWj' (a j) = Bα - Zja := by
    have hWtoWj : W ≤ Wi j α := le_inf hWV hWj'
    have h := congrArg (fun f => ℱ.res hWtoWj f) (ha j α)
    rw [ℱ.res_comp] at h
    have hR : ℱ.res hWtoWj (s j α) = Bα - Zja := by
      change ℱ.res hWtoWj
          (ℱ.res (inf_le_left : Wi j α ≤ 𝒱.U α) (b α) -
            ℱ.res (le_inf (inf_le_right : Wi j α ≤ 𝒰.U j)
              (inf_le_left.trans (ρ.le α))) (z.1 j (ρ.map α))) =
        ℱ.res hWV (b α) - ℱ.res (le_inf hWj' hWa) (z.1 j (ρ.map α))
      rw [map_sub, ℱ.res_comp, ℱ.res_comp]
    rwa [hR] at h
  have hz_ij : cechDelta1 ℱ 𝒰 z.1 i j (ρ.map α) = 0 :=
    congrFun (congrFun (congrFun z.2 i) j) (ρ.map α)
  have hzW : Zja - Zia + Zij = 0 := by
    have h := congrArg
      (fun f => ℱ.res (le_inf hWij hWa :
        W ≤ (𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U (ρ.map α)) f) hz_ij
    have hL : ℱ.res (le_inf hWij hWa :
          W ≤ (𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U (ρ.map α))
        (cechDelta1 ℱ 𝒰 z.1 i j (ρ.map α)) = Zja - Zia + Zij := by
      change ℱ.res (le_inf hWij hWa)
          (ℱ.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
              (z.1 j (ρ.map α))
            - ℱ.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
              (z.1 i (ρ.map α))
            + ℱ.res inf_le_left (z.1 i j)) =
        ℱ.res (le_inf hWj' hWa) (z.1 j (ρ.map α))
          - ℱ.res (le_inf hWi' hWa) (z.1 i (ρ.map α))
          + ℱ.res hWij (z.1 i j)
      rw [map_add, map_sub, ℱ.res_comp, ℱ.res_comp, ℱ.res_comp]
    have hR : ℱ.res (le_inf hWij hWa :
          W ≤ (𝒰.U i ⊓ 𝒰.U j) ⊓ 𝒰.U (ρ.map α)) 0 =
        (0 : ℱ.sections W) := map_zero _
    rw [hL, hR] at h
    exact h
  have hZij : Zia - Zja = Zij := by
    calc
      Zia - Zja = Zia - Zja + (Zja - Zia + Zij) := by rw [hzW, add_zero]
      _ = Zij := by abel
  have hres : ℱ.res hWij (cechDelta0 ℱ 𝒰 a i j) =
      ℱ.res hWij (z.1 i j) := by
    have hδ : ℱ.res hWij (cechDelta0 ℱ 𝒰 a i j) =
        ℱ.res hWj' (a j) - ℱ.res hWi' (a i) := by
      change ℱ.res hWij
          (ℱ.res inf_le_right (a j) - ℱ.res inf_le_left (a i)) =
        ℱ.res hWj' (a j) - ℱ.res hWi' (a i)
      rw [map_sub, ℱ.res_comp, ℱ.res_comp]
    rw [hδ, h_aj, h_ai]
    calc
      (Bα - Zja) - (Bα - Zia) = Zia - Zja := by abel
      _ = Zij := hZij
      _ = ℱ.res hWij (z.1 i j) := rfl
  exact hres

/-- **Refinement injectivity (Forster 12.4).**  Pullback of ordinary Čech `H¹` along a
refinement is injective for every concrete sheaf of abelian groups. -/
theorem refineH1Hom_injective (ℱ : AbSheaf X) :
    Function.Injective (ρ.refineH1Hom ℱ) := by
  have hker : ∀ q : CechH1 ℱ 𝒰, ρ.refineH1Hom ℱ q = 0 → q = 0 := by
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      rw [refineH1Hom_mk] at hq
      have hmem : ρ.refineCocycle ℱ z ∈ coboundarySubgroup ℱ 𝒱 := by
        have hsub := QuotientAddGroup.eq_iff_sub_mem.mp hq
        simpa using hsub
      have hzmem := ρ.mem_coboundary_of_refineCocycle_mem_coboundary ℱ hmem
      have hzero : (QuotientAddGroup.mk (s := coboundarySubgroup ℱ 𝒰) z :
          CechH1 ℱ 𝒰) = 0 := by
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        simpa using hzmem
      exact hzero
  intro q r hqr
  have hsub : q - r = 0 := hker (q - r) (by rw [map_sub, hqr, sub_self])
  exact sub_eq_zero.mp hsub

/-- Linear refinement pullback on ordinary Čech `H¹`. -/
noncomputable def refineH1Linear (ℱ : AbSheaf X) [LinearSheaf ℱ] :
    CechH1 ℱ 𝒰 →ₗ[ℂ] CechH1 ℱ 𝒱 where
  toFun := ρ.refineH1Hom ℱ
  map_add' := (ρ.refineH1Hom ℱ).map_add
  map_smul' c q := by
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      change ρ.refineH1Hom ℱ (c • (QuotientAddGroup.mk z : CechH1 ℱ 𝒰)) =
        c • ρ.refineH1Hom ℱ (QuotientAddGroup.mk z)
      rw [← cechH1_mk_smul, refineH1Hom_mk, refineH1Hom_mk]
      have hc : ρ.refineCocycle ℱ (c • z) = c • ρ.refineCocycle ℱ z := by
        apply Subtype.ext
        change ρ.refineCochain1 ℱ ((c • z).1) =
          c • ρ.refineCochain1 ℱ z.1
        change ρ.refineCochain1 ℱ (c • z.1) =
          c • ρ.refineCochain1 ℱ z.1
        funext j k
        exact LinearSheaf.res_smul (inf_le_inf (ρ.le j) (ρ.le k)) c
          (z.1 (ρ.map j) (ρ.map k))
      rw [hc, cechH1_mk_smul]

lemma refineH1Linear_injective (ℱ : AbSheaf X) [LinearSheaf ℱ] :
    Function.Injective (ρ.refineH1Linear ℱ) :=
  ρ.refineH1Hom_injective ℱ

end CoverRefinement


/-! ## Step 2: chart-disk cover independence -/

section ChartDiskRefinement

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- A bounded refinement of chart-disk covers induces an ordinary refinement of their inner
finite covers. -/
noncomputable def bddToCoverRefinement
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁) :
    CoverRefinement 𝒟₀.innerFiniteCover 𝒟₁.innerFiniteCover where
  map := ρ.r
  le := fun j => ρ.hsub j

/-- The natural map `jBdd` commutes with refinement pullback. -/
lemma jBdd_refineH1 [CompactSpace X] {𝒟₀ 𝒟₁ : ChartDiskCover X}
    (ρ : BddRefinement 𝒟₀ 𝒟₁) (x : H1Bdd 𝒟₀) :
    (bddToCoverRefinement ρ).refineH1Hom (holomorphicSheaf (X := X)) (jBdd 𝒟₀ x) =
      jBdd 𝒟₁ (ρ.refineH1Bdd x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    change (bddToCoverRefinement ρ).refineH1Hom (holomorphicSheaf (X := X))
        (jBdd 𝒟₀ (h1BddMk 𝒟₀ z)) =
      jBdd 𝒟₁ (ρ.refineH1Bdd (h1BddMk 𝒟₀ z))
    rw [BddRefinement.refineH1Bdd_mk]
    let zH₀ : (cechDelta1 (holomorphicSheaf (X := X)) 𝒟₀.innerFiniteCover).ker :=
      ⟨(bddZ1ToCechZ1 𝒟₀ z).1, (bddZ1ToCechZ1 𝒟₀ z).2⟩
    have hj₀ : jBdd 𝒟₀ (h1BddMk 𝒟₀ z) =
        (QuotientAddGroup.mk zH₀ :
          CechH1 (holomorphicSheaf (X := X)) 𝒟₀.innerFiniteCover) := rfl
    let zH₁ : (cechDelta1 (holomorphicSheaf (X := X)) 𝒟₁.innerFiniteCover).ker :=
      ⟨(bddZ1ToCechZ1 𝒟₁ (ρ.refineZ1Bdd z)).1,
        (bddZ1ToCechZ1 𝒟₁ (ρ.refineZ1Bdd z)).2⟩
    have hj₁ : jBdd 𝒟₁ (h1BddMk 𝒟₁ (ρ.refineZ1Bdd z)) =
        (QuotientAddGroup.mk zH₁ :
          CechH1 (holomorphicSheaf (X := X)) 𝒟₁.innerFiniteCover) := rfl
    rw [hj₀, hj₁, CoverRefinement.refineH1Hom_mk]
    congr 1

/-- Pullback along a refinement commutes with the map induced by any morphism of concrete
sheaves. -/
lemma refineH1_cechH1Map {ℱ 𝒢 : AbSheaf X} {𝒰 𝒱 : FiniteCover X}
    (ρ : CoverRefinement 𝒰 𝒱) (φ : SheafHom ℱ 𝒢) (q : CechH1 ℱ 𝒰) :
    ρ.refineH1Hom 𝒢 (cechH1Map φ 𝒰 q) =
      cechH1Map φ 𝒱 (ρ.refineH1Hom ℱ q) := by
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [cechH1Map_mk, CoverRefinement.refineH1Hom_mk,
      CoverRefinement.refineH1Hom_mk, cechH1Map_mk]
    congr 1
    apply Subtype.ext
    funext j k
    change 𝒢.res (inf_le_inf (ρ.le j) (ρ.le k))
        (φ.app (𝒰.U (ρ.map j) ⊓ 𝒰.U (ρ.map k))
          (z.1 (ρ.map j) (ρ.map k))) =
      φ.app (𝒱.U j ⊓ 𝒱.U k)
        (ℱ.res (inf_le_inf (ρ.le j) (ρ.le k))
          (z.1 (ρ.map j) (ρ.map k)))
    exact (φ.naturality (inf_le_inf (ρ.le j) (ρ.le k))
      (z.1 (ρ.map j) (ρ.map k))).symm

/-- Ordinary pullback along a bounded refinement of chart-disk covers is surjective on
holomorphic Čech `H¹`. -/
theorem refineH1_holomorphic_surjective [CompactSpace X]
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁) :
    Function.Surjective ((bddToCoverRefinement ρ).refineH1Linear
      (holomorphicSheaf (X := X))) := by
  intro y
  obtain ⟨x, hx⟩ := (jBdd_bijective (X := X) 𝒟₁).2 y
  obtain ⟨x₀, hx₀⟩ := surjective_refineH1Bdd (X := X) ρ x
  refine ⟨jBdd 𝒟₀ x₀, ?_⟩
  change (bddToCoverRefinement ρ).refineH1Hom (holomorphicSheaf (X := X))
    (jBdd 𝒟₀ x₀) = y
  rw [jBdd_refineH1 ρ x₀, hx₀, hx]

/-- `cechH1ODZeroLinearEquiv` commutes with refinement pullback. -/
lemma cechH1ODZero_refineH1 [CompactSpace X] [ConnectedSpace X]
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁)
    (q : CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒟₀.innerFiniteCover) :
    cechH1ODZeroLinearEquiv (X := X) (𝒰 := 𝒟₁.innerFiniteCover)
        ((bddToCoverRefinement ρ).refineH1Hom (analyticODSheaf 0) q) =
      (bddToCoverRefinement ρ).refineH1Hom (holomorphicSheaf (X := X))
        (cechH1ODZeroLinearEquiv (X := X) (𝒰 := 𝒟₀.innerFiniteCover) q) := by
  exact (refineH1_cechH1Map (ρ := bddToCoverRefinement ρ)
    (φ := zeroToHoloHom (X := X)) q).symm

/-- Ordinary pullback along a bounded refinement of chart-disk covers is surjective on
`CechH1 (analyticODSheaf 0)`. -/
theorem refineH1_analyticODZero_surjective [CompactSpace X] [ConnectedSpace X]
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁) :
    Function.Surjective ((bddToCoverRefinement ρ).refineH1Linear
      (analyticODSheaf (0 : AnalyticDivisor X))) := by
  intro y
  let e₀ := cechH1ODZeroLinearEquiv (X := X) (𝒰 := 𝒟₀.innerFiniteCover)
  let e₁ := cechH1ODZeroLinearEquiv (X := X) (𝒰 := 𝒟₁.innerFiniteCover)
  obtain ⟨x, hx⟩ := refineH1_holomorphic_surjective (X := X) ρ (e₁ y)
  refine ⟨e₀.symm x, ?_⟩
  apply e₁.injective
  calc
    e₁ ((bddToCoverRefinement ρ).refineH1Linear (analyticODSheaf 0) (e₀.symm x))
        = (bddToCoverRefinement ρ).refineH1Hom (holomorphicSheaf (X := X)) (e₀ (e₀.symm x)) := by
          exact cechH1ODZero_refineH1 (X := X) ρ (e₀.symm x)
    _ = (bddToCoverRefinement ρ).refineH1Hom (holomorphicSheaf (X := X)) x := by
          rw [e₀.apply_symm_apply]
    _ = e₁ y := hx

/-- The ordinary refinement isomorphism on `CechH1 (analyticODSheaf 0)` induced by a bounded
refinement of chart-disk covers. -/
noncomputable def refineH1ODZeroLinearEquiv [CompactSpace X] [ConnectedSpace X]
    {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁) :
    CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒟₀.innerFiniteCover ≃ₗ[ℂ]
      CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒟₁.innerFiniteCover :=
  LinearEquiv.ofBijective
    ((bddToCoverRefinement ρ).refineH1Linear (analyticODSheaf (0 : AnalyticDivisor X)))
    ⟨(bddToCoverRefinement ρ).refineH1Linear_injective _,
      refineH1_analyticODZero_surjective ρ⟩

/-- Cover independence of `finrank CechH1 (analyticODSheaf 0)` under a bounded refinement. -/
theorem finrank_cechH1_analyticODZero_eq_of_bddRefinement [CompactSpace X]
    [ConnectedSpace X] {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁) :
    Module.finrank ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
        𝒟₀.innerFiniteCover) =
      Module.finrank ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
        𝒟₁.innerFiniteCover) :=
  (refineH1ODZeroLinearEquiv (X := X) ρ).finrank_eq

/-- Any two chart-disk covers have a common chart-disk refinement. -/
theorem exists_common_bddRefinement [CompactSpace X]
    (𝒟₀ 𝒟₁ : ChartDiskCover X) :
    ∃ 𝒞 : ChartDiskCover X,
      Nonempty (BddRefinement 𝒟₀ 𝒞) ∧ Nonempty (BddRefinement 𝒟₁ 𝒞) := by
  classical
  have hcov0 : ∀ x : X, ∃ i : Fin 𝒟₀.n, x ∈ (𝒟₀.innerDisk i : Set X) :=
    fun x => 𝒟₀.exists_mem_innerDisk x
  have hcov1 : ∀ x : X, ∃ i : Fin 𝒟₁.n, x ∈ (𝒟₁.innerDisk i : Set X) :=
    fun x => 𝒟₁.exists_mem_innerDisk x
  choose f hf using hcov0
  choose g hg using hcov1
  let allowed : X → Set X := fun x =>
    ((𝒟₀.innerDisk (f x) ⊓ 𝒟₁.innerDisk (g x) : Opens X) : Set X)
  have hallowed_open : ∀ x : X, IsOpen (allowed x) := by
    intro x
    exact (𝒟₀.innerDisk (f x) ⊓ 𝒟₁.innerDisk (g x)).isOpen
  have hmem_allowed : ∀ x : X, x ∈ allowed x := by
    intro x
    exact ⟨hf x, hg x⟩
  have hdisj : ∀ P Q : (∅ : Finset X), P ≠ Q →
      Disjoint (allowed (P : X)) (allowed (Q : X)) := by
    intro P Q _
    exact ((Finset.notMem_empty (P : X)) P.2).elim
  have havoid : ∀ x : X, x ∉ (∅ : Finset X) →
      allowed x ⊆ ((∅ : Finset X) : Set X)ᶜ := by
    intro x _ y _
    simp
  obtain ⟨𝒞, _idx, _hidx, _hcenter, _hUdisj, _hVdisj, _hnonimage, hUallowed, _hinner⟩ :=
    RiemannSurface.exists_isolating_of_allowed (X := X) (∅ : Finset X) allowed
      hallowed_open hmem_allowed hdisj havoid
  have hinner_sub_outer : ∀ i : Fin 𝒞.n,
      ((𝒞.innerDisk i : Opens X) : Set X) ⊆ ((𝒞.U i : Opens X) : Set X) :=
    fun i x hx => 𝒞.inner_subset_outer i hx
  refine ⟨𝒞, ?_, ?_⟩
  · refine ⟨⟨fun i => f (𝒞.center i), ?_⟩⟩
    intro i
    have hsub : ((𝒞.innerDisk i : Opens X) : Set X) ⊆ allowed (𝒞.center i) :=
      (hinner_sub_outer i).trans (hUallowed i)
    exact fun x hx => (hsub hx).1
  · refine ⟨⟨fun i => g (𝒞.center i), ?_⟩⟩
    intro i
    have hsub : ((𝒞.innerDisk i : Opens X) : Set X) ⊆ allowed (𝒞.center i) :=
      (hinner_sub_outer i).trans (hUallowed i)
    exact fun x hx => (hsub hx).2

/-- Cover independence of `finrank CechH1 (analyticODSheaf 0)` for arbitrary chart-disk covers. -/
theorem finrank_cechH1_analyticODZero_eq_of_chartDiskCover [CompactSpace X]
    [ConnectedSpace X] (𝒟₀ 𝒟₁ : ChartDiskCover X) :
    Module.finrank ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
        𝒟₀.innerFiniteCover) =
      Module.finrank ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
        𝒟₁.innerFiniteCover) := by
  obtain ⟨𝒞, ⟨ρ₀⟩, ⟨ρ₁⟩⟩ := exists_common_bddRefinement (X := X) 𝒟₀ 𝒟₁
  exact (finrank_cechH1_analyticODZero_eq_of_bddRefinement (X := X) ρ₀).trans
    (finrank_cechH1_analyticODZero_eq_of_bddRefinement (X := X) ρ₁).symm

/-- `analyticGenus X` is independent of the chosen chart-disk cover. -/
theorem analyticGenus_eq_finrank_cechH1_ODZero_of_chartDiskCover [CompactSpace X]
    [ConnectedSpace X] (𝒟 : ChartDiskCover X) :
    Module.finrank ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
        𝒟.innerFiniteCover) = analyticGenus (X := X) := by
  rw [RiemannSurface.MeroField.analyticGenus_eq_finrank_cechH1_ODZero (X := X)]
  exact (finrank_cechH1_analyticODZero_eq_of_chartDiskCover (X := X)
    (fixedChartDiskCover (X := X)) 𝒟).symm

/-- Dimension equality for holomorphic Čech `H¹` under a bounded refinement. -/
theorem finrank_cechH1_holomorphic_eq_of_bddRefinement [CompactSpace X]
    [ConnectedSpace X] {𝒟₀ 𝒟₁ : ChartDiskCover X} (ρ : BddRefinement 𝒟₀ 𝒟₁) :
    Module.finrank ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒟₀.innerFiniteCover) =
      Module.finrank ℂ (CechH1 (holomorphicSheaf (X := X)) 𝒟₁.innerFiniteCover) := by
  rw [← (cechH1ODZeroLinearEquiv (X := X) (𝒰 := 𝒟₀.innerFiniteCover)).finrank_eq,
    ← (cechH1ODZeroLinearEquiv (X := X) (𝒰 := 𝒟₁.innerFiniteCover)).finrank_eq]
  exact finrank_cechH1_analyticODZero_eq_of_bddRefinement (X := X) ρ


/-! ## Step 1: the principal-parts connecting map and its rank -/

section PrincipalParts

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [CompactSpace X] [ConnectedSpace X]

/-- Transport `sumPointDivisor S` to the place space as the sum of the place divisors. -/
lemma mapDivisor_sumPointDivisor (S : Finset X) :
    mapDivisor (sumPointDivisor S) =
      ∑ P ∈ S, Finsupp.single (placeAt P) (1 : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [sumPointDivisor, mapDivisor_zero]
  | insert a s ha ih =>
      rw [show sumPointDivisor (insert a s) = pointDivisor a + sumPointDivisor s from by
        simp [sumPointDivisor, Finset.sum_insert ha]]
      rw [mapDivisor_add, mapDivisor_pointDivisor, ih]
      simp [Finset.sum_insert ha]

/-- The degree of the transported sum-of-points divisor is the cardinality of `S`. -/
lemma degree_mapDivisor_sumPointDivisor (S : Finset X) :
    Divisor.degree (mapDivisor (sumPointDivisor S)) = (S.card : ℤ) := by
  classical
  rw [mapDivisor_degree, analyticDegree_eq_sum, support_sumPointDivisor]
  simp [sumPointDivisor_apply]

/-- The analytic Riemann--Roch value `ell(mapDivisor (∑ S))` for `S.card > 2g`. -/
lemma ell_mapDivisor_sumPointDivisor_of_card (S : Finset X)
    {eta : Ω[MeroField X⁄ℂ]} (heta : eta ≠ 0)
    (hcard : 2 * AlgebraicCurve.genus ℂ (MeroField X) < S.card) :
    ell (mapDivisor ((0 : AnalyticDivisor X) + sumPointDivisor S)) =
      S.card + 1 - AlgebraicCurve.genus ℂ (MeroField X) := by
  classical
  let g : ℕ := AlgebraicCurve.genus ℂ (MeroField X)
  let D : AnalyticDivisor X := (0 : AnalyticDivisor X) + sumPointDivisor S
  let K : Divisor ℂ (MeroField X) := canonicalDivisorOf heta
  have hpair := riemannRoch_and_constantsAreBase (K := ℂ) (F := MeroField X)
  have hRR : FunctionFieldRiemannRoch ℂ (MeroField X) := hpair.1
  have hC : ConstantsAreBase ℂ (MeroField X) := hpair.2
  have hKdeg : Divisor.degree K = 2 * (g : ℤ) - 2 := by
    dsimp [K, g]
    exact degree_canonicalDivisor_eq_of_riemannRoch hRR hC heta
  have hD0eq : D = sumPointDivisor S := by simp [D]
  have hDdeg : Divisor.degree (mapDivisor D) = (S.card : ℤ) := by
    rw [hD0eq]
    exact degree_mapDivisor_sumPointDivisor S
  have hcardZ : 2 * (g : ℤ) < (S.card : ℤ) := by
    dsimp [g]
    exact_mod_cast hcard
  have hKDneg : Divisor.degree (K - mapDivisor D) < 0 := by
    rw [map_sub, hKdeg, hDdeg]
    omega
  have hKDzero : ell (K - mapDivisor D) = 0 :=
    ell_eq_zero_of_degree_neg hKDneg
  have hRRD : (ell (mapDivisor D) : ℤ) -
      (ell (K - mapDivisor D) : ℤ) =
      Divisor.degree (mapDivisor D) + 1 - (g : ℤ) := by
    dsimp [K, g]
    exact riemannRoch_mapDivisor D heta
  rw [hKDzero, Nat.cast_zero, sub_zero, hDdeg] at hRRD
  have hcardg : g ≤ S.card + 1 := by
    dsimp [g]
    omega
  have hnat : ell (mapDivisor D) = S.card + 1 - g := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sub hcardg]
    push_cast
    exact hRRD
  simpa [D, g] using hnat

/-- The multi-point short exact sequence
`0 → O_X → O_X(D_S) → ∏ P ∈ S, ℂ_P → 0` on an isolating chart-disk cover. -/
theorem multiPointShortExactOnCover_of_isolating
    (S : Finset X) (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n)
    (hidx : Function.Injective idx)
    (hcenter : ∀ P : S, 𝒟.center (idx P) = (P : X))
    (hUdisj : ∀ P Q : S, P ≠ Q →
      Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
               ((𝒟.U (idx Q) : Opens X) : Set X))
    (hnonimage : ∀ i : Fin 𝒟.n, i ∉ Set.range idx →
      ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X)) :
    ShortExactOnCover 𝒟.innerFiniteCover (multiPointInclHom S)
      (multiPointPrincipalPartHom S) := by
  refine shortExactOnCover_of_isolating_multi (0 : AnalyticDivisor X) S 𝒟 S
    (fun P => P.2) idx hidx hcenter hUdisj hnonimage ?_
  intro Q hQ
  have hQ' : Q ∈ (0 + sumPointDivisor S).support := by simpa using hQ
  rw [zero_add, support_sumPointDivisor] at hQ'
  exact hQ'

/-- The principal-parts connecting map
`CechH0 (multiSkyscraperSheaf S) 𝒰 → CechH1 (analyticODSheaf 0) 𝒰`. -/
noncomputable def multiPointConnectingHom
    (S : Finset X) (𝒟 : ChartDiskCover X)
    (hSes : ShortExactOnCover 𝒟.innerFiniteCover (multiPointInclHom S)
      (multiPointPrincipalPartHom S)) :
    CechH0 (multiSkyscraperSheaf S) 𝒟.innerFiniteCover →ₗ[ℂ]
      CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒟.innerFiniteCover :=
  connectingHomLinear 𝒟.innerFiniteCover hSes

/-- The principal-parts connecting map attached to an isolating cover for `S`. -/
noncomputable def multiPointConnectingHomOfIsolating
    (S : Finset X) (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n)
    (hidx : Function.Injective idx)
    (hcenter : ∀ P : S, 𝒟.center (idx P) = (P : X))
    (hUdisj : ∀ P Q : S, P ≠ Q →
      Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
               ((𝒟.U (idx Q) : Opens X) : Set X))
    (hnonimage : ∀ i : Fin 𝒟.n, i ∉ Set.range idx →
      ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X)) :
    CechH0 (multiSkyscraperSheaf S) 𝒟.innerFiniteCover →ₗ[ℂ]
      CechH1 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒟.innerFiniteCover :=
  multiPointConnectingHom S 𝒟
    (multiPointShortExactOnCover_of_isolating S 𝒟 idx hidx hcenter hUdisj hnonimage)

/-- **Principal-parts rank.**  For `S.card > 2 * genus`, the connecting map of the
multi-point principal-parts sequence has rank equal to the algebraic genus. -/
theorem finrank_range_multiPointConnectingHom_eq_genus
    (S : Finset X) (𝒟 : ChartDiskCover X)
    (hSes : ShortExactOnCover 𝒟.innerFiniteCover (multiPointInclHom S)
      (multiPointPrincipalPartHom S))
    (hcard : 2 * AlgebraicCurve.genus ℂ (MeroField X) < S.card) :
    Module.finrank ℂ (LinearMap.range (multiPointConnectingHom S 𝒟 hSes)) =
      AlgebraicCurve.genus ℂ (MeroField X) := by
  classical
  let g : ℕ := AlgebraicCurve.genus ℂ (MeroField X)
  let D : AnalyticDivisor X := (0 : AnalyticDivisor X) + sumPointDivisor S
  let f := cechH0MapLinear (𝒰 := 𝒟.innerFiniteCover) (multiPointInclHom S)
  let π := cechH0MapLinear (𝒰 := 𝒟.innerFiniteCover) (multiPointPrincipalPartHom S)
  let δ := multiPointConnectingHom S 𝒟 hSes
  change Module.finrank ℂ (LinearMap.range δ) = g
  have hInclLin : LinearSheafHom (analyticODSheaf (0 : AnalyticDivisor X))
      (analyticODSheaf (0 + sumPointDivisor S)) (multiPointInclHom S) :=
    divisorInclFinsetHom_linear 0 S
  have hPartLin : LinearSheafHom (analyticODSheaf (0 + sumPointDivisor S))
      (multiSkyscraperSheaf S) (multiPointPrincipalPartHom S) :=
    multiPrincipalPartHom_linear 0 S
  haveI := hInclLin
  haveI := hPartLin
  have hseq := sixTermExactSeq (𝒰 := 𝒟.innerFiniteCover)
    (ι := multiPointInclHom S) (π := multiPointPrincipalPartHom S) hSes
  have hf_inj : Function.Injective f := by
    change Function.Injective
      (cechH0Map (multiPointInclHom S) 𝒟.innerFiniteCover)
    exact hseq.1
  have hfg : Function.Exact f π := by
    change Function.Exact
      (cechH0Map (multiPointInclHom S) 𝒟.innerFiniteCover)
      (cechH0Map (multiPointPrincipalPartHom S) 𝒟.innerFiniteCover)
    exact hseq.2.1
  have hgδ : Function.Exact π δ := by
    dsimp [π, δ, multiPointConnectingHom]
    change Function.Exact
      (cechH0Map (multiPointPrincipalPartHom S) 𝒟.innerFiniteCover)
      (connectingHom 𝒟.innerFiniteCover (multiPointInclHom S)
        (multiPointPrincipalPartHom S) hSes)
    exact hseq.2.2.1
  have hkerπ : LinearMap.ker π = LinearMap.range f :=
    (range_eq_ker_of_exact f π hfg).symm
  have hrangeπ : LinearMap.range π = LinearMap.ker δ :=
    range_eq_ker_of_exact π δ hgδ
  haveI hfinMulti : FiniteDimensional ℂ
      (CechH0 (multiSkyscraperSheaf S) 𝒟.innerFiniteCover) :=
    finiteDimensional_cechH0_multiSkyscraper (X := X) (𝒰 := 𝒟.innerFiniteCover) S
  haveI hfinD : FiniteDimensional ℂ
      (CechH0 (analyticODSheaf D) 𝒟.innerFiniteCover) := by
    haveI : FiniteDimensional ℂ (ODSection D (⊤ : Opens X)) :=
      finiteDimensional_ODSection_top D
    exact finiteDimensional_cechH0_of_ODSection_top D 𝒟.innerFiniteCover
  haveI hfin0 : FiniteDimensional ℂ
      (CechH0 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒟.innerFiniteCover) := by
    haveI : FiniteDimensional ℂ (ODSection (0 : AnalyticDivisor X) (⊤ : Opens X)) :=
      finiteDimensional_ODSection_top (0 : AnalyticDivisor X)
    exact finiteDimensional_cechH0_of_ODSection_top (0 : AnalyticDivisor X)
      𝒟.innerFiniteCover
  have h0 : Module.finrank ℂ
      (CechH0 (analyticODSheaf (0 : AnalyticDivisor X)) 𝒟.innerFiniteCover) = 1 :=
    finrank_cechH0_ODZero (X := X) (𝒰 := 𝒟.innerFiniteCover)
  have hDfin : Module.finrank ℂ
      (CechH0 (analyticODSheaf D) 𝒟.innerFiniteCover) = ell (mapDivisor D) :=
    finrank_cechH0_eq_ell_mapDivisor D 𝒟.innerFiniteCover
  have hkerπdim : Module.finrank ℂ (LinearMap.ker π) =
      Module.finrank ℂ (CechH0 (analyticODSheaf (0 : AnalyticDivisor X))
        𝒟.innerFiniteCover) := by
    rw [hkerπ]
    exact LinearMap.finrank_range_of_inj hf_inj
  have hgr := LinearMap.finrank_range_add_finrank_ker π
  rw [hkerπdim, h0] at hgr
  have hkerδ_fin : (Module.finrank ℂ (LinearMap.ker δ) : ℤ) =
      (ell (mapDivisor D) : ℤ) - 1 := by
    have hsum : Module.finrank ℂ (CechH0 (analyticODSheaf D) 𝒟.innerFiniteCover) =
        Module.finrank ℂ (LinearMap.range π) + 1 := hgr.symm
    have hsumZ : (Module.finrank ℂ
          (CechH0 (analyticODSheaf D) 𝒟.innerFiniteCover) : ℤ) =
        (Module.finrank ℂ (LinearMap.range π) : ℤ) + 1 := by
      exact_mod_cast hsum
    have hDZ : (Module.finrank ℂ
          (CechH0 (analyticODSheaf D) 𝒟.innerFiniteCover) : ℤ) =
        (ell (mapDivisor D) : ℤ) := by
      exact_mod_cast hDfin
    have hrangeZ : (Module.finrank ℂ (LinearMap.range π) : ℤ) =
        (ell (mapDivisor D) : ℤ) - 1 := by
      omega
    calc
      (Module.finrank ℂ (LinearMap.ker δ) : ℤ) =
          (Module.finrank ℂ (LinearMap.range π) : ℤ) := by rw [hrangeπ]
      _ = (ell (mapDivisor D) : ℤ) - 1 := hrangeZ
  obtain ⟨heta, heta_ne⟩ : ∃ eta : Ω[MeroField X⁄ℂ], eta ≠ 0 := exists_ne 0
  have hellD : ell (mapDivisor D) = S.card + 1 - g := by
    have h := ell_mapDivisor_sumPointDivisor_of_card (X := X) S heta_ne hcard
    simpa [D, g] using h
  have hsource : Module.finrank ℂ
      (CechH0 (multiSkyscraperSheaf S) 𝒟.innerFiniteCover) = S.card :=
    finrank_cechH0_multiSkyscraper (X := X) (𝒰 := 𝒟.innerFiniteCover) S
  have hrn := LinearMap.finrank_range_add_finrank_ker δ
  rw [hsource] at hrn
  have hrnZ : (Module.finrank ℂ (LinearMap.range δ) : ℤ) +
      (Module.finrank ℂ (LinearMap.ker δ) : ℤ) = (S.card : ℤ) := by
    exact_mod_cast hrn
  have hrangeZ : (Module.finrank ℂ (LinearMap.range δ) : ℤ) = (g : ℤ) := by
    have h1 : (Module.finrank ℂ (LinearMap.ker δ) : ℤ) =
        (ell (mapDivisor D) : ℤ) - 1 := hkerδ_fin
    have h2 : (ell (mapDivisor D) : ℤ) = (S.card : ℤ) + 1 - (g : ℤ) := by
      rw [hellD]
      -- cast the natural-number subtraction
      have hcardg : g ≤ S.card + 1 := by
        dsimp [g]
        omega
      rw [Nat.cast_sub hcardg]
      push_cast
      ring
    omega
  exact_mod_cast hrangeZ

/-- Isolating-cover form of the principal-parts rank theorem. -/
theorem finrank_range_multiPointConnectingHomOfIsolating_eq_genus
    (S : Finset X) (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n)
    (hidx : Function.Injective idx)
    (hcenter : ∀ P : S, 𝒟.center (idx P) = (P : X))
    (hUdisj : ∀ P Q : S, P ≠ Q →
      Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
               ((𝒟.U (idx Q) : Opens X) : Set X))
    (hnonimage : ∀ i : Fin 𝒟.n, i ∉ Set.range idx →
      ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X))
    (hcard : 2 * AlgebraicCurve.genus ℂ (MeroField X) < S.card) :
    Module.finrank ℂ
        (LinearMap.range (multiPointConnectingHomOfIsolating S 𝒟 idx hidx hcenter
          hUdisj hnonimage)) =
      AlgebraicCurve.genus ℂ (MeroField X) :=
  finrank_range_multiPointConnectingHom_eq_genus S 𝒟
    (multiPointShortExactOnCover_of_isolating S 𝒟 idx hidx hcenter hUdisj hnonimage) hcard

/-- Existence form: for any finite set `S` with `S.card > 2 * genus`, there is an
isolating chart-disk cover on whose inner cover the principal-parts connecting map has
rank equal to the algebraic genus. -/
theorem exists_finrank_range_multiPointConnectingHom_eq_genus
    (S : Finset X)
    (hcard : 2 * AlgebraicCurve.genus ℂ (MeroField X) < S.card) :
    ∃ (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n)
      (hidx : Function.Injective idx)
      (hcenter : ∀ P : S, 𝒟.center (idx P) = (P : X))
      (hUdisj : ∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
                 ((𝒟.U (idx Q) : Opens X) : Set X))
      (hnonimage : ∀ i : Fin 𝒟.n, i ∉ Set.range idx →
        ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X)),
      Module.finrank ℂ
          (LinearMap.range (multiPointConnectingHomOfIsolating S 𝒟 idx hidx hcenter
            hUdisj hnonimage)) =
        AlgebraicCurve.genus ℂ (MeroField X) := by
  classical
  obtain ⟨𝒟, idx, _ρ, hidx, hcenter, _hUsub, _hwithin, hUdisj, _hVdisj,
      hnonimage, _hinner⟩ :=
    RiemannSurface.CechBound.exists_bddRefinement_isolatingWithin
      (X := X) (fixedChartDiskCover (X := X)) S (fun _ => Set.univ)
      (fun _ => isOpen_univ) (fun _ => Set.mem_univ _)
  exact ⟨𝒟, idx, hidx, hcenter, hUdisj, hnonimage,
    finrank_range_multiPointConnectingHomOfIsolating_eq_genus S 𝒟 idx hidx
      hcenter hUdisj hnonimage hcard⟩

/-- Combined isolating-refinement package: for `S.card > 2 * genus` there is a bounded
refinement of the fixed chart-disk cover whose principal-parts connecting map has rank
equal to the algebraic genus, and whose ordinary `H¹(O_X)` dimension equals `analyticGenus`. -/
theorem exists_isolatingRefinement_principalParts_rank_eq_genus
    (S : Finset X)
    (hcard : 2 * AlgebraicCurve.genus ℂ (MeroField X) < S.card) :
    ∃ (𝒟 : ChartDiskCover X) (idx : S → Fin 𝒟.n)
      (_ρ : BddRefinement (fixedChartDiskCover (X := X)) 𝒟)
      (hidx : Function.Injective idx)
      (hcenter : ∀ P : S, 𝒟.center (idx P) = (P : X))
      (hUdisj : ∀ P Q : S, P ≠ Q →
        Disjoint ((𝒟.U (idx P) : Opens X) : Set X)
                 ((𝒟.U (idx Q) : Opens X) : Set X))
      (hnonimage : ∀ i : Fin 𝒟.n, i ∉ Set.range idx →
        ∀ P : S, (P : X) ∉ ((𝒟.U i : Opens X) : Set X)),
      Module.finrank ℂ
          (LinearMap.range (multiPointConnectingHomOfIsolating S 𝒟 idx hidx hcenter
            hUdisj hnonimage)) =
        AlgebraicCurve.genus ℂ (MeroField X) ∧
      Module.finrank ℂ (CechH1 (analyticODSheaf (0 : AnalyticDivisor X))
          𝒟.innerFiniteCover) = analyticGenus (X := X) := by
  classical
  obtain ⟨𝒟, idx, ρ, hidx, hcenter, _hUsub, _hwithin, hUdisj, _hVdisj,
      hnonimage, _hinner⟩ :=
    RiemannSurface.CechBound.exists_bddRefinement_isolatingWithin
      (X := X) (fixedChartDiskCover (X := X)) S (fun _ => Set.univ)
      (fun _ => isOpen_univ) (fun _ => Set.mem_univ _)
  exact ⟨𝒟, idx, ρ, hidx, hcenter, hUdisj, hnonimage,
    finrank_range_multiPointConnectingHomOfIsolating_eq_genus S 𝒟 idx hidx
      hcenter hUdisj hnonimage hcard,
    analyticGenus_eq_finrank_cechH1_ODZero_of_chartDiskCover (X := X) 𝒟⟩

end PrincipalParts

end ChartDiskRefinement

end OrdinaryRefinement

end RiemannSurface.AnalyticGenusSupport
