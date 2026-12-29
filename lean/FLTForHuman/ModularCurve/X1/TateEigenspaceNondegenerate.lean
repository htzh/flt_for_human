/-
Nondegeneracy of the base-changed similitudes pairing restricted to the
minimal-level Tate-module eigenspace of a good Hecke character, via
simultaneous splitting by commuting semisimple operators.

This is a new construction module for the alternate WP2/WP3 route; no single
pin row carries these statements.
-/
module

public import FLTForHuman.ModularCurve.X1.TatePairingEigenspace
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Module Polynomial

namespace ModularCurve


variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem isCompl_ker_range_of_isSemisimple (f : Module.End K V)
    (hf : f.IsSemisimple) :
    IsCompl (LinearMap.ker f) (LinearMap.range f) := by
  classical
  have hker : LinearMap.ker f ∈ Module.End.invtSubmodule f := by
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    rw [Submodule.mem_comap]
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hx, map_zero]
  obtain ⟨Q, hQ, hcompl⟩ := (Module.End.isSemisimple_iff.mp hf) (LinearMap.ker f) hker
  have hQf : ∀ x ∈ Q, f x ∈ Q := by
    rw [Module.End.mem_invtSubmodule] at hQ
    exact fun x hx => hQ hx
  have hQeq : Q = LinearMap.range f := by
    apply le_antisymm
    · intro q hq
      have hinj : Function.Injective (LinearMap.restrict f hQ) := by
        intro a b hab
        have hab' : f (a : V) = f (b : V) := congrArg Subtype.val hab
        have hsub : ((a : V) - (b : V)) ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub, hab', sub_self]
        have hmemQ : ((a : V) - (b : V)) ∈ Q := Q.sub_mem a.2 b.2
        have hinf : ((a : V) - (b : V)) ∈ LinearMap.ker f ⊓ Q :=
          Submodule.mem_inf.mpr ⟨hsub, hmemQ⟩
        rw [hcompl.inf_eq_bot] at hinf
        have hzero : (a : V) - (b : V) = 0 := by simpa using hinf
        exact Subtype.ext (sub_eq_zero.mp hzero)
      have hsurj : Function.Surjective (LinearMap.restrict f hQ) :=
        LinearMap.surjective_of_injective hinj
      obtain ⟨a, ha⟩ := hsurj ⟨q, hq⟩
      refine ⟨(a : V), ?_⟩
      have hva := congrArg Subtype.val ha
      exact hva
    · intro y hy
      rw [LinearMap.mem_range] at hy
      obtain ⟨x, rfl⟩ := hy
      have hx : x ∈ LinearMap.ker f ⊔ Q := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨k, hk, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
      rw [LinearMap.mem_ker] at hk
      rw [show f (k + q) = f q by rw [map_add, hk, zero_add]]
      exact hQf q hq
  rw [← hQeq]
  exact hcompl


omit [FiniteDimensional K V] in
theorem selfAdjointOp_sub (B : LinearMap.BilinForm K V) {f g : Module.End K V}
    (hf : SelfAdjointOp B f) (hg : SelfAdjointOp B g) :
    SelfAdjointOp B (f - g) := by
  intro x y
  have hf' := hf x y
  have hg' := hg x y
  change B (f x - g x) y = B x (f y - g y)
  rw [map_sub B (f x) (g x), LinearMap.sub_apply, map_sub (B x) (f y) (g y), hf', hg']

omit [FiniteDimensional K V] in
theorem selfAdjointOp_smul_one (B : LinearMap.BilinForm K V) (c : K) :
    SelfAdjointOp B (c • (1 : Module.End K V)) := by
  intro x y
  change B (c • x) y = B x (c • y)
  rw [map_smul, LinearMap.smul_apply, map_smul]

omit [FiniteDimensional K V] in
theorem selfAdjointOp_algebraMap_end (B : LinearMap.BilinForm K V) (c : K) :
    SelfAdjointOp B (algebraMap K (Module.End K V) c) := by
  have h : algebraMap K (Module.End K V) c = c • (1 : Module.End K V) := by
    apply LinearMap.ext
    intro x
    rw [Module.algebraMap_end_apply]
    rfl
  rw [h]
  exact selfAdjointOp_smul_one B c

omit [FiniteDimensional K V] in
theorem commute_sub_algebraMap {f g : Module.End K V} (hfg : Commute f g) (a b : K) :
    Commute (f - algebraMap K (Module.End K V) a)
      (g - algebraMap K (Module.End K V) b) := by
  have hb : ∀ y : V, (algebraMap K (Module.End K V) b) y = b • y :=
    fun y => Module.algebraMap_end_apply K K V b y
  have ha : ∀ y : V, (algebraMap K (Module.End K V) a) y = a • y :=
    fun y => Module.algebraMap_end_apply K K V a y
  have hfgx : ∀ x : V, f (g x) = g (f x) := fun x => congrArg (fun F => F x) hfg
  apply LinearMap.ext
  intro x
  change (f - algebraMap K (Module.End K V) a)
      ((g - algebraMap K (Module.End K V) b) x) =
    (g - algebraMap K (Module.End K V) b)
      ((f - algebraMap K (Module.End K V) a) x)
  simp only [LinearMap.sub_apply, hb, ha]
  rw [map_sub f, map_smul f, map_sub g, map_smul g]
  rw [smul_sub, smul_sub, hfgx x]
  rw [smul_smul, smul_smul, mul_comm a b]
  abel

def listKer (L : List (Module.End K V)) : Submodule K V :=
  L.foldr (fun f acc => LinearMap.ker f ⊓ acc) ⊤

def listRange (L : List (Module.End K V)) : Submodule K V :=
  L.foldr (fun f acc => LinearMap.range f ⊔ acc) ⊥

omit [FiniteDimensional K V] in
lemma mem_listKer_iff (L : List (Module.End K V)) (x : V) :
    x ∈ listKer L ↔ ∀ f ∈ L, x ∈ LinearMap.ker f := by
  induction L with
  | nil => simp [listKer]
  | cons f t ih =>
      rw [show listKer (f :: t) = LinearMap.ker f ⊓ listKer t from rfl, Submodule.mem_inf]
      rw [ih]
      constructor
      · rintro ⟨hf, ht⟩ g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hf
        · exact ht g hg
      · intro h
        exact ⟨h f (by simp), fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

omit [FiniteDimensional K V] in
lemma map_mem_listKer (S : Module.End K V) {L : List (Module.End K V)}
    (hcomm : ∀ g ∈ L, Commute S g) {x : V} (hx : x ∈ listKer L) :
    S x ∈ listKer L := by
  rw [mem_listKer_iff] at hx ⊢
  intro g hg
  have hxg : g x = 0 := by
    have := hx g hg
    rwa [LinearMap.mem_ker] at this
  have hSG : g (S x) = S (g x) :=
    (congrArg (fun T : Module.End K V => T x) (hcomm g hg)).symm
  rw [LinearMap.mem_ker, hSG, hxg, map_zero]

omit [FiniteDimensional K V] in
lemma map_mem_listRange (S : Module.End K V) {L : List (Module.End K V)}
    (hcomm : ∀ g ∈ L, Commute S g) {x : V} (hx : x ∈ listRange L) :
    S x ∈ listRange L := by
  induction L generalizing x with
  | nil =>
      rw [show listRange ([] : List (Module.End K V)) = ⊥ from rfl,
        Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
  | cons g t ih =>
      rw [show listRange (g :: t) = LinearMap.range g ⊔ listRange t from rfl,
        Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, hxsum⟩ := hx
      rw [show listRange (g :: t) = LinearMap.range g ⊔ listRange t from rfl,
        ← hxsum, map_add]
      apply Submodule.add_mem_sup
      · rw [LinearMap.mem_range] at hy ⊢
        obtain ⟨v, hv⟩ := hy
        rw [← hv]
        refine ⟨S v, ?_⟩
        have hSG : g (S v) = S (g v) :=
          (congrArg (fun T : Module.End K V => T v) (hcomm g (by simp))).symm
        exact hSG
      · exact ih (fun h ht => hcomm h (List.mem_cons_of_mem _ ht)) hz

omit [FiniteDimensional K V] in
theorem bilinear_orthogonal_listRange (B : LinearMap.BilinForm K V)
    (S : List (Module.End K V)) (x : V)
    (hzero : ∀ f ∈ S, f x = 0)
    (hsa : ∀ f ∈ S, SelfAdjointOp B f) :
    ∀ r ∈ listRange S, B x r = 0 := by
  induction S with
  | nil =>
      intro r hr
      rw [show listRange ([] : List (Module.End K V)) = ⊥ from rfl,
        Submodule.mem_bot] at hr
      rw [hr, map_zero]
  | cons f t ih =>
      intro r hr
      rw [show listRange (f :: t) = LinearMap.range f ⊔ listRange t from rfl,
        Submodule.mem_sup] at hr
      obtain ⟨a, ha, b, hb, hab⟩ := hr
      have hfa : B x a = 0 := by
        rw [LinearMap.mem_range] at ha
        obtain ⟨v, rfl⟩ := ha
        have hx0 : f x = 0 := hzero f (by simp)
        have h := (hsa f (by simp) x v).symm
        refine h.trans ?_
        rw [hx0]
        simp
      have hfb : B x b = 0 :=
        ih (fun g hg => hzero g (List.mem_cons_of_mem _ hg))
          (fun g hg => hsa g (List.mem_cons_of_mem _ hg)) b hb
      rw [← hab, map_add, hfa, hfb, add_zero]

private theorem isCompl_listKer_listRange_cons
    (S : Module.End K V) (t : List (Module.End K V))
    (hsemiS : S.IsSemisimple)
    (hcomm_t : ∀ f ∈ t, Commute S f)
    (ih : IsCompl (listKer t) (listRange t)) :
    IsCompl (listKer (S :: t)) (listRange (S :: t)) := by
  classical
  set U := listKer t
  set R := listRange t
  have hUle : U ≤ Submodule.comap S U := by
    intro x hx
    rw [Submodule.mem_comap]
    exact map_mem_listKer S hcomm_t (show x ∈ listKer t from hx)
  have hUmap : Submodule.map S U ≤ U := by
    intro x hx
    rw [Submodule.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact map_mem_listKer S hcomm_t (show u ∈ listKer t from hu)
  have hRmap : Submodule.map S R ≤ R := by
    intro x hx
    rw [Submodule.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact map_mem_listRange S hcomm_t (show r ∈ listRange t from hr)
  have hUinv : U ∈ S.invtSubmodule := (Module.End.mem_invtSubmodule S).mpr hUle
  let fU : Module.End K U := S.restrict hUinv
  have hSrest : Module.End.IsSemisimple fU :=
    Module.End.IsSemisimple.restrict (f := S) hUinv hsemiS
  have hcomplU := isCompl_ker_range_of_isSemisimple fU hSrest
  have hkerEq : (LinearMap.ker fU).map U.subtype = LinearMap.ker S ⊓ U := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha0 : fU a = 0 := by
        have h : a ∈ LinearMap.ker fU := ha
        rw [LinearMap.mem_ker] at h
        exact h
      have hva := congrArg (fun z : U => (z : V)) ha0
      change S (a : V) = 0 at hva
      exact Submodule.mem_inf.mpr ⟨hva, a.2⟩
    · intro hx
      rw [Submodule.mem_inf] at hx
      have hmem : (⟨x, hx.2⟩ : U) ∈ LinearMap.ker fU := by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change S x = (0 : V)
        exact hx.1
      exact ⟨⟨x, hx.2⟩, hmem, rfl⟩
  have hrangeEq : (LinearMap.range fU).map U.subtype = Submodule.map S U := by
    ext x
    constructor
    · rintro ⟨b, ⟨a, rfl⟩, rfl⟩
      rw [Submodule.mem_map]
      refine ⟨(a : V), a.2, ?_⟩
      rfl
    · intro hx
      rw [Submodule.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      refine ⟨fU ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, ?_⟩
      rfl
  have hdisjUV : Disjoint (LinearMap.ker S ⊓ U) (Submodule.map S U) := by
    have h := Submodule.disjoint_map (f := U.subtype)
      (show Function.Injective (U.subtype : U → V) from Subtype.coe_injective) hcomplU.disjoint
    rwa [hkerEq, hrangeEq] at h
  have hsupU : (LinearMap.ker S ⊓ U) ⊔ Submodule.map S U = U := by
    have h := congrArg (Submodule.map U.subtype) hcomplU.sup_eq_top
    rw [Submodule.map_sup, hkerEq, hrangeEq, Submodule.map_top,
      Submodule.range_subtype] at h
    exact h
  have hnewR : LinearMap.range S ⊔ R = Submodule.map S U ⊔ R := by
    have hUR : U ⊔ R = ⊤ := ih.sup_eq_top
    have h1 : LinearMap.range S = Submodule.map S ⊤ := (Submodule.map_top S).symm
    rw [h1, ← hUR, Submodule.map_sup]
    rw [sup_assoc, sup_eq_right.mpr hRmap]
  rw [show listKer (S :: t) = LinearMap.ker S ⊓ U from rfl,
    show listRange (S :: t) = LinearMap.range S ⊔ R from rfl, hnewR]
  constructor
  · rw [disjoint_iff_inf_le]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨hxW, hxR⟩ := hx
    rw [Submodule.mem_sup] at hxR
    obtain ⟨s, hs, r, hr, hsr⟩ := hxR
    have hxU : x ∈ U := hxW.2
    have hsU : s ∈ U := hUmap hs
    have hxsubU : x - s ∈ U := U.sub_mem hxU hsU
    have hxsubR : x - s ∈ R := by
      rw [show x - s = r by rw [← hsr]; abel]
      exact hr
    have hinf : x - s ∈ U ⊓ R := Submodule.mem_inf.mpr ⟨hxsubU, hxsubR⟩
    rw [ih.inf_eq_bot] at hinf
    have hxs : x = s := sub_eq_zero.mp (by simpa using hinf)
    have hxinf : x ∈ (LinearMap.ker S ⊓ U) ⊓ Submodule.map S U := by
      rw [Submodule.mem_inf]
      exact ⟨hxW, by rw [hxs]; exact hs⟩
    have hdisj := disjoint_iff.mp hdisjUV
    rw [hdisj] at hxinf
    simpa using hxinf
  · rw [codisjoint_iff]
    apply le_antisymm le_top
    intro v _
    have hv : v ∈ U ⊔ R := by rw [ih.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hv
    obtain ⟨u, hu, r, hr, hur⟩ := hv
    have hu' : u ∈ (LinearMap.ker S ⊓ U) ⊔ Submodule.map S U := by
      rw [hsupU]; exact hu
    rw [Submodule.mem_sup] at hu'
    obtain ⟨w, hw, s, hs, hws⟩ := hu'
    rw [Submodule.mem_sup]
    refine ⟨w, hw, s + r, ?_, ?_⟩
    · rw [Submodule.mem_sup]
      exact ⟨s, hs, r, hr, rfl⟩
    · rw [← hur, ← hws, add_assoc]

private theorem isCompl_listKer_listRange_aux
    (L : List (Module.End K V))
    (hsemi : ∀ f ∈ L, f.IsSemisimple)
    (hcomm : ∀ f ∈ L, ∀ g ∈ L, Commute f g) :
    IsCompl (listKer L) (listRange L) := by
  induction L with
  | nil =>
      rw [show listKer ([] : List (Module.End K V)) = ⊤ from rfl,
        show listRange ([] : List (Module.End K V)) = ⊥ from rfl]
      exact isCompl_top_bot
  | cons S t ih =>
      exact isCompl_listKer_listRange_cons S t (hsemi S (by simp))
        (fun f hf => hcomm S (by simp) f (List.mem_cons_of_mem _ hf))
        (ih (fun f hf => hsemi f (List.mem_cons_of_mem _ hf))
          (fun f hf g hg => hcomm f (List.mem_cons_of_mem _ hf)
            g (List.mem_cons_of_mem _ hg)))



theorem minpoly_squarefree_of_isReduced
    {A : Type*} [CommRing A] [Algebra ℚ A] [Module.Finite ℚ A] [IsReduced A] (t : A) :
    Squarefree (minpoly ℚ t) := by
  have hint : IsIntegral ℚ t := IsIntegral.of_finite ℚ t
  have hnt : minpoly ℚ t ≠ 0 := minpoly.ne_zero hint
  rw [← isRadical_iff_squarefree_of_ne_zero hnt]
  intro n f hf
  rcases n with _ | n
  · rw [pow_zero] at hf
    exact hf.trans (one_dvd f)
  · obtain ⟨g, hg⟩ := hf
    have heval : Polynomial.aeval t (f ^ (n + 1)) = 0 := by
      rw [hg, map_mul, minpoly.aeval, zero_mul]
    rw [map_pow] at heval
    have hnil : IsNilpotent (Polynomial.aeval t f) := ⟨n + 1, heval⟩
    have hzero : Polynomial.aeval t f = 0 := hnil.eq_zero
    exact minpoly.dvd ℚ t hzero


section GoodActionSemisimple

variable {M N p : ℕ} [NeZero M] [NeZero N] [Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℚ_[p] K] [IsScalarTower ℚ ℚ_[p] K]

omit [IsScalarTower ℚ ℚ_[p] K] in
theorem aeval_actionK_minpoly_map_eq_zero
    (hMN : N ∣ M) (t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
    Polynomial.aeval (ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N)
      (p := p) hMN (K := K) t) ((minpoly ℚ t).map (algebraMap ℚ K)) = 0 := by
  let T := ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) t
  have hcomp : (algebraMap K (Module.End K
        (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)))).comp (algebraMap ℚ K) =
      algebraMap ℚ (Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N))) := by
    refine RingHom.ext fun r => ?_
    apply LinearMap.ext
    intro x
    exact congrArg (fun f : Module.End K
      (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) => f x)
      (IsScalarTower.algebraMap_apply ℚ K
        (Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N))) r).symm
  have h1 : Polynomial.aeval T (minpoly ℚ t) = 0 := by
    let F := ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K)
    have h := Polynomial.aeval_algHom_apply F t (minpoly ℚ t)
    have haeval : Polynomial.aeval t (minpoly ℚ t) = 0 := minpoly.aeval ℚ t
    exact h.trans ((congrArg (fun z => F z) haeval).trans (map_zero F))
  exact (Polynomial.aeval_eq_aeval_map (φ := algebraMap ℚ K) hcomp (minpoly ℚ t) T).symm.trans h1

omit [IsScalarTower ℚ ℚ_[p] K] in
theorem actionK_isSemisimple
    (hMN : N ∣ M) (t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
    Module.End.IsSemisimple (ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N)
      (p := p) hMN (K := K) t) := by
  classical
  have hred : IsReduced (ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :=
    ModularCurve.Hecke.isReduced_goodHeckeSubalgebra M N hMN
  have hfinZ : Module.Finite ℤ_[p] (TateModule p (JOne N)) :=
    moduleFinite_padicInt_tateModule_jOne N p
  have hfinQp : Module.Finite ℚ_[p] (RationalTateModule p (JOne N)) := inferInstance
  have hVfin : Module.Finite K
      (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) := inferInstance
  have hKchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hp_sq : Squarefree (minpoly ℚ t) := minpoly_squarefree_of_isReduced t
  have hp_sep : (minpoly ℚ t).Separable :=
    (PerfectField.separable_iff_squarefree).mpr hp_sq
  have hpK_sep : ((minpoly ℚ t).map (algebraMap ℚ K)).Separable := hp_sep.map
  have hpK_sq : Squarefree ((minpoly ℚ t).map (algebraMap ℚ K)) :=
    (PerfectField.separable_iff_squarefree).mp hpK_sep
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hpK_sq
    (aeval_actionK_minpoly_map_eq_zero (N := N) (p := p) (K := K) hMN t)


omit [IsScalarTower ℚ ℚ_[p] K] in
theorem actionKAlgHom_one_tmul (hMN : N ∣ M)
    (t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
    ModularCurve.Hecke.actionKAlgHom (M := M) (N := N) (p := p) hMN (K := K)
      ((1 : K) ⊗ₜ[ℚ] t) =
      ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) t := by
  have h := ModularCurve.Hecke.actionKAlgHom_tmul (M := M) (N := N) (p := p) hMN (K := K)
    (1 : K) t
  exact h.trans (one_smul K (ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N)
    (p := p) hMN (K := K) t))

noncomputable def actionOp (hMN : N ∣ M)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
    Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :=
  ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) t -
    algebraMap K (Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N))) (m₀ t)

omit [IsScalarTower ℚ ℚ_[p] K] in
theorem actionOp_apply (hMN : N ∣ M)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN)
    (v : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) :
    actionOp (p := p) hMN m₀ t v =
      ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) t v -
        m₀ t • v := by
  change ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) t v -
      (algebraMap K (Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N))) (m₀ t)) v = _
  exact congrArg (fun z => ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p)
    hMN (K := K) t v - z) (Module.algebraMap_end_apply K K
      (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) (m₀ t) v)

omit [IsScalarTower ℚ ℚ_[p] K] in
theorem actionOp_isSemisimple (hMN : N ∣ M)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
    Module.End.IsSemisimple (actionOp (p := p) hMN m₀ t) := by
  have h := actionK_isSemisimple (N := N) (p := p) (K := K) hMN t
  exact (Module.End.isSemisimple_sub_algebraMap_iff
    (f := ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) t)
    (μ := m₀ t)).mpr h

omit [IsScalarTower ℚ ℚ_[p] K] in
theorem actionOp_commute (hMN : N ∣ M)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (t u : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
    Commute (actionOp (p := p) hMN m₀ t) (actionOp (p := p) hMN m₀ u) := by
  let T := ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K)
  have hTU : Commute (T t) (T u) := by
    rw [Commute]
    exact (map_mul T t u).symm.trans ((congrArg T (mul_comm t u)).trans (map_mul T u t))
  exact commute_sub_algebraMap (f := T t) (g := T u) (a := m₀ t) (b := m₀ u) hTU

theorem actionOp_selfAdjoint (hMN : N ∣ M)
    (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN) :
    SelfAdjointOp (pairingJOneK N p K) (actionOp (p := p) hMN m₀ t) := by
  let T := ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K)
  have hT : SelfAdjointOp (pairingJOneK N p K) (T t) := by
    have h := pairingJOne_baseChange_actionK_selfAdjoint (N := N) (p := p) (K := K) hMN hcomm
      ((1 : K) ⊗ₜ[ℚ] t)
    have heq : ModularCurve.Hecke.actionKAlgHom (M := M) (N := N) (p := p) hMN (K := K)
        ((1 : K) ⊗ₜ[ℚ] t) = T t := actionKAlgHom_one_tmul (N := N) (p := p) (K := K) hMN t
    rwa [heq] at h
  have hsc : SelfAdjointOp (pairingJOneK N p K)
      (algebraMap K (Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N))) (m₀ t)) :=
    selfAdjointOp_algebraMap_end _ _
  exact selfAdjointOp_sub _ hT hsc


theorem eigenspaceW_le_listKer (hMN : N ∣ M)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (L : List (ModularCurve.Hecke.goodHeckeSubalgebra M N hMN))
    (v : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
    (hv : v ∈ ModularCurve.Hecke.eigenspaceW M N p hMN K m₀) :
    v ∈ listKer (L.map (fun t => actionOp (p := p) hMN m₀ t)) := by
  rw [mem_listKer_iff]
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨t, ht, rfl⟩ := hf
  rw [LinearMap.mem_ker]
  have h0 : actionOp (p := p) hMN m₀ t v =
      ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) t v - m₀ t • v :=
    actionOp_apply (M := M) (N := N) (p := p) (K := K) hMN m₀ t v
  have hval : ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K) t v =
      ModularCurve.Hecke.goodActionK M N p hMN t v :=
    congrArg (fun F : Module.End K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) => F v)
      (ModularCurve.Hecke.goodActionK_algHom_apply (M := M) (N := N) (p := p) hMN (K := K) t)
  have hvt := (ModularCurve.Hecke.mem_eigenspaceW_iff M N p hMN K m₀ v).mp hv t
  exact h0.trans (sub_eq_zero.mpr (hval.trans hvt))

theorem listKer_le_eigenspaceW (hMN : N ∣ M)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (L : List (ModularCurve.Hecke.goodHeckeSubalgebra M N hMN))
    (hL : Submodule.span ℚ ({t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN | t ∈ L}) = ⊤)
    (v : K ⊗[ℚ_[p]] RationalTateModule p (JOne N))
    (hv : v ∈ listKer (L.map (fun t => actionOp (p := p) hMN m₀ t))) :
    v ∈ ModularCurve.Hecke.eigenspaceW M N p hMN K m₀ := by
  classical
  rw [ModularCurve.Hecke.mem_eigenspaceW_iff]
  intro a
  let V := K ⊗[ℚ_[p]] RationalTateModule p (JOne N)
  let A := ModularCurve.Hecke.goodHeckeSubalgebra M N hMN
  let F := ModularCurve.Hecke.goodActionK_algHom (M := M) (N := N) (p := p) hMN (K := K)
  let evalv : Module.End K V →ₗ[K] V := LinearMap.applyₗ (R := K) v
  let L1 : A →ₗ[ℚ] V := (evalv.restrictScalars ℚ).comp F.toLinearMap
  let L2 : A →ₗ[ℚ] V := LinearMap.smulRight m₀.toLinearMap v
  let Slin : A →ₗ[ℚ] V := L1 - L2
  have hSlin_apply : ∀ x : A, Slin x = F x v - m₀ x • v := by
    intro x
    change evalv (F x) - m₀ x • v = F x v - m₀ x • v
    rfl
  have hSlinL : ∀ t ∈ L, Slin t = 0 := by
    intro t ht
    have hf : actionOp (p := p) hMN m₀ t ∈
        L.map (fun t => actionOp (p := p) hMN m₀ t) :=
      List.mem_map.mpr ⟨t, ht, rfl⟩
    have hmem : actionOp (p := p) hMN m₀ t v = 0 := by
      have h := hv
      rw [mem_listKer_iff] at h
      have h' := h _ hf
      simpa only [LinearMap.mem_ker] using h'
    have hop : actionOp (p := p) hMN m₀ t v = F t v - m₀ t • v :=
      actionOp_apply (M := M) (N := N) (p := p) (K := K) hMN m₀ t v
    exact (hSlin_apply t).trans (hop.symm.trans hmem)
  have hspan : a ∈ Submodule.span ℚ ({t : A | t ∈ L}) := by
    rw [hL]
    trivial
  have hSlin_a : Slin a = 0 := by
    induction hspan using Submodule.span_induction with
    | mem t ht => exact hSlinL t ht
    | zero => exact map_zero Slin
    | add x y hx hy ihx ihy =>
        exact (map_add Slin x y).trans
          ((congrArg (fun u : V => u + Slin y) ihx).trans
            ((congrArg (fun u : V => (0 : V) + u) ihy).trans (add_zero 0)))
    | smul c x hx ih =>
        exact (map_smul Slin c x).trans
          ((congrArg (fun u : V => c • u) ih).trans (smul_zero c))
  have h0 : F a v - m₀ a • v = 0 := (hSlin_apply a).symm.trans hSlin_a
  have hval_a : F a v = ModularCurve.Hecke.goodActionK M N p hMN a v :=
    congrArg (fun T : Module.End K V => T v)
      (ModularCurve.Hecke.goodActionK_algHom_apply (M := M) (N := N) (p := p) hMN (K := K) a)
  exact hval_a.symm.trans (sub_eq_zero.mp h0)

theorem eigenspaceW_eq_listKer (hMN : N ∣ M)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (L : List (ModularCurve.Hecke.goodHeckeSubalgebra M N hMN))
    (hL : Submodule.span ℚ ({t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN | t ∈ L}) = ⊤) :
    ModularCurve.Hecke.eigenspaceW M N p hMN K m₀ =
      listKer (L.map (fun t => actionOp (p := p) hMN m₀ t)) := by
  apply le_antisymm
  · intro v hv
    exact eigenspaceW_le_listKer hMN m₀ L v hv
  · intro v hv
    exact listKer_le_eigenspaceW hMN m₀ L hL v hv


theorem goodHeckeSubalgebra_exists_fin (hMN : N ∣ M) :
    ∃ (n : ℕ) (s : Fin n → ModularCurve.Hecke.goodHeckeSubalgebra M N hMN),
      Submodule.span ℚ (Set.range s) = ⊤ :=
  @Module.Finite.exists_fin ℚ (ModularCurve.Hecke.goodHeckeSubalgebra M N hMN)
    _ _ _ (ModularCurve.Hecke.goodHeckeSubalgebra_finite M N hMN)

theorem exists_good_spanning_list (hMN : N ∣ M) :
    ∃ L : List (ModularCurve.Hecke.goodHeckeSubalgebra M N hMN),
      Submodule.span ℚ ({t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN | t ∈ L}) = ⊤ := by
  classical
  let h := goodHeckeSubalgebra_exists_fin (M := M) (N := N) hMN
  obtain ⟨n, s, hs⟩ := h
  refine ⟨List.ofFn s, ?_⟩
  have hset : ({t : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN | t ∈ List.ofFn s} : Set _) =
      Set.range s := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro ht
      exact List.mem_ofFn.mp ht
    · rintro ⟨i, rfl⟩
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [hset]
  exact hs

theorem eigenspaceW_pairing_nondegenerate
    (hMN : N ∣ M) (hcomm : ModularCurve.HeckeDiamondCommuteBar N)
    (m₀ : ModularCurve.Hecke.goodHeckeSubalgebra M N hMN →ₐ[ℚ] K)
    (x : ModularCurve.Hecke.eigenspaceW M N p hMN K m₀)
    (hx : ∀ y : ModularCurve.Hecke.eigenspaceW M N p hMN K m₀,
      pairingJOneK N p K (x : K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) y = 0) :
    x = 0 := by
  classical
  let A := ModularCurve.Hecke.goodHeckeSubalgebra M N hMN
  let V := K ⊗[ℚ_[p]] RationalTateModule p (JOne N)
  let B : LinearMap.BilinForm K V := pairingJOneK N p K
  let W : Submodule K V := ModularCurve.Hecke.eigenspaceW M N p hMN K m₀
  have hfinZ : Module.Finite ℤ_[p] (TateModule p (JOne N)) :=
    moduleFinite_padicInt_tateModule_jOne N p
  have hfinQp : Module.Finite ℚ_[p] (RationalTateModule p (JOne N)) := inferInstance
  have hVfin : Module.Finite K (K ⊗[ℚ_[p]] RationalTateModule p (JOne N)) := inferInstance
  obtain ⟨L, hL⟩ := exists_good_spanning_list hMN
  let SL : List (Module.End K V) := L.map (fun t => actionOp (p := p) hMN m₀ t)
  have hW : W = listKer SL := eigenspaceW_eq_listKer (N := N) (p := p) (K := K) hMN m₀ L hL
  have hsemi : ∀ f ∈ SL, Module.End.IsSemisimple f := by
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨t, ht, rfl⟩ := hf
    exact actionOp_isSemisimple (N := N) (p := p) (K := K) hMN m₀ t
  have hcommSL : ∀ f ∈ SL, ∀ g ∈ SL, Commute f g := by
    intro f hf g hg
    rw [List.mem_map] at hf hg
    obtain ⟨t, ht, rfl⟩ := hf
    obtain ⟨u, hu, rfl⟩ := hg
    exact actionOp_commute (N := N) (p := p) (K := K) hMN m₀ t u
  have hcompl : IsCompl (listKer SL) (listRange SL) :=
    isCompl_listKer_listRange_aux SL hsemi hcommSL
  have hBnd : ∀ v : V, (∀ w : V, B v w = 0) → v = 0 :=
    (pairingJOne_baseChange_nondegenerate (N := N) (p := p) (K := K)).1
  have hxker : (x : V) ∈ listKer SL := by
    rw [← hW]
    exact x.2
  have hzero : ∀ f ∈ SL, f (x : V) = 0 := by
    intro f hf
    have h := (mem_listKer_iff SL (x : V)).mp hxker f hf
    simpa only [LinearMap.mem_ker] using h
  have hsa : ∀ f ∈ SL, SelfAdjointOp B f := by
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨t, ht, rfl⟩ := hf
    exact actionOp_selfAdjoint (N := N) (p := p) (K := K) hMN hcomm m₀ t
  have hxe : ∀ y : V, B (x : V) y = 0 := by
    intro y
    have hy : y ∈ listKer SL ⊔ listRange SL := by
      rw [hcompl.sup_eq_top]
      trivial
    rw [Submodule.mem_sup] at hy
    obtain ⟨w, hw, r, hr, hwr⟩ := hy
    have hxw : B (x : V) w = 0 := by
      have hwW : w ∈ W := by rw [hW]; exact hw
      exact hx ⟨w, hwW⟩
    have hxr : B (x : V) r = 0 :=
      bilinear_orthogonal_listRange B SL (x : V) hzero hsa r hr
    have hsum : B (x : V) w + B (x : V) r = 0 :=
      (congrArg (fun z : K => z + B (x : V) r) hxw).trans
        ((congrArg (fun z : K => (0 : K) + z) hxr).trans (zero_add 0))
    have hma : B (x : V) (w + r) = B (x : V) w + B (x : V) r :=
      (B (x : V)).map_add w r
    exact (congrArg (fun z : V => B (x : V) z) hwr.symm).trans (hma.trans hsum)
  exact Subtype.ext (hBnd (x : V) hxe)

end GoodActionSemisimple

end ModularCurve
