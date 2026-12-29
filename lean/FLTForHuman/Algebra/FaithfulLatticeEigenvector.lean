/-
  A faithful lattice representation has an eigenvector for every character.

  If a commutative ring `T` acts on a `K`-vector space `V` through a ring hom
  `ρ : T →+* Module.End K V`, preserving a finitely generated `ℤ`-submodule
  `L ≤ V` on which the action is faithful, and if `ℤ`-independence of vectors
  in `L` implies `K`-independence, then every `χ : T →+* K` has a nonzero
  eigenvector.

  This is the generic engine of the T-side eigenform extraction: applied to the
  Hecke algebra acting on the integral lattice of cusp forms, it produces the
  eigenform for a given Hecke character.

  The statement is the pin's `Theorems/` wrapper verbatim; the proof (246 pin
  lines) is transcribed from
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_Module_End_exists_ne_zero_forall_apply_eq_smul_of_ringHom.lean
  with the three helper lemmas kept `private`. The pin's blanket `import Mathlib`
  is replaced by the specific mathlib modules used; the v4.34 drift fixed here is
  `Module.Finite.of_restrict_scalars_finite` → `of_restrictScalars_finite` and
  `TensorProduct.induction_on` (three cases) → `TensorProduct.inductionOn`.
-/
module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

set_option autoImplicit false

-- The pin's `haveI` walls are load-bearing; keep them literal (port convention).
set_option linter.style.haveILetI false

noncomputable section

open scoped TensorProduct

/- The engine block: the maximal-ideal vanishing, its character refinement, and
the tensor-product transport along a free `ℤ`-lattice. All three are private. -/
namespace FrobChareqEngine

/-- A maximal ideal of the (finite) coefficient ring kills a nonzero vector. -/
private theorem engine3
    {K A V : Type*} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    [Module A V] [IsScalarTower K A V] [Module.Finite K V] [FaithfulSMul A V]
    (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal) : ∃ v : V, v ≠ 0 ∧ ∀ a ∈ 𝔪, a • v = 0 := by
  classical

  have hinj : Function.Injective (Algebra.lsmul K K V : A →ₐ[K] Module.End K V) := by
    intro a b hab
    refine FaithfulSMul.eq_of_smul_eq_smul (α := V) fun v => ?_
    have := congrArg (fun f : Module.End K V => f v) hab
    simpa using this
  haveI : Module.Finite K A :=
    Module.Finite.of_injective (Algebra.lsmul K K V : A →ₐ[K] Module.End K V).toLinearMap hinj
  haveI : IsArtinianRing A := IsArtinianRing.of_finite K A
  haveI : IsNoetherianRing A := inferInstance
  haveI : Module.Finite A V := Module.Finite.of_restrictScalars_finite K A V

  have hann : Module.annihilator A V = ⊥ := by
    refine eq_bot_iff.mpr fun a ha => ?_
    rw [Module.mem_annihilator] at ha
    refine (Ideal.mem_bot).mpr (FaithfulSMul.eq_of_smul_eq_smul (α := V) fun v => ?_)
    rw [ha v, zero_smul]

  have hmin : 𝔪 ∈ (Module.annihilator A V).minimalPrimes := by
    rw [hann]
    refine ⟨⟨h𝔪.isPrime, bot_le⟩, ?_⟩
    rintro q ⟨hq, -⟩ hle
    have hqmax : q.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal q).mp hq
    exact (hqmax.eq_of_le h𝔪.ne_top hle).ge

  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A V hmin
  change (⊥ : Submodule A V).IsAssociatedPrime 𝔪 at hass
  rw [Submodule.isAssociatedPrime_iff] at hass
  obtain ⟨-, x, hx⟩ := hass
  refine ⟨x, ?_, fun a ha => ?_⟩
  · rintro rfl
    apply h𝔪.ne_top
    rw [hx, eq_top_iff]
    intro a _
    rw [Submodule.mem_colon_singleton, smul_zero]
    exact Submodule.zero_mem _
  · have : a ∈ (⊥ : Submodule A V).colon {x} := hx ▸ ha
    rw [Submodule.mem_colon_singleton] at this
    simpa using this

/-- The same for a `K`-valued character of the coefficient ring. -/
private theorem engine4
    {K A V : Type*} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    [Module A V] [IsScalarTower K A V] [Module.Finite K V] [FaithfulSMul A V]
    (χ : A →ₐ[K] K) : ∃ v : V, v ≠ 0 ∧ ∀ a : A, a • v = χ a • v := by
  have hsurj : Function.Surjective χ := fun c => ⟨algebraMap K A c, χ.commutes c⟩
  have hmax : (RingHom.ker χ).IsMaximal := RingHom.ker_isMaximal_of_surjective χ hsurj
  obtain ⟨v, hv, hkill⟩ :=
    engine3 (K := K) (V := V) (RingHom.ker χ) hmax
  refine ⟨v, hv, fun a => ?_⟩
  have hmem : a - algebraMap K A (χ a) ∈ RingHom.ker χ := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have := hkill _ hmem
  rw [sub_smul, sub_eq_zero, algebraMap_smul] at this
  exact this

/-- Transport a lattice eigenvector along a free `ℤ`-lattice embedded in `V`. -/
private theorem engine5a
    {K V T D : Type*} [Field K] [AddCommGroup V] [Module K V] [CommRing T] [CommRing D]
    [Module.Finite ℤ D] [Module.Free ℤ D]
    (ρ : T →+* Module.End K V) (χ : T →+* K) (π : T →+* D)
    (χbar : D →+* K) (hχ : ∀ t, χbar (π t) = χ t)
    (e : D →+ V) (heT : ∀ t d, e (π t * d) = ρ t (e d))
    (hind : ∀ (n : ℕ) (d : Fin n → D), LinearIndependent ℤ d →
      LinearIndependent K (fun i => e (d i))) :
    ∃ v : V, v ≠ 0 ∧ ∀ t : T, ρ t v = χ t • v := by
  classical

  let n := Fintype.card (Module.Free.ChooseBasisIndex ℤ D)
  let b : Module.Basis (Fin n) ℤ D := (Module.Free.chooseBasis ℤ D).reindex (Fintype.equivFin _)

  haveI : Module.Finite K (K ⊗[ℤ] D) := inferInstance
  let χA : K ⊗[ℤ] D →ₐ[K] K :=
    Algebra.TensorProduct.lift (AlgHom.id K K) χbar.toIntAlgHom fun _ _ => Commute.all _ _
  have hχA : ∀ (c : K) (d : D), χA (c ⊗ₜ d) = c * χbar d := fun c d =>
    Algebra.TensorProduct.lift_tmul _ _ _ c d

  obtain ⟨w, hw0, hw⟩ :=
    engine4 (K := K) (V := K ⊗[ℤ] D) χA

  let eZ : D →ₗ[ℤ] V := e.toIntLinearMap
  let ι : K ⊗[ℤ] D →ₗ[K] V :=
    TensorProduct.AlgebraTensorModule.lift ((LinearMap.id : K →ₗ[K] K).smulRight eZ)
  have hι : ∀ (c : K) (d : D), ι (c ⊗ₜ d) = c • e d := fun c d => rfl

  have hιT : ∀ (t : T) (a : K ⊗[ℤ] D), ρ t (ι a) = ι ((1 : K) ⊗ₜ (π t) * a) := by
    intro t a
    induction a using TensorProduct.inductionOn with
    | tmul c d =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hι, hι, map_smul, heT]
    | add a₁ a₂ h₁ h₂ => rw [mul_add, map_add, map_add, map_add, h₁, h₂]

  let bA : Module.Basis (Fin n) K (K ⊗[ℤ] D) := Algebra.TensorProduct.basis K b
  have hyK : LinearIndependent K (fun i => e (b i)) := hind n b b.linearIndependent
  have hιb : ∀ i, ι (bA i) = e (b i) := by
    intro i
    rw [Algebra.TensorProduct.basis_apply, hι, one_smul]
  have hιinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    rw [← bA.sum_repr a] at ha ⊢
    simp only [map_sum, map_smul, hιb] at ha
    have hc := Fintype.linearIndependent_iff.mp hyK _ ha
    simp [hc]

  refine ⟨ι w, fun h => hw0 (hιinj (by rw [h, map_zero])), fun t => ?_⟩
  have hw' := hw ((1 : K) ⊗ₜ π t)
  rw [smul_eq_mul] at hw'
  rw [hιT, hw', map_smul, hχA, one_mul, hχ]

end FrobChareqEngine

/-- **A faithful lattice representation has an eigenvector for every character.**
Stated verbatim from
`Theorems/Thm_Module_End_exists_ne_zero_forall_apply_eq_smul_of_ringHom.lean`. -/
theorem Module.End.exists_ne_zero_forall_apply_eq_smul_of_ringHom {K V T : Type*}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] [CommRing T]
    (ρ : T →+* Module.End K V) (L : Submodule ℤ V) (hL : L.FG)
    (hstab : ∀ (t : T), ∀ x ∈ L, ρ t x ∈ L)
    (hfaith : ∀ t : T, (∀ x ∈ L, ρ t x = 0) → t = 0)
    (hfree : ∀ (n : ℕ) (y : Fin n → V), (∀ i, y i ∈ L) → LinearIndependent ℤ y →
      LinearIndependent K y) (χ : T →+* K) :
    ∃ v : V, v ≠ 0 ∧ ∀ t : T, ρ t v = χ t • v := by
  classical

  letI modTV : Module T V := Module.compHom V ρ
  have hsmulT : ∀ (t : T) (v : V), t • v = ρ t v := fun _ _ => rfl
  let LT : Submodule T V :=
    { carrier := L
      add_mem' := fun ha hb => L.add_mem ha hb
      zero_mem' := L.zero_mem
      smul_mem' := fun t x hx => hstab t x hx }

  haveI hVtf : IsAddTorsionFree V := by
    refine ⟨fun n hn a b hab => ?_⟩
    have h : (n : K) • a = (n : K) • b := by
      simpa only [Nat.cast_smul_eq_nsmul] using hab
    exact smul_right_injective V (Nat.cast_ne_zero.mpr hn) h
  haveI hLTtf : IsAddTorsionFree LT := by
    refine ⟨fun n hn a b hab => ?_⟩
    apply Subtype.ext
    apply IsAddTorsionFree.nsmul_right_injective hn
    have := congrArg Subtype.val hab
    simpa using this

  haveI : Module.Finite ℤ L := Module.Finite.iff_fg.mpr hL
  let eL : L ≃ₗ[ℤ] LT :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : Module.Finite ℤ LT := Module.Finite.equiv eL
  haveI : Module.Finite T LT := Module.Finite.of_restrictScalars_finite ℤ T LT

  haveI : Module.Free ℤ LT := inferInstance
  let ψ : T →+* Module.End ℤ LT := Module.toModuleEnd ℤ (S := T) LT
  have hψ : Function.Injective ψ.toAddMonoidHom.toIntLinearMap := by
    intro s t hst
    rw [← sub_eq_zero]
    apply hfaith
    intro x hx
    have h := congrArg (fun f : Module.End ℤ LT => ((f ⟨x, hx⟩ : LT) : V)) hst
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.coe_coe, ψ, Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply] at h
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h
  haveI : Module.Finite ℤ T := Module.Finite.of_injective _ hψ
  haveI : IsNoetherianRing T := IsNoetherianRing.of_finite ℤ T

  have hann : Module.annihilator T LT = ⊥ := by
    refine eq_bot_iff.mpr fun t ht => ?_
    rw [Module.mem_annihilator] at ht
    refine (Ideal.mem_bot).mpr (hfaith t fun x hx => ?_)
    have := congrArg Subtype.val (ht ⟨x, hx⟩)
    simp at this
    exact this

  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  obtain ⟨𝔓, h𝔓min, h𝔓le⟩ :=
    Ideal.exists_minimalPrimes_le (show (⊥ : Ideal T) ≤ RingHom.ker χ from bot_le)
  have hmin : 𝔓 ∈ (Module.annihilator T LT).minimalPrimes := by rw [hann]; exact h𝔓min
  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes T LT hmin
  change (⊥ : Submodule T LT).IsAssociatedPrime 𝔓 at hass
  rw [Submodule.isAssociatedPrime_iff] at hass
  obtain ⟨h𝔓prime, x, hx⟩ := hass
  haveI : 𝔓.IsPrime := h𝔓prime
  have hmem𝔓 : ∀ t : T, t ∈ 𝔓 ↔ ρ t (x : V) = 0 := by
    intro t
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, Subtype.ext_iff]
    exact Iff.rfl
  have hxL : (x : V) ∈ L := x.2

  let e : (T ⧸ 𝔓) →ₗ[T] V :=
    Submodule.liftQ 𝔓 (LinearMap.toSpanSingleton T V (x : V)) (fun t ht => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hsmulT]
      exact (hmem𝔓 t).mp ht)
  have he_mk : ∀ t : T, e (Ideal.Quotient.mk 𝔓 t) = ρ t x := fun t => rfl
  have he_inj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [he_mk] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem𝔓 t).mpr hd)
  have he_memL : ∀ d, e d ∈ L := by
    intro d
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [he_mk]
    exact hstab t x hxL
  have he_smul : ∀ (t : T) (d : T ⧸ 𝔓), e (Ideal.Quotient.mk 𝔓 t * d) = ρ t (e d) := by
    intro t d
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [← map_mul, he_mk, he_mk, map_mul]
    rfl

  haveI : Module.Finite ℤ (T ⧸ 𝔓) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ 𝔓).toLinearMap
      (Ideal.Quotient.mkₐ_surjective ℤ 𝔓)
  haveI : IsAddTorsionFree (T ⧸ 𝔓) := by
    refine ⟨fun n hn a b hab => he_inj ?_⟩
    apply IsAddTorsionFree.nsmul_right_injective hn
    simp only [← map_nsmul]
    exact congrArg e hab
  haveI : Module.Free ℤ (T ⧸ 𝔓) := inferInstance

  refine FrobChareqEngine.engine5a ρ χ (Ideal.Quotient.mk 𝔓)
    (Ideal.Quotient.lift 𝔓 χ fun t ht => h𝔓le ht) (fun t => Ideal.Quotient.lift_mk 𝔓 χ _)
    e.toAddMonoidHom (fun t d => he_smul t d) ?_
  intro n d hd
  have h1 : LinearIndependent ℤ (fun i => e (d i)) := by
    have hker : LinearMap.ker (e.restrictScalars ℤ) = ⊥ := LinearMap.ker_eq_bot.mpr he_inj
    exact hd.map' (e.restrictScalars ℤ) hker
  exact hfree n _ (fun i => he_memL _) h1

end

/-! ## The minimal-prime eigenvector theorem

The pin's `S_DeligneSerre_exists_eigenvector_of_mem_minimalPrimes_of_faithfulSMul.lean`
(144 lines, 2 declarations): a faithful finite-dimensional module over an
artinian coefficient algebra has an eigenvector for every minimal prime,
realising the residue field as the eigenvalue character. S3 already carried a
`private` copy of this proof in `DeligneSerre/Relevement.lean`; this is the
public home, at the pin name, and the refactor round should point `Relevement`
here. -/

namespace DeligneSerre

open Module

open scoped IsMulCommutative in
/-- **Eigenvector for a minimal prime of a faithful coefficient algebra.** Stated
verbatim from
`Theorems/Thm_DeligneSerre_exists_eigenvector_of_mem_minimalPrimes_of_faithfulSMul.lean`. -/
theorem exists_eigenvector_of_mem_minimalPrimes_of_faithfulSMul
    {K : Type*} [Field K] [IsAlgClosed K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {T : Type*} [CommRing T] [Module T V] [SMulCommClass T K V] [FaithfulSMul T V]
    {𝔭 : Ideal T} (h𝔭 : 𝔭 ∈ minimalPrimes T) :
    ∃ χ : T →+* K, RingHom.ker χ = 𝔭 ∧
      ∃ x : V, x ≠ 0 ∧ (∀ p ∈ 𝔭, p • x = 0) ∧ (∀ r : T, r • x = 0 → r ∈ 𝔭) ∧
        ∀ t : T, t • x = χ t • x := by
  classical

  let φ : T →+* Module.End K V := Module.toModuleEnd K V
  have hφ : ∀ (t : T) (v : V), φ t v = t • v := fun t v => rfl
  have hφinj : Function.Injective φ := by
    intro t t' h
    exact FaithfulSMul.eq_of_smul_eq_smul (M := T) (α := V) fun v => by
      rw [← hφ, ← hφ, h]

  let A : Subalgebra K (Module.End K V) := Algebra.adjoin K (Set.range φ)
  haveI : IsMulCommutative A := Algebra.isMulCommutative_adjoin (R := K) (by
    rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ -
    change φ t * φ t' = φ t' * φ t
    rw [← map_mul, ← map_mul, mul_comm])
  haveI : Module.Finite K A := Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  haveI : IsArtinianRing A := IsArtinianRing.of_finite K A

  haveI : IsScalarTower K A V := ⟨fun c a v => by
    simp only [Subalgebra.smul_def, Subalgebra.coe_smul, LinearMap.smul_apply,
      Module.End.smul_def]⟩
  haveI : Module.Finite A V := Module.Finite.of_restrictScalars_finite K A V
  have hann : Module.annihilator A V = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Module.mem_annihilator] at ha
    rw [Submodule.mem_bot]
    exact Subtype.ext (LinearMap.ext fun v => by simpa [Subalgebra.smul_def] using ha v)

  let φA : T →+* A := φ.codRestrict A fun t => Algebra.subset_adjoin ⟨t, rfl⟩
  have hφA : ∀ t : T, ((φA t : A) : Module.End K V) = φ t := fun t => rfl
  have hφAinj : Function.Injective φA := fun t t' h =>
    hφinj (by rw [← hφA, ← hφA, h])
  have hφAsmul : ∀ (t : T) (v : V), φA t • v = t • v := fun t v => rfl

  haveI h𝔭prime : 𝔭.IsPrime := h𝔭.1.1
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  obtain ⟨𝔓, h𝔓min, h𝔓le⟩ : ∃ 𝔓 ∈ minimalPrimes A, 𝔓.comap φA ≤ 𝔭 := by
    have hinf : hfin.toFinset.inf (fun 𝔓 => 𝔓.comap φA) ≤ 𝔭 := by
      intro t ht
      have hmem : φA t ∈ sInf (minimalPrimes A) := by
        rw [Ideal.mem_sInf]
        intro 𝔓 h𝔓
        have hle : hfin.toFinset.inf (fun 𝔓 => 𝔓.comap φA) ≤ 𝔓.comap φA :=
          Finset.inf_le (hfin.mem_toFinset.mpr h𝔓)
        exact Ideal.mem_comap.mp (hle ht)
      have hnil : IsNilpotent (φA t) := by
        have h' : φA t ∈ (⊥ : Ideal A).radical := by
          rw [← Ideal.sInf_minimalPrimes]; exact hmem
        exact h'
      obtain ⟨n, hn⟩ := hnil
      have htn : t ^ n = 0 := hφAinj (by rw [map_pow, hn, map_zero])
      exact h𝔭prime.mem_of_pow_mem n (htn ▸ 𝔭.zero_mem)
    obtain ⟨𝔓, h𝔓S, h𝔓le⟩ := (Ideal.IsPrime.inf_le' h𝔭prime).mp hinf
    exact ⟨𝔓, hfin.mem_toFinset.mp h𝔓S, h𝔓le⟩
  haveI h𝔓prime : 𝔓.IsPrime := h𝔓min.1.1
  have hcomap : 𝔓.comap φA = 𝔭 :=
    le_antisymm h𝔓le (h𝔭.2 ⟨Ideal.comap_isPrime φA 𝔓, bot_le⟩ h𝔓le)

  have hass : 𝔓 ∈ associatedPrimes A V := by
    refine Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A V ?_
    rw [hann]
    exact h𝔓min
  obtain ⟨-, x, hx⟩ := (Submodule.isAssociatedPrime_iff.mp hass)
  have hx' : ∀ a : A, a ∈ 𝔓 ↔ a • x = 0 := fun a => by
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
  have hx0 : x ≠ 0 := by
    intro h0
    apply h𝔓prime.ne_top
    rw [eq_top_iff]
    intro a _
    rw [hx' a, h0, smul_zero]

  haveI : 𝔓.IsMaximal := IsArtinianRing.isMaximal_of_isPrime 𝔓
  haveI : Module.Finite K (A ⧸ 𝔓) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K 𝔓).toLinearMap
      (Ideal.Quotient.mkₐ_surjective K 𝔓)
  haveI : Algebra.IsIntegral K (A ⧸ 𝔓) := Algebra.IsIntegral.of_finite K _
  let e : K ≃+* A ⧸ 𝔓 :=
    RingEquiv.ofBijective (algebraMap K (A ⧸ 𝔓)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let χA : A →+* K := e.symm.toRingHom.comp (Ideal.Quotient.mk 𝔓)
  have hχA : ∀ a : A, a - algebraMap K A (χA a) ∈ 𝔓 := by
    intro a
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, Ideal.Quotient.mk_algebraMap]
    change Ideal.Quotient.mk 𝔓 a = e (e.symm (Ideal.Quotient.mk 𝔓 a))
    exact (e.apply_symm_apply (Ideal.Quotient.mk 𝔓 a)).symm
  have hkerA : RingHom.ker χA = 𝔓 := by
    ext a
    rw [RingHom.mem_ker]
    change e.symm (Ideal.Quotient.mk 𝔓 a) = 0 ↔ a ∈ 𝔓
    rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have heigA : ∀ a : A, a • x = χA a • x := by
    intro a
    have h := (hx' _).mp (hχA a)
    rwa [sub_smul, sub_eq_zero, algebraMap_smul] at h

  refine ⟨χA.comp φA, ?_, x, hx0, ?_, ?_, ?_⟩
  · rw [← RingHom.comap_ker, hkerA, hcomap]
  · intro p hp
    have : φA p ∈ 𝔓 := by rw [← hcomap] at hp; exact Ideal.mem_comap.mp hp
    rw [← hφAsmul, (hx' _).mp this]
  · intro r hr
    rw [← hcomap, Ideal.mem_comap, hx', hφAsmul]
    exact hr
  · intro t
    rw [← hφAsmul, heigA]
    rfl

end DeligneSerre
