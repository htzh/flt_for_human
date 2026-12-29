/-
  Shared prelude for the two naturality rows of the `q`-expansion function field
  over a transcendental-`j` elliptic curve: descent of a root of a separable
  polynomial fixed by all field automorphisms, separability of the `Γ₁`-field at
  a generator with `q`-expansion `j(q)`, and the algebra homomorphism `sprd`
  attached to a torsion point of order `M`.

  Transcribed from the shared prelude of the pinned FLT `aa2d8b3`
  `P2M/Sol/S_ModularCurve_exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j.lean`
  and
  `P2M/Sol/S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_bot_of_transcendental_j.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_bot_of_transcendental_j.lean>

  spec-pin: P2M/Sol/S_ModularCurve_exists_natural_algHom_qExpFunctionFieldC_gamma1_of_transcendental_j.lean
  spec-pin: P2M/Sol/S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_bot_of_transcendental_j.lean
-/
module

public import FLTForHuman.WeierstrassCurve.Monodromy.TorsionOrbit
public import FLTForHuman.ModularCurve.X1.FunctionFieldIsAlgClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassCurve.Monodromy
open scoped MatrixGroups

namespace ModularCurve.QExpNaturality

universe u v w

theorem mem_range_of_fixed {Ω : Type u} [Field Ω] {L : Type v} [Field L] [Algebra Ω L]
    [IsAlgClosure Ω L] (α : L) (p : Polynomial Ω) (hsep : p.Separable)
    (hroot : (p.map (algebraMap Ω L)).IsRoot α)
    (hfix : ∀ τ : L ≃ₐ[Ω] L, τ α = α) : α ∈ Set.range (algebraMap Ω L) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed Ω
  have : Algebra.IsAlgebraic Ω L := IsAlgClosure.isAlgebraic
  have : Normal Ω L := ⟨fun x => IsAlgClosed.splits _⟩
  have hint : IsIntegral Ω α := Algebra.IsIntegral.isIntegral α
  have hmin_dvd : minpoly Ω α ∣ p := minpoly.dvd Ω α (by
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hroot)
  have hmin_sep : (minpoly Ω α).Separable := hsep.of_dvd hmin_dvd
  have hroots : ∀ β : L, (minpoly Ω α).map (algebraMap Ω L) |>.IsRoot β → β = α := by
    intro β hβ
    have hβ' : β ∈ ((minpoly Ω α).map (algebraMap Ω L)).roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint))).2 hβ
    let f₀ : IntermediateField.adjoin Ω ({α} : Set L) →ₐ[Ω] L :=
      (IntermediateField.algHomAdjoinIntegralEquiv Ω hint).symm ⟨β, hβ'⟩
    have hf₀ : f₀ (IntermediateField.AdjoinSimple.gen Ω α) = β :=
      IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen Ω hint _
    let f₁ : L →ₐ[Ω] L := f₀.liftNormal L
    let τ : L ≃ₐ[Ω] L := AlgEquiv.ofBijective f₁ (Algebra.IsAlgebraic.algHom_bijective f₁)
    have hτ : τ α = β := by
      change f₁ α = β
      have := AlgHom.liftNormal_commutes f₀ L (IntermediateField.AdjoinSimple.gen Ω α)
      rw [IntermediateField.AdjoinSimple.algebraMap_gen] at this
      change f₁ α = algebraMap L L (f₀ _) at this
      rw [this, hf₀]; rfl
    rw [← hτ, hfix τ]
  have hsplit : ((minpoly Ω α).map (algebraMap Ω L)).Splits := IsAlgClosed.splits _
  have hcard : ((minpoly Ω α).map (algebraMap Ω L)).roots.card = (minpoly Ω α).natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap Ω L)]
    exact (Polynomial.splits_iff_card_roots.1 hsplit)
  have hnodup : ((minpoly Ω α).map (algebraMap Ω L)).roots.Nodup :=
    Polynomial.nodup_roots hmin_sep.map
  have hall : ∀ b ∈ ((minpoly Ω α).map (algebraMap Ω L)).roots, b = α := fun β hβ =>
    hroots β ((Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint))).1 hβ)
  have hrep := Multiset.eq_replicate_card.2 hall
  have hle : ((minpoly Ω α).map (algebraMap Ω L)).roots.card ≤ 1 := by
    classical
    have hc := (Multiset.nodup_iff_count_le_one.1 hnodup) α
    rw [hrep, Multiset.count_replicate_self] at hc
    exact hc
  have hdeg : (minpoly Ω α).natDegree = 1 := by
    have h1 : 0 < (minpoly Ω α).natDegree := minpoly.natDegree_pos hint
    omega
  exact minpoly.mem_range_of_degree_eq_one Ω α (by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdeg]; rfl)

theorem isSeparable_of_eq (K : Type u) [Field K] [IsAlgClosed K] (M : ℕ) [NeZero M]
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ = CongruenceSubgroup.Gamma1 M)
    (x : qExpFunctionFieldC K Γ) (hx : (x : LaurentSeries K) = jqModC K) :
    Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
      (qExpFunctionFieldC K Γ) := by
  subst hΓ
  exact ModularCurve.isSeparable_adjoin_qExpFunctionFieldC_gamma1 K M x hx

section Universal

variable {K : Type u} [Field K] {k Ω : Type v} [Field k] [Field Ω] [DecidableEq Ω]
  [Algebra K k] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω]
  {E : WeierstrassCurve k} [E.IsElliptic] {L : Type w} [Field L] [Algebra K L]
  {M : ℕ}

noncomputable def sprd (P₀ : (E.baseChange Ω).toAffine.Point) (ψ₀ : L →ₐ[K] Ω)
    (Q : (E.baseChange Ω).toAffine.Point) : L →ₐ[K] Ω := by
  classical
  exact if h : ∃ σ : Ω ≃ₐ[k] Ω, Q = Point.map (σ : Ω →ₐ[k] Ω) P₀ then
    ((h.choose : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ else ψ₀

variable (P₀ : (E.baseChange Ω).toAffine.Point) (ψ₀ : L →ₐ[K] Ω)
  (hP₀ : addOrderOf P₀ = M)
  (hstab : ∀ σ : Ω ≃ₐ[k] Ω,
    (Point.map (σ : Ω →ₐ[k] Ω) P₀ = P₀ ∨ Point.map (σ : Ω →ₐ[k] Ω) P₀ = -P₀) →
      ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ = ψ₀)
  (hconv : ∀ σ : Ω ≃ₐ[k] Ω, ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ = ψ₀ →
    (Point.map (σ : Ω →ₐ[k] Ω) P₀ = P₀ ∨ Point.map (σ : Ω →ₐ[k] Ω) P₀ = -P₀))
  (htrans : ∀ P P' : (E.baseChange Ω).toAffine.Point, addOrderOf P = M → addOrderOf P' = M →
    ∃ σ : Ω ≃ₐ[k] Ω, P' = Point.map (σ : Ω →ₐ[k] Ω) P)

omit [E.IsElliptic] in
include hP₀ htrans in
theorem sprd_spec {Q : (E.baseChange Ω).toAffine.Point} (hQ : addOrderOf Q = M) :
    ∃ σ : Ω ≃ₐ[k] Ω, Q = Point.map (σ : Ω →ₐ[k] Ω) P₀ ∧
      ∀ f, sprd P₀ ψ₀ Q f = σ (ψ₀ f) := by
  classical
  have h : ∃ σ : Ω ≃ₐ[k] Ω, Q = Point.map (σ : Ω →ₐ[k] Ω) P₀ := htrans P₀ Q hP₀ hQ
  refine ⟨h.choose, h.choose_spec, fun f => ?_⟩
  unfold sprd
  rw [dite_eq_left h]
  rfl

omit [E.IsElliptic] in
include hstab in

theorem stab_apply (ρ : Ω ≃ₐ[k] Ω)
    (hρ : Point.map (ρ : Ω →ₐ[k] Ω) P₀ = P₀ ∨ Point.map (ρ : Ω →ₐ[k] Ω) P₀ = -P₀) (f : L) :
    ρ (ψ₀ f) = ψ₀ f := by
  have := congrArg (fun φ : L →ₐ[K] Ω => φ f) (hstab ρ hρ)
  exact this

omit [E.IsElliptic] in
include hP₀ hstab htrans in
theorem sprd_self (f : L) : sprd P₀ ψ₀ P₀ f = ψ₀ f := by
  obtain ⟨σ₁, hσ₁, hval₁⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hP₀
  rw [hval₁]
  exact stab_apply P₀ ψ₀ hstab σ₁ (Or.inl hσ₁.symm) f

omit [E.IsElliptic] in
include hP₀ hstab htrans in
theorem sprd_stab {Q : (E.baseChange Ω).toAffine.Point} (hQ : addOrderOf Q = M) (ρ : Ω ≃ₐ[k] Ω)
    (hρ : Point.map (ρ : Ω →ₐ[k] Ω) Q = Q ∨ Point.map (ρ : Ω →ₐ[k] Ω) Q = -Q) (f : L) :
    ρ (sprd P₀ ψ₀ Q f) = sprd P₀ ψ₀ Q f := by
  obtain ⟨σ, hσ, hval⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hQ
  rw [hval]

  let ρ' : Ω ≃ₐ[k] Ω := (σ.trans ρ).trans σ.symm
  have hρ'app : ∀ z, ρ' z = σ.symm (ρ (σ z)) := fun z => rfl
  have hcomp : (ρ' : Ω →ₐ[k] Ω) =
      ((σ.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp ((ρ : Ω →ₐ[k] Ω).comp (σ : Ω →ₐ[k] Ω)) := by
    ext z; rfl
  have hρ' : Point.map (ρ' : Ω →ₐ[k] Ω) P₀ = P₀ ∨ Point.map (ρ' : Ω →ₐ[k] Ω) P₀ = -P₀ := by
    rw [hcomp, ← Point.map_map, ← Point.map_map, ← hσ]
    rcases hρ with h1 | h1
    · left; rw [h1, hσ, map_symm_map]
    · right; rw [h1, map_neg, hσ, map_symm_map]
  have hfix := stab_apply P₀ ψ₀ hstab ρ' hρ' f
  rw [hρ'app] at hfix
  have := congrArg σ hfix
  rwa [σ.apply_symm_apply] at this

omit [E.IsElliptic] in
include hP₀ hstab htrans in
theorem sprd_natural {Q : (E.baseChange Ω).toAffine.Point} (hQ : addOrderOf Q = M)
    (τ : Ω ≃ₐ[k] Ω) (f : L) :
    sprd P₀ ψ₀ (Point.map (τ : Ω →ₐ[k] Ω) Q) f = τ (sprd P₀ ψ₀ Q f) := by
  have hτQ : addOrderOf (Point.map (τ : Ω →ₐ[k] Ω) Q) = M := by
    rw [addOrderOf_injective _ (Point.map_injective (τ : Ω →ₐ[k] Ω)) Q, hQ]
  obtain ⟨σ, hσ, hval⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hQ
  obtain ⟨σ₁, hσ₁, hval₁⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hτQ
  rw [hval, hval₁]

  let ρ : Ω ≃ₐ[k] Ω := (σ.trans τ).trans σ₁.symm
  have hρapp : ∀ z, ρ z = σ₁.symm (τ (σ z)) := fun z => rfl
  have hcomp : (ρ : Ω →ₐ[k] Ω) =
      ((σ₁.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp ((τ : Ω →ₐ[k] Ω).comp (σ : Ω →ₐ[k] Ω)) := by
    ext z; rfl
  have hρ : Point.map (ρ : Ω →ₐ[k] Ω) P₀ = P₀ ∨ Point.map (ρ : Ω →ₐ[k] Ω) P₀ = -P₀ := by
    left
    rw [hcomp, ← Point.map_map, ← Point.map_map, ← hσ, hσ₁, map_symm_map]
  have hfix := stab_apply P₀ ψ₀ hstab ρ hρ f
  rw [hρapp] at hfix
  have := congrArg σ₁ hfix
  rw [σ₁.apply_symm_apply] at this
  exact this.symm

omit [E.IsElliptic] in
include hP₀ hstab htrans in
theorem sprd_neg {Q : (E.baseChange Ω).toAffine.Point} (hQ : addOrderOf Q = M) (f : L) :
    sprd P₀ ψ₀ (-Q) f = sprd P₀ ψ₀ Q f := by
  have hnQ : addOrderOf (-Q) = M := by rw [addOrderOf_neg, hQ]
  obtain ⟨σ, hσ, hval⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hQ
  obtain ⟨σ₁, hσ₁, hval₁⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hnQ
  rw [hval, hval₁]
  let ρ : Ω ≃ₐ[k] Ω := σ₁.trans σ.symm
  have hρapp : ∀ z, ρ z = σ.symm (σ₁ z) := fun z => rfl
  have hcomp : (ρ : Ω →ₐ[k] Ω) =
      ((σ.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (σ₁ : Ω →ₐ[k] Ω) := by
    ext z; rfl
  have hρ : Point.map (ρ : Ω →ₐ[k] Ω) P₀ = P₀ ∨ Point.map (ρ : Ω →ₐ[k] Ω) P₀ = -P₀ := by
    right
    rw [hcomp, ← Point.map_map, ← hσ₁, hσ, ← map_neg, map_symm_map]
  have hfix := stab_apply P₀ ψ₀ hstab ρ hρ f
  rw [hρapp] at hfix
  have := congrArg σ hfix
  rw [σ.apply_symm_apply] at this
  exact this

omit [E.IsElliptic] in
include hP₀ htrans in
theorem sprd_apply_of_eq {Q : (E.baseChange Ω).toAffine.Point}
    (hQ : addOrderOf Q = M) {z : L} {c : k} (hz : ψ₀ z = algebraMap k Ω c) :
    sprd P₀ ψ₀ Q z = algebraMap k Ω c := by
  obtain ⟨σ, hσ, hval⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hQ
  rw [hval, hz, AlgEquiv.commutes]

omit [E.IsElliptic] in
include hP₀ hconv htrans in
theorem sprd_eq_imp {Q Q' : (E.baseChange Ω).toAffine.Point} (hQ : addOrderOf Q = M)
    (hQ' : addOrderOf Q' = M) (h : ∀ f, sprd P₀ ψ₀ Q' f = sprd P₀ ψ₀ Q f) :
    Q' = Q ∨ Q' = -Q := by
  obtain ⟨σ, hσ, hval⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hQ
  obtain ⟨σ', hσ', hval'⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hQ'
  let ρ : Ω ≃ₐ[k] Ω := σ'.trans σ.symm
  have hρapp : ∀ z, ρ z = σ.symm (σ' z) := fun z => rfl
  have hfix : ((ρ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ = ψ₀ := by
    apply AlgHom.ext
    intro f
    change ρ (ψ₀ f) = ψ₀ f
    rw [hρapp, ← hval', h f, hval, σ.symm_apply_apply]
  have hρP := hconv ρ hfix
  have hcomp : (ρ : Ω →ₐ[k] Ω) =
      ((σ.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (σ' : Ω →ₐ[k] Ω) := by
    ext z; rfl
  rw [hcomp, ← Point.map_map, ← hσ'] at hρP
  rcases hρP with h1 | h1
  · left
    have := congrArg (Point.map (σ : Ω →ₐ[k] Ω)) h1
    rw [map_map_symm] at this
    rw [this, hσ]
  · right
    have := congrArg (Point.map (σ : Ω →ₐ[k] Ω)) h1
    rw [map_map_symm, map_neg] at this
    rw [this, hσ]

omit [E.IsElliptic] in
include hP₀ hstab htrans in
theorem sprd_dia {g : L → L} {σγ : Ω ≃ₐ[k] Ω} {n : ℕ}
    (hσγP : Point.map (σγ : Ω →ₐ[k] Ω) P₀ = n • P₀) (hσγψ : ∀ f, ψ₀ (g f) = σγ (ψ₀ f))
    {Q : (E.baseChange Ω).toAffine.Point} (hQ : addOrderOf Q = M) (f : L) :
    sprd P₀ ψ₀ (n • Q) f = sprd P₀ ψ₀ Q (g f) := by
  obtain ⟨σ, hσ, hval⟩ := sprd_spec P₀ ψ₀ hP₀ htrans hQ
  let τ : Ω ≃ₐ[k] Ω := σγ.trans σ
  have hτapp : ∀ z, τ z = σ (σγ z) := fun z => rfl
  have hcomp : (τ : Ω →ₐ[k] Ω) = (σ : Ω →ₐ[k] Ω).comp (σγ : Ω →ₐ[k] Ω) := by
    ext z; rfl
  have hnQ : n • Q = Point.map (τ : Ω →ₐ[k] Ω) P₀ := by
    rw [hcomp, ← Point.map_map, hσγP, map_nsmul, ← hσ]
  rw [hnQ, sprd_natural P₀ ψ₀ hP₀ hstab htrans hP₀ τ f, sprd_self P₀ ψ₀ hP₀ hstab htrans f,
    hτapp, hval, hσγψ]

end Universal

end ModularCurve.QExpNaturality
