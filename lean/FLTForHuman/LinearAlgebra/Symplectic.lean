/-
The symplectic normal form of an alternating unimodular integer matrix, and the fundamental cycles of a spanning tree that feed it.

The statements are transcribed verbatim from the pinned FLT proof
(`anthropics/fermats-last-theorem`, `aa2d8b3`); only the proof bodies are
the port's. Pin source for each headline is wired below.

spec-pin: Theorems/Thm_Matrix_exists_transpose_mul_mul_eq_J.lean
spec-pin: P2M/Sol/S_Matrix_exists_transpose_mul_mul_eq_J.lean
spec-pin: Theorems/Thm_exists_fundamentalCycles_of_spanningTree.lean
spec-pin: P2M/Sol/S_exists_fundamentalCycles_of_spanningTree.lean
spec-pin: Theorems/Thm_ZMod_chordMatrix_transpose_eq_neg.lean
spec-pin: P2M/Sol/S_ZMod_chordMatrix_transpose_eq_neg.lean
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- The pin's `haveI` instance bricks are transcribed literally (as in `Defs/KaehlerTranscendental`).
set_option linter.style.haveILetI false

set_option autoImplicit false

noncomputable section

open Finset

namespace SymplecticNormalFormZ

open LinearMap (BilinForm)

theorem exists_basis (k : ℕ) :
    ∀ (M : Type*) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M],
      Module.finrank ℤ M = k → ∀ B : BilinForm ℤ M, (∀ x, B x x = 0) →
      (∀ x, (∀ y, B x y = 0) → x = 0) → (∀ φ : Module.Dual ℤ M, ∃ x, ∀ y, B x y = φ y) →
      ∃ (ι : Type) (_ : Fintype ι) (e : Module.Basis (ι ⊕ ι) ℤ M),
        (∀ i j, B (e (Sum.inl i)) (e (Sum.inl j)) = 0) ∧
        (∀ i j, B (e (Sum.inr i)) (e (Sum.inr j)) = 0) ∧
        (∀ i, B (e (Sum.inr i)) (e (Sum.inl i)) = 1) ∧
        (∀ i j, i ≠ j → B (e (Sum.inr i)) (e (Sum.inl j)) = 0) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M _ _ _ hk B halt hinj hsurj
  classical
  have hskew : ∀ x y, B x y = -B y x := fun x y => by
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    omega
  haveI : Module.IsTorsionFree ℤ M := Module.free_iff_isTorsionFree.1 inferInstance

  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    haveI : Subsingleton M := Module.finrank_zero_iff.1 hk
    exact ⟨PEmpty, inferInstance, Module.Basis.empty _, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun i => i.elim⟩

  let bM := Module.Free.chooseBasis ℤ M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = k := by
    rw [← Module.finrank_eq_card_basis bM, hk]
  haveI : Nonempty (Module.Free.ChooseBasisIndex ℤ M) := by
    rw [← Fintype.card_pos_iff, hcard]; exact hkpos
  obtain ⟨i₀⟩ := ‹Nonempty (Module.Free.ChooseBasisIndex ℤ M)›
  set v : M := bM i₀ with hv
  obtain ⟨u, hu⟩ := hsurj (bM.coord i₀)
  have huv : B u v = 1 := by rw [hu, hv]; simp
  have hvu : B v u = -1 := by rw [hskew, huv]

  let N : Submodule ℤ M := LinearMap.ker (B.flip u) ⊓ LinearMap.ker (B.flip v)
  have hN : ∀ x, x ∈ N ↔ B x u = 0 ∧ B x v = 0 := fun x => Iff.rfl
  let p₀ : M →ₗ[ℤ] M := LinearMap.id - (B.flip v).smulRight u + (B.flip u).smulRight v
  have hp₀ : ∀ x, p₀ x = x - B x v • u + B x u • v := fun x => by
    simp [p₀]
  have hp₀N : ∀ x, p₀ x ∈ N := fun x => by
    rw [hN, hp₀]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, halt, huv, hvu]
    constructor <;> ring
  let p : M →ₗ[ℤ] N := LinearMap.codRestrict N p₀ hp₀N
  have hp : ∀ x, (p x : M) = x - B x v • u + B x u • v := fun x => hp₀ x
  have hpN : ∀ y : N, p y = y := fun y => by
    apply Subtype.ext
    rw [hp]
    have h := (hN y).1 y.2
    rw [h.1, h.2, zero_smul, zero_smul, sub_zero, add_zero]

  let Φ : M ≃ₗ[ℤ] (ℤ × ℤ) × N :=
    { toFun := fun x => ((B x v, B x u), p x)
      map_add' := fun x y => by
        simp only [map_add, LinearMap.add_apply, Prod.mk_add_mk]
      map_smul' := fun a x => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
      invFun := fun q => q.1.1 • u - q.1.2 • v + (q.2 : M)
      left_inv := fun x => by
        simp only [hp]
        abel
      right_inv := fun q => by
        obtain ⟨⟨a, c⟩, y⟩ := q
        have hy := (hN y).1 y.2
        simp only
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, smul_eq_mul, huv, halt, hy.2]
          ring
        · simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, smul_eq_mul, hvu, halt, hy.1]
          ring
        · have h1 : p u = 0 := by
            apply Subtype.ext; rw [hp, huv, halt]; simp
          have h2 : p v = 0 := by
            apply Subtype.ext; rw [hp, hvu, halt]; simp
          simp only [map_add, map_sub, map_smul, h1, h2, hpN, smul_zero, sub_zero, zero_add] }
  have hΦsymm : ∀ (a c : ℤ) (y : N), Φ.symm ((a, c), y) = a • u - c • v + (y : M) :=
    fun _ _ _ => rfl

  haveI : IsNoetherian ℤ M := inferInstance
  haveI : Module.Finite ℤ N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
  haveI : Module.IsTorsionFree ℤ N :=
    Function.Injective.moduleIsTorsionFree (fun y : N => (y : M)) Subtype.val_injective
      (fun _ _ => rfl)
  haveI : Module.Free ℤ N := inferInstance
  have hrankN : Module.finrank ℤ N = k - 2 := by
    have h1 := Φ.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hk] at h1
    omega
  have hlt : k - 2 < k := by omega

  let B' : BilinForm ℤ N := B.compl₁₂ N.subtype N.subtype
  have hB' : ∀ x y : N, B' x y = B (x : M) (y : M) := fun x y => rfl
  have halt' : ∀ x, B' x x = 0 := fun x => by rw [hB']; exact halt _
  have hinj' : ∀ x : N, (∀ y, B' x y = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    refine hinj _ fun m => ?_
    have hm : m = Φ.symm (Φ m) := (Φ.symm_apply_apply m).symm
    rw [hm]
    change B x (Φ.symm ((B m v, B m u), p m)) = 0
    rw [hΦsymm]
    have hxN := (hN x).1 x.2
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hxN.1, hxN.2, mul_zero, sub_zero,
      zero_add]
    exact hx (p m)
  have hsurj' : ∀ ψ : Module.Dual ℤ N, ∃ x : N, ∀ y, B' x y = ψ y := by
    intro ψ
    obtain ⟨x, hx⟩ := hsurj (ψ.comp p)
    refine ⟨p x, fun y => ?_⟩
    have hy := (hN y).1 y.2
    rw [hB', hp]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hskew u, hskew v, hy.1, hy.2, hx]
    simp [hpN]
  obtain ⟨ι', hι', e', h1', h2', h3', h4'⟩ := ih (k - 2) hlt N hrankN B' halt' hinj' hsurj'

  let bH : Module.Basis (Unit ⊕ Unit) ℤ (ℤ × ℤ) :=
    (Module.Basis.singleton Unit ℤ).prod (Module.Basis.singleton Unit ℤ)
  let e₀ : Module.Basis ((Unit ⊕ Unit) ⊕ (ι' ⊕ ι')) ℤ M := (bH.prod e').map Φ.symm
  let e : Module.Basis ((Unit ⊕ ι') ⊕ (Unit ⊕ ι')) ℤ M :=
    e₀.reindex (Equiv.sumSumSumComm Unit Unit ι' ι')
  have hval : ∀ s, e s = Φ.symm ((bH.prod e') (Equiv.sumSumSumComm Unit ι' Unit ι' s)) := by
    intro s
    simp only [e, e₀, Module.Basis.reindex_apply, Equiv.sumSumSumComm_symm, Module.Basis.map_apply]
  have hbH1 : bH (Sum.inl ()) = (1, 0) := by
    simp [bH, Module.Basis.prod_apply]
  have hbH2 : bH (Sum.inr ()) = (0, 1) := by
    simp [bH, Module.Basis.prod_apply]
  have hs1 : ∀ a : Unit, Equiv.sumSumSumComm Unit ι' Unit ι' (Sum.inl (Sum.inl a)) =
      Sum.inl (Sum.inl a) := fun a => by simp [Equiv.sumSumSumComm_apply]
  have hs2 : ∀ i : ι', Equiv.sumSumSumComm Unit ι' Unit ι' (Sum.inl (Sum.inr i)) =
      Sum.inr (Sum.inl i) := fun i => by simp [Equiv.sumSumSumComm_apply]
  have hs3 : ∀ a : Unit, Equiv.sumSumSumComm Unit ι' Unit ι' (Sum.inr (Sum.inl a)) =
      Sum.inl (Sum.inr a) := fun a => by simp [Equiv.sumSumSumComm_apply]
  have hs4 : ∀ i : ι', Equiv.sumSumSumComm Unit ι' Unit ι' (Sum.inr (Sum.inr i)) =
      Sum.inr (Sum.inr i) := fun i => by simp [Equiv.sumSumSumComm_apply]
  have he1 : ∀ a : Unit, e (Sum.inl (Sum.inl a)) = u := fun a => by
    obtain ⟨⟩ := a
    rw [hval, hs1, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hbH1]
    rw [show ((((1 : ℤ), (0 : ℤ)), (0 : N)) : (ℤ × ℤ) × N) = (((1 : ℤ), (0 : ℤ)), (0 : N)) from rfl,
      hΦsymm]
    simp
  have he2 : ∀ i : ι', e (Sum.inl (Sum.inr i)) = (e' (Sum.inl i) : M) := fun i => by
    rw [hval, hs2, Module.Basis.prod_apply]
    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
    rw [show (((0 : ℤ × ℤ)), e' (Sum.inl i)) = (((0 : ℤ), (0 : ℤ)), e' (Sum.inl i)) from rfl, hΦsymm]
    simp
  have he3 : ∀ a : Unit, e (Sum.inr (Sum.inl a)) = -v := fun a => by
    obtain ⟨⟩ := a
    rw [hval, hs3, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hbH2]
    rw [show ((((0 : ℤ), (1 : ℤ)), (0 : N)) : (ℤ × ℤ) × N) = (((0 : ℤ), (1 : ℤ)), (0 : N)) from rfl,
      hΦsymm]
    simp
  have he4 : ∀ i : ι', e (Sum.inr (Sum.inr i)) = (e' (Sum.inr i) : M) := fun i => by
    rw [hval, hs4, Module.Basis.prod_apply]
    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
    rw [show (((0 : ℤ × ℤ)), e' (Sum.inr i)) = (((0 : ℤ), (0 : ℤ)), e' (Sum.inr i)) from rfl, hΦsymm]
    simp

  have hNu : ∀ y : N, B (y : M) u = 0 := fun y => ((hN y).1 y.2).1
  have hNv : ∀ y : N, B (y : M) v = 0 := fun y => ((hN y).1 y.2).2
  have huN : ∀ y : N, B u (y : M) = 0 := fun y => by rw [hskew, hNu, neg_zero]
  have hvN : ∀ y : N, B v (y : M) = 0 := fun y => by rw [hskew, hNv, neg_zero]
  refine ⟨Unit ⊕ ι', inferInstance, e, ?_, ?_, ?_, ?_⟩
  · rintro (a | i) (a' | j)
    · simp only [he1, halt]
    · simp only [he1, he2, huN]
    · simp only [he2, he1, hNu]
    · simp only [he2, ← hB', h1']
  · rintro (a | i) (a' | j)
    · simp only [he3, halt]
    · simp only [he3, he4, map_neg, LinearMap.neg_apply, hvN, neg_zero]
    · simp only [he4, he3, map_neg, hNv, neg_zero]
    · simp only [he4, ← hB', h2']
  · rintro (a | i)
    · simp only [he3, he1, map_neg, LinearMap.neg_apply, hvu, neg_neg]
    · simp only [he4, he2, ← hB', h3']
  · rintro (a | i) (a' | j) hne
    · exact absurd (by obtain ⟨⟩ := a; obtain ⟨⟩ := a'; rfl) hne
    · simp only [he3, he2, map_neg, LinearMap.neg_apply, hvN, neg_zero]
    · simp only [he4, he1, hNu]
    · simp only [he4, he2, ← hB']
      exact h4' i j fun h => hne (congrArg Sum.inr h)

end SymplecticNormalFormZ

open SymplecticNormalFormZ Matrix in

theorem Matrix.exists_transpose_mul_mul_eq_J {n : ℕ} (Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ)
    (hQ : Q.transpose = -Q) (hdet : IsUnit Q.det) :
    ∃ P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ, IsUnit P.det ∧
      P.transpose * Q * P = Matrix.J (Fin n) ℤ := by
  classical
  set V := Fin n ⊕ Fin n → ℤ with hV
  let B : LinearMap.BilinForm ℤ V := Matrix.toBilin' Q
  have hB : ∀ x y : V, B x y = x ⬝ᵥ (Q *ᵥ y) := fun x y => Matrix.toBilin'_apply' _ _ _
  have hB' : ∀ x y : V, B x y = (x ᵥ* Q) ⬝ᵥ y := fun x y => by rw [hB, Matrix.dotProduct_mulVec]

  have halt : ∀ x, B x x = 0 := fun x => by
    have h1 : B x x = -(B x x) := by
      conv_lhs => rw [hB', ← Matrix.mulVec_transpose, hQ, Matrix.neg_mulVec, neg_dotProduct,
        dotProduct_comm, ← hB]
    omega

  have hinv1 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hinv2 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  have hinj : ∀ x : V, (∀ y, B x y = 0) → x = 0 := by
    intro x hx
    have h1 : x ᵥ* Q = 0 := by
      funext k
      have := hx (Pi.single k 1)
      rwa [hB', dotProduct_single, mul_one] at this
    calc x = x ᵥ* (Q * Q⁻¹) := by rw [hinv1, Matrix.vecMul_one]
      _ = 0 := by rw [← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  have hsurj : ∀ φ : Module.Dual ℤ V, ∃ x, ∀ y, B x y = φ y := by
    intro φ
    let c : V := fun k => φ (Pi.single k 1)
    have hφ : ∀ y, φ y = c ⬝ᵥ y := fun y => by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      simp only [dotProduct, c]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (Pi.single k (y k) : V) = y k • (Pi.single k 1 : V) := by
        ext l; by_cases h : l = k <;> simp [h]
      rw [hk, map_smul, smul_eq_mul, mul_comm]
    refine ⟨c ᵥ* Q⁻¹, fun y => ?_⟩
    rw [hB', Matrix.vecMul_vecMul, hinv2, Matrix.vecMul_one, hφ]

  have hrank : Module.finrank ℤ V = Fintype.card (Fin n ⊕ Fin n) := Module.finrank_fintype_fun_eq_card ℤ
  obtain ⟨ι, hι, e, h1, h2, h3, h4⟩ := exists_basis _ V rfl B halt hinj hsurj

  have hcardι : Fintype.card ι = n := by
    have h := Module.finrank_eq_card_basis e
    rw [hrank, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at h
    omega
  let σ : ι ≃ Fin n := Fintype.equivFinOfCardEq hcardι
  let τ : ι ⊕ ι ≃ Fin n ⊕ Fin n := σ.sumCongr σ
  let e₁ : Module.Basis (Fin n ⊕ Fin n) ℤ V := e.reindex τ
  have he₁ : ∀ s, e₁ s = e (τ.symm s) := fun s => Module.Basis.reindex_apply _ _ _

  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ := Matrix.of fun k j => e₁ j k
  have hPcol : ∀ j, (fun k => P k j) = e₁ j := fun j => rfl
  have hP : P = (Pi.basisFun ℤ (Fin n ⊕ Fin n)).toMatrix e₁ := by
    ext k j
    simp [P, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  refine ⟨P, ?_, ?_⟩
  · rw [hP]
    letI := (Pi.basisFun ℤ (Fin n ⊕ Fin n)).invertibleToMatrix e₁
    exact Matrix.isUnit_det_of_invertible _
  ·
    have hentry : ∀ j j', (P.transpose * Q * P) j j' = B (e₁ j) (e₁ j') := by
      intro j j'
      rw [hB, Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, P,
        Matrix.of_apply]
    ext j j'
    rw [hentry, he₁, he₁]
    have hsk : ∀ x y, B x y = -B y x := fun x y => by
      have h := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
      omega
    have hτ1 : ∀ i, τ.symm (Sum.inl i) = Sum.inl (σ.symm i) := fun i => rfl
    have hτ2 : ∀ i, τ.symm (Sum.inr i) = Sum.inr (σ.symm i) := fun i => rfl
    rcases j with i | i <;> rcases j' with i' | i'
    · rw [hτ1, hτ1, h1]
      simp [Matrix.J]
    · rw [hτ1, hτ2, hsk, Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply]
      by_cases h : i = i'
      · subst h; rw [h3]; simp
      · have h' : σ.symm i' ≠ σ.symm i := fun hh => h (σ.symm.injective hh).symm
        rw [h4 _ _ h', ite_eq_right h, neg_zero]
    · rw [hτ2, hτ1, Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply]
      by_cases h : i = i'
      · subst h; rw [h3]; simp
      · have h' : σ.symm i ≠ σ.symm i' := fun hh => h (σ.symm.injective hh)
        rw [h4 _ _ h', ite_eq_right h]
    · rw [hτ2, hτ2, h2]
      simp [Matrix.J]
namespace SolFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (hd tl : E → V)

private def bd (c : E → ℤ) (w : V) : ℤ :=
  (∑ e with hd e = w, c e) - (∑ e with tl e = w, c e)

omit [Fintype V] [DecidableEq E] in
private lemma bd_sub (c d : E → ℤ) (w : V) :
    bd hd tl (fun e => c e - d e) w = bd hd tl c w - bd hd tl d w := by
  unfold bd; simp only [Finset.sum_sub_distrib]; ring

omit [Fintype V] in
private lemma bd_single (e₀ : E) (w : V) :
    bd hd tl (fun e => if e = e₀ then (1 : ℤ) else 0) w =
      (if w = hd e₀ then 1 else 0) - (if w = tl e₀ then 1 else 0) := by
  unfold bd
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  congr 1 <;> (split_ifs with h1 h2 <;> simp_all)

end SolFlow

-- `unusedVariables`: the pin's statement names the `AddCommGroup A` instance binder `inst`; the name
-- is frozen, and the instance is consumed only implicitly (by the sums in the conclusion).
open SolFlow in
set_option linter.unusedVariables false in
theorem exists_fundamentalCycles_of_spanningTree {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (hd tl : E → V) (T : Finset E)
    (hTpath : ∀ u v : V, ∃! c : E → ℤ, (∀ e ∉ T, c e = 0) ∧
      ∀ w, (∑ e with hd e = w, c e) - (∑ e with tl e = w, c e) =
        (if w = v then 1 else 0) - (if w = u then 1 else 0)) :
    ∃ Z : E → E → ℤ,
      (∀ j, ∀ w, (∑ e with hd e = w, Z j e) = (∑ e with tl e = w, Z j e)) ∧
      (∀ j ∈ Tᶜ, ∀ j' ∈ Tᶜ, Z j j' = if j = j' then 1 else 0) ∧
      (∀ j ∈ T, Z j = 0) ∧
      ∀ {A : Type*} [inst : AddCommGroup A] (f : E → A),
        (∀ w, (∑ e with hd e = w, f e) = (∑ e with tl e = w, f e)) →
        ∀ e, f e = ∑ j ∈ Tᶜ, Z j e • f j := by
  classical

  rcases isEmpty_or_nonempty V with hVe | hVne
  · haveI : IsEmpty E := ⟨fun e => hVe.elim (hd e)⟩
    exact ⟨fun _ _ => 0, fun _ _ => by simp, fun j _ => isEmptyElim j,
      fun j _ => isEmptyElim j, fun {A} _ f _ e => isEmptyElim e⟩
  obtain ⟨v₀⟩ := hVne

  set c : V → E → ℤ := fun v => (hTpath v₀ v).exists.choose with hcdef
  have hcspec : ∀ v, (∀ e ∉ T, c v e = 0) ∧
      ∀ w, bd hd tl (c v) w = (if w = v then 1 else 0) - (if w = v₀ then 1 else 0) :=
    fun v => (hTpath v₀ v).exists.choose_spec
  have hcuniq : ∀ v (c' : E → ℤ), (∀ e ∉ T, c' e = 0) →
      (∀ w, bd hd tl c' w = (if w = v then 1 else 0) - (if w = v₀ then 1 else 0)) →
      c' = c v :=
    fun v c' h1 h2 => (hTpath v₀ v).unique ⟨h1, h2⟩ (hcspec v)

  have hc0 : c v₀ = 0 := by
    refine (hcuniq v₀ 0 (fun _ _ => rfl) (fun w => ?_)).symm
    simp only [bd, Finset.sum_const_zero, sub_self, Pi.zero_apply]

  have hcsub_T : ∀ e e', e' ∉ T → c (hd e) e' - c (tl e) e' = 0 := fun e e' he' => by
    rw [(hcspec (hd e)).1 e' he', (hcspec (tl e)).1 e' he']; ring
  have hcsub_bd : ∀ e w, bd hd tl (fun e' => c (hd e) e' - c (tl e) e') w =
      (if w = hd e then 1 else 0) - (if w = tl e then 1 else 0) := fun e w => by
    rw [bd_sub hd tl, (hcspec (hd e)).2 w, (hcspec (tl e)).2 w]; ring

  have hkey : ∀ e ∈ T, ∀ e', c (hd e) e' - c (tl e) e' = if e' = e then (1 : ℤ) else 0 := by
    intro e heT

    have heq := (hTpath (tl e) (hd e)).unique
      (y₁ := fun e' => if e' = e then (1 : ℤ) else 0)
      (y₂ := fun e' => c (hd e) e' - c (tl e) e')
      ⟨fun e' he' => ite_eq_right (fun (h : e' = e) => he' (h ▸ heT)), bd_single hd tl e⟩
      ⟨fun e' he' => hcsub_T e e' he', fun w => hcsub_bd e w⟩
    intro e'; exact (congrFun heq e').symm

  refine ⟨fun j e' => if j ∈ T then 0 else
    (if e' = j then 1 else 0) - (c (hd j) e' - c (tl j) e'), ?_, ?_, ?_, ?_⟩
  ·
    intro j w
    by_cases hjT : j ∈ T
    · simp only [hjT, ite_true, Finset.sum_const_zero]
    · simp only [hjT, ite_false]
      have hbd : bd hd tl (fun e' => (if e' = j then (1:ℤ) else 0) -
          (c (hd j) e' - c (tl j) e')) w = 0 := by
        rw [bd_sub hd tl, bd_single hd tl, hcsub_bd]; ring
      unfold bd at hbd; linarith [hbd]
  ·
    intro j hj j' hj'
    simp only [Finset.mem_compl] at hj hj'
    simp only [hj, ite_false, hcsub_T j j' hj', sub_zero, eq_comm (a := j')]
  ·
    intro j hj; funext e'; simp only [hj, ite_true]; rfl
  ·
    intro A _ f hf e

    have hZsum : ∀ e', (∑ j ∈ Tᶜ, (if j ∈ T then (0:ℤ) else
        (if e' = j then 1 else 0) - (c (hd j) e' - c (tl j) e')) • f j) =
        ∑ j ∈ Tᶜ, ((if e' = j then (1:ℤ) else 0) - (c (hd j) e' - c (tl j) e')) • f j := by
      intro e'; refine Finset.sum_congr rfl (fun j hj => ?_)
      simp only [Finset.mem_compl] at hj; simp only [hj, ite_false]
    rw [hZsum e]

    set g : E → A := fun e' => f e' -
      ∑ j ∈ Tᶜ, ((if e' = j then (1:ℤ) else 0) - (c (hd j) e' - c (tl j) e')) • f j with hgdef
    suffices hge : g e = 0 by
      have := hge; rw [hgdef] at this; simp only at this
      exact sub_eq_zero.mp this

    have hgTc : ∀ e' ∈ Tᶜ, g e' = 0 := by
      intro e' he'
      simp only [Finset.mem_compl] at he'
      rw [hgdef]
      simp only
      rw [Finset.sum_eq_single e']
      · simp only [hcsub_T _ e' he', sub_zero, ite_true, one_smul, sub_self]
      · intro j hj hjne
        simp only [Finset.mem_compl] at hj
        rw [ite_eq_right (Ne.symm hjne), hcsub_T j e' he']; simp
      · intro h; exact absurd (Finset.mem_compl.mpr he') h

    have hgK : ∀ w, (∑ e' with hd e' = w, g e') = (∑ e' with tl e' = w, g e') := by
      intro w
      simp only [hgdef, Finset.sum_sub_distrib]
      rw [hf w]
      congr 1

      rw [Finset.sum_comm (t := Tᶜ), Finset.sum_comm (s := univ.filter (tl · = w)) (t := Tᶜ)]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp only [← Finset.sum_smul]
      congr 1

      have hbdZ : bd hd tl (fun e' => (if e' = j then (1:ℤ) else 0) -
          (c (hd j) e' - c (tl j) e')) w = 0 := by
        rw [bd_sub hd tl, bd_single hd tl, hcsub_bd]; ring
      unfold bd at hbdZ; linarith

    by_cases heT : e ∈ T
    ·

      have step1 : g e = ∑ e' ∈ T, (c (hd e') e - c (tl e') e) • g e' := by
        have hind : g e = ∑ e' ∈ T, (if e' = e then (1:ℤ) else 0) • g e' := by
          simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', heT, ite_true]
        rw [hind]
        refine Finset.sum_congr rfl (fun e' he' => ?_)
        rw [hkey e' he' e]
        simp only [@eq_comm _ e e']
      have step2 : (∑ e' ∈ T, (c (hd e') e - c (tl e') e) • g e') =
          ∑ v : V, c v e • ((∑ e' ∈ T with hd e' = v, g e') - (∑ e' ∈ T with tl e' = v, g e')) := by
        simp only [sub_smul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]
        congr 1
        ·
          rw [← Finset.sum_fiberwise T hd (fun e' => c (hd e') e • g e')]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          refine Finset.sum_congr rfl (fun e' he' => ?_)
          simp only [Finset.mem_filter] at he'; rw [he'.2]
        · rw [← Finset.sum_fiberwise T tl (fun e' => c (tl e') e • g e')]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          refine Finset.sum_congr rfl (fun e' he' => ?_)
          simp only [Finset.mem_filter] at he'; rw [he'.2]
      have step3 : ∀ v, (∑ e' ∈ T with hd e' = v, g e') - (∑ e' ∈ T with tl e' = v, g e') =
          (∑ e' with hd e' = v, g e') - (∑ e' with tl e' = v, g e') := by
        intro v
        have hset1 : univ.filter (fun x => hd x = v ∧ x ∈ T) = T.filter (fun x => hd x = v) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
        have hset2 : univ.filter (fun x => tl x = v ∧ x ∈ T) = T.filter (fun x => tl x = v) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
        have hext1 : (∑ e' with hd e' = v, g e') = (∑ e' ∈ T with hd e' = v, g e') := by
          rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (hd · = v)) (· ∈ T)]
          simp only [Finset.filter_filter]
          have h0 : (∑ e' ∈ univ with hd e' = v ∧ e' ∉ T, g e') = 0 :=
            Finset.sum_eq_zero (fun e' he' => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
              exact hgTc e' (Finset.mem_compl.mpr he'.2))
          rw [h0, add_zero, hset1]
        have hext2 : (∑ e' with tl e' = v, g e') = (∑ e' ∈ T with tl e' = v, g e') := by
          rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (tl · = v)) (· ∈ T)]
          simp only [Finset.filter_filter]
          have h0 : (∑ e' ∈ univ with tl e' = v ∧ e' ∉ T, g e') = 0 :=
            Finset.sum_eq_zero (fun e' he' => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
              exact hgTc e' (Finset.mem_compl.mpr he'.2))
          rw [h0, add_zero, hset2]
        rw [hext1, hext2]
      rw [step1, step2]
      simp only [step3]
      refine Finset.sum_eq_zero (fun v _ => ?_)
      rw [hgK v, sub_self, smul_zero]
    · exact hgTc e (Finset.mem_compl.mpr heT)
namespace SolChord

variable {N : ℕ} [NeZero N]

private lemma val_sub_cases {a b : ZMod N} (hab : a ≠ b) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else N + a.val - b.val := by
  rcases le_or_gt b.val a.val with h | h
  · simp only [h, ite_true, ZMod.val_sub h]
  · simp only [not_le.mpr h, ite_false]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hrw : a - b = -(b - a) := by ring
    rw [hrw, ZMod.neg_val, ite_eq_right hba, ZMod.val_sub (le_of_lt h)]
    have hal : a.val < N := ZMod.val_lt _
    omega

private def σ (a b k : ZMod N) : ℤ :=
  if k ≠ a ∧ (k - a).val < (b - a).val then 1 else 0

omit [NeZero N] in
private lemma σ_shift (a b k c : ZMod N) : σ (a + c) (b + c) (k + c) = σ a b k := by
  unfold σ; congr 1; simp only [ne_eq, add_right_cancel_iff, add_sub_add_right_eq_sub]

omit [NeZero N] in
private lemma σ_sub (a b k : ZMod N) : σ a b k = σ 0 (b - a) (k - a) := by
  have := σ_shift (N := N) 0 (b - a) (k - a) a
  simp only [zero_add, sub_add_cancel] at this; exact this

private lemma σ_antisymm_four {x y z w : ZMod N}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    σ x y z - σ x y w + σ z w x - σ z w y = 0 := by

  rw [σ_sub x y z, σ_sub x y w, σ_sub z w x, σ_sub z w y]
  set Y := y - x with hYdef; set Z := z - x with hZdef; set W := w - x with hWdef
  have hY : Y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hZ : Z ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
  have hW : W ≠ 0 := sub_ne_zero.mpr (Ne.symm hxw)
  have hYZ : Y ≠ Z := fun h => hyz (by rw [hYdef, hZdef] at h; exact sub_left_injective h)
  have hYW : Y ≠ W := fun h => hyw (by rw [hYdef, hWdef] at h; exact sub_left_injective h)
  have hZW : Z ≠ W := fun h => hzw (by rw [hZdef, hWdef] at h; exact sub_left_injective h)

  have hwz : w - z = W - Z := by rw [hWdef, hZdef]; ring
  have hxz' : x - z = -Z := by rw [hZdef]; ring
  have hyz' : y - z = Y - Z := by rw [hYdef, hZdef]; ring
  rw [hwz, hxz', hyz']

  unfold σ
  simp only [ne_eq, hZ, not_false_eq_true, true_and, hW, sub_zero,
    neg_eq_zero, sub_eq_zero]
  have hYZ' : ¬(Y = Z) := hYZ
  simp only [hYZ', not_false_eq_true, true_and]

  rw [ZMod.neg_val, ite_eq_right hZ,
    val_sub_cases (a := W) (b := Z) hZW.symm,
    val_sub_cases (a := Y) (b := Z) hYZ]
  have hYlt := ZMod.val_lt Y; have hZlt := ZMod.val_lt Z; have hWlt := ZMod.val_lt W
  have hY1 : 1 ≤ Y.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero Y).not.mpr hY)
  have hZ1 : 1 ≤ Z.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero Z).not.mpr hZ)
  have hW1 : 1 ≤ W.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero W).not.mpr hW)
  have hYZv : Y.val ≠ Z.val := fun h => hYZ (ZMod.val_injective _ h)
  have hYWv : Y.val ≠ W.val := fun h => hYW (ZMod.val_injective _ h)
  have hZWv : Z.val ≠ W.val := fun h => hZW (ZMod.val_injective _ h)
  split_ifs <;> omega

end SolChord

open SolChord in
theorem ZMod.chordMatrix_transpose_eq_neg {m : ℕ} [NeZero m]
    (a b : Fin m → ZMod (2 * m))
    (hdist : Function.Injective (fun p : Fin m × Bool => bif p.2 then a p.1 else b p.1)) :
    let P : Matrix (Fin m) (Fin m) ℤ := fun i j =>
      (if a j ≠ a i ∧ (a j - a i).val < (b i - a i).val then (1 : ℤ) else 0) -
      (if b j ≠ a i ∧ (b j - a i).val < (b i - a i).val then (1 : ℤ) else 0)
    P.transpose = -P := by
  intro P
  haveI : NeZero (2 * m) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have hd : ∀ (p q : Fin m × Bool), p ≠ q →
      (bif p.2 then a p.1 else b p.1) ≠ (bif q.2 then a q.1 else b q.1) :=
    fun p q h heq => h (hdist heq)
  have haa : ∀ i j, i ≠ j → a i ≠ a j := fun i j h =>
    hd (i, true) (j, true) (by simp [h])
  have hab : ∀ i j, a i ≠ b j := fun i j =>
    hd (i, true) (j, false) (by simp)
  have hbb : ∀ i j, i ≠ j → b i ≠ b j := fun i j h =>
    hd (i, false) (j, false) (by simp [h])
  funext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, sub_self,
      lt_irrefl, and_false, neg_zero, P]
  · have key : σ (a i) (b i) (a j) - σ (a i) (b i) (b j) +
        σ (a j) (b j) (a i) - σ (a j) (b j) (b i) = 0 :=
      σ_antisymm_four (N := 2 * m) (hab i i) (haa i j hij) (hab i j)
        (hab j i).symm (hbb i j hij) (hab j j)
    unfold σ at key
    linarith
