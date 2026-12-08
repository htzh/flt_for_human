/-
  The `n`-torsion of `J₁(M)` is defined over a number field.

  For the Jacobian `J₁(M) = Pic⁰(X₁(M)_{/ℚ̄})` and `n > 0`, there is a finite extension `L / ℚ`
  inside `ℚ̄` such that every `ℚ`-automorphism of `ℚ̄` fixing `L` fixes every `n`-torsion class of
  `J₁(M)` pointwise. Equivalently, the Galois action on `J₁(M)[n]` factors through a finite quotient
  of `Gal(ℚ̄/ℚ)` — the input that makes the adic Tate-module representation continuous.

  The two ingredients are `Pic0.finite_torsion_of_isAlgClosed_of_charZero` (the `n`-torsion of `Pic⁰`
  of a curve is finite) and the finiteness of the residue fields and coefficients involved, which
  yields a finite set of elements of `ℚ̄` whose fixing subgroup acts trivially on the finite torsion
  group. The `n`-torsion is finite, so its pointwise stabiliser in `Gal(ℚ̄/ℚ)` is the intersection of
  finitely many open subgroups, and its fixed field is the `L` required.

  FLT source, pinned `aa2d8b3`:
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_JOne_exists_finiteDimensional_smul_eq_self_of_torsion.lean>

  Port notes. The pin is an all-public flattened `S_` file, so the whole engine is transcribed: its
  16 engine declarations at the pin's last names under the subject namespace `ModularCurve.JOne`
  (the pin's generated pipeline label does not travel), the pin's `solution`, and the `Theorems/`
  wrapper's headline at the same statement as `solution` (`ModularCurve/Reduction/EquivariantTorsion`
  keeps the same `solution`-plus-headline pair). `T_mem_Gamma1`,
  `exists_transcendental_finiteDimensional_x1FunctionFieldBar` and
  `isCurveOver_x1FunctionFieldBar` already exist in this tree under
  `ModularCurve.TateModuleFinite.JOnePort` (`TateModuleFiniteness.lean`), which is a different
  namespace; the pin's rows are transcribed here at the pin's names so that this module carries its
  own 17-declaration wire, and their proofs are the same one-line applications.

  spec-pin: Theorems/Thm_ModularCurve_JOne_exists_finiteDimensional_smul_eq_self_of_torsion.lean
  spec-pin: P2M/Sol/S_ModularCurve_JOne_exists_finiteDimensional_smul_eq_self_of_torsion.lean
-/
import FLTForHuman.ModularCurve.Defs.ArithmeticGalois
import FLTForHuman.ModularCurve.TateModuleFiniteness
import FLTForHuman.ModularCurve.X1.Pic0Correspondence
import FLTForHuman.ModularCurve.X1.FunctionField
import FLTForHuman.ModularCurve.X1.FunctionFieldIsAlgClosed
import FLTForHuman.AlgebraicCurve.Defs.SemilinearAut
import FLTForHuman.AlgebraicCurve.Pic0.FiniteTorsion
import FLTForHuman.AlgebraicCurve.Pic0.Divisibility
import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
import Mathlib.FieldTheory.Galois.Basic

set_option autoImplicit false

noncomputable section

open scoped Classical

open AlgebraicCurve IntermediateField

namespace ModularCurve

namespace JOne

universe u

variable {L : Type u} [Field L] [Algebra ℚ L]

/-- The pin's `Good`: `s` contains the fixing subgroup of a finite extension of `ℚ` inside `L`.
This is the bookkeeping of "the set of automorphisms is cut out by a number field". -/
def Good (s : Set (L ≃ₐ[ℚ] L)) : Prop :=
  ∃ E : IntermediateField ℚ L, FiniteDimensional ℚ E ∧
    (E.fixingSubgroup : Set (L ≃ₐ[ℚ] L)) ⊆ s

theorem Good.mono {s t : Set (L ≃ₐ[ℚ] L)} (hs : Good s) (hst : s ⊆ t) : Good t := by
  obtain ⟨E, hE, hEs⟩ := hs
  exact ⟨E, hE, hEs.trans hst⟩

theorem Good.of_forall {s : Set (L ≃ₐ[ℚ] L)} (h : ∀ σ, σ ∈ s) : Good s :=
  ⟨⊥, inferInstance, fun σ _ => h σ⟩

theorem Good.inter {s t : Set (L ≃ₐ[ℚ] L)} (hs : Good s) (ht : Good t) : Good (s ∩ t) := by
  obtain ⟨E, hE, hEs⟩ := hs
  obtain ⟨E', hE', hEt⟩ := ht
  have := hE
  have := hE'
  refine ⟨E ⊔ E', IntermediateField.finiteDimensional_sup E E', fun σ hσ => ⟨hEs ?_, hEt ?_⟩⟩
  · exact IntermediateField.fixingSubgroup_antitone le_sup_left hσ
  · exact IntermediateField.fixingSubgroup_antitone le_sup_right hσ

theorem Good.biInter_finset {ι : Type*} (S : Finset ι) (s : ι → Set (L ≃ₐ[ℚ] L))
    (h : ∀ i ∈ S, Good (s i)) : Good (⋂ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Good.of_forall fun σ => by simp
  | insert a S ha ih =>
      have h1 : Good (s a) := h a (Finset.mem_insert_self a S)
      have h2 : Good (⋂ i ∈ S, s i) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      refine (h1.inter h2).mono ?_
      intro σ hσ
      have h2' : ∀ i ∈ S, σ ∈ s i := by simpa only [Set.mem_iInter] using hσ.2
      simp only [Finset.mem_insert, Set.mem_iInter, forall_eq_or_imp]
      exact ⟨hσ.1, h2'⟩

theorem Good.exists_subgroup {s : Set (L ≃ₐ[ℚ] L)} (hs : Good s) :
    ∃ E : IntermediateField ℚ L, FiniteDimensional ℚ E ∧
      ∀ σ ∈ E.fixingSubgroup, σ ∈ s ∧ σ⁻¹ ∈ s := by
  obtain ⟨E, hE, hEs⟩ := hs
  exact ⟨E, hE, fun σ hσ => ⟨hEs hσ, hEs (E.fixingSubgroup.inv_mem hσ)⟩⟩

section Elements

variable (F₀ : IntermediateField ℚ (LaurentSeries ℚ))

theorem good_fix_coeffMap [Algebra.IsAlgebraic ℚ L] {x : LaurentSeries L}
    (hx : x ∈ laurentBaseChange L F₀) :
    Good {σ : L ≃ₐ[ℚ] L | coeffMap (σ : L →+* L) x = x} := by
  rw [mem_laurentBaseChange_iff] at hx
  induction hx using Subfield.closure_induction with
  | mem y hy =>
      rcases hy with ⟨a, rfl⟩ | ⟨z, _, rfl⟩
      ·
        refine ⟨IntermediateField.adjoin ℚ {a},
          IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral,
          fun σ hσ => ?_⟩
        have hσa : σ a = a := by
          rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ
          exact hσ a (IntermediateField.mem_adjoin_simple_self ℚ a)
        show coeffMap (σ : L →+* L) (algebraMap L (LaurentSeries L) a) = _
        rw [coeffMap_algebraMap]
        exact congrArg (algebraMap L (LaurentSeries L)) hσa
      ·
        exact Good.of_forall fun σ => coeffMap_coeffEmb σ z
  | one => exact Good.of_forall fun σ => map_one _
  | add y z _ _ hy hz =>
      refine (hy.inter hz).mono ?_
      rintro σ ⟨h1, h2⟩
      show coeffMap (σ : L →+* L) (y + z) = y + z
      rw [map_add, h1, h2]
  | neg y _ hy =>
      refine hy.mono fun σ h1 => ?_
      show coeffMap (σ : L →+* L) (-y) = -y
      rw [map_neg, h1]
  | inv y _ hy =>
      refine hy.mono fun σ h1 => ?_
      show coeffMap (σ : L →+* L) y⁻¹ = y⁻¹
      rw [map_inv₀, h1]
  | mul y z _ _ hy hz =>
      refine (hy.inter hz).mono ?_
      rintro σ ⟨h1, h2⟩
      show coeffMap (σ : L →+* L) (y * z) = y * z
      rw [map_mul, h1, h2]

theorem good_fix_elem [Algebra.IsAlgebraic ℚ L] (x : laurentBaseChange L F₀) :
    Good {σ : L ≃ₐ[ℚ] L | arithmeticGalois F₀ σ • x = x} := by
  refine (good_fix_coeffMap F₀ x.2).mono fun σ hσ => ?_
  exact Subtype.ext (by rw [coe_arithmeticGalois_smul]; exact hσ)

end Elements

section Places

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (ρ : (L ≃ₐ[ℚ] L) →* SemilinearAut K F)

theorem exists_not_iff_of_ne {v w : Place K F} (h : w ≠ v) :
    ∃ x : F, ¬ (x ∈ v.toValuationSubring ↔ x ∈ w.toValuationSubring) := by
  by_contra hcon
  push Not at hcon
  exact h (Place.ext (SetLike.ext fun x => (hcon x).symm))

theorem good_fix_place [HasPrincipalDivisors K F]
    (hfix : ∀ x : F, Good {σ : L ≃ₐ[ℚ] L | ρ σ • x = x}) (v : Place K F) :
    Good {σ : L ≃ₐ[ℚ] L | ρ σ • v = v} := by
  classical

  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have hπ0 : (π : F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hordπ : v.ord (π : F) = 1 := v.ord_coe_irreducible hπ
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) (π : F) hπ0

  have hZ : ∀ g : SemilinearAut K F, g • (π : F) = (π : F) → g • v ∈ D.support := by
    intro g hg
    have h1 : (g • v).ord (π : F) = 1 := by
      have := SemilinearAut.ord_smul g v (π : F)
      rwa [hg, hordπ] at this
    rw [Finsupp.mem_support_iff, hD, h1]
    exact one_ne_zero

  have hx : ∀ w : Place K F, ∃ x : F,
      w ≠ v → ¬ (x ∈ v.toValuationSubring ↔ x ∈ w.toValuationSubring) := by
    intro w
    by_cases h : w = v
    · exact ⟨0, fun h' => (h' h).elim⟩
    · obtain ⟨x, hx⟩ := exists_not_iff_of_ne h
      exact ⟨x, fun _ => hx⟩
  choose x hx using hx

  have hgood : Good ({σ : L ≃ₐ[ℚ] L | ρ σ • (π : F) = (π : F)} ∩
      ⋂ w ∈ D.support, {σ : L ≃ₐ[ℚ] L | ρ σ • x w = x w}) :=
    (hfix (π : F)).inter (Good.biInter_finset D.support _ fun w _ => hfix (x w))
  obtain ⟨E, hE, hEs⟩ := hgood.exists_subgroup
  refine ⟨E, hE, fun σ hσ => ?_⟩
  obtain ⟨⟨hσπ, -⟩, ⟨-, hσx'⟩⟩ := hEs σ hσ
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hσπ hσx'
  show ρ σ • v = v
  by_contra hne
  have hmem : ρ σ • v ∈ D.support := hZ (ρ σ) hσπ
  have hfix' : (ρ σ)⁻¹ • x (ρ σ • v) = x (ρ σ • v) := by
    have := hσx' (ρ σ • v) hmem
    rwa [map_inv] at this
  apply hx (ρ σ • v) hne
  rw [SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hfix']

theorem good_fix_pic0 [HasPrincipalDivisors K F]
    (hfix : ∀ x : F, Good {σ : L ≃ₐ[ℚ] L | ρ σ • x = x}) (y : Pic0 K F) :
    Good {σ : L ≃ₐ[ℚ] L | ρ σ • y = y} := by
  classical
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective y
  have hgood : Good (⋂ v ∈ (D : Divisor K F).support, {σ : L ≃ₐ[ℚ] L | ρ σ • v = v}) :=
    Good.biInter_finset _ _ fun v _ => good_fix_place ρ hfix v
  refine hgood.mono fun σ hσ => ?_
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hσ
  have hD : ρ σ • (D : Divisor K F) = (D : Divisor K F) := by
    rw [SemilinearAut.divisor_smul_def]
    conv_rhs => rw [← Finsupp.mapDomain_id (v := (D : Divisor K F))]
    exact Finsupp.mapDomain_congr fun v hv => hσ v hv
  simp only [Set.mem_ofPred_eq]
  rw [SemilinearAut.pic0_smul_mk]
  congr 1
  exact Subtype.ext (by rw [SemilinearAut.coe_degZeroSMulHom]; exact hD)

end Places

theorem exists_fixingSubgroup_le_stabilizer [Algebra.IsAlgebraic ℚ L]
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) [HasPrincipalDivisors L (laurentBaseChange L F₀)]
    (y : Pic0 L (laurentBaseChange L F₀)) :
    ∃ E : IntermediateField ℚ L, FiniteDimensional ℚ E ∧
      ∀ σ : L ≃ₐ[ℚ] L, σ ∈ E.fixingSubgroup → σ • y = y := by
  obtain ⟨E, hE, hEs⟩ := good_fix_pic0 (arithmeticGalois F₀) (good_fix_elem F₀) y
  refine ⟨E, hE, fun σ hσ => ?_⟩
  rw [galois_smul_pic0_def]
  exact hEs hσ

open scoped MatrixGroups in

theorem T_mem_Gamma1 (M : ℕ) : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 M := by
  rw [CongruenceSubgroup.Gamma1_mem]
  simp [ModularGroup.T]

theorem exists_transcendental_finiteDimensional_x1FunctionFieldBar (M : ℕ) [NeZero M] :
    ∃ x : x1FunctionFieldBar M, Transcendental (AlgebraicClosure ℚ) x ∧
      FiniteDimensional
        (IntermediateField.adjoin (AlgebraicClosure ℚ) ({x} : Set (x1FunctionFieldBar M)))
        (x1FunctionFieldBar M) :=
  ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange
    (AlgebraicClosure ℚ) (CongruenceSubgroup.Gamma1 M) (T_mem_Gamma1 M)

theorem isCurveOver_x1FunctionFieldBar (M : ℕ) [NeZero M] :
    IsCurveOver (AlgebraicClosure ℚ) (x1FunctionFieldBar M) := by
  obtain ⟨x, hx, hfin⟩ := exists_transcendental_finiteDimensional_x1FunctionFieldBar M
  exact AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField hx hfin

theorem finite_torsion_JOne (M : ℕ) [NeZero M] (n : ℕ) (hn : n ≠ 0) :
    Finite {c : JOne M // n • c = 0} := by
  have := isCurveOver_x1FunctionFieldBar M
  exact AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero (AlgebraicClosure ℚ)
    (x1FunctionFieldBar M) (exists_transcendental_finiteDimensional_x1FunctionFieldBar M) n hn

theorem solution (M : ℕ) [NeZero M]
    (n : ℕ) (hn : 0 < n) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ L ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x ∈ L, σ x = x) →
        ∀ P : ModularCurve.JOne M, (n : ℤ) • P = 0 → σ • P = P := by

  have hfin : Finite {c : JOne M // n • c = 0} := finite_torsion_JOne M n hn.ne'

  have := isCurveOver_x1FunctionFieldBar M
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have hE : ∀ P : {c : JOne M // n • c = 0},
      ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ ∈ E.fixingSubgroup →
          σ • (P : JOne M) = P := fun P =>
    exists_fixingSubgroup_le_stabilizer (x1FunctionField M) (P : JOne M)
  choose E hEfin hEfix using hE

  have : ∀ P, FiniteDimensional ℚ (E P) := hEfin
  refine ⟨⨆ P, E P, IntermediateField.finiteDimensional_iSup_of_finite, fun σ hσ P hP => ?_⟩
  have hP' : n • P = 0 := by rwa [natCast_zsmul] at hP
  refine hEfix ⟨P, hP'⟩ σ ?_
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact fun x hx => hσ x (le_iSup E ⟨P, hP'⟩ hx)

theorem exists_finiteDimensional_smul_eq_self_of_torsion (M : ℕ) [NeZero M]
    (n : ℕ) (hn : 0 < n) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ L ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x ∈ L, σ x = x) →
        ∀ P : JOne M, (n : ℤ) • P = 0 → σ • P = P :=
  solution M n hn

end JOne

end ModularCurve
