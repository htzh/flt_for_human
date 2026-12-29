/-
  The Borel quotient of `SL₂(R)` and the coset bijections for `Γ₀(N)`.

  The Borel subgroup `borel R` is the upper-triangular subgroup of `SL₂(R)`; its
  quotient is canonically the projective line over `R` via the first column.
  For `R = ZMod N`, `Γ₀(N)` is the preimage of `borel (ZMod N)` under the
  reduction `SL₂(ℤ) → SL₂(ℤ/N)`, and surjectivity of that reduction turns the
  `Γ₀(N)`-coset space into the same projective line.  Both bijections are stated
  as explicit `Equiv`s, not just cardinality equalities.

  This module is part of the pure algebraic layer: it imports `SL2Lift` and
  `ProjectiveLine`, and imports nothing from `ModularCurve`.  The old
  `ModularCurve` namespace is kept alive by the compatibility wrappers in
  `ModularCurve/Defs/ProjectiveLine.lean` and `ModularCurve/Gamma0Index.lean`.
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic
public import FLTForHuman.Modular.Algebra.ProjectiveLine
public import FLTForHuman.Modular.Algebra.SL2Lift

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix CongruenceSubgroup Finset
open scoped MatrixGroups

namespace Modular.Algebra

section Borel

variable {R : Type*} [CommRing R]

/-- The Borel subgroup of `SL₂(R)`: the upper-triangular matrices, cut out by
`M 1 0 = 0`. -/
def borel (R : Type*) [CommRing R] : Subgroup (SpecialLinearGroup (Fin 2) R) where
  carrier := { M | M.1 1 0 = 0 }
  one_mem' := by
    show (1 : SpecialLinearGroup (Fin 2) R).1 1 0 = 0
    simp
  mul_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at *
    show (A * B).1 1 0 = 0
    rw [SpecialLinearGroup.coe_mul, (Matrix.two_mul_expl A.1 B.1).2.2.1, hA, hB]
    ring
  inv_mem' := by
    intro A hA
    simp only [Set.mem_ofPred_eq] at *
    show (A⁻¹).1 1 0 = 0
    rw [SpecialLinearGroup.SL2_inv_expl A]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero]
    exact hA

theorem mem_borel_iff {A : SpecialLinearGroup (Fin 2) R} : A ∈ borel R ↔ A.1 1 0 = 0 :=
  Iff.rfl

end Borel

section FirstColumn

variable {R : Type*} [CommRing R]

/-- The first column of a determinant-one matrix is a unimodular row. -/
theorem isUnimodularRow_firstCol (A : SpecialLinearGroup (Fin 2) R) :
    IsUnimodularRow (A.1 0 0) (A.1 1 0) := by
  refine ⟨A.1 1 1, -A.1 0 1, ?_⟩
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have h := A.2; rwa [Matrix.det_fin_two] at h
  linear_combination hdet

/-- The class in `ℙ¹(R)` of the first column of `A`. -/
def firstColumnClass (A : SpecialLinearGroup (Fin 2) R) : ProjectiveLine R :=
  ⟦⟨(A.1 0 0, A.1 1 0), isUnimodularRow_firstCol A⟩⟧

/-- Two elements of `SL₂(R)` have the same first-column class exactly when their
relative matrix lies in the Borel subgroup. -/
theorem firstColumnClass_eq_iff (A B : SpecialLinearGroup (Fin 2) R) :
    firstColumnClass A = firstColumnClass B ↔ A⁻¹ * B ∈ borel R := by
  constructor
  · intro hAB
    obtain ⟨u, h1, h2⟩ := Quotient.exact hAB
    have h1' : (u : R) * A.1 0 0 = B.1 0 0 := h1
    have h2' : (u : R) * A.1 1 0 = B.1 1 0 := h2
    show (A⁻¹ * B).1 1 0 = 0
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.SL2_inv_expl A,
      (Matrix.two_mul_expl _ B.1).2.2.1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← h1', ← h2']; ring
  · intro hAB
    have hB : B = A * (A⁻¹ * B) := (mul_inv_cancel_left A B).symm
    have hC10 : (A⁻¹ * B).1 1 0 = 0 := hAB
    have hCdet : (A⁻¹ * B).1 0 0 * (A⁻¹ * B).1 1 1 = 1 := by
      have h := (A⁻¹ * B).2; rw [Matrix.det_fin_two, hC10] at h; linear_combination h
    have hB00 : B.1 0 0 = A.1 0 0 * (A⁻¹ * B).1 0 0 + A.1 0 1 * (A⁻¹ * B).1 1 0 := by
      conv_lhs => rw [hB, SpecialLinearGroup.coe_mul]
      exact (Matrix.two_mul_expl A.1 (A⁻¹ * B).1).1
    have hB10 : B.1 1 0 = A.1 1 0 * (A⁻¹ * B).1 0 0 + A.1 1 1 * (A⁻¹ * B).1 1 0 := by
      conv_lhs => rw [hB, SpecialLinearGroup.coe_mul]
      exact (Matrix.two_mul_expl A.1 (A⁻¹ * B).1).2.2.1
    refine Quotient.sound ⟨⟨(A⁻¹ * B).1 0 0, (A⁻¹ * B).1 1 1, hCdet,
      (mul_comm _ _).trans hCdet⟩, ?_, ?_⟩
    · show (A⁻¹ * B).1 0 0 * A.1 0 0 = B.1 0 0; rw [hB00, hC10]; ring
    · show (A⁻¹ * B).1 0 0 * A.1 1 0 = B.1 1 0; rw [hB10, hC10]; ring

/-- `SL₂(R) ⧸ borel R` is canonically in bijection with `ℙ¹(R)` via the first
column. -/
noncomputable def borelQuotientEquivProjectiveLine (R : Type*) [CommRing R] :
    (SpecialLinearGroup (Fin 2) R ⧸ borel R) ≃ ProjectiveLine R := by
  let f : (SpecialLinearGroup (Fin 2) R ⧸ borel R) → ProjectiveLine R :=
    fun q => Quotient.liftOn' q firstColumnClass (by
      intro A B hAB
      rw [QuotientGroup.leftRel_apply] at hAB
      exact (firstColumnClass_eq_iff A B).mpr hAB)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q q'
    refine Quotient.inductionOn₂' q q' ?_
    intro A B hAB
    have hAB' : firstColumnClass A = firstColumnClass B := hAB
    exact (QuotientGroup.eq).mpr ((firstColumnClass_eq_iff A B).mp hAB')
  · intro q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    obtain ⟨x, y, hxy⟩ := v.2
    refine ⟨QuotientGroup.mk ⟨!![v.1.1, -y; v.1.2, x], by
      rw [Matrix.det_fin_two_of]; linear_combination hxy⟩, ?_⟩
    show firstColumnClass _ = ⟦v⟧
    refine Quotient.sound ⟨1, ?_, ?_⟩
    · show (1 : R) * !![v.1.1, -y; v.1.2, x] 0 0 = v.1.1; simp
    · show (1 : R) * !![v.1.1, -y; v.1.2, x] 1 0 = v.1.2; simp

@[simp]
theorem borelQuotientEquivProjectiveLine_mk (R : Type*) [CommRing R]
    (A : SpecialLinearGroup (Fin 2) R) :
    borelQuotientEquivProjectiveLine R (QuotientGroup.mk A) = firstColumnClass A :=
  rfl

end FirstColumn

section QuotientComap

/-- If `f : G →* H` is surjective, a quotient of `G` by the preimage of a
subgroup of `H` is the corresponding quotient of `H`.  This is the explicit
`Equiv` form of `Subgroup.index_comap_of_surjective`. -/
noncomputable def quotientComapEquiv {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (K : Subgroup H) :
    (G ⧸ K.comap f) ≃ (H ⧸ K) := by
  have key : ∀ x y : G,
      QuotientGroup.leftRel (K.comap f) x y ↔ QuotientGroup.leftRel K (f x) (f y) := by
    intro x y
    simp only [QuotientGroup.leftRel_apply]
    exact iff_of_eq (congr_arg (· ∈ K) (by rw [f.map_mul, f.map_inv]))
  refine Equiv.ofBijective (Quotient.map' f fun x y => (key x y).mp) ⟨?_, ?_⟩
  · simp_rw [← Quotient.eq''] at key
    refine Quotient.ind' fun x => ?_
    refine Quotient.ind' fun y => ?_
    exact (key x y).mpr
  · refine Quotient.ind' fun x => ?_
    obtain ⟨y, hy⟩ := hf x
    exact ⟨y, (Quotient.map'_mk'' f _ y).trans (congr_arg Quotient.mk'' hy)⟩

end QuotientComap

section Gamma0

/-- `Γ₀(N)` is the preimage of the Borel subgroup of `SL₂(ℤ/N)` under the
reduction map `SL₂(ℤ) → SL₂(ℤ/N)`. -/
theorem Gamma0_eq_comap_borel (N : ℕ) :
    Gamma0 N = (borel (ZMod N)).comap
      (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))) := by
  ext A
  rw [Gamma0_mem, Subgroup.mem_comap, mem_borel_iff]
  constructor
  · intro hA
    show (Int.castRingHom (ZMod N)).mapMatrix A.1 1 0 = 0; simpa using hA
  · intro hA
    have hA' : (Int.castRingHom (ZMod N)).mapMatrix A.1 1 0 = 0 := hA; simpa using hA'

/-- `SL₂(ℤ) ⧸ Γ₀(N) ≃ ℙ¹(ℤ/N)`, as an explicit bijection obtained by combining
the comap quotient, the Borel quotient, and surjectivity of `SL₂(ℤ) → SL₂(ℤ/N)`. -/
noncomputable def gamma0QuotientEquivProjectiveLine (N : ℕ) [NeZero N] :
    (SpecialLinearGroup (Fin 2) ℤ ⧸ Gamma0 N) ≃ ProjectiveLine (ZMod N) :=
  (Subgroup.quotientEquivOfEq (Gamma0_eq_comap_borel N)).trans
    ((quotientComapEquiv
      (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N)))
      (sl2_surj N) (borel (ZMod N))).trans
      (borelQuotientEquivProjectiveLine (ZMod N)))

end Gamma0

section Action

variable {R : Type*} [CommRing R]

/-- The first-column equivalence is equivariant for the left `SL₂(R)`-actions. -/
@[simp]
lemma borelQuotientEquivProjectiveLine_smul (R : Type*) [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R)
    (q : Matrix.SpecialLinearGroup (Fin 2) R ⧸ borel R) :
    borelQuotientEquivProjectiveLine R (g • q) =
      g • borelQuotientEquivProjectiveLine R q := by
  refine Quotient.inductionOn' q ?_
  intro A
  simp only [MulAction.Quotient.smul_mk, borelQuotientEquivProjectiveLine_mk, firstColumnClass,
    ProjectiveLine.smul_mk]
  apply Quotient.sound
  refine ⟨1, ?_, ?_⟩ <;> dsimp [UnimodularRow.smul]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `SL₂(R)` acts pretransitively on `ProjectiveLine R`. -/
instance instIsPretransitiveProjectiveLine (R : Type*) [CommRing R] :
    MulAction.IsPretransitive (Matrix.SpecialLinearGroup (Fin 2) R) (ProjectiveLine R) where
  exists_smul_eq x y := by
    let e := borelQuotientEquivProjectiveLine R
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Matrix.SpecialLinearGroup (Fin 2) R)
      (e.symm x) (e.symm y)
    refine ⟨g, ?_⟩
    have h := congrArg e hg
    simpa [e] using h

/-- The stabilizer of the point `⟦1⟧ ∈ ℙ¹(R)` is the Borel subgroup. -/
theorem stabilizer_pointInf (R : Type*) [CommRing R] :
    MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) R)
      (firstColumnClass (1 : Matrix.SpecialLinearGroup (Fin 2) R)) = borel R := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  have hsmul : g • firstColumnClass (1 : Matrix.SpecialLinearGroup (Fin 2) R) =
      firstColumnClass g := by
    have h1 : firstColumnClass (1 : Matrix.SpecialLinearGroup (Fin 2) R) =
        borelQuotientEquivProjectiveLine R
          (QuotientGroup.mk (1 : Matrix.SpecialLinearGroup (Fin 2) R)) := by
      rw [borelQuotientEquivProjectiveLine_mk]
    rw [h1, ← borelQuotientEquivProjectiveLine_smul,
      ← borelQuotientEquivProjectiveLine_mk R g]
    congr 1
    rw [MulAction.Quotient.smul_mk]
    simp [smul_eq_mul]
  rw [hsmul, firstColumnClass_eq_iff]
  constructor
  · intro h
    simpa using (borel R).inv_mem h
  · intro h
    simpa using (borel R).inv_mem h

end Action

section Gamma0Action

/-- The `SL₂(ℤ)`-action on `ℙ¹(ℤ/N)` obtained by composing with reduction modulo `N`. -/
instance instMulActionSL2IntProjectiveLine (N : ℕ) :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) (ProjectiveLine (ZMod N)) :=
  MulAction.compHom (ProjectiveLine (ZMod N))
    (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N)))

lemma quotientEquivOfEq_smul {G : Type*} [Group G] {H K : Subgroup G} (h : H = K)
    (g : G) (q : G ⧸ H) :
    Subgroup.quotientEquivOfEq h (g • q) =
      g • Subgroup.quotientEquivOfEq h q := by
  refine Quotient.inductionOn' q ?_
  intro x
  simp [Subgroup.quotientEquivOfEq_mk, MulAction.Quotient.smul_mk]

lemma quotientComapEquiv_smul {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (K : Subgroup H)
    (g : G) (q : G ⧸ K.comap f) :
    quotientComapEquiv f hf K (g • q) = f g • quotientComapEquiv f hf K q := by
  refine Quotient.inductionOn' q ?_
  intro x
  change QuotientGroup.mk (f (g * x)) = f g • QuotientGroup.mk (f x)
  rw [MulAction.Quotient.smul_mk]
  simp [smul_eq_mul, map_mul]

/-- The `Γ₀(N)`-quotient equivalence is equivariant for the induced `SL₂(ℤ)`-actions. -/
@[simp]
lemma gamma0QuotientEquivProjectiveLine_smul (N : ℕ) [NeZero N]
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (q : Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ Gamma0 N) :
    gamma0QuotientEquivProjectiveLine N (γ • q) =
      γ • gamma0QuotientEquivProjectiveLine N q := by
  simp only [gamma0QuotientEquivProjectiveLine, Equiv.trans_apply]
  rw [quotientEquivOfEq_smul, quotientComapEquiv_smul,
    borelQuotientEquivProjectiveLine_smul]
  simp [MulAction.compHom_smul_def]

/-- The reduction-induced `SL₂(ℤ)`-action on `ℙ¹(ℤ/N)` is pretransitive. -/
instance instIsPretransitiveSL2IntProjectiveLine (N : ℕ) [NeZero N] :
    MulAction.IsPretransitive (Matrix.SpecialLinearGroup (Fin 2) ℤ) (ProjectiveLine (ZMod N)) := by
  let : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) (ProjectiveLine (ZMod N)) :=
    instMulActionSL2IntProjectiveLine N
  exact MulAction.isPretransitive_compHom
    (f := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N)))
    (sl2_surj N)

/-- The stabilizer in `SL₂(ℤ)` of `⟦1⟧ ∈ ℙ¹(ℤ/N)` is `Γ₀(N)`. -/
@[simp]
theorem stabilizer_pointInf_int (N : ℕ) [NeZero N] :
    MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℤ)
      (firstColumnClass (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod N))) =
      CongruenceSubgroup.Gamma0 N := by
  ext γ
  rw [MulAction.mem_stabilizer_iff]
  change (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N)) γ) •
      firstColumnClass (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) =
      firstColumnClass (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) ↔
    γ ∈ CongruenceSubgroup.Gamma0 N
  rw [← MulAction.mem_stabilizer_iff, stabilizer_pointInf (ZMod N),
    Gamma0_eq_comap_borel N, Subgroup.mem_comap]

end Gamma0Action

end Modular.Algebra
