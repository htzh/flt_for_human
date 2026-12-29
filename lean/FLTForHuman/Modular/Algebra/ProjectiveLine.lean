/-
  The projective line over a commutative ring, isolated in the algebraic layer.

  This is the pure ring/matrix part of the `Γ₀(N)`-coset and Dedekind-ψ story:
  `IsUnimodularRow`, `UnimodularRow`, `ProjectiveLine`, its functorial action,
  the product-ring splitting, and the Chinese-remainder splitting for `ZMod`.
  It contains no number theory (in particular no `Nat.totient` or `dedekindPsi`)
  and imports nothing from `ModularCurve`, so it can be iterated on without
  rebuilding the geometric/function-field tree.

  The declarations are moved from `ModularCurve/Defs/ProjectiveLine.lean` (the
  FLT pin's `Definitions/Def_ModularCurve_ProjectiveLine.lean`) and are
  re-exported there under the historical `ModularCurve` names.  The new module
  additionally records the functoriality (`map_id`, `map_comp`), the ring
  equivalence action (`ProjectiveLine.congr`), and the product/CRT splittings.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

set_option autoImplicit false

namespace Modular.Algebra

section ProjectiveLine

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- A row `(a, c)` is unimodular if it generates the unit ideal: there are
`x`, `y` with `x * a + y * c = 1`. -/
def IsUnimodularRow (a c : R) : Prop :=
  ∃ x y : R, x * a + y * c = 1

theorem isUnimodularRow_one_left (t : R) : IsUnimodularRow (1 : R) t :=
  ⟨1, 0, by simp⟩

theorem isUnimodularRow_one_right (m : R) : IsUnimodularRow m (1 : R) :=
  ⟨0, 1, by simp⟩

theorem IsUnimodularRow.map (f : R →+* S) {a c : R} (h : IsUnimodularRow a c) :
    IsUnimodularRow (f a) (f c) := by
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨f x, f y, by rw [← map_mul, ← map_mul, ← map_add, hxy, map_one]⟩

/-- A unimodular row, as a pair together with its unimodularity proof. -/
abbrev UnimodularRow (R : Type*) [CommRing R] := { v : R × R // IsUnimodularRow v.1 v.2 }

instance unimodularRowSetoid (R : Type*) [CommRing R] : Setoid (UnimodularRow R) where
  r v w := ∃ u : Rˣ, (u : R) * v.1.1 = w.1.1 ∧ (u : R) * v.1.2 = w.1.2
  iseqv := by
    refine ⟨fun v => ⟨1, by simp, by simp⟩, ?_, ?_⟩
    · rintro v w ⟨u, h1, h2⟩
      exact ⟨u⁻¹, by rw [← h1, Units.inv_mul_cancel_left],
        by rw [← h2, Units.inv_mul_cancel_left]⟩
    · rintro v w z ⟨u, h1, h2⟩ ⟨u', h1', h2'⟩
      exact ⟨u' * u, by rw [Units.val_mul, mul_assoc, h1, h1'],
        by rw [Units.val_mul, mul_assoc, h2, h2']⟩

/-- The projective line over `R`: unimodular rows modulo scaling by a unit. -/
abbrev ProjectiveLine (R : Type*) [CommRing R] : Type _ :=
  Quotient (unimodularRowSetoid R)

instance instFiniteProjectiveLine [Finite R] : Finite (ProjectiveLine R) :=
  Quotient.finite _

/-- A ring homomorphism acts on the projective line, row entrywise. -/
def ProjectiveLine.map (f : R →+* S) : ProjectiveLine R → ProjectiveLine S :=
  Quotient.lift (fun v => (⟦⟨(f v.1.1, f v.1.2), v.2.map f⟩⟧ : ProjectiveLine S)) <| by
    rintro v w ⟨u, h1, h2⟩
    refine Quotient.sound ⟨⟨f u, f ↑u⁻¹, ?_, ?_⟩, ?_, ?_⟩
    · rw [← map_mul, Units.mul_inv, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
    · show f ↑u * f v.1.1 = f w.1.1
      rw [← map_mul, h1]
    · show f ↑u * f v.1.2 = f w.1.2
      rw [← map_mul, h2]

@[simp]
theorem ProjectiveLine.map_mk (f : R →+* S) (v : UnimodularRow R) :
    ProjectiveLine.map f ⟦v⟧ = ⟦⟨(f v.1.1, f v.1.2), v.2.map f⟩⟧ :=
  rfl

@[simp]
theorem ProjectiveLine.map_id (R : Type*) [CommRing R] :
    ProjectiveLine.map (RingHom.id R) = id := by
  funext q
  refine Quotient.inductionOn q ?_
  intro v
  apply Quotient.sound
  exact ⟨1, by simp, by simp⟩

theorem ProjectiveLine.map_comp (f : S →+* T) (g : R →+* S) :
    ProjectiveLine.map (f.comp g) = ProjectiveLine.map f ∘ ProjectiveLine.map g := by
  funext q
  refine Quotient.inductionOn q ?_
  intro v
  apply Quotient.sound
  exact ⟨1, by simp, by simp⟩

/-- A ring equivalence acts on the projective line; this is how a transport along
`ZMod.chineseRemainder` is packaged. -/
def ProjectiveLine.congr (e : R ≃+* S) : ProjectiveLine R ≃ ProjectiveLine S where
  toFun := ProjectiveLine.map e.toRingHom
  invFun := ProjectiveLine.map e.symm.toRingHom
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro v
    apply Quotient.sound
    exact ⟨1, by simp, by simp⟩
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro v
    apply Quotient.sound
    exact ⟨1, by simp, by simp⟩

/-- The projective line over a product ring splits as the product of the two
projective lines.  This is the general algebraic form of the Chinese-remainder
splitting, with no `ZMod` or `Nat.Coprime` input. -/
def projectiveLineProdEquiv (R S : Type*) [CommRing R] [CommRing S] :
    ProjectiveLine (R × S) ≃ ProjectiveLine R × ProjectiveLine S where
  toFun q := (ProjectiveLine.map (RingHom.fst R S) q, ProjectiveLine.map (RingHom.snd R S) q)
  invFun p := Quotient.liftOn₂ p.1 p.2
    (fun a b => ⟦⟨((a.1.1, b.1.1), (a.1.2, b.1.2)), by
      obtain ⟨xa, ya, hxy⟩ := a.2
      obtain ⟨xb, yb, hzw⟩ := b.2
      exact ⟨(xa, xb), (ya, yb), Prod.ext hxy hzw⟩⟩⟧)
    (by
      rintro a₁ a₂ b₁ b₂ ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩
      exact Quotient.sound ⟨Units.mkOfMulEqOne (u.1, v.1) (u.2, v.2)
        (Prod.ext u.mul_inv v.mul_inv), Prod.ext hu1 hv1, Prod.ext hu2 hv2⟩)
  left_inv q := by
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    rfl
  right_inv := by
    rintro ⟨p₁, p₂⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep p₂
    rfl

/-- The Chinese-remainder splitting of the projective line over `ℤ/MN` for
coprime `M`, `N`. -/
def projectiveLineZModMulEquiv (M N : ℕ) (h : M.Coprime N) :
    ProjectiveLine (ZMod (M * N)) ≃ ProjectiveLine (ZMod M) × ProjectiveLine (ZMod N) :=
  (ProjectiveLine.congr (ZMod.chineseRemainder h)).trans
    (projectiveLineProdEquiv (ZMod M) (ZMod N))

section Action

variable {R : Type*} [CommRing R]

/-- Left multiplication by `g ∈ SL₂(R)` preserves unimodularity of a pair `(x, y)`. -/
lemma isUnimodularRow_mulVec (g : Matrix.SpecialLinearGroup (Fin 2) R) {x y : R}
    (h : IsUnimodularRow x y) :
    IsUnimodularRow (g.1 0 0 * x + g.1 0 1 * y) (g.1 1 0 * x + g.1 1 1 * y) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a * g.1 1 1 - b * g.1 1 0, -a * g.1 0 1 + b * g.1 0 0, ?_⟩
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at hdet
  calc
    (a * g.1 1 1 - b * g.1 1 0) * (g.1 0 0 * x + g.1 0 1 * y) +
        (-a * g.1 0 1 + b * g.1 0 0) * (g.1 1 0 * x + g.1 1 1 * y)
      = (a * x + b * y) * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by ring
    _ = 1 * 1 := by rw [hab, hdet]
    _ = 1 := one_mul 1

/-- Left multiplication by `g ∈ SL₂(R)` on a unimodular row. -/
def UnimodularRow.smul (g : Matrix.SpecialLinearGroup (Fin 2) R)
    (v : UnimodularRow R) : UnimodularRow R :=
  ⟨(g.1 0 0 * v.1.1 + g.1 0 1 * v.1.2,
      g.1 1 0 * v.1.1 + g.1 1 1 * v.1.2),
    isUnimodularRow_mulVec g v.2⟩

/-- The left `SL₂(R)`-action on `ProjectiveLine R`, induced from matrix-vector
multiplication on unimodular pairs. -/
instance instMulActionProjectiveLine :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) R) (ProjectiveLine R) where
  smul g := Quotient.lift (fun v => ⟦UnimodularRow.smul g v⟧) fun v₁ v₂ ⟨u, hu1, hu2⟩ => by
    apply Quotient.sound
    refine ⟨u, ?_, ?_⟩
    · dsimp [UnimodularRow.smul]
      calc
        (u : R) * (g.1 0 0 * v₁.1.1 + g.1 0 1 * v₁.1.2)
            = g.1 0 0 * ((u : R) * v₁.1.1) + g.1 0 1 * ((u : R) * v₁.1.2) := by ring
        _ = g.1 0 0 * v₂.1.1 + g.1 0 1 * v₂.1.2 := by rw [hu1, hu2]
    · dsimp [UnimodularRow.smul]
      calc
        (u : R) * (g.1 1 0 * v₁.1.1 + g.1 1 1 * v₁.1.2)
            = g.1 1 0 * ((u : R) * v₁.1.1) + g.1 1 1 * ((u : R) * v₁.1.2) := by ring
        _ = g.1 1 0 * v₂.1.1 + g.1 1 1 * v₂.1.2 := by rw [hu1, hu2]
  one_smul q := Quotient.inductionOn q fun v => by
    apply Quotient.sound
    refine ⟨1, ?_, ?_⟩ <;> simp [UnimodularRow.smul]
  mul_smul g h q := Quotient.inductionOn q fun v => by
    apply Quotient.sound
    refine ⟨1, ?_, ?_⟩
    · dsimp [UnimodularRow.smul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · dsimp [UnimodularRow.smul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      ring

@[simp]
lemma ProjectiveLine.smul_mk (g : Matrix.SpecialLinearGroup (Fin 2) R)
    (v : UnimodularRow R) :
    g • (⟦v⟧ : ProjectiveLine R) = ⟦UnimodularRow.smul g v⟧ := rfl

/-- Ring maps are equivariant for the `SL₂`-action on projective lines. -/
@[simp]
lemma ProjectiveLine.map_smul {S : Type*} [CommRing S] (f : R →+* S)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (q : ProjectiveLine R) :
    ProjectiveLine.map f (g • q) =
      (Matrix.SpecialLinearGroup.map f g) • ProjectiveLine.map f q := by
  refine Quotient.inductionOn q ?_
  intro v
  apply Quotient.sound
  refine ⟨1, ?_, ?_⟩ <;> dsimp [UnimodularRow.smul]
  · simp [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
  · simp [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]

end Action

end ProjectiveLine

end Modular.Algebra
