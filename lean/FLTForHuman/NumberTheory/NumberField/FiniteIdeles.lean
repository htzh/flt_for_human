/-
  The unit idèles: the finite adèles that are integral at every finite place, together with
  their inverses.

  `unitIdeles R K` is the subgroup of `(FiniteAdeleRing R K)ˣ` whose every `v`-component and
  every `v`-component of the inverse lies in `v.adicCompletionIntegers K`; it is the finite
  half of the idèle group's "nowhere negative" part, and `mem_unitIdeles_iff` is the two
  conjuncts the norm estimates rewrite with.

  `finitePartUnits R K` is the projection of an idèle onto its finite part — the monoid
  homomorphism whose codomain is `(FiniteAdeleRing R K)ˣ`, hence the map whose fibres
  `unitIdeles` describes.

  Transcribed from the pin's `Definitions/Def_IsDedekindDomain_FiniteUnitIdeles.lean`
  (pinned `aa2d8b3`, the whole 30-line module: `unitIdeles` and `mem_unitIdeles_iff`) and
  the two declarations `finitePartUnits` (`:96`) and `infiniteUnitsComponent` (`:110`) of
  `Definitions/Def_NumberField_IdeleBox.lean`, at the pin's names and namespaces, together
  with the latter's `rfl` lemma `val_infiniteUnitsComponent` (its consumer is the Whittaker
  `diagOne` row, SET-AF29). The pin's `import Mathlib` is replaced by the two specific modules
  this file uses; the pin's `val_finitePartUnits` is still not carried (no consumer names it).

  spec-pin: Definitions/Def_IsDedekindDomain_FiniteUnitIdeles.lean
  spec-pin: Definitions/Def_NumberField_IdeleBox.lean
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

set_option autoImplicit false

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

def unitIdeles : Subgroup (FiniteAdeleRing R K)ˣ where
  carrier := {δ | (∀ v : HeightOneSpectrum R, (δ : FiniteAdeleRing R K) v ∈ v.adicCompletionIntegers K) ∧
    ∀ v : HeightOneSpectrum R, ((δ⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) v ∈ v.adicCompletionIntegers K}
  one_mem' := ⟨fun v => by rw [Units.val_one]; exact one_mem _,
              fun v => by rw [inv_one, Units.val_one]; exact one_mem _⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨fun v => by rw [Units.val_mul]; exact mul_mem (hx1 v) (hy1 v),
           fun v => by rw [mul_inv, Units.val_mul]; exact mul_mem (hx2 v) (hy2 v)⟩
  inv_mem' := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨hx2, fun v => by rw [inv_inv]; exact hx1 v⟩

variable {R K} in
theorem mem_unitIdeles_iff (δ : (FiniteAdeleRing R K)ˣ) :
    δ ∈ unitIdeles R K ↔
      (∀ v : HeightOneSpectrum R, (δ : FiniteAdeleRing R K) v ∈ v.adicCompletionIntegers K) ∧
        ∀ v : HeightOneSpectrum R,
          ((δ⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) v ∈ v.adicCompletionIntegers K :=
  Iff.rfl

end IsDedekindDomain.FiniteAdeleRing

namespace NumberField.AdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

noncomputable def finitePartUnits : (AdeleRing R K)ˣ →* (IsDedekindDomain.FiniteAdeleRing R K)ˣ :=
  Units.map (RingHom.snd (InfiniteAdeleRing K) (IsDedekindDomain.FiniteAdeleRing R K)).toMonoidHom

/-- The projection of an idèle onto its component at an infinite place `w`. -/
noncomputable def infiniteUnitsComponent (w : InfinitePlace K) : (AdeleRing R K)ˣ →* (w.Completion)ˣ :=
  Units.map ((Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) w).comp
    (RingHom.fst (InfiniteAdeleRing K) (IsDedekindDomain.FiniteAdeleRing R K))).toMonoidHom

noncomputable def finiteUnitsComponent (v : IsDedekindDomain.HeightOneSpectrum R) :
    (AdeleRing R K)ˣ →* (v.adicCompletion K)ˣ :=
  (Units.map (RestrictedProduct.evalRingHom
    (fun v : IsDedekindDomain.HeightOneSpectrum R => v.adicCompletion K) v).toMonoidHom).comp
    (finitePartUnits R K)

@[simp]
theorem val_finiteUnitsComponent (v : IsDedekindDomain.HeightOneSpectrum R) (x : (AdeleRing R K)ˣ) :
    ((finiteUnitsComponent R K v x : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      (x : AdeleRing R K).2 v :=
  rfl

@[simp]
theorem val_infiniteUnitsComponent (w : InfinitePlace K) (x : (AdeleRing R K)ˣ) :
    ((infiniteUnitsComponent R K w x : (w.Completion)ˣ) : w.Completion) = (x : AdeleRing R K).1 w :=
  rfl

end NumberField.AdeleRing
