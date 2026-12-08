/-
  The arithmetic Galois action on `J_H` and the reduction modulo `ℓ`.

  Fix the level `M`, a diamond type `H ≤ (ℤ/M)ˣ`, a prime `ℓ ∤ M`, a valuation subring
  `A ⊆ ℚ̄` over `ℓ`, and the reduction inputs `ReductionInputsQExpModL A (GammaH M H)`. The
  reduction map `reductionQExpModL A (GammaH M H) : J_H(M) → Pic⁰(F̄_k)` of the Jacobian at the
  Gauss place `q = 0` commutes with the Galois action on the source in the two ways the
  Serre–Tate argument needs:

  * a Frobenius `σ` at `A` for `ℓ` (an element of the decomposition group acting as `x ↦ x ^ ℓ` on
    the residue field) carries the reduced class of `σ • z` to the geometric Frobenius pull-back of
    the reduced class of `z` — the degree-`ℓ` push-forward `qExpFrobeniusPushforwardModL` attached to
    the inclusion `Frob(F̄) ⊆ F̄`;
  * a `τ` in the inertia subgroup of `A` over `ℚ` carries the reduced class of `τ • z` to the
    reduced class of `z`.

  Both reductions are computed by the same device: on divisors, the reduction of the place map takes
  a principal divisor to a principal divisor, and a divisor of degree zero whose place map is
  constant is zero (`Finsupp.mapDomain` of a constant map applied to a degree-zero divisor). The
  Frobenius clause additionally identifies the induced map on places with the geometric Frobenius
  `qExpFrobeniusPlaceModL`, and the inertia clause with the identity.

  FLT sources, pinned `aa2d8b3`:
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt.lean> and
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn.lean>

  Both pin `S_` files are transcribed whole, at the pin's last names: the shared prelude the two
  files duplicate (`FL`, `coeffMap_subtype_coeffMap`, `mapDomain_eq_zero_of_const`, with
  `coeffMap_intSeriesC`, `coeffMap_qExpand'`, `coeffMap_mem_qExpFunctionFieldC`, `coeffRingAut`,
  `coeffSemilinearAut` and the two `coe_*` lemmas) is written **once**, and each pin's general-`Γ`
  `main` sits in its own subject namespace, `JHGalois.Frobenius` and `JHGalois.Inertia`. The two
  headlines are the pins' `solution`s under the `Theorems/` wrappers' names and statements, not
  restated, and the pin's generated pipeline labels do not travel.

  One pin row is not restated: `deg_restrictAlong_mul_inertiaDegAlong` *is*
  `AlgebraicCurve.Place.deg_restrictAlong_mul_inertiaDegAlong`
  (`WeierstrassCurve/Isogeny/ConditionalCurrency.lean`), reached by importing that module — one home.
  The pin's 3.2 M-heartbeat site is not a heartbeat budget here: the expensive step is the
  elimination of `QExpFrobeniusInputsModL`, whose fields carry `letI := algebraAlong` instance
  arguments, so every unfolding re-checks those types; it is carved into the `private theorem
  main_step` so that it gets its own elaboration budget, and the pin's goal-scanning `set … with`
  became `let …`. No `set_option` is transcribed and none is needed: `haveI`/`letI` became
  `have`/`let`, and the two hypotheses of the frozen Frobenius headline that its proof does not use
  are referenced by `have _ := hℓM` / `have _ := hA` without touching the frozen text.

  spec-pin: Theorems/Thm_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt.lean
  spec-pin: P2M/Sol/S_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt.lean
  spec-pin: Theorems/Thm_ModularCurve_reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn.lean
  spec-pin: P2M/Sol/S_ModularCurve_reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn.lean
-/
import FLTForHuman.ModularCurve.Reduction.QExpModL
import FLTForHuman.ModularCurve.ConstantReductionQExp
import FLTForHuman.ModularCurve.Frobenius.Defs
import FLTForHuman.ModularCurve.Frobenius.QExpModL
import FLTForHuman.ModularCurve.Defs.QExpReductionModL
import FLTForHuman.ModularCurve.Defs.QExpValuationReduction
import FLTForHuman.ModularCurve.XH.FunctionField
import FLTForHuman.ModularCurve.XH.HeckeInputs
import FLTForHuman.AlgebraicCurve.IsCurveOver.Transcendental
import FLTForHuman.AlgebraicCurve.Pic0.DivisibilityGeneral
import FLTForHuman.WeierstrassCurve.Isogeny.ConditionalCurrency

set_option autoImplicit false

noncomputable section

open scoped Classical MatrixGroups Pointwise

open AlgebraicCurve IntermediateField HahnSeries

namespace ModularCurve

/-! ## The coefficient transport of the function field

The pin's `Coeff` block: `coeffMap` against the integral `q`-expansions (`intSeriesC`), the induced
automorphism `coeffRingAut` of the `q`-expansion function field and its semilinear form
`coeffSemilinearAut`, and the two computation lemmas the Frobenius comparison uses. -/

section Coeff

variable {R S : Type*} [Field R] [Field S]

/-- `coeffMap` commutes with the integral `q`-expansion `intSeriesC` — the two are both
"coefficients cast from `ℤ`". -/
theorem coeffMap_intSeriesC (g : R →+* S) (p : PowerSeries ℤ) :
    coeffMap g (intSeriesC R p) = intSeriesC S p := by
  ext k
  rw [coeffMap_coeff]
  rcases lt_or_ge k 0 with hk | hk
  · rw [intSeriesC, intSeriesC, ofPowerSeries_coeff_of_neg _ hk, ofPowerSeries_coeff_of_neg _ hk,
      map_zero]
  · lift k to ℕ using hk with k
    rw [intSeriesC, intSeriesC, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast,
      eq_intCast, map_intCast]

/-- `coeffMap` commutes with the `q`-substitution (the pin's `coeffMap_qExpand'`; its own
`P2M/Sol` copy, which is the already-public `coeffMap_qExpand`, up to binder spelling). -/
theorem coeffMap_qExpand' {R' S' : Type*} [CommRing R'] [CommRing S'] (g : R' →+* S') (n : ℕ)
    [NeZero n] (x : LaurentSeries R') : coeffMap g (qExpand R' n x) = qExpand S' n (coeffMap g x) :=
  coeffMap_qExpand g n x

variable (K : Type*) [Field K] (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))

/-- A coefficient automorphism of `K` preserving the function field: the `q`-expansion function
field is generated by `intFormRatiosC`, whose elements are ratios of `intSeriesC`, and
`coeffMap` acts on those by `coeffMap_intSeriesC`. -/
theorem coeffMap_mem_qExpFunctionFieldC (g : K →+* K) {x : LaurentSeries K}
    (hx : x ∈ qExpFunctionFieldC K Γ) : coeffMap g x ∈ qExpFunctionFieldC K Γ := by
  have hx' : x ∈ (qExpFunctionFieldC K Γ).toSubfield := hx
  rw [qExpFunctionFieldC, adjoin_toSubfield] at hx'
  have key : (Subfield.closure (Set.range (algebraMap K (LaurentSeries K)) ∪ intFormRatiosC K Γ)).map
      (coeffMap g) ≤ (qExpFunctionFieldC K Γ).toSubfield := by
    rw [RingHom.map_field_closure, Subfield.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with ⟨c, rfl⟩ | ⟨k, f, g', pf, pg, hf, hg, hg0, rfl⟩
    · rw [coeffMap_algebraMap]
      exact (qExpFunctionFieldC K Γ).algebraMap_mem _
    · change coeffMap g (intSeriesC K pf / intSeriesC K pg) ∈ qExpFunctionFieldC K Γ
      rw [map_div₀, coeffMap_intSeriesC, coeffMap_intSeriesC]
      exact div_mem_qExpFunctionFieldC f g' hf hg hg0
  exact key ⟨x, hx', rfl⟩

/-- The ring automorphism of the `q`-expansion function field induced by a ring automorphism of the
coefficient field. -/
def coeffRingAut (e : K ≃+* K) : (qExpFunctionFieldC K Γ) ≃+* (qExpFunctionFieldC K Γ) where
  toFun x := ⟨coeffMap (e : K →+* K) x, coeffMap_mem_qExpFunctionFieldC K Γ _ x.2⟩
  invFun x := ⟨coeffMap (e.symm : K →+* K) x, coeffMap_mem_qExpFunctionFieldC K Γ _ x.2⟩
  left_inv x := Subtype.ext <| by
    show coeffMap (e.symm : K →+* K) (coeffMap (e : K →+* K) (x : LaurentSeries K)) = x
    rw [coeffMap_coeffMap, coeffMap_congr (g := RingHom.id K) (RingHom.ext fun a => e.symm_apply_apply a),
      coeffMap_id]
  right_inv x := Subtype.ext <| by
    show coeffMap (e : K →+* K) (coeffMap (e.symm : K →+* K) (x : LaurentSeries K)) = x
    rw [coeffMap_coeffMap, coeffMap_congr (g := RingHom.id K) (RingHom.ext fun a => e.apply_symm_apply a),
      coeffMap_id]
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_add' x y := Subtype.ext (map_add _ _ _)

/-- The semilinear version of `coeffRingAut`: the same automorphism, with the base action of `e` on
`K` recorded. -/
def coeffSemilinearAut (e : K ≃+* K) : SemilinearAut K (qExpFunctionFieldC K Γ) :=
  ⟨(coeffRingAut K Γ e, e), fun a => Subtype.ext <| by
    show coeffMap (e : K →+* K) (algebraMap K (LaurentSeries K) a) = algebraMap K (LaurentSeries K) (e a)
    exact coeffMap_algebraMap _ a⟩

@[simp]
theorem coe_coeffSemilinearAut_smul (e : K ≃+* K) (x : qExpFunctionFieldC K Γ) :
    ((coeffSemilinearAut K Γ e • x : qExpFunctionFieldC K Γ) : LaurentSeries K) = coeffMap (e : K →+* K) x :=
  rfl

theorem coe_toRingAut_coeffSemilinearAut_symm (e : K ≃+* K) (x : qExpFunctionFieldC K Γ) :
    (((SemilinearAut.toRingAut (coeffSemilinearAut K Γ e)).symm x : qExpFunctionFieldC K Γ) : LaurentSeries K) =
      coeffMap (e.symm : K →+* K) x :=
  rfl

end Coeff

/-! ## The arithmetic Frobenius of the function field

`arithFrob` is `coeffSemilinearAut` of the Frobenius automorphism of a perfect coefficient field;
`qExpFrobeniusModL` is its inverse followed by the `ℓ`-power map, which is how the pin identifies
the induced map on places with the geometric Frobenius. -/

section Frobenius

variable (K : Type*) [Field K] (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
variable (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] [PerfectRing K ℓ]

/-- The arithmetic Frobenius `x ↦ x ^ ℓ` of the coefficient field, acting semilinearly on the
`q`-expansion function field. -/
def arithFrob : SemilinearAut K (qExpFunctionFieldC K Γ) :=
  coeffSemilinearAut K Γ (frobeniusEquiv K ℓ)

/-- `qExpFrobeniusModL` is the inverse arithmetic Frobenius followed by the `ℓ`-power map: the
`q ↦ q ^ ℓ` substitution of `qExpFrobeniusModL` is the arithmetic Frobenius of the coefficients
composed with `x ↦ x ^ ℓ`. -/
theorem qExpFrobeniusModL_eq_inv_smul_pow (x : qExpFunctionFieldC K Γ) :
    qExpFrobeniusModL K Γ ℓ x = ((arithFrob K Γ ℓ)⁻¹ • x) ^ ℓ := by
  apply Subtype.ext
  rw [coe_qExpFrobeniusModL, SubmonoidClass.coe_pow, arithFrob, SemilinearAut.inv_smul_def,
    coe_toRingAut_coeffSemilinearAut_symm, pow_char_eq_coeffMap_frobenius_qExpand ℓ,
    ← coeffMap_qExpand', coeffMap_coeffMap,
    coeffMap_congr (g := RingHom.id K) (RingHom.ext fun a => ?_), coeffMap_id]
  show frobenius K ℓ ((frobeniusEquiv K ℓ).symm a) = a
  exact frobenius_apply_frobeniusEquiv_symm K ℓ a

/-- The place map induced by `qExpFrobeniusModL` is the arithmetic Frobenius acting on places. -/
theorem qExpFrobeniusPlaceModL_eq_smul (Q : Place K (qExpFunctionFieldC K Γ)) :
    qExpFrobeniusPlaceModL K Γ ℓ Q = arithFrob K Γ ℓ • Q := by
  apply Place.ext
  ext x
  rw [mem_qExpFrobeniusPlaceModL_iff, SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, qExpFrobeniusModL_eq_inv_smul_pow,
    ← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, Valuation.map_pow,
    pow_le_one_iff (Fact.out : ℓ.Prime).ne_zero]

theorem pushforward_single_of_deg_eq_one (Q : Place K (qExpFunctionFieldC K Γ)) (hQ : Q.deg = 1) (n : ℤ) :
    qExpFrobeniusDivPushforwardModL K Γ ℓ (Finsupp.single Q n) = Finsupp.single (arithFrob K Γ ℓ • Q) n := by
  rw [qExpFrobeniusDivPushforwardModL_single, ← qExpFrobeniusPlaceModL_eq_smul]
  have h := Place.deg_restrictAlong_mul_inertiaDegAlong (qExpFrobeniusModL K Γ ℓ) (qExpFrobeniusModL_isIntegral K Γ ℓ) Q
  rw [hQ] at h
  have h1 : Q.inertiaDegAlong (qExpFrobeniusModL K Γ ℓ) (qExpFrobeniusModL_isIntegral K Γ ℓ) = 1 :=
    Nat.eq_one_of_mul_eq_one_left h
  rw [h1, Nat.cast_one, mul_one]

theorem pushforward_eq_mapDomain_of_deg (E : Divisor K (qExpFunctionFieldC K Γ)) (hE : ∀ Q ∈ E.support, Q.deg = 1) :
    qExpFrobeniusDivPushforwardModL K Γ ℓ E = Finsupp.mapDomain (fun Q => arithFrob K Γ ℓ • Q) E := by
  classical
  induction E using Finsupp.induction with
  | zero => simp
  | single_add Q n E hQE hn ih =>
    have hQ : Q.deg = 1 := hE Q (by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hQE, add_zero]; exact hn)
    have hE' : ∀ Q' ∈ E.support, Q'.deg = 1 := fun Q' hQ' => hE Q' (by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
      have hne : Q ≠ Q' := fun h => hQE (h ▸ hQ')
      rw [ite_eq_right hne, zero_add]; exact Finsupp.mem_support_iff.mp hQ')
    rw [map_add, Finsupp.mapDomain_add, ih hE', pushforward_single_of_deg_eq_one K Γ ℓ Q hQ,
      Finsupp.mapDomain_single]

end Frobenius

/-! ## The generic place-reduction layer

The three declarations the two pin files share (`FL`, `coeffMap_subtype_coeffMap`,
`mapDomain_eq_zero_of_const`), then the two place-map comparisons: the Frobenius one
(`mapDomain_frob_agree`) and the inertia one (`mapDomain_inertia_agree`). -/

section Generic

variable {L : Type*} [Field L] [Algebra ℚ L] {A : ValuationSubring L}
variable {k : Type*} [Field k] {π : A →+* k} {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}

/-- The function field of `X_H` over `L`, base-changed from `ℚ`. -/
abbrev FL (L : Type*) [Field L] [Algebra ℚ L] (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Type _ :=
  laurentBaseChange L (qExpFunctionFieldC ℚ Γ)

theorem coeffMap_subtype_coeffMap (σ : L ≃ₐ[ℚ] L) (σA : A →+* A) (hσA : ∀ a : A, (σA a : L) = σ a)
    (y : LaurentSeries A) :
    coeffMap A.subtype (coeffMap σA y) = coeffMap (σ : L →+* L) (coeffMap A.subtype y) := by
  rw [coeffMap_coeffMap, coeffMap_coeffMap]
  exact coeffMap_congr (RingHom.ext fun a => hσA a) y

/-- A degree-zero divisor pushed along a **constant** place map is zero: it is the degree as a
`Finsupp.single` at one place, and the degree is zero. -/
theorem mapDomain_eq_zero_of_const {K F K' F' : Type*} [Field K] [Field F] [Algebra K F] [Field K'] [Field F']
    [Algebra K' F'] {r : Place K F → Place K' F'} (hconst : ∀ P Q, r P = r Q) (hdeg : ∀ P : Place K F, P.deg = 1)
    {D : Divisor K F} (hD : D ∈ Divisor.degZero (K := K) (F := F)) : Finsupp.mapDomain r D = 0 := by
  rcases isEmpty_or_nonempty (Place K F) with hE | ⟨⟨P₀⟩⟩
  · have : D = 0 := Finsupp.ext fun P => isEmptyElim P
    rw [this, Finsupp.mapDomain_zero]
  · have hmapconst : ∀ D : Divisor K F, Finsupp.mapDomain r D = Finsupp.single (r P₀) (Divisor.degree D) := by
      intro D
      induction D using Finsupp.induction with
      | zero => simp
      | single_add P n D _ _ ih =>
        rw [Finsupp.mapDomain_add, ih, Finsupp.mapDomain_single, hconst P P₀, map_add,
          Divisor.degree_single, hdeg, Nat.cast_one, mul_one, ← Finsupp.single_add, add_comm]
    rw [hmapconst D, (Divisor.mem_degZero.mp hD), Finsupp.single_zero]

theorem degree_eq_zero_of_mem_principal {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] {D : Divisor K F}
    (hD : D ∈ Divisor.principal (K := K) (F := F)) : Divisor.degree D = 0 := by
  obtain ⟨f, hf, hDf⟩ := hD
  obtain ⟨D', hD', hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  have : D = D' := Finsupp.ext fun v => by rw [hDf v, hD' v]
  rw [this, hdeg]

section Frobenius

variable (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ] [PerfectRing k ℓ]

/-- **The Frobenius clause on divisors.** On an integral principal divisor, the reduction of the
push-forward by the arithmetic Frobenius agrees with the reduction of the Galois twist: both sides
are the order function of the twisted `y`, and `coeffMap σA y` reduces to the Frobenius image of the
reduction of `y`. -/
theorem mapDomain_frob_agree
    {r : Place L (FL L Γ) → Place k (qExpFunctionFieldC k Γ)}
    (hr : IsLaurentPlaceReduction A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) r)
    (σ : L ≃ₐ[ℚ] L) (σA : A →+* A) (hσA : ∀ a : A, (σA a : L) = σ a)
    (hπ : ∀ a, π (σA a) = frobenius k ℓ (π a))
    {D : Divisor L (FL L Γ)}
    (hD : D ∈ laurentIntegralPrincipalDivisors A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ)) :
    Finsupp.mapDomain ((fun Q => arithFrob k Γ ℓ • Q) ∘ r) D =
      Finsupp.mapDomain (r ∘ fun P => arithmeticGalois (qExpFunctionFieldC ℚ Γ) σ • P) D := by
  obtain ⟨y, hy, hyk, hne, hDy⟩ := hD
  set g := arithmeticGalois (qExpFunctionFieldC ℚ Γ) σ with hg
  set φ := arithFrob k Γ ℓ with hφ
  set y' : LaurentSeries A := coeffMap σA y with hy'def
  have himg : coeffMap A.subtype y' = coeffMap (σ : L →+* L) (coeffMap A.subtype y) :=
    coeffMap_subtype_coeffMap σ σA hσA y
  have hy' : coeffMap A.subtype y' ∈ laurentBaseChange L (qExpFunctionFieldC ℚ Γ) := by
    rw [himg]; exact coeffMap_mem_laurentBaseChange σ hy
  have hred : coeffMap π y' = coeffMap (frobenius k ℓ) (coeffMap π y) := by
    rw [hy'def, coeffMap_coeffMap, coeffMap_coeffMap]
    exact coeffMap_congr (RingHom.ext fun a => hπ a) y

  have hredφ : coeffMap π y' =
      ((φ • (⟨coeffMap π y, hyk⟩ : qExpFunctionFieldC k Γ) : qExpFunctionFieldC k Γ) : LaurentSeries k) := by
    rw [hred, hφ, arithFrob, coe_coeffSemilinearAut_smul]
    exact coeffMap_congr (RingHom.ext fun a => rfl) _
  have hyk' : coeffMap π y' ∈ qExpFunctionFieldC k Γ :=
    hredφ ▸ (φ • (⟨coeffMap π y, hyk⟩ : qExpFunctionFieldC k Γ)).2
  have hne' : coeffMap π y' ≠ 0 := by
    rw [hred]; intro h0; apply hne
    have := congrArg (coeffMap ((frobeniusEquiv k ℓ).symm : k →+* k)) h0
    rw [map_zero, coeffMap_coeffMap, coeffMap_congr (g := RingHom.id k) (RingHom.ext fun a => ?_),
      coeffMap_id] at this
    · exact this
    · exact frobeniusEquiv_symm_apply_frobenius k ℓ a
  have hyeq : (⟨coeffMap π y', hyk'⟩ : qExpFunctionFieldC k Γ) = φ • ⟨coeffMap π y, hyk⟩ :=
    Subtype.ext hredφ

  have hgx : g • (⟨coeffMap A.subtype y, hy⟩ : FL L Γ) = ⟨coeffMap A.subtype y', hy'⟩ :=
    Subtype.ext (by rw [coe_arithmeticGalois_smul]; exact himg.symm)

  have hD' : ∀ P, (g • D) P = P.ord (⟨coeffMap A.subtype y', hy'⟩ : FL L Γ) := by
    intro P
    rw [SemilinearAut.divisor_smul_apply, hDy, ← hgx, ← SemilinearAut.ord_smul g (g⁻¹ • P), smul_inv_smul]

  rw [Finsupp.mapDomain_comp, Finsupp.mapDomain_comp, ← SemilinearAut.divisor_smul_def,
    ← SemilinearAut.divisor_smul_def]
  ext Q
  rw [SemilinearAut.divisor_smul_apply, hr.2 y hy hyk hne D hDy (φ⁻¹ • Q),
    hr.2 y' hy' hyk' hne' (g • D) hD' Q, hyeq, ← SemilinearAut.ord_smul φ (φ⁻¹ • Q), smul_inv_smul]

/-- **The `Pic⁰`-level Frobenius clause.** The reduction of the Galois twist is the geometric
Frobenius push-forward of the reduction: on representatives the two sides differ by a divisor whose
place map is constant, hence is zero (`mapDomain_eq_zero_of_const`). -/
theorem laurentReduction_smul_eq_qExpFrobeniusPushforward
    [HasPrincipalDivisors L (FL L Γ)] [HasPrincipalDivisors k (qExpFunctionFieldC k Γ)]
    (hfin : FiniteAlong k (qExpFrobeniusModL k Γ ℓ))
    (hFI : FundamentalIdentityAlong k (qExpFrobeniusModL k Γ ℓ) (qExpFrobeniusModL_isIntegral k Γ ℓ))
    (hN : NormFormulaAlong k (qExpFrobeniusModL k Γ ℓ) hfin)
    (h : LaurentReductionInputs A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ))
    (hdegL : ∀ P : Place L (FL L Γ), P.deg = 1)
    (hdegk : ∀ Q : Place k (qExpFunctionFieldC k Γ), Q.deg = 1)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : Pic0 L (FL L Γ), ∃ y : Pic0 L (FL L Γ), n • y = x)
    (σ : L ≃ₐ[ℚ] L) (σA : A →+* A) (hσA : ∀ a : A, (σA a : L) = σ a)
    (hπ : ∀ a, π (σA a) = frobenius k ℓ (π a))
    (x : Pic0 L (FL L Γ)) :
    laurentReduction A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) (σ • x) =
      qExpFrobeniusPushforwardModL k Γ ℓ (laurentReduction A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) x) := by
  set r := h.choose with hrdef
  have hr : IsLaurentPlaceReduction A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) r := h.choose_spec.1
  have hgen : LaurentPrincipalGeneratedByIntegral A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) :=
    h.choose_spec.2
  set g := arithmeticGalois (qExpFunctionFieldC ℚ Γ) σ with hg
  set φ := arithFrob k Γ ℓ with hφ
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [galois_smul_pic0_def, SemilinearAut.pic0_smul_mk, laurentReduction_mk h, laurentReduction_mk h,
    qExpFrobeniusPushforwardModL_mk hfin hFI hN]

  rcases IsLaurentPlaceReduction.eq_or_const_of_agree (r₁ := (fun Q => φ • Q) ∘ r)
      (r₂ := r ∘ fun P => g • P) hgen (fun D hD => mapDomain_frob_agree ℓ hr σ σA hσA hπ hD) hdegL hdiv with
    key | hconst
  · congr 1
    apply Subtype.ext
    rw [coe_laurentReductionDegZero, coe_qExpFrobeniusDegZeroPushforwardModL, coe_laurentReductionDegZero,
      SemilinearAut.coe_degZeroSMulHom, SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp, ← hg,
      show h.choose = r from rfl, ← key, Finsupp.mapDomain_comp]
    refine (pushforward_eq_mapDomain_of_deg k Γ ℓ _ fun Q hQ => ?_).symm
    exact hdegk Q
  ·
    have hconst' : ∀ P Q, r P = r Q := fun P Q => smul_left_cancel φ (hconst P Q)
    have h0 : ∀ E : Divisor.degZero (K := L) (F := FL L Γ),
        laurentReductionDegZero h.choose h.choose_spec.1.1 E = 0 := fun E =>
      Subtype.ext (by rw [coe_laurentReductionDegZero]; exact mapDomain_eq_zero_of_const hconst' hdegL E.2)
    rw [h0, h0, map_zero]

end Frobenius

/-- **The inertia clause on divisors.** With a place map that is fixed by the Galois twist
(`hπ : π (σA a) = π a`), the reduction of the twisted divisor is the reduction of the divisor. -/
theorem mapDomain_inertia_agree
    {r : Place L (FL L Γ) → Place k (qExpFunctionFieldC k Γ)}
    (hr : IsLaurentPlaceReduction A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) r)
    (σ : L ≃ₐ[ℚ] L) (σA : A →+* A) (hσA : ∀ a : A, (σA a : L) = σ a)
    (hπ : ∀ a, π (σA a) = π a)
    {D : Divisor L (FL L Γ)}
    (hD : D ∈ laurentIntegralPrincipalDivisors A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ)) :
    Finsupp.mapDomain r D =
      Finsupp.mapDomain (r ∘ fun P => arithmeticGalois (qExpFunctionFieldC ℚ Γ) σ • P) D := by
  obtain ⟨y, hy, hyk, hne, hDy⟩ := hD
  set g := arithmeticGalois (qExpFunctionFieldC ℚ Γ) σ with hg
  set y' : LaurentSeries A := coeffMap σA y with hy'def
  have himg : coeffMap A.subtype y' = coeffMap (σ : L →+* L) (coeffMap A.subtype y) :=
    coeffMap_subtype_coeffMap σ σA hσA y
  have hy' : coeffMap A.subtype y' ∈ laurentBaseChange L (qExpFunctionFieldC ℚ Γ) := by
    rw [himg]; exact coeffMap_mem_laurentBaseChange σ hy

  have hred : coeffMap π y' = coeffMap π y := by
    rw [hy'def, coeffMap_coeffMap]
    exact coeffMap_congr (RingHom.ext fun a => hπ a) y
  have hyk' : coeffMap π y' ∈ qExpFunctionFieldC k Γ := hred ▸ hyk
  have hne' : coeffMap π y' ≠ 0 := hred ▸ hne
  have hyeq : (⟨coeffMap π y', hyk'⟩ : qExpFunctionFieldC k Γ) = ⟨coeffMap π y, hyk⟩ := Subtype.ext hred

  have hgx : g • (⟨coeffMap A.subtype y, hy⟩ : FL L Γ) = ⟨coeffMap A.subtype y', hy'⟩ :=
    Subtype.ext (by rw [coe_arithmeticGalois_smul]; exact himg.symm)

  have hD' : ∀ P, (g • D) P = P.ord (⟨coeffMap A.subtype y', hy'⟩ : FL L Γ) := by
    intro P
    rw [SemilinearAut.divisor_smul_apply, hDy, ← hgx, ← SemilinearAut.ord_smul g (g⁻¹ • P), smul_inv_smul]

  rw [Finsupp.mapDomain_comp, ← SemilinearAut.divisor_smul_def]
  ext Q
  rw [hr.2 y hy hyk hne D hDy Q, hr.2 y' hy' hyk' hne' (g • D) hD' Q, hyeq]

/-- **The `Pic⁰`-level inertia clause.** A reduction that is the identity on places fixed by the
twist reduces the twisted class to the class itself. -/
theorem laurentReduction_smul_eq_self
    (h : LaurentReductionInputs A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ))
    (hdegL : ∀ P : Place L (FL L Γ), P.deg = 1)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : Pic0 L (FL L Γ), ∃ y : Pic0 L (FL L Γ), n • y = x)
    (σ : L ≃ₐ[ℚ] L) (σA : A →+* A) (hσA : ∀ a : A, (σA a : L) = σ a)
    (hπ : ∀ a, π (σA a) = π a)
    (x : Pic0 L (FL L Γ)) :
    laurentReduction A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) (σ • x) =
      laurentReduction A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) x := by
  set r := h.choose with hrdef
  have hr : IsLaurentPlaceReduction A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) r := h.choose_spec.1
  have hgen : LaurentPrincipalGeneratedByIntegral A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) :=
    h.choose_spec.2
  set g := arithmeticGalois (qExpFunctionFieldC ℚ Γ) σ with hg
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [galois_smul_pic0_def, SemilinearAut.pic0_smul_mk, laurentReduction_mk h, laurentReduction_mk h]

  rcases IsLaurentPlaceReduction.eq_or_const_of_agree (r₁ := r)
      (r₂ := r ∘ fun P => g • P) hgen (fun D hD => mapDomain_inertia_agree hr σ σA hσA hπ hD) hdegL hdiv with
    key | hconst
  · congr 1
    apply Subtype.ext
    rw [coe_laurentReductionDegZero, coe_laurentReductionDegZero, SemilinearAut.coe_degZeroSMulHom,
      SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp, ← hg, show h.choose = r from rfl, ← key]
  ·
    have h0 : ∀ E : Divisor.degZero (K := L) (F := FL L Γ),
        laurentReductionDegZero h.choose h.choose_spec.1.1 E = 0 := fun E =>
      Subtype.ext (by rw [coe_laurentReductionDegZero]; exact mapDomain_eq_zero_of_const hconst hdegL E.2)
    rw [h0, h0]

end Generic

/-! ## The modular specialisation -/

section Modular

open ValuationSubring

variable {K : Type*} [Field K]

omit [Field K] in

theorem intSeriesC_injective (K : Type*) [Field K] [CharZero K] : Function.Injective (intSeriesC K) :=
  fun _ _ h => PowerSeries.map_injective (Int.castRingHom K) Int.cast_injective
    (HahnSeries.ofPowerSeries_injective h)

theorem mem_range_of_isAlgebraic [IsAlgClosed K] {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
    {x : qExpFunctionFieldC K Γ} (hx : IsAlgebraic K x) :
    (x : LaurentSeries K) ∈ Set.range (algebraMap K (LaurentSeries K)) := by
  have hint : IsIntegral K x := hx.isIntegral
  have hdeg : (minpoly K x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ : x ∈ (algebraMap K (qExpFunctionFieldC K Γ)).range :=
    minpoly.mem_range_of_degree_eq_one K x hdeg
  exact ⟨c, by rw [← hc]; rfl⟩

end Modular

namespace JHGalois

namespace Frobenius

open ValuationSubring

/-- The last step of the Frobenius `main`, carved out so that the elimination of the
`QExpFrobeniusInputsModL` existential (whose `let`-instance types are expensive to `whnf`) gets
its own elaboration budget: it is the one place of the pin's `main` that does not fit the edit
loop's 200 000 heartbeats together with the residue-field instance chain. -/
private theorem main_step
    {ℓ : ℕ} [Fact ℓ.Prime]
    (A : ValuationSubring (AlgebraicClosure ℚ)) [CharP (IsLocalRing.ResidueField A) ℓ]
    [IsAlgClosed (IsLocalRing.ResidueField A)] [PerfectField (IsLocalRing.ResidueField A)]
    [ExpChar (IsLocalRing.ResidueField A) ℓ] [PerfectRing (IsLocalRing.ResidueField A) ℓ]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
    [HasPrincipalDivisors (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ)]
    (h : ModularCurve.ReductionInputsQExpModL A Γ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (σA : A →+* A)
    (hσA : ∀ a : A, (σA a : AlgebraicClosure ℚ) = σ a)
    (hπ : ∀ a : A, IsLocalRing.residue A (σA a) = frobenius _ ℓ (IsLocalRing.residue A a))
    (hdegL : ∀ P : Place (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ), P.deg = 1)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : Pic0 (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ),
      ∃ y : Pic0 (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ), n • y = x)
    (z : Pic0 (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ))
    (xbar : qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)
    (htr : Transcendental (IsLocalRing.ResidueField A) xbar)
    (hfdk : FiniteDimensional
      (IntermediateField.adjoin (IsLocalRing.ResidueField A)
        ({xbar} : Set (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)))
      (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ))
    (hQ : QExpFrobeniusInputsModL (IsLocalRing.ResidueField A) Γ ℓ) :
    ModularCurve.reductionQExpModL A Γ (σ • z) =
      ModularCurve.qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A) Γ ℓ
        (ModularCurve.reductionQExpModL A Γ z) := by
  obtain ⟨hP, hfin, hFI, hN⟩ := hQ
  have := hP
  have : IsCurveOver (IsLocalRing.ResidueField A) (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField htr hfdk
  have hdegk : ∀ Q : Place (IsLocalRing.ResidueField A) (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ),
      Q.deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed
  exact laurentReduction_smul_eq_qExpFrobeniusPushforward ℓ hfin hFI hN h hdegL hdegk hdiv σ σA hσA hπ z

/-- **The general-level Frobenius clause.** The pin's `main`: after choosing a transcendental
`x̄` of the residue function field, the two `FiniteDimensional` inputs (`IsCurveOver` on both sides
and the finrank bound `finrank_adjoin_qExpFunctionFieldC_le_of_valuationSubring`) reduce the
statement to `laurentReduction_smul_eq_qExpFrobeniusPushforward`; the degenerate case (no
transcendental `x̄`, i.e. a constant function field) is trivial because `Pic⁰` is then a
subsingleton. -/
theorem main (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    {ℓ : ℕ} [Fact ℓ.Prime]
    (A : ValuationSubring (AlgebraicClosure ℚ)) [CharP (IsLocalRing.ResidueField A) ℓ]
    (h : ModularCurve.ReductionInputsQExpModL A Γ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (z : Pic0 (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ)) :
    ModularCurve.reductionQExpModL A Γ (σ • z) =
      ModularCurve.qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A) Γ ℓ
        (ModularCurve.reductionQExpModL A Γ z) := by
  have : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  have : PerfectField (IsLocalRing.ResidueField A) := IsAlgClosed.perfectField _
  have : ExpChar (IsLocalRing.ResidueField A) ℓ := ExpChar.prime (Fact.out : ℓ.Prime)
  have : PerfectRing (IsLocalRing.ResidueField A) ℓ := PerfectField.toPerfectRing ℓ

  obtain ⟨t, ht, hfd⟩ := ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange
    (AlgebraicClosure ℚ) Γ hT
  have : IsCurveOver (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ) :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField ht hfd
  have : HasPrincipalDivisors (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ) := IsCurveOver.hasPrincipalDivisors
  have hdegL : ∀ P : Place (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ), P.deg = 1 :=
    IsCurveOver.deg_eq_one_of_isAlgClosed
  have hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : Pic0 (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ),
      ∃ y : Pic0 (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ), n • y = x :=
    fun n hn x => AlgebraicCurve.Pic0.exists_nsmul_eq (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ)
      ⟨t, ht, hfd⟩ n hn x

  obtain ⟨hσmem, hσfrob⟩ := hσ
  let d : A.decompositionSubgroup ℚ := ⟨σ, hσmem⟩
  let σA : A →+* A := MulSemiringAction.toRingHom (A.decompositionSubgroup ℚ) A d
  have hσA : ∀ a : A, (σA a : AlgebraicClosure ℚ) = σ a := fun a => rfl
  have hπ : ∀ a : A, IsLocalRing.residue A (σA a) = frobenius _ ℓ (IsLocalRing.residue A a) := by
    intro a
    show IsLocalRing.residue A (d • a) = _
    rw [IsLocalRing.ResidueField.residue_smul, frobenius_def]
    exact hσfrob _

  by_cases hS : intFormRatiosC (IsLocalRing.ResidueField A) Γ ⊆
      Set.range (algebraMap (IsLocalRing.ResidueField A) (LaurentSeries (IsLocalRing.ResidueField A)))
  ·
    have hle : qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ ≤ ⊥ := by
      rw [qExpFunctionFieldC, adjoin_le_iff]
      intro s hs
      exact IntermediateField.mem_bot.mpr (hS hs)
    have : IsEmpty (Place (IsLocalRing.ResidueField A) (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)) := by
      refine ⟨fun v => v.ne_top' ?_⟩
      ext y
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hle y.2)
      have : y = algebraMap (IsLocalRing.ResidueField A) _ c := Subtype.ext hc.symm
      rw [this]
      exact v.algebraMap_mem' c
    have : Subsingleton (Pic0 (IsLocalRing.ResidueField A) (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨Da, rfl⟩ := Pic0.mk_surjective a
      obtain ⟨Db, rfl⟩ := Pic0.mk_surjective b
      congr 1
      exact Subtype.ext (Finsupp.ext fun P => isEmptyElim P)
    exact Subsingleton.elim _ _
  ·
    obtain ⟨s, hs, hsc⟩ := Set.not_subset.mp hS
    obtain ⟨κ, f, g, pf, pg, hf, hg, hg0, rfl⟩ := hs
    let xbar : qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ :=
      ⟨intSeriesC _ pf / intSeriesC _ pg, div_mem_qExpFunctionFieldC f g hf hg hg0⟩
    have htr : Transcendental (IsLocalRing.ResidueField A) xbar := fun halg => hsc (mem_range_of_isAlgebraic halg)

    have hpg : pg ≠ 0 := fun h0 => hg0 (by rw [h0, intSeriesC_zero])
    have hg0ℚ : intSeriesC ℚ pg ≠ 0 := fun h0 => hpg (intSeriesC_injective ℚ (h0.trans (intSeriesC_zero ℚ).symm))
    let X : FL (AlgebraicClosure ℚ) Γ :=
      ⟨coeffEmb (AlgebraicClosure ℚ) (intSeriesC ℚ pf / intSeriesC ℚ pg),
        coeffEmb_mem_laurentBaseChange _ (div_mem_qExpFunctionFieldC f g hf hg hg0ℚ)⟩
    have hX : (X : LaurentSeries (AlgebraicClosure ℚ)) =
        intSeriesC (AlgebraicClosure ℚ) pf / intSeriesC (AlgebraicClosure ℚ) pg := by
      show coeffEmb (AlgebraicClosure ℚ) (intSeriesC ℚ pf / intSeriesC ℚ pg) = _
      rw [map_div₀, coeffEmb, coeffMap_intSeriesC, coeffMap_intSeriesC]

    obtain ⟨hfdk, -⟩ := ModularCurve.finrank_adjoin_qExpFunctionFieldC_le_of_valuationSubring A
      (IsLocalRing.residue A) Γ ⟨t, ht, hfd⟩ pf pg X hX xbar rfl htr

    have hQ : QExpFrobeniusInputsModL (IsLocalRing.ResidueField A) Γ ℓ :=
      (ModularCurve.qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental
        (IsLocalRing.ResidueField A) Γ ⟨xbar, htr, hfdk⟩).1
    exact main_step A h σ σA hσA hπ hdegL hdiv z xbar htr hfdk hQ

end Frobenius

namespace Inertia

open ValuationSubring

/-- **The general-level inertia clause.** The pin's `main`: an element of `A.inertiaSubgroupIn ℚ`
is an element `s` of the decomposition subgroup whose action on `A` is trivial on the residue field;
the place map is therefore fixed and `laurentReduction_smul_eq_self` applies. -/
theorem main (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (h : ModularCurve.ReductionInputsQExpModL A Γ)
    (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hτ : τ ∈ A.inertiaSubgroupIn ℚ)
    (z : Pic0 (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ)) :
    ModularCurve.reductionQExpModL A Γ (τ • z) = ModularCurve.reductionQExpModL A Γ z := by
  obtain ⟨t, ht, hfd⟩ := ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange
    (AlgebraicClosure ℚ) Γ hT
  have : IsCurveOver (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ) :=
    AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField ht hfd
  have : HasPrincipalDivisors (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ) := IsCurveOver.hasPrincipalDivisors
  have hdegL : ∀ P : Place (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ), P.deg = 1 :=
    IsCurveOver.deg_eq_one_of_isAlgClosed
  have hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : Pic0 (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ),
      ∃ y : Pic0 (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ), n • y = x :=
    fun n hn x => AlgebraicCurve.Pic0.exists_nsmul_eq (AlgebraicClosure ℚ) (FL (AlgebraicClosure ℚ) Γ)
      ⟨t, ht, hfd⟩ n hn x

  obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp hτ
  let σA : A →+* A := MulSemiringAction.toRingHom (A.decompositionSubgroup ℚ) A s
  have hσA : ∀ a : A, (σA a : AlgebraicClosure ℚ) = (s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) a :=
    fun a => rfl
  have hs1 : MulSemiringAction.toRingAut (A.decompositionSubgroup ℚ) (IsLocalRing.ResidueField A) s = 1 :=
    (MonoidHom.mem_ker).mp hs
  have hπ : ∀ a : A, IsLocalRing.residue A (σA a) = IsLocalRing.residue A a := by
    intro a
    show IsLocalRing.residue A (s • a) = _
    rw [IsLocalRing.ResidueField.residue_smul]
    have h1 := RingEquiv.congr_fun hs1 (IsLocalRing.residue A a)
    simpa using h1
  exact laurentReduction_smul_eq_self h hdegL hdiv (s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    σA hσA hπ z

end Inertia

end JHGalois

theorem reductionQExpModL_gammaH_smul_of_isFrobeniusAt (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    [CharP (IsLocalRing.ResidueField A) ℓ]
    (h : ReductionInputsQExpModL A (CohCarrier.GammaH M H))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (z : JH M H) :
    reductionQExpModL A (CohCarrier.GammaH M H) (σ • z) =
      qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A)
        (CohCarrier.GammaH M H) ℓ
        (reductionQExpModL A (CohCarrier.GammaH M H) z) := by
  have _ := hℓM
  have _ := hA
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)
  exact JHGalois.Frobenius.main (CohCarrier.GammaH M H)
    (CohCarrier.translation_mem_GammaH M H) A h σ hσ z

theorem reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ)
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (h : ReductionInputsQExpModL A (CohCarrier.GammaH M H))
    (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hτ : τ ∈ A.inertiaSubgroupIn ℚ)
    (z : JH M H) :
    reductionQExpModL A (CohCarrier.GammaH M H) (τ • z) =
      reductionQExpModL A (CohCarrier.GammaH M H) z := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (CohCarrier.Gamma1_le_GammaH M H)
  exact JHGalois.Inertia.main (CohCarrier.GammaH M H)
    (CohCarrier.translation_mem_GammaH M H) A h τ hτ z

end ModularCurve
