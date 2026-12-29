/-
The restricted place along a field inclusion, and along `q ↦ q ^ ℓ`.

The complex place dictionary `ModularCurve/ComplexPlaceDictionaryOf.lean` attaches to every
point `τ` of the upper half-plane a place `D.pt τ` of the function field
`laurentBaseChange ℂ F₀`, and describes its valuation ring by the boundedness of `realizeOf`
near `τ`. This module answers the two questions about how such a place restricts along a map
of function fields.

* **Along an inclusion.** For `Γ' ≤ Γ`, an element `T ∈ Γ'` (so `1` is a strict period of both
  groups), and an integral `ℂ`-algebra map `ι` of the base-changed fields that is the identity
  on `LaurentSeries ℂ`, the restricted place `(D'.pt τ).restrictAlong ι hι` is `D.pt τ`
  (the headline `restrictAlong_pt_eq_pt_of_le`). The engine is
  `realizeOf_eventuallyEq_realizeOf_of_le`: the two realisations agree near `τ` because an
  element of the `Γ`-function field is a ratio of `q`-expansions of two `Γ`-modular forms
  (`exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC_of_T_mem`),
  whose `Γ'`-restrictions present the same element, and `realizeOf_eq_div` writes both
  realisations as the same ratio.

* **Along `q ↦ q ^ ℓ`.** For `T ∈ Γ`, `T ∈ Γ'`, `Γ' ≤ conjGL Γ (heckeDiagMatrix ℓ)`, and a
  `β` realising `q ↦ q ^ ℓ` that is integral, not only is
  `(D'.pt τ).restrictAlong β hβ = D.pt (heckeDiagMatrix ℓ • τ)`
  (the headline `restrictAlong_pt_qExpand`), but the ramification indices satisfy
  `D'.ramification τ * (D'.pt τ).ramificationIndexAlong β = D.ramification (heckeDiagMatrix ℓ • τ)`.
  The engine is the `q`-expansion computation of the translate
  `shift ℓ g = restrict (translate g (heckeDiagMatrix ℓ))`: `hasSum_shift` computes its
  `q`-expansion as `shiftCoeff`, and `qExpansion_shift_coeff` / `coe_qExpansion_shift` feed
  the comparison `realizeOf_qExpand_eventuallyEq` of the two realisations along
  `q ↦ q ^ ℓ`; the ramification equality then follows by applying both dictionaries'
  `meromorphicOrderAt_realizeOf` at an irreducible uniformiser.

Port notes (order HDH3).

* **Two pin nodes, one module, two namespaces.** The pin's two `S_` files are transcribed into
  `ModularCurve.RestrictAlongPtOfLe` and `ModularCurve.RestrictAlongPtQExpand` — the pin's own
  subject namespaces, with the generated `P2MW.S_…` label dropped. Both files declare
  `restrict`, `coe_restrict`, `coe_eq_zero_iff`, `eventually_ne_zero`,
  `isBoundedUnder_congr`, `mem_restrictAlong_iff` and `map_coe_nhdsNE` /
  `eventually_nhdsNE_coe_iff`; the two `coe_eq_zero_iff` / `eventually_ne_zero` rows differ in
  their carrier (`Subgroup (GL (Fin 2) ℝ)` in the `of_le` file, `Subgroup SL(2, ℤ)` in the
  `qExpand` file), so one namespace cannot serve both. The two `restrict` rows — and their
  `coe_restrict`s — are *identical* in the pin text (both carry `[Γ'.HasDetPlusMinusOne]`), so
  they are written once, in `RestrictAlongPtOfLe`, and the `qExpand` namespace opens it; so is
  `isBoundedUnder_congr`. Only the rows whose carriers really differ are declared twice.
  `ModularCurve.ComplexPlaceDictionaryOf` is excluded for the engine rows: it already declares
  a public `restrict` (`ComplexPlaceDictionaryPoint.lean`, the `FunLike` form) and
  `one_mem_strictPeriods`, and a second public copy under that name would be an
  `already declared` error. The two headlines sit at their wrapper names in
  `ModularCurve.ComplexPlaceDictionaryOf`.
* **`check_port`.** The module makes 19 of the pin's 30 rows; the other 11 are imported
  (next bullet) or shared between its two namespaces. The declared 19 verify 19 ok /
  0 mismatch / 0 missing / 0 own / 0 kw over both wires, with the two `solution`s matched to
  the `Theorems/` wrapper rows at the published headline names.
* **Rows imported, not transcribed** (the declarations are the port's, at the same statement;
  importing keeps them out of the diff, which is what the order asks):
  * `Place.mem_restrictAlong_iff` (`AlgebraicCurve/Defs/RestrictAlongAPI.lean`) — both pin
    copies are `Iff.rfl`; the port spells the element `f` where the pin writes `x`.
  * `CuspForm.HeckeTGL.qParam_heckeDiag_smul` (`ModularForms/HeckeTGL.lean`) —
    byte-identical.
  * `JOneES.JOneESNorm.one_mem_strictPeriods` (`ModularCurve/X1/FunctionField.lean`) — the
    pin's `qExpand` copy at the same statement. Not re-declared, because no declared row's
    text mentions it (it occurs only in proofs).
  * `GAGAMeroFun.map_coe_nhdsNE`, `GAGAMeroFun.eventually_nhdsNE_coe_iff`
    (`ModularForms/MeromorphicQuotient.lean`) — byte-identical to the pin's `qExpand` rows.
    The `PlaceDictionaryAction` copies of the same names are *not* usable: they carry a
    `[Fact (T ∈ Γ)]` section instance that the pin's rows do not have.
  * `PlaceDictionaryAction.coe_eq_zero_iff`, `PlaceDictionaryAction.eventually_ne_zero`
    (`ModularCurve/ComplexPlaceDictionaryAction.lean`) — the pin's `qExpand` copies, same
    carrier `Subgroup SL(2, ℤ)` and same `omit`ted `T ∈ Γ` instance. The `of_le` copies are
    stated for `Subgroup (GL (Fin 2) ℝ)` and are transcribed locally.
* **Transcribed in the local namespace.** `restrict` / `coe_restrict` / `isBoundedUnder_congr`
  (once, in `RestrictAlongPtOfLe`), `shift`, `map_le_of_le`, `coe_le_conj_of_le_conjGL`,
  `map_heckeDiag_smul_nhdsNE` and the two `of_le` zero rows have no importable copy at their
  statement.
* **Nothing `private`.** Every row of the two pin files is public in the pin, and every
  declared row here is at the pin's name inside its subject namespace, so `check_port` diffs
  all of them; there is no private helper in this module.
* **Dedup.** The pin writes `restrict` / `coe_restrict` / `isBoundedUnder_congr` once per `S_`
  file; since the statements agree, the `qExpand` namespace opens the `of_le` copies instead
  of restating them (13 lines). `dedup.py --module '*RestrictAlongPt*'`: 19 declarations,
  **0 duplicate clusters**; `move_dead.py --dry-run`: 0 declarations, 0 lines.
* **Axioms.** `#print axioms` on both headlines is `[propext, Classical.choice, Quot.sound]`
  — a subset of the three, no synthetic axiom (`lean/tmp/hdh3/axioms.lean`).
* **Deprecations avoided.** The pin's `ModularForm.coe_zero` and `ModularForm.zero_apply` are
  deprecated aliases in mathlib v4.34, and its `if_pos` / `if_neg` / `if_true` and `push_neg`
  were renamed (`ite_eq_left` / `ite_eq_right` / `ite_true`, `push Not`); the proofs here use
  the current spellings, with every statement untouched and the file warning-free.
* **Heartbeats.** The edit loop at `-DmaxHeartbeats=200000` is silent; the whole module
  elaborates in ≈9 s. Nothing is near the cap, and the file carries no heartbeat override.

References (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_eq_pt_of_le.lean>
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_qExpand.lean>

spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_eq_pt_of_le.lean
spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_eq_pt_of_le.lean
spec-pin: Theorems/Thm_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_qExpand.lean
spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_restrictAlong_pt_qExpand.lean
-/
module

public import FLTForHuman.AlgebraicCurve.Defs.RestrictAlongAPI
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryAction
public import FLTForHuman.ModularCurve.ComplexPlaceDictionaryOf
public import FLTForHuman.ModularCurve.Defs.Laurent
public import FLTForHuman.ModularCurve.X1.CoeffMap
public import FLTForHuman.ModularCurve.X1.FunctionField
public import FLTForHuman.ModularForms.HeckeTGL
public import FLTForHuman.ModularForms.Defs.HeckeOperator
public import FLTForHuman.ModularForms.MeromorphicQuotient

@[expose] public section

noncomputable section

set_option autoImplicit false

-- The pin's `haveI` walls are kept verbatim; the style linter is silenced per file, as in
-- `ModularCurve/ComplexPlaceDictionaryPoint.lean`.
set_option linter.style.haveILetI false

open UpperHalfPlane Filter ModularForm
open AlgebraicCurve ConjAct
open scoped MatrixGroups ConjAct Pointwise Topology Manifold

namespace ModularCurve

namespace RestrictAlongPtOfLe

/-- Restrict a `ModularForm` for `Γ` to a subgroup `Γ' ≤ Γ`. -/
def restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (hle : Γ' ≤ Γ) {k : ℤ} (f : ModularForm Γ k)
    [Γ'.HasDetPlusMinusOne] : ModularForm Γ' k where
  toSlashInvariantForm := ⟨f, fun γ hγ => SlashInvariantForm.slash_action_eqn f γ (hle hγ)⟩
  holo' := f.holo'
  bdd_at_cusps' := fun hc => f.bdd_at_cusps' (hc.mono hle)

theorem coe_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (hle : Γ' ≤ Γ) {k : ℤ}
    (f : ModularForm Γ k) [Γ'.HasDetPlusMinusOne] :
    ((restrict hle f : ModularForm Γ' k) : ℍ → ℂ) = f := rfl

theorem map_le_of_le {Γ Γ' : Subgroup SL(2, ℤ)} (hle : Γ' ≤ Γ) :
    ((Γ' : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤ ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) :=
  Subgroup.map_mono hle

theorem coe_eq_zero_iff {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k) :
    (f : ℍ → ℂ) = 0 ↔ f = 0 := by
  constructor
  · intro h
    exact DFunLike.coe_injective (h.trans (FunLike.coe_zero).symm)
  · rintro rfl; rfl

theorem eventually_ne_zero {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k)
    (hf : f ≠ 0) (τ : ℍ) : ∀ᶠ w in 𝓝[≠] τ, (f : ℍ → ℂ) w ≠ 0 := by
  by_contra hcon
  have hfr : ∃ᶠ w in 𝓝[≠] τ, (f : ℍ → ℂ) w = 0 := by
    simpa [Filter.not_eventually] using hcon
  exact hf ((coe_eq_zero_iff f).mp (eq_zero_of_frequently (ModularFormClass.holo f) hfr))

theorem isBoundedUnder_congr {α : Type*} {l : Filter α} {u v : α → ℝ} (h : u =ᶠ[l] v) :
    IsBoundedUnder (· ≤ ·) l u ↔ IsBoundedUnder (· ≤ ·) l v :=
  ⟨fun hu => hu.mono_le h.symm.le, fun hv => hv.mono_le h.le⟩

/-- The two realisations of an element of the `Γ`-function field agree near `τ` once `x` is
read in the smaller group `Γ' ≤ Γ`: the same pair of `Γ`-modular forms presents `x`, and its
`Γ'`-restrictions present it too. -/
theorem realizeOf_eventuallyEq_realizeOf_of_le {Γ Γ' : Subgroup SL(2, ℤ)} (hle : Γ' ≤ Γ)
    (hT : ModularGroup.T ∈ Γ') (x : LaurentSeries ℂ)
    (hx : x ∈ laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ)) (τ : ℍ) :
    (fun z : ℍ => realizeOf Γ x z) =ᶠ[𝓝[≠] τ] fun z : ℍ => realizeOf Γ' x z := by
  obtain ⟨k, g, h, hh, hgh⟩ :=
    exists_modularForm_mul_qExpansion_eq_of_mem_laurentBaseChange_qExpFunctionFieldC_of_T_mem Γ
      (hle hT) x hx
  haveI : ((Γ' : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).HasDetPlusMinusOne := inferInstance
  let g' : ModularForm Γ' k := restrict (map_le_of_le hle) g
  let h' : ModularForm Γ' k := restrict (map_le_of_le hle) h
  have hgh' : x * ((qExpansion 1 (h' : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((qExpansion 1 (g' : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := hgh
  filter_upwards [eventually_ne_zero h hh τ] with z hz
  rw [realizeOf_eq_div Γ (hle hT) g h x hgh z hz, realizeOf_eq_div Γ' hT g' h' x hgh' z hz]
  rfl

end RestrictAlongPtOfLe

namespace RestrictAlongPtQExpand

-- The two pin files' `restrict` / `coe_restrict` rows are one construction at one statement,
-- so the `qExpand` file takes the `of_le` file's copy rather than restating it.
open ModularCurve.RestrictAlongPtOfLe

theorem coe_le_conj_of_le_conjGL {Γ Γ' : Subgroup SL(2, ℤ)} {g : GL (Fin 2) ℝ}
    (h : Γ' ≤ CongruenceSubgroup.conjGL Γ g) :
    ((Γ' : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct g⁻¹ • ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) := by
  change Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) Γ' ≤ _
  rw [Subgroup.map_le_iff_le_comap]
  exact h

variable (ℓ : ℕ)

/-- The translate of a `Γ`-modular form by `heckeDiagMatrix ℓ`, restricted to
`Γ' ≤ conjGL Γ (heckeDiagMatrix ℓ)`: the `q ↦ q ^ ℓ` substitution on `q`-expansions. -/
def shift {Γ Γ' : Subgroup SL(2, ℤ)}
    (hΓ' : Γ' ≤ CongruenceSubgroup.conjGL Γ (heckeDiagMatrix ℓ)) {k : ℤ} (g : ModularForm Γ k) :
    ModularForm Γ' k :=
  haveI : ((Γ' : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).HasDetPlusMinusOne := inferInstance
  restrict (coe_le_conj_of_le_conjGL hΓ') (ModularForm.translate g (heckeDiagMatrix ℓ))

theorem shift_apply [NeZero ℓ] {Γ Γ' : Subgroup SL(2, ℤ)}
    (hΓ' : Γ' ≤ CongruenceSubgroup.conjGL Γ (heckeDiagMatrix ℓ)) {k : ℤ} (g : ModularForm Γ k)
    (τ : ℍ) : shift ℓ hΓ' g τ = (ℓ : ℂ) ^ (k - 1) * g (heckeDiagMatrix ℓ • τ) := by
  rw [← slash_heckeDiagMatrix_apply k (NeZero.ne ℓ)]
  rfl

variable {ℓ}

/-- The coefficients of the `q ↦ q ^ ℓ` substitution: `a` read at `m / ℓ` when `ℓ ∣ m`, and
`0` otherwise, scaled by the slash factor `ℓ ^ (k - 1)`. -/
def shiftCoeff (ℓ : ℕ) (k : ℤ) (a : ℕ → ℂ) (m : ℕ) : ℂ :=
  if ℓ ∣ m then (ℓ : ℂ) ^ (k - 1) * a (m / ℓ) else 0

/-- The `q`-expansion of `shift ℓ g` is the `ℓ`-substituted expansion of `g`. -/
theorem hasSum_shift [NeZero ℓ] {Γ Γ' : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    (hΓ' : Γ' ≤ CongruenceSubgroup.conjGL Γ (heckeDiagMatrix ℓ)) {k : ℤ}
    (g : ModularForm Γ k) (τ : ℍ) :
    HasSum (fun m : ℕ => shiftCoeff ℓ k (fun n => (qExpansion 1 g).coeff n) m •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (shift ℓ hΓ' g τ) := by
  have hℓ := NeZero.ne ℓ
  haveI : Fact (IsCusp OnePoint.infty ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (JOneES.JOneESNorm.one_mem_strictPeriods hT)⟩
  have h1 := hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex g (JOneES.JOneESNorm.one_mem_strictPeriods hT))
    (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) (heckeDiagMatrix ℓ • τ)
  rw [CuspForm.HeckeTGL.qParam_heckeDiag_smul (ℓ := ℓ) hℓ] at h1
  have h2 := h1.mul_left ((ℓ : ℂ) ^ (k - 1))
  have hinj : Function.Injective (fun n : ℕ => ℓ * n) := mul_right_injective₀ hℓ
  have hsupp : ∀ m ∉ Set.range (fun n : ℕ => ℓ * n),
      shiftCoeff ℓ k (fun n => (qExpansion 1 g).coeff n) m •
        Function.Periodic.qParam 1 (τ : ℂ) ^ m = 0 := by
    intro m hm
    have hd : ¬ ℓ ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [shiftCoeff, hd]
  have h2' : HasSum (fun n : ℕ => (ℓ : ℂ) ^ (k - 1) *
      (qExpansion 1 g).coeff n • Function.Periodic.qParam 1 (τ : ℂ) ^ (ℓ * n))
      (shift ℓ hΓ' g τ) := by
    rw [shift_apply]
    simpa only [← pow_mul] using h2
  refine (hinj.hasSum_iff hsupp).mp ?_
  have hfun : (fun n : ℕ => (ℓ : ℂ) ^ (k - 1) *
      (qExpansion 1 g).coeff n • Function.Periodic.qParam 1 (τ : ℂ) ^ (ℓ * n)) =
      (fun n : ℕ => shiftCoeff ℓ k (fun n => (qExpansion 1 g).coeff n) (ℓ * n) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ (ℓ * n)) := by
    funext n
    simp only [shiftCoeff, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓ), smul_eq_mul]
    ring
  rw [hfun] at h2'
  exact h2'

/-- The coefficients of `shift ℓ g` are the `shiftCoeff` coefficients. -/
theorem qExpansion_shift_coeff [NeZero ℓ] {Γ Γ' : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    (hT' : ModularGroup.T ∈ Γ') (hΓ' : Γ' ≤ CongruenceSubgroup.conjGL Γ (heckeDiagMatrix ℓ))
    {k : ℤ} (g : ModularForm Γ k) (m : ℕ) :
    (qExpansion 1 (shift ℓ hΓ' g)).coeff m =
      shiftCoeff ℓ k (fun n => (qExpansion 1 g).coeff n) m :=
  (ModularFormClass.qExpansion_coeff_unique one_pos (JOneES.JOneESNorm.one_mem_strictPeriods hT')
    (f := shift ℓ hΓ' g) (hasSum_shift hT hΓ' g) m).symm

/-- The `q`-expansion of `shift ℓ g` is `ℓ ^ (k - 1)` times the `q ↦ q ^ ℓ` substitution of
the `q`-expansion of `g`. -/
theorem coe_qExpansion_shift [NeZero ℓ] {Γ Γ' : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    (hT' : ModularGroup.T ∈ Γ') (hΓ' : Γ' ≤ CongruenceSubgroup.conjGL Γ (heckeDiagMatrix ℓ))
    {k : ℤ} (g : ModularForm Γ k) :
    ((qExpansion 1 (shift ℓ hΓ' g) : PowerSeries ℂ) : LaurentSeries ℂ) =
      HahnSeries.C ((ℓ : ℂ) ^ (k - 1)) *
        ModularCurve.qExpand ℂ ℓ ((qExpansion 1 g : PowerSeries ℂ) : LaurentSeries ℂ) := by
  have hℓ := NeZero.ne ℓ
  rw [HahnSeries.C_mul_eq_smul]
  ext m
  rw [HahnSeries.coeff_smul, PowerSeries.coeff_coe, smul_eq_mul]
  by_cases hd : (ℓ : ℤ) ∣ m
  · obtain ⟨n, rfl⟩ := hd
    rw [ModularCurve.qExpand_coeff_mul, PowerSeries.coeff_coe]
    by_cases hn : n < 0
    · have : (ℓ : ℤ) * n < 0 := by
        have : (0 : ℤ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ
        nlinarith
      rw [ite_eq_left this, ite_eq_left hn, mul_zero]
    · have hn' : 0 ≤ n := le_of_not_gt hn
      have : ¬ (ℓ : ℤ) * n < 0 := not_lt.mpr (by positivity)
      rw [ite_eq_right this, ite_eq_right hn, qExpansion_shift_coeff hT hT' hΓ', shiftCoeff, Int.natAbs_mul,
        Int.natAbs_natCast, ite_eq_left (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓ)]
  · rw [ModularCurve.qExpand_coeff_of_not_dvd ℓ _ hd, mul_zero]
    split_ifs with hm
    · rfl
    · rw [qExpansion_shift_coeff hT hT' hΓ', shiftCoeff, ite_eq_right]
      intro h
      apply hd
      have hm' : (m : ℤ) = (m.natAbs : ℕ) := (Int.natAbs_of_nonneg (le_of_not_gt hm)).symm
      rw [hm']
      exact_mod_cast h

variable (ℓ) in

/-- The action of `heckeDiagMatrix ℓ` on `ℍ` is a homeomorphism, so it pushes the punctured
neighbourhood of `τ` to the punctured neighbourhood of `heckeDiagMatrix ℓ • τ`. -/
theorem map_heckeDiag_smul_nhdsNE (τ : ℍ) :
    Filter.map (fun z : ℍ => heckeDiagMatrix ℓ • z) (𝓝[≠] τ) = 𝓝[≠] (heckeDiagMatrix ℓ • τ) :=
  (Homeomorph.smul (heckeDiagMatrix ℓ) : ℍ ≃ₜ ℍ).map_punctured_nhds_eq τ

/-- Every non-zero element of the `Γ`-function field is the ratio of the `q`-expansions of two
`Γ`-modular forms with non-vanishing denominator: if no such presentation exists then
`realizeOf` vanishes identically, contradicting the dictionary's order law at `I`. -/
theorem exists_presentation {Γ : Subgroup SL(2, ℤ)} {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    (D : ComplexPlaceDictionaryOf Γ F₀) (x : laurentBaseChange ℂ F₀) (hx : x ≠ 0) :
    ∃ (k : ℤ) (g h : ModularForm Γ k), h ≠ 0 ∧
      (x : LaurentSeries ℂ) * ((qExpansion 1 (h : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
        ((qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
  classical
  by_contra hcon
  push Not at hcon
  have h0 : ∀ z : ℍ, realizeOf Γ (x : LaurentSeries ℂ) z = 0 := by
    intro z
    apply realizeOf_of_not
    rintro ⟨⟨k, g, h⟩, hz, hxh⟩
    refine hcon k g h ?_ hxh
    rintro rfl
    exact hz (zero_apply z)
  have hA := D.meromorphicOrderAt_realizeOf UpperHalfPlane.I x hx
  have htop : meromorphicOrderAt
      (fun z : ℂ => realizeOf Γ (x : LaurentSeries ℂ) (ofComplex z)) ((UpperHalfPlane.I : ℍ) : ℂ) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun z => h0 _)
  rw [htop] at hA
  exact WithTop.top_ne_coe hA

variable (ℓ) in

/-- The two realisations along `q ↦ q ^ ℓ` agree near `τ`: `realizeOf Γ' (qExpand ℂ ℓ x)` is
`realizeOf Γ x` pre-composed with `heckeDiagMatrix ℓ`. -/
theorem realizeOf_qExpand_eventuallyEq [NeZero ℓ] {Γ Γ' : Subgroup SL(2, ℤ)}
    (hT : ModularGroup.T ∈ Γ) (hT' : ModularGroup.T ∈ Γ')
    (hΓ' : Γ' ≤ CongruenceSubgroup.conjGL Γ (heckeDiagMatrix ℓ))
    {k : ℤ} (g h : ModularForm Γ k) (hh : h ≠ 0) (x : LaurentSeries ℂ)
    (hgh : x * ((qExpansion 1 (h : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)) (τ : ℍ) :
    (fun z : ℍ => realizeOf Γ' (qExpand ℂ ℓ x) z) =ᶠ[𝓝[≠] τ]
      fun z : ℍ => realizeOf Γ x (heckeDiagMatrix ℓ • z) := by
  have hℓ : (ℓ : ℂ) ^ (k - 1) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast NeZero.ne ℓ)

  have hgh' : qExpand ℂ ℓ x *
      ((qExpansion 1 (shift ℓ hΓ' h : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
        ((qExpansion 1 (shift ℓ hΓ' g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [coe_qExpansion_shift hT hT' hΓ', coe_qExpansion_shift hT hT' hΓ', mul_left_comm, ← map_mul,
      hgh]

  have hev : ∀ᶠ z in 𝓝[≠] τ, (h : ℍ → ℂ) (heckeDiagMatrix ℓ • z) ≠ 0 := by
    have := PlaceDictionaryAction.eventually_ne_zero h hh (heckeDiagMatrix ℓ • τ)
    rw [← map_heckeDiag_smul_nhdsNE ℓ τ, Filter.eventually_map] at this
    exact this
  filter_upwards [hev] with z hz
  have hz' : (shift ℓ hΓ' h : ℍ → ℂ) z ≠ 0 := by
    rw [shift_apply]; exact mul_ne_zero hℓ hz
  rw [realizeOf_eq_div Γ' hT' (shift ℓ hΓ' g) (shift ℓ hΓ' h) _ hgh' z hz',
    realizeOf_eq_div Γ hT g h x hgh _ hz, shift_apply, shift_apply, mul_div_mul_left _ _ hℓ]

end RestrictAlongPtQExpand

namespace ComplexPlaceDictionaryOf

/-- **The place of a `Γ`-function field restricted along a field inclusion `Γ' ≤ Γ`.**
For `Γ' ≤ Γ`, `T ∈ Γ'`, a dictionary `D` for `(Γ, qExpFunctionFieldC ℚ Γ)` and `D'` for
`(Γ', F₀')`, and an integral `ℂ`-algebra map `ι` of the base-changed fields that is the
identity on `LaurentSeries ℂ`, the restricted place `(D'.pt τ).restrictAlong ι hι` is
`D.pt τ`. -/
theorem restrictAlong_pt_eq_pt_of_le
    {Γ Γ' : Subgroup SL(2, ℤ)} (hle : Γ' ≤ Γ) (hT : ModularGroup.T ∈ Γ')
    {F₀ F₀' : IntermediateField ℚ (LaurentSeries ℚ)} (hF : F₀ = ModularCurve.qExpFunctionFieldC ℚ Γ)
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (D' : ModularCurve.ComplexPlaceDictionaryOf Γ' F₀')
    (ι : ↥(ModularCurve.laurentBaseChange ℂ F₀) →ₐ[ℂ] ↥(ModularCurve.laurentBaseChange ℂ F₀'))
    (hι : ∀ x : ModularCurve.laurentBaseChange ℂ F₀,
      ((ι x : ModularCurve.laurentBaseChange ℂ F₀') : LaurentSeries ℂ) = (x : LaurentSeries ℂ))
    (hint : ι.toRingHom.IsIntegral) (τ : UpperHalfPlane) :
    (D'.pt τ).restrictAlong ι hint = D.pt τ := by
  subst hF
  apply Place.ext
  ext x
  rw [Place.mem_restrictAlong_iff, D'.mem_pt_iff, D.mem_pt_iff, hι]
  have h := (RestrictAlongPtOfLe.realizeOf_eventuallyEq_realizeOf_of_le hle hT (x : LaurentSeries ℂ)
    x.2 τ).fun_comp (‖·‖)
  exact (RestrictAlongPtOfLe.isBoundedUnder_congr h).symm

/-- **The place and ramification along `q ↦ q ^ ℓ`.** For `T ∈ Γ`, `T ∈ Γ'`,
`Γ' ≤ conjGL Γ (heckeDiagMatrix ℓ)`, and a `β` realising `q ↦ q ^ ℓ` that is integral, the
restricted place `(D'.pt τ).restrictAlong β hβ` is `D.pt (heckeDiagMatrix ℓ • τ)` and the
ramification indices satisfy
`D'.ramification τ * (D'.pt τ).ramificationIndexAlong β = D.ramification (heckeDiagMatrix ℓ • τ)`. -/
theorem restrictAlong_pt_qExpand
    (Γ Γ' : Subgroup SL(2, ℤ)) (hT : ModularGroup.T ∈ Γ) (hT' : ModularGroup.T ∈ Γ')
    (ℓ : ℕ) [NeZero ℓ] (hΓ' : Γ' ≤ CongruenceSubgroup.conjGL Γ (ModularForm.heckeDiagMatrix ℓ))
    (F₀ F₁ : IntermediateField ℚ (LaurentSeries ℚ))
    (D : ModularCurve.ComplexPlaceDictionaryOf Γ F₀) (D' : ModularCurve.ComplexPlaceDictionaryOf Γ' F₁)
    (β : ModularCurve.laurentBaseChange ℂ F₀ →ₐ[ℂ] ModularCurve.laurentBaseChange ℂ F₁)
    (hβq : ∀ x : ModularCurve.laurentBaseChange ℂ F₀,
      ((β x : ModularCurve.laurentBaseChange ℂ F₁) : LaurentSeries ℂ) =
        ModularCurve.qExpand ℂ ℓ (x : LaurentSeries ℂ))
    (hβ : β.toRingHom.IsIntegral) (τ : UpperHalfPlane) :
    (D'.pt τ).restrictAlong β hβ = D.pt (ModularForm.heckeDiagMatrix ℓ • τ) ∧
      D'.ramification τ * (D'.pt τ).ramificationIndexAlong β =
        D.ramification (ModularForm.heckeDiagMatrix ℓ • τ) := by

  have h1 : (D'.pt τ).restrictAlong β hβ = D.pt (ModularForm.heckeDiagMatrix ℓ • τ) := by
    apply Place.ext
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      exact iff_of_true (zero_mem _) (zero_mem _)
    obtain ⟨k, g, h, hh, hgh⟩ := RestrictAlongPtQExpand.exists_presentation D x hx0
    rw [Place.mem_restrictAlong_iff, D'.mem_pt_iff, D.mem_pt_iff, hβq]
    have hq : (fun z : ℍ => ‖realizeOf Γ' (qExpand ℂ ℓ (x : LaurentSeries ℂ)) z‖) =ᶠ[𝓝[≠] τ]
        fun z : ℍ => ‖realizeOf Γ (x : LaurentSeries ℂ) (ModularForm.heckeDiagMatrix ℓ • z)‖ :=
      (RestrictAlongPtQExpand.realizeOf_qExpand_eventuallyEq ℓ hT hT' hΓ' g h hh
        (x : LaurentSeries ℂ) hgh τ).fun_comp (‖·‖)
    rw [RestrictAlongPtOfLe.isBoundedUnder_congr hq, ← RestrictAlongPtQExpand.map_heckeDiag_smul_nhdsNE ℓ τ]
    exact Filter.isBoundedUnder_map_iff.symm
  refine ⟨h1, ?_⟩

  set w := ModularForm.heckeDiagMatrix ℓ • τ with hw
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (D.pt w).toValuationSubring
  set x : laurentBaseChange ℂ F₀ := (π : laurentBaseChange ℂ F₀) with hx
  have hordx : (D.pt w).ord x = 1 := (D.pt w).ord_coe_irreducible hπ
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, Place.ord_zero] at hordx
    exact zero_ne_one hordx
  have hβx0 : β x ≠ 0 := (map_ne_zero _).mpr hx0
  obtain ⟨k, g, h, hh, hgh⟩ := RestrictAlongPtQExpand.exists_presentation D x hx0

  have hA := D'.meromorphicOrderAt_realizeOf τ (β x) hβx0
  rw [Place.ord_restrictAlong β hβ, h1, hordx, mul_one] at hA

  have hB := D.meromorphicOrderAt_realizeOf w x hx0
  rw [hordx, mul_one] at hB

  have hev : (fun z : ℂ => realizeOf Γ' ((β x : _) : LaurentSeries ℂ)
      (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
        fun z : ℂ => realizeOf Γ (x : LaurentSeries ℂ)
          (ModularForm.heckeDiagMatrix ℓ • ofComplex z) := by
    rw [hβq]
    exact (GAGAMeroFun.eventually_nhdsNE_coe_iff (p := fun v : ℍ =>
      realizeOf Γ' (qExpand ℂ ℓ (x : LaurentSeries ℂ)) v =
        realizeOf Γ (x : LaurentSeries ℂ) (ModularForm.heckeDiagMatrix ℓ • v))).mpr
      (RestrictAlongPtQExpand.realizeOf_qExpand_eventuallyEq ℓ hT hT' hΓ' g h hh
        (x : LaurentSeries ℂ) hgh τ)
  have hcomp := UpperHalfPlane.meromorphicOrderAt_comp_smul
    (f := fun v : ℍ => realizeOf Γ (x : LaurentSeries ℂ) v) (τ := τ)
    (g := ModularForm.heckeDiagMatrix ℓ)
    (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact ModularForm.det_heckeDiagMatrix_pos ℓ)
  rw [meromorphicOrderAt_congr hev, hcomp, ← hw, hB] at hA
  have := WithTop.coe_injective hA
  exact_mod_cast this.symm

end ComplexPlaceDictionaryOf

end ModularCurve
