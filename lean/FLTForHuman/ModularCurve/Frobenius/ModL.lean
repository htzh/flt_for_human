/-
The Frobenius endomorphism of the **full-level** function field
`modularFunctionFieldFullC K N`, after FLT's
`Definitions/Def_ModularCurve_FrobeniusModL.lean` (342 ln)
(<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_ModularCurve_FrobeniusModL.lean>):
`q ↦ q ^ ℓ` on `divisorExpansionsC`, the induced `K`-algebra endomorphism
`frobeniusModL`, the place map / divisor push-forward-pull-back along it, and the
induced maps on `Pic⁰` gated on `FrobeniusInputsModL`.

## Why this is a sibling of `Frobenius/Defs.lean`, not a section of it

`Frobenius/Defs.lean` states one subject: the API of the `q`-expansion carrier
`qExpFunctionFieldC K Γ` (the pin's `Def_ModularCurve_QExpFrobeniusModL.lean`).
Its header records the port's dedup decision — the *generic* copy of the same
construction on `modularFunctionFieldFullC K N` was deliberately deferred, and
the six generic lemmas whose proofs the `qExp` copy consumes
(`qExpand_ofPowerSeries_eq_expand`, `pow_char_single_one_eq`,
`pow_char_ofPowerSeries_eq`, `pow_char_eq_coeffMap_frobenius_qExpand`,
`intCast_pow_char_eq`, `charP_laurentSeriesC`) were ported *there*, at the pin's
names.  That decision kept the pin's third wire (`Def_ModularCurve_FrobeniusModL`
itself) open, which is what this module closes: it declares the remaining 33 of
the pin's 39 declarations, on the pin's carrier, imports the six from
`Frobenius/Defs.lean` rather than restating them, and so leaves each file with one
subject.  `Frobenius/Defs.lean` is untouched.

Nothing here is new mathematics: it is the pin's text with the pin's proof
bodies.  The two pin imports that are *theorem nodes* are consumed, not restated:
`qExpand_ell_qExpand_jqModC_eq_pow` rests on
`qExpand_jqModC_eq_pow_unconditional` (pin
`Theorems/Thm_ModularCurve_qExpand_jqModC_eq_pow_unconditional.lean`, port
`ModularCurve/Defs/QExpandCharP.lean`) and the `frobeniusModL_map_le` /
`exists_frobeniusModL_eq_pow` chain on the `qExpand` algebra.  The pin's other
theorem-node import (`Thm_ModularCurve_pow_char_eq_qExpand_of_coeff_fixed`) *is*
ported — `ModularCurve/Defs/QExpandCharP.lean`'s private
`pow_char_eq_qExpand_of_coeff_fixed`, at the pin's `CommRing` binder, with
`Frobenius/Defs.lean`'s `qExpand_eq_pow_of_coeff_fixed` as its field
instantiation — and is imported through `QExpandCharP` for the
`qExpand_jqModC_eq_pow_unconditional` chain above; this module restates neither.

  spec-pin: Definitions/Def_ModularCurve_FrobeniusModL.lean
-/
module

public import FLTForHuman.ModularCurve.Frobenius.Defs
public import FLTForHuman.ModularCurve.X0.FunctionFieldFull
public import FLTForHuman.ModularCurve.Defs.QExpandCharP

@[expose] public section

set_option autoImplicit false

noncomputable section

open HahnSeries IntermediateField AlgebraicCurve Polynomial

namespace ModularCurve

section FrobeniusIdentity

variable (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]

/-- `qExpand K ℓ` commutes with a further `qExpand K d` on `jqModC`.  From
`Definitions/Def_ModularCurve_FrobeniusModL.lean`. -/
theorem qExpand_ell_qExpand_jqModC_eq_pow (d : ℕ) [NeZero d] :
    qExpand K ℓ (qExpand K d (jqModC K)) = (qExpand K d (jqModC K)) ^ ℓ := by
  rw [qExpand_qExpand, qExpand_congr (mul_comm ℓ d), ← qExpand_qExpand,
    qExpand_jqModC_eq_pow_unconditional K (ℓ := ℓ), map_pow]

end FrobeniusIdentity

section FrobeniusEndomorphism

variable (K : Type*) [Field K] (N : ℕ) (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]

-- The pin installs `NeZero` from the `divisorExpansionsC` membership witness with `haveI`;
-- transcribed literally, so the style linter is scoped off for this declaration.
set_option linter.style.haveILetI false in
theorem frobeniusModL_map_le :
    (modularFunctionFieldFullC K N).map (qExpandAlgHomC K ℓ) ≤ modularFunctionFieldFullC K N := by
  rw [modularFunctionFieldFullC, adjoin_map, adjoin_le_iff]
  rintro x ⟨y, ⟨d, hne, hdvd, rfl⟩, rfl⟩
  haveI := hne
  show qExpandAlgHomC K ℓ (qExpand K d (jqModC K)) ∈ modularFunctionFieldFullC K N
  rw [qExpandAlgHomC_apply, qExpand_ell_qExpand_jqModC_eq_pow K ℓ d]
  exact pow_mem (jqModCd_mem_full K N hdvd) ℓ

variable {K N ℓ} in
theorem qExpand_mem_modularFunctionFieldFullC {x : LaurentSeries K}
    (hx : x ∈ modularFunctionFieldFullC K N) : qExpand K ℓ x ∈ modularFunctionFieldFullC K N :=
  frobeniusModL_map_le K N ℓ ⟨x, hx, rfl⟩

def frobeniusModLRingHom : modularFunctionFieldFullC K N →+* modularFunctionFieldFullC K N where
  toFun x := ⟨qExpand K ℓ (x : LaurentSeries K), qExpand_mem_modularFunctionFieldFullC x.2⟩
  map_one' := Subtype.ext (map_one (qExpand K ℓ))
  map_mul' _ _ := Subtype.ext (map_mul (qExpand K ℓ) _ _)
  map_zero' := Subtype.ext (map_zero (qExpand K ℓ))
  map_add' _ _ := Subtype.ext (map_add (qExpand K ℓ) _ _)

def frobeniusModL : modularFunctionFieldFullC K N →ₐ[K] modularFunctionFieldFullC K N :=
  { frobeniusModLRingHom K N ℓ with
    commutes' := fun a => Subtype.ext <| by
      show qExpand K ℓ (algebraMap K (LaurentSeries K) a) = algebraMap K (LaurentSeries K) a
      rw [algebraMap_laurentSeries_eq_single, qExpand_single, mul_zero] }

@[simp]
theorem coe_frobeniusModL (x : modularFunctionFieldFullC K N) :
    (frobeniusModL K N ℓ x : LaurentSeries K) = qExpand K ℓ (x : LaurentSeries K) := rfl

theorem frobeniusModL_injective : Function.Injective (frobeniusModL K N ℓ) := fun _ _ h =>
  Subtype.ext (qExpand_injective ℓ (congrArg (fun z : modularFunctionFieldFullC K N =>
    (z : LaurentSeries K)) h :))

set_option linter.style.haveILetI false in
theorem exists_frobeniusModL_eq_pow (x : modularFunctionFieldFullC K N) :
    ∃ y : modularFunctionFieldFullC K N, frobeniusModL K N ℓ y = x ^ ℓ := by
  haveI : CharP (LaurentSeries K) ℓ := charP_laurentSeriesC K ℓ
  suffices h : ∀ {z : LaurentSeries K}, z ∈ modularFunctionFieldFullC K N →
      ∃ y : LaurentSeries K, y ∈ modularFunctionFieldFullC K N ∧ qExpand K ℓ y = z ^ ℓ by
    obtain ⟨y, hy, hyx⟩ := h x.2
    exact ⟨⟨y, hy⟩, Subtype.ext (by rw [coe_frobeniusModL]; push_cast; exact hyx)⟩
  intro z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨d, hne, hdvd, rfl⟩ := hy
    haveI := hne
    exact ⟨qExpand K d (jqModC K), jqModCd_mem_full K N hdvd, qExpand_ell_qExpand_jqModC_eq_pow K ℓ d⟩
  | algebraMap c =>
    refine ⟨algebraMap K (LaurentSeries K) (c ^ ℓ), (modularFunctionFieldFullC K N).algebraMap_mem _, ?_⟩
    rw [map_pow, map_pow, algebraMap_laurentSeries_eq_single, qExpand_single, mul_zero]
  | add y z _ _ hy hz =>
    obtain ⟨y', hy', hyy⟩ := hy
    obtain ⟨z', hz', hzz⟩ := hz
    exact ⟨y' + z', add_mem hy' hz', by rw [map_add, hyy, hzz, add_pow_char]⟩
  | inv y _ hy =>
    obtain ⟨y', hy', hyy⟩ := hy
    exact ⟨y'⁻¹, inv_mem hy', by rw [map_inv₀, hyy, inv_pow]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨y', hy', hyy⟩ := hy
    obtain ⟨z', hz', hzz⟩ := hz
    exact ⟨y' * z', mul_mem hy' hz', by rw [map_mul, hyy, hzz, mul_pow]⟩

theorem frobeniusModL_isIntegral : (frobeniusModL K N ℓ).toRingHom.IsIntegral := by
  intro x
  obtain ⟨y, hy⟩ := exists_frobeniusModL_eq_pow K N ℓ x
  refine ⟨Polynomial.X ^ ℓ - Polynomial.C y, Polynomial.monic_X_pow_sub_C _ (Fact.out : ℓ.Prime).ne_zero, ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
  exact hy.symm

end FrobeniusEndomorphism

section PlacesDivisors

variable (K : Type*) [Field K] (N : ℕ) (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]

def frobeniusPlaceModL (w : Place K (modularFunctionFieldFullC K N)) :
    Place K (modularFunctionFieldFullC K N) :=
  w.restrictAlong (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ)

theorem mem_frobeniusPlaceModL_iff (w : Place K (modularFunctionFieldFullC K N))
    (x : modularFunctionFieldFullC K N) :
    x ∈ (frobeniusPlaceModL K N ℓ w).toValuationSubring ↔
      frobeniusModL K N ℓ x ∈ w.toValuationSubring :=
  Iff.rfl

def frobeniusDivPushforwardModL :
    Divisor K (modularFunctionFieldFullC K N) →+ Divisor K (modularFunctionFieldFullC K N) :=
  Divisor.pushforwardAlong (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ)

def frobeniusDivPullbackModL [HasPrincipalDivisors K (modularFunctionFieldFullC K N)] :
    Divisor K (modularFunctionFieldFullC K N) →+ Divisor K (modularFunctionFieldFullC K N) :=
  Divisor.pullbackAlong (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ)

theorem frobeniusDivPushforwardModL_single (w : Place K (modularFunctionFieldFullC K N)) (n : ℤ) :
    frobeniusDivPushforwardModL K N ℓ (Finsupp.single w n) =
      Finsupp.single (frobeniusPlaceModL K N ℓ w)
        (n * w.inertiaDegAlong (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ)) :=
  Divisor.pushforwardAlong_single (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ) w n

theorem degree_frobeniusDivPushforwardModL (D : Divisor K (modularFunctionFieldFullC K N)) :
    Divisor.degree (frobeniusDivPushforwardModL K N ℓ D) = Divisor.degree D :=
  Divisor.degree_pushforwardAlong (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ) D

end PlacesDivisors

section Jacobian

variable (K : Type*) [Field K] (N : ℕ) (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]

def FrobeniusInputsModL : Prop :=
  ∃ (_ : HasPrincipalDivisors K (modularFunctionFieldFullC K N))
    (hfin : FiniteAlong K (frobeniusModL K N ℓ)),
    FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ) ∧
      NormFormulaAlong K (frobeniusModL K N ℓ) hfin

variable {K N ℓ} in

theorem frobeniusInputsModL_intro [hP : HasPrincipalDivisors K (modularFunctionFieldFullC K N)]
    (hfin : FiniteAlong K (frobeniusModL K N ℓ))
    (hFI : FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ))
    (hN : NormFormulaAlong K (frobeniusModL K N ℓ) hfin) : FrobeniusInputsModL K N ℓ :=
  ⟨hP, hfin, hFI, hN⟩

def frobeniusDegZeroPushforwardModL :
    Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N) →+
      Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N) :=
  ((frobeniusDivPushforwardModL K N ℓ).domRestrict _).codRestrict _
    fun D => Divisor.pushforwardAlong_mem_degZero (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ) D.2

@[simp]
theorem coe_frobeniusDegZeroPushforwardModL
    (D : Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N)) :
    (frobeniusDegZeroPushforwardModL K N ℓ D : Divisor K (modularFunctionFieldFullC K N)) =
      frobeniusDivPushforwardModL K N ℓ D :=
  rfl

def frobeniusDegZeroPullbackModL [HasPrincipalDivisors K (modularFunctionFieldFullC K N)]
    (hFI : FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ)) :
    Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N) →+
      Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N) :=
  ((frobeniusDivPullbackModL K N ℓ).domRestrict _).codRestrict _
    fun D => Divisor.pullbackAlong_mem_degZero (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ)
      hFI D.2

@[simp]
theorem coe_frobeniusDegZeroPullbackModL [HasPrincipalDivisors K (modularFunctionFieldFullC K N)]
    (hFI : FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ))
    (D : Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N)) :
    (frobeniusDegZeroPullbackModL K N ℓ hFI D : Divisor K (modularFunctionFieldFullC K N)) =
      frobeniusDivPullbackModL K N ℓ D :=
  rfl

def frobeniusPic0PushforwardModL (hfin : FiniteAlong K (frobeniusModL K N ℓ))
    (hN : NormFormulaAlong K (frobeniusModL K N ℓ) hfin) : JZeroC K N →+ JZeroC K N :=
  QuotientAddGroup.map _ _ (frobeniusDegZeroPushforwardModL K N ℓ) (by
    rintro ⟨D, hD0⟩ hD
    simp only [AddSubgroup.mem_addSubgroupOf] at hD ⊢
    exact Divisor.isPrincipal_pushforwardAlong (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ)
      hfin hN hD)

theorem frobeniusPic0PushforwardModL_mk (hfin : FiniteAlong K (frobeniusModL K N ℓ))
    (hN : NormFormulaAlong K (frobeniusModL K N ℓ) hfin)
    (D : Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N)) :
    frobeniusPic0PushforwardModL K N ℓ hfin hN (Pic0.mk D) =
      Pic0.mk (frobeniusDegZeroPushforwardModL K N ℓ D) :=
  rfl

def frobeniusPic0PullbackModL [HasPrincipalDivisors K (modularFunctionFieldFullC K N)]
    (hFI : FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ)) :
    JZeroC K N →+ JZeroC K N :=
  QuotientAddGroup.map _ _ (frobeniusDegZeroPullbackModL K N ℓ hFI) (by
    rintro ⟨D, hD0⟩ hD
    simp only [AddSubgroup.mem_addSubgroupOf] at hD ⊢
    exact Divisor.isPrincipal_pullbackAlong (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ) hD)

theorem frobeniusPic0PullbackModL_mk [HasPrincipalDivisors K (modularFunctionFieldFullC K N)]
    (hFI : FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ))
    (D : Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N)) :
    frobeniusPic0PullbackModL K N ℓ hFI (Pic0.mk D) =
      Pic0.mk (frobeniusDegZeroPullbackModL K N ℓ hFI D) :=
  rfl

open Classical in

def frobeniusPushforwardModL : JZeroC K N →+ JZeroC K N :=
  if h : FrobeniusInputsModL K N ℓ then
    frobeniusPic0PushforwardModL K N ℓ h.snd.fst h.snd.snd.2
  else 0

open Classical in

-- The pin's `haveI : HasPrincipalDivisors … := h.fst` is load-bearing (instance argument of
-- `frobeniusPic0PullbackModL`), so it is transcribed literally with the style linter scoped off.
set_option linter.style.haveILetI false in
def frobeniusPullbackModL : JZeroC K N →+ JZeroC K N :=
  if h : FrobeniusInputsModL K N ℓ then
    haveI := h.fst
    frobeniusPic0PullbackModL K N ℓ h.snd.snd.1
  else 0

variable {K N ℓ}

theorem frobeniusPushforwardModL_eq [HasPrincipalDivisors K (modularFunctionFieldFullC K N)]
    (hfin : FiniteAlong K (frobeniusModL K N ℓ))
    (hFI : FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ))
    (hN : NormFormulaAlong K (frobeniusModL K N ℓ) hfin) :
    frobeniusPushforwardModL K N ℓ = frobeniusPic0PushforwardModL K N ℓ hfin hN := by
  have h : FrobeniusInputsModL K N ℓ := frobeniusInputsModL_intro hfin hFI hN
  rw [frobeniusPushforwardModL, dite_eq_left h]

theorem frobeniusPushforwardModL_mk [HasPrincipalDivisors K (modularFunctionFieldFullC K N)]
    (hfin : FiniteAlong K (frobeniusModL K N ℓ))
    (hFI : FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ))
    (hN : NormFormulaAlong K (frobeniusModL K N ℓ) hfin)
    (D : Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N)) :
    frobeniusPushforwardModL K N ℓ (Pic0.mk D) = Pic0.mk (frobeniusDegZeroPushforwardModL K N ℓ D) := by
  rw [frobeniusPushforwardModL_eq hfin hFI hN]
  rfl

theorem frobeniusPushforwardModL_of_not (h : ¬ FrobeniusInputsModL K N ℓ) :
    frobeniusPushforwardModL K N ℓ = 0 := by
  rw [frobeniusPushforwardModL, dite_eq_right h]

theorem frobeniusPullbackModL_eq [HasPrincipalDivisors K (modularFunctionFieldFullC K N)]
    (hfin : FiniteAlong K (frobeniusModL K N ℓ))
    (hFI : FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ))
    (hN : NormFormulaAlong K (frobeniusModL K N ℓ) hfin) :
    frobeniusPullbackModL K N ℓ = frobeniusPic0PullbackModL K N ℓ hFI := by
  have h : FrobeniusInputsModL K N ℓ := frobeniusInputsModL_intro hfin hFI hN
  rw [frobeniusPullbackModL, dite_eq_left h]

theorem frobeniusPullbackModL_mk [HasPrincipalDivisors K (modularFunctionFieldFullC K N)]
    (hfin : FiniteAlong K (frobeniusModL K N ℓ))
    (hFI : FundamentalIdentityAlong K (frobeniusModL K N ℓ) (frobeniusModL_isIntegral K N ℓ))
    (hN : NormFormulaAlong K (frobeniusModL K N ℓ) hfin)
    (D : Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N)) :
    frobeniusPullbackModL K N ℓ (Pic0.mk D) = Pic0.mk (frobeniusDegZeroPullbackModL K N ℓ hFI D) := by
  rw [frobeniusPullbackModL_eq hfin hFI hN]
  rfl

theorem frobeniusPullbackModL_of_not (h : ¬ FrobeniusInputsModL K N ℓ) :
    frobeniusPullbackModL K N ℓ = 0 := by
  rw [frobeniusPullbackModL, dite_eq_right h]

end Jacobian

end ModularCurve

end
