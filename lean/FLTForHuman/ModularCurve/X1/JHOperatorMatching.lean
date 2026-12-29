/-
The operator dictionary between `J₁(M)` and `J_H(M, ⊥)`, and between the
`CohCarrier.Gen` operators of the period-lattice comparison and the rational
Hecke/diamond generators of the modular Hecke algebra.

This module ports the operator-matching half of the pin
`P2M/Sol/S_ModularCurve_rationalRankTwoNebentypus_family.lean` (`genV_T`, `genV_U`,
`genV_dia`, `adjoin_genV_eq` templates), adapted to the port's `J₁(M) ≃⁺ J_H(M, ⊥)`
identification

* `ModularCurve.pic0CongrJOneJH` — the additive isomorphism from
  `ModularCurve.pic0Congr_jOne_jH_bot_compat` (`X1/Pic0Correspondence.lean`);
* `ModularCurve.tateEquivPic0Bot` — the induced `ℤ_[p]`-linear equivalence of Tate modules;
* the matching lemmas relating `ModularCurve.tateGenOpH M ⊥ S p g` with
  `ModularCurve.rationalHeckeOne` (`heckeGenOne ⟨ℓ, hℓ⟩`,
  `heckeModuleOneBar_heckeGenOne_smul`) and `ModularCurve.rationalDiamondOne`
  (`diamondGen d`, `heckeModuleOneBar_diamondGen_smul`).

The `CohCarrier.Gen` type and its `genOpH` evaluation are those of
`ModularCurve/XH/Operators.lean`; all the rational-Hecke vocabulary is
`ModularCurve/X1/HeckeModule.lean`.  The module is port-authored glue (the pin's
`genV_*` templates are adapted, not transcribed with their original `genV`
spelling); the declarations are marked `own:` in `spec/decl_markers.tsv`.

spec-pin: P2M/Sol/S_ModularCurve_rationalRankTwoNebentypus_family.lean
-/
module

public import FLTForHuman.ModularCurve.X1.Pic0Correspondence
public import FLTForHuman.ModularCurve.X1.Inputs
public import FLTForHuman.ModularCurve.X1.HeckeModule
public import FLTForHuman.ModularCurve.X1.Diamond
public import FLTForHuman.ModularCurve.XH.Inputs
public import FLTForHuman.ModularCurve.XH.Operators
public import FLTForHuman.Elliptic.TateModule

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace ModularCurve

section FuncTate

variable {p : ℕ} [Fact p.Prime] {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- A `ℤ_[p]`-linear map of Tate modules induced by an additive homomorphism of
underlying abelian groups. -/
def tateModuleMap (p : ℕ) [Fact p.Prime] (f : A →+ B) :
    TateModule p A →ₗ[ℤ_[p]] TateModule p B where
  toFun x := ⟨fun n => f ((x : ℕ → A) n), fun n =>
    ⟨by rw [← map_zsmul, TateModule.torsion, map_zero],
     by rw [← map_zsmul, TateModule.compat]⟩⟩
  map_add' x y := Subtype.ext (funext fun _ => by
    show f (((x + y : TateModule p A) : ℕ → A) _) =
      f ((x : ℕ → A) _) + f ((y : ℕ → A) _)
    rw [TateModule.coe_add, Pi.add_apply, map_add])
  map_smul' a x := Subtype.ext (funext fun n => by
    show f (((a • x : TateModule p A) : ℕ → A) n) =
      (((a • (⟨fun n => f ((x : ℕ → A) n), _⟩ : TateModule p B)) : TateModule p B) :
        ℕ → B) n
    rw [TateModule.smul_apply, TateModule.smul_apply, map_zsmul])

private theorem tateModuleMap_apply_coe (f : A →+ B) (x : TateModule p A) (n : ℕ) :
    ((tateModuleMap p f x : TateModule p B) : ℕ → B) n = f ((x : ℕ → A) n) := rfl

private theorem tateModuleMap_naturality (u : A →+ B) (S : A →+ A) (T : B →+ B)
    (h : ∀ m, u (S m) = T (u m)) (x : TateModule p A) :
    tateModuleMap p u (TateModule.rep p A (AddMonoid.End A) S x) =
      TateModule.rep p B (AddMonoid.End B) T (tateModuleMap p u x) :=
  Subtype.ext (funext fun n => by
    change u (S ((x : ℕ → A) n)) = T (u ((x : ℕ → A) n))
    exact h _)

theorem tateModuleMap_injective (f : A →+ B) (hf : Function.Injective f) :
    Function.Injective (tateModuleMap p f) := by
  intro x y h
  refine Subtype.ext (funext fun n => hf ?_)
  exact congrArg (fun z : TateModule p B => (z : ℕ → B) n) h

theorem tateModuleMap_surjective (f : A →+ B) (hf : Function.Injective f)
    (hsurj : ∀ y : B, IsOfFinAddOrder y → y ∈ f.range) :
    Function.Surjective (tateModuleMap p f) := by
  intro y
  have hfin : ∀ n, IsOfFinAddOrder ((y : ℕ → B) n) := fun n => by
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).mpr ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact TateModule.torsion y n
  choose x hx using fun n => (AddMonoidHom.mem_range).1 (hsurj _ (hfin n))
  refine ⟨⟨x, fun n => ⟨hf ?_, hf ?_⟩⟩, Subtype.ext (funext fun n => hx n)⟩
  · rw [map_zsmul, hx, map_zero, TateModule.torsion]
  · rw [map_zsmul, hx, hx, TateModule.compat]

end FuncTate

section Pic0Bot

variable (M : ℕ) [NeZero M]

omit [NeZero M] in
/-- The equality of the `ℚ̄`-function fields of `X₁(M)` and `X_H(M, ⊥)`. -/
theorem x1FunctionFieldBar_eq_xH_bot :
    x1FunctionFieldBar M = xHFunctionFieldBar M ⊥ := by
  unfold x1FunctionFieldBar xHFunctionFieldBar x1FunctionField xHFunctionField
  rw [xHFunctionFieldC_bot]

/-- The additive isomorphism `J₁(M) ≃⁺ J_H(M, ⊥)` induced by the equality of the
function fields. -/
def pic0CongrJOneJH : JOne M ≃+ JH M ⊥ :=
  AlgebraicCurve.Pic0.congr
    (IntermediateField.equivOfEq (x1FunctionFieldBar_eq_xH_bot M)).toRingEquiv
    (IntermediateField.equivOfEq (x1FunctionFieldBar_eq_xH_bot M)).commutes

/-- The induced `ℤ_[p]`-linear equivalence of Tate modules. -/
def tateEquivPic0Bot (p : ℕ) [Fact p.Prime] :
    TateModule p (JOne M) ≃ₗ[ℤ_[p]] TateModule p (JH M ⊥) :=
  LinearEquiv.ofBijective (tateModuleMap p (pic0CongrJOneJH M).toAddMonoidHom)
    ⟨tateModuleMap_injective _ (pic0CongrJOneJH M).injective,
      tateModuleMap_surjective _ (pic0CongrJOneJH M).injective
        (fun y _ => (pic0CongrJOneJH M).surjective y)⟩

omit [NeZero M] in
@[simp] theorem tateEquivPic0Bot_apply (p : ℕ) [Fact p.Prime]
    (x : TateModule p (JOne M)) :
    tateEquivPic0Bot M p x = tateModuleMap p (pic0CongrJOneJH M).toAddMonoidHom x := rfl

/-- The induced `ℚ_[p]`-linear equivalence of rational Tate modules. -/
def rationalTateEquivPic0Bot (p : ℕ) [Fact p.Prime] :
    RationalTateModule p (JOne M) ≃ₗ[ℚ_[p]] RationalTateModule p (JH M ⊥) :=
  (tateEquivPic0Bot M p).baseChange ℤ_[p] ℚ_[p] (TateModule p (JOne M)) (TateModule p (JH M ⊥))

/-- `pic0CongrJOneJH` intertwines `heckeOperatorOneAlong` with `heckeOperatorHAlong`
for every prime `ℓ`. -/
theorem pic0CongrJOneJH_heckeOperatorOneAlong (ℓ : ℕ) (hℓ : ℓ.Prime) (x : JOne M) :
    pic0CongrJOneJH M
        (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
          heckeOperatorOneAlong (AlgebraicClosure ℚ) M ℓ x) =
      (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
        heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ) (pic0CongrJOneJH M x) := by
  have h := (pic0Congr_jOne_jH_bot_compat M (heckeDiamondInputsAll M)
    (heckeDiamondInputsHAll M ⊥) (x1FunctionFieldBar_eq_xH_bot M)).1 ℓ hℓ x
  change pic0CongrJOneJH M (heckeOperatorOneBar M ⟨ℓ, hℓ⟩ x) =
    (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
      heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ) (pic0CongrJOneJH M x)
  exact h

/-- `pic0CongrJOneJH` intertwines `diamondOneBar` with `diamondHBar` for every natural
number `d` coprime to `M`. -/
theorem pic0CongrJOneJH_diamondOneBar (d : ℕ) (hd : d.Coprime M) (x : JOne M) :
    pic0CongrJOneJH M (diamondOneBar M d x) =
      diamondHBar M ⊥ (ZMod.unitOfCoprime d hd) (pic0CongrJOneJH M x) :=
  (pic0Congr_jOne_jH_bot_compat M (heckeDiamondInputsAll M)
    (heckeDiamondInputsHAll M ⊥) (x1FunctionFieldBar_eq_xH_bot M)).2.1 d hd x

/-- `pic0CongrJOneJH` intertwines the Galois action. -/
theorem pic0CongrJOneJH_galois_smul
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : JOne M) :
    pic0CongrJOneJH M (σ • x) = σ • pic0CongrJOneJH M x :=
  (pic0Congr_jOne_jH_bot_compat M (heckeDiamondInputsAll M)
    (heckeDiamondInputsHAll M ⊥) (x1FunctionFieldBar_eq_xH_bot M)).2.2 σ x

/-- `ZMod.unitOfCoprime` returns the original unit on the canonical representative. -/
theorem zmod_unitOfCoprime_val (u : (ZMod M)ˣ) :
    ZMod.unitOfCoprime (u : ZMod M).val (ZMod.val_coe_unit_coprime u) = u :=
  Units.ext (ZMod.natCast_zmod_val _)

end Pic0Bot

section BaseChangeNaturality

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Base change of a natural transformation of endomorphisms. -/
private theorem baseChange_naturality (e : M ≃ₗ[R] N) (f : Module.End R M) (g : Module.End R N)
    (h : ∀ m, e (f m) = g (e m)) (x : TensorProduct R A M) :
    e.baseChange R A M N (LinearMap.baseChange A f x) =
      LinearMap.baseChange A g (e.baseChange R A M N x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, h m]
  | add x y hx hy => simp [map_add, hx, hy]

end BaseChangeNaturality

section RationalHeckeGen

attribute [local instance] ModularCurve.heckeModuleOneBar

variable (M : ℕ) [NeZero M] (p : ℕ) [Fact p.Prime]

omit [NeZero M] in
/-- The rational Hecke generator `X_ℓ` is `TateModule.rep` of `heckeOperatorOneAlong`. -/
theorem tateHeckeRepOne_heckeGenOne (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    tateHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) =
      TateModule.rep p (JOne M) (AddMonoid.End (JOne M))
        (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
          ModularCurve.heckeOperatorOneAlong (AlgebraicClosure ℚ) M ℓ) := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  have hsm := ModularCurve.heckeModuleOneBar_heckeGenOne_smul (M := M) hcomm
    (⟨ℓ, hℓ⟩ : Nat.Primes) ((x : ℕ → JOne M) n)
  have hne : NeZero ℓ := ⟨hℓ.ne_zero⟩
  change heckeGenOne (⟨ℓ, hℓ⟩ : Nat.Primes) • ((x : ℕ → JOne M) n) =
    (haveI : NeZero ℓ := hne;
      ModularCurve.heckeOperatorOneAlong (AlgebraicClosure ℚ) M ℓ) ((x : ℕ → JOne M) n)
  exact hsm.trans rfl

omit [NeZero M] in
/-- The rational diamond generator `D_d` is `TateModule.rep` of `diamondOneBar`. -/
theorem tateHeckeRepOne_diamondGen (hcomm : ModularCurve.HeckeDiamondCommuteBar M) (d : ℕ) :
    tateHeckeRepOne p (JOne M) (diamondGen d) =
      TateModule.rep p (JOne M) (AddMonoid.End (JOne M))
        (diamondOneBar M d).toAddMonoidHom := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  have hsm := ModularCurve.heckeModuleOneBar_diamondGen_smul (M := M) hcomm d
    ((x : ℕ → JOne M) n)
  change diamondGen d • ((x : ℕ → JOne M) n) =
    (diamondOneBar M d).toAddMonoidHom ((x : ℕ → JOne M) n)
  exact hsm.trans rfl

/-- The base-changed matching for the Hecke generators at `H = ⊥`. -/
theorem rationalTateEquivPic0Bot_heckeGenOne
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    (S : Set ℕ) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) (hℓM : ¬ ℓ ∣ M)
    (x : RationalTateModule p (JOne M)) :
    rationalTateEquivPic0Bot M p
        (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) x) =
      (tateGenOpH M ⊥ S p (.T ℓ hℓ hℓS hℓM)).baseChange ℚ_[p]
        (rationalTateEquivPic0Bot M p x) := by
  have hrep := tateHeckeRepOne_heckeGenOne M p hcomm ℓ hℓ
  have hnat := tateModuleMap_naturality (p := p) (pic0CongrJOneJH M).toAddMonoidHom
    (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
      ModularCurve.heckeOperatorOneAlong (AlgebraicClosure ℚ) M ℓ)
    (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
      ModularCurve.heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ)
    (fun m => pic0CongrJOneJH_heckeOperatorOneAlong M ℓ hℓ m)
  have hT : ∀ y : TateModule p (JOne M),
      tateEquivPic0Bot M p
          (tateHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) y) =
        (tateGenOpH M ⊥ S p (.T ℓ hℓ hℓS hℓM)) (tateEquivPic0Bot M p y) := by
    intro y
    rw [hrep, tateEquivPic0Bot_apply, tateEquivPic0Bot_apply, hnat]
    rfl
  have h := baseChange_naturality (R := ℤ_[p]) (A := ℚ_[p])
    (tateEquivPic0Bot M p)
    (tateHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩))
    (tateGenOpH M ⊥ S p (.T ℓ hℓ hℓS hℓM)) hT x
  simpa only [rationalTateEquivPic0Bot, rationalHeckeRepOne_apply] using h


/-- The base-changed matching for the `U_q` generator (`q ∣ M`) at `H = ⊥`. -/
theorem rationalTateEquivPic0Bot_heckeGenOne_U
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    (S : Set ℕ) (q : ℕ) (hq : q.Prime) (hqM : q ∣ M)
    (x : RationalTateModule p (JOne M)) :
    rationalTateEquivPic0Bot M p
        (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨q, hq⟩) x) =
      (tateGenOpH M ⊥ S p (.U q hq hqM)).baseChange ℚ_[p]
        (rationalTateEquivPic0Bot M p x) := by
  have hrep := tateHeckeRepOne_heckeGenOne M p hcomm q hq
  have hnat := tateModuleMap_naturality (p := p) (pic0CongrJOneJH M).toAddMonoidHom
    (haveI : NeZero q := ⟨hq.ne_zero⟩;
      ModularCurve.heckeOperatorOneAlong (AlgebraicClosure ℚ) M q)
    (haveI : NeZero q := ⟨hq.ne_zero⟩;
      ModularCurve.heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ q)
    (fun m => pic0CongrJOneJH_heckeOperatorOneAlong M q hq m)
  have hT : ∀ y : TateModule p (JOne M),
      tateEquivPic0Bot M p
          (tateHeckeRepOne p (JOne M) (heckeGenOne ⟨q, hq⟩) y) =
        (tateGenOpH M ⊥ S p (.U q hq hqM)) (tateEquivPic0Bot M p y) := by
    intro y
    rw [hrep, tateEquivPic0Bot_apply, tateEquivPic0Bot_apply, hnat]
    rfl
  have h := baseChange_naturality (R := ℤ_[p]) (A := ℚ_[p])
    (tateEquivPic0Bot M p)
    (tateHeckeRepOne p (JOne M) (heckeGenOne ⟨q, hq⟩))
    (tateGenOpH M ⊥ S p (.U q hq hqM)) hT x
  simpa only [rationalTateEquivPic0Bot, rationalHeckeRepOne_apply] using h

/-- The base-changed matching for the diamond generator `D_d` (`d` coprime to `M`)
at `H = ⊥`. -/
theorem rationalTateEquivPic0Bot_diamondGen
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    (S : Set ℕ) (d : ℕ) (hd : d.Coprime M)
    (x : RationalTateModule p (JOne M)) :
    rationalTateEquivPic0Bot M p
        (rationalHeckeRepOne p (JOne M) (diamondGen d) x) =
      (tateGenOpH M ⊥ S p (.dia (ZMod.unitOfCoprime d hd))).baseChange ℚ_[p]
        (rationalTateEquivPic0Bot M p x) := by
  have hrep := tateHeckeRepOne_diamondGen M p hcomm d
  have hnat := tateModuleMap_naturality (p := p) (pic0CongrJOneJH M).toAddMonoidHom
    (diamondOneBar M d).toAddMonoidHom
    (diamondHBar M ⊥ (ZMod.unitOfCoprime d hd))
    (fun m => pic0CongrJOneJH_diamondOneBar M d hd m)
  have hT : ∀ y : TateModule p (JOne M),
      tateEquivPic0Bot M p
          (tateHeckeRepOne p (JOne M) (diamondGen d) y) =
        (tateGenOpH M ⊥ S p (.dia (ZMod.unitOfCoprime d hd))) (tateEquivPic0Bot M p y) := by
    intro y
    rw [hrep, tateEquivPic0Bot_apply, tateEquivPic0Bot_apply, hnat]
    rfl
  have h := baseChange_naturality (R := ℤ_[p]) (A := ℚ_[p])
    (tateEquivPic0Bot M p)
    (tateHeckeRepOne p (JOne M) (diamondGen d))
    (tateGenOpH M ⊥ S p (.dia (ZMod.unitOfCoprime d hd))) hT x
  simpa only [rationalTateEquivPic0Bot, rationalHeckeRepOne_apply] using h

end RationalHeckeGen

end ModularCurve
