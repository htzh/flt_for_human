/-
Transport of the row-926 diamond–Frobenius similitude pairing from `J_H(M, ⊥)` to
`J₁(M)` along `J₁(M) ≃⁺ J_H(M, ⊥)`, together with the operator dictionary.

This is the first piece of the minimal-level rank-two Frobenius assembly: the pairing
and its self-adjointness/similitude properties are stated on the fixed rational Tate
module `RationalTateModule p (JOne M)` of the `X₁(M)` Jacobian by transporting the
pairing of `ModularCurve.exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH`
through `ModularCurve.rationalTateEquivPic0Bot` and the matching lemmas of
`ModularCurve/X1/JHOperatorMatching.lean`.

The remaining WP1 inputs needed to finish the assembly — the Frobenius quadratic
relation `ModularCurve.frobeniusQuadratic_tateModule_jOne` and the inertia triviality
`ModularCurve.rep_tateModule_jOne_eq_self_of_mem_inertiaSubgroupIn` — are parked
with the genus-equality cluster (see the topic note); no statement here assumes or
asserts them.

-/
module

public import FLTForHuman.ModularCurve.TateModule.SimilitudePairing
public import FLTForHuman.ModularCurve.X1.JHOperatorMatching
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.SimpleGraph.Init

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace ModularCurve

section PairingJOne

attribute [local instance] ModularCurve.heckeModuleOneBar

variable (M : ℕ) [NeZero M] (p : ℕ) [Fact p.Prime]

/-- The row-926 pairing on the rational Tate module of `J_H(M, ⊥)`. -/
noncomputable def rationalTatePairingJH :
    TensorProduct ℤ_[p] ℚ_[p] (TateModule p (JH M ⊥)) →ₗ[ℚ_[p]]
      TensorProduct ℤ_[p] ℚ_[p] (TateModule p (JH M ⊥)) →ₗ[ℚ_[p]] ℚ_[p] :=
  Classical.choose
    (exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH M p ⊥
      (heckeDiamondInputsHAll M ⊥))

theorem rationalTatePairingJH_spec :
    let B := rationalTatePairingJH M p
    (∀ (ℓ : ℕ) (hℓ : ℓ.Prime)
        (x y : TensorProduct ℤ_[p] ℚ_[p] (TateModule p (JH M ⊥))),
      B ((JH.tateEnd M ⊥ p
            (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
              heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ)).baseChange ℚ_[p] x) y =
        B x ((JH.tateEnd M ⊥ p
            (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
              heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ)).baseChange ℚ_[p] y)) ∧
    (∀ (d : (ZMod M)ˣ)
        (x y : TensorProduct ℤ_[p] ℚ_[p] (TateModule p (JH M ⊥))),
      B ((JH.tateEnd M ⊥ p (diamondHBar M ⊥ d)).baseChange ℚ_[p] x) y =
        B x ((JH.tateEnd M ⊥ p (diamondHBar M ⊥ d)).baseChange ℚ_[p] y)) ∧
    (∀ v, B v v = 0) ∧
    (∀ v, (∀ w, B v w = 0) → v = 0) ∧
    (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M), ℓ ≠ p →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ →
          ∀ x y : TensorProduct ℤ_[p] ℚ_[p] (TateModule p (JH M ⊥)),
            B ((JH.tateEnd M ⊥ p (diamondHBar M ⊥
                  (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))).baseChange
                ℚ_[p] ((JH.tateGaloisRep M ⊥ p σ).baseChange ℚ_[p] x))
              ((JH.tateGaloisRep M ⊥ p σ).baseChange ℚ_[p] y) =
            (ℓ : ℚ_[p]) * B x y) :=
  Classical.choose_spec
    (exists_diamondFrobeniusSimilitudePairing_rationalTateModule_jH M p ⊥
      (heckeDiamondInputsHAll M ⊥))

/-- The row-926 pairing transported to `RationalTateModule p (JOne M)`. -/
def pairingJOne :
    RationalTateModule p (JOne M) →ₗ[ℚ_[p]]
      RationalTateModule p (JOne M) →ₗ[ℚ_[p]] ℚ_[p] :=
  LinearMap.mk₂ ℚ_[p]
    (fun x y => rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x)
      (rationalTateEquivPic0Bot M p y))
    (fun x₁ x₂ y => by simp only [map_add, LinearMap.add_apply])
    (fun c x y => by simp only [map_smul, LinearMap.smul_apply])
    (fun x y₁ y₂ => by simp only [map_add])
    (fun c x y => by simp only [map_smul])

@[simp] theorem pairingJOne_apply (x y : RationalTateModule p (JOne M)) :
    pairingJOne M p x y =
      rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x) (rationalTateEquivPic0Bot M p y) :=
  rfl

theorem pairingJOne_self (x : RationalTateModule p (JOne M)) :
    pairingJOne M p x x = 0 := by
  simp only [pairingJOne_apply]
  exact (rationalTatePairingJH_spec M p).2.2.1 _

theorem pairingJOne_nondegenerate (x : RationalTateModule p (JOne M))
    (h : ∀ y, pairingJOne M p x y = 0) : x = 0 := by
  have hx : ∀ w : RationalTateModule p (JH M ⊥),
      rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x) w = 0 := by
    intro w
    obtain ⟨y, rfl⟩ := (rationalTateEquivPic0Bot M p).surjective w
    simpa only [pairingJOne_apply] using h y
  have hzero := (rationalTatePairingJH_spec M p).2.2.2.1 _ hx
  exact (rationalTateEquivPic0Bot M p).injective (by rw [hzero, map_zero])

/-- `rationalTateEquivPic0Bot` intertwines the Galois action on `J₁(M)` with that on
`J_H(M, ⊥)`. -/
theorem rationalTateEquivPic0Bot_galois
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (x : RationalTateModule p (JOne M)) :
    rationalTateEquivPic0Bot M p (rationalGaloisRep p (JOne M)
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x) =
      (JH.tateGaloisRep M ⊥ p σ).baseChange ℚ_[p]
        (rationalTateEquivPic0Bot M p x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    have hgal : tateEquivPic0Bot M p
        (TateModule.rep p (JOne M) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ y) =
        TateModule.rep p (JH M ⊥) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ
          (tateEquivPic0Bot M p y) := by
      refine Subtype.ext (funext fun n => ?_)
      rw [tateEquivPic0Bot_apply, tateEquivPic0Bot_apply]
      change pic0CongrJOneJH M (σ • ((y : ℕ → JOne M) n)) =
        σ • (pic0CongrJOneJH M ((y : ℕ → JOne M) n))
      exact pic0CongrJOneJH_galois_smul M σ _
    change a ⊗ₜ[ℤ_[p]] tateEquivPic0Bot M p
        (TateModule.rep p (JOne M) (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ y) =
      a ⊗ₜ[ℤ_[p]] (TateModule.rep p (JH M ⊥)
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ) (tateEquivPic0Bot M p y)
    rw [hgal]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The row-926 pairing on `J₁(M)` is self-adjoint for the rational Hecke generator
`T_ℓ` (transported from `J_H(M, ⊥)`). -/
theorem pairingJOne_heckeGenOne_selfAdjoint
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (x y : RationalTateModule p (JOne M)) :
    pairingJOne M p
        (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) x) y =
      pairingJOne M p x
        (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) y) := by
  have hx := rationalTateEquivPic0Bot_heckeGenOne M p hcomm ∅ ℓ hℓ (by simp) hℓM x
  have hy := rationalTateEquivPic0Bot_heckeGenOne M p hcomm ∅ ℓ hℓ (by simp) hℓM y
  have hT : tateGenOpH M ⊥ ∅ p (.T ℓ hℓ (by simp) hℓM) =
      JH.tateEnd M ⊥ p (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
        heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ) := by
    rw [tateGenOpH, genOpH_T]
  have hTb := congrArg (fun f : Module.End ℤ_[p] (TateModule p (JH M ⊥)) =>
    f.baseChange ℚ_[p]) hT
  have hxT : rationalTateEquivPic0Bot M p
      (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) x) =
      (JH.tateEnd M ⊥ p (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
        heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ)).baseChange ℚ_[p]
        (rationalTateEquivPic0Bot M p x) :=
    Eq.trans hx (LinearMap.congr_fun hTb (rationalTateEquivPic0Bot M p x))
  have hyT : rationalTateEquivPic0Bot M p
      (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) y) =
      (JH.tateEnd M ⊥ p (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
        heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ)).baseChange ℚ_[p]
        (rationalTateEquivPic0Bot M p y) :=
    Eq.trans hy (LinearMap.congr_fun hTb (rationalTateEquivPic0Bot M p y))
  calc
    pairingJOne M p (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) x) y
        = rationalTatePairingJH M p
            (rationalTateEquivPic0Bot M p
              (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) x))
            (rationalTateEquivPic0Bot M p y) := rfl
    _ = rationalTatePairingJH M p
          ((JH.tateEnd M ⊥ p (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
            heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ)).baseChange ℚ_[p]
              (rationalTateEquivPic0Bot M p x))
          (rationalTateEquivPic0Bot M p y) :=
          congrArg (fun z => rationalTatePairingJH M p z (rationalTateEquivPic0Bot M p y)) hxT
    _ = rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x)
          ((JH.tateEnd M ⊥ p (haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩;
            heckeOperatorHAlong (AlgebraicClosure ℚ) M ⊥ ℓ)).baseChange ℚ_[p]
              (rationalTateEquivPic0Bot M p y)) :=
          (rationalTatePairingJH_spec M p).1 ℓ hℓ _ _
    _ = rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x)
          (rationalTateEquivPic0Bot M p
            (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) y)) :=
          congrArg (fun z => rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x) z) hyT.symm
    _ = pairingJOne M p x (rationalHeckeRepOne p (JOne M) (heckeGenOne ⟨ℓ, hℓ⟩) y) := rfl

/-- The row-926 pairing on `J₁(M)` is self-adjoint for every rational diamond generator
`D_d` with `d` coprime to `M`. -/
theorem pairingJOne_diamondGen_selfAdjoint
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    (d : ℕ) (hd : d.Coprime M)
    (x y : RationalTateModule p (JOne M)) :
    pairingJOne M p
        (rationalHeckeRepOne p (JOne M) (diamondGen d) x) y =
      pairingJOne M p x
        (rationalHeckeRepOne p (JOne M) (diamondGen d) y) := by
  have hx := rationalTateEquivPic0Bot_diamondGen M p hcomm ∅ d hd x
  have hy := rationalTateEquivPic0Bot_diamondGen M p hcomm ∅ d hd y
  have hT : tateGenOpH M ⊥ ∅ p (.dia (ZMod.unitOfCoprime d hd)) =
      JH.tateEnd M ⊥ p (diamondHBar M ⊥ (ZMod.unitOfCoprime d hd)) := by
    rw [tateGenOpH, genOpH_dia]
  have hTb := congrArg (fun f : Module.End ℤ_[p] (TateModule p (JH M ⊥)) =>
    f.baseChange ℚ_[p]) hT
  have hxT : rationalTateEquivPic0Bot M p
      (rationalHeckeRepOne p (JOne M) (diamondGen d) x) =
      (JH.tateEnd M ⊥ p (diamondHBar M ⊥ (ZMod.unitOfCoprime d hd))).baseChange ℚ_[p]
        (rationalTateEquivPic0Bot M p x) :=
    Eq.trans hx (LinearMap.congr_fun hTb (rationalTateEquivPic0Bot M p x))
  have hyT : rationalTateEquivPic0Bot M p
      (rationalHeckeRepOne p (JOne M) (diamondGen d) y) =
      (JH.tateEnd M ⊥ p (diamondHBar M ⊥ (ZMod.unitOfCoprime d hd))).baseChange ℚ_[p]
        (rationalTateEquivPic0Bot M p y) :=
    Eq.trans hy (LinearMap.congr_fun hTb (rationalTateEquivPic0Bot M p y))
  calc
    pairingJOne M p (rationalHeckeRepOne p (JOne M) (diamondGen d) x) y
        = rationalTatePairingJH M p
            (rationalTateEquivPic0Bot M p
              (rationalHeckeRepOne p (JOne M) (diamondGen d) x))
            (rationalTateEquivPic0Bot M p y) := rfl
    _ = rationalTatePairingJH M p
          ((JH.tateEnd M ⊥ p (diamondHBar M ⊥ (ZMod.unitOfCoprime d hd))).baseChange
              ℚ_[p] (rationalTateEquivPic0Bot M p x))
          (rationalTateEquivPic0Bot M p y) :=
          congrArg (fun z => rationalTatePairingJH M p z (rationalTateEquivPic0Bot M p y)) hxT
    _ = rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x)
          ((JH.tateEnd M ⊥ p (diamondHBar M ⊥ (ZMod.unitOfCoprime d hd))).baseChange
              ℚ_[p] (rationalTateEquivPic0Bot M p y)) :=
          (rationalTatePairingJH_spec M p).2.1 _ _ _
    _ = rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x)
          (rationalTateEquivPic0Bot M p
            (rationalHeckeRepOne p (JOne M) (diamondGen d) y)) :=
          congrArg (fun z => rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x) z) hyT.symm
    _ = pairingJOne M p x (rationalHeckeRepOne p (JOne M) (diamondGen d) y) := rfl

/-- **Frobenius similitude of the row-926 pairing on `J₁(M)`.** For a prime
`ℓ ∤ M p`, a Frobenius element `σ` at `ℓ`, and the diamond `D_ℓ`,
`B(D_ℓ σ x, σ y) = ℓ * B(x, y)`. -/
theorem pairingJOne_frobenius_similitude
    (hcomm : ModularCurve.HeckeDiamondCommuteBar M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ)
    (x y : RationalTateModule p (JOne M)) :
    pairingJOne M p
        (rationalHeckeRepOne p (JOne M) (diamondGen ℓ)
          (rationalGaloisRep p (JOne M)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x))
        (rationalGaloisRep p (JOne M)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ y) =
      (ℓ : ℚ_[p]) * pairingJOne M p x y := by
  have hcop : ℓ.Coprime M := (Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM
  have hx0 := rationalTateEquivPic0Bot_diamondGen M p hcomm ∅ ℓ hcop
    (rationalGaloisRep p (JOne M)
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x)
  have hgalx := rationalTateEquivPic0Bot_galois M p σ x
  have hT : tateGenOpH M ⊥ ∅ p (.dia (ZMod.unitOfCoprime ℓ hcop)) =
      JH.tateEnd M ⊥ p (diamondHBar M ⊥ (ZMod.unitOfCoprime ℓ hcop)) := by
    rw [tateGenOpH, genOpH_dia]
  have hTb := congrArg (fun f : Module.End ℤ_[p] (TateModule p (JH M ⊥)) =>
    f.baseChange ℚ_[p]) hT
  have hxT : rationalTateEquivPic0Bot M p
        (rationalHeckeRepOne p (JOne M) (diamondGen ℓ)
          (rationalGaloisRep p (JOne M)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x)) =
      (JH.tateEnd M ⊥ p (diamondHBar M ⊥ (ZMod.unitOfCoprime ℓ hcop))).baseChange ℚ_[p]
        ((JH.tateGaloisRep M ⊥ p σ).baseChange ℚ_[p]
          (rationalTateEquivPic0Bot M p x)) :=
    (Eq.trans hx0 (LinearMap.congr_fun hTb _)).trans
      (congrArg (fun z => (JH.tateEnd M ⊥ p
        (diamondHBar M ⊥ (ZMod.unitOfCoprime ℓ hcop))).baseChange ℚ_[p] z) hgalx)
  have hyT : rationalTateEquivPic0Bot M p
        (rationalGaloisRep p (JOne M)
          (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ y) =
      (JH.tateGaloisRep M ⊥ p σ).baseChange ℚ_[p]
        (rationalTateEquivPic0Bot M p y) :=
    rationalTateEquivPic0Bot_galois M p σ y
  calc
    pairingJOne M p
        (rationalHeckeRepOne p (JOne M) (diamondGen ℓ)
          (rationalGaloisRep p (JOne M)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x))
        (rationalGaloisRep p (JOne M)
            (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ y)
        = rationalTatePairingJH M p
            (rationalTateEquivPic0Bot M p
              (rationalHeckeRepOne p (JOne M) (diamondGen ℓ)
                (rationalGaloisRep p (JOne M)
                  (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ x)))
            (rationalTateEquivPic0Bot M p
              (rationalGaloisRep p (JOne M)
                (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) σ y)) := rfl
    _ = rationalTatePairingJH M p
          ((JH.tateEnd M ⊥ p (diamondHBar M ⊥ (ZMod.unitOfCoprime ℓ hcop))).baseChange
              ℚ_[p] ((JH.tateGaloisRep M ⊥ p σ).baseChange ℚ_[p]
                (rationalTateEquivPic0Bot M p x)))
          ((JH.tateGaloisRep M ⊥ p σ).baseChange ℚ_[p]
            (rationalTateEquivPic0Bot M p y)) :=
          congrArg₂ (fun a b => rationalTatePairingJH M p a b) hxT hyT
    _ = (ℓ : ℚ_[p]) *
          rationalTatePairingJH M p (rationalTateEquivPic0Bot M p x)
            (rationalTateEquivPic0Bot M p y) :=
          (rationalTatePairingJH_spec M p).2.2.2.2 ℓ hℓ hℓM hℓp A hA σ hσ _ _
    _ = (ℓ : ℚ_[p]) * pairingJOne M p x y := rfl

end PairingJOne

end ModularCurve
