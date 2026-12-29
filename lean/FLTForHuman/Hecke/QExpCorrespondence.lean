/-
Layer 3 — the `X_H` Hecke correspondence `q`-expansion formula, proved purely
algebraically from the public level witness in `Modular/Interface/HeckeWitness.lean`.

For the standard degeneracy maps
`α = heckeAlphaHBar ℂ M H ℓ` and `β = heckeBetaHBar ℂ M H ℓ` and any Kähler
differential `ω ∈ Ω[X_H(M)/ℂ]`,

```
(diffQExp (correspondence β α ω)).coeff n =
  (diffQExp ω).coeff (n * ℓ) +
    ℓ * (if ℓ ∣ n then
      (diffQExp (pullbackAlong (diamondAutXH d_ℓ) ω)).coeff (n / ℓ) else 0)
```

where `d_ℓ` is the prime-to-`M` unit `ℓ mod M`.  The coefficient identity is
`HeckeLevelWitness.coeff_identity`; the diamond automorphism form follows from
`heckeLevelWitness_diamond`.  No analysis or `QExpandNorm` is imported here.
-/
module

public import FLTForHuman.Modular.Interface.CuspOrder
public import FLTForHuman.Modular.Interface.DiamondDictionary
public import FLTForHuman.Modular.Interface.HeckeWitness
public import FLTForHuman.Modular.Series.QExpCalculus
public import FLTForHuman.ModularCurve.XH.Curve

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped MatrixGroups

namespace ModularCurve

namespace Hecke

/-- **The `X_H` correspondence `q`-expansion formula.**  Coefficient form, for an
arbitrary Kähler differential `ω`, using the standard degeneracy maps. -/
theorem diffQExp_correspondence_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (ω : Ω[XH M H⁄ℂ]) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence
          (ModularCurve.heckeBetaHBar ℂ M H ℓ)
          (ModularCurve.heckeAlphaHBar ℂ M H ℓ) ω)).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ω).coeff (n * ℓ) +
        (ℓ : ℂ) *
          (if (ℓ : ℤ) ∣ n then
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.pullbackAlong
                (diamondAutXH M H (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)).toAlgHom ω)).coeff
              (n / ℓ)
          else 0) := by
  have h := (heckeLevelWitness_standard M H ℓ hℓ hℓM).coeff_identity ω n
  have hd := heckeLevelWitness_diamond M H ℓ hℓ hℓM
  simpa [hd] using h

/-- The same correspondence formula stated for a regular differential
`ω : FirstKind (XH M H)`. -/
theorem diffQExp_correspondenceFirstKind_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (ω : FirstKind (XH M H)) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence
          (ModularCurve.heckeBetaHBar ℂ M H ℓ)
          (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
          (ω : Ω[XH M H⁄ℂ]))).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          (ω : Ω[XH M H⁄ℂ])).coeff (n * ℓ) +
        (ℓ : ℂ) *
          (if (ℓ : ℤ) ∣ n then
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.pullbackAlong
                (diamondAutXH M H (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)).toAlgHom
                (ω : Ω[XH M H⁄ℂ]))).coeff (n / ℓ)
          else 0) :=
  diffQExp_correspondence_coeff M H hℓ hℓM (ω : Ω[XH M H⁄ℂ]) n

/-- Corollary on the canonical `j`-differential `f • D j`: the diamond-twisted
term simplifies via `diffQExp_diamondAut`. -/
theorem diffQExp_correspondence_smul_D_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (f : XH M H) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence
          (ModularCurve.heckeBetaHBar ℂ M H ℓ)
          (ModularCurve.heckeAlphaHBar ℂ M H ℓ)
          (f • KaehlerDifferential.D ℂ (XH M H) (cuspJqXH M H)))).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          (f • KaehlerDifferential.D ℂ (XH M H) (cuspJqXH M H))).coeff (n * ℓ) +
        (ℓ : ℂ) *
          (if (ℓ : ℤ) ∣ n then
            (((diamondAutXH M H (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f : XH M H) :
                  LaurentSeries ℂ) *
                qEuler ℂ (cuspJqXH M H : LaurentSeries ℂ)).coeff (n / ℓ)
          else 0) := by
  rw [diffQExp_correspondence_coeff M H hℓ hℓM
    (f • KaehlerDifferential.D ℂ (XH M H) (cuspJqXH M H)) n]
  by_cases hdiv : (ℓ : ℤ) ∣ n
  · rw [ite_eq_left hdiv, ite_eq_left hdiv,
      diffQExp_diamondAut M H (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f]
  · rw [ite_eq_right hdiv, ite_eq_right hdiv]

/-- **The `X_H` correspondence `q`-expansion formula at `q ∣ M`.**  There is no
diamond term: the correspondence acts on coefficients by `n ↦ n * q`. -/
theorem diffQExp_correspondenceDvd_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M)
    (ω : Ω[XH M H⁄ℂ]) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence
          (ModularCurve.heckeBetaHBar ℂ M H q)
          (ModularCurve.heckeAlphaHBar ℂ M H q) ω)).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ω).coeff (n * q) :=
  (heckeLevelWitnessDvd_standard M H q hq hqM).coeff_identity ω n

/-- The same `q ∣ M` correspondence formula for a regular differential
`ω : FirstKind (XH M H)`. -/
theorem diffQExp_correspondenceDvdFirstKind_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M)
    (ω : FirstKind (XH M H)) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence
          (ModularCurve.heckeBetaHBar ℂ M H q)
          (ModularCurve.heckeAlphaHBar ℂ M H q)
          (ω : Ω[XH M H⁄ℂ]))).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          (ω : Ω[XH M H⁄ℂ])).coeff (n * q) :=
  diffQExp_correspondenceDvd_coeff M H hq hqM (ω : Ω[XH M H⁄ℂ]) n

end Hecke

end ModularCurve

end
