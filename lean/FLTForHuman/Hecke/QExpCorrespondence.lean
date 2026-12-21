/-
Layer 3 — the `X_H` Hecke correspondence `q`-expansion formula, proved purely
algebraically from the sealed witness in `ModularCurveBridgeData`.

For a level witness at the degeneracy maps `α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ)`
and any regular differential `ω ∈ FirstKind (XH M H)`,

```
(diffQExp (correspondence β α ω)).coeff n =
  (diffQExp ω).coeff (n * ℓ) +
    ℓ * (if ℓ ∣ n then
      (diffQExp (pullbackAlong (diamondAut d_ℓ) ω)).coeff (n / ℓ) else 0)
```

where `d_ℓ` is the prime-to-`M` unit `ℓ mod M`.  The coefficient identity is the
one packaged by `HeckeLevelWitness.coeff_identity`; the `diamondAut` form follows
from `ModularCurveBridgeData.heckeLevelWitness_diamond`.  No analysis, Riemann
surface, `QExpandNorm`, or base-change machinery is imported here.
-/
import FLTForHuman.ModularCurve.ModularCurveBridgeInterface

set_option autoImplicit false

noncomputable section

open AlgebraicCurve
open scoped MatrixGroups

namespace ModularCurve

namespace Hecke

/-- **The `X_H` correspondence `q`-expansion formula.**  Coefficient form, for an
arbitrary Kähler differential `ω`. -/
theorem diffQExp_correspondence_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (B : ModularCurveBridgeData M H)
    (α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ))
    (hα : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ))
    (hβ : ∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ))
    (ω : Ω[XH M H⁄ℂ]) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence β α ω)).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ω).coeff (n * ℓ) +
        (ℓ : ℂ) *
          (if (ℓ : ℤ) ∣ n then
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.pullbackAlong
                (B.diamondAut (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)).toAlgHom ω)).coeff
              (n / ℓ)
          else 0) := by
  let h : HeckeLevelWitness M H ℓ α β :=
    B.heckeLevelWitness ℓ hℓ hℓM α β hα hβ
  have hd : h.diamond = B.diamondAut (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) :=
    B.heckeLevelWitness_diamond ℓ hℓ hℓM α β hα hβ
  have hc := h.coeff_identity ω n
  simpa [hd] using hc

/-- The same correspondence formula stated for a regular differential
`ω : FirstKind (XH M H)`. -/
theorem diffQExp_correspondenceFirstKind_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (B : ModularCurveBridgeData M H)
    (α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ))
    (hα : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ))
    (hβ : ∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ))
    (ω : FirstKind (XH M H)) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence β α (ω : Ω[XH M H⁄ℂ]))).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          (ω : Ω[XH M H⁄ℂ])).coeff (n * ℓ) +
        (ℓ : ℂ) *
          (if (ℓ : ℤ) ∣ n then
            (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
              (Differential.pullbackAlong
                (B.diamondAut (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)).toAlgHom
                (ω : Ω[XH M H⁄ℂ]))).coeff (n / ℓ)
          else 0) :=
  diffQExp_correspondence_coeff M H hℓ hℓM B α β hα hβ (ω : Ω[XH M H⁄ℂ]) n

/-- Corollary on the canonical `j`-differential `f • D j`: the diamond-twisted
term simplifies via `ModularCurveBridgeData.diffQExp_diamondAut`.  This records the
explicit diamond coefficient calculation used together with `rootSum_coeff` and
`diffQExp_pullbackAlong` in the witness identity. -/
theorem diffQExp_correspondence_smul_D_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (B : ModularCurveBridgeData M H)
    (α β : XH M H →ₐ[ℂ] XHTop M H (M * ℓ))
    (hα : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ))
    (hβ : ∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ ℓ (x : LaurentSeries ℂ))
    (f : XH M H) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence β α
          (f • KaehlerDifferential.D ℂ (XH M H) (cuspJqXH M H)))).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          (f • KaehlerDifferential.D ℂ (XH M H) (cuspJqXH M H))).coeff (n * ℓ) +
        (ℓ : ℂ) *
          (if (ℓ : ℤ) ∣ n then
            (((B.diamondAut (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f : XH M H) :
                  LaurentSeries ℂ) *
                qEuler ℂ (cuspJqXH M H : LaurentSeries ℂ)).coeff (n / ℓ)
          else 0) := by
  rw [diffQExp_correspondence_coeff M H hℓ hℓM B α β hα hβ
    (f • KaehlerDifferential.D ℂ (XH M H) (cuspJqXH M H)) n]
  by_cases hdiv : (ℓ : ℤ) ∣ n
  · rw [ite_eq_left hdiv, ite_eq_left hdiv,
      B.diffQExp_diamondAut (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f]
  · rw [ite_eq_right hdiv, ite_eq_right hdiv]

/-- **The `X_H` correspondence `q`-expansion formula at `q ∣ M`.**  There is no
diamond term: the correspondence acts on coefficients by `n ↦ n * q`. -/
theorem diffQExp_correspondenceDvd_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M)
    (B : ModularCurveBridgeData M H)
    (α β : XH M H →ₐ[ℂ] XHTop M H (M * q))
    (hα : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ))
    (hβ : ∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ))
    (ω : Ω[XH M H⁄ℂ]) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence β α ω)).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) ω).coeff (n * q) :=
  (B.heckeLevelWitnessDvd q hq hqM α β hα hβ).coeff_identity ω n

/-- The same `q ∣ M` correspondence formula for a regular differential
`ω : FirstKind (XH M H)`. -/
theorem diffQExp_correspondenceDvdFirstKind_coeff
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {q : ℕ} [NeZero q]
    (hq : q.Prime) (hqM : q ∣ M)
    (B : ModularCurveBridgeData M H)
    (α β : XH M H →ₐ[ℂ] XHTop M H (M * q))
    (hα : ∀ x : XH M H, (α x : LaurentSeries ℂ) = (x : LaurentSeries ℂ))
    (hβ : ∀ x : XH M H, (β x : LaurentSeries ℂ) = qExpand ℂ q (x : LaurentSeries ℂ))
    (ω : FirstKind (XH M H)) (n : ℤ) :
    (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
        (Differential.correspondence β α (ω : Ω[XH M H⁄ℂ]))).coeff n =
      (diffQExp (laurentBaseChange ℂ (xHFunctionField M H))
          (ω : Ω[XH M H⁄ℂ])).coeff (n * q) :=
  diffQExp_correspondenceDvd_coeff M H hq hqM B α β hα hβ (ω : Ω[XH M H⁄ℂ]) n

end Hecke

end ModularCurve

end
