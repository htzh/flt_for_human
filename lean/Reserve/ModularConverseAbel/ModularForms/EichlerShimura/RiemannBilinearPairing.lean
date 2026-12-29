/-
  The Petersson pairing detects the period lattice: `I * pet Γ f g` lies in the period lattice
  of `Γ` if and only if every real period of `f` is an integer.

  This closes the pairing row from the boundary unfolding and the two Riemann bilinear
  representations. The `⇐` direction decomposes an integral parabolic hom as an integral linear
  combination of periods at the `T`- and `S`-cocycles, represents it by `bilRe_int`, and uses
  `eq_of_pet_eq` to identify the resulting cusp form with `f`. The `⇒` direction sends each
  lattice element to the corresponding integral parabolic hom via the 810 row and applies
  `bilRe_int` again.

  spec-pin: Theorems/Thm_ModularCurve_petersson_mem_periodLatticeOf_iff_re_periodOf_int.lean
  spec-pin: P2M/Sol/S_ModularCurve_petersson_mem_periodLatticeOf_iff_re_periodOf_int.lean
-/
module

public import Reserve.HeckeRefactor.PeterssonPeriodPairing
public import Reserve.ModularConverseAbel.ModularCurve.Analytic.RiemannBilinear
public import Reserve.ModularConverseAbel.ModularCurve.Analytic.RiemannBilinearIntegrality
public import Reserve.ModularConverseAbel.ModularCurve.Analytic.RiemannBilinearPeriodOf

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups ComplexConjugate

namespace ModularCurve

namespace Ws49

namespace RiemannFormIntegralityOf

open ModularCurve.Period

section Tiling

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)

local notation "Q" => SL(2, ℤ) ⧸ Γ
local notation "V" => CuspForm Γ 2

@[reducible] noncomputable def fintypeQ : Fintype Q := Subgroup.fintypeQuotientOfFiniteIndex

attribute [local instance] fintypeQ

private noncomputable def gT (q : Q) : Γ :=
  ⟨(Quotient.out (ModularGroup.T • q))⁻¹ * ModularGroup.T * Quotient.out q,
    PoincareDualIntegrality.gam_mem ModularGroup.T q⟩

private noncomputable def gS (q : Q) : Γ :=
  ⟨(Quotient.out (ModularGroup.S • q))⁻¹ * ModularGroup.S * Quotient.out q,
    PoincareDualIntegrality.gam_mem ModularGroup.S q⟩

omit [Γ.FiniteIndex] in
private theorem gT_coe (q : Q) : ((gT Γ q : Γ) : SL(2, ℤ)) =
    (Quotient.out (ModularGroup.T • q))⁻¹ * ModularGroup.T * Quotient.out q := rfl

omit [Γ.FiniteIndex] in
private theorem gS_coe (q : Q) : ((gS Γ q : Γ) : SL(2, ℤ)) =
    (Quotient.out (ModularGroup.S • q))⁻¹ * ModularGroup.S * Quotient.out q := rfl

private noncomputable def Gp (g : V) (q : Q) (z : ℂ) : ℂ :=
  g ((Quotient.out q)⁻¹ • ofComplex z) /
    denom (((Quotient.out q)⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (ofComplex z) ^ 2

omit [Γ.FiniteIndex] in
private theorem Gp_spec (g : V) : ∀ (q : Q) (z : ℂ), Gp Γ g q z = g ((Quotient.out q)⁻¹ • ofComplex z) /
    denom (((Quotient.out q)⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) (ofComplex z) ^ 2 := fun _ _ => rfl

private noncomputable def ray (g : V) (q : Q) : ℂ :=
  ∫ y in Set.Ioi (Real.sqrt 3 / 2), Gp Γ g q (-(1 / 2) + y * Complex.I)

private noncomputable def arc (g : V) (q : Q) : ℂ :=
  ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
    Gp Γ g q (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I))

private noncomputable def PD (c d : Q → ℂ) (g : V) : ℂ :=
  Complex.I * ∑ q : Q, c q * ray Γ g q + 1 / 2 * ∑ q : Q, d q * arc Γ g q

private theorem PD_add (c d c' d' : Q → ℂ) (g : V) :
    PD Γ (c + c') (d + d') g = PD Γ c d g + PD Γ c' d' g := by
  simp only [PD, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private theorem PD_zero (g : V) : PD Γ 0 0 g = 0 := by
  simp [PD]

private theorem PD_neg (c d : Q → ℂ) (g : V) : PD Γ (-c) (-d) g = -PD Γ c d g := by
  simp only [PD, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

private theorem PD_congr {c d c' d' : Q → ℂ} (hc : ∀ q, c q = c' q) (hd : ∀ q, d q = d' q) (g : V) :
    PD Γ c d g = PD Γ c' d' g := by
  rw [show c = c' from funext hc, show d = d' from funext hd]

private noncomputable def PDZ (φ : Additive Γ →+ ℤ) (g : V) : ℂ :=
  PD Γ (fun q => ((φ (Additive.ofMul (gT Γ q)) : ℤ) : ℂ))
    (fun q => ((φ (Additive.ofMul (gS Γ q)) : ℤ) : ℂ)) g

private theorem PDZ_add (φ ψ : Additive Γ →+ ℤ) (g : V) : PDZ Γ (φ + ψ) g = PDZ Γ φ g + PDZ Γ ψ g := by
  rw [PDZ, PDZ, PDZ, ← PD_add]
  refine PD_congr Γ (fun q => ?_) (fun q => ?_) g <;> simp

private theorem PDZ_zero (g : V) : PDZ Γ 0 g = 0 := by
  rw [PDZ, ← PD_zero Γ g]
  refine PD_congr Γ (fun q => ?_) (fun q => ?_) g <;> simp

private theorem PDZ_neg (φ : Additive Γ →+ ℤ) (g : V) : PDZ Γ (-φ) g = -PDZ Γ φ g := by
  rw [PDZ, PDZ, ← PD_neg]
  refine PD_congr Γ (fun q => ?_) (fun q => ?_) g <;> simp

private theorem sum_half_split (a b r : Q → ℂ) :
    ∑ q : Q, (a q + b q) / 2 * r q = 1 / 2 * ∑ q : Q, a q * r q + 1 / 2 * ∑ q : Q, b q * r q := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

include hneg in

private theorem bilRe (k g : V) :
    Complex.I * pet Γ k g =
      PD Γ (fun q => ((ModularCurve.periodOf Γ (gT Γ q) k).re : ℂ))
        (fun q => ((ModularCurve.periodOf Γ (gS Γ q) k).re : ℂ)) g := by
  have hB := ModularCurve.integral_petersson_gammaFundamentalSet_eq_sum_conj_periodOf_mul_edgeIntegral
    Γ hneg k g (gT Γ) (gS Γ) (gT_coe Γ) (gS_coe Γ) (Gp Γ g) (Gp_spec Γ g)
  have hH := ModularCurve.sum_periodOf_mul_edgeIntegral_eq_zero
    Γ hneg k g (gT Γ) (gS Γ) (gT_coe Γ) (gS_coe Γ) (Gp Γ g) (Gp_spec Γ g)
  simp only [PD, pet, ray, arc, Complex.re_eq_add_conj]
  rw [sum_half_split, sum_half_split]
  change Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
      UpperHalfPlane.petersson 2 k g τ) = _
  linear_combination hB - (1 / 2 : ℂ) * hH

include hneg in

private theorem bilRe_int (k g : V) (φ : Additive Γ →+ ℤ)
    (hk : ∀ γ : Γ, (ModularCurve.periodOf Γ γ k).re = ((φ (Additive.ofMul γ) : ℤ) : ℝ)) :
    Complex.I * pet Γ k g = PDZ Γ φ g := by
  rw [bilRe Γ hneg, PDZ]
  refine PD_congr Γ (fun q => ?_) (fun q => ?_) g
  · rw [hk]; norm_cast
  · rw [hk]; norm_cast

end Tiling

end RiemannFormIntegralityOf

end Ws49

end ModularCurve

open ModularCurve.Ws49.RiemannFormIntegralityOf ModularCurve.Period in
theorem ModularCurve.petersson_mem_periodLatticeOf_iff_re_periodOf_int
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ)
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (f : CuspForm Γ 2) :
    (∃ Λ ∈ ModularCurve.periodLatticeOf Γ, ∀ g : CuspForm Γ 2,
        Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
          UpperHalfPlane.petersson 2 f g τ) = Λ g) ↔
      ∀ γ : Γ, ∃ m : ℤ, (ModularCurve.periodOf Γ γ f).re = m := by
  let : Fintype (SL(2, ℤ) ⧸ Γ) := fintypeQ Γ
  obtain ⟨hmul, hpar⟩ := period_mul_and_parabolic Γ
  constructor
  ·
    rintro ⟨Λ, hΛ, hfΛ⟩

    have key : ∀ Λ ∈ ModularCurve.periodLatticeOf Γ,
        ∃ φ : Additive Γ →+ ℤ,
          IsParabolicHom Γ φ ∧
            ∀ g, PDZ Γ φ g = Λ g := by
      intro Λ hΛ
      induction hΛ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨δ, rfl⟩ := hx
        obtain ⟨φ, hφ, hφδ⟩ :=
          ModularCurve.exists_isParabolicHom_sum_intCast_mul_edgeIntegral_eq_periodOf
            Γ hneg (gT Γ) (gS Γ) (gT_coe Γ) (gS_coe Γ) δ
        exact ⟨φ, hφ, fun g => hφδ g (Gp Γ g) (Gp_spec Γ g)⟩
      | zero => exact ⟨0, fun _ _ => rfl, fun g => by rw [PDZ_zero]; rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨φ, hφ, hφx⟩ := hx
        obtain ⟨ψ, hψ, hψy⟩ := hy
        refine ⟨φ + ψ, fun γ hγ => ?_, fun g => ?_⟩
        · rw [AddMonoidHom.add_apply, hφ γ hγ, hψ γ hγ, add_zero]
        · rw [PDZ_add, hφx, hψy]; rfl
      | smul n x _ hx =>
        obtain ⟨φ, hφ, hφx⟩ := hx
        refine ⟨n • φ, fun γ hγ => ?_, fun g => ?_⟩
        · rw [AddMonoidHom.smul_apply, hφ γ hγ, smul_zero]
        · rw [LinearMap.smul_apply]
          induction n using Int.induction_on with
          | zero => rw [zero_smul, zero_smul, PDZ_zero]
          | succ m ih => rw [add_smul, one_smul, PDZ_add, ih, add_smul, one_smul, hφx]
          | pred m ih =>
            rw [sub_smul, one_smul, sub_eq_add_neg, PDZ_add, PDZ_neg, ih, sub_smul, one_smul,
              hφx, sub_eq_add_neg]
    obtain ⟨φ, hφ, hφΛ⟩ := key Λ hΛ

    let φR : Additive Γ →+ ℝ := (Int.castAddHom ℝ).comp φ
    have hφR : IsParabolicHom Γ φR := fun γ hγ => by
      simp [φR, hφ γ hγ]
    obtain ⟨k, hk⟩ := exists_cuspForm_re_period_eq Γ hΓ φR hφR
    have hk' : ∀ γ, (ModularCurve.periodOf Γ γ k).re = ((φ (Additive.ofMul γ) : ℤ) : ℝ) := fun γ => by
      rw [hk]; rfl

    have hkf : k = f := by
      refine eq_of_pet_eq Γ k f fun g => ?_
      have e1 := bilRe_int Γ hneg k g φ hk'
      have e2 := hfΛ g
      rw [hφΛ] at e1
      change Complex.I * pet Γ f g = Λ g at e2
      exact mul_left_cancel₀ Complex.I_ne_zero (e1.trans e2.symm)
    intro γ
    exact ⟨φ (Additive.ofMul γ), by rw [← hkf, hk']⟩
  ·
    intro h
    choose m hm using h
    let φ : Additive Γ →+ ℤ :=
      { toFun := fun x => m (Additive.toMul x)
        map_zero' := by
          have h1 : (ModularCurve.periodOf Γ (1 : Γ) f).re = 0 := by
            rw [hpar 1 (by simp), LinearMap.zero_apply, Complex.zero_re]
          have := hm 1
          rw [h1] at this
          change m 1 = 0
          exact_mod_cast this.symm
        map_add' := fun x y => by
          change m (Additive.toMul x * Additive.toMul y) = m (Additive.toMul x) + m (Additive.toMul y)
          have := hm (Additive.toMul x * Additive.toMul y)
          rw [hmul, LinearMap.add_apply, Complex.add_re, hm, hm] at this
          exact_mod_cast this.symm }
    have hφm : ∀ γ, φ (Additive.ofMul γ) = m γ := fun γ => rfl
    have hφ : IsParabolicHom Γ φ := fun γ hγ => by
      have := hm γ
      rw [hpar γ hγ, LinearMap.zero_apply, Complex.zero_re] at this
      rw [hφm]
      exact_mod_cast this.symm
    obtain ⟨Λ, hΛ, hΛφ⟩ :=
      ModularCurve.exists_mem_periodLatticeOf_eq_sum_intCast_mul_edgeIntegral_of_isParabolicHom
        Γ hneg (gT Γ) (gS Γ) (gT_coe Γ) (gS_coe Γ) φ hφ
    refine ⟨Λ, hΛ, fun g => ?_⟩
    have e1 := bilRe_int Γ hneg f g φ (fun γ => by rw [hφm, hm])
    have e2 := hΛφ g (Gp Γ g) (Gp_spec Γ g)
    change Complex.I * pet Γ f g = Λ g
    rw [e1, ← e2]
    rfl
