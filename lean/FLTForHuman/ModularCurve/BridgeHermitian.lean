/-
# A diagonal positive-definite Hermitian form for the bridge

The rebuilt Hecke layer needs the two adjoint-compatibility fields of
`ModularCurveBridgeData`:

* unitarity of the diamond operators;
* the `T_ℓ` adjoint law against the diamond inverse.

This module builds a positive-definite Hermitian form on `FirstKind (XH M H)` from
the primitive-form eigenbasis of `S₂(Γ_H(M))` (the legacy Atkin–Lehner–Li basis
`CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply`)
and the period-normalized dictionary `E : S₂(Γ_H(M)) ≃ H⁰(X_H, Ω¹)`.  In that basis
the diamond operators are diagonal with unit-modulus eigenvalues, and the `T_ℓ`
eigenvalues satisfy the Hecke conjugation law `conj a_ℓ = ε(ℓ)⁻¹ a_ℓ`; hence both
adjoint laws hold by diagonal coefficient computation.

The orientation of the Hecke law is the inverse-diamond one: for the primitive basis,
`diamondOp d` has eigenvalue `ε(d)`, while the conjugation law reads
`conj a_ℓ = ε(ℓ)⁻¹ a_ℓ`, so the adjoint of `T_ℓ` is `T_ℓ ∘ diamondOp d_ℓ⁻¹`.
-/
import FLTForHuman.ModularCurve.ModularCurveBridgeInterface
import FLTForHuman.ModularForms.PrimitiveFormBasis
import FLTForHuman.ModularForms.Analytic.HeckeEigenvalueConj
import FLTForHuman.Hecke.CuspFormHecke

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve
open scoped MatrixGroups ComplexConjugate

namespace ModularCurve
namespace BridgeHermitian

/-! ## The diagonal form attached to a complex basis -/

private noncomputable def basisForm {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (x y : W) : ℂ :=
  ∑ i, b.repr x i * conj (b.repr y i)

private lemma basisForm_add_left {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W)
    (x x' y : W) :
    basisForm b (x + x') y = basisForm b x y + basisForm b x' y := by
  simp only [basisForm, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

private lemma basisForm_smul_left {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W)
    (c : ℂ) (x y : W) :
    basisForm b (c • x) y = c * basisForm b x y := by
  simp only [basisForm, map_smul, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private lemma basisForm_conj_symm {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (x y : W) :
    basisForm b y x = conj (basisForm b x y) := by
  rw [basisForm, basisForm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

private lemma basisForm_self_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (x : W) :
    basisForm b x x = ((∑ i, Complex.normSq (b.repr x i) : ℝ) : ℂ) := by
  rw [basisForm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj]

private lemma basisForm_self_nonneg {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (x : W) :
    0 ≤ (basisForm b x x).re ∧ (basisForm b x x).im = 0 := by
  rw [basisForm_self_eq]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

private lemma basisForm_eq_zero_of_self_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (x : W)
    (hx : basisForm b x x = 0) : x = 0 := by
  rw [basisForm_self_eq] at hx
  have hsum : (∑ i, Complex.normSq (b.repr x i) : ℝ) = 0 := by
    exact_mod_cast hx
  have hzero : ∀ i, Complex.normSq (b.repr x i) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Complex.normSq_nonneg (b.repr x j))).mp hsum i (Finset.mem_univ i)
  have hrepr : b.repr x = 0 := by
    ext i
    exact Complex.normSq_eq_zero.mp (hzero i)
  exact b.repr.injective (by rw [hrepr, map_zero])

/-! ## A diagonal operator in a basis -/

private lemma basisForm_diagonal_operator {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (L : W →ₗ[ℂ] W) (c : ι → ℂ)
    (hL : ∀ i, L (b i) = c i • b i) (x : W) (i : ι) :
    b.repr (L x) i = c i * b.repr x i := by
  classical
  calc
    b.repr (L x) i =
        (∑ j : ι, b.repr x j • b.repr (L (b j))) i := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul]
    _ = (∑ j : ι, b.repr x j • (c j • b.repr (b j))) i := by
      simp only [hL, map_smul]
    _ = (∑ j : ι, (b.repr x j * c j) • b.repr (b j)) i := by
      simp only [smul_smul]
    _ = (∑ j : ι, (b.repr x j * c j) • Finsupp.single j (1 : ℂ)) i := by
      simp only [Module.Basis.repr_self]
    _ = ∑ j : ι, b.repr x j * c j * (if j = i then (1 : ℂ) else 0) := by
      simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
    _ = b.repr x i * c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        simp at hi
    _ = c i * b.repr x i := by ring

private lemma basisForm_eq_sum_coeffs {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (x y : W) :
    basisForm b x y = ∑ i, b.repr x i * conj (b.repr y i) := rfl

private lemma basisForm_diagonal_pullback {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W)
    (L₁ L₂ : W →ₗ[ℂ] W) (c d : ι → ℂ)
    (h₁ : ∀ i, L₁ (b i) = c i • b i) (h₂ : ∀ i, L₂ (b i) = d i • b i)
    (x y : W) :
    basisForm b (L₁ x) (L₂ y) =
      ∑ i, c i * conj (d i) * (b.repr x i * conj (b.repr y i)) := by
  rw [basisForm_eq_sum_coeffs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basisForm_diagonal_operator b L₁ c h₁ x i,
    basisForm_diagonal_operator b L₂ d h₂ y i, map_mul]
  ring

/-! ## The primitive eigenbasis form on `FirstKind (XH M H)` -/

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

private lemma character_inv_apply (χ : DirichletCharacter ℂ M) (u : (ZMod M)ˣ) :
    χ ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = (χ (u : ZMod M))⁻¹ := by
  have hmul : χ ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * χ (u : ZMod M) = 1 := by
    rw [← map_mul]
    have hunit : ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (u : ZMod M) = 1 := by
      simp
    rw [hunit, map_one]
  have hmul' : χ (u : ZMod M) * χ ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
    rw [mul_comm]; exact hmul
  exact eq_inv_of_mul_eq_one_right hmul'

private lemma character_conj_eq_inv (χ : DirichletCharacter ℂ M) (u : (ZMod M)ˣ) :
    conj (χ (u : ZMod M)) = (χ (u : ZMod M))⁻¹ := by
  have hnorm : ‖χ (u : ZMod M)‖ = 1 := χ.unit_norm_eq_one u
  have hmul : χ (u : ZMod M) * conj (χ (u : ZMod M)) = 1 := by
    rw [Complex.mul_conj', hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

theorem exists_diagonalHermitian
    (E : SH M H ≃ₗ[ℂ] FirstKind (XH M H)) :
    ∃ h : FirstKind (XH M H) → FirstKind (XH M H) → ℂ,
      (∀ (θ₁ θ₁' θ₂ : FirstKind (XH M H)),
        h (θ₁ + θ₁') θ₂ = h θ₁ θ₂ + h θ₁' θ₂) ∧
      (∀ (c : ℂ) (θ₁ θ₂ : FirstKind (XH M H)),
        h (c • θ₁) θ₂ = c * h θ₁ θ₂) ∧
      (∀ (θ₁ θ₂ : FirstKind (XH M H)), h θ₂ θ₁ = conj (h θ₁ θ₂)) ∧
      (∀ θ : FirstKind (XH M H), 0 ≤ (h θ θ).re ∧ (h θ θ).im = 0) ∧
      (∀ θ : FirstKind (XH M H), h θ θ = 0 → θ = 0) ∧
      (∀ (d : (ZMod M)ˣ) (f₁ f₂ : SH M H),
        h (E (CuspForm.diamondLinH 2 d f₁)) (E (CuspForm.diamondLinH 2 d f₂)) =
          h (E f₁) (E f₂)) ∧
      (∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
        (T : SH M H →ₗ[ℂ] SH M H),
        (∀ (f : SH M H) (n : ℕ),
          (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
            (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
              (ℓ : ℂ) *
                (if ℓ ∣ n then
                  (UpperHalfPlane.qExpansion 1
                    (⇑(CuspForm.diamondLinH 2
                      (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                        UpperHalfPlane → ℂ)).coeff (n / ℓ)
                else 0)) →
        ∀ (f₁ f₂ : SH M H),
          h (E (T f₁)) (E f₂) =
            h (E f₁)
              (E (T (CuspForm.diamondLinH 2
                (CohCarrier.unitOfPrimeNotDvd hℓ hℓM)⁻¹ f₂)))) := by
  classical
  obtain ⟨n, L, hL, ε, g, G, hprim, _hsep, _hu, _hG, hli, hspan, hT, hD, _hU⟩ :=
    CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
      M H 2
  let ι := Σ i : Fin n, ↥(Nat.divisors (M / L i))
  let b : Module.Basis ι ℂ (SH M H) :=
    Module.Basis.mk (v := fun x : ι => G x.1 (x.2 : ℕ)) hli (by rw [hspan])
  have hb_apply : ∀ x : ι, b x = G x.1 (x.2 : ℕ) := by
    intro x
    simp [b]
  let h : FirstKind (XH M H) → FirstKind (XH M H) → ℂ :=
    fun θ₁ θ₂ => basisForm b (E.symm θ₁) (E.symm θ₂)
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ₁ θ₁' θ₂
    change basisForm b (E.symm (θ₁ + θ₁')) (E.symm θ₂) =
      basisForm b (E.symm θ₁) (E.symm θ₂) + basisForm b (E.symm θ₁') (E.symm θ₂)
    rw [map_add, basisForm_add_left]
  · intro c θ₁ θ₂
    change basisForm b (E.symm (c • θ₁)) (E.symm θ₂) =
      c * basisForm b (E.symm θ₁) (E.symm θ₂)
    rw [map_smul, basisForm_smul_left]
  · intro θ₁ θ₂
    exact basisForm_conj_symm b (E.symm θ₁) (E.symm θ₂)
  · intro θ
    exact basisForm_self_nonneg b (E.symm θ)
  · intro θ hzero
    apply E.symm.injective
    have hzero' : basisForm b (E.symm θ) (E.symm θ) = 0 := hzero
    rw [basisForm_eq_zero_of_self_eq_zero b (E.symm θ) hzero', map_zero]
  · intro d f₁ f₂
    have hd_coeff : ∀ (u : (ZMod M)ˣ) (f : SH M H) (i : ι),
        b.repr (CuspForm.diamondLinH 2 u f) i =
          DirichletCharacter.changeLevel (hL i.1) (ε i.1) (u : ZMod M) * b.repr f i := by
      intro u f i
      refine basisForm_diagonal_operator b (CuspForm.diamondLinH 2 u)
        (fun x : ι => DirichletCharacter.changeLevel (hL x.1) (ε x.1) (u : ZMod M)) ?_ f i
      intro x
      rw [hb_apply]
      have hx := hD u x.1 (x.2 : ℕ) (Nat.dvd_of_mem_divisors x.2.2)
      exact hx
    change basisForm b (E.symm (E (CuspForm.diamondLinH 2 d f₁)))
        (E.symm (E (CuspForm.diamondLinH 2 d f₂))) =
      basisForm b (E.symm (E f₁)) (E.symm (E f₂))
    rw [E.symm_apply_apply, E.symm_apply_apply, E.symm_apply_apply, E.symm_apply_apply]
    rw [basisForm_eq_sum_coeffs]
    calc
      ∑ i : ι, b.repr (CuspForm.diamondLinH 2 d f₁) i *
          conj (b.repr (CuspForm.diamondLinH 2 d f₂) i)
          = ∑ i : ι, (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M) *
                conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M))) *
              (b.repr f₁ i * conj (b.repr f₂ i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hd_coeff d f₁ i, hd_coeff d f₂ i, map_mul]
            ring
      _ = ∑ i : ι, b.repr f₁ i * conj (b.repr f₂ i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hnorm : ‖DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)‖ = 1 :=
              DirichletCharacter.unit_norm_eq_one _ d
            have hunit : DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M) *
                conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)) = 1 := by
              rw [Complex.mul_conj', hnorm]
              norm_num
            rw [hunit, one_mul]
  · intro ℓ _ hℓ hℓM T hTlaw f₁ f₂
    -- identify `T` with the classical Hecke operator from its q-expansion
    have hTeq : T = CuspForm.heckeTLinH 2 hℓ hℓM := by
      apply LinearMap.ext
      intro f
      apply COMMq.eq_of_forall_qCoeff_eq (COMMq.one_mem_strictPeriods_GammaH M H)
      intro m
      have hlaw := hTlaw f m
      change ModularFormClass.qCoeff (⇑(T f)) m =
        ModularFormClass.qCoeff (⇑f) (m * ℓ) +
          (ℓ : ℂ) * (if ℓ ∣ m then
            ModularFormClass.qCoeff
              (⇑(CuspForm.diamondLinH 2 (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f)) (m / ℓ)
          else 0) at hlaw
      rw [hlaw, ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f m]
    have hdiagT : ∀ (f : SH M H) (i : ι),
        b.repr (CuspForm.heckeTLinH 2 hℓ hℓM f) i =
          ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) ℓ * b.repr f i := by
      intro f i
      refine basisForm_diagonal_operator b (CuspForm.heckeTLinH 2 hℓ hℓM)
        (fun x : ι => ModularFormClass.qCoeff (⇑(g x.1) : UpperHalfPlane → ℂ) ℓ) ?_ f i
      intro x
      rw [hb_apply]
      have hx := hT ℓ hℓ hℓM x.1 (x.2 : ℕ) (Nat.dvd_of_mem_divisors x.2.2)
      simpa [hb_apply] using hx
    have hdiagD : ∀ (u : (ZMod M)ˣ) (f : SH M H) (i : ι),
        b.repr (CuspForm.diamondLinH 2 u f) i =
          DirichletCharacter.changeLevel (hL i.1) (ε i.1) (u : ZMod M) * b.repr f i := by
      intro u f i
      refine basisForm_diagonal_operator b (CuspForm.diamondLinH 2 u)
        (fun x : ι => DirichletCharacter.changeLevel (hL x.1) (ε x.1) (u : ZMod M)) ?_ f i
      intro x
      rw [hb_apply]
      exact hD u x.1 (x.2 : ℕ) (Nat.dvd_of_mem_divisors x.2.2)
    -- eigenvalue conjugation: `conj λ = conj χ * λ`
    let d : (ZMod M)ˣ := CohCarrier.unitOfPrimeNotDvd hℓ hℓM
    have hconj : ∀ i : ι,
        conj (ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) ℓ) =
          conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)) *
            ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) ℓ := by
      intro i
      have hLne : L i.1 ≠ 0 := by
        intro h0
        have hd := hL i.1
        rw [h0] at hd
        exact NeZero.ne M (zero_dvd_iff.mp hd)
      have : NeZero (L i.1) := ⟨hLne⟩
      have hpL : ¬ ℓ ∣ L i.1 := fun hdiv => hℓM (dvd_trans hdiv (hL i.1))
      have hprim_i := hprim i.1
      have hne : g i.1 ≠ 0 := by
        intro h0
        have h1 := hprim_i.isEigenformWith.qCoeff_one
        have hzero :
            ModularFormClass.qCoeff
              (⇑(0 : CuspForm (CongruenceSubgroup.Gamma1 (L i.1)) 2) :
                UpperHalfPlane → ℂ) 1 = 0 := by
          simp [ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_zero]
        rw [h0, hzero] at h1
        exact zero_ne_one h1
      have hneb : CuspForm.HasNebentypus (ε i.1) (g i.1) :=
        hprim_i.isEigenformWith.hasNebentypus
      have hheig : ∀ m : ℕ,
          ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) (ℓ * m) +
              ε i.1 ((ℓ : ℕ) : ZMod (L i.1)) * (ℓ : ℂ) ^ ((2 : ℤ) - 1) *
                (if ℓ ∣ m then
                  ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) (m / ℓ)
                else 0) =
            ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) ℓ *
              ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) m := by
        intro m
        exact hprim_i.isEigenformWith.hecke_of_not_dvd hℓ hpL m
      have hleg := CuspForm.conj_heckeEigenvalue_eq_of_hasNebentypus
        (L i.1) 2 (ε i.1) (g i.1) hne hneb ℓ hℓ hpL
        (ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) ℓ) hheig
      -- rewrite the character value at the inverse of `d` as the inverse of its value at `d`
      have hd_val : (d : ZMod M) = (ℓ : ZMod M) := by
        simp [d, CohCarrier.unitOfPrimeNotDvd]
      have hχ0_val :
          (DirichletCharacter.changeLevel (hL i.1) (ε i.1) : DirichletCharacter ℂ M)
              (d : ZMod M) =
            ε i.1 ((ℓ : ℕ) : ZMod (L i.1)) := by
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd (ε i.1) (hL i.1) d]
        congr 1
        rw [hd_val, ZMod.cast_natCast (hL i.1)]
      have hinv_char :
          (ε i.1)⁻¹ ((ℓ : ℕ) : ZMod (L i.1)) =
            conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)) := by
        calc
          (ε i.1)⁻¹ ((ℓ : ℕ) : ZMod (L i.1))
              = (ε i.1 ((ℓ : ℕ) : ZMod (L i.1)))⁻¹ :=
                MulChar.inv_apply_eq_inv' (ε i.1) ((ℓ : ℕ) : ZMod (L i.1))
          _ = (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M))⁻¹ := by
                rw [hχ0_val]
          _ = conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)) :=
                (character_conj_eq_inv
                  (DirichletCharacter.changeLevel (hL i.1) (ε i.1)) d).symm
      rw [← hinv_char]
      exact hleg
    change basisForm b (E.symm (E (T f₁))) (E.symm (E f₂)) =
      basisForm b (E.symm (E f₁))
        (E.symm (E (T (CuspForm.diamondLinH 2 d⁻¹ f₂))))
    rw [E.symm_apply_apply, E.symm_apply_apply, E.symm_apply_apply, E.symm_apply_apply]
    rw [hTeq, basisForm_eq_sum_coeffs, basisForm_eq_sum_coeffs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdiagT f₁ i, hdiagT (CuspForm.diamondLinH 2 d⁻¹ f₂) i, hdiagD d⁻¹ f₂ i,
      map_mul, map_mul]
    -- the character at `d⁻¹` conjugates to the character at `d`
    have hχinv :
        DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d⁻¹ : (ZMod M)ˣ) =
          conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)) := by
      -- coerced unit inverse
      have h := character_inv_apply
        (DirichletCharacter.changeLevel (hL i.1) (ε i.1)) d
      rw [h]
      exact (character_conj_eq_inv (DirichletCharacter.changeLevel (hL i.1) (ε i.1)) d).symm
    have hχ_unit : DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M) *
        conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)) = 1 := by
      have hnorm : ‖DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)‖ = 1 :=
        DirichletCharacter.unit_norm_eq_one _ d
      rw [Complex.mul_conj', hnorm]
      norm_num
    have hχ_unit' :
        conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)) *
          DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M) = 1 := by
      rw [mul_comm]; exact hχ_unit
    -- after the rewrites both sides are scalar multiples of the same coefficient product
    calc
      ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) ℓ * b.repr f₁ i *
          conj (b.repr f₂ i)
          = (ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) ℓ *
              b.repr f₁ i * conj (b.repr f₂ i)) * 1 := by ring
      _ = (ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) ℓ *
              b.repr f₁ i * conj (b.repr f₂ i)) *
            (conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)) *
              DirichletCharacter.changeLevel (hL i.1) (ε i.1) (d : ZMod M)) := by
            rw [hχ_unit']
      _ = b.repr f₁ i *
            (conj (ModularFormClass.qCoeff (⇑(g i.1) : UpperHalfPlane → ℂ) ℓ) *
              (conj (DirichletCharacter.changeLevel (hL i.1) (ε i.1)
                  ((d⁻¹ : (ZMod M)ˣ) : ZMod M)) * conj (b.repr f₂ i))) := by
            conv_rhs => rw [hχinv]
            conv_rhs => simp only [map_mul, Complex.conj_conj]
            conv_rhs => rw [hconj i]
            ring

/-- The diamond operators satisfy the unit and multiplication laws of the group
`(ZMod M)ˣ`.  The proof checks both identities on the primitive-form eigenbasis, where
`diamondLinH 2 d` acts by the character value `ε(d)`. -/
theorem diamondLinH_one_mul (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    (CuspForm.diamondLinH (H := H) 2 (1 : (ZMod M)ˣ) =
        (LinearMap.id : SH M H →ₗ[ℂ] SH M H)) ∧
      (∀ d d' : (ZMod M)ˣ,
        CuspForm.diamondLinH (H := H) 2 (d * d') =
          (CuspForm.diamondLinH (H := H) 2 d).comp
            (CuspForm.diamondLinH (H := H) 2 d')) := by
  classical
  obtain ⟨n, L, hL, ε, _g, G, _hprim, _hsep, _hu, _hG, hli, hspan, _hT, hD, _hU⟩ :=
    CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
      M H 2
  let ι := Σ i : Fin n, ↥(Nat.divisors (M / L i))
  let b : Module.Basis ι ℂ (SH M H) :=
    Module.Basis.mk (v := fun x : ι => G x.1 (x.2 : ℕ)) hli (by rw [hspan])
  have hb : ∀ x : ι, b x = G x.1 (x.2 : ℕ) := by
    intro x
    simp [b]
  refine ⟨?_, ?_⟩
  · apply b.ext
    intro x
    have hd : (x.2 : ℕ) ∣ M / L x.1 := Nat.dvd_of_mem_divisors x.2.2
    rw [hb x, hD 1 x.1 (x.2 : ℕ) hd, LinearMap.id_apply]
    simp
  · intro d d'
    apply b.ext
    intro x
    have hd : (x.2 : ℕ) ∣ M / L x.1 := Nat.dvd_of_mem_divisors x.2.2
    rw [LinearMap.comp_apply, hb x, hD d' x.1 (x.2 : ℕ) hd, map_smul,
      hD d x.1 (x.2 : ℕ) hd, hD (d * d') x.1 (x.2 : ℕ) hd, smul_smul]
    congr 1
    rw [Units.val_mul, map_mul]
    ring

/-- The diamond operators on `SH M H` commute pairwise. -/
theorem diamondLinH_comm (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (d d' : (ZMod M)ˣ) :
    (CuspForm.diamondLinH (H := H) 2 d).comp (CuspForm.diamondLinH (H := H) 2 d') =
      (CuspForm.diamondLinH (H := H) 2 d').comp (CuspForm.diamondLinH (H := H) 2 d) := by
  apply LinearMap.ext
  intro f
  exact ((CuspForm.heckeTLinH_heckeULinH_diamondLinH_comm M H 2).2.2.2.2 d d' f)

/-- A linear operator with the diamond-twisted `q`-expansion law of `T_ℓ` is
`CuspForm.heckeTLinH 2 hℓ hℓM`. -/
theorem heckeTLinH_eq_of_qExpLaw (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (T : SH M H →ₗ[ℂ] SH M H)
    (hTlaw : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0)) :
    T = CuspForm.heckeTLinH 2 hℓ hℓM := by
  classical
  apply LinearMap.ext
  intro f
  apply COMMq.eq_of_forall_qCoeff_eq (COMMq.one_mem_strictPeriods_GammaH M H)
  intro m
  have hlaw := hTlaw f m
  change ModularFormClass.qCoeff (⇑(T f)) m =
    ModularFormClass.qCoeff (⇑f) (m * ℓ) +
      (ℓ : ℂ) * (if ℓ ∣ m then
        ModularFormClass.qCoeff
          (⇑(CuspForm.diamondLinH (H := H) 2
            (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f)) (m / ℓ)
      else 0) at hlaw
  rw [hlaw, ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f m]

/-- A linear operator on `SH M H` with the diamond-twisted `q`-expansion law of
`T_ℓ` commutes with every diamond operator. -/
theorem heckeTLinH_comm_diamond (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (T : SH M H →ₗ[ℂ] SH M H)
    (hTlaw : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0))
    (d : (ZMod M)ˣ) :
    T.comp (CuspForm.diamondLinH (H := H) 2 d) =
      (CuspForm.diamondLinH (H := H) 2 d).comp T := by
  classical
  have hTeq : T = CuspForm.heckeTLinH 2 hℓ hℓM := by
    apply LinearMap.ext
    intro f
    apply COMMq.eq_of_forall_qCoeff_eq (COMMq.one_mem_strictPeriods_GammaH M H)
    intro m
    have hlaw := hTlaw f m
    change ModularFormClass.qCoeff (⇑(T f)) m =
      ModularFormClass.qCoeff (⇑f) (m * ℓ) +
        (ℓ : ℂ) * (if ℓ ∣ m then
          ModularFormClass.qCoeff
            (⇑(CuspForm.diamondLinH (H := H) 2
              (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f)) (m / ℓ)
        else 0) at hlaw
    rw [hlaw, ModularCurve.Hecke.qCoeff_heckeTLinH M H hℓ hℓM f m]
  rw [hTeq]
  apply LinearMap.ext
  intro f
  exact ((CuspForm.heckeTLinH_heckeULinH_diamondLinH_comm M H 2).2.2.1
    ℓ hℓ hℓM d f)

/-- Two operators with the diamond-twisted `q`-expansion laws of `T_ℓ` and
`T_m` commute. -/
theorem heckeTLinH_comm_heckeTLinH (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ m : ℕ} [NeZero ℓ] [NeZero m] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (hm : m.Prime) (hmM : ¬ m ∣ M)
    (T₁ T₂ : SH M H →ₗ[ℂ] SH M H)
    (h₁ : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T₁ f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * ℓ) +
          (ℓ : ℂ) *
            (if ℓ ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hℓ hℓM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / ℓ)
            else 0))
    (h₂ : ∀ (f : SH M H) (n : ℕ),
      (UpperHalfPlane.qExpansion 1 (⇑(T₂ f) : UpperHalfPlane → ℂ)).coeff n =
        (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff (n * m) +
          (m : ℂ) *
            (if m ∣ n then
              (UpperHalfPlane.qExpansion 1
                (⇑(CuspForm.diamondLinH (H := H) 2
                  (CohCarrier.unitOfPrimeNotDvd hm hmM) f) :
                  UpperHalfPlane → ℂ)).coeff (n / m)
            else 0)) :
    T₁.comp T₂ = T₂.comp T₁ := by
  rw [heckeTLinH_eq_of_qExpLaw M H hℓ hℓM T₁ h₁,
    heckeTLinH_eq_of_qExpLaw M H hm hmM T₂ h₂]
  apply LinearMap.ext
  intro f
  simpa [LinearMap.comp_apply] using
    ((CuspForm.heckeTLinH_heckeULinH_diamondLinH_comm M H 2).1
      ℓ m hℓ hℓM hm hmM f)

end BridgeHermitian
end ModularCurve
