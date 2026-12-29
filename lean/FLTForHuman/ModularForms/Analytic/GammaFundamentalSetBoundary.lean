/-
  The boundary side pairing of the `Γ`-fundamental set for a weight-two slash action.

  Let `Γ ⊆ SL(2, ℤ)` have finite index, let `φ ψ : ℍ → ℂ` and `c : SL(2, ℤ) → ℂ` satisfy the twist
  law `φ (γ • τ) / denom γ τ ^ 2 = φ τ + c γ * ψ τ` for every `γ ∈ Γ`, and let `Φ`, `Ψ` be the
  weight-two slashes of `φ`, `ψ` read at points of `ℂ`. The boundary of `gammaFundamentalSet Γ` is
  the union, over the cosets `q`, of the boundary of the translate `(Quotient.out q)⁻¹ • 𝒟`: the two
  vertical rays `±1/2 + iy`, `y > 0`, and the unit-circle arc.

  The two rays are exchanged by `T` and the two halves of the arc by `S`, but only up to the coset.
  Going from the right ray of the `(T • q)`-translate to the left ray of the `q`-translate twists `φ`
  by the cocycle `pairElt Quotient.out T q = (out (T • q))⁻¹ * T * out q`, which lies in `Γ`, so the
  twist law turns the difference into `c (pairElt …)` times `ψ`; the arc behaves the same way under
  `S`, except that the line element picks up the `z ^ 2` of `denom S z = z`, which is what reverses
  the sign after the substitution `θ ↦ π - θ`. Summing over the cosets (a `Fintype.sum_equiv` along
  the permutation `q ↦ T • q`, resp. `q ↦ S • q`) and splitting the integrals gives the two
  identities below: the right-ray integral is the left-ray integral plus the twisted correction, and
  twice the arc integral is minus the twisted correction of the arc. The `2` is the fixed-point-free
  involution `θ ↦ π - θ` of the arc.

  The `c (pairElt …)` form of the correction is definitionally the pin's explicit matrix product, so
  the statement below is the pin's verbatim; `pairElt` and `slashAt` are the pin's own abbreviations,
  kept `private` because they carry no mathematical content of their own.

  References (public mirror, pinned):
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_ModularCurve_gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add.lean>
  <https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_ModularCurve_gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add.lean>
  spec-pin: Theorems/Thm_ModularCurve_gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add.lean
  spec-pin: P2M/Sol/S_ModularCurve_gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add.lean
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace ModularCurve

/-- The coset cocycle of a transversal `R` of `Γ` at `g`: the element of `Γ` by which the
translate of the representative of `g • q` differs from `g` times the representative of `q`. -/
def pairElt (Γ : Subgroup SL(2, ℤ)) (R : SL(2, ℤ) ⧸ Γ → SL(2, ℤ)) (g : SL(2, ℤ))
    (q : SL(2, ℤ) ⧸ Γ) : SL(2, ℤ) :=
  (R (g • q))⁻¹ * g * R q

/-- The weight-two slash of `f` by `σ`, read at a point of `ℂ`: the pin's `slashAt` and its
`slashC`, which are the same function. -/
def slashAt (f : ℍ → ℂ) (σ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  (f ∣[(2 : ℤ)] σ) (ofComplex z)

/-- `slashAt` in the quotient form of the automorphy factor. -/
theorem slashAt_apply_div (f : ℍ → ℂ) (σ : SL(2, ℤ)) (z : ℂ) :
    slashAt f σ z = f (σ • ofComplex z) / denom (σ : GL (Fin 2) ℝ) (ofComplex z) ^ 2 := by
  rw [slashAt, ModularForm.SL_slash_apply, zpow_neg, zpow_ofNat, div_eq_mul_inv]

private lemma denom_T (w : ℍ) : denom (ModularGroup.T : GL (Fin 2) ℝ) ↑w = 1 := by
  rw [ModularGroup.denom_apply]
  norm_num [ModularGroup.T]

private lemma slash_smul_T (f : ℍ → ℂ) (σ : SL(2, ℤ)) (w : ℍ) :
    (f ∣[(2 : ℤ)] σ) ((ModularGroup.T : SL(2, ℤ)) • w) =
      (f ∣[(2 : ℤ)] (σ * ModularGroup.T)) w := by
  have h := ModularForm.SL_slash_apply (k := 2) (f := f ∣[(2 : ℤ)] σ) (γ := ModularGroup.T) w
  rw [← SlashAction.slash_mul] at h
  rw [denom_T w, zpow_neg, zpow_ofNat] at h
  simpa using h.symm

private lemma slash_smul_S (f : ℍ → ℂ) (σ : SL(2, ℤ)) (w : ℍ) :
    (f ∣[(2 : ℤ)] σ) ((ModularGroup.S : SL(2, ℤ)) • w) =
      (f ∣[(2 : ℤ)] (σ * ModularGroup.S)) w * (w : ℂ) ^ 2 := by
  have h := ModularForm.SL_slash_apply (k := 2) (f := f ∣[(2 : ℤ)] σ) (γ := ModularGroup.S) w
  rw [← SlashAction.slash_mul] at h
  rw [ModularGroup.denom_S w, zpow_neg, zpow_ofNat] at h
  have hw : (w : ℂ) ≠ 0 := by
    intro h0
    have him : (w : ℂ).im = 0 := by rw [h0]; simp
    rw [UpperHalfPlane.coe_im] at him
    exact w.im_pos.ne' him
  rw [h, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hw), mul_one]

private lemma twist_slashAt {φ ψ : ℍ → ℂ} {c : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hφ : ∀ γ ∈ Γ, ∀ τ : ℍ,
      φ (γ • τ) / denom (γ : GL (Fin 2) ℝ) τ ^ 2 = φ τ + c γ * ψ τ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (δ : SL(2, ℤ)) (z : ℂ) :
    slashAt φ (γ * δ) z = slashAt φ δ z + c γ * slashAt ψ δ z := by
  have hγ' : φ ∣[(2 : ℤ)] γ = φ + fun τ => c γ * ψ τ := by
    funext τ
    show (φ ∣[(2 : ℤ)] γ) τ = φ τ + c γ * ψ τ
    rw [← hφ γ hγ τ, ModularForm.SL_slash_apply, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  rw [slashAt, slashAt, slashAt, SlashAction.slash_mul, hγ']
  simp only [Pi.add_apply, ModularForm.SL_slash_apply, zpow_neg, zpow_ofNat]
  ring

private lemma pairElt_mem {Γ : Subgroup SL(2, ℤ)} (g : SL(2, ℤ)) (q : SL(2, ℤ) ⧸ Γ) :
    pairElt Γ Quotient.out g q ∈ Γ := by
  rw [pairElt, mul_assoc]
  refine QuotientGroup.eq.mp ?_
  have h : (↑(g * Quotient.out q) : SL(2, ℤ) ⧸ Γ) = g • q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [h, QuotientGroup.out_eq']

private lemma pairElt_mul {Γ : Subgroup SL(2, ℤ)} (g : SL(2, ℤ)) (q : SL(2, ℤ) ⧸ Γ) :
    pairElt Γ Quotient.out g q * (Quotient.out q)⁻¹ = (Quotient.out (g • q))⁻¹ * g := by
  simp only [pairElt]
  group

private lemma T_smul_coe (w : ℍ) :
    (((ModularGroup.T : SL(2, ℤ)) • w : ℍ) : ℂ) = (w : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  push_cast
  ring

private lemma S_smul_coe (w : ℍ) :
    (((ModularGroup.S : SL(2, ℤ)) • w : ℍ) : ℂ) = -((w : ℂ))⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]
  show (-(w : ℂ))⁻¹ = -((w : ℂ))⁻¹
  rw [inv_neg]

private lemma exp_mul_I_im_pos {θ : ℝ} (h1 : 0 < θ) (h2 : θ < Real.pi) :
    0 < (Complex.exp (θ * Complex.I)).im := by
  rw [Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi h1 h2

private lemma ofComplex_coe {z : ℂ} (hz : 0 < z.im) : ((ofComplex z : ℍ) : ℂ) = z := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma T_smul_ray {y : ℝ} (hy : 0 < y) :
    (ModularGroup.T : SL(2, ℤ)) • ofComplex (-(1 / 2) + y * Complex.I) =
      ofComplex (1 / 2 + y * Complex.I) := by
  have h1 : 0 < (-(1 / 2) + y * Complex.I : ℂ).im := by simpa using hy
  have h2 : 0 < ((1 / 2 : ℂ) + y * Complex.I).im := by simpa using hy
  apply UpperHalfPlane.ext
  rw [T_smul_coe, UpperHalfPlane.ofComplex_apply_of_im_pos h1,
    UpperHalfPlane.ofComplex_apply_of_im_pos h2]
  push_cast
  ring

private lemma S_smul_exp {θ : ℝ} (h1 : 0 < θ) (h2 : θ < Real.pi) :
    (ModularGroup.S : SL(2, ℤ)) • ofComplex (Complex.exp (θ * Complex.I)) =
      ofComplex (Complex.exp (↑(Real.pi - θ) * Complex.I)) := by
  have h1' : 0 < Real.pi - θ := by linarith
  have h2' : Real.pi - θ < Real.pi := by linarith
  apply UpperHalfPlane.ext
  rw [S_smul_coe, UpperHalfPlane.ofComplex_apply_of_im_pos (exp_mul_I_im_pos h1 h2),
    UpperHalfPlane.ofComplex_apply_of_im_pos (exp_mul_I_im_pos h1' h2')]
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, ← Complex.exp_neg]
  field_simp
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma slashAt_T (f : ℍ → ℂ) (σ : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    slashAt f σ (1 / 2 + y * Complex.I) =
      slashAt f (σ * ModularGroup.T) (-(1 / 2) + y * Complex.I) := by
  rw [slashAt, slashAt, ← T_smul_ray hy, slash_smul_T]

private lemma slashAt_S (f : ℍ → ℂ) (σ : SL(2, ℤ)) {θ : ℝ} (h1 : 0 < θ) (h2 : θ < Real.pi) :
    slashAt f σ (Complex.exp (↑(Real.pi - θ) * Complex.I)) =
      slashAt f (σ * ModularGroup.S) (Complex.exp (θ * Complex.I)) *
        Complex.exp (θ * Complex.I) ^ 2 := by
  rw [slashAt, slashAt, ← S_smul_exp h1 h2, slash_smul_S,
    ofComplex_coe (exp_mul_I_im_pos h1 h2)]

private lemma exp_sq_mul_exp_sub (θ : ℝ) :
    Complex.exp (θ * Complex.I) ^ 2 * (Complex.I * Complex.exp (↑(Real.pi - θ) * Complex.I)) =
      -(Complex.I * Complex.exp (θ * Complex.I)) := by
  have hsplit : Complex.exp (↑(Real.pi - θ) * Complex.I) =
      -(Complex.exp (θ * Complex.I))⁻¹ := by
    rw [show (↑(Real.pi - θ) : ℂ) = ↑Real.pi - ↑θ by push_cast; ring, sub_mul, Complex.exp_sub,
      Complex.exp_pi_mul_I, div_eq_mul_inv, neg_one_mul]
  rw [hsplit]
  have hne : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  field_simp

private lemma ray_step {φ ψ : ℍ → ℂ} {c : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hφ : ∀ γ ∈ Γ, ∀ τ : ℍ,
      φ (γ • τ) / denom (γ : GL (Fin 2) ℝ) τ ^ 2 = φ τ + c γ * ψ τ)
    (q : SL(2, ℤ) ⧸ Γ) {y : ℝ} (hy : 0 < y) :
    slashAt φ (Quotient.out (ModularGroup.T • q))⁻¹ (1 / 2 + y * Complex.I) =
      slashAt φ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I) +
        c (pairElt Γ Quotient.out ModularGroup.T q) *
          slashAt ψ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I) := by
  rw [slashAt_T φ _ hy, ← pairElt_mul (Γ := Γ) ModularGroup.T q,
    twist_slashAt hφ _ (pairElt_mem ModularGroup.T q)]

private lemma arc_step {φ ψ : ℍ → ℂ} {c : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hφ : ∀ γ ∈ Γ, ∀ τ : ℍ,
      φ (γ • τ) / denom (γ : GL (Fin 2) ℝ) τ ^ 2 = φ τ + c γ * ψ τ)
    (q : SL(2, ℤ) ⧸ Γ) {θ : ℝ} (h1 : 0 < θ) (h2 : θ < Real.pi) :
    slashAt φ (Quotient.out (ModularGroup.S • q))⁻¹
        (Complex.exp (↑(Real.pi - θ) * Complex.I)) *
        (Complex.I * Complex.exp (↑(Real.pi - θ) * Complex.I)) =
      -(slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
            (Complex.I * Complex.exp (θ * Complex.I)) +
          c (pairElt Γ Quotient.out ModularGroup.S q) *
            (slashAt ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
              (Complex.I * Complex.exp (θ * Complex.I)))) := by
  rw [slashAt_S φ _ h1 h2, ← pairElt_mul (Γ := Γ) ModularGroup.S q,
    twist_slashAt hφ _ (pairElt_mem ModularGroup.S q)]
  rw [mul_assoc, exp_sq_mul_exp_sub]
  ring


theorem gammaFundamentalSet_boundary_sidePairing_of_slash_eq_add
    (Γ : Subgroup SL(2, ℤ)) [Fintype (SL(2, ℤ) ⧸ Γ)]
    (φ ψ : ℍ → ℂ) (c : SL(2, ℤ) → ℂ)
    (hφ : ∀ γ ∈ Γ, ∀ τ : ℍ,
      φ (γ • τ) / denom (γ : GL (Fin 2) ℝ) τ ^ 2 = φ τ + c γ * ψ τ)
    (Φ Ψ : SL(2, ℤ) → ℂ → ℂ)
    (hΦ : ∀ (σ : SL(2, ℤ)) (z : ℂ),
      Φ σ z = φ (σ • ofComplex z) / denom (σ : GL (Fin 2) ℝ) (ofComplex z) ^ 2)
    (hΨ : ∀ (σ : SL(2, ℤ)) (z : ℂ),
      Ψ σ z = ψ (σ • ofComplex z) / denom (σ : GL (Fin 2) ℝ) (ofComplex z) ^ 2)
    (s : Set ℝ) (hs : MeasurableSet s) (hs0 : s ⊆ Set.Ioi 0)
    (hΦs : ∀ q : SL(2, ℤ) ⧸ Γ,
      IntegrableOn (fun y : ℝ => Φ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) s)
    (hΨs : ∀ q : SL(2, ℤ) ⧸ Γ,
      IntegrableOn (fun y : ℝ => Ψ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) s)
    (hΦarc : ∀ q : SL(2, ℤ) ⧸ Γ, IntervalIntegrable (fun θ : ℝ =>
      Φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I)))
      volume (Real.pi / 3) (2 * Real.pi / 3))
    (hΨarc : ∀ q : SL(2, ℤ) ⧸ Γ, IntervalIntegrable (fun θ : ℝ =>
      Ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I)))
      volume (Real.pi / 3) (2 * Real.pi / 3)) :
    (∑ q : SL(2, ℤ) ⧸ Γ, ∫ y in s, Φ (Quotient.out q)⁻¹ (1 / 2 + y * Complex.I)) =
        (∑ q : SL(2, ℤ) ⧸ Γ, ∫ y in s, Φ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) +
          ∑ q : SL(2, ℤ) ⧸ Γ,
            c ((Quotient.out (ModularGroup.T • q))⁻¹ * ModularGroup.T * Quotient.out q) *
              ∫ y in s, Ψ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I) ∧
      2 * (∑ q : SL(2, ℤ) ⧸ Γ, ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
          Φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
            (Complex.I * Complex.exp (θ * Complex.I))) =
        -∑ q : SL(2, ℤ) ⧸ Γ,
          c ((Quotient.out (ModularGroup.S • q))⁻¹ * ModularGroup.S * Quotient.out q) *
            ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
              Ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                (Complex.I * Complex.exp (θ * Complex.I)) := by
  have hΦ' : ∀ (σ : SL(2, ℤ)) (z : ℂ), Φ σ z = slashAt φ σ z :=
    fun σ z => by rw [hΦ, ← slashAt_apply_div]
  have hΨ' : ∀ (σ : SL(2, ℤ)) (z : ℂ), Ψ σ z = slashAt ψ σ z :=
    fun σ z => by rw [hΨ, ← slashAt_apply_div]
  have hΦs' : ∀ q : SL(2, ℤ) ⧸ Γ,
      IntegrableOn (fun y : ℝ => slashAt φ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) s :=
    fun q => by simpa only [hΦ'] using hΦs q
  have hΨs' : ∀ q : SL(2, ℤ) ⧸ Γ,
      IntegrableOn (fun y : ℝ => slashAt ψ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) s :=
    fun q => by simpa only [hΨ'] using hΨs q
  have hΦa : ∀ q : SL(2, ℤ) ⧸ Γ, IntervalIntegrable (fun θ : ℝ =>
      slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
        (Complex.I * Complex.exp (θ * Complex.I))) volume (Real.pi / 3) (2 * Real.pi / 3) :=
    fun q => by simpa only [hΦ'] using hΦarc q
  have hΨa : ∀ q : SL(2, ℤ) ⧸ Γ, IntervalIntegrable (fun θ : ℝ =>
      slashAt ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
        (Complex.I * Complex.exp (θ * Complex.I))) volume (Real.pi / 3) (2 * Real.pi / 3) :=
    fun q => by simpa only [hΨ'] using hΨarc q
  have hray : ∀ q : SL(2, ℤ) ⧸ Γ,
      (∫ y in s, slashAt φ (Quotient.out (ModularGroup.T • q))⁻¹ (1 / 2 + y * Complex.I)) =
        (∫ y in s, slashAt φ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) +
          c (pairElt Γ Quotient.out ModularGroup.T q) *
            ∫ y in s, slashAt ψ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I) := by
    intro q
    calc ∫ y in s, slashAt φ (Quotient.out (ModularGroup.T • q))⁻¹ (1 / 2 + y * Complex.I)
        = ∫ y in s, (slashAt φ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I) +
            c (pairElt Γ Quotient.out ModularGroup.T q) *
              slashAt ψ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) :=
          setIntegral_congr_fun hs fun y hy => ray_step hφ q (hs0 hy)
      _ = _ := by
          rw [integral_add (hΦs' q) ((hΨs' q).const_mul _), integral_const_mul]
  have hsub : ∀ q : SL(2, ℤ) ⧸ Γ,
      (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
          slashAt φ (Quotient.out (ModularGroup.S • q))⁻¹ (Complex.exp (θ * Complex.I)) *
            (Complex.I * Complex.exp (θ * Complex.I))) =
        -((∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
              slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                (Complex.I * Complex.exp (θ * Complex.I))) +
          c (pairElt Γ Quotient.out ModularGroup.S q) *
            ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
              slashAt ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                (Complex.I * Complex.exp (θ * Complex.I))) := by
    intro q
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => slashAt φ (Quotient.out (ModularGroup.S • q))⁻¹
        (Complex.exp (θ * Complex.I)) * (Complex.I * Complex.exp (θ * Complex.I)))
      (a := Real.pi / 3) (b := 2 * Real.pi / 3) Real.pi
    rw [show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring,
      show Real.pi - Real.pi / 3 = 2 * Real.pi / 3 by ring] at hcomp
    have hR : (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
          -(slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
              (Complex.I * Complex.exp (θ * Complex.I)) +
            c (pairElt Γ Quotient.out ModularGroup.S q) *
              (slashAt ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                (Complex.I * Complex.exp (θ * Complex.I))))) =
        -((∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
              slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                (Complex.I * Complex.exp (θ * Complex.I))) +
          c (pairElt Γ Quotient.out ModularGroup.S q) *
            ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
              slashAt ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                (Complex.I * Complex.exp (θ * Complex.I))) := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_add (hΦa q) ((hΨa q).const_mul _),
        intervalIntegral.integral_const_mul]
    rw [← hR, ← hcomp]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact arc_step hφ q (by linarith [Real.pi_pos, hθ.1])
      (by linarith [Real.pi_pos, hθ.2])
  refine ⟨?_, ?_⟩
  · have key : (∑ q : SL(2, ℤ) ⧸ Γ,
        ∫ y in s, slashAt φ (Quotient.out q)⁻¹ (1 / 2 + y * Complex.I)) =
        (∑ q : SL(2, ℤ) ⧸ Γ,
            ∫ y in s, slashAt φ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I)) +
          ∑ q : SL(2, ℤ) ⧸ Γ,
            c (pairElt Γ Quotient.out ModularGroup.T q) *
              ∫ y in s, slashAt ψ (Quotient.out q)⁻¹ (-(1 / 2) + y * Complex.I) := by
      calc ∑ q : SL(2, ℤ) ⧸ Γ,
              ∫ y in s, slashAt φ (Quotient.out q)⁻¹ (1 / 2 + y * Complex.I)
          = ∑ q : SL(2, ℤ) ⧸ Γ,
              ∫ y in s, slashAt φ (Quotient.out (ModularGroup.T • q))⁻¹
                (1 / 2 + y * Complex.I) :=
            (Fintype.sum_equiv (MulAction.toPerm (ModularGroup.T : SL(2, ℤ))) _ _
              fun _ => rfl).symm
        _ = _ := by
            rw [Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => hray q,
              Finset.sum_add_distrib]
    simp only [pairElt] at key
    simpa only [hΦ', hΨ'] using key
  · have key : 2 * (∑ q : SL(2, ℤ) ⧸ Γ,
        ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
          slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
            (Complex.I * Complex.exp (θ * Complex.I))) =
        -∑ q : SL(2, ℤ) ⧸ Γ,
          c (pairElt Γ Quotient.out ModularGroup.S q) *
            ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
              slashAt ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                (Complex.I * Complex.exp (θ * Complex.I)) := by
      have hX : (∑ q : SL(2, ℤ) ⧸ Γ,
            ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
              slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                (Complex.I * Complex.exp (θ * Complex.I))) =
            -(∑ q : SL(2, ℤ) ⧸ Γ,
                ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
                  slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                    (Complex.I * Complex.exp (θ * Complex.I))) -
              ∑ q : SL(2, ℤ) ⧸ Γ,
                c (pairElt Γ Quotient.out ModularGroup.S q) *
                  ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
                    slashAt ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                      (Complex.I * Complex.exp (θ * Complex.I)) := by
        calc ∑ q : SL(2, ℤ) ⧸ Γ, ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
                slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                  (Complex.I * Complex.exp (θ * Complex.I))
            = ∑ q : SL(2, ℤ) ⧸ Γ, ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
                slashAt φ (Quotient.out (ModularGroup.S • q))⁻¹
                    (Complex.exp (θ * Complex.I)) *
                  (Complex.I * Complex.exp (θ * Complex.I)) :=
              (Fintype.sum_equiv (MulAction.toPerm (ModularGroup.S : SL(2, ℤ))) _ _
                fun _ => rfl).symm
          _ = ∑ q : SL(2, ℤ) ⧸ Γ,
                -((∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
                    slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                      (Complex.I * Complex.exp (θ * Complex.I))) +
                  c (pairElt Γ Quotient.out ModularGroup.S q) *
                    ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
                      slashAt ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                        (Complex.I * Complex.exp (θ * Complex.I))) :=
              Finset.sum_congr rfl fun q _ => hsub q
          _ = -(∑ q : SL(2, ℤ) ⧸ Γ,
                ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
                  slashAt φ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                    (Complex.I * Complex.exp (θ * Complex.I))) -
              ∑ q : SL(2, ℤ) ⧸ Γ,
                c (pairElt Γ Quotient.out ModularGroup.S q) *
                  ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
                    slashAt ψ (Quotient.out q)⁻¹ (Complex.exp (θ * Complex.I)) *
                      (Complex.I * Complex.exp (θ * Complex.I)) := by
              rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_add, sub_eq_add_neg]
      linear_combination (1 : ℂ) * hX
    simp only [pairElt] at key
    simpa only [hΦ', hΨ'] using key

end ModularCurve
