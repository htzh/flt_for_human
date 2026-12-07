/-
`Γ₀(N)`-orbits of `ℍ` are separated by ratios of modular forms.

`ModularCurve/ComplexPlaceDictionaryOrbit.lean` must decide when two points of the complex place
dictionary coincide, and the answer is "when they are `Γ`-conjugate".  The separating function is a
ratio `g τ · h τ' / (g τ' · h τ)` of two modular forms of one weight: if no such ratio separates
`τ` and `τ'`, then `τ'` is `Γ₀(N)`-conjugate to `τ`.  That is the headline

  `ModularForm.exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne`.

The proof is the classical one: the `j`-line and its `E₄`/`E₆` read-out determine the lattice, and
the lattice determines the orbit (`Γ₀(N)` is the stabiliser of the level-`N` scaling of the
period lattice).  Concretely, the pin's route is

* `restrict`, `gN`, `liftN`, `mulN`, `res`: the level-`N` bookkeeping — a form of level `𝒮ℒ` is
  restricted to `Γ₀(N)`, or translated by `diag(N,1)` and then restricted, and the translated form
  evaluates at `τ` as `N ^ (k - 1) · f (N τ)`;
* `pow_four_six_of_sq`, `exists_scalar`: an algebraic core — from `a₁³b₂² = a₂³b₁²` and the two
  discriminant conditions one gets `w ≠ 0` with `a₂ = w⁴a₁`, `b₂ = w⁶b₁`, and (the four-object form
  used by the headline) `p₂ = w⁴p₁`, `q₂ = w⁶q₁`;
* `int_indep`, `exists_gamma0_of_lattice_rel`: the two lattices being related by the scalar `u`,
  the matrix `!![a, b; c, d]` read off `u·(aτ+b) = τ'`, `u·(cτ+d) = 1` lies in `Γ₀(N)` — the `N`
  enters only through `u·(e(Nτ)+f) = 1`, which forces `c = eN`, `d = f`;
* `G_scale`/`g₂_scale`/`g₃_scale`/`g₂_ofTau`/`g₃_ofTau` and the `g₂`/`g₃`-criterion: the bridge from
  `E₄`, `E₆` to the period-pair invariants, hence from `w` to the lattice equality.

The mathematics is `ModularCurve/TateSlots/Invariants.lean`'s `E₄³/Δ` separation of the `𝒮ℒ`-orbits,
raised to level `Γ₀(N)`; the pin's engine is `S_` 418 lines, 29 declarations.

Port notes (order HDH4).

* **Transcription.**  The pin's `S_` file is transcribed at the pin's names and statements, in the
  namespace `ModularForm.Gamma0Separation` (the `P2MW.S_…` machinery is not transcribed), with the
  headline at the wrapper's published name in `ModularForm`.
* **Rows imported instead of transcribed** (`WORKORDER-HDH4` §4): `G_ofTau_eq`
  (`PeriodPair.G_ofTau_eq`, `Elliptic/PeriodPair/Discriminant.lean`), `G_scale`/`g₂_scale`/`g₃_scale`
  (`PeriodPair.*`, `Elliptic/PeriodPair/Lattice.lean`), `g₂_ofTau`/`g₃_ofTau`
  (`PeriodPair.*`, `Elliptic/PeriodPair/EisensteinBridge.lean`), and the `(a, b)` half of
  `exists_scalar` together with `int_indep` (`ModularCurve.JSeparatesOrbits.*`,
  `ModularCurve/TateSlots/Invariants.lean`).  `exists_scalar` itself carries two more conclusions
  than the port's copy (`ModularForm.Gamma0Separation.exists_scalar` extends
  `JSeparatesOrbits.exists_scalar` by the two extra scalars), and `G_ofTau_eq` is *not declared*:
  see §4's `G_ofTau_eq` decision.

spec-pin: Theorems/Thm_ModularForm_exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne.lean
-/
import FLTForHuman.Elliptic.PeriodPair.EisensteinBridge
import FLTForHuman.Elliptic.PeriodPair.ScaleUnits
import FLTForHuman.ModularCurve.TateSlots.Invariants

noncomputable section

open scoped MatrixGroups Real Topology Pointwise

open UpperHalfPlane

namespace ModularForm
namespace Gamma0Separation

/-- Pin `restrict`: a modular form of level `Γ` read at the smaller group `Γ' ≤ Γ`. -/
def restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k) (h : Γ' ≤ Γ) :
    ModularForm Γ' k where
  toFun := f
  slash_action_eq' A hA := by
    simpa using f.slash_action_eq' A (h hA)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono h)

@[scoped simp] lemma restrict_apply {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k)
    (h : Γ' ≤ Γ) (τ : ℍ) : restrict f h τ = f τ := rfl

variable (N : ℕ) [NeZero N]

/-- The matrix `diag(N, 1)`. -/
def gN : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(N : ℝ), 0; 0, 1]
    (by rw [Matrix.det_fin_two_of]; simp [NeZero.ne N])

@[scoped simp] lemma gN_apply (i j : Fin 2) :
    (gN N : Matrix (Fin 2) (Fin 2) ℝ) i j = !![(N : ℝ), 0; 0, 1] i j := rfl

lemma gN_det : (gN N).det.val = N := by
  simp [Matrix.GeneralLinearGroup.val_det_apply, gN, Matrix.det_fin_two_of]

lemma gN_det_pos : 0 < (gN N).det.val := by
  rw [gN_det]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

omit [NeZero N] in
lemma gamma0_le_SL :
    ((CongruenceSubgroup.Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ :=
  Subgroup.map_le_range _ _

private def gConj (γ : SL(2, ℤ)) (e : ℤ) (he : γ 1 0 = (N : ℤ) * e) : SL(2, ℤ) :=
  ⟨!![γ 0 0, (N : ℤ) * γ 0 1; e, γ 1 1], by
    have h1 := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at h1
    rw [he] at h1
    have key : Matrix.det !![γ 0 0, (N : ℤ) * γ 0 1; e, γ 1 1]
        = γ 0 0 * γ 1 1 - ((N : ℤ) * γ 0 1) * e := Matrix.det_fin_two_of _ _ _ _
    rw [key]
    linear_combination h1⟩

omit [NeZero N] in
private theorem coe_gConj (γ : SL(2, ℤ)) (e : ℤ) (he : γ 1 0 = (N : ℤ) * e) :
    ((gConj N γ e he : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      = !![γ 0 0, (N : ℤ) * γ 0 1; e, γ 1 1] := by
  simp [gConj]

private theorem gN_mul_coe (γ : SL(2, ℤ)) (e : ℤ) (he : γ 1 0 = (N : ℤ) * e) :
    (gN N : GL (Fin 2) ℝ) * Matrix.SpecialLinearGroup.mapGL ℝ γ
      = Matrix.SpecialLinearGroup.mapGL ℝ (gConj N γ e he) * (gN N) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, gN_apply,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix, coe_gConj, he] <;> ring

lemma gamma0_le_conj :
    ((CongruenceSubgroup.Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (gN N)⁻¹ • 𝒮ℒ := by
  rintro x ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv, ConjAct.toConjAct_smul]
  have hdvd : ((N : ℤ) ∣ γ 1 0) := by
    rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
    exact hγ
  obtain ⟨e, he⟩ := hdvd
  refine ⟨gConj N γ e he, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  exact (gN_mul_coe N γ e he).symm

/-- Pin `liftN`: translate a level-one form by `diag(N, 1)` and restrict to `Γ₀(N)`. -/
def liftN {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ModularForm (CongruenceSubgroup.Gamma0 N : Subgroup SL(2, ℤ)) k :=
  restrict (ModularForm.translate f (gN N)) (gamma0_le_conj N)

/-- Pin `mulN`: the point `N • τ` of `ℍ` (`diag(N, 1)` acting). -/
def mulN (τ : ℍ) : ℍ := gN N • τ

@[scoped simp] lemma coe_mulN (τ : ℍ) : ((mulN N τ : ℍ) : ℂ) = N * τ := by
  rw [mulN, coe_smul_of_det_pos (gN_det_pos N), num, denom]
  simp [gN_apply]

lemma liftN_apply {k : ℤ} (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    liftN N f τ = (N : ℂ) ^ (k - 1) * f (mulN N τ) := by
  rw [liftN, restrict_apply, ModularForm.coe_translate, ModularForm.slash_apply, σ,
    ite_eq_left (gN_det_pos N), gN_det, denom]
  simp [gN_apply, mulN, mul_comm]

/-- Pin `res`: a level-one form read at `Γ₀(N)`. -/
def res {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ModularForm (CongruenceSubgroup.Gamma0 N : Subgroup SL(2, ℤ)) k :=
  restrict f (gamma0_le_SL N)

omit [NeZero N] in
@[scoped simp] lemma res_apply {k : ℤ} (f : ModularForm 𝒮ℒ k) (τ : ℍ) : res N f τ = f τ := rfl

/-! ## The algebraic core: recovering the scalar from the `E₄`/`E₆` values -/

private lemma pow_four_six_of_sq {t x : ℂ} (h : t ^ 2 = x) : t ^ 4 = x ^ 2 ∧ t ^ 6 = x ^ 3 := by
  constructor <;> [rw [show (4:ℕ) = 2 * 2 from rfl]; rw [show (6:ℕ) = 2 * 3 from rfl]] <;>
    rw [pow_mul, h]

/-- Pin `exists_scalar`: the two discriminant conditions and `a₁³b₂² = a₂³b₁²` determine
`a₂ = w⁴a₁`, `b₂ = w⁶b₁`; the four remaining relations say that the same `w` carries the second
pair `(p₁, q₁)` to `(p₂, q₂)`.  The `(a, b)` half is `ModularCurve.JSeparatesOrbits.exists_scalar`;
the two extra scalars are the degenerate cases `a₁ = 0` (adjust by a cube root of unity) and
`b₁ = 0` (adjust by a fourth root of unity, `1` or `I`). -/
theorem exists_scalar {a₁ b₁ p₁ q₁ a₂ b₂ p₂ q₂ : ℂ}
    (h₁ : a₁ ^ 3 - b₁ ^ 2 ≠ 0) (h₂ : a₂ ^ 3 - b₂ ^ 2 ≠ 0)
    (R1 : a₁ ^ 3 * b₂ ^ 2 = a₂ ^ 3 * b₁ ^ 2)
    (R2 : a₁ * p₂ = a₂ * p₁)
    (R3 : b₁ * q₂ = b₂ * q₁)
    (R4 : a₁ ^ 3 * q₂ ^ 2 = a₂ ^ 3 * q₁ ^ 2)
    (R5 : b₁ ^ 2 * p₂ ^ 3 = b₂ ^ 2 * p₁ ^ 3) :
    ∃ w : ℂ, w ≠ 0 ∧ a₂ = w ^ 4 * a₁ ∧ b₂ = w ^ 6 * b₁ ∧ p₂ = w ^ 4 * p₁ ∧ q₂ = w ^ 6 * q₁ := by
  obtain ⟨w, hw0, ha, hb⟩ := ModularCurve.JSeparatesOrbits.exists_scalar h₁ h₂ R1
  by_cases ha₁ : a₁ = 0
  · subst ha₁
    have hb₁ : b₁ ≠ 0 := by rintro rfl; exact h₁ (by ring)
    have hq : q₂ = w ^ 6 * q₁ := by
      apply mul_left_cancel₀ hb₁
      rw [R3, hb]; ring
    have hp : ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ p₂ = ζ * (w ^ 4 * p₁) := by
      by_cases hp₁ : p₁ = 0
      · have hp₂ : p₂ = 0 := by
          have hle : p₂ ^ 3 = 0 := by
            apply mul_left_cancel₀ (pow_ne_zero 2 hb₁)
            rw [R5, hp₁]; ring
          exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 hle
        subst hp₁
        exact ⟨1, by norm_num, by rw [hp₂]; ring⟩
      · have hcube : p₂ ^ 3 = (w ^ 4 * p₁) ^ 3 := by
          have h : b₁ ^ 2 * p₂ ^ 3 = b₁ ^ 2 * (w ^ 4 * p₁) ^ 3 := by
            rw [R5, hb]; ring
          exact mul_left_cancel₀ (pow_ne_zero 2 hb₁) h
        refine ⟨p₂ / (w ^ 4 * p₁), ?_, ?_⟩
        · rw [div_pow, hcube, div_self (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 4 hw0) hp₁))]
        · rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 4 hw0) hp₁)]
    obtain ⟨ζ, hζ3, hp2⟩ := hp
    have hζ0 : ζ ≠ 0 := by rintro h0; rw [h0] at hζ3; norm_num at hζ3
    have hζ6 : ζ ^ 6 = 1 := by
      rw [show (6:ℕ) = 3 * 2 from rfl, pow_mul, hζ3]; norm_num
    have hζ4 : ζ ^ 4 = ζ := by
      rw [show (4:ℕ) = 3 + 1 from rfl, pow_succ, hζ3, one_mul]
    refine ⟨ζ * w, mul_ne_zero hζ0 hw0, ?_, ?_, ?_, ?_⟩
    · rw [ha, mul_pow]; ring
    · rw [hb, mul_pow, hζ6, one_mul]
    · rw [hp2, mul_pow, hζ4]; ring
    · rw [hq, mul_pow, hζ6, one_mul]
  · by_cases hb₁ : b₁ = 0
    · subst hb₁
      have hp : p₂ = w ^ 4 * p₁ := by
        apply mul_left_cancel₀ ha₁
        rw [R2, ha]; ring
      have hsq : q₂ ^ 2 = (w ^ 6 * q₁) ^ 2 := by
        have h : a₁ ^ 3 * q₂ ^ 2 = a₁ ^ 3 * (w ^ 6 * q₁) ^ 2 := by
          rw [R4, ha]; ring
        exact mul_left_cancel₀ (pow_ne_zero 3 ha₁) h
      have key : ∀ ξ : ℂ, ξ ^ 4 = 1 → ξ ^ 6 * (w ^ 6 * q₁) = q₂ →
          ∃ w' : ℂ, w' ≠ 0 ∧ a₂ = w' ^ 4 * a₁ ∧ b₂ = w' ^ 6 * 0 ∧
            p₂ = w' ^ 4 * p₁ ∧ q₂ = w' ^ 6 * q₁ := by
        intro ξ hξ4 hξq
        have hξ0 : ξ ≠ 0 := by rintro h0; rw [h0] at hξ4; norm_num at hξ4
        refine ⟨ξ * w, mul_ne_zero hξ0 hw0, ?_, ?_, ?_, ?_⟩
        · rw [ha, mul_pow, hξ4, one_mul]
        · rw [hb]; simp
        · rw [hp, mul_pow, hξ4, one_mul]
        · rw [mul_pow, ← hξq]; ring
      by_cases hq₁ : q₁ = 0
      · refine key 1 (by norm_num) ?_
        have hq₂ : q₂ = 0 := by
          have h : a₁ ^ 3 * q₂ ^ 2 = a₁ ^ 3 * 0 ^ 2 := by rw [R4, hq₁]; ring
          have h' : q₂ ^ 2 = 0 := by simpa using mul_left_cancel₀ (pow_ne_zero 3 ha₁) h
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h'
        rw [hq₁, hq₂]; ring
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
        · refine key 1 (by norm_num) ?_
          rw [h, one_pow, one_mul]
        · refine key Complex.I ?_ ?_
          · rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
          · rw [show (6:ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq, h]
            norm_num
    · refine ⟨w, hw0, ha, hb, ?_, ?_⟩
      · apply mul_left_cancel₀ ha₁
        rw [R2, ha]; ring
      · apply mul_left_cancel₀ hb₁
        rw [R3, hb]; ring

/-- Pin `mem_scale_lattice`: the rescaled lattice, read off the two periods. -/
theorem mem_scale_lattice (L : PeriodPair) (α : ℂˣ) (x : ℂ) :
    x ∈ (L.scale α).lattice ↔ ∃ m n : ℤ, (α : ℂ) * (m * L.ω₁ + n * L.ω₂) = x := by
  rw [PeriodPair.mem_lattice]
  simp only [PeriodPair.scale_ω₁, PeriodPair.scale_ω₂]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ring⟩

theorem C₄_ne_zero : (120 * riemannZeta 4 : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (riemannZeta_ne_zero_of_one_lt_re (by norm_num))

theorem C₆_ne_zero : (280 * riemannZeta 6 : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (riemannZeta_ne_zero_of_one_lt_re (by norm_num))

omit [NeZero N] in
/-- Pin `exists_gamma0_of_lattice_rel`: if the level-`N` lattices of `τ₁, τ₂` differ by one
scalar `u`, the matrix `!![a, b; c, d]` read off `u·(aτ₁+b) = τ₂`, `u·(cτ₁+d) = 1` lies in
`Γ₀(N)` and carries `τ₁` to `τ₂`. -/
theorem exists_gamma0_of_lattice_rel (N : ℕ) (τ₁ τ₂ : ℍ) {u : ℂ} (hu : u ≠ 0)
    {a b c d p q r s e f : ℤ}
    (h1 : u * (a * τ₁ + b) = τ₂) (h2 : u * (c * τ₁ + d) = 1)
    (h3 : p * (τ₂ : ℂ) + q = u * τ₁) (h4 : r * (τ₂ : ℂ) + s = u)
    (h5 : u * (e * (N * τ₁) + f) = 1) :
    ∃ γ : CongruenceSubgroup.Gamma0 N, (γ : SL(2, ℤ)) • τ₁ = τ₂ := by

  have hcd : c = e * N ∧ d = f := by
    refine ModularCurve.JSeparatesOrbits.int_indep τ₁ (mul_left_cancel₀ hu ?_)
    rw [h2, ← h5]; push_cast; ring

  have hrow₁ : p * a + q * c = 1 ∧ p * b + q * d = 0 := by
    refine ModularCurve.JSeparatesOrbits.int_indep τ₁ (mul_left_cancel₀ hu ?_)
    push_cast
    linear_combination p * h1 + q * h2 + h3
  have hrow₂ : r * a + s * c = 0 ∧ r * b + s * d = 1 := by
    refine ModularCurve.JSeparatesOrbits.int_indep τ₁ (mul_left_cancel₀ hu ?_)
    push_cast
    linear_combination r * h1 + s * h2 + h4
  have hdet : (a * d - b * c) * (p * s - q * r) = 1 := by
    linear_combination (r * b + s * d) * hrow₁.1 - (r * a + s * c) * hrow₁.2 + hrow₂.2

  have hz : (c : ℂ) * τ₁ + d ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
  have hτ₂ : (τ₂ : ℂ) * (c * τ₁ + d) = a * τ₁ + b := by
    linear_combination -((c : ℂ) * τ₁ + d) * h1 + ((a : ℂ) * τ₁ + b) * h2
  have him : τ₂.im * Complex.normSq (c * τ₁ + d) = (a * d - b * c) * τ₁.im := by
    have h := congrArg Complex.im
      (show (τ₂ : ℂ) * (Complex.normSq ((c : ℂ) * τ₁ + d) : ℂ) =
          (a * τ₁ + b) * (starRingEnd ℂ) (c * τ₁ + d) by
        rw [← Complex.mul_conj, ← mul_assoc, hτ₂])
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im] at h
    rw [zero_add] at h
    rw [h]
    ring
  have hdet1 : a * d - b * c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
    · exact h
    · exfalso
      have hpos : 0 < τ₂.im * Complex.normSq (c * τ₁ + d) :=
        mul_pos τ₂.im_pos (Complex.normSq_pos.2 hz)
      rw [him] at hpos
      have : ((a * d - b * c : ℤ) : ℝ) = -1 := by exact_mod_cast h
      push_cast at this
      rw [this] at hpos
      linarith [τ₁.im_pos]

  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; linarith⟩
  refine ⟨⟨γ, ?_⟩, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem]
    simp [γ, hcd.1]
  · have hmat : ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] := rfl
    have h00 : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a := by simp
    have h01 : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = b := by simp
    have h10 : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := by simp
    have h11 : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = d := by simp
    apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply, hmat, h00, h01, h10, h11]
    have hcast : ∀ n : ℤ, (((algebraMap ℤ ℝ) n : ℝ) : ℂ) = (n : ℂ) := fun n => by
      norm_num
    simp only [hcast]
    rw [div_eq_iff hz, hτ₂]

end Gamma0Separation

open Gamma0Separation in
/-- Pin `solution` / the wrapper's published
`ModularForm.exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne`: two points of `ℍ` that are not
`Γ₀(N)`-conjugate are separated by the ratio `g τ · h τ' / (g τ' · h τ)` of two `Γ₀(N)`-modular
forms of one weight. -/
theorem exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne (N : ℕ) [NeZero N]
    (τ τ' : ℍ) (hτ : ∀ γ : CongruenceSubgroup.Gamma0 N, (γ : SL(2, ℤ)) • τ ≠ τ') :
    ∃ (k : ℤ) (g h : ModularForm (CongruenceSubgroup.Gamma0 N) k),
      (g : ℍ → ℂ) τ * (h : ℍ → ℂ) τ' ≠ (g : ℍ → ℂ) τ' * (h : ℍ → ℂ) τ := by
  by_contra H
  push Not at H

  set A := res N E₄ with hA
  set B := res N E₆ with hB
  set A' := liftN N E₄ with hA'
  set B' := liftN N E₆ with hB'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)

  have R1 := H 12 (((A.mul A).mul A).mcast (by norm_num)) ((B.mul B).mcast (by norm_num))
  have R2 := H 4 A A'
  have R3 := H 6 B B'
  have R4 := H 12 (((A.mul A).mul A).mcast (by norm_num)) ((B'.mul B').mcast (by norm_num))
  have R5 := H 12 ((B.mul B).mcast (by norm_num)) (((A'.mul A').mul A').mcast (by norm_num))
  simp only [hA, hB, hA', hB', coe_mcast, coe_mul, Pi.mul_apply, res_apply, liftN_apply]
    at R1 R2 R3 R4 R5

  have c4ne : (N : ℂ) ^ ((4 : ℤ) - 1) ≠ 0 := zpow_ne_zero _ hN0
  have c6ne : (N : ℂ) ^ ((6 : ℤ) - 1) ≠ 0 := zpow_ne_zero _ hN0
  generalize (N : ℂ) ^ ((4 : ℤ) - 1) = c₄ at R2 R5 c4ne
  generalize (N : ℂ) ^ ((6 : ℤ) - 1) = c₆ at R3 R4 c6ne

  obtain ⟨u, hu, hua, hub, hup, huq⟩ :=
    exists_scalar (a₁ := E₄ τ') (b₁ := E₆ τ') (p₁ := E₄ (mulN N τ')) (q₁ := E₆ (mulN N τ'))
      (a₂ := E₄ τ) (b₂ := E₆ τ) (p₂ := E₄ (mulN N τ)) (q₂ := E₆ (mulN N τ))
      (ModularCurve.JSeparatesOrbits.E₄_cube_sub_E₆_sq_ne_zero τ')
      (ModularCurve.JSeparatesOrbits.E₄_cube_sub_E₆_sq_ne_zero τ)
      (by linear_combination -R1)
      (mul_left_cancel₀ c4ne (by linear_combination -R2))
      (mul_left_cancel₀ c6ne (by linear_combination -R3))
      (mul_left_cancel₀ (pow_ne_zero 2 c6ne) (by linear_combination -R4))
      (mul_left_cancel₀ (pow_ne_zero 3 c4ne) (by linear_combination -R5))

  set uU : ℂˣ := Units.mk0 u hu with huU
  have hcoe : (uU : ℂ) = u := rfl
  have hcoe0 : (uU : ℂ) ≠ 0 := uU.ne_zero
  have hΛ : (PeriodPair.ofTau τ').lattice = ((PeriodPair.ofTau τ).scale uU).lattice := by
    apply PeriodPair.lattice_eq_of_g2_eq_of_g3_eq
    · rw [PeriodPair.g₂_scale, PeriodPair.EisensteinBridge.g₂_ofTau,
        PeriodPair.EisensteinBridge.g₂_ofTau, hua, hcoe]
      field_simp
    · rw [PeriodPair.g₃_scale, PeriodPair.EisensteinBridge.g₃_ofTau,
        PeriodPair.EisensteinBridge.g₃_ofTau, hub, hcoe]
      field_simp
  have hΛN : (PeriodPair.ofTau (mulN N τ')).lattice =
      ((PeriodPair.ofTau (mulN N τ)).scale uU).lattice := by
    apply PeriodPair.lattice_eq_of_g2_eq_of_g3_eq
    · rw [PeriodPair.g₂_scale, PeriodPair.EisensteinBridge.g₂_ofTau,
        PeriodPair.EisensteinBridge.g₂_ofTau, hup, hcoe]
      field_simp
    · rw [PeriodPair.g₃_scale, PeriodPair.EisensteinBridge.g₃_ofTau,
        PeriodPair.EisensteinBridge.g₃_ofTau, huq, hcoe]
      field_simp

  obtain ⟨a, b, h1⟩ : ∃ a b : ℤ, u * (a * τ + b) = τ' := by
    have h := (PeriodPair.ofTau τ').ω₁_mem_lattice
    rw [hΛ, mem_scale_lattice] at h
    simpa only [PeriodPair.ofTau_ω₁, PeriodPair.ofTau_ω₂, mul_one, hcoe] using h
  obtain ⟨c, d, h2⟩ : ∃ c d : ℤ, u * (c * τ + d) = 1 := by
    have h := (PeriodPair.ofTau τ').ω₂_mem_lattice
    rw [hΛ, mem_scale_lattice] at h
    simpa only [PeriodPair.ofTau_ω₁, PeriodPair.ofTau_ω₂, mul_one, hcoe] using h
  obtain ⟨p, q, h3⟩ : ∃ p q : ℤ, p * (τ' : ℂ) + q = u * τ := by
    have h := ((PeriodPair.ofTau τ).scale uU).ω₁_mem_lattice
    rw [← hΛ, PeriodPair.mem_lattice] at h
    simpa only [PeriodPair.ofTau_ω₁, PeriodPair.ofTau_ω₂, PeriodPair.scale_ω₁, mul_one,
      hcoe] using h
  obtain ⟨r, s, h4⟩ : ∃ r s : ℤ, r * (τ' : ℂ) + s = u := by
    have h := ((PeriodPair.ofTau τ).scale uU).ω₂_mem_lattice
    rw [← hΛ, PeriodPair.mem_lattice] at h
    simpa only [PeriodPair.ofTau_ω₁, PeriodPair.ofTau_ω₂, PeriodPair.scale_ω₂, mul_one,
      hcoe] using h
  obtain ⟨e, f, h5⟩ : ∃ e f : ℤ, u * (e * (N * τ) + f) = 1 := by
    have h := (PeriodPair.ofTau (mulN N τ')).ω₂_mem_lattice
    rw [hΛN, mem_scale_lattice] at h
    simpa only [PeriodPair.ofTau_ω₁, PeriodPair.ofTau_ω₂, mul_one, hcoe, coe_mulN] using h
  obtain ⟨γ, hγ⟩ := exists_gamma0_of_lattice_rel N τ τ' hu h1 h2 h3 h4 h5
  exact hτ γ hγ

end ModularForm
