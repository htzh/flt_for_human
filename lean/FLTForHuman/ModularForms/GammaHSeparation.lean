/-
`Γ_H(N)`-orbits of `ℍ` are separated by ratios of modular forms.

`ModularForms/Gamma0Separation.lean` raises the classical `j`-separation of `𝒮ℒ`-orbits to
`Γ₀(N)`.  This module adds the two ingredients the `Γ_H(N)` case needs, and then the `Γ_H(N)`
headline itself:

* the **diamond twist** (`mpow`, `coe_mpow`, `eq_of_sq_eq_of_cube_eq`): the pin's `P = F ^ i` power
  trick, which turns a family of `Γ₀(N)`-twisted forms into a form invariant under the whole
  diamond action, and the square-and-cube argument that pins down the scalar;
* the **`Γ₁`/`Γ_H` dictionary** (`exists_gammaH_coe_eq_of_forall_slash_eq`,
  `exists_gammaH_coe_eq_sum_of_forall_slash_eq`, `exists_gamma1_coe_eq_pow_of_forall_slash_eq`): a
  form of level `Γ₁(M)` invariant under the slash action of `Γ_H(M)` is a form of level `Γ_H(M)`,
  the `H`-average of a `Γ₁(M)`-family is one, and its `i`-th power is a form of weight `i·k` that
  stays diamond-eigen;
* the **assembly** (`exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq`): the
  ratio of the `H`-power-sums of `℘(h/N)` separates the `Γ_H(N)`-orbits, with the `j = 0` and
  `j = 1728` degeneracies (`E₄ = 0`, `E₆ = 0`) split off and handled by the division-values
  theorem `CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq`;
* the **hypothesis removal** (`exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne`): every `Γ_H(N)`
  pair is either `Γ₀(N)`-conjugate — the previous row with `γ₀` — or not, in which case the
  `Γ₀(N)`-headline of `Gamma0Separation` already separates them, and `Γ_H ≤ Γ₀` transports the two
  forms back.

Port notes (order HDH4).

* **Transcription.**  Five pin nodes, each taken whole, at the pin's names and statements: the
  engine in `ModularForm.GammaHDiamondSeparation` and the five headlines at their wrapper names in
  `ModularForm`.  The pin's `P2MW.S_…` machinery is not transcribed, `p2m_export`/`p2m_open` with
  it.
* **Rows imported instead of transcribed** (`WORKORDER-HDH4` §4): `Gamma_le_GammaH` (pin-private
  here, public as `CohCarrier.Gamma_le_GammaH`, `ModularForms/Defs/GammaH.lean`),
  `E₄_cube_sub_E₆_sq_ne_zero` (`ModularCurve.JSeparatesOrbits.E₄_cube_sub_E₆_sq_ne_zero`,
  `ModularCurve/TateSlots/Invariants.lean`).  The pin-private
  `exists_coe_eq_of_forall_slash_eq_of_finiteIndex` and `sum_slash` are transcribed `private` here,
  as in the pin.
* **`[Fintype H]`.**  The wrapper of `exists_gammaH_coe_eq_sum_of_forall_slash_eq` carries
  `[Fintype H]`; the `Γ_H` assembly needs the same instance for a `H` that it only knows to be
  finite, and supplies it locally with `Fintype.ofFinite`.

spec-pin: Theorems/Thm_ModularForm_exists_gammaH_coe_eq_of_forall_slash_eq.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gammaH_coe_eq_of_forall_slash_eq.lean
spec-pin: Theorems/Thm_ModularForm_exists_gammaH_coe_eq_sum_of_forall_slash_eq.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gammaH_coe_eq_sum_of_forall_slash_eq.lean
spec-pin: Theorems/Thm_ModularForm_exists_gamma1_coe_eq_pow_of_forall_slash_eq.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gamma1_coe_eq_pow_of_forall_slash_eq.lean
spec-pin: Theorems/Thm_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq.lean
spec-pin: Theorems/Thm_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne.lean
spec-pin: P2M/Sol/S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne.lean
-/
module

public import FLTForHuman.ModularForms.CohCarrier.DivisionValues
public import FLTForHuman.Elliptic.PeriodPair.InvariantsTorsion
public import FLTForHuman.ModularForms.Gamma0Separation

@[expose] public section

noncomputable section

open scoped MatrixGroups ModularForm

open UpperHalfPlane

namespace ModularForm

/-! ## `Γ₁`/`Γ_H`: the dictionary between levels

A `Γ₁(M)`-form that is invariant under the slash action of every element of `Γ_H(M)` is a
`Γ_H(M)`-form; conversely the `H`-average of a `Γ₀`-twisted `Γ₁(M)`-family is a `Γ_H(M)`-form. -/

section Level

open scoped MatrixGroups

open UpperHalfPlane

/- The diamond-twist block of the pin's `GammaHDiamondSeparation`: the level change by an
arbitrary `Γ' ≤ Γ` and the pin's `P = F ^ i` power trick at level `𝒮ℒ`. -/
namespace GammaHDiamondSeparation

section Restrict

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

end Restrict

/-- Pin `mpow`: the `n`-th power of a level-one form, as a form of weight `n * k`. -/
def mpow {k : ℤ} (f : ModularForm 𝒮ℒ k) : (n : ℕ) → ModularForm 𝒮ℒ ((n : ℤ) * k)
  | 0 => (1 : ModularForm 𝒮ℒ 0).mcast (by simp)
  | (n + 1) => ((mpow f n).mul f).mcast (by push_cast; ring)

@[scoped simp] lemma coe_mpow {k : ℤ} (f : ModularForm 𝒮ℒ k) (n : ℕ) : ⇑(mpow f n) = (⇑f) ^ n := by
  induction n with
  | zero =>
    ext τ
    simp [mpow]
  | succ n ih =>
    ext τ
    change ((mpow f n).mul f) τ = ((⇑f) ^ (n + 1)) τ
    simp [ModularForm.coe_mul, ih, pow_succ]

/-- Pin `eq_of_sq_eq_of_cube_eq`: in `ℂ`, equal squares and equal cubes force equality. -/
theorem eq_of_sq_eq_of_cube_eq {x y : ℂ} (h2 : x ^ 2 = y ^ 2) (h3 : x ^ 3 = y ^ 3) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact h
  · rw [h] at h3 ⊢
    have hy : y ^ 3 = 0 := by linear_combination (-1 / 2 : ℂ) * h3
    have : y = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 hy
    simp [this]

end GammaHDiamondSeparation

/-- Pin (private) `exists_coe_eq_of_forall_slash_eq_of_finiteIndex`: a `Γ`-form whose function is
invariant under `Γ' ≤ Γ`-slash is a `Γ'`-form, for finite-index congruence groups. -/
private theorem exists_coe_eq_of_forall_slash_eq_of_finiteIndex
    (Γ Γ' : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ'.FiniteIndex] (k : ℤ)
    (g : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (hg : ∀ γ ∈ Γ', (⇑g : UpperHalfPlane → ℂ) ∣[k] γ = ⇑g) :
    ∃ f : ModularForm (Γ' : Subgroup (GL (Fin 2) ℝ)) k, (⇑f : UpperHalfPlane → ℂ) = ⇑g := by
  have hinv : ∀ γ ∈ ((Γ' : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)),
      (⇑g : UpperHalfPlane → ℂ) ∣[k] γ = ⇑g := by
    intro γ hγ
    obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hγ
    have h := hg A hA
    rw [ModularForm.SL_slash] at h
    exact h
  refine ⟨{ toFun := ⇑g
            slash_action_eq' := hinv
            holo' := g.holo'
            bdd_at_cusps' := fun {c} hc => ModularFormClass.bdd_at_cusps g
              ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
                ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)) }, rfl⟩

end Level

/-- Pin `solution` of `S_ModularForm_exists_gammaH_coe_eq_of_forall_slash_eq`; published as
`ModularForm.exists_gammaH_coe_eq_of_forall_slash_eq`: a `Γ₁(M)`-form invariant under `Γ_H(M)` is a
`Γ_H(M)`-form. -/
theorem exists_gammaH_coe_eq_of_forall_slash_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (k : ℤ)
    (g : ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
    (hg : ∀ γ ∈ CohCarrier.GammaH M H, (⇑g : UpperHalfPlane → ℂ) ∣[k] γ = ⇑g) :
    ∃ f : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k,
      (⇑f : UpperHalfPlane → ℂ) = ⇑g := by
  have hfi : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (CohCarrier.Gamma_le_GammaH M H)
  exact exists_coe_eq_of_forall_slash_eq_of_finiteIndex _ _ k g hg

/-- Pin (private) `sum_slash`: the slash action is additive. -/
private theorem sum_slash {ι : Type*} (s : Finset ι) (k : ℤ) (γ : GL (Fin 2) ℝ)
    (f : ι → UpperHalfPlane → ℂ) :
    (∑ i ∈ s, f i) ∣[k] γ = ∑ i ∈ s, f i ∣[k] γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SlashAction.zero_slash]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SlashAction.add_slash, ih]

/-- Pin `solution` of `S_ModularForm_exists_gammaH_coe_eq_sum_of_forall_slash_eq`; published as
`ModularForm.exists_gammaH_coe_eq_sum_of_forall_slash_eq`: the `H`-average of a `Γ₀`-twisted
`Γ₁(M)`-family is a `Γ_H(M)`-family, and it stays diamond-eigen. -/
theorem exists_gammaH_coe_eq_sum_of_forall_slash_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) [Fintype H] (k : ℤ)
    (F : ZMod M → ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
    (hF : ∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
      (⇑(F t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(F (t * ((γ 1 1 : ℤ) : ZMod M)))) :
    ∃ V : ZMod M → ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k,
      (∀ t : ZMod M, (⇑(V t) : UpperHalfPlane → ℂ) =
        ∑ h : H, (⇑(F (t * ((h : (ZMod M)ˣ) : ZMod M))) : UpperHalfPlane → ℂ)) ∧
      (∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
        (⇑(V t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(V (t * ((γ 1 1 : ℤ) : ZMod M)))) := by
  classical

  let G : ZMod M → ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k :=
    fun t => ∑ h : H, F (t * ((h : (ZMod M)ˣ) : ZMod M))
  have hGcoe : ∀ t, (⇑(G t) : UpperHalfPlane → ℂ) =
      ∑ h : H, (⇑(F (t * ((h : (ZMod M)ˣ) : ZMod M))) : UpperHalfPlane → ℂ) := by
    intro t
    simp only [G, FunLike.coe_sum]

  have hGslash : ∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
      (⇑(G t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(G (t * ((γ 1 1 : ℤ) : ZMod M))) := by
    intro t γ hγ
    rw [hGcoe, hGcoe, ModularForm.SL_slash, sum_slash]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← ModularForm.SL_slash, hF _ γ hγ, mul_right_comm]

  have hGH : ∀ (t : ZMod M) (u : (ZMod M)ˣ), u ∈ H → G (t * (u : ZMod M)) = G t := by
    intro t u hu
    simp only [G]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨u, hu⟩ : H)) _ _ (fun h => by
      simp [mul_assoc])

  have hGinv : ∀ t, ∀ γ ∈ CohCarrier.GammaH M H, (⇑(G t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(G t) := by
    intro t γ hγ
    obtain ⟨h0, hH⟩ := CohCarrier.mem_GammaH_iff.mp hγ
    rw [hGslash t γ h0]
    have := hGH t _ hH
    rw [CohCarrier.val_gamma0Units] at this
    exact congrArg _ this
  choose V hV using fun t =>
    ModularForm.exists_gammaH_coe_eq_of_forall_slash_eq M H k (G t) (hGinv t)
  refine ⟨V, fun t => (hV t).trans (hGcoe t), fun t γ hγ => ?_⟩
  rw [hV, hV, hGslash t γ hγ]

/-- Pin `solution` of `S_ModularForm_exists_gamma1_coe_eq_pow_of_forall_slash_eq`; published as
`ModularForm.exists_gamma1_coe_eq_pow_of_forall_slash_eq`: the `i`-th power of a diamond-eigen
`Γ₁(M)`-family is again one, of weight `i·k`. -/
theorem exists_gamma1_coe_eq_pow_of_forall_slash_eq
    (M : ℕ) [NeZero M] (k : ℤ) (i : ℕ)
    (F : ZMod M → ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
    (hF : ∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
      (⇑(F t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(F (t * ((γ 1 1 : ℤ) : ZMod M)))) :
    ∃ P : ZMod M → ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) ((i : ℤ) * k),
      (∀ t : ZMod M, (⇑(P t) : UpperHalfPlane → ℂ) = (⇑(F t) : UpperHalfPlane → ℂ) ^ i) ∧
      (∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
        (⇑(P t) : UpperHalfPlane → ℂ) ∣[(i : ℤ) * k] γ = ⇑(P (t * ((γ 1 1 : ℤ) : ZMod M)))) := by
  induction i with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) * k = 0 by simp]
    refine ⟨fun _ => ModularForm.const 1, fun t => ?_, fun t γ _ => ?_⟩
    · rw [pow_zero]; rfl
    · have h := ModularForm.is_invariant_const γ (1 : ℂ)
      exact h
  | succ i ih =>
    obtain ⟨P, hP1, hP2⟩ := ih
    rw [show ((i + 1 : ℕ) : ℤ) * k = (i : ℤ) * k + k by push_cast; ring]
    refine ⟨fun t => (P t).mul (F t), fun t => ?_, fun t γ hγ => ?_⟩
    · rw [ModularForm.coe_mul, hP1, pow_succ]
    · simp only [ModularForm.coe_mul]
      rw [ModularForm.mul_slash_SL2, hP2 t γ hγ, hF t γ hγ]


open GammaHDiamondSeparation in
/-- Pin `solution` of `S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq`;
published as `ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq`.
The `Γ_H(N)`-separation, conditional on the two points being `Γ₀(N)`-conjugate:

the power sums of the division values `℘(h/N)`, `h ∈ H`, of `τ` and of `γ₀ • τ` run over the whole
`H`-orbit, so they separate the `Γ_H(N)`-orbit as soon as `τ` is not `E₄`- or `E₆`-degenerate; in
the two degenerate cases (`j = 1728`, `j = 0`) the division-values theorem
`CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq` takes over with `d = 2`
respectively `d = 3`. -/
theorem exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (τ τ' : UpperHalfPlane)
    (hτ : ∀ γ ∈ CohCarrier.GammaH N H, γ • τ ≠ τ')
    (γ₀ : SL(2, ℤ)) (hγ₀ : γ₀ ∈ CongruenceSubgroup.Gamma0 N) (hτ' : γ₀ • τ = τ') :
    ∃ (k : ℤ) (g h : ModularForm (CohCarrier.GammaH N H : Subgroup (GL (Fin 2) ℝ)) k),
      (g : UpperHalfPlane → ℂ) τ * (h : UpperHalfPlane → ℂ) τ' ≠
        (g : UpperHalfPlane → ℂ) τ' * (h : UpperHalfPlane → ℂ) τ := by
  classical
  subst hτ'
  by_contra hcon
  push Not at hcon
  let : Fintype H := Fintype.ofFinite H

  have hle : ((CohCarrier.GammaH N H : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ :=
    Subgroup.map_le_range _ _
  have hγ₀SL : ((γ₀ : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ₀, rfl⟩

  set D : ℂ := denom ((γ₀ : SL(2, ℤ)) : GL (Fin 2) ℝ) ↑τ with hD
  have hD0 : D ≠ 0 := denom_ne_zero _ τ

  have step : ∀ (k : ℤ) (g : ModularForm (CohCarrier.GammaH N H : Subgroup (GL (Fin 2) ℝ)) k)
      (A : ModularForm 𝒮ℒ k) (y : ℂ), g (γ₀ • τ) = D ^ k * y → A τ ≠ 0 → g τ = y := by
    intro k g A y hg hA
    have h1 := hcon k g (restrict A hle)
    simp only [restrict_apply] at h1
    have hAsl : (⇑A : ℍ → ℂ) ∣[k] γ₀ = ⇑A := by
      rw [ModularForm.SL_slash]
      exact SlashInvariantFormClass.slash_action_eq A _ hγ₀SL
    have hAγ : A (γ₀ • τ) = D ^ k * A τ := by
      have h2 := congrFun hAsl τ
      rw [ModularForm.SL_slash_apply, ← hD, _root_.zpow_neg,
        mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero k hD0)] at h2
      rw [h2]; ring
    rw [hAγ, hg] at h1
    have h3 : (g τ - y) * (D ^ k * A τ) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (mul_ne_zero (zpow_ne_zero _ hD0) hA)

  obtain ⟨W, hWval, hWslash, -⟩ :=
    PeriodPair.exists_gamma1_two_eq_weierstrassP_and_slash_and_qExpansion_coeff N
  have hWv : ∀ (t : ZMod N) (z : ℍ), W t z =
      12 * ((2 * Real.pi * Complex.I) ^ 2)⁻¹ * (PeriodPair.ofTau z).weierstrassP ((t.val : ℂ) / N) :=
    hWval (fun z => PeriodPair.ofTau z) (fun z => ⟨PeriodPair.ofTau_ω₁ z, PeriodPair.ofTau_ω₂ z⟩)
  set c : ℂ := 12 * ((2 * Real.pi * Complex.I) ^ 2)⁻¹ with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero _ ?_))
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

  set x : ℕ → ℂ := fun i => ∑ h : H, (W ((h : (ZMod N)ˣ) : ZMod N) τ) ^ i with hx
  set y : ℕ → ℂ := fun i =>
    ∑ h : H, (W (((γ₀ 1 1 : ℤ) : ZMod N) * ((h : (ZMod N)ˣ) : ZMod N)) τ) ^ i with hy
  have forms : ∀ i : ℕ, ∃ g : ModularForm (CohCarrier.GammaH N H : Subgroup (GL (Fin 2) ℝ)) ((i : ℤ) * 2),
      g τ = x i ∧ g (γ₀ • τ) = D ^ ((i : ℤ) * 2) * y i := by
    intro i
    obtain ⟨P, hPval, hPslash⟩ :=
      exists_gamma1_coe_eq_pow_of_forall_slash_eq N 2 i W hWslash
    obtain ⟨V, hVval, hVslash⟩ :=
      exists_gammaH_coe_eq_sum_of_forall_slash_eq N H ((i : ℤ) * 2) P hPslash
    refine ⟨V 1, ?_, ?_⟩
    · have hv := congrFun (hVval 1) τ
      simp only [Finset.sum_apply, one_mul, hPval, Pi.pow_apply] at hv
      rw [hv]
    · have hs := congrFun (hVslash 1 γ₀ hγ₀) τ
      rw [ModularForm.SL_slash_apply, ← hD, one_mul, _root_.zpow_neg,
        mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ hD0)] at hs
      have hv := congrFun (hVval ((γ₀ 1 1 : ℤ) : ZMod N)) τ
      simp only [Finset.sum_apply, hPval, Pi.pow_apply] at hv
      rw [hs, hv, hy]
      ring
  have key : ∀ (i : ℕ) (A : ModularForm 𝒮ℒ ((i : ℤ) * 2)), A τ ≠ 0 → x i = y i := by
    intro i A hA
    obtain ⟨g, hg1, hg2⟩ := forms i
    rw [← hg1]
    exact step _ g A _ hg2 hA

  have anchor : ∀ (a b i : ℕ), 2 * a + 3 * b = i → (E₄ τ ≠ 0 ∨ a = 0) → (E₆ τ ≠ 0 ∨ b = 0) →
      ∃ A : ModularForm 𝒮ℒ ((i : ℤ) * 2), A τ ≠ 0 := by
    intro a b i hi h4 h6
    refine ⟨((mpow E₄ a).mul (mpow E₆ b)).mcast (by rw [← hi]; push_cast; ring), ?_⟩
    simp only [ModularForm.coe_mcast, ModularForm.coe_mul, Pi.mul_apply, coe_mpow, Pi.pow_apply]
    refine mul_ne_zero ?_ ?_
    · rcases h4 with h | rfl
      · exact pow_ne_zero _ h
      · simp
    · rcases h6 with h | rfl
      · exact pow_ne_zero _ h
      · simp
  have hE := ModularCurve.JSeparatesOrbits.E₄_cube_sub_E₆_sq_ne_zero τ

  have hxP : ∀ i, x i = c ^ i * ∑ h : H,
      (PeriodPair.ofTau τ).weierstrassP ((((h : (ZMod N)ˣ) : ZMod N).val : ℂ) / N) ^ i := by
    intro i
    rw [hx]
    simp only [hWv, mul_pow, Finset.mul_sum]
  have hyP : ∀ i, y i = c ^ i * ∑ h : H, (PeriodPair.ofTau τ).weierstrassP
      ((((CohCarrier.gamma0Units N ⟨γ₀, hγ₀⟩ * (h : (ZMod N)ˣ) : (ZMod N)ˣ) : ZMod N).val : ℂ) / N) ^ i := by
    intro i
    rw [hy]
    simp only [hWv, mul_pow, Finset.mul_sum, Units.val_mul]
    rfl
  have keyP : ∀ (i : ℕ) (A : ModularForm 𝒮ℒ ((i : ℤ) * 2)), A τ ≠ 0 →
      ∑ h : H, (PeriodPair.ofTau τ).weierstrassP ((((h : (ZMod N)ˣ) : ZMod N).val : ℂ) / N) ^ i =
      ∑ h : H, (PeriodPair.ofTau τ).weierstrassP
        ((((CohCarrier.gamma0Units N ⟨γ₀, hγ₀⟩ * (h : (ZMod N)ˣ) : (ZMod N)ˣ) : ZMod N).val : ℂ) / N) ^ i := by
    intro i A hA
    apply mul_left_cancel₀ (pow_ne_zero i hc0)
    rw [← hxP, ← hyP]
    exact key i A hA

  obtain ⟨hg2, hg3⟩ := PeriodPair.g2_ofTau_and_g3_ofTau τ
  by_cases h6 : E₆ τ = 0
  ·
    have h4 : E₄ τ ≠ 0 := fun h4 => hE (by rw [h4, h6]; ring)
    have hg3' : (PeriodPair.ofTau τ).g₃ = 0 := by rw [hg3, h6, mul_zero]
    obtain ⟨γ, hγ, hγτ⟩ :=
      CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq N H τ γ₀ hγ₀ 2
        (Or.inr (Or.inl ⟨rfl, hg3'⟩)) (fun j _ => by
          obtain ⟨A, hA⟩ := anchor j 0 (2 * j) (by ring) (Or.inl h4) (Or.inr rfl)
          exact keyP (2 * j) A hA)
    exact hτ γ hγ hγτ
  · by_cases h4 : E₄ τ = 0
    ·
      have hg2' : (PeriodPair.ofTau τ).g₂ = 0 := by rw [hg2, h4, mul_zero]
      obtain ⟨γ, hγ, hγτ⟩ :=
        CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq N H τ γ₀ hγ₀ 3
          (Or.inr (Or.inr ⟨rfl, hg2'⟩)) (fun j _ => by
            obtain ⟨A, hA⟩ := anchor 0 j (3 * j) (by ring) (Or.inr rfl) (Or.inl h6)
            exact keyP (3 * j) A hA)
      exact hτ γ hγ hγτ
    ·
      have hx1 : x 1 = y 1 := by
        obtain ⟨g, hg1, hgγ⟩ := forms 1
        have hgγ' : g (γ₀ • τ) = D ^ (2 : ℕ) * y 1 := by
          rw [hgγ, show ((1 : ℕ) : ℤ) * 2 = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
        have hsq : ((g.mul g).mcast (by norm_num) :
            ModularForm (CohCarrier.GammaH N H : Subgroup (GL (Fin 2) ℝ)) 4) τ = (y 1) ^ 2 := by
          refine step 4 _ E₄ ((y 1) ^ 2) ?_ h4
          simp only [ModularForm.coe_mcast, ModularForm.coe_mul, Pi.mul_apply, hgγ']
          rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
          ring
        have hcu : (((g.mul g).mul g).mcast (by norm_num) :
            ModularForm (CohCarrier.GammaH N H : Subgroup (GL (Fin 2) ℝ)) 6) τ = (y 1) ^ 3 := by
          refine step 6 _ E₆ ((y 1) ^ 3) ?_ h6
          simp only [ModularForm.coe_mcast, ModularForm.coe_mul, Pi.mul_apply, hgγ']
          rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by norm_num, zpow_natCast]
          ring
        simp only [ModularForm.coe_mcast, ModularForm.coe_mul, Pi.mul_apply, hg1] at hsq hcu
        exact eq_of_sq_eq_of_cube_eq (by rw [← hsq]; ring) (by rw [← hcu]; ring)
      obtain ⟨γ, hγ, hγτ⟩ :=
        CohCarrier.exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq N H τ γ₀ hγ₀ 1
          (Or.inl rfl) (fun j hj => by
            rw [one_mul]
            obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
            · obtain ⟨A, hA⟩ := anchor m 0 (2 * m) (by ring) (Or.inl h4) (Or.inl h6)
              exact keyP (2 * m) A hA
            · rcases Nat.eq_zero_or_pos m with rfl | hm
              ·
                apply mul_left_cancel₀ (pow_ne_zero 1 hc0)
                rw [← hxP, ← hyP]
                simpa using hx1
              · obtain ⟨A, hA⟩ := anchor (m - 1) 1 (2 * m + 1) (by omega) (Or.inl h4) (Or.inl h6)
                exact keyP (2 * m + 1) A hA)
      exact hτ γ hγ hγτ

open GammaHDiamondSeparation in
/-- Pin `solution` of `S_ModularForm_exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne`;
published as `ModularForm.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne`: two points of `ℍ`
that are not `Γ_H(N)`-conjugate are separated by the ratio `g τ · h τ' / (g τ' · h τ)` of two
`Γ_H(N)`-modular forms of one weight. -/
theorem exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (τ τ' : UpperHalfPlane)
    (hτ : ∀ γ ∈ CohCarrier.GammaH N H, γ • τ ≠ τ') :
    ∃ (k : ℤ) (g h : ModularForm (CohCarrier.GammaH N H : Subgroup (GL (Fin 2) ℝ)) k),
      (g : UpperHalfPlane → ℂ) τ * (h : UpperHalfPlane → ℂ) τ' ≠
        (g : UpperHalfPlane → ℂ) τ' * (h : UpperHalfPlane → ℂ) τ := by
  classical
  by_cases hex : ∃ γ₀ : SL(2, ℤ), γ₀ ∈ CongruenceSubgroup.Gamma0 N ∧ γ₀ • τ = τ'
  · obtain ⟨γ₀, hγ₀, hτ'⟩ := hex
    exact exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq N H τ τ' hτ γ₀ hγ₀ hτ'
  · have h0 : ∀ γ : CongruenceSubgroup.Gamma0 N, (γ : SL(2, ℤ)) • τ ≠ τ' :=
      fun γ hγ => hex ⟨γ.1, γ.2, hγ⟩
    obtain ⟨k, g, h, hne⟩ :=
      ModularForm.exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne N τ τ' h0
    have hle : ((CohCarrier.GammaH N H : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
        ((CongruenceSubgroup.Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) :=
      Subgroup.map_mono (CohCarrier.GammaH_le_Gamma0 H)
    refine ⟨k, restrict g hle, restrict h hle, ?_⟩
    rw [restrict_apply, restrict_apply]
    exact hne

end ModularForm
