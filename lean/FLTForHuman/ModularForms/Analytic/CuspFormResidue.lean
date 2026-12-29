/-
  The residue of a weight-two cusp form, read against a meromorphic function on `ℍ`.

  Let `Γ ⊆ SL(2, ℤ)` have finite index, let `f` be a cusp form of weight `2` for `Γ`, let
  `F : ℍ → ℂ` be meromorphic on the upper half plane, `Γ`-invariant, with at most simple zeros of
  `F - t`, and suppose that `F` has a finite limit different from `t` at every cusp.  Then the
  quotient `ω = f / (F - t)` — the integrand of the Eichler–Shimura period integral — has a
  principal part `c τ / (z - τ)` at every `τ ∈ ℍ`, the residue function `c` is `Γ`-invariant, it is
  supported on the zeros of `F - t` (the points where `F = t`), and its sum over a fundamental set
  for the action of `Γ`, weighted by the inverse of the size of the stabiliser, vanishes.

  This module is the engine of the pin's node `S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean`
  — the part of it that closes above the residue-sum row: the residue uniqueness and the transport
  of a principal part along an analytic map (`residue_unique`, `residue_transport`), the existence
  of the principal part at a point where `F - t` has order at most one
  (`exists_principalPart_of_meromorphicOrderAt_le_one`), the Möbius map of the slash action (`mob`
  and its lemmas), the slash invariance of `ω` (`slash_invariant_div_sub_apply`,
  `slash_invariant_div_sub`), the exponential decay of `ω` at every cusp
  (`isBigO_exp_slash_div_sub`), and the analyticity of `f ∘ ofComplex`
  (`analyticAt_ofComplex_cuspForm`).

  The node's headline `exists_residue_cuspForm_div_sub` is **not stated here**: its last conjunct
  is the residue-sum vanishing for a slash-invariant `ω`, which is the next node of the chain, and
  that node is stated above this one (its proof uses the engine below).  The headline is stated at
  the pin's text with no added hypothesis, beside the residue-sum row it consumes.  What is here is
  what that row and the headline both use.

  Provenance, pinned at `aa2d8b3`:
  * `Theorems/Thm_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean`, at
    `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean`
  * `P2M/Sol/S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean`, at
    `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean`

  spec-pin: Theorems/Thm_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean
  spec-pin: P2M/Sol/S_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean
  spec-pin: P2M/Sol/S_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology ModularForm Manifold

namespace UpperHalfPlane

namespace CuspFormResidue

/-- The residue is unique: a function with two principal parts `a / (z - z₀) + g` and
`b / (z - z₀) + g'` at the same point `z₀`, with both remainders analytic, has `a = b`.

Subtracting the two expansions gives `(z - z₀) * (g' z - g z) = a - b` on a punctured
neighbourhood of `z₀`, and the left side tends to `0` while the right side is constant. -/
theorem residue_unique {F : ℂ → ℂ} {z₀ : ℂ} {a b : ℂ} {g g' : ℂ → ℂ}
    (hg : AnalyticAt ℂ g z₀) (hg' : AnalyticAt ℂ g' z₀)
    (h : ∀ᶠ z in 𝓝[≠] z₀, F z = a / (z - z₀) + g z)
    (h' : ∀ᶠ z in 𝓝[≠] z₀, F z = b / (z - z₀) + g' z) : a = b := by
  have hev : ∀ᶠ z in 𝓝[≠] z₀, (z - z₀) * (g' z - g z) = a - b := by
    filter_upwards [h, h', self_mem_nhdsWithin] with z hz hz' hne
    have hzne : z - z₀ ≠ 0 := sub_ne_zero.2 hne
    have e := hz.symm.trans hz'
    rw [div_add' _ _ _ hzne, div_add' _ _ _ hzne, div_left_inj' hzne] at e
    linear_combination -e
  have hlim : Tendsto (fun z => (z - z₀) * (g' z - g z)) (𝓝[≠] z₀) (𝓝 0) := by
    have hc : ContinuousAt (fun z => (z - z₀) * (g' z - g z)) z₀ :=
      (continuousAt_id.sub continuousAt_const).mul (hg'.continuousAt.sub hg.continuousAt)
    have := hc.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℂ => a - b) (𝓝[≠] z₀) (𝓝 (a - b)) := tendsto_const_nhds
  have := tendsto_nhds_unique (hlim.congr' hev) hconst
  exact (sub_eq_zero.1 this.symm)

/-- The difference quotient of an analytic function is analytic.

If `u` has a power series `p` at `x`, then `dslope u x` has the power series `p.fslope` there,
which is again a power series. -/
private lemma analyticAt_dslope {u : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ u x) :
    AnalyticAt ℂ (dslope u x) x := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q.fslope, hq.has_fpower_series_dslope_fslope⟩

/-- Transport of a principal part along an analytic coordinate change.

Let `om` have the principal part `c / (z - a) + g` at `a`, with `g` analytic there, and let
`M` be analytic at `b` with `M b = a` and `deriv M b ≠ 0`.  Then the pullback
`w ↦ om (M w) * deriv M w` has the principal part `c / (w - b) + g₂` at `b`, with `g₂` analytic.

This is the residue statement of the change-of-variables formula: near `b`,
`M w - a = (w - b) * dslope M b w` with `dslope M b` analytic and nonvanishing at `b`, so
`om (M w) * deriv M w = c * deriv M w / (dslope M b w) * 1 / (w - b) + g (M w) * deriv M w`,
and the coefficient of `1 / (w - b)` is `c`, because `deriv M b / dslope M b b = 1`. -/
theorem residue_transport {om : ℂ → ℂ} {a b c : ℂ} {g M : ℂ → ℂ}
    (hg : AnalyticAt ℂ g a) (hexp : ∀ᶠ z in 𝓝[≠] a, om z = c / (z - a) + g z)
    (hM : AnalyticAt ℂ M b) (hMb : M b = a) (hM' : deriv M b ≠ 0) :
    ∃ g2 : ℂ → ℂ, AnalyticAt ℂ g2 b ∧
      ∀ᶠ w in 𝓝[≠] b, om (M w) * deriv M w = c / (w - b) + g2 w := by
  have hds : AnalyticAt ℂ (dslope M b) b := analyticAt_dslope hM
  have hds_b : dslope M b b = deriv M b := dslope_same M b
  have hdsne : ∀ᶠ w in 𝓝 b, dslope M b w ≠ 0 :=
    hds.continuousAt.eventually_ne (hds_b ▸ hM')
  have hMsub : ∀ᶠ w in 𝓝[≠] b, M w - a = (w - b) * dslope M b w := by
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ b)
    rw [dslope_of_ne M hw, slope_def_field, ← hMb]
    rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hw)]
  have hMne : ∀ᶠ w in 𝓝[≠] b, M w ≠ a := by
    filter_upwards [hMsub, hdsne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with w hsub hne (hwb : w ≠ b) hMa
    rcases mul_eq_zero.mp (hsub.symm.trans (sub_eq_zero.mpr hMa)) with h | h
    · exact hwb (sub_eq_zero.mp h)
    · exact hne h
  have hMten : Tendsto M (𝓝[≠] b) (𝓝[≠] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [hMne] with w hw; simpa using hw⟩
    have := hM.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {b}ᶜ))
    rwa [hMb] at this
  have hexp' : ∀ᶠ w in 𝓝[≠] b, om (M w) = c / (M w - a) + g (M w) := hMten.eventually hexp
  have hqan : AnalyticAt ℂ (fun u => deriv M u / dslope M b u) b :=
    hM.deriv.div hds (hds_b ▸ hM')
  have hgM : AnalyticAt ℂ (fun w => g (M w)) b := by
    have : AnalyticAt ℂ g (M b) := hMb ▸ hg
    exact this.comp hM
  refine ⟨fun w => c * dslope (fun u => deriv M u / dslope M b u) b w + g (M w) * deriv M w,
    (analyticAt_const.mul (analyticAt_dslope hqan)).add (hgM.mul hM.deriv), ?_⟩
  have hq_b : deriv M b / dslope M b b = 1 := by
    rw [hds_b, div_self hM']
  filter_upwards [hexp', hMsub, hdsne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with w hom hsub hne (hwb : w ≠ b)
  rw [hom, dslope_of_ne _ hwb, slope_def_field, hq_b, hsub]
  have hwb' : w - b ≠ 0 := sub_ne_zero.mpr hwb
  field_simp
  ring

/-- Existence of the principal part of `fh / Ft` at a point at which `Ft` has order at most one.

If `fh` is analytic at `a`, `Ft` is meromorphic at `a` and `meromorphicOrderAt Ft a ≤ 1`, then
`fh / Ft` has a principal part `p.1 / (z - a) + p.2 z` with `p.2` analytic at `a`, and `p.1` can
only be nonzero when `Ft` actually vanishes at `a` (`0 < meromorphicOrderAt Ft a`): there is no
residue where `F - t` is regular.

Write `Ft z = (z - a) ^ d • ψ z` with `d` the order and `ψ` analytic and nonvanishing at `a`.
If `d = 1` the principal part is that of `fh / ψ` divided by `z - a`, of residue `fh a / ψ a`; if
`d ≤ 0` the quotient `fh z * (z - a) ^ (-d) / ψ z` is analytic at `a` and there is no pole. -/
theorem exists_principalPart_of_meromorphicOrderAt_le_one {fh Ft : ℂ → ℂ} {a : ℂ}
    (hfa : AnalyticAt ℂ fh a) (hFm : MeromorphicAt Ft a)
    (hs : meromorphicOrderAt Ft a ≤ 1) :
    ∃ p : ℂ × (ℂ → ℂ), AnalyticAt ℂ p.2 a ∧
      (p.1 ≠ 0 → 0 < meromorphicOrderAt Ft a) ∧
      ∀ᶠ z in 𝓝[≠] a, fh z / Ft z = p.1 / (z - a) + p.2 z := by
  have hne_top : meromorphicOrderAt Ft a ≠ ⊤ := by
    intro h
    rw [h] at hs
    exact absurd hs (by simp)
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hne_top
  obtain ⟨ψ, hψan, hψ0, hfac⟩ := (meromorphicOrderAt_eq_int_iff hFm).mp hd.symm
  have hψne : ∀ᶠ z in 𝓝 a, ψ z ≠ 0 := hψan.continuousAt.eventually_ne hψ0
  have hdle : d ≤ 1 := by
    have : (d : WithTop ℤ) ≤ (1 : ℤ) := hd ▸ hs
    exact_mod_cast this
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨(fh a / ψ a, dslope (fun z => fh z / ψ z) a),
      analyticAt_dslope (hfa.div hψan hψ0), fun _ => ?_, ?_⟩
    · rw [← hd]
      exact_mod_cast zero_lt_one
    · filter_upwards [hfac, hψne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with z hz hne (hza : z ≠ a)
      rw [hz, dslope_of_ne _ hza, slope_def_field]
      have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
      rw [zpow_one, smul_eq_mul]
      field_simp
      ring
  · have hd0 : d ≤ 0 := by omega
    obtain ⟨n, hn⟩ : ∃ n : ℕ, d = -(n : ℤ) :=
      ⟨(-d).toNat, by omega⟩
    refine ⟨(0, fun z => fh z * (z - a) ^ n / ψ z),
      (hfa.mul ((analyticAt_id.sub analyticAt_const).pow n)).div hψan hψ0,
      fun h => absurd rfl h, ?_⟩
    filter_upwards [hfac, hψne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz hne (hza : z ≠ a)
    have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
    rw [hz, smul_eq_mul, hn, zpow_neg, zpow_natCast, zero_div, zero_add]
    field_simp

/-- The real matrix of `γ`, read through the coercion to `GL`, is the one `mapGL ℝ` gives. -/
private lemma coe_eq_mapGL (γ : SL(2, ℤ)) :
    ((γ : GL (Fin 2) ℝ)) = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  ext i j
  simp [Matrix.SpecialLinearGroup.mapGL, Matrix.SpecialLinearGroup.toGL]

/-- The determinant of the real matrix underlying `mapGL ℝ γ` is one. -/
private lemma det_mapGL (γ : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ) γ).val.det = 1 := by
  have h : ((Matrix.SpecialLinearGroup.mapGL ℝ) γ).val
      = ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  rw [h, Matrix.SpecialLinearGroup.det_coe]

/-- The determinant of the real matrix underlying `mapGL ℝ γ` is positive. -/
private lemma det_mapGL_pos (γ : SL(2, ℤ)) :
    0 < ((Matrix.SpecialLinearGroup.mapGL ℝ) γ).val.det := by
  rw [det_mapGL]; norm_num

/-- The determinant of the real matrix of `γ` is one. -/
private lemma det_coe_SL (γ : SL(2, ℤ)) : ((γ : GL (Fin 2) ℝ)).val.det = 1 := by
  rw [coe_eq_mapGL, det_mapGL]

/-- The determinant of the real matrix of `γ` is positive. -/
private lemma det_coe_SL_pos (γ : SL(2, ℤ)) : 0 < ((γ : GL (Fin 2) ℝ)).val.det := by
  rw [det_coe_SL]; norm_num

/-- The Möbius transformation of `ℂ` attached to `γ ∈ SL(2, ℤ)`: the fractional linear map
`z ↦ (γ₀₀ z + γ₀₁) / (γ₁₀ z + γ₁₁)`.  It is defined on all of `ℂ` — the denominator vanishes only
off the upper half plane — and on the upper half plane it is the action of `γ` on `ℍ`. -/
noncomputable def mob (γ : SL(2, ℤ)) : ℂ → ℂ :=
  fun z => num (γ : GL (Fin 2) ℝ) z / denom (γ : GL (Fin 2) ℝ) z

/-- On the upper half plane, `mob γ` is the action of `γ` on `ℍ`. -/
theorem mob_coe (γ : SL(2, ℤ)) (v : ℍ) : mob γ ↑v = ↑(γ • v) := by
  rw [mob, coe_eq_mapGL,
    ← UpperHalfPlane.coe_smul_of_det_pos (g := Matrix.SpecialLinearGroup.mapGL ℝ γ)
      (det_mapGL_pos γ) v,
    MulAction.compHom_smul_def]

/-- `mob γ` agrees with the action spelling on the upper half plane, which is open. -/
private lemma mob_eventuallyEq (γ : SL(2, ℤ)) (v : ℍ) :
    (fun z : ℂ => (((Matrix.SpecialLinearGroup.mapGL ℝ γ • ofComplex z : ℍ) : ℂ)))
      =ᶠ[𝓝 (↑v : ℂ)] mob γ := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds v.im_pos] with z hz
  have h := (mob_coe γ (ofComplex z)).symm
  rw [ofComplex_apply_of_im_pos hz] at h ⊢
  rw [MulAction.compHom_smul_def] at h
  exact h

/-- `mob γ` is analytic at every point of the upper half plane. -/
theorem analyticAt_mob (γ : SL(2, ℤ)) (v : ℍ) : AnalyticAt ℂ (mob γ) ↑v :=
  (analyticAt_smul (det_mapGL_pos γ) v).congr (mob_eventuallyEq γ v)

/-- The derivative of `mob γ` at a point of the upper half plane, in the entries of `γ`. -/
private lemma deriv_mob (γ : SL(2, ℤ)) (v : ℍ) :
    deriv (mob γ) ↑v = ((γ : GL (Fin 2) ℝ)).val.det / denom ((γ : GL (Fin 2) ℝ)) v ^ 2 := by
  rw [← (mob_eventuallyEq γ v).deriv_eq, deriv_smul (det_mapGL_pos γ), ← coe_eq_mapGL]

/-- The derivative of `mob γ` does not vanish on the upper half plane. -/
theorem deriv_mob_ne_zero (γ : SL(2, ℤ)) (v : ℍ) : deriv (mob γ) ↑v ≠ 0 := by
  rw [deriv_mob]
  exact div_ne_zero (by exact_mod_cast (det_coe_SL_pos γ).ne')
    (pow_ne_zero _ (denom_ne_zero _ v))

/-- The residue of `f / (F - t)` is `SL(2, ℤ)`-invariant where the slash action acts trivially:
for `γ ∈ Γ` and `v ∈ ℍ`,
`f (mob γ v) / (F (mob γ v) - t) * deriv (mob γ) v = f v / (F v - t)`.

The cusp form contributes the automorphy factor `denom γ v ^ 2` (that is
`f (γ • v) = denom γ v ^ 2 * f v`), `F` is `Γ`-invariant, and the derivative of `mob γ` is
`det / denom γ v ^ 2 = 1 / denom γ v ^ 2`; the two factors cancel. -/
theorem slash_invariant_div_sub_apply {Γ : Subgroup SL(2, ℤ)} (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (hΓ : ∀ γ ∈ Γ, ∀ τ : ℍ, F (γ • τ) = F τ) (t : ℂ) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (v : ℍ) :
    f (ofComplex (mob γ ↑v)) / (F (ofComplex (mob γ ↑v)) - t) * deriv (mob γ) ↑v
      = f (ofComplex ↑v) / (F (ofComplex ↑v) - t) := by
  have hfγ : f (γ • v) = f v * denom γ v ^ (2 : ℤ) := by
    rw [SlashInvariantForm.slash_action_eqn_SL'' f hγ v, mul_comm]
  rw [mob_coe, ofComplex_apply, ofComplex_apply, deriv_mob, hΓ γ hγ v, hfγ, det_coe_SL]
  have hdγ : denom ((γ : GL (Fin 2) ℝ)) v ≠ 0 := denom_ne_zero _ v
  field_simp
  norm_num

/-- `f / (F - t)` is slash invariant under `Γ`: for `γ ∈ Γ`,
`(fun v => f v / (F v - t)) ∣[(2 : ℤ)] γ = fun v => f v / (F v - t)`.

Pointwise this is `f (γ • v) * denom γ v ^ (-2) / (F v - t) = f v / (F v - t)`, which is the
automorphy factor of `f` in the form `f (γ • v) * denom γ v ^ (-2) = f v` together with the
`Γ`-invariance of `F`. -/
theorem slash_invariant_div_sub {Γ : Subgroup SL(2, ℤ)} (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (hΓ : ∀ γ ∈ Γ, ∀ τ : ℍ, F (γ • τ) = F τ) (t : ℂ) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    (fun v : ℍ => f v / (F v - t)) ∣[(2 : ℤ)] γ = fun v : ℍ => f v / (F v - t) := by
  funext v
  rw [ModularForm.SL_slash_apply]
  have hf : f (γ • v) * denom γ v ^ (-(2 : ℤ)) = f v := by
    calc f (γ • v) * denom γ v ^ (-(2 : ℤ))
        = (denom γ v ^ (2 : ℤ) * f v) * denom γ v ^ (-(2 : ℤ)) := by
          rw [SlashInvariantForm.slash_action_eqn_SL'' f hγ v]
      _ = f v * (denom γ v ^ (2 : ℤ) * denom γ v ^ (-(2 : ℤ))) := by ring
      _ = f v := by
          rw [← zpow_add₀ (denom_ne_zero γ v)]
          norm_num
  rw [hΓ γ hγ v, div_mul_eq_mul_div, ← hf]

/-- Exponential decay of `f / (F - t)` at every cusp.

For every `σ ∈ SL(2, ℤ)` the slash `(f / (F - t)) ∣[(2 : ℤ)] σ` is `f ∣[(2 : ℤ)] σ` times the
inverse of `τ ↦ F (σ • τ) - t`, and both factors are small at `i∞`: `f ∣[(2 : ℤ)] σ` is a cusp
form, so it decays like `exp (-2π τ.im / m)` for a period `m`, while `F (σ • τ) - t` tends to
`L - t ≠ 0`, so its inverse is bounded.

The period `m` exists because `Γ` has finite index in `SL(2, ℤ)`: the images in `SL(2, ℤ) ⧸ Γ`
of the powers of `σ T σ⁻¹` cannot all be distinct, so `(σ T σ⁻¹) ^ (j - i) ∈ Γ` for some `j > i`,
and `f ∣[(2 : ℤ)] σ` is invariant under `T ^ (j - i)`, hence periodic under `τ ↦ τ + (j - i)`.
The decay constant is `δ = 2π / m`. -/
theorem isBigO_exp_slash_div_sub {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (f : CuspForm Γ 2)
    (F : ℍ → ℂ) (t : ℂ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ t ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) (σ : SL(2, ℤ)) :
    ∃ δ : ℝ, 0 < δ ∧
      ((fun v : ℍ => f v / (F v - t)) ∣[(2 : ℤ)] σ) =O[atImInfty]
        fun τ : ℍ => Real.exp (-δ * τ.im) := by
  obtain ⟨L, hLt, hL⟩ := hcusp σ
  obtain ⟨i, j, hij, hqe⟩ := Finite.exists_ne_map_eq_of_infinite
    (f := fun n : ℕ => QuotientGroup.mk (s := Γ) ((σ * ModularGroup.T * σ⁻¹) ^ n))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hqe.symm (by omega)
  set g : SL(2, ℤ) := σ * ModularGroup.T * σ⁻¹ with hg
  have hmem : g ^ (j - i) ∈ Γ := by
    have h1 : (g ^ i)⁻¹ * g ^ j ∈ Γ := QuotientGroup.eq.mp hqe
    have hcomm : (g ^ i)⁻¹ * g ^ j = g ^ j * (g ^ i)⁻¹ :=
      (((Commute.refl g).pow_pow i j).inv_left).eq
    rwa [hcomm, ← pow_sub g hlt.le] at h1
  set m : ℕ := j - i with hm
  have hm0 : 0 < m := by omega
  have hconj : g ^ m = σ * ModularGroup.T ^ m * σ⁻¹ := by
    rw [hg, conj_pow]
  have hper_pt : ∀ τ : ℍ, (⇑f ∣[(2 : ℤ)] σ) (((m : ℝ)) +ᵥ τ) = (⇑f ∣[(2 : ℤ)] σ) τ := by
    intro τ
    have hTm' : (ModularGroup.T ^ m) • τ = ((m : ℝ)) +ᵥ τ := by
      rw [← zpow_natCast ModularGroup.T m, modular_T_zpow_smul]
      norm_num
    have hslash : (⇑f ∣[(2 : ℤ)] σ) ∣[(2 : ℤ)] (ModularGroup.T ^ m) = ⇑f ∣[(2 : ℤ)] σ := by
      rw [← SlashAction.slash_mul]
      have hmul : σ * ModularGroup.T ^ m = g ^ m * σ := by
        rw [hconj]; group
      rw [hmul, SlashAction.slash_mul, ModularForm.SL_slash (γ := g ^ m),
        show (⇑f ∣[(2 : ℤ)] ((g ^ m : SL(2, ℤ)) : GL (Fin 2) ℝ)) = ⇑f from
          SlashInvariantForm.slash_action_eqn
            (F := CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) Γ) 2) f
            _ (Subgroup.mem_map_of_mem _ hmem)]
    have hev := congrFun hslash τ
    rw [ModularForm.SL_slash_apply] at hev
    have hden1 : denom (ModularGroup.T ^ m : SL(2, ℤ)) τ = 1 := by
      have h4 : ((ModularGroup.T ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
          = !![1, (m : ℤ); 0, 1] := by
        rw [← zpow_natCast ModularGroup.T m]
        exact_mod_cast ModularGroup.coe_T_zpow (m : ℤ)
      have hP : ((Matrix.SpecialLinearGroup.toGL
            ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (ModularGroup.T ^ m))) :
            Matrix (Fin 2) (Fin 2) ℝ) = !![1, (m : ℝ); 0, 1] := by
        rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
          Matrix.SpecialLinearGroup.map_apply_coe, h4]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      simp only [denom, hP]
      simp
    rw [hden1] at hev
    rw [hTm'] at hev
    simpa using hev
  have hper : Function.Periodic ((⇑f ∣[(2 : ℤ)] σ) ∘ ofComplex) (m : ℝ) := by
    intro z
    by_cases hz : 0 < z.im
    · have hz' : 0 < (z + (m : ℝ)).im := by simp [hz]
      have h1 : ofComplex (z + (m : ℝ)) = ((m : ℝ)) +ᵥ ofComplex z := by
        rw [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz']
        exact UpperHalfPlane.ext (by push_cast [UpperHalfPlane.coe_vadd]; ring)
      simp only [Function.comp_apply, h1, hper_pt]
    · have h1 : (z + (m : ℝ)).im ≤ 0 := by
        simpa using not_lt.mp hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos h1]
  have hz0 : IsZeroAtImInfty (⇑f ∣[(2 : ℤ)] σ) :=
    CuspFormClass.zero_at_infty_slash (f := f) (g := σ)
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑f ∣[(2 : ℤ)] σ) := by
    have h2 : ⇑(CuspForm.translate f σ) = ⇑f ∣[(2 : ℤ)] σ :=
      CuspForm.coe_translate f σ
    have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ⇑(CuspForm.translate f σ) :=
      (CuspForm.translate f σ).holo'
    rwa [h2] at h1
  have hbdd : IsBoundedAtImInfty (⇑f ∣[(2 : ℤ)] σ) := hz0.isBoundedAtImInfty
  have hdec := hz0.exp_decay_atImInfty (by positivity : (0 : ℝ) < m) hper hhol hbdd
  have hLne : L - t ≠ 0 := sub_ne_zero.mpr hLt
  have hinv : Filter.Tendsto (fun τ : ℍ => (F (σ • τ) - t)⁻¹) atImInfty (𝓝 (L - t)⁻¹) :=
    (hL.sub tendsto_const_nhds).inv₀ hLne
  have hden : (fun τ : ℍ => (F (σ • τ) - t)⁻¹) =O[atImInfty] (fun _ : ℍ => (1 : ℝ)) :=
    hinv.isBigO_one ℝ
  refine ⟨2 * Real.pi / m, by positivity, ?_⟩
  have heq : ((fun v : ℍ => f v / (F v - t)) ∣[(2 : ℤ)] σ)
      = fun τ : ℍ => (⇑f ∣[(2 : ℤ)] σ) τ * (F (σ • τ) - t)⁻¹ := by
    funext τ
    rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply]
    field_simp
  rw [heq]
  exact (hdec.mul hden).congr (fun τ => rfl)
    (fun τ => by rw [mul_one]; congr 1; field_simp)

/-- A cusp form is analytic at every point of the upper half plane, read as a function on `ℂ`.

The upper half plane is open in `ℂ`, `ofComplex` is the identity there, and a modular form is
holomorphic, hence complex differentiable on that open set; differentiability on an open
neighbourhood is analyticity. -/
theorem analyticAt_ofComplex_cuspForm {Γ : Subgroup SL(2, ℤ)} (f : CuspForm Γ 2) (τ : ℍ) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) (τ : ℂ) := by
  have h1 : DifferentiableOn ℂ (⇑f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    mdifferentiable_iff.mp f.holo'
  have h2 := h1.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  simpa [Function.comp_def] using h2

end CuspFormResidue

end UpperHalfPlane
