/-
  The `realizeOf · deriv` residue identity.

  At `τ : ℍ` the function `realizeOf Γ x` is meromorphic, and its logarithmic derivative against
  `realizeOf Γ a` is a simple pole whose residue is the order coefficient.  The precise statement is
  the one the period theory consumes: for `η = a · dx` a Kähler differential of order `≥ -1` at the
  place `D.pt τ`, and `π` a uniformizer there with `dCoord = dπ`, there is a coefficient `ρ` and a
  function `g` analytic at `τ` with

  `realizeOf a · (realizeOf x)' = e · ρ / (z - τ) + g`,

  where `e = D.ramification τ`, `ρ` is the coefficient of `η` against the uniformizer (so
  `ρ = s τ · u τ` in the notation of `local_form`), and `ρ ≠ 0` exactly when `η` has a simple pole.

  The germ ring the proof runs in is the filter-generic `ModularCurve.GermRing` engine
  (`ModularCurve/LevelN/Differentials.lean`), instantiated here at `𝓝[≠] τ`; the neighbouring
  `q`-coordinate row instantiates the same engine at `𝓝[≠] 0`.

  FLT provenance, pinned `aa2d8b3`:
  https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH.lean

  spec-pin: P2M/Sol/S_ModularCurve_ComplexPlaceDictionaryOf_exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH.lean
-/
module

public import FLTForHuman.ModularCurve.Period.RealizeOfMeromorphic
public import FLTForHuman.ModularCurve.LevelN.Differentials
public import FLTForHuman.ModularCurve.XH.FunctionField
public import FLTForHuman.Modular.Algebra.GammaH

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold

namespace ModularCurve

namespace ComplexPlaceDictionaryOf

namespace RealizeDerivOfAux

variable {Γ : Subgroup SL(2, ℤ)} [hTΓ : Fact (ModularGroup.T ∈ Γ)]

section Germ

variable [Γ.FiniteIndex] {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
  [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]

local notation "CF" => RamEqCard.CF

omit [Γ.FiniteIndex] hF₀ in
theorem rz_algebraMap (c : ℂ) (τ : ℍ) :
    rz Γ (algebraMap ℂ (CF F₀) c) =ᶠ[𝓝[≠] (τ : ℂ)] fun _ => c :=
  UnramifiedGamma.realize_const_eventuallyEq (Γ := Γ) hTΓ.out c τ

omit [Γ.FiniteIndex] hF₀ in
theorem rz_one (τ : ℍ) : rz Γ (1 : CF F₀) =ᶠ[𝓝[≠] (τ : ℂ)] fun _ => 1 := by
  have h := rz_algebraMap (Γ := Γ) (F₀ := F₀) 1 τ
  rwa [map_one] at h

omit [Γ.FiniteIndex] in
theorem rz_add (x y : CF F₀) (τ : ℍ) :
    rz Γ (x + y) =ᶠ[𝓝[≠] (τ : ℂ)] fun z => rz Γ x z + rz Γ y z :=
  UnramifiedGamma.realize_add_eventuallyEq (Γ := Γ) hTΓ.out (pres Γ x) (pres Γ y) τ

omit [Γ.FiniteIndex] in
theorem rz_mul (x y : CF F₀) (τ : ℍ) :
    rz Γ (x * y) =ᶠ[𝓝[≠] (τ : ℂ)] fun z => rz Γ x z * rz Γ y z :=
  UnramifiedGamma.realize_mul_eventuallyEq (Γ := Γ) hTΓ.out (pres Γ x) (pres Γ y) τ

/-- The realisation of the function field in the germ ring at `τ`: `realizeOf` read at
`ofComplex`, with the germ calculus of the engine instantiated at `𝓝[≠] τ`. -/
@[instance_reducible]
def realRz (τ : ℍ) : GermRing.Realization (𝓝[≠] ((τ : ℍ) : ℂ)) (CF F₀) where
  toFun := rz Γ
  map_one := rz_one (Γ := Γ) (F₀ := F₀) τ
  map_zero := by
    have h := rz_algebraMap (Γ := Γ) (F₀ := F₀) 0 τ
    rwa [map_zero] at h
  map_add := fun x y => rz_add (Γ := Γ) (F₀ := F₀) x y τ
  map_mul := fun x y => rz_mul (Γ := Γ) (F₀ := F₀) x y τ
  map_const := fun c => rz_algebraMap (Γ := Γ) (F₀ := F₀) c τ
  differentiable x := by
    simpa [rz] using eventually_differentiableAt_of_realizeOf (Γ := Γ) (pres Γ x) τ
  deriv_congr h := LevelN.HolDiff.deriv_eventuallyEq_nhdsNE h

omit [Γ.FiniteIndex] in
/-- `rz` is additive as a germ: the realisation is a ring homomorphism into the germ ring. -/
theorem rz_sub (x y : CF F₀) (τ : ℍ) :
    rz Γ (x - y) =ᶠ[𝓝[≠] (τ : ℂ)] fun z => rz Γ x z - rz Γ y z := by
  have h1 := map_sub ((realRz (Γ := Γ) (F₀ := F₀) τ).ringHom) x y
  rw [GermRing.Realization.ringHom_apply, GermRing.Realization.ringHom_apply,
    GermRing.Realization.ringHom_apply,
    show (realRz (Γ := Γ) (F₀ := F₀) τ).toFun = rz Γ from rfl,
    ← GermRing.germ_sub, GermRing.germ_eq_iff] at h1
  exact h1

omit [Γ.FiniteIndex] in
/-- An equality of Kähler differentials reads pointwise near `τ` as an equality of
`realizeOf · deriv` products: the pin's `eventuallyEq_of_smul_D_eq_smul_D`. -/
theorem eventuallyEq_of_smul_D_eq_smul_D (τ : ℍ) {a x c π : CF F₀}
    (h : a • KaehlerDifferential.D ℂ (CF F₀) x = c • KaehlerDifferential.D ℂ (CF F₀) π) :
    (fun z => rz Γ a z * deriv (rz Γ x) z) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z => rz Γ c z * deriv (rz Γ π) z :=
  GermRing.Realization.smul_D_eq_smul_D_eventuallyEq (R := realRz (Γ := Γ) (F₀ := F₀) τ) h

end Germ

section Place

variable [Γ.FiniteIndex] {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
  [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]

local notation "CF" => RamEqCard.CF

section Generic

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : AlgebraicCurve.Place K F)
  [v.DCoordGenerates]

/-- The coefficient of a differential against a uniformizer: a two-line adapter over
`Place.differentialCoeff_smul_dCoord`. -/
theorem eq_differentialCoeff_smul_D (θ : Ω[F⁄K]) {ϖ : F}
    (hd : v.dCoord = KaehlerDifferential.D K F ϖ) :
    θ = v.differentialCoeff θ • KaehlerDifferential.D K F ϖ := by
  rw [← hd, v.differentialCoeff_smul_dCoord θ]

end Generic

section GenericOrd

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- An element of positive order at a place lies in its maximal ideal, hence is a nonunit. -/
theorem mem_nonunits_of_ord_pos (P : AlgebraicCurve.Place K F) {u : F} (hu : 0 < P.ord u) :
    u ∈ P.toValuationSubring.nonunits := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hmem : u ∈ P.toValuationSubring := P.mem_of_ord_nonneg hu0 hu.le
  exact ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.2
    ⟨hmem, (P.mem_maximalIdeal_iff_ord_pos hu0 hmem).2 hu⟩

end GenericOrd

omit hTΓ [Γ.FiniteIndex] hF₀ in
/-- A field element whose realisation agrees near `τ` with an analytic function vanishing there
lies in the maximal ideal of the place at `τ`. -/
theorem mem_nonunits_of_eventuallyEq (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) {y : CF F₀}
    {G : ℂ → ℂ} (hG : AnalyticAt ℂ G (τ : ℂ)) (hG0 : G τ = 0)
    (h : rz Γ y =ᶠ[𝓝[≠] (τ : ℂ)] G) :
    (y : CF F₀) ∈ (D.pt τ).toValuationSubring.nonunits := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one
  have h1 := D.meromorphicOrderAt_realizeOf τ y hy
  change meromorphicOrderAt (rz Γ y) (τ : ℂ) = _ at h1
  rw [meromorphicOrderAt_congr h, hG.meromorphicOrderAt_eq] at h1
  have h2 : analyticOrderAt G (τ : ℂ) ≠ 0 := fun h0 => (hG.analyticOrderAt_eq_zero.mp h0) hG0
  generalize ha : analyticOrderAt G (τ : ℂ) = n at h1 h2
  have hpos : 0 < (D.pt τ).ord y := by
    induction n using ENat.recTopCoe with
    | top =>
      rw [ENat.map_top] at h1
      exact absurd h1 WithTop.top_ne_coe
    | coe n =>
      rw [ENat.map_natCast] at h1
      have h4 : (n : ℤ) = (D.ramification τ : ℤ) * (D.pt τ).ord y := by exact_mod_cast h1
      have hn : n ≠ 0 := by exact_mod_cast h2
      refine pos_of_mul_pos_right ?_ (Int.natCast_nonneg (D.ramification τ))
      rw [← h4]
      exact_mod_cast Nat.pos_of_ne_zero hn
  exact mem_nonunits_of_ord_pos (D.pt τ) hpos

/-- The local form of `realizeOf a · (realizeOf x)'` at a pole: a simple pole with residue
`e · s τ · u τ` when `k = -1`, and analytic when `k ≥ 0`. -/
theorem local_form {τ : ℂ} {e : ℕ} (he : 0 < e) {k : ℤ} (hk : -1 ≤ k) {u s fc fπ : ℂ → ℂ}
    (hu : AnalyticAt ℂ u τ) (hs : AnalyticAt ℂ s τ)
    (hπnf : fπ =ᶠ[𝓝[≠] τ] fun z => (z - τ) ^ ((e : ℤ) * 1) * u z)
    (hcnf : fc =ᶠ[𝓝[≠] τ] fun z => (z - τ) ^ ((e : ℤ) * k) * s z) :
    ∃ (ρ : ℂ) (g : ℂ → ℂ), (k = -1 → ρ = s τ * u τ) ∧ (0 ≤ k → ρ = 0) ∧ AnalyticAt ℂ g τ ∧
      ∀ᶠ z in 𝓝[≠] τ, fc z * deriv fπ z = (e : ℂ) * ρ / (z - τ) + g z := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, e = d + 1 := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => s z * (((d : ℂ) + 1) * u z + (z - τ) * deriv u z) :=
    ⟨_, rfl⟩
  have hFan : AnalyticAt ℂ F τ := by
    rw [hF]
    exact hs.mul ((analyticAt_const.mul hu).add ((analyticAt_id.sub analyticAt_const).mul hu.deriv))
  have hFτ : F τ = ((d : ℂ) + 1) * (s τ * u τ) := by
    rw [hF]
    simp only [sub_self, zero_mul, add_zero]
    ring
  have hderivπ : deriv fπ =ᶠ[𝓝[≠] τ]
      fun z => (z - τ) ^ d * (((d : ℂ) + 1) * u z + (z - τ) * deriv u z) := by
    have h1 : fπ =ᶠ[𝓝[≠] τ] fun z => (z - τ) ^ (d + 1) * u z := by
      filter_upwards [hπnf] with z hz
      rw [hz, mul_one, ← zpow_natCast]
    have h2 : ∀ᶠ z in 𝓝[≠] τ, AnalyticAt ℂ u z :=
      mem_nhdsWithin_of_mem_nhds hu.eventually_analyticAt
    filter_upwards [LevelN.HolDiff.deriv_eventuallyEq_nhdsNE h1, h2] with z hz huz
    have hd1 : HasDerivAt (fun w : ℂ => (w - τ) ^ (d + 1)) (((d : ℂ) + 1) * (z - τ) ^ d) z := by
      have h := ((hasDerivAt_id z).sub_const τ).pow (d + 1)
      simp at h
      exact h
    rw [hz, deriv_fun_mul hd1.differentiableAt huz.differentiableAt, hd1.deriv]
    ring
  have hprod : (fun z => fc z * deriv fπ z) =ᶠ[𝓝[≠] τ]
      fun z => (z - τ) ^ (((d : ℤ) + 1) * k) * (z - τ) ^ d * F z := by
    filter_upwards [hcnf, hderivπ] with z h1 h2
    rw [h1, h2, hF]
    push_cast
    ring
  rcases (show k = -1 ∨ 0 ≤ k by omega) with rfl | hk0
  · refine ⟨s τ * u τ, dslope F τ, fun _ => rfl, fun h => absurd h (by norm_num),
      ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hFan
      exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
    · filter_upwards [hprod, self_mem_nhdsWithin] with z h2 hz
      have hzτ : z - τ ≠ 0 := sub_ne_zero.mpr hz
      rw [h2, dslope_of_ne _ hz, slope_def_field, hFτ, mul_neg_one, zpow_neg,
        zpow_add_one₀ hzτ, zpow_natCast]
      push_cast
      field_simp
      ring
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    refine ⟨0, fun z => (z - τ) ^ ((d + 1) * m) * (z - τ) ^ d * F z, fun h => absurd h (by omega),
      fun _ => rfl, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun z : ℂ => (z - τ) ^ ((d + 1) * m) * (z - τ) ^ d) τ :=
        ((analyticAt_id.sub analyticAt_const).pow _).mul
          ((analyticAt_id.sub analyticAt_const).pow _)
      exact h1.mul hFan
    · filter_upwards [hprod] with z h2
      have hcast : (((d + 1) * m : ℕ) : ℤ) = ((d : ℤ) + 1) * (m : ℤ) := by push_cast; ring
      rw [h2, mul_zero, zero_div, zero_add, ← zpow_natCast (z - τ) ((d + 1) * m), hcast]

end Place

section Main

variable [Γ.FiniteIndex] {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
  [hF₀ : Fact (F₀ = qExpFunctionFieldC ℚ Γ)]

local notation "CF" => RamEqCard.CF

omit [Γ.FiniteIndex] in
/-- **The residue of the logarithmic derivative of `realizeOf`.**  For a differential `η = a · dx`
of order `≥ -1` at the place `D.pt τ` and a uniformizer `π` there, the product
`realizeOf a · (realizeOf x)'` is `e · ρ / (z - τ)` plus an analytic function, with `e` the
ramification index and `ρ` the coefficient of `η` against `π`; `ρ` vanishes exactly when `η` is
regular at `τ`. -/
theorem main (D : ComplexPlaceDictionaryOf Γ F₀)
    [∀ w : AlgebraicCurve.Place ℂ (CF F₀), w.DCoordGenerates]
    (a x π : CF F₀) (τ : ℍ) (η : Ω[(CF F₀)⁄ℂ])
    (hηax : η = a • KaehlerDifferential.D ℂ (CF F₀) x)
    (hη : η ≠ 0) (hord : -1 ≤ (D.pt τ).ordDifferential η)
    (hπ : (D.pt τ).ord π = 1)
    (hdπ : (D.pt τ).dCoord = KaehlerDifferential.D ℂ (CF F₀) π) :
    ∃ (ρ : ℂ) (g : ℂ → ℂ),
      (D.pt τ).differentialCoeff η * π - algebraMap ℂ (CF F₀) ρ ∈
          (D.pt τ).toValuationSubring.nonunits ∧
      (ρ ≠ 0 ↔ (D.pt τ).ordDifferential η = -1) ∧
      AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ),
        rz Γ a z * deriv (rz Γ x) z = (D.ramification τ : ℂ) * ρ / (z - τ) + g z := by
  have hηc : η = (D.pt τ).differentialCoeff η • KaehlerDifferential.D ℂ (CF F₀) π :=
    eq_differentialCoeff_smul_D (D.pt τ) η hdπ
  have hc0 : (D.pt τ).differentialCoeff η ≠ 0 := (D.pt τ).differentialCoeff_ne_zero hη
  obtain ⟨c, hc⟩ : ∃ c : CF F₀, (D.pt τ).differentialCoeff η = c := ⟨_, rfl⟩
  have hordc : (D.pt τ).ordDifferential η = (D.pt τ).ord c := by
    rw [show (D.pt τ).ordDifferential η = (D.pt τ).ord ((D.pt τ).differentialCoeff η) from rfl, hc]
  rw [hc] at hηc hc0
  rw [hc, hordc]
  rw [hordc] at hord
  clear hordc
  have hsplit : (D.pt τ).ord c = -1 ∨ 0 ≤ (D.pt τ).ord c := by
    rcases eq_or_lt_of_le hord with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by simpa using Int.add_one_le_iff.mpr h)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  have hkey := eventuallyEq_of_smul_D_eq_smul_D (Γ := Γ) (F₀ := F₀) τ (hηax.symm.trans hηc)
  obtain ⟨u, hu, hu0, hπnf⟩ := exists_eventuallyEq_zpow_mul (Γ := Γ) (F₀ := F₀) D τ hπ0
  obtain ⟨s, hs, hs0, hcnf⟩ := exists_eventuallyEq_zpow_mul (Γ := Γ) (F₀ := F₀) D τ hc0
  rw [hπ] at hπnf
  obtain ⟨ρ, g, hρ1, hρ2, hg, hloc⟩ := local_form (D.ramification_pos τ) hord hu hs hπnf hcnf
  refine ⟨ρ, g, ?_, ?_, hg, ?_⟩
  · rcases hsplit with hk | hk
    · rw [hρ1 hk]
      refine mem_nonunits_of_eventuallyEq (Γ := Γ) (F₀ := F₀) D τ
        (G := fun z => s z * u z - s τ * u τ) ((hs.mul hu).sub analyticAt_const)
        (sub_self _) ?_
      have hsub : (fun z => rz Γ (c * π - algebraMap ℂ (CF F₀) (s τ * u τ)) z)
          =ᶠ[𝓝[≠] (τ : ℂ)] fun z => s z * u z - s τ * u τ := by
        filter_upwards [rz_sub (Γ := Γ) (F₀ := F₀) (c * π)
            (algebraMap ℂ (CF F₀) (s τ * u τ)) τ, rz_mul (Γ := Γ) (F₀ := F₀) c π τ, hcnf,
          hπnf, rz_algebraMap (Γ := Γ) (F₀ := F₀) (s τ * u τ) τ, self_mem_nhdsWithin]
          with z h1 h2 h3 h4 h5 hz
        have hne : ((z : ℂ) - τ) ^ (D.ramification τ : ℤ) ≠ 0 :=
          zpow_ne_zero _ (sub_ne_zero.mpr hz)
        rw [h1, h2, h3, h4, h5, hk, mul_neg_one, zpow_neg, mul_one]
        calc ((z - (τ : ℂ)) ^ (D.ramification τ : ℤ))⁻¹ * s z *
                ((z - (τ : ℂ)) ^ (D.ramification τ : ℤ) * u z) - s τ * u τ
              = ((z - (τ : ℂ)) ^ (D.ramification τ : ℤ))⁻¹ *
                  (z - (τ : ℂ)) ^ (D.ramification τ : ℤ) * (s z * u z) - s τ * u τ := by ring
          _ = s z * u z - s τ * u τ := by rw [inv_mul_cancel₀ hne, one_mul]
      exact hsub
    · rw [hρ2 hk, map_zero, sub_zero]
      exact mem_nonunits_of_ord_pos (D.pt τ) (by
        rw [(D.pt τ).ord_mul hc0 hπ0, hπ]
        exact Int.lt_add_one_iff.mpr hk)
  · rcases hsplit with hk | hk
    · rw [hρ1 hk]
      exact iff_of_true (mul_ne_zero hs0 hu0) hk
    · rw [hρ2 hk]
      refine iff_of_false (fun h => h rfl) fun h => ?_
      rw [h] at hk
      exact absurd hk (by norm_num)
  · filter_upwards [hkey, hloc] with z h1 h2
    rw [h1, h2]

end Main

end RealizeDerivOfAux

end ComplexPlaceDictionaryOf

end ModularCurve

section GammaH

open UpperHalfPlane

/-- **The headline at `X_H(M)`**: the `realizeOf · deriv` residue identity at `Γ_H(M)`. -/
theorem ModularCurve.ComplexPlaceDictionaryOf.exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    [∀ w : AlgebraicCurve.Place ℂ
        (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)),
      w.DCoordGenerates]
    (a x π : ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) (τ : ℍ)
    (η : Ω[(ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H))⁄ℂ])
    (hηax : η = a • KaehlerDifferential.D ℂ
      (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) x)
    (hη : η ≠ 0) (hord : -1 ≤ (D.pt τ).ordDifferential η)
    (hπ : (D.pt τ).ord π = 1)
    (hdπ : (D.pt τ).dCoord = KaehlerDifferential.D ℂ
      (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) π) :
    ∃ (ρ : ℂ) (g : ℂ → ℂ),
      (D.pt τ).differentialCoeff η * π - algebraMap ℂ
          (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) ρ ∈
        (D.pt τ).toValuationSubring.nonunits ∧
      (ρ ≠ 0 ↔ (D.pt τ).ordDifferential η = -1) ∧
      AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ),
        ModularCurve.realizeOf (CohCarrier.GammaH M H) (a : LaurentSeries ℂ) (ofComplex z) *
            deriv (fun w : ℂ =>
              ModularCurve.realizeOf (CohCarrier.GammaH M H) (x : LaurentSeries ℂ)
                (ofComplex w)) z =
          (D.ramification τ : ℂ) * ρ / (z - τ) + g z := by
  have hT : Fact (ModularGroup.T ∈ CohCarrier.GammaH M H) :=
    ⟨CohCarrier.translation_mem_GammaH M H⟩
  have hF : Fact (ModularCurve.xHFunctionField M H =
      ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH M H)) := ⟨rfl⟩
  have hfi : (CohCarrier.GammaH M H).FiniteIndex :=
    (CongruenceSubgroup.isCongruenceSubgroup_trans _ _
      (CohCarrier.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)).finiteIndex
  exact ModularCurve.ComplexPlaceDictionaryOf.RealizeDerivOfAux.main
    (Γ := CohCarrier.GammaH M H) (F₀ := ModularCurve.xHFunctionField M H)
    D a x π τ η hηax hη hord hπ hdπ

end GammaH

end
