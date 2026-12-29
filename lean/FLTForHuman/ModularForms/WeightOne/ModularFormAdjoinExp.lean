/-
  A rational `q`-expansion basis of the *modular* forms of `Γ₁(N)`, with coefficients in `ℚ(ζ_N)`.

    The `ModularForm` companion of `CuspForm.exists_basis_gamma1_qCoeff_mem_adjoin_exp`: the space
    `M_k(Γ₁(N))` has a `ℂ`-basis whose `q`-expansion coefficients all lie in `ℚ(ζ_N)`. This is the
    premise the rational-basis gate row (`ModularForm.exists_basis_gamma1_qCoeff_mem_range_ratCast`)
    stands on, and the middle node of the `ModularForm` twin column (SET-AF128 order D1b).

  FLT provenance, pinned `aa2d8b3`:
  `Theorems/Thm_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even.lean` and
  `P2M/Sol/S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even.lean` (128 lines);
  `Theorems/Thm_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp.lean` and
  `P2M/Sol/S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp.lean` (448 lines).

  ## Port deltas

  Both nodes are transcribed from the port's cuspidal twins (`Gamma1IntegralBasis.lean:103-184` and
  `:186-615`), taken at the whole `S_`-level block so that the `Γ₁ℝ` local notation and the
  `jf`/`fricke` binders stay in scope, with `CuspForm` → `ModularForm` throughout. Premises:
  `ModularForm.span_frickeRational_E4_pow_E6_pow_eq_top` (this set's D1c,
  `ModularFormSpanFrickeRational.lean`), `ModularForm.gamma1_qExpansion_coeff_mem_of_frickeRational`,
  `ModularForm.finiteDimensional_of_isArithmetic`, `ModularCurve.exists_gamma1_eisenstein_isIntegralQExp_and_slash_eq`,
  `WLight.exists_mdifferentiable_div_of_monicRel`,
  `IsAlgClosed.exists_algEquiv_apply_ne_of_notMem_range`, `ModularForm.eq_zero_of_neg_one_mem` — all
  ported. The pin-named aliases `Stab`, `anchor`, `stab_of_anchor` are provided by `exact` at the
  ported cuspidal names (`StabGalois`, `anchor_galois`, `stab_of_anchor_galois`), as the audit's
  `RENAMED?` rows ask.

  Proof-side deltas (`v4.34.0`): the pin's `isZeroAtImInfty_of_mul_self` becomes
  `isBoundedAtImInfty_of_mul_self` (`IsBoundedAtImInfty` is the `ModularForm` criterion),
  `zero_at_cusps'` → `bdd_at_cusps'`, `ModularFormClass.zero_at_infty_slash` →
  `bdd_at_infty_slash`, `f.mulModularForm g` → `f.mul g`, `haveI`/`letI` → `have`/`let`
  (`linter.style.haveILetI`).

  `dedup --within` reads 2 intra-module clusters, both inherited from the pin itself: `kN` is
  declared by each of the pin's two `S_` files (so twice here), and `anchor`/`anchor_galois` is the
  recorded pin-alias pair above.

spec-pin: Theorems/Thm_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even.lean
  spec-pin: P2M/Sol/S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even.lean
  spec-pin: Theorems/Thm_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp.lean
  spec-pin: P2M/Sol/S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp.lean
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import FLTForHuman.ModularForms.WeightOne.ModularFormSpanFrickeRational
public import FLTForHuman.ModularForms.WeightOne.ModularFormMulE4E6
public import FLTForHuman.ModularForms.WeightOne.Gamma1Basis
public import FLTForHuman.ModularForms.WeightOne.Gamma0Rationality

@[expose] public section

set_option autoImplicit false

open MeasureTheory Complex Real UpperHalfPlane ModularForm CongruenceSubgroup Function Filter
open scoped NNReal ENNReal Real Manifold MatrixGroups ModularForm Topology UpperHalfPlane
open WLight UpperHalfPlaneAux X1DiamondRational WeightLoweringPrelude

noncomputable section

namespace ModularFormAdjoinExp.S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even

set_option autoImplicit false

noncomputable section

open Complex UpperHalfPlane ModularForm CongruenceSubgroup
open scoped Real MatrixGroups ModularForm

namespace GammaOneCyclotomicEven

variable (N : ℕ)

private def kN : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))}

private theorem kN_eq : kN N = IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))} := rfl

private theorem exists_abm {k : ℤ} (hk : Even k) :
    ∃ a b m : ℕ, k + 4 * (a : ℤ) + 6 * (b : ℤ) = 12 * (m : ℤ) := by
  obtain ⟨r, rfl⟩ := hk
  rcases le_or_gt 0 r with hr | hr
  · refine ⟨r.toNat, r.toNat, r.toNat, ?_⟩
    rw [Int.toNat_of_nonneg hr]; ring
  · refine ⟨2 * (-r).toNat, (-r).toNat, (-r).toNat, ?_⟩
    have h : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    push_cast
    rw [h]; ring

local notation "Γ₁ℝ" M => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

private theorem main (N : ℕ) [NeZero N] (k : ℤ) (hk : Even k) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (ModularForm (Γ₁ℝ N) k)),
      ∀ (i : Fin n) (m : ℕ), ModularFormClass.qCoeff (b i) m ∈ kN N := by
  classical
  obtain ⟨a, b, m, habm⟩ := exists_abm hk

  set S : Set (ModularForm (Γ₁ℝ N) k) := {f : ModularForm (Γ₁ℝ N) k |
      ∃ P Q : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ℂ,
        (∀ mo, P.coeff mo ∈ kN N) ∧ (∀ mo, Q.coeff mo ∈ kN N) ∧
        MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
          o.elim jf fun v => fricke N v.1) Q ≠ 0 ∧
        ∀ τ : ℍ, f τ * (ModularForm.E₄ τ ^ a * ModularForm.E₆ τ ^ b) *
            MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
              o.elim jf fun v => fricke N v.1) Q τ =
          ModularForm.discriminant τ ^ m *
            MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
              o.elim jf fun v => fricke N v.1) P τ} with hS
  have hspan : Submodule.span ℂ S = ⊤ :=
    ModularForm.span_frickeRational_E4_pow_E6_pow_eq_top N tauPair tauPair_spec (WW N) (WW_spec N)
      (fricke N) (fricke_spec N) jf jf_spec (kN N) (kN_eq N) (Gamma1 N) (CongruenceSubgroup.Gamma_le_Gamma1 (n := N)) k a b m habm

  have hcoef : ∀ f ∈ S, ∀ n : ℕ, ModularFormClass.qCoeff f n ∈ kN N := by
    rintro f ⟨P, Q, hP, hQ, hQ0, hid⟩ n
    exact ModularForm.gamma1_qExpansion_coeff_mem_of_frickeRational N tauPair tauPair_spec (WW N) (WW_spec N)
      (fricke N) (fricke_spec N) jf jf_spec (kN N) (kN_eq N) k a b m (f : ModularForm (Γ₁ℝ N) k) P Q hP hQ
      hQ0 hid n

  have : FiniteDimensional ℂ (ModularForm (Γ₁ℝ N) k) := ModularForm.finiteDimensional_of_isArithmetic _ k
  obtain ⟨t, ht_sub, ht_span, ht_ind⟩ := exists_linearIndependent ℂ S
  have ht_fin : t.Finite := LinearIndependent.set_finite_of_isNoetherian ht_ind
  let : Fintype t := ht_fin.fintype
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : t → ModularForm (Γ₁ℝ N) k)) := by
    rw [Subtype.range_coe, ht_span, hspan]
  let B : Module.Basis t ℂ (ModularForm (Γ₁ℝ N) k) := Module.Basis.mk ht_ind htop
  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  refine ⟨Fintype.card t, B.reindex e, fun i n => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact hcoef _ (ht_sub (e.symm i).2) n

end GammaOneCyclotomicEven

end

theorem _root_.ModularForm.exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even (N : ℕ) [NeZero N] (k : ℤ)
    (hk : Even k) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (ModularForm (CongruenceSubgroup.Gamma1 N) k)),
      ∀ (i : Fin n) (m : ℕ), ModularFormClass.qCoeff (b i) m ∈
        IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))} :=
  GammaOneCyclotomicEven.main N k hk

end ModularFormAdjoinExp.S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even

namespace ModularFormAdjoinExp.S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp

set_option autoImplicit false

noncomputable section

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Manifold

namespace GammaOneCyclotomic

section FieldFacts

variable (K : IntermediateField ℚ ℂ)

private theorem mem_of_forall_algEquiv_apply_eq (x : ℂ) (hx : ∀ σ : ℂ ≃ₐ[K] ℂ, σ x = x) : x ∈ K := by
  by_contra hxK
  have hx' : x ∉ Set.range (algebraMap K ℂ) := by
    rintro ⟨y, rfl⟩
    exact hxK y.2
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_algEquiv_apply_ne_of_notMem_range hx'
  exact hσ (hx σ)

private theorem algEquiv_apply_of_mem (σ : ℂ ≃ₐ[K] ℂ) {x : ℂ} (hx : x ∈ K) : σ x = x :=
  σ.commutes ⟨x, hx⟩

end FieldFacts

section Descent

variable (K : IntermediateField ℚ ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ι : Type*} (c : ι → V →ₗ[ℂ] ℂ)

private theorem span_range_eq_top (hc : ∀ v : V, (∀ i, c i v = 0) → v = 0) :
    Submodule.span ℂ (Set.range c) = ⊤ := by
  set W : Submodule ℂ (Module.Dual ℂ V) := Submodule.span ℂ (Set.range c) with hWdef
  have hW : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_dualCoannihilator] at hv
    rw [Submodule.mem_bot]
    exact hc v fun i => hv (c i) (Submodule.subset_span ⟨i, rfl⟩)
  have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)
  rw [hW, Submodule.dualAnnihilator_bot] at h
  exact h.symm

private theorem exists_basis_of_stable (hc : ∀ v : V, (∀ i, c i v = 0) → v = 0)
    (hstab : ∀ (σ : ℂ ≃ₐ[K] ℂ) (v : V), ∃ w : V, ∀ i, c i w = σ (c i v)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ V), ∀ (j : Fin n) (i : ι), c i (b j) ∈ K := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_ind⟩ := exists_linearIndependent ℂ (Set.range c)
  have ht_fin : t.Finite := LinearIndependent.set_finite_of_isNoetherian ht_ind
  let : Fintype t := ht_fin.fintype
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : t → Module.Dual ℂ V)) := by
    rw [Subtype.range_coe, ht_span, span_range_eq_top c hc]
  let β : Module.Basis t ℂ (Module.Dual ℂ V) := Module.Basis.mk ht_ind htop

  let T : V →ₗ[ℂ] (t → ℂ) := LinearMap.pi fun i : t => (i : Module.Dual ℂ V)
  have hT_apply : ∀ (v : V) (i : t), T v i = (i : Module.Dual ℂ V) v := fun v i => rfl
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hc v
    intro i
    have hmem : c i ∈ Submodule.span ℂ t := by
      rw [ht_span]; exact Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.span_induction (p := fun φ _ => φ v = 0) ?_ ?_ ?_ ?_ hmem
    · intro φ hφ
      have := congrFun hv ⟨φ, hφ⟩
      simpa [hT_apply] using this
    · simp
    · intro φ ψ _ _ h₁ h₂
      simp [h₁, h₂]
    · intro a φ _ h
      simp [h]
  have hdim : Module.finrank ℂ V = Module.finrank ℂ (t → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, ← Subspace.dual_finrank_eq,
      Module.finrank_eq_card_basis β]
  let e : V ≃ₗ[ℂ] (t → ℂ) := T.linearEquivOfInjective hT_inj hdim
  have he_apply : ∀ (v : V) (i : t), e v i = (i : Module.Dual ℂ V) v := fun v i => rfl
  let b₀ : Module.Basis t ℂ V := (Pi.basisFun ℂ t).map e.symm
  have hb₀ : ∀ j i : t, (i : Module.Dual ℂ V) (b₀ j) = if i = j then 1 else 0 := by
    intro j i
    rw [← he_apply]
    simp [b₀, Pi.single_apply]

  have hfix : ∀ (σ : ℂ ≃ₐ[K] ℂ) (j : t) (i : ι), σ (c i (b₀ j)) = c i (b₀ j) := by
    intro σ j
    obtain ⟨w, hw⟩ := hstab σ (b₀ j)
    have hew : e w = e (b₀ j) := by
      funext i
      obtain ⟨i₀, hi₀⟩ := ht_sub i.2
      have h₁ := hb₀ j i
      rw [← hi₀] at h₁
      rw [he_apply, he_apply, ← hi₀, hw i₀, h₁]
      split_ifs <;> simp
    have hwj : w = b₀ j := e.injective hew
    intro i
    rw [← hw i, hwj]
  refine ⟨Fintype.card t, b₀.reindex (Fintype.equivFin t), fun j i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact mem_of_forall_algEquiv_apply_eq K _ fun σ => hfix σ _ i

end Descent

local notation "Γ₁ℝ" M => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

section QExp

variable {N : ℕ} {k : ℤ}

private theorem one_mem_strictPeriods (N : ℕ) : (1 : ℝ) ∈ (Γ₁ℝ N).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples _

private theorem coe_eq_of_qExpansion_eq [NeZero N] {F G : Type*} [FunLike F ℍ ℂ] [FunLike G ℍ ℂ] {a b : ℤ}
    [ModularFormClass F (Γ₁ℝ N) a] [ModularFormClass G (Γ₁ℝ N) b] (f : F) (g : G)
    (h : qExpansion 1 (⇑f) = qExpansion 1 (⇑g)) : (⇑f : ℍ → ℂ) = ⇑g := by
  funext τ
  have hf := hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods N))
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) τ
  have hg := hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex g (one_mem_strictPeriods N))
    (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) τ
  rw [h] at hf
  exact hf.unique hg

private theorem eq_of_qExpansion_eq [NeZero N] (f g : ModularForm (Γ₁ℝ N) k)
    (h : qExpansion 1 (⇑f) = qExpansion 1 (⇑g)) : f = g :=
  DFunLike.ext' (coe_eq_of_qExpansion_eq f g h)

variable (N k) in

private def qExpLin : ModularForm (Γ₁ℝ N) k →ₗ[ℂ] PowerSeries ℂ where
  toFun f := qExpansion 1 (⇑f)
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos (one_mem_strictPeriods N) f g]
  map_smul' a f := by
    rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods N) a f, RingHom.id_apply]

@[scoped simp] private theorem qExpLin_apply (f : ModularForm (Γ₁ℝ N) k) : qExpLin N k f = qExpansion 1 (⇑f) := rfl

private theorem coe_modularForm (f : ModularForm (Γ₁ℝ N) k) :
    (⇑(ModularFormClass.modularForm f : ModularForm (Γ₁ℝ N) k) : ℍ → ℂ) = ⇑f := rfl

private theorem coe_mulModularForm {a b : ℤ} (f : ModularForm (Γ₁ℝ N) a) (g : ModularForm (Γ₁ℝ N) b) :
    (⇑(f.mul g) : ℍ → ℂ) = ⇑f * ⇑g := rfl

private theorem qExpansion_mulModularForm {a b : ℤ} (f : ModularForm (Γ₁ℝ N) a) (g : ModularForm (Γ₁ℝ N) b) :
    qExpansion 1 (⇑(f.mul g)) = qExpansion 1 (⇑f) * qExpansion 1 (⇑g) := by
  rw [coe_mulModularForm]
  exact ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods N) f g

end QExp

def StabGalois (K : IntermediateField ℚ ℂ) (N : ℕ) (k : ℤ) : Prop :=
  ∀ (σ : ℂ ≃ₐ[K] ℂ) (f : ModularForm (Γ₁ℝ N) k),
    ∃ f' : ModularForm (Γ₁ℝ N) k, qExpansion 1 (⇑f') = (qExpansion 1 (⇑f)).map (σ : ℂ →+* ℂ)

/-- The pin's `Stab` (the port's cuspidal twin calls it `StabGalois`). -/
def Stab (K : IntermediateField ℚ ℂ) (N : ℕ) (k : ℤ) : Prop := StabGalois K N k

section Stability

variable (K : IntermediateField ℚ ℂ) {N : ℕ} {k : ℤ}

private theorem stab_of_basis {n : ℕ} (b : Module.Basis (Fin n) ℂ (ModularForm (Γ₁ℝ N) k))
    (hb : ∀ (i : Fin n) (m : ℕ), ModularFormClass.qCoeff (b i) m ∈ K) : StabGalois K N k := by
  intro σ f
  set r : Fin n → ℂ := fun i => b.repr f i with hr
  have hf : f = ∑ i, r i • b i := by simp [hr]
  refine ⟨∑ i, σ (r i) • b i, ?_⟩
  have key : ∀ s : Fin n → ℂ,
      qExpansion 1 (⇑(∑ i, s i • b i)) = ∑ i, s i • qExpansion 1 (⇑(b i)) := by
    intro s
    change qExpLin N k (∑ i, s i • b i) = ∑ i, s i • qExpLin N k (b i)
    simp [map_sum, map_smul]
  conv_rhs => rw [hf]
  rw [key, key]
  ext m
  simp only [map_sum, map_smul, smul_eq_mul, PowerSeries.coeff_map, RingHom.coe_coe, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (algEquiv_apply_of_mem K σ (hb i m)).symm

private theorem stab_of_forall_eq_zero (h : ∀ f : ModularForm (Γ₁ℝ N) k, f = 0) : StabGalois K N k := by
  intro σ f
  refine ⟨0, ?_⟩
  rw [h f, FunLike.coe_zero, qExpansion_zero, map_zero]

theorem isBoundedAtImInfty_of_mul_self {g : ℍ → ℂ} (h : IsBoundedAtImInfty (g * g)) :
    IsBoundedAtImInfty g := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at h ⊢
  obtain ⟨M, A, hM⟩ := h
  refine ⟨Real.sqrt M, A, fun z hz => ?_⟩
  have h1 : ‖g z‖ * ‖g z‖ ≤ M := by
    have := hM z hz
    rwa [Pi.mul_apply, norm_mul] at this
  calc ‖g z‖ = Real.sqrt (‖g z‖ * ‖g z‖) := (Real.sqrt_mul_self (norm_nonneg _)).symm
    _ ≤ Real.sqrt M := Real.sqrt_le_sqrt h1

variable [NeZero N]



private theorem stab_of_anchor_galois {w : ℤ} (E : ModularForm (Γ₁ℝ N) w) (hE : E ≠ 0)
    (hEK : ∀ σ : ℂ ≃ₐ[K] ℂ, (qExpansion 1 (⇑E)).map (σ : ℂ →+* ℂ) = qExpansion 1 (⇑E))
    (h1 : StabGalois K N (k + w)) (h2 : StabGalois K N (k + k)) : StabGalois K N k := by
  classical
  intro σ f
  set φh : PowerSeries ℂ := (qExpansion 1 (⇑f)).map (σ : ℂ →+* ℂ) with hφh

  obtain ⟨G, hG⟩ := h1 σ (f.mul E)
  obtain ⟨H, hH⟩ := h2 σ (f.mul (ModularFormClass.modularForm f))
  have hQE : qExpansion 1 (⇑E) ≠ 0 := fun h =>
    hE ((ModularForm.qExpansion_eq_zero_iff one_pos (one_mem_strictPeriods N) E).mp h)
  have hG' : qExpansion 1 (⇑G) = φh * qExpansion 1 (⇑E) := by
    rw [hG, qExpansion_mulModularForm, map_mul, hEK]
  have hH' : qExpansion 1 (⇑H) = φh * φh := by
    rw [hH, qExpansion_mulModularForm, coe_modularForm, map_mul]

  have hval : ∀ τ : ℍ, G τ * G τ = H τ * E τ * E τ := by
    have hq : qExpansion 1 (⇑(G.mul (ModularFormClass.modularForm G))) =
        qExpansion 1 (⇑((H.mul E).mul E)) := by
      rw [qExpansion_mulModularForm, qExpansion_mulModularForm, qExpansion_mulModularForm,
        coe_modularForm, hG', hH']
      ring
    have hfun := coe_eq_of_qExpansion_eq _ _ hq
    intro τ
    have hτ := congrFun hfun τ
    simpa [coe_mulModularForm, coe_modularForm, mul_assoc] using hτ

  have hEfun : (⇑E : ℍ → ℂ) ≠ 0 := by
    intro h0
    exact hE ((FunLike.coe_zero_iff E).mp h0)
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℍ, E τ₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hEfun (funext hcon)
  have hEhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑E) := ModularFormClass.holo E
  have hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑G) := ModularFormClass.holo G
  have hHhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑H) := ModularFormClass.holo H
  let cc : ℕ → ℍ → ℂ := fun i => if i = 0 then -⇑H else 0
  have hcc : ∀ i < 2, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cc i) := by
    intro i _
    by_cases hi : i = 0
    · simpa [cc, hi] using hHhol.neg
    · have h__af := (mdifferentiable_const : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun _ : ℍ => (0 : ℂ))
      simp [cc, hi] at h__af ⊢
      exact h__af
  have hrel : (⇑G) ^ 2 + ∑ i ∈ Finset.range 2, cc i * (⇑E) ^ (2 - i) * (⇑G) ^ i = 0 := by
    funext τ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.zero_apply, cc, ite_true, show (1 : ℕ) ≠ 0 from one_ne_zero, ite_false, Pi.neg_apply]
    rw [pow_two, hval τ]; ring
  obtain ⟨φ, hφhol, hφE⟩ := WLight.exists_mdifferentiable_div_of_monicRel hGhol hEhol hEfun hcc hrel
  have hφE' : ∀ τ : ℍ, φ τ * E τ = G τ := fun τ => congrFun hφE τ

  have hφsq : ∀ τ : ℍ, φ τ * φ τ = H τ := by
    have hzero : ∀ τ : ℍ, (φ τ * φ τ - H τ) * (E τ * E τ) = 0 := by
      intro τ
      have h := hval τ
      rw [← hφE' τ] at h
      linear_combination h
    have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => φ τ * φ τ - H τ) := (hφhol.mul hφhol).sub hHhol
    have hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => E τ * E τ) := hEhol.mul hEhol
    have := eq_zero_of_mul_eq_zero hdiff hv hzero (τ₀ := τ₀) (mul_ne_zero hτ₀ hτ₀)
    intro τ
    exact sub_eq_zero.mp (congrFun this τ)

  have hinv : ∀ γ ∈ Gamma1 N, φ ∣[k] γ = φ := by
    intro γ hγ
    have hGγ : (⇑G : ℍ → ℂ) ∣[k + w] γ = ⇑G := by
      have := SlashInvariantForm.slash_action_eqn G (γ : GL (Fin 2) ℝ) (Subgroup.mem_map_of_mem _ hγ)
      simpa [ModularForm.SL_slash] using this
    have hEγ : (⇑E : ℍ → ℂ) ∣[w] γ = ⇑E := by
      have := SlashInvariantForm.slash_action_eqn E (γ : GL (Fin 2) ℝ) (Subgroup.mem_map_of_mem _ hγ)
      simpa [ModularForm.SL_slash] using this
    have hprod : (φ ∣[k] γ) * ⇑E = φ * ⇑E := by
      have h := ModularForm.mul_slash_SL2 k w γ φ ⇑E
      rw [hEγ, hφE, hGγ] at h
      rw [hφE]; exact h.symm
    have hzero : ∀ τ : ℍ, ((φ ∣[k] γ) τ - φ τ) * E τ = 0 := by
      intro τ
      have := congrFun hprod τ
      simp only [Pi.mul_apply] at this
      linear_combination this
    have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => (φ ∣[k] γ) τ - φ τ) := by
      have h₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (φ ∣[k] γ) := by
        rw [ModularForm.SL_slash]; exact hφhol.slash k _
      exact h₁.sub hφhol
    have := eq_zero_of_mul_eq_zero hdiff hEhol hzero hτ₀
    funext τ
    exact sub_eq_zero.mp (by simpa using congrFun this τ)

  have hcusp : ∀ A : SL(2, ℤ), IsBoundedAtImInfty (φ ∣[k] A) := by
    intro A
    apply isBoundedAtImInfty_of_mul_self
    have hφφ : φ * φ = ⇑H := funext fun τ => hφsq τ
    have h := ModularForm.mul_slash_SL2 k k A φ φ
    rw [hφφ] at h
    rw [← h]
    exact ModularFormClass.bdd_at_infty_slash H A

  let φC : ModularForm (Γ₁ℝ N) k :=
    { toFun := φ
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        have := hinv γ hγ
        rwa [ModularForm.SL_slash] at this
      holo' := hφhol
      bdd_at_cusps' := fun {c} hc =>
        (OnePoint.isBoundedAt_iff_forall_SL2Z
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)).mpr fun A _ => hcusp A }
  refine ⟨φC, ?_⟩
  have hprod : qExpansion 1 (⇑φC) * qExpansion 1 (⇑E) = φh * qExpansion 1 (⇑E) := by
    rw [← hG', ← qExpansion_mulModularForm, coe_mulModularForm]
    exact congrArg (qExpansion 1) hφE
  exact mul_right_cancel₀ hQE hprod

/-- The pin's `stab_of_anchor` (the port's cuspidal twin: `stab_of_anchor_galois`). -/
theorem stab_of_anchor {w : ℤ} (E : ModularForm (Γ₁ℝ N) w) (hE : E ≠ 0)
    (hEK : ∀ σ : ℂ ≃ₐ[K] ℂ, (qExpansion 1 (⇑E)).map (σ : ℂ →+* ℂ) = qExpansion 1 (⇑E))
    (h1 : Stab K N (k + w)) (h2 : Stab K N (k + k)) : Stab K N k :=
  stab_of_anchor_galois (K := K) E hE hEK h1 h2

private theorem exists_basis_of_stab (h : StabGalois K N k) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (ModularForm (Γ₁ℝ N) k)),
      ∀ (i : Fin n) (m : ℕ), ModularFormClass.qCoeff (b i) m ∈ K := by
  have : FiniteDimensional ℂ (ModularForm (Γ₁ℝ N) k) := ModularForm.finiteDimensional_of_isArithmetic _ k
  let c : ℕ → ModularForm (Γ₁ℝ N) k →ₗ[ℂ] ℂ := fun m => (PowerSeries.coeff m).comp (qExpLin N k)
  have hc_apply : ∀ (m : ℕ) (f : ModularForm (Γ₁ℝ N) k),
      c m f = PowerSeries.coeff m (qExpansion 1 (⇑f)) := fun m f => rfl
  have hc : ∀ f : ModularForm (Γ₁ℝ N) k, (∀ m, c m f = 0) → f = 0 := by
    intro f hf
    refine eq_of_qExpansion_eq f 0 ?_
    ext m
    rw [FunLike.coe_zero, qExpansion_zero, map_zero, ← hc_apply, hf m]
  have hstab : ∀ (σ : ℂ ≃ₐ[K] ℂ) (f : ModularForm (Γ₁ℝ N) k),
      ∃ f' : ModularForm (Γ₁ℝ N) k, ∀ m, c m f' = σ (c m f) := by
    intro σ f
    obtain ⟨f', hf'⟩ := h σ f
    refine ⟨f', fun m => ?_⟩
    rw [hc_apply, hc_apply, hf', PowerSeries.coeff_map, RingHom.coe_coe]
  obtain ⟨n, b, hb⟩ := exists_basis_of_stable K c hc hstab
  exact ⟨n, b, fun i m => hb i m⟩

end Stability

section Assembly

variable (N : ℕ)

private def kN : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))}

private theorem anchor_galois [NeZero N] (h10 : (1 : ZMod N) ≠ 0) (h11 : (1 : ZMod N) ≠ -1) :
    ∃ E : ModularForm (Γ₁ℝ N) ((3 : ℕ) : ℤ), E ≠ 0 ∧
      ∀ σ' : ℂ →+* ℂ, (qExpansion 1 (⇑E)).map σ' = qExpansion 1 (⇑E) := by
  classical
  obtain ⟨G, hG, -⟩ := ModularCurve.exists_gamma1_eisenstein_isIntegralQExp_and_slash_eq N 3 le_rfl
  have hint := hG 1 h10
  rw [ModularCurve.IsIntegralQExp] at hint
  refine ⟨G 1, ?_, fun σ' => ?_⟩
  · intro h0
    have h1 := congrArg (PowerSeries.coeff 1) hint
    rw [h0, FunLike.coe_zero, qExpansion_zero, map_zero, PowerSeries.coeff_map,
      PowerSeries.coeff_mk] at h1
    simp [Nat.divisors_one, Finset.filter_singleton, h11] at h1
  · rw [← hint]
    ext n
    simp only [PowerSeries.coeff_map]
    exact (RingHom.congr_fun (RingHom.ext_int (σ'.comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)) _)

/-- The pin's `anchor` (the port's cuspidal twin: `anchor_galois`). -/
theorem anchor [NeZero N] (h10 : (1 : ZMod N) ≠ 0) (h11 : (1 : ZMod N) ≠ -1) :
    ∃ E : ModularForm (Γ₁ℝ N) ((3 : ℕ) : ℤ), E ≠ 0 ∧
      ∀ σ' : ℂ →+* ℂ, (qExpansion 1 (⇑E)).map σ' = qExpansion 1 (⇑E) :=
  anchor_galois (N := N) h10 h11

private theorem neg_one_mem_Gamma1 (hN : N ∣ 2) : (-1 : SL(2, ℤ)) ∈ Gamma1 N := by
  rw [Gamma1_mem]
  have h2 : ((2 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff 2 N).mpr hN
  have hneg : ((-1 : ℤ) : ZMod N) = 1 := by
    have h11 : (1 : ZMod N) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
    push_cast
    linear_combination -h11
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.SpecialLinearGroup.coe_neg, hneg]

private theorem neg_one_mem_Gamma1GL (hN : N ∣ 2) : (-1 : GL (Fin 2) ℝ) ∈ Γ₁ℝ N := by
  refine Subgroup.mem_map.mpr ⟨-1, neg_one_mem_Gamma1 N hN, ?_⟩
  ext i j
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;> simp [Units.val_neg]

private theorem main [NeZero N] (k : ℤ) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (ModularForm (Γ₁ℝ N) k)),
      ∀ (i : Fin n) (m : ℕ), ModularFormClass.qCoeff (b i) m ∈ kN N := by
  rcases Int.even_or_odd k with hk | hk
  · exact ModularForm.exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even N k hk
  by_cases hN : N ∣ 2
  ·
    refine exists_basis_of_stab (kN N) (stab_of_forall_eq_zero (kN N) fun f => ?_)
    have h := ModularForm.eq_zero_of_neg_one_mem (neg_one_mem_Gamma1GL N hN) hk
      (ModularFormClass.modularForm f)
    have hcoe : (⇑f : ℍ → ℂ) = 0 := by
      rw [← coe_modularForm f, h, FunLike.coe_zero]
    exact DFunLike.ext' (by rw [hcoe, FunLike.coe_zero])
  ·
    have h10 : (1 : ZMod N) ≠ 0 := by
      intro h
      have hN1 : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h)
      exact hN ((Nat.dvd_one.mp hN1).symm ▸ one_dvd 2)
    have h11 : (1 : ZMod N) ≠ -1 := by
      intro h
      have h2 : ((2 : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_two, ← one_add_one_eq_two]
        nth_rewrite 2 [h]
        exact add_neg_cancel 1
      exact hN ((ZMod.natCast_eq_zero_iff 2 N).mp h2)
    obtain ⟨E, hE0, hEfix⟩ := anchor_galois N h10 h11
    have heven : ∀ k' : ℤ, Even k' → StabGalois (kN N) N k' := fun k' hk' => by
      obtain ⟨n, b, hb⟩ := ModularForm.exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even N k' hk'
      exact stab_of_basis (kN N) b hb
    have hk3 : Even (k + ((3 : ℕ) : ℤ)) := by
      push_cast
      exact hk.add_odd ⟨1, by norm_num⟩
    have hs : StabGalois (kN N) N k :=
      stab_of_anchor_galois (kN N) E hE0 (fun σ => hEfix _) (heven _ hk3) (heven _ ⟨k, rfl⟩)
    exact exists_basis_of_stab (kN N) hs

end Assembly

end GammaOneCyclotomic

end

theorem _root_.ModularForm.exists_basis_gamma1_qCoeff_mem_adjoin_exp (N : ℕ) [NeZero N] (k : ℤ) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (ModularForm (CongruenceSubgroup.Gamma1 N) k)),
      ∀ (i : Fin n) (m : ℕ), ModularFormClass.qCoeff (b i) m ∈
        IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))} :=
  GammaOneCyclotomic.main N k

end ModularFormAdjoinExp.S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp

end
