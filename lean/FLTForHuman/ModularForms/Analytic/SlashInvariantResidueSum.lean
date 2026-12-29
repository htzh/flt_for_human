/-
  The residue-sum vanishing for a slash-invariant weight-two form on `ℍ`, for a finite-index
  subgroup of `SL(2, ℤ)`.

  Let `Γ ⊆ SL(2, ℤ)` have finite index, let `ω : ℍ → ℂ` be invariant under the slash action of
  `Γ` of weight two and exponentially small at the cusp, with simple poles of residue `c τ` at the
  points of `ℍ`, and let `S` be a finite set of representatives for the poles modulo the action of
  `Γ`, injective modulo that action.  Then `∑ σ ∈ S, c σ / card (stabilizer Γ σ) = 0`.

  The proof is a reduction to the level-one row, with no new analysis.  Symmetrising over the
  finite quotient `SL(2, ℤ) ⧸ Γ`, set `Ω := ∑ q, ω ∣ q.out⁻¹` and `C x := ∑ q, c (q.out⁻¹ • x)`.
  The quotient is finite, so `Ω` is a finite sum of slashes of `ω`: it is invariant under all of
  `SL(2, ℤ)` (`h1`, the sum over the quotient being re-indexed along the permutation `q ↦ h⁻¹ • q`
  and each term moved by `slash_inv_eq`, which is the well-definedness of `q ↦ ω ∣ q.out⁻¹` on the
  quotient), it is exponentially small at the cusp (`h2`, with the minimum of the finitely many
  exponents of the summands), and `C` is the residue function of `Ω` (`h3`, summing the
  transported principal parts of `loc_slash`).  The representative set `S.image (rep S)` covers the
  non-vanishing locus of `C` and is injective modulo `SL(2, ℤ)` (`h4`, `h5`, from the hypotheses on
  `S` and from `rep_spec`/`rep_inj`).  The level-one row applied to `Ω`, `C` and `S.image (rep S)`
  gives `∑ x ∈ S.image (rep S), C x / card (stabilizer SL(2, ℤ) x) = 0`; the orbit/stabiliser
  count `sum_trace_residue_div` identifies that sum with `∑ σ ∈ S, c σ / card (stabilizer Γ σ)`,
  which is the conclusion.

  The declarations, in the order of the pin: `Count` is the orbit/stabiliser count for a group `G`
  acting on `X` and a subgroup `Γ` — the pin's own general-group formulation.  mathlib has the
  orbit-stabiliser bijection `MulAction.orbitProdStabilizerEquivGroup` and the `Fintype`-cardinality
  form `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`; neither is the `Nat.card` product
  identity stated here, so `card_orbit_mul_card_stabilizer` is the pin's, resting on mathlib's
  bijection and on the transport `stabEquiv` of stabilisers along `x ↦ g₀ • x`.  The rest is the
  pin's: `slash_inv_eq`, the `Γ`-invariance of the residue function, the representative choice
  `rep` with its block (`rep_spec`, `rep_congr`, `orbit_rep`, `rep_inj`), the residue identity on a
  single representative (`residue_eq_sum_filter`), the symmetrised count
  (`sum_trace_residue_div`), and the headline.

  Assumed from the landed modules, not reproved here.  `UpperHalfPlane.ResidueTrace` in
  `LevelOneResidue.lean` supplies the `num`/`denom` arithmetic of `mob` (`det_entries`,
  `num_mul_denom_sub`, `denom_eq`, `num_eq`, `denom_ne_zero'`, `mob_sub_mob`), the analyticity of
  `mob` (`analyticAt_num`, `analyticAt_denom`, `mob_contDiffAt`, `eventually_im_pos`,
  `tendsto_mob`), the transport of a principal part along a slash (`loc_slash`) and the
  fundamental-domain geometry; `UpperHalfPlane.CuspFormResidue` supplies `mob` (the total quotient
  `num γ z / denom γ z`), its agreement with the action (`mob_coe`), the residue uniqueness
  (`residue_unique`) and the transport engine (`residue_transport`); and `LevelOneResidue.lean`
  supplies the level-one row `UpperHalfPlane.levelOne_sum_residue_div_card_stabilizer_eq_zero`
  that the proof ends in.  `UpperHalfPlane.StabilizerDvdTwoMulOrder` in `PointStabilizer.lean`
  supplies the plain instance `Finite (MulAction.stabilizer Γ τ)`, which is what makes
  `Nat.card (stabilizer Γ σ)` meaningful without a local instance.  The finiteness of the quotient,
  `Finite (SL(2, ℤ) ⧸ Γ)` from `[Γ.FiniteIndex]`, and hence its `Fintype` structure, is mathlib's
  `Subgroup.fintypeQuotientOfFiniteIndex`, registered as a local instance for this module.

  Provenance, pinned at `aa2d8b3`:
  * `Theorems/Thm_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean`, at
    `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/Theorems/Thm_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean`
  * `P2M/Sol/S_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean`, at
    `https://raw.githubusercontent.com/anthropics/fermats-last-theorem/aa2d8b3/P2M/Sol/S_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean`

  spec-pin: Theorems/Thm_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean
  spec-pin: Theorems/Thm_UpperHalfPlane_exists_residue_cuspForm_div_sub.lean
  spec-pin: P2M/Sol/S_UpperHalfPlane_sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant.lean
-/
module

public import FLTForHuman.ModularForms.Analytic.CuspFormResidue
public import FLTForHuman.ModularForms.Analytic.LevelOneResidue
public import FLTForHuman.ModularForms.Analytic.PointStabilizer
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index

@[expose] public section

open UpperHalfPlane Filter Complex MulAction
open scoped MatrixGroups Topology ModularForm

noncomputable section

namespace UpperHalfPlane

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

open CuspFormResidue

namespace ResidueTrace

section Count

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-- The action of a stabiliser on the coset quotient is the action of the ambient group:
`s • (g ⧸ Γ) = (s * g) ⧸ Γ`. -/
theorem stabilizer_smul_mk (Γ : Subgroup G) (x : X) (s : stabilizer G x) (g : G) :
    (s • (QuotientGroup.mk g : G ⧸ Γ)) = QuotientGroup.mk ((s : G) * g) := rfl

/-- The orbit of the coset `g₀⁻¹ ⧸ Γ` under the stabiliser of `x` consists of the cosets whose
representative carries `g₀ • x` to a `Γ`-translate of `x`. -/
theorem mem_orbit_stabilizer_iff (Γ : Subgroup G) (x : X) (g₀ : G) (q : G ⧸ Γ) :
    q ∈ orbit (stabilizer G x) (QuotientGroup.mk g₀⁻¹ : G ⧸ Γ) ↔
      ∃ γ ∈ Γ, γ • g₀ • x = q.out⁻¹ • x := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Γ ((s : G) * g₀⁻¹)
    refine ⟨(h : G)⁻¹, inv_mem h.2, ?_⟩
    dsimp only
    rw [stabilizer_smul_mk, hh, mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul]
    congr 2
    rw [eq_comm, inv_smul_eq_iff]
    exact (mem_stabilizer_iff.1 s.2).symm
  · rintro ⟨γ, hγ, e⟩
    refine ⟨⟨q.out * γ * g₀, ?_⟩, ?_⟩
    · rw [mem_stabilizer_iff, mul_smul, mul_smul, e, smul_inv_smul]
    · change QuotientGroup.mk ((q.out * γ * g₀) * g₀⁻¹) = q
      rw [mul_inv_cancel_right, QuotientGroup.mk_mul_of_mem _ hγ, QuotientGroup.out_eq']

/-- The stabiliser of the coset `g₀⁻¹ ⧸ Γ` in the stabiliser of `x` is the set of `s` with
`g₀ * s * g₀⁻¹ ∈ Γ`: conjugating by `g₀` moves the stabiliser of `x` to the stabiliser of
`g₀ • x`. -/
theorem mem_stabilizer_stabilizer_iff (Γ : Subgroup G) (x : X) (g₀ : G) (s : stabilizer G x) :
    s ∈ stabilizer (stabilizer G x) (QuotientGroup.mk g₀⁻¹ : G ⧸ Γ) ↔
      g₀ * (s : G) * g₀⁻¹ ∈ Γ := by
  rw [mem_stabilizer_iff, stabilizer_smul_mk, QuotientGroup.eq, mul_inv_rev, inv_inv]
  rw [show g₀ * (s : G)⁻¹ * g₀⁻¹ = (g₀ * (s : G) * g₀⁻¹)⁻¹ by group]
  exact inv_mem_iff

/-- Conjugation by `g₀` identifies the stabiliser in the stabiliser of `x` of the coset
`g₀⁻¹ ⧸ Γ` with the stabiliser in `Γ` of `g₀ • x`. -/
noncomputable def stabEquiv (Γ : Subgroup G) (x : X) (g₀ : G) :
    stabilizer (stabilizer G x) (QuotientGroup.mk g₀⁻¹ : G ⧸ Γ) ≃ stabilizer Γ (g₀ • x) where
  toFun s := ⟨⟨g₀ * ((s : stabilizer G x) : G) * g₀⁻¹,
      (mem_stabilizer_stabilizer_iff Γ x g₀ s).1 s.2⟩, by
    rw [mem_stabilizer_iff]
    change (g₀ * ((s : stabilizer G x) : G) * g₀⁻¹) • g₀ • x = g₀ • x
    rw [mul_smul, mul_smul, inv_smul_smul, mem_stabilizer_iff.1 (s : stabilizer G x).2]⟩
  invFun γ := ⟨⟨g₀⁻¹ * ((γ : Γ) : G) * g₀, by
    have : ((γ : Γ) : G) • g₀ • x = g₀ • x := mem_stabilizer_iff.1 γ.2
    rw [mem_stabilizer_iff, mul_smul, mul_smul, this, inv_smul_smul]⟩, by
    rw [mem_stabilizer_stabilizer_iff, Subgroup.coe_mk]
    rw [show g₀ * (g₀⁻¹ * ((γ : Γ) : G) * g₀) * g₀⁻¹ = ((γ : Γ) : G) by group]
    exact (γ : Γ).2⟩
  left_inv s := by
    ext
    change g₀⁻¹ * (g₀ * ((s : stabilizer G x) : G) * g₀⁻¹) * g₀ = _
    group
  right_inv γ := by
    ext
    change g₀ * (g₀⁻¹ * ((γ : Γ) : G) * g₀) * g₀⁻¹ = _
    group

/-- The orbit-stabiliser count at the coset level: the orbit of `g₀⁻¹ ⧸ Γ` under the stabiliser of
`x` has as many points as the index of the stabiliser of `g₀ • x` in `Γ`, the product being the
cardinality of the stabiliser of `x`. -/
theorem card_orbit_mul_card_stabilizer (Γ : Subgroup G) (x : X) (g₀ : G) :
    Nat.card (orbit (stabilizer G x) (QuotientGroup.mk g₀⁻¹ : G ⧸ Γ)) *
      Nat.card (stabilizer Γ (g₀ • x)) = Nat.card (stabilizer G x) := by
  rw [← Nat.card_congr (stabEquiv Γ x g₀), ← Nat.card_prod,
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (stabilizer G x)
      (QuotientGroup.mk g₀⁻¹ : G ⧸ Γ))]

end Count

section Trace

variable {Γ : Subgroup SL(2, ℤ)} {ω : ℍ → ℂ}

/-- The slash of `ω` by the inverse of a coset representative is well defined on the quotient
`SL(2, ℤ) ⧸ Γ`: two representatives of the same coset differ by an element of `Γ`, and `ω` is
invariant under the slash of that element. -/
theorem slash_inv_eq (hΓ : ∀ γ ∈ Γ, ω ∣[(2 : ℤ)] γ = ω) {g g' : SL(2, ℤ)}
    (h : (QuotientGroup.mk g : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk g') :
    ω ∣[(2 : ℤ)] g⁻¹ = ω ∣[(2 : ℤ)] g'⁻¹ := by
  rw [QuotientGroup.eq] at h
  rw [show g'⁻¹ = (g⁻¹ * g')⁻¹ * g⁻¹ by group, SlashAction.slash_mul, hΓ _ (inv_mem h)]

/-- The residue function of a `Γ`-invariant `ω` is invariant under `Γ`: the principal part at
`γ • τ` pulls back along the slash of `γ` to a principal part at `τ` with the same residue
(`loc_slash`), which the invariance identifies with the principal part of `ω` at `τ`, and the
residue is unique. -/
theorem residue_smul_of_mem (hΓ : ∀ γ ∈ Γ, ω ∣[(2 : ℤ)] γ = ω) {c : ℍ → ℂ}
    (hloc : ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = c τ / (z - τ) + g z)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) : c (γ • τ) = c τ := by
  obtain ⟨g, hg, hω⟩ := hloc (γ • τ)
  obtain ⟨G, hG, hω'⟩ := loc_slash ω γ τ hg hω
  rw [hΓ γ hγ] at hω'
  obtain ⟨g', hg', hω''⟩ := hloc τ
  exact residue_unique hG hg' hω' hω''

/-- A representative of `σ` in `S` along its `SL(2, ℤ)`-orbit: an element of `S` in the orbit of
`σ`, chosen arbitrarily when it exists (in particular when `σ ∈ S`). -/
noncomputable def rep (S : Finset ℍ) (σ : ℍ) : ℍ :=
  @Classical.epsilon ℍ ⟨σ⟩ fun x => x ∈ S ∧ x ∈ orbit SL(2, ℤ) σ

/-- The chosen representative of `σ` lies in `S` and in the orbit of `σ`. -/
theorem rep_spec {S : Finset ℍ} {σ : ℍ} (hσ : σ ∈ S) :
    rep S σ ∈ S ∧ rep S σ ∈ orbit SL(2, ℤ) σ :=
  @Classical.epsilon_spec ℍ (fun x => x ∈ S ∧ x ∈ orbit SL(2, ℤ) σ) ⟨σ, hσ, mem_orbit_self σ⟩

/-- The representative only depends on the orbit of `σ`. -/
theorem rep_congr (S : Finset ℍ) {σ σ' : ℍ} (h : orbit SL(2, ℤ) σ = orbit SL(2, ℤ) σ') :
    rep S σ = rep S σ' := by
  unfold rep; rw [h]

/-- The representative of `σ` has the same orbit as `σ`. -/
theorem orbit_rep {S : Finset ℍ} {σ : ℍ} (hσ : σ ∈ S) :
    orbit SL(2, ℤ) (rep S σ) = orbit SL(2, ℤ) σ :=
  orbit_eq_iff.2 (rep_spec hσ).2

/-- The representatives of two elements of `S` that are congruent modulo `SL(2, ℤ)` coincide: they
lie in one orbit, so the choice of representative is the same. -/
theorem rep_inj {S : Finset ℍ} {σ σ' : ℍ} (hσ : σ ∈ S) (hσ' : σ' ∈ S) {g : SL(2, ℤ)}
    (h : g • rep S σ = rep S σ') : rep S σ = rep S σ' := by
  apply rep_congr
  rw [← orbit_rep hσ, ← orbit_rep hσ', eq_comm, orbit_eq_iff]
  exact ⟨g, h⟩

/-- The residue at `y` is the sum of the residues over the elements of `S` that are congruent to
`y` modulo `Γ`: the `Γ`-translates of `y` meet `S` in a single point, because `S` is a set of
representatives and is injective modulo `Γ`.  When no translate of `y` lies in `S` the residue
vanishes, by the covering hypothesis. -/
theorem residue_eq_sum_filter [DecidableEq ℍ] {c : ℍ → ℂ} {S : Finset ℍ}
    (hcinv : ∀ γ ∈ Γ, ∀ τ, c (γ • τ) = c τ)
    (hS : ∀ τ : ℍ, c τ ≠ 0 → ∃ σ ∈ S, ∃ γ ∈ Γ, γ • σ = τ)
    (hinj : ∀ σ ∈ S, ∀ σ' ∈ S, ∀ γ ∈ Γ, γ • σ = σ' → σ = σ') (y : ℍ)
    (P : ℍ → Prop) [DecidablePred P] (hP : ∀ σ, P σ ↔ ∃ γ ∈ Γ, γ • σ = y) :
    c y = ∑ σ ∈ S.filter P, c σ := by
  by_cases h : ∃ σ₀ ∈ S, ∃ γ ∈ Γ, γ • σ₀ = y
  · obtain ⟨σ₀, hσ₀, γ₀, hγ₀, e₀⟩ := h
    have : S.filter P = {σ₀} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hσ₀, (hP _).2 ⟨γ₀, hγ₀, e₀⟩⟩, ?_⟩
      intro σ hσ
      obtain ⟨hσS, hPσ⟩ := Finset.mem_filter.1 hσ
      obtain ⟨γ, hγ, e⟩ := (hP σ).1 hPσ
      refine hinj σ hσS σ₀ hσ₀ (γ₀⁻¹ * γ) (mul_mem (inv_mem hγ₀) hγ) ?_
      rw [mul_smul, e, ← e₀, inv_smul_smul]
    rw [this, Finset.sum_singleton, ← e₀, hcinv γ₀ hγ₀]
  · push Not at h
    have hfilter : S.filter P = ∅ :=
      Finset.filter_eq_empty_iff.2 fun σ hσ hPσ => by
        obtain ⟨γ, hγ, e⟩ := (hP σ).1 hPσ
        exact h σ hσ γ hγ e
    rw [hfilter, Finset.sum_empty]
    by_contra hne
    obtain ⟨σ, hσ, γ, hγ, e⟩ := hS y hne
    exact h σ hσ γ hγ e

/-- The symmetrised count: summing the residue function of `Ω = ∑ q, ω ∣ q.out⁻¹` over the
representative set `S.image (rep S)`, weighted by the stabilisers in `SL(2, ℤ)`, gives the sum of
the residues over `S`, weighted by the stabilisers in `Γ`.  The multiplicity `n σ x` of `σ` in the
sum over `x` is nonzero at a single `x`, namely `rep S σ`, where the orbit-stabiliser count
`card_orbit_mul_card_stabilizer` turns it into the two stabiliser cardinalities. -/
theorem sum_trace_residue_div [DecidableEq ℍ] [Fintype (SL(2, ℤ) ⧸ Γ)] {c : ℍ → ℂ}
    {S : Finset ℍ}
    (hcinv : ∀ γ ∈ Γ, ∀ τ, c (γ • τ) = c τ)
    (hS : ∀ τ : ℍ, c τ ≠ 0 → ∃ σ ∈ S, ∃ γ ∈ Γ, γ • σ = τ)
    (hinj : ∀ σ ∈ S, ∀ σ' ∈ S, ∀ γ ∈ Γ, γ • σ = σ' → σ = σ') :
    ∑ x ∈ S.image (rep S), (∑ q : SL(2, ℤ) ⧸ Γ, c (q.out⁻¹ • x)) /
        (Nat.card (stabilizer SL(2, ℤ) x) : ℂ) =
      ∑ σ ∈ S, c σ / (Nat.card (stabilizer Γ σ) : ℂ) := by
  classical

  set n : ℍ → ℍ → ℕ := fun σ x =>
    (Finset.univ.filter fun q : SL(2, ℤ) ⧸ Γ => ∃ γ ∈ Γ, γ • σ = q.out⁻¹ • x).card with hn

  have L2 : ∀ x : ℍ, ∑ q : SL(2, ℤ) ⧸ Γ, c (q.out⁻¹ • x) = ∑ σ ∈ S, c σ * n σ x := by
    intro x
    have e : ∀ q : SL(2, ℤ) ⧸ Γ, c (q.out⁻¹ • x) =
        ∑ σ ∈ S.filter (fun σ => ∃ γ ∈ Γ, γ • σ = q.out⁻¹ • x), c σ := fun q =>
      residue_eq_sum_filter hcinv hS hinj (q.out⁻¹ • x) _ (fun σ => Iff.rfl)
    simp_rw [e, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

  have L3 : ∀ σ ∈ S, ∀ x ∈ S.image (rep S), n σ x ≠ 0 → x = rep S σ := by
    intro σ hσ x hx hnz
    obtain ⟨q, hq⟩ := Finset.card_ne_zero.1 hnz
    obtain ⟨γ, hγ, e⟩ := (Finset.mem_filter.1 hq).2
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 hx
    apply rep_congr
    rw [← orbit_rep hσ', orbit_eq_iff]
    exact mem_orbit_iff.2 ⟨q.out * γ, by rw [mul_smul, e, smul_inv_smul]⟩

  have L4 : ∀ σ ∈ S, c σ * n σ (rep S σ) / (Nat.card (stabilizer SL(2, ℤ) (rep S σ)) : ℂ) =
      c σ / (Nat.card (stabilizer Γ σ) : ℂ) := by
    intro σ hσ
    obtain ⟨g, hg⟩ := (rep_spec hσ).2

    set x := rep S σ with hx
    have hσx : g⁻¹ • x = σ := by rw [← hg, inv_smul_smul]
    have hcount := card_orbit_mul_card_stabilizer Γ x g⁻¹
    rw [inv_inv, hσx] at hcount
    have hnx : n σ x = Nat.card (orbit (stabilizer SL(2, ℤ) x)
        (QuotientGroup.mk g : SL(2, ℤ) ⧸ Γ)) := by
      rw [Nat.card_eq_card_toFinset]
      simp only [hn]
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
      rw [show (QuotientGroup.mk g : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk g⁻¹⁻¹ by rw [inv_inv],
        mem_orbit_stabilizer_iff, hσx]
    have hG : (Nat.card (stabilizer SL(2, ℤ) x) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hΓσ : (Nat.card (stabilizer Γ σ) : ℂ) ≠ 0 := by
      intro h0
      apply hG
      rw [← hcount]
      push_cast
      rw [h0, mul_zero]
    rw [div_eq_div_iff hG hΓσ, hnx]
    rw [← hcount]
    push_cast
    ring
  calc ∑ x ∈ S.image (rep S), (∑ q : SL(2, ℤ) ⧸ Γ, c (q.out⁻¹ • x)) /
          (Nat.card (stabilizer SL(2, ℤ) x) : ℂ)
      = ∑ x ∈ S.image (rep S), ∑ σ ∈ S,
          c σ * n σ x / (Nat.card (stabilizer SL(2, ℤ) x) : ℂ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [L2 x, Finset.sum_div]
    _ = ∑ σ ∈ S, ∑ x ∈ S.image (rep S),
          c σ * n σ x / (Nat.card (stabilizer SL(2, ℤ) x) : ℂ) := Finset.sum_comm
    _ = ∑ σ ∈ S, c σ * n σ (rep S σ) / (Nat.card (stabilizer SL(2, ℤ) (rep S σ)) : ℂ) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        refine Finset.sum_eq_single_of_mem (rep S σ) (Finset.mem_image_of_mem _ hσ) ?_
        intro x hx hne
        have : n σ x = 0 := by
          by_contra h
          exact hne (L3 σ hσ x hx h)
        rw [this, Nat.cast_zero, mul_zero, zero_div]
    _ = ∑ σ ∈ S, c σ / (Nat.card (stabilizer Γ σ) : ℂ) :=
        Finset.sum_congr rfl L4

end Trace

end ResidueTrace

open ResidueTrace

/-- The residue-sum vanishing for a slash-invariant weight-two form: for a finite-index subgroup
`Γ` of `SL(2, ℤ)`, a function `ω` invariant under the slash action of `Γ` of weight two,
exponentially small at the cusp, with only simple poles of residue `c τ` on `ℍ`, and a finite set
`S` of representatives for the poles modulo `Γ`, injective modulo that action, the weighted sum
`∑ σ ∈ S, c σ / card (stabilizer Γ σ)` vanishes.

The proof symmetrises `ω` and `c` over the finite quotient `SL(2, ℤ) ⧸ Γ` and applies the level-one
row to the symmetrised data; the orbit/stabiliser count transports the sum back. -/
theorem sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (ω : ℍ → ℂ) (c : ℍ → ℂ) (S : Finset ℍ)
    (hΓ : ∀ γ ∈ Γ, ω ∣[(2 : ℤ)] γ = ω)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
        (ω ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im))
    (hloc : ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = c τ / (z - τ) + g z)
    (hS : ∀ τ : ℍ, c τ ≠ 0 → ∃ σ ∈ S, ∃ γ ∈ Γ, γ • σ = τ)
    (hinj : ∀ σ ∈ S, ∀ σ' ∈ S, ∀ γ ∈ Γ, γ • σ = σ' → σ = σ') :
    ∑ σ ∈ S, c σ / Nat.card (MulAction.stabilizer Γ σ) = 0 := by
  classical

  set Ω : ℍ → ℂ := ∑ q : SL(2, ℤ) ⧸ Γ, ω ∣[(2 : ℤ)] q.out⁻¹ with hΩ
  set C : ℍ → ℂ := fun x => ∑ q : SL(2, ℤ) ⧸ Γ, c (q.out⁻¹ • x) with hC
  have hcinv : ∀ γ ∈ Γ, ∀ τ, c (γ • τ) = c τ := fun γ hγ τ =>
    residue_smul_of_mem hΓ hloc hγ τ

  have h1 : ∀ h : SL(2, ℤ), Ω ∣[(2 : ℤ)] h = Ω := by
    intro h
    simp only [hΩ, SlashAction.sum_slash, ← SlashAction.slash_mul]
    have e : ∀ q : SL(2, ℤ) ⧸ Γ,
        ω ∣[(2 : ℤ)] (q.out⁻¹ * h) = ω ∣[(2 : ℤ)] ((h⁻¹ • q : SL(2, ℤ) ⧸ Γ).out)⁻¹ := by
      intro q
      rw [show q.out⁻¹ * h = (h⁻¹ * q.out)⁻¹ by group]
      refine slash_inv_eq hΓ ?_
      rw [QuotientGroup.out_eq']
      exact MulAction.Quotient.coe_smul_out _ h⁻¹ q
    rw [Fintype.sum_congr _ _ e]
    exact Fintype.sum_equiv (MulAction.toPerm (h⁻¹ : SL(2, ℤ)))
      (fun q => ω ∣[(2 : ℤ)] ((h⁻¹ • q : SL(2, ℤ) ⧸ Γ).out)⁻¹) (fun q => ω ∣[(2 : ℤ)] q.out⁻¹)
      fun q => rfl

  have h2 : ∃ δ : ℝ, 0 < δ ∧ Ω =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im) := by
    choose δ hδpos hδO using fun q : SL(2, ℤ) ⧸ Γ => hcusp q.out⁻¹
    have hne : (Finset.univ : Finset (SL(2, ℤ) ⧸ Γ)).Nonempty := ⟨QuotientGroup.mk 1, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun q _ => hδpos q, ?_⟩
    have : Ω = fun τ => ∑ q : SL(2, ℤ) ⧸ Γ, (ω ∣[(2 : ℤ)] q.out⁻¹) τ := by
      ext τ; simp only [hΩ, Finset.sum_apply]
    rw [this]
    refine Asymptotics.IsBigO.fun_sum fun q _ => (hδO q).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, one_mul, Real.exp_le_exp]
    have := Finset.inf'_le δ (Finset.mem_univ q)
    nlinarith [τ.im_pos.le, this]

  have h3 : ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), Ω (ofComplex z) = C τ / (z - τ) + g z := by
    intro τ
    have hq : ∀ q : SL(2, ℤ) ⧸ Γ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (τ : ℂ) ∧
        ∀ᶠ z in 𝓝[≠] (τ : ℂ), (ω ∣[(2 : ℤ)] q.out⁻¹) (ofComplex z) =
          c (q.out⁻¹ • τ) / (z - τ) + G z := by
      intro q
      obtain ⟨g, hg, hω⟩ := hloc (q.out⁻¹ • τ)
      exact loc_slash ω q.out⁻¹ τ hg hω
    choose Gf hGa hGe using hq
    refine ⟨fun z => ∑ q : SL(2, ℤ) ⧸ Γ, Gf q z,
      Finset.analyticAt_fun_sum _ (fun q _ => hGa q), ?_⟩
    filter_upwards [Filter.eventually_all.2 hGe] with z hz
    simp only [hΩ, hC, Finset.sum_apply, hz, Finset.sum_add_distrib, Finset.sum_div]

  set S₁ : Finset ℍ := S.image (rep S) with hS₁
  have h4 : ∀ τ : ℍ, C τ ≠ 0 → ∃ x ∈ S₁, ∃ g : SL(2, ℤ), g • x = τ := by
    intro τ hτ
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
    obtain ⟨σ, hσ, γ, hγ, e⟩ := hS _ hq
    obtain ⟨g, hg⟩ := (rep_spec hσ).2
    refine ⟨rep S σ, Finset.mem_image_of_mem _ hσ, q.out * γ * g⁻¹, ?_⟩
    rw [mul_smul, mul_smul, ← hg, inv_smul_smul, e, smul_inv_smul]
  have h5 : ∀ x ∈ S₁, ∀ x' ∈ S₁, ∀ g : SL(2, ℤ), g • x = x' → x = x' := by
    intro x hx x' hx' g hgx
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 hx'
    exact rep_inj hσ hσ' hgx

  have key := UpperHalfPlane.levelOne_sum_residue_div_card_stabilizer_eq_zero Ω C S₁ h1 h2 h3 h4 h5
  rw [← sum_trace_residue_div hcinv hS hinj]
  simpa only [hC, hS₁] using key

/-- The residue function of `f / (F - t)` on `ℍ`.

Let `Γ ⊆ SL(2, ℤ)` have finite index, `f` a cusp form of weight `2` for `Γ`, `F : ℍ → ℂ` a
`Γ`-invariant meromorphic function whose difference from `t` has no zero of order `≥ 2`, and
assume that `F` has a finite limit different from `t` at every cusp.  Then there is `c : ℍ → ℂ`
with:

* `f / (F - t)` has principal part `c τ / (z - τ)` at every `τ ∈ ℍ`, with analytic remainder;
* `c` is `Γ`-invariant;
* `c` vanishes away from the zeros of `F - t`, i.e. there is a residue only where `F = t`;
* the weighted sum of `c` over any fundamental set `S` for `Γ` — each term divided by the size of
  the stabiliser of its point — is zero.

The last item is the residue theorem at the level of `ℍ`: the sum of the residues of `ω` over a
fundamental domain is zero because no boundary term survives.  It is proved by this module's row
above, applied to `ω = f / (F - t)` with `c` the residue function constructed from the principal
parts. -/
theorem exists_residue_cuspForm_div_sub (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hΓ : ∀ γ ∈ Γ, ∀ τ : ℍ, F (γ • τ) = F τ) (t : ℂ)
    (hsimple : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ) ≤ 1)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ t ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) :
    ∃ c : ℍ → ℂ,
      (∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        ∀ᶠ z in 𝓝[≠] (τ : ℂ),
          f (ofComplex z) / (F (ofComplex z) - t) = c τ / (z - τ) + g z) ∧
      (∀ γ ∈ Γ, ∀ τ : ℍ, c (γ • τ) = c τ) ∧
      (∀ τ : ℍ, c τ ≠ 0 →
        0 < meromorphicOrderAt (fun z : ℂ => F (ofComplex z) - t) (τ : ℂ)) ∧
      ∀ S : Finset ℍ, (∀ τ : ℍ, c τ ≠ 0 → ∃ σ ∈ S, ∃ γ ∈ Γ, γ • σ = τ) →
        (∀ σ ∈ S, ∀ σ' ∈ S, ∀ γ ∈ Γ, γ • σ = σ' → σ = σ') →
        ∑ σ ∈ S, c σ / Nat.card (MulAction.stabilizer Γ σ) = 0 := by
  have hFt : ∀ τ : ℍ, MeromorphicAt (fun z => F (ofComplex z) - t) (τ : ℂ) :=
    fun τ => (hF τ).sub (MeromorphicAt.const _ _)
  have hex : ∀ τ : ℍ, ∃ p : ℂ × (ℂ → ℂ), AnalyticAt ℂ p.2 (τ : ℂ) ∧
      (p.1 ≠ 0 → 0 < meromorphicOrderAt (fun z => F (ofComplex z) - t) (τ : ℂ)) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ),
        f (ofComplex z) / (F (ofComplex z) - t) = p.1 / (z - τ) + p.2 z :=
    fun τ => exists_principalPart_of_meromorphicOrderAt_le_one
      (analyticAt_ofComplex_cuspForm f τ) (hFt τ) (hsimple τ)
  choose p hpg hps hpe using hex
  refine ⟨fun τ => (p τ).1, fun τ => ⟨(p τ).2, hpg τ, hpe τ⟩, ?_, hps, ?_⟩
  · intro γ hγ τ
    have hMb : mob γ⁻¹ ↑(γ • τ) = ↑τ := by
      rw [mob_coe, inv_smul_smul]
    obtain ⟨g2, hg2, hev2⟩ := residue_transport (hpg τ) (hpe τ)
      (analyticAt_mob γ⁻¹ (γ • τ)) hMb (deriv_mob_ne_zero γ⁻¹ (γ • τ))
    have hrel : ∀ᶠ w in 𝓝[≠] (↑(γ • τ) : ℂ),
        f (ofComplex w) / (F (ofComplex w) - t) = (p τ).1 / (w - ↑(γ • τ)) + g2 w := by
      have hopen : ∀ᶠ w in 𝓝 (↑(γ • τ) : ℂ), 0 < w.im :=
        (Complex.continuous_im.tendsto _).eventually (lt_mem_nhds (γ • τ).im_pos)
      filter_upwards [hev2, hopen.filter_mono nhdsWithin_le_nhds] with w hw hwim
      rw [← hw]
      have : ofComplex w = ⟨w, hwim⟩ := ofComplex_apply_of_im_pos hwim
      calc f (ofComplex w) / (F (ofComplex w) - t)
          = f (ofComplex (mob γ⁻¹ ↑(⟨w, hwim⟩ : ℍ))) /
              (F (ofComplex (mob γ⁻¹ ↑(⟨w, hwim⟩ : ℍ))) - t) *
              deriv (mob γ⁻¹) ↑(⟨w, hwim⟩ : ℍ) := by
            rw [slash_invariant_div_sub_apply f F hΓ t (inv_mem hγ) ⟨w, hwim⟩, this]
        _ = f (ofComplex (mob γ⁻¹ w)) / (F (ofComplex (mob γ⁻¹ w)) - t) *
              deriv (mob γ⁻¹) w := by rw [show ((⟨w, hwim⟩ : ℍ) : ℂ) = w from rfl]
    show (p (γ • τ)).1 = (p τ).1
    exact residue_unique (hpg (γ • τ)) hg2 (hpe (γ • τ)) hrel
  · intro S hS hinj
    exact sum_residue_div_card_stabilizer_eq_zero_of_slashInvariant Γ
      (fun v : ℍ => f v / (F v - t)) (fun τ => (p τ).1) S
      (fun γ hγ => slash_invariant_div_sub f F hΓ t hγ)
      (fun σ => isBigO_exp_slash_div_sub f F t hcusp σ)
      (fun τ => ⟨(p τ).2, hpg τ, hpe τ⟩) hS hinj



end UpperHalfPlane
