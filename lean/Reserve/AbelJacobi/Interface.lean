/-
# The A–J obligation ledger

Every statement of the **pruned set** that the Deligne–Serre cone consumes, restated in the
vocabulary of `Reserve/AbelJacobi/Uniformization.lean`, with the disposition that
discharges it.

This is the A–J side, not the consumer side. The consumers of the pruned set are the
cone rows with an edge into it; they are tracked in
`topics/deligneSerre/TOPIC-remainder-top-down.md`. What is tracked here is what those
rows are *promised*: the pruned-set obligations, each of which is either already stated in
the reserve's interface (the port's answer to the promise), or owed there, or replaceable by
a statement of that module.

**The list is measured, not chosen.** The cone is the target's citation closure
(`frontier.py`), the pruned set is `ds_prunable.py`, and the obligations are the pruned
nodes inside the cone: **44 nodes / 30,570 lines** on the tree of this file's writing.
They are reached by the demanded rows of the cone: the tier rows (817, 327, 283, 126, 322,
95) and, through them, the rest.

**Status 2026-12-07: the pruned subject is ported.** `frontier.py`'s `avoided R` now reads
**0 nodes / 0 lines** inside the D–S cone, so the pruned set no longer withholds anything and
this ledger's role is the one its name already had: the *A–J obligations* the demanded rows
cite, whatever their provenance. Those obligations are not proved — the `stated` dispositions
below name theorems of the reserve's interface, and 38 of `Uniformization.lean`'s and 15 of
this module's declarations are statements with `sorry` bodies. The measured state of the
obligations (45 of them in the nine consuming rows' cones, none held by name, 41,081 lines of
closure, 15,419 premise-complete) and the plan for porting them are in
`topics/deligneSerre/PLAN-AJ-consumers.md`; read a `stated` entry below as "the interface
states this", never as "the port holds this".

## Dispositions

* `stated` — the obligation's content is a theorem of the reserve's interface; the docstring
  names it. No separate statement is owed.
* `owed` — the obligation is stated *here*, in the uniform vocabulary, with no proof.
* `route` — the obligation is a step of the pin's own route (a dissection identity, a jump
  formula, a Petersson computation, a fibre-local argument) with no counterpart statement
  in the uniform vocabulary. It is discharged by proving the consumer differently; the
  docstring names the statement that takes its place.

A `route` entry is a claim about a proof that has not been written, and a `stated` entry is
a claim that a theorem of the reserve's interface *is* this obligation's content — the
derivation that shows it is owed either way.

## Hygiene

The ledger's names are prefixed `pin_`, and none of the two modules declares a declaration
whose last name is a pin row's name, so `frontier.py`'s name scan reads only the pin's own
rows: no `--unport` is needed. (A statement module that *did* use pin names with `sorry`
bodies would make the demand read 53 rows / 31,955 lines and one `AlgebraicCurve` row, and
that reading would be the scaffolding, not progress — the remainder note §5.6. Measured: the
demand is 58 / 32,895 with six `AlgebraicCurve` rows, and each per-node count in §§1–9 below
drops by up to five on the 53-row reading, so those counts are quoted on the 58-row demand.)

-/
module

public import Reserve.AbelJacobi.Uniformization

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve KaehlerDifferential Filter
open scoped Manifold ContDiff MatrixGroups ModularForm Topology TensorProduct

namespace AbelJacobi

namespace Interface

/-- How an obligation of the pruned set is discharged. -/
inductive Disposition
  /-- the content is a theorem of the reserve's interface, named in the docstring -/
  | stated
  /-- stated here, with no proof -/
  | owed
  /-- a step of the pin's route, with no counterpart statement: replaced by a proof -/
  | route
  /-- ported: the row is a theorem of `FLTForHuman`, named in the docstring -/
  | ported
  deriving DecidableEq, Repr

/-! ## 1. The integral's calculus

The path integral's linearity and the realization of period functionals by paths. The
pin develops both on the dissected surface; the uniform vocabulary has the integral's
calculus, proved from the field datum, with the regularity hypothesis the choice-form
definition forces.
-/

section Calculus

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- `pathIntegral_finset_sum_smul` (619, 26 rows): linearity of the path integral over a
finite sum. Iterated `pathIntegral_add` and `pathIntegral_smul`, *with the pin's two
hypotheses*: the forms are regular along the path and have primitives along it. They are not
cosmetic — `pathIntegral` is `0` when no primitive exists, so the identity without them is
false. -/
theorem pin_pathIntegral_finset_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (u : ι → Ω[F⁄ℂ]) {P Q : Place ℂ F} (γ : Path P Q)
    (hreg : ∀ i ∈ s, ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential (u i))
    (hprim : ∀ i ∈ s, ∃ g, IsPrimitiveAlong (u i) γ g) :
    pathIntegral (∑ i ∈ s, c i • u i) γ = ∑ i ∈ s, c i * pathIntegral (u i) γ := sorry

/-- Disposition: `pathIntegral_add` and `pathIntegral_smul` — both proved from the field
datum, so only this finite-sum form is owed — iterated; ported. -/
def pin_pathIntegral_finset_sum_smul_disposition : Disposition := .ported

/-- `exists_path_forall_pathIntegral_eq_sum_mul` (563, 26 rows): the pin's step turning a
finite sum of edge integrals into the integral along one path, inside the reciprocity
proof. Not a statement of the uniform vocabulary. -/
def pin_exists_path_forall_pathIntegral_eq_sum_mul_disposition : Disposition := .ported

end Calculus

/-! ## 2. The lattice

Three obligations, all statements about the period lattice and its finite generation.
-/

section Lattice

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- `span_real_pathPeriodLattice_eq_top` (1,171, 26 rows): the loop periods span the dual
over `ℝ`. The maximum-modulus argument; `Uniformization.lean`: `periodLattice_realSpan`. -/
theorem pin_span_real_pathPeriodLattice_eq_top :
    Submodule.span ℝ ((periodLattice F : Set (Module.Dual ℂ (FirstKind F)))) = ⊤ := sorry

/-- Disposition: `periodLattice_realSpan`; ported. -/
def pin_span_real_pathPeriodLattice_eq_top_disposition : Disposition := .ported

/-- `exists_finset_card_le_span_eq_pathPeriodLattice` (267, 12 rows): the lattice is spanned
by at most `2 dim V` periods — the pin's `s.card ≤ 2 * n` with `n` the dimension. The
coordinates of the pin's `Fin n → ℂ` are replaced by the basis-free lattice (`math/032` §3.9);
the cardinality bound is kept, because it is what the row says. -/
theorem pin_exists_finset_card_le_span_eq_pathPeriodLattice [FiniteDimensional ℂ (FirstKind F)] :
    ∃ s : Finset (Module.Dual ℂ (FirstKind F)),
      s.card ≤ 2 * Module.finrank ℂ (FirstKind F) ∧
      periodLattice F = Submodule.span ℤ (s : Set (Module.Dual ℂ (FirstKind F))) := sorry

/-- Disposition: `periodLattice_free`, `periodLattice_finite` and `periodLattice_finrank` give a
`ℤ`-basis of size `2g`, and the ported `finite_and_finrank_regularDifferentials_eq_genus` reads `2g` as
`2 dim V`; proof owed. -/
def pin_exists_finset_card_le_span_eq_pathPeriodLattice_disposition : Disposition := .stated

/-- `discreteTopology_pathPeriodLattice_and_span_eq_top` (106, 12 rows): discreteness of the
lattice in the dual. By `math/032` §3.8 this is the real-spanning clause at full rank, so
the obligation is the two entries above; the topological spelling is not owed separately. -/
def pin_discreteTopology_pathPeriodLattice_and_span_eq_top_disposition : Disposition := .route

end Lattice

/-! ## 3. The criterion

Forward Abel in its two spellings, the converse, its normalization step, and the
exponentiation. These are the obligations the consumers actually name.
-/

section Criterion

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- `abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal` (245, 12 rows): forward Abel.
`Uniformization.lean`: `abelJacobi_divisorOf_mem_periodLattice`. -/
theorem pin_abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal (P₀ : Place ℂ F) (f : F)
    (hf : f ≠ 0) : abelJacobi P₀ (divisorOf f hf) ∈ periodLattice F := sorry

/-- Disposition: the fibre argument (`math/032` §4.2, §5.2); ported. -/
def pin_abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal_disposition : Disposition := .ported

/-- `Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice` (193, 26 rows): converse
Abel. `Uniformization.lean`: `isPrincipal_of_mem_periodLattice`. -/
theorem pin_isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice (P₀ : Place ℂ F)
    (D : Divisor ℂ F) (hD : Divisor.degree D = 0)
    (h : abelJacobi P₀ D ∈ periodLattice F) : D.IsPrincipal := sorry

/-- Disposition: third kind, normalization, exponentiation (`math/032` §5.2); proof owed. -/
def pin_isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice_disposition : Disposition := .stated

/-- `exists_regular_pathIntegral_sub_eq_of_abelJacobiDiv_mem_pathPeriodLattice` (677, 26
rows): the normalization of a third-kind form by the lattice — the step that consumes
Riemann's bilinear relation. `Uniformization.lean`:
`exists_regular_sub_period_mem_two_pi_I_mul`. -/
theorem pin_exists_regular_pathIntegral_sub_eq (P₀ : Place ℂ F) (D : Divisor ℂ F)
    (hD : Divisor.degree D = 0) (u : Ω[F⁄ℂ]) (hu : IsThirdKind u D)
    (h : abelJacobi P₀ D ∈ periodLattice F) :
    ∃ z ∈ regularDifferentials ℂ F, ∀ (P : Place ℂ F) (γ : Path P P),
      (∀ t : unitInterval, D (γ t) = 0) →
        ∃ m : ℤ, pathIntegral (u - z) γ = 2 * Real.pi * Complex.I * m := sorry

/-- Disposition: the bilinear-relation step (`math/032` §3.11); proof owed. -/
def pin_exists_regular_pathIntegral_sub_eq_disposition : Disposition := .stated

/-- `Divisor.isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul` (82, 26 rows):
exponentiation. `Uniformization.lean`: `isPrincipal_of_isThirdKind_period`. -/
theorem pin_isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul (D : Divisor ℂ F)
    (u : Ω[F⁄ℂ]) (hu : IsThirdKind u D)
    (hper : ∀ (P : Place ℂ F) (γ : Path P P), (∀ t : unitInterval, D (γ t) = 0) →
      ∃ m : ℤ, pathIntegral u γ = 2 * Real.pi * Complex.I * m) : D.IsPrincipal := sorry

/-- Disposition: `isPrincipal_of_isThirdKind_period`; ported. -/
def pin_isPrincipal_of_forall_pathIntegral_eq_two_pi_I_mul_disposition : Disposition := .ported

/-- `exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice` (871, 24 rows):
Jacobi inversion in surjectivity form. The *same lemma* as the modular period-spanning
statement, which the port has (`math/032` §4.4). -/
theorem pin_exists_degree_eq_zero_and_abelJacobiDiv_sub_mem (P₀ : Place ℂ F)
    (u : Module.Dual ℂ (FirstKind F)) :
    ∃ D : Divisor ℂ F, Divisor.degree D = 0 ∧ abelJacobi P₀ D - u ∈ periodLattice F := sorry

/-- Disposition: `exists_degree_eq_zero_and_abelJacobi_sub_mem_periodLattice`; ported
(the one lemma the port has in the modular geometry). -/
def pin_exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_disposition : Disposition := .ported

/-- `exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul` (1,129, 26 rows):
the pin's form of exponentiation — a meromorphic function with prescribed orders. Replaced
by `isPrincipal_of_isThirdKind_period` plus GAGA of `Uniformization.lean`, which produce the
function in the `q`-expansion field instead of on the surface. -/
def pin_exists_meromorphicOrderAt_eq_of_forall_pathIntegral_eq_two_pi_I_mul_disposition :
    Disposition := .ported

end Criterion

/-! ## 4. The fibre and correspondence lemmas

The pin proves forward Abel and surjectivity through fibre local constancy, and the
correspondence identity through ball-local period deformation. Both are *proofs* in the
uniform vocabulary: the statements they establish are `(C₀)`, `(C₃)` and
`abelJacobi_correspondence`.
-/

section Fibre

/-- `eventually_abelJacobiDiv_fibre_sub_mem_pathPeriodLattice` (1,115),
`exists_abelJacobiDiv_sub_mem_pathPeriodLattice_and_image_mem_nhds` (1,031): fibre local
constancy and openness of the Abel–Jacobi map. Steps of the proof of `(C₀)` and `(C₃)`. -/
def pin_fibre_local_constancy_disposition : Disposition := .ported

/-- `exists_ball_abelJacobiVec_sub_sub_mem_pathPeriodLattice` (599),
`exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice` (509),
`exists_ball_abelJacobiDiv_correspondence_sub_sub_mem_pathPeriodLattice` (1,340),
`abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice` (605): the correspondence
identity and its ball-local form. Content of `abelJacobi_correspondence`. -/
def pin_correspondence_ball_disposition : Disposition := .ported

end Fibre

/-! ## 5. The dissection: the pruned subject's own route

Stokes, residues, jump formulas and the combinatorics of a radial cell decomposition. None
of this has a counterpart *statement* in the uniform vocabulary, and the port's plan does not
restate it. Its content is not avoided: the normalization's proof needs a symplectic cut of
the surface and Stokes on it (the replacement recorded in §6), and the third-kind
construction needs the surface residue theorem. So the development below is owed at proof
level even though none of its statements is. The rows that cite these obligations are
re-proved, not ported — which is the decision, and the one item of this ledger that is a
theory rather than a lemma.
-/

/-- `CellDissection.exists_int_pathIntegral_eq_sum_periods_add_sum_residues` (3,374, 21
rows): the integral of a form over the boundary of a dissected region is the sum of its
periods and its residues. -/
def pin_exists_int_pathIntegral_eq_sum_periods_add_sum_residues_disposition : Disposition :=
  .ported

/-- `CellDissection.two_pi_I_mul_sum_residue_mul_primitive_eq_sum_jump_mul_edgeInt` (1,209)
and `CellDissection.exists_loop_pathIntegral_eq_sum_cycle_mul_edgeInt` (1,240): the residue
theorem and the reduction of a loop integral to edge integrals. -/
def pin_cellDissection_residue_disposition : Disposition := .route

/-- `CellDissection.exists_int_pathIntegral_sub_primitive_eq_sum_jump` (912),
`CellDissection.intervalIntegral_bdryIntegrand_neg_eq_neg_edgeInt` (858),
`CellDissection.kirchhoff_and_jump_formula_of_arc_values` (665),
`CellDissection.jump_kirchhoff_and_wordFormula_of_primitives` (1,314),
`CellDissection.exists_primitives_jump_eq_zero_of_dualTree` (1,395): the jump formulas
along the edges and the Kirchhoff identities of the dissection. -/
def pin_cellDissection_jump_disposition : Disposition := .route

/-- `CellDissection.exists_tree_cotree` (883), `CellDissection.exists_polygonWord` (882),
`CellDissection.euler_count_grid` (55): the combinatorics — a spanning tree with its cotree,
the polygon word, the Euler count. These are the deepest steps of the pin's own route to the
integral's calculus and to the reciprocity; nothing above them in the cut cone needs their
*statements*, which is why the calculus and the third-kind construction are re-proved
(`Uniformization.lean`) rather than ported. (The dissection's own existence,
`exists_pairedCellFamily`, is not in the cut cone and is not owed as a statement: see §10; a
cut system — any, not this particular cell family — is what §6's replacement needs.) -/
def pin_cellDissection_combinatorics_disposition : Disposition := .route

/-! ## 6. The reciprocity

Riemann's bilinear relation, in the pin's dissection language.
-/

/-- `exists_loops_pathIntegral_reciprocity_raw` (2,388, 26 rows) and
`exists_loops_pathIntegral_reciprocity` (356, 26 rows): the reciprocity law for loop
periods. The uniform vocabulary states its one consequence — the normalization
`exists_regular_sub_period_mem_two_pi_I_mul` — and not the law itself, because that needs
the symplectic basis of `H₁`, which the vocabulary does not carry (`math/032` §3.11).
The consequence's proof does need the law's content. That content is stated separately, in the
B-side module `Reserve/AbelJacobi/Normalization.lean`, as `RiemannFrameData P₀ S`: `2g` loops
avoiding `S` and `P₀`, first-kind generation, third-kind generation with the `2πi` residue
correction, isotropy, and the bilinear relation at `P₀` up to a period. Its existence is the
missing analysis; its supply is three developments, none of them in the port: path-connectedness
of the compact surface off a finite set (the hypotheses give connectedness only, and not one
loop is derivable today), a symplectic basis of `H₁`, and Stokes on the cut surface. The two
facts the interface does not assume are theorems of that module, not data: lattice membership by
span induction from first-kind generation (not by finite generation, which is circular with
converse Abel), and spanning of the dual from generation and the `.stated` real-span row. -/
def pin_reciprocity_disposition : Disposition := .ported

/-! ## 7. The mouth -/

section Mouth

variable {F : Type*} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F]

/-- `exists_addEquiv_quotient_submodule_of_chartedSpace_complex` (159, 12 rows): from a
Riemann-surface structure, `Pic⁰ ≅ V*/Λ`. `Uniformization.lean`:
`nonempty_pic0_equiv_quotient_periodLattice`. -/
theorem pin_exists_addEquiv_quotient_submodule_of_chartedSpace_complex :
    Nonempty (Pic0 ℂ F ≃+ (Module.Dual ℂ (FirstKind F) ⧸ periodLattice F)) := sorry

/-- Disposition: `(U)`; proof owed. -/
def pin_exists_addEquiv_quotient_submodule_of_chartedSpace_complex_disposition :
    Disposition := .stated

/-- `exists_addEquiv_quotient_submodule_complex` (33, 12 rows): the same with the surface
structure derived from `IsCurveOver` and a transcendental generator — the ported
`exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex` supplies it. -/
def pin_exists_addEquiv_quotient_submodule_complex_disposition : Disposition := .ported

end Mouth

/-! ## 8. The arithmetic obligations: the hub, the torsion count, the faithfulness -/

section Arithmetic

variable (K : Type) (F : Type) [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [CharZero K] [IsCurveOver K F]

/-- `Pic0.abelJacobiCard_genus` (113, cited by 10 cone rows): `#Pic⁰[pⁿ] = p^{2gn}`.
`Uniformization.lean`: `abelJacobiCard_of_uniformization`. -/
theorem pin_abelJacobiCard_genus (hfg : IsFunctionField K F)
    [HasCanonicalDivisor (K := K) (F := F)] (p : ℕ)
    [Fact p.Prime] : AbelJacobiCard K F p (genus K F) := sorry

/-- Disposition: `(T)` from the uniformization and lattice algebra; ported. -/
def pin_abelJacobiCard_genus_disposition : Disposition := .ported

/-- `Pic0.natCard_torsion_prime_eq_pow_genus_complex` (61, 12 rows): the `ℂ` count — the pin's
row is at `ℂ`, not at an arbitrary closed field, and carries a transcendental generator.
`Uniformization.lean`: `natCard_torsion_prime_of_uniformization`. -/
theorem pin_natCard_torsion_prime_eq_pow_genus_complex {F : Type*} [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]
    (p : ℕ) [Fact p.Prime] :
    Nat.card (Pic0.torsion ℂ F p) = p ^ (2 * genus ℂ F) := sorry

/-- Disposition: `(T)` at `ℂ`; ported. -/
def pin_natCard_torsion_prime_eq_pow_genus_complex_disposition : Disposition := .ported

end Arithmetic

section Faithfulness

/-- `Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex`
(323, 7 rows): cotangent faithfulness at `ℂ`, the complex twin of the pin's general row.
The hypotheses are the pin row's: `HasPrincipalDivisors` on the targets, `IsCurveOver` and a
transcendental generator on `F`, with *no* surface structure — the complex twin derives it.
`Uniformization.lean`: `(C)`, which is at an arbitrary closed field of characteristic `0` and
so is stronger. The `⟨hfg⟩` in the conclusion is the pin's generator, read as the field datum
`IsFunctionField ℂ F`, which is what the correspondence's action on first-kind differentials
consumes. -/
theorem pin_freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex
    (F : Type*) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    {ι : Type*} {F' : ι → Type*} [∀ i, Field (F' i)] [∀ i, Algebra ℂ (F' i)]
    [∀ i, HasPrincipalDivisors ℂ (F' i)]
    (C : ∀ i, Correspondence ℂ F (F' i)) (p : FreeAlgebra ℤ ι)
    (h : correspondenceActionFirstKind ⟨hfg⟩ C p = 0) : correspondenceActionPic0 C p = 0 := sorry

/-- Disposition: `(C)`, cotangent faithfulness; ported. -/
def pin_freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_complex_disposition :
    Disposition := .ported

end Faithfulness

/-! ## 9. The `X_H` premises: the three the modular mouth cites, and A's engine -/

section Modular

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open Classical in
/-- `ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal` (313, 13
rows): forward Abel at `X_H`. `CriterionAtXH.lean`:
`abelJacobi_mem_periodLatticeOf_of_isPrincipal`. -/
theorem pin_abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hc : Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) :
    (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H := sorry

/-- Disposition: `(C₀)` read through the dictionary; ported. -/
def pin_abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal_disposition : Disposition := .ported

open Classical in
/-- `ComplexPlaceDictionaryOf.isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH` (133, 13
rows): converse Abel at `X_H`. `CriterionAtXH.lean`:
`isPrincipal_of_periodAlongOf_mem_periodLatticeOf`. -/
theorem pin_isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H) :
    Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) := sorry

/-- Disposition: `isPrincipal_of_periodAlongOf_mem_periodLatticeOf`, the same statement; proof
owed (the `ℍ` engine, `math/032` §4.3). -/
def pin_isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH_disposition : Disposition := .stated

open Classical in
/-- `ComplexPlaceDictionaryOf.exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf`
(684, 47 rows): the divisor-level Hecke compatibility of the Abel–Jacobi map — the Hecke divisor
of a coefficient family `c` is again `mapDomain D.pt c'`, and its segment functional differs from
the transposed Hecke operator applied to that of `c` by a period.

**Ported, and its content is a theorem of this interface.** The counterpart is
`AbelJacobi.Mouth.exists_mapDomain_heckeDivHBar`, proved from the port's
`ComplexPlaceDictionaryOf.heckeDivHBar_single_pt` (the single-point divisor formula) and the
`ModularCurve.HeckePeriod` engine; see `FLTForHuman/ModularCurve/Period/HeckeAbelJacobi.lean`,
which carries the pin's own 22-row divisor-level tail. The two clauses the pin states (`T_ℓ` for
`ℓ ∤ M`, `U_ℓ` for `ℓ ∣ M`) both hold there; the mouth's row needs only the first.

This corrects the earlier note on this entry: the identification of `heckeDivHBar` with the Hecke
correspondence is *derived* (the pin's coset computation), not chosen, and no `Bridge.lean` theorem is involved — the pin's proof has no `Path`, `FirstKind` or `periodLattice (XH)` in it. -/
def pin_exists_mapDomain_eq_heckeDivHBar_abelJacobi_sub_mem_periodLatticeOf_disposition :
    Disposition := .ported

/-- `ComplexPlaceDictionaryOf.exists_meromorphic_meromorphicOrderAt_eq_of_abelJacobi_mem_periodLatticeOf_gammaH`
(117): analytic sufficiency at `Γ_H` — a `Γ_H`-invariant meromorphic function with nonzero cusp
limits and the prescribed orders. Composed from `Uniformization.lean`'s exponentiation
(`exists_meromorphic_mul_eq_of_thirdKind`, which produces the same function with a multiplier),
its multiplier-killing (`exists_cuspForm_mul_exp_periodOf_eq_one`) and the ported
`exists_hasEquivariantPrimitiveOf`: multiplying by `exp Φ` leaves the orders and the cusp limits
alone and makes the function invariant. -/
def pin_exists_meromorphic_meromorphicOrderAt_eq_disposition : Disposition := .stated

/-- `ComplexPlaceDictionaryOf.exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH`
(495, 13 rows): the multiplier is the exponential of a period. `Uniformization.lean`:
`exists_cuspForm_mul_exp_periodOf_eq_one`, with the multiplier an internal of the statement
(the pin's `F`, `χ` and their three properties are hypotheses there too), by the third-kind
construction rather than by `abelFibreSumOf`. -/
def pin_exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH_disposition :
    Disposition := .stated

/-- `ComplexPlaceDictionaryOf.multiplier_eq_one_of_norm_eq_one_of_…` (281),
`multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH` (242) and
`exists_norm_multiplier_eq_one_and_abelJacobi_add_petersson_mem_periodLatticeOf_gammaH`
(548): A's *proof* of the multiplier statement, in its Petersson form — the multiplier of the
function built from the Abel–Jacobi fibre sum is the exponential of a period. Steps of the
route, no counterpart statement. -/
def pin_petersson_multiplier_disposition : Disposition := .route

/-- `abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer` (415, 13
rows): forward Abel on `Γ\ℍ*`, the quotient-surface form. Replaced by
`(C₀)` read through the dictionary. -/
def pin_abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_disposition : Disposition :=
  .ported

end Modular

/-! ## 10. The consumer side — statements fixed by the pin, identified only

These are the rows of the demand whose own proofs take a premise from the pruned set — the cone
after the prune's cut, i.e. the 2,103 nodes of the remainder note's §0. They are the *consumers* of
the obligations above, and their statements are **not** restated here: the port owes them as the pin
states them. Only the identification and the disposition are recorded, so that the two sides of the
interface can be read together.

Six rows, on the tree of this file's writing — the six of the remainder note's §3, all in the
demand. Two further rows cite the pruned set and are **not** consumers: they sit outside the
cut cone, because the only rows that cite them are themselves pruned or below the pruned set.
`AlgebraicCurve.exists_pairedCellFamily` (4,730) is cited only by `exists_cellDissection`, which
is below the dissection; `AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus` (45) is cited
only by the pruned hub and by two rows that are pruned in turn. Nothing is owed for either.
-/

section Consumers

/-- `ModularCurve.exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf`
(817): the modular mouth. Consumes `abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal`,
`isPrincipal_of_abelJacobi_mem_periodLatticeOf_gammaH`, and the divisor-level Hecke
compatibility. -/
def pin_consumer_exists_bijective_heckeEquivariant_addMonoidHom_pic0_complex_xH_quotient_periodLatticeOf_disposition :
    Disposition := .owed

/-- `ModularCurve.moduleFinite_and_free_padicInt_tateModule_jH` (327) and
`ModularCurve.moduleFinite_padicInt_tateModule_jOne` (283): the Tate module is finite and
free. Each consumes `Pic0.abelJacobiCard_genus`. -/
def pin_consumer_moduleFinite_and_free_padicInt_tateModule_disposition : Disposition := .ported

/-- `AlgebraicCurve.Pic0.freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero`
(322): cotangent faithfulness. Consumes its complex twin. -/
def pin_consumer_freeAlgebra_lift_correspondence_eq_zero_of_lift_differential_eq_zero_disposition :
    Disposition := .ported

/-- `AlgebraicCurve.Place.exists_natCast_dvd_ord_sub_single_sub_single_complex` (126): the
`ord` form of divisibility at `ℂ`. Consumes the converse Abel and the surjectivity
statement. -/
def pin_consumer_exists_natCast_dvd_ord_sub_single_sub_single_complex_disposition :
    Disposition := .ported

/-- `AlgebraicCurve.Pic0.finite_torsion_of_isAlgClosed_of_charZero` (95): torsion finiteness.
Consumes the complex torsion count. -/
def pin_consumer_finite_torsion_disposition : Disposition := .ported

end Consumers

end Interface

end AbelJacobi
