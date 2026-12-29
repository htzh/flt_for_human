/-
# The curve-level criterion: parked, for the general `(C₀)` and `(U)`

**Parked, not scheduled.** This is the *curve-level* route to forward Abel, kept because the full
FLT project needs the criterion at an arbitrary curve — `(C₀)` and, through it, `(U)` — while the
mouth needs only the `𝓗`/period-lattice form, which is proved elsewhere. Nothing here is on the
mouth's path, and nothing here imports the port's `Path`-free layer into a consumer signature.

Three statements:

**(1) the curve-lattice row.** `abelJacobi P₀ D ∈ periodLattice (XH M H)` for principal `D`, stated
as the hypothesis `CurveLatticeRow` because its proof is not done. It rests on the `sorry`-free
`CellDissection/` residue machine — whose hypotheses are all instances of `IsFunctionField` — and
two obstructions are recorded in the work order: `PrimData` for `X_H`, and the edge-to-loop step
(the machine's right-hand side is `Σ_e J e · edgeInt θ e` with `J` complex, while `periodLattice` is
a `ℤ`-span of loop periods, so the jump integrality is missing).

**(2) the comparison.** Only the *forward* inclusion of the curve's period lattice into `ΛH` is
needed; `Bridge.map_periodLattice_le` gives it from `SegmentCompatible` alone, so the retired
`LatticeIdentified` is not used. Note the hypothesis: `Φ : DictEquiv` with `SegmentCompatible Φ D`,
i.e. a segment-compatible dictionary, which the port has never had. That is why this module is
parked rather than on the path: without the dictionary the comparison cannot be stated, and with it
the mouth would be closed by a transport instead.

**(3) the assembly.** `hC0` from (1) and (2). Its statement is `Path`-free; its proof is not, which
is allowed here and only here.
**Status: retired 2026-12-07, kept as the record.** Parked when it was written, and now retired with the
bridge it is built on: `CurveLatticeRow` and the assembly below consume `SegmentCompatible` on a
differential dictionary, which no live route supplies. Nothing in `FLTForHuman/` imports this module. The
plan for what the D–S rows actually need is `topics/deligneSerre/PLAN-consumers-clearance.md`.
-/
module

public import FLTForHuman.ModularCurve.Period.AbelJacobiMap
public import Reserve.AbelJacobi.Bridge

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Filter
open scoped Manifold ContDiff MatrixGroups ModularForm Topology TensorProduct

namespace AbelJacobi
namespace CurveCriterion

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

/-! ## (1) The curve-lattice row -/

/-- **(1) The curve-lattice row.**  The curve's Abel–Jacobi value of a principal divisor is a
period.  Equivalently: `AJ ∘ div = 0` in `Dual / periodLattice`.

*Proof obligation.*  Instantiate
`CellDissection.two_pi_I_mul_sum_residue_mul_primitive_eq_sum_jump_mul_edgeInt` with
`θ := xBar f / (x − t)` (the weight-2 cusp form read as a differential via
`CuspFormDifferentialGammaH.diffQExp`, divided by the function `x − t`), on the cell
dissection `AlgebraicCurve.exists_cellDissection` of `XH M H`; see §16.4 for the exact
statement that instantiation must produce. -/
def CurveLatticeRow (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Prop :=
  ∀ (P₀ : Place ℂ (XH M H)) (Dv : Divisor ℂ (XH M H)),
    Divisor.IsPrincipal Dv → abelJacobi P₀ Dv ∈ periodLattice (XH M H)

/-! ## (2) The comparison, in its weakest sufficient form -/

/-- **(2) The comparison.**  Only the *forward* image of the curve's period lattice is needed:
a segment-compatible dictionary carries curve periods into `ΛH`.  This is
`Bridge.map_periodLattice_le` — it needs no `LatticeIdentified`, hence no lattice
identification, and it is a per-element statement about the pair
(`Φ.dualMap`, `periodLattice`). -/
theorem dualMap_mem_lattice_of_segmentCompatible (Φ : DictEquiv M H) (D : Dict M H)
    (hΦ : SegmentCompatible Φ D) {u : Module.Dual ℂ (FirstKind (XH M H))}
    (hu : u ∈ periodLattice (XH M H)) :
    Φ.dualMap u ∈ ΛH M H :=
  map_periodLattice_le M H Φ D hΦ (Submodule.mem_map_of_mem hu)

/-! ## (3) The assembly -/

/-- **(3) `hC0` from (1) and (2).**  The statement is `Path`-free: no `Path`, `pathIntegral`,
`FirstKind` or `periodLattice` appears in it.  The *proof* uses both rows freely. -/
theorem periodSum_mem_of_curveLatticeRow (Φ : DictEquiv M H) (D : Dict M H)
    (hΦ : SegmentCompatible Φ D) (hcurve : CurveLatticeRow M H) (c : UpperHalfPlane →₀ ℤ)
    (hc : Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) :
    ModularCurve.PeriodSum.periodSum c ∈ ΛH M H := by
  classical
  obtain ⟨l, hl, hspec⟩ := abelJacobi_mapDomain_eq M H Φ D hΦ c
  have hmem : abelJacobi (D.pt UpperHalfPlane.I) (Finsupp.mapDomain D.pt c) ∈
      periodLattice (XH M H) := hcurve _ _ hc
  have h1 := dualMap_mem_lattice_of_segmentCompatible (M := M) (H := H) Φ D hΦ hmem
  have h2 : Φ.dualMap (abelJacobi (D.pt UpperHalfPlane.I)
        (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) = ModularCurve.PeriodSum.periodSum c + l := by
    ext f
    simpa [ModularCurve.PeriodSum.periodSum_apply, segAt] using hspec f
  rw [h2] at h1
  have h3 : ModularCurve.PeriodSum.periodSum c + l - l = ModularCurve.PeriodSum.periodSum c := add_sub_cancel_right _ _
  rw [← h3]
  exact Submodule.sub_mem _ h1 hl

end CurveCriterion
end AbelJacobi

