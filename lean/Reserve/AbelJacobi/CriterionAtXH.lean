/-
# The criterion at `X_H(M)` and the modular uniformization

Abel's theorem for the modular curve, read through the bridge of `Reserve/AbelJacobi/Bridge.lean`: a
degree-zero divisor `Σ τ ↦ c τ` of `X_H(M)` is principal exactly when the corresponding segment functional
`Σ c τ • ∫_I^τ` is a period, i.e. lies in the modular period lattice `Λ_H`. The four rows are transports
through the bridge — no analysis enters — and the fifth is the conjugation stability of `Λ_H`, a computation
on the `J`-involution of `Γ_H` and the conjugation law of the segment period.

Four of the five rows carry the curve datum `IsFunctionField ℂ (XH M H)`: it is the interface's single
hypothesis, from which the Abel–Jacobi map, the curve's period lattice and the degree of a place are
defined, and the §7 rows of the interface already carry it. The conjugation row does not: it is a statement
about `Λ_H` alone.
**Status: retired 2026-12-07, kept as the record.** This module reads Abel's theorem at `X_H` through the
bridge's dictionary, so it is only as live as the bridge; nothing depends on it. The modular mouth is
proved without either (`ModularCurve/Period/AbelJacobiMap.lean`), and the plan for the D–S rows that do
consume the modular interface is `topics/deligneSerre/PLAN-consumers-clearance.md`. The rows above are
kept as the record of the route; a docstring that presents them as live is stale.
-/
module

public import Reserve.AbelJacobi.Bridge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicCurve Filter
open scoped Manifold ContDiff MatrixGroups ModularForm Topology TensorProduct Pointwise

namespace AbelJacobi

section PeriodSum

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

/-- The period sum `Σ τ ↦ c τ` as an additive map of the exponent `c`. -/
private def periodSum : (UpperHalfPlane →₀ ℤ) →+ Module.Dual ℂ (SH M H) :=
  Finsupp.liftAddHom fun τ =>
    { toFun := fun n => n • segAt M H τ
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ a b }

private theorem periodSum_apply (c : UpperHalfPlane →₀ ℤ) :
    periodSum c = c.sum fun τ n => n • segAt M H τ := rfl

private theorem periodSum_single (τ : UpperHalfPlane) (n : ℤ) :
    periodSum (Finsupp.single τ n) = n • segAt M H τ := by
  rw [periodSum_apply, Finsupp.sum_single_index (by simp)]

private theorem periodAlongOf_eq_periodSum (a b : UpperHalfPlane) :
    ModularCurve.periodAlongOf (CohCarrier.GammaH M H) a b =
      periodSum (Finsupp.single b 1 - Finsupp.single a 1) := by
  rw [map_sub, periodSum_single, periodSum_single, one_zsmul, one_zsmul]
  ext f
  rw [LinearMap.sub_apply,
    ModularCurve.periodAlongOf_endpoints (CohCarrier.GammaH M H) f UpperHalfPlane.I a b]

private theorem segAt_I : segAt M H UpperHalfPlane.I = 0 := by
  ext f
  rw [segAt, LinearMap.zero_apply]
  exact ModularCurve.periodAlongOf_self (CohCarrier.GammaH M H) UpperHalfPlane.I f

end PeriodSum

section Criterion

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

private theorem mem_lattice_of_isPrincipal [IsFunctionField ℂ (XH M H)]
    (D : Dict M H) (Φ : DictEquiv M H) (hΦ : SegmentCompatible Φ D)
    (hlat : LatticeIdentified M H Φ) (c : UpperHalfPlane →₀ ℤ)
    (hc : Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) :
    (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H := by
  obtain ⟨g, hg, hD⟩ := hc
  have hDv : (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = divisorOf g hg := by
    ext v
    rw [divisorOf_apply]
    exact hD v
  obtain ⟨l, hl, hmap⟩ := abelJacobi_mapDomain_eq M H Φ D hΦ c
  have hmapped : Φ.dualMap (abelJacobi (D.pt UpperHalfPlane.I) (divisorOf g hg)) ∈ ΛH M H :=
    dualMap_mem_lattice M H Φ hlat
      (abelJacobi_divisorOf_mem_periodLattice (D.pt UpperHalfPlane.I) g hg)
  rw [← hDv] at hmapped
  have hfun : Φ.dualMap (abelJacobi (D.pt UpperHalfPlane.I)
        (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) =
      (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
        UpperHalfPlane.I τ) + l := by
    ext f
    rw [LinearEquiv.dualMap_apply, LinearMap.add_apply]
    exact hmap f
  rw [hfun] at hmapped
  simpa using (Submodule.sub_mem (p := ΛH M H) hmapped hl)

private theorem isPrincipal_of_mem_lattice [IsFunctionField ℂ (XH M H)]
    (D : Dict M H) (Φ : DictEquiv M H) (hΦ : SegmentCompatible Φ D)
    (hlat : LatticeIdentified M H Φ) (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H) :
    Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) := by
  obtain ⟨l, hl, hmap⟩ := abelJacobi_mapDomain_eq M H Φ D hΦ c
  have hfun : Φ.dualMap (abelJacobi (D.pt UpperHalfPlane.I)
        (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) =
      (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
        UpperHalfPlane.I τ) + l := by
    ext f
    rw [LinearEquiv.dualMap_apply, LinearMap.add_apply]
    exact hmap f
  obtain ⟨u, hu, hu'⟩ := exists_mem_periodLattice_of_mem_lattice M H Φ hlat hΛ
  obtain ⟨q, hq, hq'⟩ := exists_mem_periodLattice_of_mem_lattice M H Φ hlat hl
  have hkey : Φ.dualMap (abelJacobi (D.pt UpperHalfPlane.I)
        (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) = Φ.dualMap (u + q) := by
    rw [hfun, map_add, hu', hq']
  have hAJ : abelJacobi (D.pt UpperHalfPlane.I)
        (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = u + q :=
    Φ.dualMap.injective hkey
  exact isPrincipal_of_mem_periodLattice (D.pt UpperHalfPlane.I) _ hdeg
    (hAJ ▸ (show u + q ∈ periodLattice (XH M H) from add_mem hu hq))

private theorem nonempty_pic0_equiv_of_lattice [IsFunctionField ℂ (XH M H)]
    (Φ : DictEquiv M H) (hlat : LatticeIdentified M H Φ) :
    Nonempty (Pic0 ℂ (XH M H) ≃+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) := by
  obtain ⟨e⟩ := nonempty_pic0_equiv_quotient_periodLattice (F := XH M H)
  have himg : AddSubgroup.map (Φ.dualMap.toAddEquiv : _ →+ _)
        (periodLattice (XH M H)).toAddSubgroup = (ΛH M H).toAddSubgroup := by
    rw [← hlat]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  refine ⟨e.trans ?_⟩
  exact QuotientAddGroup.congr (G' := (periodLattice (XH M H)).toAddSubgroup)
    (H' := (ΛH M H).toAddSubgroup) Φ.dualMap.toAddEquiv himg

/-- **Abel's theorem at `X_H`, forward.** The divisor of a function of `X_H(M)` has a period as its
segment functional. -/
theorem abelJacobi_mem_periodLatticeOf_of_isPrincipal [IsFunctionField ℂ (XH M H)]
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hc : Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H))) :
    (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H := by
  obtain ⟨Φ, hΦ, hlat⟩ := exists_segmentCompatible_dual_map_periodLattice_eq M H D
  exact mem_lattice_of_isPrincipal D Φ hΦ hlat c hc

/-- **Abel's theorem at `X_H`, converse.** A degree-zero divisor of `X_H(M)` whose segment functional is
a period is principal. -/
theorem isPrincipal_of_periodAlongOf_mem_periodLatticeOf [IsFunctionField ℂ (XH M H)]
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
      UpperHalfPlane.I τ) ∈ ΛH M H) :
    Divisor.IsPrincipal (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) := by
  obtain ⟨Φ, hΦ, hlat⟩ := exists_segmentCompatible_dual_map_periodLattice_eq M H D
  exact isPrincipal_of_mem_lattice D Φ hΦ hlat c hdeg hΛ

/-- **Surjectivity at `X_H`.** Every functional on the cusp forms is the segment functional of a
degree-zero divisor, modulo a period. -/
theorem exists_periodAlongOf_sub_mem_periodLatticeOf [IsFunctionField ℂ (XH M H)]
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H)
      (ModularCurve.xHFunctionField M H))
    (u : Module.Dual ℂ (SH M H)) :
    ∃ c : UpperHalfPlane →₀ ℤ,
      Divisor.degree (Finsupp.mapDomain D.pt c : Divisor ℂ (XH M H)) = 0 ∧
      (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H)
        UpperHalfPlane.I τ) - u ∈ ΛH M H := by
  classical
  have hle : (⊤ : AddSubgroup (Module.Dual ℂ (SH M H))) ≤ (periodSum).range := by
    rw [← ModularCurve.addSubgroupClosure_range_periodAlongOf_eq_top (CohCarrier.GammaH M H)]
    refine (AddSubgroup.closure_le (AddMonoidHom.range (periodSum))).mpr ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨Finsupp.single p.2 1 - Finsupp.single p.1 1, ?_⟩
    exact (periodAlongOf_eq_periodSum p.1 p.2).symm
  obtain ⟨c₁, hc₁⟩ := AddMonoidHom.mem_range.mpr (hle (AddSubgroup.mem_top u))
  refine ⟨c₁ + Finsupp.single UpperHalfPlane.I
      (-(Divisor.degree (Finsupp.mapDomain D.pt c₁ : Divisor ℂ (XH M H)))), ?_, ?_⟩
  · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, Divisor.degree_single]
    have hdeg1 : (((D.pt UpperHalfPlane.I).deg : ℕ) : ℤ) = 1 := by
      rw [IsCurveOver.deg_eq_one_of_isAlgClosed (D.pt UpperHalfPlane.I)]
      norm_num
    rw [hdeg1, mul_one]
    ring
  · rw [← periodSum_apply, map_add, periodSum_single, segAt_I, smul_zero, add_zero,
      ← hc₁, sub_self]
    exact Submodule.zero_mem (ΛH M H)

/-- **The modular uniformization.** `Pic⁰(X_H(M))` is the dual of the cusp forms modulo the modular
period lattice. -/
theorem nonempty_pic0_equiv_quotient_periodLatticeOf [IsFunctionField ℂ (XH M H)] :
    Nonempty (Pic0 ℂ (XH M H) ≃+ (Module.Dual ℂ (SH M H) ⧸ ΛH M H)) := by
  obtain ⟨D⟩ := ModularCurve.exists_complexPlaceDictionaryOf (CohCarrier.GammaH M H)
    (CohCarrier.translation_mem_GammaH M H) (ModularCurve.xHFunctionField M H) rfl
  obtain ⟨Φ, -, hlat⟩ := exists_segmentCompatible_dual_map_periodLattice_eq M H D
  exact nonempty_pic0_equiv_of_lattice Φ hlat

private def conjCusp (f : SH M H) : SH M H :=
  CuspForm.ConjInvolution.conjOf (CohCarrier.GammaH M H)
    (fun _γ hγ => CohCarrier.jConjSL_mem_GammaH M H hγ) f

private theorem conjCusp_apply (f : SH M H) (τ : UpperHalfPlane) :
    conjCusp f τ = starRingEnd ℂ (f (UpperHalfPlane.J • τ)) :=
  CuspForm.ConjInvolution.conjOf_apply (CohCarrier.GammaH M H)
    (fun _γ hγ => CohCarrier.jConjSL_mem_GammaH M H hγ) f τ

private theorem conjCusp_involutive (f : SH M H) :
    ∀ τ : UpperHalfPlane, f τ = starRingEnd ℂ (conjCusp f (UpperHalfPlane.J • τ)) := by
  intro τ
  rw [conjCusp_apply, ModularCurve.PlaceDictionaryAction.ConjPlaceTransport.J_smul_J_smul,
    Complex.conj_conj]

private theorem exists_conjDual_mem (u : Module.Dual ℂ (SH M H)) (hu : u ∈ ΛH M H) :
    ∃ v ∈ ΛH M H, ∀ g : SH M H, v g = -starRingEnd ℂ (u (conjCusp g)) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      exact ⟨ModularCurve.periodOf (CohCarrier.GammaH M H) (CohCarrier.jConjGammaH M H γ),
        Submodule.subset_span (Set.mem_range_self _),
        fun g => CohCarrier.EichlerShimuraGammaH.periodOf_jConj M H g (conjCusp g)
          (conjCusp_apply g) γ⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun g => by simp⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨vx, hvx, hx'⟩ := ihx
      obtain ⟨vy, hvy, hy'⟩ := ihy
      refine ⟨vx + vy, Submodule.add_mem _ hvx hvy, fun g => ?_⟩
      rw [LinearMap.add_apply, hx' g, hy' g]
      simp only [LinearMap.add_apply, map_add]
      ring
  | smul a x hx ih =>
      obtain ⟨vx, hvx, hx'⟩ := ih
      refine ⟨a • vx, Submodule.smul_mem _ a hvx, fun g => ?_⟩
      have hInt : starRingEnd ℂ (a : ℂ) = (a : ℂ) := by
        rw [show (a : ℂ) = ((a : ℝ) : ℂ) from by push_cast; ring, Complex.conj_ofReal]
      have e1 : (a • vx) g = (a : ℂ) * vx g := by
        rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ a (vx g), smul_eq_mul]
      have e2 : (a • x) (conjCusp g) = (a : ℂ) * x (conjCusp g) := by
        rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ a (x (conjCusp g)), smul_eq_mul]
      rw [e1, e2, hx' g, map_mul, hInt]
      ring

/-- **Conjugation stability of the modular period lattice.** The transpose of `f ↦ conj ∘ f ∘ J` preserves
`Λ_H`: a period whose conjugate is defined by the `J`-pairing of cusp forms is again a period. -/
theorem mem_periodLatticeOf_of_forall_eq_neg_conj (u u' : Module.Dual ℂ (SH M H))
    (hconj : ∀ f g : SH M H,
      (∀ τ : UpperHalfPlane, g τ = starRingEnd ℂ (f (UpperHalfPlane.J • τ))) →
        u' g = -starRingEnd ℂ (u f))
    (hu : u ∈ ΛH M H) : u' ∈ ΛH M H := by
  obtain ⟨v, hv, hveq⟩ := exists_conjDual_mem u hu
  have huv : u' = v := LinearMap.ext fun g => by
    rw [hconj (conjCusp g) g (conjCusp_involutive g), hveq g]
  rw [huv]
  exact hv

end Criterion

end AbelJacobi
