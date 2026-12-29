/-
# Algebraic weight-two strict eigenvalue bound at a good prime

We prove, using the cell Hermitian pairing on `X_H(M)`, that a nonzero weight-two
`Γ_H(M)`-cusp form with good Hecke eigenvalue `a` at a prime `p ∤ M` satisfies
`‖a‖² < (p + 1)²`.

The proof follows the untwisted `α_p^*ω` / `β_p^*ω` Cauchy--Schwarz argument:
the two degeneracy maps `α_p, β_p : X_H(M) → X_Top(M p)` both have degree `p + 1`,
so the pullbacks have equal norm `(p+1)‖ω‖²`, while the trace--pullback adjunction
identifies `⟨tr_β(α^*ω), ω⟩ = a ‖ω‖²`.  Equality in Cauchy--Schwarz forces
`α^*ω` and `β^*ω` to be proportional, and comparison of `q`-expansion
coefficients then forces all coefficients of `f` to vanish, contradicting `f ≠ 0`.
-/
module

public import FLTForHuman.Modular.Interface.CellPairing
public import FLTForHuman.Modular.Interface.PeriodDictionary
public import FLTForHuman.Modular.Forms.CuspFormHecke
public import FLTForHuman.Modular.Forms.LevelLowering
public import FLTForHuman.Modular.Series.QExpCalculus
public import FLTForHuman.ModularCurve.XH.HeckeDegree
public import FLTForHuman.Hecke.PeriodLatticeStability
public import FLTForHuman.Hecke.WeightTwoNormSqPow

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 100000

noncomputable section

open AlgebraicCurve CongruenceSubgroup ModularForm
open RiemannSurface.CechDolbeaultLocal
open scoped MatrixGroups ModularForm ComplexConjugate

namespace ModularCurve

/-! ## Independence of the cell pairing from the chosen dissection -/

/-- The cell pairing `cellPair` does not depend on the chosen cell dissection. -/
private theorem cellPair_dissection_irrel {F : Type} [Field F] [Algebra ℂ F]
    [IsFunctionField ℂ F] (𝒟₁ 𝒟₂ : CellDissection F)
    (θ₁ θ₂ : FirstKind F) :
    RiemannSurface.cellPair 𝒟₁ θ₁ θ₂ = RiemannSurface.cellPair 𝒟₂ θ₁ θ₂ := by
  classical
  obtain ⟨ℰ, -⟩ := RiemannSurface.exists_chartDiskCover (X := Place ℂ F)
  let ρ : SmoothCoverPartition ℰ :=
    Classical.choice (RiemannSurface.CechDolbeaultLocal.exists_smoothCoverPartition ℰ)
  rw [RiemannSurface.cellPair_eq_intrinsicPair
      (IsFunctionField.exists_transcendental (K := ℂ) (F := F))
      (AlgebraicCurve.chartsRead F) 𝒟₁ ℰ ρ θ₁ θ₂,
    RiemannSurface.cellPair_eq_intrinsicPair
      (IsFunctionField.exists_transcendental (K := ℂ) (F := F))
      (AlgebraicCurve.chartsRead F) 𝒟₂ ℰ ρ θ₁ θ₂]

private theorem xhHermitianPair_eq_cellPair (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (𝒟 : CellDissection (XH M H)) (θ₁ θ₂ : FirstKind (XH M H)) :
    xhHermitianPair M H θ₁ θ₂ = RiemannSurface.cellPair 𝒟 θ₁ θ₂ := by
  unfold xhHermitianPair
  exact cellPair_dissection_irrel _ 𝒟 θ₁ θ₂

/-! ## A cell pairing on the top curve `X_Top(Mp)` -/

noncomputable instance xtopIsFunctionField (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] : IsFunctionField ℂ (XHTop M H (M * p)) :=
  ⟨ModularCurve.exists_transcendental_XHTop M H p⟩

noncomputable def xtopBasePlace (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] : Place ℂ (XHTop M H (M * p)) :=
  Classical.choice (inferInstance : Nonempty (Place ℂ (XHTop M H (M * p))))

noncomputable def xtopCellDissection (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] : CellDissection (XHTop M H (M * p)) := by
  classical
  haveI : IsFunctionField ℂ (XHTop M H (M * p)) :=
    ⟨ModularCurve.exists_transcendental_XHTop M H p⟩
  exact Classical.choose
    (AlgebraicCurve.exists_cellDissection (XHTop M H (M * p))
      (IsFunctionField.exists_transcendental (K := ℂ) (F := XHTop M H (M * p)))
      (AlgebraicCurve.chartsRead (XHTop M H (M * p))) (xtopBasePlace M H p) ∅)

/-- The cell Hermitian pairing on first-kind differentials of `X_Top(Mp)`. -/
noncomputable def xtopHermitianPair (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] :
    FirstKind (XHTop M H (M * p)) → FirstKind (XHTop M H (M * p)) → ℂ :=
  fun θ₁ θ₂ => RiemannSurface.cellPair (xtopCellDissection M H p) θ₁ θ₂

theorem xtopHermitianPair_add_left (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (θ₁ θ₁' θ₂ : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p (θ₁ + θ₁') θ₂ =
      xtopHermitianPair M H p θ₁ θ₂ + xtopHermitianPair M H p θ₁' θ₂ := by
  classical
  haveI : IsFunctionField ℂ (XHTop M H (M * p)) :=
    ⟨ModularCurve.exists_transcendental_XHTop M H p⟩
  exact RiemannSurface.cellPair_add_left
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XHTop M H (M * p)))
    (AlgebraicCurve.chartsRead (XHTop M H (M * p))) (xtopCellDissection M H p) θ₁ θ₁' θ₂

theorem xtopHermitianPair_smul_left (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (c : ℂ) (θ₁ θ₂ : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p (c • θ₁) θ₂ = c * xtopHermitianPair M H p θ₁ θ₂ := by
  classical
  haveI : IsFunctionField ℂ (XHTop M H (M * p)) :=
    ⟨ModularCurve.exists_transcendental_XHTop M H p⟩
  exact RiemannSurface.cellPair_smul_left
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XHTop M H (M * p)))
    (AlgebraicCurve.chartsRead (XHTop M H (M * p))) (xtopCellDissection M H p) c θ₁ θ₂

theorem xtopHermitianPair_conj_symm (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (θ₁ θ₂ : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p θ₂ θ₁ = conj (xtopHermitianPair M H p θ₁ θ₂) := by
  classical
  haveI : IsFunctionField ℂ (XHTop M H (M * p)) :=
    ⟨ModularCurve.exists_transcendental_XHTop M H p⟩
  exact RiemannSurface.cellPair_conj_symm (xtopCellDissection M H p) θ₁ θ₂

theorem xtopHermitianPair_self_nonneg (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (θ : FirstKind (XHTop M H (M * p))) :
    0 ≤ (xtopHermitianPair M H p θ θ).re ∧ (xtopHermitianPair M H p θ θ).im = 0 := by
  exact RiemannSurface.cellPair_self_nonneg (xtopCellDissection M H p) θ

theorem xtopHermitianPair_eq_zero_of_self_eq_zero (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (p : ℕ) [NeZero p]
    (θ : FirstKind (XHTop M H (M * p)))
    (hzero : xtopHermitianPair M H p θ θ = 0) : θ = 0 := by
  classical
  haveI : IsFunctionField ℂ (XHTop M H (M * p)) :=
    ⟨ModularCurve.exists_transcendental_XHTop M H p⟩
  exact RiemannSurface.eq_zero_of_cellPair_self_eq_zero
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XHTop M H (M * p)))
    (AlgebraicCurve.chartsRead (XHTop M H (M * p))) (xtopCellDissection M H p) θ hzero

/-! ## Additivity and conjugate-linearity in the second variable -/

theorem xtopHermitianPair_add_right (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (θ θ₁ θ₂ : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p θ (θ₁ + θ₂) =
      xtopHermitianPair M H p θ θ₁ + xtopHermitianPair M H p θ θ₂ := by
  have h1 := xtopHermitianPair_conj_symm M H p (θ₁ + θ₂) θ
  rw [xtopHermitianPair_add_left, map_add] at h1
  rw [h1]
  congr 1
  · rw [xtopHermitianPair_conj_symm M H p θ θ₁]; simp
  · rw [xtopHermitianPair_conj_symm M H p θ θ₂]; simp

theorem xtopHermitianPair_smul_right (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (c : ℂ) (θ θ' : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p θ (c • θ') = conj c * xtopHermitianPair M H p θ θ' := by
  calc
    xtopHermitianPair M H p θ (c • θ')
        = conj (xtopHermitianPair M H p (c • θ') θ) := by
          have h := congrArg conj (xtopHermitianPair_conj_symm M H p θ (c • θ'))
          simpa using h.symm
    _ = conj (c * xtopHermitianPair M H p θ' θ) := by
          rw [xtopHermitianPair_smul_left]
    _ = conj c * xtopHermitianPair M H p θ θ' := by
          rw [map_mul, xtopHermitianPair_conj_symm M H p θ θ']
          simp

theorem xtopHermitianPair_sub_left (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (u v w : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p (u - v) w =
      xtopHermitianPair M H p u w - xtopHermitianPair M H p v w := by
  rw [sub_eq_add_neg, xtopHermitianPair_add_left]
  have hneg : xtopHermitianPair M H p (-v) w = -xtopHermitianPair M H p v w := by
    rw [show (-v : FirstKind (XHTop M H (M * p))) = (-1 : ℂ) • v by simp]
    rw [xtopHermitianPair_smul_left]; ring
  rw [hneg]; rw [sub_eq_add_neg]

theorem xtopHermitianPair_sub_right (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (w u v : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p w (u - v) =
      xtopHermitianPair M H p w u - xtopHermitianPair M H p w v := by
  rw [sub_eq_add_neg, xtopHermitianPair_add_right]
  have hneg : xtopHermitianPair M H p w (-v) = -xtopHermitianPair M H p w v := by
    rw [show (-v : FirstKind (XHTop M H (M * p))) = (-1 : ℂ) • v by simp]
    rw [xtopHermitianPair_smul_right]; simp
  rw [hneg]; rw [sub_eq_add_neg]

/-! ## Cauchy--Schwarz and its equality case on `X_Top(Mp)` -/

private theorem xtopPair_self_ofReal (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (u : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p u u =
      (((xtopHermitianPair M H p u u).re : ℝ) : ℂ) ∧
      0 ≤ (xtopHermitianPair M H p u u).re := by
  obtain ⟨hnn, him⟩ := xtopHermitianPair_self_nonneg M H p u
  refine ⟨?_, hnn⟩
  apply Complex.ext <;> simp [him]

private theorem xtopHermitianPair_zero_left (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (θ : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p 0 θ = 0 := by
  have h := xtopHermitianPair_smul_left M H p 0 (0 : FirstKind (XHTop M H (M * p))) θ
  simpa using h

private theorem xtopPair_zero_right (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (u : FirstKind (XHTop M H (M * p))) :
    xtopHermitianPair M H p u 0 = 0 := by
  have h := xtopHermitianPair_smul_right M H p 0 u 0
  simpa using h

theorem xtopHermitianPair_cauchy_schwarz (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (u v : FirstKind (XHTop M H (M * p))) :
    ‖xtopHermitianPair M H p u v‖ ^ 2 ≤
      (xtopHermitianPair M H p u u).re * (xtopHermitianPair M H p v v).re := by
  obtain ⟨hvre, hvnn⟩ := xtopPair_self_ofReal M H p v
  obtain ⟨hure, hunn⟩ := xtopPair_self_ofReal M H p u
  set Pv : ℝ := (xtopHermitianPair M H p v v).re with hPv
  by_cases hP : Pv = 0
  · have hv0 : v = 0 := xtopHermitianPair_eq_zero_of_self_eq_zero M H p v (by rw [hvre, hP]; simp)
    rw [hv0, xtopPair_zero_right, norm_zero, hP]
    simp
  · have hPpos : 0 < Pv := lt_of_le_of_ne hvnn (Ne.symm hP)
    set z : ℂ := xtopHermitianPair M H p u v with hz
    set t : ℂ := z / (Pv : ℂ) with ht
    have hPc : (Pv : ℂ) ≠ 0 := by exact_mod_cast hP
    have hzv : xtopHermitianPair M H p v u = conj z :=
      xtopHermitianPair_conj_symm M H p u v
    have hexp : xtopHermitianPair M H p (u - t • v) (u - t • v) =
        xtopHermitianPair M H p u u - z * conj z / (Pv : ℂ) := by
      rw [xtopHermitianPair_sub_left, xtopHermitianPair_sub_right,
        xtopHermitianPair_sub_right, xtopHermitianPair_smul_right,
        xtopHermitianPair_smul_left, xtopHermitianPair_smul_left,
        xtopHermitianPair_smul_right, hz, hzv, hvre, ht,
        map_div₀, Complex.conj_ofReal]
      field_simp
      ring
    have hnn := (xtopPair_self_ofReal M H p (u - t • v)).2
    have hdivre : ((z * conj z / (Pv : ℂ))).re = ‖z‖ ^ 2 / Pv := by
      have hval : z * conj z / (Pv : ℂ) = ((‖z‖ ^ 2 / Pv : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      rw [hval, Complex.ofReal_re]
    have hre : (xtopHermitianPair M H p (u - t • v) (u - t • v)).re =
        (xtopHermitianPair M H p u u).re - ‖z‖ ^ 2 / Pv := by
      rw [hexp, Complex.sub_re, hdivre]
    have h1 : ‖z‖ ^ 2 / Pv ≤ (xtopHermitianPair M H p u u).re := by
      have h2 : 0 ≤ (xtopHermitianPair M H p u u).re - ‖z‖ ^ 2 / Pv := by
        rw [← hre]; exact hnn
      linarith
    exact (div_le_iff₀ hPpos).mp h1

/-- Equality in Cauchy--Schwarz for a nonzero first argument forces proportionality. -/
theorem xtopHermitianPair_eq_implies_smul (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p] (u v : FirstKind (XHTop M H (M * p))) (hu : u ≠ 0)
    (heq : ‖xtopHermitianPair M H p u v‖ ^ 2 =
      (xtopHermitianPair M H p u u).re * (xtopHermitianPair M H p v v).re) :
    ∃ c : ℂ, v = c • u := by
  obtain ⟨hure, hunn⟩ := xtopPair_self_ofReal M H p u
  have hP : (xtopHermitianPair M H p u u).re ≠ 0 := by
    intro h0
    apply hu
    apply xtopHermitianPair_eq_zero_of_self_eq_zero M H p u
    rw [hure, h0]; simp
  have hPpos : 0 < (xtopHermitianPair M H p u u).re := lt_of_le_of_ne hunn (Ne.symm hP)
  set P : ℝ := (xtopHermitianPair M H p u u).re with hPdef
  set z : ℂ := xtopHermitianPair M H p v u with hz
  set t : ℂ := z / (P : ℂ) with ht
  have hzuv : xtopHermitianPair M H p u v = conj z :=
    xtopHermitianPair_conj_symm M H p v u
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  have hexp : xtopHermitianPair M H p (v - t • u) (v - t • u) =
      xtopHermitianPair M H p v v - z * conj z / (P : ℂ) := by
    rw [xtopHermitianPair_sub_left, xtopHermitianPair_sub_right,
      xtopHermitianPair_sub_right, xtopHermitianPair_smul_right,
      xtopHermitianPair_smul_left, xtopHermitianPair_smul_left,
      xtopHermitianPair_smul_right, hzuv, hure, ← hz, ht,
      map_div₀, Complex.conj_ofReal]
    field_simp
    ring
  have hzero : xtopHermitianPair M H p (v - t • u) (v - t • u) = 0 := by
    have heq' : ‖z‖ ^ 2 = P * (xtopHermitianPair M H p v v).re := by
      have h := heq
      rw [hzuv, Complex.norm_conj] at h
      exact h
    have h1 : (xtopHermitianPair M H p v v).re = ‖z‖ ^ 2 / P := by
      rw [heq']
      field_simp
    have hvval : xtopHermitianPair M H p v v = ((‖z‖ ^ 2 / P : ℝ) : ℂ) := by
      obtain ⟨hvr, -⟩ := xtopPair_self_ofReal M H p v
      rw [hvr, h1]
    have hzz : z * conj z / (P : ℂ) = ((‖z‖ ^ 2 / P : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [hexp, hvval, hzz, sub_self]
  have hvu : v - t • u = 0 := xtopHermitianPair_eq_zero_of_self_eq_zero M H p _ hzero
  refine ⟨t, ?_⟩
  exact sub_eq_zero.mp hvu

/-! ## Pullback and trace adjunction on the top curve -/

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

private theorem diffQExp_pullback_alpha (p : ℕ) [NeZero p]
    (_hp : p.Prime) (_hpM : ¬ p ∣ M) (xi : Ω[XH M H⁄ℂ]) :
    diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * p)))
      (Differential.pullbackAlong (ModularCurve.heckeAlphaHBar ℂ M H p) xi) =
      diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) xi := by
  have h := ModularCurve.diffQExp_pullbackAlong
    (laurentBaseChange ℂ (xHFunctionField M H))
    (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * p)))
    (ModularCurve.heckeAlphaHBar ℂ M H p) (RingHom.id (LaurentSeries ℂ)) (1 : ℂ)
    (fun x => by
      change (ModularCurve.heckeAlphaHBar ℂ M H p x : LaurentSeries ℂ) =
        (x : LaurentSeries ℂ)
      exact ModularCurve.coe_heckeAlphaHBar (L := ℂ) M H p x)
    (fun y => by rw [RingHom.id_apply]; simp) xi
  simpa using h

private theorem diffQExp_pullback_beta (p : ℕ) [NeZero p]
    (hp : p.Prime) (hpM : ¬ p ∣ M) (xi : Ω[XH M H⁄ℂ]) :
    diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * p)))
      (Differential.pullbackAlong (ModularCurve.heckeBetaHBar ℂ M H p) xi) =
      HahnSeries.C (p : ℂ) *
        qExpand ℂ p (diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) xi) := by
  let w := ModularCurve.heckeLevelWitness_standard M H p hp hpM
  have h := ModularCurve.diffQExp_pullbackAlong
    (laurentBaseChange ℂ (xHFunctionField M H))
    (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * p)))
    (ModularCurve.heckeBetaHBar ℂ M H p) (qExpand ℂ p) (p : ℂ)
    (fun x => by
      change (ModularCurve.heckeBetaHBar ℂ M H p x : LaurentSeries ℂ) =
        qExpand ℂ p (x : LaurentSeries ℂ)
      exact w.beta_coe x)
    (fun y => qEuler_qExpand p y) xi
  exact h

/-! ## Auxiliary dissection on the bottom curve -/

private noncomputable def xhAuxBasePlace (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Place ℂ (XH M H) :=
  Classical.choice (inferInstance : Nonempty (Place ℂ (XH M H)))

private noncomputable def xhAuxDissection (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    CellDissection (XH M H) := by
  classical
  exact Classical.choose
    (AlgebraicCurve.exists_cellDissection (XH M H)
      (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H))
      (AlgebraicCurve.chartsRead (XH M H)) (xhAuxBasePlace M H) ∅)

/-! ## Pullback and trace on first-kind differentials -/

private noncomputable def xtopPullback (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p]
    (φ : XH M H →ₐ[ℂ] XHTop M H (M * p))
    (hint : φ.toRingHom.IsIntegral) (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (θ : FirstKind (XH M H)) : FirstKind (XHTop M H (M * p)) :=
  ⟨Differential.pullbackAlong φ (θ : Ω[XH M H⁄ℂ]),
    Differential.CorrespondenceRegular.pullbackAlong_mem φ hint hfin
      (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H)) θ.2⟩

private noncomputable def xtopTrace (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p]
    (φ : XH M H →ₐ[ℂ] XHTop M H (M * p))
    (hint : φ.toRingHom.IsIntegral)
    (v : FirstKind (XHTop M H (M * p))) : FirstKind (XH M H) :=
  ⟨Differential.traceAlong φ (v : Ω[XHTop M H (M * p)⁄ℂ]),
    Differential.CorrespondenceRegular.traceAlong_mem φ hint
      (IsFunctionField.exists_transcendental (K := ℂ) (F := XHTop M H (M * p))) v.2⟩

private theorem xtopHermitianPair_pullback (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p]
    (φ : XH M H →ₐ[ℂ] XHTop M H (M * p))
    (hint : φ.toRingHom.IsIntegral) (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    (θ₁ θ₂ : FirstKind (XH M H)) :
    xtopHermitianPair M H p (xtopPullback M H p φ hint hfin θ₁)
        (xtopPullback M H p φ hint hfin θ₂) =
      (AlgebraicCurve.finrankAlong ℂ φ : ℂ) * xhHermitianPair M H θ₁ θ₂ := by
  classical
  let 𝒟b : CellDissection (XH M H) := xhAuxDissection M H
  have h := RiemannSurface.cellPair_pullbackAlong
    (F := XH M H) (F' := XHTop M H (M * p))
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H))
    (AlgebraicCurve.chartsRead (XH M H))
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XHTop M H (M * p)))
    (AlgebraicCurve.chartsRead (XHTop M H (M * p)))
    φ hint hfin hsep 𝒟b (xtopCellDissection M H p) θ₁ θ₂
  change xtopHermitianPair M H p (xtopPullback M H p φ hint hfin θ₁)
      (xtopPullback M H p φ hint hfin θ₂) =
    (AlgebraicCurve.finrankAlong ℂ φ : ℂ) * RiemannSurface.cellPair 𝒟b θ₁ θ₂ at h
  rw [h, ← xhHermitianPair_eq_cellPair M H 𝒟b θ₁ θ₂]

private theorem xtopHermitianPair_trace_left (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [NeZero p]
    (φ : XH M H →ₐ[ℂ] XHTop M H (M * p))
    (hint : φ.toRingHom.IsIntegral) (hfin : AlgebraicCurve.FiniteAlong ℂ φ)
    (hsep : AlgebraicCurve.SeparableAlong ℂ φ)
    (v : FirstKind (XHTop M H (M * p))) (θ : FirstKind (XH M H)) :
    xhHermitianPair M H (xtopTrace M H p φ hint v) θ =
      xtopHermitianPair M H p v (xtopPullback M H p φ hint hfin θ) := by
  classical
  let 𝒟b : CellDissection (XH M H) := xhAuxDissection M H
  have h := RiemannSurface.cellPair_traceAlong_left
    (F := XH M H) (F' := XHTop M H (M * p))
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XH M H))
    (AlgebraicCurve.chartsRead (XH M H))
    (IsFunctionField.exists_transcendental (K := ℂ) (F := XHTop M H (M * p)))
    (AlgebraicCurve.chartsRead (XHTop M H (M * p)))
    φ hint hfin hsep 𝒟b (xtopCellDissection M H p) v θ
  change RiemannSurface.cellPair 𝒟b (xtopTrace M H p φ hint v) θ =
    xtopHermitianPair M H p v (xtopPullback M H p φ hint hfin θ) at h
  rw [← xhHermitianPair_eq_cellPair M H 𝒟b] at h
  exact h

/-! ## The strict weight-two eigenvalue bound -/

private lemma weightTwo_periodNorm_ne_zero :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 := by
  refine inv_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) Complex.I_ne_zero)
  · norm_num
  · exact_mod_cast Real.pi_ne_zero

/-- **Algebraic strict weight-two eigenvalue bound at a good prime.**  If `f` is a
nonzero weight-two cusp form on `Γ_H(M)` whose `T_p` eigenvalue is `a`, with
`p ∤ M` prime, then `‖a‖² < (p + 1)²`. -/
theorem weightTwo_norm_sq_lt_of_heckeTLinH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (f : SH M H) (hf0 : f ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (a : ℂ)
    (ha : CuspForm.heckeTLinH (H := H) 2 hp hpM f = a • f) :
    ‖a‖ ^ 2 < ((p : ℝ) + 1) ^ 2 := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  let α : XH M H →ₐ[ℂ] XHTop M H (M * p) := ModularCurve.heckeAlphaHBar ℂ M H p
  let β : XH M H →ₐ[ℂ] XHTop M H (M * p) := ModularCurve.heckeBetaHBar ℂ M H p
  let w := ModularCurve.heckeLevelWitness_standard M H p hp hpM
  obtain ⟨h0, hαint, hβint, hP, hfinα, hFI, hN⟩ :=
    ModularCurve.heckeInputsHAlong ℂ M H p
  have hαint' : α.toRingHom.IsIntegral := hαint
  have hβint' : β.toRingHom.IsIntegral := w.beta_integral
  have hfinα' : AlgebraicCurve.FiniteAlong ℂ α := hfinα
  have hfinβ' : AlgebraicCurve.FiniteAlong ℂ β := w.beta_finite
  have hβsep : AlgebraicCurve.SeparableAlong ℂ β := w.beta_separable
  haveI htopChar : CharZero (XHTop M H (M * p)) :=
    charZero_of_injective_algebraMap
      (algebraMap ℂ (XHTop M H (M * p))).injective
  have hαsep : AlgebraicCurve.SeparableAlong ℂ α :=
    AlgebraicCurve.separableAlong_of_charZero α hαint'
  let ω : FirstKind (XH M H) := ModularCurve.periodNormalizedEquiv M H f
  have hω0 : ω ≠ 0 := by
    intro h
    have h' : ModularCurve.periodNormalizedEquiv M H f = 0 := h
    exact hf0 ((ModularCurve.periodNormalizedEquiv M H).injective
      (by rw [h', map_zero]))
  let P : ℂ := ModularCurve.xhHermitianPair M H ω ω
  have hP0 : P ≠ 0 := by
    intro h
    exact hω0 (ModularCurve.xhHermitianPair_eq_zero_of_self_eq_zero M H ω h)
  obtain ⟨hPnn, hPim⟩ := ModularCurve.xhHermitianPair_self_nonneg M H ω
  have hPval : P = ((P.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · exact hPim
  have hPre0 : P.re ≠ 0 := by
    intro h0
    apply hP0
    rw [hPval, h0]
    simp
  have hPre : 0 < P.re := lt_of_le_of_ne hPnn (Ne.symm hPre0)
  have hPnorm : ‖P‖ = P.re := by
    rw [hPval, Complex.norm_real, Real.norm_of_nonneg hPre.le, Complex.ofReal_re]
  have hTω : ModularCurve.Hecke.heckeCorrespondenceFirstKind M H p ω = a • ω := by
    rw [← ModularCurve.Hecke.diffEquiv_hecke_comm M H hp hpM f, ha, map_smul]
  let u : FirstKind (XHTop M H (M * p)) :=
    xtopPullback M H p α hαint' hfinα' ω
  let v : FirstKind (XHTop M H (M * p)) :=
    xtopPullback M H p β hβint' hfinβ' ω
  have hdegα : AlgebraicCurve.finrankAlong ℂ α = p + 1 :=
    ModularCurve.finrankAlong_heckeAlphaHBar ℂ M H (ℓ := p) hpM
  have hdegβ : AlgebraicCurve.finrankAlong ℂ β = p + 1 := by
    have h := ModularCurve.finrankAlong_heckeBetaHBar ℂ M H p
    dsimp [β]
    rw [h, ite_eq_right hpM]
  have hxu : xtopHermitianPair M H p u u = ((p : ℂ) + 1) * P := by
    dsimp [u, P, ω]
    rw [xtopHermitianPair_pullback M H p α hαint' hfinα' hαsep, hdegα]
    push_cast
    ring
  have hxv : xtopHermitianPair M H p v v = ((p : ℂ) + 1) * P := by
    dsimp [v, P, ω]
    rw [xtopHermitianPair_pullback M H p β hβint' hfinβ' hβsep, hdegβ]
    push_cast
    ring
  have htr : xtopTrace M H p β hβint' u =
      ModularCurve.Hecke.heckeCorrespondenceFirstKind M H p ω := by
    apply Subtype.ext
    change Differential.traceAlong β
        (Differential.pullbackAlong α (ω : Ω[XH M H⁄ℂ])) =
      Differential.traceAlong β
        (Differential.pullbackAlong α (ω : Ω[XH M H⁄ℂ]))
    rfl
  have hxuv : xtopHermitianPair M H p u v = a * P := by
    have hadj := xtopHermitianPair_trace_left M H p β hβint' hfinβ' hβsep u ω
    have hR : xtopPullback M H p β hβint' hfinβ' ω = v := rfl
    rw [hR] at hadj
    rw [← hadj, htr, hTω, ModularCurve.xhHermitianPair_smul_left]
  have hpu : ((p : ℂ) + 1) * P ≠ 0 := by
    refine mul_ne_zero ?_ hP0
    have hp1 : ((p : ℂ) + 1) = ((p + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hp1]
    exact_mod_cast Nat.succ_ne_zero p
  have hu0 : u ≠ 0 := by
    intro h
    have hzero := xtopHermitianPair_zero_left M H p (0 : FirstKind (XHTop M H (M * p)))
    have h0u : xtopHermitianPair M H p u u = 0 := by
      rw [h]
      exact hzero
    rw [hxu] at h0u
    exact hpu h0u
  have hv0 : v ≠ 0 := by
    intro h
    have hzero := xtopHermitianPair_zero_left M H p (0 : FirstKind (XHTop M H (M * p)))
    have h0v : xtopHermitianPair M H p v v = 0 := by
      rw [h]
      exact hzero
    rw [hxv] at h0v
    exact hpu h0v
  have hre_eval : (((p : ℂ) + 1) * P).re = ((p : ℝ) + 1) * P.re := by
    have hp1 : ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hPval, hp1, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp
  have hLHSnorm : ‖a * P‖ ^ 2 = ‖a‖ ^ 2 * P.re ^ 2 := by
    rw [norm_mul, hPnorm, mul_pow]
  have hcs := xtopHermitianPair_cauchy_schwarz M H p u v
  rw [hxuv, hxu, hxv] at hcs
  have hcs' : ‖a * P‖ ^ 2 ≤ (((p : ℝ) + 1) * P.re) ^ 2 := by
    rw [hre_eval] at hcs
    simpa [sq] using hcs
  have hle : ‖a‖ ^ 2 ≤ ((p : ℝ) + 1) ^ 2 := by
    rw [hLHSnorm, mul_pow] at hcs'
    have hP2 : 0 < P.re ^ 2 := pow_pos hPre 2
    exact le_of_mul_le_mul_right hcs' hP2
  by_contra hnot
  have heqA : ‖a‖ ^ 2 = ((p : ℝ) + 1) ^ 2 := le_antisymm hle (le_of_not_gt hnot)
  have hcs_eq : ‖xtopHermitianPair M H p u v‖ ^ 2 =
      (xtopHermitianPair M H p u u).re * (xtopHermitianPair M H p v v).re := by
    rw [hxuv, hxu, hxv, hre_eval, hLHSnorm, heqA]
    ring
  obtain ⟨c, hvc⟩ := xtopHermitianPair_eq_implies_smul M H p u v hu0 hcs_eq
  have hc0 : c ≠ 0 := by
    intro hc
    apply hv0
    rw [hvc, hc, zero_smul]
  -- Compare `q`-expansion coefficients of the two pullbacks.
  let A0 : LaurentSeries ℂ :=
    diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (ω : Ω[XH M H⁄ℂ])
  have hA0_coeff : ∀ (m : ℕ),
      A0.coeff (m : ℤ) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) m := by
    intro m
    dsimp [A0, ω]
    rw [ModularCurve.coeff_diffQExp_periodNormalizedEquiv M H f (m : ℤ)]
    have hm : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
    rw [ite_eq_left hm, Int.toNat_natCast]
  have hvdiff : diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * p)))
      (v : Ω[XHTop M H (M * p)⁄ℂ]) =
      (algebraMap ℂ (LaurentSeries ℂ) c) *
        diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * p)))
          (u : Ω[XHTop M H (M * p)⁄ℂ]) := by
    have hcoe := congrArg (fun θ : FirstKind (XHTop M H (M * p)) =>
      diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * p)))
        (θ : Ω[XHTop M H (M * p)⁄ℂ])) hvc
    rw [show ((c • u : FirstKind (XHTop M H (M * p))) : Ω[XHTop M H (M * p)⁄ℂ]) =
        (algebraMap ℂ (XHTop M H (M * p)) c) • (u : Ω[XHTop M H (M * p)⁄ℂ]) from rfl] at hcoe
    rw [diffQExp_smul] at hcoe
    exact hcoe
  have hudiff : diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * p)))
      (u : Ω[XHTop M H (M * p)⁄ℂ]) = A0 := by
    dsimp [u, A0, ω]
    exact diffQExp_pullback_alpha p hp hpM (ω : Ω[XH M H⁄ℂ])
  have hvcoeff_diff : diffQExp (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * p)))
      (v : Ω[XHTop M H (M * p)⁄ℂ]) =
      HahnSeries.C (p : ℂ) * qExpand ℂ p A0 := by
    dsimp [v, A0, ω]
    exact diffQExp_pullback_beta p hp hpM (ω : Ω[XH M H⁄ℂ])
  have hqcoeff : ∀ n : ℤ, (qExpand ℂ p A0).coeff n =
      if (p : ℤ) ∣ n then A0.coeff (n / p) else 0 := by
    intro n
    by_cases hd : (p : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hd
      rw [qExpand_coeff_mul p A0 k, ite_eq_left ⟨k, rfl⟩]
      have hpk : ((p : ℤ) * k) / (p : ℤ) = k := by
        exact Int.mul_ediv_cancel_left k (by exact_mod_cast hp.ne_zero)
      rw [hpk]
    · rw [qExpand_coeff_of_not_dvd p A0 hd, ite_eq_right hd]
  have hcoeff_eq : ∀ n : ℤ,
      (p : ℂ) * (if (p : ℤ) ∣ n then A0.coeff (n / p) else 0) =
        c * A0.coeff n := by
    intro n
    have h := congrArg (fun s : LaurentSeries ℂ => s.coeff n) hvdiff
    rw [hvcoeff_diff, hudiff] at h
    have hC : (algebraMap ℂ (LaurentSeries ℂ) c) = HahnSeries.C c := by
      rw [ModularCurve.algebraMap_laurentSeries_eq_single]
      rfl
    rw [hC] at h
    simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, hqcoeff n] at h
    exact h
  have hPnorm0 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 := weightTwo_periodNorm_ne_zero
  have hrec : ∀ m : ℕ,
      ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (p * m) =
        ((p : ℂ) / c) * ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) m := by
    intro m
    have h := hcoeff_eq ((p * m : ℕ) : ℤ)
    have hdiv : ((p * m : ℕ) : ℤ) / (p : ℤ) = (m : ℤ) := by
      push_cast
      exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)
    have hdvd : (p : ℤ) ∣ ((p * m : ℕ) : ℤ) := by
      push_cast
      exact ⟨m, rfl⟩
    rw [ite_eq_left hdvd, hdiv, hA0_coeff m, hA0_coeff (p * m)] at h
    -- cancel period norm
    have h' : (p : ℂ) * ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) m =
        c * ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (p * m) := by
      have := congrArg (fun z : ℂ => z * (2 * (Real.pi : ℂ) * Complex.I)) h
      -- easier use mul_right_cancel₀ hPnorm0
      exact mul_right_cancel₀ hPnorm0 (by linear_combination h)
    field_simp [hc0]
    rw [h']
    ring
  have hnotdvd : ∀ n : ℕ, ¬ p ∣ n →
      ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n = 0 := by
    intro n hn
    have h := hcoeff_eq (n : ℤ)
    have hnd : ¬ (p : ℤ) ∣ (n : ℤ) := by
      intro hd
      exact hn (by exact_mod_cast hd)
    rw [ite_eq_right hnd, mul_zero, hA0_coeff n] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hc0)).resolve_left hPnorm0
  have hzero_all : ∀ n : ℕ,
      ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        have hΓ : (1 : ℝ) ∈
            ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
              Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
          CuspForm.one_mem_strictPeriods_GammaH_levelLowering M H
        change (UpperHalfPlane.qExpansion 1 (⇑f : UpperHalfPlane → ℂ)).coeff 0 = 0
        exact CuspFormClass.qExpansion_coeff_zero (f := f) one_pos hΓ
      · by_cases hpdvd : p ∣ n
        · obtain ⟨m, hm⟩ := hpdvd
          have hm0 : m ≠ 0 := by
            intro hm0
            rw [hm0, mul_zero] at hm
            exact hn0 hm
          have hmlt : m < n := by
            rw [hm]
            exact lt_mul_left (Nat.pos_of_ne_zero hm0) hp.one_lt
          rw [hm, hrec m, ih m hmlt, mul_zero]
        · exact hnotdvd n hpdvd
  have hA0zero : A0 = 0 := by
    ext n
    by_cases hn : 0 ≤ n
    · rw [ModularCurve.coeff_diffQExp_periodNormalizedEquiv M H f n, ite_eq_left hn]
      rw [hzero_all n.toNat]
      simp
    · rw [ModularCurve.coeff_diffQExp_periodNormalizedEquiv M H f n, ite_eq_right hn]
      simp
  have hωzero : ω = 0 := by
    apply ModularCurve.diffQExp_injective M H
    change diffQExp (laurentBaseChange ℂ (xHFunctionField M H)) (ω : Ω[XH M H⁄ℂ]) = 0
    exact hA0zero
  apply hf0
  exact (ModularCurve.periodNormalizedEquiv M H).injective
    (by simpa only [map_zero] using hωzero)

end ModularCurve

namespace CuspForm

private lemma weightTwo_qCoeff_smul_SH (N : ℕ) [NeZero N] (c : ℂ)
    (f : ModularCurve.SH N ⊥) (n : ℕ) :
    ModularFormClass.qCoeff (⇑(c • f) : UpperHalfPlane → ℂ) n =
      c * ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) n := by
  simpa [FunLike.coe_smul] using
    ModularFormClass.qCoeff_const_smul'
      (CuspForm.one_mem_strictPeriods_GammaH_levelLowering N ⊥) f c n

/-- **Weight-two strict eigenvalue bound in the `Γ₁` `q`-coefficient form.**  A
nonzero weight-two `Γ₁(M)`-cusp form with nebentypus `ε` and good-prime `T_p`
eigenvalue `a` (`p ∤ M`) satisfies `‖a‖² < (p + 1)²`. -/
theorem weightTwo_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen
    (M : ℕ) [NeZero M] (ε : DirichletCharacter ℂ M)
    (g : CuspForm (CongruenceSubgroup.Gamma1 M) 2)
    (hg0 : g ≠ 0) (hg : CuspForm.HasNebentypus ε g)
    {p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (a : ℂ)
    (ha : ∀ n : ℕ, ModularFormClass.qCoeff g (p * n) +
      ε (p : ZMod M) * (p : ℂ) ^ ((2 : ℤ) - 1) *
        (if p ∣ n then ModularFormClass.qCoeff g (n / p) else 0) =
      a * ModularFormClass.qCoeff g n) :
    ‖a‖ ^ 2 < ((p : ℝ) + 1) ^ 2 := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let f : ModularCurve.SH M ⊥ := ModularCurve.FullLevel.cuspBotOfGamma1 M g
  have hfcoe : (⇑f : UpperHalfPlane → ℂ) = ⇑g :=
    ModularCurve.FullLevel.coe_cuspBotOfGamma1 M g
  have hf0 : f ≠ 0 := by
    intro h0
    apply hg0
    apply DFunLike.ext'
    rw [← hfcoe, h0]
    rfl
  have hfD : ∀ d : (ZMod M)ˣ,
      CuspForm.diamondLinH (H := ⊥) 2 d f = ε (d : ZMod M) • f := by
    intro d
    obtain ⟨σ, hσ⟩ := CohCarrier.gamma0Units_surjective M d
    apply DFunLike.ext'
    rw [CuspForm.coe_diamondLinH_eq_slash 2 (CuspForm.stableD M ⊥ 2) d σ hσ f,
      FunLike.coe_smul, hfcoe]
    have hdd : ModularForm.Level.dd (N := M) (σ : SL(2, ℤ)) = (d : ZMod M) := by
      rw [show ModularForm.Level.dd (N := M) (σ : SL(2, ℤ)) =
          (CongruenceSubgroup.Gamma0Map M σ) from rfl]
      have hval := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hσ
      simpa [CohCarrier.val_gamma0Units] using hval
    rw [← hdd]
    exact (CuspForm.hasNebentypus_iff ε g).mp hg (σ : SL(2, ℤ)) σ.2
  have hfT : CuspForm.heckeTLinH (H := ⊥) 2 hp hpM f = a • f := by
    apply ModularFormClass.eq_of_forall_qCoeff_eq
      (f := CuspForm.heckeTLinH (H := ⊥) 2 hp hpM f)
      (g := a • f)
      (CuspForm.one_mem_strictPeriods_GammaH_levelLowering M ⊥)
    intro n
    rw [weightTwo_qCoeff_smul_SH M a f n]
    rw [ModularCurve.Hecke.qCoeff_heckeTLinH M ⊥ hp hpM f n]
    have hdiam : ModularFormClass.qCoeff
        (⇑(CuspForm.diamondLinH (H := ⊥) 2
          (CohCarrier.unitOfPrimeNotDvd hp hpM) f) : UpperHalfPlane → ℂ) (n / p) =
        ε (CohCarrier.unitOfPrimeNotDvd hp hpM : ZMod M) *
          ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) (n / p) := by
      have h := congrArg (fun h : ModularCurve.SH M ⊥ =>
        ModularFormClass.qCoeff (⇑h : UpperHalfPlane → ℂ) (n / p))
        (hfD (CohCarrier.unitOfPrimeNotDvd hp hpM))
      rw [weightTwo_qCoeff_smul_SH M _ f (n / p)] at h
      exact h
    rw [hdiam]
    have hcoeq : ∀ m : ℕ, ModularFormClass.qCoeff (⇑f : UpperHalfPlane → ℂ) m =
        ModularFormClass.qCoeff g m := by
      intro m
      rw [hfcoe]
    have hunit : (CohCarrier.unitOfPrimeNotDvd hp hpM : ZMod M) = (p : ZMod M) := by
      rw [CohCarrier.unitOfPrimeNotDvd, ZMod.coe_unitOfCoprime]
    simp only [hcoeq, hunit]
    rw [show n * p = p * n by rw [mul_comm]]
    have hrhs : (p : ℂ) *
        (if p ∣ n then ε (p : ZMod M) * ModularFormClass.qCoeff g (n / p) else 0) =
        ε (p : ZMod M) * (p : ℂ) *
          (if p ∣ n then ModularFormClass.qCoeff g (n / p) else 0) := by
      split_ifs <;> ring
    rw [hrhs]
    have hheig := ha n
    have htwo : ((2 : ℤ) - 1) = 1 := by norm_num
    rw [htwo, zpow_one] at hheig
    exact hheig
  exact ModularCurve.weightTwo_norm_sq_lt_of_heckeTLinH M ⊥ f hf0 hp hpM a hfT

end CuspForm
