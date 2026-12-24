/-
  Primitive representatives of `Γ₀(N)`-cosets and their projective-line index set.

  `primCosetReps N` is the finite set of Hermite triples `(a, b, d)` with
  `a * d = N`, `b < d` and `gcd a (gcd b d) = 1`.  This module is purely in the
  equivalence layer: the Finset and its membership characterization are paired
  with the constructive bijections

    `PrimCosetRep N ≃ (SL₂(ℤ) ⧸ Γ₀(N)) ≃ ProjectiveLine (ZMod N)`.

  The first equivalence uses the Hermite normal form in
  `Modular/Algebra/Hermite.lean`; the second is
  `BorelQuotient.gamma0QuotientEquivProjectiveLine`.  No cardinality count is
  used to build the bijection, and in particular the old `divisorsAntidiagonal`
  / `PrimCosetCount` machinery is no longer needed here.

  The Dedekind-ψ corollary `card_primCosetReps_eq_dedekindPsi` now lives in
  `Gamma0Index.lean` as a one-line consequence of this equivalence and the
  projective-line count.  The `cosetConj`/`cosetTwoVarPoly` definitions stay in
  `ModularCurve/Defs/PrimCosetReps.lean` because they depend on `PhiGen` and
  `LaurentSeries`.

  Nothing here imports `ModularCurve`, so the algebraic index-set layer can be
  iterated on without rebuilding the geometric/function-field tree.
-/
import Mathlib.Tactic
import FLTForHuman.Modular.Algebra.Hermite
import FLTForHuman.Modular.Algebra.BorelQuotient

set_option autoImplicit false

noncomputable section

open Matrix CongruenceSubgroup Finset
open scoped MatrixGroups

namespace Modular.Algebra

/-- The primitive representatives of the cyclic `N`-isogenies attached to
`Γ₀(N)`: the triples `(a, b, d)` with `a * d = N`, `b < d` and
`gcd a (gcd b d) = 1`. The matrix `[[a, b], [0, d]]` has determinant `N`, so it is
not itself an element of `SL₂(ℤ)`; see the module docstring for the sense in which
these represent `Γ₀(N)`-cosets. -/
def primCosetReps (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.filter
    (fun t => t.1 * t.2.2 = N ∧ t.2.1 < t.2.2 ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1))

theorem mem_primCosetReps {N a b d : ℕ} (hN : N ≠ 0) :
    (a, b, d) ∈ primCosetReps N ↔ a * d = N ∧ b < d ∧ Nat.gcd a (Nat.gcd b d) = 1 := by
  simp only [primCosetReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, had, hbd, hgcd⟩
    exact ⟨had, hbd, hgcd⟩
  · rintro ⟨had, hbd, hgcd⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hN (by simpa using had.symm)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hN (by simpa using had.symm)
    have haN : a ≤ N := had ▸ Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hd0)
    have hdN : d ≤ N := had ▸ Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero ha0)
    exact ⟨⟨by omega, by omega, by omega⟩, had, hbd, hgcd⟩

/-- The finite type underlying the Finset of primitive coset representatives. -/
abbrev PrimCosetRep (N : ℕ) : Type := ↥(primCosetReps N)


theorem nA_gcd_nB_nD (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    Nat.gcd (nA N γ) (Nat.gcd (nB N γ) (nD N γ)) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hne
  have ha : p ∣ nA N γ := hpdiv.trans (Nat.gcd_dvd_left _ _)
  have hbd : p ∣ Nat.gcd (nB N γ) (nD N γ) :=
    hpdiv.trans (Nat.gcd_dvd_right _ _)
  have hb : p ∣ nB N γ := hbd.trans (Nat.gcd_dvd_left _ _)
  have hd : p ∣ nD N γ := hbd.trans (Nat.gcd_dvd_right _ _)
  have haZ : (p : ℤ) ∣ hA N γ := by
    rw [← nA_cast N γ]
    exact_mod_cast ha
  have hbZ : (p : ℤ) ∣ hB N γ := by
    rw [← nB_cast N γ]
    exact_mod_cast hb
  have hdZ : (p : ℤ) ∣ hD N γ := by
    rw [← nD_cast N γ]
    exact_mod_cast hd
  let Hmat : Matrix (Fin 2) (Fin 2) ℤ := !![hA N γ, hB N γ; 0, hD N γ]
  have hH : ∀ i j, (p : ℤ) ∣ Hmat i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [Hmat] using haZ
    · simpa [Hmat] using hbZ
    · simp [Hmat]
    · simpa [Hmat] using hdZ
  have hprod : ∀ i j, (p : ℤ) ∣
      (((hδ N γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Hmat) i j := by
    intro i j
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (hH k j).mul_left _
  have hDmul : ∀ i j, (p : ℤ) ∣ (dMul N γ) i j := by
    intro i j
    rw [dMul_eq_hermite]
    exact hprod i j
  have h10 : (p : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    have := hDmul 1 0
    simpa [dMul] using this
  have h11 : (p : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    have := hDmul 1 1
    simpa [dMul] using this
  have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 *
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 *
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h
  have hp1 : (p : ℤ) ∣ 1 := by
    rw [← hdet]
    exact (h11.mul_left _).sub (h10.mul_left _)
  have hp1nat : p ∣ 1 := by exact_mod_cast hp1
  exact hp.one_lt.ne' (Nat.dvd_one.mp hp1nat)

theorem hermiteTriple_mem (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    (nA N γ, nB N γ, nD N γ) ∈ primCosetReps N := by
  rw [mem_primCosetReps (NeZero.ne N)]
  exact ⟨nA_mul_nD N γ, nB_lt_nD N γ, nA_gcd_nB_nD N γ⟩

theorem exists_sl2_of_mem_primCosetReps {N : ℕ} [NeZero N] {a b d : ℕ}
    (ht : (a, b, d) ∈ primCosetReps N) :
    ∃ γ : SL(2, ℤ), nA N γ = a ∧ nB N γ = b ∧ nD N γ = d := by
  classical
  rw [mem_primCosetReps (NeZero.ne N)] at ht
  obtain ⟨had, hbd, hgcd⟩ := ht
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hN0 : N = 0 := by simpa using had.symm
    exact NeZero.ne N hN0
  have : NeZero a := ⟨ha0⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    omega
  have hapos : 0 < a := Nat.pos_of_ne_zero ha0
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (b : ℤ) → (p : ℤ) ∣ (d : ℤ) →
      ¬(p : ℤ) ∣ (a : ℤ) := by
    intro p hp hpb hpd hpa
    have hpa' : p ∣ a := by exact_mod_cast hpa
    have hpb' : p ∣ b := by exact_mod_cast hpb
    have hpd' : p ∣ d := by exact_mod_cast hpd
    have hgbd : p ∣ Nat.gcd b d := Nat.dvd_gcd hpb' hpd'
    have hga : p ∣ Nat.gcd a (Nat.gcd b d) := Nat.dvd_gcd hpa' hgbd
    rw [hgcd] at hga
    exact hp.one_lt.ne' (Nat.dvd_one.mp hga)
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd0
  obtain ⟨y, hyz, hygcd⟩ := exists_coprime_residue (m := a) (b := (b : ℤ)) (d := (d : ℤ)) H hdZ
  have hdiv : (a : ℤ) ∣ (b : ℤ) + y := by
    have h0 : (((b : ℤ) + y : ℤ) : ZMod a) = 0 := by
      rw [Int.cast_add, hyz]
      simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) + y) a).mp h0
  obtain ⟨m, hm⟩ := hdiv
  have hycop : IsCoprime (d : ℤ) y := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact hygcd
  obtain ⟨δ, hδ0, hδ1⟩ := hycop.exists_SL2_row 0
  let Hmat : Matrix (Fin 2) (Fin 2) ℤ := !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]
  let γmat : Matrix (Fin 2) (Fin 2) ℤ :=
    !![1, m;
      (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (a : ℤ),
      (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (b : ℤ) +
        (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (d : ℤ)]
  have hδdet : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 *
      (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 *
      (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe δ
    rwa [Matrix.det_fin_two] at h
  have hδdet' : (d : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      y * (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    simpa [hδ0, hδ1] using hδdet
  have hγdet : γmat.det = 1 := by
    rw [Matrix.det_fin_two_of]
    change 1 * ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (b : ℤ) +
      (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (d : ℤ)) -
      m * ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (a : ℤ)) = 1
    linear_combination hδdet' + (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * hm
  have hNZ : (N : ℤ) = (a : ℤ) * (d : ℤ) := by exact_mod_cast had.symm
  have hdmul : dMul N ⟨γmat, hγdet⟩ = (δ : Matrix (Fin 2) (Fin 2) ℤ) * Hmat := by
    unfold dMul
    ext i j
    fin_cases i <;> fin_cases j
    · simp [γmat, Hmat, Matrix.mul_apply, Fin.sum_univ_two, hδ0, hδ1, hNZ]
      ring
    · simp [γmat, Hmat, Matrix.mul_apply, Fin.sum_univ_two, hδ0, hδ1, hNZ]
      linear_combination -(d : ℤ) * hm
    · simp [γmat, Hmat, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [γmat, Hmat, Matrix.mul_apply, Fin.sum_univ_two]
  have hspec := hermite_spec N ⟨γmat, hγdet⟩
  have hM := hspec.2.2.2.2.2
  have hE := hermite_unique (B := δ) (B' := hδ N ⟨γmat, hγdet⟩)
    (a := (a : ℤ)) (b := (b : ℤ)) (d := (d : ℤ))
    (a' := hA N ⟨γmat, hγdet⟩) (b' := hB N ⟨γmat, hγdet⟩) (d' := hD N ⟨γmat, hγdet⟩)
    (by exact_mod_cast hapos) (by exact_mod_cast Nat.zero_le b) (by exact_mod_cast hbd)
    (hA_pos N ⟨γmat, hγdet⟩) (hB_nonneg N ⟨γmat, hγdet⟩) (hB_lt N ⟨γmat, hγdet⟩)
    hdmul hM
  refine ⟨⟨γmat, hγdet⟩, ?_, ?_, ?_⟩
  · unfold nA
    rw [← hE.1]
    exact Int.toNat_natCast a
  · unfold nB
    rw [← hE.2.1]
    exact Int.toNat_natCast b
  · unfold nD
    rw [← hE.2.2]
    exact Int.toNat_natCast d


private noncomputable def chosenSL2 (N : ℕ) [NeZero N] (t : PrimCosetRep N) : SL(2, ℤ) :=
  Classical.choose (exists_sl2_of_mem_primCosetReps t.2)

private theorem chosenSL2_spec (N : ℕ) [NeZero N] (t : PrimCosetRep N) :
    nA N (chosenSL2 N t) = t.1.1 ∧
      nB N (chosenSL2 N t) = t.1.2.1 ∧
      nD N (chosenSL2 N t) = t.1.2.2 :=
  Classical.choose_spec (exists_sl2_of_mem_primCosetReps t.2)

private noncomputable def quotientToPrimCoset (N : ℕ) [NeZero N] :
    (SL(2, ℤ) ⧸ Gamma0 N) → PrimCosetRep N :=
  Quotient.lift
    (fun x => ⟨(nA N x⁻¹, nB N x⁻¹, nD N x⁻¹), hermiteTriple_mem N x⁻¹⟩)
    (by
      intro x y hxy
      change QuotientGroup.leftRel (Gamma0 N) x y at hxy
      rw [QuotientGroup.leftRel_apply] at hxy
      have hinv : (x⁻¹ * y)⁻¹ ∈ Gamma0 N := (Gamma0 N).inv_mem hxy
      have htri := hermite_triple_mul_mem_Gamma0 (N := N) hinv x⁻¹
      have hyl : y⁻¹ = (x⁻¹ * y)⁻¹ * x⁻¹ := by group
      apply Subtype.ext
      rw [hyl]
      exact Prod.ext htri.1.symm (Prod.ext htri.2.1.symm htri.2.2.symm))

private noncomputable def primCosetToQuotient (N : ℕ) [NeZero N]
    (t : PrimCosetRep N) : (SL(2, ℤ) ⧸ Gamma0 N) :=
  QuotientGroup.mk (chosenSL2 N t)⁻¹

@[simp]
private theorem quotientToPrimCoset_mk (N : ℕ) [NeZero N] (x : SL(2, ℤ)) :
    quotientToPrimCoset N (QuotientGroup.mk x) =
      ⟨(nA N x⁻¹, nB N x⁻¹, nD N x⁻¹), hermiteTriple_mem N x⁻¹⟩ := rfl

private theorem primCosetToQuotient_quotientToPrimCoset (N : ℕ) [NeZero N] (q : SL(2, ℤ) ⧸ Gamma0 N) :
    primCosetToQuotient N (quotientToPrimCoset N q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  rw [quotientToPrimCoset_mk]
  change QuotientGroup.mk (chosenSL2 N ⟨(nA N x⁻¹, nB N x⁻¹, nD N x⁻¹),
      hermiteTriple_mem N x⁻¹⟩)⁻¹ = QuotientGroup.mk x
  rw [QuotientGroup.eq]
  let t : PrimCosetRep N :=
    ⟨(nA N x⁻¹, nB N x⁻¹, nD N x⁻¹), hermiteTriple_mem N x⁻¹⟩
  have hspec := chosenSL2_spec N t
  have hAeq : hA N (chosenSL2 N t) = hA N x⁻¹ := by
    rw [← nA_cast N (chosenSL2 N t), ← nA_cast N x⁻¹, hspec.1]
  have hBeq : hB N (chosenSL2 N t) = hB N x⁻¹ := by
    rw [← nB_cast N (chosenSL2 N t), ← nB_cast N x⁻¹, hspec.2.1]
  have hDeq : hD N (chosenSL2 N t) = hD N x⁻¹ := by
    rw [← nD_cast N (chosenSL2 N t), ← nD_cast N x⁻¹, hspec.2.2]
  have hgamma : chosenSL2 N t * x ∈ Gamma0 N := by
    have h := mul_inv_mem_Gamma0_of_hermite_eq (N := N)
      (γ₁ := x⁻¹) (γ₂ := chosenSL2 N t)
      hAeq.symm hBeq.symm hDeq.symm
    simpa using h
  simpa using hgamma

private theorem quotientToPrimCoset_primCosetToQuotient (N : ℕ) [NeZero N] (t : PrimCosetRep N) :
    quotientToPrimCoset N (primCosetToQuotient N t) = t := by
  rw [primCosetToQuotient, quotientToPrimCoset_mk]
  apply Subtype.ext
  simp only [inv_inv]
  have hspec := chosenSL2_spec N t
  change (nA N (chosenSL2 N t), nB N (chosenSL2 N t),
    nD N (chosenSL2 N t)) = t.1
  exact Prod.ext hspec.1 (Prod.ext hspec.2.1 hspec.2.2)

noncomputable def primCosetRepsEquivGamma0Quotient (N : ℕ) [NeZero N] :
    PrimCosetRep N ≃ (SL(2, ℤ) ⧸ Gamma0 N) where
  toFun := primCosetToQuotient N
  invFun := quotientToPrimCoset N
  left_inv := quotientToPrimCoset_primCosetToQuotient N
  right_inv := primCosetToQuotient_quotientToPrimCoset N


/-- The left `SL₂(ℤ)`-action on `PrimCosetRep N`, transported across
`primCosetRepsEquivGamma0Quotient` from the standard action on the coset space. -/
noncomputable instance instMulActionPrimCosetRep (N : ℕ) [NeZero N] :
    MulAction SL(2, ℤ) (PrimCosetRep N) where
  smul γ t := (primCosetRepsEquivGamma0Quotient N).symm
    (γ • (primCosetRepsEquivGamma0Quotient N) t)
  one_smul t := by
    change (primCosetRepsEquivGamma0Quotient N).symm
      ((1 : SL(2, ℤ)) • (primCosetRepsEquivGamma0Quotient N) t) = t
    rw [one_smul]
    exact (primCosetRepsEquivGamma0Quotient N).symm_apply_apply t
  mul_smul γ δ t := by
    change (primCosetRepsEquivGamma0Quotient N).symm
      ((γ * δ) • (primCosetRepsEquivGamma0Quotient N) t) =
      (primCosetRepsEquivGamma0Quotient N).symm
        (γ • (primCosetRepsEquivGamma0Quotient N)
          ((primCosetRepsEquivGamma0Quotient N).symm
            (δ • (primCosetRepsEquivGamma0Quotient N) t)))
    rw [Equiv.apply_symm_apply, mul_smul]

@[simp]
theorem primCosetRepsEquivGamma0Quotient_smul (N : ℕ) [NeZero N]
    (γ : SL(2, ℤ)) (t : PrimCosetRep N) :
    primCosetRepsEquivGamma0Quotient N (γ • t) =
      γ • primCosetRepsEquivGamma0Quotient N t := by
  change (primCosetRepsEquivGamma0Quotient N)
    ((primCosetRepsEquivGamma0Quotient N).symm
      (γ • (primCosetRepsEquivGamma0Quotient N) t)) =
    γ • (primCosetRepsEquivGamma0Quotient N) t
  exact (primCosetRepsEquivGamma0Quotient N).apply_symm_apply _

noncomputable def primCosetRepsEquivProjectiveLine (N : ℕ) [NeZero N] :
    PrimCosetRep N ≃ ProjectiveLine (ZMod N) :=
  (primCosetRepsEquivGamma0Quotient N).trans
    (gamma0QuotientEquivProjectiveLine N)

@[simp]
theorem card_primCosetReps_eq_card_projectiveLine (N : ℕ) [NeZero N] :
    Nat.card (PrimCosetRep N) = Nat.card (ProjectiveLine (ZMod N)) :=
  Nat.card_congr (primCosetRepsEquivProjectiveLine N)

@[simp]
theorem primCosetRepsEquivProjectiveLine_smul (N : ℕ) [NeZero N]
    (γ : SL(2, ℤ)) (t : PrimCosetRep N) :
    primCosetRepsEquivProjectiveLine N (γ • t) =
      γ • primCosetRepsEquivProjectiveLine N t := by
  change (gamma0QuotientEquivProjectiveLine N)
    (primCosetRepsEquivGamma0Quotient N (γ • t)) =
    γ • gamma0QuotientEquivProjectiveLine N
      (primCosetRepsEquivGamma0Quotient N t)
  rw [primCosetRepsEquivGamma0Quotient_smul,
    gamma0QuotientEquivProjectiveLine_smul]


end Modular.Algebra
