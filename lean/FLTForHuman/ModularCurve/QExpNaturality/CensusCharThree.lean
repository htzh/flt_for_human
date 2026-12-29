/-
  The characteristic-three orbit census for the `q`-expansion function field at
  level `Γ_H(M)`:
  `ModularCurve.ord_census_qExpFunctionFieldC_gammaH_of_char_three`.

  Transcribed from the pinned FLT `aa2d8b3`
  `Theorems/Thm_ModularCurve_ord_census_qExpFunctionFieldC_gammaH_of_char_three.lean`
  and
  `P2M/Sol/S_ModularCurve_ord_census_qExpFunctionFieldC_gammaH_of_char_three.lean`.
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Theorems/Thm_ModularCurve_ord_census_qExpFunctionFieldC_gammaH_of_char_three.lean>
  <https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_ord_census_qExpFunctionFieldC_gammaH_of_char_three.lean>

  The shared torsion-orbit and `ZMod M`-nsmul vocabulary of the pin's prelude is
  imported from `ModularForms/CohCarrier/TorsionOrbit.lean`; only the
  characteristic-three-specific parts of the prelude, the `dihedralThree`
  operators, the `SL(2, ℤ)`-action counts and the point-transport lemmas are
  carried here, at the pin's own declarations.  The orbit map is the previously
  landed `ModularCurve.exists_orbitMap_torsionOrbit_places_qExpFunctionFieldC_gammaH`
  (`QExpNaturality/OrbitMap.lean`), the automorphisms are
  `WeierstrassCurve.exists_addMonoidHom_i_tau_vcInvFun_of_char_three`
  (`WeierstrassCurve/Automorphism/CharThree.lean`), and the orbit census,
  dihedral-orbit count, dicyclic coordinate existence and torsion classification
  are the public port assets `Function.orbitCensus_of_dihedralThree_relations`,
  `MulAction.card_mul_natCard_orbitRel_quotient_eq_of_natCard_eq_prime`,
  `CohCarrier.exists_bottomRow_eq_and_torsionOrbit_bottomRow_eq_iff`,
  `AddCommGroup.exists_torsionBy_coords_of_dicyclic_relations` and
  `WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed`.

  spec-pin: Theorems/Thm_ModularCurve_ord_census_qExpFunctionFieldC_gammaH_of_char_three.lean
  spec-pin: P2M/Sol/S_ModularCurve_ord_census_qExpFunctionFieldC_gammaH_of_char_three.lean
-/
module

public import FLTForHuman.ModularCurve.QExpNaturality.OrbitMap
public import FLTForHuman.WeierstrassCurve.Automorphism.CharThree
public import FLTForHuman.GroupTheory.GroupAction.OrbitCensus
public import FLTForHuman.GroupTheory.GroupAction.OrbitCounts
public import FLTForHuman.Algebra.Module.Torsion.Coordinates
public import FLTForHuman.Elliptic.TorsionZMod
public import FLTForHuman.ModularForms.CohCarrier.TorsionOrbit

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine ModularCurve AlgebraicCurve
open scoped MatrixGroups
open CohCarrier.TorsionOrbitCount

namespace P2MKcCEN3H

section Orb

variable {A : Type*} [AddCommGroup A] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

omit [NeZero M] in
theorem finite_XH [Finite (Submodule.torsionBy ℤ A M)] : Finite (XH A M H) := by
  have hsub : ∀ (s : XH A M H) (x : A), x ∈ s.1 → x ∈ Submodule.torsionBy ℤ A M := by
    intro s x hx
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
    exact XH.nsmul_eq_zero s hx
  refine Finite.of_injective
    (fun s : XH A M H => ({x : Submodule.torsionBy ℤ A M | (x : A) ∈ s.1} : Set _)) ?_
  intro s s' h
  simp only at h
  apply XH.ext'
  ext x
  constructor
  · intro hx
    have : (⟨x, hsub s x hx⟩ : Submodule.torsionBy ℤ A M) ∈
        ({x : Submodule.torsionBy ℤ A M | (x : A) ∈ s'.1} : Set _) := by
      rw [← h]; exact hx
    exact this
  · intro hx
    have : (⟨x, hsub s' x hx⟩ : Submodule.torsionBy ℤ A M) ∈
        ({x : Submodule.torsionBy ℤ A M | (x : A) ∈ s.1} : Set _) := by
      rw [h]; exact hx
    exact this

end Orb

section Operators

variable {A : Type*} [AddCommGroup A] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
  (α β : A →+ A) (hαα : ∀ T, α (α T) = -T) (hβ : ∀ T, β (β T) + β T + T = 0)
  (hαβ : ∀ T, α (β T) = β (β (α T)))

include hαα in
theorem α_injective : Function.Injective α := fun a b h => by
  have h' := congrArg α h
  rwa [hαα, hαα, neg_inj] at h'

include hβ in
theorem βββ (T : A) : β (β (β T)) = T := by
  have h1 := hβ (β T)
  have h3 := hβ T
  have : β (β (β T)) - T = (β (β (β T)) + β (β T) + β T) - (β (β T) + β T + T) := by abel
  rw [h1, h3, sub_zero] at this
  exact sub_eq_zero.mp this

include hβ in
theorem β_injective : Function.Injective β := fun a b h => by
  have h' := congrArg (fun x => β (β x)) h
  simp only [βββ β hβ] at h'
  exact h'

def aX (s : XH A M H) : XH A M H := mapX α (α_injective α hαα) s

def bX (s : XH A M H) : XH A M H := mapX β (β_injective β hβ) s

omit [NeZero M] in
theorem aX_val (s : XH A M H) : (aX α hαα s).1 = α '' s.1 := rfl
omit [NeZero M] in
theorem bX_val (s : XH A M H) : (bX β hβ s).1 = β '' s.1 := rfl

theorem aX_aX (s : XH A M H) : aX α hαα (aX α hαα s) = s := by
  unfold aX
  rw [mapX_mapX]
  exact mapX_neg' _ (fun a => by simp [hαα]) s

omit [NeZero M] in
theorem bX_bX_bX (s : XH A M H) : bX β hβ (bX β hβ (bX β hβ s)) = s := by
  unfold bX
  rw [mapX_mapX, mapX_mapX]
  exact mapX_id' _ (fun a => by simp [βββ β hβ]) s

include hαβ in
omit [NeZero M] in
theorem aX_bX (s : XH A M H) : aX α hαα (bX β hβ s) = bX β hβ (bX β hβ (aX α hαα s)) := by
  unfold aX bX
  rw [mapX_mapX, mapX_mapX, mapX_mapX]
  exact mapX_congr _ _ (AddMonoidHom.ext fun T => by simp [hαβ]) s

omit [NeZero M] in
theorem mapX_six {m : A →+ A} (hm : m = AddMonoidHom.id _ ∨ m = α ∨ m = β ∨ m = β.comp β ∨
      m = α.comp β ∨ m = α.comp (β.comp β)) (hminj : Function.Injective m) (s : XH A M H) :
    mapX m hminj s = s ∨ mapX m hminj s = aX α hαα s ∨ mapX m hminj s = bX β hβ s ∨
      mapX m hminj s = bX β hβ (bX β hβ s) ∨ mapX m hminj s = aX α hαα (bX β hβ s) ∨
      mapX m hminj s = aX α hαα (bX β hβ (bX β hβ s)) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (mapX_id' _ (fun _ => rfl) s)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold bX; rw [mapX_mapX]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    unfold aX bX; rw [mapX_mapX]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    unfold aX bX; rw [mapX_mapX, mapX_mapX]
    exact mapX_congr _ _ (by ext; rfl) s

include hαα hβ in
theorem injective_six {m : A →+ A} (hm : m = AddMonoidHom.id _ ∨ m = α ∨ m = β ∨ m = β.comp β ∨
      m = α.comp β ∨ m = α.comp (β.comp β)) : Function.Injective m := by
  have hαi := α_injective α hαα
  have hβi := β_injective β hβ
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun a b h => h
  · exact hαi
  · exact hβi
  · exact hβi.comp hβi
  · exact hαi.comp hβi
  · exact hαi.comp (hβi.comp hβi)

omit [NeZero M] in
theorem exists_six_of_mem (s s' : XH A M H)
    (h : s' = s ∨ s' = aX α hαα s ∨ s' = bX β hβ s ∨ s' = bX β hβ (bX β hβ s) ∨
      s' = aX α hαα (bX β hβ s) ∨ s' = aX α hαα (bX β hβ (bX β hβ s))) :
    ∃ (m : A →+ A) (_hm : m = AddMonoidHom.id _ ∨ m = α ∨ m = β ∨ m = β.comp β ∨
      m = α.comp β ∨ m = α.comp (β.comp β)), s'.1 = m '' s.1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨AddMonoidHom.id _, Or.inl rfl, by simp⟩
  · exact ⟨α, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨β, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · exact ⟨β.comp β, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [bX_val, Set.image_image]⟩
  · exact ⟨α.comp β, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      by simp [aX_val, bX_val, Set.image_image]⟩
  · exact ⟨α.comp (β.comp β), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      by simp [aX_val, bX_val, Set.image_image]⟩

end Operators

section CharThree

variable {K : Type*} [Field K] [DecidableEq K]

abbrev E0 (K : Type*) [Field K] : WeierstrassCurve K := ⟨0, 0, 0, -1, 0⟩

omit [DecidableEq K] in
theorem three_eq_zero [CharP K 3] : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3

omit [DecidableEq K] in
theorem E0_Δ : (E0 K).Δ = 64 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

omit [DecidableEq K] in
theorem E0_c₄ : (E0 K).c₄ = 48 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

omit [DecidableEq K] in
theorem isElliptic_E0 [CharP K 3] : (E0 K).IsElliptic := by
  refine ⟨?_⟩
  rw [E0_Δ, isUnit_iff_ne_zero]
  have h3 : (3 : K) = 0 := three_eq_zero
  intro h
  have : (1 : K) = 0 := by linear_combination h - 21 * h3
  exact one_ne_zero this

omit [DecidableEq K] in
theorem E0_j [CharP K 3] : letI := isElliptic_E0 (K := K); (E0 K).j = 0 := by
  let := isElliptic_E0 (K := K)
  rw [WeierstrassCurve.j_eq_zero_iff, E0_c₄]
  have h3 : (3 : K) = 0 := three_eq_zero
  linear_combination 16 * h3

omit [DecidableEq K] in
theorem baseChange_self (W : WeierstrassCurve K) : (W⁄K) = W.toAffine := by
  show (W.baseChange K).toAffine = W.toAffine
  rw [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]

omit [DecidableEq K] in
theorem eq_of_heq_heq {W : WeierstrassCurve K} {γ : VariableChange K} {T : W.toAffine.Point}
    {X Y : W.toAffine.Point} (h1 : HEq (Point.vcInvFun γ W.toAffine T) X)
    (h2 : HEq (Point.vcInvFun γ W.toAffine T) Y) : X = Y :=
  eq_of_heq (h1.symm.trans h2)

theorem forall_mem_of_forall_exists_heq {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
    {W : WeierstrassCurve K} (γ : VariableChange K)
    (φ : W.toAffine.Point →+ W.toAffine.Point)
    (hφ : (∀ T, HEq (Point.vcInvFun γ W.toAffine T) (φ T)) ∨
      (∀ T, HEq (Point.vcInvFun γ W.toAffine T) (-(φ T))))
    (s s' : XH W.toAffine.Point M H)
    (h : ∀ T ∈ s.1, ∃ T' ∈ s'.1, HEq (Point.vcInvFun γ W.toAffine T) T') :
    ∀ T ∈ s.1, φ T ∈ s'.1 := by
  intro T hT
  obtain ⟨T', hT', hheq⟩ := h T hT
  rcases hφ with hφ | hφ
  · rwa [eq_of_heq_heq (hφ T) hheq]
  · have : -(φ T) = T' := eq_of_heq_heq (hφ T) hheq
    have h' : φ T = -T' := by rw [← this, neg_neg]
    rw [h']
    exact XH.neg_mem s' hT'

end CharThree

section Level

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

theorem mem_zpowers_neg_one_iff (n : SL(2, ℤ)) :
    n ∈ Subgroup.zpowers (-1 : SL(2, ℤ)) ↔ n = 1 ∨ n = -1 := by
  have hord : orderOf (-1 : SL(2, ℤ)) = 2 := orderOf_eq_prime (by rw [neg_one_sq]) (by decide)
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    rw [← zpow_mod_orderOf, hord]
    have h0 : (0 : ℤ) ≤ k % 2 := Int.emod_nonneg _ (by norm_num)
    have h1 : k % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    interval_cases (k % 2)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

theorem mem_sup_zpowers_neg_one_iff (Γ : Subgroup SL(2, ℤ)) (σ : SL(2, ℤ)) :
    σ ∈ Γ ⊔ Subgroup.zpowers (-1) ↔ σ ∈ Γ ∨ -σ ∈ Γ := by
  constructor
  · intro h
    have h' : σ ∈ ((Γ ⊔ Subgroup.zpowers (-1) : Subgroup SL(2, ℤ)) : Set SL(2, ℤ)) := h
    rw [Subgroup.mul_normal] at h'
    obtain ⟨γ, hγ, n, hn, rfl⟩ := h'
    rcases (mem_zpowers_neg_one_iff n).mp hn with rfl | rfl
    · exact Or.inl (by simpa using hγ)
    · exact Or.inr (by simpa using hγ)
  · rintro (h | h)
    · exact Subgroup.mem_sup_left h
    · have : σ = -σ * -1 := by rw [mul_neg_one, neg_neg]
      rw [this]
      exact Subgroup.mul_mem_sup h (Subgroup.mem_zpowers _)

section WithLevel

variable (hL1 : ∀ v : V M, addOrderOf v = M →
      ∃ a : SL(2, ℤ), ((a 1 0 : ℤ) : ZMod M) = v.1 ∧ ((a 1 1 : ℤ) : ZMod M) = v.2)
  (hL2 : ∀ a : SL(2, ℤ), addOrderOf (row M a) = M)
  (hL3 : ∀ a b : SL(2, ℤ), orb H (row M a) = orb H (row M b) ↔
      b * a⁻¹ ∈ CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1))

include hL1 hL2 hL3 in
theorem natCard_doubleCoset_eq (K : Subgroup SL(2, ℤ)) (hK : (-1 : SL(2, ℤ)) ∈ K) :
    Nat.card (DoubleCoset.Quotient (CohCarrier.GammaH M H : Set SL(2, ℤ)) (K : Set SL(2, ℤ))) =
      Nat.card (MulAction.orbitRel.Quotient K (XH (V M) M H)) := by
  set x0 := X0 H hL2 with hx0
  have hstab : ∀ σ : SL(2, ℤ), σ • x0 = x0 → σ ∈ CohCarrier.GammaH M H ∨ -σ ∈ CohCarrier.GammaH M H := by
    intro σ hσ
    have : σ ∈ MulAction.stabilizer SL(2, ℤ) x0 := hσ
    rw [hx0, stabilizer_X0 hL2 hL3] at this
    exact (mem_sup_zpowers_neg_one_iff _ σ).mp this
  let ψ : DoubleCoset.Quotient (CohCarrier.GammaH M H : Set SL(2, ℤ)) (K : Set SL(2, ℤ)) →
      MulAction.orbitRel.Quotient K (XH (V M) M H) :=
    Quotient.lift (fun a => (Quotient.mk _ (a⁻¹ • x0) : MulAction.orbitRel.Quotient K (XH (V M) M H)))
      (by
        intro a b hab
        obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
        apply Quotient.sound

        change (MulAction.orbitRel K (XH (V M) M H)) (a⁻¹ • x0) ((h * a * k)⁻¹ • x0)
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        refine ⟨⟨k, hk⟩, ?_⟩
        rw [Subgroup.mk_smul, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, smul_inv_smul]
        have hh' : h⁻¹ ∈ MulAction.stabilizer SL(2, ℤ) x0 := by
          rw [hx0, stabilizer_X0 hL2 hL3]
          exact Subgroup.mem_sup_left (Subgroup.inv_mem _ hh)
        rw [MulAction.mem_stabilizer_iff.mp hh'])
  refine Nat.card_eq_of_bijective ψ ⟨?_, ?_⟩
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    have h1 : (Quotient.mk _ (a⁻¹ • x0) : MulAction.orbitRel.Quotient K (XH (V M) M H)) =
        Quotient.mk _ (b⁻¹ • x0) := hpq
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h1))

    rw [Subgroup.smul_def] at hk
    have hσ : (a * (k : SL(2, ℤ)) * b⁻¹) • x0 = x0 := by
      rw [mul_smul, mul_smul, hk, smul_inv_smul]
    apply Quotient.sound
    change (DoubleCoset.setoid _ _) a b
    rw [DoubleCoset.rel_iff]
    rcases hstab _ hσ with h | h
    · refine ⟨(a * k * b⁻¹)⁻¹, Subgroup.inv_mem _ h, k, k.2, ?_⟩
      group
    · refine ⟨(-(a * k * b⁻¹))⁻¹, Subgroup.inv_mem _ h, -k, ?_, ?_⟩
      · rw [← neg_one_mul]; exact Subgroup.mul_mem _ hK k.2
      · have e1 : (-(a * (k : SL(2, ℤ)) * b⁻¹))⁻¹ = -((a * (k : SL(2, ℤ)) * b⁻¹)⁻¹) := by
          rw [inv_eq_iff_mul_eq_one, neg_mul_neg, mul_inv_cancel]
        rw [e1]
        simp only [neg_mul, mul_neg, neg_neg]
        group
  · intro q
    induction q using Quotient.inductionOn with
    | h s =>
    obtain ⟨g, hg⟩ := exists_smul_X0_eq hL1 hL2 s
    refine ⟨Quotient.mk _ g⁻¹, ?_⟩
    change (Quotient.mk _ (g⁻¹⁻¹ • x0) : MulAction.orbitRel.Quotient K (XH (V M) M H)) = _
    rw [inv_inv, hg]

end WithLevel

end Level

section CycAct

variable {X : Type*} [MulAction SL(2, ℤ) X] (p : ℕ) [hp : Fact p.Prime] (g₀ : SL(2, ℤ))
  (htriv : ∀ s : X, (g₀ ^ p) • s = s)

include htriv in
omit hp in
theorem pow_smul_eq_pow_mod_smul (m : ℕ) (s : X) : (g₀ ^ m) • s = (g₀ ^ (m % p)) • s := by
  have key : ∀ q : ℕ, ((g₀ ^ p) ^ q) • s = s := by
    intro q
    induction q with
    | zero => rw [pow_zero, one_smul]
    | succ q ih => rw [pow_succ, mul_smul, htriv, ih]
  conv_lhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, mul_smul, key]

def cycHom : Multiplicative (ZMod p) →* Equiv.Perm X where
  toFun n := MulAction.toPerm (g₀ ^ (Multiplicative.toAdd n).val)
  map_one' := by
    ext s
    simp
  map_mul' a b := by
    ext s
    simp only [toAdd_mul, Equiv.Perm.coe_mul, Function.comp_apply, MulAction.toPerm_apply]
    rw [ZMod.val_add, ← pow_smul_eq_pow_mod_smul p g₀ htriv, pow_add, mul_smul]

@[reducible] def cycAct : MulAction (Multiplicative (ZMod p)) X := MulAction.compHom X (cycHom p g₀ htriv)

theorem cycAct_smul (n : Multiplicative (ZMod p)) (s : X) :
    (letI := cycAct p g₀ htriv; n • s) = (g₀ ^ (Multiplicative.toAdd n).val) • s := rfl

include htriv in
abbrev fixedPoints_cycAct :
    (letI := cycAct p g₀ htriv; MulAction.fixedPoints (Multiplicative (ZMod p)) X) = {s | g₀ • s = s} := by
  let := cycAct p g₀ htriv
  ext s
  rw [MulAction.mem_fixedPoints, Set.mem_ofPred_eq]
  constructor
  · intro h
    have := h (Multiplicative.ofAdd 1)
    rw [cycAct_smul, toAdd_ofAdd, @ZMod.val_one p ⟨hp.out.one_lt⟩, pow_one] at this
    exact this
  · intro h n
    rw [cycAct_smul]
    induction (Multiplicative.toAdd n).val with
    | zero => rw [pow_zero, one_smul]
    | succ k ih => rw [pow_succ, mul_smul, h, ih]

include htriv in
theorem orbitRel_cycAct_eq :
    (letI := cycAct p g₀ htriv; MulAction.orbitRel (Multiplicative (ZMod p)) X) =
      MulAction.orbitRel (Subgroup.zpowers g₀) X := by
  let := cycAct p g₀ htriv
  have hz : ∀ (z : ℤ) (s : X), ∃ m : ℕ, (g₀ ^ z) • s = (g₀ ^ m) • s := by
    intro z s
    have hinvtriv : ∀ t : X, (g₀ ^ p)⁻¹ • t = t := fun t => by
      rw [inv_smul_eq_iff, htriv]
    have key : ∀ (q : ℤ) (t : X), ((g₀ ^ p) ^ q) • t = t := by
      intro q t
      induction q using Int.induction_on with
      | zero => rw [zpow_zero, one_smul]
      | succ n ih => rw [zpow_add_one, mul_smul, htriv, ih]
      | pred n ih => rw [zpow_sub_one, mul_smul, hinvtriv, ih]
    refine ⟨(z % p).toNat, ?_⟩
    have h0 : 0 ≤ z % p := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
    conv_lhs => rw [← Int.emod_add_mul_ediv z p, zpow_add, zpow_mul, zpow_natCast, mul_smul, key,
      ← Int.toNat_of_nonneg h0, zpow_natCast]
  ext a b
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨g₀ ^ ((Multiplicative.toAdd n).val : ℤ), Subgroup.zpow_mem_zpowers _ _⟩, ?_⟩
    rw [Subgroup.mk_smul, zpow_natCast, cycAct_smul]
  · rintro ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    obtain ⟨m, hm⟩ := hz z b
    refine ⟨Multiplicative.ofAdd (m : ZMod p), ?_⟩
    rw [cycAct_smul, toAdd_ofAdd, ZMod.val_natCast, ← pow_smul_eq_pow_mod_smul p g₀ htriv,
      Subgroup.mk_smul, hm]

include htriv in

theorem card_mul_natCard_orbits [Finite X] :
    p * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g₀) X) =
      Nat.card X + (p - 1) * Nat.card {s : X // g₀ • s = s} := by
  let := cycAct p g₀ htriv
  have h := MulAction.card_mul_natCard_orbitRel_quotient_eq_of_natCard_eq_prime
    (Multiplicative (ZMod p)) (X := X) hp.out
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  have h1 : MulAction.orbitRel.Quotient (Multiplicative (ZMod p)) X =
      MulAction.orbitRel.Quotient (Subgroup.zpowers g₀) X := by
    unfold MulAction.orbitRel.Quotient
    rw [orbitRel_cycAct_eq p g₀ htriv]
  rw [h1, fixedPoints_cycAct p g₀ htriv] at h
  exact h

end CycAct

section Transport

variable {A : Type*} [AddCommGroup A] {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}
  (φ : A →+ A) (P : A) (hP : M • P = 0)

def iota : V M →+ A where
  toFun c := c.1.val • P + c.2.val • φ P
  map_zero' := by simp
  map_add' c d := by
    have hφP : M • φ P = 0 := by rw [← map_nsmul, hP, map_zero]
    simp only [Prod.fst_add, Prod.snd_add, val_add_nsmul hP, val_add_nsmul hφP]
    abel

theorem iota_apply (c : V M) : iota φ P hP c = c.1.val • P + c.2.val • φ P := rfl

theorem nsmul_iota (c : V M) : M • iota φ P hP c = 0 := by
  have hφP : M • φ P = 0 := by rw [← map_nsmul, hP, map_zero]
  rw [iota_apply, nsmul_add, nsmul_left_comm, hP, nsmul_zero, nsmul_left_comm, hφP, nsmul_zero,
    add_zero]

theorem iota_injective
    (hcoord : ∀ T : A, (M : ℤ) • T = 0 → ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • φ P = T) :
    Function.Injective (iota φ P hP) := by
  intro c d h
  have hT : (M : ℤ) • iota φ P hP c = 0 := by rw [natCast_zsmul, nsmul_iota]
  exact (hcoord _ hT).unique rfl h.symm

theorem exists_iota_eq
    (hcoord : ∀ T : A, (M : ℤ) • T = 0 → ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • φ P = T)
    (T : A) (hT : M • T = 0) : ∃ c : V M, iota φ P hP c = T := by
  obtain ⟨c, hc, -⟩ := hcoord T (by rw [natCast_zsmul, hT])
  exact ⟨c, hc⟩

def theta (hinj : Function.Injective (iota φ P hP)) (s : XH (V M) M H) : XH A M H :=
  mapX (iota φ P hP) hinj s

theorem theta_bijective
    (hcoord : ∀ T : A, (M : ℤ) • T = 0 → ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • φ P = T) :
    Function.Bijective (theta (H := H) φ P hP (iota_injective φ P hP hcoord)) := by
  refine ⟨mapX_injective (iota φ P hP) (iota_injective φ P hP hcoord), fun t => ?_⟩
  obtain ⟨Q, hQ, ht⟩ := t.2
  obtain ⟨c, rfl⟩ := exists_iota_eq φ P hP hcoord Q (nsmul_of_addOrderOf_eq hQ)
  refine ⟨⟨orb H c, c, ?_, rfl⟩, XH.ext' ?_⟩
  · rwa [addOrderOf_injective _ (iota_injective φ P hP hcoord)] at hQ
  · show iota φ P hP '' orb H c = t.1
    rw [image_orb, ht]

theorem mapX_theta (hinj : Function.Injective (iota φ P hP)) (hφ : Function.Injective φ) (g₀ : SL(2, ℤ))
    (hequiv : ∀ v : V M, φ (iota φ P hP v) = iota φ P hP (ract v g₀)) (s : XH (V M) M H) :
    mapX φ hφ (theta φ P hP hinj s) = theta φ P hP hinj (g₀⁻¹ • s) := by
  unfold theta
  rw [smul_def, mapX_mapX, mapX_mapX]
  refine mapX_congr _ _ ?_ s
  ext v
  show φ (iota φ P hP v) = iota φ P hP (ract v g₀⁻¹⁻¹)
  rw [inv_inv, hequiv]

include hP in
theorem natCard_XH_eq
    (hcoord : ∀ T : A, (M : ℤ) • T = 0 → ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • φ P = T) :
    Nat.card (XH A M H) = Nat.card (XH (V M) M H) :=
  (Nat.card_eq_of_bijective _ (theta_bijective (H := H) φ P hP hcoord)).symm

theorem natCard_fixed_eq
    (hcoord : ∀ T : A, (M : ℤ) • T = 0 → ∃! c : ZMod M × ZMod M, c.1.val • P + c.2.val • φ P = T)
    (hφ : Function.Injective φ) (g₀ : SL(2, ℤ))
    (hequiv : ∀ v : V M, φ (iota φ P hP v) = iota φ P hP (ract v g₀)) :
    Nat.card {t : XH A M H // mapX φ hφ t = t} = Nat.card {s : XH (V M) M H // g₀ • s = s} := by
  symm
  refine Nat.card_congr ((Equiv.ofBijective _ (theta_bijective (H := H) φ P hP hcoord)).subtypeEquiv ?_)
  intro s
  rw [Equiv.ofBijective_apply, mapX_theta φ P hP _ hφ g₀ hequiv,
    (theta_bijective (H := H) φ P hP hcoord).1.eq_iff, inv_smul_eq_iff, eq_comm]

end Transport

section Numerics

theorem natCard_subtype_eq_card_filter {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] :
    Nat.card {x // p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_eq_of_mem_four {ι : Type*} (S : Finset ι) (g : ι → ℕ)
    (hg : ∀ p ∈ S, g p = 1 ∨ g p = 2 ∨ g p = 3 ∨ g p = 6) :
    ∑ p ∈ S, g p = (S.filter fun p => g p = 1).card + 2 * (S.filter fun p => g p = 2).card +
      3 * (S.filter fun p => g p = 3).card + 6 * (S.filter fun p => g p = 6).card := by
  classical
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases hg p hp with h | h | h | h <;> simp [h]

end Numerics

section Matrices

variable {M : ℕ} [NeZero M]

def nST : SL(2, ℤ) := ⟨!![0, 1; -1, -1], by norm_num [Matrix.det_fin_two_of]⟩

def nS : SL(2, ℤ) := ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two_of]⟩

theorem nST_eq : nST = -(ModularGroup.S * ModularGroup.T) := by decide
theorem nS_eq : nS = -ModularGroup.S := by decide
theorem ST_pow_three : (ModularGroup.S * ModularGroup.T) ^ 3 = -1 := by decide
theorem S_pow_two : ModularGroup.S ^ 2 = -1 := by decide

omit [NeZero M] in
theorem ract_nST (v : V M) : ract v nST = (-v.2, v.1 - v.2) := by
  simp only [ract, ent, nST]
  ext
  · simp
  · simp; ring

omit [NeZero M] in
theorem ract_nS (v : V M) : ract v nS = (-v.2, v.1) := by
  simp only [ract, ent, nS]
  ext <;> simp

variable {A : Type*} [AddCommGroup A]

theorem β_iota (β : A →+ A) (hβ : ∀ T, β (β T) + β T + T = 0) (P : A) (hP : M • P = 0) (v : V M) :
    β (iota β P hP v) = iota β P hP (ract v nST) := by
  have hβP : M • β P = 0 := by rw [← map_nsmul, hP, map_zero]
  have hββ : β (β P) = -(β P) - P := by
    have := hβ P
    rw [← sub_eq_zero]; rw [← this]; abel
  rw [ract_nST, iota_apply, iota_apply, map_add, map_nsmul, map_nsmul, hββ, val_neg_nsmul hP,
    val_sub_nsmul hβP, smul_sub, smul_neg]
  abel

theorem α_iota (α : A →+ A) (hαα : ∀ T, α (α T) = -T) (P : A) (hP : M • P = 0) (v : V M) :
    α (iota α P hP v) = iota α P hP (ract v nS) := by
  rw [ract_nS, iota_apply, iota_apply, map_add, map_nsmul, map_nsmul, hαα, val_neg_nsmul hP, smul_neg]
  abel

end Matrices

end P2MKcCEN3H

namespace ModularCurve

open P2MKcCEN3H

theorem ord_census_qExpFunctionFieldC_gammaH_of_char_three
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (hM : ¬ 3 ∣ M)
    (K : Type*) [Field K] [IsAlgClosed K] [CharP K 3]
    (x : qExpFunctionFieldC K (CohCarrier.GammaH M H))
    (hx : (x : LaurentSeries K) = jqModC K)
    (S : Finset (Place K (qExpFunctionFieldC K (CohCarrier.GammaH M H))))
    (hS : ∀ Q, Q ∈ S ↔ 0 < Q.ord x) :
    (∀ Q ∈ S, Q.ord x = 1 ∨ Q.ord x = 2 ∨ Q.ord x = 3 ∨ Q.ord x = 6) ∧
    (∑ Q ∈ S, Q.ord x = ((CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index : ℤ)) ∧
    ((S.filter fun Q => Q.ord x = 1).card + 2 * (S.filter fun Q => Q.ord x = 2).card +
        (S.filter fun Q => Q.ord x = 3).card + 2 * (S.filter fun Q => Q.ord x = 6).card =
      Nat.card (DoubleCoset.Quotient
        (CohCarrier.GammaH M H : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
        (Subgroup.zpowers (ModularGroup.S * ModularGroup.T) :
          Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))) ∧
    ((S.filter fun Q => Q.ord x = 1).card + (S.filter fun Q => Q.ord x = 2).card +
        2 * (S.filter fun Q => Q.ord x = 3).card + 3 * (S.filter fun Q => Q.ord x = 6).card =
      Nat.card (DoubleCoset.Quotient
        (CohCarrier.GammaH M H : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
        (Subgroup.zpowers ModularGroup.S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))) := by
  classical

  have hMK : (M : K) ≠ 0 := fun h => hM ((CharP.cast_eq_zero_iff K 3 M).mp h)
  obtain ⟨i0, hi0⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  have hi0ne : i0 ≠ 0 := by
    rintro rfl
    norm_num at hi0
  set i : Kˣ := Units.mk0 i0 hi0ne with hidef
  have hi : (i : K) ^ 2 = -1 := by rw [hidef, Units.val_mk0, hi0]
  have hE : (E0 K).IsElliptic := isElliptic_E0
  have hj : (E0 K).j = 0 := E0_j

  have hS' : ∀ Q, Q ∈ S ↔ 0 < Q.ord (x - algebraMap K (qExpFunctionFieldC K (CohCarrier.GammaH M H)) (0 : K)) := by
    intro Q; rw [map_zero, sub_zero]; exact hS Q
  obtain ⟨f, hfS, hSf, hff, hord⟩ :=
    ModularCurve.exists_orbitMap_torsionOrbit_places_qExpFunctionFieldC_gammaH K M hMK H 0 (E0 K) hj
      x hx S hS'
  simp only [map_zero, sub_zero] at hord

  obtain ⟨α, β, hα, hβv, hαα, hβ, hαβ, hstab, hsix⟩ :=
    WeierstrassCurve.exists_addMonoidHom_i_tau_vcInvFun_of_char_three i hi

  obtain ⟨e⟩ : Nonempty (ZMod M × ZMod M ≃+ Submodule.torsionBy ℤ (E0 K).toAffine.Point M) := by
    have h := (E0 K).nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed (K := K) hMK
    rwa [baseChange_self] at h
  have : Finite (Submodule.torsionBy ℤ (E0 K).toAffine.Point M) := Finite.of_equiv _ e.toEquiv
  have : Finite (XH (E0 K).toAffine.Point M H) := finite_XH
  let : Fintype (XH (E0 K).toAffine.Point M H) := Fintype.ofFinite _
  have : Finite (XH (V M) M H) := finite_XH
  let : Fintype (XH (V M) M H) := Fintype.ofFinite _

  have hc : ∀ s s' : XH (E0 K).toAffine.Point M H, f s = f s' ↔
      (s' = s ∨ s' = aX α hαα s ∨ s' = bX β hβ s ∨ s' = bX β hβ (bX β hβ s) ∨
        s' = aX α hαα (bX β hβ s) ∨ s' = aX α hαα (bX β hβ (bX β hβ s))) := by
    intro s s'
    rw [hff]
    constructor
    · rintro ⟨γ, hγ, hss'⟩
      obtain ⟨m, hm, hmγ⟩ := hstab γ hγ
      have hminj : Function.Injective m := injective_six α β hαα hβ hm
      have hmem := forall_mem_of_forall_exists_heq γ m hmγ s s' hss'
      have hEq : mapX m hminj s = s' := mapX_eq_of_forall_mem m hminj s s' hmem
      rw [← hEq]
      exact mapX_six α β hαα hβ hm hminj s
    · intro h
      obtain ⟨m, hm, hs'⟩ := exists_six_of_mem α β hαα hβ s s' h
      obtain ⟨γ, hγ, hmγ⟩ := hsix m hm
      refine ⟨γ, hγ, fun T hT => ⟨m T, ?_, hmγ T⟩⟩
      rw [hs']; exact Set.mem_image_of_mem _ hT

  have hSG : ∀ p, p ∈ S ↔ ∃ s, f s = p :=
    fun p => ⟨fun hp => hSf p hp, fun ⟨s, hs⟩ => hs ▸ hfS s⟩
  obtain ⟨hsize, hodd, h12⟩ := Function.orbitCensus_of_dihedralThree_relations
    (aX α hαα) (bX β hβ) (aX_aX α hαα) (bX_bX_bX β hβ) (aX_bX α β hαα hβ hαβ) f hc S hSG

  set fib : Place K (qExpFunctionFieldC K (CohCarrier.GammaH M H)) → ℕ :=
    fun p => (Finset.univ.filter fun s' => f s' = p).card with hfib
  have hordF : ∀ s : XH (E0 K).toAffine.Point M H, (f s).ord x = (fib (f s) : ℤ) := by
    intro s
    rw [hord s, natCard_subtype_eq_card_filter]
  have hcongr' : ∀ n : ℕ, (S.filter fun Q => Q.ord x = (n : ℤ)) = S.filter fun p => fib p = n := by
    intro n
    apply Finset.filter_congr
    intro Q hQ
    obtain ⟨s, rfl⟩ := hSf Q hQ
    rw [hordF]; norm_cast
  have hcongr1 := hcongr' 1
  have hcongr2 := hcongr' 2
  have hcongr3 := hcongr' 3
  have hcongr6 := hcongr' 6
  simp only [Nat.cast_one, Nat.cast_ofNat] at hcongr1 hcongr2 hcongr3 hcongr6

  obtain ⟨hL1, hL2, hL3⟩ := CohCarrier.exists_bottomRow_eq_and_torsionOrbit_bottomRow_eq_iff M H
  have hXV : Nat.card (XH (V M) M H) = (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index :=
    natCard_XV hL1 hL2 hL3
  have hDC3 := natCard_doubleCoset_eq hL1 hL2 hL3 (Subgroup.zpowers (ModularGroup.S * ModularGroup.T))
    (by rw [← ST_pow_three]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 3)
  have hDC2 := natCard_doubleCoset_eq hL1 hL2 hL3 (Subgroup.zpowers ModularGroup.S)
    (by rw [← S_pow_two]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hB3 := card_mul_natCard_orbits (X := XH (V M) M H) 3 (ModularGroup.S * ModularGroup.T)
    (fun s => by rw [ST_pow_three, neg_one_smul'])
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB2 := card_mul_natCard_orbits (X := XH (V M) M H) 2 ModularGroup.S
    (fun s => by rw [S_pow_two, neg_one_smul'])

  obtain ⟨⟨P₁, hP₁, hcoβ⟩, ⟨P₂, hP₂, hcoα⟩⟩ :=
    AddCommGroup.exists_torsionBy_coords_of_dicyclic_relations M hM e α β hαα hβ hαβ
  have hP₁' : M • P₁ = 0 := by rw [← natCast_zsmul]; exact hP₁
  have hP₂' : M • P₂ = 0 := by rw [← natCast_zsmul]; exact hP₂
  have hcardX : Nat.card (XH (E0 K).toAffine.Point M H) = Nat.card (XH (V M) M H) :=
    natCard_XH_eq (H := H) β P₁ hP₁' hcoβ
  have hfixB : Nat.card {t : XH (E0 K).toAffine.Point M H // bX β hβ t = t} =
      Nat.card {s : XH (V M) M H // (ModularGroup.S * ModularGroup.T) • s = s} := by
    have h := natCard_fixed_eq (H := H) β P₁ hP₁' hcoβ (β_injective β hβ) nST (β_iota β hβ P₁ hP₁')
    simp only [nST_eq, neg_smul'] at h
    exact h
  have hfixA : Nat.card {t : XH (E0 K).toAffine.Point M H // aX α hαα t = t} =
      Nat.card {s : XH (V M) M H // ModularGroup.S • s = s} := by
    have h := natCard_fixed_eq (H := H) α P₂ hP₂' hcoα (α_injective α hαα) nS (α_iota α hαα P₂ hP₂')
    simp only [nS_eq, neg_smul'] at h
    exact h

  have htot : (Finset.univ : Finset (XH (E0 K).toAffine.Point M H)).card = ∑ p ∈ S, fib p :=
    Finset.card_eq_sum_card_fiberwise fun s _ => hfS s
  have hfour : ∀ p ∈ S, fib p = 1 ∨ fib p = 2 ∨ fib p = 3 ∨ fib p = 6 := by
    intro p hp
    obtain ⟨s, rfl⟩ := hSf p hp
    exact hsize s
  have hsum := sum_eq_of_mem_four S fib hfour
  have hNX : Nat.card (XH (E0 K).toAffine.Point M H) =
      (S.filter fun p => fib p = 1).card + 2 * (S.filter fun p => fib p = 2).card +
        3 * (S.filter fun p => fib p = 3).card + 6 * (S.filter fun p => fib p = 6).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, htot, hsum]
  have hFB : Nat.card {t : XH (E0 K).toAffine.Point M H // bX β hβ t = t} =
      (S.filter fun p => fib p = 1).card + 2 * (S.filter fun p => fib p = 2).card := by
    rw [natCard_subtype_eq_card_filter, ← h12]
  have hFA : Nat.card {t : XH (E0 K).toAffine.Point M H // aX α hαα t = t} =
      (S.filter fun p => fib p = 1).card + (S.filter fun p => fib p = 3).card := by
    rw [natCard_subtype_eq_card_filter, ← hodd, Finset.filter_or, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter.mpr fun p _ h1 h3 => by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro Q hQ
    obtain ⟨s, rfl⟩ := hSf Q hQ
    rw [hordF]
    rcases hsize s with h | h | h | h <;> simp [hfib] at h ⊢ <;> simp [h]
  ·
    rw [← hXV, ← hcardX, Nat.card_eq_fintype_card, ← Finset.card_univ, htot, Nat.cast_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨s, rfl⟩ := hSf Q hQ
    exact hordF s
  ·
    rw [hcongr1, hcongr2, hcongr3, hcongr6, hDC3]
    rw [← hcardX, ← hfixB, hNX, hFB] at hB3
    omega
  ·
    rw [hcongr1, hcongr2, hcongr3, hcongr6, hDC2]
    rw [← hcardX, ← hfixA, hNX, hFA] at hB2
    omega

end ModularCurve
