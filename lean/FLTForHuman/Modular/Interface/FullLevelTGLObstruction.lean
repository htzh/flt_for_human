/-
# The `tGL` obstruction on full-level fields

The translate matrix `tGL q u = !![1, u/q; 0, 1]` is not obtained by an inner
conjugation by an element of `SL(2, ℤ)`: the diagonal matrix conjugating it to
`T ^ u` is `heckeDiagMatrix q = !![q, 0; 0, 1]`, which has determinant `q ≠ 1`.
This module records the exact matrix identities, the resulting non-membership
of `tGL q u` in the `SL(2, ℤ)` deck group for `q > 1` and `q ∤ u`, and the
counterexample `M = 1, q = 2` to the proposal's claim that the diagonal
conjugate has degree ratio `q` over the inclusion.
-/
module

public import FLTForHuman.Modular.Interface.FullLevelPullback
public import FLTForHuman.Modular.Algebra.Gamma0Index
public import FLTForHuman.NumberTheory.ModularForms.CongruenceSubgroupLattice

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups

namespace ModularCurve.FullLevel

private theorem val_mapGL_real (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      !![((g 0 0 : ℤ) : ℝ), ((g 0 1 : ℤ) : ℝ);
          ((g 1 0 : ℤ) : ℝ), ((g 1 1 : ℤ) : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem val_mapGL_T_zpow (u : ℤ) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ u) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![1, (u : ℝ); 0, 1] := by
  rw [val_mapGL_real, ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The diagonal matrix `!![q,0;0,1]` conjugates `T ^ u` to `tGL q u` by its inverse:
`heckeDiagMatrix q⁻¹ * T ^ u * heckeDiagMatrix q = tGL q u`. -/
theorem heckeDiagMatrix_inv_mul_T_zpow_mul_heckeDiagMatrix
    (q : ℕ) [NeZero q] (u : ℤ) :
    (ModularForm.heckeDiagMatrix q)⁻¹ *
        (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ u)) *
        ModularForm.heckeDiagMatrix q =
      CuspForm.HeckeTGL.tGL q u := by
  suffices h : (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ u)) *
        ModularForm.heckeDiagMatrix q =
      ModularForm.heckeDiagMatrix q * CuspForm.HeckeTGL.tGL q u by
    have := congrArg (fun z => (ModularForm.heckeDiagMatrix q)⁻¹ * z) h
    simpa [mul_assoc] using this
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_mapGL_T_zpow,
    ModularForm.val_heckeDiagMatrix (NeZero.ne q), CuspForm.HeckeTGL.val_tGL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [show ((q : ℕ) : ℝ) ≠ 0 by exact_mod_cast NeZero.ne q]

/-- The other orientation: `heckeDiagMatrix q` itself conjugates `T ^ u` to
`T ^ (q * u)`, not to `tGL q u`. -/
theorem heckeDiagMatrix_mul_T_zpow_mul_inv
    (q : ℕ) [NeZero q] (u : ℤ) :
    ModularForm.heckeDiagMatrix q *
        (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ u)) *
        (ModularForm.heckeDiagMatrix q)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ ((q : ℤ) * u)) := by
  suffices h : ModularForm.heckeDiagMatrix q *
        (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ u)) =
      Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ ((q : ℤ) * u)) *
        ModularForm.heckeDiagMatrix q by
    have := congrArg (fun z => z * (ModularForm.heckeDiagMatrix q)⁻¹) h
    simpa [mul_assoc] using this
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_mapGL_T_zpow, val_mapGL_T_zpow,
    ModularForm.val_heckeDiagMatrix (NeZero.ne q)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For `q > 1` and `q ∤ u`, `tGL q u` is not the image of any element of
`SL(2, ℤ)`, hence not an element of the full-level deck group. -/
theorem not_exists_mapGL_eq_tGL {q : ℕ} [NeZero q] {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) :
    ¬ ∃ γ : SL(2, ℤ),
      (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) =
        CuspForm.HeckeTGL.tGL q u := by
  rintro ⟨γ, hγ⟩
  have h01 : ((γ 0 1 : ℤ) : ℝ) = (u : ℝ) / (q : ℝ) := by
    have hmat : ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
          !![1, (u : ℝ) / (q : ℝ); 0, 1] := by
      rw [hγ, CuspForm.HeckeTGL.val_tGL]
    rw [val_mapGL_real] at hmat
    exact congrFun (congrFun hmat 0) 1
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hmul : ((γ 0 1 : ℤ) : ℝ) * (q : ℝ) = (u : ℝ) := by
    rw [h01, div_mul_cancel₀ _ hq0]
  have hmulZ : γ 0 1 * (q : ℤ) = u := by
    exact_mod_cast hmul
  exact hu ⟨γ 0 1, by rw [← hmulZ, mul_comm]⟩

/-- When `q ∣ u`, `tGL q u` is in fact the deck element `T ^ (u / q)` (which lies in
every `Γ₁(M)`).  Thus the only cases not in `SL(2, ℤ)` are the cases `q ∤ u`. -/
theorem tGL_eq_mapGL_T_zpow_of_dvd {q : ℕ} [NeZero q] {u : ℤ}
    (h : (q : ℤ) ∣ u) :
    CuspForm.HeckeTGL.tGL q u =
      (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ (u / (q : ℤ))) : GL (Fin 2) ℝ) := by
  obtain ⟨c, rfl⟩ := h
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hdiv : ((q : ℤ) * c) / (q : ℤ) = c := Int.mul_ediv_cancel_left c hq0
  rw [hdiv]
  apply Units.ext
  rw [CuspForm.HeckeTGL.val_tGL, val_mapGL_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  have hqR : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

/-- For `q > 1`, `heckeDiagMatrix q` is not the image of any element of
`SL(2, ℤ)` because its determinant is `q`, not `1`. -/
theorem not_exists_mapGL_eq_heckeDiagMatrix {q : ℕ} (hq : 1 < q) :
    ¬ ∃ γ : SL(2, ℤ),
      (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) =
        ModularForm.heckeDiagMatrix q := by
  rintro ⟨γ, hγ⟩
  have hdet := congrArg (fun z : GL (Fin 2) ℝ => ((z.det : Units ℝ) : ℝ)) hγ
  rw [Matrix.SpecialLinearGroup.det_mapGL, Units.val_one,
    ModularForm.det_heckeDiagMatrix (by omega : q ≠ 0)] at hdet
  have hq1 : (q : ℝ) ≠ 1 := by
    exact_mod_cast (Nat.ne_of_gt hq)
  exact hq1 hdet.symm

/-- The diagonal conjugate is contained in `Γ₁(M)` (and in `Γ₀(M q)`). -/
theorem fullLevelDiagSubgroup_le_Gamma1 (M q : ℕ) [NeZero M] [NeZero q] :
    fullLevelDiagSubgroup M q ≤ CongruenceSubgroup.Gamma1 M := by
  rw [fullLevelDiagSubgroup_eq_inf]
  exact inf_le_left

/-- The diagonal conjugate is contained in `Γ₀(M q)`. -/
theorem fullLevelDiagSubgroup_le_Gamma0 (M q : ℕ) [NeZero M] [NeZero q] :
    fullLevelDiagSubgroup M q ≤ CongruenceSubgroup.Gamma0 (M * q) := by
  rw [fullLevelDiagSubgroup_eq_inf]
  exact inf_le_right

/-- In the basic case `M = 1`, `q = 2`, the diagonal conjugate is `Γ₀(2)`. -/
theorem fullLevelDiagSubgroup_one_two :
    fullLevelDiagSubgroup 1 2 = CongruenceSubgroup.Gamma0 2 := by
  have h1 : CongruenceSubgroup.Gamma1 1 = ⊤ := by
    ext γ
    simp only [Subgroup.mem_top, CongruenceSubgroup.Gamma1_mem]
    exact ⟨fun _ => trivial, fun _ =>
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  rw [fullLevelDiagSubgroup_eq_inf, h1, top_inf_eq]

/-- The degree ratio of the diagonal map over the inclusion map in the case
`M = 1`, `q = 2` is `[SL(2, ℤ) : Γ₀(2)] = 3`, not `q = 2`. -/
theorem fullLevelDiagSubgroup_one_two_index :
    (fullLevelDiagSubgroup 1 2).index = 3 := by
  rw [fullLevelDiagSubgroup_one_two]
  exact Modular.Algebra.Gamma0_two_index_eq_three

private lemma intCast_zmod_eq_one_iff_dvd (M : ℕ) (a : ℤ) :
    (a : ZMod M) = 1 ↔ (M : ℤ) ∣ a - 1 := by
  constructor
  · intro h
    have h' : ((a - 1 : ℤ) : ZMod M) = 0 := by
      rw [Int.cast_sub, h]; simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp h'
  · intro h
    have h' : ((a - 1 : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr h
    calc (a : ZMod M) = ((a - 1 : ℤ) : ZMod M) + 1 := by
          rw [Int.cast_sub, Int.cast_one]; ring
      _ = 1 := by rw [h', zero_add]

theorem gamma_le_conjGL_tGL (M q : ℕ) [NeZero M] [NeZero q] (u : ℤ) :
    CongruenceSubgroup.Gamma (M * q ^ 2) ≤
      CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma M)
        (CuspForm.HeckeTGL.tGL q u) := by
  intro γ hγ
  rw [CongruenceSubgroup.mem_conjGL]
  have hγm := (CongruenceSubgroup.Gamma_mem (N := M * q ^ 2)).mp hγ
  obtain ⟨h00,h01,h10,h11⟩ := hγm
  have h00d : ((M * q ^ 2 : ℕ) : ℤ) ∣ γ 0 0 - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (M * q ^ 2)).mp
    rw [Int.cast_sub, Int.cast_one, h00, sub_self]
  have h01d : ((M * q ^ 2 : ℕ) : ℤ) ∣ γ 0 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (M * q ^ 2)).mp
    exact h01
  have h10d : ((M * q ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (M * q ^ 2)).mp
    exact h10
  have h11d : ((M * q ^ 2 : ℕ) : ℤ) ∣ γ 1 1 - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (M * q ^ 2)).mp
    rw [Int.cast_sub, Int.cast_one, h11, sub_self]
  obtain ⟨a0, ha0⟩ := h00d
  obtain ⟨b0, hb0⟩ := h01d
  obtain ⟨c0, hc0⟩ := h10d
  obtain ⟨d0, hd0⟩ := h11d
  let ymat : Matrix (Fin 2) (Fin 2) ℤ :=
    !![1 + (M : ℤ) * (q : ℤ) * ((q : ℤ) * a0 + u * c0),
       (M : ℤ) * ((q : ℤ) ^ 2 * b0 + u * (q : ℤ) * (d0 - a0) - u ^ 2 * c0);
       (M : ℤ) * (q : ℤ) ^ 2 * c0,
       1 + (M : ℤ) * (q : ℤ) * ((q : ℤ) * d0 - u * c0)]
  let A : GL (Fin 2) ℝ := CuspForm.HeckeTGL.tGL q u *
    (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) *
    (CuspForm.HeckeTGL.tGL q u)⁻¹
  have hqR : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h00z : γ 0 0 = 1 + ((M * q ^ 2 : ℕ) : ℤ) * a0 := by linarith
  have h01z : γ 0 1 = ((M * q ^ 2 : ℕ) : ℤ) * b0 := by linarith
  have h10z : γ 1 0 = ((M * q ^ 2 : ℕ) : ℤ) * c0 := by linarith
  have h11z : γ 1 1 = 1 + ((M * q ^ 2 : ℕ) : ℤ) * d0 := by linarith
  have h00R : ((γ 0 0 : ℤ) : ℝ) = 1 + ((M : ℝ) * (q : ℝ) ^ 2) * (a0 : ℝ) := by
    rw [h00z]; push_cast; ring
  have h01R : ((γ 0 1 : ℤ) : ℝ) = ((M : ℝ) * (q : ℝ) ^ 2) * (b0 : ℝ) := by
    rw [h01z]; push_cast; ring
  have h10R : ((γ 1 0 : ℤ) : ℝ) = ((M : ℝ) * (q : ℝ) ^ 2) * (c0 : ℝ) := by
    rw [h10z]; push_cast; ring
  have h11R : ((γ 1 1 : ℤ) : ℝ) = 1 + ((M : ℝ) * (q : ℝ) ^ 2) * (d0 : ℝ) := by
    rw [h11z]; push_cast; ring
  have hA : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (ymat.map (Int.castRingHom ℝ)) := by
    change (((CuspForm.HeckeTGL.tGL q u *
      (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) *
      (CuspForm.HeckeTGL.tGL q u)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (ymat.map (Int.castRingHom ℝ)))
    rw [Units.val_mul, Units.val_mul, CuspForm.HeckeTGL.tGL_inv,
      CuspForm.HeckeTGL.val_tGL, CuspForm.HeckeTGL.val_tGL, val_mapGL_real]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ymat, h00R, h01R, h10R, h11R]
    all_goals
      field_simp [hqR]
      ring

  have hdetA : ((A.det : Units ℝ) : ℝ) = 1 := by
    have h1 : (CuspForm.HeckeTGL.tGL q u).det = (1 : Units ℝ) := by
      apply Units.ext
      simpa using CuspForm.HeckeTGL.det_tGL q u
    have h2 : (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ).det = (1 : Units ℝ) :=
      Matrix.SpecialLinearGroup.det_mapGL γ
    have h3 : ((CuspForm.HeckeTGL.tGL q u)⁻¹).det = (1 : Units ℝ) := by
      rw [map_inv, h1, inv_one]
    show ((((CuspForm.HeckeTGL.tGL q u *
      (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) *
      (CuspForm.HeckeTGL.tGL q u)⁻¹ : GL (Fin 2) ℝ)).det : Units ℝ) : ℝ) = 1
    rw [map_mul, map_mul, h1, h2, h3]
    simp
  have hdetAmat : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact hdetA
  have hdetYreal : ((ymat.det : ℤ) : ℝ) = 1 := by
    have hmap : ((ymat.det : ℤ) : ℝ) = (ymat.map (Int.castRingHom ℝ)).det := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) ymat)
    calc ((ymat.det : ℤ) : ℝ) = (ymat.map (Int.castRingHom ℝ)).det := hmap
      _ = ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [← hA]
      _ = 1 := hdetAmat
  have hdetY : ymat.det = 1 := by
    exact_mod_cast hdetYreal
  let y : SL(2, ℤ) := ⟨ymat, by simpa using hdetY⟩
  have hyM : y ∈ CongruenceSubgroup.Gamma M := by
    rw [CongruenceSubgroup.Gamma_mem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((ymat 0 0 : ℤ) : ZMod M) = 1
      rw [intCast_zmod_eq_one_iff_dvd]
      refine ⟨(q : ℤ) * ((q : ℤ) * a0 + u * c0), ?_⟩
      simp [ymat]
      try ring
    · change ((ymat 0 1 : ℤ) : ZMod M) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨(q : ℤ) ^ 2 * b0 + u * (q : ℤ) * (d0 - a0) - u ^ 2 * c0, ?_⟩
      simp [ymat]
      try ring
    · change ((ymat 1 0 : ℤ) : ZMod M) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨(q : ℤ) ^ 2 * c0, ?_⟩
      simp [ymat]
      try ring
    · change ((ymat 1 1 : ℤ) : ZMod M) = 1
      rw [intCast_zmod_eq_one_iff_dvd]
      refine ⟨(q : ℤ) * ((q : ℤ) * d0 - u * c0), ?_⟩
      simp [ymat]
      try ring
  have hyval : ((Matrix.SpecialLinearGroup.mapGL ℝ y : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = (ymat.map (Int.castRingHom ℝ)) := by
    rw [val_mapGL_real]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [y, ymat]
  refine ⟨y, hyM, ?_⟩
  apply Units.ext
  exact hyval.trans hA.symm

/-- The inverse orientation: `tGL q u⁻¹` also carries `Γ(M q²)` into the conjugate
of `Γ(M)`. -/
theorem gamma_le_conjGL_tGL_inv (M q : ℕ) [NeZero M] [NeZero q] (u : ℤ) :
    CongruenceSubgroup.Gamma (M * q ^ 2) ≤
      CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma M)
        (CuspForm.HeckeTGL.tGL q u)⁻¹ := by
  have h := gamma_le_conjGL_tGL M q (-u)
  rwa [← CuspForm.HeckeTGL.tGL_inv q u] at h

/-- For `q ∣ M`, the relative index of the diagonal conjugate in `Γ₁(M)` is `q`:
the `q`-factor in the degree ratio of `fullLevelDiagHom` over `fullLevelIncludeHom`. -/
theorem fullLevelDiagSubgroup_relIndex_Gamma1_of_dvd (M q : ℕ) [NeZero M] [NeZero q]
    (hq : q ∣ M) :
    (fullLevelDiagSubgroup M q).relIndex (CongruenceSubgroup.Gamma1 M) = q := by
  rw [fullLevelDiagSubgroup_eq_inf]
  exact CongruenceSubgroup.relIndex_gamma1_inf_gamma0_mul_of_dvd M q hq

end ModularCurve.FullLevel
