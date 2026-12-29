/-
# The `Γ_H(M q, ker)` dictionary and the `tGL` normalizer

The level-`M q` group `Γ_H(M q, H)` with `H = ker ((ℤ/(M q))ˣ → (ℤ/M)ˣ)` is exactly
`Γ₁(M) ⊓ Γ₀(M q)` (the diagonal conjugate of `Γ₁(M)` by `heckeDiagMatrix q`).  This
module records:

* `diagKernel` and `fullLevelDiagSubgroup_eq_gammaH`: the exact subgroup identity
  `fullLevelDiagSubgroup M q = Γ_H(M q, diagKernel M q)`, and its entrywise
  interpretation `mem_gammaH_diagKernel_iff` (lower-left `0 mod M q`, lower-right
  `1 mod M`);
* `gammaH_le_Gamma1`: `Γ_H(M q, diagKernel M q) ≤ Γ₁(M)`;
* `gammaH_le_conjGL_tGL_of_dvd` and `gammaH_le_conjGL_tGL_inv_of_dvd`: for `q ∣ M`,
  `tGL q u` normalizes `Γ_H(M q, diagKernel M q)` (both conjugation directions);
  `conjGL_gammaH_tGL_eq` / `conjGL_gammaH_tGL_inv_eq` record the equality;
* `restrictToGammaH`, `diagSlashCusp`, `tGLSlashCusp`: for `F ∈ S_k(Γ₁(M))`, the forms
  `F`, `F ∣[k] heckeDiagMatrix q`, and (for `q ∣ M`) `F ∣[k] tGL q u` are cusp forms
  for `Γ_H(M q, diagKernel M q)`, with their underlying slash functions;
* `xHTopFunctionFieldC_bot_mul_eq_diagKernel`, `xHTopLBC_bot_mul_eq_diagKernel`,
  `xHTopEquivXH`: `XHTop M ⊥ (M q)` and `XH (M q) (diagKernel M q)` are the same
  function field over `ℚ` and over `ℂ`.

The dictionary `periodNormalizedEquiv` and pairing `xhHermitianPair` are already
available for every `Γ_H(M q, H)` with `[NeZero (M q)]`.  What is not proved here is a
field automorphism for `tGL q u` on `XH (M q) (diagKernel M q)`, the compatibility of
the period dictionary with `tGL`/diagonal slash, and the character orthogonality step
on `FirstKind`; see `topics/hecke/TOPIC-rebuild-3-weight-two-switch.md` §6.11.
-/
module

public import FLTForHuman.Modular.Interface.FullLevelTGLObstruction
public import FLTForHuman.ModularCurve.XH.FunctionFieldComap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace ModularCurve.FullLevel
open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Pointwise ConjAct
open ConjAct

private theorem val_mapGL_real (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      !![((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) : ℝ),
          ((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ)) : ℝ);
          ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ),
          ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

abbrev diagKernel (M q : ℕ) : Subgroup (ZMod (M * q))ˣ :=
  (⊥ : Subgroup (ZMod M)ˣ).comap (ZMod.unitsMap (dvd_mul_right M q))

lemma diagKernel_eq_ker (M q : ℕ) :
    diagKernel M q = (ZMod.unitsMap (dvd_mul_right M q)).ker := rfl

theorem fullLevelDiagSubgroup_eq_gammaH (M q : ℕ) [NeZero M] [NeZero q] :
    fullLevelDiagSubgroup M q = CohCarrier.GammaH (M * q) (diagKernel M q) := by
  rw [fullLevelDiagSubgroup_eq_inf, ← CohCarrier.GammaH_bot M]
  exact CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap M q ⊥

lemma mem_gammaH_diagKernel_iff (M q : ℕ) [NeZero M] [NeZero q]
    (A : SL(2, ℤ)) :
    A ∈ CohCarrier.GammaH (M * q) (diagKernel M q) ↔
      ((M * q : ℕ) : ℤ) ∣ (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ∧
        (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod M) = 1 := by
  rw [CohCarrier.mem_GammaH_iff]
  constructor
  · rintro ⟨hA0, hH⟩
    refine ⟨?_, ?_⟩
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (M * q)).mp
        (Gamma0_mem.mp hA0)
    · rw [Subgroup.mem_comap] at hH
      have hH0 : (ZMod.unitsMap (dvd_mul_right M q)) (CohCarrier.gamma0Units (M * q) ⟨A, hA0⟩) = 1 := by
        simpa [Subgroup.mem_bot] using hH
      have h1 := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hH0
      simpa [ZMod.unitsMap_val, CohCarrier.val_gamma0Units, Gamma0Map] using h1
  · rintro ⟨h10, h11⟩
    have hA0 : A ∈ Gamma0 (M * q) := by
      rw [Gamma0_mem]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (M * q)).mpr h10
    refine ⟨hA0, ?_⟩
    rw [Subgroup.mem_comap]
    have hH0 : (ZMod.unitsMap (dvd_mul_right M q)) (CohCarrier.gamma0Units (M * q) ⟨A, hA0⟩) = 1 := by
      apply Units.ext
      simpa [ZMod.unitsMap_val, CohCarrier.val_gamma0Units, Gamma0Map] using h11
    simpa [Subgroup.mem_bot] using hH0

-- plus orientation
lemma gammaH_le_conjGL_tGL_of_dvd (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (u : ℤ) :
    CohCarrier.GammaH (M * q) (diagKernel M q) ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH (M * q) (diagKernel M q))
        (CuspForm.HeckeTGL.tGL q u) := by
  intro A hA
  rw [CongruenceSubgroup.mem_conjGL]
  obtain ⟨h10, h11⟩ := (mem_gammaH_diagKernel_iff M q A).mp hA
  obtain ⟨c0, hc0⟩ := h10
  have hM_dvd : (M : ℤ) ∣ (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) -
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) := by
    have hdet : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) *
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) -
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) *
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) = 1 := by
      have := A.det_coe
      rw [Matrix.det_fin_two] at this
      exact this
    have hcM : (M : ℤ) ∣ ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) := by
      refine ⟨(q : ℤ) * c0, ?_⟩
      rw [hc0]
      push_cast
      ring
    have hcmod : (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hcM
    have hdiff : (((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) -
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℤ)) : ZMod M) = 0 := by
      have hdetz := congrArg (fun z : ℤ => (z : ZMod M)) hdet
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at hdetz
      -- h11 : d = 1 in ZMod M
      have h11' : (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod M) = 1 := h11
      rw [h11', hcmod] at hdetz
      have ha : (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M) = 1 := by
        simpa using hdetz
      rw [Int.cast_sub, h11', ha, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hdiff
  have hq_dvd_diff : (q : ℤ) ∣ (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) -
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) := by
    have hqMZ : (q : ℤ) ∣ (M : ℤ) := by exact_mod_cast hqM
    exact hqMZ.trans hM_dvd
  obtain ⟨s, hs⟩ := hq_dvd_diff
  let k : ℤ := ((M / q : ℕ) : ℤ)
  let ymat : Matrix (Fin 2) (Fin 2) ℤ :=
    !![(((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) + u * (M : ℤ) * c0,
       (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ)) + u * s - u ^ 2 * k * c0;
       (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)),
       (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) - u * (M : ℤ) * c0]
  have hqR : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hMqR : ((M : ℝ)) = (((M / q : ℕ) : ℝ)) * (q : ℝ) := by
    have h : (M / q : ℕ) * q = M := Nat.div_mul_cancel hqM
    have h' : (((M / q : ℕ) : ℝ) * (q : ℝ)) = (M : ℝ) := by exact_mod_cast h
    exact h'.symm
  have hc0R : ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ) = (M : ℝ) * (q : ℝ) * (c0 : ℝ) := by
    rw [hc0]; push_cast; ring
  have hsR : (((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) : ℝ) -
      ((((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) : ℝ)) = (q : ℝ) * (s : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hs
    simpa [Int.cast_sub, Int.cast_mul] using h
  have hd1 : ((u : ℝ) / (q : ℝ)) * ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ) =
      (u : ℝ) * (M : ℝ) * (c0 : ℝ) := by
    rw [hc0]; push_cast; field_simp [hqR]; try ring
  have hd2 : ((u : ℝ) / (q : ℝ)) *
      (((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) : ℝ) -
        ((((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) : ℝ)) = (u : ℝ) * (s : ℝ) := by
    rw [hsR]; field_simp [hqR]; try ring
  have hd3 : ((u : ℝ) / (q : ℝ)) ^ 2 *
      ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ) =
      (u : ℝ) ^ 2 * (k : ℝ) * (c0 : ℝ) := by
    rw [hc0]; push_cast
    simp only [k]
    rw [hMqR]
    field_simp [hqR]
    simp only [Int.cast_natCast]
    ring
  have hmat : ((CuspForm.HeckeTGL.tGL q u *
      (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) *
      (CuspForm.HeckeTGL.tGL q u)⁻¹ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = (ymat.map (Int.castRingHom ℝ)) := by
    rw [Units.val_mul, Units.val_mul, CuspForm.HeckeTGL.tGL_inv,
      CuspForm.HeckeTGL.val_tGL, CuspForm.HeckeTGL.val_tGL, val_mapGL_real]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [ymat, Matrix.mul_apply, Fin.sum_univ_two, hd1, -Nat.cast_div]
      · simp [ymat, Matrix.mul_apply, Fin.sum_univ_two, -Nat.cast_div]
        have hkey :
            (((((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) : ℝ) +
                ((u : ℝ) / (q : ℝ)) * ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ)) *
              (-(u : ℝ) / (q : ℝ)) +
            (((((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ)) : ℝ) +
                ((u : ℝ) / (q : ℝ)) * ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) : ℝ)) =
            ((((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ)) : ℝ) +
              ((u : ℝ) / (q : ℝ)) * (((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) : ℝ) -
                ((((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)) : ℝ)) -
              ((u : ℝ) / (q : ℝ)) ^ 2 * ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ) := by
          ring
        rw [hkey, hd2, hd3]
    · fin_cases j
      · simp [ymat, Matrix.mul_apply, Fin.sum_univ_two, -Nat.cast_div]
      · simp [ymat, Matrix.mul_apply, Fin.sum_univ_two, -Nat.cast_div]
        have hkey : ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ) * (-(u : ℝ) / (q : ℝ)) +
            ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) : ℝ) =
            ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) : ℝ) -
              ((u : ℝ) / (q : ℝ)) * ((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)) : ℝ) := by
          ring
        rw [hkey, hd1]
  have hdetY : ymat.det = 1 := by
    have hdetT : ((CuspForm.HeckeTGL.tGL q u).det) = (1 : Units ℝ) := by
      apply Units.ext; simpa using CuspForm.HeckeTGL.det_tGL q u
    have hdetA : ((Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ).det) = (1 : Units ℝ) :=
      Matrix.SpecialLinearGroup.det_mapGL A
    have hdetTi : ((CuspForm.HeckeTGL.tGL q u)⁻¹).det = (1 : Units ℝ) := by
      rw [map_inv, hdetT, inv_one]
    have hL : (((CuspForm.HeckeTGL.tGL q u *
        (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) *
        (CuspForm.HeckeTGL.tGL q u)⁻¹ : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, map_mul, hdetT, hdetA, hdetTi]
      simp
    have hY : ((ymat.map (Int.castRingHom ℝ)).det) = 1 := by rw [← hmat]; exact hL
    have hmapdet : ((ymat.det : ℤ) : ℝ) = (ymat.map (Int.castRingHom ℝ)).det := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) ymat)
    have : ((ymat.det : ℤ) : ℝ) = 1 := by rw [hmapdet, hY]
    exact_mod_cast this
  let y : SL(2, ℤ) := ⟨ymat, by simpa using hdetY⟩
  have hyH : y ∈ CohCarrier.GammaH (M * q) (diagKernel M q) := by
    rw [mem_gammaH_diagKernel_iff]
    refine ⟨?_, ?_⟩
    · change ((M * q : ℕ) : ℤ) ∣ ymat 1 0
      show ((M * q : ℕ) : ℤ) ∣ ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)
      exact hc0 ▸ dvd_mul_right _ _
    · change (((ymat 1 1 : ℤ)) : ZMod M) = 1
      show ((((((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)) - u * (M : ℤ) * c0 : ℤ)) : ZMod M) = 1
      rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
      have : (((u : ZMod M) * (M : ZMod M)) * (c0 : ZMod M)) = 0 := by
        simp
      rw [h11, this, sub_zero]
  refine ⟨y, hyH, ?_⟩
  apply Units.ext
  have hyval : ((Matrix.SpecialLinearGroup.mapGL ℝ y : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = (ymat.map (Int.castRingHom ℝ)) := by
    rw [val_mapGL_real]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [y, ymat]
  exact hyval.trans hmat.symm

lemma coe_le_conj_of_le_conjGL_local {Γ Γ' : Subgroup SL(2, ℤ)} {g : GL (Fin 2) ℝ}
    (h : Γ' ≤ CongruenceSubgroup.conjGL Γ g) :
    ((Γ' : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct g⁻¹ • ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) := by
  change Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) Γ' ≤ _
  rw [Subgroup.map_le_iff_le_comap]
  exact h

lemma gammaH_le_conjGL_tGL_inv_of_dvd (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (u : ℤ) :
    CohCarrier.GammaH (M * q) (diagKernel M q) ≤
      CongruenceSubgroup.conjGL (CohCarrier.GammaH (M * q) (diagKernel M q))
        (CuspForm.HeckeTGL.tGL q u)⁻¹ := by
  have h := gammaH_le_conjGL_tGL_of_dvd M q hqM (-u)
  rwa [← CuspForm.HeckeTGL.tGL_inv q u] at h

lemma gammaH_le_Gamma1 (M q : ℕ) [NeZero M] [NeZero q] :
    CohCarrier.GammaH (M * q) (diagKernel M q) ≤ CongruenceSubgroup.Gamma1 M := by
  rw [← fullLevelDiagSubgroup_eq_gammaH M q]
  exact fullLevelDiagSubgroup_le_Gamma1 M q

noncomputable def restrictToGammaH (M q : ℕ) [NeZero M] [NeZero q] {k : ℤ}
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) k) :
    CuspForm (CohCarrier.GammaH (M * q) (diagKernel M q)) k :=
  ModularCurve.OmegaGammaHCharZeroProof.restrictCusp
    (Subgroup.map_mono (gammaH_le_Gamma1 M q)) F

lemma coe_restrictToGammaH (M q : ℕ) [NeZero M] [NeZero q] {k : ℤ}
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) k) :
    (⇑(restrictToGammaH M q F) : ℍ → ℂ) = ⇑F := rfl

noncomputable def diagSlashCusp (M q : ℕ) [NeZero M] [NeZero q] {k : ℤ}
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) k) :
    CuspForm (CohCarrier.GammaH (M * q) (diagKernel M q)) k := by
  have hleSL : CohCarrier.GammaH (M * q) (diagKernel M q) ≤
      CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma1 M)
        (ModularForm.heckeDiagMatrix q) := by
    rw [← fullLevelDiagSubgroup_eq_gammaH M q]
    rfl
  have hle := coe_le_conj_of_le_conjGL_local hleSL
  exact ModularCurve.OmegaGammaHCharZeroProof.restrictCusp hle
    (CuspForm.translate F (ModularForm.heckeDiagMatrix q))

lemma coe_diagSlashCusp (M q : ℕ) [NeZero M] [NeZero q] {k : ℤ}
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) k) :
    (⇑(diagSlashCusp M q F) : ℍ → ℂ) =
      (⇑F : ℍ → ℂ) ∣[k] ModularForm.heckeDiagMatrix q := by
  unfold diagSlashCusp
  rw [ModularCurve.OmegaGammaHCharZeroProof.coe_restrictCusp]
  rfl

noncomputable def tGLSlashCusp (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (u : ℤ) {k : ℤ}
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) k) :
    CuspForm (CohCarrier.GammaH (M * q) (diagKernel M q)) k := by
  have hconj : CohCarrier.GammaH (M * q) (diagKernel M q) ≤
      CongruenceSubgroup.conjGL (CongruenceSubgroup.Gamma1 M)
        (CuspForm.HeckeTGL.tGL q u) := by
    intro A hA
    rw [CongruenceSubgroup.mem_conjGL]
    obtain ⟨y, hyH, hyval⟩ :=
      (CongruenceSubgroup.mem_conjGL.mp
        (gammaH_le_conjGL_tGL_of_dvd M q hqM u hA))
    exact ⟨y, gammaH_le_Gamma1 M q hyH, hyval⟩
  have hle := coe_le_conj_of_le_conjGL_local hconj
  exact ModularCurve.OmegaGammaHCharZeroProof.restrictCusp hle
    (CuspForm.translate F (CuspForm.HeckeTGL.tGL q u))

lemma coe_tGLSlashCusp (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (u : ℤ) {k : ℤ}
    (F : CuspForm (CongruenceSubgroup.Gamma1 M) k) :
    (⇑(tGLSlashCusp M q hqM u F) : ℍ → ℂ) =
      (⇑F : ℍ → ℂ) ∣[k] CuspForm.HeckeTGL.tGL q u := by
  unfold tGLSlashCusp
  rw [ModularCurve.OmegaGammaHCharZeroProof.coe_restrictCusp]
  rfl


theorem xHTopFunctionFieldC_bot_mul_eq_diagKernel (M q : ℕ) [NeZero M] [NeZero q] :
    ModularCurve.xHTopFunctionFieldC ℚ M ⊥ (M * q) =
      ModularCurve.xHFunctionField (M * q) (diagKernel M q) :=
  ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap M q ⊥

theorem xHTopLBC_bot_mul_eq_diagKernel (M q : ℕ) [NeZero M] [NeZero q] :
    ModularCurve.laurentBaseChange ℂ (ModularCurve.xHTopFunctionFieldC ℚ M ⊥ (M * q)) =
      ModularCurve.laurentBaseChange ℂ
        (ModularCurve.xHFunctionField (M * q) (diagKernel M q)) := by
  rw [xHTopFunctionFieldC_bot_mul_eq_diagKernel M q]

noncomputable def xHTopEquivXH (M q : ℕ) [NeZero M] [NeZero q] :
    XHTop M ⊥ (M * q) ≃ₐ[ℂ] XH (M * q) (diagKernel M q) :=
  IntermediateField.equivOfEq (xHTopLBC_bot_mul_eq_diagKernel M q)




theorem conjGL_gammaH_tGL_eq (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (u : ℤ) :
    CongruenceSubgroup.conjGL (CohCarrier.GammaH (M * q) (diagKernel M q))
        (CuspForm.HeckeTGL.tGL q u) =
      CohCarrier.GammaH (M * q) (diagKernel M q) := by
  refine le_antisymm ?_ (gammaH_le_conjGL_tGL_of_dvd M q hqM u)
  intro A hA
  rw [CongruenceSubgroup.mem_conjGL] at hA
  obtain ⟨y, hyH, hyval⟩ := hA
  have hyinv := gammaH_le_conjGL_tGL_inv_of_dvd M q hqM u hyH
  rw [CongruenceSubgroup.mem_conjGL] at hyinv
  obtain ⟨z, hzH, hzval⟩ := hyinv
  have hzA_GL : ((z : SL(2, ℤ)) : GL (Fin 2) ℝ) = ((A : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [hzval, hyval]
    group
  have hzA : z = A := by
    apply Matrix.SpecialLinearGroup.mapGL_injective (R := ℤ) (S := ℝ)
    exact hzA_GL
  exact hzA ▸ hzH

theorem conjGL_gammaH_tGL_inv_eq (M q : ℕ) [NeZero M] [NeZero q]
    (hqM : q ∣ M) (u : ℤ) :
    CongruenceSubgroup.conjGL (CohCarrier.GammaH (M * q) (diagKernel M q))
        (CuspForm.HeckeTGL.tGL q u)⁻¹ =
      CohCarrier.GammaH (M * q) (diagKernel M q) := by
  have h := conjGL_gammaH_tGL_eq M q hqM (-u)
  rwa [← CuspForm.HeckeTGL.tGL_inv q u] at h
end ModularCurve.FullLevel
