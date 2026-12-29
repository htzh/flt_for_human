/-
  The cuspidal Hecke representation: the image of the polynomial Hecke algebra
  `HeckeAlg = ℤ[X_ℓ]` in `End_ℂ(CuspForm (Γ₀(N)) 2)`.

  `cuspHeckeGen ℓ` is the `T_ℓ`/`U_ℓ` generator according to whether `ℓ ∣ N`;
  `cuspHeckeAeval` is the `ℤ`-algebra map it induces, `range_cuspHeckeGen` and
  `cuspHeckeAeval_range` identify the image with the Hecke algebra
  `CuspForm.heckeAlgebra N 2 ∅`, and `cuspHeckeRep` is the resulting ring map.
  `dualHeckeRep` is its transpose on the `ℂ`-dual (the space the period lattice
  lives in), `PeriodLatticeHeckeStable` is the stability statement for the
  period lattice, and the `periodLatticeRestrict*`/`periodLatticeHeckeEnd`/
  `periodLatticeModule` block turns a stability proof into a `HeckeAlg`-module
  structure on `periodLattice N`.

  Port home: new module, split off from
  `ModularForms/EichlerShimura/PeriodIntegral.lean`, which already carries the
  pin's `Period` section (the first 22 public declarations, statement-hash
  matched) and deliberately did not port this Hecke half.  The pin module also
  imports `Def_HeckeGalois_EichlerShimura`; that import is **not** reproduced —
  the declarations here use only `HeckeAlg`, `heckeGen` (from
  `ModularCurve/Defs/HeckeModule.lean`) and `CuspForm.heckeAlgebra` (from
  `ModularForms/HeckeAlgebra.lean`), exactly as the pin's proofs do.

  FLT provenance, pinned `aa2d8b3`:
  `Definitions/Def_ModularCurve_PeriodLattice.lean:110–292` (the pin's `Hecke`
  section).
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/Definitions/Def_ModularCurve_PeriodLattice.lean

  spec-pin: Definitions/Def_ModularCurve_PeriodLattice.lean
-/
module

public import FLTForHuman.ModularForms.EichlerShimura.PeriodIntegral
public import FLTForHuman.ModularForms.HeckeAlgebra
public import FLTForHuman.ModularCurve.Defs.HeckeModule

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane

open scoped MatrixGroups

namespace ModularCurve

section Hecke

variable (N : ℕ) [NeZero N]

def cuspHeckeGen (ℓ : Nat.Primes) : CuspForm.heckeAlgebra N 2 (∅ : Set ℕ) :=
  if h : (ℓ : ℕ) ∣ N then CuspForm.heckeAlgebra.U (S := (∅ : Set ℕ)) ℓ.prop h (Set.notMem_empty _)
  else CuspForm.heckeAlgebra.T (S := (∅ : Set ℕ)) ℓ.prop h (Set.notMem_empty _)

theorem cuspHeckeGen_of_dvd (ℓ : Nat.Primes) (h : (ℓ : ℕ) ∣ N) :
    (cuspHeckeGen N ℓ : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) =
      CuspForm.heckeULin 2 h := by
  rw [cuspHeckeGen, dite_eq_left h]; rfl

theorem cuspHeckeGen_of_not_dvd (ℓ : Nat.Primes) (h : ¬ (ℓ : ℕ) ∣ N) :
    (cuspHeckeGen N ℓ : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) =
      CuspForm.heckeTLin 2 ℓ.prop h := by
  rw [cuspHeckeGen, dite_eq_right h]; rfl

def cuspHeckeAeval : HeckeAlg →ₐ[ℤ] CuspForm.heckeAlgebra N 2 (∅ : Set ℕ) :=
  MvPolynomial.aeval (cuspHeckeGen N)

@[simp] theorem cuspHeckeAeval_heckeGen (ℓ : Nat.Primes) :
    cuspHeckeAeval N (heckeGen ℓ) = cuspHeckeGen N ℓ :=
  MvPolynomial.aeval_X _ ℓ

theorem range_cuspHeckeGen : Set.range (cuspHeckeGen N) =
    {x : CuspForm.heckeAlgebra N 2 (∅ : Set ℕ) |
      (x : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) ∈
        CuspForm.heckeGenerators N 2 (∅ : Set ℕ)} := by
  ext x
  constructor
  · rintro ⟨ℓ, rfl⟩
    by_cases h : (ℓ : ℕ) ∣ N
    · rw [Set.mem_ofPred_eq, cuspHeckeGen_of_dvd N ℓ h]
      exact CuspForm.heckeULin_mem_heckeGenerators ℓ.prop h (Set.notMem_empty _)
    · rw [Set.mem_ofPred_eq, cuspHeckeGen_of_not_dvd N ℓ h]
      exact CuspForm.heckeTLin_mem_heckeGenerators ℓ.prop h (Set.notMem_empty _)
  · rintro (⟨ℓ, hℓ, hℓN, -, hx⟩ | ⟨q, hqN, hq, -, hx⟩)
    · refine ⟨⟨ℓ, hℓ⟩, Subtype.ext ?_⟩
      rw [hx]; exact cuspHeckeGen_of_not_dvd N ⟨ℓ, hℓ⟩ hℓN
    · refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
      rw [hx]; exact cuspHeckeGen_of_dvd N ⟨q, hq⟩ hqN

theorem cuspHeckeAeval_range : (cuspHeckeAeval N).range = ⊤ := by
  rw [cuspHeckeAeval, ← Algebra.adjoin_range_eq_range_aeval, range_cuspHeckeGen]
  set H := CuspForm.heckeAlgebra N 2 (∅ : Set ℕ)
  apply Subalgebra.map_injective (f := H.val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  have himg : (H.val : H → Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) ''
      {x : H | (x : Module.End ℂ _) ∈ CuspForm.heckeGenerators N 2 (∅ : Set ℕ)} =
      CuspForm.heckeGenerators N 2 (∅ : Set ℕ) := by
    ext T
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hT
      exact ⟨⟨T, Algebra.subset_adjoin hT⟩, hT, rfl⟩
  rw [himg]
  rfl

def cuspHeckeRep : HeckeAlg →+* Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) :=
  ((CuspForm.heckeAlgebra N 2 (∅ : Set ℕ)).val.comp (cuspHeckeAeval N)).toRingHom

theorem cuspHeckeRep_apply (t : HeckeAlg) :
    cuspHeckeRep N t = (cuspHeckeAeval N t : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) :=
  rfl

theorem cuspHeckeRep_heckeGen (ℓ : Nat.Primes) :
    cuspHeckeRep N (heckeGen ℓ) = (cuspHeckeGen N ℓ : Module.End ℂ _) := by
  rw [cuspHeckeRep_apply, cuspHeckeAeval_heckeGen]

theorem cuspHeckeRep_mem (t : HeckeAlg) : cuspHeckeRep N t ∈ CuspForm.heckeAlgebra N 2 (∅ : Set ℕ) :=
  (cuspHeckeAeval N t).2

theorem range_cuspHeckeRep :
    Set.range (cuspHeckeRep N) = (CuspForm.heckeAlgebra N 2 (∅ : Set ℕ) : Set _) := by
  ext T
  constructor
  · rintro ⟨t, rfl⟩; exact cuspHeckeRep_mem N t
  · intro hT
    have : (⟨T, hT⟩ : CuspForm.heckeAlgebra N 2 (∅ : Set ℕ)) ∈ (cuspHeckeAeval N).range := by
      rw [cuspHeckeAeval_range]; trivial
    obtain ⟨t, ht⟩ := this
    exact ⟨t, congrArg Subtype.val ht⟩

theorem cuspHeckeRep_comm (s t : HeckeAlg) :
    cuspHeckeRep N s * cuspHeckeRep N t = cuspHeckeRep N t * cuspHeckeRep N s := by
  rw [← map_mul, ← map_mul, mul_comm]

def dualHeckeRep : HeckeAlg →+* Module.End ℂ (Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) where
  toFun t := (cuspHeckeRep N t).dualMap
  map_one' := by rw [map_one]; exact LinearMap.dualMap_id
  map_mul' s t := by
    rw [mul_comm s t, map_mul]
    exact (LinearMap.dualMap_comp_dualMap (cuspHeckeRep N s) (cuspHeckeRep N t)).symm
  map_zero' := by
    rw [map_zero]; exact map_zero (Module.Dual.transpose (R := ℂ))
  map_add' s t := by
    rw [map_add]; exact map_add (Module.Dual.transpose (R := ℂ)) _ _

theorem dualHeckeRep_apply (t : HeckeAlg) :
    dualHeckeRep N t = (cuspHeckeRep N t).dualMap := rfl

@[simp] theorem dualHeckeRep_apply_apply (t : HeckeAlg)
    (φ : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2))
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    dualHeckeRep N t φ f = φ (cuspHeckeRep N t f) := rfl

theorem dualHeckeRep_C (a : ℤ) (φ : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) :
    dualHeckeRep N (MvPolynomial.C a) φ = a • φ := by
  ext f
  rw [dualHeckeRep_apply_apply, ← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast,
    Module.End.intCast_apply, map_zsmul, LinearMap.smul_apply]

def PeriodLatticeHeckeStable : Prop :=
  ∀ (ℓ : Nat.Primes) (x : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)),
    x ∈ periodLattice N → dualHeckeRep N (heckeGen ℓ) x ∈ periodLattice N

variable {N}

theorem periodLattice_stable_of (h : PeriodLatticeHeckeStable N) (t : HeckeAlg)
    (x : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) (hx : x ∈ periodLattice N) :
    dualHeckeRep N t x ∈ periodLattice N := by
  induction t using MvPolynomial.induction_on generalizing x with
  | C a => rw [dualHeckeRep_C]; exact Submodule.smul_mem _ a hx
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hp x hx) (hq x hx)
  | mul_X p ℓ hp =>
    rw [map_mul, Module.End.mul_apply]
    exact hp _ (h ℓ x hx)

variable (N)

def periodLatticeRestrict (h : PeriodLatticeHeckeStable N) (t : HeckeAlg) :
    Module.End ℤ (periodLattice N) :=
  ((dualHeckeRep N t).toAddMonoidHom.toIntLinearMap).restrict
    (fun x hx => periodLattice_stable_of h t x hx)

@[simp] theorem coe_periodLatticeRestrict_apply (h : PeriodLatticeHeckeStable N) (t : HeckeAlg)
    (x : periodLattice N) :
    ((periodLatticeRestrict N h t x : periodLattice N) : Module.Dual ℂ _) = dualHeckeRep N t x :=
  rfl

def periodLatticeRestrictHom (h : PeriodLatticeHeckeStable N) :
    HeckeAlg →+* Module.End ℤ (periodLattice N) where
  toFun := periodLatticeRestrict N h
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' s t := LinearMap.ext fun x => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_add' s t := LinearMap.ext fun x => Subtype.ext (by simp)

open Classical in

def periodLatticeHeckeEnd : HeckeAlg →+* Module.End ℤ (periodLattice N) :=
  if h : PeriodLatticeHeckeStable N then periodLatticeRestrictHom N h
  else (Int.castRingHom (Module.End ℤ (periodLattice N))).comp
    (MvPolynomial.eval₂Hom (Int.castRingHom ℤ) (0 : Nat.Primes → ℤ))

variable {N}

theorem coe_periodLatticeHeckeEnd_apply (h : PeriodLatticeHeckeStable N) (t : HeckeAlg)
    (x : periodLattice N) :
    ((periodLatticeHeckeEnd N t x : periodLattice N) : Module.Dual ℂ _) = dualHeckeRep N t x := by
  have e : periodLatticeHeckeEnd N = periodLatticeRestrictHom N h := dite_eq_left h
  rw [e]; rfl

theorem periodLatticeHeckeEnd_of_not (h : ¬ PeriodLatticeHeckeStable N) (t : HeckeAlg)
    (x : periodLattice N) :
    periodLatticeHeckeEnd N t x = MvPolynomial.constantCoeff t • x := by
  have e : periodLatticeHeckeEnd N = (Int.castRingHom (Module.End ℤ (periodLattice N))).comp
      (MvPolynomial.eval₂Hom (Int.castRingHom ℤ) (0 : Nat.Primes → ℤ)) := dite_eq_right h
  rw [e, RingHom.comp_apply, MvPolynomial.eval₂Hom_zero_apply]
  simp only [eq_intCast, Int.cast_id, Module.End.intCast_apply]

variable (N)

@[implicit_reducible]
def periodLatticeModule : Module HeckeAlg (periodLattice N) :=
  Module.compHom (periodLattice N) (periodLatticeHeckeEnd N)

theorem periodLatticeModule_smul_def (t : HeckeAlg) (x : periodLattice N) :
    (letI : Module HeckeAlg (periodLattice N) := periodLatticeModule N; t • x) =
      periodLatticeHeckeEnd N t x :=
  rfl

end Hecke

end ModularCurve
