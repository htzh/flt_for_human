/-
The `ℚ`-algebra homomorphism from the good rational Hecke subalgebra to the good
complex Hecke algebra on weight-two cusp forms.

This module proves that
`s2ImageA : goodHeckeSubalgebra M N hMN → goodS2Alg M N hMN` is a `ℚ`-algebra
homomorphism (`s2ImageAlg`), that it is injective (`s2ImageAlg_injective`), and
that it sends the good Hecke and diamond generators to the corresponding
complex generators (`s2ImageAlg_heckeGen`, `s2ImageAlg_diamondGen`).  It also
provides the `ℚ`-algebra instance `goodS2AlgAlgebraQ`.

This is a new construction module over the landed good-algebra and
period-complexification assets; no single pin row carries these statements.
-/
import FLTForHuman.Hecke.WeightTwoEigenpacketDimension
import FLTForHuman.Hecke.WeightTwoPeriodComplexification
import FLTForHuman.Hecke.WeightTwoEigenpacket
import FLTForHuman.ModularCurve.Period.PeriodLatticeBasis
import FLTForHuman.ModularCurve.Period.JHPeriodLatticeQuotient
import FLTForHuman.ModularCurve.Period.TatePeriodLatticeEquiv
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace ModularCurve.Hecke

private theorem dualMap_mul_rev' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : Module.End ℂ V) :
    (f * g).dualMap = g.dualMap * f.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp only [Module.End.mul_apply, LinearMap.dualMap_apply]

private theorem dualMap_add' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : Module.End ℂ V) :
    (f + g).dualMap = f.dualMap + g.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp [LinearMap.dualMap_apply]

private theorem dualMap_smul' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (f : Module.End ℂ V) :
    (c • f).dualMap = c • f.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp [LinearMap.dualMap_apply]

private theorem diagDualEnd_zero' (N : ℕ) [NeZero N] : diagDualEnd N 0 = 0 := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp [diagDualEnd]

private theorem diagDualEnd_one' (N : ℕ) [NeZero N] : diagDualEnd N 1 = 1 := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  simp [diagDualEnd]

private theorem diagDualEnd_add' (N : ℕ) [NeZero N] (T₁ T₂ : Module.End ℂ (S2 N)) :
    diagDualEnd N (T₁ + T₂) = diagDualEnd N T₁ + diagDualEnd N T₂ := by
  change (LinearMap.prodMap (T₁ + T₂) (T₁ + T₂)).dualMap =
    (LinearMap.prodMap T₁ T₁).dualMap + (LinearMap.prodMap T₂ T₂).dualMap
  rw [LinearMap.prodMap_add]
  exact dualMap_add' _ _

private theorem diagDualEnd_smul' (N : ℕ) [NeZero N] (c : ℂ) (T : Module.End ℂ (S2 N)) :
    diagDualEnd N (c • T) = c • diagDualEnd N T := by
  change (LinearMap.prodMap (c • T) (c • T)).dualMap =
    c • (LinearMap.prodMap T T).dualMap
  rw [LinearMap.prodMap_smul]
  exact dualMap_smul' c _

private theorem diagDualEnd_sub' (N : ℕ) [NeZero N] (T₁ T₂ : Module.End ℂ (S2 N)) :
    diagDualEnd N (T₁ - T₂) = diagDualEnd N T₁ - diagDualEnd N T₂ := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change φ ((T₁ - T₂) x, (T₁ - T₂) y) =
    φ (T₁ x, T₁ y) - φ (T₂ x, T₂ y)
  rw [show ((T₁ - T₂) x, (T₁ - T₂) y) = (T₁ x, T₁ y) - (T₂ x, T₂ y) by simp]
  exact map_sub φ _ _

private theorem diagDualEnd_mul_rev' (N : ℕ) [NeZero N] (T₁ T₂ : Module.End ℂ (S2 N)) :
    diagDualEnd N (T₁ * T₂) = diagDualEnd N T₂ * diagDualEnd N T₁ := by
  change (LinearMap.prodMap (T₁ * T₂) (T₁ * T₂)).dualMap =
    (LinearMap.prodMap T₂ T₂).dualMap * (LinearMap.prodMap T₁ T₁).dualMap
  rw [← LinearMap.prodMap_mul]
  exact dualMap_mul_rev' _ _

private theorem diagDualEnd_mul_comm' (N : ℕ) [NeZero N] {T₁ T₂ : Module.End ℂ (S2 N)}
    (h : Commute T₁ T₂) :
    diagDualEnd N (T₁ * T₂) = diagDualEnd N T₁ * diagDualEnd N T₂ := by
  rw [diagDualEnd_mul_rev']
  have h2 : diagDualEnd N T₁ * diagDualEnd N T₂ = diagDualEnd N (T₂ * T₁) := by
    rw [diagDualEnd_mul_rev']
  rw [h2, ← h.eq, diagDualEnd_mul_rev']

private theorem diagDualEnd_injective' (N : ℕ) [NeZero N] :
    Function.Injective (diagDualEnd N) := by
  classical
  intro T₁ T₂ h
  apply sub_eq_zero.mp
  have hD : diagDualEnd N (T₁ - T₂) = 0 := by
    rw [diagDualEnd_sub' N T₁ T₂, h, sub_self]
  have hDv : ∀ v : S2 N, (T₁ - T₂) v = 0 := by
    intro v
    have hall : ∀ φ : Module.Dual ℂ (S2 N), φ ((T₁ - T₂) v) = 0 := by
      intro φ
      let φ' : Module.Dual ℂ (S2 N × S2 N) :=
        { toFun := fun z => φ z.1
          map_add' := by intro z w; simp
          map_smul' := by intro c z; simp }
      have hzero := congrArg (fun L : Module.End ℂ (Module.Dual ℂ (S2 N × S2 N)) =>
        L φ' (v, 0)) hD
      simpa [diagDualEnd, LinearMap.dualMap_apply, LinearMap.prodMap_apply, φ'] using hzero
    exact (Module.forall_dual_apply_eq_zero_iff ℂ ((T₁ - T₂) v)).mp hall
  exact LinearMap.ext hDv

private theorem diagDualEnd_algebraMap' (N : ℕ) [NeZero N] (c : ℂ) :
    diagDualEnd N (algebraMap ℂ (Module.End ℂ (S2 N)) c) =
      algebraMap ℂ (Module.End ℂ (Module.Dual ℂ (S2 N × S2 N))) c := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact diagDualEnd_smul' N c 1

private theorem baseChange_end_algebraMap' (N : ℕ) [NeZero N] (r : ℚ) :
    LinearMap.baseChange ℂ
        (algebraMap ℚ (Module.End ℚ (QPeriodLatticeOfBot N)) r) =
      algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℚ] QPeriodLatticeOfBot N)) (algebraMap ℚ ℂ r) :=
  (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N)).commutes r

private theorem baseChange_end_add' (N : ℕ) [NeZero N]
    (x y : Module.End ℚ (QPeriodLatticeOfBot N)) :
    LinearMap.baseChange ℂ (x + y) =
      LinearMap.baseChange ℂ x + LinearMap.baseChange ℂ y :=
  map_add (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N)) x y

private theorem baseChange_end_mul' (N : ℕ) [NeZero N]
    (x y : Module.End ℚ (QPeriodLatticeOfBot N)) :
    LinearMap.baseChange ℂ (x * y) =
      LinearMap.baseChange ℂ x * LinearMap.baseChange ℂ y :=
  map_mul (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N)) x y

private theorem s2ImageA_eq_of_diag (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : goodHeckeSubalgebra M N hMN) {T : Module.End ℂ (S2 N)}
    (h : ∀ x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N,
      G N (LinearMap.baseChange ℂ (a : Module.End ℚ (QPeriodLatticeOfBot N)) x) =
        diagDualEnd N T (G N x)) :
    T = (s2ImageA M N hMN a : Module.End ℂ (S2 N)) := by
  apply diagDualEnd_injective'
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (G N).surjective y
  rw [← h x, G_s2ImageA M N hMN a x]

private theorem s2ImageA_zero' (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    (s2ImageA M N hMN 0 : Module.End ℂ (S2 N)) = 0 := by
  symm
  refine s2ImageA_eq_of_diag M N hMN 0 (T := 0) ?_
  intro z
  rw [show ((0 : goodHeckeSubalgebra M N hMN) :
    Module.End ℚ (QPeriodLatticeOfBot N)) = 0 from rfl]
  rw [show LinearMap.baseChange ℂ (0 : Module.End ℚ (QPeriodLatticeOfBot N)) = 0 from
    map_zero (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N))]
  simp [diagDualEnd_zero']

private theorem s2ImageA_one' (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    (s2ImageA M N hMN 1 : Module.End ℂ (S2 N)) = 1 := by
  symm
  refine s2ImageA_eq_of_diag M N hMN 1 (T := 1) ?_
  intro z
  rw [show ((1 : goodHeckeSubalgebra M N hMN) :
    Module.End ℚ (QPeriodLatticeOfBot N)) = 1 from rfl]
  rw [show LinearMap.baseChange ℂ (1 : Module.End ℚ (QPeriodLatticeOfBot N)) = 1 from
    map_one (Module.End.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N))]
  simp [diagDualEnd_one']

private theorem s2ImageA_add' (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a b : goodHeckeSubalgebra M N hMN) :
    (s2ImageA M N hMN (a + b) : Module.End ℂ (S2 N)) =
      s2ImageA M N hMN a + s2ImageA M N hMN b := by
  symm
  refine s2ImageA_eq_of_diag M N hMN (a + b)
    (T := (s2ImageA M N hMN a : Module.End ℂ (S2 N)) +
      (s2ImageA M N hMN b : Module.End ℂ (S2 N))) ?_
  intro z
  change G N (LinearMap.baseChange ℂ
    ((a : Module.End ℚ (QPeriodLatticeOfBot N)) +
      (b : Module.End ℚ (QPeriodLatticeOfBot N))) z) =
    diagDualEnd N ((s2ImageA M N hMN a : Module.End ℂ (S2 N)) +
      (s2ImageA M N hMN b : Module.End ℂ (S2 N))) (G N z)
  rw [baseChange_end_add' N (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (b : Module.End ℚ (QPeriodLatticeOfBot N)), LinearMap.add_apply, map_add (G N),
    G_s2ImageA M N hMN a z, G_s2ImageA M N hMN b z, diagDualEnd_add']
  simp only [LinearMap.add_apply]

private theorem s2ImageA_mul' (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a b : goodHeckeSubalgebra M N hMN) :
    (s2ImageA M N hMN (a * b) : Module.End ℂ (S2 N)) =
      s2ImageA M N hMN a * s2ImageA M N hMN b := by
  symm
  refine s2ImageA_eq_of_diag M N hMN (a * b)
    (T := (s2ImageA M N hMN a : Module.End ℂ (S2 N)) *
      (s2ImageA M N hMN b : Module.End ℂ (S2 N))) ?_
  intro z
  change G N (LinearMap.baseChange ℂ
    ((a : Module.End ℚ (QPeriodLatticeOfBot N)) *
      (b : Module.End ℚ (QPeriodLatticeOfBot N))) z) =
    diagDualEnd N ((s2ImageA M N hMN a : Module.End ℂ (S2 N)) *
      (s2ImageA M N hMN b : Module.End ℂ (S2 N))) (G N z)
  rw [baseChange_end_mul' N (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (b : Module.End ℚ (QPeriodLatticeOfBot N)), Module.End.mul_apply]
  change G N (LinearMap.baseChange ℂ (a : Module.End ℚ (QPeriodLatticeOfBot N))
    (LinearMap.baseChange ℂ (b : Module.End ℚ (QPeriodLatticeOfBot N)) z)) = _
  rw [G_s2ImageA M N hMN a (LinearMap.baseChange ℂ
      (b : Module.End ℚ (QPeriodLatticeOfBot N)) z),
    G_s2ImageA M N hMN b z,
    diagDualEnd_mul_comm' N (goodS2Alg_commute M N hMN
      (s2ImageA M N hMN a).2 (s2ImageA M N hMN b).2)]
  simp only [Module.End.mul_apply]

private theorem s2ImageA_algebraMap' (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (r : ℚ) :
    (s2ImageA M N hMN (algebraMap ℚ (goodHeckeSubalgebra M N hMN) r) :
        Module.End ℂ (S2 N)) =
      algebraMap ℂ (Module.End ℂ (S2 N)) (algebraMap ℚ ℂ r) := by
  symm
  refine s2ImageA_eq_of_diag M N hMN (algebraMap ℚ (goodHeckeSubalgebra M N hMN) r)
    (T := algebraMap ℂ (Module.End ℂ (S2 N)) (algebraMap ℚ ℂ r)) ?_
  intro z
  have hcoeeq : ((algebraMap ℚ (goodHeckeSubalgebra M N hMN) r :
      goodHeckeSubalgebra M N hMN) : Module.End ℚ (QPeriodLatticeOfBot N)) =
      algebraMap ℚ (Module.End ℚ (QPeriodLatticeOfBot N)) r := rfl
  rw [hcoeeq, baseChange_end_algebraMap' N r]
  -- compare `G_algebraMap`
  have h1 : ∀ y, (algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℚ] QPeriodLatticeOfBot N))
      (algebraMap ℚ ℂ r)) y = (algebraMap ℚ ℂ r) • y := by
    intro y; rw [Algebra.algebraMap_eq_smul_one]; simp
  have h3 : ∀ y, (algebraMap ℂ (Module.End ℂ (Module.Dual ℂ (S2 N × S2 N)))
      (algebraMap ℚ ℂ r)) y = (algebraMap ℚ ℂ r) • y := by
    intro y; rw [Algebra.algebraMap_eq_smul_one]; simp
  rw [h1, map_smul (G N), diagDualEnd_algebraMap', h3]

/-- The `ℚ`-algebra structure on `goodS2Alg` induced from its `ℂ`-algebra structure. -/
instance goodS2AlgAlgebraQ (M N : ℕ) [NeZero N] (hMN : N ∣ M) :
    Algebra ℚ (goodS2Alg M N hMN) :=
  ((algebraMap ℂ (goodS2Alg M N hMN)).comp (algebraMap ℚ ℂ)).toAlgebra

/-- The `ℚ`-algebra homomorphism from the good rational Hecke subalgebra to the
good complex Hecke algebra. -/
noncomputable def s2ImageAlg (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    goodHeckeSubalgebra M N hMN →ₐ[ℚ] goodS2Alg M N hMN where
  toFun := s2ImageA M N hMN
  map_one' := Subtype.ext (s2ImageA_one' M N hMN)
  map_zero' := Subtype.ext (s2ImageA_zero' M N hMN)
  map_add' a b := Subtype.ext (s2ImageA_add' M N hMN a b)
  map_mul' a b := Subtype.ext (s2ImageA_mul' M N hMN a b)
  commutes' r := Subtype.ext (s2ImageA_algebraMap' M N hMN r)

theorem s2ImageAlg_injective (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    Function.Injective (s2ImageAlg M N hMN) := by
  intro a b hab
  have hEq : (s2ImageA M N hMN a : Module.End ℂ (S2 N)) =
      (s2ImageA M N hMN b : Module.End ℂ (S2 N)) := congrArg Subtype.val hab
  have hbase : LinearMap.baseChange ℂ (a : Module.End ℚ (QPeriodLatticeOfBot N)) =
      LinearMap.baseChange ℂ (b : Module.End ℚ (QPeriodLatticeOfBot N)) := by
    apply LinearMap.ext
    intro x
    apply (G N).injective
    rw [G_s2ImageA M N hMN a x, G_s2ImageA M N hMN b x, hEq]
  have hab' : (a : Module.End ℚ (QPeriodLatticeOfBot N)) =
      (b : Module.End ℚ (QPeriodLatticeOfBot N)) := by
    have hinj : Function.Injective
        (LinearMap.baseChangeHom ℚ ℂ (QPeriodLatticeOfBot N)
          (QPeriodLatticeOfBot N)) :=
      LinearMap.baseChangeHom_injective (R := ℚ) (S := ℂ)
        (M := QPeriodLatticeOfBot N) (N := QPeriodLatticeOfBot N)
    exact hinj hbase
  exact Subtype.ext hab'

/-- The good complex homomorphism sends the rational Hecke generator to the complex one. -/
theorem s2ImageAlg_heckeGen (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    (s2ImageA M N hMN (heckeGenA M N hMN hℓ hℓM) : Module.End ℂ (S2 N)) =
      (heckeGenS2 M N hMN hℓ hℓM : Module.End ℂ (S2 N)) := by
  symm
  refine s2ImageA_eq_of_diag M N hMN (heckeGenA M N hMN hℓ hℓM)
    (T := (heckeGenS2 M N hMN hℓ hℓM : Module.End ℂ (S2 N))) ?_
  intro x
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  exact G_heckeTLambda N hℓ (fun hℓN => hℓM (dvd_trans hℓN hMN)) x

/-- The good complex homomorphism sends the rational diamond generator to the complex one. -/
theorem s2ImageAlg_diamondGen (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (d : (ZMod N)ˣ) :
    (s2ImageA M N hMN (diamondGenA M N hMN d) : Module.End ℂ (S2 N)) =
      (diamondGenS2 M N hMN d : Module.End ℂ (S2 N)) := by
  symm
  refine s2ImageA_eq_of_diag M N hMN (diamondGenA M N hMN d)
    (T := (diamondGenS2 M N hMN d : Module.End ℂ (S2 N))) ?_
  intro x
  exact G_diamondLambda N d x

section ComplexMap

private noncomputable def complexMap (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    (ℂ ⊗[ℚ] goodHeckeSubalgebra M N hMN) →ₐ[ℂ] goodS2Alg M N hMN :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ (goodS2Alg M N hMN))
    (s2ImageAlg M N hMN) (fun _ _ => Commute.all _ _)

private theorem complexMap_tmul (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (c : ℂ) (a : goodHeckeSubalgebra M N hMN) :
    complexMap M N hMN (c ⊗ₜ[ℚ] a) = c • s2ImageA M N hMN a := by
  change algebraMap ℂ (goodS2Alg M N hMN) c * s2ImageA M N hMN a =
    c • s2ImageA M N hMN a
  exact (Algebra.smul_def (R := ℂ) (A := goodS2Alg M N hMN) c
    (s2ImageA M N hMN a)).symm

private theorem complexMap_surjective (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    Function.Surjective (complexMap M N hMN) := by
  classical
  intro T
  have hmem : (T : Module.End ℂ (S2 N)) ∈ Algebra.adjoin ℂ (goodS2Ops M N hMN) := T.2
  have hpre : ∃ z : ℂ ⊗[ℚ] goodHeckeSubalgebra M N hMN,
      (complexMap M N hMN z : Module.End ℂ (S2 N)) = (T : Module.End ℂ (S2 N)) := by
    refine Algebra.adjoin_induction
      (p := fun x _ => ∃ z : ℂ ⊗[ℚ] goodHeckeSubalgebra M N hMN,
        (complexMap M N hMN z : Module.End ℂ (S2 N)) = x)
      ?_ ?_ ?_ ?_ hmem
    · intro x hx
      rcases hx with ⟨ℓ, hℓ, hℓM, rfl⟩ | ⟨d, rfl⟩
      · refine ⟨(1 : ℂ) ⊗ₜ[ℚ] heckeGenA M N hMN hℓ hℓM, ?_⟩
        change (complexMap M N hMN ((1 : ℂ) ⊗ₜ[ℚ] heckeGenA M N hMN hℓ hℓM) :
          Module.End ℂ (S2 N)) = (heckeGenS2 M N hMN hℓ hℓM : Module.End ℂ (S2 N))
        rw [complexMap_tmul, one_smul]
        exact s2ImageAlg_heckeGen M N hMN hℓ hℓM
      · refine ⟨(1 : ℂ) ⊗ₜ[ℚ] diamondGenA M N hMN d, ?_⟩
        change (complexMap M N hMN ((1 : ℂ) ⊗ₜ[ℚ] diamondGenA M N hMN d) :
          Module.End ℂ (S2 N)) = (diamondGenS2 M N hMN d : Module.End ℂ (S2 N))
        rw [complexMap_tmul, one_smul]
        exact s2ImageAlg_diamondGen M N hMN d
    · intro c
      refine ⟨algebraMap ℂ (ℂ ⊗[ℚ] goodHeckeSubalgebra M N hMN) c, ?_⟩
      exact congrArg Subtype.val ((complexMap M N hMN).commutes c)
    · intro x y _ _ ex ey
      rcases ex with ⟨zx, hzx⟩
      rcases ey with ⟨zy, hzy⟩
      refine ⟨zx + zy, ?_⟩
      rw [map_add]
      exact congrArg₂ (· + ·) hzx hzy
    · intro x y _ _ ex ey
      rcases ex with ⟨zx, hzx⟩
      rcases ey with ⟨zy, hzy⟩
      refine ⟨zx * zy, ?_⟩
      rw [map_mul]
      exact congrArg₂ (· * ·) hzx hzy
  rcases hpre with ⟨z, hz⟩
  exact ⟨z, Subtype.ext hz⟩

private theorem isBaseChange_mk_one (N : ℕ) [NeZero N] :
    IsBaseChange ℂ (TensorProduct.mk ℚ ℂ (QPeriodLatticeOfBot N) (1 : ℂ)) :=
  TensorProduct.isBaseChange (R := ℚ) (S := ℂ) (M := QPeriodLatticeOfBot N)

private noncomputable def endBaseChangeEquiv (N : ℕ) [NeZero N] :
    ℂ ⊗[ℚ] Module.End ℚ (QPeriodLatticeOfBot N) ≃ₗ[ℂ]
      Module.End ℂ (ℂ ⊗[ℚ] QPeriodLatticeOfBot N) :=
  haveI : Module.Free ℚ (QPeriodLatticeOfBot N) :=
    Module.Free.of_divisionRing ℚ (QPeriodLatticeOfBot N)
  haveI : Module.Finite ℚ (QPeriodLatticeOfBot N) := qperiodLattice_finite N
  (IsBaseChange.end (isBaseChange_mk_one N)).equiv

private theorem endHom_eq_baseChange (N : ℕ) [NeZero N]
    (f : Module.End ℚ (QPeriodLatticeOfBot N)) :
    IsBaseChange.endHom (isBaseChange_mk_one N) f = LinearMap.baseChange ℂ f := by
  apply (isBaseChange_mk_one N).algHom_ext
  intro m
  rw [IsBaseChange.endHom_comp_apply]
  change (1 : ℂ) ⊗ₜ[ℚ] f m = LinearMap.baseChange ℂ f ((1 : ℂ) ⊗ₜ[ℚ] m)
  rw [LinearMap.baseChange_tmul]

private theorem endBaseChangeEquiv_tmul (N : ℕ) [NeZero N]
    (c : ℂ) (f : Module.End ℚ (QPeriodLatticeOfBot N)) :
    endBaseChangeEquiv N (c ⊗ₜ[ℚ] f) = c • LinearMap.baseChange ℂ f := by
  change (IsBaseChange.end (isBaseChange_mk_one N)).equiv (c ⊗ₜ[ℚ] f) = _
  rw [IsBaseChange.equiv_tmul]
  rw [endHom_eq_baseChange]

private theorem diagDualEnd_add_apply (N : ℕ) [NeZero N]
    (T₁ T₂ : Module.End ℂ (S2 N)) (y : Module.Dual ℂ (S2 N × S2 N)) :
    diagDualEnd N (T₁ + T₂) y = diagDualEnd N T₁ y + diagDualEnd N T₂ y := by
  rw [diagDualEnd_add', LinearMap.add_apply]

private theorem diagDualEnd_smul_apply (N : ℕ) [NeZero N] (c : ℂ)
    (T : Module.End ℂ (S2 N)) (y : Module.Dual ℂ (S2 N × S2 N)) :
    diagDualEnd N (c • T) y = c • diagDualEnd N T y := by
  rw [diagDualEnd_smul', LinearMap.smul_apply]

private theorem diagDualEnd_zero_apply (N : ℕ) [NeZero N]
    (y : Module.Dual ℂ (S2 N × S2 N)) :
    diagDualEnd N 0 y = 0 := by
  rw [diagDualEnd_zero']
  rfl

private theorem s2ImageAlg_tmul_comm_tmul (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (a : goodHeckeSubalgebra M N hMN) (c : ℂ)
    (x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N) :
    G N (endBaseChangeEquiv N
        (((Subalgebra.val (goodHeckeSubalgebra M N hMN)).toLinearMap.lTensor ℂ)
          (c ⊗ₜ[ℚ] a)) x) =
      diagDualEnd N (complexMap M N hMN (c ⊗ₜ[ℚ] a) : Module.End ℂ (S2 N)) (G N x) := by
  change G N (endBaseChangeEquiv N
    (c ⊗ₜ[ℚ] (a : Module.End ℚ (QPeriodLatticeOfBot N))) x) =
      diagDualEnd N (complexMap M N hMN (c ⊗ₜ[ℚ] a) : Module.End ℂ (S2 N)) (G N x)
  have e1 : G N (endBaseChangeEquiv N
      (c ⊗ₜ[ℚ] (a : Module.End ℚ (QPeriodLatticeOfBot N))) x) =
      G N ((c • LinearMap.baseChange ℂ
        (a : Module.End ℚ (QPeriodLatticeOfBot N))) x) := by
    rw [endBaseChangeEquiv_tmul]
  have e2 : G N ((c • LinearMap.baseChange ℂ
      (a : Module.End ℚ (QPeriodLatticeOfBot N))) x) =
      c • G N (LinearMap.baseChange ℂ
        (a : Module.End ℚ (QPeriodLatticeOfBot N)) x) := by
    rw [LinearMap.smul_apply, map_smul (G N)]
  have e3 : c • G N (LinearMap.baseChange ℂ
      (a : Module.End ℚ (QPeriodLatticeOfBot N)) x) =
      c • diagDualEnd N (s2ImageA M N hMN a) (G N x) := by
    rw [G_s2ImageA M N hMN a x]
  have hcm : (complexMap M N hMN (c ⊗ₜ[ℚ] a) : Module.End ℂ (S2 N)) =
      c • (s2ImageA M N hMN a : Module.End ℂ (S2 N)) :=
    congrArg Subtype.val (complexMap_tmul M N hMN c a)
  have e4 : diagDualEnd N (complexMap M N hMN (c ⊗ₜ[ℚ] a) : Module.End ℂ (S2 N))
      (G N x) =
      c • diagDualEnd N (s2ImageA M N hMN a) (G N x) :=
    (congrArg (fun T : Module.End ℂ (S2 N) => diagDualEnd N T (G N x)) hcm).trans
      (diagDualEnd_smul_apply N c (s2ImageA M N hMN a) (G N x))
  exact e1.trans (e2.trans (e3.trans e4.symm))

private theorem s2ImageAlg_tmul_comm (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (z : ℂ ⊗[ℚ] goodHeckeSubalgebra M N hMN)
    (x : ℂ ⊗[ℚ] QPeriodLatticeOfBot N) :
    G N (endBaseChangeEquiv N
        ((Subalgebra.val (goodHeckeSubalgebra M N hMN)).toLinearMap.lTensor ℂ z) x) =
      diagDualEnd N (complexMap M N hMN z : Module.End ℂ (S2 N)) (G N x) := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
      exact s2ImageAlg_tmul_comm_tmul M N hMN a c x
  | add z w hz hw =>
      let u : ℂ ⊗[ℚ] Module.End ℚ (QPeriodLatticeOfBot N) :=
        ((Subalgebra.val (goodHeckeSubalgebra M N hMN)).toLinearMap.lTensor ℂ) z
      let v : ℂ ⊗[ℚ] Module.End ℚ (QPeriodLatticeOfBot N) :=
        ((Subalgebra.val (goodHeckeSubalgebra M N hMN)).toLinearMap.lTensor ℂ) w
      have hinc : ((Subalgebra.val (goodHeckeSubalgebra M N hMN)).toLinearMap.lTensor ℂ)
          (z + w) = u + v := by
        show ((Subalgebra.val (goodHeckeSubalgebra M N hMN)).toLinearMap.lTensor ℂ) (z + w) =
          ((Subalgebra.val (goodHeckeSubalgebra M N hMN)).toLinearMap.lTensor ℂ) z +
            ((Subalgebra.val (goodHeckeSubalgebra M N hMN)).toLinearMap.lTensor ℂ) w
        exact map_add _ _ _
      have e1 : G N (endBaseChangeEquiv N
          (((Subalgebra.val (goodHeckeSubalgebra M N hMN)).toLinearMap.lTensor ℂ)
            (z + w)) x) =
          G N (endBaseChangeEquiv N (u + v) x) :=
        congrArg (fun t => G N (endBaseChangeEquiv N t x)) hinc
      have hadd : endBaseChangeEquiv N (u + v) =
          endBaseChangeEquiv N u + endBaseChangeEquiv N v :=
        map_add (endBaseChangeEquiv N) u v
      have happ : (endBaseChangeEquiv N (u + v)) x =
          endBaseChangeEquiv N u x + endBaseChangeEquiv N v x :=
        (congrArg (fun T => T x) hadd).trans
          (LinearMap.add_apply (endBaseChangeEquiv N u) (endBaseChangeEquiv N v) x)
      have e2 : G N (endBaseChangeEquiv N (u + v) x) =
          G N (endBaseChangeEquiv N u x + endBaseChangeEquiv N v x) :=
        congrArg (G N) happ
      have e3 : G N (endBaseChangeEquiv N u x + endBaseChangeEquiv N v x) =
          G N (endBaseChangeEquiv N u x) + G N (endBaseChangeEquiv N v x) :=
        map_add (G N) _ _
      have e4 : G N (endBaseChangeEquiv N u x) + G N (endBaseChangeEquiv N v x) =
          diagDualEnd N (complexMap M N hMN z : Module.End ℂ (S2 N)) (G N x) +
            diagDualEnd N (complexMap M N hMN w : Module.End ℂ (S2 N)) (G N x) :=
        congrArg₂ (· + ·) hz hw
      have hcm : (complexMap M N hMN (z + w) : Module.End ℂ (S2 N)) =
          (complexMap M N hMN z : Module.End ℂ (S2 N)) +
            (complexMap M N hMN w : Module.End ℂ (S2 N)) :=
        congrArg Subtype.val (map_add (complexMap M N hMN) z w)
      have e5 : diagDualEnd N (complexMap M N hMN (z + w) : Module.End ℂ (S2 N))
          (G N x) =
          diagDualEnd N ((complexMap M N hMN z : Module.End ℂ (S2 N)) +
            (complexMap M N hMN w : Module.End ℂ (S2 N))) (G N x) :=
        congrArg (fun T : Module.End ℂ (S2 N) => diagDualEnd N T (G N x)) hcm
      have e6 : diagDualEnd N ((complexMap M N hMN z : Module.End ℂ (S2 N)) +
            (complexMap M N hMN w : Module.End ℂ (S2 N))) (G N x) =
          diagDualEnd N (complexMap M N hMN z : Module.End ℂ (S2 N)) (G N x) +
            diagDualEnd N (complexMap M N hMN w : Module.End ℂ (S2 N)) (G N x) :=
        diagDualEnd_add_apply N (complexMap M N hMN z : Module.End ℂ (S2 N))
          (complexMap M N hMN w : Module.End ℂ (S2 N)) (G N x)
      exact e1.trans (e2.trans (e3.trans (e4.trans (e6.symm.trans e5.symm))))

private theorem complexMap_injective (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    Function.Injective (complexMap M N hMN) := by
  have hflat : Module.Flat ℚ ℂ := Module.Flat.of_free
  let A := goodHeckeSubalgebra M N hMN
  let V := QPeriodLatticeOfBot N
  let inc : A →ₗ[ℚ] Module.End ℚ V := (Subalgebra.val A).toLinearMap
  have hinc : Function.Injective inc := fun _ _ h => Subtype.ext h
  have hlt : Function.Injective (inc.lTensor ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap inc hinc
  have hzero : ∀ z : ℂ ⊗[ℚ] A, complexMap M N hMN z = 0 → z = 0 := by
    intro z hz
    have hzval : (complexMap M N hMN z : Module.End ℂ (S2 N)) = 0 := by
      rw [hz]
      rfl
    have hmap0 : endBaseChangeEquiv N (inc.lTensor ℂ z) = 0 := by
      apply LinearMap.ext
      intro x
      apply (G N).injective
      have hzend : diagDualEnd N (complexMap M N hMN z : Module.End ℂ (S2 N))
          (G N x) = 0 := by
        have h := congrArg
          (fun T : Module.End ℂ (S2 N) => diagDualEnd N T (G N x)) hzval
        exact h.trans (diagDualEnd_zero_apply N (G N x))
      have hrel := s2ImageAlg_tmul_comm M N hMN z x
      exact (hrel.trans hzend).trans (map_zero (G N)).symm
    have h0 : inc.lTensor ℂ z = 0 :=
      (endBaseChangeEquiv N).injective
        (hmap0.trans (map_zero (endBaseChangeEquiv N)).symm)
    exact hlt (h0.trans (map_zero (inc.lTensor ℂ)).symm)
  intro zA zB hAB
  have hsub : complexMap M N hMN (zA - zB) = 0 :=
    (map_sub (complexMap M N hMN) zA zB).trans (sub_eq_zero.mpr hAB)
  exact sub_eq_zero.mp (hzero (zA - zB) hsub)

private noncomputable def complexEquiv (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M) :
    (ℂ ⊗[ℚ] goodHeckeSubalgebra M N hMN) ≃ₐ[ℂ] goodS2Alg M N hMN :=
  AlgEquiv.ofBijective (complexMap M N hMN)
    ⟨complexMap_injective M N hMN, complexMap_surjective M N hMN⟩

private theorem complexEquiv_heckeGenA (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    complexEquiv M N hMN ((1 : ℂ) ⊗ₜ[ℚ] heckeGenA M N hMN hℓ hℓM) =
      heckeGenS2 M N hMN hℓ hℓM := by
  apply Subtype.ext
  change (complexMap M N hMN ((1 : ℂ) ⊗ₜ[ℚ] heckeGenA M N hMN hℓ hℓM) :
    Module.End ℂ (S2 N)) = (heckeGenS2 M N hMN hℓ hℓM : Module.End ℂ (S2 N))
  rw [complexMap_tmul, one_smul]
  exact s2ImageAlg_heckeGen M N hMN hℓ hℓM

private theorem complexEquiv_diamondGenA (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (d : (ZMod N)ˣ) :
    complexEquiv M N hMN ((1 : ℂ) ⊗ₜ[ℚ] diamondGenA M N hMN d) =
      diamondGenS2 M N hMN d := by
  apply Subtype.ext
  change (complexMap M N hMN ((1 : ℂ) ⊗ₜ[ℚ] diamondGenA M N hMN d) :
    Module.End ℂ (S2 N)) = (diamondGenS2 M N hMN d : Module.End ℂ (S2 N))
  rw [complexMap_tmul, one_smul]
  exact s2ImageAlg_diamondGen M N hMN d

/-- The `ℂ`-algebra homomorphism `ℂ ⊗[ℚ] A →ₐ[ℂ] ℂ` associated with a `ℚ`-algebra
character `m : A →ₐ[ℚ] ℂ`, sending `c ⊗ a` to `c * m a`. -/
private noncomputable def charTensorMap (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ) :
    (ℂ ⊗[ℚ] goodHeckeSubalgebra M N hMN) →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) m (fun _ _ => Commute.all _ _)

private theorem charTensorMap_tmul (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ)
    (c : ℂ) (a : goodHeckeSubalgebra M N hMN) :
    charTensorMap M N hMN m (c ⊗ₜ[ℚ] a) = c * m a := by
  change (AlgHom.id ℂ ℂ) c * m a = c * m a
  rfl

/-- Extend a `ℚ`-algebra character of the rational good Hecke subalgebra to a
`ℂ`-algebra character of the good complex Hecke algebra. -/
noncomputable def extendCharToGoodS2 (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ) :
    goodS2Alg M N hMN →ₐ[ℂ] ℂ :=
  (charTensorMap M N hMN m).comp (complexEquiv M N hMN).symm.toAlgHom

theorem extendCharToGoodS2_pullCharacter (M N : ℕ) [NeZero M] [NeZero N] (hMN : N ∣ M)
    (m : goodHeckeSubalgebra M N hMN →ₐ[ℚ] ℂ) :
    pullCharacter M N hMN (extendCharToGoodS2 M N hMN m) = m := by
  apply pullCharacter_eq_m_of_agree
  · intro ℓ hℓ hℓM
    have hpre : (complexEquiv M N hMN).symm (heckeGenS2 M N hMN hℓ hℓM) =
        (1 : ℂ) ⊗ₜ[ℚ] heckeGenA M N hMN hℓ hℓM :=
      (complexEquiv M N hMN).injective
        (((complexEquiv M N hMN).apply_symm_apply (heckeGenS2 M N hMN hℓ hℓM)).trans
          (complexEquiv_heckeGenA M N hMN hℓ hℓM).symm)
    have happly : extendCharToGoodS2 M N hMN m (heckeGenS2 M N hMN hℓ hℓM) =
        charTensorMap M N hMN m
          ((complexEquiv M N hMN).symm (heckeGenS2 M N hMN hℓ hℓM)) := rfl
    have hval : charTensorMap M N hMN m
        ((1 : ℂ) ⊗ₜ[ℚ] heckeGenA M N hMN hℓ hℓM) = m (heckeGenA M N hMN hℓ hℓM) :=
      (charTensorMap_tmul M N hMN m (1 : ℂ) (heckeGenA M N hMN hℓ hℓM)).trans
        (one_mul (m (heckeGenA M N hMN hℓ hℓM)))
    exact (happly.trans ((congrArg (charTensorMap M N hMN m) hpre).trans hval)).symm
  · intro d
    have hpre : (complexEquiv M N hMN).symm (diamondGenS2 M N hMN d) =
        (1 : ℂ) ⊗ₜ[ℚ] diamondGenA M N hMN d :=
      (complexEquiv M N hMN).injective
        (((complexEquiv M N hMN).apply_symm_apply (diamondGenS2 M N hMN d)).trans
          (complexEquiv_diamondGenA M N hMN d).symm)
    have happly : extendCharToGoodS2 M N hMN m (diamondGenS2 M N hMN d) =
        charTensorMap M N hMN m
          ((complexEquiv M N hMN).symm (diamondGenS2 M N hMN d)) := rfl
    have hval : charTensorMap M N hMN m
        ((1 : ℂ) ⊗ₜ[ℚ] diamondGenA M N hMN d) = m (diamondGenA M N hMN d) :=
      (charTensorMap_tmul M N hMN m (1 : ℂ) (diamondGenA M N hMN d)).trans
        (one_mul (m (diamondGenA M N hMN d)))
    exact (happly.trans ((congrArg (charTensorMap M N hMN m) hpre).trans hval)).symm

end ComplexMap

end ModularCurve.Hecke

end
