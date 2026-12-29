/-
  The rational-exponent Hahn valuation on `HahnSeries ℚ K` and the continuous
  coefficient embedding `laurentEmb : LaurentSeries F →+* HahnSeries ℚ K`, with
  its compatibility with the Tate-curve point series.

  FLT provenance, pinned `aa2d8b3`: the shared prelude of
  `P2M/Sol/S_ModularCurve_toricPoint_add_toricPoint_of_charZero.lean` and
  `P2M/Sol/S_ModularCurve_toricPoint_add_nonToricPoint_of_charZero.lean`
  (the two `HahnSeries.XAdicRatToric` / `HahnSeries.XAdicRatSlot` copies are the
  same mathematics and are written once here).
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_toricPoint_add_toricPoint_of_charZero.lean
  https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/P2M/Sol/S_ModularCurve_toricPoint_add_nonToricPoint_of_charZero.lean

  The completeness proof uses the ball-chain pseudo-limit
  `DorgePuiseux.IsBallChain.pseudoLimit` for the value group `ℚ`.

  spec-pin: P2M/Sol/S_ModularCurve_toricPoint_add_toricPoint_of_charZero.lean
  spec-pin: P2M/Sol/S_ModularCurve_toricPoint_add_nonToricPoint_of_charZero.lean
-/
module

public import FLTForHuman.Algebra.LaurentSeriesXAdic
public import FLTForHuman.TateCurve.QSeries
public import FLTForHuman.TateCurve.PointSeries
public import FLTForHuman.RingTheory.HahnSeries.IsAlgClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open HahnSeries Filter MonoidWithZeroHom
open scoped Topology Uniformity

namespace HahnSeries
namespace XAdicRat

variable (K : Type*) [Field K]

scoped instance valued : Valued (HahnSeries ℚ K) (Multiplicative (WithTop ℚ)ᵒᵈ) :=
  Valued.mk' (AddValuation.toValuation (HahnSeries.addVal ℚ K))

theorem valued_apply (x : HahnSeries ℚ K) :
    (Valued.v x : Multiplicative (WithTop ℚ)ᵒᵈ)
      = Multiplicative.ofAdd (OrderDual.toDual x.orderTop) := rfl

theorem valued_lt_valued_iff (x y : HahnSeries ℚ K) :
    (Valued.v x : Multiplicative (WithTop ℚ)ᵒᵈ) < Valued.v y ↔ y.orderTop < x.orderTop := by
  rw [valued_apply, valued_apply]; exact Iff.rfl

theorem valued_le_valued_iff (x y : HahnSeries ℚ K) :
    (Valued.v x : Multiplicative (WithTop ℚ)ᵒᵈ) ≤ Valued.v y ↔ y.orderTop ≤ x.orderTop := by
  rw [valued_apply, valued_apply]; exact Iff.rfl

theorem valued_lt_one_iff (x : HahnSeries ℚ K) :
    (Valued.v x : Multiplicative (WithTop ℚ)ᵒᵈ) < 1 ↔ 0 < x.orderTop := by
  rw [valued_apply]; exact Iff.rfl

scoped instance mulArchimedean : MulArchimedean (Multiplicative (WithTop ℚ)ᵒᵈ) where
  arch x y hy := by
    have hg : OrderDual.ofDual (Multiplicative.toAdd y) < (0 : WithTop ℚ) := hy
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (hg.ne_top)
    rw [← hq] at hg
    have hq0 : q < 0 := by exact_mod_cast hg
    rcases eq_or_ne (OrderDual.ofDual (Multiplicative.toAdd x)) ⊤ with hx | hx
    · refine ⟨0, ?_⟩
      rw [pow_zero]
      change (0 : WithTop ℚ) ≤ OrderDual.ofDual (Multiplicative.toAdd x)
      exact hx ▸ le_top
    · obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hx
      obtain ⟨n, hn⟩ := Archimedean.arch (-p) (neg_pos.mpr hq0)
      refine ⟨n, ?_⟩
      change (n • OrderDual.ofDual (Multiplicative.toAdd y) : WithTop ℚ)
        ≤ OrderDual.ofDual (Multiplicative.toAdd x)
      rw [← hq, ← hp, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
      rw [nsmul_eq_mul] at hn; linarith

theorem single_ne_zero' (r : ℚ) : (single r (1 : K) : HahnSeries ℚ K) ≠ 0 :=
  HahnSeries.single_ne_zero one_ne_zero

scoped instance isNontrivial :
    (Valued.v : Valuation (HahnSeries ℚ K) (Multiplicative (WithTop ℚ)ᵒᵈ)).IsNontrivial := by
  refine ⟨⟨single (1 : ℚ) (1 : K), (Valuation.ne_zero_iff _).mpr (single_ne_zero' K 1), ?_⟩⟩
  intro h
  have h1 : (0 : WithTop ℚ) < (single (1 : ℚ) (1 : K)).orderTop := by
    rw [orderTop_single one_ne_zero]; exact_mod_cast one_pos
  have := (valued_lt_one_iff K _).mpr h1
  rw [h] at this
  exact lt_irrefl _ this

theorem nonempty_rankOne :
    Nonempty ((Valued.v : Valuation (HahnSeries ℚ K) (Multiplicative (WithTop ℚ)ᵒᵈ)).RankOne) := by
  have : MulArchimedean (MonoidWithZeroHom.ValueGroup₀
      (.ofClass (Valued.v (R := HahnSeries ℚ K)))) :=
    MulArchimedean.comap
      (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := .ofClass (Valued.v (R := HahnSeries ℚ K)))).toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exact Valuation.nonempty_rankOne_iff_mulArchimedean.mpr inferInstance

scoped instance rankOne :
    (Valued.v : Valuation (HahnSeries ℚ K) (Multiplicative (WithTop ℚ)ᵒᵈ)).RankOne :=
  (nonempty_rankOne K).some

scoped instance nontriviallyNormedField : NontriviallyNormedField (HahnSeries ℚ K) :=
  Valued.toNontriviallyNormedField (HahnSeries ℚ K) (Multiplicative (WithTop ℚ)ᵒᵈ)

scoped instance isUltrametricDist : IsUltrametricDist (HahnSeries ℚ K) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (Valued.isNonarchimedean_norm (HahnSeries ℚ K) (Multiplicative (WithTop ℚ)ᵒᵈ))

scoped instance (priority := low) decidableEq : DecidableEq (HahnSeries ℚ K) := Classical.decEq _

open scoped HahnSeries.XAdicRat

theorem norm_lt_one_iff (x : HahnSeries ℚ K) : ‖x‖ < 1 ↔ 0 < x.orderTop := by
  rw [Valued.toNormedField.norm_lt_one_iff, valued_lt_one_iff]

def gammaN (n : ℕ) : (ValueGroup₀ (.ofClass (Valued.v (R := HahnSeries ℚ K))))ˣ :=
  Units.mk0 (Valued.v.restrict (single (n : ℚ) (1 : K)))
    ((Valued.v.restrict).ne_zero_iff.mpr (HahnSeries.single_ne_zero one_ne_zero))

theorem lt_gammaN_iff (n : ℕ) (z : HahnSeries ℚ K) :
    Valued.v.restrict z < (gammaN K n : ValueGroup₀ (.ofClass (Valued.v (R := HahnSeries ℚ K))))
      ↔ ((n : ℚ) : WithTop ℚ) < z.orderTop := by
  rw [gammaN, Units.val_mk0, Valuation.restrict_lt_iff, valued_lt_valued_iff,
    HahnSeries.orderTop_single (one_ne_zero : (1:K) ≠ 0)]

theorem gamma0_ne_zero_iff (a : Multiplicative (WithTop ℚ)ᵒᵈ) :
    a ≠ 0 ↔ OrderDual.ofDual (Multiplicative.toAdd a) ≠ (⊤ : WithTop ℚ) :=
  ⟨fun ha h ↦ ha (Multiplicative.toAdd.injective (OrderDual.ofDual.injective h)),
   fun h ha ↦ h (ha ▸ rfl)⟩

scoped instance completeSpace : CompleteSpace (HahnSeries ℚ K) := by
  refine UniformSpace.complete_of_convergent_controlled_sequences
    (fun n ↦ {p : _ × _ | ((n : ℚ) : WithTop ℚ) < (p.2 - p.1).orderTop}) ?_ ?_
  · intro n
    refine (Valued.hasBasis_uniformity (HahnSeries ℚ K)
        (Multiplicative (WithTop ℚ)ᵒᵈ)).mem_of_superset (i := gammaN K n) trivial ?_
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact (lt_gammaN_iff K n _).mp hp
  · intro u hctrl
    have hbc : DorgePuiseux.IsBallChain u (fun N : ℕ ↦ ((N : ℚ) : WithTop ℚ)) := by
      refine ⟨fun i j hij ↦ by exact_mod_cast hij, fun i j hij ↦ ?_⟩
      have h := hctrl i i j le_rfl hij
      simp only [Set.mem_ofPred_eq] at h
      exact le_of_lt h
    refine ⟨hbc.pseudoLimit, ?_⟩
    rw [← tendsto_sub_nhds_zero_iff,
        (Valued.hasBasis_nhds_zero (HahnSeries ℚ K) _).tendsto_right_iff]
    rintro γ -
    have hγemb : ValueGroup₀.embedding (↑γ : ValueGroup₀ (.ofClass (Valued.v (R := HahnSeries ℚ K))))
        ≠ (0 : Multiplicative (WithTop ℚ)ᵒᵈ) := fun h ↦
      γ.ne_zero (ValueGroup₀.embedding_strictMono.injective (h.trans (map_zero _).symm))
    obtain ⟨Mγ, hMγ⟩ := WithTop.ne_top_iff_exists.mp ((gamma0_ne_zero_iff _).mp hγemb)
    obtain ⟨N, hN⟩ := exists_nat_gt Mγ
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [Valuation.restrict_lt_iff_lt_embedding, valued_apply]
    change (OrderDual.ofDual (Multiplicative.toAdd
        (ValueGroup₀.embedding ((γ : ValueGroup₀ (.ofClass (Valued.v (R := HahnSeries ℚ K)))))))
      : WithTop ℚ) < (u n - hbc.pseudoLimit).orderTop
    rw [← hMγ]
    calc ((Mγ : ℚ) : WithTop ℚ) < ((N : ℚ) : WithTop ℚ) := by exact_mod_cast hN
      _ ≤ ((n : ℚ) : WithTop ℚ) := by exact_mod_cast hn
      _ ≤ (hbc.pseudoLimit - u n).orderTop := hbc.le_orderTop_sub_pseudoLimit n
      _ = (u n - hbc.pseudoLimit).orderTop := by rw [← HahnSeries.orderTop_neg, neg_sub]

variable {K}
variable {F : Type*} [Field F]

def coeffRingHom (f : F →+* K) : LaurentSeries F →+* LaurentSeries K where
  toFun x := HahnSeries.map x f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (f : F →ₙ+* K)
  map_zero' := HahnSeries.map_zero (f : ZeroHom F K)
  map_add' _ _ := HahnSeries.map_add (f : F →+ K)

@[scoped simp] theorem coeff_coeffRingHom (f : F →+* K) (x : LaurentSeries F) (n : ℤ) :
    (coeffRingHom f x).coeff n = f (x.coeff n) := rfl

def intToRat : LaurentSeries K →+* HahnSeries ℚ K :=
  HahnSeries.embDomainRingHom (Int.castAddHom ℚ) Int.cast_injective (fun _ _ => Int.cast_le)

def laurentEmb (f : F →+* K) : LaurentSeries F →+* HahnSeries ℚ K :=
  (intToRat (K := K)).comp (coeffRingHom f)

theorem laurentEmb_coeff_intCast (f : F →+* K) (x : LaurentSeries F) (n : ℤ) :
    (laurentEmb f x).coeff (n : ℚ) = f (x.coeff n) := by
  show (HahnSeries.embDomain ⟨⟨((↑) : ℤ → ℚ), Int.cast_injective⟩, Int.cast_le⟩
    (coeffRingHom f x)).coeff (n : ℚ) = f (x.coeff n)
  have := @HahnSeries.embDomain_coeff ℤ ℚ K _ _ _
    ⟨⟨((↑) : ℤ → ℚ), Int.cast_injective⟩, Int.cast_le⟩ (coeffRingHom f x) n
  exact this

theorem laurentEmb_coeff_of_not_mem (f : F →+* K) (x : LaurentSeries F) {g : ℚ}
    (hg : g ∉ Set.range ((↑) : ℤ → ℚ)) : (laurentEmb f x).coeff g = 0 := by
  show (HahnSeries.embDomain ⟨⟨((↑) : ℤ → ℚ), Int.cast_injective⟩, Int.cast_le⟩
    (coeffRingHom f x)).coeff g = 0
  exact HahnSeries.embDomain_of_notMem_range hg

theorem laurentEmb_single (f : F →+* K) (n : ℤ) (a : F) :
    laurentEmb f (HahnSeries.single n a) = HahnSeries.single (n : ℚ) (f a) := by
  ext g
  by_cases hmem : g ∈ Set.range ((↑) : ℤ → ℚ)
  · obtain ⟨m, rfl⟩ := hmem
    rw [laurentEmb_coeff_intCast, HahnSeries.coeff_single, HahnSeries.coeff_single]
    by_cases h : m = n
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by exact_mod_cast h')), map_zero]
  · rw [laurentEmb_coeff_of_not_mem f _ hmem, HahnSeries.coeff_single_of_ne]
    rintro rfl
    exact hmem ⟨n, rfl⟩

theorem laurentEmb_C (f : F →+* K) (a : F) :
    laurentEmb f (HahnSeries.C a) = HahnSeries.C (f a) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply, laurentEmb_single, Int.cast_zero]

theorem laurentEmb_injective (f : F →+* K) : Function.Injective (laurentEmb f) :=
  (laurentEmb f).injective

theorem le_orderTop_laurentEmb (f : F →+* K) (x : LaurentSeries F) (D : ℤ)
    (h : ∀ n : ℤ, n < D → x.coeff n = 0) :
    ((D : ℚ) : WithTop ℚ) ≤ (laurentEmb f x).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro g hg
  by_cases hmem : g ∈ Set.range ((↑) : ℤ → ℚ)
  · obtain ⟨n, rfl⟩ := hmem
    have hn : n < D := by exact_mod_cast (WithTop.coe_lt_coe.mp hg)
    rw [laurentEmb_coeff_intCast, h n hn, map_zero]
  · exact laurentEmb_coeff_of_not_mem f x hmem

open scoped _root_.LaurentSeries.XAdic in

theorem continuous_laurentEmb (f : F →+* K) : Continuous (laurentEmb f) := by
  apply continuous_of_continuousAt_zero (laurentEmb f).toAddMonoidHom
  rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero (LaurentSeries F) (WithZero (Multiplicative ℤ))).tendsto_iff
      (Valued.hasBasis_nhds_zero (HahnSeries ℚ K) (Multiplicative (WithTop ℚ)ᵒᵈ))]
  rintro γ -

  have hγemb : ValueGroup₀.embedding (↑γ : ValueGroup₀ (.ofClass (Valued.v (R := HahnSeries ℚ K))))
      ≠ (0 : Multiplicative (WithTop ℚ)ᵒᵈ) := fun h ↦
    γ.ne_zero (ValueGroup₀.embedding_strictMono.injective (h.trans (map_zero _).symm))
  obtain ⟨Mγ, hMγ⟩ := WithTop.ne_top_iff_exists.mp ((gamma0_ne_zero_iff _).mp hγemb)
  obtain ⟨D, hD⟩ := exists_int_gt Mγ

  refine ⟨Units.mk0 (Valued.v.restrict (HahnSeries.single D (1 : F) : LaurentSeries F))
      ((Valued.v.restrict).ne_zero_iff.mpr (HahnSeries.single_ne_zero one_ne_zero)), trivial, ?_⟩
  intro x hx
  simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx
  rw [LaurentSeries.valuation_single_zpow] at hx
  have hcoeff : ∀ n : ℤ, n < D → x.coeff n = 0 :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (K := F)).mp hx.le
  have hord := le_orderTop_laurentEmb f x D hcoeff
  simp only [Set.mem_ofPred_eq]
  rw [Valuation.restrict_lt_iff_lt_embedding, valued_apply]
  change (OrderDual.ofDual (Multiplicative.toAdd
      (ValueGroup₀.embedding ((γ : ValueGroup₀ (.ofClass (Valued.v (R := HahnSeries ℚ K)))))))
    : WithTop ℚ) < ((laurentEmb f).toAddMonoidHom x).orderTop
  rw [← hMγ]
  calc ((Mγ : ℚ) : WithTop ℚ) < ((D : ℚ) : WithTop ℚ) := by exact_mod_cast hD
    _ ≤ (laurentEmb f x).orderTop := hord

section TateCompat

open scoped LaurentSeries.XAdic

theorem laurentEmb_tsum (f : F →+* K) {ι : Type*} {g : ι → LaurentSeries F} (hg : Summable g) :
    laurentEmb f (∑' i, g i) = ∑' i, laurentEmb f (g i) :=
  (hg.hasSum.map (laurentEmb f) (continuous_laurentEmb f)).tsum_eq.symm

theorem laurentEmb_xfun (f : F →+* K) (w : LaurentSeries F) :
    laurentEmb f (TateCurve.xfun w) = TateCurve.xfun (laurentEmb f w) := by
  simp only [TateCurve.xfun, map_div₀, map_pow, map_sub, map_one]

theorem laurentEmb_yfun (f : F →+* K) (w : LaurentSeries F) :
    laurentEmb f (TateCurve.yfun w) = TateCurve.yfun (laurentEmb f w) := by
  simp only [TateCurve.yfun, map_div₀, map_pow, map_sub, map_one]

theorem laurentEmb_term (f : F →+* K) (c : ℕ → ℕ) (q : LaurentSeries F) (n : ℕ) :
    laurentEmb f (TateCurve.term c q n) = TateCurve.term c (laurentEmb f q) n := by
  simp only [TateCurve.term, map_mul, map_natCast, map_div₀, map_sub, map_one, map_pow]

theorem laurentEmb_coeffSum (f : F →+* K) (c : ℕ → ℕ) {q : LaurentSeries F} (hq : ‖q‖₊ < 1) :
    laurentEmb f (TateCurve.coeffSum c q) = TateCurve.coeffSum c (laurentEmb f q) := by
  rw [TateCurve.coeffSum, TateCurve.coeffSum, laurentEmb_tsum f (TateCurve.summable_term c hq)]
  exact tsum_congr fun n => laurentEmb_term f c q n

theorem laurentEmb_a₄ (f : F →+* K) {q : LaurentSeries F} (hq : ‖q‖₊ < 1) :
    laurentEmb f (TateCurve.a₄ q) = TateCurve.a₄ (laurentEmb f q) := by
  rw [TateCurve.a₄, TateCurve.a₄, map_neg, laurentEmb_coeffSum f _ hq]

theorem laurentEmb_a₆ (f : F →+* K) {q : LaurentSeries F} (hq : ‖q‖₊ < 1) :
    laurentEmb f (TateCurve.a₆ q) = TateCurve.a₆ (laurentEmb f q) := by
  rw [TateCurve.a₆, TateCurve.a₆, map_neg, laurentEmb_coeffSum f _ hq]

theorem curve_map_laurentEmb (f : F →+* K) {q : LaurentSeries F} (hq : ‖q‖₊ < 1) :
    (TateCurve.curve q).map (laurentEmb f) = TateCurve.curve (laurentEmb f q) := by
  simp only [TateCurve.curve, WeierstrassCurve.map, map_one, map_zero, laurentEmb_a₄ f hq,
    laurentEmb_a₆ f hq]

theorem laurentEmb_s₁ (f : F →+* K) {q : LaurentSeries F} (hq : ‖q‖₊ < 1) :
    laurentEmb f (TateCurve.s₁ q) = TateCurve.s₁ (laurentEmb f q) := by
  rw [TateCurve.s₁, TateCurve.s₁, laurentEmb_coeffSum f _ hq]

theorem laurentEmb_xTerm (f : F →+* K) (q u : LaurentSeries F) (n : ℤ) :
    laurentEmb f (TateCurve.xTerm q u n) = TateCurve.xTerm (laurentEmb f q) (laurentEmb f u) n := by
  rw [TateCurve.xTerm, TateCurve.xTerm, laurentEmb_xfun, map_mul, map_zpow₀]

theorem laurentEmb_yTerm (f : F →+* K) (q u : LaurentSeries F) (n : ℤ) :
    laurentEmb f (TateCurve.yTerm q u n) = TateCurve.yTerm (laurentEmb f q) (laurentEmb f u) n := by
  rw [TateCurve.yTerm, TateCurve.yTerm, laurentEmb_yfun, map_mul, map_zpow₀]

theorem laurentEmb_pointX (f : F →+* K) {q u : LaurentSeries F} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hu0 : u ≠ 0) :
    laurentEmb f (TateCurve.pointX q u) = TateCurve.pointX (laurentEmb f q) (laurentEmb f u) := by
  rw [TateCurve.pointX, TateCurve.pointX, map_sub, map_mul, map_ofNat, laurentEmb_s₁ f hq,
    laurentEmb_tsum f (TateCurve.summable_xTerm hq0 hq hu0)]
  congr 1
  exact tsum_congr fun n => laurentEmb_xTerm f q u n

theorem laurentEmb_pointY (f : F →+* K) {q u : LaurentSeries F} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1)
    (hu0 : u ≠ 0) :
    laurentEmb f (TateCurve.pointY q u) = TateCurve.pointY (laurentEmb f q) (laurentEmb f u) := by
  rw [TateCurve.pointY, TateCurve.pointY, map_add, laurentEmb_s₁ f hq,
    laurentEmb_tsum f (TateCurve.summable_yTerm hq0 hq hu0)]
  congr 1
  exact tsum_congr fun n => laurentEmb_yTerm f q u n

end TateCompat

end HahnSeries.XAdicRat

namespace HahnSeries
namespace XAdicRat

variable {K : Type*} [Field K]

theorem norm_C_eq_one {a : K} (ha : a ≠ 0) : ‖(HahnSeries.C a : HahnSeries ℚ K)‖ = 1 := by
  have hord : (HahnSeries.C a : HahnSeries ℚ K).orderTop = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.orderTop_single ha, WithTop.coe_zero]
  have hone : (1 : HahnSeries ℚ K).orderTop = 0 := by
    rw [← HahnSeries.C_one, HahnSeries.C_apply, HahnSeries.orderTop_single one_ne_zero,
      WithTop.coe_zero]
  refine le_antisymm ?_ ?_
  · rw [Valued.toNormedField.norm_le_one_iff,
      ← (Valued.v : Valuation (HahnSeries ℚ K) (Multiplicative (WithTop ℚ)ᵒᵈ)).map_one,
      valued_le_valued_iff, hord, hone]
  · rw [Valued.toNormedField.one_le_norm_iff,
      ← (Valued.v : Valuation (HahnSeries ℚ K) (Multiplicative (WithTop ℚ)ᵒᵈ)).map_one,
      valued_le_valued_iff, hord, hone]

end HahnSeries.XAdicRat

namespace LaurentSeries
namespace XAdic

open scoped LaurentSeries.XAdic

variable {F : Type*} [Field F]

theorem norm_C_le_one (a : F) : ‖(HahnSeries.C a : LaurentSeries F)‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff]
  have h : Valued.v (HahnSeries.C a : LaurentSeries F) ≤ WithZero.exp (-(0 : ℤ)) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]
  simpa using h

theorem norm_C_eq_one {a : F} (ha : a ≠ 0) : ‖(HahnSeries.C a : LaurentSeries F)‖ = 1 := by
  have h1 := norm_C_le_one a
  have h2 := norm_C_le_one a⁻¹
  have hprod : ‖(HahnSeries.C a : LaurentSeries F)‖ * ‖(HahnSeries.C a⁻¹ : LaurentSeries F)‖ = 1 := by
    rw [← norm_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, norm_one]
  have h0 : 0 ≤ ‖(HahnSeries.C a : LaurentSeries F)‖ := norm_nonneg _
  refine le_antisymm h1 ?_
  calc (1 : ℝ) = ‖(HahnSeries.C a : LaurentSeries F)‖ * ‖(HahnSeries.C a⁻¹ : LaurentSeries F)‖ :=
        hprod.symm
    _ ≤ ‖(HahnSeries.C a : LaurentSeries F)‖ * 1 := mul_le_mul_of_nonneg_left h2 h0
    _ = _ := mul_one _

end LaurentSeries.XAdic

end
