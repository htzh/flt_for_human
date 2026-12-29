/-
The compact slab comparison: Borel density, determinant slabs, and the covering predicate.

The determinant slab `detSlab a b` and the covering predicate `IsCoveredBy`, the compact-slab comparison that transfers a Petersson integral from a window to a fundamental domain, and Borel density: the unipotent-diagonal-central products are dense, which is what turns a match vector into a value equality.

## The seam

This module is the home of the vocabulary the later modules of the row import: the
declarations below are public and stated exactly as the pin states them, so a later
module imports them instead of re-proving them.  The module's own private development —
the `BorelDensity` block (pin 3012–3821) and the `MeasureTheory` block (pin 4195–4277) —
is ported `private` at the pin's names; the whole pin range 3012–4277 is transcribed, and
no declaration is `sorry`-bodied.

Reference (public mirror, pinned):
<https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b3/S_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean>

spec-pin: Theorems/Thm_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean
spec-pin: P2M/Sol/S_AutomorphicForm_exists_setLIntegral_sub_sum_translate_sq_lt_of_agreesAwayFromFinite_of_coversModCentre_ample.lean
-/
module

public import FLTForHuman.AutomorphicForm.Adelic.Basic
public import FLTForHuman.AutomorphicForm.Adelic.ProductionPins
public import FLTForHuman.AutomorphicForm.Adelic.PeterssonSlabPairing
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCovering
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.SlabCoveringTheorems
public import FLTForHuman.AutomorphicForm.Adelic.TestFnTop
public import FLTForHuman.NumberTheory.AdelicHaar.MulRightInvariant
public import FLTForHuman.AutomorphicForm.Adelic.HeckeCosetSeam
public import FLTForHuman.AutomorphicForm.Adelic.WhittakerCoefficient
public import FLTForHuman.RepTheory.LocalLanglands.UnramifiedWhittaker
public import FLTForHuman.NumberTheory.AdelicDock.LocalEmbedding
public import FLTForHuman.NumberTheory.NumberField.TateGlobal.Defs
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.AmpleWindowData
public import FLTForHuman.AutomorphicForm.Adelic.LevelCompactness
public import FLTForHuman.AutomorphicForm.Adelic.BorelSubgroup
public import FLTForHuman.AutomorphicForm.Adelic.AdelicIwasawa
public import FLTForHuman.AutomorphicForm.Adelic.MaximalCompactFactors
public import FLTForHuman.AutomorphicForm.Adelic.ArchDerivCasimir
public import FLTForHuman.AutomorphicForm.Adelic.Siegel.Reduction
public import FLTForHuman.NumberTheory.SiegelVolume
public import FLTForHuman.NumberTheory.AdelicHeight
public import FLTForHuman.HeckeCharacter.Equality

@[expose] public section

set_option autoImplicit false
-- the row's statements bind `letI`/instances for the adelic measures
set_option linter.style.haveILetI false

open IsDedekindDomain NumberField NumberField.AdelicBox NumberField.AdelicLevel
open MeasureTheory Matrix Filter Topology
open NumberField.AdelicHaar
open AutomorphicForm AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering
open FundamentalDomainSlab AdelicDock HeckeIntegralSeam UnramifiedWhittaker
open scoped Classical ENNReal NNReal ProbabilityTheory nonZeroDivisors

noncomputable section

namespace AutomorphicForm

variable {K : Type} [Field K] [NumberField K]
variable (K)
variable {K}

section

section BorelDensity

variable (K)

private def globalUpperSet : Set (AdelicGL2 (𝓞 K) K) :=
  {g | ∃ (γ : GL (Fin 2) K) (x : AdeleRing (𝓞 K) K) (t z : (AdeleRing (𝓞 K) K)ˣ),
    g = globalPoints (𝓞 K) K γ *
      (unipotentGL2 (R := AdeleRing (𝓞 K) K) x * diagOne t * centralScalar (𝓞 K) K z)}

omit [NumberField K] in
private theorem exists_row_eq (p q : K) (hpq : p ≠ 0 ∨ q ≠ 0) :
    ∃ γ : GL (Fin 2) K, (γ : Matrix (Fin 2) (Fin 2) K) 1 0 = p ∧ (γ : Matrix (Fin 2) (Fin 2) K) 1 1 = q := by
  by_cases hq : q = 0
  · subst hq
    have hp : p ≠ 0 := hpq.resolve_right (fun h => h rfl)
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; p, 0] ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; simpa using hp
    · rfl
    · rfl
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; p, q] ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; simpa using hq
    · rfl
    · rfl

private theorem mul_lowerUnipotentGL2_neg_mem_borelSubgroup {A : Type*} [CommRing A] (g : GL (Fin 2) A) (d : Aˣ)
    (hd : (g : Matrix (Fin 2) (Fin 2) A) 1 1 = d) :
    g * lowerUnipotentGL2 (-((g : Matrix (Fin 2) (Fin 2) A) 1 0 * ((d⁻¹ : Aˣ) : A))) ∈ borelSubgroup A := by
  rw [mem_borelSubgroup_iff, Matrix.GeneralLinearGroup.coe_mul, lowerUnipotentGL2_coe, Matrix.mul_apply,
    Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, hd]
  linear_combination (-((g : Matrix (Fin 2) (Fin 2) A) 1 0)) * Units.mul_inv d

private theorem eq_mul_lowerUnipotentGL2_neg_mul {A : Type*} [CommRing A] (g : GL (Fin 2) A) (y : A) :
    g = g * lowerUnipotentGL2 (-y) * lowerUnipotentGL2 y := by
  rw [mul_assoc, ← lowerUnipotentGL2_add, neg_add_cancel, lowerUnipotentGL2_zero, mul_one]

private theorem exists_eq_unipotentGL2_mul_diagOne_mul_centralScalar_of_mem_adelicBorel
    (b : AdelicGL2 (𝓞 K) K) (hb : b ∈ adelicBorel (𝓞 K) K) :
    ∃ (x : AdeleRing (𝓞 K) K) (t z : (AdeleRing (𝓞 K) K)ˣ),
      b = unipotentGL2 (R := AdeleRing (𝓞 K) K) x * diagOne t * centralScalar (𝓞 K) K z := by
  have h10 : (b : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 1 0 = 0 := hb
  have hp := borelDiagFst_apply_val (⟨b, hb⟩ : ↥(adelicBorel (𝓞 K) K))
  have hr := borelDiagSnd_apply_val (⟨b, hb⟩ : ↥(adelicBorel (𝓞 K) K))
  set p : (AdeleRing (𝓞 K) K)ˣ := borelDiagFst (⟨b, hb⟩ : ↥(adelicBorel (𝓞 K) K)) with hp_def
  set r : (AdeleRing (𝓞 K) K)ˣ := borelDiagSnd (⟨b, hb⟩ : ↥(adelicBorel (𝓞 K) K)) with hr_def
  simp only at hp hr
  refine ⟨(b : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) 0 1 * ((r⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K),
    p * r⁻¹, r, ?_⟩
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  simp only [unipotentGL2_coe, centralScalar, Matrix.GeneralLinearGroup.scalar,
    Units.coe_map, Matrix.mul_apply, Fin.sum_univ_two, diagOne_coe_apply, Units.val_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Matrix.of_apply, h10, ← hp, ← hr, mul_assoc, Units.inv_mul]

theorem mem_finiteIntegralGL2_of_forall_finComponent (g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))
    (h : ∀ (v : HeightOneSpectrum (𝓞 K)) (i j : Fin 2),
      (finComponent (𝓞 K) K v g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j ∈ v.adicCompletionIntegers K ∧
      (finComponent (𝓞 K) K v g⁻¹ : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j ∈
        v.adicCompletionIntegers K) :
    g ∈ finiteIntegralGL2 (𝓞 K) K := by
  refine mem_finiteIntegralGL2_iff.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · intro v
    exact (h v i j).1
  · intro v
    exact (h v i j).2

theorem mem_maximalCompactAway_of (S : Finset (HeightOneSpectrum (𝓞 K))) (k : AdelicGL2 (𝓞 K) K)
    (hfin : glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K) (harch : glArch (𝓞 K) K k = 1)
    (hS : ∀ v ∈ S, finComponent (𝓞 K) K v (glFin (𝓞 K) K k) = 1) :
    k ∈ maximalCompactAway K S := by
  refine mem_maximalCompactAway_iff.2 ⟨mem_adelicMaximalCompact_iff.2 ⟨hfin, fun w => ?_⟩, harch, hS⟩
  rw [harch, map_one]
  exact isRowIsometry_one

private theorem finEmbed_localEmbed_mem_adelicBorel (v : HeightOneSpectrum (𝓞 K))
    (m : GL (Fin 2) (v.adicCompletion K)) (hm : m ∈ borelSubgroup (v.adicCompletion K)) :
    finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v m) ∈ adelicBorel (𝓞 K) K := by
  rw [mem_borelSubgroup_iff] at hm ⊢
  rw [coe_finEmbed]
  refine Prod.ext ?_ ?_
  · show ((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) 1 0) = 0
    exact Matrix.one_apply_ne (by decide)
  · show localMat (𝓞 K) K v (m : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0 = 0
    ext w
    by_cases hw : w = v
    · subst hw
      rw [localMat_apply_self, hm]
      rfl
    · rw [localMat_apply_of_ne (𝓞 K) K v _ 1 0 hw]
      exact Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)

private theorem continuous_lowerUnipotentGL2 {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous fun y : A => lowerUnipotentGL2 y := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [lowerUnipotentGL2] <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [lowerUnipotentGL2] <;> fun_prop

private theorem exists_finset_forall_mem_of_mem_maximalCompactAway (W : Set (AdelicGL2 (𝓞 K) K))
    (hW : W ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K)) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)), ∀ k : AdelicGL2 (𝓞 K) K, k ∈ maximalCompactAway K S₀ → k ∈ W := by
  obtain ⟨S₀, hS₀⟩ := exists_maximalCompactAway_subset_of_mem_nhds_one K W hW
  exact ⟨S₀, fun k hk => hS₀ hk⟩

theorem continuous_splice (v : HeightOneSpectrum (𝓞 K)) (a : FiniteAdeleRing (𝓞 K) K) :
    Continuous (fun t : v.adicCompletion K => AdelicDock.splice (𝓞 K) K v a t) := by
  classical
  let S : Set (HeightOneSpectrum (𝓞 K)) := {w | w ≠ v ∧ a w ∈ w.adicCompletionIntegers K}
  have hSc : (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 K))) ≤ Filter.principal S := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite]
    have hfin : {w : HeightOneSpectrum (𝓞 K) | ¬ (a w ∈ w.adicCompletionIntegers K)}.Finite :=
      Filter.eventually_cofinite.mp a.2
    refine (hfin.union (Set.finite_singleton v)).subset ?_
    intro w hw
    by_cases hwv : w = v
    · exact Or.inr (by simp [hwv])
    · refine Or.inl ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, S] at hw
      exact hw hwv
  let f : v.adicCompletion K → RestrictedProduct (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K)
      (fun w => (w.adicCompletionIntegers K : Set (w.adicCompletion K))) (Filter.principal S) :=
    fun t => ⟨Function.update (⇑a) v t, Filter.eventually_principal.mpr fun w hw => by
      rw [Function.update_of_ne hw.1]; exact hw.2⟩
  have hf : Continuous f := by
    refine RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr fun w => ?_
    by_cases hw : w = v
    · subst hw
      show Continuous fun t => Function.update (⇑a) w t w
      simp_rw [Function.update_self]
      exact continuous_id
    · show Continuous fun t => Function.update (⇑a) v t w
      simp_rw [Function.update_of_ne hw]
      exact continuous_const
  have heq : (fun t : v.adicCompletion K => AdelicDock.splice (𝓞 K) K v a t) =
      RestrictedProduct.inclusion _ _ hSc ∘ f := by
    funext t
    rfl
  rw [heq]
  exact (RestrictedProduct.continuous_inclusion hSc).comp hf

private theorem continuous_localEmbed (v : HeightOneSpectrum (𝓞 K)) : Continuous (localEmbed (𝓞 K) K v) := by
  have hmat : Continuous (localMat (𝓞 K) K v) := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_splice K v _).comp ((continuous_apply j).comp (continuous_apply i))
  refine Units.continuous_iff.mpr ⟨hmat.comp Units.continuous_val, ?_⟩
  exact hmat.comp Units.continuous_coe_inv


private theorem exists_nhds_forall_prod_finEmbed_localEmbed_mem {W : Set (AdelicGL2 (𝓞 K) K)}
    (hW : W ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K)) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ U : (v : HeightOneSpectrum (𝓞 K)) → Set (GL (Fin 2) (v.adicCompletion K)),
      (∀ v, U v ∈ 𝓝 (1 : GL (Fin 2) (v.adicCompletion K))) ∧
      ∀ k : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K), (∀ v ∈ S, k v ∈ U v) →
        (S.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (k v))).prod ∈ W := by
  classical
  let P : ((v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K)) → AdelicGL2 (𝓞 K) K :=
    fun k => (S.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (k v))).prod
  have hP : Continuous P := by
    refine continuous_list_prod S.toList fun v _ => ?_
    exact ((continuous_finEmbed K).comp (continuous_localEmbed K v)).comp (continuous_apply v)
  have hP1 : P 1 = 1 := by
    have h : (S.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v ((1 :
        (w : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (w.adicCompletion K)) v))) = S.toList.map fun _ => 1 := by
      refine List.map_congr_left fun v _ => ?_
      rw [Pi.one_apply, map_one, map_one]
    show (S.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v ((1 :
        (w : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (w.adicCompletion K)) v))).prod = 1
    rw [h, List.map_const', List.prod_replicate, one_pow]
  have hmem : P ⁻¹' W ∈ 𝓝 (1 : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K)) :=
    hP.continuousAt.preimage_mem_nhds (by rw [hP1]; exact hW)
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, -, t, ht, htW⟩ := hmem
  refine ⟨t, fun v => ht v, fun k hk => ?_⟩
  let k' : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K) := fun v => if v ∈ S then k v else 1
  have hk' : k' ∈ I.pi t := by
    intro v _
    by_cases hv : v ∈ S
    · simp only [k', hv, ite_true]; exact hk v hv
    · simp only [k', hv, ite_false]; exact mem_of_mem_nhds (ht v)
  have hPk : P k' = P k := by
    show (S.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (k' v))).prod =
      (S.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (k v))).prod
    rw [List.map_congr_left fun v hv => by rw [show k' v = k v from ite_eq_left (Finset.mem_toList.mp hv)]]
  have h := htW hk'
  rw [Set.mem_preimage, hPk] at h
  exact h

open scoped Classical in
private theorem archEmbed_mem_adelicBorel (w : InfinitePlace K) (m : GL (Fin 2) w.Completion)
    (hm : m ∈ borelSubgroup w.Completion) : SiegelVolume.archEmbed K w m ∈ adelicBorel (𝓞 K) K := by
  rw [mem_borelSubgroup_iff] at hm ⊢
  show SiegelVolume.infMat K (SiegelVolume.archPiMat K w (m : Matrix (Fin 2) (Fin 2) w.Completion)) 1 0 = 0
  simp only [SiegelVolume.infMat, SiegelVolume.archPiMat]
  refine Prod.ext ?_ ?_
  · show Function.update ((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing K)) 1 0) w
        ((m : Matrix (Fin 2) (Fin 2) w.Completion) 1 0) = 0
    rw [hm, Matrix.one_apply_ne (by decide)]
    exact Function.update_eq_self_iff.2 rfl
  · exact Matrix.one_apply_ne (by decide)

open scoped Classical in
private theorem continuous_infMat_archPiMat (w : InfinitePlace K) :
    Continuous fun m : Matrix (Fin 2) (Fin 2) w.Completion =>
      SiegelVolume.infMat K (SiegelVolume.archPiMat K w m) := by
  refine continuous_matrix fun i j => ?_
  have h1 : Continuous fun m : Matrix (Fin 2) (Fin 2) w.Completion => m i j :=
    (continuous_apply j).comp (continuous_apply i)
  simp only [SiegelVolume.infMat, SiegelVolume.archPiMat]
  exact (continuous_const.update w h1).prodMk continuous_const

private theorem continuous_archEmbed (w : InfinitePlace K) : Continuous (SiegelVolume.archEmbed K w) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_infMat_archPiMat K w).comp Units.continuous_val
  · exact (continuous_infMat_archPiMat K w).comp Units.continuous_coe_inv

private theorem exists_nhds_forall_prod_archEmbed_mem {W : Set (AdelicGL2 (𝓞 K) K)}
    (hW : W ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K)) :
    ∃ U : (w : InfinitePlace K) → Set (GL (Fin 2) w.Completion),
      (∀ w, U w ∈ 𝓝 (1 : GL (Fin 2) w.Completion)) ∧
      ∀ k : (w : InfinitePlace K) → GL (Fin 2) w.Completion, (∀ w, k w ∈ U w) →
        ((Finset.univ : Finset (InfinitePlace K)).toList.map fun w => SiegelVolume.archEmbed K w (k w)).prod ∈ W := by
  let P : ((w : InfinitePlace K) → GL (Fin 2) w.Completion) → AdelicGL2 (𝓞 K) K :=
    fun k => ((Finset.univ : Finset (InfinitePlace K)).toList.map fun w => SiegelVolume.archEmbed K w (k w)).prod
  have hP : Continuous P :=
    continuous_list_prod (f := fun (w : InfinitePlace K) (k : (w : InfinitePlace K) → GL (Fin 2) w.Completion) =>
      SiegelVolume.archEmbed K w (k w)) _ fun w _ => (continuous_archEmbed K w).comp (continuous_apply w)
  have hP1 : P 1 = 1 := by
    simp [P]
  have hmem : P ⁻¹' W ∈ 𝓝 (1 : (w : InfinitePlace K) → GL (Fin 2) w.Completion) :=
    hP.continuousAt.preimage_mem_nhds (by rw [hP1]; exact hW)
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, -, u, hu, huW⟩ := hmem
  exact ⟨u, fun w => hu w, fun k hk => huW (fun w _ => hk w)⟩

private theorem exists_nhds_zero_one_lowerUnipotentGL2_div_mem {A : Type*} [Field A] [TopologicalSpace A]
    [IsTopologicalDivisionRing A] [T1Space A] (U : Set (GL (Fin 2) A)) (hU : U ∈ 𝓝 (1 : GL (Fin 2) A)) :
    ∃ V₁ ∈ 𝓝 (0 : A), ∃ V₂ ∈ 𝓝 (1 : A), ∀ c ∈ V₁, ∀ d ∈ V₂, d ≠ 0 ∧ lowerUnipotentGL2 (c / d) ∈ U := by
  have hf : ContinuousAt (fun p : A × A => lowerUnipotentGL2 (p.1 / p.2)) ((0 : A), (1 : A)) := by
    have hdiv : ContinuousAt (fun p : A × A => p.1 / p.2) ((0 : A), (1 : A)) :=
      continuousAt_fst.div continuousAt_snd one_ne_zero
    exact (continuous_lowerUnipotentGL2.continuousAt).comp hdiv
  have hpre : (fun p : A × A => lowerUnipotentGL2 (p.1 / p.2)) ⁻¹' U ∈ 𝓝 ((0 : A), (1 : A)) := by
    refine hf.preimage_mem_nhds ?_
    simpa only [zero_div, lowerUnipotentGL2_zero] using hU
  rw [mem_nhds_prod_iff] at hpre
  obtain ⟨V₁, hV₁, V₂, hV₂, hsub⟩ := hpre
  refine ⟨V₁, hV₁, V₂ ∩ {d | d ≠ 0}, Filter.inter_mem hV₂ (isOpen_ne.mem_nhds one_ne_zero), ?_⟩
  intro c hc d hd
  exact ⟨hd.2, hsub (Set.mk_mem_prod hc hd.1)⟩

private theorem exists_forall_algebraMap_mem (S : Finset (HeightOneSpectrum (𝓞 K)))
    (tf : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) (ta : (w : InfinitePlace K) → w.Completion)
    (Vf : (v : HeightOneSpectrum (𝓞 K)) → Set (v.adicCompletion K)) (Va : (w : InfinitePlace K) → Set w.Completion)
    (hVf : ∀ v ∈ S, Vf v ∈ 𝓝 (tf v)) (hVa : ∀ w, Va w ∈ 𝓝 (ta w)) :
    ∃ x : K, (∀ v ∈ S, algebraMap K (v.adicCompletion K) x ∈ Vf v) ∧ ∀ w, algebraMap K w.Completion x ∈ Va w := by
  have hdense := denseRange_algebraMap_adicCompletion_pi_prod_infinitePlace_pi (K := K) S
  let pt : ((v : S) → v.1.adicCompletion K) × ((w : InfinitePlace K) → w.Completion) :=
    ((fun v : S => tf v.1), ta)
  have hO : (Set.univ.pi fun v : S => Vf v.1) ×ˢ (Set.univ.pi Va) ∈ 𝓝 pt := by
    refine prod_mem_nhds ?_ ?_
    · exact set_pi_mem_nhds Set.finite_univ fun v _ => hVf v.1 v.2
    · exact set_pi_mem_nhds Set.finite_univ fun w _ => hVa w
  obtain ⟨y, hyO, x, rfl⟩ := mem_closure_iff_nhds.1 (hdense pt) _ hO
  refine ⟨x, fun v hv => ?_, fun w => ?_⟩
  · exact hyO.1 ⟨v, hv⟩ (Set.mem_univ _)
  · exact hyO.2 w (Set.mem_univ _)

private theorem list_prod_map_eq_one {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M) (hf : ∀ j ∈ l, f j = 1) :
    (l.map f).prod = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  exact hf j hj

private theorem list_prod_map_eq_of_forall_ne {ι M : Type*} [Monoid M] (l : List ι) (hl : l.Nodup) (f : ι → M)
    (i : ι) (hi : i ∈ l) (hf : ∀ j ∈ l, j ≠ i → f j = 1) : (l.map f).prod = f i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 hi with rfl | hi'
    · rw [list_prod_map_eq_one l f fun j hj => hf j (List.mem_cons_of_mem _ hj) fun h => hl.1 (h ▸ hj), mul_one]
    · rw [hf a (List.mem_cons_self ..) fun h => hl.1 (h ▸ hi'), one_mul]
      exact ih hl.2 hi' fun j hj hji => hf j (List.mem_cons_of_mem _ hj) hji

omit [NumberField K] in
private theorem glArch_eq_of_forall_archComponent {x y : GL (Fin 2) (InfiniteAdeleRing K)}
    (h : ∀ w : InfinitePlace K, archComponent K w x = archComponent K w y) : x = y := by
  refine Units.ext (SiegelVolume.matrix_eq_of_forall_archEval K fun w => ?_)
  have hw := congrArg (fun z : GL (Fin 2) w.Completion => (z : Matrix (Fin 2) (Fin 2) w.Completion)) (h w)
  exact hw

open scoped Classical in
private theorem finComponent_glFin_list_prod_finEmbed_localEmbed (l : List (HeightOneSpectrum (𝓞 K))) (hl : l.Nodup)
    (k : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K)) (w : HeightOneSpectrum (𝓞 K)) :
    finComponent (𝓞 K) K w (glFin (𝓞 K) K (l.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (k v))).prod)
      = if w ∈ l then k w else 1 := by
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  split_ifs with hw
  · refine (list_prod_map_eq_of_forall_ne l hl
        (fun v => finComponent (𝓞 K) K w (glFin (𝓞 K) K (finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (k v)))))
        w hw fun v _ hvw => ?_).trans ?_
    · simp only [glFin_finEmbed]
      exact finComponent_localEmbed_of_ne (𝓞 K) K v (k v) hvw.symm
    · simp only [glFin_finEmbed]
      exact finComponent_localEmbed_self (𝓞 K) K w (k w)
  · refine list_prod_map_eq_one l _ fun v hv => ?_
    simp only [Function.comp_apply, glFin_finEmbed]
    exact finComponent_localEmbed_of_ne (𝓞 K) K v (k v) fun h => hw (h ▸ hv)

private theorem glArch_list_prod_finEmbed (l : List (HeightOneSpectrum (𝓞 K)))
    (k : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K)) :
    glArch (𝓞 K) K (l.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (k v))).prod = 1 := by
  rw [map_list_prod, List.map_map]
  exact list_prod_map_eq_one l _ fun v _ => glArch_finEmbed (𝓞 K) K _

private theorem glFin_list_prod_archEmbed (l : List (InfinitePlace K))
    (k : (w : InfinitePlace K) → GL (Fin 2) w.Completion) :
    glFin (𝓞 K) K (l.map fun w => SiegelVolume.archEmbed K w (k w)).prod = 1 := by
  rw [map_list_prod, List.map_map]
  exact list_prod_map_eq_one l _ fun w _ => SiegelVolume.glFin_archEmbed w (k w)

private theorem archComponent_glArch_list_prod_archEmbed (k : (w : InfinitePlace K) → GL (Fin 2) w.Completion)
    (w : InfinitePlace K) :
    archComponent K w (glArch (𝓞 K) K
      ((Finset.univ : Finset (InfinitePlace K)).toList.map fun w' =>
        SiegelVolume.archEmbed K w' (k w')).prod) = k w := by
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine (list_prod_map_eq_of_forall_ne (Finset.univ : Finset (InfinitePlace K)).toList (Finset.nodup_toList _)
      (fun w' => archComponent K w (glArch (𝓞 K) K (SiegelVolume.archEmbed K w' (k w')))) w
      (Finset.mem_toList.2 (Finset.mem_univ w)) fun w' _ hw' => ?_).trans ?_
  · exact SiegelVolume.archComponent_glArch_archEmbed_of_ne w' (k w') hw'.symm
  · exact SiegelVolume.archComponent_glArch_archEmbed_self w (k w)

private theorem list_prod_finEmbed_localEmbed_mem_adelicBorel (l : List (HeightOneSpectrum (𝓞 K)))
    (k : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K))
    (hk : ∀ v ∈ l, k v ∈ borelSubgroup (v.adicCompletion K)) :
    (l.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (k v))).prod ∈ adelicBorel (𝓞 K) K := by
  refine _root_.list_prod_mem fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  exact finEmbed_localEmbed_mem_adelicBorel K v (k v) (hk v hv)

private theorem list_prod_archEmbed_mem_adelicBorel (l : List (InfinitePlace K))
    (k : (w : InfinitePlace K) → GL (Fin 2) w.Completion) (hk : ∀ w ∈ l, k w ∈ borelSubgroup w.Completion) :
    (l.map fun w => SiegelVolume.archEmbed K w (k w)).prod ∈ adelicBorel (𝓞 K) K := by
  refine _root_.list_prod_mem fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  exact archEmbed_mem_adelicBorel K w (k w) (hk w hw)

private theorem finComponent_glFin_mem_borelSubgroup {b : AdelicGL2 (𝓞 K) K} (hb : b ∈ adelicBorel (𝓞 K) K)
    (v : HeightOneSpectrum (𝓞 K)) : finComponent (𝓞 K) K v (glFin (𝓞 K) K b) ∈ borelSubgroup (v.adicCompletion K) := by
  rw [mem_borelSubgroup_iff] at hb ⊢
  rw [finComponent_apply, glFin_apply, hb]
  rfl

private theorem archComponent_glArch_mem_borelSubgroup {b : AdelicGL2 (𝓞 K) K} (hb : b ∈ adelicBorel (𝓞 K) K)
    (w : InfinitePlace K) : archComponent K w (glArch (𝓞 K) K b) ∈ borelSubgroup w.Completion := by
  rw [mem_borelSubgroup_iff] at hb ⊢
  rw [archComponent_apply, glArch_apply, hb]
  rfl

private theorem mem_maximalCompactAway_of_components (S : Finset (HeightOneSpectrum (𝓞 K)))
    {A k : AdelicGL2 (𝓞 K) K} (hk : glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K) (harch : glArch (𝓞 K) K A = 1)
    (hS : ∀ v ∈ S, finComponent (𝓞 K) K v (glFin (𝓞 K) K A) = 1)
    (hoff : ∀ v ∉ S, finComponent (𝓞 K) K v (glFin (𝓞 K) K A) = finComponent (𝓞 K) K v (glFin (𝓞 K) K k)) :
    A ∈ maximalCompactAway K S := by
  refine mem_maximalCompactAway_of K S A ?_ harch hS
  obtain ⟨hk₁, hk₂⟩ := mem_finiteIntegralGL2_iff.1 hk
  refine mem_finiteIntegralGL2_of_forall_finComponent K _ fun v i j => ?_
  by_cases hv : v ∈ S
  · rw [map_inv, hS v hv, inv_one]
    constructor <;>
      · rw [Units.val_one, Matrix.one_apply]
        split_ifs <;> simp
  · rw [map_inv, hoff v hv, ← map_inv]
    exact ⟨hk₁ i j v, hk₂ i j v⟩

private theorem exists_nhds_row_mul_mem {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    (u : GL (Fin 2) A) {V₁ V₂ : Set A} (hV₁ : V₁ ∈ 𝓝 (0 : A)) (hV₂ : V₂ ∈ 𝓝 (1 : A)) :
    ∃ N₁ ∈ 𝓝 (((u⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) 1 0),
      ∃ N₂ ∈ 𝓝 (((u⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) 1 1),
        ∀ p ∈ N₁, ∀ q ∈ N₂,
          p * (u : Matrix (Fin 2) (Fin 2) A) 0 0 + q * (u : Matrix (Fin 2) (Fin 2) A) 1 0 ∈ V₁ ∧
          p * (u : Matrix (Fin 2) (Fin 2) A) 0 1 + q * (u : Matrix (Fin 2) (Fin 2) A) 1 1 ∈ V₂ := by
  set r₀ : A := ((u⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) 1 0 with hr₀
  set r₁ : A := ((u⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) 1 1 with hr₁
  have hrow : ∀ j : Fin 2, r₀ * (u : Matrix (Fin 2) (Fin 2) A) 0 j + r₁ * (u : Matrix (Fin 2) (Fin 2) A) 1 j
      = (1 : Matrix (Fin 2) (Fin 2) A) 1 j := by
    intro j
    have h := congrFun (congrFun (Units.inv_mul u) 1) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h0 : r₀ * (u : Matrix (Fin 2) (Fin 2) A) 0 0 + r₁ * (u : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 := by
    rw [hrow 0]; simp
  have h1 : r₀ * (u : Matrix (Fin 2) (Fin 2) A) 0 1 + r₁ * (u : Matrix (Fin 2) (Fin 2) A) 1 1 = 1 := by
    rw [hrow 1]; simp
  let Φ : A × A → A × A := fun x =>
    (x.1 * (u : Matrix (Fin 2) (Fin 2) A) 0 0 + x.2 * (u : Matrix (Fin 2) (Fin 2) A) 1 0,
     x.1 * (u : Matrix (Fin 2) (Fin 2) A) 0 1 + x.2 * (u : Matrix (Fin 2) (Fin 2) A) 1 1)
  have hΦ : Continuous Φ := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
    · exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  have hΦr : Φ (r₀, r₁) = ((0 : A), (1 : A)) := by
    simp only [Φ, h0, h1]
  have hpre : Φ ⁻¹' (V₁ ×ˢ V₂) ∈ 𝓝 (r₀, r₁) := by
    refine hΦ.continuousAt.preimage_mem_nhds ?_
    rw [hΦr]
    exact prod_mem_nhds hV₁ hV₂
  rw [mem_nhds_prod_iff] at hpre
  obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ := hpre
  refine ⟨N₁, hN₁, N₂, hN₂, fun p hp q hq => ?_⟩
  have h := hsub (Set.mk_mem_prod hp hq)
  exact h

private theorem finComponent_globalPoints_entry (v : HeightOneSpectrum (𝓞 K)) (γ : GL (Fin 2) K) (i j : Fin 2) :
    (finComponent (𝓞 K) K v (glFin (𝓞 K) K (globalPoints (𝓞 K) K γ)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j
      = algebraMap K (v.adicCompletion K) ((γ : Matrix (Fin 2) (Fin 2) K) i j) := by
  rw [AdelicHeight.finComponent_globalPoints_apply]
  rfl

private theorem archComponent_globalPoints_entry (w : InfinitePlace K) (γ : GL (Fin 2) K) (i j : Fin 2) :
    (archComponent K w (glArch (𝓞 K) K (globalPoints (𝓞 K) K γ)) : Matrix (Fin 2) (Fin 2) w.Completion) i j
      = algebraMap K w.Completion ((γ : Matrix (Fin 2) (Fin 2) K) i j) := by
  rw [SiegelReduction.archComponent_globalPoints_apply]
  rfl

private theorem finComponent_globalPoints_mul_row (v : HeightOneSpectrum (𝓞 K)) (γ : GL (Fin 2) K)
    (g : AdelicGL2 (𝓞 K) K) (j : Fin 2) :
    (finComponent (𝓞 K) K v (glFin (𝓞 K) K (globalPoints (𝓞 K) K γ * g)) :
        Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 j
      = algebraMap K (v.adicCompletion K) ((γ : Matrix (Fin 2) (Fin 2) K) 1 0) *
          (finComponent (𝓞 K) K v (glFin (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 0 j +
        algebraMap K (v.adicCompletion K) ((γ : Matrix (Fin 2) (Fin 2) K) 1 1) *
          (finComponent (𝓞 K) K v (glFin (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 j := by
  rw [map_mul, map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, finComponent_globalPoints_entry,
    finComponent_globalPoints_entry]

private theorem archComponent_globalPoints_mul_row (w : InfinitePlace K) (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K)
    (j : Fin 2) :
    (archComponent K w (glArch (𝓞 K) K (globalPoints (𝓞 K) K γ * g)) : Matrix (Fin 2) (Fin 2) w.Completion) 1 j
      = algebraMap K w.Completion ((γ : Matrix (Fin 2) (Fin 2) K) 1 0) *
          (archComponent K w (glArch (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) w.Completion) 0 j +
        algebraMap K w.Completion ((γ : Matrix (Fin 2) (Fin 2) K) 1 1) *
          (archComponent K w (glArch (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) w.Completion) 1 j := by
  rw [map_mul, map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, archComponent_globalPoints_entry,
    archComponent_globalPoints_entry]

private theorem exists_globalPoints_forall_row_mem (g : AdelicGL2 (𝓞 K) K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Vf₁ Vf₂ : (v : HeightOneSpectrum (𝓞 K)) → Set (v.adicCompletion K))
    (hVf₁ : ∀ v ∈ S, Vf₁ v ∈ 𝓝 (0 : v.adicCompletion K)) (hVf₂ : ∀ v ∈ S, Vf₂ v ∈ 𝓝 (1 : v.adicCompletion K))
    (Va₁ Va₂ : (w : InfinitePlace K) → Set w.Completion)
    (hVa₁ : ∀ w, Va₁ w ∈ 𝓝 (0 : w.Completion)) (hVa₂ : ∀ w, Va₂ w ∈ 𝓝 (1 : w.Completion)) :
    ∃ γ : GL (Fin 2) K,
      (∀ v ∈ S,
        (finComponent (𝓞 K) K v (glFin (𝓞 K) K (globalPoints (𝓞 K) K γ * g)) :
          Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0 ∈ Vf₁ v ∧
        (finComponent (𝓞 K) K v (glFin (𝓞 K) K (globalPoints (𝓞 K) K γ * g)) :
          Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 1 ∈ Vf₂ v) ∧
      ∀ w : InfinitePlace K,
        (archComponent K w (glArch (𝓞 K) K (globalPoints (𝓞 K) K γ * g)) :
          Matrix (Fin 2) (Fin 2) w.Completion) 1 0 ∈ Va₁ w ∧
        (archComponent K w (glArch (𝓞 K) K (globalPoints (𝓞 K) K γ * g)) :
          Matrix (Fin 2) (Fin 2) w.Completion) 1 1 ∈ Va₂ w := by
  classical
  have hf : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ N₁ ∈ 𝓝 ((((finComponent (𝓞 K) K v (glFin (𝓞 K) K g))⁻¹ : GL (Fin 2) (v.adicCompletion K)) :
          Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0),
      ∃ N₂ ∈ 𝓝 ((((finComponent (𝓞 K) K v (glFin (𝓞 K) K g))⁻¹ : GL (Fin 2) (v.adicCompletion K)) :
          Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 1),
      ∀ p ∈ N₁, ∀ q ∈ N₂,
        p * (finComponent (𝓞 K) K v (glFin (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 0 0 +
          q * (finComponent (𝓞 K) K v (glFin (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0
          ∈ (if v ∈ S then Vf₁ v else Set.univ) ∧
        p * (finComponent (𝓞 K) K v (glFin (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 0 1 +
          q * (finComponent (𝓞 K) K v (glFin (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 1
          ∈ (if v ∈ S then Vf₂ v else Set.univ) := by
    intro v
    refine exists_nhds_row_mul_mem (finComponent (𝓞 K) K v (glFin (𝓞 K) K g)) ?_ ?_
    · split_ifs with hv
      · exact hVf₁ v hv
      · exact Filter.univ_mem
    · split_ifs with hv
      · exact hVf₂ v hv
      · exact Filter.univ_mem
  choose Nf₁ hNf₁ Nf₂ hNf₂ hNf using hf
  have ha : ∀ w : InfinitePlace K,
      ∃ N₁ ∈ 𝓝 ((((archComponent K w (glArch (𝓞 K) K g))⁻¹ : GL (Fin 2) w.Completion) :
          Matrix (Fin 2) (Fin 2) w.Completion) 1 0),
      ∃ N₂ ∈ 𝓝 ((((archComponent K w (glArch (𝓞 K) K g))⁻¹ : GL (Fin 2) w.Completion) :
          Matrix (Fin 2) (Fin 2) w.Completion) 1 1),
      ∀ p ∈ N₁, ∀ q ∈ N₂,
        p * (archComponent K w (glArch (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) w.Completion) 0 0 +
          q * (archComponent K w (glArch (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) w.Completion) 1 0 ∈ Va₁ w ∧
        p * (archComponent K w (glArch (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) w.Completion) 0 1 +
          q * (archComponent K w (glArch (𝓞 K) K g) : Matrix (Fin 2) (Fin 2) w.Completion) 1 1
          ∈ Va₂ w ∩ {d | d ≠ 0} := by
    intro w
    exact exists_nhds_row_mul_mem (archComponent K w (glArch (𝓞 K) K g)) (hVa₁ w)
      (Filter.inter_mem (hVa₂ w) (isOpen_ne.mem_nhds one_ne_zero))
  choose Na₁ hNa₁ Na₂ hNa₂ hNa using ha
  obtain ⟨p, hpf, hpa⟩ := exists_forall_algebraMap_mem K S _ _ Nf₁ Na₁ (fun v _ => hNf₁ v) hNa₁
  obtain ⟨q, hqf, hqa⟩ := exists_forall_algebraMap_mem K S _ _ Nf₂ Na₂ (fun v _ => hNf₂ v) hNa₂
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨rfl, rfl⟩ := hcon
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have h := (hNa w _ (hpa w) _ (hqa w)).2
    rw [map_zero] at h
    simp at h
  obtain ⟨γ, hγ0, hγ1⟩ := exists_row_eq K p q hpq
  refine ⟨γ, fun v hv => ?_, fun w => ?_⟩
  · have h := hNf v _ (hpf v hv) _ (hqf v hv)
    rw [ite_eq_left hv, ite_eq_left hv] at h
    rw [finComponent_globalPoints_mul_row, finComponent_globalPoints_mul_row, hγ0, hγ1]
    exact h
  · have h := hNa w _ (hpa w) _ (hqa w)
    rw [archComponent_globalPoints_mul_row, archComponent_globalPoints_mul_row, hγ0, hγ1]
    exact ⟨h.1, h.2.1⟩

private theorem inv_mul_inv_mul_eq_one_of_eq_mul {G : Type*} [Group G] {m B la : G} (cb : G) (hm : m = B * la) :
    (la * 1)⁻¹ * ((cb * (cb⁻¹ * B) * 1)⁻¹ * m) = 1 := by
  subst hm
  group

private theorem inv_mul_inv_mul_eq_one_of_eq_mul' {G : Type*} [Group G] {m B la : G} (cb : G) (hm : m = B * la) :
    (1 * la)⁻¹ * ((cb * 1 * (cb⁻¹ * B))⁻¹ * m) = 1 := by
  subst hm
  group

private theorem inv_mul_inv_mul_eq_of_eq_mul {G : Type*} [Group G] {m ck : G} (cb : G) (hm : m = cb * ck) :
    (1 * 1 : G)⁻¹ * ((cb * 1 * 1)⁻¹ * m) = ck := by
  subst hm
  group

private theorem remainder_map_eq {G H : Type*} [Group G] [Group H] (f : G → H) (hmul : ∀ x y, f (x * y) = f x * f y)
    (hinv : ∀ x, f x⁻¹ = (f x)⁻¹) (LF LA b cF cA h : G) :
    f ((LF * LA)⁻¹ * ((b * cF * cA)⁻¹ * h)) = (f LF * f LA)⁻¹ * ((f b * f cF * f cA)⁻¹ * f h) := by
  simp only [hmul, hinv]

private theorem remainder_mem_maximalCompactAway (S₀ : Finset (HeightOneSpectrum (𝓞 K))) (h b k : AdelicGL2 (𝓞 K) K)
    (hbk : h = b * k) (hk : glFin (𝓞 K) K k ∈ finiteIntegralGL2 (𝓞 K) K)
    (mf : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K))
    (hmf : mf = fun v => finComponent (𝓞 K) K v (glFin (𝓞 K) K h))
    (ma : (w : InfinitePlace K) → GL (Fin 2) w.Completion) (hma : ma = fun w => archComponent K w (glArch (𝓞 K) K h))
    (yf : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) (ya : (w : InfinitePlace K) → w.Completion)
    (cf : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K))
    (hcf : cf = fun v => (finComponent (𝓞 K) K v (glFin (𝓞 K) K b))⁻¹ * (mf v * lowerUnipotentGL2 (-(yf v))))
    (ca : (w : InfinitePlace K) → GL (Fin 2) w.Completion)
    (hca : ca = fun w => (archComponent K w (glArch (𝓞 K) K b))⁻¹ * (ma w * lowerUnipotentGL2 (-(ya w))))
    (corrF corrA LF LA : AdelicGL2 (𝓞 K) K)
    (hcorrF : corrF = (S₀.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (cf v))).prod)
    (hcorrA : corrA =
      ((Finset.univ : Finset (InfinitePlace K)).toList.map fun w => SiegelVolume.archEmbed K w (ca w)).prod)
    (hLF : LF = (S₀.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (lowerUnipotentGL2 (yf v)))).prod)
    (hLA : LA = ((Finset.univ : Finset (InfinitePlace K)).toList.map fun w =>
      SiegelVolume.archEmbed K w (lowerUnipotentGL2 (ya w))).prod) :
    (LF * LA)⁻¹ * ((b * corrF * corrA)⁻¹ * h) ∈ maximalCompactAway K S₀ := by
  subst hmf hma
  set A : AdelicGL2 (𝓞 K) K := (LF * LA)⁻¹ * ((b * corrF * corrA)⁻¹ * h) with hA
  have hmf_eq : ∀ v, finComponent (𝓞 K) K v (glFin (𝓞 K) K h)
      = finComponent (𝓞 K) K v (glFin (𝓞 K) K h) * lowerUnipotentGL2 (-(yf v)) * lowerUnipotentGL2 (yf v) :=
    fun v => eq_mul_lowerUnipotentGL2_neg_mul _ (yf v)
  have hma_eq : ∀ w, archComponent K w (glArch (𝓞 K) K h)
      = archComponent K w (glArch (𝓞 K) K h) * lowerUnipotentGL2 (-(ya w)) * lowerUnipotentGL2 (ya w) :=
    fun w => eq_mul_lowerUnipotentGL2_neg_mul _ (ya w)
  have hcompF : ∀ v, finComponent (𝓞 K) K v (glFin (𝓞 K) K A)
      = (finComponent (𝓞 K) K v (glFin (𝓞 K) K LF) * finComponent (𝓞 K) K v (glFin (𝓞 K) K LA))⁻¹ *
        ((finComponent (𝓞 K) K v (glFin (𝓞 K) K b) * finComponent (𝓞 K) K v (glFin (𝓞 K) K corrF) *
          finComponent (𝓞 K) K v (glFin (𝓞 K) K corrA))⁻¹ * finComponent (𝓞 K) K v (glFin (𝓞 K) K h)) :=
    fun v => remainder_map_eq (fun x => finComponent (𝓞 K) K v (glFin (𝓞 K) K x)) (fun x y => by simp only [map_mul])
      (fun x => by simp only [map_inv]) LF LA b corrF corrA h
  have hcompA : ∀ w, archComponent K w (glArch (𝓞 K) K A)
      = (archComponent K w (glArch (𝓞 K) K LF) * archComponent K w (glArch (𝓞 K) K LA))⁻¹ *
        ((archComponent K w (glArch (𝓞 K) K b) * archComponent K w (glArch (𝓞 K) K corrF) *
          archComponent K w (glArch (𝓞 K) K corrA))⁻¹ * archComponent K w (glArch (𝓞 K) K h)) :=
    fun w => remainder_map_eq (fun x => archComponent K w (glArch (𝓞 K) K x)) (fun x y => by simp only [map_mul])
      (fun x => by simp only [map_inv]) LF LA b corrF corrA h
  refine mem_maximalCompactAway_of_components K S₀ hk ?_ ?_ ?_
  ·
    refine glArch_eq_of_forall_archComponent K fun w => ?_
    rw [hcompA w, map_one, hLF, glArch_list_prod_finEmbed, map_one, hLA, archComponent_glArch_list_prod_archEmbed,
      hcorrF, glArch_list_prod_finEmbed, map_one, hcorrA, archComponent_glArch_list_prod_archEmbed, hca]
    exact inv_mul_inv_mul_eq_one_of_eq_mul' _ (hma_eq w)
  ·
    intro v hv
    rw [hcompF v, hLF, finComponent_glFin_list_prod_finEmbed_localEmbed K _ (Finset.nodup_toList S₀),
      ite_eq_left (Finset.mem_toList.2 hv), hLA, glFin_list_prod_archEmbed, map_one, hcorrF,
      finComponent_glFin_list_prod_finEmbed_localEmbed K _ (Finset.nodup_toList S₀), ite_eq_left (Finset.mem_toList.2 hv),
      hcorrA, glFin_list_prod_archEmbed, map_one, hcf]
    exact inv_mul_inv_mul_eq_one_of_eq_mul _ (hmf_eq v)
  ·
    intro v hv
    have hvl : v ∉ S₀.toList := fun h' => hv (Finset.mem_toList.1 h')
    rw [hcompF v, hLF, finComponent_glFin_list_prod_finEmbed_localEmbed K _ (Finset.nodup_toList S₀), ite_eq_right hvl, hLA,
      glFin_list_prod_archEmbed, map_one, hcorrF,
      finComponent_glFin_list_prod_finEmbed_localEmbed K _ (Finset.nodup_toList S₀), ite_eq_right hvl, hcorrA,
      glFin_list_prod_archEmbed, map_one]
    refine inv_mul_inv_mul_eq_of_eq_mul _ ?_
    rw [hbk, map_mul, map_mul]

private theorem setOf_mul_inv_mem_nhds_one {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [ContinuousInv G] {O : Set G} (hO : IsOpen O) {g : G} (hg : g ∈ O) : {u : G | g * u⁻¹ ∈ O} ∈ 𝓝 (1 : G) := by
  have hc : Continuous fun u : G => g * u⁻¹ := continuous_const.mul continuous_inv
  refine hc.continuousAt.preimage_mem_nhds ?_
  simpa using hO.mem_nhds hg

private theorem mul_lowerUnipotentGL2_neg_div_mem_borelSubgroup {F : Type*} [Field F] (m : GL (Fin 2) F)
    (hd : (m : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0) :
    m * lowerUnipotentGL2 (-((m : Matrix (Fin 2) (Fin 2) F) 1 0 / (m : Matrix (Fin 2) (Fin 2) F) 1 1)) ∈
      borelSubgroup F := by
  have h1 := mul_lowerUnipotentGL2_neg_mem_borelSubgroup m (Units.mk0 _ hd) rfl
  have hy : (m : Matrix (Fin 2) (Fin 2) F) 1 0 / (m : Matrix (Fin 2) (Fin 2) F) 1 1
      = (m : Matrix (Fin 2) (Fin 2) F) 1 0 * (((Units.mk0 _ hd)⁻¹ : Fˣ) : F) := by
    simp [div_eq_mul_inv]
  rw [hy]
  exact h1

open scoped Pointwise in
private theorem mul_inv_mem_of_mul_mul_subset {G : Type*} [Group G] {O W₁ W₂ : Set G} {g : G}
    (hW₁ : W₁ * W₁ ⊆ {u : G | g * u⁻¹ ∈ O}) (hW₂ : W₂ * W₂ ⊆ W₁) {p q l : G} (hp : p ∈ W₂) (hq : q ∈ W₂)
    (ha : (p * q)⁻¹ * l ∈ W₁) : g * l⁻¹ ∈ O := by
  have hl : l = p * q * ((p * q)⁻¹ * l) := (mul_inv_cancel_left (p * q) l).symm
  have hmem : l ∈ {u : G | g * u⁻¹ ∈ O} := by
    rw [hl]
    exact hW₁ (Set.mul_mem_mul (hW₂ (Set.mul_mem_mul hp hq)) ha)
  exact hmem

private theorem mul_inv_eq_of_eq_mul_of_eq_inv_mul {G : Type*} [Group G] {g h l β γ γ' u : G} (hh : h = γ * g)
    (hl : l = β⁻¹ * h) (hγ : γ' = γ⁻¹) (hu : β = u) : g * l⁻¹ = γ' * u := by
  rw [hl, hh, hγ, hu]
  group

private theorem dense_globalUpperSet : Dense (globalUpperSet K) := by
  classical
  rw [dense_iff_inter_open]
  rintro O hO ⟨g, hg⟩
  have hW : {u : AdelicGL2 (𝓞 K) K | g * u⁻¹ ∈ O} ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K) :=
    setOf_mul_inv_mem_nhds_one hO hg
  obtain ⟨W₁, hW₁o, hW₁1, hW₁W⟩ := exists_open_nhds_one_mul_subset hW
  have hW₁ : W₁ ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K) := hW₁o.mem_nhds hW₁1
  obtain ⟨W₂, hW₂o, hW₂1, hW₂W₁⟩ := exists_open_nhds_one_mul_subset hW₁
  have hW₂ : W₂ ∈ 𝓝 (1 : AdelicGL2 (𝓞 K) K) := hW₂o.mem_nhds hW₂1
  obtain ⟨S₀, hS₀⟩ := exists_finset_forall_mem_of_mem_maximalCompactAway K W₁ hW₁
  obtain ⟨Uf, hUf, hUfprod⟩ := exists_nhds_forall_prod_finEmbed_localEmbed_mem K hW₂ S₀
  obtain ⟨Ua, hUa, hUaprod⟩ := exists_nhds_forall_prod_archEmbed_mem K hW₂
  have hrf := fun v : HeightOneSpectrum (𝓞 K) => exists_nhds_zero_one_lowerUnipotentGL2_div_mem (Uf v) (hUf v)
  choose Vf₁ hVf₁ Vf₂ hVf₂ hVf using hrf
  have hra := fun w : InfinitePlace K => exists_nhds_zero_one_lowerUnipotentGL2_div_mem (Ua w) (hUa w)
  choose Va₁ hVa₁ Va₂ hVa₂ hVa using hra
  obtain ⟨γ₀, hrowf, hrowa⟩ :=
    exists_globalPoints_forall_row_mem K g S₀ Vf₁ Vf₂ (fun v _ => hVf₁ v) (fun v _ => hVf₂ v) Va₁ Va₂ hVa₁ hVa₂
  set h : AdelicGL2 (𝓞 K) K := globalPoints (𝓞 K) K γ₀ * g with hh
  set mf : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K) :=
    fun v => finComponent (𝓞 K) K v (glFin (𝓞 K) K h) with hmf
  set ma : (w : InfinitePlace K) → GL (Fin 2) w.Completion := fun w => archComponent K w (glArch (𝓞 K) K h) with hma
  set yf : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K := fun v =>
    (mf v : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0 / (mf v : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 1
    with hyf
  set ya : (w : InfinitePlace K) → w.Completion := fun w =>
    (ma w : Matrix (Fin 2) (Fin 2) w.Completion) 1 0 / (ma w : Matrix (Fin 2) (Fin 2) w.Completion) 1 1 with hya
  have hsmallf : ∀ v ∈ S₀, (mf v : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 1 ≠ 0 ∧
      lowerUnipotentGL2 (yf v) ∈ Uf v :=
    fun v hv => hVf v _ (hrowf v hv).1 _ (hrowf v hv).2
  have hsmalla : ∀ w, (ma w : Matrix (Fin 2) (Fin 2) w.Completion) 1 1 ≠ 0 ∧ lowerUnipotentGL2 (ya w) ∈ Ua w :=
    fun w => hVa w _ (hrowa w).1 _ (hrowa w).2
  have hBf : ∀ v ∈ S₀, mf v * lowerUnipotentGL2 (-(yf v)) ∈ borelSubgroup (v.adicCompletion K) := fun v hv =>
    mul_lowerUnipotentGL2_neg_div_mem_borelSubgroup (mf v) (hsmallf v hv).1
  have hBa : ∀ w, ma w * lowerUnipotentGL2 (-(ya w)) ∈ borelSubgroup w.Completion := fun w =>
    mul_lowerUnipotentGL2_neg_div_mem_borelSubgroup (ma w) (hsmalla w).1
  obtain ⟨b, k, hb, hk, -, hbk⟩ := exists_mem_adelicBorel_mul_eq K h
  set cf : (v : HeightOneSpectrum (𝓞 K)) → GL (Fin 2) (v.adicCompletion K) := fun v =>
    (finComponent (𝓞 K) K v (glFin (𝓞 K) K b))⁻¹ * (mf v * lowerUnipotentGL2 (-(yf v))) with hcf
  set ca : (w : InfinitePlace K) → GL (Fin 2) w.Completion := fun w =>
    (archComponent K w (glArch (𝓞 K) K b))⁻¹ * (ma w * lowerUnipotentGL2 (-(ya w))) with hca
  set corrF : AdelicGL2 (𝓞 K) K := (S₀.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (cf v))).prod
    with hcorrF
  set corrA : AdelicGL2 (𝓞 K) K :=
    ((Finset.univ : Finset (InfinitePlace K)).toList.map fun w => SiegelVolume.archEmbed K w (ca w)).prod with hcorrA
  have hcorrF_mem : corrF ∈ adelicBorel (𝓞 K) K := by
    refine list_prod_finEmbed_localEmbed_mem_adelicBorel K _ cf fun v hv => ?_
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (finComponent_glFin_mem_borelSubgroup K hb v))
      (hBf v (Finset.mem_toList.1 hv))
  have hcorrA_mem : corrA ∈ adelicBorel (𝓞 K) K :=
    list_prod_archEmbed_mem_adelicBorel K _ ca fun w _ =>
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (archComponent_glArch_mem_borelSubgroup K hb w)) (hBa w)
  set β : AdelicGL2 (𝓞 K) K := b * corrF * corrA with hβ
  have hβ_mem : β ∈ adelicBorel (𝓞 K) K := Subgroup.mul_mem _ (Subgroup.mul_mem _ hb hcorrF_mem) hcorrA_mem
  set LF : AdelicGL2 (𝓞 K) K :=
    (S₀.toList.map fun v => finEmbed (𝓞 K) K (localEmbed (𝓞 K) K v (lowerUnipotentGL2 (yf v)))).prod with hLF
  set LA : AdelicGL2 (𝓞 K) K :=
    ((Finset.univ : Finset (InfinitePlace K)).toList.map fun w =>
      SiegelVolume.archEmbed K w (lowerUnipotentGL2 (ya w))).prod
    with hLA
  have hLF_mem : LF ∈ W₂ := hUfprod _ fun v hv => (hsmallf v hv).2
  have hLA_mem : LA ∈ W₂ := hUaprod _ fun w => (hsmalla w).2
  set l : AdelicGL2 (𝓞 K) K := β⁻¹ * h with hl
  set A : AdelicGL2 (𝓞 K) K := (LF * LA)⁻¹ * l with hA
  have hA_mem : A ∈ maximalCompactAway K S₀ :=
    remainder_mem_maximalCompactAway K S₀ h b k hbk hk mf hmf ma hma yf ya cf hcf ca hca corrF corrA LF LA hcorrF
      hcorrA hLF hLA
  have hl_mem : g * l⁻¹ ∈ O := mul_inv_mem_of_mul_mul_subset hW₁W hW₂W₁ hLF_mem hLA_mem (hS₀ A hA_mem)
  obtain ⟨x, t, z, hβxtz⟩ := exists_eq_unipotentGL2_mul_diagOne_mul_centralScalar_of_mem_adelicBorel K β hβ_mem
  exact ⟨g * l⁻¹, hl_mem, γ₀⁻¹, x, t, z,
    mul_inv_eq_of_eq_mul_of_eq_inv_mul hh hl (map_inv (globalPoints (𝓞 K) K) γ₀) hβxtz⟩

end BorelDensity

end

theorem eq_of_forall_unipotentGL2_mul_diagOne_mul_centralScalar {φ₁ φ₂ : AdelicGL2 (𝓞 K) K → ℂ}
    (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (hinv₁ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ₁ (globalPoints (𝓞 K) K γ * g) = φ₁ g)
    (hinv₂ : ∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), φ₂ (globalPoints (𝓞 K) K γ * g) = φ₂ g)
    (hB : ∀ (x : AdeleRing (𝓞 K) K) (t z : (AdeleRing (𝓞 K) K)ˣ),
      φ₁ (unipotentGL2 (R := AdeleRing (𝓞 K) K) x * diagOne t * centralScalar (𝓞 K) K z) =
        φ₂ (unipotentGL2 (R := AdeleRing (𝓞 K) K) x * diagOne t * centralScalar (𝓞 K) K z)) :
    φ₁ = φ₂ := by
  refine Continuous.ext_on (dense_globalUpperSet K) h₁ h₂ ?_
  rintro g ⟨γ, x, t, z, rfl⟩
  rw [hinv₁, hinv₂]
  exact hB x t z

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.glBorel
  NumberField.AdelicHaar.borelSpace_adeleBorel NumberField.AdelicHaar.borelSpace_glBorel
  NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar NumberField.AdeleRing.secondCountableTopology

section

variable (K)

variable {K}

open AutomorphicForm IsDedekindDomain LocalGL2 AdelicDock Filter Topology

section

variable (K)

theorem smoothingKernel_finEmbed_inv_mul {N : Ideal (𝓞 K)}
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))} {F : AdelicGL2 (𝓞 K) K → ℂ}
    (hF : IsSmoothingKernel K N U F) {u : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)} (hu : u ∈ U)
    (y : AdelicGL2 (𝓞 K) K) : F ((finEmbed (𝓞 K) K u)⁻¹ * y) = F y := by
  obtain ⟨-, -, -, fa, -, hFeq⟩ := hF
  rw [hFeq, hFeq, map_mul, map_inv, glArch_finEmbed, inv_one, one_mul, map_mul, map_inv, glFin_finEmbed]
  congr 1
  by_cases hy : glFin (𝓞 K) K y ∈ U
  · rw [ite_eq_left hy, ite_eq_left ((U.mul_mem_cancel_left (U.inv_mem hu)).2 hy)]
  · rw [ite_eq_right hy, ite_eq_right fun h => hy ((U.mul_mem_cancel_left (U.inv_mem hu)).1 h)]

theorem isKfSmooth_of_finEmbed_invariant (U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)))
    (hUo : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)))) {f : AdelicGL2 (𝓞 K) K → ℂ}
    (hf : ∀ g : AdelicGL2 (𝓞 K) K, ∀ u ∈ U, f (g * finEmbed (𝓞 K) K u) = f g) : IsKfSmooth K f := by
  rw [isKfSmooth_iff]
  refine FLT.SmoothVectors.IsSmoothVector.of_isOpen_subgroup
    (U.comap ((glFin (𝓞 K) K).comp (finiteAdelicGL2Subgroup K).subtype)) ?_ ?_
  · exact hUo.preimage ((continuous_glFin (𝓞 K) K).comp continuous_subtype_val)
  · rw [FLT.SmoothVectors.isSmoothVector_iff_isOpen_stabilizer]
    convert isOpen_univ
    ext h
    simp only [SetLike.mem_coe, Set.mem_univ, iff_true, MulAction.mem_stabilizer_iff]
    obtain ⟨⟨g, hgfin⟩, hgU⟩ := h
    have hgU' : glFin (𝓞 K) K g ∈ U := Subgroup.mem_comap.mp hgU
    have hg : g = finEmbed (𝓞 K) K (glFin (𝓞 K) K g) := by
      apply eq_of_glArch_eq_of_glFin_eq
      · rw [glArch_finEmbed]
        exact (mem_finiteAdelicGL2Subgroup_iff K g).mp hgfin
      · rw [glFin_finEmbed]
    refine FLT.SmoothVectors.RightTranslationFn.ext fun x => ?_
    change f (x * g) = f x
    rw [hg]
    exact hf x _ hgU'

theorem glFin_mem_of_ne_zero {N : Ideal (𝓞 K)} {U : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))}
    {F : AdelicGL2 (𝓞 K) K → ℂ} (hF : IsSmoothingKernel K N U F) {y : AdelicGL2 (𝓞 K) K} (hy : F y ≠ 0) :
    glFin (𝓞 K) K y ∈ U := by
  obtain ⟨-, -, -, fa, -, hFeq⟩ := hF
  by_contra h
  exact hy (by rw [hFeq]; simp [h])

end

end

section

variable (K)

variable {K}

attribute [local instance] NumberField.AdelicHaar.adeleBorel NumberField.AdelicHaar.borelSpace_adeleBorel
attribute [local instance] NumberField.AdelicHaar.isAddHaarMeasure_adelicAddHaar
attribute [local instance] NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar
attribute [local instance] NumberField.AdelicHaar.borelSpace_glBorel
attribute [local instance] NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar

namespace FundamentalDomainSlab

open scoped Pointwise ENNReal

section FDAction

variable {H α : Type*} [Group H] [MulAction H α] [MeasurableSpace α] [MeasurableConstSMul H α]
  [Countable H] {ν : Measure α} [SMulInvariantMeasure H α ν]

end FDAction

section Group

variable {G : Type*} [Group G] [MeasurableSpace G]

variable [MeasurableMul G]

end Group

section Pairing

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end Pairing

end FundamentalDomainSlab

section

variable (K)

namespace CompactSlabComparison

open FundamentalDomainSlab NumberField.TateGlobal

attribute [local instance] NumberField.AdelicHaar.borelSpace_glBorel

attribute [local instance] NumberField.AdelicHaar.isHaarMeasure_adelicGLHaar

variable {K}

abbrev detNorm (g : AdelicGL2 (𝓞 K) K) : ℝ :=
  NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g)

variable (K) in
abbrev detSlab (a b : ℝ) : Set (AdelicGL2 (𝓞 K) K) :=
  {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b}

variable (K) in
abbrev haarGL : Measure (AdelicGL2 (𝓞 K) K) :=
  adelicGLHaar (Fin 2) (𝓞 K) K

variable (K) in
abbrev rationalPoints : Subgroup (AdelicGL2 (𝓞 K) K) :=
  (globalPoints (𝓞 K) K).range

abbrev pairingIntegrand (s : ℝ) (x y : AdelicGL2 (𝓞 K) K → ℂ) : AdelicGL2 (𝓞 K) K → ℂ :=
  fun w => x w * (starRingEnd ℂ) (y w) * ((detNorm w ^ (-s) : ℝ) : ℂ)

scoped instance instCountableField : Countable K :=
  (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable

scoped instance instCountableRationalPoints : Countable ↥(rationalPoints K) := by
  haveI : Countable (Matrix (Fin 2) (Fin 2) K) := inferInstanceAs (Countable (Fin 2 → Fin 2 → K))
  haveI : Countable (GL (Fin 2) K) := Units.val_injective.countable
  exact (MonoidHom.rangeRestrict_surjective (globalPoints (𝓞 K) K)).countable

theorem detNorm_pos (g : AdelicGL2 (𝓞 K) K) : 0 < detNorm g := ideleNorm_pos _

theorem detNorm_mul (g h : AdelicGL2 (𝓞 K) K) : detNorm (g * h) = detNorm g * detNorm h := by
  show ideleNorm K _ = _
  rw [map_mul, ideleNorm_mul]

theorem detNorm_globalPoints_mul (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K) :
    detNorm (globalPoints (𝓞 K) K γ * g) = detNorm g := by
  rw [detNorm_mul]
  show ideleNorm K (Matrix.GeneralLinearGroup.det (globalPoints (𝓞 K) K γ)) * detNorm g = detNorm g
  rw [AutomorphicForm.ideleNorm_det_globalPoints, one_mul]

private theorem detNorm_subtype_mul (γ : ↥(rationalPoints K)) (g : AdelicGL2 (𝓞 K) K) :
    detNorm ((γ : AdelicGL2 (𝓞 K) K) * g) = detNorm g := by
  obtain ⟨_, γ', rfl⟩ := γ
  exact detNorm_globalPoints_mul γ' g

private theorem detNorm_one : detNorm (1 : AdelicGL2 (𝓞 K) K) = 1 := by
  show ideleNorm K (Matrix.GeneralLinearGroup.det 1) = 1
  rw [map_one]
  unfold ideleNorm
  rw [map_one, NNReal.coe_one]

theorem detNorm_inv (g : AdelicGL2 (𝓞 K) K) : detNorm g⁻¹ = (detNorm g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← detNorm_mul, mul_inv_cancel, detNorm_one])

theorem continuous_detNorm : Continuous (fun g : AdelicGL2 (𝓞 K) K => detNorm g) :=
  NumberField.TateGlobal.continuous_ideleNorm_det K

theorem continuous_detNorm_rpow (s : ℝ) : Continuous (fun g : AdelicGL2 (𝓞 K) K => detNorm g ^ s) :=
  continuous_detNorm.rpow_const fun g => Or.inl (detNorm_pos g).ne'

theorem subtype_mul_mem_detSlab (γ : ↥(rationalPoints K)) {a b : ℝ} {g : AdelicGL2 (𝓞 K) K}
    (hg : g ∈ detSlab K a b) : (γ : AdelicGL2 (𝓞 K) K) * g ∈ detSlab K a b := by
  show detNorm ((γ : AdelicGL2 (𝓞 K) K) * g) ∈ Set.Icc a b
  rw [detNorm_subtype_mul]
  exact hg

theorem measurableSet_detSlab (a b : ℝ) : MeasurableSet (detSlab K a b) :=
  NumberField.TateGlobal.measurableSet_setOf_ideleNorm_det_mem_Icc K a b

theorem preimage_subtype_mul_detSlab (γ : ↥(rationalPoints K)) (a b : ℝ) :
    (fun w : AdelicGL2 (𝓞 K) K => (γ : AdelicGL2 (𝓞 K) K) * w) ⁻¹' detSlab K a b = detSlab K a b := by
  ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [show ideleNorm K (Matrix.GeneralLinearGroup.det ((γ : AdelicGL2 (𝓞 K) K) * w)) = detNorm w from
    detNorm_subtype_mul γ w]

theorem preimage_mul_right_detSlab (g : AdelicGL2 (𝓞 K) K) {a b : ℝ} :
    (fun w : AdelicGL2 (𝓞 K) K => w * g⁻¹) ⁻¹' detSlab K a b = detSlab K (a * detNorm g) (b * detNorm g) := by
  ext w
  have h1 : ideleNorm K (Matrix.GeneralLinearGroup.det (w * g⁻¹)) = detNorm w / detNorm g := by
    rw [div_eq_mul_inv, ← detNorm_inv g]
    exact detNorm_mul w g⁻¹
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [h1, le_div_iff₀ (detNorm_pos g), div_le_iff₀ (detNorm_pos g)]

theorem image_mul_right_subset_detSlab {S : Set (AdelicGL2 (𝓞 K) K)} {a b : ℝ} (hS : S ⊆ detSlab K a b)
    (g : AdelicGL2 (𝓞 K) K) : (fun w => w * g) '' S ⊆ detSlab K (a * detNorm g) (b * detNorm g) := by
  rintro _ ⟨w, hw, rfl⟩
  have h := hS hw
  show detNorm (w * g) ∈ Set.Icc (a * detNorm g) (b * detNorm g)
  rw [detNorm_mul]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (detNorm_pos g).le, mul_le_mul_of_nonneg_right h.2 (detNorm_pos g).le⟩

theorem rpow_le_of_mem_detSlab {a b : ℝ} (ha : 0 < a) (s : ℝ) {g : AdelicGL2 (𝓞 K) K}
    (hg : g ∈ detSlab K a b) : ‖detNorm g ^ s‖ ≤ max (a ^ s) (b ^ s) := by
  have h : a ≤ detNorm g ∧ detNorm g ≤ b := hg
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (detNorm_pos g).le s)]
  rcases le_or_gt 0 s with hs | hs
  · exact (Real.rpow_le_rpow (detNorm_pos g).le h.2 hs).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rw [← neg_neg s, Real.rpow_neg (detNorm_pos g).le, Real.rpow_neg ha.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le h.1 (neg_nonneg.mpr hs.le))

theorem smulInvariantMeasure_detSlab (a b : ℝ) :
    SMulInvariantMeasure ↥(rationalPoints K) (AdelicGL2 (𝓞 K) K) ((haarGL K).restrict (detSlab K a b)) :=
  smulInvariantMeasure_restrict (rationalPoints K) (haarGL K) (measurableSet_detSlab a b)
    (fun γ => preimage_subtype_mul_detSlab γ a b)

def IsCoveredBy (D : Set (AdelicGL2 (𝓞 K) K)) (N : Finset (AdeleRing (𝓞 K) K)ˣ)
    (X : Set (AdelicGL2 (𝓞 K) K)) : Prop :=
  ∀ g ∈ X, ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
    (centralScalar (𝓞 K) K n)⁻¹ * (globalPoints (𝓞 K) K γ * g) ∈ D

theorem isCoveredBy_detSlab_of_forall {D : Set (AdelicGL2 (𝓞 K) K)} {a b : ℝ}
    {N : Finset (AdeleRing (𝓞 K) K)ˣ}
    (h : ∀ g : AdelicGL2 (𝓞 K) K,
      NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc a b →
        ∃ γ : GL (Fin 2) K, ∃ n ∈ N,
          globalPoints (𝓞 K) K γ * g ∈ (· * centralScalar (𝓞 K) K n) '' D) :
    IsCoveredBy D N (detSlab K a b) := by
  intro g hg
  obtain ⟨γ, n, hn, y, hy, hyn⟩ := h g hg
  refine ⟨γ, n, hn, ?_⟩
  rw [← hyn]
  show (centralScalar (𝓞 K) K n)⁻¹ * (y * centralScalar (𝓞 K) K n) ∈ D
  rw [mul_centralScalar_comm n y, inv_mul_cancel_left]
  exact hy

private theorem memLp_of_isCoveredBy {D S : Set (AdelicGL2 (𝓞 K) K)} {a b : ℝ} {N : Finset (AdeleRing (𝓞 K) K)ˣ}
    {f : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ} (hf : Continuous f)
    (hmem : MemLp f 2 ((haarGL K).restrict D))
    (hΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * w) = f w)
    (hZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), f (centralScalar (𝓞 K) K n * w) = χ n * f w)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K a b))) (hSs : S ⊆ detSlab K a b)
    (hX : IsCoveredBy D N (detSlab K a b)) : MemLp f 2 ((haarGL K).restrict S) := by
  have hcov' : ∀ g ∈ detSlab K a b, ∃ γ : ↥(rationalPoints K), ∃ n ∈ N,
      (centralScalar (𝓞 K) K n)⁻¹ * ((γ : AdelicGL2 (𝓞 K) K) * g) ∈ D := fun g hg => by
    obtain ⟨γ, n, hn, h⟩ := hX g hg
    exact ⟨⟨globalPoints (𝓞 K) K γ, γ, rfl⟩, n, hn, h⟩
  have h2 : ∫⁻ w in S, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K) < ∞ := by
    haveI := smulInvariantMeasure_detSlab (K := K) a b
    have hcovE : S ⊆ ⋃ γ : ↥(rationalPoints K), (γ • ·) ⁻¹'
        ((⋃ n ∈ N, (fun w => centralScalar (𝓞 K) K n * w) '' D) ∩ detSlab K a b) := fun g hg => by
      obtain ⟨γ, n, hn, h⟩ := hcov' g (hSs hg)
      refine Set.mem_iUnion.mpr ⟨γ, Set.mem_iUnion₂.mpr ⟨n, hn, _, h, mul_inv_cancel_left _ _⟩, ?_⟩
      exact subtype_mul_mem_detSlab γ (hSs hg)
    have hF : ∀ (γ : ↥(rationalPoints K)) (w : AdelicGL2 (𝓞 K) K), ‖f (γ • w)‖ₑ ^ (2 : ℝ) = ‖f w‖ₑ ^ (2 : ℝ) := by
      rintro ⟨_, γ, rfl⟩ w
      show ‖f (globalPoints (𝓞 K) K γ * w)‖ₑ ^ (2 : ℝ) = _
      rw [hΓ]
    have hD : ∫⁻ w in D, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K) < ∞ := lintegral_lt_top_of_memLp_two hmem
    calc ∫⁻ w in S, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K)
        = ∫⁻ w in S, ‖f w‖ₑ ^ (2 : ℝ) ∂((haarGL K).restrict (detSlab K a b)) := by
          rw [Measure.restrict_restrict_of_subset hSs]
      _ ≤ ∫⁻ w in (⋃ n ∈ N, (fun w => centralScalar (𝓞 K) K n * w) '' D) ∩ detSlab K a b,
            ‖f w‖ₑ ^ (2 : ℝ) ∂((haarGL K).restrict (detSlab K a b)) :=
          setLIntegral_fd_le_of_cover hS hcovE _ hF
      _ ≤ ∫⁻ w in ⋃ n ∈ N, (fun w => centralScalar (𝓞 K) K n * w) '' D, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K) :=
          lintegral_mono' (Measure.restrict_mono Set.inter_subset_left Measure.restrict_le_self) le_rfl
      _ ≤ ∑ n ∈ N, ‖χ n‖ₑ ^ (2 : ℝ) * ∫⁻ w in D, ‖f w‖ₑ ^ (2 : ℝ) ∂(haarGL K) :=
          setLIntegral_biUnion_translates_le (haarGL K) _ N (fun n => centralScalar (𝓞 K) K n)
            (fun n => ‖χ n‖ₑ ^ (2 : ℝ)) (fun n => ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)
            (fun n w => by rw [hZ, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)])
      _ < ∞ := by
          refine ENNReal.sum_lt_top.mpr fun n _ => ENNReal.mul_lt_top ?_ hD
          exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top
  exact memLp_two_of_lintegral hf.aestronglyMeasurable h2

theorem memLp_translate_of_cover [(haarGL K).IsMulRightInvariant] {D S : Set (AdelicGL2 (𝓞 K) K)}
    {α β : ℝ} (hα : 0 < α) {f : AdelicGL2 (𝓞 K) K → ℂ} {χ : (AdeleRing (𝓞 K) K)ˣ → ℂ} (hf : Continuous f)
    (hmem : MemLp f 2 ((haarGL K).restrict D))
    (hΓ : ∀ (γ : GL (Fin 2) K) (w : AdelicGL2 (𝓞 K) K), f (globalPoints (𝓞 K) K γ * w) = f w)
    (hZ : ∀ (n : (AdeleRing (𝓞 K) K)ˣ) (w : AdelicGL2 (𝓞 K) K), f (centralScalar (𝓞 K) K n * w) = χ n * f w)
    (hS : IsFundamentalDomain ↥(rationalPoints K) S ((haarGL K).restrict (detSlab K α β))) (hSs : S ⊆ detSlab K α β)
    (hcov : ∀ a b : ℝ, 0 < a → ∃ N : Finset (AdeleRing (𝓞 K) K)ˣ, IsCoveredBy D N (detSlab K a b))
    (h : AdelicGL2 (𝓞 K) K) : MemLp (fun z => f (z * h)) 2 ((haarGL K).restrict S) := by
  obtain ⟨N, hN⟩ := hcov (α * detNorm h) (β * detNorm h) (mul_pos hα (detNorm_pos h))
  refine memLp_comp_mul_right (haarGL K) h ?_
  exact memLp_of_isCoveredBy hf hmem hΓ hZ
    (isFundamentalDomain_image_mul_right (rationalPoints K) (haarGL K) hS h (preimage_mul_right_detSlab h))
    (image_mul_right_subset_detSlab hSs h) hN

variable (K) in
theorem mem_translateSpan_iff {f x : AdelicGL2 (𝓞 K) K → ℂ} :
    x ∈ translateSpan K f ↔
      x ∈ Submodule.span ℂ (Set.range fun h : AdelicGL2 (𝓞 K) K => fun z : AdelicGL2 (𝓞 K) K => f (z * h)) :=
  Iff.rfl

private theorem apply_mul_of_mem_translateSpan {f x : AdelicGL2 (𝓞 K) K → ℂ} (a : AdelicGL2 (𝓞 K) K) (c : ℂ)
    (hf : ∀ w, f (a * w) = c * f w) (hx : x ∈ translateSpan K f) : ∀ w, x (a * w) = c * x w := by
  rw [mem_translateSpan_iff] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h, rfl⟩ := hy
    intro w
    show f (a * w * h) = c * f (w * h)
    rw [mul_assoc, hf]
  | zero => intro w; simp
  | add y z _ _ hy hz => intro w; rw [Pi.add_apply, Pi.add_apply, hy w, hz w, mul_add]
  | smul r y _ hy => intro w; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hy w]; ring

theorem apply_mul_of_mem_sup {f f' x : AdelicGL2 (𝓞 K) K → ℂ} (a : AdelicGL2 (𝓞 K) K) (c : ℂ)
    (hf : ∀ w, f (a * w) = c * f w) (hf' : ∀ w, f' (a * w) = c * f' w)
    (hx : x ∈ translateSpan K f ⊔ translateSpan K f') : ∀ w, x (a * w) = c * x w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  intro w
  rw [Pi.add_apply, Pi.add_apply, apply_mul_of_mem_translateSpan a c hf hy w,
    apply_mul_of_mem_translateSpan a c hf' hz w, mul_add]

theorem apply_mul_eq_of_mem_sup {f f' x : AdelicGL2 (𝓞 K) K → ℂ} (a : AdelicGL2 (𝓞 K) K)
    (hf : ∀ w, f (a * w) = f w) (hf' : ∀ w, f' (a * w) = f' w)
    (hx : x ∈ translateSpan K f ⊔ translateSpan K f') : ∀ w, x (a * w) = x w := fun w => by
  rw [apply_mul_of_mem_sup a 1 (fun w => by rw [one_mul]; exact hf w) (fun w => by rw [one_mul]; exact hf' w) hx w,
    one_mul]

theorem memLp_of_mem_translateSpan {μ : Measure (AdelicGL2 (𝓞 K) K)} {f x : AdelicGL2 (𝓞 K) K → ℂ}
    (hgen : ∀ h : AdelicGL2 (𝓞 K) K, MemLp (fun z => f (z * h)) 2 μ) (hx : x ∈ translateSpan K f) :
    MemLp x 2 μ := by
  rw [mem_translateSpan_iff] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨h, rfl⟩ := hy; exact hgen h
  | zero => exact MemLp.zero'
  | add y z _ _ hy hz => exact hy.add hz
  | smul r y _ hy => exact hy.const_smul r

theorem memLp_of_mem_sup {μ : Measure (AdelicGL2 (𝓞 K) K)} {f f' x : AdelicGL2 (𝓞 K) K → ℂ}
    (hgen : ∀ h : AdelicGL2 (𝓞 K) K, MemLp (fun z => f (z * h)) 2 μ)
    (hgen' : ∀ h : AdelicGL2 (𝓞 K) K, MemLp (fun z => f' (z * h)) 2 μ)
    (hx : x ∈ translateSpan K f ⊔ translateSpan K f') : MemLp x 2 μ := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  exact (memLp_of_mem_translateSpan hgen hy).add (memLp_of_mem_translateSpan hgen' hz)

private theorem continuous_of_mem_translateSpan {f x : AdelicGL2 (𝓞 K) K → ℂ} (hf : Continuous f)
    (hx : x ∈ translateSpan K f) : Continuous x := by
  rw [mem_translateSpan_iff] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨h, rfl⟩ := hy; exact hf.comp (continuous_mul_const h)
  | zero => exact continuous_zero
  | add y z _ _ hy hz => exact hy.add hz
  | smul r y _ hy => exact hy.const_smul r

theorem continuous_of_mem_sup {f f' x : AdelicGL2 (𝓞 K) K → ℂ} (hf : Continuous f) (hf' : Continuous f')
    (hx : x ∈ translateSpan K f ⊔ translateSpan K f') : Continuous x := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  exact (continuous_of_mem_translateSpan hf hy).add (continuous_of_mem_translateSpan hf' hz)

theorem peterssonIntegral_eq (s : ℝ) (S : Set (AdelicGL2 (𝓞 K) K)) (x y : AdelicGL2 (𝓞 K) K → ℂ) :
    peterssonIntegral K s S x y = ∫ w in S, pairingIntegrand s x y w ∂(haarGL K) := rfl

theorem peterssonIntegral_self (s : ℝ) (S : Set (AdelicGL2 (𝓞 K) K)) (f : AdelicGL2 (𝓞 K) K → ℂ) :
    peterssonIntegral K s S f f = ((∫ w in S, ‖f w‖ ^ 2 * detNorm w ^ (-s) ∂(haarGL K) : ℝ) : ℂ) := by
  rw [peterssonIntegral_eq]
  exact integral_mul_conj_mul_self f (fun w => detNorm w ^ (-s))

theorem integrable_norm_sq_weight {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {f : AdelicGL2 (𝓞 K) K → ℂ} (hf : MemLp f 2 ((haarGL K).restrict S)) :
    Integrable (fun w => ‖f w‖ ^ 2 * detNorm w ^ (-s)) ((haarGL K).restrict S) := by
  refine integrable_norm_sq_mul hf (continuous_detNorm_rpow (-s)).aestronglyMeasurable
    (C := max (α ^ (-s)) (β ^ (-s))) ?_
  exact ae_restrict_of_ae_restrict_of_subset hSs
    ((ae_restrict_mem (measurableSet_detSlab α β)).mono fun w hw => rpow_le_of_mem_detSlab hα (-s) hw)

theorem lintegral_enorm_sq_le_of_memLp {S : Set (AdelicGL2 (𝓞 K) K)} {α β : ℝ} (hα : 0 < α)
    (hSs : S ⊆ detSlab K α β) (s : ℝ) {f : AdelicGL2 (𝓞 K) K → ℂ} (hf : MemLp f 2 ((haarGL K).restrict S)) :
    ∫⁻ w in S, ‖f w‖ₑ ^ 2 ∂(haarGL K)
      ≤ ENNReal.ofReal (max (α ^ s) (β ^ s)) * ENNReal.ofReal ‖peterssonIntegral K s S f f‖ := by
  have hM0 : 0 ≤ max (α ^ s) (β ^ s) := le_max_of_le_left (Real.rpow_nonneg hα.le s)
  have hint := integrable_norm_sq_weight hα hSs s hf
  have hnn : 0 ≤ ∫ w in S, ‖f w‖ ^ 2 * detNorm w ^ (-s) ∂(haarGL K) :=
    integral_nonneg fun w => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (detNorm_pos w).le _)
  have hnorm : ‖peterssonIntegral K s S f f‖ = ∫ w in S, ‖f w‖ ^ 2 * detNorm w ^ (-s) ∂(haarGL K) := by
    rw [peterssonIntegral_self, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hlin : ENNReal.ofReal (∫ w in S, ‖f w‖ ^ 2 * detNorm w ^ (-s) ∂(haarGL K))
      = ∫⁻ w in S, ENNReal.ofReal (‖f w‖ ^ 2 * detNorm w ^ (-s)) ∂(haarGL K) :=
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun w =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (detNorm_pos w).le _))
  have hpt : ∀ w ∈ detSlab K α β, ‖f w‖ₑ ^ 2
      ≤ ENNReal.ofReal (max (α ^ s) (β ^ s)) * ENNReal.ofReal (‖f w‖ ^ 2 * detNorm w ^ (-s)) := by
    intro w hw
    have hw' := rpow_le_of_mem_detSlab hα s hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (detNorm_pos w).le s)] at hw'
    have hpos : 0 ≤ detNorm w ^ (-s) := Real.rpow_nonneg (detNorm_pos w).le _
    have hprod : detNorm w ^ s * detNorm w ^ (-s) = 1 := by
      rw [← Real.rpow_add (detNorm_pos w), add_neg_cancel, Real.rpow_zero]
    have hreal : ‖f w‖ ^ 2 ≤ max (α ^ s) (β ^ s) * (‖f w‖ ^ 2 * detNorm w ^ (-s)) := by
      calc ‖f w‖ ^ 2 = ‖f w‖ ^ 2 * (detNorm w ^ s * detNorm w ^ (-s)) := by rw [hprod, mul_one]
        _ ≤ ‖f w‖ ^ 2 * (max (α ^ s) (β ^ s) * detNorm w ^ (-s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' hpos) (sq_nonneg _)
        _ = max (α ^ s) (β ^ s) * (‖f w‖ ^ 2 * detNorm w ^ (-s)) := by ring
    calc ‖f w‖ₑ ^ 2 = ENNReal.ofReal (‖f w‖ ^ 2) := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal (max (α ^ s) (β ^ s) * (‖f w‖ ^ 2 * detNorm w ^ (-s))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (max (α ^ s) (β ^ s)) * ENNReal.ofReal (‖f w‖ ^ 2 * detNorm w ^ (-s)) :=
          ENNReal.ofReal_mul hM0
  calc ∫⁻ w in S, ‖f w‖ₑ ^ 2 ∂(haarGL K)
      ≤ ∫⁻ w in S, ENNReal.ofReal (max (α ^ s) (β ^ s)) * ENNReal.ofReal (‖f w‖ ^ 2 * detNorm w ^ (-s))
          ∂(haarGL K) :=
        lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset hSs
          ((ae_restrict_mem (measurableSet_detSlab α β)).mono fun w hw => hpt w hw))
    _ = ENNReal.ofReal (max (α ^ s) (β ^ s))
          * ∫⁻ w in S, ENNReal.ofReal (‖f w‖ ^ 2 * detNorm w ^ (-s)) ∂(haarGL K) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (max (α ^ s) (β ^ s)) * ENNReal.ofReal ‖peterssonIntegral K s S f f‖ := by
        rw [hnorm, hlin]

def centralValue {D : Set (AdelicGL2 (𝓞 K) K)} {U : Ideal (𝓞 K) → Subgroup (AdelicGL2 (𝓞 K) K)}
    {gen : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → AdelicGL2 (𝓞 K) K} {B : Set (AdeleRing (𝓞 K) K)}
    {Φ : HeckeEigensystem K ℂ} (R : SmoothCuspRealizationAt K (productionPinsOf K D U gen B) Φ)
    (n : (AdeleRing (𝓞 K) K)ˣ) : ℂ :=
  ((R.centralChar ⟨n, Subgroup.mem_top n⟩ : ℂˣ) : ℂ)

theorem realization_laws {D : Set (AdelicGL2 (𝓞 K) K)} {U : Ideal (𝓞 K) → Subgroup (AdelicGL2 (𝓞 K) K)}
    {gen : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → AdelicGL2 (𝓞 K) K} {B : Set (AdeleRing (𝓞 K) K)}
    {Φ : HeckeEigensystem K ℂ} (R : SmoothCuspRealizationAt K (productionPinsOf K D U gen B) Φ) :
    (∀ (γ : GL (Fin 2) K) (g : AdelicGL2 (𝓞 K) K), R.toFun (globalPoints (𝓞 K) K γ * g) = R.toFun g) ∧
    (∀ (n : (AdeleRing (𝓞 K) K)ˣ) (g : AdelicGL2 (𝓞 K) K),
      R.toFun (centralScalar (𝓞 K) K n * g) = centralValue R n * R.toFun g) ∧
    MemLp R.toFun 2 ((haarGL K).restrict D) := by
  have h := (lsXiMemberAt_iff (𝓞 K) K (haarGL K) (⊤ : Subgroup (AdeleRing (𝓞 K) K)ˣ)
    R.centralChar D R.toFun).1 R.smoothCusp.1.1
  exact ⟨h.1.left_invariant, fun n g => h.1.central_transform ⟨n, Subgroup.mem_top n⟩ g, h.2⟩

end CompactSlabComparison

end

namespace MeasureTheory
open MeasureTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}

theorem ennreal_rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / (2 : ℝ))) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

-- port note: the port's `eLpNorm` is measurability-gated (`eLpNorm f p μ = ∞` when `f` is not
-- a.e.-strongly measurable), so the pin's identity carries that hypothesis here.
private theorem sq_eLpNorm_two (f : α → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ennreal_rpow_half_sq _

private theorem sq_lintegral_enorm_mul_le {b φ : β → ℂ} (hb : AEMeasurable b ν) (hφ : AEMeasurable φ ν) :
    (∫⁻ h, ‖b h‖ₑ * ‖φ h‖ₑ ∂ν) ^ 2 ≤ (∫⁻ h, ‖b h‖ₑ ∂ν) * ∫⁻ h, ‖b h‖ₑ * ‖φ h‖ₑ ^ 2 ∂ν := by
  have hF : AEMeasurable (fun h => ‖b h‖ₑ ^ (1 / (2 : ℝ))) ν := hb.enorm.pow_const _
  have hG : AEMeasurable (fun h => ‖b h‖ₑ ^ (1 / (2 : ℝ)) * ‖φ h‖ₑ) ν := hF.mul hφ.enorm
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hF hG
  have h1 : ∀ h, ‖b h‖ₑ ^ (1 / (2 : ℝ)) * (‖b h‖ₑ ^ (1 / (2 : ℝ)) * ‖φ h‖ₑ) = ‖b h‖ₑ * ‖φ h‖ₑ := by
    intro h
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / (2 : ℝ)) (1 / (2 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have h2 : ∀ h, (‖b h‖ₑ ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = ‖b h‖ₑ := by
    intro h
    rw [← ENNReal.rpow_mul]
    norm_num
  have h3 : ∀ h, (‖b h‖ₑ ^ (1 / (2 : ℝ)) * ‖φ h‖ₑ) ^ (2 : ℝ) = ‖b h‖ₑ * ‖φ h‖ₑ ^ 2 := by
    intro h
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h2, ENNReal.rpow_two]
  simp only [Pi.mul_apply, h1, h2, h3] at key
  calc (∫⁻ h, ‖b h‖ₑ * ‖φ h‖ₑ ∂ν) ^ 2
      ≤ ((∫⁻ h, ‖b h‖ₑ ∂ν) ^ (1 / (2 : ℝ)) * (∫⁻ h, ‖b h‖ₑ * ‖φ h‖ₑ ^ 2 ∂ν) ^ (1 / (2 : ℝ))) ^ 2 :=
        ENNReal.pow_le_pow_left key
    _ = (∫⁻ h, ‖b h‖ₑ ∂ν) * ∫⁻ h, ‖b h‖ₑ * ‖φ h‖ₑ ^ 2 ∂ν := by
        rw [mul_pow, ennreal_rpow_half_sq, ennreal_rpow_half_sq]

private theorem eLpNorm_integral_mul_le [SFinite μ] [SFinite ν] {Φ : α → β → ℂ} {b : β → ℂ} {C : ℝ≥0∞}
    (hΦ : AEMeasurable (Function.uncurry Φ) (μ.prod ν)) (hb : Integrable b ν)
    (hΦC : ∀ᵐ h ∂ν, eLpNorm (fun y => Φ y h) 2 μ ≤ C) :
    eLpNorm (fun y => ∫ h, b h * Φ y h ∂ν) 2 μ ≤ eLpNorm b 1 ν * C := by
  have hFm : AEStronglyMeasurable (fun y => ∫ h, b h * Φ y h ∂ν) μ :=
    (hb.aemeasurable.comp_snd.mul hΦ).aestronglyMeasurable.integral_prod_right'
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, sq_eLpNorm_two _ hFm,
    eLpNorm_one_eq_lintegral_enorm hb.aestronglyMeasurable]
  have hbm : AEMeasurable b ν := hb.aemeasurable
  have hBt : (∫⁻ h, ‖b h‖ₑ ∂ν) ≠ ∞ := ne_of_lt hb.hasFiniteIntegral
  have hsec : ∀ᵐ y ∂μ, AEMeasurable (fun h => Φ y h) ν :=
    hΦ.aestronglyMeasurable.prodMk_left.mono fun y hy => hy.aemeasurable
  have hΦm : ∀ᵐ h ∂ν, AEStronglyMeasurable (fun y => Φ y h) μ :=
    hΦ.aestronglyMeasurable.prodMk_right
  have hX : ∀ᵐ h ∂ν, ∫⁻ y, ‖Φ y h‖ₑ ^ 2 ∂μ ≤ C ^ 2 := (hΦC.and hΦm).mono fun h hh =>
    calc ∫⁻ y, ‖Φ y h‖ₑ ^ 2 ∂μ = eLpNorm (fun y => Φ y h) 2 μ ^ 2 := (sq_eLpNorm_two _ hh.2).symm
      _ ≤ C ^ 2 := ENNReal.pow_le_pow_left hh.1
  have hpt : ∀ᵐ y ∂μ, ‖∫ h, b h * Φ y h ∂ν‖ₑ ^ 2
      ≤ (∫⁻ h, ‖b h‖ₑ ∂ν) * ∫⁻ h, ‖b h‖ₑ * ‖Φ y h‖ₑ ^ 2 ∂ν := hsec.mono fun y hy =>
    calc ‖∫ h, b h * Φ y h ∂ν‖ₑ ^ 2 ≤ (∫⁻ h, ‖b h‖ₑ * ‖Φ y h‖ₑ ∂ν) ^ 2 := by
          refine ENNReal.pow_le_pow_left ((enorm_integral_le_lintegral_enorm _).trans_eq ?_)
          simp only [enorm_mul]
      _ ≤ (∫⁻ h, ‖b h‖ₑ ∂ν) * ∫⁻ h, ‖b h‖ₑ * ‖Φ y h‖ₑ ^ 2 ∂ν := sq_lintegral_enorm_mul_le hbm hy
  have hmeas : AEMeasurable (Function.uncurry fun y h => ‖b h‖ₑ * ‖Φ y h‖ₑ ^ 2) (μ.prod ν) :=
    hbm.comp_snd.enorm.mul (hΦ.enorm.pow_const 2)
  calc ∫⁻ y, ‖∫ h, b h * Φ y h ∂ν‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ y, (∫⁻ h, ‖b h‖ₑ ∂ν) * ∫⁻ h, ‖b h‖ₑ * ‖Φ y h‖ₑ ^ 2 ∂ν ∂μ := lintegral_mono_ae hpt
    _ = (∫⁻ h, ‖b h‖ₑ ∂ν) * ∫⁻ y, ∫⁻ h, ‖b h‖ₑ * ‖Φ y h‖ₑ ^ 2 ∂ν ∂μ := lintegral_const_mul' _ _ hBt
    _ = (∫⁻ h, ‖b h‖ₑ ∂ν) * ∫⁻ h, ∫⁻ y, ‖b h‖ₑ * ‖Φ y h‖ₑ ^ 2 ∂μ ∂ν := by
        rw [lintegral_lintegral_swap hmeas]
    _ = (∫⁻ h, ‖b h‖ₑ ∂ν) * ∫⁻ h, ‖b h‖ₑ * ∫⁻ y, ‖Φ y h‖ₑ ^ 2 ∂μ ∂ν := by
        congr 1
        exact lintegral_congr fun h => lintegral_const_mul' _ _ enorm_ne_top
    _ ≤ (∫⁻ h, ‖b h‖ₑ ∂ν) * ∫⁻ h, ‖b h‖ₑ * C ^ 2 ∂ν :=
        mul_le_mul' le_rfl (lintegral_mono_ae (hX.mono fun h hh => mul_le_mul' le_rfl hh))
    _ = (∫⁻ h, ‖b h‖ₑ ∂ν) * ((∫⁻ h, ‖b h‖ₑ ∂ν) * C ^ 2) := by
        rw [lintegral_mul_const'' _ hbm.enorm]
    _ = ((∫⁻ h, ‖b h‖ₑ ∂ν) * C) ^ 2 := by ring

theorem memLp_integral_mul [SFinite μ] [SFinite ν] {Φ : α → β → ℂ} {b : β → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hΦ : AEMeasurable (Function.uncurry Φ) (μ.prod ν)) (hb : Integrable b ν)
    (hΦC : ∀ᵐ h ∂ν, eLpNorm (fun y => Φ y h) 2 μ ≤ C) :
    MemLp (fun y => ∫ h, b h * Φ y h ∂ν) 2 μ :=
  lt_of_le_of_lt (eLpNorm_integral_mul_le hΦ hb hΦC)
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hb).eLpNorm_lt_top hC.lt_top)

end MeasureTheory

end

end AutomorphicForm

end
