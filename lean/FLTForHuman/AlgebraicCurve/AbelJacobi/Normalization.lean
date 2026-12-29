/-
Normalization of a third-kind form by the period lattice.

If the Abel–Jacobi value of a degree-zero divisor `D` is a period, then a third-kind form for `D` can be
corrected by a first-kind form so that every loop period becomes an integral multiple of `2πi`. This is
the step of the converse Abel theorem that uses the lattice, and the one place where Riemann's bilinear
relation enters.

The proof runs on the frame of `RiemannFrameData`, whose existence is `exists_riemannFrameData`, and it
uses each of its clauses once:

* the bilinear relation turns the period functional of the third-kind form into `2πi` times the
  Abel–Jacobi functional, up to a lattice element;
* isotropy and positivity (spanning of the dual) make the period vectors of holomorphic forms a
  Lagrangian subspace, so a vector symplectically orthogonal to every period vector is a period vector;
* first-kind generation gives the integral coordinates of the lattice element;
* third-kind generation, with the residue correction, passes from the frame's `2g` loops to an arbitrary
  loop avoiding the support of `D`, where the residues vanish and the period is an integral multiple of
  `2πi`.

The Lagrangian step is phrased through the frame's transpose period map: injectivity of the period map,
the range contained in its kernel by isotropy, and surjectivity of the transpose (spanning of the dual)
plus the dimension count make the two subspaces equal.
-/
module

public import FLTForHuman.AlgebraicCurve.AbelJacobi.Frame
public import FLTForHuman.AlgebraicCurve.AbelJacobi.FrameExistence
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Periods
public import FLTForHuman.AlgebraicCurve.AbelJacobi.Surface
public import FLTForHuman.AlgebraicCurve.Defs.Divisor
public import FLTForHuman.AlgebraicCurve.Defs.RegularDifferentials

@[expose] public section

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Set
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve

/-! ### The symplectic coupling of two coordinate vectors

Pure linear algebra, hence stated before the field datum enters: the pairing `vecPair` and the
elementary `sumDot` it is built from. -/

/-- The symplectic pairing of two coordinate vectors: `b·c − a·d`. -/
private def vecPair {g : ℕ} (aA aB bA bB : Fin g → ℂ) : ℂ :=
  ∑ j, (aB j * bA j - aA j * bB j)

/-- The dot product of two coordinate vectors. -/
private def sumDot {g : ℕ} (p q : Fin g → ℂ) : ℂ := ∑ j, p j * q j

private theorem sumDot_add_left {g : ℕ} (p p' q : Fin g → ℂ) :
    sumDot (p + p') q = sumDot p q + sumDot p' q := by
  simp only [sumDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem sumDot_smul_left {g : ℕ} (c : ℂ) (p q : Fin g → ℂ) :
    sumDot (c • p) q = c * sumDot p q := by
  simp only [sumDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem sumDot_comm {g : ℕ} (p q : Fin g → ℂ) : sumDot p q = sumDot q p := by
  simp only [sumDot, mul_comm]

private theorem sumDot_single_right {g : ℕ} (p : Fin g → ℂ) (j : Fin g) (c : ℂ) :
    sumDot p (Pi.single j c) = p j * c := by
  simp only [sumDot, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem sumDot_single_left {g : ℕ} (q : Fin g → ℂ) (j : Fin g) (c : ℂ) :
    sumDot (Pi.single j c) q = c * q j := by
  rw [sumDot_comm, sumDot_single_right, mul_comm]

private theorem sumDot_zero_left {g : ℕ} (q : Fin g → ℂ) :
    sumDot (0 : Fin g → ℂ) q = 0 := by
  simp [sumDot]

/-- Shifting the two halves of a coordinate vector by `c` times an integral vector. -/
private theorem vecPair_shift {g : ℕ} (X Y P Q : Fin g → ℂ) (a b : Fin g → ℤ) (c : ℂ) :
    vecPair (fun j => X j + c * (b j : ℂ)) (fun j => Y j - c * (a j : ℂ)) P Q =
      (∑ j, (Y j * P j - X j * Q j)) - c * ∑ j, ((a j : ℂ) * P j + (b j : ℂ) * Q j) := by
  have h1 : ∀ j : Fin g, (Y j - c * (a j : ℂ)) * P j - (X j + c * (b j : ℂ)) * Q j =
      (Y j * P j - X j * Q j) - c * ((a j : ℂ) * P j + (b j : ℂ) * Q j) := by
    intro j
    ring
  rw [vecPair, Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, Finset.mul_sum]

/-! ### The surface vocabulary

The field datum enters here. The bookkeeping that uses only the ring structure (orders of `-f` and of
`-z`, `evalAt 0`, the order of a difference, and the evaluation of a `ℂ`-combination of functionals)
precedes the `IsFunctionField` hypothesis, so that no section variable goes unused. -/

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- Negation preserves the order of a function at a place. -/
private theorem ord_neg (v : Place ℂ F) (f : F) : v.ord (-f) = v.ord f := by
  rcases eq_or_ne f 0 with h | h
  · rw [h, neg_zero]
  · have h1 : v.ord (-1 : F) = 0 := by
      have hp := v.ord_pow (-1 : F) 2
      rw [show (-1 : F) ^ 2 = 1 by ring, v.ord_one] at hp
      omega
    rw [show -f = f * (-1 : F) by ring, v.ord_mul h (by norm_num), h1, add_zero]

/-- `Place.evalAt` of `0`. -/
private theorem evalAt_zero (v : Place ℂ F) : v.evalAt (0 : F) = 0 := by
  have hsub : (⟨(0 : F), zero_mem _⟩ : v.toValuationSubring) = 0 := rfl
  rw [v.evalAt_of_mem (zero_mem _), hsub, map_zero,
    ← map_zero (algebraMap ℂ v.ResidueField), v.residueInv_algebraMap]

/-- The coefficient is additive, hence subtractive. -/
private theorem differentialCoeff_sub (v : Place ℂ F) [v.DCoordGenerates] [Nontrivial Ω[F⁄ℂ]]
    (u z : Ω[F⁄ℂ]) :
    v.differentialCoeff (u - z) = v.differentialCoeff u - v.differentialCoeff z := by
  rw [sub_eq_add_neg, show (-z : Ω[F⁄ℂ]) = (-1 : F) • z from (neg_one_smul F z).symm,
    AlgebraicCurve.Place.differentialCoeff_add'', v.differentialCoeff_smul, neg_one_mul,
    sub_eq_add_neg]

/-- The order of a differential is invariant under negation. -/
private theorem ordDifferential_neg (v : Place ℂ F) [v.DCoordGenerates] [Nontrivial Ω[F⁄ℂ]]
    (z : Ω[F⁄ℂ]) : v.ordDifferential (-z) = v.ordDifferential z := by
  show v.ord (v.differentialCoeff (-z)) = v.ord (v.differentialCoeff z)
  rw [show (-z : Ω[F⁄ℂ]) = (-1 : F) • z from (neg_one_smul F z).symm,
    v.differentialCoeff_smul, neg_one_mul, ord_neg]

/-- The order of a difference is at least the minimum of the orders, in the `≤`-form needed here.
The degenerate case `differentialCoeff u = differentialCoeff z` has `ordDifferential (u - z) = 0` by
the convention `ord 0 = 0`, which is why the bound is stated for `m ≤ 0`. -/
private theorem le_ordDifferential_sub (v : Place ℂ F) [v.DCoordGenerates] [Nontrivial Ω[F⁄ℂ]]
    (u z : Ω[F⁄ℂ]) {m : ℤ} (hm : m ≤ 0)
    (hu : m ≤ v.ordDifferential u) (hz : m ≤ v.ordDifferential z) :
    m ≤ v.ordDifferential (u - z) := by
  by_cases h0 : v.differentialCoeff u - v.differentialCoeff z = 0
  · have hzero : v.ordDifferential (u - z) = 0 := by
      show v.ord (v.differentialCoeff (u - z)) = 0
      rw [differentialCoeff_sub, h0, v.ord_zero]
    omega
  · have hmin : min (v.ordDifferential u) (v.ordDifferential z) ≤ v.ordDifferential (u - z) := by
      show min (v.ord (v.differentialCoeff u)) (v.ord (v.differentialCoeff z))
        ≤ v.ord (v.differentialCoeff (u - z))
      have hne : v.differentialCoeff u + -v.differentialCoeff z ≠ 0 := by
        simpa only [ne_eq, sub_eq_add_neg] using h0
      have h := v.min_ord_le_ord_add (f := v.differentialCoeff u)
        (g := -v.differentialCoeff z) hne
      rw [ord_neg, ← sub_eq_add_neg (v.differentialCoeff u) (v.differentialCoeff z),
        ← differentialCoeff_sub v u z] at h
      exact h
    exact le_trans (le_min hu hz) hmin

/-- Evaluating a `ℂ`-linear combination of functionals: the coefficient sum is a `sumDot`. -/
private theorem sum_smul_apply {g : ℕ} (φ : Fin g → Module.Dual ℂ (FirstKind F)) (c : Fin g → ℂ)
    (z : FirstKind F) : (∑ j, c j • φ j) z = sumDot c (fun j => φ j z) := by
  simp [sumDot]

variable [IsFunctionField ℂ F]

/-- A holomorphic form is "at worst simple poles, regular off `S`" for every `S`. -/
private theorem isThirdKindOff_of_mem_regularDifferentials {S : Finset (Place ℂ F)}
    {z : Ω[F⁄ℂ]} (hz : z ∈ regularDifferentials ℂ F) : IsThirdKindOff S z := by
  have h := fun v => ordDifferential_nonneg_of_mem_regularDifferentials hz v
  exact ⟨fun v => by have := h v; omega, fun v _ => h v⟩

/-- A holomorphic form has zero residue everywhere. -/
private theorem residue_eq_zero_of_mem_regularDifferentials {z : Ω[F⁄ℂ]}
    (hz : z ∈ regularDifferentials ℂ F) (v : Place ℂ F) : residue v z = 0 := by
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  obtain ⟨f, hf, hzf⟩ := AlgebraicCurve.mem_regularDifferentials_iff.mp hz v
  rw [hzf]
  show v.evalAt (v.dCoordFn * v.differentialCoeff (f • v.dCoord)) = 0
  have hc : v.differentialCoeff (f • v.dCoord) = f := v.differentialCoeff_unique rfl
  rw [hc]
  have hd : v.dCoordFn ≠ 0 := by
    intro hdn
    have h1 := v.ord_dCoordFn
    rw [hdn, v.ord_zero] at h1
    exact absurd h1 (by norm_num)
  rcases eq_or_ne f 0 with hf0 | hf0
  · rw [hf0, mul_zero]
    exact evalAt_zero v
  · have hpos : 0 < v.ord (v.dCoordFn * f) := by
      rw [v.ord_mul hd hf0, v.ord_dCoordFn]
      have := v.ord_nonneg_of_mem hf
      omega
    exact v.evalAt_eq_zero_of_ord_pos (mul_ne_zero hd hf0) hpos

/-- A simple pole has a nonzero residue, so vanishing residue forces regularity. -/
private theorem residue_ne_zero_of_ordDifferential_eq_neg_one {u : Ω[F⁄ℂ]} {v : Place ℂ F}
    (h : v.ordDifferential u = -1) : residue v u ≠ 0 := by
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  have h' : v.ord (v.differentialCoeff u) = -1 := h
  have hd : v.dCoordFn ≠ 0 := by
    intro hdn
    have h1 := v.ord_dCoordFn
    rw [hdn, v.ord_zero] at h1
    exact absurd h1 (by norm_num)
  have hc : v.differentialCoeff u ≠ 0 := by
    intro hc0
    rw [hc0, v.ord_zero] at h'
    exact absurd h' (by norm_num)
  have hord : v.ord (v.dCoordFn * v.differentialCoeff u) = 0 := by
    rw [v.ord_mul hd hc, v.ord_dCoordFn, h']
    norm_num
  exact v.evalAt_ne_zero (Place.isRational_of_isCurveOver v) (mul_ne_zero hd hc) hord

/-- A third-kind form for a divisor supported in `S` has at worst simple poles and is regular off
`S`. -/
private theorem isThirdKindOff_of_isThirdKind {S : Finset (Place ℂ F)} {D : Divisor ℂ F}
    {u : Ω[F⁄ℂ]} (hu : IsThirdKind u D) (hDmem : ∀ v, D v ≠ 0 → v ∈ S) :
    IsThirdKindOff S u := by
  refine ⟨fun v => (hu v).1, fun v hv => ?_⟩
  have hDv : D v = 0 := by
    by_contra hne
    exact hv (hDmem v hne)
  have hres : residue v u = 0 := by
    show v.evalAt (v.dCoordFn * v.differentialCoeff u) = 0
    rw [(hu v).2, hDv]
    exact Int.cast_zero
  have hne : v.ordDifferential u ≠ -1 :=
    fun h1 => residue_ne_zero_of_ordDifferential_eq_neg_one h1 hres
  have h1 := (hu v).1
  omega

/-- Removing a holomorphic form preserves "at worst simple poles, regular off `S`". -/
private theorem isThirdKindOff_sub {S : Finset (Place ℂ F)} {D : Divisor ℂ F}
    {u : Ω[F⁄ℂ]} (hu : IsThirdKind u D) (hDmem : ∀ v, D v ≠ 0 → v ∈ S)
    {z : Ω[F⁄ℂ]} (hz : z ∈ regularDifferentials ℂ F) : IsThirdKindOff S (u - z) := by
  have hDC : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have huo := isThirdKindOff_of_isThirdKind hu hDmem
  have hzo := isThirdKindOff_of_mem_regularDifferentials (S := S) hz
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · exact le_ordDifferential_sub v u z (by norm_num) (huo.1 v) (hzo.1 v)
  · exact le_ordDifferential_sub v u z le_rfl (huo.2 v hv) (hzo.2 v hv)

/-- The path integral is additive for forms regular along the path, in the form used here. -/
private theorem pathIntegral_sub {P Q : Place ℂ F} (γ : Path P Q) (u z : Ω[F⁄ℂ])
    (hu : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential u)
    (hz : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential z) :
    pathIntegral (u - z) γ = pathIntegral u γ - pathIntegral z γ := by
  have hDC : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hneg : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential (-z) := fun t => by
    rw [ordDifferential_neg]
    exact hz t
  rw [sub_eq_add_neg, pathIntegral_add γ u (-z) hu hneg,
    show (-z : Ω[F⁄ℂ]) = (-1 : ℂ) • z from (neg_one_smul ℂ z).symm,
    pathIntegral_smul γ (-1 : ℂ) z hz]
  ring

/-! ### Riemann's relations in linear-algebra form -/

/-- The transpose period map of a frame: `(x, y) ↦ ∑ j, x j • ω^B_j − ∑ j, y j • ω^A_j`, the
functional that pairs a coordinate vector with the frame's periods. Its kernel is the symplectic
orthogonal of the period vectors of holomorphic forms. -/
private def frameDual {P₀ : Place ℂ F} {S : Finset (Place ℂ F)} (frame : RiemannFrameData P₀ S) :
    ((Fin frame.g → ℂ) × (Fin frame.g → ℂ)) →ₗ[ℂ] Module.Dual ℂ (FirstKind F) where
  toFun x := ∑ j, x.1 j • periodAlong (frame.B j).2 - ∑ j, x.2 j • periodAlong (frame.A j).2
  map_add' x y := by
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Prod.fst_add, Prod.snd_add,
      sum_smul_apply, sumDot_add_left]
    ring
  map_smul' c x := by
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Prod.smul_fst, Prod.smul_snd,
      sum_smul_apply, sumDot_smul_left, smul_eq_mul, RingHom.id_apply]
    ring

/-- **A period vector orthogonal to every period vector is a period vector.** Riemann's relations
in linear-algebra form: the period vectors of holomorphic forms are isotropic of dimension `g`, so
their symplectic orthogonal — computed here as the kernel of the frame's transpose period map — is
again the space of period vectors. -/
private theorem exists_firstKind_of_vecPair_eq_zero {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) (aA aB : Fin frame.g → ℂ)
    (horth : ∀ z : FirstKind F,
      vecPair aA aB (fun j => periodAlong (frame.A j).2 z)
        (fun j => periodAlong (frame.B j).2 z) = 0) :
    ∃ z : FirstKind F,
      (∀ j, periodAlong (frame.A j).2 z = aA j) ∧
        ∀ j, periodAlong (frame.B j).2 z = aB j := by
  -- the period map in the frame's coordinates
  let Φ : FirstKind F →ₗ[ℂ] ((Fin frame.g → ℂ) × (Fin frame.g → ℂ)) :=
    { toFun := fun z =>
        ((fun j => periodAlong (frame.A j).2 z), (fun j => periodAlong (frame.B j).2 z))
      map_add' := fun z z' => by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> exact map_add _ z z'
      map_smul' := fun c z => by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> exact map_smul _ c z }
  have hΦ : ∀ z : FirstKind F,
      Φ z = ((fun j => periodAlong (frame.A j).2 z), (fun j => periodAlong (frame.B j).2 z)) :=
    fun z => rfl
  -- injectivity: the frame periods span the dual, so a vector killed by all of them is `0`
  have hinj : Function.Injective Φ := by
    have key : ∀ z : FirstKind F, Φ z = 0 → z = 0 := by
      intro z hz
      have hz' : ((fun j => periodAlong (frame.A j).2 z),
          (fun j => periodAlong (frame.B j).2 z)) = 0 := by
        rw [← hΦ]
        exact hz
      have hA : ∀ j, periodAlong (frame.A j).2 z = 0 := fun j => by
        have := congrFun (congrArg Prod.fst hz') j
        simpa using this
      have hB : ∀ j, periodAlong (frame.B j).2 z = 0 := fun j => by
        have := congrFun (congrArg Prod.snd hz') j
        simpa using this
      have hkill : ∀ ψ ∈ (Set.range (fun j : Fin frame.g => periodAlong (frame.A j).2) ∪
          Set.range (fun j : Fin frame.g => periodAlong (frame.B j).2)), ψ z = 0 := by
        intro ψ hψ
        rcases hψ with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact hA j
        · exact hB j
      have hspan : ∀ ψ ∈ Submodule.span ℂ
          (Set.range (fun j : Fin frame.g => periodAlong (frame.A j).2) ∪
            Set.range (fun j : Fin frame.g => periodAlong (frame.B j).2)), ψ z = 0 := by
        intro ψ hψ
        induction hψ using Submodule.span_induction with
        | mem u hu => exact hkill u hu
        | zero => simp
        | add u v _ _ hu hv => simp [hu, hv]
        | smul c u _ hu => simp [hu]
      have hmem : z ∈ (⊤ : Submodule ℂ (Module.Dual ℂ (FirstKind F))).dualCoannihilator := by
        rw [Submodule.mem_dualCoannihilator]
        intro φ _
        exact hspan φ (by rw [frame.span_dual]; exact Submodule.mem_top)
      rw [Submodule.dualCoannihilator_top] at hmem
      simpa using hmem
    intro z z' hzz'
    have h0 : Φ (z - z') = 0 := by rw [map_sub, hzz', sub_self]
    exact sub_eq_zero.mp (key (z - z') h0)
  have hΨeval : ∀ (x : (Fin frame.g → ℂ) × (Fin frame.g → ℂ)) (z : FirstKind F),
      frameDual frame x z = sumDot x.1 (fun j => periodAlong (frame.B j).2 z)
        - sumDot x.2 (fun j => periodAlong (frame.A j).2 z) := fun x z => by
    show (∑ j, x.1 j • periodAlong (frame.B j).2) z
        - (∑ j, x.2 j • periodAlong (frame.A j).2) z
      = sumDot x.1 (fun j => periodAlong (frame.B j).2 z)
        - sumDot x.2 (fun j => periodAlong (frame.A j).2 z)
    rw [sum_smul_apply, sum_smul_apply]
  -- Riemann's first relation: the image of `Φ` is isotropic, i.e. lies in the kernel of `frameDual`
  have hker : ∀ z : FirstKind F, frameDual frame (Φ z) = 0 := by
    intro z
    refine LinearMap.ext fun z' => ?_
    rw [hΦ z, hΨeval, LinearMap.zero_apply]
    simp only [sumDot]
    have hiso := frame.isotropic z z'
    simp only [symplecticPair, loopPeriod, Finset.sum_sub_distrib] at hiso
    exact hiso
  -- `frameDual` is onto: it hits both families of frame periods
  have hΨtop : LinearMap.range (frameDual frame) = ⊤ := by
    rw [eq_top_iff, ← frame.span_dual]
    refine Submodule.span_le.mpr ?_
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨(0, Pi.single j (-1)), ?_⟩
      refine LinearMap.ext fun z => ?_
      show (∑ i, (0 : Fin frame.g → ℂ) i • periodAlong (frame.B i).2) z
          - (∑ i, (Pi.single j (-1) : Fin frame.g → ℂ) i • periodAlong (frame.A i).2) z
        = periodAlong (frame.A j).2 z
      rw [sum_smul_apply, sum_smul_apply, sumDot_zero_left, sumDot_single_left, zero_sub,
        neg_one_mul, neg_neg]
    · refine ⟨(Pi.single j 1, 0), ?_⟩
      refine LinearMap.ext fun z => ?_
      show (∑ i, (Pi.single j 1 : Fin frame.g → ℂ) i • periodAlong (frame.B i).2) z
          - (∑ i, (0 : Fin frame.g → ℂ) i • periodAlong (frame.A i).2) z
        = periodAlong (frame.B j).2 z
      rw [sum_smul_apply, sum_smul_apply, sumDot_single_left, sumDot_zero_left, one_mul,
        sub_zero]
  -- dimension count: the kernel of `frameDual` has dimension `2g − g = g`, like the image of `Φ`
  have hW : Module.finrank ℂ ((Fin frame.g → ℂ) × (Fin frame.g → ℂ)) = 2 * frame.g := by
    simp
    ring
  have hkerdim : Module.finrank ℂ (LinearMap.ker (frameDual frame)) = frame.g := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (frameDual frame)
    rw [hΨtop, finrank_top, Subspace.dual_finrank_eq, ← frame.hg, hW] at h1
    omega
  have hrg : Module.finrank ℂ ↥(LinearMap.range Φ) = frame.g := by
    rw [LinearMap.finrank_range_of_inj hinj, frame.hg]
  have heq : LinearMap.range Φ = LinearMap.ker (frameDual frame) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact LinearMap.mem_ker.mpr (hker z)
    · rw [hkerdim, hrg]
  -- read off the coordinates
  have hmem : (aA, aB) ∈ LinearMap.range Φ := by
    rw [heq, LinearMap.mem_ker]
    refine LinearMap.ext fun z => ?_
    rw [hΨeval, LinearMap.zero_apply]
    have hv : vecPair aA aB (fun j => periodAlong (frame.A j).2 z)
        (fun j => periodAlong (frame.B j).2 z)
        = sumDot aB (fun j => periodAlong (frame.A j).2 z)
          - sumDot aA (fun j => periodAlong (frame.B j).2 z) := by
      rw [vecPair, sumDot, sumDot, ← Finset.sum_sub_distrib]
    have h0 : sumDot aB (fun j => periodAlong (frame.A j).2 z)
        - sumDot aA (fun j => periodAlong (frame.B j).2 z) = 0 := by
      rw [← hv]
      exact horth z
    rw [sub_eq_zero] at h0
    rw [h0, sub_self]
  obtain ⟨z, hz⟩ := hmem
  rw [hΦ] at hz
  refine ⟨z, fun j => ?_, fun j => ?_⟩
  · have := congrFun (congrArg Prod.fst hz) j
    simpa using this
  · have := congrFun (congrArg Prod.snd hz) j
    simpa using this

/-- **The correction form.** A first-kind form whose frame periods differ from those of the
third-kind form by integral multiples of `2πi`. -/
private theorem exists_firstKind_periodDifference {P₀ : Place ℂ F} {S : Finset (Place ℂ F)}
    (frame : RiemannFrameData P₀ S) (D : Divisor ℂ F)
    (hD : Divisor.degree D = 0) (u : Ω[F⁄ℂ]) (hu : IsThirdKind u D)
    (hDmem : ∀ v, D v ≠ 0 → v ∈ S) (h : abelJacobi P₀ D ∈ periodLattice F) :
    ∃ z : FirstKind F, ∃ m n : Fin frame.g → ℤ, ∀ j : Fin frame.g,
      loopPeriod u (frame.A j) - periodAlong (frame.A j).2 z =
        2 * Real.pi * Complex.I * (m j : ℂ) ∧
      loopPeriod u (frame.B j) - periodAlong (frame.B j).2 z =
        2 * Real.pi * Complex.I * (n j : ℂ) := by
  -- Riemann's second relation, up to the period `l`
  obtain ⟨l, hl, hbil⟩ := frame.bilinear D hD u hu hDmem
  -- `AJ(D) + l` is a period, so it has integral frame coordinates
  obtain ⟨a, b, hab⟩ := (frame.mem_periodLattice (abelJacobi P₀ D + l)).mp (add_mem h hl)
  -- the correction vector: shift `u`'s frame periods by `2πi` times `(a, b)`
  have horth : ∀ z' : FirstKind F,
      vecPair (fun j => loopPeriod u (frame.A j) + 2 * Real.pi * Complex.I * (b j : ℂ))
        (fun j => loopPeriod u (frame.B j) - 2 * Real.pi * Complex.I * (a j : ℂ))
        (fun j => periodAlong (frame.A j).2 z') (fun j => periodAlong (frame.B j).2 z') = 0 := by
    intro z'
    have hsym : (∑ j, (loopPeriod u (frame.B j) * periodAlong (frame.A j).2 z'
          - loopPeriod u (frame.A j) * periodAlong (frame.B j).2 z'))
        = symplecticPair frame.A frame.B (z' : Ω[F⁄ℂ]) u := by
      rw [show symplecticPair frame.A frame.B (z' : Ω[F⁄ℂ]) u
          = ∑ j, (loopPeriod (z' : Ω[F⁄ℂ]) (frame.A j) * loopPeriod u (frame.B j)
              - loopPeriod (z' : Ω[F⁄ℂ]) (frame.B j) * loopPeriod u (frame.A j)) from rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      show loopPeriod u (frame.B j) * pathIntegral (z' : Ω[F⁄ℂ]) (frame.A j).2
          - loopPeriod u (frame.A j) * pathIntegral (z' : Ω[F⁄ℂ]) (frame.B j).2
        = pathIntegral (z' : Ω[F⁄ℂ]) (frame.A j).2 * loopPeriod u (frame.B j)
          - pathIntegral (z' : Ω[F⁄ℂ]) (frame.B j).2 * loopPeriod u (frame.A j)
      ring
    have hAJ : (∑ j, ((a j : ℂ) * periodAlong (frame.A j).2 z'
          + (b j : ℂ) * periodAlong (frame.B j).2 z'))
        = abelJacobi P₀ D z' + l z' := by
      have h := congrArg (fun φ : Module.Dual ℂ (FirstKind F) => φ z') hab
      simpa [Finset.sum_apply, smul_eq_mul, Finset.sum_add_distrib] using h.symm
    rw [vecPair_shift (X := fun j => loopPeriod u (frame.A j))
      (Y := fun j => loopPeriod u (frame.B j))
      (P := fun j => periodAlong (frame.A j).2 z')
      (Q := fun j => periodAlong (frame.B j).2 z')
      (a := a) (b := b) (c := 2 * Real.pi * Complex.I), hsym, hAJ, hbil z']
    ring
  obtain ⟨z, hzA, hzB⟩ := exists_firstKind_of_vecPair_eq_zero frame _ _ horth
  refine ⟨z, fun j => -b j, a, fun j => ?_⟩
  constructor
  · have h := hzA j
    rw [h]
    push_cast
    ring
  · have h := hzB j
    rw [h]
    ring

/-! ### The normalization step -/

/-- **The normalization step.**  If the Abel–Jacobi value of `D` is a period, then a third-kind form
for `D` can be corrected by a first-kind form so that all its periods become integral multiples of
`2πi`. -/
theorem exists_regular_sub_period_mem_two_pi_I_mul (P₀ : Place ℂ F) (D : Divisor ℂ F)
    (hD : Divisor.degree D = 0) (u : Ω[F⁄ℂ]) (hu : IsThirdKind u D)
    (h : abelJacobi P₀ D ∈ periodLattice F) :
    ∃ z ∈ regularDifferentials ℂ F, ∀ (P : Place ℂ F) (γ : Path P P),
      (∀ t : unitInterval, D (γ t) = 0) →
        ∃ m : ℤ, pathIntegral (u - z) γ = 2 * Real.pi * Complex.I * m := by
  obtain ⟨frame⟩ := exists_riemannFrameData P₀ (D.support : Finset (Place ℂ F))
  have hmem : ∀ v : Place ℂ F, D v ≠ 0 → v ∈ (D.support : Finset (Place ℂ F)) :=
    fun v hv => Finsupp.mem_support_iff.mpr hv
  obtain ⟨z, mval, nval, hper⟩ :=
    exists_firstKind_periodDifference (S := (D.support : Finset (Place ℂ F))) frame D hD u hu hmem h
  refine ⟨(z : Ω[F⁄ℂ]), z.2, ?_⟩
  intro P γ hγ
  -- the loop avoids the support of `D`
  have havoid : ∀ t : unitInterval, γ t ∉ (D.support : Finset (Place ℂ F)) := fun t => by
    simp [Finsupp.mem_support_iff, hγ t]
  -- the frame's generation clause, applied to `u` and to `z` with the same coefficients
  obtain ⟨κ, μ, w, hgen⟩ := frame.generationThird ⟨P, γ⟩ havoid
  have huTK : IsThirdKindOff (D.support : Finset (Place ℂ F)) u := isThirdKindOff_of_isThirdKind hu hmem
  have hzTK : IsThirdKindOff (D.support : Finset (Place ℂ F)) (z : Ω[F⁄ℂ]) :=
    isThirdKindOff_of_mem_regularDifferentials z.2
  have hregu : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential u := fun t => huTK.2 (γ t) (havoid t)
  have hregz : ∀ t : unitInterval, 0 ≤ (γ t).ordDifferential (z : Ω[F⁄ℂ]) :=
    fun t => hzTK.2 (γ t) (havoid t)
  have hu1 := hgen u huTK
  have hz1 := hgen (z : Ω[F⁄ℂ]) hzTK
  -- the frame period differences and the residues
  have hAz : ∀ j : Fin frame.g, periodAlong (frame.A j).2 z
      = loopPeriod u (frame.A j) - 2 * Real.pi * Complex.I * (mval j : ℂ) := fun j => by
    have h := (hper j).1
    rw [← h]
    ring
  have hBz : ∀ j : Fin frame.g, periodAlong (frame.B j).2 z
      = loopPeriod u (frame.B j) - 2 * Real.pi * Complex.I * (nval j : ℂ) := fun j => by
    have h := (hper j).2
    rw [← h]
    ring
  have hresu : ∀ v ∈ (D.support : Finset (Place ℂ F)), residue v u = (D v : ℂ) := fun v _ => (hu v).2
  have hresz : ∀ v ∈ (D.support : Finset (Place ℂ F)), residue v z = 0 :=
    fun v _ => residue_eq_zero_of_mem_regularDifferentials z.2 v
  -- the two correction sums
  have hidx1 : (∑ j, (κ j : ℂ) * loopPeriod (z : Ω[F⁄ℂ]) (frame.A j))
      = (∑ j, (κ j : ℂ) * loopPeriod u (frame.A j))
        - 2 * Real.pi * Complex.I * ∑ j, (κ j : ℂ) * (mval j : ℂ) := by
    have h1 : ∀ j : Fin frame.g, (κ j : ℂ) * loopPeriod (z : Ω[F⁄ℂ]) (frame.A j)
        = (κ j : ℂ) * loopPeriod u (frame.A j) - 2 * Real.pi * Complex.I * ((κ j : ℂ) * (mval j : ℂ)) := by
      intro j
      show (κ j : ℂ) * pathIntegral (z : Ω[F⁄ℂ]) (frame.A j).2
          = (κ j : ℂ) * loopPeriod u (frame.A j) - 2 * Real.pi * Complex.I * ((κ j : ℂ) * (mval j : ℂ))
      rw [show pathIntegral (z : Ω[F⁄ℂ]) (frame.A j).2 = periodAlong (frame.A j).2 z from rfl]
      rw [hAz j]
      ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hidx2 : (∑ j, (μ j : ℂ) * loopPeriod (z : Ω[F⁄ℂ]) (frame.B j))
      = (∑ j, (μ j : ℂ) * loopPeriod u (frame.B j))
        - 2 * Real.pi * Complex.I * ∑ j, (μ j : ℂ) * (nval j : ℂ) := by
    have h1 : ∀ j : Fin frame.g, (μ j : ℂ) * loopPeriod (z : Ω[F⁄ℂ]) (frame.B j)
        = (μ j : ℂ) * loopPeriod u (frame.B j) - 2 * Real.pi * Complex.I * ((μ j : ℂ) * (nval j : ℂ)) := by
      intro j
      show (μ j : ℂ) * pathIntegral (z : Ω[F⁄ℂ]) (frame.B j).2
          = (μ j : ℂ) * loopPeriod u (frame.B j) - 2 * Real.pi * Complex.I * ((μ j : ℂ) * (nval j : ℂ))
      rw [show pathIntegral (z : Ω[F⁄ℂ]) (frame.B j).2 = periodAlong (frame.B j).2 z from rfl]
      rw [hBz j]
      ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hidx3 : (∑ v ∈ (D.support : Finset (Place ℂ F)), (w v : ℂ) * residue v u)
      = ∑ v ∈ (D.support : Finset (Place ℂ F)), (w v : ℂ) * (D v : ℂ) :=
    Finset.sum_congr rfl (fun v hv => by rw [hresu v hv])
  have hidx4 : (∑ v ∈ (D.support : Finset (Place ℂ F)), (w v : ℂ) * residue v z) = 0 :=
    Finset.sum_eq_zero (fun v hv => by rw [hresz v hv, mul_zero])
  refine ⟨∑ j, κ j * mval j + ∑ j, μ j * nval j
    + ∑ v ∈ (D.support : Finset (Place ℂ F)), w v * D v, ?_⟩
  rw [pathIntegral_sub γ u (z : Ω[F⁄ℂ]) hregu hregz, hu1, hz1, hidx1, hidx2, hidx3, hidx4]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul]
  ring

end AlgebraicCurve
