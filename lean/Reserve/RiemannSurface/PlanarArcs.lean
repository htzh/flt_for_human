/-
# Planar PL arcs and tubular collars

Elementary real two-dimensional geometry for straight chart segments, corner
bisector normals, and local tubular collars.  No Jordan curve theorem or global
surface topology is used here.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace RiemannSurface

/-- The signed real determinant (oriented area) of two complex vectors. -/
def det2 (z w : ℂ) : ℝ :=
  z.re * w.im - z.im * w.re

/-- The real Euclidean dot product of two complex vectors. -/
def dot2 (z w : ℂ) : ℝ :=
  z.re * w.re + z.im * w.im

/-- The squared Euclidean norm of a complex vector. -/
def sqNorm2 (z : ℂ) : ℝ :=
  z.re ^ 2 + z.im ^ 2

/-- A complex number is a unit direction when its squared Euclidean norm is `1`. -/
def IsUnitVec (z : ℂ) : Prop :=
  sqNorm2 z = 1

@[simp] lemma det2_zero_left (w : ℂ) : det2 0 w = 0 := by
  simp [det2]

@[simp] lemma det2_zero_right (z : ℂ) : det2 z 0 = 0 := by
  simp [det2]

lemma det2_add_left (u v w : ℂ) :
    det2 (u + v) w = det2 u w + det2 v w := by
  simp [det2]
  ring

lemma det2_add_right (u v w : ℂ) :
    det2 u (v + w) = det2 u v + det2 u w := by
  simp [det2]
  ring

lemma det2_smul_left (a : ℝ) (u w : ℂ) :
    det2 ((a : ℂ) * u) w = a * det2 u w := by
  simp [det2, Complex.mul_re, Complex.mul_im]
  ring

lemma det2_smul_right (u w : ℂ) (a : ℝ) :
    det2 u ((a : ℂ) * w) = a * det2 u w := by
  simp [det2, Complex.mul_re, Complex.mul_im]
  ring

lemma det2_neg_left (u w : ℂ) : det2 (-u) w = -det2 u w := by
  simp [det2]
  ring

lemma det2_neg_right (u w : ℂ) : det2 u (-w) = -det2 u w := by
  simp [det2]
  ring

@[simp] lemma det2_self (u : ℂ) : det2 u u = 0 := by
  simp [det2]
  ring

lemma dot2_comm (u v : ℂ) : dot2 u v = dot2 v u := by
  simp [dot2]
  ring

lemma dot2_add_right (u v w : ℂ) :
    dot2 u (v + w) = dot2 u v + dot2 u w := by
  simp [dot2]
  ring

lemma dot2_smul_right (u w : ℂ) (a : ℝ) :
    dot2 u ((a : ℂ) * w) = a * dot2 u w := by
  simp [dot2, Complex.mul_re, Complex.mul_im]
  ring

lemma sqNorm2_nonneg (z : ℂ) : 0 ≤ sqNorm2 z := by
  unfold sqNorm2
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma sqNorm2_eq_zero_iff (z : ℂ) : sqNorm2 z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre_sq : z.re ^ 2 = 0 := by
      have him : 0 ≤ z.im ^ 2 := sq_nonneg z.im
      unfold sqNorm2 at h
      nlinarith
    have him_sq : z.im ^ 2 = 0 := by
      have hre : 0 ≤ z.re ^ 2 := sq_nonneg z.re
      unfold sqNorm2 at h
      nlinarith
    have hre : z.re = 0 := sq_eq_zero_iff.mp hre_sq
    have him : z.im = 0 := sq_eq_zero_iff.mp him_sq
    exact Complex.ext hre him
  · rintro rfl
    simp [sqNorm2]

lemma sqNorm2_add (u v : ℂ) :
    sqNorm2 (u + v) = sqNorm2 u + sqNorm2 v + 2 * dot2 u v := by
  simp [sqNorm2, dot2, Complex.add_re, Complex.add_im]
  ring

/-- The right angle rotation `i * v` has determinant equal to the dot product with `u`. -/
lemma det2_mul_I_right (u v : ℂ) :
    det2 u (v * Complex.I) = dot2 u v := by
  simp [det2, dot2, Complex.mul_re, Complex.mul_im]

lemma det2_self_mul_I (u : ℂ) :
    det2 u (u * Complex.I) = sqNorm2 u := by
  rw [det2_mul_I_right]
  simp [dot2, sqNorm2]
  ring

/-- The corner bisector normal of two unit directions `u₁` and `u₂`:
`i u₁ + i u₂`. -/
def cornerBisectorNormal (u₁ u₂ : ℂ) : ℂ :=
  u₁ * Complex.I + u₂ * Complex.I

lemma dot2_self (u : ℂ) : dot2 u u = sqNorm2 u := by
  simp [dot2, sqNorm2]
  ring

lemma det2_cornerBisectorNormal_left (u₁ u₂ : ℂ) :
    det2 u₁ (cornerBisectorNormal u₁ u₂) = sqNorm2 u₁ + dot2 u₁ u₂ := by
  simp [cornerBisectorNormal, det2_add_right, det2_mul_I_right, dot2_self]

lemma det2_cornerBisectorNormal_right (u₁ u₂ : ℂ) :
    det2 u₂ (cornerBisectorNormal u₁ u₂) = sqNorm2 u₂ + dot2 u₂ u₁ := by
  simp [cornerBisectorNormal, det2_add_right, det2_mul_I_right, dot2_self]
  ring

/-- For two unit directions that are not opposite, the bisector normal lies strictly on
the same side of both directions. -/
lemma det2_cornerBisectorNormal_left_pos {u₁ u₂ : ℂ}
    (h₁ : IsUnitVec u₁) (h₂ : IsUnitVec u₂) (hne : u₂ ≠ -u₁) :
    0 < det2 u₁ (cornerBisectorNormal u₁ u₂) := by
  rw [det2_cornerBisectorNormal_left]
  have hsum : sqNorm2 (u₁ + u₂) = 2 * (1 + dot2 u₁ u₂) := by
    rw [sqNorm2_add, h₁, h₂]
    ring
  have hnn : 0 ≤ sqNorm2 (u₁ + u₂) := sqNorm2_nonneg _
  have hle : 0 ≤ 1 + dot2 u₁ u₂ := by nlinarith
  rcases lt_or_eq_of_le hle with hgt | heq
  · have h₁' : sqNorm2 u₁ = 1 := by simpa [IsUnitVec] using h₁
    rw [h₁']
    exact hgt
  · exfalso
    have hzero : sqNorm2 (u₁ + u₂) = 0 := by
      rw [hsum]
      linarith
    have hsumzero : u₁ + u₂ = 0 := (sqNorm2_eq_zero_iff _).mp hzero
    have hneg : u₂ = -u₁ := by
      calc
        u₂ = (u₁ + u₂) - u₁ := by ring
        _ = -u₁ := by rw [hsumzero]; ring
    exact hne hneg

lemma det2_cornerBisectorNormal_right_pos {u₁ u₂ : ℂ}
    (h₁ : IsUnitVec u₁) (h₂ : IsUnitVec u₂) (hne : u₂ ≠ -u₁) :
    0 < det2 u₂ (cornerBisectorNormal u₁ u₂) := by
  rw [det2_cornerBisectorNormal_right]
  have h := det2_cornerBisectorNormal_left_pos h₂ h₁ (by
    intro h
    apply hne
    rw [h]
    ring)
  rwa [det2_cornerBisectorNormal_left] at h

/-- The affine map of a straight segment with a constant normal direction:
`z₀ + t * (z₁ - z₀) + s * w`. -/
def segmentCollarMap (z₀ z₁ w : ℂ) : ℝ × ℝ → ℂ :=
  fun p => z₀ + (p.1 : ℂ) * (z₁ - z₀) + (p.2 : ℂ) * w

lemma continuous_segmentCollarMap (z₀ z₁ w : ℂ) :
    Continuous (segmentCollarMap z₀ z₁ w) := by
  unfold segmentCollarMap
  fun_prop

/-- A straight segment collar with nonzero determinant is injective. -/
theorem segmentCollarMap_injective {z₀ z₁ w : ℂ}
    (hdet : det2 (z₁ - z₀) w ≠ 0) :
    Function.Injective (segmentCollarMap z₀ z₁ w) := by
  intro p q hpq
  let u : ℂ := z₁ - z₀
  have hu : u ≠ 0 := by
    intro hu0
    apply hdet
    simp [u, hu0, det2]
  have h : ((p.1 - q.1 : ℝ) : ℂ) * u + ((p.2 - q.2 : ℝ) : ℂ) * w = 0 := by
    have h' : z₀ + (p.1 : ℂ) * u + (p.2 : ℂ) * w =
        z₀ + (q.1 : ℂ) * u + (q.2 : ℂ) * w := by
      simpa [segmentCollarMap, u] using hpq
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    linear_combination h'
  have hdet' := congrArg (det2 u) h
  simp only [det2_add_right, det2_smul_right, det2_self, det2_zero_right,
    mul_zero, zero_add] at hdet'
  have hs_eq : p.2 = q.2 := by
    rcases mul_eq_zero.mp hdet' with h1 | h2
    · linarith
    · exact absurd h2 hdet
  have h2zero : p.2 - q.2 = 0 := by linarith
  have ht_prod : ((p.1 - q.1 : ℝ) : ℂ) * u = 0 := by
    have h' : ((p.1 - q.1 : ℝ) : ℂ) * u + ((0 : ℝ) : ℂ) * w = 0 := by
      simpa [u, h2zero] using h
    simpa using h'
  have ht_real : (p.1 - q.1 : ℝ) = 0 := by
    have hc : ((p.1 - q.1 : ℝ) : ℂ) = 0 := by
      rcases mul_eq_zero.mp ht_prod with h1 | h2
      · exact h1
      · exact absurd h2 hu
    have := congrArg Complex.re hc
    simpa using this
  have ht_eq : p.1 = q.1 := by linarith
  exact Prod.ext ht_eq hs_eq

/-- `w_B = i u₁ + i u₂` points strictly to the same side of both unit directions when
`u₂ ≠ -u₁`. -/
lemma cornerBisectorNormal_strict {u₁ u₂ : ℂ}
    (h₁ : IsUnitVec u₁) (h₂ : IsUnitVec u₂) (hne : u₂ ≠ -u₁) :
    0 < det2 u₁ (cornerBisectorNormal u₁ u₂) ∧
      0 < det2 u₂ (cornerBisectorNormal u₁ u₂) :=
  ⟨det2_cornerBisectorNormal_left_pos h₁ h₂ hne,
    det2_cornerBisectorNormal_right_pos h₁ h₂ hne⟩

/-- The two half-strips at a PL corner with the same normal direction `w` are disjoint
away from the corner line when `w` lies strictly on the same side of both segments. -/
theorem cornerCollar_halves_disjoint {A B C w : ℂ}
    (h₁ : 0 < det2 (B - A) w) (h₂ : 0 < det2 (C - B) w)
    {a b s s' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : B - (a : ℂ) * (B - A) + (s : ℂ) * w =
      B + (b : ℂ) * (C - B) + (s' : ℂ) * w) :
    a = 0 ∧ b = 0 ∧ s = s' := by
  have hu : -((a : ℂ) * (B - A)) + (s : ℂ) * w =
      (b : ℂ) * (C - B) + (s' : ℂ) * w := by
    linear_combination h
  have hdet := congrArg (fun z => det2 z w) hu
  simp only [det2_add_left, det2_smul_left, det2_neg_left, det2_self] at hdet
  have hah : a * det2 (B - A) w = 0 := by
    have hbterm : 0 ≤ b * det2 (C - B) w := mul_nonneg hb h₂.le
    nlinarith
  have hbh : b * det2 (C - B) w = 0 := by
    have haterm : 0 ≤ a * det2 (B - A) w := mul_nonneg ha h₁.le
    nlinarith
  have ha0 : a = 0 := (mul_eq_zero.mp hah).resolve_right (ne_of_gt h₁)
  have hb0 : b = 0 := (mul_eq_zero.mp hbh).resolve_right (ne_of_gt h₂)
  have hw : w ≠ 0 := by
    intro hw0
    rw [hw0] at h₁
    simp [det2] at h₁
  have hseq : (s : ℂ) * w = (s' : ℂ) * w := by
    have h' := h
    rw [ha0, hb0] at h'
    simpa using h'
  have hsc : (s : ℂ) = (s' : ℂ) := mul_right_cancel₀ hw hseq
  have hs : s = s' := Complex.ofReal_inj.mp hsc
  exact ⟨ha0, hb0, hs⟩

/-- Cramer's rule for two vectors in `ℂ`: the determinant coefficients reconstruct `q`. -/
lemma det2_cramer_identity (u w q : ℂ) :
    ((det2 q w : ℝ) : ℂ) * u + ((det2 u q : ℝ) : ℂ) * w =
      ((det2 u w : ℝ) : ℂ) * q := by
  apply Complex.ext <;>
    simp [det2, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- Explicit inverse of the straight segment collar map, given by Cramer's rule. -/
def segmentCollarInv (z₀ z₁ w : ℂ) (z : ℂ) : ℝ × ℝ :=
  (det2 (z - z₀) w / det2 (z₁ - z₀) w,
    det2 (z₁ - z₀) (z - z₀) / det2 (z₁ - z₀) w)

lemma segmentCollarMap_inv_of_det_ne_zero {z₀ z₁ w : ℂ}
    (hdet : det2 (z₁ - z₀) w ≠ 0) (z : ℂ) :
    segmentCollarMap z₀ z₁ w (segmentCollarInv z₀ z₁ w z) = z := by
  have hD : ((det2 (z₁ - z₀) w : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hdet
  have hc := det2_cramer_identity (z₁ - z₀) w (z - z₀)
  have hc' : ((det2 (z - z₀) w / det2 (z₁ - z₀) w : ℝ) : ℂ) * (z₁ - z₀) +
      ((det2 (z₁ - z₀) (z - z₀) / det2 (z₁ - z₀) w : ℝ) : ℂ) * w = z - z₀ := by
    rw [Complex.ofReal_div, Complex.ofReal_div]
    field_simp [hD]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hc
  unfold segmentCollarMap segmentCollarInv
  dsimp only
  rw [add_assoc, hc']
  ring

lemma segmentCollarInv_map_of_det_ne_zero {z₀ z₁ w : ℂ}
    (hdet : det2 (z₁ - z₀) w ≠ 0) (p : ℝ × ℝ) :
    segmentCollarInv z₀ z₁ w (segmentCollarMap z₀ z₁ w p) = p := by
  have hD : det2 (z₁ - z₀) w ≠ 0 := hdet
  have hp : segmentCollarMap z₀ z₁ w p - z₀ =
      (p.1 : ℂ) * (z₁ - z₀) + (p.2 : ℂ) * w := by
    simp [segmentCollarMap]
    ring
  unfold segmentCollarInv
  rw [hp]
  apply Prod.ext
  · rw [det2_add_left, det2_smul_left (p.1) (z₁ - z₀) w,
      det2_smul_left (p.2) w w, det2_self, mul_zero, add_zero]
    field_simp [hD]
  · rw [det2_add_right]
    have h1 : det2 (z₁ - z₀) ((p.1 : ℂ) * (z₁ - z₀)) =
        p.1 * det2 (z₁ - z₀) (z₁ - z₀) := by
      simpa using det2_smul_right (z₁ - z₀) (z₁ - z₀) p.1
    have h2 : det2 (z₁ - z₀) ((p.2 : ℂ) * w) =
        p.2 * det2 (z₁ - z₀) w := by
      simpa using det2_smul_right (z₁ - z₀) w p.2
    rw [h1, det2_self, mul_zero, zero_add, h2]
    field_simp [hD]

lemma continuous_det2_left (w : ℂ) : Continuous (fun z : ℂ => det2 z w) := by
  unfold det2
  fun_prop

lemma continuous_det2_right (u : ℂ) : Continuous (fun z : ℂ => det2 u z) := by
  unfold det2
  fun_prop

lemma continuous_segmentCollarInv (z₀ z₁ w : ℂ) :
    Continuous (segmentCollarInv z₀ z₁ w) := by
  unfold segmentCollarInv
  have h1 : Continuous (fun z : ℂ => det2 (z - z₀) w / det2 (z₁ - z₀) w) :=
    ((continuous_det2_left w).comp (continuous_id.sub continuous_const)).div_const _
  have h2 : Continuous (fun z : ℂ =>
      det2 (z₁ - z₀) (z - z₀) / det2 (z₁ - z₀) w) :=
    ((continuous_det2_right (z₁ - z₀)).comp (continuous_id.sub continuous_const)).div_const _
  exact h1.prodMk h2

/-- A straight segment collar with nonzero determinant is a homeomorphism onto `ℂ`. -/
noncomputable def segmentCollarHomeomorph (z₀ z₁ w : ℂ)
    (hdet : det2 (z₁ - z₀) w ≠ 0) : (ℝ × ℝ) ≃ₜ ℂ :=
  Homeomorph.mk
    { toFun := segmentCollarMap z₀ z₁ w
      invFun := segmentCollarInv z₀ z₁ w
      left_inv := segmentCollarInv_map_of_det_ne_zero hdet
      right_inv := segmentCollarMap_inv_of_det_ne_zero hdet }
    (continuous_segmentCollarMap z₀ z₁ w)
    (continuous_segmentCollarInv z₀ z₁ w)

lemma segmentCollarMap_isOpenEmbedding (z₀ z₁ w : ℂ)
    (hdet : det2 (z₁ - z₀) w ≠ 0) :
    Topology.IsOpenEmbedding (segmentCollarMap z₀ z₁ w) :=
  (segmentCollarHomeomorph z₀ z₁ w hdet).isOpenEmbedding


section CollarStripSeparation

/-- The compact core of a straight segment from `a` to `b`. -/
def segmentCore (a b : ℂ) : Set ℂ :=
  (fun t : ℝ => a + (t : ℂ) * (b - a)) '' Set.Icc (0 : ℝ) 1

lemma isCompact_segmentCore (a b : ℂ) : IsCompact (segmentCore a b) := by
  have hcont : Continuous (fun t : ℝ => a + (t : ℂ) * (b - a)) := by
    fun_prop
  exact isCompact_Icc.image hcont

/-- The closed strip of a straight segment collar with normal parameter in `[-δ, δ]`. -/
def segmentCollarStrip (a b w : ℂ) (δ : ℝ) : Set ℂ :=
  segmentCollarMap a b w '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-δ) δ)

/-- Disjoint compact segment cores have disjoint straight collar strips for all sufficiently
small uniform widths. -/
theorem exists_pos_segmentCollarStrip_disjoint {a b c d w₁ w₂ : ℂ}
    (hdisj : Disjoint (segmentCore a b) (segmentCore c d)) :
    ∃ δ : ℝ, 0 < δ ∧
      Disjoint (segmentCollarStrip a b w₁ δ) (segmentCollarStrip c d w₂ δ) := by
  obtain ⟨r, hrpos, hr⟩ := Metric.exists_pos_forall_lt_edist
    (isCompact_segmentCore a b) (isCompact_segmentCore c d).isClosed hdisj
  let R : ℝ := (r : ℝ)
  have hRpos : 0 < R := NNReal.coe_pos.mpr hrpos
  let M : ℝ := max ‖w₁‖ ‖w₂‖ + 1
  have hMpos : 0 < M := by
    have h1 : 0 ≤ max ‖w₁‖ ‖w₂‖ :=
      le_trans (norm_nonneg w₁) (le_max_left _ _)
    dsimp [M]
    linarith
  have hw₁M : ‖w₁‖ ≤ M := by
    have h1 : ‖w₁‖ ≤ max ‖w₁‖ ‖w₂‖ := le_max_left _ _
    dsimp [M]
    linarith
  have hw₂M : ‖w₂‖ ≤ M := by
    have h1 : ‖w₂‖ ≤ max ‖w₁‖ ‖w₂‖ := le_max_right _ _
    dsimp [M]
    linarith
  let δ : ℝ := R / (4 * M)
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have h2δM : 2 * δ * M = R / 2 := by
    dsimp [δ]
    field_simp [ne_of_gt hMpos]
    ring
  refine ⟨δ, hδpos, ?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  let x : ℂ := a + (p.1 : ℂ) * (b - a)
  let y : ℂ := c + (q.1 : ℂ) * (d - c)
  have hxK : x ∈ segmentCore a b := ⟨p.1, hp.1, rfl⟩
  have hyL : y ∈ segmentCore c d := ⟨q.1, hq.1, rfl⟩
  have hdist_xy : R < dist x y := by
    have h' := hr x hxK y hyL
    rw [edist_dist] at h'
    have h'' : ENNReal.ofReal R < ENNReal.ofReal (dist x y) := by
      simpa [R] using h'
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hRpos.le).mp h''
  have hmap1 : segmentCollarMap a b w₁ p = x + (p.2 : ℂ) * w₁ := by
    simp [segmentCollarMap, x]
  have hmap2 : segmentCollarMap c d w₂ q = y + (q.2 : ℂ) * w₂ := by
    simp [segmentCollarMap, y]
  have hp2abs : |p.2| ≤ δ := by
    rcases hp.2 with ⟨hp2a, hp2b⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hq2abs : |q.2| ≤ δ := by
    rcases hq.2 with ⟨hq2a, hq2b⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdist1 : dist (segmentCollarMap a b w₁ p) x ≤ δ * M := by
    rw [dist_eq_norm, hmap1]
    have hdiff : x + (p.2 : ℂ) * w₁ - x = (p.2 : ℂ) * w₁ := by ring
    rw [hdiff, norm_mul, Complex.norm_real]
    have h1 : |p.2| * ‖w₁‖ ≤ δ * M := by
      nlinarith [abs_nonneg p.2, norm_nonneg w₁, hp2abs, hw₁M]
    exact h1
  have hdist2 : dist (segmentCollarMap c d w₂ q) y ≤ δ * M := by
    rw [dist_eq_norm, hmap2]
    have hdiff : y + (q.2 : ℂ) * w₂ - y = (q.2 : ℂ) * w₂ := by ring
    rw [hdiff, norm_mul, Complex.norm_real]
    have h1 : |q.2| * ‖w₂‖ ≤ δ * M := by
      nlinarith [abs_nonneg q.2, norm_nonneg w₂, hq2abs, hw₂M]
    exact h1
  have hdist_eq : dist (segmentCollarMap a b w₁ p)
      (segmentCollarMap c d w₂ q) = 0 := by
    rw [hqp, dist_self]
  have hsep : dist x y ≤ 2 * δ * M := by
    have htri1 : dist x y ≤ dist x (segmentCollarMap a b w₁ p) +
        dist (segmentCollarMap a b w₁ p) y := dist_triangle _ _ _
    have htri2 : dist (segmentCollarMap a b w₁ p) y ≤
        dist (segmentCollarMap a b w₁ p) (segmentCollarMap c d w₂ q) +
          dist (segmentCollarMap c d w₂ q) y := dist_triangle _ _ _
    have hdistx1 : dist x (segmentCollarMap a b w₁ p) ≤ δ * M := by
      simpa [dist_comm] using hdist1
    nlinarith [hdistx1, hdist2, htri1, htri2, hdist_eq]
  nlinarith [hdist_xy, hsep, h2δM, hRpos]


/-- Two consecutive straight collar strips with the same normal direction meet only along
the corner line: if a point of the first strip equals a point of the second, then the
first parameter is `1`, the second is `0`, and the normal parameters agree. -/
theorem twoSegmentCollarMap_eq_of_mem_Icc {A B C w : ℂ}
    (h1 : 0 < det2 (B - A) w) (h2 : 0 < det2 (C - B) w)
    {t₁ t₂ s₁ s₂ : ℝ}
    (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂)
    (h : segmentCollarMap A B w (t₁, s₁) = segmentCollarMap B C w (t₂, s₂)) :
    t₁ = 1 ∧ t₂ = 0 ∧ s₁ = s₂ := by
  have hA' : A + (t₁ : ℂ) * (B - A) =
      B - ((1 - t₁ : ℝ) : ℂ) * (B - A) := by
    push_cast
    ring
  have h' : B - ((1 - t₁ : ℝ) : ℂ) * (B - A) + (s₁ : ℂ) * w =
      B + (t₂ : ℂ) * (C - B) + (s₂ : ℂ) * w := by
    have hh := h
    simp only [segmentCollarMap] at hh
    rw [hA'] at hh
    exact hh
  rcases cornerCollar_halves_disjoint h1 h2
      (a := 1 - t₁) (b := t₂) (s := s₁) (s' := s₂)
      (by linarith) ht₂0 h' with ⟨ha0, hb0, hs⟩
  exact ⟨by linarith, hb0, hs⟩

end CollarStripSeparation

end RiemannSurface
