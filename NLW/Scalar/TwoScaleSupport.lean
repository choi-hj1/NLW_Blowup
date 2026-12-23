module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Joint support of the two compactified frequency scales

The compact coordinates for `k` and `l = k / N` satisfy a cross bound. Smooth
products separated from the two endpoint faces therefore evaluate to zero
for large `N`. A countable family of such tests detects the entire
complement of the two faces in a limiting measure.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- The joint compact coordinates of the two finite magnitudes `k` and `k / N`.
The endpoint at infinity in either coordinate is represented by one. -/
@[expose] noncomputable def twoScaleCoordinates (k N : ℝ) : ℝ × ℝ :=
  (k / (1 + k), (k / N) / (1 + k / N))

/-- The second compact coordinate times the distance of the first coordinate
to one is bounded by the reciprocal scale. -/
theorem two_scale_cross_bound {k N : ℝ} (hk : 0 ≤ k) (hN : 0 < N) :
    (1 - (twoScaleCoordinates k N).1) * (twoScaleCoordinates k N).2 ≤ 1 / N := by
  have hk' : 0 < 1 + k := add_pos_of_pos_of_nonneg zero_lt_one hk
  have hl' : 0 < 1 + k / N := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hk hN.le)
  have hsum : 0 < N + k := add_pos_of_pos_of_nonneg hN hk
  have hgap : 1 - k / (1 + k) = 1 / (1 + k) := by
    field_simp
    ring
  have hsecond : (k / N) / (1 + k / N) = k / (N + k) := by
    field_simp
  change (1 - k / (1 + k)) * ((k / N) / (1 + k / N)) ≤ 1 / N
  rw [hgap, hsecond]
  calc
    _ = (k / (1 + k)) / (N + k) := by ring
    _ ≤ 1 / (N + k) := div_le_div_of_nonneg_right
      ((div_le_one hk').2 (le_add_of_nonneg_left zero_le_one)) hsum.le
    _ ≤ 1 / N := div_le_div_of_nonneg_left zero_le_one hN (le_add_of_nonneg_right hk)

/-- A product separated by positive margins from the two endpoint faces
evaluates to zero once the scale exceeds the reciprocal product of the margins. -/
theorem two_scale_product_eq_zero {k N a b : ℝ} {f g : ℝ → ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (hb : 0 < b) (hN : 1 / (a * b) ≤ N)
    (hf : ∀ u, 1 - u ≤ a → f u = 0) (hg : ∀ v, v ≤ b → g v = 0) :
    f (twoScaleCoordinates k N).1 * g (twoScaleCoordinates k N).2 = 0 := by
  have hab := mul_pos ha hb
  have hpos : 0 < N := (div_pos zero_lt_one hab).trans_le hN
  have hsmall : 1 / N ≤ a * b := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact (div_le_iff₀ hab).1 hN
  by_cases hu : 1 - (twoScaleCoordinates k N).1 ≤ a
  · rw [hf _ hu, zero_mul]
  by_cases hv : (twoScaleCoordinates k N).2 ≤ b
  · rw [hg _ hv, mul_zero]
  exact False.elim ((not_lt_of_ge ((two_scale_cross_bound hk hpos).trans hsmall))
    (mul_lt_mul_of_pos_of_nonneg (lt_of_not_ge hu).le (lt_of_not_ge hv)
      ha (hb.trans (lt_of_not_ge hv)).le))

/-- Uniform divergence on the evaluated domains gives eventual exact zero
at every evaluated point, for any two cutoffs with positive margins. -/
theorem eventually_two_scale_product_eq_zero {ι : Type*} {F : Filter ι}
    {S : ι → Type*} {k N : ∀ i, S i → ℝ} {a b : ℝ} {f g : ℝ → ℝ}
    (hk : ∀ i x, 0 ≤ k i x)
    (hN : ∀ R : ℝ, ∀ᶠ i in F, ∀ x, R ≤ N i x)
    (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ u, 1 - u ≤ a → f u = 0) (hg : ∀ v, v ≤ b → g v = 0) :
    ∀ᶠ i in F, ∀ x, f (twoScaleCoordinates (k i x) (N i x)).1 *
      g (twoScaleCoordinates (k i x) (N i x)).2 = 0 :=
  (hN (1 / (a * b))).mono fun i hi x ↦ two_scale_product_eq_zero (hk i x) ha hb (hi x) hf hg

/-- A countable family of nonnegative smooth tests a positive distance
from each endpoint face. Both margins are `1 / (n + 1)`. -/
@[expose] noncomputable def twoScaleCutoffProduct (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (1 - p.1 - 1 / ((n : ℝ) + 1)) *
    Real.smoothTransition (p.2 - 1 / ((n : ℝ) + 1))

/-- The cutoff products are smooth in the ambient compact coordinates. -/
theorem contDiff_twoScaleCutoffProduct (n : ℕ) :
    ContDiff ℝ ∞ (twoScaleCutoffProduct n) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_fst).sub contDiff_const)).mul
  (Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const))

private theorem twoScaleCutoffProduct_nonneg (n : ℕ) (p : ℝ × ℝ) :
    0 ≤ twoScaleCutoffProduct n p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem twoScaleCutoffProduct_le_one (n : ℕ) (p : ℝ × ℝ) :
    twoScaleCutoffProduct n p ≤ 1 := by
  unfold twoScaleCutoffProduct
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans (by rw [one_mul]; exact Real.smoothTransition.le_one _)

/-- Each cutoff product has closed support inside the region separated
from both endpoint faces by its positive margins. -/
theorem tsupport_twoScaleCutoffProduct_subset (n : ℕ) :
    tsupport (twoScaleCutoffProduct n) ⊆
      {p | 1 / ((n : ℝ) + 1) ≤ 1 - p.1 ∧ 1 / ((n : ℝ) + 1) ≤ p.2} := by
  apply closure_minimal
  · intro p hp
    change twoScaleCutoffProduct n p ≠ 0 at hp
    constructor
    · by_contra! h
      exact hp (by rw [twoScaleCutoffProduct, Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr h.le), zero_mul])
    · by_contra! h
      exact hp (by rw [twoScaleCutoffProduct, Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr h.le), mul_zero])
  · exact (isClosed_le continuous_const (continuous_const.sub continuous_fst)).inter
      (isClosed_le continuous_const continuous_snd)

/-- The family detects every point with first coordinate below one and
second coordinate above zero. -/
theorem exists_twoScaleCutoffProduct_pos {p : ℝ × ℝ} (hu : p.1 < 1) (hv : 0 < p.2) :
    ∃ n, 0 < twoScaleCutoffProduct n p := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hu) hv)
  exact ⟨n, mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr (hn.trans_le (min_le_left _ _))))
    (Real.smoothTransition.pos_of_pos (sub_pos.mpr (hn.trans_le (min_le_right _ _))))⟩

/-- Every member of the countable family eventually evaluates to the zero
symbol under uniform divergence of the scale. -/
theorem eventually_twoScaleCutoffProduct_eq_zero {ι : Type*} {F : Filter ι}
    {S : ι → Type*} {k N : ∀ i, S i → ℝ} (hk : ∀ i x, 0 ≤ k i x)
    (hN : ∀ R : ℝ, ∀ᶠ i in F, ∀ x, R ≤ N i x) (n : ℕ) :
    ∀ᶠ i in F, ∀ x, twoScaleCutoffProduct n (twoScaleCoordinates (k i x) (N i x)) = 0 := by
  let a : ℝ := 1 / ((n : ℝ) + 1)
  have ha : 0 < a := div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  exact eventually_two_scale_product_eq_zero hk hN ha ha
    (f := fun u ↦ Real.smoothTransition (1 - u - a))
    (g := fun v ↦ Real.smoothTransition (v - a))
    (fun _ hu ↦ Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu))
    (fun _ hv ↦ Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hv))

/-- A finite measure on the compact coordinates is concentrated on the
two endpoint faces if its integrals against the countable cutoff family vanish. -/
theorem ae_two_scale_faces_of_integral_cutoffs_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {q : X → ℝ × ℝ} (hq : Measurable q)
    (hbox : ∀ᵐ x ∂μ, q x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hzero : ∀ n, (∫ x, twoScaleCutoffProduct n (q x) ∂μ) = 0) :
    ∀ᵐ x ∂μ, (q x).2 = 0 ∨ (q x).1 = 1 := by
  have hae (n : ℕ) : ∀ᵐ x ∂μ, twoScaleCutoffProduct n (q x) = 0 := by
    have hm : Measurable (fun x ↦ twoScaleCutoffProduct n (q x)) :=
      (contDiff_twoScaleCutoffProduct n).continuous.measurable.comp hq
    have hi := Integrable.of_bound (μ := μ) hm.aestronglyMeasurable (1 : ℝ)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (twoScaleCutoffProduct_nonneg n (q x))]
        exact twoScaleCutoffProduct_le_one n (q x))
    exact (integral_eq_zero_iff_of_nonneg (fun x ↦ twoScaleCutoffProduct_nonneg n (q x)) hi).1
      (hzero n)
  filter_upwards [ae_all_iff.2 hae, hbox] with x hx hb
  by_contra! h
  obtain ⟨n, hn⟩ := exists_twoScaleCutoffProduct_pos (lt_of_le_of_ne hb.1.2 h.2)
    (lt_of_le_of_ne hb.2.1 h.1.symm)
  exact hn.ne' (hx n)

/-- A limiting finite measure is concentrated on the two endpoint faces.
The pairings act on evaluated symbols on the domains `S i`. Their only
algebraic requirement is to send the zero symbol to zero. The factor `w`
can carry other symbol factors, such as a bounded-frequency cutoff. -/
theorem ae_two_scale_faces_of_tendsto_pairings {ι X : Type*} {F : Filter ι} [NeBot F]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {q : X → ℝ × ℝ}
    {S : ι → Type*} {k N : ∀ i, S i → ℝ} (w : ∀ i, S i → ℝ)
    (P : ∀ i, (S i → ℝ) → ℝ) (hP : ∀ i, P i 0 = 0)
    (hk : ∀ i x, 0 ≤ k i x) (hN : ∀ R : ℝ, ∀ᶠ i in F, ∀ x, R ≤ N i x)
    (hq : Measurable q) (hbox : ∀ᵐ x ∂μ, q x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hlim : ∀ n, Tendsto
      (fun i ↦ P i (fun x ↦ w i x * twoScaleCutoffProduct n (twoScaleCoordinates (k i x) (N i x))))
      F (𝓝 (∫ x, twoScaleCutoffProduct n (q x) ∂μ))) :
    ∀ᵐ x ∂μ, (q x).2 = 0 ∨ (q x).1 = 1 := by
  apply ae_two_scale_faces_of_integral_cutoffs_eq_zero hq hbox
  intro n
  refine tendsto_nhds_unique_of_eventuallyEq (hlim n) tendsto_const_nhds
    ((eventually_twoScaleCutoffProduct_eq_zero hk hN n).mono ?_)
  intro i hi
  have hsymbol :
      (fun x ↦ w i x * twoScaleCutoffProduct n (twoScaleCoordinates (k i x) (N i x))) = 0 := by
    funext x
    change w i x * twoScaleCutoffProduct n (twoScaleCoordinates (k i x) (N i x)) = 0
    rw [hi x, mul_zero]
  change P i (fun x ↦ w i x * twoScaleCutoffProduct n (twoScaleCoordinates (k i x) (N i x))) = 0
  rw [hsymbol, hP]

end NLW
