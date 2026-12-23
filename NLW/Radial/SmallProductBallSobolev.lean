module

public import NLW.Radial.SmallProductBallFields
public import NLW.Radial.SmallProductPeriod
import NLW.Radial.SmallProductTonelli
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local Sobolev bound in a chart of the ball

Proposition 5.8, (5.43). For a field of period one in the two torus variables, the derivatives of
order at most `n` at a point of a chart have square at most a constant times the square integral,
over the unit cell of the torus and a larger ball of the chart, of the derivatives of order at most
`n + 5`. One derivative in each of the five directions is spent. This is enough for the count of the
product estimate when `m ≥ 10`.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The square of the derivatives of order at most `n` at a point of a chart. -/
@[expose] noncomputable def smallJetSq {T : Type*} [Fintype T] (t : T → ℝ × ℝ) (n : ℕ) (u : Ball)
    (z : Cell) : ℝ≥0∞ := ENNReal.ofReal (smallJet (smallPoint z) (smallBallField t) n u ^ 2)

/-- The two coordinate directions of the torus. -/
@[expose] def smallCoordinates (i : Fin 2) : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)

section Step

variable {T : Type*} [Fintype T] (t : T → ℝ × ℝ)

theorem continuous_smallJet (n : ℕ) (u : Ball) :
    Continuous fun z => smallJet (smallPoint z) (smallBallField t) n u := by
  induction n generalizing u with
  | zero => exact (joinedSmoothAlgebra_contDiff u).continuous.abs
  | succ n ih =>
    exact (joinedSmoothAlgebra_contDiff u).continuous.abs.add
      (continuous_finsetSum _ fun i _ => ih _)

theorem measurable_smallJetSq (n : ℕ) (u : Ball) : Measurable (smallJetSq t n u) :=
  (ENNReal.continuous_ofReal.comp ((continuous_smallJet t n u).pow 2)).measurable

theorem smallJetSq_mono {n k : ℕ} (h : n ≤ k) (u : Ball) (z : Cell) :
    smallJetSq t n u z ≤ smallJetSq t k u z :=
  ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) (smallJet_mono _ _ h u) 2)

private theorem jetSq_field_le (n : ℕ) (i : T ⊕ Fin 3) (u : Ball) (z : Cell) :
    smallJetSq t n (smallBallField t i u) z ≤ smallJetSq t (n + 1) u z :=
  ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _)
    (smallJet_field_le _ _ n i u) 2)

/-- The direction of a field of a chart. -/
private noncomputable def fieldDirection : T ⊕ Fin 3 → Cell :=
  Sum.elim (fun i => (t i, 0)) fun l => (0, smallAxis l)

omit [Fintype T] in
private theorem field_apply (i : T ⊕ Fin 3) (u : Ball) (z : Cell) :
    (smallBallField t i u : Cell → ℝ) z = fderiv ℝ (u : Cell → ℝ) z (fieldDirection t i) := by
  rcases i with i | l
  · exact smallTorusField_apply _ u z
  · exact smallSpaceField_apply _ u z

private theorem enorm_rpow_two (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|x| ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
    Real.norm_eq_abs]

private theorem value_step (i : T ⊕ Fin 3) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (u : Ball) (z : Cell) :
    smallJetSq t 0 u z ≤
      4 * ∫⁻ s in Icc (0 : ℝ) 1, smallJetSq t 1 u (z + (l * s) • fieldDirection t i) := by
  have hu := joinedSmoothAlgebra_contDiff u
  let g : ℝ → ℝ := fun s => (u : Cell → ℝ) (z + (l * s) • fieldDirection t i)
  have hcurve : ContDiff ℝ ∞ fun s : ℝ => z + (l * s) • fieldDirection t i :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have hg : ContDiff ℝ 1 g := (hu.comp hcurve).of_le (by simp)
  have hd (s : ℝ) : deriv g s =
      l * (smallBallField t i u : Cell → ℝ) (z + (l * s) • fieldDirection t i) := by
    have h₁ : HasDerivAt (fun s : ℝ => z + (l * s) • fieldDirection t i)
        (l • fieldDirection t i) s := by
      have h := (((hasDerivAt_id' s).const_mul l).smul_const (fieldDirection t i)).const_add z
      rwa [mul_one] at h
    have h₂ := ((hu.differentiable (by simp)) (z + (l * s) • fieldDirection t i)).hasFDerivAt
    refine (h₂.comp_hasDerivAt s h₁).deriv.trans ?_
    rw [map_smul, field_apply, smul_eq_mul]
  have h := enorm_sq_le_unit_interval hg (a := 0) (t := 0) ⟨le_rfl, by norm_num⟩
  rw [zero_add] at h
  have h₀ : g 0 = (u : Cell → ℝ) z := by
    change (u : Cell → ℝ) (z + (l * 0) • _) = _
    rw [mul_zero, zero_smul, add_zero]
  rw [h₀, enorm_rpow_two] at h
  refine h.trans ?_
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun s => ?_
  rw [two_mul]
  refine add_le_add ?_ ?_
  · rw [enorm_rpow_two]
    exact smallJetSq_mono t zero_le_one u _
  · rw [enorm_rpow_two, hd]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (jetSq_field_le t 0 i u (z + (l * s) • fieldDirection t i))
    rw [abs_mul, abs_of_nonneg hl.1]
    exact pow_le_pow_left₀ (mul_nonneg hl.1 (abs_nonneg _))
      (mul_le_of_le_one_left (abs_nonneg _) hl.2) 2

private theorem jetSq_succ_le (n : ℕ) (u : Ball) (z : Cell) : smallJetSq t (n + 1) u z ≤
    (1 + Fintype.card (T ⊕ Fin 3)) *
      (smallJetSq t 0 u z + ∑ i, smallJetSq t n (smallBallField t i u) z) := by
  let a : Option (T ⊕ Fin 3) → ℝ := fun o => o.elim (smallPoint z u)
    fun i => smallJet (smallPoint z) (smallBallField t) n (smallBallField t i u)
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  rw [Fintype.sum_option, Fintype.sum_option, card_univ, Fintype.card_option] at h
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_add (sq_nonneg _)
    (sum_nonneg fun i _ => sq_nonneg _), ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
    ENNReal.ofReal_natCast]
  push_cast
  rw [add_comm (_ : ℝ≥0∞) 1]
  rfl

/-- One derivative is spent for one direction. -/
private theorem exists_jet_step (n : ℕ) : ∃ C : ℝ≥0, ∀ (i : T ⊕ Fin 3) {l : ℝ}
    (_ : l ∈ Icc (0 : ℝ) 1) (u : Ball) (z : Cell), smallJetSq t n u z ≤
      C * ∫⁻ s in Icc (0 : ℝ) 1, smallJetSq t (n + 1) u (z + (l * s) • fieldDirection t i) := by
  induction n with
  | zero => exact ⟨4, fun i l hl u z => value_step t i hl u z⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(1 + Fintype.card (T ⊕ Fin 3)) * (4 + Fintype.card (T ⊕ Fin 3) * C),
      fun i l hl u z => ?_⟩
    set I := ∫⁻ s in Icc (0 : ℝ) 1, smallJetSq t (n + 1 + 1) u (z + (l * s) • fieldDirection t i)
      with hI
    have h₁ : smallJetSq t 0 u z ≤ 4 * I := (value_step t i hl u z).trans
      (mul_le_mul_right (lintegral_mono fun s => smallJetSq_mono t (by omega) u _) _)
    have h₂ (j : T ⊕ Fin 3) : smallJetSq t n (smallBallField t j u) z ≤ C * I :=
      (hC i hl _ z).trans (mul_le_mul_right (lintegral_mono fun s =>
        jetSq_field_le t (n + 1) j u _) _)
    refine (jetSq_succ_le t n u z).trans ?_
    refine (mul_le_mul_right (add_le_add h₁ (sum_le_sum fun j _ => h₂ j)) _).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    push_cast
    ring

end Step

section Volume

private noncomputable def coordinates : Space ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))

private theorem coordinates_apply (p : Space) : coordinates p = (p 0, (p 1, p 2)) := rfl

private theorem measurePreserving_coordinates : MeasurePreserving coordinates volume volume := by
  refine ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)).comp ?_
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

/-- The integral over the three axis directions is an integral over a ball. -/
private theorem lintegral_axes_le {H : Space → ℝ≥0∞} (hH : Measurable H) (w : Space) {l : ℝ}
    (hl : 0 < l) {s₂ : ℝ} (hw : ‖w‖ + 3 * l ≤ s₂) :
    ∫⁻ a in Icc (0 : ℝ) 1, ∫⁻ b in Icc (0 : ℝ) 1, ∫⁻ c in Icc (0 : ℝ) 1,
      H (w + (l * a) • smallAxis 0 + (l * b) • smallAxis 1 + (l * c) • smallAxis 2) ≤
      ENNReal.ofReal (l ^ 3)⁻¹ * ∫⁻ x in closedBall (0 : Space) s₂, H x := by
  let H' : Space → ℝ≥0∞ := (closedBall (0 : Space) s₂).indicator H
  have hH' : Measurable H' := hH.indicator isClosed_closedBall.measurableSet
  let G : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    H' (w + (l * q.1) • smallAxis 0 + (l * q.2.1) • smallAxis 1 + (l * q.2.2) • smallAxis 2)
  have hG : Measurable G := hH'.comp (Continuous.measurable (by fun_prop))
  have hmem {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
      w + (l * a) • smallAxis 0 + (l * b) • smallAxis 1 + (l * c) • smallAxis 2 ∈
        closedBall (0 : Space) s₂ := by
    have hv {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : Fin 3) : ‖(l * x) • smallAxis j‖ ≤ l := by
      rw [norm_smul, norm_smallAxis, mul_one, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hl.le hx.1)]
      exact mul_le_of_le_one_right hl.le hx.2
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl (hv ha 0))) (hv hb 1))) (hv hc 2)).trans ?_)
    linarith
  calc
    _ ≤ ∫⁻ a, ∫⁻ b, ∫⁻ c, G (a, (b, c)) := by
      refine (setLIntegral_mono' measurableSet_Icc fun a ha => ?_).trans
        (setLIntegral_le_lintegral _ _)
      refine (setLIntegral_mono' measurableSet_Icc fun b hb => ?_).trans
        (setLIntegral_le_lintegral _ _)
      refine (setLIntegral_mono' measurableSet_Icc fun c hc => ?_).trans
        (setLIntegral_le_lintegral _ _)
      exact (indicator_of_mem (hmem ha hb hc) H).ge
    _ = ∫⁻ q, G q := by
      have h₁ : Measurable fun q : ℝ × ℝ × ℝ => G q := hG
      rw [Measure.volume_eq_prod, lintegral_prod _ hG.aemeasurable]
      refine lintegral_congr fun a => ?_
      have h₂ : Measurable fun q : ℝ × ℝ => G (a, q) := hG.comp measurable_prodMk_left
      rw [Measure.volume_eq_prod, lintegral_prod _ h₂.aemeasurable]
    _ = ∫⁻ x : Space, G (coordinates x) := (measurePreserving_coordinates.lintegral_comp hG).symm
    _ = ∫⁻ x : Space, H' (w + l • x) := by
      refine lintegral_congr fun x => ?_
      change H' (w + (l * x 0) • smallAxis 0 + (l * x 1) • smallAxis 1 + (l * x 2) • smallAxis 2) = _
      refine congrArg H' ?_
      have hx : x = x 0 • smallAxis 0 + x 1 • smallAxis 1 + x 2 • smallAxis 2 := by
        conv_lhs => rw [← smallAxis_expansion x, Fin.sum_univ_three]
        simp [smallAxis, PiLp.inner_apply]
      conv_rhs => rw [hx]
      simp only [smul_add, smul_smul, add_assoc]
    _ = ENNReal.ofReal (l ^ 3)⁻¹ * ∫⁻ x, H' x := by
      have h₁ : ∫⁻ x : Space, H' (w + l • x) =
          ∫⁻ x, H' (w + x) ∂(Measure.map (l • ·) (volume : Measure Space)) :=
        (lintegral_map (hH'.comp (measurable_const_add w)) (measurable_const_smul l)).symm
      rw [h₁, Measure.map_addHaar_smul _ hl.ne', lintegral_smul_measure,
        lintegral_add_left_eq_self, finrank_euclideanSpace, Fintype.card_fin,
        abs_of_pos (by positivity), smul_eq_mul]
    _ = _ := by rw [lintegral_indicator isClosed_closedBall.measurableSet]

end Volume

/-- The fields on a chart of the ball of period one in the torus variables. -/
@[expose] def smallBallPeriodic : Subalgebra ℝ Ball where
  carrier := {u | ∀ i z, (u : Cell → ℝ) (z + (smallCoordinates i, 0)) = (u : Cell → ℝ) z}
  mul_mem' {u v} hu hv i z := by
    change (u : Cell → ℝ) _ * (v : Cell → ℝ) _ = (u : Cell → ℝ) _ * (v : Cell → ℝ) _
    rw [hu i z, hv i z]
  add_mem' {u v} hu hv i z := by
    change (u : Cell → ℝ) _ + (v : Cell → ℝ) _ = (u : Cell → ℝ) _ + (v : Cell → ℝ) _
    rw [hu i z, hv i z]
  algebraMap_mem' c i z := rfl

theorem constant_mem_smallBallPeriodic {u : Ball} (hu : u ∈ smallBallPeriodic) (v : Cell) :
    joinedAffineDerivation v 0 u ∈ smallBallPeriodic := fun i z => by
  have h : (fun y => (u : Cell → ℝ) (y + (smallCoordinates i, 0))) = (u : Cell → ℝ) := funext (hu i)
  change fderiv ℝ (u : Cell → ℝ) (z + (smallCoordinates i, 0)) (v + 0) =
    fderiv ℝ (u : Cell → ℝ) z (v + 0)
  rw [← fderiv_comp_add_right, h]

theorem smallBallField_mem_smallBallPeriodic {T : Type*} (t : T → ℝ × ℝ) (i : T ⊕ Fin 3) {u : Ball}
    (hu : u ∈ smallBallPeriodic) : smallBallField t i u ∈ smallBallPeriodic := by
  rcases i with i | l
  · exact constant_mem_smallBallPeriodic hu _
  · exact constant_mem_smallBallPeriodic hu _

theorem smallJetSq_periodic {T : Type*} [Fintype T] (t : T → ℝ × ℝ) (n : ℕ) {u : Ball}
    (hu : u ∈ smallBallPeriodic) (i : Fin 2) (z : Cell) :
    smallJetSq t n u (z + (smallCoordinates i, 0)) = smallJetSq t n u z := by
  refine congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2)) ?_
  induction n generalizing u with
  | zero => exact congrArg abs (hu i z)
  | succ n ih =>
    refine congrArg₂ (· + ·) (congrArg abs (hu i z)) (sum_congr rfl fun j _ => ?_)
    exact ih (smallBallField_mem_smallBallPeriodic t j hu)

/-- The local Sobolev bound in a chart of the ball, for fields of period one in the
torus variables. The constant depends on the order and on the two radii. -/
theorem exists_smallJetSq_le_lintegral (n : ℕ) {s₁ s₂ : ℝ} (h : s₁ < s₂) : ∃ C : ℝ≥0,
    ∀ u ∈ smallBallPeriodic, ∀ (θ : ℝ × ℝ) (w : Space), ‖w‖ ≤ s₁ →
      smallJetSq smallCoordinates n u (θ, w) ≤ C * ∫⁻ x in closedBall (0 : Space) s₂,
        ∫⁻ q, smallJetSq smallCoordinates (n + 5) u (q, x) ∂smallTorusMeasure := by
  choose C hC using fun k => exists_jet_step smallCoordinates k
  set l := min 1 ((s₂ - s₁) / 3) with hl
  have hl₀ : 0 < l := lt_min one_pos (by linarith)
  have hl₁ : l ∈ Icc (0 : ℝ) 1 := ⟨hl₀.le, min_le_left _ _⟩
  have hl₂ : 3 * l ≤ s₂ - s₁ := by linarith [min_le_right (1 : ℝ) ((s₂ - s₁) / 3)]
  refine ⟨C n * C (n + 1) * C (n + 2) * (C (n + 3) * C (n + 4)) * Real.toNNReal (l ^ 3)⁻¹,
    fun u hu θ w hw => ?_⟩
  let J (k : ℕ) (z : Cell) : ℝ≥0∞ := smallJetSq smallCoordinates k u z
  have hJm (k : ℕ) : Measurable (J k) := measurable_smallJetSq _ k u
  let H (x : Space) : ℝ≥0∞ := ∫⁻ q, J (n + 5) (q, x) ∂smallTorusMeasure
  have hH : Measurable H := (hJm _).lintegral_prod_left'
  -- the torus variables
  have htorus (x : Space) (θ : ℝ × ℝ) : J (n + 3) (θ, x) ≤ C (n + 3) * C (n + 4) * H x := by
    have h₁ := hC (n + 3) (Sum.inl 0) (l := 1) ⟨zero_le_one, le_rfl⟩ u (θ, x)
    have h₂ (z : Cell) := hC (n + 4) (Sum.inl 1) (l := 1) ⟨zero_le_one, le_rfl⟩ u z
    have hφ : Measurable fun q : ℝ × ℝ => J (n + 5) (q, x) := (hJm _).comp measurable_prodMk_right
    calc
      _ ≤ C (n + 3) * ∫⁻ a in Icc (0 : ℝ) 1, C (n + 4) * ∫⁻ b in Icc (0 : ℝ) 1,
          J (n + 5) ((a, b) + θ, x) := by
        refine h₁.trans (mul_le_mul_right (lintegral_mono fun a => (h₂ _).trans (le_of_eq ?_)) _)
        refine congrArg _ (lintegral_congr fun b => congrArg (J (n + 5)) ?_)
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change θ.1 + 1 * a * 1 + 1 * b * 0 = a + θ.1
          ring
        · change θ.2 + 1 * a * 0 + 1 * b * 1 = b + θ.2
          ring
        · change x + (1 * a) • (0 : Space) + (1 * b) • (0 : Space) = x
          rw [smul_zero, smul_zero, add_zero, add_zero]
      _ = C (n + 3) * C (n + 4) * ∫⁻ q, J (n + 5) (q + θ, x) ∂smallTorusMeasure := by
        have hm : Measurable fun q : ℝ × ℝ => J (n + 5) (q + θ, x) :=
          hφ.comp (measurable_id.add_const θ)
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, smallTorusMeasure,
          lintegral_prod _ hm.aemeasurable, mul_assoc]
      _ = _ := by
        refine congrArg _ (lintegral_smallTorusMeasure_add hφ (fun r s => ?_) (fun r s => ?_) θ)
        · have h := smallJetSq_periodic smallCoordinates (n + 5) hu 0 ((r, s), x)
          refine Eq.trans (congrArg (J (n + 5)) ?_) h
          simp [smallCoordinates]
        · have h := smallJetSq_periodic smallCoordinates (n + 5) hu 1 ((r, s), x)
          refine Eq.trans (congrArg (J (n + 5)) ?_) h
          simp [smallCoordinates]
  -- the space variables
  have hstep (k : ℕ) (j : Fin 3) (x : Space) : J k (θ, x) ≤ C k * ∫⁻ a in Icc (0 : ℝ) 1,
      J (k + 1) (θ, x + (l * a) • smallAxis j) := by
    refine (hC k (Sum.inr j) hl₁ u (θ, x)).trans (le_of_eq ?_)
    refine congrArg _ (lintegral_congr fun a => congrArg (J (k + 1)) (Prod.ext ?_ rfl))
    change θ + (l * a) • (0 : ℝ × ℝ) = θ
    rw [smul_zero, add_zero]
  calc
    _ ≤ C n * ∫⁻ a in Icc (0 : ℝ) 1, C (n + 1) * ∫⁻ b in Icc (0 : ℝ) 1, C (n + 2) *
        ∫⁻ c in Icc (0 : ℝ) 1, C (n + 3) * C (n + 4) *
          H (w + (l * a) • smallAxis 0 + (l * b) • smallAxis 1 + (l * c) • smallAxis 2) := by
      refine (hstep n 0 w).trans (mul_le_mul_right (lintegral_mono fun a => ?_) _)
      refine (hstep (n + 1) 1 _).trans (mul_le_mul_right (lintegral_mono fun b => ?_) _)
      refine (hstep (n + 2) 2 _).trans (mul_le_mul_right (lintegral_mono fun c => ?_) _)
      exact htorus _ θ
    _ = C n * C (n + 1) * C (n + 2) * (C (n + 3) * C (n + 4)) *
        ∫⁻ a in Icc (0 : ℝ) 1, ∫⁻ b in Icc (0 : ℝ) 1, ∫⁻ c in Icc (0 : ℝ) 1,
          H (w + (l * a) • smallAxis 0 + (l * b) • smallAxis 1 + (l * c) • smallAxis 2) := by
      have hne : (C (n + 3) * C (n + 4) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
      simp only [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ hne]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_right (lintegral_axes_le hH w hl₀ (s₂ := s₂) (by linarith)) _).trans
        (le_of_eq ?_)
      push_cast
      rw [← mul_assoc]
      rfl

end NLW
