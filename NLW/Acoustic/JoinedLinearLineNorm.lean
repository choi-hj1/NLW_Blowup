module

public import NLW.Acoustic.JoinedLinearLineDefs
public import NLW.Acoustic.JoinedLinearLineField
public import NLW.Acoustic.JoinedLinearLineJet
public import NLW.Acoustic.JoinedLinearLineMeasure
public import NLW.Acoustic.JoinedLinearLineMulti
import NLW.Acoustic.JoinedLinearLinePerturb
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The directional norms in the two representations

Proposition 5.3(ii): at fixed parameters the norms are equivalent to those of the two
representations of Section 5.1. The directional norm of order `k` of the physical function of a
smooth joined field on the torus times the unit ball is bounded by the directional norm of the
joined field.
-/

public section

open Finset Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Pointwise

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
  (X : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) (k : ℕ)

/-- The square of the recursive norm at a point is bounded by the sum of the squares of the
words. -/
theorem line_jet_sq_le (z : E) (f : joinedSmoothAlgebra E) :
    ENNReal.ofReal (smallJet (joinedLinearPoint z) X k f ^ 2) ≤
      (Fintype.card (JoinedLinearWord I k) : ℝ≥0∞) *
        ∑ w : JoinedLinearWord I k, ENNReal.ofReal ((w.map X f : E → ℝ) z ^ 2) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [smallJet_eq_sum_words]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (JoinedLinearWord I k)) (fun _ => (1 : ℝ))
    fun w => joinedLinearPoint z (w.map X f)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans_eq (congrArg _ (sum_congr rfl fun w _ => ?_))
  exact sq_abs _

/-- The squares of finitely many words are bounded by the square of the recursive norm. -/
theorem line_words_sq_le {T : Type*} [Fintype T] (b : T → List I) (hb : ∀ t, (b t).length ≤ k) (z : E)
    (f : joinedSmoothAlgebra E) :
    ∑ t, ENNReal.ofReal ((derivationWord X (b t) f : E → ℝ) z ^ 2) ≤
      (Fintype.card T : ℝ≥0∞) * ENNReal.ofReal (smallJet (joinedLinearPoint z) X k f ^ 2) := by
  refine (sum_le_card_nsmul _ _ (ENNReal.ofReal (smallJet (joinedLinearPoint z) X k f ^ 2))
    fun t _ => ENNReal.ofReal_le_ofReal ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (word_le_smallJet (joinedLinearPoint z) X (b t) (hb t) f) 2

end Pointwise

/-- A bound of the squares, with a constant in the extended half line, gives a bound of the
norms. -/
theorem line_le_of_sq_le {C : ℝ≥0∞} (hC : C ≠ ⊤) {a b : ℝ} (hb : 0 ≤ b)
    (h : ENNReal.ofReal (a ^ 2) ≤ C * ENNReal.ofReal (b ^ 2)) : a ≤ Real.sqrt C.toReal * b := by
  have h₁ : a ^ 2 ≤ C.toReal * b ^ 2 := by
    have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)] at h₂
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

variable (q : JoinedParams) (k : ℕ)

/-- The square of the physical derivatives of order at most `k` at a point. -/
@[expose] noncomputable def lineSq (g : Ball) (y : Cell) : ℝ≥0∞ :=
  ∑ a : AcousticMultiIndex k, ENNReal.ofReal ((lineMulti q (fun j => (a.1 j : ℕ)) g : Cell → ℝ) y ^ 2)

theorem measurable_lineSq (g : Ball) : Measurable (lineSq q k g) :=
  Finset.measurable_sum _ fun a _ =>
    ((joinedSmoothAlgebra_contDiff (lineMulti q (fun j => (a.1 j : ℕ)) g)).continuous.pow
      2).measurable.ennreal_ofReal

theorem lineSq_periodic {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    IsCellPeriodic fun (y : Space) Θ => lineSq q k g (Θ, y) := fun y r s => by
  have h (n : Fin 2) (Θ : ℝ × ℝ) (Θ' : ℝ × ℝ)
      (hΘ : ((Θ, y) : Cell) + joinedLinearTorusUnit n = (Θ', y)) :
      lineSq q k g (Θ', y) = lineSq q k g (Θ, y) := by
    refine sum_congr rfl fun a _ => ?_
    rw [← hΘ, lineMulti_mem_periodic q (fun j => (a.1 j : ℕ)) hg n]
  refine ⟨h 0 (r, s) _ ?_, h 1 (r, s) _ ?_⟩
  · exact Prod.ext (Prod.ext rfl (add_zero s)) (add_zero y)
  · exact Prod.ext (Prod.ext (add_zero r) rfl) (add_zero y)

/-- The words which represent the monomials. -/
private noncomputable def monomialWord (a : AcousticMultiIndex k) : List (Fin 4) :=
  (List.finRange 4).flatMap fun i => List.replicate (a.1 i : ℕ) i

private theorem count_monomialWord (a : AcousticMultiIndex k) (i : Fin 4) :
    (monomialWord k a).count i = (a.1 i : ℕ) := by
  fin_cases i <;> simp [monomialWord, List.finRange_succ, List.count_replicate]

private theorem length_monomialWord (a : AcousticMultiIndex k) : (monomialWord k a).length ≤ k := by
  refine le_trans (le_of_eq ?_) a.2
  simp [monomialWord, List.finRange_succ, Fin.sum_univ_succ]

theorem lineSq_le (g : Ball) (y : Cell) : lineSq q k g y ≤
    (Fintype.card (AcousticMultiIndex k) : ℝ≥0∞) *
      ENNReal.ofReal (smallJet (joinedLinearPoint y) q.linePhys k g ^ 2) := by
  refine le_trans (le_of_eq ?_) (line_words_sq_le q.linePhys k (monomialWord k)
    (length_monomialWord k) y g)
  refine sum_congr rfl fun a _ => ?_
  rw [derivationWord_eq_lineMulti]
  simp only [count_monomialWord]

theorem le_lineSq (g : Ball) (y : Cell) :
    ENNReal.ofReal (smallJet (joinedLinearPoint y) q.linePhys k g ^ 2) ≤
      ((Fintype.card (JoinedLinearWord (Fin 4) k) : ℝ≥0∞) *
        (Fintype.card (JoinedLinearWord (Fin 4) k) : ℝ≥0∞)) * lineSq q k g y := by
  refine (line_jet_sq_le q.linePhys k y g).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  refine (sum_le_card_nsmul _ _ (lineSq q k g y) fun w _ => ?_).trans_eq
    (by rw [card_univ, nsmul_eq_mul])
  let b := List.ofFn w.2
  have hb : ∑ i, b.count i ≤ k := by
    have h : ∑ i, b.count i = b.length := by
      have h₁ := List.sum_toFinset_count_eq_length b
      rw [← h₁]
      exact (sum_subset (subset_univ _) fun i _ hi =>
        List.count_eq_zero_of_not_mem fun h => hi (List.mem_toFinset.2 h)).symm
    rw [h, List.length_ofFn]
    exact Nat.lt_succ_iff.1 w.1.2
  let a : AcousticMultiIndex k := ⟨fun i => ⟨b.count i, Nat.lt_succ_of_le
    ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hb)⟩, hb⟩
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun a : AcousticMultiIndex k =>
    ENNReal.ofReal ((lineMulti q (fun j => (a.1 j : ℕ)) g : Cell → ℝ) y ^ 2))
      (fun _ _ => zero_le) (mem_univ a))
  change ENNReal.ofReal ((derivationWord q.linePhys b g : Cell → ℝ) y ^ 2) = _
  rw [derivationWord_eq_lineMulti]

section Joined

variable {q}

theorem measurable_line_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (f : joinedSmoothAlgebra E) :
    Measurable fun y => ENNReal.ofReal ((f : E → ℝ) y ^ 2) :=
  ((joinedSmoothAlgebra_contDiff f).continuous.pow 2).measurable.ennreal_ofReal

/-- The square of the norm of the joined directional jet as an integral. -/
theorem ofReal_norm_lineJet_sq (z : Ball × Smooth) : ENNReal.ofReal (‖q.lineJet k z‖ ^ 2) =
    ∫⁻ y, ∑ w : LineBallWord k, ENNReal.ofReal ((w.map q.ballField z.1 : Cell → ℝ) y ^ 2)
        ∂q.ballMeasure none +
      ∫⁻ x, ∑ w : LineOuterWord k, ENNReal.ofReal ((w.map q.outerField z.2 : Outer → ℝ) x ^ 2)
        ∂q.outerMeasure none := by
  have h₁ := lintegral_finsetSum (μ := q.ballMeasure none) univ fun (w : LineBallWord k) _ =>
    measurable_line_sq (w.map q.ballField z.1)
  have h₂ := lintegral_finsetSum (μ := q.outerMeasure none) univ fun (w : LineOuterWord k) _ =>
    measurable_line_sq (w.map q.outerField z.2)
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    Fintype.sum_sum_type, h₁, h₂]
  refine congrArg₂ (· + ·) (sum_congr rfl fun w _ => ?_) (sum_congr rfl fun w _ => ?_)
  · exact line_ofReal_norm_toLp_sq (q.ballMeasure_memLp none (w.map q.ballField z.1))
  · exact line_ofReal_norm_toLp_sq (q.outerMeasure_memLp none (w.map q.outerField z.2))

variable (c : LineChart q)

/-- The unit ball is the union of the core and the shell. -/
theorem LineChart.lintegral_ball_le (h : Cell → ℝ≥0∞) :
    ∫⁻ y, h y ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) ≤
      ∫⁻ y in c.lineCore, h y ∂joinedCellVolume + ∫⁻ y in c.lineShell, h y ∂joinedCellVolume := by
  have h₁ : smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) =
      joinedCellVolume.restrict ((Set.univ : Set (ℝ × ℝ)) ×ˢ Metric.ball (0 : Space) 1) := by
    rw [joinedCellVolume, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [h₁]
  refine (lintegral_mono_set fun y hy => ?_).trans (lintegral_union_le _ _ _)
  by_cases hy' : ‖y.2‖ ≤ c.rad q.right
  · exact Or.inl hy'
  · exact Or.inr ⟨not_le.1 hy', (mem_ball_zero_iff.1 hy.2).le⟩

private theorem mem_order_of_outerSet {w : Outer} (hw : w ∈ q.outerSet) :
    w ∈ joinedLinearOrderLocus q.lineOuterRange :=
  ⟨hw.1.2.trans_lt (div_lt_div_of_pos_right (by linarith [q.K_pos]) q.eps_pos),
    mem_sphere_zero_iff_norm.1 hw.2.2⟩

/-- On the ball the physical derivatives of the physical function of a joined field are bounded by
those of its first component. -/
private theorem exists_ball_pointwise : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : q.fieldSpace), ∀ y ∈ q.ballSet,
    smallJet (joinedLinearPoint (lineBallPoint y)) q.linePhys k (c.readField z) ≤
      C * smallJet (joinedLinearPoint y) q.ballField k (z : Ball × Smooth).1 := by
  obtain ⟨C, hC, h⟩ := exists_jet_le_linePullback (φ := lineBallPoint) (hφ := contDiff_lineBallPoint)
    (X := q.ballField) (Y := q.linePhys) (Q := q.ballSet) (J := ⊥) (m := lineBallUp)
    (fun i a ha => by
      rw [Ideal.mem_bot] at ha ⊢
      rw [ha, map_zero]) (fun z _ a ha => by
      rw [Ideal.mem_bot] at ha
      rw [ha]
      rfl) (fun i g => by
      rw [Ideal.mem_bot, sub_eq_zero]
      exact lineBallPull_phys q i g) q.isCompact_ballSet k
  refine ⟨C, hC, fun z y hy => (h y hy (c.readField z)).trans_eq ?_⟩
  have hκ : 9 / 10 * q.K < q.ballKappa y.2 := by linarith [q.K_le_ballKappa hy.2, q.K_pos]
  refine congrArg _ (joinedLinearJet_congr q.ballField k ?_)
  exact ((q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds hκ)).mono fun x hx => c.lineBallPull_readField z hx

/-- On the outer interval the physical derivatives of the physical function of a joined field are
bounded by those of its second component. -/
private theorem exists_outer_pointwise : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : q.fieldSpace), ∀ w ∈ q.outerSet,
    smallJet (joinedLinearPoint (c.outerPoint w)) q.linePhys k (c.readField z) ≤
      C * smallJet (joinedLinearPoint w) q.outerField k (z : Ball × Smooth).2 := by
  have hJ (i) (a) (ha : a ∈ lineOuterIdeal q.lineOuterRange) :=
    q.outerField_mem_lineOuterIdeal isOpen_Iio i ha
  have hz (w) (hw : w ∈ q.outerSet) (a) (ha : a ∈ lineOuterIdeal q.lineOuterRange) :
      (a : Outer → ℝ) w = 0 := ha w (mem_order_of_outerSet hw)
  obtain ⟨C, hC, h⟩ := exists_jet_le_linePullback (φ := c.outerPoint) (hφ := c.contDiff_outerPoint)
    (X := q.outerField) (Y := q.linePhys) (Q := q.outerSet) (J := lineOuterIdeal q.lineOuterRange)
    (m := c.outerUp) hJ hz (c.outerPull_phys_sub_mem subset_rfl) q.isCompact_outerSet k
  obtain ⟨C', hC', h'⟩ := (show JoinedLinearBoundAt q.outerSet q.outerField k
    (fun z (u : Smooth) => smallJet (joinedLinearPoint z) q.outerField k u) fun u : Smooth => u from
      ⟨1, zero_le_one, fun _ _ _ => (one_mul _).ge⟩).mul_left q.isCompact_outerSet c.amplitudeInv
  refine ⟨C * C', mul_nonneg hC hC', fun z w hw => (h w hw (c.readField z)).trans ?_⟩
  have h₁ : c.outerPull (c.readField z) - c.amplitudeInv * (z : Ball × Smooth).2 ∈
      lineOuterIdeal q.lineOuterRange := fun v hv => by
    change (c.outerPull (c.readField z) : Outer → ℝ) v -
      (c.amplitude v.1)⁻¹ * ((z : Ball × Smooth).2 : Outer → ℝ) v = 0
    rw [← c.outerPull_readField z hv, inv_mul_cancel_left₀ (c.amplitude_pos _).ne', sub_self]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (h' w hw (z : Ball × Smooth).2)) hC
  exact lineJet_congr hJ (hz w hw) k h₁

theorem line_add_mul_le (a b a' b' : ℝ≥0∞) : a * b + a' * b' ≤ (a + a') * (b + b') := by
  rw [add_mul]
  exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)

theorem line_le_inv_mul {x y A : ℝ≥0∞} (h : lineTorusConstant * x ≤ A * y) :
    x ≤ lineTorusConstant⁻¹ * A * y := by
  have h₁ := mul_le_mul_right h lineTorusConstant⁻¹
  rwa [← mul_assoc, ENNReal.inv_mul_cancel lineTorusConstant_ne_zero lineTorusConstant_ne_top,
    one_mul, ← mul_assoc] at h₁

/-- Multiplying the squares of a pointwise bound. -/
theorem line_ofReal_sq_le {a b C : ℝ} (ha : 0 ≤ a) (h : a ≤ C * b) :
    ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (b ^ 2) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha h 2)

/-- Proposition 5.3(ii): the norm with `k` directional derivatives of the physical function of a
smooth joined field, on the torus times the unit ball, is bounded by the directional norm of the
joined field. The constant depends on the parameters, the chart and `k`. -/
theorem LineChart.exists_norm_readField_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : q.fieldSpace,
    ‖lineTorusJet q k (c.readField_periodic z)‖ ≤ C * ‖q.lineFieldJet k z‖ := by
  obtain ⟨C₁, _, h₁⟩ := exists_ball_pointwise k c
  obtain ⟨C₂, _, h₂⟩ := exists_outer_pointwise k c
  obtain ⟨M₁, hM₁, hcore⟩ := c.exists_lintegral_ballInverse_le
  obtain ⟨M₂, _, hshell⟩ := c.exists_lintegral_shell_le
  let N₀ : ℝ≥0∞ := Fintype.card (AcousticMultiIndex k)
  let N₁ : ℝ≥0∞ := Fintype.card (LineBallWord k)
  let N₂ : ℝ≥0∞ := Fintype.card (LineOuterWord k)
  let A₁ : ℝ≥0∞ := M₁ * (N₀ * (ENNReal.ofReal (C₁ ^ 2) * N₁))
  let A₂ : ℝ≥0∞ := ENNReal.ofReal M₂ * (N₀ * (ENNReal.ofReal (C₂ ^ 2) * N₂))
  have hA₁ : A₁ ≠ ⊤ := ENNReal.mul_ne_top hM₁ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)))
  have hA₂ : A₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)))
  have hA : lineTorusConstant⁻¹ * (A₁ + A₂) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 lineTorusConstant_ne_zero) (ENNReal.add_ne_top.2 ⟨hA₁, hA₂⟩)
  refine ⟨Real.sqrt (lineTorusConstant⁻¹ * (A₁ + A₂)).toReal, Real.sqrt_nonneg _, fun z =>
    line_le_of_sq_le hA (norm_nonneg _) ?_⟩
  let U := c.readField z
  have hU := c.readField_periodic z
  let B := ∫⁻ y, ∑ w : LineBallWord k, ENNReal.ofReal
    ((w.map q.ballField (z : Ball × Smooth).1 : Cell → ℝ) y ^ 2) ∂q.ballMeasure none
  let O := ∫⁻ x, ∑ w : LineOuterWord k, ENNReal.ofReal
    ((w.map q.outerField (z : Ball × Smooth).2 : Outer → ℝ) x ^ 2) ∂q.outerMeasure none
  have hcore' : ∫⁻ y in c.lineCore, lineSq q k U y ∂joinedCellVolume ≤ A₁ * B := by
    have h₃ : ∫⁻ y in c.lineCore, lineSq q k U y ∂joinedCellVolume =
        ∫⁻ y in c.lineCore, lineSq q k U (lineBallPoint (lineBallInverse y)) ∂joinedCellVolume :=
      setLIntegral_congr_fun c.measurableSet_lineCore fun y hy =>
        congrArg (lineSq q k U) (lineBallPoint_inverse
          (lt_of_le_of_lt hy (c.rad_mem q.right_mem_overlap).2)).symm
    rw [h₃]
    refine (hcore (fun y => lineSq q k U (lineBallPoint y)) ((measurable_lineSq q k U).comp
      contDiff_lineBallPoint.continuous.measurable)).trans ?_
    change _ ≤ M₁ * (N₀ * (ENNReal.ofReal (C₁ ^ 2) * N₁)) * B
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)))]
    refine lintegral_mono_ae ?_
    filter_upwards [q.ae_ballMeasure none] with y hy
    refine (lineSq_le q k U _).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_right ((line_ofReal_sq_le (smallJet_nonneg _ _ _ _) (h₁ z y hy)).trans ?_) _
    exact mul_le_mul_right (line_jet_sq_le q.ballField k y _) _
  have hshell' : ∫⁻ y in c.lineShell, lineSq q k U y ∂joinedCellVolume ≤ A₂ * O := by
    refine (hshell (lineSq q k U) (measurable_lineSq q k U) (lineSq_periodic q k hU)).trans ?_
    change _ ≤ ENNReal.ofReal M₂ * (N₀ * (ENNReal.ofReal (C₂ ^ 2) * N₂)) * O
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)))]
    refine lintegral_mono_ae ?_
    filter_upwards [q.ae_outerMeasure none] with w hw
    refine (lineSq_le q k U _).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_right ((line_ofReal_sq_le (smallJet_nonneg _ _ _ _) (h₂ z w hw)).trans ?_) _
    exact mul_le_mul_right (line_jet_sq_le q.outerField k w _) _
  have hsum : lineTorusConstant * ENNReal.ofReal (‖lineTorusJet q k hU‖ ^ 2) ≤
      (A₁ + A₂) * ENNReal.ofReal (‖q.lineFieldJet k z‖ ^ 2) := by
    have h₃ : ENNReal.ofReal (‖q.lineFieldJet k z‖ ^ 2) = B + O := ofReal_norm_lineJet_sq k _
    rw [lineTorusConstant_mul_norm_sq, h₃]
    exact (c.lintegral_ball_le _).trans ((add_le_add hcore' hshell').trans (line_add_mul_le _ _ _ _))
  exact line_le_inv_mul hsum

end Joined

end NLW
