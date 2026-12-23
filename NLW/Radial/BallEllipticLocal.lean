module

public import NLW.Radial.BallEllipticFamily
public import NLW.Radial.BallEllipticFrame

import all NLW.Radial.PhysicalBallSobolevBootstrap
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local elliptic estimate for square integrals of derivatives

Section 5.5 (the elliptic part of (5.44)). The estimate of a family of time derivatives in one chart
is written for the square integrals of the full derivatives of order `i` of the time derivative of
order `n`, `i + n ≤ M`, on the right only `i ≤ 1` and the sources of order `i + n + 2 ≤ M`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

/-- The square sum of the derivatives of order `i` of the member `n` of a family,
`i + n ≤ M`. The argument `J` is the square sum of the derivatives of one
function. -/
@[expose] noncomputable def familyFullSq (J : ℕ → (Space → ℝ) → Space → ℝ≥0∞) (M : ℕ)
    (G : ℕ → Space → ℝ) (y : Space) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (M + 1), J (M - n) (G n) y

/-- The square sum of the data of the elliptic estimate: at most one derivative
of the members `n` of a family and the derivatives of order `i` of the sources,
`i + n + 2 ≤ M`. -/
@[expose] noncomputable def familyDataSq (J : ℕ → (Space → ℝ) → Space → ℝ≥0∞) (M : ℕ)
    (G H : ℕ → Space → ℝ) (y : Space) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (M + 1), J (min 1 (M - n)) (G n) y +
    ∑ n ∈ Finset.range (M - 1), J (M - 2 - n) (H n) y

private theorem ofReal_ballChartL2Norm_sq {S : Set Space} (hS : IsCompact S) {u : Space → ℂ}
    (hu : Continuous u) :
    ENNReal.ofReal (ballChartL2Norm S u ^ 2) = ∫⁻ x in S, ‖u x‖ₑ ^ 2 := by
  have hm := memLp_ballChart_of_isCompact hS hu
  rw [ballChartL2Norm, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := u) (p := 2)
    (μ := (volume : Measure Space).restrict S) two_ne_zero
    hu.aestronglyMeasurable
  simpa using h

/-- A continuous multilinear map is bounded by its values on the frame. -/
theorem norm_multilinear_le_sum_ballFrame {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Space) ℝ) :
    ‖T‖ ≤ ∑ f : Fin k → Fin 3, ‖T fun i => ballFrame (f i)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun m => ?_
  have hm : m = fun i => ∑ j : Fin 3, ⟪m i, ballFrame j⟫_ℝ • ballFrame j := by
    funext i
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (m i)
    simpa [ballFrame, PiLp.inner_apply] using this.symm
  conv_lhs => rw [hm, T.map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [T.map_smul_univ, norm_smul, mul_comm, Real.norm_eq_abs (∏ i, _), Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
    (norm_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_ballFrame, mul_one])

private theorem iteratedFDeriv_eq_ballChartJet {u : Space → ℂ} (hu : ContDiff ℝ ∞ u) (k : ℕ)
    (f : Fin k → Space) (x : Space) :
    iteratedFDeriv ℝ k u x f = ballChartJet (List.ofFn f) u x := by
  induction k generalizing x with
  | zero => simp [ballChartJet]
  | succ k ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k u) x :=
      (hu.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x
    have h₁ : ballChartJet (List.ofFn (Fin.tail f)) u =
        fun y => iteratedFDeriv ℝ k u y (Fin.tail f) := funext fun y => (ih (Fin.tail f) y).symm
    rw [iteratedFDeriv_succ_apply_left, List.ofFn_succ]
    change _ = fderiv ℝ (ballChartJet (List.ofFn (Fin.tail f)) u) x (f 0)
    rw [h₁, fderiv_continuousMultilinear_apply_const_apply hd]

private theorem iteratedFDeriv_coe_apply {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) (k : ℕ) (x : Space)
    (f : Fin k → Space) :
    iteratedFDeriv ℝ k (fun y => (G y : ℂ)) x f = ((iteratedFDeriv ℝ k G x f : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.iteratedFDeriv_comp_left (hG.contDiffAt (x := x)) (i := k) (by simp)
  exact congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Space) ℂ => T f) h

/-- The square of a derivative is bounded by the square sum over the words of the
frame. -/
theorem enorm_iteratedFDeriv_sq_le {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) (k : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ k G x‖ₑ ^ 2 ≤ ENNReal.ofReal (3 ^ k) * ∑ f : Fin k → Fin 3,
      ‖ballChartJet ((List.ofFn f).map ballFrame) (fun y => (G y : ℂ)) x‖ₑ ^ 2 := by
  have hc : ContDiff ℝ ∞ fun y => (G y : ℂ) := Complex.ofRealCLM.contDiff.comp hG
  have hv (f : Fin k → Fin 3) : ‖iteratedFDeriv ℝ k G x fun i => ballFrame (f i)‖ =
      ‖ballChartJet ((List.ofFn f).map ballFrame) (fun y => (G y : ℂ)) x‖ := by
    rw [List.map_ofFn]
    change _ = ‖ballChartJet (List.ofFn fun i => ballFrame (f i)) _ x‖
    rw [← iteratedFDeriv_eq_ballChartJet hc, iteratedFDeriv_coe_apply hG, Complex.norm_real]
  have hcast (a : ℂ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [hcast]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_multilinear_le_sum_ballFrame _) 2).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Fin 3))
    (fun _ => (1 : ℝ)) fun f => ‖iteratedFDeriv ℝ k G x fun i => ballFrame (f i)‖
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hv] at h ⊢
  exact_mod_cast h

/-- One word of the frame is bounded by the full derivative. -/
theorem enorm_ballChartJet_sq_le {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) (w : List (Fin 3)) (x : Space) :
    ‖ballChartJet (w.map ballFrame) (fun y => (G y : ℂ)) x‖ₑ ^ 2 ≤
      ‖iteratedFDeriv ℝ w.length G x‖ₑ ^ 2 := by
  have hc : ContDiff ℝ ∞ fun y => (G y : ℂ) := Complex.ofRealCLM.contDiff.comp hG
  have h := norm_ballChartJet_le (ps := w.map ballFrame) (fun p hp => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact (norm_ballFrame i).le) hc x
  rw [List.length_map] at h
  have h₁ : ‖iteratedFDeriv ℝ w.length (fun y => (G y : ℂ)) x‖ ≤ ‖iteratedFDeriv ℝ w.length G x‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    rw [iteratedFDeriv_coe_apply hG, Complex.norm_real]
    exact ContinuousMultilinearMap.le_opNorm _ _
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h.trans h₁)

theorem continuous_enorm_iteratedFDeriv_sq {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) (k : ℕ) :
    Continuous fun y => ‖iteratedFDeriv ℝ k G y‖ₑ ^ 2 :=
  (ENNReal.continuous_pow 2).comp (hG.continuous_iteratedFDeriv (by simp)).eNorm

theorem continuous_chartJetSq (j : ℕ) {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) :
    Continuous (chartJetSq j G) :=
  continuous_finsetSum _ fun k _ => continuous_enorm_iteratedFDeriv_sq hG k

private theorem jet_le_familyDataSq {M n k : ℕ} (hk : k ≤ 1) (hn : k + n ≤ M)
    (G H : ℕ → Space → ℝ) (y : Space) :
    ‖iteratedFDeriv ℝ k (G n) y‖ₑ ^ 2 ≤ familyDataSq chartJetSq M G H y := by
  have h₁ : ‖iteratedFDeriv ℝ k (G n) y‖ₑ ^ 2 ≤ chartJetSq (min 1 (M - n)) (G n) y :=
    Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k (G n) y‖ₑ ^ 2) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (by omega))
  have h₂ := Finset.single_le_sum (f := fun n => chartJetSq (min 1 (M - n)) (G n) y)
    (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega : n < M + 1))
  exact (h₁.trans h₂).trans le_self_add

private theorem source_le_familyDataSq {M n k : ℕ} (hn : k + n + 2 ≤ M)
    (G H : ℕ → Space → ℝ) (y : Space) :
    ‖iteratedFDeriv ℝ k (H n) y‖ₑ ^ 2 ≤ familyDataSq chartJetSq M G H y := by
  have h₁ : ‖iteratedFDeriv ℝ k (H n) y‖ₑ ^ 2 ≤ chartJetSq (M - 2 - n) (H n) y :=
    Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k (H n) y‖ₑ ^ 2) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (by omega))
  have h₂ := Finset.single_le_sum (f := fun n => chartJetSq (M - 2 - n) (H n) y)
    (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega : n < M - 1))
  exact (h₁.trans h₂).trans le_add_self

/-- The norm of one word is bounded by a square integral of the full derivative. -/
private theorem norm_word_le {S : Set Space} (hS : IsCompact S) {G : Space → ℝ}
    (hG : ContDiff ℝ ∞ G) (w : List (Fin 3)) {F : Space → ℝ≥0∞} (hI : ∫⁻ y in S, F y ≠ ⊤)
    (hF : ∀ y, ‖iteratedFDeriv ℝ w.length G y‖ₑ ^ 2 ≤ F y) :
    ballChartL2Norm S (ballChartJet (w.map ballFrame) fun y => (G y : ℂ)) ≤
      √(∫⁻ y in S, F y).toReal := by
  have hc : ContDiff ℝ ∞ fun y => (G y : ℂ) := Complex.ofRealCLM.contDiff.comp hG
  refine Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_iff_le_toReal hI).mp ?_)
  rw [ofReal_ballChartL2Norm_sq hS (contDiff_ballChartJet _ hc).continuous]
  exact lintegral_mono fun y => (enorm_ballChartJet_sq_le hG w y).trans (hF y)

/-- The square integral of one full derivative is bounded by the norms of the words. -/
private theorem lintegral_jet_le {S : Set Space} (hS : IsCompact S) {G : Space → ℝ}
    (hG : ContDiff ℝ ∞ G) {k M : ℕ} (hk : k ≤ M) {B : ℝ}
    (hB : ∀ w : List (Fin 3), w.length = k →
      ballChartL2Norm S (ballChartJet (w.map ballFrame) fun y => (G y : ℂ)) ≤ B) :
    ∫⁻ y in S, ‖iteratedFDeriv ℝ k G y‖ₑ ^ 2 ≤ ENNReal.ofReal (9 ^ M * B ^ 2) := by
  have hc : ContDiff ℝ ∞ fun y => (G y : ℂ) := Complex.ofRealCLM.contDiff.comp hG
  have hw (f : Fin k → Fin 3) := (contDiff_ballChartJet ((List.ofFn f).map ballFrame) hc).continuous
  have hn (f : Fin k → Fin 3) : ∫⁻ y in S,
      ‖ballChartJet ((List.ofFn f).map ballFrame) (fun y => (G y : ℂ)) y‖ₑ ^ 2 ≤
        ENNReal.ofReal (B ^ 2) := by
    rw [← ofReal_ballChartL2Norm_sq hS (hw f)]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ ENNReal.toReal_nonneg (hB _ (List.length_ofFn)) 2)
  calc
    _ ≤ ∫⁻ y in S, ENNReal.ofReal (3 ^ k) * ∑ f : Fin k → Fin 3,
        ‖ballChartJet ((List.ofFn f).map ballFrame) (fun y => (G y : ℂ)) y‖ₑ ^ 2 :=
      lintegral_mono fun y => enorm_iteratedFDeriv_sq_le hG k y
    _ = ENNReal.ofReal (3 ^ k) * ∑ f : Fin k → Fin 3, ∫⁻ y in S,
        ‖ballChartJet ((List.ofFn f).map ballFrame) (fun y => (G y : ℂ)) y‖ₑ ^ 2 := by
      have hm (f : Fin k → Fin 3) : Measurable fun y =>
          ‖ballChartJet ((List.ofFn f).map ballFrame) (fun y => (G y : ℂ)) y‖ₑ ^ 2 :=
        ((ENNReal.continuous_pow 2).comp (hw f).eNorm).measurable
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun f _ => hm f]
    _ ≤ ENNReal.ofReal (3 ^ k) * ∑ _f : Fin k → Fin 3, ENNReal.ofReal (B ^ 2) :=
      mul_le_mul_right (Finset.sum_le_sum fun f _ => hn f) _
    _ = ENNReal.ofReal (3 ^ k * (3 ^ k * B ^ 2)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc, ← mul_pow]
      norm_num
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (sq_nonneg _)

/-- Section 5.5, the elliptic part of (5.44) in one chart, for square integrals of real fields. -/
theorem exists_chart_family_lintegral_le (M : ℕ) : ∃ (C : ℝ) (q : ℕ), 1 ≤ C ∧
    ∀ (ρ Λ P : ℝ) (D : BallChartData), 0 < ρ → ρ ≤ 1 → 1 ≤ Λ → Λ ≤ P → ρ⁻¹ ≤ P →
      120 * Λ ^ 2 * ρ ≤ 1 →
      D.Regular (M + 1) ρ Λ → ∀ G H : ℕ → Space → ℝ, (∀ n, ContDiff ℝ ∞ (G n)) →
      (∀ n, ContDiff ℝ ∞ (H n)) → (∀ n, D.principal (fun y => (G n y : ℂ)) =
        (fun y => (H n y : ℂ)) + D.lower (fun n y => (G n y : ℂ)) n) →
      ∫⁻ y in closedBall 0 ρ, familyFullSq chartJetSq M G y ≤
        ENNReal.ofReal (C * P ^ q) *
          ∫⁻ y in closedBall 0 (2 * ρ), familyDataSq chartJetSq M G H y := by
  obtain ⟨C, q, hC, h⟩ := exists_ballElliptic_family M
  refine ⟨(M + 1) * ((M + 1) * (9 ^ M * C ^ 2)), 2 * q, ?_, ?_⟩
  · have h₁ : (1 : ℝ) ≤ M + 1 := le_add_of_nonneg_left (Nat.cast_nonneg M)
    exact one_le_mul_of_one_le_of_one_le h₁ (one_le_mul_of_one_le_of_one_le h₁
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hC)))
  intro ρ Λ P D hρ hρ₁ hΛ₁ hΛP hρP hsmall hD G H hG hH heq
  have hP₀ : 0 < P := zero_lt_one.trans_le (hΛ₁.trans hΛP)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  set I := ∫⁻ y in closedBall 0 (2 * ρ), familyDataSq chartJetSq M G H y with hI
  by_cases hfin : I = ⊤
  · rw [hfin, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  have hS : IsCompact (closedBall (0 : Space) (2 * ρ)) := isCompact_closedBall _ _
  have hbound (n k : ℕ) (hn : k + n ≤ M) :
      ∫⁻ y in closedBall 0 ρ, ‖iteratedFDeriv ℝ k (G n) y‖ₑ ^ 2 ≤
        ENNReal.ofReal (9 ^ M * C ^ 2 * P ^ (2 * q)) * I := by
    refine (lintegral_jet_le (isCompact_closedBall _ _) (hG n) (by omega : k ≤ M)
      (B := C * P ^ q * √I.toReal) fun w hw => ?_).trans_eq ?_
    · exact h ρ Λ P D hρ hρ₁ hΛ₁ hΛP hρP hsmall hD (fun n y => (G n y : ℂ)) (fun n y => (H n y : ℂ))
        (fun n => Complex.ofRealCLM.contDiff.comp (hG n))
        (fun n => Complex.ofRealCLM.contDiff.comp (hH n)) heq _ (Real.sqrt_nonneg _)
        (fun n w h₁ h₂ => norm_word_le hS (hG n) w hfin (jet_le_familyDataSq h₁ h₂ G H))
        (fun n w h₂ => norm_word_le hS (hH n) w hfin (source_le_familyDataSq h₂ G H)) n w
        (by omega)
    · conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
      rw [← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      congr 1
      ring
  have hconst : ENNReal.ofReal ((M + 1) * ((M + 1) * (9 ^ M * C ^ 2)) * P ^ (2 * q)) =
      (M + 1) * ((M + 1) * ENNReal.ofReal (9 ^ M * C ^ 2 * P ^ (2 * q))) := by
    have h₁ : ENNReal.ofReal ((M : ℝ) + 1) = M + 1 := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    rw [← h₁, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hsum (n : ℕ) (hn : n ≤ M) : ∫⁻ y in closedBall 0 ρ, chartJetSq (M - n) (G n) y ≤
      (M + 1) * (ENNReal.ofReal (9 ^ M * C ^ 2 * P ^ (2 * q)) * I) := by
    unfold chartJetSq
    rw [lintegral_finsetSum _ fun k _ => (continuous_enorm_iteratedFDeriv_sq (hG n) k).measurable]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k hk => hbound n k ?_).trans ?_
    · have := Finset.mem_range.mp hk
      omega
    · rw [Finset.card_range, nsmul_eq_mul]
      refine mul_le_mul_left ?_ _
      exact_mod_cast (by omega : M - n + 1 ≤ M + 1)
  unfold familyFullSq
  rw [lintegral_finsetSum _ fun n _ => (continuous_chartJetSq _ (hG n)).measurable, hconst]
  refine (Finset.sum_le_card_nsmul _ _ _ fun n hn =>
    hsum n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end NLW
