module

public import NLW.Radial.DirectionalBasicInput
public import NLW.Radial.DirectionalLinearFrame

import NLW.Radial.DirectionalLinearProblem
import NLW.Radial.JoinedLinearOrderCenter
import NLW.Radial.JoinedLinearOrderWindow
import NLW.Radial.SmallProductTransferAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words on the ball of the small operator with the directional averages

Proposition 5.3(ii). Bounds on the ball for the words in `Ω · ∂_Θ` and the frame, in the norm over
`κ ≥ K`, for use with the small operator with the directional averages. The file bounds finite sums
and frame words, the energy of order `m` on the ball by the directional norm of order `m + 1`, and
the words of the representation on the ball of a source on the outer interval by its outer
derivatives along `∂_x`, `∂_Ω = Ω · ∂_Θ` and the rotations on `K ≤ κ ≤ 1.4 K`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Line" => Unit ⊕ Fin 3

namespace JoinedParams

section Sums

/-- The square integral of a finite sum of functions on the ball. -/
theorem directionalBasic_smallBallSq_sum_le (q : JoinedParams) (i : Option UnitSphere) {ι : Type*}
    [Fintype ι] (f : ι → Ball) {C : ℝ} {F : (ℝ × ℝ) → Space → ℝ}
    (hF : ∀ θ x, 0 ≤ F θ x) (h : ∀ θ x, F θ x ≤ C * ∑ a, |(f a : Cell → ℝ) (θ, x)|) :
    smallBallSq (q.ballWeight i) q.xiCut (fun θ x => ENNReal.ofReal (F θ x ^ 2)) ≤
      ENNReal.ofReal (((Fintype.card ι + 1) * C * ∑ a, q.orderBall i (f a)) ^ 2) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have hf (a : ι) : Continuous (f a : Cell → ℝ) := (joinedSmoothAlgebra_contDiff (f a)).continuous
  have hpoint (θ : ℝ × ℝ) (x : Space) : ENNReal.ofReal (F θ x ^ 2) ≤
      ∑ a, ENNReal.ofReal (C ^ 2 * N) * ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) := by
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (hF θ x) (h θ x) 2).trans ?_)
    have h₁ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
      (fun a => |(f a : Cell → ℝ) (θ, x)|)
    simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h₁
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg C)
  have hmono : smallBallSq (q.ballWeight i) q.xiCut (fun θ x => ENNReal.ofReal (F θ x ^ 2)) ≤
      ∑ a, ENNReal.ofReal (C ^ 2 * N) * smallBallSq (q.ballWeight i) q.xiCut
        (fun θ x => ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2)) := by
    unfold smallBallSq
    refine (lintegral_mono fun x => mul_le_mul_right (lintegral_mono fun θ => hpoint θ x) _).trans
        ?_
    have hm (a : ι) : Measurable fun y : Cell => ENNReal.ofReal ((f a : Cell → ℝ) y ^ 2) :=
      ((hf a).pow 2).measurable.ennreal_ofReal
    have hw : Measurable fun x => ENNReal.ofReal (q.ballWeight i x) :=
      (q.measurable_ballWeight i).ennreal_ofReal
    have hin (x : Space) : ENNReal.ofReal (q.ballWeight i x) * ∫⁻ θ, ∑ a, ENNReal.ofReal (C ^ 2 *
        N) *
        ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) ∂smallTorusMeasure =
        ∑ a, ENNReal.ofReal (C ^ 2 * N) * (ENNReal.ofReal (q.ballWeight i x) *
          ∫⁻ θ, ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) ∂smallTorusMeasure) := by
      have h₁ (a : ι) : Measurable fun θ : ℝ × ℝ => ENNReal.ofReal (C ^ 2 * N) *
          ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) :=
        ((hm a).comp measurable_prodMk_right).const_mul _
      rw [lintegral_finsetSum _ fun a _ => h₁ a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    simp only [hin]
    have h₂ (a : ι) : Measurable fun x : Space => ENNReal.ofReal (C ^ 2 * N) *
        (ENNReal.ofReal (q.ballWeight i x) *
          ∫⁻ θ, ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) ∂smallTorusMeasure) :=
      (hw.mul (hm a).lintegral_prod_left').const_mul _
    rw [lintegral_finsetSum _ fun a _ => h₂ a]
    exact Finset.sum_le_sum fun a _ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le
  refine hmono.trans ?_
  simp only [← q.ofReal_orderBall_sq i]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₀ (a : ι) : 0 ≤ q.orderBall i (f a) := apply_nonneg _ _
  have h₂ : ∑ a, q.orderBall i (f a) ^ 2 ≤ (∑ a, q.orderBall i (f a)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => h₀ a
  have h₃ : N ≤ (N + 1) ^ 2 := by nlinarith only [hN₀]
  calc
    _ ≤ C ^ 2 * (N + 1) ^ 2 * (∑ a, q.orderBall i (f a)) ^ 2 := by gcongr
    _ = _ := by ring

variable {q : JoinedParams}

/-- A function on the ball with a pointwise bound, in the weighted norm. -/
theorem directionalBasic_orderBall_le_of_pointwise (i : Option UnitSphere) {f : Ball} {G : Cell →
    ℝ} {B V : ℝ}
    (hB : 0 ≤ B) (hV : 0 ≤ V) (h : ∀ y, |(f : Cell → ℝ) y| ≤ B * G y)
    (hG : smallBallSq (q.ballWeight i) q.xiCut (fun θ x => ENNReal.ofReal (G (θ, x) ^ 2)) ≤
      ENNReal.ofReal (V ^ 2)) : q.orderBall i f ≤ B * V := by
  refine orderBall_le (mul_nonneg hB hV) ?_
  have h₁ (θ : ℝ × ℝ) (x : Space) : ENNReal.ofReal ((f : Cell → ℝ) (θ, x) ^ 2) ≤
      ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (G (θ, x) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow, ← sq_abs ((f : Cell → ℝ) (θ, x))]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (h _) 2)
  calc
    _ ≤ ENNReal.ofReal (B ^ 2) * smallBallSq (q.ballWeight i) q.xiCut
        (fun θ x => ENNReal.ofReal (G (θ, x) ^ 2)) := by
      unfold smallBallSq
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [mul_left_comm]
      refine mul_le_mul_right ((lintegral_mono (h₁ · x)).trans (le_of_eq ?_)) _
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (V ^ 2) := mul_le_mul_right hG _
    _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow]

/-- The square integral of the frame words from a bound for each of them. -/
theorem directionalBasic_ballFrameIntegral_le (i : Option UnitSphere) (n : ℕ) {f : Ball} {V : ℝ}
    (h : ∀ b : List Line, b.length ≤ n →
      q.orderBall i (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b f) ≤ V) :
    ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut (fun _ : Unit => q.Ω) n f ≤
      ENNReal.ofReal (((n + 1) * 4 ^ n * V) ^ 2) := by
  have h₁ : ∀ k ∈ range (n + 1), ballWordSum (ballFrameLetter fun _ : Unit => q.Ω)
      (ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut 0) k f ≤
        ENNReal.ofReal (4 ^ n * V ^ 2) := by
    intro k hk
    have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (V ^ 2)) fun w _ => ?_).trans ?_
    · rw [q.ballJetIntegral_eq_orderBall]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (apply_nonneg _ _)
        (h _ (by rwa [List.length_ofFn])) 2)
    · have h₂ : Fintype.card Line = 4 := by simp
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, h₂, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg V))
      push_cast
      exact pow_le_pow_right₀ (by norm_num) hk
  refine (Finset.sum_le_card_nsmul _ _ _ h₁).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₃ : (1 : ℝ) ≤ (n + 1) * 4 ^ n := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg n)) (one_le_pow₀ (by norm_num))
  calc
    _ = ((n + 1) * 4 ^ n) * V ^ 2 := by push_cast; ring
    _ ≤ ((n + 1) * 4 ^ n) ^ 2 * V ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ h₃ two_ne_zero) (sq_nonneg V)
    _ = _ := by ring

end Sums

/-- The energy of order `m` on the ball along `Ω · ∂_Θ` and the space variables is at most a
constant times the square of the directional norm of order `m + 1`, with weight one. The constant
depends only on `m`. -/
theorem exists_directionalBasic_energy_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams) (g :
    Ball),
    smallBallEnergy (fun _ : Unit => q.Ω) q.Ω (q.ballWeight none) q.xiCut m g ≤
      ENNReal.ofReal ((C * q.lineBallNorm (m + 1) g) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_directionalBasic_centerFrame_le m
  set N : ℝ := (Fintype.card (LineBallWord (m + 1)) : ℝ) with hN
  refine ⟨(N + 1) * C, by positivity, fun q g => ?_⟩
  have hpoint (θ : ℝ × ℝ) (x : Space) : smallCenterFrameJet (fun _ : Unit => q.Ω) q.Ω m g (θ, x) ≤
      C * ∑ w : LineBallWord (m + 1), |(w.map q.ballField g : Cell → ℝ) (θ, x)| := by
    refine h q g (θ, x) fun b hb => ?_
    have h₁ := Finset.single_le_sum (f := fun w : LineBallWord (m + 1) =>
      |(w.map q.ballField g : Cell → ℝ) (θ, x)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ ⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩)
    change |(derivationWord q.ballField (List.ofFn b.get) g : Cell → ℝ) (θ, x)| ≤ _ at h₁
    rwa [List.ofFn_get] at h₁
  have h₂ := directionalBasic_smallBallSq_sum_le q none
    (fun w : LineBallWord (m + 1) => w.map q.ballField g)
      (F := fun θ x => smallCenterFrameJet (fun _ : Unit => q.Ω) q.Ω m g (θ, x))
        (fun θ x => smallCenterFrameJet_nonneg _ _ _ _ _) hpoint
  rw [smallBallEnergy_eq]
  refine h₂.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)) (le_of_eq ?_) 2))
  rw [lineBallNorm, smallJet_eq_sum_words]

end JoinedParams

/-- A smooth function which is bounded at the points of an interval by the directional derivatives
of another one, in the weighted norms. -/
private theorem seminorm_le_jet {q : JoinedParams} {S a b : ℝ} {ρ : Cell → ℝ} (hρ : Continuous ρ)
    (n : ℕ) {f u : Smooth} {B : ℝ} (hB : 0 ≤ B) (h : ∀ z : Outer, z.1 ∈ Icc a b → ‖z.2.2‖ = 1 →
      |(f : Outer → ℝ) z| ≤ B * q.linePointJet z n u) :
    smallSeminorm S a b hρ f ≤ B * smallJet (smallSeminorm S a b hρ) q.outerField n u := by
  have hJ : 0 ≤ smallJet (smallSeminorm S a b hρ) q.outerField n u := smallJet_nonneg _ _ _ _
  refine (joinedWeightedSeminorm_le_iff _ (mul_nonneg hB hJ) f).2 ?_
  have h₁ := lintegral_smallJet_sq_le (joinedOuterMeasure_memLp (a := a) (b := b)
    isCompact_smallCellSet (ae_smallCellMeasure S) (hρ.comp continuous_snd)) q.outerField n u
  have hae := joinedOuterMeasure_ae_mem (a := a) (b := b) (w := fun z : Outer => ρ z.2)
    (ae_smallCellMeasure S)
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (q.linePointJet z n u ^ 2)
        ∂joinedOuterMeasure a b (smallCellMeasure S) (fun z => ρ z.2) := by
      refine lintegral_mono_ae (hae.mono fun z hz => ?_)
      rw [← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
        (h z hz.1 (mem_sphere_zero_iff_norm.1 hz.2.2)) 2)
    _ ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal
        (smallJet (smallSeminorm S a b hρ) q.outerField n u ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right h₁ _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hB hJ) zero_le_two, Real.rpow_two]

/-- Proposition 5.3(ii). Let `u` be a source on the outer interval, of period one, which vanishes
for `κ ≥ 1.4 K`. The words of length at most `n` in `Ω · ∂_Θ` and the frame of its representation on
the ball are bounded, in the norm over `κ ≥ K` with weight one, by `C ε ^ (-c)` times a bound `V` of
the ordered derivatives of order at most `n` of `u` along `∂_x`, `∂_Ω` and the rotations on `K ≤ κ ≤
1.4 K`, when `|Ω₁| + |Ω₂| ≤ 1`. The numbers `c` and `C` depend only on `n`. -/
theorem exists_directionalBasic_sourceWord_le (n : ℕ) : ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {q : JoinedParams}, SmallTransferRange n q → JoinedLinearOrderRange q →
      |q.Ω.1| + |q.Ω.2| ≤ 1 → ∀ {u : Smooth}, u ∈ smallPeriodic →
        (∀ z : Outer, q.smallEnd ≤ z.1 → (u : Outer → ℝ) z = 0) → ∀ {V : ℝ}, 0 ≤ V →
        (∀ (k : ℕ) (b : List Line), k + b.length ≤ n → smallSeminorm q.S q.right q.smallEnd
          (q.continuous_outerWeight none) (q.lineOrdered k b u) ≤ V) →
        ∀ b : List Line, b.length ≤ n → q.orderBall none
          (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b (q.sourceToBall u)) ≤
            C * q.ε⁻¹ ^ c * V := by
  obtain ⟨c, h₁⟩ := exists_line_word_le_source n
  refine ⟨c + 3, 16 * Fintype.card (LineOuterWord n), by positivity, ?_⟩
  intro q hq hrange hΩ u hu hu₀ V hV h b hb
  have hε := q.eps_pos
  have ht₀ : 0 ≤ q.ε⁻¹ := inv_nonneg.2 hε.le
  have hend := JoinedParams.smallEnd_mem hrange
  have hsub : Icc q.right q.smallEnd ⊆ q.overlap := (Set.Icc_subset_Icc_right
      (le_add_of_nonneg_right
    (by norm_num))).trans (JoinedParams.Icc_smallEnd_subset hrange)
  have hclamp := hsub.trans q.overlap_subset_clampInterval
  set b' := b.map JoinedParams.lineBallIndex with hb'
  set v := derivationWord q.ballField b' (q.sourceToBall u) with hv
  have hvper : v ∈ smallBallPeriodic := lineBallWord_mem_periodic q b' (q.sourceToBall_periodic hu)
  have hv₀ (y : Cell) (hy : ‖y.2‖ < q.radius q.smallEnd) : (v : Cell → ℝ) y = 0 := by
    have hU : IsOpen {y : Cell | ‖y.2‖ < q.radius q.smallEnd} :=
      isOpen_lt continuous_snd.norm continuous_const
    rw [hv, ← ballFieldWord_eq_derivationWord]
    exact ballFieldWord_eq_zero_on hU q.ballField b' (fun y hy =>
      JoinedParams.sourceToBall_eq_zero hend hu₀ hy) y hy
  have hpoint (z : Outer) (hz : z.1 ∈ Icc q.right q.smallEnd) (hy : ‖z.2.2‖ = 1) :
      |(q.sourceTransition v : Outer → ℝ) z| ≤ q.ε⁻¹ ^ c * q.linePointJet z n u :=
    (h₁ q isOpen_Ioo q.overlap_subset_clampInterval z ⟨hsub hz, hy⟩ (hq.good z.1 (hclamp hz)) hΩ
      (q.sourceToBall u) u (fun w hw => (q.sourceTransition_sourceToBall u hw.1 hw.2).symm) b'
        (by rwa [hb', List.length_map])).1
  have hjet := q.smallJet_le_of_lineOrdered (smallSeminorm q.S q.right q.smallEnd
    (q.continuous_outerWeight none)) n u h
  have hsem := (seminorm_le_jet (q.continuous_outerWeight none) n (by positivity) hpoint).trans
    (mul_le_mul_of_nonneg_left hjet (by positivity))
  have hword := JoinedParams.orderBall_le (by positivity) (smallBallSq_source_le hq
      q.right_le_smallEnd
    hclamp none hvper (fun _ _ _ => rfl) hv₀ (by positivity) hsem)
  obtain ⟨s, hs₂, hs₁, hs⟩ := q.lineFrameWord_eq b
  have hs₀ : 0 ≤ s := (pow_nonneg hε.le _).trans hs₂
  rw [hs, map_smul_eq_mul, Real.norm_of_nonneg hs₀]
  refine (mul_le_of_le_one_left (apply_nonneg _ _) hs₁).trans (hword.trans (le_of_eq ?_))
  rw [pow_add]
  ring

end NLW
