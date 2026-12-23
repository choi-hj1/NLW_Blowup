module

public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Radial.JoinedLinearOrderFrame
public import NLW.Radial.JoinedLinearDefsSpace
import NLW.Acoustic.SeedTrialOpBallLocal
import NLW.Acoustic.SeedTrialOpCenter
import NLW.Acoustic.SeedTrialOpFrameJet
import NLW.Acoustic.SeedTrialOpLocalBall
import NLW.Acoustic.SeedTrialOpLocalSup
import NLW.Radial.JetBox
import NLW.Radial.JoinedLinearBallActual
import NLW.Radial.SmallProductBoundPoint
import NLW.Radial.SmallProductTransferWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds of the function on the ball of a joined field

Lemma 5.2(i) and the proof of Lemma 6.2. If the norms `𝒳_m` of a smooth joined field with the
weights of all centers are at most `r` and `h + 5 ≤ m`, the derivatives of order at most `h` in the
centered charts of the function on the ball, of its derivative along the clock and of its chart
gradient are at most `ε ^ (-n) r` for `κ > 0.9 K`. For `κ ≥ K` this is the local Sobolev inequality
in the chart, for `0.9 K < κ < K` the one on the outer interval.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

/-- The derivatives along the torus and the frame of the ball are bounded by the derivatives in the
centered chart. -/
private theorem exists_letterJet_le_center (h : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Ball) (y : Cell),
    smallJet (joinedLinearPoint y) joinedLinearBallLetter h e ≤
      C * smallCenterJet smallCoordinates h e y := by
  obtain ⟨C, hC₀, hC⟩ := exists_ballLetterJet_le h
  refine ⟨C, hC₀, fun e y => hC (θ := y.1) (x := y.2) (.of_forall_le ?_ fun i hi => ?_)⟩
  · exact ((joinedSmoothAlgebra_contDiff (smallChart y.2 e)).of_le (by exact_mod_cast le_top)).contDiffAt
  · exact (norm_iteratedFDeriv_le_smallJet i (smallChart y.2 e) (y.1, 0)).trans
      (smallJet_mono _ _ hi _)

/-- In the chart of radius `1 / 50` about a point with `κ ≥ K` one has `κ ≥ 0.95 K`. -/
private theorem mem_ball_of_chart {q : JoinedParams} {x w : Space} (hx : q.K ≤ q.ballKappa x)
    (hw : ‖w‖ ≤ 1 / 50) :
    joinedHyperboloidBoost w (-x) ∈ hyperbolicChartClosedBall 0 (q.orderXi (19 / 20)) := by
  rw [← le_ballKappa_iff_mem q (by norm_num)]
  have hαL := mul_pos q.alpha_pos q.L_pos
  have hd : Real.arsinh ‖joinedHyperboloidBoost w (-x)‖ ≤ Real.arsinh ‖x‖ + 1 / 50 := by
    have h₁ := hyperbolicChartDist_triangle (joinedHyperboloidBoost w (-x)) x 0
    have h₂ : hyperbolicChartDist (joinedHyperboloidBoost w (-x)) x = Real.arsinh ‖w‖ := by
      change Real.arsinh ‖joinedHyperboloidBoost (joinedHyperboloidBoost w (-x)) x‖ = _
      have h := joinedHyperboloidBoost_neg_inverse w (-x)
      rw [neg_neg] at h
      rw [h]
    rw [h₂, hyperbolicChartDist_zero, hyperbolicChartDist_zero] at h₁
    have h₃ : Real.arsinh ‖w‖ ≤ ‖w‖ := by
      have h := Real.arsinh_le_arsinh.2 (Real.self_le_sinh_iff.2 (norm_nonneg w))
      rwa [Real.arsinh_sinh] at h
    linarith
  rw [JoinedParams.ballKappa, radialKappa, le_div_iff₀ hαL] at hx ⊢
  have h₁ : Real.exp (-(1 / 25)) * Real.exp (-2 * Real.arsinh ‖x‖) ≤
      Real.exp (-2 * Real.arsinh ‖joinedHyperboloidBoost w (-x)‖) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h₂ : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 25)) := by
    have := Real.add_one_le_exp (-(1 / 25 : ℝ))
    linarith
  have h₃ : 0 ≤ Real.exp (-2 * Real.arsinh ‖x‖) := (Real.exp_pos _).le
  nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ h₃, hx]

/-- The bound for `κ ≥ K`. -/
private theorem exists_value_ball (h m : ℕ) (hm : h + 5 ≤ m) : ∃ n : ℕ, ∀ {Ω₀ : ℝ} {q : JoinedParams},
    JoinedLinearOrderSmall (m + 1) Ω₀ q → ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
      (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → ∀ y : Cell,
        q.K ≤ q.ballKappa y.2 →
          smallCenterFrameJet smallCoordinates q.Ω h (z : Ball × Smooth).1 y ≤ q.ε⁻¹ ^ n * r := by
  obtain ⟨n, hn⟩ := exists_lintegral_chart_centerFrameJet_le m
  obtain ⟨C₁, hC₁, hword⟩ := exists_smallCenterFrameJet_le_words (Fin 2) h
  obtain ⟨C₂, hC₂, hletter⟩ := exists_letterJet_le_center h
  obtain ⟨C₃, hsob⟩ := exists_smallJetSq_le_lintegral h (show (0 : ℝ) < 1 / 50 by norm_num)
  obtain ⟨C₄, hC₄, hchart⟩ := exists_smallJet_chart_le (T := Fin 2) (h + 5) (1 / 50)
  obtain ⟨C₅, hC₅, hfield⟩ := exists_smallCenterJet_field_le (Fin 2) (h + 5)
  set D : ℝ := C₁ * (C₂ * ((C₃ + 1) * (C₄ * C₅))) with hD
  have hD₀ : 0 ≤ D := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge D
  refine ⟨n₀ + 1 + n, fun {Ω₀ q} hq i₀ z {r} hr y hy => ?_⟩
  set f := (z : Ball × Smooth).1 with hf
  have hε := q.eps_pos
  have h4 : 4 ≤ q.ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).2 (by
    have := hq.range.eps_le
    norm_num at this ⊢
    exact this)
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hr₀ : 0 ≤ r := by
    refine le_trans ?_ (hr ⟨smallAxis 0, mem_sphere_zero_iff_norm.2 (norm_smallAxis 0)⟩)
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  set R : ℝ := q.ε⁻¹ ^ n * r with hR
  have hR₀ : 0 ≤ R := mul_nonneg (pow_nonneg h0 _) hr₀
  -- the square integral over the small chart
  have hint : ∫⁻ w in closedBall (0 : Space) (1 / 50), ∫⁻ Θ, ENNReal.ofReal
      (smallCenterFrameJet smallCoordinates q.Ω (h + 5) f (Θ, joinedHyperboloidBoost w (-y.2)) ^ 2)
        ∂smallTorusMeasure ≤ ENNReal.ofReal (R ^ 2) := by
    refine le_trans ?_ (hn hq (by norm_num) (by norm_num) i₀ z hr (b := 19 / 20) y.2)
    refine le_trans ?_ (lintegral_mono_set (closedBall_subset_closedBall
      (show (1 / 50 : ℝ) ≤ 1 by norm_num)))
    refine setLIntegral_mono' measurableSet_closedBall fun w hw => ?_
    rw [indicator_of_mem (mem_ball_of_chart hy (mem_closedBall_zero_iff.1 hw))]
    exact lintegral_mono fun Θ => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (smallCenterFrameJet_nonneg _ _ _ _ _) (smallCenterFrameJet_mono _ _ hm _ _) 2)
  have hslot (k : Frame) : smallFieldFrame q.ε q.Ω k f = q.ballComponent k f := by
    rcases k with - | - | l <;> rfl
  -- the value of a component
  have hcomp (k : Frame) : smallCenterJet smallCoordinates h (q.ballComponent k f) y ≤
      (C₃ + 1) * (C₄ * C₅) * q.ε⁻¹ * R := by
    have hper : smallChart y.2 (q.ballComponent k f) ∈ smallBallPeriodic :=
      smallChart_mem_smallBallPeriodic y.2 (q.ballComponent_mem_periodic k z.2.1)
    have h₁ := hsob _ hper y.1 0 (by rw [norm_zero])
    have h₂ (w : Space) (hw : w ∈ closedBall (0 : Space) (1 / 50)) (Θ : ℝ × ℝ) :
        smallJetSq smallCoordinates (h + 5) (smallChart y.2 (q.ballComponent k f)) (Θ, w) ≤
          ENNReal.ofReal ((C₄ * (C₅ * q.ε⁻¹)) ^ 2) * ENNReal.ofReal (smallCenterFrameJet
            smallCoordinates q.Ω (h + 5) f (Θ, joinedHyperboloidBoost w (-y.2)) ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) ?_ 2)
      refine (hchart smallCoordinates Θ y.2 w (mem_closedBall_zero_iff.1 hw) _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₄
      have h₃ := hfield smallCoordinates q.Ω hε q.eps_lt_one.le k f
        (Θ, joinedHyperboloidBoost w (-y.2))
      rwa [hslot] at h₃
    have h₃ : ∫⁻ w in closedBall (0 : Space) (1 / 50), ∫⁻ Θ, smallJetSq smallCoordinates (h + 5)
        (smallChart y.2 (q.ballComponent k f)) (Θ, w) ∂smallTorusMeasure ≤
          ENNReal.ofReal ((C₄ * (C₅ * q.ε⁻¹)) ^ 2) * ENNReal.ofReal (R ^ 2) := by
      refine le_trans (setLIntegral_mono' measurableSet_closedBall fun w hw =>
        (lintegral_mono (h₂ w hw)).trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le) ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hint _
    have h₄ := h₁.trans (mul_le_mul_right h₃ _)
    have h₅ : ((C₃ : ℝ≥0∞)) = ENNReal.ofReal (C₃ : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [h₅, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul C₃.coe_nonneg] at h₄
    have h₆ : smallCenterJet smallCoordinates h (q.ballComponent k f) y ^ 2 ≤
        C₃ * ((C₄ * (C₅ * q.ε⁻¹)) ^ 2 * R ^ 2) := by
      refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h₄
      have := C₃.coe_nonneg
      positivity
    have hC₃ : (0 : ℝ) ≤ C₃ := C₃.coe_nonneg
    refine (sq_le_sq₀ (smallJet_nonneg _ _ _ _) (by positivity)).1 (h₆.trans ?_)
    have h₇ : ((C₃ + 1) * (C₄ * C₅) * q.ε⁻¹ * R) ^ 2 =
        ((C₃ : ℝ) + 1) ^ 2 * ((C₄ * (C₅ * q.ε⁻¹)) ^ 2 * R ^ 2) := by ring
    rw [h₇]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hC₃]) (by positivity)
  have hJ := hword smallCoordinates q.Ω hε q.eps_lt_one.le f y
    (Λ := C₂ * ((C₃ + 1) * (C₄ * C₅) * q.ε⁻¹ * R)) fun k w hw => by
      rw [hslot]
      change |(ballFieldWord (ballFrameLetter ballCoordinate) w (q.ballComponent k f) : Cell → ℝ) _| ≤ _
      rw [ballFrameLetter_ballCoordinate, ballFieldWord_eq_derivationWord]
      exact ((word_le_smallJet (joinedLinearPoint y) joinedLinearBallLetter w hw _).trans
        (hletter _ y)).trans (mul_le_mul_of_nonneg_left (hcomp k) hC₂)
  refine hJ.trans ?_
  have hcast : (n₀ : ℝ) ≤ q.ε⁻¹ ^ n₀ := by
    have h₁ : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h₁.trans (pow_le_pow_left₀ zero_le_two (by linarith only [h4]) n₀)
  calc C₁ * (C₂ * ((C₃ + 1) * (C₄ * C₅) * q.ε⁻¹ * R)) = D * (q.ε⁻¹ * R) := by rw [hD]; ring
    _ ≤ q.ε⁻¹ ^ n₀ * (q.ε⁻¹ * R) :=
        mul_le_mul_of_nonneg_right (hn₀.trans hcast) (mul_nonneg h0 hR₀)
    _ = q.ε⁻¹ ^ (n₀ + 1 + n) * r := by rw [hR]; ring

/-- A point of the ball with `0.8 K < κ < 1.7 K` is the image of a point of the outer interval. -/
theorem exists_outerPoint_eq (q : JoinedParams) {y : Cell} (h₁ : 4 / 5 * q.K < q.ballKappa y.2)
    (h₂ : q.ballKappa y.2 < 17 / 10 * q.K) : ∃ w : Outer, q.outerPoint w = y ∧
      1 + q.ε * w.1 = q.ballKappa y.2 ∧ ‖w.2.2‖ = 1 := by
  have hy : y.2 ≠ 0 := fun h => by
    rw [h] at h₂
    linarith [q.three_mul_K_lt_ballKappa_zero, q.K_pos]
  have hny : ‖y.2‖ ≠ 0 := norm_ne_zero_iff.2 hy
  set x : ℝ := (q.ballKappa y.2 - 1) / q.ε with hx
  have hκ : 1 + q.ε * x = q.ballKappa y.2 := by
    rw [hx, mul_div_cancel₀ _ q.eps_pos.ne']
    ring
  have hcl : x ∈ q.clampInterval := q.mem_clampInterval.2 (by rw [hκ]; exact ⟨h₁, h₂⟩)
  have hrad : q.radius x = ‖y.2‖ := by
    rw [JoinedParams.radius, JoinedParams.xi, JoinedParams.kappa_eq_of_mem hcl, hκ,
      JoinedParams.ballKappa, radialXi_radialKappa q.alpha_pos q.L_pos, Real.sinh_arsinh]
  refine ⟨(x, y.1 - q.phase x • q.Ω, ‖y.2‖⁻¹ • y.2), ?_, hκ, ?_⟩
  · refine Prod.ext (sub_add_cancel _ _) ?_
    change q.radius x • ‖y.2‖⁻¹ • y.2 = y.2
    rw [hrad, smul_smul, mul_inv_cancel₀ hny, one_smul]
  · change ‖‖y.2‖⁻¹ • y.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny]

/-- Lemma 5.2(i) and the proof of Lemma 6.2. Let `h + 5 ≤ m`. If the norms `𝒳_m` of a smooth joined
field with the weights of all centers are at most `r`, the derivatives of order at most `h` in the
centered charts of the function on the ball and of its first derivatives are at most `ε ^ (-n) r` at
every point with `κ > 0.9 K`. The exponent depends only on `h` and `m`.
-/
theorem exists_smallCenterFrameJet_value_le {h m : ℕ} (hm : h + 5 ≤ m) : ∃ n : ℕ, ∀ {Ω₀ : ℝ}
    {q : JoinedParams}, JoinedLinearOrderSmall (m + 1) Ω₀ q → ∀ (i₀ : Option UnitSphere)
      (z : q.fieldSpace) {r : ℝ}, (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) →
        ∀ y : Cell, 9 / 10 * q.K < q.ballKappa y.2 →
          smallCenterFrameJet smallCoordinates q.Ω h (z : Ball × Smooth).1 y ≤ q.ε⁻¹ ^ n * r := by
  obtain ⟨n₁, hn₁⟩ := exists_value_ball h m hm
  obtain ⟨n₂, hn₂⟩ := exists_smallCenterFrameJet_le_outer h
  obtain ⟨C, hC, hsup⟩ := exists_seedTrialOpFieldJet_le h
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge C
  refine ⟨n₁ + (n₂ + n₀), fun {Ω₀ q} hq i₀ z {r} hr y hy => ?_⟩
  have hε := q.eps_pos
  have h4 : 4 ≤ q.ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).2 (by
    have := hq.range.eps_le
    norm_num at this ⊢
    exact this)
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hr₀ : 0 ≤ r := by
    refine le_trans ?_ (hr ⟨smallAxis 0, mem_sphere_zero_iff_norm.2 (norm_smallAxis 0)⟩)
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  rcases le_or_gt q.K (q.ballKappa y.2) with hκ | hκ
  · exact (hn₁ hq i₀ z hr y hκ).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hr₀)
  have hK := q.K_pos
  obtain ⟨w, hw, hx, hn⟩ := exists_outerPoint_eq q (y := y) (by linarith) (by linarith)
  have hov : w.1 ∈ q.overlap := q.mem_overlap.2 (by rw [hx]; exact ⟨hy, by linarith⟩)
  have hcl := q.overlap_subset_clampInterval hov
  have hright : w.1 ≤ q.right := (le_div_iff₀ hε).2 (by linarith)
  have hleft : q.left + 1 ≤ w.1 := by
    have h₁ : q.ε * (q.left + 1) = -3 * q.K + q.ε := by
      rw [JoinedParams.left, mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
    have h₂ : q.ε * (q.left + 1) ≤ q.ε * w.1 := by
      rw [h₁]
      linarith [q.eps_lt_one, hq.range.four_le_K]
    exact le_of_mul_le_mul_left h₂ hε
  have hxi : q.xiCut ≤ q.xi w.1 :=
    JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) (q.kappa_le_K hright)
  have h₁ := hn₂ q q.isOpen_overlap q.overlap_subset_clampInterval w ⟨hov, hn⟩
    ⟨(hq.good _ hcl).of_le (by omega), hq.omega.trans hq.omega_le, hn⟩ hxi (z : Ball × Smooth).1
      (z : Ball × Smooth).2 fun v hv => (q.fieldSpace_eventuallyEq z hv.1).self_of_nhds
  rw [hw] at h₁
  have hcast : (n₀ : ℝ) ≤ q.ε⁻¹ ^ n₀ := by
    have h₁ : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h₁.trans (pow_le_pow_left₀ zero_le_two (by linarith only [h4]) n₀)
  calc _ ≤ q.ε⁻¹ ^ n₂ * (C * r) := h₁.trans (mul_le_mul_of_nonneg_left
        (hsup hq.range hm i₀ z hr w hleft hright hn) (pow_nonneg h0 _))
    _ ≤ q.ε⁻¹ ^ n₂ * (q.ε⁻¹ ^ n₀ * r) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hn₀.trans hcast) hr₀) (pow_nonneg h0 _)
    _ = q.ε⁻¹ ^ (n₂ + n₀) * r := by ring
    _ ≤ q.ε⁻¹ ^ (n₁ + (n₂ + n₀)) * r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hr₀

end NLW
