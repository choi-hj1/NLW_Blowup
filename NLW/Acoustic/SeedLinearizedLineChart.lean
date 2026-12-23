module

public import NLW.Acoustic.JoinedLinearLineRadius
public import NLW.Acoustic.SeedLinearizedLineField
import all NLW.Acoustic.SeedLinearizedLineField
import NLW.Acoustic.SeedLinearizedLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact physical chart and the joined field of a function on the ball

Section 4.1, (4.8) and Section 6.5. There is a chart of the physical representation which is exact
for `|y| ≤ a`, if `κ ≥ 1/2` there. In an exact chart the physical values of joined fields and
sources are those read in the hyperboloidal coordinates. A smooth periodic function on the ball is
the function of a smooth joined field for `κ ≥ 1/2`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Inverse

variable (q : JoinedParams)

/-- The null height of a physical point of the open unit ball. -/
theorem seedLinearized_ballKappa_inverse {p : Cell} (hp : ‖p.2‖ < 1) :
    q.ballKappa (lineBallInverse p).2 = (1 - ‖p.2‖) / (q.α * q.L * (1 + ‖p.2‖)) := by
  have h : acousticHyperboloidToSimilarity (lineBallInverse p).2 = p.2 :=
    congrArg Prod.snd (lineBallPoint_inverse hp)
  have h₁ := seedLinearized_nullHeight_similarity (q.α * q.L) (lineBallInverse p).2
  rw [h, tiltedNullHeight_eq] at h₁
  exact h₁.symm

private theorem ballOuter_inverse {p : Cell} (hp : ‖p.2‖ < 1) :
    q.ballOuter (lineBallInverse p).2 = q.lineOuterOf ‖p.2‖ := by
  rw [JoinedParams.ballOuter, seedLinearized_ballKappa_inverse q hp]
  rfl

/-- The physical points with `|y| ≤ a` have `κ ≥ κ₀`, if `a` is at most the radius of `κ₀`. -/
theorem seedLinearized_le_ballKappa {κ₀ a : ℝ} (hκ : 0 < κ₀) (ha : a ≤ q.lineRadiusOf κ₀) {p : Cell}
    (hp : ‖p.2‖ ≤ a) (hp₁ : ‖p.2‖ < 1) : κ₀ ≤ q.ballKappa (lineBallInverse p).2 := by
  have hl : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hn := norm_nonneg p.2
  have hd : 0 < 1 + q.α * q.L * κ₀ := by positivity
  have h₁ := (le_div_iff₀ hd).1 (hp.trans ha)
  rw [seedLinearized_ballKappa_inverse q hp₁, le_div_iff₀ (by positivity)]
  linarith only [h₁]

private theorem direction_inverse {p : Cell} (hp : ‖p.2‖ < 1) :
    ‖(lineBallInverse p).2‖⁻¹ • (lineBallInverse p).2 = ‖p.2‖⁻¹ • p.2 := by
  have hs : 0 < √(1 - ‖p.2‖ ^ 2) := by
    refine Real.sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hp two_ne_zero))
  change ‖(√(1 - ‖p.2‖ ^ 2))⁻¹ • p.2‖⁻¹ • (√(1 - ‖p.2‖ ^ 2))⁻¹ • p.2 = _
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le, smul_smul]
  congr 1
  rw [mul_inv, inv_inv, mul_comm, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

private theorem inverse_ne_zero {p : Cell} (hp : ‖p.2‖ < 1) (h : p.2 ≠ 0) : (lineBallInverse p).2 ≠ 0 := by
  have hs : 0 < √(1 - ‖p.2‖ ^ 2) := by
    refine Real.sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hp two_ne_zero))
  exact smul_ne_zero (inv_ne_zero hs.ne') h

end Inverse

/-- Section 6.5: for every `a < 1` such that `κ ≥ 1/2` for `|y| ≤ a` there is a chart of the
physical representation which is exact for `|y| ≤ a`, and whose outer variable is explicit there. -/
theorem exists_seedLinearized_lineChart (q : JoinedParams) {a : ℝ} (ha : a < 1)
    (ha' : a ≤ q.lineRadiusOf (1 / 2)) : ∃ c : LineChart q, c.SeedLinearizedExact a ∧
      ∀ r, 0 ≤ r → r ≤ a → c.inv r = q.lineOuterOf r := by
  obtain ⟨c, hθ, hd, hs, hinv⟩ := exists_lineChart q ha (contDiff_comp_xiFull q q.contDiffOn_phaseAt)
    (contDiff_comp_xiFull q q.contDiffOn_amplitudeAt) (contDiff_factorFull q)
    (fun x => q.amplitudeAt_pos _) (fun x => mul_pos (q.amplitudeAt_pos _) (div_pos (pow_pos q.eps_pos 2)
      (mul_pos four_pos (heightClamp_mem q.one_le_K _).1)))
    (fun x hx => by rw [xiFull_overlap q hx]; rfl) (fun x hx => by rw [xiFull_overlap q hx]; rfl)
    (fun x hx => by rw [factorFull, xiFull_overlap q hx, clamp_overlap q hx]; rfl)
  have hx {p : Cell} (hp : ‖p.2‖ ≤ a) : c.inv ‖p.2‖ = q.ballOuter (lineBallInverse p).2 := by
    rw [hinv _ (norm_nonneg _) hp, ballOuter_inverse q (hp.trans_lt ha)]
  have hκ {p : Cell} (hp : ‖p.2‖ ≤ a) : 1 / 2 ≤ q.ballKappa (lineBallInverse p).2 :=
    seedLinearized_le_ballKappa q one_half_pos ha' hp (hp.trans_lt ha)
  refine ⟨c, ⟨fun p _ hp h => ?_, fun p _ hp h => ?_, fun p _ hp h => ?_⟩, hinv⟩
  · obtain ⟨-, h₁⟩ := xiFull_ballOuter q (hκ hp) h
    refine Prod.ext (hx hp) (Prod.ext ?_ ?_)
    · change p.1 - c.phase (c.inv ‖p.2‖) • q.Ω = p.1 - q.phaseAt (hyperbolicRadius _) • q.Ω
      have h₂ : c.phase (c.inv ‖p.2‖) = q.phaseAt (hyperbolicRadius (lineBallInverse p).2) := by
        rw [hx hp, hθ]
        exact congrArg q.phaseAt h₁
      rw [h₂]
    · exact (direction_inverse (hp.trans_lt ha)).symm
  · obtain ⟨-, h₁⟩ := xiFull_ballOuter q (hκ hp) h
    rw [hd, hx hp]
    exact congrArg q.amplitudeAt h₁
  · obtain ⟨h₂, h₁⟩ := xiFull_ballOuter q (hκ hp) h
    rw [hs, hx hp, factorFull, h₁, h₂]
    rfl

namespace LineChart.SeedLinearizedExact

variable {q : JoinedParams} {c : LineChart q} {a : ℝ} (h : c.SeedLinearizedExact a) (ha : a < 1) {p : Cell}

include h ha

/-- The physical value of a source is read in the hyperboloidal coordinates. -/
theorem readSource_eq (hinv : ∀ r, 0 ≤ r → r ≤ a → c.inv r = q.lineOuterOf r) (s : Ball × Smooth)
    (hp : ‖p.2‖ ≤ a) : c.readSource s p = q.readSource s (lineBallInverse p) := by
  have hp₁ := hp.trans_lt ha
  by_cases hr : ‖p.2‖ ≤ c.rad q.right
  · rw [LineChart.readSource, ite_eq_left hr, JoinedParams.readSource, ite_eq_left (c.K_le_ballKappa_inverse hr)]
  · have hp₀ : p.2 ≠ 0 := norm_pos_iff.1 ((c.rad_mem q.right_mem_overlap).1.trans (not_le.1 hr))
    have hK : q.ballKappa (lineBallInverse p).2 < q.K := by
      have h₁ : c.inv ‖p.2‖ < q.right := by
        have h₂ := not_le.1 hr
        rw [← c.rad_inv ‖p.2‖] at h₂
        exact c.strictAnti_rad.lt_iff_gt.1 h₂
      rw [hinv _ (norm_nonneg _) hp, ← ballOuter_inverse q hp₁] at h₁
      have h₂ := (div_lt_div_iff_of_pos_right q.eps_pos).1 h₁
      linarith only [h₂]
    have hK' : q.ballKappa (lineBallInverse p).2 ≤ 8 / 5 * q.K := by linarith only [hK, q.K_pos]
    rw [LineChart.readSource, ite_eq_right hr, JoinedParams.readSource, ite_eq_right (not_le.2 hK),
      h.point p hp₀ hp hK', h.source p hp₀ hp hK']

/-- The physical value of a joined field is read in the hyperboloidal coordinates. -/
theorem readField_eq (hinv : ∀ r, 0 ≤ r → r ≤ a → c.inv r = q.lineOuterOf r) (z : q.fieldSpace)
    (hp : ‖p.2‖ ≤ a) : (c.readField z : Cell → ℝ) p = q.readField z (lineBallInverse p) := by
  have hp₁ := hp.trans_lt ha
  have hK₀ := q.K_pos
  by_cases hr : ‖p.2‖ ≤ c.rad q.right
  · have hK := c.K_le_ballKappa_inverse hr
    have h₁ := c.lineBallPull_readField z (y := lineBallInverse p) (by linarith only [hK, hK₀])
    rw [lineBallPull_apply, lineBallPoint_inverse hp₁] at h₁
    rw [h₁, JoinedParams.readField, ite_eq_left hK]
  · have hr' := not_le.1 hr
    have hr₀ := (c.rad_mem q.right_mem_overlap).1
    have hp₀ : p.2 ≠ 0 := norm_pos_iff.1 (hr₀.trans hr')
    have hK : q.ballKappa (lineBallInverse p).2 < q.K := by
      have h₁ : c.inv ‖p.2‖ < q.right := by
        rw [← c.rad_inv ‖p.2‖] at hr'
        exact c.strictAnti_rad.lt_iff_gt.1 hr'
      rw [hinv _ (norm_nonneg _) hp, ← ballOuter_inverse q hp₁] at h₁
      have h₂ := (div_lt_div_iff_of_pos_right q.eps_pos).1 h₁
      linarith only [h₂]
    have hK' : q.ballKappa (lineBallInverse p).2 ≤ 8 / 5 * q.K := by linarith only [hK, hK₀]
    have h0 : lineRadialCut (c.rad q.lineInnerSeam ^ 2) (c.rad q.right ^ 2) p.2 = 0 :=
      lineRadialCut_eq_zero (LineChart.sq_rad_lt c) (pow_le_pow_left₀ hr₀.le hr'.le 2)
    rw [LineChart.readField_apply, h0, zero_mul, zero_add, sub_zero, one_mul, h.point p hp₀ hp hK',
      h.amplitude p hp₀ hp hK', JoinedParams.readField, ite_eq_right (not_le.2 hK)]

end LineChart.SeedLinearizedExact

/-- Every smooth periodic function on the ball is the function of a smooth joined field for `κ ≥ 1/2`. -/
theorem exists_seedLinearized_readField (q : JoinedParams) {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) :
    ∃ z : q.fieldSpace, ∀ y : Cell, 1 / 2 ≤ q.ballKappa y.2 →
      q.readField (z : Ball × Smooth) y = (f : Cell → ℝ) y := by
  have hK := q.K_pos
  have hd : ContDiff ℝ ∞ fun x : ℝ => heightCut q.K (1 + q.ε * x) * q.amplitudeAt (xiFull q x) :=
    ((contDiff_heightCut q.K).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
      (contDiff_comp_xiFull q q.contDiffOn_amplitudeAt)
  have hθ := contDiff_comp_xiFull q q.contDiffOn_phaseAt
  have hR : ContDiff ℝ ∞ fun x : ℝ => Real.sinh (xiFull q x) := Real.contDiff_sinh.comp (contDiff_xiFull q)
  let F : Smooth := joinedTransition hd hθ hR q.Ω f
  have hF (w : Outer) : (F : Outer → ℝ) w = heightCut q.K (1 + q.ε * w.1) * q.amplitudeAt (xiFull q w.1) *
      (f : Cell → ℝ) (w.2.1 + q.phaseAt (xiFull q w.1) • q.Ω, Real.sinh (xiFull q w.1) • w.2.2) := rfl
  have hper : F ∈ smallPeriodic := fun i w => by
    have h₁ : (w + smallTorusUnit i).1 = w.1 := add_zero _
    have h₂ := hf i (w.2.1 + q.phaseAt (xiFull q w.1) • q.Ω, Real.sinh (xiFull q w.1) • w.2.2)
    rw [hF, hF, h₁, ← h₂]
    refine congrArg (fun y : Cell => _ * (f : Cell → ℝ) y) (Prod.ext ?_ ?_)
    · exact add_right_comm _ _ _
    · change Real.sinh (xiFull q w.1) • (w.2.2 + 0) = Real.sinh (xiFull q w.1) • w.2.2 + 0
      rw [add_zero, add_zero]
  have hz : (f, F) ∈ q.fieldSpace := by
    refine ⟨hf, hper, fun y => ?_, fun w hw => ?_⟩
    · have h₁ : 1 + q.ε * q.left ≤ 1 / 4 := by
        have h₂ : q.left = -3 * q.K / q.ε := rfl
        rw [h₂, mul_div_cancel₀ _ q.eps_pos.ne']
        linarith only [q.one_le_K]
      change (F : Outer → ℝ) (q.left, y) = 0
      rw [hF, heightCut_eq_zero hK (.inl h₁), zero_mul, zero_mul]
    · have hw' : w.1 ∈ q.overlap := Set.notMem_compl_iff.1 hw
      obtain ⟨h₁, h₂⟩ := q.mem_overlap.1 hw'
      change (F : Outer → ℝ) w - (q.transition f : Outer → ℝ) w = 0
      rw [hF, xiFull_overlap q hw', heightCut_eq_one hK (by linarith only [h₁, q.one_le_K])
        (by linarith only [h₂, hK]), one_mul]
      exact sub_self _
  refine ⟨⟨(f, F), hz⟩, fun y hy => ?_⟩
  rw [JoinedParams.readField]
  by_cases h : q.K ≤ q.ballKappa y.2
  · rw [ite_eq_left h]
  · have h' := not_le.1 h
    have hy₀ : y.2 ≠ 0 := by
      intro h₀
      have h₁ := q.three_mul_K_lt_ballKappa_zero
      rw [← h₀] at h₁
      linarith only [h₁, h', hK]
    obtain ⟨-, hx⟩ := xiFull_ballOuter q hy (by linarith only [h', hK])
    have hκ : 1 + q.ε * (q.readPoint y).1 = q.ballKappa y.2 := q.one_add_eps_ballOuter y.2
    have hx' : xiFull q (q.readPoint y).1 = hyperbolicRadius y.2 := hx
    rw [ite_eq_right h]
    change _ * (F : Outer → ℝ) (q.readPoint y) = _
    rw [hF, hκ, hx', heightCut_eq_one hK hy (by linarith only [h', hK]), one_mul,
      inv_mul_cancel_left₀ (q.amplitudeAt_pos _).ne']
    have h₃ : y.1 - q.phaseAt (hyperbolicRadius y.2) • q.Ω + q.phaseAt (hyperbolicRadius y.2) • q.Ω = y.1 :=
      sub_add_cancel _ _
    refine congrArg (f : Cell → ℝ) (Prod.ext ?_ ?_)
    · exact h₃
    change Real.sinh (Real.arsinh ‖y.2‖) • ‖y.2‖⁻¹ • y.2 = y.2
    rw [Real.sinh_arsinh, smul_inv_smul₀ (norm_ne_zero_iff.2 hy₀)]

end NLW
